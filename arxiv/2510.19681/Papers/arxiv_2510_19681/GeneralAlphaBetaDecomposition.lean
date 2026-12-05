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

public import Papers.arxiv_2510_19681.BipartiteConstrained
public import Papers.arxiv_2510_19681.ShiftedSplitReduction
public import Papers.arxiv_2510_19681.SplitDecomposition

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximal-Rectangle 4-Block Decomposition for Section 5 Case 2

Right-constrained Ferrers extremal predicate, degree-preserving Ferrers sorting, 4-block
rectangle decomposition (`topRightBlock` and `bottomLeftBlock`) with bipartite block
replacements, cross-edge bound for maximal shifted splits, and Subcase 2.1.2 normalization
under standard Lean axioms (`arXiv:2510.19681`).

## Main declarations

* **Right-constrained Ferrers extremal predicate and sorting**: `IsFerrersRightExtremal`,
  `exists_ferrersRightExtremal_of_mem`, `exists_ferrers_preserving_rect_of_extremal`.
* **Four-block decomposition and replacements**: `topRightBlock`, `bottomLeftBlock`,
  `card_edgeFinset_and_zagreb_of_rectSplit`, `replaceTopRightBlock`, `replaceBottomLeftBlock`.
* **Maximal shifted-split decomposition**: `card_edgeFinset_splitCrossBipartiteRight_lt`,
  `exists_maximal_rect_decomposition`, `exists_normalized_subcase212_bipartite`.

## Source correspondence

Corresponds to Section 5 Case 2 (`Star_main_revision.tex`, lines
1153--1385): `\label{EQ:Z_{1}(G)-B2-omega2-n/5}`, maximal complete rectangle `(i_0, j_0)`,
4-block decomposition $H_1, H_2, H_3, H_4$, `\label{EQ:Z_{1}(B_2_example)-beta}`, the cross-edge
bound
`|B_2| < (\alpha n + 1) \omega_2`, and the Subcase 2.1.2 normalization (`arXiv:2510.19681`).

## Formalization Notes

None in the Section 5 Case 2 decomposition and bounds formalized in this module.
-/

public section

open Finset

namespace Papers.arxiv_2510_19681

/-! ### 1. Private Transport and Counting Helpers -/

private lemma card_fin_lt_aux {n a : ℕ} (ha : a ≤ n) :
    #(Finset.univ.filter fun u : Fin n ↦ u.1 < a) = a := by
  rw [show (Finset.univ.filter fun u : Fin n ↦ u.1 < a) = Finset.univ.map (Fin.castLEEmb ha) by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castLEEmb_apply, Fin.ext_iff, Fin.val_castLE]
    exact ⟨fun h ↦ ⟨⟨u.1, h⟩, rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.isLt⟩,
    Finset.card_map, Finset.card_fin]

private lemma card_fin_Ico_aux {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) :
    #(Finset.univ.filter fun u : Fin n ↦ a ≤ u.1 ∧ u.1 < b) = b - a := by
  have hdisj : Disjoint (Finset.univ.filter fun u : Fin n ↦ u.1 < a)
      (Finset.univ.filter fun u : Fin n ↦ a ≤ u.1 ∧ u.1 < b) :=
    Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega
  have hunion : (Finset.univ.filter fun u : Fin n ↦ u.1 < a) ∪
      (Finset.univ.filter fun u : Fin n ↦ a ≤ u.1 ∧ u.1 < b) =
        Finset.univ.filter fun u : Fin n ↦ u.1 < b := by
    ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hc := Finset.card_union_of_disjoint hdisj
  rw [hunion, card_fin_lt_aux (hab.trans hb), card_fin_lt_aux hb] at hc; omega

private lemma degree_comap_aux {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (σ : V ≃ W) [DecidableRel (G.comap σ).Adj] (x : V) :
    (G.comap σ).degree x = G.degree (σ x) := by
  rw [← (G.comap σ).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree,
    show (G.comap σ).neighborFinset x = (G.neighborFinset (σ x)).map σ.symm.toEmbedding by
      ext y; simp [SimpleGraph.mem_neighborFinset], Finset.card_map]

private lemma card_edgeFinset_comap_aux {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (σ : V ≃ W) [DecidableRel (G.comap σ).Adj] :
    #(G.comap σ).edgeFinset = #G.edgeFinset := by
  have h1 := (G.comap σ).sum_degrees_eq_twice_card_edges
  have h2 := G.sum_degrees_eq_twice_card_edges
  simp_rw [degree_comap_aux G σ] at h1
  rw [Equiv.sum_comp σ fun w ↦ G.degree w] at h1; omega

private lemma firstZagrebIndex_comap_aux {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (σ : V ≃ W) [DecidableRel (G.comap σ).Adj] :
    (G.comap σ).firstZagrebIndex = G.firstZagrebIndex := by
  rw [(G.comap σ).firstZagrebIndex_eq_sum_degree_sq, G.firstZagrebIndex_eq_sum_degree_sq]
  simp_rw [degree_comap_aux]; exact Fintype.sum_equiv σ _ _ fun _ ↦ rfl

private lemma degree_inl_eq_filter {α β : Type*} [Fintype α] [Fintype β]
    {G : SimpleGraph (α ⊕ β)} [DecidableRel G.Adj]
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) (a : α) :
    G.degree (.inl a) = #(Finset.univ.filter fun b : β ↦ G.Adj (.inl a) (.inr b)) := by
  rw [← G.card_neighborFinset_eq_degree, show G.neighborFinset (.inl a) =
      (Finset.univ.filter fun b : β ↦ G.Adj (.inl a) (.inr b)).map Function.Embedding.inr by
    ext v; cases v <;> simp [not_adj_inl_inl hbip a _], Finset.card_map]

private lemma degree_inr_eq_filter {α β : Type*} [Fintype α] [Fintype β]
    {G : SimpleGraph (α ⊕ β)} [DecidableRel G.Adj]
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) (b : β) :
    G.degree (.inr b) = #(Finset.univ.filter fun a : α ↦ G.Adj (.inl a) (.inr b)) := by
  rw [← G.card_neighborFinset_eq_degree, show G.neighborFinset (.inr b) =
      (Finset.univ.filter fun a : α ↦ G.Adj (.inl a) (.inr b)).map Function.Embedding.inl by
    ext v; cases v <;> simp [G.adj_comm, not_adj_inr_inr hbip b _], Finset.card_map]

private def splitFinEquiv {a b : ℕ} (h : a ≤ b) : Fin a ⊕ Fin (b - a) ≃ Fin b where
  toFun := Sum.elim (Fin.castLE h) (fun i ↦ ⟨a + i.1, by have := i.isLt; omega⟩)
  invFun i := if hi : i.1 < a then .inl ⟨i.1, hi⟩ else .inr ⟨i.1 - a, by have := i.isLt; omega⟩
  left_inv x := by
    rcases x with i | j <;> dsimp only [Sum.elim]
    · rw [dite_eq_left (by simp only [Fin.val_castLE]; exact i.isLt)]; rfl
    · rw [dite_eq_right (by omega)]; congr 1; ext; dsimp; omega
  right_inv i := by
    dsimp only; split_ifs
    · rfl
    · ext; dsimp; omega

private lemma sum_fin_split_aux {a b : ℕ} (h : a ≤ b) {M : Type*} [AddCommMonoid M]
    (f : Fin b → M) :
    ∑ i : Fin b, f i =
      (∑ i₁ : Fin a, f (Fin.castLE h i₁)) +
        ∑ i₂ : Fin (b - a), f ⟨a + i₂.1, by have := i₂.isLt; omega⟩ := by
  rw [← (splitFinEquiv h).sum_comp f, Fintype.sum_sum_type]; rfl

/-! ### 2. Right-Constrained Ferrers Extremal Predicate and Sorting -/

/-- Right-constrained Ferrers extremal predicate on `Fin r ⊕ Fin s`: `B` lies in
`extremalBipartiteRightFamily r s cardR minDegR m`, has antitone left and right degree sequences,
satisfies `minDegR ≤ B.degree (.inr j)` on `j.1 < cardR`, and satisfies the Ferrers adjacency
equivalences in both coordinates. -/
def IsFerrersRightExtremal (r s cardR minDegR m : ℕ)
    (B : SimpleGraph (Fin r ⊕ Fin s)) [DecidableRel B.Adj] : Prop :=
  B ∈ extremalBipartiteRightFamily r s cardR minDegR m ∧
    Antitone (fun i : Fin r ↦ B.degree (.inl i)) ∧
    Antitone (fun j : Fin s ↦ B.degree (.inr j)) ∧
    (∀ j : Fin s, j.1 < cardR → minDegR ≤ B.degree (.inr j)) ∧
    (∀ (i : Fin r) (j : Fin s), B.Adj (.inl i) (.inr j) ↔ i.1 < B.degree (.inr j)) ∧
    (∀ (i : Fin r) (j : Fin s), B.Adj (.inl i) (.inr j) ↔ j.1 < B.degree (.inl i))

/-- Definitional unfolding of `IsFerrersRightExtremal`. -/
theorem isFerrersRightExtremal_def (r s cardR minDegR m : ℕ)
    (B : SimpleGraph (Fin r ⊕ Fin s)) [DecidableRel B.Adj] :
    IsFerrersRightExtremal r s cardR minDegR m B ↔
      B ∈ extremalBipartiteRightFamily r s cardR minDegR m ∧
        Antitone (fun i : Fin r ↦ B.degree (.inl i)) ∧
        Antitone (fun j : Fin s ↦ B.degree (.inr j)) ∧
        (∀ j : Fin s, j.1 < cardR → minDegR ≤ B.degree (.inr j)) ∧
        (∀ (i : Fin r) (j : Fin s), B.Adj (.inl i) (.inr j) ↔ i.1 < B.degree (.inr j)) ∧
        (∀ (i : Fin r) (j : Fin s), B.Adj (.inl i) (.inr j) ↔ j.1 < B.degree (.inl i)) :=
  Iff.rfl

/-- Projection from `IsFerrersRightExtremal` to `extremalBipartiteRightFamily`. -/
theorem IsFerrersRightExtremal.mem_extremal {r s c d m : ℕ} {B : SimpleGraph (Fin r ⊕ Fin s)}
    [DecidableRel B.Adj] (h : IsFerrersRightExtremal r s c d m B) :
    B ∈ extremalBipartiteRightFamily r s c d m := h.1

/-- Projection from `IsFerrersRightExtremal` to `constrainedBipartiteRightFamily`. -/
theorem IsFerrersRightExtremal.mem_constrained {r s c d m : ℕ} {B : SimpleGraph (Fin r ⊕ Fin s)}
    [DecidableRel B.Adj] (h : IsFerrersRightExtremal r s c d m B) :
    B ∈ constrainedBipartiteRightFamily r s c d m :=
  (mem_extremalBipartiteRightFamily_iff.mp h.1).1

/-- Projection from `IsFerrersRightExtremal` to bipartiteness across `Sum.inl` and `Sum.inr`. -/
theorem IsFerrersRightExtremal.isBipartiteWith {r s c d m : ℕ} {B : SimpleGraph (Fin r ⊕ Fin s)}
    [DecidableRel B.Adj] (h : IsFerrersRightExtremal r s c d m B) :
    B.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) :=
  (mem_constrainedBipartiteRightFamily_iff_degree.mp h.mem_constrained).1

/-- Projection from `IsFerrersRightExtremal` to `#B.edgeFinset = m`. -/
theorem IsFerrersRightExtremal.card_edgeFinset {r s c d m : ℕ} {B : SimpleGraph (Fin r ⊕ Fin s)}
    [DecidableRel B.Adj] (h : IsFerrersRightExtremal r s c d m B) : #B.edgeFinset = m :=
  (mem_constrainedBipartiteRightFamily_iff_degree.mp h.mem_constrained).2.1

/-- Projection from `IsFerrersRightExtremal` to left-degree antitonicity. -/
theorem IsFerrersRightExtremal.antitone_inl {r s c d m : ℕ} {B : SimpleGraph (Fin r ⊕ Fin s)}
    [DecidableRel B.Adj] (h : IsFerrersRightExtremal r s c d m B) :
    Antitone (fun i : Fin r ↦ B.degree (.inl i)) := h.2.1

/-- Projection from `IsFerrersRightExtremal` to right-degree antitonicity. -/
theorem IsFerrersRightExtremal.antitone_inr {r s c d m : ℕ} {B : SimpleGraph (Fin r ⊕ Fin s)}
    [DecidableRel B.Adj] (h : IsFerrersRightExtremal r s c d m B) :
    Antitone (fun j : Fin s ↦ B.degree (.inr j)) := h.2.2.1

/-- Projection from `IsFerrersRightExtremal` to the minimum right degree on `j.1 < cardR`. -/
theorem IsFerrersRightExtremal.minDeg_prefix {r s c d m : ℕ} {B : SimpleGraph (Fin r ⊕ Fin s)}
    [DecidableRel B.Adj] (h : IsFerrersRightExtremal r s c d m B) {j : Fin s} (hj : j.1 < c) :
    d ≤ B.degree (.inr j) := h.2.2.2.1 j hj

/-- Ferrers adjacency equivalence via right-part degrees. -/
theorem IsFerrersRightExtremal.adj_iff_lt_degree_inr {r s c d m : ℕ}
    {B : SimpleGraph (Fin r ⊕ Fin s)} [DecidableRel B.Adj]
    (h : IsFerrersRightExtremal r s c d m B) (i : Fin r) (j : Fin s) :
    B.Adj (.inl i) (.inr j) ↔ i.1 < B.degree (.inr j) := h.2.2.2.2.1 i j

/-- Ferrers adjacency equivalence via left-part degrees. -/
theorem IsFerrersRightExtremal.adj_iff_lt_degree_inl {r s c d m : ℕ}
    {B : SimpleGraph (Fin r ⊕ Fin s)} [DecidableRel B.Adj]
    (h : IsFerrersRightExtremal r s c d m B) (i : Fin r) (j : Fin s) :
    B.Adj (.inl i) (.inr j) ↔ j.1 < B.degree (.inl i) := h.2.2.2.2.2 i j

/-- Any `IsFerrersRightExtremal` graph contains the complete bipartite rectangle
`[0, minDegR) × [0, cardR)`. -/
theorem IsFerrersRightExtremal.complete_prefix_rect {r s c d m : ℕ}
    {B : SimpleGraph (Fin r ⊕ Fin s)} [DecidableRel B.Adj]
    (h : IsFerrersRightExtremal r s c d m B) {i : Fin r} {j : Fin s} (hi : i.1 < d)
    (hj : j.1 < c) : B.Adj (.inl i) (.inr j) :=
  (h.adj_iff_lt_degree_inr i j).mpr (hi.trans_le (h.minDeg_prefix hj))

/-- Given any `B ∈ constrainedBipartiteRightFamily r s cardR minDegR m`, there exists a Ferrers
extremal graph `H` satisfying `IsFerrersRightExtremal r s cardR minDegR m H` with
`B.firstZagrebIndex ≤ H.firstZagrebIndex`. -/
theorem exists_ferrersRightExtremal_of_mem {r s cardR minDegR m : ℕ}
    {B : SimpleGraph (Fin r ⊕ Fin s)} [DecidableRel B.Adj]
    (hB : B ∈ constrainedBipartiteRightFamily r s cardR minDegR m) :
    ∃ (H : SimpleGraph (Fin r ⊕ Fin s)) (_ : DecidableRel H.Adj),
      IsFerrersRightExtremal r s cardR minDegR m H ∧
      B.firstZagrebIndex ≤ H.firstZagrebIndex := by
  obtain ⟨H, instH, hH_ext, hle, hantiL, hantiR, hpref, hfer1, hfer2⟩ :=
    exists_ferrersRight_of_constrainedBipartiteRight hB
  exact ⟨H, instH, ⟨hH_ext, hantiL, hantiR, hpref, hfer1, hfer2⟩, hle⟩

private lemma comap_sumComm_mem_left {r s cardR minDegR m : ℕ}
    {B : SimpleGraph (Fin r ⊕ Fin s)}
    (hB : B ∈ constrainedBipartiteRightFamily r s cardR minDegR m) :
    B.comap (Equiv.sumComm (Fin s) (Fin r)) ∈
      constrainedBipartiteFamily s r cardR minDegR m := by
  classical
  rcases mem_constrainedBipartiteRightFamily_iff_degree.mp hB with ⟨hbip, hm, J, hJcard, hJdeg⟩
  refine mem_constrainedBipartiteFamily_iff_degree.mpr
    ⟨isBipartiteWith_of_no_same_side (fun a₁ a₂ ↦ not_adj_inr_inr hbip a₁ a₂)
        (fun b₁ b₂ ↦ not_adj_inl_inl hbip b₁ b₂),
      (card_edgeFinset_comap_aux B _).trans hm, J, hJcard,
      fun j hj ↦ (degree_comap_aux B (Equiv.sumComm (Fin s) (Fin r)) (.inl j)).symm ▸
        hJdeg j hj⟩

private lemma comap_sumComm_mem_right {r s cardR minDegR m : ℕ}
    {H : SimpleGraph (Fin s ⊕ Fin r)}
    (hH : H ∈ constrainedBipartiteFamily s r cardR minDegR m) :
    H.comap (Equiv.sumComm (Fin r) (Fin s)) ∈
      constrainedBipartiteRightFamily r s cardR minDegR m := by
  classical
  rcases mem_constrainedBipartiteFamily_iff_degree.mp hH with ⟨hbip, hm, J, hJcard, hJdeg⟩
  refine mem_constrainedBipartiteRightFamily_iff_degree.mpr
    ⟨isBipartiteWith_of_no_same_side (fun a₁ a₂ ↦ not_adj_inr_inr hbip a₁ a₂)
        (fun b₁ b₂ ↦ not_adj_inl_inl hbip b₁ b₂),
      (card_edgeFinset_comap_aux H _).trans hm, J, hJcard,
      fun j hj ↦ (degree_comap_aux H (Equiv.sumComm (Fin r) (Fin s)) (.inr j)).symm ▸
        hJdeg j hj⟩

private lemma antitone_ge_of_card_perm {n a t : ℕ} {d d₀ : Fin n → ℕ} (π : Equiv.Perm (Fin n))
    (hanti : Antitone d) (hdeg : ∀ x : Fin n, d x = d₀ (π x)) {S : Finset (Fin n)}
    (ha : a ≤ #S) (hS : ∀ y ∈ S, t ≤ d₀ y) {x : Fin n} (hx : x.1 < a) : t ≤ d x := by
  rw [← Tuple.lt_card_ge_iff_apply_ge_of_antitone hanti]
  have hsub : S.map π.symm.toEmbedding ⊆ Finset.univ.filter fun z : Fin n ↦ t ≤ d z :=
    fun z hz ↦ by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change t ≤ d (π.symm y); rw [hdeg, π.apply_symm_apply]; exact hS y hy
  have hle := Finset.card_le_card hsub; rw [Finset.card_map] at hle
  exact hx.trans_le (ha.trans hle)

/-- Degree-preserving Ferrers sorting of an already-extremal graph
`B ∈ extremalBipartiteRightFamily r s cardR minDegR m`: produces a Ferrers extremal graph `B_fer`
with the same first Zagreb index that preserves any complete `(i₁ × j₁)` rectangle witnessed by
either `i₁` left vertices of degree `≥ j₁` or `j₁` right vertices of degree `≥ i₁`. -/
theorem exists_ferrers_preserving_rect_of_extremal {r s cardR minDegR m : ℕ}
    {B : SimpleGraph (Fin r ⊕ Fin s)} [DecidableRel B.Adj]
    (hB : B ∈ extremalBipartiteRightFamily r s cardR minDegR m) :
    ∃ (B_fer : SimpleGraph (Fin r ⊕ Fin s)) (_ : DecidableRel B_fer.Adj),
      IsFerrersRightExtremal r s cardR minDegR m B_fer ∧
      B_fer.firstZagrebIndex = B.firstZagrebIndex ∧
      (∀ (i₁ j₁ : ℕ) (S : Finset (Fin r)),
        i₁ ≤ #S → (∀ i ∈ S, j₁ ≤ B.degree (.inl i)) →
        ∀ (i : Fin r) (j : Fin s), i.1 < i₁ → j.1 < j₁ → B_fer.Adj (.inl i) (.inr j)) ∧
      (∀ (i₁ j₁ : ℕ) (S : Finset (Fin s)),
        j₁ ≤ #S → (∀ j ∈ S, i₁ ≤ B.degree (.inr j)) →
        ∀ (i : Fin r) (j : Fin s), i.1 < i₁ → j.1 < j₁ → B_fer.Adj (.inl i) (.inr j)) := by
  classical
  rcases mem_extremalBipartiteRightFamily_iff.mp hB with ⟨hB_mem, _⟩
  rcases mem_constrainedBipartiteRightFamily_iff_degree.mp hB_mem with ⟨hbip, hm, J, hJc, hJd⟩
  let σ : Equiv.Perm (Fin r) := Tuple.sortDesc fun i : Fin r ↦ B.degree (.inl i)
  let τ : Equiv.Perm (Fin s) := Tuple.sortDesc fun j : Fin s ↦ B.degree (.inr j)
  let e := Equiv.sumCongr σ τ
  let B_fer : SimpleGraph (Fin r ⊕ Fin s) := B.comap e
  let _ := Classical.decRel B_fer.Adj
  have hdegL : ∀ i : Fin r, B_fer.degree (.inl i) = B.degree (.inl (σ i)) :=
    fun i ↦ degree_comap_aux B e (.inl i)
  have hdegR : ∀ j : Fin s, B_fer.degree (.inr j) = B.degree (.inr (τ j)) :=
    fun j ↦ degree_comap_aux B e (.inr j)
  have hantiL : Antitone (fun i : Fin r ↦ B_fer.degree (.inl i)) := fun a b hab ↦ by
    dsimp only; rw [hdegL a, hdegL b]
    exact Tuple.antitone_sortDesc (fun i : Fin r ↦ B.degree (.inl i)) hab
  have hantiR : Antitone (fun j : Fin s ↦ B_fer.degree (.inr j)) := fun a b hab ↦ by
    dsimp only; rw [hdegR a, hdegR b]
    exact Tuple.antitone_sortDesc (fun j : Fin s ↦ B.degree (.inr j)) hab
  have hpref : ∀ j : Fin s, j.1 < cardR → minDegR ≤ B_fer.degree (.inr j) := fun j hj ↦
    antitone_ge_of_card_perm τ hantiR hdegR hJc.symm.le hJd hj
  have hbip_fer : B_fer.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) :=
    isBipartiteWith_of_no_same_side (fun a₁ a₂ ↦ not_adj_inl_inl hbip (σ a₁) (σ a₂))
      (fun b₁ b₂ ↦ not_adj_inr_inr hbip (τ b₁) (τ b₂))
  have hcardR_le : cardR ≤ s := hJc ▸ (Finset.card_le_univ J).trans_eq (Fintype.card_fin s)
  have hmem_fer : B_fer ∈ constrainedBipartiteRightFamily r s cardR minDegR m :=
    mem_constrainedBipartiteRightFamily_iff_degree.mpr
      ⟨hbip_fer, (card_edgeFinset_comap_aux B e).trans hm,
        Finset.univ.filter fun j : Fin s ↦ j.1 < cardR, card_fin_lt_aux hcardR_le,
        fun j hj ↦ hpref j (Finset.mem_filter.mp hj).2⟩
  have hzag_eq : B_fer.firstZagrebIndex = B.firstZagrebIndex := firstZagrebIndex_comap_aux B e
  have hext_fer : B_fer ∈ extremalBipartiteRightFamily r s cardR minDegR m :=
    mem_extremalBipartiteRightFamily_of_ge hB hmem_fer hzag_eq.symm.le
  let B_flip : SimpleGraph (Fin s ⊕ Fin r) := B_fer.comap (Equiv.sumComm (Fin s) (Fin r))
  let _ := Classical.decRel B_flip.Adj
  have hflip_mem : B_flip ∈ constrainedBipartiteFamily s r cardR minDegR m :=
    comap_sumComm_mem_left hmem_fer
  have hflip_ext : B_flip ∈ extremalBipartiteFamily s r cardR minDegR m := by
    rw [mem_extremalBipartiteFamily_iff]
    refine ⟨hflip_mem,
      le_antisymm (firstZagrebIndex_le_maxConstrainedBipartiteZagreb hflip_mem) ?_⟩
    rw [maxConstrainedBipartiteZagreb_def]
    refine csSup_le (Set.Nonempty.image _ ⟨B_flip, hflip_mem⟩) ?_
    rintro _ ⟨H, hH, rfl⟩
    let _ := Classical.decRel H.Adj
    have hH_le : H.firstZagrebIndex ≤ B_fer.firstZagrebIndex :=
      (firstZagrebIndex_comap_aux H (Equiv.sumComm (Fin r) (Fin s))).symm.le.trans <|
        (firstZagrebIndex_le_maxConstrainedBipartiteRightZagreb
          (comap_sumComm_mem_right hH)).trans_eq
          (mem_extremalBipartiteRightFamily_iff.mp hext_fer).2.symm
    exact hH_le.trans (firstZagrebIndex_comap_aux B_fer (Equiv.sumComm (Fin s) (Fin r))).symm.le
  have hdegL_flip (j : Fin s) : B_flip.degree (.inl j) = B_fer.degree (.inr j) :=
    degree_comap_aux B_fer (Equiv.sumComm (Fin s) (Fin r)) (.inl j)
  have hdegR_flip (i : Fin r) : B_flip.degree (.inr i) = B_fer.degree (.inl i) :=
    degree_comap_aux B_fer (Equiv.sumComm (Fin s) (Fin r)) (.inr i)
  have hfer_flip := ferrers_adj_iff hflip_ext
    (fun a b hab ↦ by dsimp only; rw [hdegL_flip a, hdegL_flip b]; exact hantiR hab)
    (fun a b hab ↦ by dsimp only; rw [hdegR_flip a, hdegR_flip b]; exact hantiL hab)
  have hfer1 : ∀ (i : Fin r) (j : Fin s),
      B_fer.Adj (.inl i) (.inr j) ↔ i.1 < B_fer.degree (.inr j) := fun i j ↦ by
    rw [← hdegL_flip j]; change B_flip.Adj (.inr i) (.inl j) ↔ _
    rw [B_flip.adj_comm]; exact (hfer_flip j i).1
  have hfer2 : ∀ (i : Fin r) (j : Fin s),
      B_fer.Adj (.inl i) (.inr j) ↔ j.1 < B_fer.degree (.inl i) := fun i j ↦ by
    rw [← hdegR_flip i]; change B_flip.Adj (.inr i) (.inl j) ↔ _
    rw [B_flip.adj_comm]; exact (hfer_flip j i).2
  refine ⟨B_fer, inferInstance, ⟨hext_fer, hantiL, hantiR, hpref, hfer1, hfer2⟩, hzag_eq,
    fun i₁ j₁ S hi₁ hS i j hi hj ↦
      (hfer2 i j).mpr (hj.trans_le (antitone_ge_of_card_perm σ hantiL hdegL hi₁ hS hi)),
    fun i₁ j₁ S hj₁ hS i j hi hj ↦
      (hfer1 i j).mpr (hi.trans_le (antitone_ge_of_card_perm τ hantiR hdegR hj₁ hS hj))⟩

/-! ### 3. Four-Block Rectangle Decomposition and Replacement -/

/-- Induced top-right bipartite block $H_2 = B[[0, i_0) \times [j_0, s)]$ of
`B : SimpleGraph (Fin r ⊕ Fin s)`. -/
def topRightBlock {r s : ℕ} (i₀ j₀ : ℕ) (hi : i₀ ≤ r) (hj : j₀ ≤ s)
    (B : SimpleGraph (Fin r ⊕ Fin s)) : SimpleGraph (Fin i₀ ⊕ Fin (s - j₀)) :=
  B.comap (Sum.map (Fin.castLE hi) fun j' : Fin (s - j₀) ↦ ⟨j₀ + j'.1, by have := j'.isLt; omega⟩)

/-- Definitional unfolding of `topRightBlock`. -/
theorem topRightBlock_def {r s : ℕ} (i₀ j₀ : ℕ) (hi : i₀ ≤ r) (hj : j₀ ≤ s)
    (B : SimpleGraph (Fin r ⊕ Fin s)) :
    topRightBlock i₀ j₀ hi hj B = B.comap (Sum.map (Fin.castLE hi)
      fun j' : Fin (s - j₀) ↦ ⟨j₀ + j'.1, by have := j'.isLt; omega⟩) := by rfl

/-- General adjacency characterization of `topRightBlock`. -/
theorem topRightBlock_adj {r s i₀ j₀ : ℕ} {hi : i₀ ≤ r} {hj : j₀ ≤ s}
    {B : SimpleGraph (Fin r ⊕ Fin s)} {u v : Fin i₀ ⊕ Fin (s - j₀)} :
    (topRightBlock i₀ j₀ hi hj B).Adj u v ↔
      B.Adj (Sum.map (Fin.castLE hi)
          (fun j' : Fin (s - j₀) ↦ ⟨j₀ + j'.1, by have := j'.isLt; omega⟩) u)
        (Sum.map (Fin.castLE hi)
          (fun j' : Fin (s - j₀) ↦ ⟨j₀ + j'.1, by have := j'.isLt; omega⟩) v) := by
  rw [topRightBlock_def]; rfl

/-- Left-to-right adjacency characterization of `topRightBlock`. -/
@[simp, grind =] theorem topRightBlock_adj_inl_inr {r s i₀ j₀ : ℕ} {hi : i₀ ≤ r} {hj : j₀ ≤ s}
    {B : SimpleGraph (Fin r ⊕ Fin s)} {i : Fin i₀} {j' : Fin (s - j₀)} :
    (topRightBlock i₀ j₀ hi hj B).Adj (.inl i) (.inr j') ↔
      B.Adj (.inl (Fin.castLE hi i)) (.inr ⟨j₀ + j'.1, by have := j'.isLt; omega⟩) := by
  rw [topRightBlock_adj]; rfl

/-- Right-to-left adjacency characterization of `topRightBlock`. -/
@[simp, grind =] theorem topRightBlock_adj_inr_inl {r s i₀ j₀ : ℕ} {hi : i₀ ≤ r} {hj : j₀ ≤ s}
    {B : SimpleGraph (Fin r ⊕ Fin s)} {i : Fin i₀} {j' : Fin (s - j₀)} :
    (topRightBlock i₀ j₀ hi hj B).Adj (.inr j') (.inl i) ↔
      B.Adj (.inr ⟨j₀ + j'.1, by have := j'.isLt; omega⟩) (.inl (Fin.castLE hi i)) := by
  rw [topRightBlock_adj]; rfl

instance instDecidableRelTopRightBlockAdj {r s : ℕ} (i₀ j₀ : ℕ) (hi : i₀ ≤ r) (hj : j₀ ≤ s)
    (B : SimpleGraph (Fin r ⊕ Fin s)) [DecidableRel B.Adj] :
    DecidableRel (topRightBlock i₀ j₀ hi hj B).Adj :=
  fun _ _ ↦ decidable_of_iff _ topRightBlock_adj.symm

/-- `topRightBlock` inherits bipartiteness across `Sum.inl` and `Sum.inr` from `B`. -/
theorem isBipartiteWith_topRightBlock {r s i₀ j₀ : ℕ} {hi : i₀ ≤ r} {hj : j₀ ≤ s}
    {B : SimpleGraph (Fin r ⊕ Fin s)}
    (hbip : B.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) :
    (topRightBlock i₀ j₀ hi hj B).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) :=
  isBipartiteWith_of_no_same_side
    (fun _ _ hadj ↦ not_adj_inl_inl hbip _ _ (topRightBlock_adj.mp hadj))
    (fun _ _ hadj ↦ not_adj_inr_inr hbip _ _ (topRightBlock_adj.mp hadj))

/-- Induced bottom-left bipartite block $H_3 = B[[i_0, r) \times [0, j_0)]$ of
`B : SimpleGraph (Fin r ⊕ Fin s)`. -/
def bottomLeftBlock {r s : ℕ} (i₀ j₀ : ℕ) (hi : i₀ ≤ r) (hj : j₀ ≤ s)
    (B : SimpleGraph (Fin r ⊕ Fin s)) : SimpleGraph (Fin (r - i₀) ⊕ Fin j₀) :=
  B.comap (Sum.map (fun i' : Fin (r - i₀) ↦ ⟨i₀ + i'.1, by have := i'.isLt; omega⟩)
    (Fin.castLE hj))

/-- Definitional unfolding of `bottomLeftBlock`. -/
theorem bottomLeftBlock_def {r s : ℕ} (i₀ j₀ : ℕ) (hi : i₀ ≤ r) (hj : j₀ ≤ s)
    (B : SimpleGraph (Fin r ⊕ Fin s)) :
    bottomLeftBlock i₀ j₀ hi hj B = B.comap (Sum.map
      (fun i' : Fin (r - i₀) ↦ ⟨i₀ + i'.1, by have := i'.isLt; omega⟩) (Fin.castLE hj)) := by
  rfl

/-- General adjacency characterization of `bottomLeftBlock`. -/
theorem bottomLeftBlock_adj {r s i₀ j₀ : ℕ} {hi : i₀ ≤ r} {hj : j₀ ≤ s}
    {B : SimpleGraph (Fin r ⊕ Fin s)} {u v : Fin (r - i₀) ⊕ Fin j₀} :
    (bottomLeftBlock i₀ j₀ hi hj B).Adj u v ↔
      B.Adj (Sum.map (fun i' : Fin (r - i₀) ↦ ⟨i₀ + i'.1, by have := i'.isLt; omega⟩)
          (Fin.castLE hj) u)
        (Sum.map (fun i' : Fin (r - i₀) ↦ ⟨i₀ + i'.1, by have := i'.isLt; omega⟩)
          (Fin.castLE hj) v) := by
  rw [bottomLeftBlock_def]; rfl

/-- Left-to-right adjacency characterization of `bottomLeftBlock`. -/
@[simp, grind =] theorem bottomLeftBlock_adj_inl_inr {r s i₀ j₀ : ℕ} {hi : i₀ ≤ r} {hj : j₀ ≤ s}
    {B : SimpleGraph (Fin r ⊕ Fin s)} {i' : Fin (r - i₀)} {j : Fin j₀} :
    (bottomLeftBlock i₀ j₀ hi hj B).Adj (.inl i') (.inr j) ↔
      B.Adj (.inl ⟨i₀ + i'.1, by have := i'.isLt; omega⟩) (.inr (Fin.castLE hj j)) := by
  rw [bottomLeftBlock_adj]; rfl

/-- Right-to-left adjacency characterization of `bottomLeftBlock`. -/
@[simp, grind =] theorem bottomLeftBlock_adj_inr_inl {r s i₀ j₀ : ℕ} {hi : i₀ ≤ r} {hj : j₀ ≤ s}
    {B : SimpleGraph (Fin r ⊕ Fin s)} {i' : Fin (r - i₀)} {j : Fin j₀} :
    (bottomLeftBlock i₀ j₀ hi hj B).Adj (.inr j) (.inl i') ↔
      B.Adj (.inr (Fin.castLE hj j)) (.inl ⟨i₀ + i'.1, by have := i'.isLt; omega⟩) := by
  rw [bottomLeftBlock_adj]; rfl

instance instDecidableRelBottomLeftBlockAdj {r s : ℕ} (i₀ j₀ : ℕ) (hi : i₀ ≤ r) (hj : j₀ ≤ s)
    (B : SimpleGraph (Fin r ⊕ Fin s)) [DecidableRel B.Adj] :
    DecidableRel (bottomLeftBlock i₀ j₀ hi hj B).Adj :=
  fun _ _ ↦ decidable_of_iff _ bottomLeftBlock_adj.symm

/-- `bottomLeftBlock` inherits bipartiteness across `Sum.inl` and `Sum.inr` from `B`. -/
theorem isBipartiteWith_bottomLeftBlock {r s i₀ j₀ : ℕ} {hi : i₀ ≤ r} {hj : j₀ ≤ s}
    {B : SimpleGraph (Fin r ⊕ Fin s)}
    (hbip : B.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) :
    (bottomLeftBlock i₀ j₀ hi hj B).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) :=
  isBipartiteWith_of_no_same_side
    (fun _ _ hadj ↦ not_adj_inl_inl hbip _ _ (bottomLeftBlock_adj.mp hadj))
    (fun _ _ hadj ↦ not_adj_inr_inr hbip _ _ (bottomLeftBlock_adj.mp hadj))

private def leftShiftEmb {a b : ℕ} (h : a ≤ b) : Fin (b - a) ↪ Fin b :=
  ⟨fun i ↦ ⟨a + i.1, by have := i.isLt; omega⟩,
    fun _ _ hij ↦ Fin.ext (Nat.add_left_cancel (Fin.mk.inj hij))⟩

private lemma val_leftShiftEmb {a b : ℕ} (h : a ≤ b) (i : Fin (b - a)) :
    (leftShiftEmb h i).1 = a + i.1 := rfl

private lemma card_filter_split_prefix_true {n a : ℕ} (ha : a ≤ n)
    (p : Fin n → Prop) [DecidablePred p] (q : Fin (n - a) → Prop) [DecidablePred q]
    (hp₁ : ∀ x : Fin a, p (Fin.castLE ha x))
    (hp₂ : ∀ x : Fin (n - a), p ⟨a + x.1, by have := x.isLt; omega⟩ ↔ q x) :
    #(Finset.univ.filter p) = a + #(Finset.univ.filter q) := by
  simp only [Finset.card_filter]; rw [sum_fin_split_aux ha (fun x ↦ if p x then (1 : ℕ) else 0)]
  congr 1; · simp [hp₁]
  · exact Finset.sum_congr rfl fun x _ ↦ by simp [hp₂ x]

private lemma card_filter_split_prefix_false {n a : ℕ} (ha : a ≤ n)
    (p : Fin n → Prop) [DecidablePred p] (q : Fin a → Prop) [DecidablePred q]
    (hp₁ : ∀ x : Fin a, p (Fin.castLE ha x) ↔ q x)
    (hp₂ : ∀ x : Fin (n - a), ¬ p ⟨a + x.1, by have := x.isLt; omega⟩) :
    #(Finset.univ.filter p) = #(Finset.univ.filter q) := by
  simp only [Finset.card_filter]; rw [sum_fin_split_aux ha (fun x ↦ if p x then (1 : ℕ) else 0)]
  rw [Finset.sum_eq_zero (fun x _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hp₂ x)), add_zero]
  exact Finset.sum_congr rfl fun x _ ↦ by simp [hp₁ x]

private lemma degree_inl_lt_rectSplit {r s i₀ j₀ : ℕ} (hi : i₀ ≤ r) (hj : j₀ ≤ s)
    {B : SimpleGraph (Fin r ⊕ Fin s)} [DecidableRel B.Adj]
    (hbip : B.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hH₁ : ∀ (i : Fin r) (j : Fin s), i.1 < i₀ → j.1 < j₀ → B.Adj (.inl i) (.inr j))
    (i₁ : Fin i₀) :
    B.degree (.inl (Fin.castLE hi i₁)) =
      j₀ + (topRightBlock i₀ j₀ hi hj B).degree (.inl i₁) := by
  rw [degree_inl_eq_filter hbip,
    degree_inl_eq_filter (isBipartiteWith_topRightBlock (hi := hi) (hj := hj) hbip)]
  exact card_filter_split_prefix_true hj _ _
    (fun j ↦ hH₁ (Fin.castLE hi i₁) (Fin.castLE hj j) i₁.isLt j.isLt)
    fun _ ↦ topRightBlock_adj_inl_inr.symm

private lemma degree_inl_ge_rectSplit {r s i₀ j₀ : ℕ} (hi : i₀ ≤ r) (hj : j₀ ≤ s)
    {B : SimpleGraph (Fin r ⊕ Fin s)} [DecidableRel B.Adj]
    (hbip : B.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hH₄ : ∀ (i : Fin r) (j : Fin s), i₀ ≤ i.1 → j₀ ≤ j.1 → ¬ B.Adj (.inl i) (.inr j))
    (i₂ : Fin (r - i₀)) :
    B.degree (.inl ⟨i₀ + i₂.1, by have := i₂.isLt; omega⟩) =
      (bottomLeftBlock i₀ j₀ hi hj B).degree (.inl i₂) := by
  rw [degree_inl_eq_filter hbip,
    degree_inl_eq_filter (isBipartiteWith_bottomLeftBlock (hi := hi) (hj := hj) hbip)]
  exact card_filter_split_prefix_false hj _ _ (fun _ ↦ bottomLeftBlock_adj_inl_inr.symm)
    fun j' ↦ hH₄ _ _ (Nat.le_add_right i₀ i₂.1) (Nat.le_add_right j₀ j'.1)

private lemma degree_inr_lt_rectSplit {r s i₀ j₀ : ℕ} (hi : i₀ ≤ r) (hj : j₀ ≤ s)
    {B : SimpleGraph (Fin r ⊕ Fin s)} [DecidableRel B.Adj]
    (hbip : B.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hH₁ : ∀ (i : Fin r) (j : Fin s), i.1 < i₀ → j.1 < j₀ → B.Adj (.inl i) (.inr j))
    (j₁ : Fin j₀) :
    B.degree (.inr (Fin.castLE hj j₁)) =
      i₀ + (bottomLeftBlock i₀ j₀ hi hj B).degree (.inr j₁) := by
  rw [degree_inr_eq_filter hbip,
    degree_inr_eq_filter (isBipartiteWith_bottomLeftBlock (hi := hi) (hj := hj) hbip)]
  exact card_filter_split_prefix_true hi _ _
    (fun i ↦ hH₁ (Fin.castLE hi i) (Fin.castLE hj j₁) i.isLt j₁.isLt)
    fun _ ↦ bottomLeftBlock_adj_inl_inr.symm

private lemma degree_inr_ge_rectSplit {r s i₀ j₀ : ℕ} (hi : i₀ ≤ r) (hj : j₀ ≤ s)
    {B : SimpleGraph (Fin r ⊕ Fin s)} [DecidableRel B.Adj]
    (hbip : B.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hH₄ : ∀ (i : Fin r) (j : Fin s), i₀ ≤ i.1 → j₀ ≤ j.1 → ¬ B.Adj (.inl i) (.inr j))
    (j₂ : Fin (s - j₀)) :
    B.degree (.inr ⟨j₀ + j₂.1, by have := j₂.isLt; omega⟩) =
      (topRightBlock i₀ j₀ hi hj B).degree (.inr j₂) := by
  rw [degree_inr_eq_filter hbip,
    degree_inr_eq_filter (isBipartiteWith_topRightBlock (hi := hi) (hj := hj) hbip)]
  exact card_filter_split_prefix_false hi _ _ (fun _ ↦ topRightBlock_adj_inl_inr.symm)
    fun i' ↦ hH₄ _ _ (Nat.le_add_right i₀ i'.1) (Nat.le_add_right j₀ j₂.1)

private lemma sum_add_nat_sq_aux {n : ℕ} (c : ℕ) (f g : Fin n → ℕ) (hf : ∀ i, f i = c + g i)
    {E : ℕ} (hsum : ∑ i : Fin n, g i = E) :
    ∑ i : Fin n, (f i : ℝ) ^ 2 = (n : ℝ) * (c : ℝ) ^ 2 + 2 * (c : ℝ) * (E : ℝ) +
      ∑ i : Fin n, (g i : ℝ) ^ 2 := by
  have hterm (i : Fin n) : (f i : ℝ) ^ 2 =
      (c : ℝ) ^ 2 + 2 * (c : ℝ) * (g i : ℝ) + (g i : ℝ) ^ 2 := by rw [hf i, Nat.cast_add]; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum]
  rw [show ∑ i : Fin n, (g i : ℝ) = (E : ℝ) from mod_cast hsum]

/-- Exact edge-count and first Zagreb index decomposition of `B : SimpleGraph (Fin r ⊕ Fin s)`
across a complete top-left rectangle $H_1 = [0, i_0) \times [0, j_0)$ and an empty bottom-right
block $H_4 = [i_0, r) \times [j_0, s)$ (`EQ:Z_{1}(B_2_example)-beta`). -/
theorem card_edgeFinset_and_zagreb_of_rectSplit {r s i₀ j₀ : ℕ} (hi : i₀ ≤ r) (hj : j₀ ≤ s)
    {B : SimpleGraph (Fin r ⊕ Fin s)} [DecidableRel B.Adj]
    (hbip : B.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hH₁ : ∀ (i : Fin r) (j : Fin s), i.1 < i₀ → j.1 < j₀ → B.Adj (.inl i) (.inr j))
    (hH₄ : ∀ (i : Fin r) (j : Fin s), i₀ ≤ i.1 → j₀ ≤ j.1 → ¬ B.Adj (.inl i) (.inr j)) :
    #B.edgeFinset =
        i₀ * j₀ + #(topRightBlock i₀ j₀ hi hj B).edgeFinset +
          #(bottomLeftBlock i₀ j₀ hi hj B).edgeFinset ∧
      B.firstZagrebIndex =
        (i₀ : ℝ) * (j₀ : ℝ) ^ 2 +
          2 * (j₀ : ℝ) * (#(topRightBlock i₀ j₀ hi hj B).edgeFinset : ℝ) +
          (j₀ : ℝ) * (i₀ : ℝ) ^ 2 +
          2 * (i₀ : ℝ) * (#(bottomLeftBlock i₀ j₀ hi hj B).edgeFinset : ℝ) +
          (topRightBlock i₀ j₀ hi hj B).firstZagrebIndex +
          (bottomLeftBlock i₀ j₀ hi hj B).firstZagrebIndex := by
  let H₂ := topRightBlock i₀ j₀ hi hj B
  let H₃ := bottomLeftBlock i₀ j₀ hi hj B
  have hbip₂ := isBipartiteWith_topRightBlock (hi := hi) (hj := hj) hbip
  have hbip₃ := isBipartiteWith_bottomLeftBlock (hi := hi) (hj := hj) hbip
  have hedges : #B.edgeFinset = i₀ * j₀ + #H₂.edgeFinset + #H₃.edgeFinset := by
    rw [← sum_left_degrees_eq_edges hbip, sum_fin_split_aux hi]
    simp_rw [degree_inl_lt_rectSplit hi hj hbip hH₁, degree_inl_ge_rectSplit hi hj hbip hH₄,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul,
      sum_left_degrees_eq_edges hbip₂, sum_left_degrees_eq_edges hbip₃]
    ring
  refine ⟨hedges, ?_⟩
  rw [B.firstZagrebIndex_eq_sum_degree_sq, Fintype.sum_sum_type,
    sum_fin_split_aux hi, sum_fin_split_aux hj]
  have hL₁ := sum_add_nat_sq_aux j₀ (fun i₁ : Fin i₀ ↦ B.degree (.inl (Fin.castLE hi i₁)))
    (fun i₁ ↦ H₂.degree (.inl i₁)) (degree_inl_lt_rectSplit hi hj hbip hH₁)
    (sum_left_degrees_eq_edges hbip₂)
  have hR₁ := sum_add_nat_sq_aux i₀ (fun j₁ : Fin j₀ ↦ B.degree (.inr (Fin.castLE hj j₁)))
    (fun j₁ ↦ H₃.degree (.inr j₁)) (degree_inr_lt_rectSplit hi hj hbip hH₁)
    (sum_right_degrees_eq_edges hbip₃)
  rw [hL₁, hR₁, H₂.firstZagrebIndex_eq_sum_degree_sq, H₃.firstZagrebIndex_eq_sum_degree_sq,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp_rw [degree_inl_ge_rectSplit hi hj hbip hH₄, degree_inr_ge_rectSplit hi hj hbip hH₄]
  ring

private lemma rectSplit_replace_props_aux {r s l k m i₀ j₀ : ℕ} (hi : i₀ ≤ r) (hj : j₀ ≤ s)
    (hki₀ : k ≤ i₀) (hlj₀ : l ≤ j₀) {B B' : SimpleGraph (Fin r ⊕ Fin s)}
    [DecidableRel B.Adj] [DecidableRel B'.Adj]
    (hbipB : B.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hbip' : B'.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) (hmB : #B.edgeFinset = m)
    (hH₁ : ∀ (i : Fin r) (j : Fin s), i.1 < i₀ → j.1 < j₀ → B.Adj (.inl i) (.inr j))
    (hH₄ : ∀ (i : Fin r) (j : Fin s), i₀ ≤ i.1 → j₀ ≤ j.1 → ¬ B.Adj (.inl i) (.inr j))
    (hH₁' : ∀ (i : Fin r) (j : Fin s), i.1 < i₀ → j.1 < j₀ → B'.Adj (.inl i) (.inr j))
    (hH₄' : ∀ (i : Fin r) (j : Fin s), i₀ ≤ i.1 → j₀ ≤ j.1 → ¬ B'.Adj (.inl i) (.inr j))
    (hedges_sum : #(topRightBlock i₀ j₀ hi hj B').edgeFinset +
        #(bottomLeftBlock i₀ j₀ hi hj B').edgeFinset =
      #(topRightBlock i₀ j₀ hi hj B).edgeFinset +
        #(bottomLeftBlock i₀ j₀ hi hj B).edgeFinset)
    (hZ_sum : (2 * (j₀ : ℝ) * (#(topRightBlock i₀ j₀ hi hj B).edgeFinset : ℝ) +
        2 * (i₀ : ℝ) * (#(bottomLeftBlock i₀ j₀ hi hj B).edgeFinset : ℝ) +
        (topRightBlock i₀ j₀ hi hj B).firstZagrebIndex +
        (bottomLeftBlock i₀ j₀ hi hj B).firstZagrebIndex) ≤
      (2 * (j₀ : ℝ) * (#(topRightBlock i₀ j₀ hi hj B').edgeFinset : ℝ) +
        2 * (i₀ : ℝ) * (#(bottomLeftBlock i₀ j₀ hi hj B').edgeFinset : ℝ) +
        (topRightBlock i₀ j₀ hi hj B').firstZagrebIndex +
        (bottomLeftBlock i₀ j₀ hi hj B').firstZagrebIndex)) :
    B'.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧ #B'.edgeFinset = m ∧
      B.firstZagrebIndex ≤ B'.firstZagrebIndex ∧
      B' ∈ constrainedBipartiteRightFamily r s l k m := by
  have hdec := card_edgeFinset_and_zagreb_of_rectSplit hi hj hbipB hH₁ hH₄
  have hdec' := card_edgeFinset_and_zagreb_of_rectSplit hi hj hbip' hH₁' hH₄'
  have hedges' : #B'.edgeFinset = m := by omega
  have hZ_le : B.firstZagrebIndex ≤ B'.firstZagrebIndex := by rw [hdec.2, hdec'.2]; linarith
  refine ⟨hbip', hedges', hZ_le,
    mem_constrainedBipartiteRightFamily_iff_degree.mpr ⟨hbip', hedges',
      Finset.univ.filter fun j : Fin s ↦ j.1 < l, card_fin_lt_aux (hlj₀.trans hj),
      fun j hjl ↦ ?_⟩⟩
  rw [degree_inr_eq_filter hbip']
  have hsub : (Finset.univ.filter fun i : Fin r ↦ i.1 < i₀) ⊆
      Finset.univ.filter fun i : Fin r ↦ B'.Adj (.inl i) (.inr j) := fun i hi' ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hH₁' i j (Finset.mem_filter.mp hi').2 ((Finset.mem_filter.mp hjl).2.trans_le hlj₀)⟩
  have hc := Finset.card_le_card hsub; rw [card_fin_lt_aux hi] at hc; exact hki₀.trans hc

/-- Bipartite graph obtained from `B : SimpleGraph (Fin r ⊕ Fin s)` by replacing the top-right
block $[0, i_0) \times [j_0, s)$ with `K₂ : SimpleGraph (Fin i₀ ⊕ Fin (s - j₀))`. -/
def replaceTopRightBlock {r s : ℕ} (i₀ j₀ : ℕ) (_hi : i₀ ≤ r) (_hj : j₀ ≤ s)
    (B : SimpleGraph (Fin r ⊕ Fin s)) (K₂ : SimpleGraph (Fin i₀ ⊕ Fin (s - j₀))) :
    SimpleGraph (Fin r ⊕ Fin s) :=
  SimpleGraph.fromRel fun u v ↦ match u, v with
    | .inl i, .inr j => if hi' : i.1 < i₀ then if hj' : j₀ ≤ j.1 then
        K₂.Adj (.inl ⟨i.1, hi'⟩) (.inr ⟨j.1 - j₀, by have := j.isLt; omega⟩)
      else B.Adj (.inl i) (.inr j) else B.Adj (.inl i) (.inr j)
    | _, _ => False

/-- Definitional unfolding of `replaceTopRightBlock`. -/
theorem replaceTopRightBlock_def {r s : ℕ} (i₀ j₀ : ℕ) (hi : i₀ ≤ r) (hj : j₀ ≤ s)
    (B : SimpleGraph (Fin r ⊕ Fin s)) (K₂ : SimpleGraph (Fin i₀ ⊕ Fin (s - j₀))) :
    replaceTopRightBlock i₀ j₀ hi hj B K₂ = SimpleGraph.fromRel fun u v ↦ match u, v with
      | .inl i, .inr j => if hi' : i.1 < i₀ then if hj' : j₀ ≤ j.1 then
          K₂.Adj (.inl ⟨i.1, hi'⟩) (.inr ⟨j.1 - j₀, by have := j.isLt; omega⟩)
        else B.Adj (.inl i) (.inr j) else B.Adj (.inl i) (.inr j)
      | _, _ => False := by rfl

/-- Left-to-right adjacency characterization of `replaceTopRightBlock`. -/
@[simp, grind =] theorem replaceTopRightBlock_adj_inl_inr {r s i₀ j₀ : ℕ} {hi : i₀ ≤ r}
    {hj : j₀ ≤ s} {B : SimpleGraph (Fin r ⊕ Fin s)}
    {K₂ : SimpleGraph (Fin i₀ ⊕ Fin (s - j₀))} {i : Fin r} {j : Fin s} :
    (replaceTopRightBlock i₀ j₀ hi hj B K₂).Adj (.inl i) (.inr j) ↔
      if hi' : i.1 < i₀ then if hj' : j₀ ≤ j.1 then
          K₂.Adj (.inl ⟨i.1, hi'⟩) (.inr ⟨j.1 - j₀, by have := j.isLt; omega⟩)
        else B.Adj (.inl i) (.inr j) else B.Adj (.inl i) (.inr j) := by
  rw [replaceTopRightBlock_def]; simp

/-- Right-to-left adjacency characterization of `replaceTopRightBlock`. -/
@[simp, grind =] theorem replaceTopRightBlock_adj_inr_inl {r s i₀ j₀ : ℕ} {hi : i₀ ≤ r}
    {hj : j₀ ≤ s} {B : SimpleGraph (Fin r ⊕ Fin s)}
    {K₂ : SimpleGraph (Fin i₀ ⊕ Fin (s - j₀))} {i : Fin r} {j : Fin s} :
    (replaceTopRightBlock i₀ j₀ hi hj B K₂).Adj (.inr j) (.inl i) ↔
      if hi' : i.1 < i₀ then if hj' : j₀ ≤ j.1 then
          K₂.Adj (.inl ⟨i.1, hi'⟩) (.inr ⟨j.1 - j₀, by have := j.isLt; omega⟩)
        else B.Adj (.inl i) (.inr j) else B.Adj (.inl i) (.inr j) := by
  rw [replaceTopRightBlock_def]; simp

/-- No two left vertices are adjacent in `replaceTopRightBlock`. -/
@[simp] theorem not_replaceTopRightBlock_adj_inl_inl {r s i₀ j₀ : ℕ} {hi : i₀ ≤ r}
    {hj : j₀ ≤ s} {B : SimpleGraph (Fin r ⊕ Fin s)}
    {K₂ : SimpleGraph (Fin i₀ ⊕ Fin (s - j₀))} {i₁ i₂ : Fin r} :
    ¬ (replaceTopRightBlock i₀ j₀ hi hj B K₂).Adj (.inl i₁) (.inl i₂) := by
  rw [replaceTopRightBlock_def]; simp

/-- No two right vertices are adjacent in `replaceTopRightBlock`. -/
@[simp] theorem not_replaceTopRightBlock_adj_inr_inr {r s i₀ j₀ : ℕ} {hi : i₀ ≤ r}
    {hj : j₀ ≤ s} {B : SimpleGraph (Fin r ⊕ Fin s)}
    {K₂ : SimpleGraph (Fin i₀ ⊕ Fin (s - j₀))} {j₁ j₂ : Fin s} :
    ¬ (replaceTopRightBlock i₀ j₀ hi hj B K₂).Adj (.inr j₁) (.inr j₂) := by
  rw [replaceTopRightBlock_def]; simp

instance instDecidableRelReplaceTopRightBlockAdj {r s : ℕ} (i₀ j₀ : ℕ) (hi : i₀ ≤ r)
    (hj : j₀ ≤ s) (B : SimpleGraph (Fin r ⊕ Fin s)) [DecidableRel B.Adj]
    (K₂ : SimpleGraph (Fin i₀ ⊕ Fin (s - j₀))) [DecidableRel K₂.Adj] :
    DecidableRel (replaceTopRightBlock i₀ j₀ hi hj B K₂).Adj
  | .inl _, .inl _ => isFalse not_replaceTopRightBlock_adj_inl_inl
  | .inl _, .inr _ => decidable_of_iff _ replaceTopRightBlock_adj_inl_inr.symm
  | .inr _, .inl _ => decidable_of_iff _ replaceTopRightBlock_adj_inr_inl.symm
  | .inr _, .inr _ => isFalse not_replaceTopRightBlock_adj_inr_inr

/-- `replaceTopRightBlock` is bipartite across `Sum.inl` and `Sum.inr`. -/
theorem isBipartiteWith_replaceTopRightBlock {r s i₀ j₀ : ℕ} (hi : i₀ ≤ r) (hj : j₀ ≤ s)
    (B : SimpleGraph (Fin r ⊕ Fin s)) (K₂ : SimpleGraph (Fin i₀ ⊕ Fin (s - j₀))) :
    (replaceTopRightBlock i₀ j₀ hi hj B K₂).IsBipartiteWith
      (Set.range Sum.inl) (Set.range Sum.inr) :=
  isBipartiteWith_of_no_same_side (fun _ _ ↦ not_replaceTopRightBlock_adj_inl_inl)
    (fun _ _ ↦ not_replaceTopRightBlock_adj_inr_inr)

/-- Extracting `topRightBlock` from `replaceTopRightBlock` recovers `K₂` when `K₂` is
bipartite. -/
theorem topRightBlock_replaceTopRightBlock {r s i₀ j₀ : ℕ} {hi : i₀ ≤ r} {hj : j₀ ≤ s}
    {B : SimpleGraph (Fin r ⊕ Fin s)} {K₂ : SimpleGraph (Fin i₀ ⊕ Fin (s - j₀))}
    (hbipK : K₂.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) :
    topRightBlock i₀ j₀ hi hj (replaceTopRightBlock i₀ j₀ hi hj B K₂) = K₂ := by
  ext u v; rcases u with i | j <;> rcases v with i' | j'
  · simp only [topRightBlock_adj, Sum.map_inl, not_replaceTopRightBlock_adj_inl_inl,
      not_adj_inl_inl hbipK i i']
  · simp only [topRightBlock_adj_inl_inr, replaceTopRightBlock_adj_inl_inr,
      Fin.val_castLE, i.isLt, ↓reduceDIte, Nat.le_add_right, Nat.add_sub_cancel_left]
  · simp only [topRightBlock_adj_inr_inl, replaceTopRightBlock_adj_inr_inl, Fin.val_castLE,
      i'.isLt, ↓reduceDIte, Nat.le_add_right, Nat.add_sub_cancel_left, K₂.adj_comm]
  · simp only [topRightBlock_adj, Sum.map_inr, not_replaceTopRightBlock_adj_inr_inr,
      not_adj_inr_inr hbipK j j']

/-- Extracting `bottomLeftBlock` from `replaceTopRightBlock` leaves `bottomLeftBlock` unchanged
when `B` is bipartite. -/
theorem bottomLeftBlock_replaceTopRightBlock {r s i₀ j₀ : ℕ} {hi : i₀ ≤ r} {hj : j₀ ≤ s}
    {B : SimpleGraph (Fin r ⊕ Fin s)} {K₂ : SimpleGraph (Fin i₀ ⊕ Fin (s - j₀))}
    (hbipB : B.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) :
    bottomLeftBlock i₀ j₀ hi hj (replaceTopRightBlock i₀ j₀ hi hj B K₂) =
      bottomLeftBlock i₀ j₀ hi hj B := by
  ext u v; rcases u with i | j <;> rcases v with i' | j'
  · simp only [bottomLeftBlock_adj, Sum.map_inl, not_replaceTopRightBlock_adj_inl_inl,
      not_adj_inl_inl hbipB _ _]
  · simp only [bottomLeftBlock_adj_inl_inr, replaceTopRightBlock_adj_inl_inr]
    rw [dite_eq_right (by omega)]
  · simp only [bottomLeftBlock_adj_inr_inl, replaceTopRightBlock_adj_inr_inl]
    rw [dite_eq_right (by omega), B.adj_comm]
  · simp only [bottomLeftBlock_adj, Sum.map_inr, not_replaceTopRightBlock_adj_inr_inr,
      not_adj_inr_inr hbipB _ _]

/-- Replacing `H₂` with a bipartite graph `K₂` of the same edge count preserves `#edgeFinset`,
raises `firstZagrebIndex` when `H₂.firstZagrebIndex ≤ K₂.firstZagrebIndex`, and preserves
membership in `constrainedBipartiteRightFamily r s l k m` when `k ≤ i₀` and `l ≤ j₀`. -/
theorem replaceTopRightBlock_props {r s l k m i₀ j₀ : ℕ} (hi : i₀ ≤ r) (hj : j₀ ≤ s)
    (hki₀ : k ≤ i₀) (hlj₀ : l ≤ j₀) {B : SimpleGraph (Fin r ⊕ Fin s)} [DecidableRel B.Adj]
    (hbipB : B.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) (hmB : #B.edgeFinset = m)
    (hH₁ : ∀ (i : Fin r) (j : Fin s), i.1 < i₀ → j.1 < j₀ → B.Adj (.inl i) (.inr j))
    (hH₄ : ∀ (i : Fin r) (j : Fin s), i₀ ≤ i.1 → j₀ ≤ j.1 → ¬ B.Adj (.inl i) (.inr j))
    {K₂ : SimpleGraph (Fin i₀ ⊕ Fin (s - j₀))} [DecidableRel K₂.Adj]
    (hbipK : K₂.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hmK : #K₂.edgeFinset = #(topRightBlock i₀ j₀ hi hj B).edgeFinset)
    (hZK : (topRightBlock i₀ j₀ hi hj B).firstZagrebIndex ≤ K₂.firstZagrebIndex) :
    let B' := replaceTopRightBlock i₀ j₀ hi hj B K₂
    B'.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧ #B'.edgeFinset = m ∧
      B.firstZagrebIndex ≤ B'.firstZagrebIndex ∧
      B' ∈ constrainedBipartiteRightFamily r s l k m := by
  intro B'
  have htop := topRightBlock_replaceTopRightBlock (hi := hi) (hj := hj) (B := B) hbipK
  have hbot := bottomLeftBlock_replaceTopRightBlock (hi := hi) (hj := hj) (K₂ := K₂) hbipB
  refine rectSplit_replace_props_aux hi hj hki₀ hlj₀ hbipB
    (isBipartiteWith_replaceTopRightBlock hi hj B K₂) hmB hH₁ hH₄
    (fun i j hi' hj' ↦ by simp [B', hi', show ¬ j₀ ≤ j.1 by omega, hH₁ i j hi' hj'])
    (fun i j hi' hj' ↦ by simp [B', show ¬ i.1 < i₀ by omega, hH₄ i j hi' hj']) ?_ ?_
  · rw [card_edgeFinset_congr_eq htop, card_edgeFinset_congr_eq hbot, hmK]
  · rw [card_edgeFinset_congr_eq htop, card_edgeFinset_congr_eq hbot,
      firstZagrebIndex_congr_eq htop, firstZagrebIndex_congr_eq hbot, hmK]; linarith

/-- Bipartite graph obtained from `B : SimpleGraph (Fin r ⊕ Fin s)` by replacing the bottom-left
block $[i_0, r) \times [0, j_0)$ with `K₃ : SimpleGraph (Fin (r - i₀) ⊕ Fin j₀)`. -/
def replaceBottomLeftBlock {r s : ℕ} (i₀ j₀ : ℕ) (_hi : i₀ ≤ r) (_hj : j₀ ≤ s)
    (B : SimpleGraph (Fin r ⊕ Fin s)) (K₃ : SimpleGraph (Fin (r - i₀) ⊕ Fin j₀)) :
    SimpleGraph (Fin r ⊕ Fin s) :=
  SimpleGraph.fromRel fun u v ↦ match u, v with
    | .inl i, .inr j => if hi' : i₀ ≤ i.1 then if hj' : j.1 < j₀ then
        K₃.Adj (.inl ⟨i.1 - i₀, by have := i.isLt; omega⟩) (.inr ⟨j.1, hj'⟩)
      else B.Adj (.inl i) (.inr j) else B.Adj (.inl i) (.inr j)
    | _, _ => False

/-- Definitional unfolding of `replaceBottomLeftBlock`. -/
theorem replaceBottomLeftBlock_def {r s : ℕ} (i₀ j₀ : ℕ) (hi : i₀ ≤ r) (hj : j₀ ≤ s)
    (B : SimpleGraph (Fin r ⊕ Fin s)) (K₃ : SimpleGraph (Fin (r - i₀) ⊕ Fin j₀)) :
    replaceBottomLeftBlock i₀ j₀ hi hj B K₃ = SimpleGraph.fromRel fun u v ↦ match u, v with
      | .inl i, .inr j => if hi' : i₀ ≤ i.1 then if hj' : j.1 < j₀ then
          K₃.Adj (.inl ⟨i.1 - i₀, by have := i.isLt; omega⟩) (.inr ⟨j.1, hj'⟩)
        else B.Adj (.inl i) (.inr j) else B.Adj (.inl i) (.inr j)
      | _, _ => False := by rfl

/-- Left-to-right adjacency characterization of `replaceBottomLeftBlock`. -/
@[simp, grind =] theorem replaceBottomLeftBlock_adj_inl_inr {r s i₀ j₀ : ℕ} {hi : i₀ ≤ r}
    {hj : j₀ ≤ s} {B : SimpleGraph (Fin r ⊕ Fin s)}
    {K₃ : SimpleGraph (Fin (r - i₀) ⊕ Fin j₀)} {i : Fin r} {j : Fin s} :
    (replaceBottomLeftBlock i₀ j₀ hi hj B K₃).Adj (.inl i) (.inr j) ↔
      if hi' : i₀ ≤ i.1 then if hj' : j.1 < j₀ then
          K₃.Adj (.inl ⟨i.1 - i₀, by have := i.isLt; omega⟩) (.inr ⟨j.1, hj'⟩)
        else B.Adj (.inl i) (.inr j) else B.Adj (.inl i) (.inr j) := by
  rw [replaceBottomLeftBlock_def]; simp

/-- Right-to-left adjacency characterization of `replaceBottomLeftBlock`. -/
@[simp, grind =] theorem replaceBottomLeftBlock_adj_inr_inl {r s i₀ j₀ : ℕ} {hi : i₀ ≤ r}
    {hj : j₀ ≤ s} {B : SimpleGraph (Fin r ⊕ Fin s)}
    {K₃ : SimpleGraph (Fin (r - i₀) ⊕ Fin j₀)} {i : Fin r} {j : Fin s} :
    (replaceBottomLeftBlock i₀ j₀ hi hj B K₃).Adj (.inr j) (.inl i) ↔
      if hi' : i₀ ≤ i.1 then if hj' : j.1 < j₀ then
          K₃.Adj (.inl ⟨i.1 - i₀, by have := i.isLt; omega⟩) (.inr ⟨j.1, hj'⟩)
        else B.Adj (.inl i) (.inr j) else B.Adj (.inl i) (.inr j) := by
  rw [replaceBottomLeftBlock_def]; simp

/-- No two left vertices are adjacent in `replaceBottomLeftBlock`. -/
@[simp] theorem not_replaceBottomLeftBlock_adj_inl_inl {r s i₀ j₀ : ℕ} {hi : i₀ ≤ r}
    {hj : j₀ ≤ s} {B : SimpleGraph (Fin r ⊕ Fin s)}
    {K₃ : SimpleGraph (Fin (r - i₀) ⊕ Fin j₀)} {i₁ i₂ : Fin r} :
    ¬ (replaceBottomLeftBlock i₀ j₀ hi hj B K₃).Adj (.inl i₁) (.inl i₂) := by
  rw [replaceBottomLeftBlock_def]; simp

/-- No two right vertices are adjacent in `replaceBottomLeftBlock`. -/
@[simp] theorem not_replaceBottomLeftBlock_adj_inr_inr {r s i₀ j₀ : ℕ} {hi : i₀ ≤ r}
    {hj : j₀ ≤ s} {B : SimpleGraph (Fin r ⊕ Fin s)}
    {K₃ : SimpleGraph (Fin (r - i₀) ⊕ Fin j₀)} {j₁ j₂ : Fin s} :
    ¬ (replaceBottomLeftBlock i₀ j₀ hi hj B K₃).Adj (.inr j₁) (.inr j₂) := by
  rw [replaceBottomLeftBlock_def]; simp

instance instDecidableRelReplaceBottomLeftBlockAdj {r s : ℕ} (i₀ j₀ : ℕ) (hi : i₀ ≤ r)
    (hj : j₀ ≤ s) (B : SimpleGraph (Fin r ⊕ Fin s)) [DecidableRel B.Adj]
    (K₃ : SimpleGraph (Fin (r - i₀) ⊕ Fin j₀)) [DecidableRel K₃.Adj] :
    DecidableRel (replaceBottomLeftBlock i₀ j₀ hi hj B K₃).Adj
  | .inl _, .inl _ => isFalse not_replaceBottomLeftBlock_adj_inl_inl
  | .inl _, .inr _ => decidable_of_iff _ replaceBottomLeftBlock_adj_inl_inr.symm
  | .inr _, .inl _ => decidable_of_iff _ replaceBottomLeftBlock_adj_inr_inl.symm
  | .inr _, .inr _ => isFalse not_replaceBottomLeftBlock_adj_inr_inr

/-- `replaceBottomLeftBlock` is bipartite across `Sum.inl` and `Sum.inr`. -/
theorem isBipartiteWith_replaceBottomLeftBlock {r s i₀ j₀ : ℕ} (hi : i₀ ≤ r) (hj : j₀ ≤ s)
    (B : SimpleGraph (Fin r ⊕ Fin s)) (K₃ : SimpleGraph (Fin (r - i₀) ⊕ Fin j₀)) :
    (replaceBottomLeftBlock i₀ j₀ hi hj B K₃).IsBipartiteWith
      (Set.range Sum.inl) (Set.range Sum.inr) :=
  isBipartiteWith_of_no_same_side (fun _ _ ↦ not_replaceBottomLeftBlock_adj_inl_inl)
    (fun _ _ ↦ not_replaceBottomLeftBlock_adj_inr_inr)

/-- Extracting `bottomLeftBlock` from `replaceBottomLeftBlock` recovers `K₃` when `K₃` is
bipartite. -/
theorem bottomLeftBlock_replaceBottomLeftBlock {r s i₀ j₀ : ℕ} {hi : i₀ ≤ r} {hj : j₀ ≤ s}
    {B : SimpleGraph (Fin r ⊕ Fin s)} {K₃ : SimpleGraph (Fin (r - i₀) ⊕ Fin j₀)}
    (hbipK : K₃.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) :
    bottomLeftBlock i₀ j₀ hi hj (replaceBottomLeftBlock i₀ j₀ hi hj B K₃) = K₃ := by
  ext u v; rcases u with i | j <;> rcases v with i' | j'
  · simp only [bottomLeftBlock_adj, Sum.map_inl, not_replaceBottomLeftBlock_adj_inl_inl,
      not_adj_inl_inl hbipK i i']
  · simp only [bottomLeftBlock_adj_inl_inr, replaceBottomLeftBlock_adj_inl_inr,
      Nat.le_add_right, ↓reduceDIte, Fin.val_castLE, j'.isLt, Nat.add_sub_cancel_left]
  · simp only [bottomLeftBlock_adj_inr_inl, replaceBottomLeftBlock_adj_inr_inl,
      Nat.le_add_right, ↓reduceDIte, Fin.val_castLE, j.isLt, Nat.add_sub_cancel_left, Fin.eta]
    exact K₃.adj_comm _ _
  · simp only [bottomLeftBlock_adj, Sum.map_inr, not_replaceBottomLeftBlock_adj_inr_inr,
      not_adj_inr_inr hbipK j j']

/-- Extracting `topRightBlock` from `replaceBottomLeftBlock` leaves `topRightBlock` unchanged
when `B` is bipartite. -/
theorem topRightBlock_replaceBottomLeftBlock {r s i₀ j₀ : ℕ} {hi : i₀ ≤ r} {hj : j₀ ≤ s}
    {B : SimpleGraph (Fin r ⊕ Fin s)} {K₃ : SimpleGraph (Fin (r - i₀) ⊕ Fin j₀)}
    (hbipB : B.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) :
    topRightBlock i₀ j₀ hi hj (replaceBottomLeftBlock i₀ j₀ hi hj B K₃) =
      topRightBlock i₀ j₀ hi hj B := by
  ext u v; rcases u with i | j <;> rcases v with i' | j'
  · simp only [topRightBlock_adj, Sum.map_inl, not_replaceBottomLeftBlock_adj_inl_inl,
      not_adj_inl_inl hbipB _ _]
  · simp only [topRightBlock_adj_inl_inr, replaceBottomLeftBlock_adj_inl_inr]
    rw [dite_eq_right (by simp only [Fin.val_castLE]; omega)]
  · simp only [topRightBlock_adj_inr_inl, replaceBottomLeftBlock_adj_inr_inl]
    rw [dite_eq_right (by simp only [Fin.val_castLE]; omega), B.adj_comm]
  · simp only [topRightBlock_adj, Sum.map_inr, not_replaceBottomLeftBlock_adj_inr_inr,
      not_adj_inr_inr hbipB _ _]

/-- Replacing `H₃` with a bipartite graph `K₃` of the same edge count preserves `#edgeFinset`,
raises `firstZagrebIndex` when `H₃.firstZagrebIndex ≤ K₃.firstZagrebIndex`, and preserves
membership in `constrainedBipartiteRightFamily r s l k m` when `k ≤ i₀` and `l ≤ j₀`. -/
theorem replaceBottomLeftBlock_props {r s l k m i₀ j₀ : ℕ} (hi : i₀ ≤ r) (hj : j₀ ≤ s)
    (hki₀ : k ≤ i₀) (hlj₀ : l ≤ j₀) {B : SimpleGraph (Fin r ⊕ Fin s)} [DecidableRel B.Adj]
    (hbipB : B.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) (hmB : #B.edgeFinset = m)
    (hH₁ : ∀ (i : Fin r) (j : Fin s), i.1 < i₀ → j.1 < j₀ → B.Adj (.inl i) (.inr j))
    (hH₄ : ∀ (i : Fin r) (j : Fin s), i₀ ≤ i.1 → j₀ ≤ j.1 → ¬ B.Adj (.inl i) (.inr j))
    {K₃ : SimpleGraph (Fin (r - i₀) ⊕ Fin j₀)} [DecidableRel K₃.Adj]
    (hbipK : K₃.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hmK : #K₃.edgeFinset = #(bottomLeftBlock i₀ j₀ hi hj B).edgeFinset)
    (hZK : (bottomLeftBlock i₀ j₀ hi hj B).firstZagrebIndex ≤ K₃.firstZagrebIndex) :
    let B' := replaceBottomLeftBlock i₀ j₀ hi hj B K₃
    B'.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧ #B'.edgeFinset = m ∧
      B.firstZagrebIndex ≤ B'.firstZagrebIndex ∧
      B' ∈ constrainedBipartiteRightFamily r s l k m := by
  intro B'
  have htop := topRightBlock_replaceBottomLeftBlock (hi := hi) (hj := hj) (K₃ := K₃) hbipB
  have hbot := bottomLeftBlock_replaceBottomLeftBlock (hi := hi) (hj := hj) (B := B) hbipK
  refine rectSplit_replace_props_aux hi hj hki₀ hlj₀ hbipB
    (isBipartiteWith_replaceBottomLeftBlock hi hj B K₃) hmB hH₁ hH₄
    (fun i j hi' hj' ↦ by simp [B', show ¬ i₀ ≤ i.1 by omega, hH₁ i j hi' hj'])
    (fun i j hi' hj' ↦ by simp [B', hi', show ¬ j.1 < j₀ by omega, hH₄ i j hi' hj']) ?_ ?_
  · rw [card_edgeFinset_congr_eq htop, card_edgeFinset_congr_eq hbot, hmK]
  · rw [card_edgeFinset_congr_eq htop, card_edgeFinset_congr_eq hbot,
      firstZagrebIndex_congr_eq htop, firstZagrebIndex_congr_eq hbot, hmK]; linarith

/-! ### 4. Cross-Edge Upper Bound and Maximal Rectangle Decomposition -/

private lemma isFerrersRightExtremal_congr_dec {r s cardR minDegR m : ℕ}
    {B : SimpleGraph (Fin r ⊕ Fin s)} (d₁ d₂ : DecidableRel B.Adj) :
    @IsFerrersRightExtremal r s cardR minDegR m B d₁ ↔
      @IsFerrersRightExtremal r s cardR minDegR m B d₂ := by
  cases Subsingleton.elim d₁ d₂; rfl

private lemma degree_splitAssembleRight_ge {n c : ℕ} (hc : c ≤ n)
    {H : SimpleGraph (Fin c ⊕ Fin (n - c))} [DecidableRel H.Adj]
    (hl : ∀ j₁ j₂ : Fin c, ¬ H.Adj (.inl j₁) (.inl j₂))
    (hr : ∀ i₁ i₂ : Fin (n - c), ¬ H.Adj (.inr i₁) (.inr i₂)) (j : Fin (n - c)) :
    (splitAssembleRight c hc H).degree ⟨c + j.1, by have := j.isLt; omega⟩ =
      H.degree (.inr j) := by
  rw [degree_split_ge_right hc (isIndepSet_splitAssembleRight c hc H) j]
  exact degree_congr_eq (splitCrossBipartiteRight_splitAssembleRight c hc hl hr) (.inr j)

private lemma k_le_omegaThreshold {n m l k : ℕ} (hl : l ≤ n) (hl_pos : 0 < l)
    {G : SimpleGraph (Fin n)} (hG : IsCleanShiftedSplit n m l k G) :
    k ≤ omegaThreshold n l G := by
  classical
  let ω := omegaThreshold n l G
  have hω_le := omegaThreshold_le n l G
  let u₀ : Fin n := ⟨n - l, by omega⟩
  have hu₀ : u₀ ∈ Finset.univ.filter fun u : Fin n ↦ n - l ≤ u.1 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [u₀]; exact le_rfl⟩
  have hk_deg := (isOrderedConstrained_iff_degree.mp hG.isOrderedConstrained).2.2.1 u₀ hu₀
  have hsub : G.neighborFinset u₀ ⊆ Finset.univ.filter fun v : Fin n ↦ v.1 < ω := fun v hv ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      by_contra hge_v
      exact hG.not_adj_of_ge (by dsimp [u₀]; exact hω_le) (by omega)
        ((G.mem_neighborFinset u₀ v).mp hv)⟩
  exact hk_deg.trans <| (G.card_neighborFinset_eq_degree u₀ ▸ Finset.card_le_card hsub).trans_eq
    (card_fin_lt_aux (hω_le.trans (Nat.sub_le n l)))

private lemma splitCrossBipartiteRight_mem_extremal {n m l k : ℕ} (hl : l ≤ n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : IsCleanShiftedSplit n m l k G) :
    (omegaThreshold n l G).choose 2 ≤ m ∧
      splitCrossBipartiteRight (omegaThreshold n l G)
        ((omegaThreshold_le n l G).trans (Nat.sub_le n l)) G ∈
        extremalBipartiteRightFamily (omegaThreshold n l G) (n - omegaThreshold n l G) l k
          (m - (omegaThreshold n l G).choose 2) ∧
      ∀ (B : SimpleGraph (Fin (omegaThreshold n l G) ⊕ Fin (n - omegaThreshold n l G)))
        [DecidableRel B.Adj],
        B ∈ extremalBipartiteRightFamily (omegaThreshold n l G) (n - omegaThreshold n l G) l k
          (m - (omegaThreshold n l G).choose 2) →
        B.firstZagrebIndex =
          (splitCrossBipartiteRight (omegaThreshold n l G)
            ((omegaThreshold_le n l G).trans (Nat.sub_le n l)) G).firstZagrebIndex := by
  classical
  let ω := omegaThreshold n l G
  have hω_le := omegaThreshold_le n l G
  have hω_n : ω ≤ n := hω_le.trans (Nat.sub_le n l)
  let B₂ := splitCrossBipartiteRight ω hω_n G
  have hmG : #G.edgeFinset = m := (mem_constrainedGraphFamily_iff_degree.mp
    (mem_extremalGraphFamily_iff.mp hG.mem_extremalGraphFamily).1).1
  have hedges : m = ω.choose 2 + #B₂.edgeFinset :=
    hmG ▸ card_edgeFinset_eq_choose_two_add_splitCrossBipartiteRight hω_n
      hG.isClique_prefix hG.isIndepSet_suffix
  have hchoose_le : ω.choose 2 ≤ m := by omega
  have hB₂_edge : #B₂.edgeFinset = m - ω.choose 2 := by omega
  let J : Finset (Fin (n - ω)) :=
    Finset.univ.filter fun j : Fin (n - ω) ↦ n - l - ω ≤ j.1 ∧ j.1 < n - ω
  have hJ_card : #J = l := by
    dsimp only [J]; rw [card_fin_Ico_aux (by omega : n - l - ω ≤ n - ω) le_rfl]; omega
  have hB₂_mem : B₂ ∈ constrainedBipartiteRightFamily ω (n - ω) l k (m - ω.choose 2) := by
    refine mem_constrainedBipartiteRightFamily_iff_degree.mpr
      ⟨isBipartiteWith_splitCrossBipartiteRight ω hω_n G, hB₂_edge, J, hJ_card, fun j hj ↦ ?_⟩
    have hj_ge : n - l - ω ≤ j.1 := (Finset.mem_filter.mp hj).2.1
    have hu_I : (⟨ω + j.1, by have := j.isLt; omega⟩ : Fin n) ∈
        Finset.univ.filter fun x : Fin n ↦ n - l ≤ x.1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
    have hdeg := (isOrderedConstrained_iff_degree.mp hG.isOrderedConstrained).2.2.1 _ hu_I
    rwa [degree_split_ge_right hω_n hG.isIndepSet_suffix j] at hdeg
  have hle_B₂ : ∀ (H : SimpleGraph (Fin ω ⊕ Fin (n - ω))) [DecidableRel H.Adj],
      H ∈ constrainedBipartiteRightFamily ω (n - ω) l k (m - ω.choose 2) →
      H.firstZagrebIndex ≤ B₂.firstZagrebIndex := by
    intro H _ hH
    rcases mem_constrainedBipartiteRightFamily_iff_degree.mp hH with
      ⟨hbipH, hmH, JH, hJH_c, hJH_d⟩
    have hlH : ∀ a b : Fin ω, ¬ H.Adj (.inl a) (.inl b) := fun _ _ ↦ not_adj_inl_inl hbipH _ _
    have hrH : ∀ a b : Fin (n - ω), ¬ H.Adj (.inr a) (.inr b) :=
      fun _ _ ↦ not_adj_inr_inr hbipH _ _
    have hZ_GH := firstZagrebIndex_le_of_mem_extremalGraphFamily hG.mem_extremalGraphFamily
      (mem_constrainedGraphFamily_splitAssembleRight hω_n hlH hrH (by omega) hJH_c hJH_d)
    rw [firstZagrebIndex_splitAssembleRight ω hω_n hlH hrH,
      firstZagrebIndex_eq_splitCrossBipartiteRight hω_n hG.isClique_prefix hG.isIndepSet_suffix]
      at hZ_GH
    have hedgesR : (#G.edgeFinset : ℝ) - (ω.choose 2 : ℝ) = (#H.edgeFinset : ℝ) := by
      rw [hmG, hmH, Nat.cast_sub hchoose_le]
    rw [hedgesR] at hZ_GH; linarith
  obtain ⟨E, hE⟩ := extremalBipartiteRightFamily_nonempty ⟨B₂, hB₂_mem⟩
  let _ := Classical.decRel E.Adj
  have hB₂_ext : B₂ ∈ extremalBipartiteRightFamily ω (n - ω) l k (m - ω.choose 2) :=
    mem_extremalBipartiteRightFamily_of_ge hE hB₂_mem
      (hle_B₂ E (mem_extremalBipartiteRightFamily_iff.mp hE).1)
  refine ⟨hchoose_le, hB₂_ext, fun B _ hB ↦ ?_⟩
  have := hle_B₂ B (mem_extremalBipartiteRightFamily_iff.mp hB).1
  have := firstZagrebIndex_le_maxConstrainedBipartiteRightZagreb hB₂_mem
  have := (mem_extremalBipartiteRightFamily_iff.mp hB).2; linarith

private lemma false_of_exists_extra_full_col {n m l k : ℕ} (hl : l ≤ n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : IsCleanShiftedSplit n m l k G)
    (hω_max : ∀ H : SimpleGraph (Fin n),
      IsCleanShiftedSplit n m l k H → omegaThreshold n l H ≤ omegaThreshold n l G)
    (hchoose_le : (omegaThreshold n l G).choose 2 ≤ m)
    {H : SimpleGraph (Fin (omegaThreshold n l G) ⊕ Fin (n - omegaThreshold n l G))}
    [DecidableRel H.Adj]
    (hbipH : H.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hmH : #H.edgeFinset = m - (omegaThreshold n l G).choose 2)
    (hZH : (splitCrossBipartiteRight (omegaThreshold n l G)
      ((omegaThreshold_le n l G).trans (Nat.sub_le n l)) G).firstZagrebIndex ≤
        H.firstZagrebIndex)
    {J : Finset (Fin (n - omegaThreshold n l G))} (hJc : #J = l)
    (hJd : ∀ j ∈ J, k ≤ H.degree (.inr j))
    {j₀ : Fin (n - omegaThreshold n l G)} (hj₀_not : j₀ ∉ J)
    (hj₀_deg : H.degree (.inr j₀) = omegaThreshold n l G) : False := by
  let ω := omegaThreshold n l G
  have hω_le := omegaThreshold_le n l G
  have hω_n : ω ≤ n := hω_le.trans (Nat.sub_le n l)
  have hmH' : #H.edgeFinset = m - ω.choose 2 := hmH
  have hchoose_le' : ω.choose 2 ≤ m := hchoose_le
  have hlH : ∀ a b : Fin ω, ¬ H.Adj (.inl a) (.inl b) := fun _ _ ↦ not_adj_inl_inl hbipH _ _
  have hrH : ∀ a b : Fin (n - ω), ¬ H.Adj (.inr a) (.inr b) :=
    fun _ _ ↦ not_adj_inr_inr hbipH _ _
  have hmG : #G.edgeFinset = m := (mem_constrainedGraphFamily_iff_degree.mp
    (mem_extremalGraphFamily_iff.mp hG.mem_extremalGraphFamily).1).1
  have hZ : G.firstZagrebIndex ≤ (splitAssembleRight ω hω_n H).firstZagrebIndex := by
    rw [firstZagrebIndex_eq_splitCrossBipartiteRight hω_n hG.isClique_prefix hG.isIndepSet_suffix,
      firstZagrebIndex_splitAssembleRight ω hω_n hlH hrH]
    have hedgesR : (#G.edgeFinset : ℝ) - (ω.choose 2 : ℝ) = (#H.edgeFinset : ℝ) := by
      rw [hmG, hmH', Nat.cast_sub hchoose_le']
    rw [hedgesR]; linarith [hZH]
  let Gstar := splitAssembleRight ω hω_n H
  let I₀ : Finset (Fin n) := J.map (leftShiftEmb hω_n)
  have hI₀_sub : ∀ u ∈ I₀, ω ≤ u.1 := fun u hu ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hu; simp [val_leftShiftEmb]
  have hI₀_deg : ∀ u ∈ I₀, k ≤ Gstar.degree u := fun u hu ↦ by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hu
    rw [show leftShiftEmb hω_n j = ⟨ω + j.1, by have := j.isLt; omega⟩ from rfl,
      degree_splitAssembleRight_ge hω_n hlH hrH j]
    exact hJd j hj
  obtain ⟨G', _, hG'_clean, hω_eq, _⟩ := exists_cleanShiftedSplit_of_split hl hω_le
    (mem_extremalGraphFamily_of_le hG.mem_extremalGraphFamily
      (mem_constrainedGraphFamily_splitAssembleRight hω_n hlH hrH (by omega) hJc hJd) hZ)
    (isClique_splitAssembleRight ω hω_n H) (isIndepSet_splitAssembleRight ω hω_n H)
    hI₀_sub ((Finset.card_map _).trans hJc) hI₀_deg
  let w₀ : Fin n := leftShiftEmb hω_n j₀
  have hw₀_W : w₀ ∈ (Finset.univ.filter fun x : Fin n ↦ ω ≤ x.1) \ I₀ := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by simp [w₀, val_leftShiftEmb]⟩, fun hmem' ↦ ?_⟩
    obtain ⟨j, hj, heq⟩ := Finset.mem_map.mp hmem'
    exact hj₀_not ((leftShiftEmb hω_n).injective heq ▸ hj)
  have hhex : ∃ w ∈ (Finset.univ.filter fun x : Fin n ↦ ω ≤ x.1) \ I₀, Gstar.degree w = ω :=
    ⟨w₀, hw₀_W, by
      rw [show w₀ = ⟨ω + j₀.1, by have := j₀.isLt; omega⟩ from rfl,
        degree_splitAssembleRight_ge hω_n hlH hrH j₀]; exact hj₀_deg⟩
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hhex h] at hω_eq
  have := hω_max G' hG'_clean; omega

/-- For any clean shifted split extremal graph `G` with positive `ω₂ := omegaThreshold n l G`
satisfying `n ≤ 2 * ω₂` and maximal `ω₂` among all `IsCleanShiftedSplit n m l k H`, the cross
bipartite graph `B₂ := splitCrossBipartiteRight ω₂ _ G` satisfies `|E(B₂)| < (l + 1) * ω₂`. -/
theorem card_edgeFinset_splitCrossBipartiteRight_lt {n m l k : ℕ} (hl : l ≤ n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : IsCleanShiftedSplit n m l k G)
    (hω_pos : 0 < omegaThreshold n l G) (hn2 : n ≤ 2 * omegaThreshold n l G)
    (hω_max : ∀ H : SimpleGraph (Fin n),
      IsCleanShiftedSplit n m l k H → omegaThreshold n l H ≤ omegaThreshold n l G) :
    #(splitCrossBipartiteRight (omegaThreshold n l G)
      ((omegaThreshold_le n l G).trans (Nat.sub_le n l)) G).edgeFinset <
      (l + 1) * omegaThreshold n l G := by
  let ω := omegaThreshold n l G
  have hω_pos' : 0 < ω := hω_pos
  have hn2' : n ≤ 2 * ω := hn2
  have hω_n : ω ≤ n := (omegaThreshold_le n l G).trans (Nat.sub_le n l)
  let B₂ := splitCrossBipartiteRight ω hω_n G
  obtain ⟨hchoose_le, hB₂_ext, _⟩ := splitCrossBipartiteRight_mem_extremal hl hG
  have hmB₂ := (mem_constrainedBipartiteRightFamily_iff_degree.mp
    (mem_extremalBipartiteRightFamily_iff.mp hB₂_ext).1).2.1
  by_contra! hge
  have hbip₂ := isBipartiteWith_splitCrossBipartiteRight ω hω_n G
  have hm_ub : #B₂.edgeFinset ≤ ω * (n - ω) := card_edgeFinset_le_mul hbip₂
  have hl1_le : l + 1 ≤ n - ω := by
    rw [mul_comm ω (n - ω)] at hm_ub; exact Nat.le_of_mul_le_mul_right (hge.trans hm_ub) hω_pos'
  let K := bipartiteQuasiStar ω (n - ω) #B₂.edgeFinset
  have hK_deg : ∀ j : Fin (n - ω), j.1 < l + 1 → K.degree (.inr j) = ω := fun j hj ↦ by
    have hdiv : l + 1 ≤ #B₂.edgeFinset / ω := (Nat.le_div_iff_mul_le hω_pos').mpr hge
    rw [degree_bipartiteQuasiStar_inr hω_pos' j, ite_eq_left_iff.mpr (by omega)]
  let J_K : Finset (Fin (n - ω)) := Finset.univ.filter fun j ↦ j.1 < l
  have hJ_K_deg : ∀ j ∈ J_K, k ≤ K.degree (.inr j) := fun j hj ↦ by
    have hj_lt : j.1 < l := (Finset.mem_filter.mp hj).2
    rw [hK_deg j (hj_lt.trans (Nat.lt_succ_self l))]
    exact k_le_omegaThreshold hl (Nat.zero_lt_of_lt hj_lt) hG
  let j₀ : Fin (n - ω) := ⟨l, by omega⟩
  exact false_of_exists_extra_full_col hl hG hω_max hchoose_le
    (isBipartiteWith_bipartiteQuasiStar ω (n - ω) #B₂.edgeFinset)
    ((card_edgeFinset_bipartiteQuasiStar hm_ub).trans hmB₂)
    (firstZagrebIndex_le_bipartiteQuasiStar hbip₂ (by omega : n - ω ≤ ω) rfl)
    (card_fin_lt_aux (by omega : l ≤ n - ω)) hJ_K_deg
    (fun h ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and, j₀,
      lt_self_iff_false] at h)
    (hK_deg j₀ (by dsimp [j₀]; omega))

/-- Maximal-rectangle 4-block decomposition (`Section 5 Case 2`) for a clean shifted split
extremal graph `G` maximizing `ω₂ := omegaThreshold n l G` with `n ≤ 2 * ω₂`, `1 ≤ k ≤ l`,
and `n - ω₂ - l ≤ k`: yields a Ferrers extremal graph `B_star` with the same first Zagreb index
as `splitCrossBipartiteRight ω₂ _ G` and a cut `(i₀, j₀)` satisfying `k ≤ i₀`, `l ≤ j₀`,
complete `H₁`, empty `H₄`, `#H₂ ≤ i₀ - 1`, `#H₃ ≤ j₀ - 1` when `ω₂ - i₀ ≤ j₀`, `#H₃ ≤ ω₂ - i₀ - 1`
when `j₀ < ω₂ - i₀` and `l + 1 ≤ j₀`, and `|E(B₂)| < (l + 1) * ω₂`. -/
theorem exists_maximal_rect_decomposition {n m l k : ℕ} (hl : l ≤ n) (hk1 : 1 ≤ k) (hkl : k ≤ l)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : IsCleanShiftedSplit n m l k G)
    (hω_max : ∀ H : SimpleGraph (Fin n),
      IsCleanShiftedSplit n m l k H → omegaThreshold n l H ≤ omegaThreshold n l G)
    (hn2 : n ≤ 2 * omegaThreshold n l G)
    (hn_l_k : n - omegaThreshold n l G - l ≤ k) :
    ∃ (B_star : SimpleGraph (Fin (omegaThreshold n l G) ⊕ Fin (n - omegaThreshold n l G)))
      (_ : DecidableRel B_star.Adj) (i₀ j₀ : ℕ)
      (hi₀ : i₀ ≤ omegaThreshold n l G) (hj₀ : j₀ ≤ n - omegaThreshold n l G),
      IsFerrersRightExtremal (omegaThreshold n l G) (n - omegaThreshold n l G) l k
        (m - (omegaThreshold n l G).choose 2) B_star ∧
      B_star.firstZagrebIndex =
        (splitCrossBipartiteRight (omegaThreshold n l G)
          ((omegaThreshold_le n l G).trans (Nat.sub_le n l)) G).firstZagrebIndex ∧
      k ≤ i₀ ∧
      l ≤ j₀ ∧
      (∀ (i : Fin (omegaThreshold n l G)) (j : Fin (n - omegaThreshold n l G)),
        i.1 < i₀ → j.1 < j₀ → B_star.Adj (.inl i) (.inr j)) ∧
      (∀ (i : Fin (omegaThreshold n l G)) (j : Fin (n - omegaThreshold n l G)),
        i₀ ≤ i.1 → j₀ ≤ j.1 → ¬ B_star.Adj (.inl i) (.inr j)) ∧
      #(topRightBlock i₀ j₀ hi₀ hj₀ B_star).edgeFinset ≤ i₀ - 1 ∧
      (omegaThreshold n l G - i₀ ≤ j₀ →
        #(bottomLeftBlock i₀ j₀ hi₀ hj₀ B_star).edgeFinset ≤ j₀ - 1) ∧
      (j₀ < omegaThreshold n l G - i₀ → l + 1 ≤ j₀ →
        #(bottomLeftBlock i₀ j₀ hi₀ hj₀ B_star).edgeFinset ≤ omegaThreshold n l G - i₀ - 1) ∧
      #(splitCrossBipartiteRight (omegaThreshold n l G)
        ((omegaThreshold_le n l G).trans (Nat.sub_le n l)) G).edgeFinset <
        (l + 1) * omegaThreshold n l G := by
  classical
  let ω := omegaThreshold n l G
  have hω_le := omegaThreshold_le n l G
  have hω_n : ω ≤ n := hω_le.trans (Nat.sub_le n l)
  have hn2' : n ≤ 2 * ω := hn2
  have hn_l_k' : n - ω - l ≤ k := hn_l_k
  let B₂ := splitCrossBipartiteRight ω hω_n G
  obtain ⟨hchoose_le, hB₂_ext, hB_Zeq⟩ := splitCrossBipartiteRight_mem_extremal hl hG
  have hkω : k ≤ ω := k_le_omegaThreshold hl (by omega) hG
  have hω_pos : 0 < ω := by omega
  have hlnω : l ≤ n - ω := by omega
  let m_B := m - ω.choose 2
  let P : Finset (ℕ × ℕ) := (Finset.Icc k ω ×ˢ Finset.Icc l (n - ω)).filter fun p ↦
    ∃ (B : SimpleGraph (Fin ω ⊕ Fin (n - ω))),
      @IsFerrersRightExtremal ω (n - ω) l k m_B B (Classical.decRel B.Adj) ∧
      ∀ (i : Fin ω) (j : Fin (n - ω)), i.1 < p.1 → j.1 < p.2 → B.Adj (.inl i) (.inr j)
  have hPne : P.Nonempty := by
    obtain ⟨B₀, instB₀, hFerr₀, _⟩ :=
      exists_ferrersRightExtremal_of_mem (mem_extremalBipartiteRightFamily_iff.mp hB₂_ext).1
    refine ⟨(k, l), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨le_rfl, hkω⟩, Finset.mem_Icc.mpr ⟨le_rfl, hlnω⟩⟩, B₀,
      (isFerrersRightExtremal_congr_dec (Classical.decRel B₀.Adj) instB₀).mpr hFerr₀,
      fun i j hi hj ↦ hFerr₀.complete_prefix_rect hi hj⟩⟩
  obtain ⟨⟨i₀, j₀⟩, hp₀_mem, hp₀_max⟩ := Finset.exists_max_image P (fun p ↦ p.1 + p.2) hPne
  dsimp only at hp₀_max
  obtain ⟨hp₀_box, B_star, hFerr, hH₁⟩ := Finset.mem_filter.mp hp₀_mem
  obtain ⟨hki₀, hi₀⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp hp₀_box).1
  obtain ⟨hlj₀, hj₀⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp hp₀_box).2
  dsimp only at hki₀ hi₀ hlj₀ hj₀ hH₁
  let _ := Classical.decRel B_star.Adj
  have hB_star_Z : B_star.firstZagrebIndex = B₂.firstZagrebIndex :=
    hB_Zeq B_star hFerr.mem_extremal
  have hH₄ : ∀ (i : Fin ω) (j : Fin (n - ω)), i₀ ≤ i.1 → j₀ ≤ j.1 →
      ¬ B_star.Adj (.inl i) (.inr j) := fun i j hi hj hadj ↦ by
    have hmem' : (i₀, j₀ + 1) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hki₀, hi₀⟩,
        Finset.mem_Icc.mpr ⟨by omega, by have := j.isLt; omega⟩⟩,
      B_star, hFerr, fun i' j' hi' hj' ↦ by
        rw [hFerr.adj_iff_lt_degree_inr i' j']
        have hdeg_le : B_star.degree (.inr j) ≤ B_star.degree (.inr j') :=
          hFerr.antitone_inr (Fin.le_def.mpr (by omega : j'.1 ≤ j.1))
        have hi_lt := (hFerr.adj_iff_lt_degree_inr i j).mp hadj; omega⟩
    have hmax := hp₀_max (i₀, j₀ + 1) hmem'; dsimp only at hmax; omega
  have hH₂_le : #(topRightBlock i₀ j₀ hi₀ hj₀ B_star).edgeFinset ≤ i₀ - 1 := by
    by_contra! hgt
    let H₂ := topRightBlock i₀ j₀ hi₀ hj₀ B_star
    have hgt' : i₀ - 1 < #H₂.edgeFinset := hgt
    have hbip₂ := isBipartiteWith_topRightBlock (hi := hi₀) (hj := hj₀) hFerr.isBipartiteWith
    have hm₂_ub : #H₂.edgeFinset ≤ i₀ * (n - ω - j₀) := card_edgeFinset_le_mul hbip₂
    have hj₁_le : j₀ + 1 ≤ n - ω := by
      by_contra hlt
      have hmul0 : i₀ * (n - ω - j₀) = 0 := by rw [show n - ω - j₀ = 0 by omega, mul_zero]
      omega
    let K₂ := bipartiteQuasiStar i₀ (n - ω - j₀) #H₂.edgeFinset
    obtain ⟨hbip_hat, _, hZ_hat, hmem_hat⟩ := replaceTopRightBlock_props hi₀ hj₀ hki₀ hlj₀
      hFerr.isBipartiteWith hFerr.card_edgeFinset hH₁ hH₄
      (isBipartiteWith_bipartiteQuasiStar i₀ (n - ω - j₀) #H₂.edgeFinset)
      (card_edgeFinset_bipartiteQuasiStar hm₂_ub)
      (firstZagrebIndex_le_bipartiteQuasiStar hbip₂ (by omega : n - ω - j₀ ≤ i₀) rfl)
    let B_hat := replaceTopRightBlock i₀ j₀ hi₀ hj₀ B_star K₂
    let S : Finset (Fin (n - ω)) := Finset.univ.filter fun j ↦ j.1 < j₀ + 1
    have hSdeg : ∀ j ∈ S, i₀ ≤ B_hat.degree (.inr j) := fun j hj ↦ by
      have hjlt : j.1 < j₀ + 1 := (Finset.mem_filter.mp hj).2
      rw [degree_inr_eq_filter hbip_hat]
      have hsub : (Finset.univ.filter fun i : Fin ω ↦ i.1 < i₀) ⊆
          Finset.univ.filter fun i : Fin ω ↦ B_hat.Adj (.inl i) (.inr j) := fun i hi ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hilt : i.1 < i₀ := (Finset.mem_filter.mp hi).2
          rw [replaceTopRightBlock_adj_inl_inr, dite_eq_left hilt]
          by_cases hj_ge : j₀ ≤ j.1
          · rw [dite_eq_left hj_ge, bipartiteQuasiStar_adj_inl_inr]
            have hdiv : 1 ≤ #H₂.edgeFinset / i₀ :=
              (Nat.le_div_iff_mul_le (by omega : 0 < i₀)).mpr (by omega)
            left; dsimp only; omega
          · rw [dite_eq_right hj_ge]; exact hH₁ i j hilt (by omega)⟩
      have hc := Finset.card_le_card hsub; rwa [card_fin_lt_aux hi₀] at hc
    obtain ⟨B_fer, inst_fer, hFerr_fer, _, _, hrectR⟩ :=
      exists_ferrers_preserving_rect_of_extremal
        (mem_extremalBipartiteRightFamily_of_ge hFerr.mem_extremal hmem_hat hZ_hat)
    have hmem' : (i₀, j₀ + 1) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hki₀, hi₀⟩, Finset.mem_Icc.mpr ⟨by omega, hj₁_le⟩⟩, B_fer,
      (isFerrersRightExtremal_congr_dec (Classical.decRel B_fer.Adj) inst_fer).mpr hFerr_fer,
      hrectR i₀ (j₀ + 1) S (card_fin_lt_aux hj₁_le).symm.le hSdeg⟩
    have hmax := hp₀_max (i₀, j₀ + 1) hmem'; dsimp only at hmax; omega
  have hH₃_1 : ω - i₀ ≤ j₀ → #(bottomLeftBlock i₀ j₀ hi₀ hj₀ B_star).edgeFinset ≤ j₀ - 1 := by
    intro h_le; by_contra! hgt
    let H₃ := bottomLeftBlock i₀ j₀ hi₀ hj₀ B_star
    have hgt' : j₀ - 1 < #H₃.edgeFinset := hgt
    have hbip₃ := isBipartiteWith_bottomLeftBlock (hi := hi₀) (hj := hj₀) hFerr.isBipartiteWith
    have hm₃_ub : #H₃.edgeFinset ≤ (ω - i₀) * j₀ := card_edgeFinset_le_mul hbip₃
    have hi₁_le : i₀ + 1 ≤ ω := by
      by_contra hlt
      have hmul0 : (ω - i₀) * j₀ = 0 := by rw [show ω - i₀ = 0 by omega, zero_mul]
      omega
    let e_flip := Equiv.sumComm (Fin j₀) (Fin (ω - i₀))
    let e_back := Equiv.sumComm (Fin (ω - i₀)) (Fin j₀)
    let Q := bipartiteQuasiStar j₀ (ω - i₀) #H₃.edgeFinset
    let K₃ := Q.comap e_back
    have hbipK₃ : K₃.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) :=
      isBipartiteWith_of_no_same_side (fun _ _ hadj ↦ not_bipartiteQuasiStar_adj_inr_inr hadj)
        (fun _ _ hadj ↦ not_bipartiteQuasiStar_adj_inl_inl hadj)
    have hmK₃ : #K₃.edgeFinset = #H₃.edgeFinset := (card_edgeFinset_comap_aux Q e_back).trans
      (card_edgeFinset_bipartiteQuasiStar (by rw [mul_comm]; exact hm₃_ub))
    have hZ₃ : H₃.firstZagrebIndex ≤ K₃.firstZagrebIndex := by
      have hbip₃_flip :
          (H₃.comap e_flip).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) :=
        isBipartiteWith_of_no_same_side (fun _ _ ↦ not_adj_inr_inr hbip₃ _ _)
          (fun _ _ ↦ not_adj_inl_inl hbip₃ _ _)
      have hZ_flip := firstZagrebIndex_le_bipartiteQuasiStar hbip₃_flip h_le
        (card_edgeFinset_comap_aux H₃ e_flip)
      rwa [firstZagrebIndex_comap_aux H₃ e_flip, ← firstZagrebIndex_comap_aux Q e_back] at hZ_flip
    obtain ⟨hbip_hat, _, hZ_hat, hmem_hat⟩ := replaceBottomLeftBlock_props hi₀ hj₀ hki₀ hlj₀
      hFerr.isBipartiteWith hFerr.card_edgeFinset hH₁ hH₄ hbipK₃ hmK₃ hZ₃
    let B_hat := replaceBottomLeftBlock i₀ j₀ hi₀ hj₀ B_star K₃
    let S : Finset (Fin ω) := Finset.univ.filter fun i ↦ i.1 < i₀ + 1
    have hSdeg : ∀ i ∈ S, j₀ ≤ B_hat.degree (.inl i) := fun i hi ↦ by
      have hilt : i.1 < i₀ + 1 := (Finset.mem_filter.mp hi).2
      rw [degree_inl_eq_filter hbip_hat]
      have hsub : (Finset.univ.filter fun j : Fin (n - ω) ↦ j.1 < j₀) ⊆
          Finset.univ.filter fun j : Fin (n - ω) ↦ B_hat.Adj (.inl i) (.inr j) := fun j hj ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hjlt : j.1 < j₀ := (Finset.mem_filter.mp hj).2
          rw [replaceBottomLeftBlock_adj_inl_inr]
          by_cases hi_ge : i₀ ≤ i.1
          · rw [dite_eq_left hi_ge, dite_eq_left hjlt]
            change Q.Adj (.inr ⟨i.1 - i₀, _⟩) (.inl ⟨j.1, hjlt⟩)
            rw [Q.adj_comm, bipartiteQuasiStar_adj_inl_inr]
            have hdiv : 1 ≤ #H₃.edgeFinset / j₀ :=
              (Nat.le_div_iff_mul_le (by omega : 0 < j₀)).mpr (by omega)
            left; dsimp only; omega
          · rw [dite_eq_right hi_ge]; exact hH₁ i j (by omega) hjlt⟩
      have hc := Finset.card_le_card hsub; rwa [card_fin_lt_aux hj₀] at hc
    obtain ⟨B_fer, inst_fer, hFerr_fer, _, hrectL, _⟩ :=
      exists_ferrers_preserving_rect_of_extremal
        (mem_extremalBipartiteRightFamily_of_ge hFerr.mem_extremal hmem_hat hZ_hat)
    have hmem' : (i₀ + 1, j₀) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, hi₁_le⟩, Finset.mem_Icc.mpr ⟨hlj₀, hj₀⟩⟩, B_fer,
      (isFerrersRightExtremal_congr_dec (Classical.decRel B_fer.Adj) inst_fer).mpr hFerr_fer,
      hrectL (i₀ + 1) j₀ S (card_fin_lt_aux hi₁_le).symm.le hSdeg⟩
    have hmax := hp₀_max (i₀ + 1, j₀) hmem'; dsimp only at hmax; omega
  have hH₃_2 : j₀ < ω - i₀ → l + 1 ≤ j₀ →
      #(bottomLeftBlock i₀ j₀ hi₀ hj₀ B_star).edgeFinset ≤ ω - i₀ - 1 := by
    intro hj_lt hl1; by_contra! hgt
    let H₃ := bottomLeftBlock i₀ j₀ hi₀ hj₀ B_star
    have hgt' : ω - i₀ - 1 < #H₃.edgeFinset := hgt
    have hbip₃ := isBipartiteWith_bottomLeftBlock (hi := hi₀) (hj := hj₀) hFerr.isBipartiteWith
    let K₃ := bipartiteQuasiStar (ω - i₀) j₀ #H₃.edgeFinset
    obtain ⟨hbip_hat, hm_hat, hZ_hat, _⟩ := replaceBottomLeftBlock_props hi₀ hj₀ hki₀ hlj₀
      hFerr.isBipartiteWith hFerr.card_edgeFinset hH₁ hH₄
      (isBipartiteWith_bipartiteQuasiStar (ω - i₀) j₀ #H₃.edgeFinset)
      (card_edgeFinset_bipartiteQuasiStar (card_edgeFinset_le_mul hbip₃))
      (firstZagrebIndex_le_bipartiteQuasiStar hbip₃ hj_lt.le rfl)
    let B_hat := replaceBottomLeftBlock i₀ j₀ hi₀ hj₀ B_star K₃
    have hj₀_pos : 0 < j₀ := by omega
    have hωi_pos : 0 < ω - i₀ := by omega
    let j₀_r : Fin (n - ω) := ⟨0, hj₀_pos.trans_le hj₀⟩
    have hdeg_r0 : B_hat.degree (.inr j₀_r) = ω := by
      rw [degree_inr_eq_filter hbip_hat]
      have huniv : (Finset.univ.filter fun i : Fin ω ↦ B_hat.Adj (.inl i) (.inr j₀_r)) =
          Finset.univ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, B_hat,
          replaceBottomLeftBlock_adj_inl_inr]
        by_cases hi_ge : i₀ ≤ i.1
        · rw [dite_eq_left hi_ge, dite_eq_left (by simp [j₀_r, hj₀_pos]),
            bipartiteQuasiStar_adj_inl_inr]
          have hdiv : 1 ≤ #H₃.edgeFinset / (ω - i₀) :=
            (Nat.le_div_iff_mul_le hωi_pos).mpr (by omega)
          left; dsimp only [j₀_r]; omega
        · rw [dite_eq_right hi_ge]; exact hH₁ i j₀_r (by omega) (by simp [j₀_r, hj₀_pos])
      rw [huniv, Finset.card_fin]
    let I_R : Finset (Fin (n - ω)) := Finset.univ.filter fun j ↦ 1 ≤ j.1 ∧ j.1 < l + 1
    have hIR_card : #I_R = l := by
      dsimp only [I_R]
      rw [card_fin_Ico_aux (by omega : 1 ≤ l + 1) (by omega : l + 1 ≤ n - ω)]; omega
    have hIR_deg : ∀ j ∈ I_R, k ≤ B_hat.degree (.inr j) := fun j hj ↦ by
      have hj_mem := (Finset.mem_filter.mp hj).2
      rw [degree_inr_eq_filter hbip_hat]
      have hsub : (Finset.univ.filter fun i : Fin ω ↦ i.1 < i₀) ⊆
          Finset.univ.filter fun i : Fin ω ↦ B_hat.Adj (.inl i) (.inr j) := fun i hi ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := (Finset.mem_filter.mp hi).2
          rw [replaceBottomLeftBlock_adj_inl_inr, dite_eq_right (by omega)]
          exact hH₁ i j this (by omega)⟩
      have hc := Finset.card_le_card hsub; rw [card_fin_lt_aux hi₀] at hc; exact hki₀.trans hc
    exact false_of_exists_extra_full_col hl hG hω_max hchoose_le hbip_hat hm_hat
      (hB_star_Z ▸ hZ_hat) hIR_card hIR_deg (fun h ↦ by
        simp only [I_R, Finset.mem_filter, Finset.mem_univ, true_and, j₀_r] at h; omega)
      hdeg_r0
  exact ⟨B_star, inferInstance, i₀, j₀, hi₀, hj₀, hFerr, hB_star_Z, hki₀, hlj₀, hH₁, hH₄, hH₂_le,
    hH₃_1, hH₃_2, card_edgeFinset_splitCrossBipartiteRight_lt hl hG hω_pos hn2' hω_max⟩

/-! ### 5. Subcase 2.1.2 Normalization -/

/-- Subcase 2.1.2 bipartite normalization (`j₀ = l < ω₂ - i₀`): replacing the top-right block
`H₂ = topRightBlock i₀ l hi₀r hls B` by `bipartiteQuasiStar i₀ (s - l) #H₂.edgeFinset` yields a
graph `B_hat` with `#B_hat.edgeFinset = m`, `B.firstZagrebIndex ≤ B_hat.firstZagrebIndex`,
membership in `constrainedBipartiteRightFamily r s l k m`, exact star support on column `l`, and
the clean `(k, l)` and `(k, l + 1)` block decompositions for `#H₂.edgeFinset ≤ k` and
`k ≤ #H₂.edgeFinset`. -/
theorem exists_normalized_subcase212_bipartite {r s l k m i₀ : ℕ} (hk1 : 1 ≤ k) (hki₀ : k ≤ i₀)
    (hi₀r : i₀ ≤ r) (hls : l ≤ s) (hsl_le : s - l ≤ i₀)
    {B : SimpleGraph (Fin r ⊕ Fin s)} [DecidableRel B.Adj]
    (hbip : B.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hmB : #B.edgeFinset = m)
    (hH₁ : ∀ (i : Fin r) (j : Fin s), i.1 < i₀ → j.1 < l → B.Adj (.inl i) (.inr j))
    (hH₄ : ∀ (i : Fin r) (j : Fin s), i₀ ≤ i.1 → l ≤ j.1 → ¬ B.Adj (.inl i) (.inr j))
    (hm₂ : #(topRightBlock i₀ l hi₀r hls B).edgeFinset ≤ i₀ - 1) :
    ∃ (B_hat : SimpleGraph (Fin r ⊕ Fin s)) (_ : DecidableRel B_hat.Adj),
      B_hat.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
      #B_hat.edgeFinset = m ∧
      B.firstZagrebIndex ≤ B_hat.firstZagrebIndex ∧
      B_hat ∈ constrainedBipartiteRightFamily r s l k m ∧
      (∀ (i : Fin r) (j : Fin s), j.1 < l →
        (B_hat.Adj (.inl i) (.inr j) ↔ B.Adj (.inl i) (.inr j))) ∧
      (∀ (i : Fin r) (j : Fin s), i.1 < i₀ → j.1 = l →
        (B_hat.Adj (.inl i) (.inr j) ↔ i.1 < #(topRightBlock i₀ l hi₀r hls B).edgeFinset)) ∧
      (∀ (i : Fin r) (j : Fin s), l + 1 ≤ j.1 → ¬ B_hat.Adj (.inl i) (.inr j)) ∧
      (∀ (i : Fin r) (j : Fin s), i₀ ≤ i.1 → l ≤ j.1 → ¬ B_hat.Adj (.inl i) (.inr j)) ∧
      (#(topRightBlock i₀ l hi₀r hls B).edgeFinset ≤ k →
        (∀ (i : Fin r) (j : Fin s), i.1 < k → j.1 < l → B_hat.Adj (.inl i) (.inr j)) ∧
        (∀ (i : Fin r) (j : Fin s), k ≤ i.1 → l ≤ j.1 → ¬ B_hat.Adj (.inl i) (.inr j)) ∧
        #(topRightBlock k l (hki₀.trans hi₀r) hls B_hat).edgeFinset =
          #(topRightBlock i₀ l hi₀r hls B).edgeFinset) ∧
      (k ≤ #(topRightBlock i₀ l hi₀r hls B).edgeFinset →
        ∃ hl1 : l + 1 ≤ s,
          (∀ (i : Fin r) (j : Fin s), i.1 < k → j.1 < l + 1 → B_hat.Adj (.inl i) (.inr j)) ∧
          (∀ (i : Fin r) (j : Fin s), k ≤ i.1 → l + 1 ≤ j.1 → ¬ B_hat.Adj (.inl i) (.inr j)) ∧
          #(topRightBlock k (l + 1) (hki₀.trans hi₀r) hl1 B_hat).edgeFinset = 0 ∧
          #(bottomLeftBlock k (l + 1) (hki₀.trans hi₀r) hl1 B_hat).edgeFinset <
            (r - k) * (l + 1)) := by
  let H₂ := topRightBlock i₀ l hi₀r hls B
  let m₂ := #H₂.edgeFinset
  have hm₂' : m₂ ≤ i₀ - 1 := hm₂
  have hbip₂ := isBipartiteWith_topRightBlock (hi := hi₀r) (hj := hls) hbip
  have hm₂_ub : m₂ ≤ i₀ * (s - l) := card_edgeFinset_le_mul hbip₂
  let K₂ := bipartiteQuasiStar i₀ (s - l) m₂
  obtain ⟨hbip_hat, hm_hat, hZ_hat, hmem_hat⟩ := replaceTopRightBlock_props hi₀r hls hki₀ le_rfl
    hbip hmB hH₁ hH₄ (isBipartiteWith_bipartiteQuasiStar i₀ (s - l) m₂)
    (card_edgeFinset_bipartiteQuasiStar hm₂_ub)
    (firstZagrebIndex_le_bipartiteQuasiStar hbip₂ hsl_le rfl)
  let B_hat := replaceTopRightBlock i₀ l hi₀r hls B K₂
  have hi₀_pos : 0 < i₀ := by omega
  have hdiv : m₂ / i₀ = 0 := Nat.div_eq_of_lt (by omega)
  have hmod : m₂ % i₀ = m₂ := Nat.mod_eq_of_lt (by omega)
  have hadj_lt : ∀ (i : Fin r) (j : Fin s), j.1 < l →
      (B_hat.Adj (.inl i) (.inr j) ↔ B.Adj (.inl i) (.inr j)) := fun i j hj ↦ by
    by_cases hi : i.1 < i₀ <;> simp [B_hat, hi, show ¬ l ≤ j.1 by omega]
  have hadj_eq : ∀ (i : Fin r) (j : Fin s), i.1 < i₀ → j.1 = l →
      (B_hat.Adj (.inl i) (.inr j) ↔ i.1 < m₂) := fun i j hi hj ↦ by
    simp [B_hat, K₂, hdiv, hmod, hi, hj]
  have hno_gt : ∀ (i : Fin r) (j : Fin s), l + 1 ≤ j.1 → ¬ B_hat.Adj (.inl i) (.inr j) :=
    fun i j hj hadj ↦ by
      rw [replaceTopRightBlock_adj_inl_inr] at hadj
      by_cases hi : i.1 < i₀
      · rw [dite_eq_left hi, dite_eq_left (by omega : l ≤ j.1),
          bipartiteQuasiStar_adj_inl_inr, hdiv] at hadj
        dsimp only at hadj; omega
      · rw [dite_eq_right hi] at hadj; exact hH₄ i j (by omega) (by omega) hadj
  have hno_ge : ∀ (i : Fin r) (j : Fin s), i₀ ≤ i.1 → l ≤ j.1 → ¬ B_hat.Adj (.inl i) (.inr j) :=
    fun i j hi hj hadj ↦ by
      rw [replaceTopRightBlock_adj_inl_inr, dite_eq_right (by omega)] at hadj
      exact hH₄ i j hi hj hadj
  refine ⟨B_hat, inferInstance, hbip_hat, hm_hat, hZ_hat, hmem_hat,
    hadj_lt, hadj_eq, hno_gt, hno_ge, ?_, ?_⟩
  · intro hm₂k
    have hm₂k' : m₂ ≤ k := hm₂k
    refine ⟨fun i j hi hj ↦ (hadj_lt i j hj).mpr (hH₁ i j (hi.trans_le hki₀) hj),
      fun i j hi hj hadj ↦ ?_, ?_⟩
    · by_cases hi' : i.1 < i₀
      · rw [replaceTopRightBlock_adj_inl_inr, dite_eq_left hi', dite_eq_left hj,
          bipartiteQuasiStar_adj_inl_inr, hdiv, hmod] at hadj
        dsimp only at hadj; omega
      · exact hno_ge i j (by omega) hj hadj
    · let H₂' := topRightBlock k l (hki₀.trans hi₀r) hls B_hat
      have hbip₂' := isBipartiteWith_topRightBlock (hi := hki₀.trans hi₀r) (hj := hls) hbip_hat
      rw [← sum_left_degrees_eq_edges hbip₂']
      have hdeg (i : Fin k) : H₂'.degree (.inl i) = if i.1 < m₂ then 1 else 0 := by
        rw [degree_inl_eq_filter hbip₂']
        by_cases him : i.1 < m₂
        · have hsl_pos : 0 < s - l := by
            by_contra h0
            have hmul0 : i₀ * (s - l) = 0 := by rw [show s - l = 0 by omega, mul_zero]
            omega
          rw [ite_eq_left_iff.mpr fun h ↦ absurd him h]
          have heq : (Finset.univ.filter fun j' : Fin (s - l) ↦ H₂'.Adj (.inl i) (.inr j')) =
              {⟨0, hsl_pos⟩} := by
            ext j'; simp only [H₂', Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton, Fin.ext_iff, topRightBlock_adj_inl_inr]
            refine ⟨fun hadj ↦ ?_, fun hj0 ↦ ?_⟩
            · by_contra hne
              exact hno_gt (Fin.castLE (hki₀.trans hi₀r) i) ⟨l + j'.1, by have := j'.isLt; omega⟩
                (by dsimp; omega) hadj
            · rw [hadj_eq (Fin.castLE (hki₀.trans hi₀r) i) ⟨l + j'.1, by have := j'.isLt; omega⟩
                (i.isLt.trans_le hki₀) (by dsimp; omega)]; exact him
          rw [heq, Finset.card_singleton]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h him, Finset.card_eq_zero,
            Finset.eq_empty_iff_forall_notMem]
          intro j' hj'
          have hadj := (Finset.mem_filter.mp hj').2
          simp only [topRightBlock_adj_inl_inr, replaceTopRightBlock_adj_inl_inr,
            Fin.val_castLE, dite_eq_left (i.isLt.trans_le hki₀),
            dite_eq_left (Nat.le_add_right l j'.1), bipartiteQuasiStar_adj_inl_inr,
            hdiv, hmod] at hadj
          omega
      refine (Finset.sum_congr rfl fun i _ ↦ hdeg i).trans ?_
      simp only [Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_one, mul_zero, add_zero]
      exact card_fin_lt_aux hm₂k'
  · intro hkm₂
    have hkm₂' : k ≤ m₂ := hkm₂
    have hl1 : l + 1 ≤ s := by
      by_contra hlt
      have hmul0 : i₀ * (s - l) = 0 := by rw [show s - l = 0 by omega, mul_zero]
      omega
    refine ⟨hl1, fun i j hi hj ↦ ?_, fun i j _ hj ↦ hno_gt i j hj, ?_, ?_⟩
    · by_cases hjl : j.1 < l
      · exact (hadj_lt i j hjl).mpr (hH₁ i j (hi.trans_le hki₀) hjl)
      · exact (hadj_eq i j (hi.trans_le hki₀) (by omega)).mpr (hi.trans_le hkm₂')
    · rw [Finset.card_eq_zero, SimpleGraph.edgeFinset_eq_empty]
      ext u v; rcases u with i | j <;> rcases v with i' | j' <;>
        simp only [SimpleGraph.bot_adj, iff_false]
      · exact not_adj_inl_inl (isBipartiteWith_topRightBlock hbip_hat) i i'
      · simp only [topRightBlock_adj_inl_inr]
        exact hno_gt (Fin.castLE (hki₀.trans hi₀r) i)
          ⟨(l + 1) + j'.1, by have := j'.isLt; omega⟩ (by dsimp; omega)
      · simp only [topRightBlock_adj_inr_inl, B_hat.adj_comm]
        exact hno_gt (Fin.castLE (hki₀.trans hi₀r) i')
          ⟨(l + 1) + j.1, by have := j.isLt; omega⟩ (by dsimp; omega)
      · exact not_adj_inr_inr (isBipartiteWith_topRightBlock hbip_hat) j j'
    · let H₃' := bottomLeftBlock k (l + 1) (hki₀.trans hi₀r) hl1 B_hat
      have hbip₃' := isBipartiteWith_bottomLeftBlock (hi := hki₀.trans hi₀r) (hj := hl1) hbip_hat
      rw [← sum_left_degrees_eq_edges hbip₃']
      have hlt_rk : k < i₀ := by omega
      let i_miss : Fin (r - k) := ⟨i₀ - 1 - k, by omega⟩
      have hdeg_miss : H₃'.degree (.inl i_miss) < l + 1 := by
        rw [degree_inl_eq_filter hbip₃']
        have hnot : (⟨l, Nat.lt_succ_self l⟩ : Fin (l + 1)) ∉
            Finset.univ.filter fun j : Fin (l + 1) ↦ H₃'.Adj (.inl i_miss) (.inr j) := by
          simp only [H₃', Finset.mem_filter, Finset.mem_univ, true_and,
            bottomLeftBlock_adj_inl_inr]
          rw [hadj_eq ⟨k + i_miss.1, by have := i_miss.isLt; omega⟩ (Fin.castLE hl1 ⟨l, _⟩)
            (by dsimp [i_miss]; omega) rfl]
          dsimp [i_miss]; omega
        have hssub : (Finset.univ.filter fun j : Fin (l + 1) ↦ H₃'.Adj (.inl i_miss) (.inr j)) ⊂
            Finset.univ :=
          Finset.ssubset_univ_iff.mpr fun heq ↦ hnot (by rw [heq]; exact Finset.mem_univ _)
        exact (Finset.card_lt_card hssub).trans_eq (Finset.card_fin (l + 1))
      have hsum_lt := Finset.sum_lt_sum (fun i' _ ↦ degree_inl_le_right hbip₃' i')
        ⟨i_miss, Finset.mem_univ _, hdeg_miss⟩
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using hsum_lt

end Papers.arxiv_2510_19681
