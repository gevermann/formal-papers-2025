module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaipattana Juntarapomdach, Teeradej
   Kittipassorn, "Transparent Rectangle Visibility Graphs", arXiv:2506.14522,
   https://arxiv.org/abs/2506.14522v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2506_14522.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Plane Bipartite Transparent Rectangle Visibility Graphs

Maximum edge density and complete bipartite classification for transparent rectangle visibility
graphs (TRVGs) in the Euclidean plane $\mathbb{R}^2$, following Section 5 of
`TRVGs.tex` (`arXiv:2506.14522`).

## Main declarations

- **Bipartite visibility bounds**: `sum_card_seeHoriz_add_one_le`, `sum_card_seeHoriz_sub_le`,
  `sum_card_seeVert_add_one_le`, `sum_card_seeVert_sub_le`,
  `isBipartiteWith_trvgGraph_sum_seeHoriz_add_one_le`,
  `isBipartiteWith_trvgGraph_sum_seeVert_add_one_le`.
- **Edge bound and sharpness**: `card_edgeFinset_add_two_le_of_isBipartite_of_isTRVG`,
  `card_edgeFinset_le_of_isBipartite_of_isTRVG`, `fig9Rect`, `pairwise_nonOverlapping_fig9Rect`,
  `isBipartite_trvgGraph_fig9Rect`, `exists_bipartite_isTRVG_card_edgeFinset_eq`,
  `card_edgeFinset_lt_of_isBipartite_of_card_le_six`,
  `exists_bipartite_not_isTRVG_card_edgeFinset_lt`.
- **Complete bipartite TRVGs**: `fig10K2qRect`, `isTRVG_completeBipartiteGraph_two`,
  `isTRVG_completeBipartiteGraph_of_le_two`, `fig10K34Rect`,
  `isTRVG_completeBipartiteGraph_three_four`, `isTRVG_completeBipartiteGraph_three_three`,
  `not_isTRVG_completeBipartiteGraph_three_five`, `not_isTRVG_completeBipartiteGraph_four_four`,
  `isTRVG_completeBipartiteGraph_iff`, `isTRVG_completeBipartiteGraph_iff_of_card_le`,
  `isTRVG_completeBipartiteGraph_iff_card`.

## Source correspondence

Corresponds to `\label{lemma:gseer}` (`TRVGs.tex:773–789`), `\label{thm:bipartTRVG}` and
`\label{fig:n-4and4}` (`TRVGs.tex:149–151`, `TRVGs.tex:845–884`), and `\label{thm:compbip}` and
`\label{fig:compbip}` (`TRVGs.tex:155–157`, `TRVGs.tex:885–929`).

## Formalization Notes

In `\label{lemma:gseer}` (`TRVGs.tex:773–777`), listing green rectangles $g_1, \dots, g_p$
implicitly assumes $p \ge 1$ (`[Nonempty P]`); for $p = q = 0$ the inequality
$q \ge \sum_{i=1}^p \alpha_i - (p - 1)$ would read $0 \ge 1$. In `\label{thm:bipartTRVG}`, the
empty-part case $p = 0$ has $0$ edges and satisfies $e(G) + 2 \le 2n$ for every nonempty graph.
-/

public section

namespace Papers.arxiv_2506_14522

open SimpleGraph

/-! ### Horizontal and vertical bipartite visibility sum bounds -/

private lemma sum_card_seeHoriz_biUnion_bound {P Q : Type*} [DecidableEq Q] [Fintype Q]
    (g : P → PlaneRect) (r : Q → PlaneRect) [∀ i, DecidablePred fun j : Q ↦ (g i).SeeHoriz (r j)]
    (hg : Pairwise fun i₁ i₂ ↦ ¬ (g i₁).SeeHoriz (g i₂))
    (hr : Pairwise fun j₁ j₂ ↦ ¬ (r j₁).SeeHoriz (r j₂)) :
    ∀ (n : ℕ) (T : Finset P), T.card = n → T.Nonempty →
      (∑ i ∈ T, (Finset.univ.filter fun j : Q ↦ (g i).SeeHoriz (r j)).card) + 1 ≤
        (T.biUnion fun i ↦ Finset.univ.filter fun j : Q ↦ (g i).SeeHoriz (r j)).card + T.card := by
  let _ : DecidableEq P := Classical.decEq P
  intro n; induction n with
  | zero => exact fun _ hcard hne ↦ absurd hcard hne.card_pos.ne'
  | succ m ih =>
    intro T hcard hne
    let N : P → Finset Q := fun i ↦ Finset.univ.filter fun j : Q ↦ (g i).SeeHoriz (r j)
    obtain ⟨i₀, hi₀T, hi₀_min⟩ := T.exists_min_image (fun i ↦ (g i).yMin) hne
    let S : Finset P := T.erase i₀
    have hT_ins : insert i₀ S = T := Finset.insert_erase hi₀T
    have hi₀S : i₀ ∉ S := Finset.notMem_erase i₀ T
    have hT_card : T.card = S.card + 1 := (Finset.card_erase_add_one hi₀T).symm
    rcases S.eq_empty_or_nonempty with hS_emp | hS_ne
    · have hT_eq : T = {i₀} := by rw [← hT_ins, hS_emp]; rfl
      subst hT_eq; simp
    · have h_ind : (∑ i ∈ S, (N i).card) + 1 ≤ (S.biUnion N).card + S.card :=
        ih S (by omega) hS_ne
      have h_above : ∀ i ∈ S, (g i₀).yMax ≤ (g i).yMin := fun i hiS ↦ by
        have h_not_see : ¬ (g i₀).SeeHoriz (g i) := hg (Finset.ne_of_mem_erase hiS).symm
        rw [PlaneRect.seeHoriz_iff] at h_not_see; push Not at h_not_see
        exact h_not_see (lt_of_le_of_lt (hi₀_min i (Finset.mem_of_mem_erase hiS)) (g i).hy)
      have h_inter_le_one : (N i₀ ∩ S.biUnion N).card ≤ 1 := by
        rw [Finset.card_le_one_iff]; intro j₁ j₂ hj₁ hj₂; by_contra hj_ne
        simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
          true_and, N] at hj₁ hj₂
        rcases hj₁ with ⟨h0_j1, i₁, hi₁S, hi1_j1⟩; rcases hj₂ with ⟨h0_j2, i₂, hi₂S, hi2_j2⟩
        rw [PlaneRect.seeHoriz_iff] at h0_j1 hi1_j1 h0_j2 hi2_j2
        refine hr hj_ne ((PlaneRect.seeHoriz_def _ _) ▸ ⟨(g i₀).yMax,
          ⟨h0_j1.2, lt_of_le_of_lt (h_above i₁ hi₁S) hi1_j1.1⟩,
          ⟨h0_j2.2, lt_of_le_of_lt (h_above i₂ hi₂S) hi2_j2.1⟩⟩)
      have h_sum : ∑ i ∈ T, (N i).card = (N i₀).card + ∑ i ∈ S, (N i).card := by
        rw [← hT_ins, Finset.sum_insert hi₀S]
      have h_biUnion : T.biUnion N = N i₀ ∪ S.biUnion N := by
        rw [← hT_ins, Finset.biUnion_insert]
      have h_ui := Finset.card_union_add_card_inter (N i₀) (S.biUnion N)
      change (∑ i ∈ T, (N i).card) + 1 ≤ (T.biUnion N).card + T.card
      rw [h_sum, h_biUnion, hT_card]; omega

/-- If a nonempty finite family `g : P → PlaneRect` of green rectangles and a finite family
`r : Q → PlaneRect` of red rectangles are each pairwise horizontally non-seeing, then the total
number of horizontal green-red visibilities satisfies `∑ i, α i + 1 ≤ |Q| + |P|`. -/
theorem sum_card_seeHoriz_add_one_le {P Q : Type*} [Fintype P] [Nonempty P] [Fintype Q]
    (g : P → PlaneRect) (r : Q → PlaneRect)
    [∀ i, DecidablePred fun j : Q ↦ (g i).SeeHoriz (r j)]
    (hg : Pairwise fun i₁ i₂ ↦ ¬ (g i₁).SeeHoriz (g i₂))
    (hr : Pairwise fun j₁ j₂ ↦ ¬ (r j₁).SeeHoriz (r j₂)) :
    (∑ i : P, (Finset.univ.filter fun j : Q ↦ (g i).SeeHoriz (r j)).card) + 1 ≤
      Fintype.card Q + Fintype.card P := by
  let _ : DecidableEq Q := Classical.decEq Q
  have h1 := sum_card_seeHoriz_biUnion_bound g r hg hr (Fintype.card P) Finset.univ
    Finset.card_univ Finset.univ_nonempty
  have h2 : (Finset.univ.biUnion fun i : P ↦
      Finset.univ.filter fun j : Q ↦ (g i).SeeHoriz (r j)).card ≤ Fintype.card Q :=
    Finset.card_le_univ _
  rw [Finset.card_univ] at h1; omega

/-- Integer difference form of the horizontal bipartite visibility sum bound:
`(∑ i, α i) - (|P| - 1) ≤ |Q|` for a nonempty finite family `g : P → PlaneRect`. -/
theorem sum_card_seeHoriz_sub_le {P Q : Type*} [Fintype P] [Nonempty P] [Fintype Q]
    (g : P → PlaneRect) (r : Q → PlaneRect)
    [∀ i, DecidablePred fun j : Q ↦ (g i).SeeHoriz (r j)]
    (hg : Pairwise fun i₁ i₂ ↦ ¬ (g i₁).SeeHoriz (g i₂))
    (hr : Pairwise fun j₁ j₂ ↦ ¬ (r j₁).SeeHoriz (r j₂)) :
    ((∑ i : P, (Finset.univ.filter fun j : Q ↦ (g i).SeeHoriz (r j)).card : ℕ) : ℤ) -
      ((Fintype.card P : ℤ) - 1) ≤ Fintype.card Q := by
  have h := sum_card_seeHoriz_add_one_le g r hg hr; omega

/-- Vertical counterpart of `sum_card_seeHoriz_add_one_le`, deduced via quarter-turn rotation
`PlaneRect.rot90`: if `g : P → PlaneRect` (`[Nonempty P]`) and `r : Q → PlaneRect` are each
pairwise vertically non-seeing, then `∑ i, β i + 1 ≤ |Q| + |P|`. -/
theorem sum_card_seeVert_add_one_le {P Q : Type*} [Fintype P] [Nonempty P] [Fintype Q]
    (g : P → PlaneRect) (r : Q → PlaneRect)
    [∀ i, DecidablePred fun j : Q ↦ (g i).SeeVert (r j)]
    (hg : Pairwise fun i₁ i₂ ↦ ¬ (g i₁).SeeVert (g i₂))
    (hr : Pairwise fun j₁ j₂ ↦ ¬ (r j₁).SeeVert (r j₂)) :
    (∑ i : P, (Finset.univ.filter fun j : Q ↦ (g i).SeeVert (r j)).card) + 1 ≤
      Fintype.card Q + Fintype.card P := by
  let g' : P → PlaneRect := fun i ↦ (g i).rot90
  let r' : Q → PlaneRect := fun j ↦ (r j).rot90
  let _ : ∀ i, DecidablePred fun j : Q ↦ (g' i).SeeHoriz (r' j) := fun _ ↦ Classical.decPred _
  have hg' : Pairwise fun i₁ i₂ ↦ ¬ (g' i₁).SeeHoriz (g' i₂) := by
    intro i₁ i₂ hne; simpa [g', PlaneRect.seeHoriz_rot90_iff] using hg hne
  have hr' : Pairwise fun j₁ j₂ ↦ ¬ (r' j₁).SeeHoriz (r' j₂) := by
    intro j₁ j₂ hne; simpa [r', PlaneRect.seeHoriz_rot90_iff] using hr hne
  have hbound := sum_card_seeHoriz_add_one_le g' r' hg' hr'
  have h_eq : ∀ i : P,
      (Finset.univ.filter fun j : Q ↦ (g i).SeeVert (r j)).card =
        (Finset.univ.filter fun j : Q ↦ (g' i).SeeHoriz (r' j)).card := fun i ↦ by
    congr 1; ext j; simp [g', r', PlaneRect.seeHoriz_rot90_iff]
  simpa [h_eq] using hbound

/-- Integer difference form of the vertical bipartite visibility sum bound:
`(∑ i, β i) - (|P| - 1) ≤ |Q|` for a nonempty finite family `g : P → PlaneRect`. -/
theorem sum_card_seeVert_sub_le {P Q : Type*} [Fintype P] [Nonempty P] [Fintype Q]
    (g : P → PlaneRect) (r : Q → PlaneRect)
    [∀ i, DecidablePred fun j : Q ↦ (g i).SeeVert (r j)]
    (hg : Pairwise fun i₁ i₂ ↦ ¬ (g i₁).SeeVert (g i₂))
    (hr : Pairwise fun j₁ j₂ ↦ ¬ (r j₁).SeeVert (r j₂)) :
    ((∑ i : P, (Finset.univ.filter fun j : Q ↦ (g i).SeeVert (r j)).card : ℕ) : ℤ) -
      ((Fintype.card P : ℤ) - 1) ≤ Fintype.card Q := by
  have h := sum_card_seeVert_add_one_le g r hg hr; omega

private lemma not_see_of_mem_part_left {V : Type*} {rect : V → PlaneRect} {A B : Set V}
    (hbip : (trvgGraph rect).IsBipartiteWith A B) {u₁ u₂ : V} (hu₁ : u₁ ∈ A) (hu₂ : u₂ ∈ A)
    (hne : u₁ ≠ u₂) : ¬ (rect u₁).See (rect u₂) := fun hsee ↦
  Set.disjoint_left.mp hbip.disjoint hu₂
    (hbip.mem_of_mem_adj hu₁ (trvgGraph_adj.mpr ⟨hne, hsee⟩))

/-- Horizontal bipartite visibility bound specialized directly to a bipartition `(A, B)` of
`trvgGraph rect` with `A` nonempty. -/
theorem isBipartiteWith_trvgGraph_sum_seeHoriz_add_one_le {V : Type*} (rect : V → PlaneRect)
    {A B : Finset V} [∀ u, DecidablePred fun v : V ↦ (rect u).SeeHoriz (rect v)]
    (hbip : (trvgGraph rect).IsBipartiteWith (A : Set V) (B : Set V)) (hA : A.Nonempty) :
    (∑ u ∈ A, (B.filter fun v ↦ (rect u).SeeHoriz (rect v)).card) + 1 ≤ B.card + A.card := by
  have _ : Nonempty A := hA.to_subtype
  let _ : ∀ i : A, DecidablePred fun j : B ↦ (rect i.1).SeeHoriz (rect j.1) :=
    fun i j ↦ inferInstanceAs (Decidable ((rect i.1).SeeHoriz (rect j.1)))
  have hg : Pairwise fun i₁ i₂ : A ↦ ¬ (rect i₁.1).SeeHoriz (rect i₂.1) := fun i₁ i₂ hne hh ↦
    not_see_of_mem_part_left hbip i₁.2 i₂.2 (Subtype.coe_ne_coe.mpr hne)
      ((PlaneRect.see_def _ _).symm ▸ Or.inl hh)
  have hr : Pairwise fun j₁ j₂ : B ↦ ¬ (rect j₁.1).SeeHoriz (rect j₂.1) := fun j₁ j₂ hne hh ↦
    not_see_of_mem_part_left hbip.symm j₁.2 j₂.2 (Subtype.coe_ne_coe.mpr hne)
      ((PlaneRect.see_def _ _).symm ▸ Or.inl hh)
  have h := sum_card_seeHoriz_add_one_le (fun i : A ↦ rect i.1) (fun j : B ↦ rect j.1) hg hr
  have h_card : ∀ i : A,
      (Finset.univ.filter fun j : B ↦ (rect i.1).SeeHoriz (rect j.1)).card =
        (B.filter fun v ↦ (rect i.1).SeeHoriz (rect v)).card := fun i ↦ by
    refine Finset.card_bij (fun j _ ↦ j.1) (fun j hj ↦ ?_) (fun _ _ _ _ hval ↦ Subtype.ext hval)
      (fun v hv ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_filter.mpr ⟨j.2, hj⟩
    · rcases Finset.mem_filter.mp hv with ⟨hvB, hsee⟩
      exact ⟨⟨v, hvB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsee⟩, rfl⟩
  simp only [h_card, Fintype.card_coe] at h
  rwa [Finset.univ_eq_attach, Finset.sum_attach A (fun u ↦
    (B.filter fun v ↦ (rect u).SeeHoriz (rect v)).card)] at h

/-- Vertical bipartite visibility bound specialized directly to a bipartition `(A, B)` of
`trvgGraph rect` with `A` nonempty. -/
theorem isBipartiteWith_trvgGraph_sum_seeVert_add_one_le {V : Type*} (rect : V → PlaneRect)
    {A B : Finset V} [∀ u, DecidablePred fun v : V ↦ (rect u).SeeVert (rect v)]
    (hbip : (trvgGraph rect).IsBipartiteWith (A : Set V) (B : Set V)) (hA : A.Nonempty) :
    (∑ u ∈ A, (B.filter fun v ↦ (rect u).SeeVert (rect v)).card) + 1 ≤ B.card + A.card := by
  let rect' : V → PlaneRect := fun v ↦ (rect v).rot90
  let _ : ∀ u, DecidablePred fun v : V ↦ (rect' u).SeeHoriz (rect' v) := fun _ ↦ Classical.decPred _
  have h_eq_graph : trvgGraph rect' = trvgGraph rect := by
    ext u v; simp [rect', PlaneRect.see_rot90_iff]
  have h := isBipartiteWith_trvgGraph_sum_seeHoriz_add_one_le rect' (h_eq_graph.symm ▸ hbip) hA
  have h_filt : ∀ u : V,
      (B.filter fun v ↦ (rect u).SeeVert (rect v)).card =
        (B.filter fun v ↦ (rect' u).SeeHoriz (rect' v)).card := fun u ↦ by
    congr 1; ext v; simp [rect', PlaneRect.seeHoriz_rot90_iff]
  simpa [h_filt] using h

/-! ### Edge upper bound and sharpness for plane bipartite TRVGs -/

/-- Every finite nonempty bipartite TRVG `G` on `V` satisfies `|E(G)| + 2 ≤ 2 |V|`. -/
theorem card_edgeFinset_add_two_le_of_isBipartite_of_isTRVG
    {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hbip : G.IsBipartite) (htrvg : IsTRVG G) :
    G.edgeFinset.card + 2 ≤ 2 * Fintype.card V := by
  rw [isTRVG_def] at htrvg; rcases htrvg with ⟨rect, _, hG⟩
  obtain ⟨s, t, hst⟩ := hbip.exists_isBipartiteWith
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidablePred (· ∈ s) := Classical.decPred _
  let _ : DecidablePred (· ∈ t) := Classical.decPred _
  let A : Finset V := s.toFinset; let B : Finset V := t.toFinset
  have hst' : G.IsBipartiteWith (A : Set V) (B : Set V) := by simpa [A, B] using hst
  have h_edges : ∑ u ∈ A, G.degree u = G.edgeFinset.card :=
    isBipartiteWith_sum_degrees_eq_card_edges hst'
  rcases A.eq_empty_or_nonempty with hA_emp | hA_ne
  · rw [hA_emp, Finset.sum_empty] at h_edges
    have hcard_pos : 1 ≤ Fintype.card V := Fintype.card_pos; omega
  · let _ : ∀ u, DecidablePred fun v : V ↦ (rect u).SeeHoriz (rect v) := fun _ ↦ Classical.decPred _
    let _ : ∀ u, DecidablePred fun v : V ↦ (rect u).SeeVert (rect v) := fun _ ↦ Classical.decPred _
    have htrvg_bip : (trvgGraph rect).IsBipartiteWith (A : Set V) (B : Set V) := hG ▸ hst'
    have hh := isBipartiteWith_trvgGraph_sum_seeHoriz_add_one_le rect htrvg_bip hA_ne
    have hv := isBipartiteWith_trvgGraph_sum_seeVert_add_one_le rect htrvg_bip hA_ne
    have h_deg_le : ∀ u ∈ A, G.degree u ≤
        (B.filter fun v ↦ (rect u).SeeHoriz (rect v)).card +
          (B.filter fun v ↦ (rect u).SeeVert (rect v)).card := fun u hu ↦ by
      rw [← card_neighborFinset_eq_degree, isBipartiteWith_neighborFinset hst' hu]
      refine (Finset.card_le_card fun v hv ↦ ?_).trans (Finset.card_union_le _ _)
      rw [Finset.mem_filter] at hv
      have hadj_trvg : (trvgGraph rect).Adj u v := hG ▸ hv.2
      rw [trvgGraph_adj, PlaneRect.see_def] at hadj_trvg
      exact hadj_trvg.2.elim
        (fun h1 ↦ Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv.1, h1⟩))
        (fun h2 ↦ Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv.1, h2⟩))
    have h_sum_deg : G.edgeFinset.card ≤
        (∑ u ∈ A, (B.filter fun v ↦ (rect u).SeeHoriz (rect v)).card) +
          (∑ u ∈ A, (B.filter fun v ↦ (rect u).SeeVert (rect v)).card) := by
      rw [← h_edges, ← Finset.sum_add_distrib]; exact Finset.sum_le_sum h_deg_le
    have h_ab_le : A.card + B.card ≤ Fintype.card V := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_coe.mp hst'.disjoint)]
      exact Finset.card_le_univ (A ∪ B)
    omega

/-- Every finite nonempty bipartite TRVG `G` on `n` vertices has at most `2 * n - 2` edges. -/
theorem card_edgeFinset_le_of_isBipartite_of_isTRVG
    {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hbip : G.IsBipartite) (htrvg : IsTRVG G) :
    G.edgeFinset.card ≤ 2 * Fintype.card V - 2 := by
  have h := card_edgeFinset_add_two_le_of_isBipartite_of_isTRVG hbip htrvg; omega

private noncomputable def fig9BaseRect : Fin 7 → PlaneRect
  | ⟨0, _⟩ => ⟨1 / 2, 3 / 2, 3, 4, by norm_num, by norm_num⟩
  | ⟨1, _⟩ => ⟨3 / 2, 5 / 2, 4, 5, by norm_num, by norm_num⟩
  | ⟨2, _⟩ => ⟨5 / 2, 7 / 2, 1, 2, by norm_num, by norm_num⟩
  | ⟨3, _⟩ => ⟨7 / 2, 9 / 2, 2, 3, by norm_num, by norm_num⟩
  | ⟨4, _⟩ => ⟨2, 3, 5 / 2, 7 / 2, by norm_num, by norm_num⟩
  | ⟨5, _⟩ => ⟨3, 4, 7 / 2, 9 / 2, by norm_num, by norm_num⟩
  | ⟨6, _⟩ => ⟨13 / 10, 2, 9 / 5, 5 / 2, by norm_num, by norm_num⟩

private noncomputable def fig9DiagRect (n k : ℕ) : PlaneRect :=
  let m : ℝ := (max (n - 7) 1 : ℕ)
  have hm : 0 < m := by
    dsimp [m]; exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right (n - 7) 1)
  have hstep : (k : ℝ) / m < ((k : ℝ) + 1) / m := div_lt_div_of_pos_right (by linarith) hm
  ⟨1 / 2 + (4 / 5) * ((k : ℝ) / m), 1 / 2 + (4 / 5) * (((k : ℝ) + 1) / m),
   1 + (4 / 5) * ((k : ℝ) / m), 1 + (4 / 5) * (((k : ℝ) + 1) / m), by linarith, by linarith⟩

/-- Explicit plane rectangle configuration on `Fin n` realizing a bipartite TRVG with `2 * n - 2`
edges for `n ≥ 7`: four red rectangles (`0..3`), three degree-4 green rectangles (`4..6`), and
`n - 7` degree-2 green rectangles subdividing `[1/2, 13/10] × [1, 9/5]` diagonally. -/
noncomputable def fig9Rect (n : ℕ) (i : Fin n) : PlaneRect :=
  if h : i.1 < 7 then fig9BaseRect ⟨i.1, h⟩ else fig9DiagRect n (i.1 - 7)

private lemma fig9DiagRect_bounds {n k : ℕ} (hk : k + 7 < n) :
    1 / 2 ≤ (fig9DiagRect n k).xMin ∧ (fig9DiagRect n k).xMin < (fig9DiagRect n k).xMax ∧
      (fig9DiagRect n k).xMax ≤ 13 / 10 ∧ 1 ≤ (fig9DiagRect n k).yMin ∧
      (fig9DiagRect n k).yMin < (fig9DiagRect n k).yMax ∧ (fig9DiagRect n k).yMax ≤ 9 / 5 := by
  have hm_eq : max (n - 7) 1 = n - 7 := Nat.max_eq_left (by omega)
  have hm_pos : (0 : ℝ) < ((n - 7 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 7 by omega)
  have ht0 : 0 ≤ (k : ℝ) / ((n - 7 : ℕ) : ℝ) := div_nonneg (Nat.cast_nonneg k) hm_pos.le
  have ht1 : ((k : ℝ) + 1) / ((n - 7 : ℕ) : ℝ) ≤ 1 :=
    (div_le_one hm_pos).mpr (by exact_mod_cast (show k + 1 ≤ n - 7 by omega))
  have hlt : (k : ℝ) / ((n - 7 : ℕ) : ℝ) < ((k : ℝ) + 1) / ((n - 7 : ℕ) : ℝ) :=
    div_lt_div_of_pos_right (by linarith) hm_pos
  simp only [fig9DiagRect, hm_eq]
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma fig9DiagRect_mono {n k₁ k₂ : ℕ} (hk : k₁ < k₂) :
    (fig9DiagRect n k₁).xMax ≤ (fig9DiagRect n k₂).xMin ∧
      (fig9DiagRect n k₁).yMax ≤ (fig9DiagRect n k₂).yMin := by
  let m : ℝ := (max (n - 7) 1 : ℕ)
  have hm_pos : 0 < m := by
    dsimp [m]; exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right (n - 7) 1)
  have hle : ((k₁ : ℝ) + 1) / m ≤ (k₂ : ℝ) / m :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hk) hm_pos.le
  simp only [fig9DiagRect]; exact ⟨by linarith, by linarith⟩

private lemma fig9BaseRect_nonOverlapping :
    Pairwise fun a b : Fin 7 ↦ (fig9BaseRect a).NonOverlapping (fig9BaseRect b) := by
  intro a b hab; fin_cases a <;> fin_cases b <;>
    simp_all [fig9BaseRect, PlaneRect.nonOverlapping_iff] <;> norm_num

private lemma fig9BaseRect_see_iff (a b : Fin 7) :
    (fig9BaseRect a).See (fig9BaseRect b) ↔
      a = b ∨ (a.1 < 4 ∧ 4 ≤ b.1) ∨ (b.1 < 4 ∧ 4 ≤ a.1) := by
  fin_cases a <;> fin_cases b <;> simp [fig9BaseRect, PlaneRect.see_iff] <;> norm_num

private lemma fig9Base_diag_nonOverlapping (a : Fin 7) {n k : ℕ} (hk : k + 7 < n) :
    (fig9BaseRect a).NonOverlapping (fig9DiagRect n k) := by
  obtain ⟨hx1, hx2, hx3, hy1, hy2, hy3⟩ := fig9DiagRect_bounds hk
  rw [PlaneRect.nonOverlapping_iff]; fin_cases a <;> simp only [fig9BaseRect]
  · right; right; right; linarith
  all_goals right; left; linarith

private lemma fig9Base_diag_see_iff (a : Fin 7) {n k : ℕ} (hk : k + 7 < n) :
    (fig9BaseRect a).See (fig9DiagRect n k) ↔ a.1 = 0 ∨ a.1 = 2 := by
  obtain ⟨hx1, hx2, hx3, hy1, hy2, hy3⟩ := fig9DiagRect_bounds hk
  rw [PlaneRect.see_iff]; fin_cases a <;> simp only [fig9BaseRect]
  · exact iff_of_true (Or.inr ⟨by linarith, by linarith⟩) (by decide)
  · exact iff_of_false (by push Not; exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩) (by decide)
  · exact iff_of_true (Or.inl ⟨by linarith, by linarith⟩) (by decide)
  all_goals
    exact iff_of_false (by push Not; exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩) (by decide)

/-- The rectangles in `fig9Rect n` are pairwise non-overlapping for every `n`. -/
theorem pairwise_nonOverlapping_fig9Rect (n : ℕ) :
    Pairwise fun i j : Fin n ↦ (fig9Rect n i).NonOverlapping (fig9Rect n j) := by
  intro i j hij; have hne_val : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
  simp only [fig9Rect]; split_ifs with hi hj hj
  · exact fig9BaseRect_nonOverlapping fun h ↦ hne_val (Fin.mk.inj h)
  · exact fig9Base_diag_nonOverlapping ⟨i.1, hi⟩ (by omega)
  · exact (fig9Base_diag_nonOverlapping ⟨j.1, hj⟩ (by omega)).symm
  · rw [PlaneRect.nonOverlapping_iff]
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · left; exact (fig9DiagRect_mono (n := n) (by omega)).1
    · right; left; exact (fig9DiagRect_mono (n := n) (by omega)).1

private lemma trvgGraph_fig9Rect_adj_iff {n : ℕ} (i j : Fin n) :
    (trvgGraph (fig9Rect n)).Adj i j ↔
      (i.1 < 4 ∧ 4 ≤ j.1 ∧ j.1 < 7) ∨ (j.1 < 4 ∧ 4 ≤ i.1 ∧ i.1 < 7) ∨
      ((i.1 = 0 ∨ i.1 = 2) ∧ 7 ≤ j.1) ∨ ((j.1 = 0 ∨ j.1 = 2) ∧ 7 ≤ i.1) := by
  rw [trvgGraph_adj]
  by_cases hij : i = j
  · subst hij; simp only [ne_eq, not_true_eq_false, false_and, false_iff]; omega
  · have hne_val : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
    simp only [hij, ne_eq, not_false_eq_true, true_and, fig9Rect]; split_ifs with hi hj hj
    · have hab : (⟨i.1, hi⟩ : Fin 7) ≠ ⟨j.1, hj⟩ := fun h ↦ hne_val (Fin.mk.inj h)
      rw [fig9BaseRect_see_iff]; simp only [hab, false_or]; omega
    · rw [fig9Base_diag_see_iff ⟨i.1, hi⟩ (by omega)]; dsimp; omega
    · have hsymm : (fig9DiagRect n (i.1 - 7)).See (fig9BaseRect ⟨j.1, hj⟩) ↔
          (fig9BaseRect ⟨j.1, hj⟩).See (fig9DiagRect n (i.1 - 7)) :=
        ⟨PlaneRect.See.symm, PlaneRect.See.symm⟩
      rw [hsymm, fig9Base_diag_see_iff ⟨j.1, hj⟩ (by omega)]; dsimp; omega
    · refine ⟨fun hsee ↦ ?_, fun h ↦ by omega⟩
      rw [PlaneRect.see_iff] at hsee
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · obtain ⟨hx, hy⟩ := fig9DiagRect_mono (n := n) (k₁ := i.1 - 7) (k₂ := j.1 - 7) (by omega)
        rcases hsee with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
      · obtain ⟨hx, hy⟩ := fig9DiagRect_mono (n := n) (k₁ := j.1 - 7) (k₂ := i.1 - 7) (by omega)
        rcases hsee with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith

private lemma isBipartiteWith_trvgGraph_fig9Rect (n : ℕ) :
    (trvgGraph (fig9Rect n)).IsBipartiteWith
      ((Finset.univ.filter fun i : Fin n ↦ 4 ≤ i.1) : Set (Fin n))
      ((Finset.univ.filter fun i : Fin n ↦ i.1 < 4) : Set (Fin n)) where
  disjoint := Set.disjoint_left.mpr fun i hi1 hi2 ↦ by
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2; omega
  mem_of_adj i j hadj := by
    rw [trvgGraph_fig9Rect_adj_iff] at hadj
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; omega

/-- The plane TRVG induced by `fig9Rect n` is bipartite for every `n`. -/
theorem isBipartite_trvgGraph_fig9Rect (n : ℕ) : (trvgGraph (fig9Rect n)).IsBipartite :=
  (isBipartiteWith_trvgGraph_fig9Rect n).isBipartite

/-- Sharpness of the plane bipartite TRVG edge bound for `n ≥ 7`: for every `n ≥ 7`, there exists
a bipartite TRVG on `Fin n` with exactly `2 * n - 2` edges. -/
theorem exists_bipartite_isTRVG_card_edgeFinset_eq {n : ℕ} (hn : 7 ≤ n) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.IsBipartite ∧ IsTRVG G ∧ G.edgeFinset.card = 2 * n - 2 := by
  let G := trvgGraph (fig9Rect n)
  let inst : DecidableRel G.Adj := Classical.decRel G.Adj
  refine ⟨G, inst, isBipartite_trvgGraph_fig9Rect n,
    (isTRVG_def G).symm ▸ ⟨fig9Rect n, pairwise_nonOverlapping_fig9Rect n, rfl⟩, ?_⟩
  let A : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ 4 ≤ i.1
  let B : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < 4
  have hbip : G.IsBipartiteWith (A : Set (Fin n)) (B : Set (Fin n)) :=
    isBipartiteWith_trvgGraph_fig9Rect n
  rw [← isBipartiteWith_sum_degrees_eq_card_edges' hbip]
  let b0 : Fin n := ⟨0, by omega⟩; let b1 : Fin n := ⟨1, by omega⟩
  let b2 : Fin n := ⟨2, by omega⟩; let b3 : Fin n := ⟨3, by omega⟩
  have hB_eq : B = {b0, b1, b2, b3} := by
    ext v; simp only [B, b0, b1, b2, b3, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
  have hB_card : B.card = 4 := by
    rw [hB_eq, Finset.card_insert_of_notMem (by simp [b0, b1, b2, b3, Fin.ext_iff]),
      Finset.card_insert_of_notMem (by simp [b1, b2, b3, Fin.ext_iff]),
      Finset.card_insert_of_notMem (by simp [b2, b3, Fin.ext_iff]), Finset.card_singleton]
  have hA_card : A.card = n - 4 := by
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (p := fun i : Fin n ↦ 4 ≤ i.1)
    simp only [not_le, Finset.card_univ, Fintype.card_fin] at hsum
    change A.card + B.card = n at hsum; omega
  have hdeg_even : ∀ v : Fin n, (v.1 = 0 ∨ v.1 = 2) → G.degree v = n - 4 := fun v hv ↦ by
    have hvB : v ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    rw [← card_neighborFinset_eq_degree, isBipartiteWith_neighborFinset' hbip hvB]
    have hall : A.filter (G.Adj · v) = A := Finset.filter_eq_self.mpr fun u hu ↦ by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rw [show G.Adj u v ↔ (trvgGraph (fig9Rect n)).Adj u v from Iff.rfl,
        trvgGraph_fig9Rect_adj_iff]; omega
    rw [hall, hA_card]
  have hdeg_odd : ∀ v : Fin n, (v.1 = 1 ∨ v.1 = 3) → G.degree v = 3 := fun v hv ↦ by
    have hvB : v ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    rw [← card_neighborFinset_eq_degree, isBipartiteWith_neighborFinset' hbip hvB]
    let g4 : Fin n := ⟨4, by omega⟩; let g5 : Fin n := ⟨5, by omega⟩
    let g6 : Fin n := ⟨6, by omega⟩
    have hthree : A.filter (G.Adj · v) = {g4, g5, g6} := by
      ext u; simp only [A, g4, g5, g6, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
        show G.Adj u v ↔ (trvgGraph (fig9Rect n)).Adj u v from Iff.rfl,
        trvgGraph_fig9Rect_adj_iff]; omega
    rw [hthree, Finset.card_insert_of_notMem (by simp [g4, g5, g6, Fin.ext_iff]),
      Finset.card_insert_of_notMem (by simp [g5, g6, Fin.ext_iff]), Finset.card_singleton]
  rw [hB_eq, Finset.sum_insert (by simp [b0, b1, b2, b3, Fin.ext_iff]),
    Finset.sum_insert (by simp [b1, b2, b3, Fin.ext_iff]),
    Finset.sum_insert (by simp [b2, b3, Fin.ext_iff]), Finset.sum_singleton,
    hdeg_even b0 (Or.inl rfl), hdeg_odd b1 (Or.inl rfl),
    hdeg_even b2 (Or.inr rfl), hdeg_odd b3 (Or.inr rfl)]; omega

/-- For `2 ≤ |V| ≤ 6`, every bipartite simple graph on `V` has strictly fewer than `2 * |V| - 2`
edges (explaining why `n ≥ 7` is necessary for the `2 * n - 2` sharpness bound). -/
theorem card_edgeFinset_lt_of_isBipartite_of_card_le_six
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2 : 2 ≤ Fintype.card V) (h6 : Fintype.card V ≤ 6) (hbip : G.IsBipartite) :
    G.edgeFinset.card < 2 * Fintype.card V - 2 := by
  have h_encard : 4 * G.edgeSet.encard ≤ ENat.card V ^ 2 := hbip.four_mul_encard_edgeSet_le
  rw [← coe_edgeFinset, Set.encard_coe_eq_coe_finsetCard, ENat.card_eq_coe_fintype_card] at h_encard
  norm_cast at h_encard
  have h_quad : Fintype.card V ^ 2 + 12 ≤ 8 * Fintype.card V := by nlinarith
  omega

/-! ### Complete bipartite plane TRVGs and non-converse witness -/

private def completeBipartiteGraphEmbedding {α₁ α₂ β₁ β₂ : Type*} (f : α₁ ↪ α₂) (g : β₁ ↪ β₂) :
    completeBipartiteGraph α₁ β₁ ↪g completeBipartiteGraph α₂ β₂ :=
  ⟨⟨Sum.map f g, f.injective.sumMap g.injective⟩, by intro u v; cases u <;> cases v <;> simp⟩

private def completeBipartiteGraphIso {α₁ α₂ β₁ β₂ : Type*} (f : α₁ ≃ α₂) (g : β₁ ≃ β₂) :
    completeBipartiteGraph α₁ β₁ ≃g completeBipartiteGraph α₂ β₂ :=
  ⟨Equiv.sumCongr f g, by intro u v; cases u <;> cases v <;> simp⟩

private def completeBipartiteGraphComm (α β : Type*) :
    completeBipartiteGraph α β ≃g completeBipartiteGraph β α :=
  ⟨Equiv.sumComm α β, by intro u v; cases u <;> cases v <;> simp [and_comm, or_comm]⟩

private lemma card_edgeFinset_completeBipartiteGraph (α β : Type*) [Fintype α] [Fintype β]
    [DecidableRel (completeBipartiteGraph α β).Adj] :
    (completeBipartiteGraph α β).edgeFinset.card = Fintype.card α * Fintype.card β := by
  have h := encard_edgeSet_completeBipartiteGraph (W₁ := α) (W₂ := β)
  rw [← coe_edgeFinset, Set.encard_coe_eq_coe_finsetCard, ENat.card_eq_coe_fintype_card,
    ENat.card_eq_coe_fintype_card] at h
  exact_mod_cast h

/-- `K_{3,5}` is not a plane TRVG (`15` edges exceed `2 * 8 - 2 = 14`). -/
theorem not_isTRVG_completeBipartiteGraph_three_five :
    ¬ IsTRVG (completeBipartiteGraph (Fin 3) (Fin 5)) := fun htrvg ↦ by
  let _ : DecidableRel (completeBipartiteGraph (Fin 3) (Fin 5)).Adj := Classical.decRel _
  have h := card_edgeFinset_add_two_le_of_isBipartite_of_isTRVG
    (IsBipartite.completeBipartiteGraph (Fin 3) (Fin 5)) htrvg
  rw [card_edgeFinset_completeBipartiteGraph] at h
  simp only [Fintype.card_sum, Fintype.card_fin] at h; omega

/-- `K_{4,4}` is not a plane TRVG (`16` edges exceed `2 * 8 - 2 = 14`). -/
theorem not_isTRVG_completeBipartiteGraph_four_four :
    ¬ IsTRVG (completeBipartiteGraph (Fin 4) (Fin 4)) := fun htrvg ↦ by
  let _ : DecidableRel (completeBipartiteGraph (Fin 4) (Fin 4)).Adj := Classical.decRel _
  have h := card_edgeFinset_add_two_le_of_isBipartite_of_isTRVG
    (IsBipartite.completeBipartiteGraph (Fin 4) (Fin 4)) htrvg
  rw [card_edgeFinset_completeBipartiteGraph] at h
  simp only [Fintype.card_sum, Fintype.card_fin] at h; omega

/-- Non-converse of the plane bipartite TRVG edge bound (`TRVGs.tex:883`): for every `n ≥ 10`,
there exists a bipartite graph on `Fin n` with strictly fewer than `2 * n - 2` edges that is not
a TRVG (constructed by embedding `K_{4,4}` with `n - 8` isolated vertices). -/
theorem exists_bipartite_not_isTRVG_card_edgeFinset_lt {n : ℕ} (hn : 10 ≤ n) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.IsBipartite ∧ ¬ IsTRVG G ∧ G.edgeFinset.card < 2 * n - 2 := by
  let emb : Fin 4 ⊕ Fin 4 ↪ Fin n :=
    ⟨fun | .inl a => ⟨a.1, by omega⟩ | .inr b => ⟨b.1 + 4, by omega⟩, fun x y hxy ↦ by
      rcases x with a | b <;> rcases y with a' | b' <;> simp only [Fin.ext_iff] at hxy
      · exact congrArg Sum.inl (Fin.ext hxy)
      · omega
      · omega
      · exact congrArg Sum.inr (Fin.ext (by omega))⟩
  let H := completeBipartiteGraph (Fin 4) (Fin 4)
  let _ : DecidableRel H.Adj := Classical.decRel _
  refine ⟨H.map emb, inferInstance, ?_, fun htrvg ↦ ?_, ?_⟩
  · refine IsBipartiteWith.isBipartite
      (s := emb '' Set.range Sum.inl) (t := emb '' Set.range Sum.inr) ⟨?_, ?_⟩
    · rw [Set.disjoint_iff_forall_ne]
      rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩ _ ⟨_, ⟨b, rfl⟩, rfl⟩ heq
      exact absurd (emb.injective heq) (by simp)
    · rintro u v ⟨_, x, y, hxy, rfl, rfl⟩
      rcases x with a | b <;> rcases y with a' | b'
      · simp [H] at hxy
      · exact Or.inl ⟨⟨.inl a, ⟨a, rfl⟩, rfl⟩, ⟨.inr b', ⟨b', rfl⟩, rfl⟩⟩
      · exact Or.inr ⟨⟨.inr b, ⟨b, rfl⟩, rfl⟩, ⟨.inl a', ⟨a', rfl⟩, rfl⟩⟩
      · simp [H] at hxy
  · exact not_isTRVG_completeBipartiteGraph_four_four
      (htrvg.of_embedding ⟨emb, by intro x y; simp [H, emb.injective.eq_iff]⟩)
  · rw [card_edgeFinset_map emb H, card_edgeFinset_completeBipartiteGraph]
    simp only [Fintype.card_fin]; omega

/-- Explicit plane rectangle representation of `K_{2,q}`: two non-seeing green bars
`[q, q + 1] × [0, q + 1]` and `[-1, q] × [-1, 0]` meeting only at the corner `(q, 0)`, together
with `q` diagonal unit red squares `[j, j + 1] × [j, j + 1]`. -/
noncomputable def fig10K2qRect (q : ℕ) : Fin 2 ⊕ Fin q → PlaneRect
  | .inl ⟨0, _⟩ => ⟨q, (q : ℝ) + 1, 0, (q : ℝ) + 1, by linarith, by positivity⟩
  | .inl ⟨1, _⟩ => ⟨-1, q, -1, 0, by linarith [Nat.cast_nonneg (α := ℝ) q], by norm_num⟩
  | .inr j => ⟨j.1, (j.1 : ℝ) + 1, j.1, (j.1 : ℝ) + 1, by linarith, by linarith⟩

private lemma fig10K2qRect_inl_inr (q : ℕ) (i : Fin 2) (j : Fin q) :
    (fig10K2qRect q (.inl i)).NonOverlapping (fig10K2qRect q (.inr j)) ∧
      (fig10K2qRect q (.inl i)).See (fig10K2qRect q (.inr j)) := by
  have hj : (j.1 : ℝ) + 1 ≤ q := by exact_mod_cast Nat.succ_le_of_lt j.2
  have hj0 : (0 : ℝ) ≤ j.1 := Nat.cast_nonneg j.1
  rw [PlaneRect.nonOverlapping_iff, PlaneRect.see_iff]
  fin_cases i
  · exact ⟨Or.inr (Or.inl (by simpa [fig10K2qRect] using hj)),
      Or.inl (by simp only [fig10K2qRect]; exact ⟨by linarith, by linarith⟩)⟩
  · exact ⟨Or.inr (Or.inr (Or.inl (by simp [fig10K2qRect]))),
      Or.inr (by simp only [fig10K2qRect]; exact ⟨by linarith, by linarith⟩)⟩

private lemma fig10K2qRect_inr_lt {q : ℕ} {j j' : Fin q} (hlt : j.1 < j'.1) :
    (fig10K2qRect q (.inr j)).NonOverlapping (fig10K2qRect q (.inr j')) ∧
      ¬ (fig10K2qRect q (.inr j)).See (fig10K2qRect q (.inr j')) := by
  have hle : (j.1 : ℝ) + 1 ≤ j'.1 := by exact_mod_cast Nat.succ_le_of_lt hlt
  rw [PlaneRect.nonOverlapping_iff, PlaneRect.see_iff]
  refine ⟨Or.inl (by simpa [fig10K2qRect] using hle), ?_⟩
  simp only [fig10K2qRect]; rintro (⟨_, h2⟩ | ⟨_, h2⟩) <;> linarith

/-- Every complete bipartite graph `K_{2,q}` is a plane TRVG. -/
theorem isTRVG_completeBipartiteGraph_two (q : ℕ) :
    IsTRVG (completeBipartiteGraph (Fin 2) (Fin q)) := by
  rw [isTRVG_def]; refine ⟨fig10K2qRect q, ?_, ?_⟩
  · intro u v huv
    rcases u with i | j <;> rcases v with i' | j'
    · rw [PlaneRect.nonOverlapping_iff]
      fin_cases i <;> fin_cases i'
      · exact absurd rfl huv
      · right; left; simp [fig10K2qRect]
      · left; simp [fig10K2qRect]
      · exact absurd rfl huv
    · exact (fig10K2qRect_inl_inr q i j').1
    · exact (fig10K2qRect_inl_inr q i' j).1.symm
    · rcases lt_or_gt_of_ne (fun h ↦ huv (congrArg Sum.inr (Fin.ext h))) with hlt | hgt
      · exact (fig10K2qRect_inr_lt hlt).1
      · exact (fig10K2qRect_inr_lt hgt).1.symm
  · ext u v; rw [completeBipartiteGraph_adj, trvgGraph_adj]
    rcases u with i | j <;> rcases v with i' | j'
    · simp only [Sum.isLeft_inl, Sum.isRight_inl, PlaneRect.see_iff]
      refine ⟨by simp, fun ⟨hne, hsee⟩ ↦ ?_⟩
      fin_cases i <;> fin_cases i' <;> simp_all [fig10K2qRect]
    · simp [fig10K2qRect_inl_inr q i j']
    · simp [(fig10K2qRect_inl_inr q i' j).2.symm]
    · simp only [Sum.isLeft_inr, Sum.isRight_inr]
      refine ⟨by simp, fun ⟨hne, hsee⟩ ↦ ?_⟩
      rcases lt_or_gt_of_ne (fun h ↦ hne (congrArg Sum.inr (Fin.ext h))) with hlt | hgt
      · exact False.elim ((fig10K2qRect_inr_lt hlt).2 hsee)
      · exact False.elim ((fig10K2qRect_inr_lt hgt).2 hsee.symm)

/-- Every complete bipartite graph `K_{p,q}` with `p ≤ 2` is a plane TRVG. -/
theorem isTRVG_completeBipartiteGraph_of_le_two {p q : ℕ} (hp : p ≤ 2) :
    IsTRVG (completeBipartiteGraph (Fin p) (Fin q)) :=
  (isTRVG_completeBipartiteGraph_two q).of_embedding
    (completeBipartiteGraphEmbedding (Fin.castLEEmb hp) (Function.Embedding.refl _))

/-- Explicit plane rectangle representation of `K_{3,4}` using the coordinates of the third panel
in `TRVGs.tex:918–924`. -/
noncomputable def fig10K34Rect : Fin 3 ⊕ Fin 4 → PlaneRect
  | .inl ⟨0, _⟩ => ⟨21 / 2, 23 / 2, -3 / 2, -1 / 2, by norm_num, by norm_num⟩
  | .inl ⟨1, _⟩ => ⟨23 / 2, 25 / 2, -1 / 2, 1 / 2, by norm_num, by norm_num⟩
  | .inl ⟨2, _⟩ => ⟨19 / 2, 21 / 2, -5 / 2, -3 / 2, by norm_num, by norm_num⟩
  | .inr ⟨0, _⟩ => ⟨9, 10, -1, 0, by norm_num, by norm_num⟩
  | .inr ⟨1, _⟩ => ⟨10, 11, 0, 1, by norm_num, by norm_num⟩
  | .inr ⟨2, _⟩ => ⟨11, 12, -3, -2, by norm_num, by norm_num⟩
  | .inr ⟨3, _⟩ => ⟨12, 13, -2, -1, by norm_num, by norm_num⟩

/-- `K_{3,4}` is a plane TRVG. -/
theorem isTRVG_completeBipartiteGraph_three_four :
    IsTRVG (completeBipartiteGraph (Fin 3) (Fin 4)) := by
  rw [isTRVG_def]; refine ⟨fig10K34Rect, ?_, ?_⟩
  · intro u v huv; rcases u with i | j <;> rcases v with i' | j'
    · fin_cases i <;> fin_cases i' <;>
        simp_all [fig10K34Rect, PlaneRect.nonOverlapping_iff] <;> norm_num
    · fin_cases i <;> fin_cases j' <;>
        simp [fig10K34Rect, PlaneRect.nonOverlapping_iff] <;> norm_num
    · fin_cases j <;> fin_cases i' <;>
        simp [fig10K34Rect, PlaneRect.nonOverlapping_iff] <;> norm_num
    · fin_cases j <;> fin_cases j' <;> simp_all [fig10K34Rect, PlaneRect.nonOverlapping_iff]
  · ext u v; rw [completeBipartiteGraph_adj, trvgGraph_adj]
    rcases u with i | j <;> rcases v with i' | j'
    · fin_cases i <;> fin_cases i' <;> simp [fig10K34Rect, PlaneRect.see_iff] <;> norm_num
    · fin_cases i <;> fin_cases j' <;> simp [fig10K34Rect, PlaneRect.see_iff] <;> norm_num
    · fin_cases j <;> fin_cases i' <;> simp [fig10K34Rect, PlaneRect.see_iff] <;> norm_num
    · fin_cases j <;> fin_cases j' <;> simp [fig10K34Rect, PlaneRect.see_iff] <;> norm_num

/-- `K_{3,3}` is a plane TRVG (as an induced subgraph of `K_{3,4}`). -/
theorem isTRVG_completeBipartiteGraph_three_three :
    IsTRVG (completeBipartiteGraph (Fin 3) (Fin 3)) :=
  isTRVG_completeBipartiteGraph_three_four.of_embedding
    (completeBipartiteGraphEmbedding (Function.Embedding.refl _) (Fin.castLEEmb (by decide)))

/-- Classification of complete bipartite plane TRVGs `K_{p,q}` for `p ≤ q`:
`K_{p,q}` is a plane TRVG if and only if `p ≤ 2` or `(p, q) ∈ {(3, 3), (3, 4)}`. -/
theorem isTRVG_completeBipartiteGraph_iff {p q : ℕ} (hpq : p ≤ q) :
    IsTRVG (completeBipartiteGraph (Fin p) (Fin q)) ↔
      p ≤ 2 ∨ (p = 3 ∧ q = 3) ∨ (p = 3 ∧ q = 4) := by
  refine ⟨fun htrvg ↦ ?_, ?_⟩
  · by_contra hnot
    rcases (show (p = 3 ∧ 5 ≤ q) ∨ 4 ≤ p by omega) with ⟨rfl, hq5⟩ | hp4
    · exact not_isTRVG_completeBipartiteGraph_three_five <| htrvg.of_embedding <|
        completeBipartiteGraphEmbedding (Function.Embedding.refl _) (Fin.castLEEmb hq5)
    · exact not_isTRVG_completeBipartiteGraph_four_four <| htrvg.of_embedding <|
        completeBipartiteGraphEmbedding (Fin.castLEEmb hp4) (Fin.castLEEmb (hp4.trans hpq))
  · rintro (hp2 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact isTRVG_completeBipartiteGraph_of_le_two hp2
    · exact isTRVG_completeBipartiteGraph_three_three
    · exact isTRVG_completeBipartiteGraph_three_four

/-- Classification of complete bipartite plane TRVGs `completeBipartiteGraph α β` on finite vertex
types satisfying `|α| ≤ |β|`. -/
theorem isTRVG_completeBipartiteGraph_iff_of_card_le {α β : Type*} [Fintype α] [Fintype β]
    (hpq : Fintype.card α ≤ Fintype.card β) :
    IsTRVG (completeBipartiteGraph α β) ↔
      Fintype.card α ≤ 2 ∨ (Fintype.card α = 3 ∧ Fintype.card β = 3) ∨
        (Fintype.card α = 3 ∧ Fintype.card β = 4) := by
  rw [Iso.isTRVG_iff (completeBipartiteGraphIso (Fintype.equivFin α) (Fintype.equivFin β))]
  exact isTRVG_completeBipartiteGraph_iff hpq

/-- Unconditional classification of complete bipartite plane TRVGs `completeBipartiteGraph α β`
on arbitrary finite vertex types `α` and `β`. -/
theorem isTRVG_completeBipartiteGraph_iff_card {α β : Type*} [Fintype α] [Fintype β] :
    IsTRVG (completeBipartiteGraph α β) ↔
      Fintype.card α ≤ 2 ∨ Fintype.card β ≤ 2 ∨
        (Fintype.card α = 3 ∧ Fintype.card β = 3) ∨ (Fintype.card α = 3 ∧ Fintype.card β = 4) ∨
        (Fintype.card α = 4 ∧ Fintype.card β = 3) := by
  rcases le_total (Fintype.card α) (Fintype.card β) with hab | hba
  · rw [isTRVG_completeBipartiteGraph_iff_of_card_le hab]; omega
  · rw [Iso.isTRVG_iff (completeBipartiteGraphComm α β),
      isTRVG_completeBipartiteGraph_iff_of_card_le hba]; omega

end Papers.arxiv_2506_14522
