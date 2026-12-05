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

public import Papers.arxiv_2506_14522.BipartitePlane
public import Papers.arxiv_2506_14522.TorusAndCycleDefs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Torus Bipartite Transparent Rectangle Visibility Graphs

Maximum edge density and complete bipartite classification for transparent rectangle visibility
graphs with respect to the flat torus $\mathbb{T}^2 = (\mathbb{R}/\mathbb{Z})^2$, following
Section 5 of `TRVGs.tex` (`arXiv:2506.14522`).

## Main declarations

- **Lemma 9 (torus bipartite visibility bounds)**: `torus_sum_card_seeHoriz_le`,
  `torus_sum_card_seeHoriz_sub_le`, `torus_sum_card_seeVert_le`, `torus_sum_card_seeVert_sub_le`,
  `isBipartiteWith_torusTrvgGraph_sum_seeHoriz_le`, `isBipartiteWith_torusTrvgGraph_sum_seeVert_le`.
- **Theorem 4 (torus bipartite edge bound & Figure 11 sharpness)**:
  `card_edgeFinset_le_of_isBipartite_of_isTorusTRVG`, `fig11Rect`,
  `pairwise_nonOverlapping_fig11Rect`, `isBipartite_torusTrvgGraph_fig11Rect`,
  `exists_bipartite_isTorusTRVG_card_edgeFinset_eq`,
  `card_edgeFinset_lt_of_isBipartite_of_card_le_seven`.
- **Theorem 5 (complete bipartite torus TRVGs & Figure 12)**:
  `isTorusTRVG_completeBipartiteGraph_of_le_two`, `isTorusTRVG_completeBipartiteGraph_three_three`,
  `isTorusTRVG_completeBipartiteGraph_three_four`, `fig12K36Rect`,
  `isTorusTRVG_completeBipartiteGraph_three_six`, `isTorusTRVG_completeBipartiteGraph_three_five`,
  `fig12K44Rect`, `isTorusTRVG_completeBipartiteGraph_four_four`,
  `not_isTorusTRVG_completeBipartiteGraph_three_seven`,
  `not_isTorusTRVG_completeBipartiteGraph_four_five`, `isTorusTRVG_completeBipartiteGraph_iff`,
  `isTorusTRVG_completeBipartiteGraph_iff_of_card_le`,
  `isTorusTRVG_completeBipartiteGraph_iff_card`.

## Source correspondence

Corresponds to `\label{lemma:gseertorus}` (`TRVGs.tex:966–970`), `\label{thm:bipartTRVGtorus}` and
`\label{fig:n-4and4torus}` (`TRVGs.tex:161–163, 974–1010`), and `\label{thm:compbiptorus}` and
`\label{fig:k36}` (`TRVGs.tex:165–167, 1012–1063`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_14522

open SimpleGraph

/-! ### Lemma 9: Torus horizontal and vertical bipartite visibility sum bounds -/

/-- Lemma 9 (`\label{lemma:gseertorus}`, `TRVGs.tex:966–970`): if finite families
`g : P → TorusRect` of green rectangles and `r : Q → TorusRect` of red rectangles on the torus are
each pairwise horizontally non-seeing, then `∑ i, α i ≤ |Q| + |P|`. -/
theorem torus_sum_card_seeHoriz_le {P Q : Type*} [Fintype P] [Fintype Q]
    (g : P → TorusRect) (r : Q → TorusRect)
    [inst : ∀ i, DecidablePred fun j : Q ↦ (g i).SeeHoriz (r j)]
    (hg : Pairwise fun i₁ i₂ ↦ ¬ (g i₁).SeeHoriz (g i₂))
    (hr : Pairwise fun j₁ j₂ ↦ ¬ (r j₁).SeeHoriz (r j₂)) :
    (∑ i : P, (Finset.univ.filter fun j : Q ↦ (g i).SeeHoriz (r j)).card) ≤
      Fintype.card Q + Fintype.card P := by
  let _ : DecidableEq P := Classical.decEq P; let _ : DecidableEq Q := Classical.decEq Q
  let e : P → AddCircle (1 : ℝ) := fun i ↦ QuotientAddGroup.mk (g i).y0
  let _ : ∀ j : Q, DecidablePred fun i : P ↦ (g i).SeeHoriz (r j) := fun j i ↦ inst i j
  let _ : ∀ j : Q, DecidablePred fun i : P ↦ e i ∈ torusArc (r j).y0 (r j).h :=
    fun _ ↦ Classical.decPred _
  let S : Q → Finset P := fun j ↦ Finset.univ.filter fun i : P ↦ (g i).SeeHoriz (r j)
  let E : Q → Finset P := fun j ↦ Finset.univ.filter fun i : P ↦ e i ∈ torusArc (r j).y0 (r j).h
  have h_straddle : ∀ (j : Q) {i : P}, i ∈ S j \ E j →
      ∃ k : ℤ, (g i).y0 - (k : ℝ) ≤ (r j).y0 ∧ (r j).y0 < (g i).y0 - (k : ℝ) + (g i).h := by
    intro j i hi; rcases Finset.mem_sdiff.mp hi with ⟨hiS, hiE⟩
    rcases (TorusRect.seeHoriz_iff (g i) (r j)).mp (Finset.mem_filter.mp hiS).2 with ⟨k, hk1, hk2⟩
    refine ⟨k, le_of_not_gt fun hgt ↦ hiE (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩),
      by linarith⟩
    refine (torusArc_def _ _) ▸ ⟨(g i).y0 - (k : ℝ), ⟨hgt, by linarith⟩, ?_⟩
    exact QuotientAddGroup.eq_iff_sub_mem.mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨-k, by simp⟩)
  have h_sdiff_le : ∀ j : Q, (S j \ E j).card ≤ 1 := fun j ↦
    Finset.card_le_one_iff.mpr fun {i₁ i₂} hi₁ hi₂ ↦ by
      by_contra hne
      obtain ⟨k₁, h1le, h1gt⟩ := h_straddle j hi₁; obtain ⟨k₂, h2le, h2gt⟩ := h_straddle j hi₂
      exact hg hne ((TorusRect.seeHoriz_iff (g i₁) (g i₂)).mpr
        ⟨k₁ - k₂, by push_cast; linarith, by push_cast; linarith⟩)
  have h_card_S : ∀ j : Q, (S j).card ≤ (E j).card + 1 := fun j ↦ by
    have hsd := Finset.card_sdiff_add_card_inter (S j) (E j)
    have hint : (S j ∩ E j).card ≤ (E j).card := Finset.card_le_card Finset.inter_subset_right
    have h1 := h_sdiff_le j; omega
  have hE_disj : ((Finset.univ : Finset Q) : Set Q).PairwiseDisjoint E := fun j₁ _ j₂ _ hjne ↦
    Finset.disjoint_left.mpr fun i hi1 hi2 ↦ hr hjne <| (TorusRect.seeHoriz_def _ _).symm ▸
      Set.not_disjoint_iff.mpr ⟨e i, (Finset.mem_filter.mp hi1).2, (Finset.mem_filter.mp hi2).2⟩
  have hE_sum : ∑ j : Q, (E j).card ≤ Fintype.card P := by
    rw [← Finset.card_biUnion hE_disj]; exact Finset.card_le_univ _
  have h_swap : (∑ i : P, (Finset.univ.filter fun j : Q ↦ (g i).SeeHoriz (r j)).card) =
      ∑ j : Q, (S j).card := by simp only [S, Finset.card_filter]; exact Finset.sum_comm
  have hS_sum : ∑ j : Q, (S j).card ≤ ∑ j : Q, ((E j).card + 1) :=
    Finset.sum_le_sum fun j _ ↦ h_card_S j
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hS_sum
  omega

/-- Integer difference form of Lemma 9 (`TRVGs.tex:969`): `(∑ i, α i) - |P| ≤ |Q|`. -/
theorem torus_sum_card_seeHoriz_sub_le {P Q : Type*} [Fintype P] [Fintype Q]
    (g : P → TorusRect) (r : Q → TorusRect) [∀ i, DecidablePred fun j : Q ↦ (g i).SeeHoriz (r j)]
    (hg : Pairwise fun i₁ i₂ ↦ ¬ (g i₁).SeeHoriz (g i₂))
    (hr : Pairwise fun j₁ j₂ ↦ ¬ (r j₁).SeeHoriz (r j₂)) :
    ((∑ i : P, (Finset.univ.filter fun j : Q ↦ (g i).SeeHoriz (r j)).card : ℕ) : ℤ) -
      Fintype.card P ≤ Fintype.card Q := by
  have h := torus_sum_card_seeHoriz_le g r hg hr; omega

/-- Vertical counterpart of `torus_sum_card_seeHoriz_le` via `TorusRect.swap`: if `g` and `r` are
each pairwise vertically non-seeing, then `∑ i, β i ≤ |Q| + |P|`. -/
theorem torus_sum_card_seeVert_le {P Q : Type*} [Fintype P] [Fintype Q]
    (g : P → TorusRect) (r : Q → TorusRect) [∀ i, DecidablePred fun j : Q ↦ (g i).SeeVert (r j)]
    (hg : Pairwise fun i₁ i₂ ↦ ¬ (g i₁).SeeVert (g i₂))
    (hr : Pairwise fun j₁ j₂ ↦ ¬ (r j₁).SeeVert (r j₂)) :
    (∑ i : P, (Finset.univ.filter fun j : Q ↦ (g i).SeeVert (r j)).card) ≤
      Fintype.card Q + Fintype.card P := by
  let g' : P → TorusRect := fun i ↦ (g i).swap; let r' : Q → TorusRect := fun j ↦ (r j).swap
  let _ : ∀ i, DecidablePred fun j : Q ↦ (g' i).SeeHoriz (r' j) := fun _ ↦ Classical.decPred _
  have hg' : Pairwise fun i₁ i₂ ↦ ¬ (g' i₁).SeeHoriz (g' i₂) := fun _ _ hne ↦ by
    simpa [g', TorusRect.seeHoriz_swap_iff] using hg hne
  have hr' : Pairwise fun j₁ j₂ ↦ ¬ (r' j₁).SeeHoriz (r' j₂) := fun _ _ hne ↦ by
    simpa [r', TorusRect.seeHoriz_swap_iff] using hr hne
  have h_eq : ∀ i : P, (Finset.univ.filter fun j : Q ↦ (g i).SeeVert (r j)).card =
      (Finset.univ.filter fun j : Q ↦ (g' i).SeeHoriz (r' j)).card := fun i ↦ by
    congr 1; ext j; simp [g', r', TorusRect.seeHoriz_swap_iff]
  simpa [h_eq] using torus_sum_card_seeHoriz_le g' r' hg' hr'

/-- Integer difference form of Lemma 9 (vertical): `(∑ i, β i) - |P| ≤ |Q|`. -/
theorem torus_sum_card_seeVert_sub_le {P Q : Type*} [Fintype P] [Fintype Q]
    (g : P → TorusRect) (r : Q → TorusRect) [∀ i, DecidablePred fun j : Q ↦ (g i).SeeVert (r j)]
    (hg : Pairwise fun i₁ i₂ ↦ ¬ (g i₁).SeeVert (g i₂))
    (hr : Pairwise fun j₁ j₂ ↦ ¬ (r j₁).SeeVert (r j₂)) :
    ((∑ i : P, (Finset.univ.filter fun j : Q ↦ (g i).SeeVert (r j)).card : ℕ) : ℤ) -
      Fintype.card P ≤ Fintype.card Q := by
  have h := torus_sum_card_seeVert_le g r hg hr; omega

private lemma not_torus_see_of_mem_part_left {V : Type*} {rect : V → TorusRect} {A B : Set V}
    (hbip : (torusTrvgGraph rect).IsBipartiteWith A B) {u₁ u₂ : V} (hu₁ : u₁ ∈ A) (hu₂ : u₂ ∈ A)
    (hne : u₁ ≠ u₂) : ¬ (rect u₁).See (rect u₂) := fun hsee ↦
  Set.disjoint_left.mp hbip.disjoint hu₂
    (hbip.mem_of_mem_adj hu₁ (torusTrvgGraph_adj.mpr ⟨hne, hsee⟩))

/-- Horizontal Lemma 9 specialized to a bipartition `(A, B)` of `torusTrvgGraph rect`. -/
theorem isBipartiteWith_torusTrvgGraph_sum_seeHoriz_le {V : Type*} (rect : V → TorusRect)
    {A B : Finset V} [∀ u, DecidablePred fun v : V ↦ (rect u).SeeHoriz (rect v)]
    (hbip : (torusTrvgGraph rect).IsBipartiteWith (A : Set V) (B : Set V)) :
    (∑ u ∈ A, (B.filter fun v ↦ (rect u).SeeHoriz (rect v)).card) ≤ B.card + A.card := by
  let _ : ∀ i : A, DecidablePred fun j : B ↦ (rect i.1).SeeHoriz (rect j.1) :=
    fun i j ↦ inferInstanceAs (Decidable ((rect i.1).SeeHoriz (rect j.1)))
  have hg : Pairwise fun i₁ i₂ : A ↦ ¬ (rect i₁.1).SeeHoriz (rect i₂.1) := fun i₁ i₂ hne hh ↦
    not_torus_see_of_mem_part_left hbip i₁.2 i₂.2 (Subtype.coe_ne_coe.mpr hne)
      ((TorusRect.see_def _ _).symm ▸ Or.inl hh)
  have hr : Pairwise fun j₁ j₂ : B ↦ ¬ (rect j₁.1).SeeHoriz (rect j₂.1) := fun j₁ j₂ hne hh ↦
    not_torus_see_of_mem_part_left hbip.symm j₁.2 j₂.2 (Subtype.coe_ne_coe.mpr hne)
      ((TorusRect.see_def _ _).symm ▸ Or.inl hh)
  have h := torus_sum_card_seeHoriz_le (fun i : A ↦ rect i.1) (fun j : B ↦ rect j.1) hg hr
  have h_card : ∀ i : A, (Finset.univ.filter fun j : B ↦ (rect i.1).SeeHoriz (rect j.1)).card =
      (B.filter fun v ↦ (rect i.1).SeeHoriz (rect v)).card := fun i ↦
    Finset.card_bij (fun j _ ↦ j.1)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨j.2, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ hval ↦ Subtype.ext hval)
      (fun v hv ↦ ⟨⟨v, (Finset.mem_filter.mp hv).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩, rfl⟩)
  simp only [h_card, Fintype.card_coe] at h
  rwa [Finset.univ_eq_attach, Finset.sum_attach A (fun u ↦
    (B.filter fun v ↦ (rect u).SeeHoriz (rect v)).card)] at h

/-- Vertical Lemma 9 specialized to a bipartition `(A, B)` of `torusTrvgGraph rect`. -/
theorem isBipartiteWith_torusTrvgGraph_sum_seeVert_le {V : Type*} (rect : V → TorusRect)
    {A B : Finset V} [∀ u, DecidablePred fun v : V ↦ (rect u).SeeVert (rect v)]
    (hbip : (torusTrvgGraph rect).IsBipartiteWith (A : Set V) (B : Set V)) :
    (∑ u ∈ A, (B.filter fun v ↦ (rect u).SeeVert (rect v)).card) ≤ B.card + A.card := by
  let rect' : V → TorusRect := fun v ↦ (rect v).swap
  let _ : ∀ u, DecidablePred fun v : V ↦ (rect' u).SeeHoriz (rect' v) := fun _ ↦ Classical.decPred _
  have h_eq_graph : torusTrvgGraph rect' = torusTrvgGraph rect := by
    ext u v; simp [rect', TorusRect.see_swap_iff]
  have h := isBipartiteWith_torusTrvgGraph_sum_seeHoriz_le rect' (h_eq_graph.symm ▸ hbip)
  have h_filt : ∀ u : V, (B.filter fun v ↦ (rect u).SeeVert (rect v)).card =
      (B.filter fun v ↦ (rect' u).SeeHoriz (rect' v)).card := fun u ↦ by
    congr 1; ext v; simp [rect', TorusRect.seeHoriz_swap_iff]
  simpa [h_filt] using h

/-! ### Theorem 4: Edge upper bound and sharpness for torus bipartite TRVGs -/

/-- Theorem 4 upper bound (`\label{thm:bipartTRVGtorus}`, `TRVGs.tex:161–163, 974–980`): every
finite bipartite torus TRVG `G` satisfies `|E(G)| ≤ 2 |V|`. -/
theorem card_edgeFinset_le_of_isBipartite_of_isTorusTRVG {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hbip : G.IsBipartite) (htrvg : IsTorusTRVG G) :
    G.edgeFinset.card ≤ 2 * Fintype.card V := by
  rw [isTorusTRVG_def] at htrvg; rcases htrvg with ⟨rect, _, hG⟩
  obtain ⟨s, t, hst⟩ := hbip.exists_isBipartiteWith
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidablePred (· ∈ s) := Classical.decPred _
  let _ : DecidablePred (· ∈ t) := Classical.decPred _
  let A : Finset V := s.toFinset; let B : Finset V := t.toFinset
  have hst' : G.IsBipartiteWith (A : Set V) (B : Set V) := by simpa [A, B] using hst
  let _ : ∀ u, DecidablePred fun v : V ↦ (rect u).SeeHoriz (rect v) := fun _ ↦ Classical.decPred _
  let _ : ∀ u, DecidablePred fun v : V ↦ (rect u).SeeVert (rect v) := fun _ ↦ Classical.decPred _
  have hh := isBipartiteWith_torusTrvgGraph_sum_seeHoriz_le rect (hG ▸ hst')
  have hv := isBipartiteWith_torusTrvgGraph_sum_seeVert_le rect (hG ▸ hst')
  have h_deg_le : ∀ u ∈ A, G.degree u ≤
      (B.filter fun v ↦ (rect u).SeeHoriz (rect v)).card +
        (B.filter fun v ↦ (rect u).SeeVert (rect v)).card := fun u hu ↦ by
    rw [← card_neighborFinset_eq_degree, isBipartiteWith_neighborFinset hst' hu]
    refine (Finset.card_le_card fun v hv ↦ ?_).trans (Finset.card_union_le _ _)
    have hadj : (torusTrvgGraph rect).Adj u v := hG ▸ (Finset.mem_filter.mp hv).2
    rw [torusTrvgGraph_adj, TorusRect.see_def] at hadj
    exact hadj.2.elim
      (fun h1 ↦ Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, h1⟩))
      (fun h2 ↦ Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, h2⟩))
  have h_sum_deg : G.edgeFinset.card ≤ (∑ u ∈ A, (B.filter fun v ↦ (rect u).SeeHoriz (rect v)).card)
      + ∑ u ∈ A, (B.filter fun v ↦ (rect u).SeeVert (rect v)).card := by
    rw [← isBipartiteWith_sum_degrees_eq_card_edges hst', ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum h_deg_le
  have h_ab_le : A.card + B.card ≤ Fintype.card V :=
    (Finset.card_union_of_disjoint (Finset.disjoint_coe.mp hst'.disjoint)).symm ▸
      Finset.card_le_univ (A ∪ B)
  omega

/-! ### Quantifier-free and discrete-grid torus visibility helpers -/

private lemma not_disjoint_torusArc_iff_of_Ico_unit {a w b w' : ℝ}
    (hw0 : 0 < w) (hw1 : w < 1) (hw'0 : 0 < w') (hw'1 : w' < 1)
    (ha0 : 0 ≤ a) (ha1 : a < 1) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    ¬ Disjoint (torusArc a w) (torusArc b w') ↔
      (a < b - 1 + w' ∧ b - 1 < a + w) ∨ (a < b + w' ∧ b < a + w) ∨
      (a < b + 1 + w' ∧ b + 1 < a + w) := by
  rw [not_disjoint_torusArc_iff hw0 hw'0]; refine ⟨?_, ?_⟩
  · rintro ⟨k, h1, h2⟩
    have hk_ge : -2 < k := by exact_mod_cast (by linarith : (-2 : ℝ) < k)
    have hk_le : k < 2 := by exact_mod_cast (by linarith : (k : ℝ) < 2)
    rcases (show k = -1 ∨ k = 0 ∨ k = 1 by omega) with rfl | rfl | rfl
    · left; simp only [Int.cast_neg, Int.cast_one] at h1 h2; exact ⟨by linarith, by linarith⟩
    · right; left; exact ⟨by simpa using h1, by simpa using h2⟩
    · right; right; exact ⟨by simpa using h1, by simpa using h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨-1, by push_cast; linarith, by push_cast; linarith⟩
    · exact ⟨0, by simpa using h1, by simpa using h2⟩
    · exact ⟨1, by push_cast; linarith, by push_cast; linarith⟩

private def gridArcSee (N a₁ w₁ a₂ w₂ : ℕ) : Prop :=
  (a₁ + N < a₂ + w₂ ∧ a₂ < a₁ + N + w₁) ∨ (a₁ < a₂ + w₂ ∧ a₂ < a₁ + w₁) ∨
  (a₁ < a₂ + N + w₂ ∧ a₂ + N < a₁ + w₁)

private instance instDecidableGridArcSee (N a₁ w₁ a₂ w₂ : ℕ) :
    Decidable (gridArcSee N a₁ w₁ a₂ w₂) := by unfold gridArcSee; infer_instance

private abbrev GridCoords (N : ℕ) : Type :=
  { c : ℕ × ℕ × ℕ × ℕ //
    c.1 < N ∧ 0 < c.2.1 ∧ c.2.1 < N ∧ c.2.2.1 < N ∧ 0 < c.2.2.2 ∧ c.2.2.2 < N }

private abbrev mkGrid {N : ℕ} (x w y h : ℕ)
    (hc : x < N ∧ 0 < w ∧ w < N ∧ y < N ∧ 0 < h ∧ h < N := by decide) : GridCoords N :=
  ⟨(x, w, y, h), hc⟩

private noncomputable def gridToTorusRect {N : ℕ} (g : GridCoords N) : TorusRect :=
  have hN : (0 : ℝ) < N := by exact_mod_cast (lt_trans g.2.2.1 g.2.2.2.1)
  ⟨(g.1.1 : ℝ) / N, (g.1.2.1 : ℝ) / N, (g.1.2.2.1 : ℝ) / N, (g.1.2.2.2 : ℝ) / N,
    div_pos (by exact_mod_cast g.2.2.1) hN, (div_lt_one hN).mpr (by exact_mod_cast g.2.2.2.1),
    div_pos (by exact_mod_cast g.2.2.2.2.2.1) hN,
    (div_lt_one hN).mpr (by exact_mod_cast g.2.2.2.2.2.2)⟩

private lemma not_disjoint_torusArc_div_iff_gridArcSee {N a₁ w₁ a₂ w₂ : ℕ}
    (ha₁ : a₁ < N) (hw₁0 : 0 < w₁) (hw₁N : w₁ < N)
    (ha₂ : a₂ < N) (hw₂0 : 0 < w₂) (hw₂N : w₂ < N) :
    ¬ Disjoint (torusArc ((a₁ : ℝ) / N) ((w₁ : ℝ) / N))
        (torusArc ((a₂ : ℝ) / N) ((w₂ : ℝ) / N)) ↔ gridArcSee N a₁ w₁ a₂ w₂ := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (lt_trans hw₁0 hw₁N)
  rw [not_disjoint_torusArc_iff_of_Ico_unit
    (div_pos (by exact_mod_cast hw₁0) hN) ((div_lt_one hN).mpr (by exact_mod_cast hw₁N))
    (div_pos (by exact_mod_cast hw₂0) hN) ((div_lt_one hN).mpr (by exact_mod_cast hw₂N))
    (by positivity) ((div_lt_one hN).mpr (by exact_mod_cast ha₁))
    (by positivity) ((div_lt_one hN).mpr (by exact_mod_cast ha₂))]
  have h_mul (u v : ℝ) : u < v ↔ u * N < v * N :=
    ⟨fun h ↦ mul_lt_mul_of_pos_right h hN, fun h ↦ lt_of_mul_lt_mul_right h hN.le⟩
  simp +singlePass only [h_mul]
  simp only [sub_mul, add_mul, one_mul, div_mul_cancel₀ _ hN.ne', gridArcSee]
  have h1 : ((a₁ : ℝ) < a₂ - N + w₂) ↔ a₁ + N < a₂ + w₂ := by
    rw [← Nat.cast_lt (α := ℝ)]; push_cast; constructor <;> intro h <;> linarith
  have h2 : ((a₂ : ℝ) - N < a₁ + w₁) ↔ a₂ < a₁ + N + w₁ := by
    rw [← Nat.cast_lt (α := ℝ)]; push_cast; constructor <;> intro h <;> linarith
  rw [h1, h2]; simp only [← Nat.cast_add, Nat.cast_lt]

private lemma gridToTorusRect_nonOverlapping_iff {N : ℕ} (g₁ g₂ : GridCoords N) :
    (gridToTorusRect g₁).NonOverlapping (gridToTorusRect g₂) ↔
      ¬ (gridArcSee N g₁.1.2.2.1 g₁.1.2.2.2 g₂.1.2.2.1 g₂.1.2.2.2 ∧
        gridArcSee N g₁.1.1 g₁.1.2.1 g₂.1.1 g₂.1.2.1) := by
  rw [TorusRect.nonOverlapping_iff_not_seeHoriz_or_not_seeVert, TorusRect.seeHoriz_def,
    TorusRect.seeVert_def]; dsimp only [gridToTorusRect]
  rw [not_disjoint_torusArc_div_iff_gridArcSee g₁.2.2.2.2.1 g₁.2.2.2.2.2.1 g₁.2.2.2.2.2.2
      g₂.2.2.2.2.1 g₂.2.2.2.2.2.1 g₂.2.2.2.2.2.2,
    not_disjoint_torusArc_div_iff_gridArcSee g₁.2.1 g₁.2.2.1 g₁.2.2.2.1 g₂.2.1 g₂.2.2.1 g₂.2.2.2.1]

private lemma gridToTorusRect_see_iff {N : ℕ} (g₁ g₂ : GridCoords N) :
    (gridToTorusRect g₁).See (gridToTorusRect g₂) ↔
      gridArcSee N g₁.1.2.2.1 g₁.1.2.2.2 g₂.1.2.2.1 g₂.1.2.2.2 ∨
        gridArcSee N g₁.1.1 g₁.1.2.1 g₂.1.1 g₂.1.2.1 := by
  rw [TorusRect.see_def, TorusRect.seeHoriz_def, TorusRect.seeVert_def]
  dsimp only [gridToTorusRect]
  rw [not_disjoint_torusArc_div_iff_gridArcSee g₁.2.2.2.2.1 g₁.2.2.2.2.2.1 g₁.2.2.2.2.2.2
      g₂.2.2.2.2.1 g₂.2.2.2.2.2.1 g₂.2.2.2.2.2.2,
    not_disjoint_torusArc_div_iff_gridArcSee g₁.2.1 g₁.2.2.1 g₁.2.2.2.1 g₂.2.1 g₂.2.2.1 g₂.2.2.2.1]

/-! ### Figure 11 construction and Theorem 4 sharpness -/

private def fig11BaseGrid : Fin 8 → GridCoords 11
  | ⟨0, _⟩ => mkGrid 0 5 2 2 | ⟨1, _⟩ => mkGrid 5 2 0 2
  | ⟨2, _⟩ => mkGrid 7 2 6 5 | ⟨3, _⟩ => mkGrid 9 2 4 2
  | ⟨4, _⟩ => mkGrid 10 2 10 2 | ⟨5, _⟩ => mkGrid 4 2 5 2
  | ⟨6, _⟩ => mkGrid 6 2 3 2 | ⟨7, _⟩ => mkGrid 8 2 1 2

private noncomputable def fig11BaseRect (a : Fin 8) : TorusRect :=
  gridToTorusRect (fig11BaseGrid a)

private noncomputable def fig11DiagRect (n k : ℕ) : TorusRect :=
  let m : ℝ := (max (n - 8) 1 : ℕ)
  have hm_ge : (1 : ℝ) ≤ m := by dsimp [m]; exact_mod_cast Nat.le_max_right (n - 8) 1
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one hm_ge
  have hw_lt : (3 / m) / 11 < 1 := by
    linarith [(div_le_iff₀ hm_pos).mpr (by linarith : (3 : ℝ) ≤ 3 * m)]
  ⟨(1 + 3 * ((k : ℝ) / m)) / 11, (3 / m) / 11, (7 + 3 * ((k : ℝ) / m)) / 11, (3 / m) / 11,
   by positivity, hw_lt, by positivity, hw_lt⟩

/-- Explicit torus rectangle configuration on `Fin n` (`\label{fig:n-4and4torus}`,
`TRVGs.tex:981–1009`) realizing a bipartite torus TRVG with `2 * n` edges for `n ≥ 8`. -/
noncomputable def fig11Rect (n : ℕ) (i : Fin n) : TorusRect :=
  if h : i.1 < 8 then fig11BaseRect ⟨i.1, h⟩ else fig11DiagRect n (i.1 - 8)

private lemma fig11BaseRect_Ico (a : Fin 8) :
    0 ≤ (fig11BaseRect a).x0 ∧ (fig11BaseRect a).x0 < 1 ∧
      0 ≤ (fig11BaseRect a).y0 ∧ (fig11BaseRect a).y0 < 1 := by
  have hx : ((fig11BaseGrid a).1.1 : ℝ) < 11 := by exact_mod_cast (fig11BaseGrid a).2.1
  have hy : ((fig11BaseGrid a).1.2.2.1 : ℝ) < 11 := by exact_mod_cast (fig11BaseGrid a).2.2.2.2.1
  simp only [fig11BaseRect, gridToTorusRect]
  exact ⟨by positivity, by linarith, by positivity, by linarith⟩

private lemma fig11BaseRect_nonOverlapping :
    Pairwise fun a b : Fin 8 ↦ (fig11BaseRect a).NonOverlapping (fig11BaseRect b) := by
  intro a b hab; rw [fig11BaseRect, fig11BaseRect, gridToTorusRect_nonOverlapping_iff]
  revert a b hab; decide

private lemma fig11BaseRect_see_iff (a b : Fin 8) : (fig11BaseRect a).See (fig11BaseRect b) ↔
    a = b ∨ (a.1 < 4 ∧ 4 ≤ b.1) ∨ (b.1 < 4 ∧ 4 ≤ a.1) := by
  rw [fig11BaseRect, fig11BaseRect, gridToTorusRect_see_iff]; revert a b; decide

private lemma fig11DiagRect_bounds {n k : ℕ} (hk : k + 8 < n) :
    1 / 11 ≤ (fig11DiagRect n k).x0 ∧ (fig11DiagRect n k).x0 + (fig11DiagRect n k).w ≤ 4 / 11 ∧
      7 / 11 ≤ (fig11DiagRect n k).y0 ∧
      (fig11DiagRect n k).y0 + (fig11DiagRect n k).h ≤ 10 / 11 := by
  have hm_eq : max (n - 8) 1 = n - 8 := Nat.max_eq_left (by omega)
  have hm_pos : (0 : ℝ) < ((n - 8 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 8 by omega)
  have ht0 : 0 ≤ (k : ℝ) / ((n - 8 : ℕ) : ℝ) := div_nonneg (Nat.cast_nonneg k) hm_pos.le
  have ht1 : ((k : ℝ) + 1) / ((n - 8 : ℕ) : ℝ) ≤ 1 :=
    (div_le_one hm_pos).mpr (by exact_mod_cast (show k + 1 ≤ n - 8 by omega))
  have hadd : 3 * ((k : ℝ) / ((n - 8 : ℕ) : ℝ)) + 3 / ((n - 8 : ℕ) : ℝ) =
      3 * (((k : ℝ) + 1) / ((n - 8 : ℕ) : ℝ)) := by ring
  simp only [fig11DiagRect, hm_eq]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma fig11DiagRect_mono {n k₁ k₂ : ℕ} (hk : k₁ < k₂) :
    (fig11DiagRect n k₁).x0 + (fig11DiagRect n k₁).w ≤ (fig11DiagRect n k₂).x0 ∧
      (fig11DiagRect n k₁).y0 + (fig11DiagRect n k₁).h ≤ (fig11DiagRect n k₂).y0 := by
  let m : ℝ := (max (n - 8) 1 : ℕ)
  have hm_pos : 0 < m := by
    dsimp [m]; exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right (n - 8) 1)
  have hle : ((k₁ : ℝ) + 1) / m ≤ (k₂ : ℝ) / m :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hk) hm_pos.le
  have hadd : 3 * ((k₁ : ℝ) / m) + 3 / m = 3 * (((k₁ : ℝ) + 1) / m) := by ring
  simp only [fig11DiagRect]; exact ⟨by linarith, by linarith⟩

private lemma fig11Base_diag_seeHoriz_iff (a : Fin 8) {n k : ℕ} (hk : k + 8 < n) :
    (fig11BaseRect a).SeeHoriz (fig11DiagRect n k) ↔ a.1 = 2 := by
  obtain ⟨hx1, hx2, hy1, hy2⟩ := fig11DiagRect_bounds hk
  have hw := (fig11DiagRect n k).hh_pos; have ha := fig11BaseRect_Ico a
  rw [TorusRect.seeHoriz_def, not_disjoint_torusArc_iff_of_Ico_unit
    (fig11BaseRect a).hh_pos (fig11BaseRect a).hh_lt hw (fig11DiagRect n k).hh_lt
    ha.2.2.1 ha.2.2.2 (by linarith) (by linarith)]
  fin_cases a <;> simp only [fig11BaseRect, fig11BaseGrid, mkGrid, gridToTorusRect,
    Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] <;> first
    | exact iff_of_true (Or.inr (Or.inl ⟨by linarith, by linarith⟩)) (by decide)
    | exact iff_of_false (by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> linarith) (by decide)

private lemma fig11Base_diag_seeVert_iff (a : Fin 8) {n k : ℕ} (hk : k + 8 < n) :
    (fig11BaseRect a).SeeVert (fig11DiagRect n k) ↔ a.1 = 0 := by
  obtain ⟨hx1, hx2, hy1, hy2⟩ := fig11DiagRect_bounds hk
  have hw := (fig11DiagRect n k).hw_pos; have ha := fig11BaseRect_Ico a
  rw [TorusRect.seeVert_def, not_disjoint_torusArc_iff_of_Ico_unit
    (fig11BaseRect a).hw_pos (fig11BaseRect a).hw_lt hw (fig11DiagRect n k).hw_lt
    ha.1 ha.2.1 (by linarith) (by linarith)]
  fin_cases a <;> simp only [fig11BaseRect, fig11BaseGrid, mkGrid, gridToTorusRect,
    Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] <;> first
    | exact iff_of_true (Or.inr (Or.inl ⟨by linarith, by linarith⟩)) (by decide)
    | exact iff_of_false (by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> linarith) (by decide)

private lemma fig11Base_diag_nonOverlapping (a : Fin 8) {n k : ℕ} (hk : k + 8 < n) :
    (fig11BaseRect a).NonOverlapping (fig11DiagRect n k) := by
  rw [TorusRect.nonOverlapping_iff_not_seeHoriz_or_not_seeVert,
    fig11Base_diag_seeHoriz_iff a hk, fig11Base_diag_seeVert_iff a hk]; omega

private lemma fig11Base_diag_see_iff (a : Fin 8) {n k : ℕ} (hk : k + 8 < n) :
    (fig11BaseRect a).See (fig11DiagRect n k) ↔ a.1 = 0 ∨ a.1 = 2 := by
  rw [TorusRect.see_def, fig11Base_diag_seeHoriz_iff a hk, fig11Base_diag_seeVert_iff a hk, or_comm]

private lemma fig11Diag_not_see {n k₁ k₂ : ℕ} (hk₁ : k₁ + 8 < n) (hk₂ : k₂ + 8 < n)
    (hne : k₁ ≠ k₂) : ¬ (fig11DiagRect n k₁).See (fig11DiagRect n k₂) := by
  obtain ⟨hx11, hx12, hy11, hy12⟩ := fig11DiagRect_bounds hk₁
  obtain ⟨hx21, hx22, hy21, hy22⟩ := fig11DiagRect_bounds hk₂
  rw [TorusRect.see_def, TorusRect.seeHoriz_def, TorusRect.seeVert_def,
    not_disjoint_torusArc_iff_of_Ioo_unit (fig11DiagRect n k₁).hh_pos (fig11DiagRect n k₂).hh_pos
      (by linarith) (by linarith) (by linarith) (by linarith),
    not_disjoint_torusArc_iff_of_Ioo_unit (fig11DiagRect n k₁).hw_pos (fig11DiagRect n k₂).hw_pos
      (by linarith) (by linarith) (by linarith) (by linarith)]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨hx, hy⟩ := fig11DiagRect_mono (n := n) hlt; rintro (⟨_, h2⟩ | ⟨_, h2⟩) <;> linarith
  · obtain ⟨hx, hy⟩ := fig11DiagRect_mono (n := n) hgt; rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> linarith

/-- The rectangles in `fig11Rect n` are pairwise non-overlapping on the torus for every `n`. -/
theorem pairwise_nonOverlapping_fig11Rect (n : ℕ) :
    Pairwise fun i j : Fin n ↦ (fig11Rect n i).NonOverlapping (fig11Rect n j) := by
  intro i j hij; have hne_val : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
  simp only [fig11Rect]; split_ifs with hi hj hj
  · exact fig11BaseRect_nonOverlapping fun h ↦ hne_val (Fin.mk.inj h)
  · exact fig11Base_diag_nonOverlapping ⟨i.1, hi⟩ (by omega)
  · exact (fig11Base_diag_nonOverlapping ⟨j.1, hj⟩ (by omega)).symm
  · rw [TorusRect.nonOverlapping_iff_not_seeHoriz_or_not_seeVert]
    exact fun ⟨hh, _⟩ ↦ fig11Diag_not_see (by omega) (by omega) (by omega)
      ((TorusRect.see_def _ _).symm ▸ Or.inl hh)

private lemma torusTrvgGraph_fig11Rect_adj_iff {n : ℕ} (i j : Fin n) :
    (torusTrvgGraph (fig11Rect n)).Adj i j ↔
      (i.1 < 4 ∧ 4 ≤ j.1 ∧ j.1 < 8) ∨ (j.1 < 4 ∧ 4 ≤ i.1 ∧ i.1 < 8) ∨
      ((i.1 = 0 ∨ i.1 = 2) ∧ 8 ≤ j.1) ∨ ((j.1 = 0 ∨ j.1 = 2) ∧ 8 ≤ i.1) := by
  rw [torusTrvgGraph_adj]
  by_cases hij : i = j
  · subst hij; simp only [ne_eq, not_true_eq_false, false_and, false_iff]; omega
  · have hne_val : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
    simp only [hij, ne_eq, not_false_eq_true, true_and, fig11Rect]; split_ifs with hi hj hj
    · have hab : (⟨i.1, hi⟩ : Fin 8) ≠ ⟨j.1, hj⟩ := fun h ↦ hne_val (Fin.mk.inj h)
      rw [fig11BaseRect_see_iff]; simp only [hab, false_or]; omega
    · rw [fig11Base_diag_see_iff ⟨i.1, hi⟩ (by omega)]; dsimp; omega
    · have hsymm : (fig11DiagRect n (i.1 - 8)).See (fig11BaseRect ⟨j.1, hj⟩) ↔
          (fig11BaseRect ⟨j.1, hj⟩).See (fig11DiagRect n (i.1 - 8)) :=
        ⟨TorusRect.See.symm, TorusRect.See.symm⟩
      rw [hsymm, fig11Base_diag_see_iff ⟨j.1, hj⟩ (by omega)]; dsimp; omega
    · exact ⟨fun hsee ↦ absurd hsee (fig11Diag_not_see (by omega) (by omega) (by omega)),
        fun h ↦ by omega⟩

private lemma isBipartiteWith_torusTrvgGraph_fig11Rect (n : ℕ) :
    (torusTrvgGraph (fig11Rect n)).IsBipartiteWith
      ((Finset.univ.filter fun i : Fin n ↦ 4 ≤ i.1) : Set (Fin n))
      ((Finset.univ.filter fun i : Fin n ↦ i.1 < 4) : Set (Fin n)) where
  disjoint := Set.disjoint_left.mpr fun i hi1 hi2 ↦ by
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2; omega
  mem_of_adj i j hadj := by
    rw [torusTrvgGraph_fig11Rect_adj_iff] at hadj
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; omega

/-- The torus TRVG induced by `fig11Rect n` is bipartite for every `n`. -/
theorem isBipartite_torusTrvgGraph_fig11Rect (n : ℕ) :
    (torusTrvgGraph (fig11Rect n)).IsBipartite :=
  (isBipartiteWith_torusTrvgGraph_fig11Rect n).isBipartite

/-- Theorem 4 sharpness (`\label{thm:bipartTRVGtorus}`, `TRVGs.tex:981–1009`): for every `n ≥ 8`,
there exists a bipartite torus TRVG on `Fin n` with exactly `2 * n` edges. -/
theorem exists_bipartite_isTorusTRVG_card_edgeFinset_eq {n : ℕ} (hn : 8 ≤ n) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.IsBipartite ∧ IsTorusTRVG G ∧ G.edgeFinset.card = 2 * n := by
  let G := torusTrvgGraph (fig11Rect n); let inst : DecidableRel G.Adj := Classical.decRel G.Adj
  refine ⟨G, inst, isBipartite_torusTrvgGraph_fig11Rect n,
    (isTorusTRVG_def G).symm ▸ ⟨fig11Rect n, pairwise_nonOverlapping_fig11Rect n, rfl⟩, ?_⟩
  let A : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ 4 ≤ i.1
  let B : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < 4
  have hbip : G.IsBipartiteWith (A : Set (Fin n)) (B : Set (Fin n)) :=
    isBipartiteWith_torusTrvgGraph_fig11Rect n
  rw [← isBipartiteWith_sum_degrees_eq_card_edges' hbip]
  have hB_map : B = Finset.map (Fin.castLEEmb (by omega : 4 ≤ n)) Finset.univ := by
    ext v; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castLEEmb_apply, Fin.ext_iff, Fin.val_castLE]
    exact ⟨fun hv ↦ ⟨⟨v.1, hv⟩, rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.2⟩
  have hA_card : A.card = n - 4 := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i : Fin n ↦ 4 ≤ i.1)
    have hB_card : B.card = 4 := by rw [hB_map, Finset.card_map, Finset.card_fin]
    simp only [not_le, Finset.card_univ, Fintype.card_fin] at hsum
    change A.card + B.card = n at hsum; omega
  have hdeg_even : ∀ v : Fin n, (v.1 = 0 ∨ v.1 = 2) → G.degree v = n - 4 := fun v hv ↦ by
    rw [← card_neighborFinset_eq_degree,
      isBipartiteWith_neighborFinset' hbip (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)]
    have hall : A.filter (G.Adj · v) = A := Finset.filter_eq_self.mpr fun u hu ↦ by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rw [show G.Adj u v ↔ (torusTrvgGraph (fig11Rect n)).Adj u v from Iff.rfl,
        torusTrvgGraph_fig11Rect_adj_iff]; omega
    rw [hall, hA_card]
  have hdeg_odd : ∀ v : Fin n, (v.1 = 1 ∨ v.1 = 3) → G.degree v = 4 := fun v hv ↦ by
    rw [← card_neighborFinset_eq_degree,
      isBipartiteWith_neighborFinset' hbip (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)]
    let g4 : Fin n := ⟨4, by omega⟩; let g5 : Fin n := ⟨5, by omega⟩
    let g6 : Fin n := ⟨6, by omega⟩; let g7 : Fin n := ⟨7, by omega⟩
    have hfour : A.filter (G.Adj · v) = {g4, g5, g6, g7} := by
      ext u; simp only [A, g4, g5, g6, g7, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
        show G.Adj u v ↔ (torusTrvgGraph (fig11Rect n)).Adj u v from Iff.rfl,
        torusTrvgGraph_fig11Rect_adj_iff]; omega
    rw [hfour, Finset.card_insert_of_notMem (by simp [g4, g5, g6, g7, Fin.ext_iff]),
      Finset.card_insert_of_notMem (by simp [g5, g6, g7, Fin.ext_iff]),
      Finset.card_insert_of_notMem (by simp [g6, g7, Fin.ext_iff]), Finset.card_singleton]
  rw [hB_map, Finset.sum_map, Fin.sum_univ_four, hdeg_even _ (Or.inl rfl), hdeg_odd _ (Or.inl rfl),
    hdeg_even _ (Or.inr rfl), hdeg_odd _ (Or.inr rfl)]; omega

/-- Small-`n` strict bound: for `1 ≤ |V| ≤ 7`, every bipartite simple graph on `V` has strictly
fewer than `2 * |V|` edges (explaining why `n ≥ 8` is necessary for Theorem 4 sharpness). -/
theorem card_edgeFinset_lt_of_isBipartite_of_card_le_seven {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h1 : 1 ≤ Fintype.card V) (h7 : Fintype.card V ≤ 7)
    (hbip : G.IsBipartite) : G.edgeFinset.card < 2 * Fintype.card V := by
  have h_encard : 4 * G.edgeSet.encard ≤ ENat.card V ^ 2 := hbip.four_mul_encard_edgeSet_le
  rw [← coe_edgeFinset, Set.encard_coe_eq_coe_finsetCard, ENat.card_eq_coe_fintype_card] at h_encard
  norm_cast at h_encard
  have h_quad : Fintype.card V ^ 2 < 8 * Fintype.card V := by nlinarith
  omega

/-! ### Theorem 5: Classification of complete bipartite torus TRVGs -/

private def torusCompleteBipartiteEmbedding {α₁ α₂ β₁ β₂ : Type*} (f : α₁ ↪ α₂) (g : β₁ ↪ β₂) :
    completeBipartiteGraph α₁ β₁ ↪g completeBipartiteGraph α₂ β₂ :=
  ⟨⟨Sum.map f g, f.injective.sumMap g.injective⟩, by intro u v; cases u <;> cases v <;> simp⟩

private def torusCompleteBipartiteIso {α₁ α₂ β₁ β₂ : Type*} (f : α₁ ≃ α₂) (g : β₁ ≃ β₂) :
    completeBipartiteGraph α₁ β₁ ≃g completeBipartiteGraph α₂ β₂ :=
  ⟨Equiv.sumCongr f g, by intro u v; cases u <;> cases v <;> simp⟩

private def torusCompleteBipartiteComm (α β : Type*) :
    completeBipartiteGraph α β ≃g completeBipartiteGraph β α :=
  ⟨Equiv.sumComm α β, by intro u v; cases u <;> cases v <;> simp [and_comm, or_comm]⟩

private lemma not_isTorusTRVG_completeBipartiteGraph_of_gt {p q : ℕ} (hpq : 2 * (p + q) < p * q) :
    ¬ IsTorusTRVG (completeBipartiteGraph (Fin p) (Fin q)) := fun htrvg ↦ by
  let _ : DecidableRel (completeBipartiteGraph (Fin p) (Fin q)).Adj := Classical.decRel _
  have h := card_edgeFinset_le_of_isBipartite_of_isTorusTRVG
    (IsBipartite.completeBipartiteGraph (Fin p) (Fin q)) htrvg
  have he := encard_edgeSet_completeBipartiteGraph (W₁ := Fin p) (W₂ := Fin q)
  rw [← coe_edgeFinset, Set.encard_coe_eq_coe_finsetCard, ENat.card_eq_coe_fintype_card,
    ENat.card_eq_coe_fintype_card] at he
  have he' : (completeBipartiteGraph (Fin p) (Fin q)).edgeFinset.card = p * q := by
    simpa using (Nat.cast_inj (R := ℕ∞)).mp he
  simp only [he', Fintype.card_sum, Fintype.card_fin] at h; omega

/-- Every complete bipartite graph `K_{p,q}` with `p ≤ 2` is a torus TRVG (`TRVGs.tex:1013`). -/
theorem isTorusTRVG_completeBipartiteGraph_of_le_two {p q : ℕ} (hp : p ≤ 2) :
    IsTorusTRVG (completeBipartiteGraph (Fin p) (Fin q)) :=
  (isTRVG_completeBipartiteGraph_of_le_two hp).isTorusTRVG

/-- `K_{3,3}` is a torus TRVG (`TRVGs.tex:1013`). -/
theorem isTorusTRVG_completeBipartiteGraph_three_three :
    IsTorusTRVG (completeBipartiteGraph (Fin 3) (Fin 3)) :=
  isTRVG_completeBipartiteGraph_three_three.isTorusTRVG

/-- `K_{3,4}` is a torus TRVG (`TRVGs.tex:1013`). -/
theorem isTorusTRVG_completeBipartiteGraph_three_four :
    IsTorusTRVG (completeBipartiteGraph (Fin 3) (Fin 4)) :=
  isTRVG_completeBipartiteGraph_three_four.isTorusTRVG

private def fig12K36Grid : Fin 3 ⊕ Fin 6 → GridCoords 12
  | .inl ⟨0, _⟩ => mkGrid 3 4 5 4 | .inl ⟨1, _⟩ => mkGrid 7 4 1 4 | .inl ⟨2, _⟩ => mkGrid 11 4 9 4
  | .inr ⟨0, _⟩ => mkGrid 0 2 4 2 | .inr ⟨1, _⟩ => mkGrid 2 2 2 2 | .inr ⟨2, _⟩ => mkGrid 4 2 0 2
  | .inr ⟨3, _⟩ => mkGrid 6 2 10 2 | .inr ⟨4, _⟩ => mkGrid 8 2 8 2 | .inr ⟨5, _⟩ => mkGrid 10 2 6 2

/-- Explicit torus rectangle configuration realizing `K_{3,6}` (`\label{fig:k36}` left panel,
`TRVGs.tex:1020–1040`), obtained by shifting `[-3, 3]²` by `(+3, +3)` and scaling by `1/6`. -/
noncomputable def fig12K36Rect (u : Fin 3 ⊕ Fin 6) : TorusRect := gridToTorusRect (fig12K36Grid u)

/-- `K_{3,6}` is a torus TRVG (`\label{fig:k36}`, `TRVGs.tex:1014`). -/
theorem isTorusTRVG_completeBipartiteGraph_three_six :
    IsTorusTRVG (completeBipartiteGraph (Fin 3) (Fin 6)) := by
  rw [isTorusTRVG_def]; refine ⟨fig12K36Rect, ?_, ?_⟩
  · intro u v huv; rw [fig12K36Rect, fig12K36Rect, gridToTorusRect_nonOverlapping_iff]
    revert u v huv; decide
  · ext u v; rw [completeBipartiteGraph_adj, torusTrvgGraph_adj,
      fig12K36Rect, fig12K36Rect, gridToTorusRect_see_iff]; revert u v; decide

/-- `K_{3,5}` is a torus TRVG as an induced subgraph of `K_{3,6}` (`TRVGs.tex:1014`). -/
theorem isTorusTRVG_completeBipartiteGraph_three_five :
    IsTorusTRVG (completeBipartiteGraph (Fin 3) (Fin 5)) :=
  isTorusTRVG_completeBipartiteGraph_three_six.of_embedding
    (torusCompleteBipartiteEmbedding (Function.Embedding.refl _) (Fin.castLEEmb (by decide)))

private def fig12K44Grid : Fin 4 ⊕ Fin 4 → GridCoords 8
  | .inl ⟨0, _⟩ => mkGrid 1 2 5 2 | .inl ⟨1, _⟩ => mkGrid 3 2 3 2
  | .inl ⟨2, _⟩ => mkGrid 5 2 1 2 | .inl ⟨3, _⟩ => mkGrid 7 2 7 2
  | .inr ⟨0, _⟩ => mkGrid 0 2 2 2 | .inr ⟨1, _⟩ => mkGrid 2 2 0 2
  | .inr ⟨2, _⟩ => mkGrid 4 2 6 2 | .inr ⟨3, _⟩ => mkGrid 6 2 4 2

/-- Explicit torus rectangle configuration realizing `K_{4,4}` (`\label{fig:k36}` right panel,
`TRVGs.tex:1041–1059`), obtained by shifting `[4.5, 10.5] × [-3, 3]` by `(-4.5, +3)` and `× 1/6`. -/
noncomputable def fig12K44Rect (u : Fin 4 ⊕ Fin 4) : TorusRect := gridToTorusRect (fig12K44Grid u)

/-- `K_{4,4}` is a torus TRVG (`\label{fig:k36}`, `TRVGs.tex:1014`). -/
theorem isTorusTRVG_completeBipartiteGraph_four_four :
    IsTorusTRVG (completeBipartiteGraph (Fin 4) (Fin 4)) := by
  rw [isTorusTRVG_def]; refine ⟨fig12K44Rect, ?_, ?_⟩
  · intro u v huv; rw [fig12K44Rect, fig12K44Rect, gridToTorusRect_nonOverlapping_iff]
    revert u v huv; decide
  · ext u v; rw [completeBipartiteGraph_adj, torusTrvgGraph_adj,
      fig12K44Rect, fig12K44Rect, gridToTorusRect_see_iff]; revert u v; decide

/-- `K_{3,7}` is not a torus TRVG (`21` edges exceed `2 * 10 = 20`, `TRVGs.tex:1016`). -/
theorem not_isTorusTRVG_completeBipartiteGraph_three_seven :
    ¬ IsTorusTRVG (completeBipartiteGraph (Fin 3) (Fin 7)) :=
  not_isTorusTRVG_completeBipartiteGraph_of_gt (by decide)

/-- `K_{4,5}` is not a torus TRVG (`20` edges exceed `2 * 9 = 18`, `TRVGs.tex:1016`). -/
theorem not_isTorusTRVG_completeBipartiteGraph_four_five :
    ¬ IsTorusTRVG (completeBipartiteGraph (Fin 4) (Fin 5)) :=
  not_isTorusTRVG_completeBipartiteGraph_of_gt (by decide)

/-- Theorem 5 (`\label{thm:compbiptorus}`, `TRVGs.tex:165–167`, `TRVGs.tex:1012–1063`): for
`p ≤ q`, `K_{p,q}` is a TRVG with respect to the torus if and only if `p ≤ 2` or
`(p, q) ∈ {(3, 3), (3, 4), (3, 5), (3, 6), (4, 4)}`. -/
theorem isTorusTRVG_completeBipartiteGraph_iff {p q : ℕ} (hpq : p ≤ q) :
    IsTorusTRVG (completeBipartiteGraph (Fin p) (Fin q)) ↔
      p ≤ 2 ∨ (p = 3 ∧ (q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6)) ∨ (p = 4 ∧ q = 4) := by
  refine ⟨fun htrvg ↦ ?_, fun h ↦ ?_⟩
  · by_contra hnot
    rcases (show (p = 3 ∧ 7 ≤ q) ∨ (4 ≤ p ∧ 5 ≤ q) by omega) with ⟨rfl, hq7⟩ | ⟨hp4, hq5⟩
    · exact not_isTorusTRVG_completeBipartiteGraph_three_seven <| htrvg.of_embedding <|
        torusCompleteBipartiteEmbedding (Function.Embedding.refl _) (Fin.castLEEmb hq7)
    · exact not_isTorusTRVG_completeBipartiteGraph_four_five <| htrvg.of_embedding <|
        torusCompleteBipartiteEmbedding (Fin.castLEEmb hp4) (Fin.castLEEmb hq5)
  · rcases h with hp2 | ⟨rfl, hq⟩ | ⟨rfl, rfl⟩
    · exact isTorusTRVG_completeBipartiteGraph_of_le_two hp2
    · rcases hq with rfl | rfl | rfl | rfl
      exacts [isTorusTRVG_completeBipartiteGraph_three_three,
        isTorusTRVG_completeBipartiteGraph_three_four,
        isTorusTRVG_completeBipartiteGraph_three_five,
        isTorusTRVG_completeBipartiteGraph_three_six]
    · exact isTorusTRVG_completeBipartiteGraph_four_four

/-- Classification of complete bipartite torus TRVGs `completeBipartiteGraph α β` on finite vertex
types satisfying `|α| ≤ |β|`. -/
theorem isTorusTRVG_completeBipartiteGraph_iff_of_card_le {α β : Type*} [Fintype α] [Fintype β]
    (hpq : Fintype.card α ≤ Fintype.card β) :
    IsTorusTRVG (completeBipartiteGraph α β) ↔
      Fintype.card α ≤ 2 ∨ (Fintype.card α = 3 ∧
        (Fintype.card β = 3 ∨ Fintype.card β = 4 ∨ Fintype.card β = 5 ∨ Fintype.card β = 6)) ∨
        (Fintype.card α = 4 ∧ Fintype.card β = 4) := by
  rw [Iso.isTorusTRVG_iff (torusCompleteBipartiteIso (Fintype.equivFin α) (Fintype.equivFin β))]
  exact isTorusTRVG_completeBipartiteGraph_iff hpq

/-- Unconditional classification of complete bipartite torus TRVGs `completeBipartiteGraph α β` on
arbitrary finite vertex types `α` and `β`. -/
theorem isTorusTRVG_completeBipartiteGraph_iff_card {α β : Type*} [Fintype α] [Fintype β] :
    IsTorusTRVG (completeBipartiteGraph α β) ↔
      Fintype.card α ≤ 2 ∨ Fintype.card β ≤ 2 ∨
        (Fintype.card α = 3 ∧
          (Fintype.card β = 3 ∨ Fintype.card β = 4 ∨ Fintype.card β = 5 ∨ Fintype.card β = 6)) ∨
        (Fintype.card β = 3 ∧ (Fintype.card α = 4 ∨ Fintype.card α = 5 ∨ Fintype.card α = 6)) ∨
        (Fintype.card α = 4 ∧ Fintype.card β = 4) := by
  rcases le_total (Fintype.card α) (Fintype.card β) with hab | hba
  · rw [isTorusTRVG_completeBipartiteGraph_iff_of_card_le hab]; omega
  · rw [Iso.isTorusTRVG_iff (torusCompleteBipartiteComm α β),
      isTorusTRVG_completeBipartiteGraph_iff_of_card_le hba]; omega

end Papers.arxiv_2506_14522
