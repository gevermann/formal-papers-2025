module

/- Source paper attribution (adapted work):
   Adapted from: Manisha Garg and Igor Mineyev,
   "On zero-divisors and units in group rings of torsion-free CAT(0) groups",
   arXiv:2501.07646 (v2, 2025-09-08), https://arxiv.org/abs/2501.07646v2.
   Copyright (c) 2025 Manisha Garg and Igor Mineyev, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (CC BY 4.0, Section 5). Modifications: AI-generated Lean 4
   formalization adapted from the source preprint; no endorsement by the
   original authors is implied.
-/

public import Papers.arxiv_2501_07646.MiddleLink

/-!
# Universal Middle-Link Half-Girth Bound and Pruning of Girth Pair `(3, 6)`

Short-cycle criteria on bipartite graphs over disjoint-sum vertex types, middle-link incidence
properties of paired vertical edges in `2`-cells, the universal upper bound
`halfGirth O.middleLink ≤ 4` for orientable full even-or-odd product structures with
`2 ≤ |A| * |B|`, pruning of the `(3, 6)` branch in the triple-girth condition $\mathsf{T}_4$,
and sharpness at the degenerate `1 × 1` odd product structure, following Section 1 and Section
4.2 of Manisha Garg and Igor Mineyev, *"On zero-divisors and
units in group rings of torsion-free CAT(0) groups"*, `arXiv:2501.07646v2` under standard Lean
axioms.

## Main declarations

- **Bipartite short-cycle bounds and `8`-cycle rigidity**:
  `Papers.arxiv_2501_07646.egirth_le_four_of_bipartite_four_cycle`,
  `Papers.arxiv_2501_07646.halfGirth_le_two_of_bipartite_four_cycle`,
  `Papers.arxiv_2501_07646.egirth_le_six_of_bipartite_six_cycle`,
  `Papers.arxiv_2501_07646.halfGirth_le_three_of_bipartite_six_cycle`,
  `Papers.arxiv_2501_07646.egirth_le_eight_of_bipartite_eight_cycle`,
  `Papers.arxiv_2501_07646.halfGirth_le_four_of_bipartite_eight_cycle`,
  `Papers.arxiv_2501_07646.bipartite_eight_cycle_rigidity_of_eight_le_egirth`,
  `Papers.arxiv_2501_07646.bipartite_eight_cycle_rigidity_of_four_le_halfGirth`.
- **Middle-link incidences on `2`-cells and `2 × 2` rectangles**:
  `Papers.arxiv_2501_07646.ProductSubstructure.two_le_card_of_isFullPartition`,
  `Papers.arxiv_2501_07646.ProductSubstructure.Orientation.exists_ne_middleAdj_of_mem_twoCell`,
  `Papers.arxiv_2501_07646.ProductSubstructure.Orientation.middleLink_rectangle_rigidity`
  (plus `horizA_adj_iff_horizB_adj_of_mem_twoCell`, `middleAdj_of_mem_twoCell_of_horizA_adj`,
  `exists_middleAdj_inl_and_inr_of_mem_twoCell`, and
  `egirth_middleLink_le_eight_of_mem_twoCells` in
  `Papers.arxiv_2501_07646.ProductSubstructure.Orientation`).
- **Universal middle-link half-girth bound and $\mathsf{T}_4$ pruning**:
  `Papers.arxiv_2501_07646.ProductSubstructure.Orientation.egirth_middleLink_le_eight`,
  `Papers.arxiv_2501_07646.ProductSubstructure.Orientation.halfGirth_middleLink_le_four`,
  `Papers.arxiv_2501_07646.ProductSubstructure.Orientation.multiMiddleLinkHalfGirth_le_four`,
  `Papers.arxiv_2501_07646.ProductSubstructure.Orientation.not_hasGirthPair_three_six`,
  `Papers.arxiv_2501_07646.ProductSubstructure.Orientation.not_hasMultiGirthPair_three_six`,
  `Papers.arxiv_2501_07646.ProductSubstructure.isValid_iff_exists_six_three_or_four_four`
  (plus `halfGirth_middleLink_le_four_of_two_le_card`,
  `hasTripleGirth_iff_six_three_or_four_four`, and
  `hasMultiTripleGirth_iff_six_three_or_four_four` in
  `Papers.arxiv_2501_07646.ProductSubstructure.Orientation`).
- **Sharpness at the `1 × 1` odd product structure**:
  `Papers.arxiv_2501_07646.singletonOddPartition`,
  `Papers.arxiv_2501_07646.isFullPartition_singletonOddPartition`,
  `Papers.arxiv_2501_07646.isOdd_singletonOddPartition`,
  `Papers.arxiv_2501_07646.isEvenOrOdd_singletonOddPartition`,
  `Papers.arxiv_2501_07646.singletonOddOrientation`,
  `Papers.arxiv_2501_07646.isOrientable_singletonOddPartition`,
  `Papers.arxiv_2501_07646.halfGirth_middleLink_singletonOddPartition`,
  `Papers.arxiv_2501_07646.hasGirthPair_three_six_singletonOddPartition`,
  `Papers.arxiv_2501_07646.isValid_singletonOddPartition`.

## Source correspondence

- `main.tex` (`arXiv:2501.07646v2`):
  - Section 1 (`\label{thm:main}`, lines 161--163) and Section 4.2 (lines 1546--1557):
    `Orientation.egirth_middleLink_le_eight`, `Orientation.halfGirth_middleLink_le_four`,
    `Orientation.halfGirth_middleLink_le_four_of_two_le_card`,
    `Orientation.multiMiddleLinkHalfGirth_le_four`.
  - Section 4.2 Remark (lines 1560--1562): `Orientation.not_hasGirthPair_three_six`,
    `Orientation.not_hasMultiGirthPair_three_six`,
    `Orientation.hasTripleGirth_iff_six_three_or_four_four`,
    `Orientation.hasMultiTripleGirth_iff_six_three_or_four_four`,
    `ProductSubstructure.isValid_iff_exists_six_three_or_four_four`.
  - Sharpness witness for `2 ≤ Fintype.card A * Fintype.card B` (contrasting with line 1550):
    `singletonOddPartition`, `isValid_singletonOddPartition`,
    `halfGirth_middleLink_singletonOddPartition`.

## Source discrepancies

- In `\label{thm:main}` (lines 161--163) and its proof in Section 4.2 (line 1550), the text asserts
  that no orientable product structure exists when $|A| \le 2$ and $|B| \le 2$, citing Example
  `\label{ex:2x2_not_possible}`. While $2 \times 2$ full even-or-odd partitions are unorientable
  and $1 \times n$ or $m \times 1$ ($m, n \ge 2$) admit no full even-or-odd partition, the
  $1 \times 1$ singleton partition `singletonOddPartition` ($P = \{\{(0, 0)\}\}$) is an orientable
  odd full partition whose middle-link graph is empty (`halfGirth = ⊤`). Adding the non-degeneracy
  hypothesis `2 ≤ Fintype.card A * Fintype.card B` (equivalently `2 ≤ |A|` and `2 ≤ |B|`) makes the
  bound `halfGirth ≤ 4` unconditional and sharp.
-/

public section

open scoped ENNReal Sym2

namespace Papers.arxiv_2501_07646

open SimpleGraph

section BipartiteShortCycles
variable {L R : Type*} {G : SimpleGraph (L ⊕ R)}

/-- Two distinct left vertices `u₁ ≠ u₂` sharing two distinct right neighbors `m₁ ≠ m₂` in a graph
on `L ⊕ R` form a `4`-cycle, giving `G.egirth ≤ 4`. -/
theorem egirth_le_four_of_bipartite_four_cycle {u₁ u₂ : L} {m₁ m₂ : R}
    (hu : u₁ ≠ u₂) (hm : m₁ ≠ m₂)
    (h₁₁ : G.Adj (Sum.inl u₁) (Sum.inr m₁)) (h₂₁ : G.Adj (Sum.inl u₂) (Sum.inr m₁))
    (h₁₂ : G.Adj (Sum.inl u₁) (Sum.inr m₂)) (h₂₂ : G.Adj (Sum.inl u₂) (Sum.inr m₂)) :
    G.egirth ≤ 4 := by
  let w : G.Walk (Sum.inl u₁) (Sum.inl u₁) :=
    .cons h₁₁ (.cons h₂₁.symm (.cons h₂₂ (.cons h₁₂.symm .nil)))
  have hw : w.IsCycle := Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨by simp [w, Walk.isPath_def, hu.symm, hm], by simp [w]⟩
  exact hw.egirth_le_length

/-- Half-girth companion to `egirth_le_four_of_bipartite_four_cycle`: two distinct left vertices
sharing two distinct right neighbors force `halfGirth G ≤ 2`. -/
theorem halfGirth_le_two_of_bipartite_four_cycle {u₁ u₂ : L} {m₁ m₂ : R}
    (hu : u₁ ≠ u₂) (hm : m₁ ≠ m₂)
    (h₁₁ : G.Adj (Sum.inl u₁) (Sum.inr m₁)) (h₂₁ : G.Adj (Sum.inl u₂) (Sum.inr m₁))
    (h₁₂ : G.Adj (Sum.inl u₁) (Sum.inr m₂)) (h₂₂ : G.Adj (Sum.inl u₂) (Sum.inr m₂)) :
    halfGirth G ≤ 2 :=
  (halfGirth_le_natCast_iff (n := 2)).mpr
    (egirth_le_four_of_bipartite_four_cycle hu hm h₁₁ h₂₁ h₁₂ h₂₂)

/-- Three pairwise distinct left vertices `u₁, u₂, u₃` cyclically linked by right vertices
`m₁, m₂, m₃` with `m₁ ≠ m₂` yield a cycle of length `4` or `6`, forcing `G.egirth ≤ 6`. -/
theorem egirth_le_six_of_bipartite_six_cycle {u₁ u₂ u₃ : L} {m₁ m₂ m₃ : R}
    (hu₁₂ : u₁ ≠ u₂) (hu₁₃ : u₁ ≠ u₃) (hu₂₃ : u₂ ≠ u₃) (hm₁₂ : m₁ ≠ m₂)
    (h₁₁ : G.Adj (Sum.inl u₁) (Sum.inr m₁)) (h₂₁ : G.Adj (Sum.inl u₂) (Sum.inr m₁))
    (h₂₂ : G.Adj (Sum.inl u₂) (Sum.inr m₂)) (h₃₂ : G.Adj (Sum.inl u₃) (Sum.inr m₂))
    (h₃₃ : G.Adj (Sum.inl u₃) (Sum.inr m₃)) (h₁₃ : G.Adj (Sum.inl u₁) (Sum.inr m₃)) :
    G.egirth ≤ 6 := by
  rcases eq_or_ne m₃ m₁ with rfl | hm₃₁
  · exact (egirth_le_four_of_bipartite_four_cycle hu₂₃ hm₁₂ h₂₁ h₃₃ h₂₂ h₃₂).trans (by decide)
  rcases eq_or_ne m₃ m₂ with rfl | hm₃₂
  · exact (egirth_le_four_of_bipartite_four_cycle hu₁₂ hm₁₂ h₁₁ h₂₁ h₁₃ h₂₂).trans (by decide)
  let w : G.Walk (Sum.inl u₁) (Sum.inl u₁) :=
    .cons h₁₁ (.cons h₂₁.symm (.cons h₂₂ (.cons h₃₂.symm (.cons h₃₃ (.cons h₁₃.symm .nil)))))
  have hw : w.IsCycle := Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨by simp [w, Walk.isPath_def, hu₁₂.symm, hu₁₃.symm, hu₂₃, hm₁₂, hm₃₁.symm, hm₃₂.symm],
      by simp [w]⟩
  exact hw.egirth_le_length

/-- Half-girth companion to `egirth_le_six_of_bipartite_six_cycle`: three pairwise distinct left
vertices cyclically linked by `m₁, m₂, m₃` with `m₁ ≠ m₂` force `halfGirth G ≤ 3`. -/
theorem halfGirth_le_three_of_bipartite_six_cycle {u₁ u₂ u₃ : L} {m₁ m₂ m₃ : R}
    (hu₁₂ : u₁ ≠ u₂) (hu₁₃ : u₁ ≠ u₃) (hu₂₃ : u₂ ≠ u₃) (hm₁₂ : m₁ ≠ m₂)
    (h₁₁ : G.Adj (Sum.inl u₁) (Sum.inr m₁)) (h₂₁ : G.Adj (Sum.inl u₂) (Sum.inr m₁))
    (h₂₂ : G.Adj (Sum.inl u₂) (Sum.inr m₂)) (h₃₂ : G.Adj (Sum.inl u₃) (Sum.inr m₂))
    (h₃₃ : G.Adj (Sum.inl u₃) (Sum.inr m₃)) (h₁₃ : G.Adj (Sum.inl u₁) (Sum.inr m₃)) :
    halfGirth G ≤ 3 :=
  (halfGirth_le_natCast_iff (n := 3)).mpr
    (egirth_le_six_of_bipartite_six_cycle hu₁₂ hu₁₃ hu₂₃ hm₁₂ h₁₁ h₂₁ h₂₂ h₃₂ h₃₃ h₁₃)

private lemma egirth_le_six_of_bipartite_eight_cycle_degenerate
    {x₁ y₁ x₂ y₂ : L} {m₁ m₂ m₃ m₄ : R}
    (hx₁y₁ : x₁ ≠ y₁) (hx₁x₂ : x₁ ≠ x₂) (hx₁y₂ : x₁ ≠ y₂)
    (hy₁x₂ : y₁ ≠ x₂) (hy₁y₂ : y₁ ≠ y₂) (hx₂y₂ : x₂ ≠ y₂) (hm₁₂ : m₁ ≠ m₂)
    (hx₁m₁ : G.Adj (Sum.inl x₁) (Sum.inr m₁)) (hy₁m₁ : G.Adj (Sum.inl y₁) (Sum.inr m₁))
    (hx₂m₂ : G.Adj (Sum.inl x₂) (Sum.inr m₂)) (hy₂m₂ : G.Adj (Sum.inl y₂) (Sum.inr m₂))
    (hx₁m₃ : G.Adj (Sum.inl x₁) (Sum.inr m₃)) (hy₂m₃ : G.Adj (Sum.inl y₂) (Sum.inr m₃))
    (hx₂m₄ : G.Adj (Sum.inl x₂) (Sum.inr m₄)) (hy₁m₄ : G.Adj (Sum.inl y₁) (Sum.inr m₄))
    (hdeg : ¬ (m₃ ∉ ({m₁, m₂} : Set R) ∧ m₄ ∉ ({m₁, m₂} : Set R) ∧ m₃ ≠ m₄)) :
    G.egirth ≤ 6 := by
  rcases eq_or_ne m₃ m₄ with rfl | hm₃₄
  · rcases eq_or_ne m₃ m₁ with rfl | hm₃₁
    · exact (egirth_le_four_of_bipartite_four_cycle hx₂y₂ hm₁₂ hx₂m₄ hy₂m₃ hx₂m₂ hy₂m₂).trans
        (by decide)
    · exact (egirth_le_four_of_bipartite_four_cycle hx₁y₁ hm₃₁ hx₁m₃ hy₁m₄ hx₁m₁ hy₁m₁).trans
        (by decide)
  · rcases eq_or_ne m₃ m₁ with rfl | hm₃₁
    · exact egirth_le_six_of_bipartite_six_cycle hy₁y₂ hy₁x₂ hx₂y₂.symm hm₁₂
        hy₁m₁ hy₂m₃ hy₂m₂ hx₂m₂ hx₂m₄ hy₁m₄
    rcases eq_or_ne m₃ m₂ with rfl | hm₃₂
    · exact egirth_le_six_of_bipartite_six_cycle hx₁y₁.symm hy₁x₂ hx₁x₂ hm₁₂
        hy₁m₁ hx₁m₁ hx₁m₃ hx₂m₂ hx₂m₄ hy₁m₄
    rcases eq_or_ne m₄ m₁ with rfl | hm₄₁
    · exact egirth_le_six_of_bipartite_six_cycle hx₁x₂ hx₁y₂ hx₂y₂ hm₁₂
        hx₁m₁ hx₂m₄ hx₂m₂ hy₂m₂ hy₂m₃ hx₁m₃
    rcases eq_or_ne m₄ m₂ with rfl | hm₄₂
    · exact egirth_le_six_of_bipartite_six_cycle hx₁y₁ hx₁y₂ hy₁y₂ hm₁₂
        hx₁m₁ hy₁m₁ hy₁m₄ hy₂m₂ hy₂m₃ hx₁m₃
    refine (hdeg ⟨?_, ?_, hm₃₄⟩).elim <;> simp [hm₃₁, hm₃₂, hm₄₁, hm₄₂]

/-- Four pairwise distinct left vertices `x₁, y₁, x₂, y₂` linked by right vertices
`m₁, m₂, m₃, m₄` with `m₁ ≠ m₂` via `m₁ ~ x₁, y₁`, `m₂ ~ x₂, y₂`, `m₃ ~ x₁, y₂`, and
`m₄ ~ x₂, y₁` yield a cycle of length `4`, `6`, or `8`, forcing `G.egirth ≤ 8`. -/
theorem egirth_le_eight_of_bipartite_eight_cycle {x₁ y₁ x₂ y₂ : L} {m₁ m₂ m₃ m₄ : R}
    (hx₁y₁ : x₁ ≠ y₁) (hx₁x₂ : x₁ ≠ x₂) (hx₁y₂ : x₁ ≠ y₂)
    (hy₁x₂ : y₁ ≠ x₂) (hy₁y₂ : y₁ ≠ y₂) (hx₂y₂ : x₂ ≠ y₂) (hm₁₂ : m₁ ≠ m₂)
    (hx₁m₁ : G.Adj (Sum.inl x₁) (Sum.inr m₁)) (hy₁m₁ : G.Adj (Sum.inl y₁) (Sum.inr m₁))
    (hx₂m₂ : G.Adj (Sum.inl x₂) (Sum.inr m₂)) (hy₂m₂ : G.Adj (Sum.inl y₂) (Sum.inr m₂))
    (hx₁m₃ : G.Adj (Sum.inl x₁) (Sum.inr m₃)) (hy₂m₃ : G.Adj (Sum.inl y₂) (Sum.inr m₃))
    (hx₂m₄ : G.Adj (Sum.inl x₂) (Sum.inr m₄)) (hy₁m₄ : G.Adj (Sum.inl y₁) (Sum.inr m₄)) :
    G.egirth ≤ 8 := by
  by_cases hnd : m₃ ∉ ({m₁, m₂} : Set R) ∧ m₄ ∉ ({m₁, m₂} : Set R) ∧ m₃ ≠ m₄
  · obtain ⟨hm₃, hm₄, hm₃₄⟩ := hnd
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hm₃ hm₄
    rcases hm₃ with ⟨hm₃₁, hm₃₂⟩
    rcases hm₄ with ⟨hm₄₁, hm₄₂⟩
    let w : G.Walk (Sum.inl x₁) (Sum.inl x₁) :=
      .cons hx₁m₁ (.cons hy₁m₁.symm (.cons hy₁m₄ (.cons hx₂m₄.symm
        (.cons hx₂m₂ (.cons hy₂m₂.symm (.cons hy₂m₃ (.cons hx₁m₃.symm .nil)))))))
    have hw : w.IsCycle := Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      ⟨by simp [w, Walk.isPath_def, hx₁y₁.symm, hx₁x₂.symm, hx₁y₂.symm, hy₁x₂, hy₁y₂, hx₂y₂,
        hm₁₂, Ne.symm hm₃₁, Ne.symm hm₃₂, Ne.symm hm₄₁, hm₄₂, hm₃₄.symm], by simp [w]⟩
    exact hw.egirth_le_length
  · exact (egirth_le_six_of_bipartite_eight_cycle_degenerate hx₁y₁ hx₁x₂ hx₁y₂ hy₁x₂ hy₁y₂ hx₂y₂
      hm₁₂ hx₁m₁ hy₁m₁ hx₂m₂ hy₂m₂ hx₁m₃ hy₂m₃ hx₂m₄ hy₁m₄ hnd).trans (by decide)

/-- Half-girth companion to `egirth_le_eight_of_bipartite_eight_cycle`: four pairwise distinct left
vertices linked across a `2 × 2` pattern with `m₁ ≠ m₂` force `halfGirth G ≤ 4`. -/
theorem halfGirth_le_four_of_bipartite_eight_cycle {x₁ y₁ x₂ y₂ : L} {m₁ m₂ m₃ m₄ : R}
    (hx₁y₁ : x₁ ≠ y₁) (hx₁x₂ : x₁ ≠ x₂) (hx₁y₂ : x₁ ≠ y₂)
    (hy₁x₂ : y₁ ≠ x₂) (hy₁y₂ : y₁ ≠ y₂) (hx₂y₂ : x₂ ≠ y₂) (hm₁₂ : m₁ ≠ m₂)
    (hx₁m₁ : G.Adj (Sum.inl x₁) (Sum.inr m₁)) (hy₁m₁ : G.Adj (Sum.inl y₁) (Sum.inr m₁))
    (hx₂m₂ : G.Adj (Sum.inl x₂) (Sum.inr m₂)) (hy₂m₂ : G.Adj (Sum.inl y₂) (Sum.inr m₂))
    (hx₁m₃ : G.Adj (Sum.inl x₁) (Sum.inr m₃)) (hy₂m₃ : G.Adj (Sum.inl y₂) (Sum.inr m₃))
    (hx₂m₄ : G.Adj (Sum.inl x₂) (Sum.inr m₄)) (hy₁m₄ : G.Adj (Sum.inl y₁) (Sum.inr m₄)) :
    halfGirth G ≤ 4 :=
  (halfGirth_le_natCast_iff (n := 4)).mpr
    (egirth_le_eight_of_bipartite_eight_cycle hx₁y₁ hx₁x₂ hx₁y₂ hy₁x₂ hy₁y₂ hx₂y₂ hm₁₂
      hx₁m₁ hy₁m₁ hx₂m₂ hy₂m₂ hx₁m₃ hy₂m₃ hx₂m₄ hy₁m₄)

/-- Rigidity of a bipartite `8`-cycle configuration when `(8 : ℕ∞) ≤ G.egirth`: any coincidence
among `m₁, m₂, m₃, m₄` would create a `4`- or `6`-cycle, so `m₃ ∉ {m₁, m₂}`, `m₄ ∉ {m₁, m₂}`,
and `m₃ ≠ m₄`. -/
theorem bipartite_eight_cycle_rigidity_of_eight_le_egirth (hg : (8 : ℕ∞) ≤ G.egirth)
    {x₁ y₁ x₂ y₂ : L} {m₁ m₂ m₃ m₄ : R}
    (hx₁y₁ : x₁ ≠ y₁) (hx₁x₂ : x₁ ≠ x₂) (hx₁y₂ : x₁ ≠ y₂)
    (hy₁x₂ : y₁ ≠ x₂) (hy₁y₂ : y₁ ≠ y₂) (hx₂y₂ : x₂ ≠ y₂) (hm₁₂ : m₁ ≠ m₂)
    (hx₁m₁ : G.Adj (Sum.inl x₁) (Sum.inr m₁)) (hy₁m₁ : G.Adj (Sum.inl y₁) (Sum.inr m₁))
    (hx₂m₂ : G.Adj (Sum.inl x₂) (Sum.inr m₂)) (hy₂m₂ : G.Adj (Sum.inl y₂) (Sum.inr m₂))
    (hx₁m₃ : G.Adj (Sum.inl x₁) (Sum.inr m₃)) (hy₂m₃ : G.Adj (Sum.inl y₂) (Sum.inr m₃))
    (hx₂m₄ : G.Adj (Sum.inl x₂) (Sum.inr m₄)) (hy₁m₄ : G.Adj (Sum.inl y₁) (Sum.inr m₄)) :
    m₃ ∉ ({m₁, m₂} : Set R) ∧ m₄ ∉ ({m₁, m₂} : Set R) ∧ m₃ ≠ m₄ := by
  by_contra hdeg
  have h6 := egirth_le_six_of_bipartite_eight_cycle_degenerate hx₁y₁ hx₁x₂ hx₁y₂ hy₁x₂ hy₁y₂ hx₂y₂
    hm₁₂ hx₁m₁ hy₁m₁ hx₂m₂ hy₂m₂ hx₁m₃ hy₂m₃ hx₂m₄ hy₁m₄ hdeg
  exact absurd (Nat.cast_le.mp (hg.trans h6 : ((8 : ℕ) : ℕ∞) ≤ (6 : ℕ))) (by decide)

/-- Half-girth companion to `bipartite_eight_cycle_rigidity_of_eight_le_egirth` under
`(4 : ℝ≥0∞) ≤ halfGirth G`. -/
theorem bipartite_eight_cycle_rigidity_of_four_le_halfGirth (hg : (4 : ℝ≥0∞) ≤ halfGirth G)
    {x₁ y₁ x₂ y₂ : L} {m₁ m₂ m₃ m₄ : R}
    (hx₁y₁ : x₁ ≠ y₁) (hx₁x₂ : x₁ ≠ x₂) (hx₁y₂ : x₁ ≠ y₂)
    (hy₁x₂ : y₁ ≠ x₂) (hy₁y₂ : y₁ ≠ y₂) (hx₂y₂ : x₂ ≠ y₂) (hm₁₂ : m₁ ≠ m₂)
    (hx₁m₁ : G.Adj (Sum.inl x₁) (Sum.inr m₁)) (hy₁m₁ : G.Adj (Sum.inl y₁) (Sum.inr m₁))
    (hx₂m₂ : G.Adj (Sum.inl x₂) (Sum.inr m₂)) (hy₂m₂ : G.Adj (Sum.inl y₂) (Sum.inr m₂))
    (hx₁m₃ : G.Adj (Sum.inl x₁) (Sum.inr m₃)) (hy₂m₃ : G.Adj (Sum.inl y₂) (Sum.inr m₃))
    (hx₂m₄ : G.Adj (Sum.inl x₂) (Sum.inr m₄)) (hy₁m₄ : G.Adj (Sum.inl y₁) (Sum.inr m₄)) :
    m₃ ∉ ({m₁, m₂} : Set R) ∧ m₄ ∉ ({m₁, m₂} : Set R) ∧ m₃ ≠ m₄ :=
  bipartite_eight_cycle_rigidity_of_eight_le_egirth
    ((natCast_le_halfGirth_iff (n := 4)).mp hg) hx₁y₁ hx₁x₂ hx₁y₂ hy₁x₂ hy₁y₂ hx₂y₂ hm₁₂
    hx₁m₁ hy₁m₁ hx₂m₂ hy₂m₂ hx₁m₃ hy₂m₃ hx₂m₄ hy₁m₄

end BipartiteShortCycles

namespace ProductSubstructure
section MiddleLinkBound
variable {A B : Type*} [Fintype A] [Fintype B]

/-- Every full even-or-odd product structure with `2 ≤ |A| * |B|` has `2 ≤ |A|` and `2 ≤ |B|`. -/
theorem two_le_card_of_isFullPartition {P : ProductSubstructure A B}
    (hcard : 2 ≤ Fintype.card A * Fintype.card B) (hfull : P.IsFullPartition)
    (heo : P.IsEvenOrOdd) :
    2 ≤ Fintype.card A ∧ 2 ≤ Fintype.card B := by
  refine ⟨?_, ?_⟩
  · by_contra hlt
    interval_cases hA : Fintype.card A
    · omega
    · rw [one_mul] at hcard
      exact P.not_isFullPartition_and_isEvenOrOdd_of_card_left_eq_one hA hcard ⟨hfull, heo⟩
  · by_contra hlt
    interval_cases hB : Fintype.card B
    · omega
    · rw [mul_one] at hcard
      exact P.not_isFullPartition_and_isEvenOrOdd_of_card_right_eq_one hcard hB ⟨hfull, heo⟩

/-- Across any `2`-cell `{(a, b), (a', b')}` of `P`, an orientation `O` directs `a → a'` in
`O.horizA` if and only if it directs `b → b'` in `O.horizB`. -/
theorem Orientation.horizA_adj_iff_horizB_adj_of_mem_twoCell {P : ProductSubstructure A B}
    (O : P.Orientation) {C : Finset (A × B)} (hC : C ∈ P.cells) (hc : C.card = 2)
    {a a' : A} {b b' : B} (h₁ : (a, b) ∈ C) (h₂ : (a', b') ∈ C) (hne : (a, b) ≠ (a', b')) :
    O.horizA.Adj a a' ↔ O.horizB.Adj b b' :=
  ⟨fun ha ↦ (O.compat hC hc h₁ h₂ hne).elim And.right fun ⟨ha', _⟩ ↦
      (O.isOrientationA.isOriented.not_adj_symm ha ha').elim,
    fun hb ↦ (O.compat hC hc h₁ h₂ hne).elim And.left fun ⟨_, hb'⟩ ↦
      (O.isOrientationB.isOriented.not_adj_symm hb hb').elim⟩

/-- If `(a, b)` and `(a', b')` are the two distinct vertical edges of a `2`-cell `C ∈ P.cells` and
`O.horizA.Adj a a'` holds with color `c`, then `(c, outDir)` is a common middle-link neighbor of
`inl a` and `inr b`, while `(c, inDir)` is a common middle-link neighbor of `inl a'` and `inr b'`.
-/
theorem Orientation.middleAdj_of_mem_twoCell_of_horizA_adj {P : ProductSubstructure A B}
    (O : P.Orientation) {C : Finset (A × B)} (hC : C ∈ P.cells) (hc : C.card = 2)
    {a a' : A} {b b' : B} (h₁ : (a, b) ∈ C) (h₂ : (a', b') ∈ C) (hne : (a, b) ≠ (a', b'))
    (ha : O.horizA.Adj a a') :
    O.MiddleAdj (Sum.inl a)
        (P.colorMap (Sum.inl ⟨s(a, a'), O.isOrientationA.adj_of_adj ha⟩), .outDir) ∧
      O.MiddleAdj (Sum.inr b)
        (P.colorMap (Sum.inl ⟨s(a, a'), O.isOrientationA.adj_of_adj ha⟩), .outDir) ∧
      O.MiddleAdj (Sum.inl a')
        (P.colorMap (Sum.inl ⟨s(a, a'), O.isOrientationA.adj_of_adj ha⟩), .inDir) ∧
      O.MiddleAdj (Sum.inr b')
        (P.colorMap (Sum.inl ⟨s(a, a'), O.isOrientationA.adj_of_adj ha⟩), .inDir) := by
  have hb : O.horizB.Adj b b' :=
    (O.horizA_adj_iff_horizB_adj_of_mem_twoCell hC hc h₁ h₂ hne).mp ha
  have hcol := (P.colorMap_inl_eq_inr_of_mem_cell hC hc h₁ h₂ hne).symm
  refine ⟨(O.middleAdj_inl_outDir _ _).mpr ⟨a', O.isOrientationA.adj_of_adj ha, ha, rfl⟩,
    (O.middleAdj_inr_outDir _ _).mpr ⟨b', O.isOrientationB.adj_of_adj hb, hb, hcol⟩,
    (O.middleAdj_inl_inDir _ _).mpr ⟨a, O.isOrientationA.adj_of_adj ha, ha, rfl⟩,
    (O.middleAdj_inr_inDir _ _).mpr ⟨b, O.isOrientationB.adj_of_adj hb, hb, hcol⟩⟩

/-- For any two distinct vertical edges `(a, b)` and `(a', b')` in a `2`-cell `C ∈ P.cells`, there
exist distinct middle vertices `m₁ ≠ m₂` of the cell's color class such that `m₁` is adjacent in
`O.middleLink` to both `inl a` and `inr b`, while `m₂` is adjacent to both `inl a'` and `inr b'`. -/
theorem Orientation.exists_ne_middleAdj_of_mem_twoCell {P : ProductSubstructure A B}
    (O : P.Orientation) {C : Finset (A × B)} (hC : C ∈ P.cells) (hc : C.card = 2)
    {a a' : A} {b b' : B} (h₁ : (a, b) ∈ C) (h₂ : (a', b') ∈ C) (hne : (a, b) ≠ (a', b')) :
    ∃ m₁ m₂ : P.MiddleVert, m₁ ≠ m₂ ∧
      m₁.1 = P.colorMap (Sum.inl ⟨s(a, a'),
        (P.undirHorizGraphA_adj a a').mpr ⟨b, b', C, hC, hc, h₁, h₂, hne⟩⟩) ∧
      m₂.1 = P.colorMap (Sum.inl ⟨s(a, a'),
        (P.undirHorizGraphA_adj a a').mpr ⟨b, b', C, hC, hc, h₁, h₂, hne⟩⟩) ∧
      O.MiddleAdj (Sum.inl a) m₁ ∧ O.MiddleAdj (Sum.inr b) m₁ ∧
      O.MiddleAdj (Sum.inl a') m₂ ∧ O.MiddleAdj (Sum.inr b') m₂ := by
  rcases O.compat hC hc h₁ h₂ hne with ⟨ha, _⟩ | ⟨ha', _⟩
  · obtain ⟨h1, h2, h3, h4⟩ := O.middleAdj_of_mem_twoCell_of_horizA_adj hC hc h₁ h₂ hne ha
    exact ⟨(_, .outDir), (_, .inDir), fun h ↦ MiddleDir.noConfusion (Prod.mk.inj h).2,
      rfl, rfl, h1, h2, h3, h4⟩
  · obtain ⟨h1, h2, h3, h4⟩ := O.middleAdj_of_mem_twoCell_of_horizA_adj hC hc h₂ h₁ hne.symm ha'
    have hswap : (⟨s(a', a), O.isOrientationA.adj_of_adj ha'⟩ :
        {e // e ∈ P.undirHorizGraphA.edgeSet}) =
        ⟨s(a, a'), (P.undirHorizGraphA_adj a a').mpr ⟨b, b', C, hC, hc, h₁, h₂, hne⟩⟩ :=
      Subtype.ext Sym2.eq_swap
    have hcol : P.colorMap (Sum.inl ⟨s(a', a), O.isOrientationA.adj_of_adj ha'⟩) =
        P.colorMap (Sum.inl ⟨s(a, a'),
          (P.undirHorizGraphA_adj a a').mpr ⟨b, b', C, hC, hc, h₁, h₂, hne⟩⟩) :=
      congrArg (P.colorMap ∘ Sum.inl) hswap
    exact ⟨(_, .inDir), (_, .outDir), fun h ↦ MiddleDir.noConfusion (Prod.mk.inj h).2,
      hcol, hcol, h3, h4, h1, h2⟩

private lemma exists_other_of_card_eq_two {α : Type*} {C : Finset α} (hc : C.card = 2)
    {x : α} (hx : x ∈ C) : ∃ y ∈ C, x ≠ y := by
  classical
  obtain ⟨e₁, e₂, he_ne, rfl⟩ := Finset.card_eq_two.mp hc
  rcases eq_or_ne x e₁ with rfl | hne
  exacts [⟨e₂, by simp, he_ne⟩, ⟨e₁, by simp, hne⟩]

/-- Every vertical edge `(a, b)` belonging to a `2`-cell `C ∈ P.cells` admits a common middle-link
neighbor `m : P.MiddleVert` of `Sum.inl a` and `Sum.inr b`. -/
theorem Orientation.exists_middleAdj_inl_and_inr_of_mem_twoCell {P : ProductSubstructure A B}
    (O : P.Orientation) {C : Finset (A × B)} (hC : C ∈ P.cells) (hc : C.card = 2)
    {a : A} {b : B} (hab : (a, b) ∈ C) :
    ∃ m : P.MiddleVert, O.MiddleAdj (Sum.inl a) m ∧ O.MiddleAdj (Sum.inr b) m := by
  obtain ⟨⟨a', b'⟩, hab', hne⟩ := exists_other_of_card_eq_two hc hab
  obtain ⟨m₁, _, _, _, _, ha₁, hb₁, _, _⟩ :=
    O.exists_ne_middleAdj_of_mem_twoCell hC hc hab hab' hne
  exact ⟨m₁, ha₁, hb₁⟩

/-- Whenever a `2`-cell `C₁ ∈ P.cells` contains `(a₁, b₁)` and `(a₂, b₂)` (`(a₁, b₁) ≠ (a₂, b₂)`)
and the complementary corners `(a₁, b₂)` and `(a₂, b₁)` also belong to `2`-cells of `P`, the
middle-link graph satisfies `O.middleLink.egirth ≤ 8`. -/
theorem Orientation.egirth_middleLink_le_eight_of_mem_twoCells {P : ProductSubstructure A B}
    (O : P.Orientation) {C₁ C₃ C₄ : Finset (A × B)}
    (hC₁ : C₁ ∈ P.cells) (hc₁ : C₁.card = 2)
    (hC₃ : C₃ ∈ P.cells) (hc₃ : C₃.card = 2)
    (hC₄ : C₄ ∈ P.cells) (hc₄ : C₄.card = 2)
    {a₁ a₂ : A} {b₁ b₂ : B}
    (h₁₁ : (a₁, b₁) ∈ C₁) (h₂₂ : (a₂, b₂) ∈ C₁) (hne : (a₁, b₁) ≠ (a₂, b₂))
    (h₁₂ : (a₁, b₂) ∈ C₃) (h₂₁ : (a₂, b₁) ∈ C₄) :
    O.middleLink.egirth ≤ 8 := by
  obtain ⟨ha, hb⟩ := isDisjointVertexCell_iff.mp (P.disjointVertex hC₁) h₁₁ h₂₂ hne
  obtain ⟨m₁, m₂, hm₁₂, _, _, ha₁m₁, hb₁m₁, ha₂m₂, hb₂m₂⟩ :=
    O.exists_ne_middleAdj_of_mem_twoCell hC₁ hc₁ h₁₁ h₂₂ hne
  obtain ⟨m₃, ha₁m₃, hb₂m₃⟩ := O.exists_middleAdj_inl_and_inr_of_mem_twoCell hC₃ hc₃ h₁₂
  obtain ⟨m₄, ha₂m₄, hb₁m₄⟩ := O.exists_middleAdj_inl_and_inr_of_mem_twoCell hC₄ hc₄ h₂₁
  exact egirth_le_eight_of_bipartite_eight_cycle
    (x₁ := Sum.inl a₁) (y₁ := Sum.inr b₁) (x₂ := Sum.inl a₂) (y₂ := Sum.inr b₂)
    (by simp) (by simpa using ha) (by simp) (by simp) (by simpa using hb) (by simp) hm₁₂
    ha₁m₁ hb₁m₁ ha₂m₂ hb₂m₂ ha₁m₃ hb₂m₃ ha₂m₄ hb₁m₄

/-- Color and middle-vertex rigidity across a `2 × 2` rectangle when
`(4 : ℝ≥0∞) ≤ halfGirth O.middleLink`: if `(a₁, b₁)` and `(a₂, b₂)` form a `2`-cell `C ∈ P.cells`
of color `c`, and `m₃` (resp. `m₄`) is a common middle-link neighbor of `inl a₁, inr b₂` (resp.
`inl a₂, inr b₁`), then `m₃.1 ≠ c`, `m₄.1 ≠ c`, and `m₃ ≠ m₄`. -/
theorem Orientation.middleLink_rectangle_rigidity {P : ProductSubstructure A B}
    (O : P.Orientation) (hg : (4 : ℝ≥0∞) ≤ halfGirth O.middleLink)
    {C : Finset (A × B)} (hC : C ∈ P.cells) (hc : C.card = 2)
    {a₁ a₂ : A} {b₁ b₂ : B} (h₁₁ : (a₁, b₁) ∈ C) (h₂₂ : (a₂, b₂) ∈ C)
    (hne : (a₁, b₁) ≠ (a₂, b₂)) {m₃ m₄ : P.MiddleVert}
    (ha₁m₃ : O.MiddleAdj (Sum.inl a₁) m₃) (hb₂m₃ : O.MiddleAdj (Sum.inr b₂) m₃)
    (ha₂m₄ : O.MiddleAdj (Sum.inl a₂) m₄) (hb₁m₄ : O.MiddleAdj (Sum.inr b₁) m₄) :
    m₃.1 ≠ P.colorMap (Sum.inl ⟨s(a₁, a₂),
        (P.undirHorizGraphA_adj a₁ a₂).mpr ⟨b₁, b₂, C, hC, hc, h₁₁, h₂₂, hne⟩⟩) ∧
      m₄.1 ≠ P.colorMap (Sum.inl ⟨s(a₁, a₂),
        (P.undirHorizGraphA_adj a₁ a₂).mpr ⟨b₁, b₂, C, hC, hc, h₁₁, h₂₂, hne⟩⟩) ∧
      m₃ ≠ m₄ := by
  obtain ⟨ha, hb⟩ := isDisjointVertexCell_iff.mp (P.disjointVertex hC) h₁₁ h₂₂ hne
  obtain ⟨m₁, m₂, hm₁₂, hc₁, hc₂, ha₁m₁, hb₁m₁, ha₂m₂, hb₂m₂⟩ :=
    O.exists_ne_middleAdj_of_mem_twoCell hC hc h₁₁ h₂₂ hne
  obtain ⟨hm₃, hm₄, hm₃₄⟩ := bipartite_eight_cycle_rigidity_of_four_le_halfGirth hg
    (x₁ := Sum.inl a₁) (y₁ := Sum.inr b₁) (x₂ := Sum.inl a₂) (y₂ := Sum.inr b₂)
    (by simp) (by simpa using ha) (by simp) (by simp) (by simpa using hb) (by simp) hm₁₂
    ha₁m₁ hb₁m₁ ha₂m₂ hb₂m₂ ha₁m₃ hb₂m₃ ha₂m₄ hb₁m₄
  have hne_col {m : P.MiddleVert} (hm : m ∉ ({m₁, m₂} : Set P.MiddleVert)) :
      m.1 ≠ m₁.1 := by
    rcases m₁ with ⟨c₁, d₁⟩; rcases m₂ with ⟨c₂, d₂⟩; rcases m with ⟨cm, dm⟩
    dsimp only at hc₁ hc₂ ⊢
    rintro rfl
    have hc₂' : c₂ = cm := hc₂.trans hc₁.symm
    subst hc₂'
    cases d₁ <;> cases d₂ <;> cases dm <;> simp at hm₁₂ hm
  exact ⟨hc₁ ▸ hne_col hm₃, hc₁ ▸ hne_col hm₄, hm₃₄⟩

/-- Universal middle-link extended-girth bound: every oriented full even-or-odd product structure
with `2 ≤ Fintype.card A * Fintype.card B` satisfies `O.middleLink.egirth ≤ 8`. -/
theorem Orientation.egirth_middleLink_le_eight {P : ProductSubstructure A B}
    (hcard : 2 ≤ Fintype.card A * Fintype.card B) (hfull : P.IsFullPartition)
    (heo : P.IsEvenOrOdd) (O : P.Orientation) :
    O.middleLink.egirth ≤ 8 := by
  classical
  obtain ⟨hA, hB⟩ := P.two_le_card_of_isFullPartition hcard hfull heo
  rcases P.isEvenOrOdd_iff.mp heo with heven | hodd
  · have hmul := P.card_mul_eq_two_mul_card_cells hfull heven
    obtain ⟨C₁, hC₁⟩ : P.cells.Nonempty := Finset.card_pos.mp (by omega)
    have hc₁ : C₁.card = 2 := P.isEven_iff.mp heven C₁ hC₁
    obtain ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩, hne, hC₁_eq⟩ := Finset.card_eq_two.mp hc₁
    have h₁₁ : (a₁, b₁) ∈ C₁ := by simp [hC₁_eq]
    have h₂₂ : (a₂, b₂) ∈ C₁ := by simp [hC₁_eq]
    obtain ⟨C₃, hC₃, h₁₂⟩ := P.isFullPartition_iff.mp hfull (a₁, b₂)
    obtain ⟨C₄, hC₄, h₂₁⟩ := P.isFullPartition_iff.mp hfull (a₂, b₁)
    exact O.egirth_middleLink_le_eight_of_mem_twoCells hC₁ hc₁ hC₃
      (P.isEven_iff.mp heven C₃ hC₃) hC₄ (P.isEven_iff.mp heven C₄ hC₄) h₁₁ h₂₂ hne h₁₂ h₂₁
  · obtain ⟨⟨C₀, ⟨hC₀, hc₀⟩, huniq⟩, hcards⟩ := P.isOdd_iff.mp hodd
    obtain ⟨⟨a₀, b₀⟩, hC₀_eq⟩ := Finset.card_eq_one.mp hc₀
    have htwo {e : A × B} (hne₀ : e ≠ (a₀, b₀)) : ∃ C ∈ P.cells, C.card = 2 ∧ e ∈ C := by
      obtain ⟨C, hC, heC⟩ := P.isFullPartition_iff.mp hfull e
      refine ⟨C, hC, (hcards C hC).resolve_left fun h1 ↦ ?_, heC⟩
      rw [huniq C ⟨hC, h1⟩, hC₀_eq, Finset.mem_singleton] at heC
      exact hne₀ heC
    have : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have : Nontrivial B := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨a₁, ha₁⟩ := exists_ne a₀
    obtain ⟨b₁, hb₁⟩ := exists_ne b₀
    obtain ⟨C₁, hC₁, hc₁, h₁₁⟩ := htwo (e := (a₁, b₁)) (fun h ↦ ha₁ (congrArg Prod.fst h))
    obtain ⟨⟨a₂, b₂⟩, h₂₂, hne⟩ := exists_other_of_card_eq_two hc₁ h₁₁
    obtain ⟨C₃, hC₃, hc₃, h₁₂⟩ := htwo (e := (a₁, b₂)) (fun h ↦ ha₁ (congrArg Prod.fst h))
    obtain ⟨C₄, hC₄, hc₄, h₂₁⟩ := htwo (e := (a₂, b₁)) (fun h ↦ hb₁ (congrArg Prod.snd h))
    exact O.egirth_middleLink_le_eight_of_mem_twoCells hC₁ hc₁ hC₃ hc₃ hC₄ hc₄
      h₁₁ h₂₂ hne h₁₂ h₂₁

/-- Universal middle-link half-girth bound: every oriented full even-or-odd product structure with
`2 ≤ Fintype.card A * Fintype.card B` satisfies `halfGirth O.middleLink ≤ 4`. -/
theorem Orientation.halfGirth_middleLink_le_four {P : ProductSubstructure A B}
    (hcard : 2 ≤ Fintype.card A * Fintype.card B) (hfull : P.IsFullPartition)
    (heo : P.IsEvenOrOdd) (O : P.Orientation) :
    halfGirth O.middleLink ≤ 4 :=
  (halfGirth_le_natCast_iff (n := 4)).mpr
    (O.egirth_middleLink_le_eight hcard hfull heo)

/-- Specialization of `Orientation.halfGirth_middleLink_le_four` assuming `2 ≤ Fintype.card A` and
`2 ≤ Fintype.card B`. -/
theorem Orientation.halfGirth_middleLink_le_four_of_two_le_card {P : ProductSubstructure A B}
    (hA : 2 ≤ Fintype.card A) (hB : 2 ≤ Fintype.card B) (hfull : P.IsFullPartition)
    (heo : P.IsEvenOrOdd) (O : P.Orientation) :
    halfGirth O.middleLink ≤ 4 :=
  O.halfGirth_middleLink_le_four (le_trans (by decide : 2 ≤ 2 * 2) (Nat.mul_le_mul hA hB))
    hfull heo

/-- Multigraph companion to `Orientation.halfGirth_middleLink_le_four`: every oriented full
even-or-odd product structure with `2 ≤ Fintype.card A * Fintype.card B` satisfies
`O.multiMiddleLinkHalfGirth ≤ 4`. -/
theorem Orientation.multiMiddleLinkHalfGirth_le_four {P : ProductSubstructure A B}
    (hcard : 2 ≤ Fintype.card A * Fintype.card B) (hfull : P.IsFullPartition)
    (heo : P.IsEvenOrOdd) (O : P.Orientation) :
    O.multiMiddleLinkHalfGirth ≤ 4 := by
  classical
  rw [O.multiMiddleLinkHalfGirth_def]
  split_ifs
  · exact O.halfGirth_middleLink_le_four hcard hfull heo
  · norm_num

/-- No oriented full even-or-odd product structure with `2 ≤ Fintype.card A * Fintype.card B`
satisfies `O.HasGirthPair 3 6`. -/
theorem Orientation.not_hasGirthPair_three_six {P : ProductSubstructure A B}
    (hcard : 2 ≤ Fintype.card A * Fintype.card B) (hfull : P.IsFullPartition)
    (heo : P.IsEvenOrOdd) (O : P.Orientation) :
    ¬ O.HasGirthPair 3 6 := by
  rw [O.hasGirthPair_def]
  rintro ⟨_, h6⟩
  have h64 : ((6 : ℕ) : ℝ≥0∞) ≤ ((4 : ℕ) : ℝ≥0∞) :=
    h6.trans (O.halfGirth_middleLink_le_four hcard hfull heo)
  exact absurd (Nat.cast_le.mp h64) (by decide)

/-- Multigraph companion to `Orientation.not_hasGirthPair_three_six`: no oriented full even-or-odd
product structure with `2 ≤ Fintype.card A * Fintype.card B` satisfies `O.HasMultiGirthPair 3 6`. -/
theorem Orientation.not_hasMultiGirthPair_three_six {P : ProductSubstructure A B}
    (hcard : 2 ≤ Fintype.card A * Fintype.card B) (hfull : P.IsFullPartition)
    (heo : P.IsEvenOrOdd) (O : P.Orientation) :
    ¬ O.HasMultiGirthPair 3 6 := by
  rw [O.hasMultiGirthPair_def]
  rintro ⟨_, h6⟩
  have h64 : ((6 : ℕ) : ℝ≥0∞) ≤ ((4 : ℕ) : ℝ≥0∞) :=
    h6.trans (O.multiMiddleLinkHalfGirth_le_four hcard hfull heo)
  exact absurd (Nat.cast_le.mp h64) (by decide)

/-- For any oriented full even-or-odd product structure with `2 ≤ Fintype.card A * Fintype.card B`,
the triple-girth condition `O.HasTripleGirth` reduces to `O.HasGirthPair 6 3 ∨ O.HasGirthPair 4 4`.
-/
theorem Orientation.hasTripleGirth_iff_six_three_or_four_four {P : ProductSubstructure A B}
    (hcard : 2 ≤ Fintype.card A * Fintype.card B) (hfull : P.IsFullPartition)
    (heo : P.IsEvenOrOdd) (O : P.Orientation) :
    O.HasTripleGirth ↔ O.HasGirthPair 6 3 ∨ O.HasGirthPair 4 4 := by
  rw [O.hasTripleGirth_def]
  have hnot := O.not_hasGirthPair_three_six hcard hfull heo
  tauto

/-- Multigraph companion to `Orientation.hasTripleGirth_iff_six_three_or_four_four`: under
`2 ≤ Fintype.card A * Fintype.card B`, `O.HasMultiTripleGirth` reduces to
`O.HasMultiGirthPair 6 3 ∨ O.HasMultiGirthPair 4 4`. -/
theorem Orientation.hasMultiTripleGirth_iff_six_three_or_four_four {P : ProductSubstructure A B}
    (hcard : 2 ≤ Fintype.card A * Fintype.card B) (hfull : P.IsFullPartition)
    (heo : P.IsEvenOrOdd) (O : P.Orientation) :
    O.HasMultiTripleGirth ↔ O.HasMultiGirthPair 6 3 ∨ O.HasMultiGirthPair 4 4 := by
  rw [O.hasMultiTripleGirth_def]
  have hnot := O.not_hasMultiGirthPair_three_six hcard hfull heo
  tauto

/-- Pruned validity characterization for full even-or-odd product structures with
`2 ≤ Fintype.card A * Fintype.card B`: `P.IsValid` holds iff `P` admits a fold-free orientation
satisfying `HasGirthPair 6 3` or `HasGirthPair 4 4`. -/
theorem isValid_iff_exists_six_three_or_four_four {P : ProductSubstructure A B}
    (hcard : 2 ≤ Fintype.card A * Fintype.card B) (hfull : P.IsFullPartition)
    (heo : P.IsEvenOrOdd) :
    P.IsValid ↔
      ∃ O : P.Orientation, O.HasNoFold ∧ (O.HasGirthPair 6 3 ∨ O.HasGirthPair 4 4) := by
  rw [P.isValid_iff_exists_hasNoFold_and_hasTripleGirth]
  exact exists_congr fun O ↦ and_congr_right'
    (O.hasTripleGirth_iff_six_three_or_four_four hcard hfull heo)

end MiddleLinkBound
end ProductSubstructure

section SingletonSharpness

/-- Degenerate `1 × 1` product structure on `Fin 1 × Fin 1` with the single `1`-cell `{(0, 0)}`,
showing necessity of `2 ≤ Fintype.card A * Fintype.card B` in
`ProductSubstructure.Orientation.halfGirth_middleLink_le_four`. -/
def singletonOddPartition : ProductSubstructure (Fin 1) (Fin 1) where
  cells := {{(0, 0)}}
  pairwiseDisjoint := by simp
  nonempty_of_mem _ hC := by rw [Finset.mem_singleton.mp hC]; exact Finset.singleton_nonempty _
  disjointVertex _ hC := by rw [Finset.mem_singleton.mp hC]; exact isDisjointVertexCell_singleton _

@[simp, grind =] theorem cells_singletonOddPartition :
    singletonOddPartition.cells = {{(0, 0)}} := by rfl

/-- `singletonOddPartition` is a full partition of `Fin 1 × Fin 1`. -/
theorem isFullPartition_singletonOddPartition : singletonOddPartition.IsFullPartition := by
  rw [ProductSubstructure.isFullPartition_iff]
  rintro ⟨a, b⟩
  exact ⟨{(0, 0)}, Finset.mem_singleton_self _,
    by rw [Subsingleton.elim a 0, Subsingleton.elim b 0]; exact Finset.mem_singleton_self _⟩

/-- `singletonOddPartition` is an odd product structure (unique `1`-cell `{(0, 0)}` and no
`2`-cells). -/
theorem isOdd_singletonOddPartition : singletonOddPartition.IsOdd := by
  rw [ProductSubstructure.isOdd_iff]
  refine ⟨⟨{(0, 0)}, ⟨Finset.mem_singleton_self _, Finset.card_singleton _⟩,
    fun C ⟨hC, _⟩ ↦ Finset.mem_singleton.mp hC⟩, fun C hC ↦ .inl ?_⟩
  rw [Finset.mem_singleton.mp hC]
  exact Finset.card_singleton _

/-- `singletonOddPartition` satisfies `IsEvenOrOdd`. -/
theorem isEvenOrOdd_singletonOddPartition : singletonOddPartition.IsEvenOrOdd :=
  singletonOddPartition.isEvenOrOdd_iff.mpr (.inr isOdd_singletonOddPartition)

@[simp] theorem undirHorizGraphA_singletonOddPartition :
    singletonOddPartition.undirHorizGraphA = ⊥ := by
  ext a a'; simp [Subsingleton.elim a a']

@[simp] theorem undirHorizGraphB_singletonOddPartition :
    singletonOddPartition.undirHorizGraphB = ⊥ := by
  ext b b'; simp [Subsingleton.elim b b']

private lemma isOrientationOf_bot_fin_one :
    (⊥ : Digraph (Fin 1)).IsOrientationOf (⊥ : SimpleGraph (Fin 1)) := by
  rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
  exact ⟨by ext x y; simp, by ext x y; simp⟩

/-- Unique (empty) orientation of `singletonOddPartition`. -/
def singletonOddOrientation : singletonOddPartition.Orientation where
  horizA := ⊥
  horizB := ⊥
  isOrientationA := by
    rw [undirHorizGraphA_singletonOddPartition]; exact isOrientationOf_bot_fin_one
  isOrientationB := by
    rw [undirHorizGraphB_singletonOddPartition]; exact isOrientationOf_bot_fin_one
  compat C hC hc := by
    rw [cells_singletonOddPartition, Finset.mem_singleton] at hC
    subst hC; simp at hc

@[simp, grind =] theorem singletonOddOrientation_horizA :
    singletonOddOrientation.horizA = ⊥ := by rfl

@[simp, grind =] theorem singletonOddOrientation_horizB :
    singletonOddOrientation.horizB = ⊥ := by rfl

/-- `singletonOddPartition` is orientable (`IsOrientable`). -/
theorem isOrientable_singletonOddPartition : singletonOddPartition.IsOrientable :=
  singletonOddPartition.isOrientable_iff.mpr ⟨singletonOddOrientation⟩

@[simp] theorem middleLink_singletonOddPartition (O : singletonOddPartition.Orientation) :
    O.middleLink = ⊥ := by
  ext u v
  rcases u with (a | b) | ⟨c, _ | _⟩ <;> rcases v with (a' | b') | ⟨c', _ | _⟩ <;> simp

/-- Every orientation of `singletonOddPartition` has `halfGirth O.middleLink = ⊤`, refuting
`halfGirth O.middleLink ≤ 4` when `Fintype.card A * Fintype.card B = 1`. -/
theorem halfGirth_middleLink_singletonOddPartition (O : singletonOddPartition.Orientation) :
    halfGirth O.middleLink = ⊤ ∧ ¬ (halfGirth O.middleLink ≤ 4) := by
  simp

/-- Every orientation of `singletonOddPartition` satisfies `O.HasGirthPair 3 6`. -/
theorem hasGirthPair_three_six_singletonOddPartition (O : singletonOddPartition.Orientation) :
    O.HasGirthPair 3 6 := by
  rw [O.hasGirthPair_def]
  simp

/-- `singletonOddPartition` is a valid product substructure (`IsValid`). -/
theorem isValid_singletonOddPartition : singletonOddPartition.IsValid := by
  rw [singletonOddPartition.isValid_iff_exists_hasNoFold_and_hasTripleGirth]
  refine ⟨singletonOddOrientation, ?_, ?_⟩
  · refine ⟨fun _ _ _ h₁ _ _ _ _ ↦ by simp at h₁, fun _ _ _ h₁ _ _ _ _ ↦ by simp at h₁,
      fun _ _ _ h₁ _ _ _ _ ↦ by simp at h₁, fun _ _ _ h₁ _ _ _ _ ↦ by simp at h₁⟩
  · rw [singletonOddOrientation.hasTripleGirth_def]
    exact .inr (.inr (hasGirthPair_three_six_singletonOddPartition singletonOddOrientation))

end SingletonSharpness
end Papers.arxiv_2501_07646
