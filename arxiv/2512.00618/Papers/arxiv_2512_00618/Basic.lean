module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kinkar Chandra Das, Akbar Ali, "On the
   Augmented Sombor Index of Graphs", arXiv:2512.00618 (v1), https://arxiv.org/abs/2512.00618.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.TopologicalIndex.AugmentedSombor
public import PaperLib.Combinatorics.SimpleGraph.PendantPruning

import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Isolated-Edge Avoidance Bridges and Preliminary Degree Bounds

Paper-specific bridges and preliminary degree-pair inequalities (`\label{a1}`,
and repaired `\eqref{1r0}`) for the formalization of *On the Augmented Sombor Index of Graphs*,
built directly on the canonical `PaperLib` declarations `SimpleGraph.augmentedSomborRatio`,
`SimpleGraph.augmentedSomborWeight`, `SimpleGraph.HasNoIsolatedEdge`, and
`SimpleGraph.augmentedSomborIndex`.

## Main declarations

- **Isolated-edge avoidance bridges** (in `Papers.arxiv_2512_00618`):
  - `Papers.arxiv_2512_00618.hasNoIsolatedEdge_iff_not_deg_one`,
  - `Papers.arxiv_2512_00618.hasNoIsolatedEdge_iff_two_lt_degree_add`,
  - `Papers.arxiv_2512_00618`
    `.hasNoIsolatedEdge_iff_forall_connectedComponent_isEmpty_iso_top_fin_two`,
  - `Papers.arxiv_2512_00618`
    `.hasNoIsolatedEdge_iff_forall_connectedComponent_isEmpty_iso_pathGraph_two`,
  - `Papers.arxiv_2512_00618.Connected.hasNoIsolatedEdge_of_three_le_card`,
  - `Papers.arxiv_2512_00618.IsUnicyclic.three_le_card`,
  - `Papers.arxiv_2512_00618.IsUnicyclic.hasNoIsolatedEdge`.
- **Preliminary ratio bounds**:
  - `Papers.arxiv_2512_00618.augmentedSomborRatio_le_of_one_le_le`,
    `Papers.arxiv_2512_00618.augmentedSomborRatio_eq_iff_of_one_le_le`.
  - Exact evaluations `Papers.arxiv_2512_00618.augmentedSomborRatio_sub_two_self`,
    `Papers.arxiv_2512_00618.augmentedSomborRatio_sub_one_sub_three`,
    `Papers.arxiv_2512_00618.augmentedSomborRatio_sub_two_one`,
    `Papers.arxiv_2512_00618.augmentedSomborRatio_sub_one_two`,
    `Papers.arxiv_2512_00618.augmentedSomborRatio_sub_one_sub_two`,
    `Papers.arxiv_2512_00618.augmentedSomborRatio_sub_one_self`,
    `Papers.arxiv_2512_00618.augmentedSomborRatio_sub_one_one`, and sharp pairwise strict
    comparisons.
  - `Papers.arxiv_2512_00618.augmentedSomborRatio_chain_of_eight_lt`,
    `Papers.arxiv_2512_00618.augmentedSomborRatio_lt_sub_two_self_of_eight_lt`,
    `Papers.arxiv_2512_00618.augmentedSomborRatio_degree_lt_of_eight_lt`,
    `Papers.arxiv_2512_00618.augmentedSomborRatio_degree_lt_of_eight_lt_of_le`,
    `Papers.arxiv_2512_00618.augmentedSomborRatio_le_of_le_sub_two`,
    `Papers.arxiv_2512_00618.augmentedSomborRatio_lt_of_le_sub_two_of_ne`,
    `Papers.arxiv_2512_00618.augmentedSomborRatio_lt_of_le_sub_two_of_two_le`,
    `Papers.arxiv_2512_00618.augmentedSomborRatio_lt_of_le_sub_three`.
- **Non-vacuity and sharpness witnesses**:
  - `Papers.arxiv_2512_00618.hasNoIsolatedEdge_attachPendants_cycleGraph_three`,
    `Papers.arxiv_2512_00618.augmentedSomborRatio_eight_one`,
    `Papers.arxiv_2512_00618.cycleGraph_nine_lemma_two_witness`.

## Source correspondence

Corresponds to `arXiv_version.tex` (`arXiv:2512.00618v1`, Sections
1–2, lines 161–234):
- Lines 173–178, 184: `SimpleGraph.augmentedSomborWeight`, `SimpleGraph.HasNoIsolatedEdge`,
  `SimpleGraph.augmentedSomborIndex`, `SimpleGraph.augmentedSomborIndex_top`, and (in
  `Papers.arxiv_2512_00618`) `hasNoIsolatedEdge_iff_not_deg_one`,
  `hasNoIsolatedEdge_iff_two_lt_degree_add`,
  `hasNoIsolatedEdge_iff_forall_connectedComponent_isEmpty_iso_top_fin_two`, and
  `hasNoIsolatedEdge_iff_forall_connectedComponent_isEmpty_iso_pathGraph_two`.
- Lines 199–211:
  `Papers.arxiv_2512_00618.augmentedSomborRatio_le_of_one_le_le`,
  `Papers.arxiv_2512_00618.augmentedSomborRatio_eq_iff_of_one_le_le`.
- Lines 212–216: `SimpleGraph.augmentedSomborRatio`, exact `h` evaluations,
  `Papers.arxiv_2512_00618.augmentedSomborRatio_chain_of_eight_lt`,
  `Papers.arxiv_2512_00618.augmentedSomborRatio_degree_lt_of_eight_lt`, and
  `Papers.arxiv_2512_00618.augmentedSomborRatio_degree_lt_of_eight_lt_of_le`.
- Lines 228–233 (`\eqref{1r0}`):
  `Papers.arxiv_2512_00618.augmentedSomborRatio_le_of_le_sub_two`,
  `Papers.arxiv_2512_00618.augmentedSomborRatio_lt_of_le_sub_two_of_ne`,
  `Papers.arxiv_2512_00618.augmentedSomborRatio_lt_of_le_sub_two_of_two_le`, and
  `Papers.arxiv_2512_00618.augmentedSomborRatio_lt_of_le_sub_three`.

## Source discrepancies

1. **Proof-step discrepancy on pendant edges (`arXiv:2512.00618v1`, `arXiv_version.tex`, lines
   229–233, `\eqref{1r0}`)**:
   For $1 = d_j < d_i \le n - 2$, the strict inequality $h(d_i, d_j) < h(n - 2, 1)$ fails when
   $(d_i, d_j) = (n - 2, 1)$ (a degree pair realized, for instance, on $C_4$ with $n - 4$
   pendants attached to one cycle vertex), where equality $h(n - 2, 1) = n - 1 + 2 / (n - 3)$
   holds for every $n \ge 4$ (`Papers.arxiv_2512_00618.augmentedSomborRatio_eight_one` at
   $n = 10$). Thus `Papers.arxiv_2512_00618.augmentedSomborRatio_le_of_le_sub_two` establishes
   the non-strict bound `≤` for `5 ≤ n`, while strictness `<` holds for `6 ≤ n` when
   `(x, y) ≠ (n - 2, 1)` (`Papers.arxiv_2512_00618.augmentedSomborRatio_lt_of_le_sub_two_of_ne`),
   for `5 ≤ n` when `2 ≤ y`
   (`Papers.arxiv_2512_00618.augmentedSomborRatio_lt_of_le_sub_two_of_two_le`), or for `6 ≤ n`
   when `x ≤ n - 3` (`Papers.arxiv_2512_00618.augmentedSomborRatio_lt_of_le_sub_three`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2512_00618

open SimpleGraph

/-! ### 1. Isolated-Edge Avoidance Bridges -/

section HasNoIsolatedEdge

/-- A locally finite simple graph has no isolated edge if and only if no edge connects two
vertices of degree `1`. -/
theorem hasNoIsolatedEdge_iff_not_deg_one {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] :
    G.HasNoIsolatedEdge ↔ ∀ ⦃u v : V⦄, G.Adj u v → ¬ (G.degree u = 1 ∧ G.degree v = 1) := by
  rw [SimpleGraph.hasNoIsolatedEdge_iff_forall_adj_exists_other_adj]
  refine ⟨fun h u v huv ⟨hdu, hdv⟩ ↦ ?_, fun h u v huv ↦ ?_⟩
  · rcases h u v huv with ⟨w, hne, huw⟩ | ⟨w, hne, hvw⟩
    · have h2 : 2 ≤ G.degree u := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.one_lt_card.mpr
          ⟨w, (G.mem_neighborFinset u w).mpr huw, v, (G.mem_neighborFinset u v).mpr huv, hne⟩
      omega
    · have h2 : 2 ≤ G.degree v := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.one_lt_card.mpr
          ⟨w, (G.mem_neighborFinset v w).mpr hvw, u, (G.mem_neighborFinset v u).mpr huv.symm, hne⟩
      omega
  · by_contra hnot
    push Not at hnot
    have hdu : G.degree u = 1 :=
      (G.degree_eq_one_iff_existsUnique_adj).mpr ⟨v, huv, fun w hw ↦ by
        by_contra hne; exact hnot.1 w hne hw⟩
    have hdv : G.degree v = 1 :=
      (G.degree_eq_one_iff_existsUnique_adj).mpr ⟨u, huv.symm, fun w hw ↦ by
        by_contra hne; exact hnot.2 w hne hw⟩
    exact h huv ⟨hdu, hdv⟩

/-- A locally finite graph has no isolated edge if and only if every edge has degree sum strictly
greater than `2`. -/
theorem hasNoIsolatedEdge_iff_two_lt_degree_add {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] :
    G.HasNoIsolatedEdge ↔ ∀ ⦃u v : V⦄, G.Adj u v → 2 < G.degree u + G.degree v := by
  rw [hasNoIsolatedEdge_iff_not_deg_one]
  refine ⟨fun h u v huv ↦ ?_, fun h u v huv hdeg ↦ ?_⟩
  · have hu : 0 < G.degree u := huv.degree_pos_left
    have hv : 0 < G.degree v := huv.degree_pos_right
    have hne := h huv
    omega
  · have := h huv
    omega

/-- A simple graph has no isolated edge if and only if no connected component is isomorphic to the
complete graph $K_2$. -/
theorem hasNoIsolatedEdge_iff_forall_connectedComponent_isEmpty_iso_top_fin_two
    {V : Type*} {G : SimpleGraph V} :
    G.HasNoIsolatedEdge ↔
      ∀ c : G.ConnectedComponent, IsEmpty (c.toSimpleGraph ≃g (⊤ : SimpleGraph (Fin 2))) := by
  rw [SimpleGraph.hasNoIsolatedEdge_iff]
  refine forall_congr' fun c ↦ ?_
  exact not_nonempty_iff

/-- A simple graph has no isolated edge if and only if no connected component is isomorphic to the
path graph $P_2$ of order `2`. -/
theorem hasNoIsolatedEdge_iff_forall_connectedComponent_isEmpty_iso_pathGraph_two
    {V : Type*} {G : SimpleGraph V} :
    G.HasNoIsolatedEdge ↔
      ∀ c : G.ConnectedComponent, IsEmpty (c.toSimpleGraph ≃g pathGraph 2) := by
  rw [hasNoIsolatedEdge_iff_forall_connectedComponent_isEmpty_iso_top_fin_two, pathGraph_two_eq_top]

/-- Every connected finite graph on at least `3` vertices has no isolated edge. -/
theorem Connected.hasNoIsolatedEdge_of_three_le_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hConn : G.Connected) (hCard : 3 ≤ Fintype.card V) :
    G.HasNoIsolatedEdge := by
  rw [SimpleGraph.hasNoIsolatedEdge_iff_forall_component_natCard_ne_two]
  intro c h2
  have huniv : c.supp = Set.univ := by
    obtain ⟨u, hu⟩ := c.nonempty_supp
    ext v
    refine ⟨fun _ ↦ Set.mem_univ v, fun _ ↦ ?_⟩
    exact (ConnectedComponent.mem_supp_iff c v).mpr
      ((ConnectedComponent.sound (hConn u v)).symm.trans
        ((ConnectedComponent.mem_supp_iff c u).mp hu))
  have hcard_c : Nat.card c.supp = Fintype.card V := by
    rw [huniv, Nat.card_congr (Equiv.Set.univ V), Nat.card_eq_fintype_card]
  omega

/-- Every finite unicyclic graph has at least `3` vertices. -/
theorem IsUnicyclic.three_le_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) : 3 ≤ Fintype.card V :=
  three_le_card_of_not_isAcyclic hG.not_isAcyclic

/-- Every finite unicyclic graph has no isolated edge. -/
theorem IsUnicyclic.hasNoIsolatedEdge {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) : G.HasNoIsolatedEdge :=
  Connected.hasNoIsolatedEdge_of_three_le_card (isUnicyclic_iff.mp hG).1
    (IsUnicyclic.three_le_card hG)

end HasNoIsolatedEdge

/-! ### 2. Lemma 1: Endpoint Maximization on `[1, a]` -/

section LemmaOne

private lemma sub_augmentedSomborRatio_eq {x a : ℝ} (ha : a - 1 ≠ 0) (hxa : x + a - 2 ≠ 0) :
    (a + 1 + 2 / (a - 1)) - augmentedSomborRatio x a =
      (x - 1) * (a ^ 2 - a + 2 - (a - 1) * x) / ((a - 1) * (x + a - 2)) := by
  rw [augmentedSomborRatio_def]
  field_simp [ha, hxa]
  ring

/-- For `1 ≤ x ≤ a` and `1 < a`, `augmentedSomborRatio x a ≤ a + 1 + 2 / (a - 1)`. -/
theorem augmentedSomborRatio_le_of_one_le_le {x a : ℝ} (hx : 1 ≤ x) (hxa : x ≤ a) (ha : 1 < a) :
    augmentedSomborRatio x a ≤ a + 1 + 2 / (a - 1) := by
  have ha1 : 0 < a - 1 := by linarith
  have hden : 0 < x + a - 2 := by linarith
  have hid := sub_augmentedSomborRatio_eq ha1.ne' hden.ne'
  have hquad : 0 < a ^ 2 - a + 2 - (a - 1) * x := by
    have hmul : (a - 1) * x ≤ (a - 1) * a := mul_le_mul_of_nonneg_left hxa ha1.le
    linarith [show a ^ 2 - a + 2 - (a - 1) * a = 2 by ring]
  have hdiff : 0 ≤ (a + 1 + 2 / (a - 1)) - augmentedSomborRatio x a := by
    rw [hid]
    exact div_nonneg (mul_nonneg (by linarith) hquad.le) (mul_pos ha1 hden).le
  linarith

/-- For `1 ≤ x ≤ a` and `1 < a`, `augmentedSomborRatio x a = a + 1 + 2 / (a - 1)` if and only if
`x = 1`. -/
theorem augmentedSomborRatio_eq_iff_of_one_le_le {x a : ℝ} (hx : 1 ≤ x) (hxa : x ≤ a)
    (ha : 1 < a) :
    augmentedSomborRatio x a = a + 1 + 2 / (a - 1) ↔ x = 1 := by
  have ha1 : 0 < a - 1 := by linarith
  have hden : 0 < x + a - 2 := by linarith
  have hid := sub_augmentedSomborRatio_eq ha1.ne' hden.ne'
  have hquad : 0 < a ^ 2 - a + 2 - (a - 1) * x := by
    have hmul : (a - 1) * x ≤ (a - 1) * a := mul_le_mul_of_nonneg_left hxa ha1.le
    linarith [show a ^ 2 - a + 2 - (a - 1) * a = 2 by ring]
  constructor
  · intro heq
    have hzero : (x - 1) * (a ^ 2 - a + 2 - (a - 1) * x) / ((a - 1) * (x + a - 2)) = 0 := by
      rw [← hid, heq, sub_self]
    have hnum : (x - 1) * (a ^ 2 - a + 2 - (a - 1) * x) = 0 :=
      (div_eq_zero_iff.mp hzero).resolve_right (mul_pos ha1 hden).ne'
    have hx1 : x - 1 = 0 := (mul_eq_zero.mp hnum).resolve_right hquad.ne'
    linarith
  · rintro rfl
    rw [augmentedSomborRatio_def]
    field_simp [ha1.ne']
    ring

end LemmaOne

/-! ### 3. Lemma 2: Special Evaluations and Degree-Pair Bounds -/

section LemmaTwo

private lemma div_eq_add_div_of_mul {a b c d e : ℝ} (hb : b ≠ 0) (he : e ≠ 0)
    (h : a * e = (c * e + d) * b) : a / b = c + d / e := by
  rw [div_eq_iff hb, add_mul, ← mul_div_cancel_right₀ (c * b) he, div_mul_eq_mul_div,
    ← add_div, eq_div_iff he]
  linarith [show c * b * e + d * b = (c * e + d) * b by ring]

private lemma add_div_sub_add_div {a b c d e f : ℝ} (hc : c ≠ 0) (hf : f ≠ 0) :
    (a + b / c) - (d + e / f) = ((a - d) * c * f + b * f - e * c) / (c * f) := by
  rw [eq_div_iff (mul_ne_zero hc hf), sub_mul, add_mul, add_mul]
  have h1 : b / c * (c * f) = b * f := by
    rw [div_mul_eq_mul_div, mul_left_comm, mul_div_cancel_left₀ _ hc]
  have h2 : e / f * (c * f) = e * c := by
    rw [div_mul_eq_mul_div, mul_comm c f, mul_left_comm, mul_div_cancel_left₀ _ hf, mul_comm]
  rw [h1, h2]
  ring

/-- Exact evaluation of `augmentedSomborRatio (n - 2) (n - 2)` for `3 < n`. -/
theorem augmentedSomborRatio_sub_two_self {n : ℝ} (hn : 3 < n) :
    augmentedSomborRatio (n - 2) (n - 2) = n - 1 + 1 / (n - 3) := by
  rw [augmentedSomborRatio_def]
  exact div_eq_add_div_of_mul (by linarith) (by linarith) (by ring)

/-- Exact evaluation of `augmentedSomborRatio (n - 1) (n - 3)` for `3 < n`. -/
theorem augmentedSomborRatio_sub_one_sub_three {n : ℝ} (hn : 3 < n) :
    augmentedSomborRatio (n - 1) (n - 3) = n - 1 + 2 / (n - 3) := by
  rw [augmentedSomborRatio_def]
  exact div_eq_add_div_of_mul (by linarith) (by linarith) (by ring)

/-- Exact evaluation of `augmentedSomborRatio (n - 2) 1` for `3 < n`. -/
theorem augmentedSomborRatio_sub_two_one {n : ℝ} (hn : 3 < n) :
    augmentedSomborRatio (n - 2) 1 = n - 1 + 2 / (n - 3) := by
  rw [augmentedSomborRatio_def]
  exact div_eq_add_div_of_mul (by linarith) (by linarith) (by ring)

/-- Exact identity `augmentedSomborRatio (n - 1) (n - 3) = augmentedSomborRatio (n - 2) 1`. -/
theorem augmentedSomborRatio_sub_one_sub_three_eq_sub_two_one (n : ℝ) :
    augmentedSomborRatio (n - 1) (n - 3) = augmentedSomborRatio (n - 2) 1 := by
  by_cases hn : n = 3
  · subst hn; simp [augmentedSomborRatio_def]; norm_num
  · have hne1 : (n - 1) + (n - 3) - 2 ≠ 0 := by intro h; apply hn; linarith
    have hne2 : (n - 2) + 1 - 2 ≠ 0 := by intro h; apply hn; linarith
    rw [augmentedSomborRatio_def, augmentedSomborRatio_def, div_eq_div_iff hne1 hne2]
    ring

/-- Exact evaluation of `augmentedSomborRatio (n - 1) 2` for `1 < n`. -/
theorem augmentedSomborRatio_sub_one_two {n : ℝ} (hn : 1 < n) :
    augmentedSomborRatio (n - 1) 2 = n - 1 + 4 / (n - 1) := by
  rw [augmentedSomborRatio_def]
  exact div_eq_add_div_of_mul (by linarith) (by linarith) (by ring)

/-- Exact evaluation of `augmentedSomborRatio (n - 1) (n - 2)` for `5 / 2 < n`. -/
theorem augmentedSomborRatio_sub_one_sub_two {n : ℝ} (hn : 5 / 2 < n) :
    augmentedSomborRatio (n - 1) (n - 2) = n - 1 / 2 + 5 / (2 * (2 * n - 5)) := by
  rw [augmentedSomborRatio_def]
  exact div_eq_add_div_of_mul (by linarith) (by linarith) (by ring)

/-- Exact evaluation of `augmentedSomborRatio (n - 1) (n - 1)` for `2 < n`. -/
theorem augmentedSomborRatio_sub_one_self {n : ℝ} (hn : 2 < n) :
    augmentedSomborRatio (n - 1) (n - 1) = n + 1 / (n - 2) := by
  rw [augmentedSomborRatio_def]
  exact div_eq_add_div_of_mul (by linarith) (by linarith) (by ring)

/-- Exact evaluation of `augmentedSomborRatio (n - 1) 1` for `2 < n`. -/
theorem augmentedSomborRatio_sub_one_one {n : ℝ} (hn : 2 < n) :
    augmentedSomborRatio (n - 1) 1 = n + 2 / (n - 2) := by
  rw [augmentedSomborRatio_def]
  exact div_eq_add_div_of_mul (by linarith) (by linarith) (by ring)

/-- Sharp strict comparison `h(n - 2, n - 2) < h(n - 2, 1)` for `3 < n`. -/
theorem augmentedSomborRatio_sub_two_self_lt_sub_two_one {n : ℝ} (hn : 3 < n) :
    augmentedSomborRatio (n - 2) (n - 2) < augmentedSomborRatio (n - 2) 1 := by
  rw [augmentedSomborRatio_sub_two_self hn, augmentedSomborRatio_sub_two_one hn]
  have hpos : 0 < 1 / (n - 3) := div_pos zero_lt_one (by linarith)
  linarith [show 2 / (n - 3) = 1 / (n - 3) + 1 / (n - 3) by ring]

/-- Sharp strict comparison `h(n - 2, 1) < h(n - 1, 2)` for `5 < n`. -/
theorem augmentedSomborRatio_sub_two_one_lt_sub_one_two {n : ℝ} (hn : 5 < n) :
    augmentedSomborRatio (n - 2) 1 < augmentedSomborRatio (n - 1) 2 := by
  rw [augmentedSomborRatio_sub_two_one (by linarith),
    augmentedSomborRatio_sub_one_two (by linarith)]
  have h1 : 0 < n - 1 := by linarith
  have h3 : 0 < n - 3 := by linarith
  have hdiff : (n - 1 + 4 / (n - 1)) - (n - 1 + 2 / (n - 3)) =
      2 * (n - 5) / ((n - 1) * (n - 3)) := by
    rw [add_div_sub_add_div h1.ne' h3.ne']
    congr 1
    ring
  have hpos : 0 < 2 * (n - 5) / ((n - 1) * (n - 3)) :=
    div_pos (by linarith) (mul_pos h1 h3)
  linarith

/-- Sharp strict comparison `h(n - 1, 2) < h(n - 1, n - 2)` for `5 < n`. -/
theorem augmentedSomborRatio_sub_one_two_lt_sub_one_sub_two {n : ℝ} (hn : 5 < n) :
    augmentedSomborRatio (n - 1) 2 < augmentedSomborRatio (n - 1) (n - 2) := by
  rw [augmentedSomborRatio_sub_one_two (by linarith),
    augmentedSomborRatio_sub_one_sub_two (by linarith)]
  have h1 : 0 < n - 1 := by linarith
  have h25 : 0 < 2 * (2 * n - 5) := by linarith
  have hdiff : (n - 1 / 2 + 5 / (2 * (2 * n - 5))) - (n - 1 + 4 / (n - 1)) =
      2 * (n - 4) * (n - 5) / (2 * (2 * n - 5) * (n - 1)) := by
    rw [add_div_sub_add_div h25.ne' h1.ne']
    congr 1
    ring
  have hpos : 0 < 2 * (n - 4) * (n - 5) / (2 * (2 * n - 5) * (n - 1)) :=
    div_pos (mul_pos (by linarith) (by linarith)) (mul_pos h25 h1)
  linarith

/-- Sharp strict comparison `h(n - 1, n - 2) < h(n - 1, n - 1)` for `4 ≤ n`. -/
theorem augmentedSomborRatio_sub_one_sub_two_lt_sub_one_self {n : ℝ} (hn : 4 ≤ n) :
    augmentedSomborRatio (n - 1) (n - 2) < augmentedSomborRatio (n - 1) (n - 1) := by
  rw [augmentedSomborRatio_sub_one_sub_two (by linarith),
    augmentedSomborRatio_sub_one_self (by linarith)]
  have h2 : 0 < n - 2 := by linarith
  have h25 : 0 < 2 * (2 * n - 5) := by linarith
  have hdiff : (n + 1 / (n - 2)) - (n - 1 / 2 + 5 / (2 * (2 * n - 5))) =
      (2 * ((n - 4) ^ 2 + 3 * (n - 4) + 1)) / ((n - 2) * (2 * (2 * n - 5))) := by
    rw [add_div_sub_add_div h2.ne' h25.ne']
    congr 1
    ring
  have hnum : 0 < 2 * ((n - 4) ^ 2 + 3 * (n - 4) + 1) := by
    have hsq : 0 ≤ (n - 4) ^ 2 := sq_nonneg _
    linarith
  have hpos : 0 < (2 * ((n - 4) ^ 2 + 3 * (n - 4) + 1)) / ((n - 2) * (2 * (2 * n - 5))) :=
    div_pos hnum (mul_pos h2 h25)
  linarith

/-- Sharp strict comparison `h(n - 1, n - 1) < h(n - 1, 1)` for `2 < n`. -/
theorem augmentedSomborRatio_sub_one_self_lt_sub_one_one {n : ℝ} (hn : 2 < n) :
    augmentedSomborRatio (n - 1) (n - 1) < augmentedSomborRatio (n - 1) 1 := by
  rw [augmentedSomborRatio_sub_one_self hn, augmentedSomborRatio_sub_one_one hn]
  have hpos : 0 < 1 / (n - 2) := div_pos zero_lt_one (by linarith)
  linarith [show 2 / (n - 2) = 1 / (n - 2) + 1 / (n - 2) by ring]

/-- Full chain of inequalities for `8 < n`. -/
theorem augmentedSomborRatio_chain_of_eight_lt {n : ℕ} (hn : 8 < n) :
    augmentedSomborRatio ((n : ℝ) - 2) ((n : ℝ) - 2) <
        augmentedSomborRatio ((n : ℝ) - 1) ((n : ℝ) - 3) ∧
      augmentedSomborRatio ((n : ℝ) - 1) ((n : ℝ) - 3) =
        augmentedSomborRatio ((n : ℝ) - 2) 1 ∧
      augmentedSomborRatio ((n : ℝ) - 2) 1 <
        augmentedSomborRatio ((n : ℝ) - 1) 2 ∧
      augmentedSomborRatio ((n : ℝ) - 1) 2 <
        augmentedSomborRatio ((n : ℝ) - 1) ((n : ℝ) - 2) ∧
      augmentedSomborRatio ((n : ℝ) - 1) ((n : ℝ) - 2) <
        augmentedSomborRatio ((n : ℝ) - 1) ((n : ℝ) - 1) ∧
      augmentedSomborRatio ((n : ℝ) - 1) ((n : ℝ) - 1) <
        augmentedSomborRatio ((n : ℝ) - 1) 1 := by
  have hnR : (8 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1 : augmentedSomborRatio ((n : ℝ) - 2) ((n : ℝ) - 2) <
      augmentedSomborRatio ((n : ℝ) - 1) ((n : ℝ) - 3) := by
    rw [augmentedSomborRatio_sub_one_sub_three_eq_sub_two_one]
    exact augmentedSomborRatio_sub_two_self_lt_sub_two_one (by linarith)
  exact ⟨h1, augmentedSomborRatio_sub_one_sub_three_eq_sub_two_one _,
    augmentedSomborRatio_sub_two_one_lt_sub_one_two (by linarith),
    augmentedSomborRatio_sub_one_two_lt_sub_one_sub_two (by linarith),
    augmentedSomborRatio_sub_one_sub_two_lt_sub_one_self (by linarith),
    augmentedSomborRatio_sub_one_self_lt_sub_one_one (by linarith)⟩

private lemma quad_pos_of_endpoints {c b d u v y : ℝ} (hc : 0 ≤ c) (huv : u < v)
    (huy : u ≤ y) (hyv : y ≤ v)
    (hu : 0 < -c * u ^ 2 + b * u + d) (hv : 0 < -c * v ^ 2 + b * v + d) :
    0 < -c * y ^ 2 + b * y + d := by
  have hid : (v - u) * (-c * y ^ 2 + b * y + d) =
      (v - y) * (-c * u ^ 2 + b * u + d) + (y - u) * (-c * v ^ 2 + b * v + d) +
        c * (v - u) * (y - u) * (v - y) := by ring
  have h1 : 0 ≤ (v - y) * (-c * u ^ 2 + b * u + d) := mul_nonneg (by linarith) hu.le
  have h2 : 0 ≤ (y - u) * (-c * v ^ 2 + b * v + d) := mul_nonneg (by linarith) hv.le
  have h3 : 0 ≤ c * (v - u) * (y - u) * (v - y) := by
    have hcu : 0 ≤ c * (v - u) := mul_nonneg hc (by linarith)
    have hcuy : 0 ≤ c * (v - u) * (y - u) := mul_nonneg hcu (by linarith)
    exact mul_nonneg hcuy (by linarith)
  have hsum : 0 < (v - y) * (-c * u ^ 2 + b * u + d) +
      (y - u) * (-c * v ^ 2 + b * v + d) := by
    rcases lt_or_eq_of_le huy with hlt | rfl
    · exact add_pos_of_nonneg_of_pos h1 (mul_pos (by linarith) hv)
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) hu) h2
  nlinarith

private lemma endpoint_ratio_mono {x a : ℝ} (hx : 2 ≤ x) (hxa : x ≤ a) (ha : 3 ≤ a) :
    x + 1 + 2 / (x - 1) ≤ a + 1 + 2 / (a - 1) := by
  have hx1 : 0 < x - 1 := by linarith
  have ha1 : 0 < a - 1 := by linarith
  have hid : (a + 1 + 2 / (a - 1)) - (x + 1 + 2 / (x - 1)) =
      (a - x) * ((a - 1) * (x - 1) - 2) / ((a - 1) * (x - 1)) := by
    field_simp [hx1.ne', ha1.ne']
    ring
  have hprod : 2 ≤ (a - 1) * (x - 1) := by nlinarith
  have hnonneg : 0 ≤ (a - x) * ((a - 1) * (x - 1) - 2) / ((a - 1) * (x - 1)) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_pos ha1 hx1).le
  linarith

private lemma endpoint_ratio_strictMono {x a : ℝ} (hx : 2 ≤ x) (hxa : x < a) (ha : 4 ≤ a) :
    x + 1 + 2 / (x - 1) < a + 1 + 2 / (a - 1) := by
  have hx1 : 0 < x - 1 := by linarith
  have ha1 : 0 < a - 1 := by linarith
  have hid : (a + 1 + 2 / (a - 1)) - (x + 1 + 2 / (x - 1)) =
      (a - x) * ((a - 1) * (x - 1) - 2) / ((a - 1) * (x - 1)) := by
    field_simp [hx1.ne', ha1.ne']
    ring
  have hprod : 3 ≤ (a - 1) * (x - 1) := by nlinarith
  have hpos : 0 < (a - x) * ((a - 1) * (x - 1) - 2) / ((a - 1) * (x - 1)) :=
    div_pos (mul_pos (by linarith) (by linarith)) (mul_pos ha1 hx1)
  linarith

private lemma ratio_sub_one_lt_sub_two_self {n : ℕ} (hn : 8 < n) {y : ℕ}
    (hy3 : 3 ≤ y) (hy4 : y ≤ n - 4) :
    augmentedSomborRatio ((n : ℝ) - 1) (y : ℝ) <
      augmentedSomborRatio ((n : ℝ) - 2) ((n : ℝ) - 2) := by
  have hnR : (9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hy3R : (3 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy3
  have hy4R : (y : ℝ) ≤ (n : ℝ) - 4 := by
    have : ((n - 4 : ℕ) : ℝ) = (n : ℝ) - 4 := by rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
    rw [← this]
    exact_mod_cast hy4
  have hden0 : ((n : ℝ) - 2) + ((n : ℝ) - 2) - 2 ≠ 0 := by linarith
  have hden1 : 0 < (n : ℝ) - 3 := by linarith
  have hden2 : 0 < (n : ℝ) - 1 + (y : ℝ) - 2 := by linarith
  have hself : augmentedSomborRatio ((n : ℝ) - 2) ((n : ℝ) - 2) =
      ((n : ℝ) - 2) ^ 2 / ((n : ℝ) - 3) := by
    rw [augmentedSomborRatio_def, div_eq_div_iff hden0 hden1.ne']
    ring
  have hid : augmentedSomborRatio ((n : ℝ) - 2) ((n : ℝ) - 2) -
      augmentedSomborRatio ((n : ℝ) - 1) (y : ℝ) =
      (-((n : ℝ) - 3) * (y : ℝ) ^ 2 + ((n : ℝ) - 2) ^ 2 * (y : ℝ) +
        ((n : ℝ) - 3) * (((n : ℝ) - 2) ^ 2 - ((n : ℝ) - 1) ^ 2)) /
      (((n : ℝ) - 3) * ((n : ℝ) - 1 + (y : ℝ) - 2)) := by
    rw [hself, augmentedSomborRatio_def, div_sub_div _ _ hden1.ne' hden2.ne']
    congr 1
    ring
  have hq3 : 0 < -((n : ℝ) - 3) * (3 : ℝ) ^ 2 + ((n : ℝ) - 2) ^ 2 * 3 +
      ((n : ℝ) - 3) * (((n : ℝ) - 2) ^ 2 - ((n : ℝ) - 1) ^ 2) := by
    have hsq : 0 ≤ ((n : ℝ) - 9) ^ 2 := sq_nonneg _
    linarith [show -((n : ℝ) - 3) * (3 : ℝ) ^ 2 + ((n : ℝ) - 2) ^ 2 * 3 +
      ((n : ℝ) - 3) * (((n : ℝ) - 2) ^ 2 - ((n : ℝ) - 1) ^ 2) =
      ((n : ℝ) - 9) ^ 2 + 6 * ((n : ℝ) - 9) + 3 by ring]
  have hq4 : 0 < -((n : ℝ) - 3) * ((n : ℝ) - 4) ^ 2 + ((n : ℝ) - 2) ^ 2 * ((n : ℝ) - 4) +
      ((n : ℝ) - 3) * (((n : ℝ) - 2) ^ 2 - ((n : ℝ) - 1) ^ 2) := by
    have hsq : 0 ≤ ((n : ℝ) - 9) ^ 2 := sq_nonneg _
    linarith [show -((n : ℝ) - 3) * ((n : ℝ) - 4) ^ 2 + ((n : ℝ) - 2) ^ 2 * ((n : ℝ) - 4) +
      ((n : ℝ) - 3) * (((n : ℝ) - 2) ^ 2 - ((n : ℝ) - 1) ^ 2) =
      ((n : ℝ) - 9) ^ 2 + 7 * ((n : ℝ) - 9) + 5 by ring]
  have hnum := quad_pos_of_endpoints hden1.le (by linarith : (3 : ℝ) < (n : ℝ) - 4) hy3R hy4R
    hq3 hq4
  have hpos : 0 < (-((n : ℝ) - 3) * (y : ℝ) ^ 2 + ((n : ℝ) - 2) ^ 2 * (y : ℝ) +
      ((n : ℝ) - 3) * (((n : ℝ) - 2) ^ 2 - ((n : ℝ) - 1) ^ 2)) /
      (((n : ℝ) - 3) * ((n : ℝ) - 1 + (y : ℝ) - 2)) :=
    div_pos hnum (mul_pos hden1 hden2)
  linarith

private lemma ratio_sub_two_lt_sub_two_self {n : ℕ} (hn : 8 < n) {y : ℕ}
    (hy2 : 2 ≤ y) (hy3 : y ≤ n - 3) :
    augmentedSomborRatio ((n : ℝ) - 2) (y : ℝ) <
      augmentedSomborRatio ((n : ℝ) - 2) ((n : ℝ) - 2) := by
  have hnR : (9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hy2R : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy2
  have hy3R : (y : ℝ) ≤ (n : ℝ) - 3 := by
    have : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
    rw [← this]
    exact_mod_cast hy3
  have hden0 : ((n : ℝ) - 2) + ((n : ℝ) - 2) - 2 ≠ 0 := by linarith
  have hden1 : 0 < (n : ℝ) - 3 := by linarith
  have hden2 : 0 < (n : ℝ) - 2 + (y : ℝ) - 2 := by linarith
  have hself : augmentedSomborRatio ((n : ℝ) - 2) ((n : ℝ) - 2) =
      ((n : ℝ) - 2) ^ 2 / ((n : ℝ) - 3) := by
    rw [augmentedSomborRatio_def, div_eq_div_iff hden0 hden1.ne']
    ring
  have hid : augmentedSomborRatio ((n : ℝ) - 2) ((n : ℝ) - 2) -
      augmentedSomborRatio ((n : ℝ) - 2) (y : ℝ) =
      (-((n : ℝ) - 3) * (y : ℝ) ^ 2 + ((n : ℝ) - 2) ^ 2 * (y : ℝ) - ((n : ℝ) - 2) ^ 2) /
      (((n : ℝ) - 3) * ((n : ℝ) - 2 + (y : ℝ) - 2)) := by
    rw [hself, augmentedSomborRatio_def, div_sub_div _ _ hden1.ne' hden2.ne']
    congr 1
    ring
  have hq2 : 0 < -((n : ℝ) - 3) * (2 : ℝ) ^ 2 + ((n : ℝ) - 2) ^ 2 * 2 +
      (-((n : ℝ) - 2) ^ 2) := by
    have heq : -((n : ℝ) - 3) * (2 : ℝ) ^ 2 + ((n : ℝ) - 2) ^ 2 * 2 + (-((n : ℝ) - 2) ^ 2) =
        ((n : ℝ) - 4) ^ 2 := by ring
    rw [heq]
    exact sq_pos_of_pos (by linarith)
  have hq3 : 0 < -((n : ℝ) - 3) * ((n : ℝ) - 3) ^ 2 + ((n : ℝ) - 2) ^ 2 * ((n : ℝ) - 3) +
      (-((n : ℝ) - 2) ^ 2) := by
    have hsq : 0 ≤ ((n : ℝ) - 4) ^ 2 := sq_nonneg _
    linarith [show -((n : ℝ) - 3) * ((n : ℝ) - 3) ^ 2 + ((n : ℝ) - 2) ^ 2 * ((n : ℝ) - 3) +
      (-((n : ℝ) - 2) ^ 2) = ((n : ℝ) - 4) ^ 2 + ((n : ℝ) - 4) - 1 by ring]
  have hnum := quad_pos_of_endpoints hden1.le (by linarith : (2 : ℝ) < (n : ℝ) - 3) hy2R hy3R
    hq2 hq3
  have hpos : 0 < (-((n : ℝ) - 3) * (y : ℝ) ^ 2 + ((n : ℝ) - 2) ^ 2 * (y : ℝ) -
      ((n : ℝ) - 2) ^ 2) / (((n : ℝ) - 3) * ((n : ℝ) - 2 + (y : ℝ) - 2)) :=
    div_pos (by linarith) (mul_pos hden1 hden2)
  linarith

/-- Strict upper bound on `augmentedSomborRatio x y` relative to
`augmentedSomborRatio (n - 2) (n - 2)` for `8 < n` and ordered integer degrees `1 ≤ y ≤ x` with
`x ≤ n - 1` and `2 < x + y` outside the seven top pairs. -/
theorem augmentedSomborRatio_lt_sub_two_self_of_eight_lt {n x y : ℕ} (hn : 8 < n)
    (hy : 1 ≤ y) (hyx : y ≤ x) (hxn : x ≤ n - 1) (hsum : 2 < x + y)
    (hNotMem :
      (x, y) ∉
        ({(n - 1, 1), (n - 1, 2), (n - 2, 1), (n - 2, n - 2), (n - 1, n - 3),
          (n - 1, n - 2), (n - 1, n - 1)} : Finset (ℕ × ℕ))) :
    augmentedSomborRatio (x : ℝ) (y : ℝ) <
      augmentedSomborRatio ((n : ℝ) - 2) ((n : ℝ) - 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or, not_and] at hNotMem
  rcases hNotMem with ⟨h91, h92, h81, h88, h93, h98, h99⟩
  rcases Nat.eq_or_lt_of_le hxn with rfl | hlt1
  · have hxcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hxcast]
    have hy3 : 3 ≤ y := by
      have : y ≠ 1 := h91 rfl
      have : y ≠ 2 := h92 rfl
      omega
    have hy4 : y ≤ n - 4 := by
      have : y ≠ n - 3 := h93 rfl
      have : y ≠ n - 2 := h98 rfl
      have : y ≠ n - 1 := h99 rfl
      omega
    exact ratio_sub_one_lt_sub_two_self hn hy3 hy4
  · have hxn2 : x ≤ n - 2 := by omega
    rcases Nat.eq_or_lt_of_le hxn2 with rfl | hlt2
    · have hxcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
      rw [hxcast]
      have hy2 : 2 ≤ y := by
        have : y ≠ 1 := h81 rfl
        omega
      have hy3 : y ≤ n - 3 := by
        have : y ≠ n - 2 := h88 rfl
        omega
      exact ratio_sub_two_lt_sub_two_self hn hy2 hy3
    · have hx2 : 2 ≤ x := by omega
      have hxn3 : x ≤ n - 3 := by omega
      have hxR : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx2
      have hyR : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
      have hyxR : (y : ℝ) ≤ (x : ℝ) := by exact_mod_cast hyx
      have hxn3R : (x : ℝ) ≤ (n : ℝ) - 3 := by
        have : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by
          rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
        rw [← this]
        exact_mod_cast hxn3
      have hnR : (9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h1 : augmentedSomborRatio (y : ℝ) (x : ℝ) ≤ (x : ℝ) + 1 + 2 / ((x : ℝ) - 1) :=
        augmentedSomborRatio_le_of_one_le_le hyR hyxR (by linarith)
      have h2 : (x : ℝ) + 1 + 2 / ((x : ℝ) - 1) ≤
          ((n : ℝ) - 3) + 1 + 2 / (((n : ℝ) - 3) - 1) :=
        endpoint_ratio_mono hxR hxn3R (by linarith)
      have h3 : ((n : ℝ) - 3) + 1 + 2 / (((n : ℝ) - 3) - 1) <
          augmentedSomborRatio ((n : ℝ) - 2) ((n : ℝ) - 2) := by
        rw [augmentedSomborRatio_sub_two_self (by linarith)]
        have hden3 : 0 < (n : ℝ) - 3 := by linarith
        have hden4 : 0 < (n : ℝ) - 4 := by linarith
        have hden4' : (n : ℝ) - 3 - 1 ≠ 0 := by linarith
        have hdiff : ((n : ℝ) - 1 + 1 / ((n : ℝ) - 3)) -
            (((n : ℝ) - 3) + 1 + 2 / (((n : ℝ) - 3) - 1)) =
            (((n : ℝ) - 6) ^ 2 + 4 * ((n : ℝ) - 6) + 2) / (((n : ℝ) - 3) * ((n : ℝ) - 4)) := by
          field_simp [hden3.ne', hden4.ne', hden4']
          ring
        have hnum : 0 < ((n : ℝ) - 6) ^ 2 + 4 * ((n : ℝ) - 6) + 2 := by
          have hsq : 0 ≤ ((n : ℝ) - 6) ^ 2 := sq_nonneg _
          linarith
        have hpos : 0 < (((n : ℝ) - 6) ^ 2 + 4 * ((n : ℝ) - 6) + 2) /
            (((n : ℝ) - 3) * ((n : ℝ) - 4)) :=
          div_pos hnum (mul_pos hden3 hden4)
        linarith
      rw [augmentedSomborRatio_comm] at h1
      exact (h1.trans h2).trans_lt h3

/-- For a graph `G` of order `n > 8` with no isolated edge and an edge `u ~ v`, if
`(max (G.degree u) (G.degree v), min (G.degree u) (G.degree v))` is not one of the seven top
degree pairs, then `augmentedSomborRatio (G.degree u) (G.degree v)` is strictly less than
`augmentedSomborRatio (n - 2) (n - 2)`. -/
theorem augmentedSomborRatio_degree_lt_of_eight_lt {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hCard : 8 < Fintype.card V)
    (hNoIso : G.HasNoIsolatedEdge) {u v : V} (huv : G.Adj u v)
    (hNotMem :
      (max (G.degree u) (G.degree v), min (G.degree u) (G.degree v)) ∉
        ({(Fintype.card V - 1, 1), (Fintype.card V - 1, 2), (Fintype.card V - 2, 1),
          (Fintype.card V - 2, Fintype.card V - 2), (Fintype.card V - 1, Fintype.card V - 3),
          (Fintype.card V - 1, Fintype.card V - 2),
          (Fintype.card V - 1, Fintype.card V - 1)} : Finset (ℕ × ℕ))) :
    augmentedSomborRatio (G.degree u) (G.degree v) <
      augmentedSomborRatio ((Fintype.card V : ℝ) - 2) ((Fintype.card V : ℝ) - 2) := by
  have hdu_pos : 1 ≤ G.degree u := huv.degree_pos_left
  have hdv_pos : 1 ≤ G.degree v := huv.degree_pos_right
  have hdu_lt : G.degree u ≤ Fintype.card V - 1 := Nat.le_sub_one_of_lt (G.degree_lt_card_verts u)
  have hdv_lt : G.degree v ≤ Fintype.card V - 1 := Nat.le_sub_one_of_lt (G.degree_lt_card_verts v)
  have hsum : 2 < G.degree u + G.degree v :=
    hasNoIsolatedEdge_iff_two_lt_degree_add.mp hNoIso huv
  have hlt := augmentedSomborRatio_lt_sub_two_self_of_eight_lt hCard
    (le_min hdu_pos hdv_pos) min_le_max (max_le hdu_lt hdv_lt)
    (by omega : 2 < max (G.degree u) (G.degree v) + min (G.degree u) (G.degree v)) hNotMem
  rcases le_total (G.degree u) (G.degree v) with hle | hle
  · rw [max_eq_right hle, min_eq_left hle] at hlt
    rwa [augmentedSomborRatio_comm]
  · rwa [max_eq_left hle, min_eq_right hle] at hlt

/-- Ordered corollary of
`Papers.arxiv_2512_00618.augmentedSomborRatio_degree_lt_of_eight_lt` when
`G.degree v ≤ G.degree u`. -/
theorem augmentedSomborRatio_degree_lt_of_eight_lt_of_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hCard : 8 < Fintype.card V)
    (hNoIso : G.HasNoIsolatedEdge) {u v : V} (huv : G.Adj u v)
    (hle : G.degree v ≤ G.degree u)
    (hNotMem :
      (G.degree u, G.degree v) ∉
        ({(Fintype.card V - 1, 1), (Fintype.card V - 1, 2), (Fintype.card V - 2, 1),
          (Fintype.card V - 2, Fintype.card V - 2), (Fintype.card V - 1, Fintype.card V - 3),
          (Fintype.card V - 1, Fintype.card V - 2),
          (Fintype.card V - 1, Fintype.card V - 1)} : Finset (ℕ × ℕ))) :
    augmentedSomborRatio (G.degree u) (G.degree v) <
      augmentedSomborRatio ((Fintype.card V : ℝ) - 2) ((Fintype.card V : ℝ) - 2) := by
  refine augmentedSomborRatio_degree_lt_of_eight_lt hCard hNoIso huv ?_
  simpa only [max_eq_left hle, min_eq_right hle] using hNotMem

/-- Upper bound `augmentedSomborRatio x y ≤ (n : ℝ) - 1 + 2 / ((n : ℝ) - 3)` for integer degrees
`1 ≤ y ≤ x ≤ n - 2` with `2 ≤ x` and `5 ≤ n`. -/
theorem augmentedSomborRatio_le_of_le_sub_two {n x y : ℕ} (hn : 5 ≤ n)
    (hy : 1 ≤ y) (hyx : y ≤ x) (hxn : x ≤ n - 2) (hx : 2 ≤ x) :
    augmentedSomborRatio (x : ℝ) (y : ℝ) ≤ (n : ℝ) - 1 + 2 / ((n : ℝ) - 3) := by
  have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hxR : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hyR : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  have hyxR : (y : ℝ) ≤ (x : ℝ) := by exact_mod_cast hyx
  have hxnR : (x : ℝ) ≤ (n : ℝ) - 2 := by
    have : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
    rw [← this]
    exact_mod_cast hxn
  have h1 : augmentedSomborRatio (y : ℝ) (x : ℝ) ≤ (x : ℝ) + 1 + 2 / ((x : ℝ) - 1) :=
    augmentedSomborRatio_le_of_one_le_le hyR hyxR (by linarith)
  have h2 : (x : ℝ) + 1 + 2 / ((x : ℝ) - 1) ≤ ((n : ℝ) - 2) + 1 + 2 / (((n : ℝ) - 2) - 1) :=
    endpoint_ratio_mono hxR hxnR (by linarith)
  rw [augmentedSomborRatio_comm] at h1
  calc augmentedSomborRatio (x : ℝ) (y : ℝ)
      ≤ ((n : ℝ) - 2) + 1 + 2 / (((n : ℝ) - 2) - 1) := h1.trans h2
    _ = (n : ℝ) - 1 + 2 / ((n : ℝ) - 3) := by ring

/-- Strict upper bound `augmentedSomborRatio x y < (n : ℝ) - 1 + 2 / ((n : ℝ) - 3)` for
`6 ≤ n`, `1 ≤ y ≤ x ≤ n - 2`, `2 ≤ x`, and `(x, y) ≠ (n - 2, 1)`. -/
theorem augmentedSomborRatio_lt_of_le_sub_two_of_ne {n x y : ℕ} (hn : 6 ≤ n)
    (hy : 1 ≤ y) (hyx : y ≤ x) (hxn : x ≤ n - 2) (hx : 2 ≤ x) (hne : (x, y) ≠ (n - 2, 1)) :
    augmentedSomborRatio (x : ℝ) (y : ℝ) < (n : ℝ) - 1 + 2 / ((n : ℝ) - 3) := by
  have hnR : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hxR : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hyR : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  have hyxR : (y : ℝ) ≤ (x : ℝ) := by exact_mod_cast hyx
  have hxnR : (x : ℝ) ≤ (n : ℝ) - 2 := by
    have : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
    rw [← this]
    exact_mod_cast hxn
  rcases Nat.eq_or_lt_of_le hxn with rfl | hlt
  · have hyne : y ≠ 1 := fun h ↦ hne (Prod.ext rfl h)
    have hle := augmentedSomborRatio_le_of_one_le_le hyR hyxR (by linarith)
    have hneR : augmentedSomborRatio (y : ℝ) ((n - 2 : ℕ) : ℝ) ≠
        ((n - 2 : ℕ) : ℝ) + 1 + 2 / (((n - 2 : ℕ) : ℝ) - 1) := by
      rw [ne_eq, augmentedSomborRatio_eq_iff_of_one_le_le hyR hyxR (by linarith)]
      exact_mod_cast hyne
    have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
    rw [augmentedSomborRatio_comm, hcast]
    have hltR := lt_of_le_of_ne hle hneR
    rw [hcast, show (n : ℝ) - 2 - 1 = (n : ℝ) - 3 by ring] at hltR
    linarith
  · have h1 : augmentedSomborRatio (y : ℝ) (x : ℝ) ≤ (x : ℝ) + 1 + 2 / ((x : ℝ) - 1) :=
      augmentedSomborRatio_le_of_one_le_le hyR hyxR (by linarith)
    have hxltR : (x : ℝ) < (n : ℝ) - 2 := by
      have : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
      rw [← this]
      exact_mod_cast hlt
    have h2 : (x : ℝ) + 1 + 2 / ((x : ℝ) - 1) < ((n : ℝ) - 2) + 1 + 2 / (((n : ℝ) - 2) - 1) :=
      endpoint_ratio_strictMono hxR hxltR (by linarith)
    rw [augmentedSomborRatio_comm] at h1
    have hlt' := h1.trans_lt h2
    linarith [show ((n : ℝ) - 2) + 1 + 2 / ((n : ℝ) - 2 - 1) =
      (n : ℝ) - 1 + 2 / ((n : ℝ) - 3) by ring]

/-- Strict upper bound `augmentedSomborRatio x y < (n : ℝ) - 1 + 2 / ((n : ℝ) - 3)` for
`5 ≤ n`, `2 ≤ y ≤ x ≤ n - 2`. -/
theorem augmentedSomborRatio_lt_of_le_sub_two_of_two_le {n x y : ℕ} (hn : 5 ≤ n)
    (hy : 2 ≤ y) (hyx : y ≤ x) (hxn : x ≤ n - 2) :
    augmentedSomborRatio (x : ℝ) (y : ℝ) < (n : ℝ) - 1 + 2 / ((n : ℝ) - 3) := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn6
  · have : x = 2 ∨ x = 3 := by omega
    rcases this with rfl | rfl
    · have : y = 2 := by omega
      subst this
      rw [augmentedSomborRatio_def]
      norm_num
    · have : y = 2 ∨ y = 3 := by omega
      rcases this with rfl | rfl <;> rw [augmentedSomborRatio_def] <;> norm_num
  · exact augmentedSomborRatio_lt_of_le_sub_two_of_ne hn6 (by omega) hyx hxn (by omega)
      fun h ↦ by cases h; omega

/-- Strict upper bound `augmentedSomborRatio x y < (n : ℝ) - 1 + 2 / ((n : ℝ) - 3)` for
`6 ≤ n`, `1 ≤ y ≤ x ≤ n - 3`, `2 ≤ x`. -/
theorem augmentedSomborRatio_lt_of_le_sub_three {n x y : ℕ} (hn : 6 ≤ n)
    (hy : 1 ≤ y) (hyx : y ≤ x) (hxn : x ≤ n - 3) (hx : 2 ≤ x) :
    augmentedSomborRatio (x : ℝ) (y : ℝ) < (n : ℝ) - 1 + 2 / ((n : ℝ) - 3) :=
  augmentedSomborRatio_lt_of_le_sub_two_of_ne hn hy hyx (by omega) hx
    fun h ↦ by have := congrArg Prod.fst h; omega

end LemmaTwo

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Intended-domain witness: attaching `1` pendant to each vertex of `cycleGraph 3` gives a
non-regular unicyclic graph of order `6` with no isolated edge. -/
theorem hasNoIsolatedEdge_attachPendants_cycleGraph_three :
    ((cycleGraph 3).attachPendants (fun _ ↦ 1)).HasNoIsolatedEdge :=
  IsUnicyclic.hasNoIsolatedEdge attachPendants_cycleGraph_three_witness.1

/-- Sharpness witness for `augmentedSomborRatio_le_of_le_sub_two`: at `n = 10`, the degree pair
`(8, 1) = (n - 2, 1)` attains equality `augmentedSomborRatio 8 1 = 10 - 1 + 2 / (10 - 3)`. -/
theorem augmentedSomborRatio_eight_one :
    augmentedSomborRatio ((8 : ℕ) : ℝ) ((1 : ℕ) : ℝ) = (10 : ℝ) - 1 + 2 / ((10 : ℝ) - 3) := by
  rw [augmentedSomborRatio_def]
  norm_num

/-- Joint intended-domain non-vacuity witness for `augmentedSomborRatio_degree_lt_of_eight_lt`:
`cycleGraph 9` has order `9 > 8`, has no isolated edge, has adjacent vertices `0 ~ 1` whose degree
pair `(2, 2)` avoids the seven excluded pairs, and satisfies
`augmentedSomborRatio ((cycleGraph 9).degree 0) ((cycleGraph 9).degree 1) <
augmentedSomborRatio (9 - 2) (9 - 2)`. -/
theorem cycleGraph_nine_lemma_two_witness :
    8 < Fintype.card (Fin 9) ∧
      (cycleGraph 9).HasNoIsolatedEdge ∧
      (cycleGraph 9).Adj 0 1 ∧
      (max ((cycleGraph 9).degree 0) ((cycleGraph 9).degree 1),
        min ((cycleGraph 9).degree 0) ((cycleGraph 9).degree 1)) ∉
        ({(Fintype.card (Fin 9) - 1, 1), (Fintype.card (Fin 9) - 1, 2),
          (Fintype.card (Fin 9) - 2, 1), (Fintype.card (Fin 9) - 2, Fintype.card (Fin 9) - 2),
          (Fintype.card (Fin 9) - 1, Fintype.card (Fin 9) - 3),
          (Fintype.card (Fin 9) - 1, Fintype.card (Fin 9) - 2),
          (Fintype.card (Fin 9) - 1, Fintype.card (Fin 9) - 1)} : Finset (ℕ × ℕ)) ∧
      augmentedSomborRatio ((cycleGraph 9).degree 0) ((cycleGraph 9).degree 1) <
        augmentedSomborRatio ((Fintype.card (Fin 9) : ℝ) - 2) ((Fintype.card (Fin 9) : ℝ) - 2) := by
  have hCard : 8 < Fintype.card (Fin 9) := by decide
  have hNoIso : (cycleGraph 9).HasNoIsolatedEdge := hasNoIsolatedEdge_cycleGraph (by decide)
  have hadj : (cycleGraph 9).Adj 0 1 := by decide
  have hdeg0 : (cycleGraph 9).degree 0 = 2 := cycleGraph_degree_three_le (n := 6)
  have hdeg1 : (cycleGraph 9).degree 1 = 2 := cycleGraph_degree_three_le (n := 6)
  have hNotMem :
      (max ((cycleGraph 9).degree 0) ((cycleGraph 9).degree 1),
        min ((cycleGraph 9).degree 0) ((cycleGraph 9).degree 1)) ∉
        ({(Fintype.card (Fin 9) - 1, 1), (Fintype.card (Fin 9) - 1, 2),
          (Fintype.card (Fin 9) - 2, 1), (Fintype.card (Fin 9) - 2, Fintype.card (Fin 9) - 2),
          (Fintype.card (Fin 9) - 1, Fintype.card (Fin 9) - 3),
          (Fintype.card (Fin 9) - 1, Fintype.card (Fin 9) - 2),
          (Fintype.card (Fin 9) - 1, Fintype.card (Fin 9) - 1)} : Finset (ℕ × ℕ)) := by
    rw [hdeg0, hdeg1, Fintype.card_fin]
    decide
  exact ⟨hCard, hNoIso, hadj, hNotMem,
    augmentedSomborRatio_degree_lt_of_eight_lt hCard hNoIso hadj hNotMem⟩

end Witnesses

end Papers.arxiv_2512_00618
