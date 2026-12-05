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

public import Papers.arxiv_2512_00618.UnicyclicExtreme

/-!
# Maximum Augmented Sombor Index of Unicyclic Graphs

This module proves the sharp upper bound on the augmented Sombor (ASO) index
(`SimpleGraph.augmentedSomborIndex`) among all finite unicyclic graphs (`SimpleGraph.IsUnicyclic`),
characterizing `SimpleGraph.starPlusEdgeGraph` ($S'_n$, the star plus a single edge) as the unique
maximizer for every order $n \ge 3$, built on `Papers.arxiv_2512_00618.Basic` and
`Papers.arxiv_2512_00618.UnicyclicExtreme`.

## Main declarations

- **Numerical claim and main theorem**:
  - `Papers.arxiv_2512_00618.unicyclic_claim_one`,
    `Papers.arxiv_2512_00618.IsUnicyclic.augmentedSomborIndex_lt_of_maxDegree_lt`,
    `Papers.arxiv_2512_00618.IsUnicyclic.augmentedSomborIndex_le`,
    `Papers.arxiv_2512_00618.IsUnicyclic.augmentedSomborIndex_eq_iff`.
- **Concrete witnesses and edge-ratio counterexample**:
  - `Papers.arxiv_2512_00618.isUnicyclic_cycleGraph`,
    `Papers.arxiv_2512_00618.augmentedSomborIndex_cycleGraph_four_lt_starPlusEdgeGraph_four`,
    `Papers.arxiv_2512_00618.cycleFourSixPendants`,
    `Papers.arxiv_2512_00618.cycleFourSixPendants_isUnicyclic_and_witness`,
    `Papers.arxiv_2512_00618.not_strict_ineq_1r0_cycleFourSixPendants`
    (using `SimpleGraph.augmentedSomborIndex_cycleGraph` and `SimpleGraph.augmentedSomborWeight`
    from `PaperLib.Combinatorics.TopologicalIndex.AugmentedSombor`).

## Source correspondence

Corresponds to `arXiv_version.tex` (`arXiv:2512.00618v1`, Section 2,
lines 218–375):
- Lines 218–223: `Papers.arxiv_2512_00618.unicyclicMaxAsoBound`,
  `Papers.arxiv_2512_00618.IsUnicyclic.augmentedSomborIndex_le`,
  `Papers.arxiv_2512_00618.IsUnicyclic.augmentedSomborIndex_eq_iff`.
- Lines 229–234 (`\eqref{1r0}`):
  `Papers.arxiv_2512_00618.not_strict_ineq_1r0_cycleFourSixPendants`.
- Lines 273–297: `Papers.arxiv_2512_00618.unicyclic_claim_one`.
- Lines 235–374: `Papers.arxiv_2512_00618.IsUnicyclic.augmentedSomborIndex_lt_of_maxDegree_lt`
  (extended analytically across all $n \ge 3$, covering $n = 3, 4$, $5 \le n \le 9$, and $10 \le
  n$).

## Source discrepancies

1. **Proof-step discrepancy on pendant edges (`arXiv:2512.00618v1`, `arXiv_version.tex`, lines
   229–234, `\eqref{1r0}`)**:
   In the proof of Theorem 1, the strict inequality
   $\sqrt{(d_i^2 + d_j^2)/(d_i + d_j - 2)} < \sqrt{n - 1 + 2/(n - 3)}$
   is stated for all edges with $1 \le d_j \le d_i \le n - 2$, whereas equality holds whenever
   $(d_i, d_j) = (n - 2, 1)$ (witnessed at $n = 10$ by
   `Papers.arxiv_2512_00618.cycleFourSixPendants` and explicitly refuted for strict `<` in
   `Papers.arxiv_2512_00618.not_strict_ineq_1r0_cycleFourSixPendants`).
   Replacing `\eqref{1r0}` with the non-strict bound
   `Papers.arxiv_2512_00618.augmentedSomborRatio_le_of_le_sub_two` (with weights
   `SimpleGraph.augmentedSomborWeight`) keeps the strict inequality in all four cases of the main
   proof valid.
-/

public section

open scoped Finset

namespace Papers.arxiv_2512_00618

open SimpleGraph

/-! ### 1. Auxiliary Ratio Inequalities and Claim 1 -/

section ClaimOne

private lemma edge_ratio_lt_pendant_ratio {n : ℕ} (hn : 5 ≤ n) :
    (n : ℝ) - 1 + 2 / ((n : ℝ) - 3) < (n : ℝ) + 2 / ((n : ℝ) - 2) := by
  have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden3 : 2 ≤ (n : ℝ) - 3 := by linarith
  have hle1 : 2 / ((n : ℝ) - 3) ≤ 1 := (div_le_one (by linarith)).mpr hden3
  have hpos2 : 0 < 2 / ((n : ℝ) - 2) := div_pos zero_lt_two (by linarith)
  linarith

private lemma sqrt_edge_ratio_lt_pendant {n : ℕ} (hn : 5 ≤ n) :
    Real.sqrt ((n : ℝ) - 1 + 2 / ((n : ℝ) - 3)) <
      Real.sqrt ((n : ℝ) + 2 / ((n : ℝ) - 2)) := by
  have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnonneg : 0 ≤ (n : ℝ) - 1 + 2 / ((n : ℝ) - 3) := by
    have : 0 ≤ 2 / ((n : ℝ) - 3) := div_nonneg zero_le_two (by linarith)
    linarith
  exact (Real.sqrt_lt_sqrt_iff hnonneg).mpr (edge_ratio_lt_pendant_ratio hn)

private lemma edge_ratio_le_two_ratio {n : ℕ} (hn : 5 ≤ n) :
    (n : ℝ) - 1 + 2 / ((n : ℝ) - 3) ≤ (n : ℝ) - 1 + 4 / ((n : ℝ) - 1) := by
  have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : 0 < (n : ℝ) - 1 := by linarith
  have h3 : 0 < (n : ℝ) - 3 := by linarith
  have hdiff : 4 / ((n : ℝ) - 1) - 2 / ((n : ℝ) - 3) =
      2 * ((n : ℝ) - 5) / (((n : ℝ) - 1) * ((n : ℝ) - 3)) := by
    field_simp [h1.ne', h3.ne']
    ring
  have hnonneg : 0 ≤ 2 * ((n : ℝ) - 5) / (((n : ℝ) - 1) * ((n : ℝ) - 3)) :=
    div_nonneg (by linarith) (mul_pos h1 h3).le
  linarith

private lemma sqrt_edge_ratio_le_two {n : ℕ} (hn : 5 ≤ n) :
    Real.sqrt ((n : ℝ) - 1 + 2 / ((n : ℝ) - 3)) ≤
      Real.sqrt ((n : ℝ) - 1 + 4 / ((n : ℝ) - 1)) :=
  Real.sqrt_le_sqrt (edge_ratio_le_two_ratio hn)

private lemma sqrt_edge_ratio_lt_two {n : ℕ} (hn : 6 ≤ n) :
    Real.sqrt ((n : ℝ) - 1 + 2 / ((n : ℝ) - 3)) <
      Real.sqrt ((n : ℝ) - 1 + 4 / ((n : ℝ) - 1)) := by
  have hnR : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlt : augmentedSomborRatio ((n : ℝ) - 2) 1 <
      augmentedSomborRatio ((n : ℝ) - 1) 2 :=
    augmentedSomborRatio_sub_two_one_lt_sub_one_two (by linarith)
  rw [augmentedSomborRatio_sub_two_one (by linarith),
    augmentedSomborRatio_sub_one_two (by linarith)] at hlt
  have hnonneg : 0 ≤ (n : ℝ) - 1 + 2 / ((n : ℝ) - 3) := by
    have : 0 ≤ 2 / ((n : ℝ) - 3) := div_nonneg zero_le_two (by linarith)
    linarith
  exact (Real.sqrt_lt_sqrt_iff hnonneg).mpr hlt

private lemma three_lt_sqrt_edge_ratio {n : ℕ} (hn : 10 ≤ n) :
    3 < Real.sqrt ((n : ℝ) - 1 + 2 / ((n : ℝ) - 3)) := by
  have hnR : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : 0 < 2 / ((n : ℝ) - 3) := div_pos zero_lt_two (by linarith)
  rw [Real.lt_sqrt (by norm_num)]
  linarith

private lemma sqrt_lt_of_lt_sq {a b : ℝ} (hb : 0 < b) (h : a < b ^ 2) : Real.sqrt a < b := by
  rw [Real.sqrt_lt' hb]
  exact h

/-- Analytic inequality for `10 ≤ n` and `3 ≤ d₂ ≤ 5`:
`√(13/2) * (d₂ - 1) + (n - d₂) * √(n - 1 + 2 / (n - 3))` is strictly less than
`(n - 3) * √(n + 2 / (n - 2)) + √(n - 1 + 2 / (n - 3)) + 2`. -/
theorem unicyclic_claim_one {n d₂ : ℕ} (hn : 10 ≤ n) (hd3 : 3 ≤ d₂) (hd5 : d₂ ≤ 5) :
    Real.sqrt (13 / 2) * ((d₂ : ℝ) - 1) +
        ((n : ℝ) - (d₂ : ℝ)) * Real.sqrt ((n : ℝ) - 1 + 2 / ((n : ℝ) - 3)) <
      ((n : ℝ) - 3) * Real.sqrt ((n : ℝ) + 2 / ((n : ℝ) - 2)) +
        Real.sqrt ((n : ℝ) - 1 + 2 / ((n : ℝ) - 3)) + 2 := by
  let A := Real.sqrt ((n : ℝ) - 1 + 2 / ((n : ℝ) - 3))
  let B := Real.sqrt ((n : ℝ) + 2 / ((n : ℝ) - 2))
  have hnR : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hA3 : 3 < A := three_lt_sqrt_edge_ratio hn
  have hAB : A < B := sqrt_edge_ratio_lt_pendant (by omega)
  interval_cases d₂
  · have hsqrt26 : 2 * Real.sqrt (13 / 2) < 51 / 10 := by
      have hsq : (2 * Real.sqrt (13 / 2)) ^ 2 < (51 / 10 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith [Real.sqrt_nonneg (13 / 2)]
    have hA_lt : A < (n : ℝ) := by
      have h23 : 2 / ((n : ℝ) - 3) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hnonnegA : 0 ≤ (n : ℝ) - 1 + 2 / ((n : ℝ) - 3) := by
        linarith [div_nonneg zero_le_two (by linarith : (0 : ℝ) ≤ (n : ℝ) - 3)]
      have hsq : A ^ 2 < (n : ℝ) ^ 2 := by
        rw [Real.sq_sqrt hnonnegA]
        nlinarith
      nlinarith [Real.sqrt_nonneg ((n : ℝ) - 1 + 2 / ((n : ℝ) - 3))]
    have hB_lt : B < (n : ℝ) := by
      have h22 : 2 / ((n : ℝ) - 2) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hnonnegB : 0 ≤ (n : ℝ) + 2 / ((n : ℝ) - 2) := by
        linarith [div_nonneg zero_le_two (by linarith : (0 : ℝ) ≤ (n : ℝ) - 2)]
      have hsq : B ^ 2 < (n : ℝ) ^ 2 := by
        rw [Real.sq_sqrt hnonnegB]
        nlinarith
      nlinarith [Real.sqrt_nonneg ((n : ℝ) + 2 / ((n : ℝ) - 2))]
    have hdiff_sq : 5 / 7 < B ^ 2 - A ^ 2 := by
      have hA_sq : A ^ 2 = (n : ℝ) - 1 + 2 / ((n : ℝ) - 3) :=
        Real.sq_sqrt (by linarith [div_nonneg zero_le_two (by linarith : (0 : ℝ) ≤ (n : ℝ) - 3)])
      have hB_sq : B ^ 2 = (n : ℝ) + 2 / ((n : ℝ) - 2) :=
        Real.sq_sqrt (by linarith [div_nonneg zero_le_two (by linarith : (0 : ℝ) ≤ (n : ℝ) - 2)])
      have h23 : 2 / ((n : ℝ) - 3) ≤ 2 / 7 :=
        div_le_div_of_nonneg_left zero_le_two (by linarith) (by linarith)
      have h22 : 0 < 2 / ((n : ℝ) - 2) := div_pos zero_lt_two (by linarith)
      rw [hB_sq, hA_sq]
      linarith
    have hBA_pos : 0 < B + A := by linarith
    have hBA_lt : B + A < 2 * (n : ℝ) := by linarith
    have hdiff_BA : 5 / (14 * (n : ℝ)) < B - A := by
      have h1 : (5 / 7 : ℝ) / (2 * (n : ℝ)) < (B ^ 2 - A ^ 2) / (B + A) := by
        calc (5 / 7 : ℝ) / (2 * (n : ℝ))
            < (5 / 7 : ℝ) / (B + A) :=
              div_lt_div_of_pos_left (by norm_num) hBA_pos hBA_lt
          _ < (B ^ 2 - A ^ 2) / (B + A) :=
              div_lt_div_of_pos_right hdiff_sq hBA_pos
      have hid : (B ^ 2 - A ^ 2) / (B + A) = B - A := by
        field_simp [hBA_pos.ne']
        ring
      rw [hid] at h1
      linarith [show (5 / 7 : ℝ) / (2 * (n : ℝ)) = 5 / (14 * (n : ℝ)) by ring]
    have hmul_gap : 1 / 4 < ((n : ℝ) - 3) * (B - A) := by
      have h310 : 1 / 4 ≤ ((n : ℝ) - 3) * (5 / (14 * (n : ℝ))) := by
        have hposn : 0 < 14 * (n : ℝ) := by linarith
        rw [mul_div_assoc', le_div_iff₀ hposn]
        linarith
      exact h310.trans_lt (mul_lt_mul_of_pos_left hdiff_BA (by linarith))
    simp only [Nat.cast_ofNat]
    linarith
  · have h3sqrt : 3 * Real.sqrt (13 / 2) < 8 := by
      have hsq : (3 * Real.sqrt (13 / 2)) ^ 2 < (8 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith [Real.sqrt_nonneg (13 / 2)]
    have hmul : ((n : ℝ) - 3) * A < ((n : ℝ) - 3) * B :=
      mul_lt_mul_of_pos_left hAB (by linarith)
    simp only [Nat.cast_ofNat]
    linarith
  · have hsqrt_lt : Real.sqrt (13 / 2) < 3 := sqrt_lt_of_lt_sq (by norm_num) (by norm_num)
    have h3sqrt : 3 * Real.sqrt (13 / 2) < 8 := by
      have hsq : (3 * Real.sqrt (13 / 2)) ^ 2 < (8 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith [Real.sqrt_nonneg (13 / 2)]
    have hmul : ((n : ℝ) - 3) * A < ((n : ℝ) - 3) * B :=
      mul_lt_mul_of_pos_left hAB (by linarith)
    simp only [Nat.cast_ofNat]
    linarith

end ClaimOne

/-! ### 2. Structural Degree Bounds and Theorem 1 -/

section TheoremOne

private lemma degree_add_degree_le_of_isTree {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {u v : V} (huv : u ≠ v) :
    T.degree u + T.degree v ≤ Fintype.card V := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    ← Finset.card_union_add_card_inter]
  have hinter_le_one : (T.neighborFinset u ∩ T.neighborFinset v).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ ↦ ?_
    simp only [Finset.mem_inter, mem_neighborFinset] at hw₁ hw₂
    let p₁ : T.Walk u v := Walk.cons hw₁.1 (Walk.cons hw₁.2.symm Walk.nil)
    let p₂ : T.Walk u v := Walk.cons hw₂.1 (Walk.cons hw₂.2.symm Walk.nil)
    have hp₁ : p₁.IsPath := by
      rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
      simp [huv, hw₁.1.ne, hw₁.2.ne']
    have hp₂ : p₂.IsPath := by
      rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
      simp [huv, hw₂.1.ne, hw₂.2.ne']
    have heq := Subtype.mk.inj
      (hT.isAcyclic.subsingleton_path u v |>.elim ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩)
    exact congrArg (fun p ↦ p.getVert 1) heq
  by_cases hadj : T.Adj u v
  · have hinter_empty : T.neighborFinset u ∩ T.neighborFinset v = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      simp only [Finset.mem_inter, mem_neighborFinset] at hw
      let p₁ : T.Walk u v := Walk.cons hw.1 (Walk.cons hw.2.symm Walk.nil)
      let p₂ : T.Walk u v := Walk.cons hadj Walk.nil
      have hp₁ : p₁.IsPath := by
        rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
        simp [huv, hw.1.ne, hw.2.ne']
      have hp₂ : p₂.IsPath := by
        rw [Walk.cons_isPath_iff]
        simp [huv]
      have heq := congrArg Walk.length
        (Subtype.mk.inj (hT.isAcyclic.subsingleton_path u v |>.elim ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩))
      simp [p₁, p₂] at heq
    rw [hinter_empty, Finset.card_empty, add_zero]
    exact Finset.card_le_univ _
  · have hunion_sub : T.neighborFinset u ∪ T.neighborFinset v ⊆ ({u, v} : Finset V)ᶜ := by
      intro w hw
      simp only [Finset.mem_union, mem_neighborFinset, Finset.mem_compl, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hw ⊢
      rcases hw with huw | hvw
      · exact ⟨huw.ne', fun h ↦ hadj (h ▸ huw)⟩
      · exact ⟨fun h ↦ hadj (h ▸ hvw.symm), hvw.ne'⟩
    have hunion_le : (T.neighborFinset u ∪ T.neighborFinset v).card ≤ Fintype.card V - 2 := by
      have hle := Finset.card_le_card hunion_sub
      rw [Finset.card_compl, Finset.card_pair huv] at hle
      exact hle
    have h2 : 2 ≤ Fintype.card V := by
      have hsub : ({u, v} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
      rwa [Finset.card_pair huv] at hsub
    omega

private lemma isTree_deleteEdges_of_mem_isCycle {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) {w₀ : V} {c : G.Walk w₀ w₀}
    (hc : c.IsCycle) {e : Sym2 V} (he : e ∈ c.edges) :
    (G.deleteEdges {e}).IsTree := by
  classical
  have hnb : ¬ G.IsBridge e := fun hbr ↦ hbr.notMem_edges_of_isCycle hc he
  have hConn : (G.deleteEdges {e}).Connected :=
    hG.1.preconnected.connected_deleteEdges_of_not_isBridge hnb
  have hedge : (G.deleteEdges {e}).edgeFinset.card + 1 = G.edgeFinset.card := by
    have hsub : ({e} : Finset (Sym2 V)) ⊆ G.edgeFinset :=
      Finset.singleton_subset_iff.mpr (G.mem_edgeFinset.mpr (c.edges_subset_edgeSet he))
    have hcard := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_singleton] at hcard
    have hset : (G.deleteEdges {e}).edgeFinset = G.edgeFinset \ {e} := by
      ext x; simp [edgeSet_deleteEdges]
    rw [hset]
    exact hcard
  rw [isTree_iff_connected_and_card]
  refine ⟨hConn, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card, hedge, hG.2]

private lemma degree_le_deleteEdges_mk_add_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a b x : V)
    [DecidableRel (G.deleteEdges {s(a, b)}).Adj] :
    G.degree x ≤ (G.deleteEdges {s(a, b)}).degree x + if x = a ∨ x = b then 1 else 0 := by
  by_cases hxa : x = a
  · have hsub : G.neighborFinset x ⊆ insert b ((G.deleteEdges {s(a, b)}).neighborFinset x) := by
      intro w hw
      rw [mem_neighborFinset] at hw
      by_cases hwb : w = b
      · simp [hwb]
      · refine Finset.mem_insert_of_mem ((mem_neighborFinset _ _ _).mpr ?_)
        rw [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
        exact ⟨hw, fun h ↦ h.elim (fun h1 ↦ hwb h1.2) (fun h1 ↦ hw.ne (hxa.trans h1.2.symm))⟩
    have hcard := Finset.card_le_card hsub
    rw [card_neighborFinset_eq_degree] at hcard
    have hle := hcard.trans (Finset.card_insert_le _ _)
    rw [card_neighborFinset_eq_degree] at hle
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inl hxa) h)]
    exact hle
  · by_cases hxb : x = b
    · have hsub : G.neighborFinset x ⊆
          insert a ((G.deleteEdges {s(a, b)}).neighborFinset x) := by
        intro w hw
        rw [mem_neighborFinset] at hw
        by_cases hwa : w = a
        · simp [hwa]
        · refine Finset.mem_insert_of_mem ((mem_neighborFinset _ _ _).mpr ?_)
          rw [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
          exact ⟨hw, fun h ↦ h.elim (fun h1 ↦ hxa h1.1) (fun h1 ↦ hwa h1.2)⟩
      have hcard := Finset.card_le_card hsub
      rw [card_neighborFinset_eq_degree] at hcard
      have hle := hcard.trans (Finset.card_insert_le _ _)
      rw [card_neighborFinset_eq_degree] at hle
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr hxb) h)]
      exact hle
    · have hsub : G.neighborFinset x ⊆ (G.deleteEdges {s(a, b)}).neighborFinset x := by
        intro w hw
        rw [mem_neighborFinset] at hw
        rw [mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
        exact ⟨hw, fun h ↦ h.elim (fun h1 ↦ hxa h1.1) (fun h1 ↦ hxb h1.1)⟩
      have hcard := Finset.card_le_card hsub
      rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hcard
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_or.mpr ⟨hxa, hxb⟩)), add_zero]
      exact hcard

private lemma unicyclic_degree_add_degree_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) {u v : V} (huv : u ≠ v) :
    G.degree u + G.degree v ≤ Fintype.card V + 1 := by
  classical
  obtain ⟨w₀, c, hc⟩ := not_isAcyclic_iff_exists_isCycle.mp hG.not_isAcyclic
  have hcard_edges : 3 ≤ c.edges.toFinset.card := by
    rw [List.toFinset_card_of_nodup hc.edges_nodup, Walk.length_edges]
    exact hc.three_le_length
  have hne_s : (c.edges.toFinset.erase s(u, v)).Nonempty := by
    rw [← Finset.card_pos]
    have := Finset.pred_card_le_card_erase (s := c.edges.toFinset) (a := s(u, v))
    omega
  obtain ⟨e0, he0⟩ := hne_s
  rw [Finset.mem_erase, List.mem_toFinset] at he0
  have hT : (G.deleteEdges {e0}).IsTree := isTree_deleteEdges_of_mem_isCycle hG hc he0.2
  have hT_sum := degree_add_degree_le_of_isTree hT huv
  induction e0 using Sym2.ind with
  | _ a b =>
    have hu_le := degree_le_deleteEdges_mk_add_one G a b u
    have hv_le := degree_le_deleteEdges_mk_add_one G a b v
    have hnot_both : ¬ ((u = a ∨ u = b) ∧ (v = a ∨ v = b)) := by
      rintro ⟨hu0, hv0⟩
      apply he0.1
      rcases hu0 with rfl | rfl <;> rcases hv0 with rfl | rfl
      · exact absurd rfl huv
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl huv
    by_cases hu0 : u = a ∨ u = b <;> by_cases hv0 : v = a ∨ v = b
    · exact absurd ⟨hu0, hv0⟩ hnot_both
    · simp only [hu0, hv0, ↓reduceIte, add_zero] at hu_le hv_le; omega
    · simp only [hu0, hv0, ↓reduceIte, add_zero] at hu_le hv_le; omega
    · simp only [hu0, hv0, ↓reduceIte, add_zero] at hu_le hv_le; omega

private lemma exists_edge_of_isCycle_avoiding {V : Type*} {G : SimpleGraph V}
    {w₀ : V} {c : G.Walk w₀ w₀} (hc : c.IsCycle) (vs : V) :
    ∃ p q : V, G.Adj p q ∧ p ≠ vs ∧ q ≠ vs ∧ p ∈ c.support ∧ q ∈ c.support := by
  classical
  by_cases hvs : vs ∈ c.support
  · generalize hc_rot_eq : c.rotate vs hvs = c'
    have hc' : c'.IsCycle := hc_rot_eq ▸ hc.rotate hvs
    cases c' with
    | nil => exact absurd hc'.three_le_length (by simp)
    | @cons _ w₁ _ h₁ q =>
      cases q with
      | nil => exact absurd hc'.three_le_length (by simp)
      | @cons _ w₂ _ h₂ r =>
        have hlen3 := hc'.three_le_length
        have hq_path : (Walk.cons h₂ r).IsPath :=
          ((Walk.cons_isCycle_iff (Walk.cons h₂ r) h₁).mp hc').1
        have hnodup := hq_path.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnodup
        have hw1_ne : w₁ ≠ vs := fun heq ↦ hnodup.1 (heq ▸ r.end_mem_support)
        have hw2_ne : w₂ ≠ vs := by
          intro heq
          cases r with
          | nil => simp [Walk.length_cons] at hlen3
          | @cons _ _ _ h₃ r' =>
            have hnodup2 := hnodup.2
            rw [Walk.support_cons, List.nodup_cons] at hnodup2
            exact hnodup2.1 (heq ▸ r'.end_mem_support)
        have hw1_supp : w₁ ∈ c.support := by
          rw [← c.mem_support_rotate_iff vs hvs, hc_rot_eq, Walk.support_cons]
          exact List.mem_cons_of_mem _ (Walk.start_mem_support _)
        have hw2_supp : w₂ ∈ c.support := by
          rw [← c.mem_support_rotate_iff vs hvs, hc_rot_eq, Walk.support_cons, Walk.support_cons]
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ r.start_mem_support)
        exact ⟨w₁, w₂, h₂, hw1_ne, hw2_ne, hw1_supp, hw2_supp⟩
  · cases c with
    | nil => exact absurd hc.three_le_length (by simp)
    | @cons _ w₁ _ h₁ q =>
      have hw0_ne : w₀ ≠ vs := fun h ↦ hvs (h ▸ Walk.start_mem_support _)
      have hw1_ne : w₁ ≠ vs := fun h ↦
        hvs (h ▸ (Walk.support_cons h₁ q ▸ List.mem_cons_of_mem _ q.start_mem_support))
      exact ⟨w₀, w₁, h₁, hw0_ne, hw1_ne, Walk.start_mem_support _,
        Walk.support_cons h₁ q ▸ List.mem_cons_of_mem _ q.start_mem_support⟩

private lemma edge_weight_le_of_maxDegree_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hn : 5 ≤ Fintype.card V) (hNoIso : HasNoIsolatedEdge G)
    (hmax : G.maxDegree ≤ Fintype.card V - 2) {u v : V} (huv : G.Adj u v) :
    augmentedSomborWeight (G.degree u) (G.degree v) ≤
      Real.sqrt ((Fintype.card V : ℝ) - 1 + 2 / ((Fintype.card V : ℝ) - 3)) := by
  have hdu_pos : 1 ≤ G.degree u := huv.degree_pos_left
  have hdv_pos : 1 ≤ G.degree v := huv.degree_pos_right
  have hdu_le : G.degree u ≤ Fintype.card V - 2 := (G.degree_le_maxDegree u).trans hmax
  have hdv_le : G.degree v ≤ Fintype.card V - 2 := (G.degree_le_maxDegree v).trans hmax
  have hsum : 2 < G.degree u + G.degree v :=
    hasNoIsolatedEdge_iff_two_lt_degree_add.mp hNoIso huv
  have hx : 2 ≤ max (G.degree u) (G.degree v) := by omega
  have hrat := augmentedSomborRatio_le_of_le_sub_two hn (le_min hdu_pos hdv_pos) min_le_max
    (max_le hdu_le hdv_le) hx
  rw [augmentedSomborWeight_def]
  rcases le_total (G.degree u) (G.degree v) with hle | hle
  · rw [max_eq_right hle, min_eq_left hle] at hrat
    rw [augmentedSomborRatio_comm]
    exact Real.sqrt_le_sqrt hrat
  · rw [max_eq_left hle, min_eq_right hle] at hrat
    exact Real.sqrt_le_sqrt hrat

private lemma case2_small_n_bound {n d₂ : ℕ} (hn5 : 5 ≤ n) (hn9 : n ≤ 9)
    (hd3 : 3 ≤ d₂) (hd5 : d₂ ≤ 5) (h2d : 2 * d₂ ≤ n + 1) :
    ((d₂ : ℝ) - 1) * Real.sqrt ((d₂ : ℝ) + 1 + 2 / ((d₂ : ℝ) - 1)) +
        ((n : ℝ) - (d₂ : ℝ) + 1) * Real.sqrt ((n : ℝ) - 1 + 2 / ((n : ℝ) - 3)) <
      unicyclicMaxAsoBound n := by
  rw [unicyclicMaxAsoBound_def]
  interval_cases n <;> interval_cases d₂ <;> try omega
  · have h1 : Real.sqrt (5 : ℝ) < 224 / 100 := sqrt_lt_of_lt_sq (by norm_num) (by norm_num)
    have h2 : 238 / 100 < Real.sqrt (17 / 3 : ℝ) := Real.lt_sqrt_of_sq_lt (by norm_num)
    simp only [Nat.cast_ofNat]
    rw [show (3 : ℝ) + 1 + 2 / (3 - 1) = 5 by norm_num,
      show (5 : ℝ) - 1 + 2 / (5 - 3) = 5 by norm_num,
      show (5 : ℝ) + 2 / (5 - 2) = 17 / 3 by norm_num,
      show (5 : ℝ) - 1 + 4 / (5 - 1) = 5 by norm_num]
    linarith
  · have h1 : Real.sqrt (5 : ℝ) < Real.sqrt (29 / 5 : ℝ) :=
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h2 : Real.sqrt (17 / 3 : ℝ) < 239 / 100 := sqrt_lt_of_lt_sq (by norm_num) (by norm_num)
    have h3 : 254 / 100 < Real.sqrt (13 / 2 : ℝ) := Real.lt_sqrt_of_sq_lt (by norm_num)
    simp only [Nat.cast_ofNat]
    rw [show (3 : ℝ) + 1 + 2 / (3 - 1) = 5 by norm_num,
      show (6 : ℝ) - 1 + 2 / (6 - 3) = 17 / 3 by norm_num,
      show (6 : ℝ) + 2 / (6 - 2) = 13 / 2 by norm_num,
      show (6 : ℝ) - 1 + 4 / (6 - 1) = 29 / 5 by norm_num]
    linarith
  · have h1 : Real.sqrt (5 : ℝ) < 224 / 100 := sqrt_lt_of_lt_sq (by norm_num) (by norm_num)
    have h2 : Real.sqrt (13 / 2 : ℝ) < 255 / 100 := sqrt_lt_of_lt_sq (by norm_num) (by norm_num)
    have h3 : 272 / 100 < Real.sqrt (37 / 5 : ℝ) := Real.lt_sqrt_of_sq_lt (by norm_num)
    have h4 : 258 / 100 < Real.sqrt (20 / 3 : ℝ) := Real.lt_sqrt_of_sq_lt (by norm_num)
    simp only [Nat.cast_ofNat]
    rw [show (3 : ℝ) + 1 + 2 / (3 - 1) = 5 by norm_num,
      show (7 : ℝ) - 1 + 2 / (7 - 3) = 13 / 2 by norm_num,
      show (7 : ℝ) + 2 / (7 - 2) = 37 / 5 by norm_num,
      show (7 : ℝ) - 1 + 4 / (7 - 1) = 20 / 3 by norm_num]
    linarith
  · have h1 : Real.sqrt (17 / 3 : ℝ) < 239 / 100 := sqrt_lt_of_lt_sq (by norm_num) (by norm_num)
    have h2 : Real.sqrt (13 / 2 : ℝ) < 255 / 100 := sqrt_lt_of_lt_sq (by norm_num) (by norm_num)
    have h3 : 272 / 100 < Real.sqrt (37 / 5 : ℝ) := Real.lt_sqrt_of_sq_lt (by norm_num)
    have h4 : 258 / 100 < Real.sqrt (20 / 3 : ℝ) := Real.lt_sqrt_of_sq_lt (by norm_num)
    simp only [Nat.cast_ofNat]
    rw [show (4 : ℝ) + 1 + 2 / (4 - 1) = 17 / 3 by norm_num,
      show (7 : ℝ) - 1 + 2 / (7 - 3) = 13 / 2 by norm_num,
      show (7 : ℝ) + 2 / (7 - 2) = 37 / 5 by norm_num,
      show (7 : ℝ) - 1 + 4 / (7 - 1) = 20 / 3 by norm_num]
    linarith
  · have h1 : Real.sqrt (5 : ℝ) < 224 / 100 := sqrt_lt_of_lt_sq (by norm_num) (by norm_num)
    have h2 : Real.sqrt (37 / 5 : ℝ) < 273 / 100 := sqrt_lt_of_lt_sq (by norm_num) (by norm_num)
    have h3 : 288 / 100 < Real.sqrt (25 / 3 : ℝ) := Real.lt_sqrt_of_sq_lt (by norm_num)
    have h4 : 275 / 100 < Real.sqrt (53 / 7 : ℝ) := Real.lt_sqrt_of_sq_lt (by norm_num)
    simp only [Nat.cast_ofNat]
    rw [show (3 : ℝ) + 1 + 2 / (3 - 1) = 5 by norm_num,
      show (8 : ℝ) - 1 + 2 / (8 - 3) = 37 / 5 by norm_num,
      show (8 : ℝ) + 2 / (8 - 2) = 25 / 3 by norm_num,
      show (8 : ℝ) - 1 + 4 / (8 - 1) = 53 / 7 by norm_num]
    linarith
  · have h1 : Real.sqrt (17 / 3 : ℝ) < 239 / 100 := sqrt_lt_of_lt_sq (by norm_num) (by norm_num)
    have h2 : Real.sqrt (37 / 5 : ℝ) < 273 / 100 := sqrt_lt_of_lt_sq (by norm_num) (by norm_num)
    have h3 : 288 / 100 < Real.sqrt (25 / 3 : ℝ) := Real.lt_sqrt_of_sq_lt (by norm_num)
    have h4 : 275 / 100 < Real.sqrt (53 / 7 : ℝ) := Real.lt_sqrt_of_sq_lt (by norm_num)
    simp only [Nat.cast_ofNat]
    rw [show (4 : ℝ) + 1 + 2 / (4 - 1) = 17 / 3 by norm_num,
      show (8 : ℝ) - 1 + 2 / (8 - 3) = 37 / 5 by norm_num,
      show (8 : ℝ) + 2 / (8 - 2) = 25 / 3 by norm_num,
      show (8 : ℝ) - 1 + 4 / (8 - 1) = 53 / 7 by norm_num]
    linarith
  · have h1 : Real.sqrt (5 : ℝ) < 224 / 100 := sqrt_lt_of_lt_sq (by norm_num) (by norm_num)
    have h2 : Real.sqrt (25 / 3 : ℝ) < 289 / 100 := sqrt_lt_of_lt_sq (by norm_num) (by norm_num)
    have h3 : 304 / 100 < Real.sqrt (65 / 7 : ℝ) := Real.lt_sqrt_of_sq_lt (by norm_num)
    have h4 : 291 / 100 < Real.sqrt (17 / 2 : ℝ) := Real.lt_sqrt_of_sq_lt (by norm_num)
    simp only [Nat.cast_ofNat]
    rw [show (3 : ℝ) + 1 + 2 / (3 - 1) = 5 by norm_num,
      show (9 : ℝ) - 1 + 2 / (9 - 3) = 25 / 3 by norm_num,
      show (9 : ℝ) + 2 / (9 - 2) = 65 / 7 by norm_num,
      show (9 : ℝ) - 1 + 4 / (9 - 1) = 17 / 2 by norm_num]
    linarith
  · have h1 : Real.sqrt (17 / 3 : ℝ) < 239 / 100 := sqrt_lt_of_lt_sq (by norm_num) (by norm_num)
    have h2 : Real.sqrt (25 / 3 : ℝ) < 289 / 100 := sqrt_lt_of_lt_sq (by norm_num) (by norm_num)
    have h3 : 304 / 100 < Real.sqrt (65 / 7 : ℝ) := Real.lt_sqrt_of_sq_lt (by norm_num)
    have h4 : 291 / 100 < Real.sqrt (17 / 2 : ℝ) := Real.lt_sqrt_of_sq_lt (by norm_num)
    simp only [Nat.cast_ofNat]
    rw [show (4 : ℝ) + 1 + 2 / (4 - 1) = 17 / 3 by norm_num,
      show (9 : ℝ) - 1 + 2 / (9 - 3) = 25 / 3 by norm_num,
      show (9 : ℝ) + 2 / (9 - 2) = 65 / 7 by norm_num,
      show (9 : ℝ) - 1 + 4 / (9 - 1) = 17 / 2 by norm_num]
    linarith
  · have h1 : Real.sqrt (13 / 2 : ℝ) < 255 / 100 := sqrt_lt_of_lt_sq (by norm_num) (by norm_num)
    have h2 : Real.sqrt (25 / 3 : ℝ) < 289 / 100 := sqrt_lt_of_lt_sq (by norm_num) (by norm_num)
    have h3 : 304 / 100 < Real.sqrt (65 / 7 : ℝ) := Real.lt_sqrt_of_sq_lt (by norm_num)
    have h4 : 291 / 100 < Real.sqrt (17 / 2 : ℝ) := Real.lt_sqrt_of_sq_lt (by norm_num)
    simp only [Nat.cast_ofNat]
    rw [show (5 : ℝ) + 1 + 2 / (5 - 1) = 13 / 2 by norm_num,
      show (9 : ℝ) - 1 + 2 / (9 - 3) = 25 / 3 by norm_num,
      show (9 : ℝ) + 2 / (9 - 2) = 65 / 7 by norm_num,
      show (9 : ℝ) - 1 + 4 / (9 - 1) = 17 / 2 by norm_num]
    linarith

private lemma five_pendant_add_sub_six_edge_lt {n : ℕ} (hn : 9 ≤ n) :
    5 * Real.sqrt ((n : ℝ) + 2 / ((n : ℝ) - 2)) +
        ((n : ℝ) - 6) * Real.sqrt ((n : ℝ) - 1 + 2 / ((n : ℝ) - 3)) <
      unicyclicMaxAsoBound n := by
  have hnR : (9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hAB := sqrt_edge_ratio_lt_pendant (n := n) (by omega)
  have hAC := sqrt_edge_ratio_lt_two (n := n) (by omega)
  have hmul : ((n : ℝ) - 8) * Real.sqrt ((n : ℝ) - 1 + 2 / ((n : ℝ) - 3)) <
      ((n : ℝ) - 8) * Real.sqrt ((n : ℝ) + 2 / ((n : ℝ) - 2)) :=
    mul_lt_mul_of_pos_left hAB (by linarith)
  rw [unicyclicMaxAsoBound_def]
  linarith

private lemma endpoint_ratio_mono_real {x a : ℝ} (hx : 2 ≤ x) (hxa : x ≤ a) (ha : 3 ≤ a) :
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

private lemma secondMax_incidence_bound {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) (hn : 5 ≤ Fintype.card V)
    (hmax : G.maxDegree ≤ Fintype.card V - 2) {vs vt : V}
    (hvt_max : ∀ w : V, w ≠ vs → G.degree w ≤ G.degree vt) (hd3 : 3 ≤ G.degree vt) :
    augmentedSomborIndex G ≤
      ((G.degree vt : ℝ) - 1) *
          Real.sqrt ((G.degree vt : ℝ) + 1 + 2 / ((G.degree vt : ℝ) - 1)) +
        ((Fintype.card V : ℝ) - (G.degree vt : ℝ) + 1) *
          Real.sqrt ((Fintype.card V : ℝ) - 1 + 2 / ((Fintype.card V : ℝ) - 3)) := by
  classical
  let n := Fintype.card V
  let d₂ := G.degree vt
  let A := Real.sqrt ((n : ℝ) - 1 + 2 / ((n : ℝ) - 3))
  let D := Real.sqrt ((d₂ : ℝ) + 1 + 2 / ((d₂ : ℝ) - 1))
  let S : Finset (Sym2 V) := G.incidenceFinset vt
  let f : Sym2 V → ℝ :=
    Sym2.lift ⟨fun u v ↦ augmentedSomborWeight (G.degree u) (G.degree v),
      fun _ _ ↦ augmentedSomborWeight_comm _ _⟩
  have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hd3R : (3 : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast hd3
  have hd_le : d₂ ≤ n - 2 := (G.degree_le_maxDegree vt).trans hmax
  have hDA : D ≤ A := by
    have hd_leR : (d₂ : ℝ) ≤ (n : ℝ) - 2 := by
      have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
      rw [← hcast]
      exact_mod_cast hd_le
    have hmono := endpoint_ratio_mono_real (by linarith) hd_leR (by linarith)
    rw [show (n : ℝ) - 2 + 1 + 2 / ((n : ℝ) - 2 - 1) = (n : ℝ) - 1 + 2 / ((n : ℝ) - 3) by ring]
      at hmono
    exact Real.sqrt_le_sqrt hmono
  have hS_sub : S ⊆ G.edgeFinset := G.incidenceFinset_subset vt
  have hS_card : S.card = d₂ := G.card_incidenceFinset_eq_degree vt
  have hNoIso := IsUnicyclic.hasNoIsolatedEdge hG
  have hrest_bound : ∑ e ∈ G.edgeFinset \ S, f e ≤ ((n : ℝ) - (d₂ : ℝ)) * A := by
    have hterm : ∀ e ∈ G.edgeFinset \ S, f e ≤ A := fun e he ↦ by
      induction e using Sym2.ind with
      | _ u v =>
        exact edge_weight_le_of_maxDegree_le hn hNoIso hmax
          (G.mem_edgeFinset.mp (Finset.mem_sdiff.mp he).1)
    calc ∑ e ∈ G.edgeFinset \ S, f e
        ≤ ∑ _e ∈ G.edgeFinset \ S, A := Finset.sum_le_sum hterm
      _ = ((G.edgeFinset \ S).card : ℝ) * A := by simp [nsmul_eq_mul]
      _ = ((n : ℝ) - (d₂ : ℝ)) * A := by
          rw [Finset.card_sdiff_of_subset hS_sub, hS_card, hG.2, Nat.cast_sub (by omega)]
  have hS_other : ∀ e ∈ S, e ≠ s(vt, vs) → f e ≤ D := fun e he hne ↦ by
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := G.mem_edgeFinset.mp (hS_sub he)
      have hvt_in : vt ∈ s(u, v) := (G.mem_incidenceFinset.mp he).2
      have hdu_pos : 1 ≤ G.degree u := huv.degree_pos_left
      have hdv_pos : 1 ≤ G.degree v := huv.degree_pos_right
      simp only [Sym2.mem_iff] at hvt_in
      rcases hvt_in with rfl | rfl
      · have hv_ne : v ≠ vs := fun h ↦ hne (h ▸ rfl)
        have hrat := augmentedSomborRatio_le_of_one_le_le
          (by exact_mod_cast hdv_pos : (1 : ℝ) ≤ (G.degree v : ℝ))
          (by exact_mod_cast hvt_max v hv_ne : (G.degree v : ℝ) ≤ (d₂ : ℝ))
          (by linarith)
        change augmentedSomborWeight d₂ (G.degree v) ≤ D
        rw [augmentedSomborWeight_def, augmentedSomborRatio_comm]
        exact Real.sqrt_le_sqrt hrat
      · have hu_ne : u ≠ vs := fun h ↦ hne (h ▸ Sym2.eq_swap)
        have hrat := augmentedSomborRatio_le_of_one_le_le
          (by exact_mod_cast hdu_pos : (1 : ℝ) ≤ (G.degree u : ℝ))
          (by exact_mod_cast hvt_max u hu_ne : (G.degree u : ℝ) ≤ (d₂ : ℝ))
          (by linarith)
        change augmentedSomborWeight (G.degree u) d₂ ≤ D
        rw [augmentedSomborWeight_def]
        exact Real.sqrt_le_sqrt hrat
  have hS_bound : ∑ e ∈ S, f e ≤ ((d₂ : ℝ) - 1) * D + A := by
    by_cases hmem : s(vt, vs) ∈ S
    · rw [← Finset.add_sum_erase S f hmem]
      have hvs_bound : f s(vt, vs) ≤ A :=
        edge_weight_le_of_maxDegree_le hn hNoIso hmax (G.mem_edgeFinset.mp (hS_sub hmem))
      have herase : ∑ e ∈ S.erase s(vt, vs), f e ≤ ((d₂ : ℝ) - 1) * D := by
        calc ∑ e ∈ S.erase s(vt, vs), f e
            ≤ ∑ _e ∈ S.erase s(vt, vs), D :=
              Finset.sum_le_sum fun e he ↦
                hS_other e (Finset.mem_of_mem_erase he) (Finset.ne_of_mem_erase he)
          _ = (((S.erase s(vt, vs)).card : ℕ) : ℝ) * D := by simp [nsmul_eq_mul]
          _ = ((d₂ : ℝ) - 1) * D := by
              rw [Finset.card_erase_of_mem hmem, hS_card, Nat.cast_sub (by omega), Nat.cast_one]
      linarith
    · have hall : ∑ e ∈ S, f e ≤ (d₂ : ℝ) * D := by
        calc ∑ e ∈ S, f e
            ≤ ∑ _e ∈ S, D := Finset.sum_le_sum fun e he ↦ hS_other e he (fun h ↦ hmem (h ▸ he))
          _ = (S.card : ℝ) * D := by simp [nsmul_eq_mul]
          _ = (d₂ : ℝ) * D := by rw [hS_card]
      linarith
  rw [augmentedSomborIndex_eq_sum_edgeFinset]
  change ∑ e ∈ G.edgeFinset, f e ≤ _
  rw [← Finset.sum_sdiff hS_sub, add_comm]
  linarith

private lemma card_four_lt_bound {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) (hmax : G.maxDegree < 3)
    (hcard4 : 4 = Fintype.card V) :
    augmentedSomborIndex G < unicyclicMaxAsoBound (Fintype.card V) := by
  have hle2 : ∀ v : V, G.degree v ≤ 2 := fun v ↦ (G.degree_le_maxDegree v).trans (by omega)
  have hsum := G.sum_degrees_eq_twice_card_edges
  rw [hG.2, ← hcard4] at hsum
  have hdeg2 : ∀ v : V, G.degree v = 2 := by
    intro v
    by_contra hne
    have hlt : G.degree v < 2 := lt_of_le_of_ne (hle2 v) hne
    have hsum_lt : ∑ w : V, G.degree w < ∑ _w : V, 2 :=
      Finset.sum_lt_sum (fun w _ ↦ hle2 w) ⟨v, Finset.mem_univ v, hlt⟩
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← hcard4] at hsum_lt
    omega
  have haso : augmentedSomborIndex G = 8 := by
    rw [augmentedSomborIndex_eq_sum_edgeFinset]
    have hterm : ∀ e ∈ G.edgeFinset,
        Sym2.lift ⟨G.augmentedSomborEdgeWeight, G.augmentedSomborEdgeWeight_comm⟩ e =
          (2 : ℝ) := fun e _ ↦ by
      induction e using Sym2.ind with
      | _ u v =>
        change G.augmentedSomborEdgeWeight u v = 2
        rw [augmentedSomborEdgeWeight_def, hdeg2 u, hdeg2 v, Nat.cast_ofNat]
        exact augmentedSomborWeight_two_two
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hG.2, ← hcard4]
    norm_num
  rw [haso, ← hcard4, unicyclicMaxAsoBound_def]
  have hs5 : 2 < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs13 : 2 < Real.sqrt (13 / 3) := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h5 : (5 : ℝ) = 4 + 2 / (4 - 2) := by norm_num
  have h13 : (13 : ℝ) / 3 = 4 - 1 + 4 / (4 - 1) := by norm_num
  simp only [Nat.cast_ofNat]
  rw [← h5, ← h13]
  linarith

private lemma case1_bound {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) (hn : 5 ≤ Fintype.card V)
    (hmax : G.maxDegree ≤ Fintype.card V - 2) {vs vt : V}
    (hvt_max : ∀ w : V, w ≠ vs → G.degree w ≤ G.degree vt) (hd2 : G.degree vt = 2)
    {w₀ : V} {c : G.Walk w₀ w₀} (hc : c.IsCycle) :
    augmentedSomborIndex G < unicyclicMaxAsoBound (Fintype.card V) := by
  classical
  let n := Fintype.card V
  have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  obtain ⟨p, q, hpq, hp_ne, hq_ne, hp_supp, hq_supp⟩ := exists_edge_of_isCycle_avoiding hc vs
  have hdp : G.degree p = 2 :=
    le_antisymm ((hvt_max p hp_ne).trans hd2.le) (two_le_degree_of_mem_cycle_support hc hp_supp)
  have hdq : G.degree q = 2 :=
    le_antisymm ((hvt_max q hq_ne).trans hd2.le) (two_le_degree_of_mem_cycle_support hc hq_supp)
  let f : Sym2 V → ℝ :=
    Sym2.lift ⟨fun u v ↦ augmentedSomborWeight (G.degree u) (G.degree v),
      fun _ _ ↦ augmentedSomborWeight_comm _ _⟩
  have he_mem : s(p, q) ∈ G.edgeFinset := (G.mem_edgeFinset).mpr hpq
  have hfe : f s(p, q) = 2 := by
    change augmentedSomborWeight (G.degree p) (G.degree q) = 2
    rw [hdp, hdq, Nat.cast_ofNat]
    exact augmentedSomborWeight_two_two
  have hrest : ∑ e ∈ G.edgeFinset.erase s(p, q), f e ≤
      ((n : ℝ) - 1) * Real.sqrt ((n : ℝ) - 1 + 2 / ((n : ℝ) - 3)) := by
    calc ∑ e ∈ G.edgeFinset.erase s(p, q), f e
        ≤ ∑ _e ∈ G.edgeFinset.erase s(p, q),
            Real.sqrt ((n : ℝ) - 1 + 2 / ((n : ℝ) - 3)) := by
          refine Finset.sum_le_sum fun e he ↦ ?_
          induction e using Sym2.ind with
          | _ u v =>
            exact edge_weight_le_of_maxDegree_le hn (IsUnicyclic.hasNoIsolatedEdge hG) hmax
              (G.mem_edgeFinset.mp (Finset.mem_of_mem_erase he))
      _ = (((G.edgeFinset.erase s(p, q)).card : ℕ) : ℝ) *
            Real.sqrt ((n : ℝ) - 1 + 2 / ((n : ℝ) - 3)) := by simp [nsmul_eq_mul]
      _ = ((n : ℝ) - 1) * Real.sqrt ((n : ℝ) - 1 + 2 / ((n : ℝ) - 3)) := by
          rw [Finset.card_erase_of_mem he_mem, hG.2, Nat.cast_sub (by omega), Nat.cast_one]
  have haso_le : augmentedSomborIndex G ≤
      2 + ((n : ℝ) - 1) * Real.sqrt ((n : ℝ) - 1 + 2 / ((n : ℝ) - 3)) := by
    rw [augmentedSomborIndex_eq_sum_edgeFinset]
    change ∑ e ∈ G.edgeFinset, f e ≤ _
    rw [← Finset.add_sum_erase G.edgeFinset f he_mem, hfe]
    linarith
  have hA_lt_B := sqrt_edge_ratio_lt_pendant hn
  have hA_le_C := sqrt_edge_ratio_le_two hn
  have hmul : ((n : ℝ) - 3) * Real.sqrt ((n : ℝ) - 1 + 2 / ((n : ℝ) - 3)) <
      ((n : ℝ) - 3) * Real.sqrt ((n : ℝ) + 2 / ((n : ℝ) - 2)) :=
    mul_lt_mul_of_pos_left hA_lt_B (by linarith)
  rw [unicyclicMaxAsoBound_def]
  linarith

private lemma case4_1_bound {n d₂ : ℕ} (hn17 : 17 ≤ n) (hd7 : 7 ≤ d₂) (h41 : 2 * d₂ ≤ n - 3) :
    ((d₂ : ℝ) - 1) * Real.sqrt ((d₂ : ℝ) + 1 + 2 / ((d₂ : ℝ) - 1)) +
        ((n : ℝ) - (d₂ : ℝ) + 1) * Real.sqrt ((n : ℝ) - 1 + 2 / ((n : ℝ) - 3)) <
      unicyclicMaxAsoBound n := by
  have hnR17 : (17 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn17
  have hd7R : (7 : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast hd7
  have h5_lt := five_pendant_add_sub_six_edge_lt (by omega : 9 ≤ n)
  have hd_half : (d₂ : ℝ) ≤ ((n : ℝ) - 3) / 2 := by
    have hcast : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by
      rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
    have h2 : (2 : ℝ) * (d₂ : ℝ) ≤ (n : ℝ) - 3 := by
      rw [← hcast]
      exact_mod_cast h41
    linarith
  have hmono := endpoint_ratio_mono_real (by linarith) hd_half (by linarith)
  have hid_half : ((n : ℝ) - 3) / 2 + 1 + 2 / (((n : ℝ) - 3) / 2 - 1) =
      ((n : ℝ) - 1) / 2 + 4 / ((n : ℝ) - 5) := by
    have h5 : (n : ℝ) - 5 ≠ 0 := by linarith
    rw [show ((n : ℝ) - 3) / 2 - 1 = ((n : ℝ) - 5) / 2 by ring]
    field_simp [h5]
    ring
  have hhalf_lt : ((n : ℝ) - 1) / 2 + 4 / ((n : ℝ) - 5) <
      (1 / 2) * ((n : ℝ) + 2 / ((n : ℝ) - 2)) := by
    have h4 : 4 / ((n : ℝ) - 5) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have h2pos : 0 < (1 / 2 : ℝ) * (2 / ((n : ℝ) - 2)) :=
      mul_pos (by norm_num) (div_pos zero_lt_two (by linarith))
    linarith
  have hD_lt : Real.sqrt ((d₂ : ℝ) + 1 + 2 / ((d₂ : ℝ) - 1)) <
      Real.sqrt (1 / 2) * Real.sqrt ((n : ℝ) + 2 / ((n : ℝ) - 2)) := by
    have hnonneg : 0 ≤ (d₂ : ℝ) + 1 + 2 / ((d₂ : ℝ) - 1) := by
      have : 0 ≤ 2 / ((d₂ : ℝ) - 1) := div_nonneg zero_le_two (by linarith)
      linarith
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact (Real.sqrt_lt_sqrt_iff hnonneg).mpr (hmono.trans_lt (hid_half ▸ hhalf_lt))
  have hhalfB_le_A : Real.sqrt (1 / 2) * Real.sqrt ((n : ℝ) + 2 / ((n : ℝ) - 2)) ≤
      Real.sqrt ((n : ℝ) - 1 + 2 / ((n : ℝ) - 3)) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    refine Real.sqrt_le_sqrt ?_
    have h22 : 2 / ((n : ℝ) - 2) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have h23 : 0 ≤ 2 / ((n : ℝ) - 3) := div_nonneg zero_le_two (by linarith)
    linarith
  have h6_lt : 6 * (Real.sqrt (1 / 2) * Real.sqrt ((n : ℝ) + 2 / ((n : ℝ) - 2))) <
      5 * Real.sqrt ((n : ℝ) + 2 / ((n : ℝ) - 2)) := by
    have h6_coef : 6 * Real.sqrt (1 / 2) < 5 := by
      have hsq : (6 * Real.sqrt (1 / 2)) ^ 2 < (5 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith [Real.sqrt_nonneg (1 / 2)]
    have hB_pos : 0 < Real.sqrt ((n : ℝ) + 2 / ((n : ℝ) - 2)) :=
      Real.sqrt_pos.mpr (by linarith [div_pos zero_lt_two (by linarith : (0 : ℝ) < (n : ℝ) - 2)])
    nlinarith
  have h1 : ((d₂ : ℝ) - 1) * Real.sqrt ((d₂ : ℝ) + 1 + 2 / ((d₂ : ℝ) - 1)) ≤
      6 * (Real.sqrt (1 / 2) * Real.sqrt ((n : ℝ) + 2 / ((n : ℝ) - 2))) +
        ((d₂ : ℝ) - 7) * Real.sqrt ((n : ℝ) - 1 + 2 / ((n : ℝ) - 3)) := by
    have hd7_nonneg : 0 ≤ (d₂ : ℝ) - 7 := by linarith
    have hA_step : Real.sqrt ((d₂ : ℝ) + 1 + 2 / ((d₂ : ℝ) - 1)) ≤
        Real.sqrt ((n : ℝ) - 1 + 2 / ((n : ℝ) - 3)) :=
      hD_lt.le.trans hhalfB_le_A
    calc ((d₂ : ℝ) - 1) * Real.sqrt ((d₂ : ℝ) + 1 + 2 / ((d₂ : ℝ) - 1))
        = 6 * Real.sqrt ((d₂ : ℝ) + 1 + 2 / ((d₂ : ℝ) - 1)) +
            ((d₂ : ℝ) - 7) * Real.sqrt ((d₂ : ℝ) + 1 + 2 / ((d₂ : ℝ) - 1)) := by ring
      _ ≤ 6 * (Real.sqrt (1 / 2) * Real.sqrt ((n : ℝ) + 2 / ((n : ℝ) - 2))) +
            ((d₂ : ℝ) - 7) * Real.sqrt ((n : ℝ) - 1 + 2 / ((n : ℝ) - 3)) := by
          gcongr
  linarith

private lemma case4_2_bound {n d₂ : ℕ} (hn13 : 13 ≤ n) (hd7 : 7 ≤ d₂) (h2d : 2 * d₂ ≤ n + 1) :
    ((d₂ : ℝ) - 1) * Real.sqrt ((d₂ : ℝ) + 1 + 2 / ((d₂ : ℝ) - 1)) +
        ((n : ℝ) - (d₂ : ℝ) + 1) * Real.sqrt ((n : ℝ) - 1 + 2 / ((n : ℝ) - 3)) <
      unicyclicMaxAsoBound n := by
  have hnR13 : (13 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn13
  have hd7R : (7 : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast hd7
  have h5_lt := five_pendant_add_sub_six_edge_lt (by omega : 9 ≤ n)
  have hd_half : (d₂ : ℝ) ≤ ((n : ℝ) + 1) / 2 := by
    have : (2 : ℝ) * (d₂ : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast h2d
    linarith
  have hmono := endpoint_ratio_mono_real (by linarith) hd_half (by linarith)
  have hid_half : ((n : ℝ) + 1) / 2 + 1 + 2 / (((n : ℝ) + 1) / 2 - 1) =
      ((n : ℝ) + 3) / 2 + 4 / ((n : ℝ) - 1) := by
    have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
    rw [show ((n : ℝ) + 1) / 2 - 1 = ((n : ℝ) - 1) / 2 by ring]
    field_simp [h1]
    ring
  have hhalf_lt : ((n : ℝ) + 3) / 2 + 4 / ((n : ℝ) - 1) <
      (25 / 36) * ((n : ℝ) + 2 / ((n : ℝ) - 2)) := by
    have h4 : 4 / ((n : ℝ) - 1) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have h2pos : 0 < (25 / 36 : ℝ) * (2 / ((n : ℝ) - 2)) :=
      mul_pos (by norm_num) (div_pos zero_lt_two (by linarith))
    linarith
  have hD_lt : Real.sqrt ((d₂ : ℝ) + 1 + 2 / ((d₂ : ℝ) - 1)) <
      (5 / 6) * Real.sqrt ((n : ℝ) + 2 / ((n : ℝ) - 2)) := by
    have hnonneg : 0 ≤ (d₂ : ℝ) + 1 + 2 / ((d₂ : ℝ) - 1) := by
      have : 0 ≤ 2 / ((d₂ : ℝ) - 1) := div_nonneg zero_le_two (by linarith)
      linarith
    rw [show (5 / 6 : ℝ) = Real.sqrt (25 / 36) by
        rw [show (25 / 36 : ℝ) = (5 / 6) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 25 / 36)]
    exact (Real.sqrt_lt_sqrt_iff hnonneg).mpr (hmono.trans_lt (hid_half ▸ hhalf_lt))
  have h56B_le_A : (5 / 6) * Real.sqrt ((n : ℝ) + 2 / ((n : ℝ) - 2)) ≤
      Real.sqrt ((n : ℝ) - 1 + 2 / ((n : ℝ) - 3)) := by
    rw [show (5 / 6 : ℝ) = Real.sqrt (25 / 36) by
        rw [show (25 / 36 : ℝ) = (5 / 6) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 25 / 36)]
    refine Real.sqrt_le_sqrt ?_
    have h22 : 2 / ((n : ℝ) - 2) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have h23 : 0 ≤ 2 / ((n : ℝ) - 3) := div_nonneg zero_le_two (by linarith)
    linarith
  have h1 : ((d₂ : ℝ) - 1) * Real.sqrt ((d₂ : ℝ) + 1 + 2 / ((d₂ : ℝ) - 1)) <
      5 * Real.sqrt ((n : ℝ) + 2 / ((n : ℝ) - 2)) +
        ((d₂ : ℝ) - 7) * Real.sqrt ((n : ℝ) - 1 + 2 / ((n : ℝ) - 3)) := by
    have hd7_nonneg : 0 ≤ (d₂ : ℝ) - 7 := by linarith
    have hA_step : Real.sqrt ((d₂ : ℝ) + 1 + 2 / ((d₂ : ℝ) - 1)) ≤
        Real.sqrt ((n : ℝ) - 1 + 2 / ((n : ℝ) - 3)) :=
      hD_lt.le.trans h56B_le_A
    calc ((d₂ : ℝ) - 1) * Real.sqrt ((d₂ : ℝ) + 1 + 2 / ((d₂ : ℝ) - 1))
        = 6 * Real.sqrt ((d₂ : ℝ) + 1 + 2 / ((d₂ : ℝ) - 1)) +
            ((d₂ : ℝ) - 7) * Real.sqrt ((d₂ : ℝ) + 1 + 2 / ((d₂ : ℝ) - 1)) := by ring
      _ < 6 * ((5 / 6) * Real.sqrt ((n : ℝ) + 2 / ((n : ℝ) - 2))) +
            ((d₂ : ℝ) - 7) * Real.sqrt ((n : ℝ) - 1 + 2 / ((n : ℝ) - 3)) := by
          have hmul6 : 6 * Real.sqrt ((d₂ : ℝ) + 1 + 2 / ((d₂ : ℝ) - 1)) <
              6 * ((5 / 6) * Real.sqrt ((n : ℝ) + 2 / ((n : ℝ) - 2))) :=
            mul_lt_mul_of_pos_left hD_lt (by norm_num)
          have hmul7 : ((d₂ : ℝ) - 7) * Real.sqrt ((d₂ : ℝ) + 1 + 2 / ((d₂ : ℝ) - 1)) ≤
              ((d₂ : ℝ) - 7) * Real.sqrt ((n : ℝ) - 1 + 2 / ((n : ℝ) - 3)) :=
            mul_le_mul_of_nonneg_left hA_step hd7_nonneg
          linarith
      _ = 5 * Real.sqrt ((n : ℝ) + 2 / ((n : ℝ) - 2)) +
            ((d₂ : ℝ) - 7) * Real.sqrt ((n : ℝ) - 1 + 2 / ((n : ℝ) - 3)) := by ring
  linarith

/-- If a finite unicyclic graph (`SimpleGraph.IsUnicyclic`) has maximum degree strictly less than
`|V| - 1`, then its augmented Sombor index (`SimpleGraph.augmentedSomborIndex`) is strictly less
than `Papers.arxiv_2512_00618.unicyclicMaxAsoBound (Fintype.card V)`. -/
theorem IsUnicyclic.augmentedSomborIndex_lt_of_maxDegree_lt {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    (hmax : G.maxDegree < Fintype.card V - 1) :
    augmentedSomborIndex G < unicyclicMaxAsoBound (Fintype.card V) := by
  classical
  have h3 : 3 ≤ Fintype.card V := IsUnicyclic.three_le_card hG
  rcases eq_or_lt_of_le h3 with hcard3 | _
  · have hle1 : ∀ v : V, G.degree v ≤ 1 := fun v ↦ by
      have := G.degree_le_maxDegree v; omega
    have hsum := G.sum_degrees_eq_twice_card_edges
    have hsum_le : ∑ v : V, G.degree v ≤ ∑ _v : V, 1 := Finset.sum_le_sum fun v _ ↦ hle1 v
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hsum_le
    rw [hG.2] at hsum
    omega
  rcases eq_or_lt_of_le (by omega : 4 ≤ Fintype.card V) with hcard4eq | hcard5
  · exact card_four_lt_bound hG (by omega) hcard4eq
  have hn : 5 ≤ Fintype.card V := hcard5
  have hmax_le : G.maxDegree ≤ Fintype.card V - 2 := by omega
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨vs, hvs_deg⟩ := G.exists_maximal_degree_vertex
  have herase_ne : (Finset.univ.erase vs).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ vs), Finset.card_univ]
    omega
  obtain ⟨vt, hvt_mem, hvt_max_img⟩ :=
    (Finset.univ.erase vs).exists_max_image (fun v ↦ G.degree v) herase_ne
  have hvt_ne : vt ≠ vs := Finset.ne_of_mem_erase hvt_mem
  have hvt_max : ∀ w : V, w ≠ vs → G.degree w ≤ G.degree vt := fun w hw ↦
    hvt_max_img w (Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩)
  let n := Fintype.card V
  let d₂ := G.degree vt
  have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsum_deg := unicyclic_degree_add_degree_le hG hvt_ne
  have hd2_le_vs : d₂ ≤ G.degree vs := by
    rw [← hvs_deg]; exact G.degree_le_maxDegree vt
  have h2d_le : 2 * d₂ ≤ n + 1 := by omega
  obtain ⟨w₀, c, hc⟩ := not_isAcyclic_iff_exists_isCycle.mp hG.not_isAcyclic
  have hd2_ge2 : 2 ≤ d₂ := by
    have hsupp_card : 3 ≤ c.support.toFinset.card := by
      have htail_sub : c.support.tail.toFinset ⊆ c.support.toFinset := fun x hx ↦
        List.mem_toFinset.mpr (List.mem_of_mem_tail (List.mem_toFinset.mp hx))
      have hlen := hc.three_le_length
      have hcard_tail : c.support.tail.toFinset.card = c.length := by
        rw [List.toFinset_card_of_nodup hc.support_nodup, List.length_tail, Walk.length_support,
          Nat.add_sub_cancel]
      exact (by omega : 3 ≤ c.length).trans (hcard_tail ▸ Finset.card_le_card htail_sub)
    have hne_c : (c.support.toFinset.erase vs).Nonempty := by
      rw [← Finset.card_pos]
      have := Finset.pred_card_le_card_erase (s := c.support.toFinset) (a := vs)
      omega
    obtain ⟨z, hz⟩ := hne_c
    rw [Finset.mem_erase, List.mem_toFinset] at hz
    exact (two_le_degree_of_mem_cycle_support hc hz.2).trans (hvt_max z hz.1)
  rcases eq_or_lt_of_le hd2_ge2 with hd2_eq2 | hd3
  · exact case1_bound hG hn hmax_le hvt_max hd2_eq2.symm hc
  have hinc := secondMax_incidence_bound hG hn hmax_le hvt_max hd3
  by_cases hd5 : d₂ ≤ 5
  · by_cases hn10 : 10 ≤ n
    · have hA_lt_C := sqrt_edge_ratio_lt_two (by omega : 6 ≤ n)
      have h13 : Real.sqrt ((d₂ : ℝ) + 1 + 2 / ((d₂ : ℝ) - 1)) ≤ Real.sqrt (13 / 2) := by
        have hd3R : (3 : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast hd3
        have hd5R : (d₂ : ℝ) ≤ (5 : ℝ) := by exact_mod_cast hd5
        have hmono := endpoint_ratio_mono_real (by linarith) hd5R (by norm_num)
        rw [show (5 : ℝ) + 1 + 2 / (5 - 1) = 13 / 2 by norm_num] at hmono
        exact Real.sqrt_le_sqrt hmono
      have hd1_nonneg : 0 ≤ (d₂ : ℝ) - 1 := by
        have : (3 : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast hd3
        linarith
      have hstep : ((d₂ : ℝ) - 1) * Real.sqrt ((d₂ : ℝ) + 1 + 2 / ((d₂ : ℝ) - 1)) ≤
          Real.sqrt (13 / 2) * ((d₂ : ℝ) - 1) := by
        rw [mul_comm (Real.sqrt (13 / 2))]
        exact mul_le_mul_of_nonneg_left h13 hd1_nonneg
      have hcl := unicyclic_claim_one hn10 hd3 hd5
      rw [unicyclicMaxAsoBound_def]
      linarith
    · exact hinc.trans_lt (case2_small_n_bound hn (by omega) hd3 hd5 h2d_le)
  rcases eq_or_lt_of_le (by omega : 6 ≤ d₂) with hd6 | hd7
  · have hA_lt_B := sqrt_edge_ratio_lt_pendant hn
    have hA_lt_C := sqrt_edge_ratio_lt_two (by omega : 6 ≤ n)
    have h37 : 5 * Real.sqrt (37 / 5) < 14 := by
      have hsq : (5 * Real.sqrt (37 / 5)) ^ 2 < (14 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith [Real.sqrt_nonneg (37 / 5)]
    have hA3 : 3 < Real.sqrt ((n : ℝ) - 1 + 2 / ((n : ℝ) - 3)) :=
      three_lt_sqrt_edge_ratio (by omega)
    have hmul : ((n : ℝ) - 3) * Real.sqrt ((n : ℝ) - 1 + 2 / ((n : ℝ) - 3)) <
        ((n : ℝ) - 3) * Real.sqrt ((n : ℝ) + 2 / ((n : ℝ) - 2)) :=
      mul_lt_mul_of_pos_left hA_lt_B (by linarith)
    have hd6R : (d₂ : ℝ) = 6 := by exact_mod_cast hd6.symm
    change augmentedSomborIndex G ≤ ((d₂ : ℝ) - 1) *
        Real.sqrt ((d₂ : ℝ) + 1 + 2 / ((d₂ : ℝ) - 1)) +
      ((n : ℝ) - (d₂ : ℝ) + 1) * Real.sqrt ((n : ℝ) - 1 + 2 / ((n : ℝ) - 3)) at hinc
    rw [hd6R, show (6 : ℝ) + 1 + 2 / (6 - 1) = 37 / 5 by norm_num] at hinc
    rw [unicyclicMaxAsoBound_def]
    linarith
  by_cases h41 : 2 * d₂ ≤ n - 3
  · exact hinc.trans_lt (case4_1_bound (by omega) hd7 h41)
  · exact hinc.trans_lt (case4_2_bound (by omega) hd7 h2d_le)

/-- Upper bound on the augmented Sombor index (`SimpleGraph.augmentedSomborIndex`) of every finite
unicyclic graph `G` (`SimpleGraph.IsUnicyclic`) of order `n = Fintype.card V`:
`ASO(G) ≤ (n - 3) * √(n + 2 / (n - 2)) + 2 * √(n - 1 + 4 / (n - 1)) + 2`. -/
theorem IsUnicyclic.augmentedSomborIndex_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) :
    augmentedSomborIndex G ≤
      ((Fintype.card V : ℝ) - 3) *
          Real.sqrt ((Fintype.card V : ℝ) + 2 / ((Fintype.card V : ℝ) - 2)) +
        2 * Real.sqrt ((Fintype.card V : ℝ) - 1 + 4 / ((Fintype.card V : ℝ) - 1)) + 2 := by
  rw [← unicyclicMaxAsoBound_def]
  have hlt_card : G.maxDegree ≤ Fintype.card V - 1 := by
    have h3 := IsUnicyclic.three_le_card hG
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    exact Nat.le_sub_one_of_lt G.maxDegree_lt_card_verts
  rcases eq_or_lt_of_le hlt_card with hmax_eq | hmax_lt
  · obtain ⟨e⟩ := IsUnicyclic.nonempty_iso_starPlusEdgeGraph_of_maxDegree_eq hG hmax_eq
    rw [Iso.augmentedSomborIndex_eq e,
      augmentedSomborIndex_starPlusEdgeGraph (IsUnicyclic.three_le_card hG)]
  · exact (IsUnicyclic.augmentedSomborIndex_lt_of_maxDegree_lt hG hmax_lt).le

/-- Equality characterization for the unicyclic augmented Sombor index
(`SimpleGraph.augmentedSomborIndex`) upper bound: a finite unicyclic graph `G`
(`SimpleGraph.IsUnicyclic`) attains the maximum bound if and only if `G` is isomorphic to
`SimpleGraph.starPlusEdgeGraph (Fintype.card V)`. -/
theorem IsUnicyclic.augmentedSomborIndex_eq_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) :
    augmentedSomborIndex G =
        ((Fintype.card V : ℝ) - 3) *
            Real.sqrt ((Fintype.card V : ℝ) + 2 / ((Fintype.card V : ℝ) - 2)) +
          2 * Real.sqrt ((Fintype.card V : ℝ) - 1 + 4 / ((Fintype.card V : ℝ) - 1)) + 2 ↔
      Nonempty (G ≃g starPlusEdgeGraph (Fintype.card V)) := by
  rw [← unicyclicMaxAsoBound_def]
  constructor
  · intro heq
    have hnot_lt : ¬ G.maxDegree < Fintype.card V - 1 := fun hlt ↦
      (IsUnicyclic.augmentedSomborIndex_lt_of_maxDegree_lt hG hlt).ne heq
    have h3 := IsUnicyclic.three_le_card hG
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hmax_le : G.maxDegree ≤ Fintype.card V - 1 :=
      Nat.le_sub_one_of_lt G.maxDegree_lt_card_verts
    have hmax_eq : G.maxDegree = Fintype.card V - 1 := by omega
    exact IsUnicyclic.nonempty_iso_starPlusEdgeGraph_of_maxDegree_eq hG hmax_eq
  · rintro ⟨e⟩
    rw [Iso.augmentedSomborIndex_eq e,
      augmentedSomborIndex_starPlusEdgeGraph (IsUnicyclic.three_le_card hG)]

end TheoremOne

/-! ### 3. Concrete Witnesses and Edge-Ratio Counterexample -/

section Witnesses

/-- Every cycle graph `SimpleGraph.cycleGraph n` of order `3 ≤ n` is unicyclic
(`SimpleGraph.IsUnicyclic`). -/
theorem isUnicyclic_cycleGraph {n : ℕ} (hn : 3 ≤ n) : (cycleGraph n).IsUnicyclic := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [isUnicyclic_iff, Fintype.card_fin]
  refine ⟨connected_cycleGraph_add_one, ?_⟩
  have hhand := (cycleGraph (m + 3)).sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : Fin (m + 3), (cycleGraph (m + 3)).degree v = 2 * (m + 3) := by
    simp_rw [cycleGraph_degree_three_le, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_comm]
  omega

/-- Concrete separation witness at `n = 4`:
`SimpleGraph.augmentedSomborIndex (SimpleGraph.cycleGraph 4) <`
`SimpleGraph.augmentedSomborIndex (SimpleGraph.starPlusEdgeGraph 4)`
(`ASO(C_4) < ASO(S'_4)`). -/
theorem augmentedSomborIndex_cycleGraph_four_lt_starPlusEdgeGraph_four :
    augmentedSomborIndex (cycleGraph 4) < augmentedSomborIndex (starPlusEdgeGraph 4) := by
  rw [SimpleGraph.augmentedSomborIndex_cycleGraph (by omega),
    augmentedSomborIndex_starPlusEdgeGraph (by omega), unicyclicMaxAsoBound_def]
  have hs5 : 2 < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs13 : 2 < Real.sqrt (13 / 3) := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h5 : (5 : ℝ) = 4 + 2 / (4 - 2) := by norm_num
  have h13 : (13 : ℝ) / 3 = 4 - 1 + 4 / (4 - 1) := by norm_num
  simp only [Nat.cast_ofNat]
  rw [← h5, ← h13]
  linarith

/-- Concrete 10-vertex unicyclic graph obtained by attaching six pendant vertices
(`SimpleGraph.attachPendants`) to vertex `0` of the 4-cycle `SimpleGraph.cycleGraph 4`. -/
abbrev cycleFourSixPendants :
    SimpleGraph (Fin 4 ⊕ Σ w : Fin 4, Fin (Fin.cases 6 (fun _ ↦ 0) w)) :=
  (cycleGraph 4).attachPendants (Fin.cases 6 (fun _ ↦ 0))

/-- Boundary witness on `10` vertices: `cycleFourSixPendants` is a 10-vertex unicyclic graph
(`SimpleGraph.IsUnicyclic`) with `maxDegree = 8 ≤ 10 - 2` containing an edge `u ~ v` of degrees
`degree v = 1 < degree u = 8 ≤ 10 - 2` whose `SimpleGraph.augmentedSomborWeight` equals
`Real.sqrt (10 - 1 + 2 / (10 - 3))`. -/
theorem cycleFourSixPendants_isUnicyclic_and_witness :
    cycleFourSixPendants.IsUnicyclic ∧
      Fintype.card (Fin 4 ⊕ Σ w : Fin 4, Fin (Fin.cases 6 (fun _ ↦ 0) w)) = 10 ∧
      cycleFourSixPendants.maxDegree = 8 ∧
      ∃ u v, cycleFourSixPendants.Adj u v ∧
        cycleFourSixPendants.degree v = 1 ∧
        cycleFourSixPendants.degree u = 8 ∧
        augmentedSomborWeight (cycleFourSixPendants.degree u) (cycleFourSixPendants.degree v) =
          Real.sqrt ((10 : ℝ) - 1 + 2 / ((10 : ℝ) - 3)) := by
  have huni : cycleFourSixPendants.IsUnicyclic :=
    (isUnicyclic_attachPendants_iff _ _).mpr (isUnicyclic_cycleGraph (by omega))
  have hsum : (∑ w : Fin 4, Fin.cases (motive := fun _ ↦ ℕ) 6 (fun _ ↦ 0) w) = 6 := by
    decide
  have hcard : Fintype.card (Fin 4 ⊕ Σ w : Fin 4, Fin (Fin.cases 6 (fun _ ↦ 0) w)) = 10 := by
    rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
    simp only [Fintype.card_fin]
    rw [hsum]
  have hdeg0 : cycleFourSixPendants.degree (Sum.inl 0) = 8 := by
    rw [degree_attachPendants_inl, cycleGraph_degree_three_le (n := 1)]
    decide
  have hdeg_le : ∀ x, cycleFourSixPendants.degree x ≤ 8 := by
    rintro (w | p)
    · rw [degree_attachPendants_inl, cycleGraph_degree_three_le (n := 1)]
      fin_cases w <;> decide
    · rw [degree_attachPendants_inr]
      omega
  have hmax : cycleFourSixPendants.maxDegree = 8 := by
    refine le_antisymm (maxDegree_le_of_forall_degree_le _ 8 hdeg_le) ?_
    rw [← hdeg0]
    exact cycleFourSixPendants.degree_le_maxDegree (Sum.inl 0)
  refine ⟨huni, hcard, hmax, Sum.inl 0, Sum.inr ⟨0, ⟨0, by decide⟩⟩, rfl, ?_, hdeg0, ?_⟩
  · exact degree_attachPendants_inr _ _ _
  · rw [degree_attachPendants_inr, hdeg0, augmentedSomborWeight_def, augmentedSomborRatio_def]
    norm_num

/-- Direct refutation of strict `<` in `\eqref{1r0}` (`arXiv_version.tex`, lines 229–234):
`cycleFourSixPendants` (`10` vertices, `maxDegree = 8`) contains an edge `u ~ v` with
`degree v = 1` and `degree u = 8` for which
`SimpleGraph.augmentedSomborWeight (cycleFourSixPendants.degree u)`
`(cycleFourSixPendants.degree v) < Real.sqrt (10 - 1 + 2 / (10 - 3))` fails. -/
theorem not_strict_ineq_1r0_cycleFourSixPendants :
    ∃ u v, cycleFourSixPendants.Adj u v ∧
      cycleFourSixPendants.degree v = 1 ∧
      cycleFourSixPendants.degree u = 8 ∧
      ¬ (augmentedSomborWeight (cycleFourSixPendants.degree u) (cycleFourSixPendants.degree v) <
        Real.sqrt ((10 : ℝ) - 1 + 2 / ((10 : ℝ) - 3))) := by
  obtain ⟨_, _, _, u, v, hadj, hdv, hdu, heq⟩ := cycleFourSixPendants_isUnicyclic_and_witness
  exact ⟨u, v, hadj, hdv, hdu, fun hlt ↦ hlt.ne heq⟩

end Witnesses

end Papers.arxiv_2512_00618
