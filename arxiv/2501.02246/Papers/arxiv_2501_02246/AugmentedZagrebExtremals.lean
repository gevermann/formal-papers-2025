module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sébastien Bonte, Gauvain Devillez, Valentin
   Dusollier, Alain Hertz, Hadrien Mélot, "Extremal chemical graphs of maximum degree at most 3
   for 33 degree-based topological indices", arXiv:2501.02246, https://arxiv.org/abs/2501.02246.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_02246.AdditionalFamilies
public import Papers.arxiv_2501_02246.FamilyRealizability
public import Papers.arxiv_2501_02246.Indices

/-!
# Extremal Chemical Graphs for the Augmented Zagreb Index

Complete characterizations of the chemical graphs maximizing, minimizing, and extremal for the
augmented Zagreb (`aZagreb`) topological index under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2501_02246.aZagrebIndex_evalCounts_eq`,
  `Papers.arxiv_2501_02246.aZagrebIndex_evalGraph_eq`: linear-combination formulas expressing
  `aZagrebIndex` in terms of `m`, `x_{13}`, and `x_{33}`.
- `Papers.arxiv_2501_02246.aZagrebIndex_evalCounts_const_on_inAZagrebMaxCounts`,
  `Papers.arxiv_2501_02246.aZagrebIndex_evalGraph_const_on_aZagrebMaxFamily`: equal-size
  constancy of `aZagrebIndex` on `aZagrebMaxFamily V`.
- `Papers.arxiv_2501_02246.inFamilyF10Counts_unique`,
  `Papers.arxiv_2501_02246.aZagrebIndex_evalGraph_const_on_familyF10`: uniqueness of count
  vectors and equal-size constancy on `familyF10 V`.
- `Papers.arxiv_2501_02246.maximizes_aZagrebIndex_iff`: a chemical graph maximizes
  `aZagrebIndex` if and only if it belongs to `aZagrebMaxFamily V`.
- `Papers.arxiv_2501_02246.minimizes_aZagrebIndex_iff`: a chemical graph minimizes
  `aZagrebIndex` if and only if it belongs to `familyF10 V`.
- `Papers.arxiv_2501_02246.extremalSet_aZagrebIndex`:
  `extremalSet V aZagrebIndex = aZagrebMaxFamily V ∪ familyF10 V`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2501.02246v1`), Section 5.2:
- Theorem 20 (`\label{thm_F82}`, `main.tex:850-901`): `maximizes_aZagrebIndex_iff`.
- Theorem 21 (`\label{thm_F10}`, `main.tex:918-957`): `minimizes_aZagrebIndex_iff` and
  `extremalSet_aZagrebIndex`.

## Formalization Notes

None (in the `m ≤ 8` regime with `0 < x_{13}` of `\label{thm_F82}`, the six valid chemical pairs
`(7, 6)`, `(8, 7)`, `(9, 8)`, `(7, 7)`, `(8, 8)`, `(7, 8)` are checked directly via the Hansen
conditions against realized `aZagrebMaxFamily` graphs, avoiding the `x_{13} > 0` transform step
at `(n, m) = (7, 7)`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2501_02246

/-! ### 1. Exact Evaluation Formulas and Family Constancy -/

/-- Closed-form evaluation of `aZagrebIndex` on an `EdgeCounts` record in terms of total edge
count, `x_{13}`, and `x_{33}`. -/
theorem aZagrebIndex_evalCounts_eq (x : EdgeCounts) :
    aZagrebIndex.evalCounts x =
      8 * ((x.x12 : ℝ) + (x.x13 : ℝ) + (x.x22 : ℝ) + (x.x23 : ℝ) + (x.x33 : ℝ)) -
        (37 / 8 : ℝ) * (x.x13 : ℝ) + (217 / 64 : ℝ) * (x.x33 : ℝ) := by
  rw [TopologicalIndex.evalCounts_def, aZagrebIndex_c12, aZagrebIndex_c13, aZagrebIndex_c22,
    aZagrebIndex_c23, aZagrebIndex_c33]
  ring

/-- Closed-form evaluation of `aZagrebIndex` on a chemical graph `G` in terms of size
`G.edgeSet.ncard`, `x_{13}`, and `x_{33}`. -/
theorem aZagrebIndex_evalGraph_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsChemicalGraph G) :
    aZagrebIndex.evalGraph G =
      8 * (G.edgeSet.ncard : ℝ) - (37 / 8 : ℝ) * ((edgeCounts G).x13 : ℝ) +
        (217 / 64 : ℝ) * ((edgeCounts G).x33 : ℝ) := by
  rw [TopologicalIndex.evalGraph_def, aZagrebIndex_evalCounts_eq]
  have hsum : (G.edgeSet.ncard : ℝ) =
      ((edgeCounts G).x12 : ℝ) + ((edgeCounts G).x13 : ℝ) + ((edgeCounts G).x22 : ℝ) +
        ((edgeCounts G).x23 : ℝ) + ((edgeCounts G).x33 : ℝ) := by
    exact_mod_cast hG.ncard_edgeSet_eq_sum
  rw [hsum]

/-- `aZagrebIndex.evalCounts` is constant across all count vectors in `InAZagrebMaxCounts n m`. -/
theorem aZagrebIndex_evalCounts_const_on_inAZagrebMaxCounts {n m : ℕ} {x y : EdgeCounts}
    (hx : InAZagrebMaxCounts n m x) (hy : InAZagrebMaxCounts n m y) :
    aZagrebIndex.evalCounts x = aZagrebIndex.evalCounts y := by
  rw [inAZagrebMaxCounts_def] at hx hy
  split_ifs at hx hy
  · rw [hx, hy]
  · rw [hx, hy]
  · exact evalCounts_const_on_inFamilyF8Counts aZagrebIndex_discriminants.2.1 hx hy

/-- `aZagrebIndex.evalGraph` is constant across equal-size graphs in `aZagrebMaxFamily V`. -/
theorem aZagrebIndex_evalGraph_const_on_aZagrebMaxFamily {V : Type*} [Fintype V]
    {G H : SimpleGraph V} (hG : G ∈ aZagrebMaxFamily V) (hH : H ∈ aZagrebMaxFamily V)
    (hm : G.edgeSet.ncard = H.edgeSet.ncard) :
    aZagrebIndex.evalGraph G = aZagrebIndex.evalGraph H := by
  rw [mem_aZagrebMaxFamily_iff] at hG hH
  rw [TopologicalIndex.evalGraph_def, TopologicalIndex.evalGraph_def]
  exact aZagrebIndex_evalCounts_const_on_inAZagrebMaxCounts hG.2 (hm ▸ hH.2)

private lemma extract_toIntVec_eq {x : EdgeCounts} {a12 a13 a22 a23 a33 : ℤ}
    (h : x.toIntVec = ⟨a12, a13, a22, a23, a33⟩) :
    (x.x12 : ℤ) = a12 ∧ (x.x13 : ℤ) = a13 ∧ (x.x22 : ℤ) = a22 ∧
      (x.x23 : ℤ) = a23 ∧ (x.x33 : ℤ) = a33 :=
  ⟨congrArg IntEdgeVec.a12 h, congrArg IntEdgeVec.a13 h, congrArg IntEdgeVec.a22 h,
    congrArg IntEdgeVec.a23 h, congrArg IntEdgeVec.a33 h⟩

/-- For fixed `(n, m)`, `InFamilyF10Counts n m` uniquely determines the edge-count record. -/
theorem inFamilyF10Counts_unique {n m : ℕ} {x y : EdgeCounts}
    (hx : InFamilyF10Counts n m x) (hy : InFamilyF10Counts n m y) : x = y := by
  rw [inFamilyF10Counts_def] at hx hy
  rcases hx with ⟨_, _, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _⟩ | ⟨_, hv1⟩ | ⟨_, _, hv1⟩ <;>
    rcases hy with ⟨_, _, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _⟩ | ⟨_, hv2⟩ | ⟨_, _, hv2⟩
  all_goals first
    | exact EdgeCounts.toIntVec_injective (hv1.trans hv2.symm)
    | (ext <;> omega)

/-- Any two equal-size graphs in `familyF10 V` have equal `aZagrebIndex.evalGraph`. -/
theorem aZagrebIndex_evalGraph_const_on_familyF10 {V : Type*} [Fintype V]
    {G H : SimpleGraph V} (hG : G ∈ familyF10 V) (hH : H ∈ familyF10 V)
    (hm : G.edgeSet.ncard = H.edgeSet.ncard) :
    aZagrebIndex.evalGraph G = aZagrebIndex.evalGraph H := by
  rw [mem_familyF10_iff] at hG hH
  rw [TopologicalIndex.evalGraph_def, TopologicalIndex.evalGraph_def,
    inFamilyF10Counts_unique hG.2 (hm ▸ hH.2)]

/-! ### 2. Maximizer Characterization for `aZagrebIndex` -/

private lemma aZagreb_evalInt_max_vecs :
    aZagrebIndex.evalInt ⟨1, -1, 0, -1, 1⟩ = 513 / 64 ∧
    aZagrebIndex.evalInt ⟨1, -1, -1, 1, 0⟩ = 37 / 8 ∧
    aZagrebIndex.evalInt ⟨2, -3, 0, 2, -1⟩ = 671 / 64 ∧
    aZagrebIndex.evalInt ⟨0, -1, 2, 0, -1⟩ = 79 / 64 ∧
    aZagrebIndex.evalInt ⟨1, -2, 1, 1, -1⟩ = 375 / 64 := by
  simp only [TopologicalIndex.evalInt_mk, aZagrebIndex_c12, aZagrebIndex_c13, aZagrebIndex_c22,
    aZagrebIndex_c23, aZagrebIndex_c33]
  norm_num

private lemma inAZagrebMaxCounts_78 : InAZagrebMaxCounts 7 8 ⟨1, 1, 0, 1, 5⟩ := by
  rw [inAZagrebMaxCounts_def]; simp

private lemma inAZagrebMaxCounts_88 : InAZagrebMaxCounts 8 8 ⟨2, 1, 0, 2, 3⟩ := by
  rw [inAZagrebMaxCounts_def]; simp

private lemma aZagreb_evalGraph_lt_of_num_lt {V : Type*} [Fintype V] {G H : SimpleGraph V}
    (hG : IsChemicalGraph G) (hH : IsChemicalGraph H) (hm : G.edgeSet.ncard = H.edgeSet.ncard)
    (hnum : 217 * ((edgeCounts G).x33 : ℤ) - 296 * ((edgeCounts G).x13 : ℤ) <
      217 * ((edgeCounts H).x33 : ℤ) - 296 * ((edgeCounts H).x13 : ℤ)) :
    aZagrebIndex.evalGraph G < aZagrebIndex.evalGraph H := by
  rw [aZagrebIndex_evalGraph_eq hG, aZagrebIndex_evalGraph_eq hH, hm]
  have hr : (217 * ((edgeCounts G).x33 : ℝ) - 296 * ((edgeCounts G).x13 : ℝ)) <
      217 * ((edgeCounts H).x33 : ℝ) - 296 * ((edgeCounts H).x13 : ℝ) := by
    exact_mod_cast hnum
  linarith

private lemma maximizes_aZagreb_x13_eq_zero {V : Type*} [Fintype V] {H : SimpleGraph V}
    (hmax : Maximizes aZagrebIndex H) (hx13 : (edgeCounts H).x13 = 0) :
    H ∈ aZagrebMaxFamily V := by
  have hH : IsChemicalGraph H := hmax.1
  have hn7 := hH.seven_le_card
  have hm1 := hH.card_le_ncard_edgeSet_add_one
  have hm2 := ((isChemicalGraph_iff_nat H).mp hH).2.2.1
  have hHF8 : H ∈ familyF8 V := mem_familyF8_of_evalGraph_ge_and_x13_eq_zero
    aZagrebIndex_discriminants.1 aZagrebIndex_discriminants.2.1 hH hx13
    (fun H' hH' hm' ↦ hmax.2 H' ((mem_familyF8_iff H').mp hH').1 hm')
  have hF8c := ((mem_familyF8_iff H).mp hHF8).2
  by_cases h78 : Fintype.card V = 7 ∧ H.edgeSet.ncard = 8
  · exfalso
    obtain ⟨hn, hm⟩ := h78
    rw [inFamilyF8Counts_iff_int, hn, hm] at hF8c
    have hxH : edgeCounts H = ⟨1, 0, 1, 3, 3⟩ := by simpa using hF8c
    have h78_in : InAZagrebMaxCounts (Fintype.card V) 8 ⟨1, 1, 0, 1, 5⟩ := by
      rw [hn]; exact inAZagrebMaxCounts_78
    obtain ⟨G', hG', hG'm, hG'x⟩ := exists_aZagrebMaxFamily_of_inAZagrebMaxCounts
      (V := V) (m := 8) (by omega) (by omega) (by omega) h78_in
    have hle := hmax.2 G' ((mem_aZagrebMaxFamily_iff G').mp hG').1 (hG'm.trans hm.symm)
    have hlt : aZagrebIndex.evalGraph H < aZagrebIndex.evalGraph G' :=
      aZagreb_evalGraph_lt_of_num_lt hH ((mem_aZagrebMaxFamily_iff G').mp hG').1
        (hm.trans hG'm.symm) (by rw [hxH, hG'x]; norm_num)
    linarith
  · by_cases h88 : Fintype.card V = 8 ∧ H.edgeSet.ncard = 8
    · exfalso
      obtain ⟨hn, hm⟩ := h88
      rw [inFamilyF8Counts_iff_int, hn, hm] at hF8c
      have hxH_vec : (edgeCounts H).toIntVec = ⟨2, 0, 1, 4, 1⟩ := by simpa using hF8c
      obtain ⟨_, h13, _, _, h33⟩ := extract_toIntVec_eq hxH_vec
      have h88_in : InAZagrebMaxCounts (Fintype.card V) 8 ⟨2, 1, 0, 2, 3⟩ := by
        rw [hn]; exact inAZagrebMaxCounts_88
      obtain ⟨G', hG', hG'm, hG'x⟩ := exists_aZagrebMaxFamily_of_inAZagrebMaxCounts
        (V := V) (m := 8) (by omega) (by omega) (by omega) h88_in
      have hle := hmax.2 G' ((mem_aZagrebMaxFamily_iff G').mp hG').1 (hG'm.trans hm.symm)
      have hlt : aZagrebIndex.evalGraph H < aZagrebIndex.evalGraph G' :=
        aZagreb_evalGraph_lt_of_num_lt hH ((mem_aZagrebMaxFamily_iff G').mp hG').1
          (hm.trans hG'm.symm) (by rw [h13, h33, hG'x]; norm_num)
      linarith
    · refine (mem_aZagrebMaxFamily_iff H).mpr ⟨hH, ?_⟩
      rw [inAZagrebMaxCounts_def]
      split_ifs
      exact hF8c

private lemma small_m_tree_bound {n m : ℕ} {x : EdgeCounts}
    (hn : n ∈ ({7, 8, 9} : Set ℕ)) (hm : m + 1 = n) (hx13 : 0 < x.x13)
    (hh : MeetsHansenConditions n m x) :
    217 * (x.x33 : ℤ) - 296 * (x.x13 : ℤ) < 0 := by
  obtain ⟨n1, n2, n3, hn1, hn2, hn3, hnsum, hmsum, hc1, hc2, _, hc4, _⟩ := hh
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  simp only [deltaIndicator_eq_min] at hc4
  rcases (by omega : n3 = 0 ∨ n3 = 1 ∨ n3 = 2 ∨ n3 = 3) with rfl | rfl | rfl | rfl
  · omega
  · have := hc1 (by simp); omega
  · have := hc1 (by simp); omega
  · have h3 := hc1 (by simp)
    rcases (by omega : n2 = 0 ∨ n2 = 1) with rfl | rfl
    · omega
    · have := hc2 (by simp); omega

private lemma maximizes_aZagreb_small_m {V : Type*} [Fintype V] {H : SimpleGraph V}
    (hmax : Maximizes aZagrebIndex H) (hx13 : 0 < (edgeCounts H).x13)
    (hm8 : H.edgeSet.ncard ≤ 8) : H ∈ aZagrebMaxFamily V := by
  have hH : IsChemicalGraph H := hmax.1
  have hn7 := hH.seven_le_card
  have hm1 := hH.card_le_ncard_edgeSet_add_one
  have hm2 := ((isChemicalGraph_iff_nat H).mp hH).2.2.1
  have hh := hH.meetsHansenConditions
  obtain ⟨x, hx_eq⟩ : ∃ x, edgeCounts H = x := ⟨_, rfl⟩
  rw [hx_eq] at hx13 hh
  by_cases htree : H.edgeSet.ncard + 1 = Fintype.card V
  · exfalso
    have hn_mem : Fintype.card V ∈ ({7, 8, 9} : Set ℕ) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
    have hnum := small_m_tree_bound hn_mem htree hx13 hh
    let xT : EdgeCounts := ⟨2, 0, H.edgeSet.ncard - 2, 0, 0⟩
    have hcond : H.edgeSet.ncard + 1 = Fintype.card V ∧ Fintype.card V ∈ ({7, 8, 9} : Set ℕ) :=
      ⟨htree, hn_mem⟩
    have hxT : InFamilyF8Counts (Fintype.card V) H.edgeSet.ncard xT := by
      rw [inFamilyF8Counts_iff_int]
      simp only [hcond]
      left; rw [EdgeCounts.toIntVec_def]; ext <;> dsimp only [xT] <;> omega
    obtain ⟨G', hG', hG'm, hG'x⟩ := exists_inFamilyF8_of_inFamilyF8Counts hn7 (by omega) hm2 hxT
    have hle := hmax.2 G' ((mem_familyF8_iff G').mp hG').1 hG'm
    have hlt := aZagreb_evalGraph_lt_of_num_lt hH ((mem_familyF8_iff G').mp hG').1 hG'm.symm
      (by rw [hx_eq, hG'x]; dsimp [xT]; omega)
    linarith
  · by_cases h77 : Fintype.card V = 7 ∧ H.edgeSet.ncard = 7
    · exfalso
      obtain ⟨hn, hm⟩ := h77
      obtain ⟨n1, n2, n3, hn1, hn2, hn3, hnsum, hmsum, hc1, hc2, _, hc4, _⟩ := hh
      simp only [deltaIndicator_eq_min] at hc4
      have hnum : 217 * (x.x33 : ℤ) - 296 * (x.x13 : ℤ) < 217 := by
        rcases (by omega : n3 = 0 ∨ n3 = 1 ∨ n3 = 2 ∨ n3 = 3) with rfl | rfl | rfl | rfl
        · omega
        · have := hc1 (by simp); omega
        · have := hc1 (by simp); omega
        · have h3 := hc1 (by simp)
          have h2 := hc2 (by simp [show n2 = 1 by omega])
          omega
      let xT : EdgeCounts := ⟨2, 0, 0, 4, 1⟩
      have hxT : InFamilyF8Counts (Fintype.card V) H.edgeSet.ncard xT := by
        rw [inFamilyF8Counts_iff_int, hn, hm]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        norm_num [xT, EdgeCounts.toIntVec_def]
      obtain ⟨G', hG', hG'm, hG'x⟩ := exists_inFamilyF8_of_inFamilyF8Counts hn7 (by omega) hm2 hxT
      have hle := hmax.2 G' ((mem_familyF8_iff G').mp hG').1 hG'm
      have hlt := aZagreb_evalGraph_lt_of_num_lt hH ((mem_familyF8_iff G').mp hG').1 hG'm.symm
        (by rw [hx_eq, hG'x]; dsimp [xT]; omega)
      linarith
    · by_cases h88 : Fintype.card V = 8 ∧ H.edgeSet.ncard = 8
      · obtain ⟨hn, hm⟩ := h88
        obtain ⟨n1, n2, n3, hn1, hn2, hn3, hnsum, hmsum, hc1, _, _, _, _⟩ := hh
        by_cases hx_val : x = ⟨2, 1, 0, 2, 3⟩
        · refine (mem_aZagrebMaxFamily_iff H).mpr ⟨hH, ?_⟩
          rw [hn, hm, hx_eq, hx_val]; exact inAZagrebMaxCounts_88
        · exfalso
          have hnum : 217 * (x.x33 : ℤ) - 296 * (x.x13 : ℤ) < 355 := by
            rcases (by omega : n3 = 0 ∨ n3 = 1 ∨ n3 = 2 ∨ n3 = 3 ∨ n3 = 4) with
              rfl | rfl | rfl | rfl | rfl
            · omega
            · have := hc1 (by simp); omega
            · have := hc1 (by simp); omega
            · have h3 := hc1 (by simp)
              by_cases hcond : x.x33 = 3 ∧ x.x13 = 1
              · exfalso; apply hx_val; ext <;> dsimp <;> omega
              · omega
            · omega
          have h88_in : InAZagrebMaxCounts (Fintype.card V) 8 ⟨2, 1, 0, 2, 3⟩ := by
            rw [hn]; exact inAZagrebMaxCounts_88
          obtain ⟨G', hG', hG'm, hG'x⟩ := exists_aZagrebMaxFamily_of_inAZagrebMaxCounts
            (V := V) (m := 8) (by omega) (by omega) (by omega) h88_in
          have hle := hmax.2 G' ((mem_aZagrebMaxFamily_iff G').mp hG').1 (hG'm.trans hm.symm)
          have hlt := aZagreb_evalGraph_lt_of_num_lt hH ((mem_aZagrebMaxFamily_iff G').mp hG').1
            (hm.trans hG'm.symm) (by rw [hx_eq, hG'x]; dsimp; omega)
          linarith
      · have h78 : Fintype.card V = 7 ∧ H.edgeSet.ncard = 8 := by omega
        obtain ⟨hn, hm⟩ := h78
        obtain ⟨n1, n2, n3, hn1, hn2, hn3, hnsum, hmsum, hc1, hc2, _, hc4, _⟩ := hh
        simp only [deltaIndicator_eq_min] at hc4
        by_cases hx_val : x = ⟨1, 1, 0, 1, 5⟩
        · refine (mem_aZagrebMaxFamily_iff H).mpr ⟨hH, ?_⟩
          rw [hn, hm, hx_eq, hx_val]; exact inAZagrebMaxCounts_78
        · exfalso
          have hnum : 217 * (x.x33 : ℤ) - 296 * (x.x13 : ℤ) < 789 := by
            rcases (by omega : n1 = 0 ∨ n1 = 1 ∨ n1 = 2) with rfl | rfl | rfl
            · omega
            · have h3 := hc1 (by simp [show n3 = 3 by omega]); omega
            · have h2 := hc2 (by simp [show n2 = 1 by omega])
              by_cases h13 : x.x13 = 1
              · exfalso; apply hx_val; ext <;> dsimp <;> omega
              · omega
          have h78_in : InAZagrebMaxCounts (Fintype.card V) 8 ⟨1, 1, 0, 1, 5⟩ := by
            rw [hn]; exact inAZagrebMaxCounts_78
          obtain ⟨G', hG', hG'm, hG'x⟩ := exists_aZagrebMaxFamily_of_inAZagrebMaxCounts
            (V := V) (m := 8) (by omega) (by omega) (by omega) h78_in
          have hle := hmax.2 G' ((mem_aZagrebMaxFamily_iff G').mp hG').1 (hG'm.trans hm.symm)
          have hlt := aZagreb_evalGraph_lt_of_num_lt hH ((mem_aZagrebMaxFamily_iff G').mp hG').1
            (hm.trans hG'm.symm) (by rw [hx_eq, hG'x]; dsimp; omega)
          linarith

private lemma not_iso_pathGraph_of_x13_pos {V : Type*} [Fintype V] {H : SimpleGraph V}
    (hn7 : 7 ≤ Fintype.card V) (hx13 : 0 < (edgeCounts H).x13) :
    ¬ Nonempty (H ≃g SimpleGraph.pathGraph (Fintype.card V)) := by
  rintro ⟨iso⟩
  have h : (edgeCounts H).x13 = 0 := by
    have h' := congrArg EdgeCounts.x13
      ((Iso.edgeCounts_eq iso).trans (edgeCounts_pathGraph (by omega)))
    exact h'
  omega

private lemma aZagreb_max_step1_aux {n m k₁ : ℕ} {x : EdgeCounts}
    (h6 : 6 * n = 9 * x.x12 + 8 * x.x13 + 6 * x.x22 + 5 * x.x23 + 4 * x.x33)
    (hm : m = x.x12 + x.x13 + x.x22 + x.x23 + x.x33)
    (hev : Even (x.x12 + x.x23))
    (hk₁_13 : k₁ ≤ x.x13) (hk₁_le2 : x.x12 + 2 * k₁ ≤ x.x23)
    (hk₁_eq : 0 < x.x13 - k₁ → x.x12 + k₁ = x.x23 - k₁) :
    ∃ x₁ : EdgeCounts,
      x₁.toIntVec = akTransform ⟨1, -1, 0, -1, 1⟩ (k₁ : ℤ) x.toIntVec ∧
      6 * n = 9 * x₁.x12 + 8 * x₁.x13 + 6 * x₁.x22 + 5 * x₁.x23 + 4 * x₁.x33 ∧
      m = x₁.x12 + x₁.x13 + x₁.x22 + x₁.x23 + x₁.x33 ∧
      x₁.x12 ≤ x₁.x23 ∧ Even (x₁.x12 + x₁.x23) ∧
      (0 < x₁.x13 → x₁.x12 = x₁.x23) ∧ x₁.x13 + k₁ = x.x13 := by
  obtain ⟨t, ht⟩ := hev
  let x₁ : EdgeCounts := ⟨x.x12 + k₁, x.x13 - k₁, x.x22, x.x23 - k₁, x.x33 + k₁⟩
  refine ⟨x₁, ?_, by dsimp only [x₁]; omega, by dsimp only [x₁]; omega,
    by dsimp only [x₁]; omega, ⟨t, by dsimp only [x₁]; omega⟩, hk₁_eq,
    by dsimp only [x₁]; omega⟩
  rw [EdgeCounts.toIntVec_def, EdgeCounts.toIntVec_def, akTransform_def]
  ext <;> dsimp only [x₁] <;> omega

private lemma aZagreb_max_step1 {n m : ℕ} {x : EdgeCounts}
    (h6 : 6 * n = 9 * x.x12 + 8 * x.x13 + 6 * x.x22 + 5 * x.x23 + 4 * x.x33)
    (hm : m = x.x12 + x.x13 + x.x22 + x.x23 + x.x33)
    (hle : x.x12 ≤ x.x23) (hev : Even (x.x12 + x.x23)) :
    ∃ k₁ : ℕ, ∃ x₁ : EdgeCounts,
      x₁.toIntVec = akTransform ⟨1, -1, 0, -1, 1⟩ (k₁ : ℤ) x.toIntVec ∧
      6 * n = 9 * x₁.x12 + 8 * x₁.x13 + 6 * x₁.x22 + 5 * x₁.x23 + 4 * x₁.x33 ∧
      m = x₁.x12 + x₁.x13 + x₁.x22 + x₁.x23 + x₁.x33 ∧
      x₁.x12 ≤ x₁.x23 ∧ Even (x₁.x12 + x₁.x23) ∧
      (0 < x₁.x13 → x₁.x12 = x₁.x23) ∧ x₁.x13 + k₁ = x.x13 := by
  have hk₁_13 : min x.x13 ((x.x23 - x.x12) / 2) ≤ x.x13 := min_le_left _ _
  have hdiv : min x.x13 ((x.x23 - x.x12) / 2) ≤ (x.x23 - x.x12) / 2 := min_le_right _ _
  have hk₁_le2 : x.x12 + 2 * min x.x13 ((x.x23 - x.x12) / 2) ≤ x.x23 := by omega
  have hk₁_eq : 0 < x.x13 - min x.x13 ((x.x23 - x.x12) / 2) →
      x.x12 + min x.x13 ((x.x23 - x.x12) / 2) = x.x23 - min x.x13 ((x.x23 - x.x12) / 2) := by
    intro hpos
    obtain ⟨t, ht⟩ := hev
    by_cases hlt : x.x13 ≤ (x.x23 - x.x12) / 2
    · rw [min_eq_left hlt] at hpos; omega
    · rw [min_eq_right (le_of_not_ge hlt)]; omega
  exact ⟨_, aZagreb_max_step1_aux h6 hm hev hk₁_13 hk₁_le2 hk₁_eq⟩

private lemma aZagreb_max_step2_aux {n m k₂ : ℕ} {x₁ : EdgeCounts}
    (h6 : 6 * n = 9 * x₁.x12 + 8 * x₁.x13 + 6 * x₁.x22 + 5 * x₁.x23 + 4 * x₁.x33)
    (hm : m = x₁.x12 + x₁.x13 + x₁.x22 + x₁.x23 + x₁.x33)
    (hle : x₁.x12 ≤ x₁.x23) (hev : Even (x₁.x12 + x₁.x23))
    (hk₂_13 : k₂ ≤ x₁.x13) (hk₂_22 : k₂ ≤ x₁.x22)
    (hk₂_eq : 0 < x₁.x13 - k₂ → x₁.x22 - k₂ = 0 ∧ x₁.x12 + k₂ = x₁.x23 + k₂) :
    ∃ x₂ : EdgeCounts,
      x₂.toIntVec = akTransform ⟨1, -1, -1, 1, 0⟩ (k₂ : ℤ) x₁.toIntVec ∧
      6 * n = 9 * x₂.x12 + 8 * x₂.x13 + 6 * x₂.x22 + 5 * x₂.x23 + 4 * x₂.x33 ∧
      m = x₂.x12 + x₂.x13 + x₂.x22 + x₂.x23 + x₂.x33 ∧
      x₂.x12 ≤ x₂.x23 ∧ Even (x₂.x12 + x₂.x23) ∧
      (0 < x₂.x13 → x₂.x22 = 0 ∧ x₂.x12 = x₂.x23) ∧ x₂.x13 + k₂ = x₁.x13 := by
  obtain ⟨t₁, ht₁⟩ := hev
  let x₂ : EdgeCounts := ⟨x₁.x12 + k₂, x₁.x13 - k₂, x₁.x22 - k₂, x₁.x23 + k₂, x₁.x33⟩
  refine ⟨x₂, ?_, by dsimp only [x₂]; omega, by dsimp only [x₂]; omega,
    by dsimp only [x₂]; omega, ⟨t₁ + k₂, by dsimp only [x₂]; omega⟩, hk₂_eq,
    by dsimp only [x₂]; omega⟩
  rw [EdgeCounts.toIntVec_def, EdgeCounts.toIntVec_def, akTransform_def]
  ext <;> dsimp only [x₂] <;> omega

private lemma aZagreb_max_step2 {n m : ℕ} {x₁ : EdgeCounts}
    (h6 : 6 * n = 9 * x₁.x12 + 8 * x₁.x13 + 6 * x₁.x22 + 5 * x₁.x23 + 4 * x₁.x33)
    (hm : m = x₁.x12 + x₁.x13 + x₁.x22 + x₁.x23 + x₁.x33)
    (hle : x₁.x12 ≤ x₁.x23) (hev : Even (x₁.x12 + x₁.x23))
    (heq : 0 < x₁.x13 → x₁.x12 = x₁.x23) :
    ∃ k₂ : ℕ, ∃ x₂ : EdgeCounts,
      x₂.toIntVec = akTransform ⟨1, -1, -1, 1, 0⟩ (k₂ : ℤ) x₁.toIntVec ∧
      6 * n = 9 * x₂.x12 + 8 * x₂.x13 + 6 * x₂.x22 + 5 * x₂.x23 + 4 * x₂.x33 ∧
      m = x₂.x12 + x₂.x13 + x₂.x22 + x₂.x23 + x₂.x33 ∧
      x₂.x12 ≤ x₂.x23 ∧ Even (x₂.x12 + x₂.x23) ∧
      (0 < x₂.x13 → x₂.x22 = 0 ∧ x₂.x12 = x₂.x23) ∧ x₂.x13 + k₂ = x₁.x13 := by
  by_cases hlt : x₁.x13 ≤ x₁.x22
  · exact ⟨x₁.x13, aZagreb_max_step2_aux h6 hm hle hev le_rfl hlt (fun h ↦ by omega)⟩
  · exact ⟨x₁.x22, aZagreb_max_step2_aux h6 hm hle hev (by omega) le_rfl
      (fun h ↦ ⟨by omega, by have := heq (by omega); omega⟩)⟩

private lemma aZagreb_max_step3_aux {n m k₃ : ℕ} {x₂ : EdgeCounts}
    (h6 : 6 * n = 9 * x₂.x12 + 8 * x₂.x13 + 6 * x₂.x22 + 5 * x₂.x23 + 4 * x₂.x33)
    (hm : m = x₂.x12 + x₂.x13 + x₂.x22 + x₂.x23 + x₂.x33)
    (hle : x₂.x12 ≤ x₂.x23) (hev : Even (x₂.x12 + x₂.x23))
    (hk₃_13 : 3 * k₃ ≤ x₂.x13) (hk₃_rem : x₂.x13 - 3 * k₃ ≤ 2) (hk₃_33 : k₃ ≤ x₂.x33)
    (hk₃_eq : 0 < x₂.x13 - 3 * k₃ → x₂.x22 = 0 ∧ x₂.x12 + 2 * k₃ = x₂.x23 + 2 * k₃) :
    ∃ x₃ : EdgeCounts,
      x₃.toIntVec = akTransform ⟨2, -3, 0, 2, -1⟩ (k₃ : ℤ) x₂.toIntVec ∧
      6 * n = 9 * x₃.x12 + 8 * x₃.x13 + 6 * x₃.x22 + 5 * x₃.x23 + 4 * x₃.x33 ∧
      m = x₃.x12 + x₃.x13 + x₃.x22 + x₃.x23 + x₃.x33 ∧
      x₃.x12 ≤ x₃.x23 ∧ Even (x₃.x12 + x₃.x23) ∧
      x₃.x13 ≤ 2 ∧ (0 < x₃.x13 → x₃.x22 = 0 ∧ x₃.x12 = x₃.x23) ∧
      x₃.x13 + 3 * k₃ = x₂.x13 := by
  obtain ⟨t₂, ht₂⟩ := hev
  let x₃ : EdgeCounts := ⟨x₂.x12 + 2 * k₃, x₂.x13 - 3 * k₃, x₂.x22, x₂.x23 + 2 * k₃, x₂.x33 - k₃⟩
  refine ⟨x₃, ?_, by dsimp only [x₃]; omega, by dsimp only [x₃]; omega,
    by dsimp only [x₃]; omega, ⟨t₂ + 2 * k₃, by dsimp only [x₃]; omega⟩, hk₃_rem, hk₃_eq,
    by dsimp only [x₃]; omega⟩
  rw [EdgeCounts.toIntVec_def, EdgeCounts.toIntVec_def, akTransform_def]
  ext <;> dsimp only [x₃] <;> omega

private lemma aZagreb_max_step3 {n m : ℕ} {x₂ : EdgeCounts}
    (hn7 : 7 ≤ n) (hm1 : n ≤ m + 1)
    (h6 : 6 * n = 9 * x₂.x12 + 8 * x₂.x13 + 6 * x₂.x22 + 5 * x₂.x23 + 4 * x₂.x33)
    (hm : m = x₂.x12 + x₂.x13 + x₂.x22 + x₂.x23 + x₂.x33)
    (hle : x₂.x12 ≤ x₂.x23) (hev : Even (x₂.x12 + x₂.x23))
    (heq : 0 < x₂.x13 → x₂.x22 = 0 ∧ x₂.x12 = x₂.x23) :
    ∃ k₃ : ℕ, ∃ x₃ : EdgeCounts,
      x₃.toIntVec = akTransform ⟨2, -3, 0, 2, -1⟩ (k₃ : ℤ) x₂.toIntVec ∧
      6 * n = 9 * x₃.x12 + 8 * x₃.x13 + 6 * x₃.x22 + 5 * x₃.x23 + 4 * x₃.x33 ∧
      m = x₃.x12 + x₃.x13 + x₃.x22 + x₃.x23 + x₃.x33 ∧
      x₃.x12 ≤ x₃.x23 ∧ Even (x₃.x12 + x₃.x23) ∧
      x₃.x13 ≤ 2 ∧ (0 < x₃.x13 → x₃.x22 = 0 ∧ x₃.x12 = x₃.x23) ∧
      x₃.x13 + 3 * k₃ = x₂.x13 := by
  have hk₃_13 : 3 * (x₂.x13 / 3) ≤ x₂.x13 := by omega
  have hk₃_rem : x₂.x13 - 3 * (x₂.x13 / 3) ≤ 2 := by omega
  have hk₃_33 : x₂.x13 / 3 ≤ x₂.x33 := by
    by_cases h3 : 3 ≤ x₂.x13
    · obtain ⟨h22, h12⟩ := heq (by omega)
      omega
    · omega
  have hk₃_eq : 0 < x₂.x13 - 3 * (x₂.x13 / 3) →
      x₂.x22 = 0 ∧ x₂.x12 + 2 * (x₂.x13 / 3) = x₂.x23 + 2 * (x₂.x13 / 3) := by
    intro hpos
    obtain ⟨h22, h12⟩ := heq (by omega)
    exact ⟨h22, by omega⟩
  exact ⟨_, aZagreb_max_step3_aux h6 hm hle hev hk₃_13 hk₃_rem hk₃_33 hk₃_eq⟩

private lemma aZagreb_max_three_steps {n m : ℕ} {x : EdgeCounts}
    (hn7 : 7 ≤ n) (hm1 : n ≤ m + 1)
    (h6 : 6 * n = 9 * x.x12 + 8 * x.x13 + 6 * x.x22 + 5 * x.x23 + 4 * x.x33)
    (hm : m = x.x12 + x.x13 + x.x22 + x.x23 + x.x33)
    (hle : x.x12 ≤ x.x23) (hev : Even (x.x12 + x.x23)) :
    ∃ k₁ k₂ k₃ : ℕ, ∃ x₃ : EdgeCounts,
      aZagrebIndex.evalCounts x₃ =
        aZagrebIndex.evalCounts x + (k₁ : ℝ) * (513 / 64) + (k₂ : ℝ) * (37 / 8) +
          (k₃ : ℝ) * (671 / 64) ∧
      6 * n = 9 * x₃.x12 + 8 * x₃.x13 + 6 * x₃.x22 + 5 * x₃.x23 + 4 * x₃.x33 ∧
      m = x₃.x12 + x₃.x13 + x₃.x22 + x₃.x23 + x₃.x33 ∧
      x₃.x12 ≤ x₃.x23 ∧ Even (x₃.x12 + x₃.x23) ∧
      x₃.x13 ≤ 2 ∧ (0 < x₃.x13 → x₃.x22 = 0 ∧ x₃.x12 = x₃.x23) ∧
      x₃.x13 + k₁ + k₂ + 3 * k₃ = x.x13 := by
  obtain ⟨k₁, x₁, h1_vec, h1_6, h1_m, h1_le, h1_ev, h1_eq, h1_13⟩ :=
    aZagreb_max_step1 h6 hm hle hev
  obtain ⟨k₂, x₂, h2_vec, h2_6, h2_m, h2_le, h2_ev, h2_eq, h2_13⟩ :=
    aZagreb_max_step2 h1_6 h1_m h1_le h1_ev h1_eq
  obtain ⟨k₃, x₃, h3_vec, h3_6, h3_m, h3_le, h3_ev, h3_lt, h3_eq, h3_13⟩ :=
    aZagreb_max_step3 hn7 hm1 h2_6 h2_m h2_le h2_ev h2_eq
  obtain ⟨hw1, hw2, hw3, _, _⟩ := aZagreb_evalInt_max_vecs
  have heval : aZagrebIndex.evalCounts x₃ =
      aZagrebIndex.evalCounts x + (k₁ : ℝ) * (513 / 64) + (k₂ : ℝ) * (37 / 8) +
        (k₃ : ℝ) * (671 / 64) := by
    rw [← TopologicalIndex.evalInt_toIntVec, ← TopologicalIndex.evalInt_toIntVec,
      h3_vec, TopologicalIndex.evalInt_akTransform,
      h2_vec, TopologicalIndex.evalInt_akTransform,
      h1_vec, TopologicalIndex.evalInt_akTransform, hw1, hw2, hw3]
    push_cast; ring
  exact ⟨k₁, k₂, k₃, x₃, heval, h3_6, h3_m, h3_le, h3_ev, h3_lt, h3_eq, by omega⟩

private lemma maximizes_aZagreb_large_m_false {V : Type*} [Fintype V] {H : SimpleGraph V}
    (hmax : Maximizes aZagrebIndex H) (hx13 : 0 < (edgeCounts H).x13)
    (hm9 : 9 ≤ H.edgeSet.ncard) : False := by
  have hH : IsChemicalGraph H := hmax.1
  have hn7 := hH.seven_le_card
  have hm1 := hH.card_le_ncard_edgeSet_add_one
  have hm2 := ((isChemicalGraph_iff_nat H).mp hH).2.2.1
  have hle := hH.x12_le_x23_of_not_iso_pathGraph (not_iso_pathGraph_of_x13_pos hn7 hx13)
  obtain ⟨k₁, k₂, k₃, x₃, heval₃, h6_3, hm_3, hx₃_le12, hx₃_ev, hx₃_le2, hx₃_eq, h13_sum⟩ :=
    aZagreb_max_three_steps hn7 hm1 hH.six_mul_card_eq hH.ncard_edgeSet_eq_sum
      hle hH.even_x12_add_x23
  rw [← TopologicalIndex.evalGraph_def] at heval₃
  obtain ⟨_, _, _, hw4, hw5⟩ := aZagreb_evalInt_max_vecs
  have hk1 : (0 : ℝ) ≤ (k₁ : ℝ) := Nat.cast_nonneg k₁
  have hk2 : (0 : ℝ) ≤ (k₂ : ℝ) := Nat.cast_nonneg k₂
  have hk3 : (0 : ℝ) ≤ (k₃ : ℝ) := Nat.cast_nonneg k₃
  rcases (by omega : x₃.x13 = 0 ∨ x₃.x13 = 1 ∨ x₃.x13 = 2) with h13 | h13 | h13
  · have hk_pos : 0 < k₁ + k₂ + k₃ := by omega
    have hgt₃ : aZagrebIndex.evalGraph H < aZagrebIndex.evalCounts x₃ := by
      have hsum_pos : (0 : ℝ) < (k₁ : ℝ) + (k₂ : ℝ) + (k₃ : ℝ) := by
        have h' : (0 : ℝ) < ((k₁ + k₂ + k₃ : ℕ) : ℝ) := by exact_mod_cast hk_pos
        simpa [add_assoc] using h'
      linarith
    have hred := edgeCounts_akTransform_to_inFamilyF8Counts_of_nine_le
      (n := Fintype.card V) aZagrebIndex_discriminants.2.1 hm9 h13 hx₃_le12 hx₃_ev
      (by omega) (by omega)
    dsimp only at hred
    obtain ⟨_, _, hxF8, hevalF8, _⟩ := hred
    obtain ⟨G', hG', hG'm, hG'x⟩ := exists_inFamilyF8_of_inFamilyF8Counts hn7 (by omega) hm2 hxF8
    have hle' := hmax.2 G' ((mem_familyF8_iff G').mp hG').1 hG'm
    have hV6 : 0 < aZagrebIndex.valV6 := aZagrebIndex_discriminants.1
    have hnn : 0 ≤ ((((x₃.x23 - x₃.x12) / 2 : ℕ) : ℝ) +
        (((x₃.x22 + (x₃.x23 - x₃.x12) / 2) / 3 : ℕ) : ℝ)) * aZagrebIndex.valV6 :=
      mul_nonneg (by positivity) hV6.le
    rw [TopologicalIndex.evalGraph_def, hG'x] at hle'
    linarith
  · obtain ⟨h22_3, h12_3⟩ := hx₃_eq (by omega)
    have hc_pos : 1 ≤ x₃.x33 := by omega
    have hm11 : 11 ≤ H.edgeSet.ncard := by omega
    let xF8 : EdgeCounts := ⟨x₃.x12, 0, 2, x₃.x12, x₃.x33 - 1⟩
    have hxF8 : InFamilyF8Counts (Fintype.card V) H.edgeSet.ncard xF8 := by
      rw [inFamilyF8Counts_iff_int]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      split_ifs
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · rw [EdgeCounts.toIntVec_def]; ext <;> dsimp only [xF8] <;> omega
    obtain ⟨G', hG', hG'm, hG'x⟩ := exists_inFamilyF8_of_inFamilyF8Counts hn7 (by omega) hm2 hxF8
    have hle' := hmax.2 G' ((mem_familyF8_iff G').mp hG').1 hG'm
    have hdiff : xF8.toIntVec = akTransform ⟨0, -1, 2, 0, -1⟩ 1 x₃.toIntVec := by
      rw [EdgeCounts.toIntVec_def, EdgeCounts.toIntVec_def, akTransform_def]
      ext <;> dsimp only [xF8] <;> omega
    have hevalF8 : aZagrebIndex.evalGraph G' = aZagrebIndex.evalCounts x₃ + 79 / 64 := by
      rw [TopologicalIndex.evalGraph_def, hG'x, ← TopologicalIndex.evalInt_toIntVec, hdiff,
        TopologicalIndex.evalInt_akTransform, TopologicalIndex.evalInt_toIntVec, hw4]
      norm_num
    linarith
  · obtain ⟨h22_3, h12_3⟩ := hx₃_eq (by omega)
    have hc_pos : 1 ≤ x₃.x33 := by omega
    have hm10 : 10 ≤ H.edgeSet.ncard := by omega
    let xF8 : EdgeCounts := ⟨x₃.x12 + 1, 0, 1, x₃.x12 + 1, x₃.x33 - 1⟩
    have hxF8 : InFamilyF8Counts (Fintype.card V) H.edgeSet.ncard xF8 := by
      rw [inFamilyF8Counts_iff_int]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      split_ifs
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · rw [EdgeCounts.toIntVec_def]; ext <;> dsimp only [xF8] <;> omega
    obtain ⟨G', hG', hG'm, hG'x⟩ := exists_inFamilyF8_of_inFamilyF8Counts hn7 (by omega) hm2 hxF8
    have hle' := hmax.2 G' ((mem_familyF8_iff G').mp hG').1 hG'm
    have hdiff : xF8.toIntVec = akTransform ⟨1, -2, 1, 1, -1⟩ 1 x₃.toIntVec := by
      rw [EdgeCounts.toIntVec_def, EdgeCounts.toIntVec_def, akTransform_def]
      ext <;> dsimp only [xF8] <;> omega
    have hevalF8 : aZagrebIndex.evalGraph G' = aZagrebIndex.evalCounts x₃ + 375 / 64 := by
      rw [TopologicalIndex.evalGraph_def, hG'x, ← TopologicalIndex.evalInt_toIntVec, hdiff,
        TopologicalIndex.evalInt_akTransform, TopologicalIndex.evalInt_toIntVec, hw5]
      norm_num
    linarith

private lemma maximizes_aZagreb_forward {V : Type*} [Fintype V] {H : SimpleGraph V}
    (hmax : Maximizes aZagrebIndex H) : H ∈ aZagrebMaxFamily V := by
  by_cases hx13 : (edgeCounts H).x13 = 0
  · exact maximizes_aZagreb_x13_eq_zero hmax hx13
  · by_cases hm8 : H.edgeSet.ncard ≤ 8
    · exact maximizes_aZagreb_small_m hmax (by omega) hm8
    · exact False.elim (maximizes_aZagreb_large_m_false hmax (by omega) (by omega))

/-- A chemical graph maximizes `aZagrebIndex` over all chemical graphs of the same order and size
if and only if it belongs to `aZagrebMaxFamily V`. -/
theorem maximizes_aZagrebIndex_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Maximizes aZagrebIndex G ↔ G ∈ aZagrebMaxFamily V := by
  classical
  refine ⟨maximizes_aZagreb_forward, fun hG ↦ ?_⟩
  have hG_chem : IsChemicalGraph G := ((mem_aZagrebMaxFamily_iff G).mp hG).1
  let F : Finset (SimpleGraph V) := (Set.toFinite
    {H : SimpleGraph V | IsChemicalGraph H ∧ H.edgeSet.ncard = G.edgeSet.ncard}).toFinset
  have hG_mem : G ∈ F := (Set.Finite.mem_toFinset _).mpr ⟨hG_chem, rfl⟩
  obtain ⟨G₀, hG₀_mem, hG₀_max⟩ := Finset.exists_max_image F aZagrebIndex.evalGraph ⟨G, hG_mem⟩
  obtain ⟨hG₀_chem, hG₀_size⟩ := (Set.Finite.mem_toFinset _).mp hG₀_mem
  have hmax₀ : Maximizes aZagrebIndex G₀ :=
    (maximizes_def aZagrebIndex G₀).mpr ⟨hG₀_chem, fun H hH hmH ↦
      hG₀_max H ((Set.Finite.mem_toFinset _).mpr ⟨hH, hmH.trans hG₀_size⟩)⟩
  have heq : aZagrebIndex.evalGraph G₀ = aZagrebIndex.evalGraph G :=
    aZagrebIndex_evalGraph_const_on_aZagrebMaxFamily (maximizes_aZagreb_forward hmax₀) hG hG₀_size
  refine (maximizes_def aZagrebIndex G).mpr ⟨hG_chem, fun H hH hmH ↦ ?_⟩
  rw [← heq]
  exact hG₀_max H ((Set.Finite.mem_toFinset _).mpr ⟨hH, hmH⟩)

/-! ### 3. Minimizer Characterization and Extremal Set for `aZagrebIndex` -/

private lemma aZagreb_evalInt_min_vecs :
    aZagrebIndex.evalInt ⟨-1, 1, 1, -1, 0⟩ = -37 / 8 ∧
    aZagrebIndex.evalInt ⟨0, 1, -2, 0, 1⟩ = -79 / 64 ∧
    aZagrebIndex.evalInt ⟨0, -1, 0, 4, -3⟩ = -355 / 64 ∧
    aZagrebIndex.evalInt ⟨0, 0, -1, 2, -1⟩ = -217 / 64 ∧
    aZagrebIndex.evalInt ⟨0, -1, 1, 2, -2⟩ = -69 / 32 ∧
    aZagrebIndex.evalInt ⟨-1, 2, -2, 1, 0⟩ = -37 / 4 := by
  simp only [TopologicalIndex.evalInt_mk, aZagrebIndex_c12, aZagrebIndex_c13, aZagrebIndex_c22,
    aZagrebIndex_c23, aZagrebIndex_c33]
  norm_num

private lemma meetsHansen_path_competitor {n m : ℕ} (hn7 : 7 ≤ n) (hm : m = n - 1) :
    MeetsHansenConditions n m ⟨1, 2, m - 4, 1, 0⟩ := by
  refine ⟨3, m - 3, 1, rfl, by dsimp only; omega, rfl, by omega,
    by dsimp only; omega, ?_, ?_, ?_, ?_, ?_, ?_, by dsimp only; omega⟩
  · intro _; simp
  · intro h; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h; omega
  · rintro ⟨h, _⟩; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h; omega
  · simp only [deltaIndicator_eq_min]; omega
  · simp only [deltaIndicator_eq_min]; omega
  · simp only [deltaIndicator_eq_min]; omega

private lemma not_iso_pathGraph_of_minimizes_aZagreb {V : Type*} [Fintype V] {H : SimpleGraph V}
    (hmin : Minimizes aZagrebIndex H) :
    ¬ Nonempty (H ≃g SimpleGraph.pathGraph (Fintype.card V)) := by
  rintro ⟨iso⟩
  have hH : IsChemicalGraph H := hmin.1
  have hn7 := hH.seven_le_card
  have hm2 := ((isChemicalGraph_iff_nat H).mp hH).2.2.1
  have hm_eq : H.edgeSet.ncard = Fintype.card V - 1 :=
    (Iso.ncard_edgeSet_eq iso).trans (ncard_edgeSet_pathGraph (by omega))
  have hxH : edgeCounts H = ⟨2, 0, H.edgeSet.ncard - 2, 0, 0⟩ := by
    rw [Iso.edgeCounts_eq iso, edgeCounts_pathGraph (by omega), hm_eq]
    congr 1
  let x' : EdgeCounts := ⟨1, 2, H.edgeSet.ncard - 4, 1, 0⟩
  obtain ⟨G', hG', hG'm, hG'x⟩ :=
    (exists_chemicalGraph_iff_meetsHansenConditions hn7 hm2 x').mpr
      (meetsHansen_path_competitor hn7 hm_eq)
  have hle := hmin.2 G' hG' hG'm
  have hdiff : x'.toIntVec = akTransform ⟨-1, 2, -2, 1, 0⟩ 1 (edgeCounts H).toIntVec := by
    rw [hxH, EdgeCounts.toIntVec_def, EdgeCounts.toIntVec_def, akTransform_def]
    ext <;> dsimp only [x'] <;> omega
  have heval : aZagrebIndex.evalGraph G' = aZagrebIndex.evalGraph H + (-37 / 4 : ℝ) := by
    rw [TopologicalIndex.evalGraph_def, TopologicalIndex.evalGraph_def, hG'x,
      ← TopologicalIndex.evalInt_toIntVec, ← TopologicalIndex.evalInt_toIntVec, hdiff,
      TopologicalIndex.evalInt_akTransform, aZagreb_evalInt_min_vecs.2.2.2.2.2]
    norm_num
  linarith

private lemma inFamilyF10Counts_of_reduced {n m : ℕ} {x : EdgeCounts}
    (hm1 : n - 1 ≤ m) (hm2 : 2 * m + 3 ≤ 3 * n)
    (h6 : 6 * n = 8 * x.x13 + 6 * x.x22 + 5 * x.x23 + 4 * x.x33)
    (hm : m = x.x13 + x.x22 + x.x23 + x.x33)
    (h12 : x.x12 = 0) (h22_le : x.x22 ≤ 1)
    (h22_33 : x.x22 = 0 ∨ x.x33 = 0) (h13_33 : x.x13 = 0 ∨ x.x33 ≤ 1) :
    InFamilyF10Counts n m x := by
  rw [inFamilyF10Counts_def]
  rcases (by omega : x.x13 = 0 ∨ 1 ≤ x.x13) with hx13 | hx13
  · rcases (by omega : x.x22 = 0 ∨ x.x22 = 1) with hx22 | hx22
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, hm2, ?_⟩)))
      rw [EdgeCounts.toIntVec_def]; ext <;> dsimp <;> omega
    · have hx33 : x.x33 = 0 := by rcases h22_33 with h | h <;> omega
      refine Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, ?_⟩)))
      rw [EdgeCounts.toIntVec_def]; ext <;> dsimp <;> omega
  · have hx33_le : x.x33 ≤ 1 := by rcases h13_33 with h | h <;> omega
    rcases (by omega : x.x22 = 0 ∨ x.x22 = 1) with hx22 | hx22
    · rcases (by omega : x.x33 = 0 ∨ x.x33 = 1) with hx33 | hx33
      · exact Or.inl ⟨by omega, by omega, by omega, by omega, by omega, h12, hx22, hx33⟩
      · exact Or.inr (Or.inr (Or.inl
          ⟨by omega, by omega, by omega, by omega, by omega, h12, hx22, hx33⟩))
    · have hx33 : x.x33 = 0 := by rcases h22_33 with h | h <;> omega
      exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega, by omega, h12, hx22, hx33⟩)

private lemma aZagreb_min_step1 {n m : ℕ} {x : EdgeCounts}
    (h6 : 6 * n = 9 * x.x12 + 8 * x.x13 + 6 * x.x22 + 5 * x.x23 + 4 * x.x33)
    (hm : m = x.x12 + x.x13 + x.x22 + x.x23 + x.x33) (hle : x.x12 ≤ x.x23) :
    ∃ k₁ : ℕ, ∃ x₁ : EdgeCounts,
      x₁.toIntVec = akTransform ⟨-1, 1, 1, -1, 0⟩ (k₁ : ℤ) x.toIntVec ∧
      x₁.x12 = 0 ∧ 6 * n = 8 * x₁.x13 + 6 * x₁.x22 + 5 * x₁.x23 + 4 * x₁.x33 ∧
      m = x₁.x13 + x₁.x22 + x₁.x23 + x₁.x33 ∧ (k₁ = 0 → x = x₁) := by
  let x₁ : EdgeCounts := ⟨0, x.x13 + x.x12, x.x22 + x.x12, x.x23 - x.x12, x.x33⟩
  refine ⟨x.x12, x₁, ?_, rfl, by dsimp only [x₁]; omega, by dsimp only [x₁]; omega,
    fun h0 ↦ by ext <;> dsimp only [x₁] <;> omega⟩
  rw [EdgeCounts.toIntVec_def, EdgeCounts.toIntVec_def, akTransform_def]
  ext <;> dsimp only [x₁] <;> omega

private lemma aZagreb_min_step2_aux {n m k₂ r₂ : ℕ} {x₁ : EdgeCounts}
    (h12 : x₁.x12 = 0)
    (h6 : 6 * n = 8 * x₁.x13 + 6 * x₁.x22 + 5 * x₁.x23 + 4 * x₁.x33)
    (hm : m = x₁.x13 + x₁.x22 + x₁.x23 + x₁.x33)
    (hdiv : 2 * k₂ + r₂ = x₁.x22) (hr₂ : r₂ ≤ 1) :
    ∃ x₂ : EdgeCounts,
      x₂.toIntVec = akTransform ⟨0, 1, -2, 0, 1⟩ (k₂ : ℤ) x₁.toIntVec ∧
      x₂.x12 = 0 ∧ x₂.x22 ≤ 1 ∧ 6 * n = 8 * x₂.x13 + 6 * x₂.x22 + 5 * x₂.x23 + 4 * x₂.x33 ∧
      m = x₂.x13 + x₂.x22 + x₂.x23 + x₂.x33 ∧ (k₂ = 0 → x₁ = x₂) := by
  let x₂ : EdgeCounts := ⟨0, x₁.x13 + k₂, r₂, x₁.x23, x₁.x33 + k₂⟩
  refine ⟨x₂, ?_, rfl, hr₂, by dsimp only [x₂]; omega, by dsimp only [x₂]; omega,
    fun h0 ↦ by ext <;> dsimp only [x₂] <;> omega⟩
  rw [EdgeCounts.toIntVec_def, EdgeCounts.toIntVec_def, akTransform_def]
  ext <;> dsimp only [x₂] <;> omega

private lemma aZagreb_min_step2 {n m : ℕ} {x₁ : EdgeCounts}
    (h12 : x₁.x12 = 0)
    (h6 : 6 * n = 8 * x₁.x13 + 6 * x₁.x22 + 5 * x₁.x23 + 4 * x₁.x33)
    (hm : m = x₁.x13 + x₁.x22 + x₁.x23 + x₁.x33) :
    ∃ k₂ : ℕ, ∃ x₂ : EdgeCounts,
      x₂.toIntVec = akTransform ⟨0, 1, -2, 0, 1⟩ (k₂ : ℤ) x₁.toIntVec ∧
      x₂.x12 = 0 ∧ x₂.x22 ≤ 1 ∧ 6 * n = 8 * x₂.x13 + 6 * x₂.x22 + 5 * x₂.x23 + 4 * x₂.x33 ∧
      m = x₂.x13 + x₂.x22 + x₂.x23 + x₂.x33 ∧ (k₂ = 0 → x₁ = x₂) :=
  ⟨x₁.x22 / 2, aZagreb_min_step2_aux (r₂ := x₁.x22 % 2) h12 h6 hm (by omega) (by omega)⟩

private lemma aZagreb_min_step3_aux {n m k₃ : ℕ} {x₂ : EdgeCounts}
    (h12 : x₂.x12 = 0) (h22 : x₂.x22 ≤ 1)
    (h6 : 6 * n = 8 * x₂.x13 + 6 * x₂.x22 + 5 * x₂.x23 + 4 * x₂.x33)
    (hm : m = x₂.x13 + x₂.x22 + x₂.x23 + x₂.x33)
    (hk₃_13 : k₃ ≤ x₂.x13) (hk₃_33 : 3 * k₃ ≤ x₂.x33)
    (hk₃_inv : x₂.x13 - k₃ = 0 ∨ x₂.x33 - 3 * k₃ ≤ 2) :
    ∃ x₃ : EdgeCounts,
      x₃.toIntVec = akTransform ⟨0, -1, 0, 4, -3⟩ (k₃ : ℤ) x₂.toIntVec ∧
      x₃.x12 = 0 ∧ x₃.x22 ≤ 1 ∧ (x₃.x13 = 0 ∨ x₃.x33 ≤ 2) ∧
      6 * n = 8 * x₃.x13 + 6 * x₃.x22 + 5 * x₃.x23 + 4 * x₃.x33 ∧
      m = x₃.x13 + x₃.x22 + x₃.x23 + x₃.x33 ∧ (k₃ = 0 → x₂ = x₃) := by
  let x₃ : EdgeCounts := ⟨0, x₂.x13 - k₃, x₂.x22, x₂.x23 + 4 * k₃, x₂.x33 - 3 * k₃⟩
  refine ⟨x₃, ?_, rfl, h22, hk₃_inv, by dsimp only [x₃]; omega, by dsimp only [x₃]; omega,
    fun h0 ↦ by ext <;> dsimp only [x₃] <;> omega⟩
  rw [EdgeCounts.toIntVec_def, EdgeCounts.toIntVec_def, akTransform_def]
  ext <;> dsimp only [x₃] <;> omega

private lemma aZagreb_min_step3 {n m : ℕ} {x₂ : EdgeCounts}
    (h12 : x₂.x12 = 0) (h22 : x₂.x22 ≤ 1)
    (h6 : 6 * n = 8 * x₂.x13 + 6 * x₂.x22 + 5 * x₂.x23 + 4 * x₂.x33)
    (hm : m = x₂.x13 + x₂.x22 + x₂.x23 + x₂.x33) :
    ∃ k₃ : ℕ, ∃ x₃ : EdgeCounts,
      x₃.toIntVec = akTransform ⟨0, -1, 0, 4, -3⟩ (k₃ : ℤ) x₂.toIntVec ∧
      x₃.x12 = 0 ∧ x₃.x22 ≤ 1 ∧ (x₃.x13 = 0 ∨ x₃.x33 ≤ 2) ∧
      6 * n = 8 * x₃.x13 + 6 * x₃.x22 + 5 * x₃.x23 + 4 * x₃.x33 ∧
      m = x₃.x13 + x₃.x22 + x₃.x23 + x₃.x33 ∧ (k₃ = 0 → x₂ = x₃) := by
  by_cases hle : x₂.x13 ≤ x₂.x33 / 3
  · exact ⟨x₂.x13, aZagreb_min_step3_aux h12 h22 h6 hm le_rfl (by omega) (Or.inl (by omega))⟩
  · exact ⟨x₂.x33 / 3, aZagreb_min_step3_aux h12 h22 h6 hm (by omega) (by omega)
      (Or.inr (by omega))⟩

private lemma aZagreb_min_step4_aux {n m k₄ : ℕ} {x₃ : EdgeCounts}
    (h12 : x₃.x12 = 0) (h22 : x₃.x22 ≤ 1) (hinv : x₃.x13 = 0 ∨ x₃.x33 ≤ 2)
    (h6 : 6 * n = 8 * x₃.x13 + 6 * x₃.x22 + 5 * x₃.x23 + 4 * x₃.x33)
    (hm : m = x₃.x13 + x₃.x22 + x₃.x23 + x₃.x33)
    (hk₄_22 : k₄ ≤ x₃.x22) (hk₄_33 : k₄ ≤ x₃.x33)
    (hk₄_2233 : x₃.x22 - k₄ = 0 ∨ x₃.x33 - k₄ = 0) :
    ∃ x₄ : EdgeCounts,
      x₄.toIntVec = akTransform ⟨0, 0, -1, 2, -1⟩ (k₄ : ℤ) x₃.toIntVec ∧
      x₄.x12 = 0 ∧ x₄.x22 ≤ 1 ∧ (x₄.x22 = 0 ∨ x₄.x33 = 0) ∧ (x₄.x13 = 0 ∨ x₄.x33 ≤ 2) ∧
      6 * n = 8 * x₄.x13 + 6 * x₄.x22 + 5 * x₄.x23 + 4 * x₄.x33 ∧
      m = x₄.x13 + x₄.x22 + x₄.x23 + x₄.x33 ∧ (k₄ = 0 → x₃ = x₄) := by
  let x₄ : EdgeCounts := ⟨0, x₃.x13, x₃.x22 - k₄, x₃.x23 + 2 * k₄, x₃.x33 - k₄⟩
  refine ⟨x₄, ?_, rfl, by dsimp only [x₄]; omega, hk₄_2233,
    hinv.imp id (fun h ↦ by dsimp only [x₄]; omega),
    by dsimp only [x₄]; omega, by dsimp only [x₄]; omega,
    fun h0 ↦ by ext <;> dsimp only [x₄] <;> omega⟩
  rw [EdgeCounts.toIntVec_def, EdgeCounts.toIntVec_def, akTransform_def]
  ext <;> dsimp only [x₄] <;> omega

private lemma aZagreb_min_step4 {n m : ℕ} {x₃ : EdgeCounts}
    (h12 : x₃.x12 = 0) (h22 : x₃.x22 ≤ 1) (hinv : x₃.x13 = 0 ∨ x₃.x33 ≤ 2)
    (h6 : 6 * n = 8 * x₃.x13 + 6 * x₃.x22 + 5 * x₃.x23 + 4 * x₃.x33)
    (hm : m = x₃.x13 + x₃.x22 + x₃.x23 + x₃.x33) :
    ∃ k₄ : ℕ, ∃ x₄ : EdgeCounts,
      x₄.toIntVec = akTransform ⟨0, 0, -1, 2, -1⟩ (k₄ : ℤ) x₃.toIntVec ∧
      x₄.x12 = 0 ∧ x₄.x22 ≤ 1 ∧ (x₄.x22 = 0 ∨ x₄.x33 = 0) ∧ (x₄.x13 = 0 ∨ x₄.x33 ≤ 2) ∧
      6 * n = 8 * x₄.x13 + 6 * x₄.x22 + 5 * x₄.x23 + 4 * x₄.x33 ∧
      m = x₄.x13 + x₄.x22 + x₄.x23 + x₄.x33 ∧ (k₄ = 0 → x₃ = x₄) := by
  by_cases hle : x₃.x22 ≤ x₃.x33
  · exact ⟨x₃.x22, aZagreb_min_step4_aux h12 h22 hinv h6 hm le_rfl hle (Or.inl (by omega))⟩
  · exact ⟨x₃.x33, aZagreb_min_step4_aux h12 h22 hinv h6 hm (by omega) le_rfl (Or.inr (by omega))⟩

private lemma aZagreb_min_step5_aux {n m k₅ : ℕ} {x₄ : EdgeCounts}
    (h12 : x₄.x12 = 0)
    (h6 : 6 * n = 8 * x₄.x13 + 6 * x₄.x22 + 5 * x₄.x23 + 4 * x₄.x33)
    (hm : m = x₄.x13 + x₄.x22 + x₄.x23 + x₄.x33)
    (hk₅_13 : k₅ ≤ x₄.x13) (hk₅_33 : 2 * k₅ ≤ x₄.x33)
    (hk₅_22 : x₄.x22 + k₅ ≤ 1)
    (hk₅_2233 : x₄.x22 + k₅ = 0 ∨ x₄.x33 - 2 * k₅ = 0)
    (hk₅_1333 : x₄.x13 - k₅ = 0 ∨ x₄.x33 - 2 * k₅ ≤ 1) :
    ∃ x₅ : EdgeCounts,
      x₅.toIntVec = akTransform ⟨0, -1, 1, 2, -2⟩ (k₅ : ℤ) x₄.toIntVec ∧
      x₅.x12 = 0 ∧ x₅.x22 ≤ 1 ∧ (x₅.x22 = 0 ∨ x₅.x33 = 0) ∧ (x₅.x13 = 0 ∨ x₅.x33 ≤ 1) ∧
      6 * n = 8 * x₅.x13 + 6 * x₅.x22 + 5 * x₅.x23 + 4 * x₅.x33 ∧
      m = x₅.x13 + x₅.x22 + x₅.x23 + x₅.x33 ∧ (k₅ = 0 → x₄ = x₅) := by
  let x₅ : EdgeCounts := ⟨0, x₄.x13 - k₅, x₄.x22 + k₅, x₄.x23 + 2 * k₅, x₄.x33 - 2 * k₅⟩
  refine ⟨x₅, ?_, rfl, hk₅_22, hk₅_2233, hk₅_1333,
    by dsimp only [x₅]; omega, by dsimp only [x₅]; omega,
    fun h0 ↦ by ext <;> dsimp only [x₅] <;> omega⟩
  rw [EdgeCounts.toIntVec_def, EdgeCounts.toIntVec_def, akTransform_def]
  ext <;> dsimp only [x₅] <;> omega

private lemma aZagreb_min_step5 {n m : ℕ} {x₄ : EdgeCounts}
    (h12 : x₄.x12 = 0) (h22 : x₄.x22 ≤ 1) (h2233 : x₄.x22 = 0 ∨ x₄.x33 = 0)
    (h1333 : x₄.x13 = 0 ∨ x₄.x33 ≤ 2)
    (h6 : 6 * n = 8 * x₄.x13 + 6 * x₄.x22 + 5 * x₄.x23 + 4 * x₄.x33)
    (hm : m = x₄.x13 + x₄.x22 + x₄.x23 + x₄.x33) :
    ∃ k₅ : ℕ, ∃ x₅ : EdgeCounts,
      x₅.toIntVec = akTransform ⟨0, -1, 1, 2, -2⟩ (k₅ : ℤ) x₄.toIntVec ∧
      x₅.x12 = 0 ∧ x₅.x22 ≤ 1 ∧ (x₅.x22 = 0 ∨ x₅.x33 = 0) ∧ (x₅.x13 = 0 ∨ x₅.x33 ≤ 1) ∧
      6 * n = 8 * x₅.x13 + 6 * x₅.x22 + 5 * x₅.x23 + 4 * x₅.x33 ∧
      m = x₅.x13 + x₅.x22 + x₅.x23 + x₅.x33 ∧ (k₅ = 0 → x₄ = x₅) := by
  rcases h2233 with h22_0 | h33_0
  · rcases h1333 with h13_0 | h33_2
    · exact ⟨0, aZagreb_min_step5_aux h12 h6 hm (by omega) (by omega) (by omega)
        (Or.inl (by omega)) (Or.inl (by omega))⟩
    · by_cases h13_0 : x₄.x13 = 0
      · exact ⟨0, aZagreb_min_step5_aux h12 h6 hm (by omega) (by omega) (by omega)
          (Or.inl (by omega)) (Or.inl (by omega))⟩
      · by_cases h33_le1 : x₄.x33 ≤ 1
        · exact ⟨0, aZagreb_min_step5_aux h12 h6 hm (by omega) (by omega) (by omega)
            (Or.inl (by omega)) (Or.inr (by omega))⟩
        · exact ⟨1, aZagreb_min_step5_aux h12 h6 hm (by omega) (by omega) (by omega)
            (Or.inr (by omega)) (Or.inr (by omega))⟩
  · exact ⟨0, aZagreb_min_step5_aux h12 h6 hm (by omega) (by omega) (by omega)
      (Or.inr (by omega)) (Or.inr (by omega))⟩

private lemma aZagreb_min_five_steps {n m : ℕ} {x : EdgeCounts}
    (hm1 : n - 1 ≤ m) (hm2 : 2 * m + 3 ≤ 3 * n)
    (h6 : 6 * n = 9 * x.x12 + 8 * x.x13 + 6 * x.x22 + 5 * x.x23 + 4 * x.x33)
    (hm : m = x.x12 + x.x13 + x.x22 + x.x23 + x.x33) (hle : x.x12 ≤ x.x23) :
    ∃ k₁ k₂ k₃ k₄ k₅ : ℕ, ∃ x₅ : EdgeCounts,
      InFamilyF10Counts n m x₅ ∧
      aZagrebIndex.evalCounts x₅ =
        aZagrebIndex.evalCounts x + (k₁ : ℝ) * (-37 / 8) + (k₂ : ℝ) * (-79 / 64) +
          (k₃ : ℝ) * (-355 / 64) + (k₄ : ℝ) * (-217 / 64) + (k₅ : ℝ) * (-69 / 32) ∧
      (k₁ + k₂ + k₃ + k₄ + k₅ = 0 → x = x₅) := by
  obtain ⟨k₁, x₁, h1_vec, h1_12, h1_6, h1_m, h1_zero⟩ := aZagreb_min_step1 h6 hm hle
  obtain ⟨k₂, x₂, h2_vec, h2_12, h2_22, h2_6, h2_m, h2_zero⟩ :=
    aZagreb_min_step2 h1_12 h1_6 h1_m
  obtain ⟨k₃, x₃, h3_vec, h3_12, h3_22, h3_inv, h3_6, h3_m, h3_zero⟩ :=
    aZagreb_min_step3 h2_12 h2_22 h2_6 h2_m
  obtain ⟨k₄, x₄, h4_vec, h4_12, h4_22, h4_2233, h4_1333, h4_6, h4_m, h4_zero⟩ :=
    aZagreb_min_step4 h3_12 h3_22 h3_inv h3_6 h3_m
  obtain ⟨k₅, x₅, h5_vec, h5_12, h5_22, h5_2233, h5_1333, h5_6, h5_m, h5_zero⟩ :=
    aZagreb_min_step5 h4_12 h4_22 h4_2233 h4_1333 h4_6 h4_m
  obtain ⟨hw1, hw2, hw3, hw4, hw5, _⟩ := aZagreb_evalInt_min_vecs
  have heval : aZagrebIndex.evalCounts x₅ =
      aZagrebIndex.evalCounts x + (k₁ : ℝ) * (-37 / 8) + (k₂ : ℝ) * (-79 / 64) +
        (k₃ : ℝ) * (-355 / 64) + (k₄ : ℝ) * (-217 / 64) + (k₅ : ℝ) * (-69 / 32) := by
    rw [← TopologicalIndex.evalInt_toIntVec, ← TopologicalIndex.evalInt_toIntVec,
      h5_vec, TopologicalIndex.evalInt_akTransform,
      h4_vec, TopologicalIndex.evalInt_akTransform,
      h3_vec, TopologicalIndex.evalInt_akTransform,
      h2_vec, TopologicalIndex.evalInt_akTransform,
      h1_vec, TopologicalIndex.evalInt_akTransform, hw1, hw2, hw3, hw4, hw5]
    push_cast; ring
  refine ⟨k₁, k₂, k₃, k₄, k₅, x₅,
    inFamilyF10Counts_of_reduced hm1 hm2 h5_6 h5_m h5_12 h5_22 h5_2233 h5_1333, heval,
    fun hsum ↦ ?_⟩
  rw [h1_zero (by omega), h2_zero (by omega), h3_zero (by omega), h4_zero (by omega),
    h5_zero (by omega)]

private lemma minimizes_aZagreb_forward {V : Type*} [Fintype V] {H : SimpleGraph V}
    (hmin : Minimizes aZagrebIndex H) : H ∈ familyF10 V := by
  have hH : IsChemicalGraph H := hmin.1
  have hn7 := hH.seven_le_card
  have hm1 := hH.card_le_ncard_edgeSet_add_one
  have hm2 := ((isChemicalGraph_iff_nat H).mp hH).2.2.1
  have hle := hH.x12_le_x23_of_not_iso_pathGraph (not_iso_pathGraph_of_minimizes_aZagreb hmin)
  obtain ⟨k₁, k₂, k₃, k₄, k₅, x₅, hx₅_F10, heval₅, hzero⟩ :=
    aZagreb_min_five_steps (by omega) hm2 hH.six_mul_card_eq hH.ncard_edgeSet_eq_sum hle
  by_cases hk0 : k₁ + k₂ + k₃ + k₄ + k₅ = 0
  · exact (mem_familyF10_iff H).mpr ⟨hH, (hzero hk0).symm ▸ hx₅_F10⟩
  · exfalso
    obtain ⟨G', hG', hG'm, hG'x⟩ :=
      exists_inFamilyF10_of_inFamilyF10Counts hn7 (by omega) hm2 hx₅_F10
    have hle' := hmin.2 G' ((mem_familyF10_iff G').mp hG').1 hG'm
    rw [TopologicalIndex.evalGraph_def, TopologicalIndex.evalGraph_def, hG'x] at hle'
    have hk_pos : (0 : ℝ) < (k₁ : ℝ) + (k₂ : ℝ) + (k₃ : ℝ) + (k₄ : ℝ) + (k₅ : ℝ) := by
      have h' : (0 : ℝ) < ((k₁ + k₂ + k₃ + k₄ + k₅ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < _)
      simpa [add_assoc] using h'
    have h1 : (0 : ℝ) ≤ (k₁ : ℝ) := Nat.cast_nonneg k₁
    have h2 : (0 : ℝ) ≤ (k₂ : ℝ) := Nat.cast_nonneg k₂
    have h3 : (0 : ℝ) ≤ (k₃ : ℝ) := Nat.cast_nonneg k₃
    have h4 : (0 : ℝ) ≤ (k₄ : ℝ) := Nat.cast_nonneg k₄
    have h5 : (0 : ℝ) ≤ (k₅ : ℝ) := Nat.cast_nonneg k₅
    linarith

/-- A chemical graph minimizes `aZagrebIndex` over all chemical graphs of the same order and size
if and only if it belongs to `familyF10 V`. -/
theorem minimizes_aZagrebIndex_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Minimizes aZagrebIndex G ↔ G ∈ familyF10 V := by
  classical
  refine ⟨minimizes_aZagreb_forward, fun hG ↦ ?_⟩
  have hG_chem : IsChemicalGraph G := ((mem_familyF10_iff G).mp hG).1
  let F : Finset (SimpleGraph V) := (Set.toFinite
    {H : SimpleGraph V | IsChemicalGraph H ∧ H.edgeSet.ncard = G.edgeSet.ncard}).toFinset
  have hG_mem : G ∈ F := (Set.Finite.mem_toFinset _).mpr ⟨hG_chem, rfl⟩
  obtain ⟨G₀, hG₀_mem, hG₀_min⟩ := Finset.exists_min_image F aZagrebIndex.evalGraph ⟨G, hG_mem⟩
  obtain ⟨hG₀_chem, hG₀_size⟩ := (Set.Finite.mem_toFinset _).mp hG₀_mem
  have hmin₀ : Minimizes aZagrebIndex G₀ :=
    (minimizes_def aZagrebIndex G₀).mpr ⟨hG₀_chem, fun H hH hmH ↦
      hG₀_min H ((Set.Finite.mem_toFinset _).mpr ⟨hH, hmH.trans hG₀_size⟩)⟩
  have heq : aZagrebIndex.evalGraph G₀ = aZagrebIndex.evalGraph G :=
    aZagrebIndex_evalGraph_const_on_familyF10 (minimizes_aZagreb_forward hmin₀) hG hG₀_size
  refine (minimizes_def aZagrebIndex G).mpr ⟨hG_chem, fun H hH hmH ↦ ?_⟩
  rw [← heq]
  exact hG₀_min H ((Set.Finite.mem_toFinset _).mpr ⟨hH, hmH⟩)

/-- The set of extremal chemical graphs on `V` for `aZagrebIndex` is
`aZagrebMaxFamily V ∪ familyF10 V`. -/
theorem extremalSet_aZagrebIndex (V : Type*) [Fintype V] :
    extremalSet V aZagrebIndex = aZagrebMaxFamily V ∪ familyF10 V := by
  ext G
  simp only [mem_extremalSet_iff, isExtremal_iff_maximizes_or_minimizes, Set.mem_union,
    maximizes_aZagrebIndex_iff G, minimizes_aZagrebIndex_iff G]

end Papers.arxiv_2501_02246
