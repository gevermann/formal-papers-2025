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

public import Papers.arxiv_2501_02246.FamilyRealizability
public import Papers.arxiv_2501_02246.Indices

/-!
# Extremal Chemical Graphs for the Reduced Reciprocal Randić Index

Analysis of the reduced reciprocal Randić index `rrRandicIndex` (edge weights
`c_{ij} = \sqrt{(i - 1)(j - 1)}`) on chemical graphs of order `n ≥ 10`, proving that every graph
in `aZagrebMaxFamily V` maximizes `rrRandicIndex`, every graph in `familyF10 V` minimizes
`rrRandicIndex`, and there exists a chemical graph maximizing `rrRandicIndex` outside
`aZagrebMaxFamily V ∪ familyF10 V`, all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2501_02246.rrRandicIndex_evalCounts_eq`,
  `Papers.arxiv_2501_02246.rrRandicIndex_evalGraph_eq`: exact evaluation of `rrRandicIndex` in
  terms of edge counts and in reduced form `4m - 3n + (1/2) x₁₂ - (3/2 - √2) x₂₃`.
- `Papers.arxiv_2501_02246.maximizes_rrRandicIndex_of_mem_aZagrebMaxFamily`: every chemical
  graph of order `n ≥ 10` in `aZagrebMaxFamily V` maximizes `rrRandicIndex`.
- `Papers.arxiv_2501_02246.minimizes_rrRandicIndex_of_mem_familyF10`: every chemical graph in
  `familyF10 V` minimizes `rrRandicIndex`.
- `exists_maximizes_rrRandicIndex_not_mem_aZagrebMaxFamily_and_not_mem_familyF10`:
  existence, for every `n ≥ 10`, of a chemical graph maximizing `rrRandicIndex` that lies in
  neither `aZagrebMaxFamily V` nor `familyF10 V`.
- `aZagrebMaxFamily_union_familyF10_ssubset_extremalSet_rrRandicIndex`:
  strict inclusion `aZagrebMaxFamily V ∪ familyF10 V ⊂ extremalSet V rrRandicIndex` for `n ≥ 10`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2501.02246v1`):
- Section 6 (`main.tex:1078`): analysis of the reduced reciprocal Randić index (`rrRandicIndex`)
  and strict containment of the extremal chemical graphs of order `n ≥ 10` for `aZagrebIndex`
  inside those for `rrRandicIndex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_02246

/-! ### 1. Exact Evaluation Formulas and Square-Root Bounds -/

private lemma sqrt_two_gt_five_fourths : (5 / 4 : ℝ) < Real.sqrt 2 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

private lemma sqrt_two_lt_three_halves : Real.sqrt 2 < (3 / 2 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

/-- Explicit evaluation of `rrRandicIndex` on an edge-count record:
`x₂₂ + √2 · x₂₃ + 2 · x₃₃`. -/
theorem rrRandicIndex_evalCounts_eq (x : EdgeCounts) :
    rrRandicIndex.evalCounts x =
      (x.x22 : ℝ) + Real.sqrt 2 * (x.x23 : ℝ) + 2 * (x.x33 : ℝ) := by
  rw [TopologicalIndex.evalCounts_def, rrRandicIndex_c12, rrRandicIndex_c13,
    rrRandicIndex_c22, rrRandicIndex_c23, rrRandicIndex_c33]
  ring

/-- Reduced evaluation of `rrRandicIndex` on a chemical graph `G` in terms of order, size,
`x₁₂`, and `x₂₃`. -/
theorem rrRandicIndex_evalGraph_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsChemicalGraph G) :
    rrRandicIndex.evalGraph G =
      4 * (G.edgeSet.ncard : ℝ) - 3 * (Fintype.card V : ℝ) +
        (1 / 2 : ℝ) * ((edgeCounts G).x12 : ℝ) -
        (3 / 2 - Real.sqrt 2) * ((edgeCounts G).x23 : ℝ) := by
  rw [TopologicalIndex.evalGraph_def, rrRandicIndex_evalCounts_eq]
  have hm : (G.edgeSet.ncard : ℝ) = ((edgeCounts G).x12 : ℝ) + ((edgeCounts G).x13 : ℝ) +
      ((edgeCounts G).x22 : ℝ) + ((edgeCounts G).x23 : ℝ) + ((edgeCounts G).x33 : ℝ) := by
    exact_mod_cast hG.ncard_edgeSet_eq_sum
  have h6n : 6 * (Fintype.card V : ℝ) = 9 * ((edgeCounts G).x12 : ℝ) +
      8 * ((edgeCounts G).x13 : ℝ) + 6 * ((edgeCounts G).x22 : ℝ) +
      5 * ((edgeCounts G).x23 : ℝ) + 4 * ((edgeCounts G).x33 : ℝ) := by
    exact_mod_cast hG.six_mul_card_eq
  linarith

/-! ### 2. Upper Bound and Maximality of `aZagrebMaxFamily` for `n ≥ 10` -/

private lemma rrRandic_gain_le_of_meetsHansen {n m : ℕ} {x : EdgeCounts}
    (hn10 : 10 ≤ n) (hM : MeetsHansenConditions n m x) :
    (1 / 2 : ℝ) * (x.x12 : ℝ) - (3 / 2 - Real.sqrt 2) * (x.x23 : ℝ) ≤
      (Real.sqrt 2 - 1) * (((3 * n - 2 * m) / 3 : ℕ) : ℝ) := by
  obtain ⟨n1, n2, n3, hn1, hn2, hn3, hnsum, hmsum, _, _, _, _, _, hc6, _⟩ := hM
  simp only [deltaIndicator_eq_min] at hc6
  have hlo := sqrt_two_gt_five_fourths
  have hhi := sqrt_two_lt_three_halves
  by_cases hn3z : n3 = 0
  · have hx23 : x.x23 = 0 := by omega
    by_cases hx12z : x.x12 = 0
    · rw [hx12z, hx23]
      simp only [Nat.cast_zero, mul_zero, sub_self]
      exact mul_nonneg (by linarith) (Nat.cast_nonneg _)
    · have hx12_eq : x.x12 = 2 := by omega
      have hdiv : 4 ≤ (3 * n - 2 * m) / 3 := by omega
      have hdivR : (4 : ℝ) ≤ (((3 * n - 2 * m) / 3 : ℕ) : ℝ) := by exact_mod_cast hdiv
      have hmul := mul_le_mul_of_nonneg_left hdivR (show (0 : ℝ) ≤ Real.sqrt 2 - 1 by linarith)
      rw [hx12_eq, hx23]
      push_cast
      linarith
  · have hx12_le_x23 : x.x12 ≤ x.x23 := by omega
    have hx12_le_div : x.x12 ≤ (3 * n - 2 * m) / 3 := by omega
    have hx12_le_x23R : (x.x12 : ℝ) ≤ (x.x23 : ℝ) := by exact_mod_cast hx12_le_x23
    have hx12_le_divR : (x.x12 : ℝ) ≤ (((3 * n - 2 * m) / 3 : ℕ) : ℝ) := by
      exact_mod_cast hx12_le_div
    have h1 := mul_le_mul_of_nonneg_left hx12_le_x23R
      (show (0 : ℝ) ≤ 3 / 2 - Real.sqrt 2 by linarith)
    have h2 := mul_le_mul_of_nonneg_left hx12_le_divR
      (show (0 : ℝ) ≤ Real.sqrt 2 - 1 by linarith)
    linarith

private lemma maximizes_rrRandicIndex_of_x12_x23_eq {V : Type*} [Fintype V]
    (hn10 : 10 ≤ Fintype.card V) {G : SimpleGraph V} (hG : IsChemicalGraph G)
    (hx12 : (edgeCounts G).x12 = (3 * Fintype.card V - 2 * G.edgeSet.ncard) / 3)
    (hx23 : (edgeCounts G).x23 = (3 * Fintype.card V - 2 * G.edgeSet.ncard) / 3) :
    Maximizes rrRandicIndex G := by
  refine ⟨hG, fun H hH hmH ↦ ?_⟩
  rw [rrRandicIndex_evalGraph_eq hH, rrRandicIndex_evalGraph_eq hG, hmH, hx12, hx23]
  have hbound := rrRandic_gain_le_of_meetsHansen hn10 (hmH ▸ hH.meetsHansenConditions)
  linarith

private lemma aZagrebMaxCounts_toIntVec_of_ten_le {n m : ℕ} {x : EdgeCounts}
    (hn10 : 10 ≤ n) (hx : InAZagrebMaxCounts n m x) :
    x.toIntVec = ⟨(3 * (n : ℤ) - 2 * (m : ℤ)) / 3, 0, ((m % 3 : ℕ) : ℤ),
      (3 * (n : ℤ) - 2 * (m : ℤ)) / 3, (7 * (m : ℤ) - 6 * (n : ℤ)) / 3⟩ := by
  rw [inAZagrebMaxCounts_iff_int] at hx
  split_ifs at hx with h1 h2 h3 h4
  · omega
  · omega
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h3; omega
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h4; omega
  · exact hx

/-- Every chemical graph of order `n ≥ 10` in `aZagrebMaxFamily V` maximizes `rrRandicIndex`. -/
theorem maximizes_rrRandicIndex_of_mem_aZagrebMaxFamily {V : Type*} [Fintype V]
    (hn10 : 10 ≤ Fintype.card V) {G : SimpleGraph V} (hG : G ∈ aZagrebMaxFamily V) :
    Maximizes rrRandicIndex G := by
  rw [mem_aZagrebMaxFamily_iff] at hG
  obtain ⟨hGchem, hGaZ⟩ := hG
  have hvec := aZagrebMaxCounts_toIntVec_of_ten_le hn10 hGaZ
  have h2m : 2 * G.edgeSet.ncard + 3 ≤ 3 * Fintype.card V :=
    ((isChemicalGraph_iff_nat G).mp hGchem).2.2.1
  have hx12Z : ((edgeCounts G).x12 : ℤ) =
      (3 * (Fintype.card V : ℤ) - 2 * (G.edgeSet.ncard : ℤ)) / 3 :=
    congrArg IntEdgeVec.a12 hvec
  have hx23Z : ((edgeCounts G).x23 : ℤ) =
      (3 * (Fintype.card V : ℤ) - 2 * (G.edgeSet.ncard : ℤ)) / 3 :=
    congrArg IntEdgeVec.a23 hvec
  exact maximizes_rrRandicIndex_of_x12_x23_eq hn10 hGchem (by omega) (by omega)

/-! ### 3. Minimality of `familyF10` -/

private lemma rrRandic_lower_mod_case {n m x23G : ℕ} {xH : EdgeCounts} {c : ℤ}
    (hc_bound : c = 0 ∨ c = 2 ∨ c = 4)
    (hG : 3 * (x23G : ℤ) = 8 * (m : ℤ) - 6 * (n : ℤ) - c)
    (hH3 : 3 * (xH.x23 : ℤ) =
      8 * (m : ℤ) - 6 * (n : ℤ) + (xH.x12 : ℤ) - 2 * (xH.x22 : ℤ) - 4 * (xH.x33 : ℤ))
    (hzero : xH.x12 = 0 → c ≤ 2 * (xH.x22 : ℤ) + 4 * (xH.x33 : ℤ)) :
    (3 / 2 - Real.sqrt 2) * (xH.x23 : ℝ) - (1 / 2 : ℝ) * (xH.x12 : ℝ) ≤
      (3 / 2 - Real.sqrt 2) * (x23G : ℝ) := by
  have hlo := sqrt_two_gt_five_fourths
  have hhi := sqrt_two_lt_three_halves
  by_cases hx12z : xH.x12 = 0
  · have hc_le := hzero hx12z
    have hleZ : (xH.x23 : ℤ) ≤ (x23G : ℤ) := by omega
    have hleR : (xH.x23 : ℝ) ≤ (x23G : ℝ) := by exact_mod_cast hleZ
    have hmul := mul_le_mul_of_nonneg_left hleR (show (0 : ℝ) ≤ 3 / 2 - Real.sqrt 2 by linarith)
    rw [hx12z, Nat.cast_zero, mul_zero, sub_zero]
    exact hmul
  · have hx12_ge1 : (1 : ℝ) ≤ (xH.x12 : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hx12z
    have hleZ : 3 * (xH.x23 : ℤ) ≤ 3 * (x23G : ℤ) + c + (xH.x12 : ℤ) := by omega
    have hleR : 3 * (xH.x23 : ℝ) ≤ 3 * (x23G : ℝ) + (c : ℝ) + (xH.x12 : ℝ) := by
      exact_mod_cast hleZ
    have hmul := mul_le_mul_of_nonneg_left hleR (show (0 : ℝ) ≤ 3 / 2 - Real.sqrt 2 by linarith)
    have hmul2 := mul_le_mul_of_nonneg_left hx12_ge1 (show (0 : ℝ) ≤ Real.sqrt 2 by linarith)
    rcases hc_bound with rfl | rfl | rfl <;> push_cast at hmul <;> linarith

private lemma two_le_of_mod_three_eq_one {n m a b c : ℕ} (hm3 : m % 3 = 1)
    (h : 3 * (a : ℤ) = 8 * (m : ℤ) - 6 * (n : ℤ) + 0 - 2 * (b : ℤ) - 4 * (c : ℤ)) :
    2 ≤ 2 * (b : ℤ) + 4 * (c : ℤ) := by omega

private lemma four_le_of_mod_three_eq_two {n m a b c : ℕ} (hm3 : m % 3 = 2)
    (h : 3 * (a : ℤ) = 8 * (m : ℤ) - 6 * (n : ℤ) + 0 - 2 * (b : ℤ) - 4 * (c : ℤ)) :
    4 ≤ 2 * (b : ℤ) + 4 * (c : ℤ) := by omega

/-- Every chemical graph in `familyF10 V` minimizes `rrRandicIndex`. -/
theorem minimizes_rrRandicIndex_of_mem_familyF10 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G ∈ familyF10 V) : Minimizes rrRandicIndex G := by
  rw [mem_familyF10_iff, inFamilyF10Counts_def] at hG
  obtain ⟨hGchem, hGF10⟩ := hG
  refine ⟨hGchem, fun H hH hmH ↦ ?_⟩
  rw [rrRandicIndex_evalGraph_eq hGchem, rrRandicIndex_evalGraph_eq hH, hmH]
  have hmH_sum : G.edgeSet.ncard = (edgeCounts H).x12 + (edgeCounts H).x13 +
      (edgeCounts H).x22 + (edgeCounts H).x23 + (edgeCounts H).x33 :=
    hmH ▸ hH.ncard_edgeSet_eq_sum
  have h6nH : 6 * Fintype.card V = 9 * (edgeCounts H).x12 + 8 * (edgeCounts H).x13 +
      6 * (edgeCounts H).x22 + 5 * (edgeCounts H).x23 + 4 * (edgeCounts H).x33 :=
    hH.six_mul_card_eq
  have hH3 : 3 * ((edgeCounts H).x23 : ℤ) =
      8 * (G.edgeSet.ncard : ℤ) - 6 * (Fintype.card V : ℤ) + ((edgeCounts H).x12 : ℤ) -
        2 * ((edgeCounts H).x22 : ℤ) - 4 * ((edgeCounts H).x33 : ℤ) := by
    omega
  have hhi := sqrt_two_lt_three_halves
  rcases hGF10 with
      ⟨_, _, hm3, _, hx23G, hx12G, _, _⟩ |
      ⟨_, _, hm3, _, hx23G, hx12G, _, _⟩ |
      ⟨_, _, hm3, _, hx23G, hx12G, _, _⟩ |
      ⟨h56, hvec⟩ | ⟨_, _, hvec⟩
  · have hstep := rrRandic_lower_mod_case (c := 0) (Or.inl rfl)
      (by rw [hx23G, sub_zero]) hH3 (fun _ ↦ by positivity)
    rw [hx12G, Nat.cast_zero, mul_zero]; linarith
  · have hstep := rrRandic_lower_mod_case (c := 2) (Or.inr (Or.inl rfl)) hx23G hH3
      (fun hx0 ↦ two_le_of_mod_three_eq_one hm3 (by rwa [hx0, Nat.cast_zero] at hH3))
    rw [hx12G, Nat.cast_zero, mul_zero]; linarith
  · have hstep := rrRandic_lower_mod_case (c := 4) (Or.inr (Or.inr rfl)) hx23G hH3
      (fun hx0 ↦ four_le_of_mod_three_eq_two hm3 (by rwa [hx0, Nat.cast_zero] at hH3))
    rw [hx12G, Nat.cast_zero, mul_zero]; linarith
  · have hx12G : (edgeCounts G).x12 = 0 := by
      have h12 : ((edgeCounts G).x12 : ℤ) = 0 := congrArg IntEdgeVec.a12 hvec
      omega
    have hx23G : 3 * ((edgeCounts G).x23 : ℤ) =
        8 * (G.edgeSet.ncard : ℤ) - 6 * (Fintype.card V : ℤ) - 2 := by
      have h23 : ((edgeCounts G).x23 : ℤ) = (G.edgeSet.ncard : ℤ) - 1 :=
        congrArg IntEdgeVec.a23 hvec
      omega
    have hm3 : G.edgeSet.ncard % 3 = 1 := by omega
    have hstep := rrRandic_lower_mod_case (c := 2) (Or.inr (Or.inl rfl)) hx23G hH3
      (fun hx0 ↦ two_le_of_mod_three_eq_one hm3 (by rwa [hx0, Nat.cast_zero] at hH3))
    rw [hx12G, Nat.cast_zero, mul_zero]; linarith
  · have hx12G : (edgeCounts G).x12 = 0 := by
      have h12 : ((edgeCounts G).x12 : ℤ) = 0 := congrArg IntEdgeVec.a12 hvec
      omega
    have hx23G : ((edgeCounts G).x23 : ℤ) =
        6 * (Fintype.card V : ℤ) - 4 * (G.edgeSet.ncard : ℤ) :=
      congrArg IntEdgeVec.a23 hvec
    have hleZ : ((edgeCounts H).x23 : ℤ) ≤ ((edgeCounts G).x23 : ℤ) := by omega
    have hleR : ((edgeCounts H).x23 : ℝ) ≤ ((edgeCounts G).x23 : ℝ) := by exact_mod_cast hleZ
    have hmul := mul_le_mul_of_nonneg_left hleR (show (0 : ℝ) ≤ 3 / 2 - Real.sqrt 2 by linarith)
    have hx12_nn : (0 : ℝ) ≤ ((edgeCounts H).x12 : ℝ) := Nat.cast_nonneg _
    rw [hx12G, Nat.cast_zero, mul_zero]
    linarith

/-! ### 4. Strict Containment Witness for `n ≥ 10` -/

private lemma exists_m_mod_three_eq_two (n : ℕ) :
    ∃ m : ℕ, m % 3 = 2 ∧ n ≤ m ∧ m ≤ n + 2 :=
  ⟨if n % 3 = 0 then n + 2 else if n % 3 = 1 then n + 1 else n, by split_ifs <;> omega⟩

private lemma witness_meetsHansen {n m k : ℕ} (hn10 : 10 ≤ n)
    (hm3 : m % 3 = 2) (hmn : n ≤ m ∧ m ≤ n + 2)
    (hk_eq : k = (3 * n - 2 * m) / 3) :
    MeetsHansenConditions n m ⟨k, 1, 0, k, m - 2 * k - 1⟩ := by
  have hk2 : 2 ≤ k ∧ 3 * k = 3 * n - 2 * m - 2 := by omega
  have hn3_div : 3 * ((4 * m - 3 * n + 1) / 3) = 4 * m - 3 * n + 1 := by omega
  have hn3_ge4 : 4 ≤ (4 * m - 3 * n + 1) / 3 := by omega
  refine ⟨k + 1, k, (4 * m - 3 * n + 1) / 3,
    rfl, by dsimp only; omega, by dsimp only; omega,
    by omega, by dsimp only; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h; omega
  · intro h; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    dsimp only; omega
  · rintro ⟨_, h3⟩; omega
  · simp only [deltaIndicator_eq_min]; omega
  · simp only [deltaIndicator_eq_min]; omega
  · simp only [deltaIndicator_eq_min]; omega
  · dsimp only; omega

/-- For every order `n ≥ 10`, there exists a chemical graph maximizing `rrRandicIndex` that lies
in neither `aZagrebMaxFamily V` nor `familyF10 V`. -/
theorem exists_maximizes_rrRandicIndex_not_mem_aZagrebMaxFamily_and_not_mem_familyF10
    {V : Type*} [Fintype V] (hn10 : 10 ≤ Fintype.card V) :
    ∃ G : SimpleGraph V,
      Maximizes rrRandicIndex G ∧ G ∉ aZagrebMaxFamily V ∧ G ∉ familyF10 V := by
  obtain ⟨m, hm3, hmn1, hmn2⟩ := exists_m_mod_three_eq_two (Fintype.card V)
  let k := (3 * Fintype.card V - 2 * m) / 3
  have hk2 : 2 ≤ k := by dsimp only [k]; omega
  have hM : MeetsHansenConditions (Fintype.card V) m ⟨k, 1, 0, k, m - 2 * k - 1⟩ :=
    witness_meetsHansen hn10 hm3 ⟨hmn1, hmn2⟩ rfl
  obtain ⟨G, hGchem, hGm, hGx⟩ :=
    (exists_chemicalGraph_iff_meetsHansenConditions (V := V) (m := m) (by omega) (by omega)
      ⟨k, 1, 0, k, m - 2 * k - 1⟩).mpr hM
  refine ⟨G, ?_, ?_, ?_⟩
  · exact maximizes_rrRandicIndex_of_x12_x23_eq hn10 hGchem
      (by rw [hGx, hGm]) (by rw [hGx, hGm])
  · intro hmem
    rw [mem_aZagrebMaxFamily_iff] at hmem
    have hvec := aZagrebMaxCounts_toIntVec_of_ten_le hn10 hmem.2
    have hx13 : ((edgeCounts G).x13 : ℤ) = 0 := congrArg IntEdgeVec.a13 hvec
    rw [hGx] at hx13
    norm_num at hx13
  · intro hmem
    rw [mem_familyF10_iff, inFamilyF10Counts_def] at hmem
    have hx12_zero : (edgeCounts G).x12 = 0 := by
      rcases hmem.2 with
          ⟨_, _, _, _, _, h, _, _⟩ | ⟨_, _, _, _, _, h, _, _⟩ |
          ⟨_, _, _, _, _, h, _, _⟩ | ⟨_, hvec⟩ | ⟨_, _, hvec⟩
      · exact h
      · exact h
      · exact h
      · have h12 : ((edgeCounts G).x12 : ℤ) = 0 := congrArg IntEdgeVec.a12 hvec; omega
      · have h12 : ((edgeCounts G).x12 : ℤ) = 0 := congrArg IntEdgeVec.a12 hvec; omega
    rw [hGx] at hx12_zero
    dsimp only at hx12_zero
    omega

/-- For every order `n ≥ 10`, the union `aZagrebMaxFamily V ∪ familyF10 V` is strictly contained
in `extremalSet V rrRandicIndex`. -/
theorem aZagrebMaxFamily_union_familyF10_ssubset_extremalSet_rrRandicIndex
    {V : Type*} [Fintype V] (hn10 : 10 ≤ Fintype.card V) :
    aZagrebMaxFamily V ∪ familyF10 V ⊂ extremalSet V rrRandicIndex := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · rintro G (hG | hG)
    · exact Or.inl (maximizes_rrRandicIndex_of_mem_aZagrebMaxFamily hn10 hG)
    · exact Or.inr ((maximizes_compl_iff_minimizes rrRandicIndex G).mpr
        (minimizes_rrRandicIndex_of_mem_familyF10 hG))
  · intro heq
    obtain ⟨G, hmax, hnot1, hnot2⟩ :=
      exists_maximizes_rrRandicIndex_not_mem_aZagrebMaxFamily_and_not_mem_familyF10 (V := V) hn10
    have hmem : G ∈ aZagrebMaxFamily V ∪ familyF10 V := heq ▸ Or.inl hmax
    exact hmem.elim hnot1 hnot2

end Papers.arxiv_2501_02246
