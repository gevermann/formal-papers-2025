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

public import Papers.arxiv_2501_02246.DegreeTwoSwitching
public import Papers.arxiv_2501_02246.FamilyRealizability
public import Papers.arxiv_2501_02246.Indices

/-!
# Extremal Chemical Graph Characterizations for Families `F₁`–`F₅` (29 Indices)

Complete characterizations of the chemical graphs maximizing, minimizing, and extremal for 29 of
the 33 degree-based topological indices via `F₁`–`F₅`, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2501_02246.maximizes_iff_of_forward`,
  `Papers.arxiv_2501_02246.extremalSet_eq_union`.
- `Papers.arxiv_2501_02246.maximizes_iff_mem_familyF1`, `maximizes_iff_mem_familyF2`,
  `maximizes_iff_mem_familyF3`, `maximizes_iff_mem_familyF4`,
  `maximizes_iff_mem_familyF1_union_familyF3`, `maximizes_iff_mem_familyF5`.
- Individual `<index>_extremal`, `extremalSet_<index>`, and bundled theorems
  `extremal_familyF1_union_familyF2_indices` (13 indices),
  `extremal_familyF3_union_familyF4_indices` (10 indices), and
  `extremal_familyF1_union_familyF3_union_familyF5_indices` (6 indices).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2501.02246v1`), Section 5.1:
Theorems 5, 6, 8, 9,
11, 12, and Corollaries 7,
10, 13.

## Formalization Notes

None (the Case 3 parity completion in `\label{thm_F13}` handles odd `x₁₂` after `(A₂, ⌊x₁₂/2⌋)`
via `F₃` when `x'₂₃ = 1` and `(A₁, 1)` into `F₁` when `x'₂₃ ≥ 3`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2501_02246

/-! ### 1. Shared Backward-Direction, Union, and Transform Helpers -/

/-- Lifts a forward characterization `Maximizes f H → H ∈ S` to `↔` when `S` consists of
chemical graphs and `f.evalGraph` depends on members of `S` only through their size. -/
theorem maximizes_iff_of_forward {V : Type*} [Fintype V] {f : TopologicalIndex}
    {S : Set (SimpleGraph V)} (hS_chem : ∀ G ∈ S, IsChemicalGraph G)
    (hfwd : ∀ H : SimpleGraph V, Maximizes f H → H ∈ S)
    (hconst : ∀ H₁ ∈ S, ∀ H₂ ∈ S,
      H₁.edgeSet.ncard = H₂.edgeSet.ncard → f.evalGraph H₁ = f.evalGraph H₂)
    (G : SimpleGraph V) : Maximizes f G ↔ G ∈ S := by
  classical
  refine ⟨hfwd G, fun hGS ↦ ?_⟩
  have hG_chem := hS_chem G hGS
  let F : Finset (SimpleGraph V) := (Set.toFinite
    {H : SimpleGraph V | IsChemicalGraph H ∧ H.edgeSet.ncard = G.edgeSet.ncard}).toFinset
  obtain ⟨G₀, hG₀_mem, hG₀_max⟩ :=
    Finset.exists_max_image F f.evalGraph ⟨G, (Set.Finite.mem_toFinset _).mpr ⟨hG_chem, rfl⟩⟩
  obtain ⟨hG₀_chem, hG₀_size⟩ := (Set.Finite.mem_toFinset _).mp hG₀_mem
  have hmax₀ : Maximizes f G₀ := (maximizes_def f G₀).mpr ⟨hG₀_chem, fun H hH hmH ↦
    hG₀_max H ((Set.Finite.mem_toFinset _).mpr ⟨hH, hmH.trans hG₀_size⟩)⟩
  refine (maximizes_def f G).mpr ⟨hG_chem, fun H hH hmH ↦ ?_⟩
  rw [← hconst G₀ (hfwd G₀ hmax₀) G hGS hG₀_size]
  exact hG₀_max H ((Set.Finite.mem_toFinset _).mpr ⟨hH, hmH⟩)

/-- Expresses `extremalSet V f` as `A ∪ B` from characterizations of `Maximizes f` and
`Maximizes f.compl`. -/
theorem extremalSet_eq_union {V : Type*} [Fintype V] {f : TopologicalIndex}
    {A B : Set (SimpleGraph V)} (hmax : ∀ G, Maximizes f G ↔ G ∈ A)
    (hmin : ∀ G, Maximizes f.compl G ↔ G ∈ B) : extremalSet V f = A ∪ B := by
  ext G; simp only [mem_extremalSet_iff, isExtremal_def, Set.mem_union, hmax G, hmin G]

private lemma evalCounts_ak {f : TopologicalIndex} (A : IntEdgeVec) (k : ℕ) {x y : EdgeCounts}
    (h : y.toIntVec = akTransform A k x.toIntVec) :
    f.evalCounts y = f.evalCounts x + (k : ℝ) * f.evalInt A := by
  rw [← TopologicalIndex.evalInt_toIntVec f y, h, TopologicalIndex.evalInt_akTransform,
    TopologicalIndex.evalInt_toIntVec]
  push_cast; ring

private lemma contradiction_of_akTransform {V : Type*} [Fintype V] {f : TopologicalIndex}
    {H G' : SimpleGraph V} (hH_opt : ∀ G₁ : SimpleGraph V, IsChemicalGraph G₁ →
      G₁.edgeSet.ncard = H.edgeSet.ncard → f.evalGraph G₁ ≤ f.evalGraph H)
    (hG'_chem : IsChemicalGraph G') (hG'm : G'.edgeSet.ncard = H.edgeSet.ncard)
    (A : IntEdgeVec) (k : ℕ) (hk : 1 ≤ k) (hA : 0 < f.evalInt A)
    (hx' : (edgeCounts G').toIntVec = akTransform A k (edgeCounts H).toIntVec) : False := by
  have hlt : f.evalGraph H < f.evalGraph G' := by
    rw [TopologicalIndex.evalGraph_def, TopologicalIndex.evalGraph_def, evalCounts_ak A k hx']
    exact lt_add_of_pos_right _ (mul_pos (by exact_mod_cast hk) hA)
  exact hlt.not_ge (hH_opt G' hG'_chem hG'm)

private lemma edgeCounts_of_iso_pathGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hn7 : 7 ≤ Fintype.card V) (hiso : Nonempty (G ≃g SimpleGraph.pathGraph (Fintype.card V))) :
    edgeCounts G = ⟨2, 0, G.edgeSet.ncard - 2, 0, 0⟩ := by
  obtain ⟨iso⟩ := hiso
  rw [Iso.edgeCounts_eq iso, edgeCounts_pathGraph (by omega),
    Iso.ncard_edgeSet_eq iso, ncard_edgeSet_pathGraph (by omega)]
  congr 1

private lemma not_iso_pathGraph_of_x22_zero {V : Type*} [Fintype V] {H : SimpleGraph V}
    (hn7 : 7 ≤ Fintype.card V) (hx22 : (edgeCounts H).x22 = 0) :
    ¬ Nonempty (H ≃g SimpleGraph.pathGraph (Fintype.card V)) := fun ⟨iso⟩ ↦ by
  have hcard := (Iso.ncard_edgeSet_eq iso).trans (ncard_edgeSet_pathGraph (by omega))
  have := congrArg EdgeCounts.x22 (edgeCounts_of_iso_pathGraph hn7 ⟨iso⟩)
  dsimp only at this; omega

private lemma pathGraph_or_x12_x13_zero {V : Type*} [Fintype V] {f : TopologicalIndex}
    (hV3 : 0 < f.valV3) (hV4 : 0 < f.valV4) {H : SimpleGraph V} (hmax : Maximizes f H) :
    ((H.edgeSet.ncard : ℤ) = (Fintype.card V : ℤ) - 1 ∧
      (edgeCounts H).toIntVec = ⟨2, 0, (H.edgeSet.ncard : ℤ) - 2, 0, 0⟩) ∨
    (Fintype.card V ≤ H.edgeSet.ncard ∧ (edgeCounts H).x12 = 0 ∧ (edgeCounts H).x13 = 0) := by
  have hn7 := ((maximizes_def f H).mp hmax).1.seven_le_card
  have hx13 := edgeCounts_x13_eq_zero_of_maximizes hV3 hmax
  rcases iso_pathGraph_or_edgeCounts_x12_eq_zero_of_valV4_of_x13_eq_zero hV4 hmax hx13 with
      ⟨_, hiso⟩ | ⟨hnm, hx12⟩
  · refine Or.inl ⟨by omega, ?_⟩
    rw [edgeCounts_of_iso_pathGraph hn7 hiso, EdgeCounts.toIntVec_def]; ext <;> dsimp only <;> omega
  · exact Or.inr ⟨hnm, hx12, hx13⟩

private lemma x33_le_one_of_ncard_eq_add_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsChemicalGraph G) (hx12 : (edgeCounts G).x12 = 0) (hx13 : (edgeCounts G).x13 = 0)
    (hm : G.edgeSet.ncard = Fintype.card V + 1) : (edgeCounts G).x33 ≤ 1 := by
  obtain ⟨n1, n2, n3, _, _, _, _, _, hc1, _⟩ := hG.meetsHansenConditions
  have hn3_eq : n3 = 2 := by omega
  have hle := hc1 (by simp [hn3_eq]); rw [hn3_eq] at hle; omega

private lemma two_le_x23_of_add_one_lt {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsChemicalGraph G) (hx12 : (edgeCounts G).x12 = 0) (hx13 : (edgeCounts G).x13 = 0)
    (hgt : Fintype.card V + 1 < G.edgeSet.ncard) : 2 ≤ (edgeCounts G).x23 := by
  obtain ⟨n1, n2, n3, _, _, _, _, _, _, _, _, hc4, _⟩ := hG.meetsHansenConditions
  have hm2 : 2 * G.edgeSet.ncard + 3 ≤ 3 * Fintype.card V :=
    ((isChemicalGraph_iff_nat G).mp hG).2.2.1
  simp only [deltaIndicator_eq_min] at hc4; omega

private lemma exists_familyF1_ge_of_x12_x22_zero {V : Type*} [Fintype V] {f : TopologicalIndex}
    (hV5 : 0 < f.valV5) (m : ℕ) (hn7 : 7 ≤ Fintype.card V)
    (hm1 : Fintype.card V - 1 ≤ m) (hm2 : 2 * m + 3 ≤ 3 * Fintype.card V)
    (x : EdgeCounts) (hx12 : x.x12 = 0) (hx22 : x.x22 = 0) (heven : Even x.x23)
    (h6 : 6 * Fintype.card V = 8 * x.x13 + 5 * x.x23 + 4 * x.x33)
    (hm : m = x.x13 + x.x23 + x.x33) :
    InFamilyF1Counts (Fintype.card V) m x ∨
      ∃ G' : SimpleGraph V, G' ∈ familyF1 V ∧ G'.edgeSet.ncard = m ∧
        f.evalCounts x < f.evalGraph G' := by
  obtain ⟨t, ht⟩ := heven
  have mk_F1 : ∀ y : EdgeCounts, y.x12 = 0 → y.x22 = 0 → y.x23 ≤ 2 → Even y.x23 →
      6 * Fintype.card V = 8 * y.x13 + 5 * y.x23 + 4 * y.x33 →
      m = y.x13 + y.x23 + y.x33 → InFamilyF1Counts (Fintype.card V) m y := by
    intro y hy12 hy22 hy23 ⟨u, hu⟩ hy6 hym; rw [inFamilyF1Counts_def]
    split_ifs with h <;>
      [obtain ⟨r, hr⟩ := h; obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp h] <;>
      exact ⟨by omega, by omega, hy12, hy22, by omega⟩
  by_cases h23 : x.x23 ≤ 2
  · exact Or.inl (mk_F1 x hx12 hx22 h23 ⟨t, ht⟩ h6 hm)
  · right; set k : ℕ := x.x23 / 4; have hk_pos : 1 ≤ k := by omega
    let x' : EdgeCounts := ⟨0, x.x13 + k, 0, x.x23 - 4 * k, x.x33 + 3 * k⟩
    have hx'vec : x'.toIntVec = akTransform ⟨0, 1, 0, -4, 3⟩ k x.toIntVec := by
      simp only [x', EdgeCounts.toIntVec_def, akTransform_def]; ext <;> dsimp only <;> omega
    have hx' : InFamilyF1Counts (Fintype.card V) m x' :=
      mk_F1 x' rfl rfl (by dsimp [x']; omega) ⟨t - 2 * k, by dsimp [x']; omega⟩
        (by dsimp [x']; omega) (by dsimp [x']; omega)
    obtain ⟨G', hG', hG'm, hG'x⟩ := exists_inFamilyF1_of_inFamilyF1Counts hn7 hm1 hm2 hx'
    refine ⟨G', hG', hG'm, ?_⟩
    have hA : f.evalInt ⟨0, 1, 0, -4, 3⟩ = f.valV5 := by
      rw [TopologicalIndex.evalInt_mk, TopologicalIndex.valV5_def]; push_cast; ring
    rw [TopologicalIndex.evalGraph_def, hG'x, evalCounts_ak ⟨0, 1, 0, -4, 3⟩ k hx'vec, hA]
    exact lt_add_of_pos_right _ (mul_pos (by exact_mod_cast hk_pos : (0 : ℝ) < k) hV5)

private lemma evalGraph_familyF1_or_F3_eq {V : Type*} [Fintype V] {f : TopologicalIndex}
    (hV7 : f.valV7 = 0) {H : SimpleGraph V} (hH : H ∈ familyF1 V ∪ familyF3 V) :
    2 * f.evalGraph H =
      if Even (Fintype.card V) then
        f.c13 * (3 * (Fintype.card V : ℝ) - 2 * (H.edgeSet.ncard : ℝ)) +
          f.c33 * (4 * (H.edgeSet.ncard : ℝ) - 3 * (Fintype.card V : ℝ))
      else
        f.c13 * (3 * (Fintype.card V : ℝ) - 2 * (H.edgeSet.ncard : ℝ) - 1) + 4 * f.c23 +
          f.c33 * (4 * (H.edgeSet.ncard : ℝ) - 3 * (Fintype.card V : ℝ) - 3) := by
  rw [TopologicalIndex.evalGraph_def, TopologicalIndex.evalCounts_def]
  rw [TopologicalIndex.valV7_def] at hV7
  rcases hH with h1 | h3 <;>
    [ (have hc := ((mem_familyF1_iff H).mp h1).2; rw [inFamilyF1Counts_def] at hc);
      (have hc := ((mem_familyF3_iff H).mp h3).2; rw [inFamilyF3Counts_def] at hc) ] <;>
    split_ifs at hc ⊢ <;>
    (rcases hc with ⟨h13, h33, h12, h22, h23⟩
     rify at h13 h33; rw [h12, h22, h23]; push_cast
     first | linear_combination f.c13 * h13 + f.c33 * h33
           | linear_combination 2 * hV7 + f.c13 * h13 + f.c33 * h33)

/-! ### 2. Main Family Characterizations (`F₁`–`F₅` and `F₁ ∪ F₃`) -/

/-- A chemical graph maximizes `f` whenever `0 < f.valV1`, `0 < f.valV2`, and `0 < f.valV5`
if and only if it belongs to `familyF1 V`. -/
theorem maximizes_iff_mem_familyF1 {V : Type*} [Fintype V] {f : TopologicalIndex}
    (hV1 : 0 < f.valV1) (hV2 : 0 < f.valV2) (hV5 : 0 < f.valV5) (G : SimpleGraph V) :
    Maximizes f G ↔ G ∈ familyF1 V := by
  refine maximizes_iff_of_forward (fun H hH ↦ ((mem_familyF1_iff H).mp hH).1) (fun H hmax ↦ ?_)
    (fun H₁ hH₁ H₂ hH₂ hm ↦ ?_) G
  · obtain ⟨hH_chem, _⟩ := (maximizes_def f H).mp hmax
    obtain ⟨hx12, hx22⟩ := edgeCounts_x12_eq_zero_and_x22_eq_zero_of_maximizes hV1 hV2 hmax
    have hev : Even (edgeCounts H).x23 := by
      have := hH_chem.even_x12_add_x23; rwa [hx12, zero_add] at this
    have hm1 := hH_chem.card_le_ncard_edgeSet_add_one
    have hm2 := ((isChemicalGraph_iff_nat H).mp hH_chem).2.2.1
    have h6 := hH_chem.six_mul_card_eq; have hsum := hH_chem.ncard_edgeSet_eq_sum
    rw [hx12, hx22] at h6 hsum
    rcases exists_familyF1_ge_of_x12_x22_zero hV5 H.edgeSet.ncard hH_chem.seven_le_card
        (by omega) hm2 (edgeCounts H) hx12 hx22 hev (by omega) (by omega) with
        hF1 | ⟨G', hG', hG'm, hlt⟩
    · exact (mem_familyF1_iff H).mpr ⟨hH_chem, hF1⟩
    · have hle := hmax.2 G' ((mem_familyF1_iff G').mp hG').1 hG'm
      rw [← TopologicalIndex.evalGraph_def] at hlt; exact absurd hle hlt.not_ge
  · have hc1 := ((mem_familyF1_iff H₁).mp hH₁).2; have hc2 := ((mem_familyF1_iff H₂).mp hH₂).2
    rw [inFamilyF1Counts_def] at hc1 hc2
    have hec : edgeCounts H₁ = edgeCounts H₂ := by split_ifs at hc1 hc2 <;> (ext <;> omega)
    simp only [TopologicalIndex.evalGraph_def, hec]

/-- A chemical graph maximizes `f` whenever `0 < f.valV3`, `0 < f.valV4`, and `0 < f.valV6`
if and only if it belongs to `familyF2 V`. -/
theorem maximizes_iff_mem_familyF2 {V : Type*} [Fintype V] {f : TopologicalIndex}
    (hV3 : 0 < f.valV3) (hV4 : 0 < f.valV4) (hV6 : 0 < f.valV6) (G : SimpleGraph V) :
    Maximizes f G ↔ G ∈ familyF2 V := by
  refine maximizes_iff_of_forward (fun H hH ↦ ((mem_familyF2_iff H).mp hH).1) (fun H hmax ↦ ?_)
    (fun H₁ hH₁ H₂ hH₂ hm ↦ ?_) G
  · obtain ⟨hH_chem, hH_opt⟩ := (maximizes_def f H).mp hmax
    have hn7 := hH_chem.seven_le_card
    rcases pathGraph_or_x12_x13_zero hV3 hV4 hmax with hpath | ⟨hnm, hx12, hx13⟩
    · exact (mem_familyF2_iff H).mpr ⟨hH_chem, Or.inl hpath⟩
    · rcases hx : edgeCounts H with ⟨x12, x13, x22, x23, x33⟩
      have hm2 := ((isChemicalGraph_iff_nat H).mp hH_chem).2.2.1
      have h6 := hH_chem.six_mul_card_eq; have hsum := hH_chem.ncard_edgeSet_eq_sum
      have hev : Even (edgeCounts H).x23 := by
        have := hH_chem.even_x12_add_x23; rwa [hx12, zero_add] at this
      have hA : 0 < f.evalInt ⟨0, 0, 1, -2, 1⟩ := by
        rw [TopologicalIndex.evalInt_mk]
        rw [TopologicalIndex.valV6_def] at hV6; push_cast; linarith
      have hcontra : ∀ (x' : EdgeCounts) (k : ℕ), 1 ≤ k →
          InFamilyF2Counts (Fintype.card V) H.edgeSet.ncard x' →
          x'.toIntVec = akTransform ⟨0, 0, 1, -2, 1⟩ k (edgeCounts H).toIntVec → False := by
        intro x' k hk hx' hvec
        obtain ⟨G', hG', hG'm, hG'x⟩ := exists_inFamilyF2_of_inFamilyF2Counts hn7 (by omega) hm2 hx'
        exact contradiction_of_akTransform hH_opt ((mem_familyF2_iff G').mp hG').1 hG'm
          ⟨0, 0, 1, -2, 1⟩ k hk hA (by rw [hG'x]; exact hvec)
      by_cases hm0 : H.edgeSet.ncard = Fintype.card V
      · rw [hx] at hx12 hx13 h6 hsum; dsimp only at hx12 hx13 h6 hsum
        refine (mem_familyF2_iff H).mpr ⟨hH_chem, Or.inr (Or.inl ⟨hm0, ?_⟩)⟩
        rw [hx, EdgeCounts.toIntVec_def]; ext <;> dsimp only <;> omega
      · by_cases hm1 : H.edgeSet.ncard = Fintype.card V + 1
        · have hx33 := x33_le_one_of_ncard_eq_add_one hH_chem hx12 hx13 hm1
          rw [hx] at hx12 hx13 hx33 h6 hsum; dsimp only at hx12 hx13 hx33 h6 hsum
          rcases Nat.eq_zero_or_pos x33 with hx33_0 | hx33_pos
          · exfalso; refine hcontra ⟨0, 0, H.edgeSet.ncard - 5, 4, 1⟩ 1 le_rfl
              (Or.inr <| Or.inr <| Or.inl ⟨hm1, ?_⟩) ?_ <;>
              ((try rw [hx]); simp only [EdgeCounts.toIntVec_def, akTransform_def]
               ext <;> dsimp only <;> omega)
          · refine (mem_familyF2_iff H).mpr ⟨hH_chem, Or.inr (Or.inr (Or.inl ⟨hm1, ?_⟩))⟩
            rw [hx, EdgeCounts.toIntVec_def]; ext <;> dsimp only <;> omega
        · have hgt : Fintype.card V + 1 < H.edgeSet.ncard := by omega
          have hx23_ge := two_le_x23_of_add_one_lt hH_chem hx12 hx13 hgt
          rw [hx] at hx12 hx13 hev hx23_ge h6 hsum; dsimp only at hx12 hx13 hev hx23_ge h6 hsum
          obtain ⟨t, ht⟩ := hev
          by_cases hx23_eq : x23 = 2
          · refine (mem_familyF2_iff H).mpr ⟨hH_chem, Or.inr (Or.inr (Or.inr ⟨hgt, hm2, ?_⟩))⟩
            rw [hx, EdgeCounts.toIntVec_def]; ext <;> dsimp only <;> omega
          · exfalso; refine hcontra ⟨0, 0, 3 * Fintype.card V - 2 * H.edgeSet.ncard - 1, 2,
              3 * H.edgeSet.ncard - 3 * Fintype.card V - 1⟩ ((x23 - 2) / 2) (by omega)
              (Or.inr <| Or.inr <| Or.inr ⟨hgt, hm2, ?_⟩) ?_ <;>
              ((try rw [hx]); simp only [EdgeCounts.toIntVec_def, akTransform_def]
               ext <;> dsimp only <;> omega)
  · have hn7 := ((mem_familyF2_iff H₁).mp hH₁).1.seven_le_card
    have hc1 := ((mem_familyF2_iff H₁).mp hH₁).2; have hc2 := ((mem_familyF2_iff H₂).mp hH₂).2
    rw [inFamilyF2Counts_def] at hc1 hc2
    have hvec : (edgeCounts H₁).toIntVec = (edgeCounts H₂).toIntVec := by
      rcases hc1 with ⟨_, e1⟩ | ⟨_, e1⟩ | ⟨_, e1⟩ | ⟨_, _, e1⟩ <;>
        rcases hc2 with ⟨_, e2⟩ | ⟨_, e2⟩ | ⟨_, e2⟩ | ⟨_, _, e2⟩ <;>
        first | (exfalso; omega) | rw [e1, e2, hm]
    rw [TopologicalIndex.evalGraph_def, TopologicalIndex.evalGraph_def,
      EdgeCounts.toIntVec_inj.mp hvec]

/-- A chemical graph maximizes `f` whenever `0 < f.valV1`, `0 < f.valV6`, `0 < f.valV7`, and
`0 < f.valV8` if and only if it belongs to `familyF3 V`. -/
theorem maximizes_iff_mem_familyF3 {V : Type*} [Fintype V] {f : TopologicalIndex}
    (hV1 : 0 < f.valV1) (hV6 : 0 < f.valV6) (hV7 : 0 < f.valV7) (hV8 : 0 < f.valV8)
    (G : SimpleGraph V) : Maximizes f G ↔ G ∈ familyF3 V := by
  classical
  refine maximizes_iff_of_forward (fun H hH ↦ ((mem_familyF3_iff H).mp hH).1) (fun H hmax ↦ ?_)
    (fun H₁ hH₁ H₂ hH₂ hm ↦ ?_) G
  · obtain ⟨hH_chem, hH_opt⟩ := (maximizes_def f H).mp hmax
    have hx22 := edgeCounts_x22_eq_zero_of_maximizes hV1 hmax
    have hn2_le := degreeCount_two_le_one_of_maximizes_of_valV1_valV6_valV7_valV8
      hV1 hV6 hV7 hV8 hmax
    have h2n2 := hH_chem.two_mul_degreeCount_two_eq
    have hn7 := hH_chem.seven_le_card; have hm1 := hH_chem.card_le_ncard_edgeSet_add_one
    have hm2 := ((isChemicalGraph_iff_nat H).mp hH_chem).2.2.1
    have h6 := hH_chem.six_mul_card_eq; have hsum := hH_chem.ncard_edgeSet_eq_sum
    have hx12_le := hH_chem.x12_le_x23_of_not_iso_pathGraph (not_iso_pathGraph_of_x22_zero hn7 hx22)
    rcases hx : edgeCounts H with ⟨x12, x13, x22, x23, x33⟩
    rw [hx] at hx22 h2n2 h6 hsum hx12_le; dsimp only at hx22 h2n2 h6 hsum hx12_le
    rcases (by omega : (x12 = 0 ∧ x23 = 0) ∨ (x12 = 1 ∧ x23 = 1) ∨ (x12 = 0 ∧ x23 = 2)) with
        ⟨hx12, hx23⟩ | ⟨hx12, hx23⟩ | ⟨hx12, hx23⟩
    · refine (mem_familyF3_iff H).mpr ⟨hH_chem, ?_⟩
      rw [inFamilyF3Counts_def, hx]; dsimp only; split_ifs with hev
      · exact ⟨by omega, by omega, hx12, hx22, hx23⟩
      · obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp hev; omega
    · refine (mem_familyF3_iff H).mpr ⟨hH_chem, ?_⟩
      rw [inFamilyF3Counts_def, hx]; dsimp only; split_ifs with hev
      · obtain ⟨r, hr⟩ := hev; omega
      · exact ⟨by omega, by omega, hx12, hx22, hx23⟩
    · have hodd : ¬ Even (Fintype.card V) := by rintro ⟨r, hr⟩; omega
      let x' : EdgeCounts := ⟨1, x13 - 1, 0, 1, x33 + 1⟩
      have hx' : InFamilyF3Counts (Fintype.card V) H.edgeSet.ncard x' := by
        rw [inFamilyF3Counts_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hodd)]
        exact ⟨by dsimp [x']; omega, by dsimp [x']; omega, rfl, rfl, rfl⟩
      obtain ⟨G', hG', hG'm, hG'x⟩ := exists_inFamilyF3_of_inFamilyF3Counts hn7 (by omega) hm2 hx'
      have hA : 0 < f.evalInt ⟨1, -1, 0, -1, 1⟩ := by
        rw [TopologicalIndex.evalInt_mk]
        rw [TopologicalIndex.valV7_def] at hV7; push_cast; linarith
      exact False.elim <| contradiction_of_akTransform hH_opt ((mem_familyF3_iff G').mp hG').1 hG'm
        ⟨1, -1, 0, -1, 1⟩ 1 le_rfl hA <| by
          rw [hG'x, hx]; simp only [x', EdgeCounts.toIntVec_def, akTransform_def]
          ext <;> dsimp only <;> omega
  · have hc1 := ((mem_familyF3_iff H₁).mp hH₁).2; have hc2 := ((mem_familyF3_iff H₂).mp hH₂).2
    rw [inFamilyF3Counts_def] at hc1 hc2
    have hec : edgeCounts H₁ = edgeCounts H₂ := by split_ifs at hc1 hc2 <;> (ext <;> omega)
    simp only [TopologicalIndex.evalGraph_def, hec]

/-- A chemical graph maximizes `f` whenever `0 < f.valV3`, `0 < f.valV4`, and `f.valV6 < 0`
if and only if it belongs to `familyF4 V`. -/
theorem maximizes_iff_mem_familyF4 {V : Type*} [Fintype V] {f : TopologicalIndex}
    (hV3 : 0 < f.valV3) (hV4 : 0 < f.valV4) (hV6 : f.valV6 < 0) (G : SimpleGraph V) :
    Maximizes f G ↔ G ∈ familyF4 V := by
  refine maximizes_iff_of_forward (fun H hH ↦ ((mem_familyF4_iff H).mp hH).1) (fun H hmax ↦ ?_)
    (fun H₁ hH₁ H₂ hH₂ hm ↦ ?_) G
  · obtain ⟨hH_chem, hH_opt⟩ := (maximizes_def f H).mp hmax
    have hn7 := hH_chem.seven_le_card
    rcases pathGraph_or_x12_x13_zero hV3 hV4 hmax with hpath | ⟨hnm, hx12, hx13⟩
    · exact (mem_familyF4_iff H).mpr ⟨hH_chem, Or.inl hpath⟩
    · rcases hx : edgeCounts H with ⟨x12, x13, x22, x23, x33⟩
      have hm2 := ((isChemicalGraph_iff_nat H).mp hH_chem).2.2.1
      have h6 := hH_chem.six_mul_card_eq; have hsum := hH_chem.ncard_edgeSet_eq_sum
      rw [hx] at hx12 hx13 h6 hsum; dsimp only at hx12 hx13 h6 hsum
      have hA : 0 < f.evalInt ⟨0, 0, -1, 2, -1⟩ := by
        rw [TopologicalIndex.evalInt_mk]
        rw [TopologicalIndex.valV6_def] at hV6; push_cast; linarith
      have hcontra : ∀ (x' : EdgeCounts) (k : ℕ), 1 ≤ k →
          InFamilyF4Counts (Fintype.card V) H.edgeSet.ncard x' →
          x'.toIntVec = akTransform ⟨0, 0, -1, 2, -1⟩ k (edgeCounts H).toIntVec → False := by
        intro x' k hk hx' hvec
        obtain ⟨G', hG', hG'm, hG'x⟩ := exists_inFamilyF4_of_inFamilyF4Counts hn7 (by omega) hm2 hx'
        exact contradiction_of_akTransform hH_opt ((mem_familyF4_iff G').mp hG').1 hG'm
          ⟨0, 0, -1, 2, -1⟩ k hk hA (by rw [hG'x]; exact hvec)
      by_cases h56 : 5 * H.edgeSet.ncard < 6 * Fintype.card V
      · by_cases hx33 : x33 = 0
        · refine (mem_familyF4_iff H).mpr ⟨hH_chem, Or.inr (Or.inl ⟨hnm, h56, ?_⟩)⟩
          rw [hx, EdgeCounts.toIntVec_def]; ext <;> dsimp only <;> omega
        · exfalso; refine hcontra ⟨0, 0, 6 * Fintype.card V - 5 * H.edgeSet.ncard,
              6 * H.edgeSet.ncard - 6 * Fintype.card V, 0⟩ x33 (Nat.pos_of_ne_zero hx33)
            (Or.inr <| Or.inl ⟨hnm, h56, ?_⟩) ?_ <;>
            ((try rw [hx]); simp only [EdgeCounts.toIntVec_def, akTransform_def]
             ext <;> dsimp only <;> omega)
      · by_cases hx22 : x22 = 0
        · refine (mem_familyF4_iff H).mpr ⟨hH_chem, Or.inr (Or.inr ⟨by omega, hm2, ?_⟩)⟩
          rw [hx, EdgeCounts.toIntVec_def]; ext <;> dsimp only <;> omega
        · exfalso; refine hcontra ⟨0, 0, 0, 6 * Fintype.card V - 4 * H.edgeSet.ncard,
              5 * H.edgeSet.ncard - 6 * Fintype.card V⟩ x22 (Nat.pos_of_ne_zero hx22)
            (Or.inr <| Or.inr ⟨by omega, hm2, ?_⟩) ?_ <;>
            ((try rw [hx]); simp only [EdgeCounts.toIntVec_def, akTransform_def]
             ext <;> dsimp only <;> omega)
  · have hn7 := ((mem_familyF4_iff H₁).mp hH₁).1.seven_le_card
    have hc1 := ((mem_familyF4_iff H₁).mp hH₁).2; have hc2 := ((mem_familyF4_iff H₂).mp hH₂).2
    rw [inFamilyF4Counts_def] at hc1 hc2
    have hvec : (edgeCounts H₁).toIntVec = (edgeCounts H₂).toIntVec := by
      rcases hc1 with ⟨_, e1⟩ | ⟨_, _, e1⟩ | ⟨_, _, e1⟩ <;>
        rcases hc2 with ⟨_, e2⟩ | ⟨_, _, e2⟩ | ⟨_, _, e2⟩ <;>
        first | (exfalso; omega) | rw [e1, e2, hm]
    rw [TopologicalIndex.evalGraph_def, TopologicalIndex.evalGraph_def,
      EdgeCounts.toIntVec_inj.mp hvec]

/-- A chemical graph maximizes `f` whenever `0 < f.valV1`, `0 < f.valV5`, and `f.valV7 = 0`
if and only if it belongs to `familyF1 V ∪ familyF3 V`. -/
theorem maximizes_iff_mem_familyF1_union_familyF3 {V : Type*} [Fintype V] {f : TopologicalIndex}
    (hV1 : 0 < f.valV1) (hV5 : 0 < f.valV5) (hV7 : f.valV7 = 0) (G : SimpleGraph V) :
    Maximizes f G ↔ G ∈ familyF1 V ∪ familyF3 V := by
  refine maximizes_iff_of_forward ?_ (fun H hmax ↦ ?_) (fun H₁ hH₁ H₂ hH₂ hm ↦ ?_) G
  · rintro H (hH | hH) <;>
      [exact ((mem_familyF1_iff H).mp hH).1; exact ((mem_familyF3_iff H).mp hH).1]
  · obtain ⟨hH_chem, hH_opt⟩ := (maximizes_def f H).mp hmax
    have hx22 := edgeCounts_x22_eq_zero_of_maximizes hV1 hmax
    have hn7 := hH_chem.seven_le_card; have hm1 := hH_chem.card_le_ncard_edgeSet_add_one
    have hm2 := ((isChemicalGraph_iff_nat H).mp hH_chem).2.2.1
    have h6 := hH_chem.six_mul_card_eq; have hsum := hH_chem.ncard_edgeSet_eq_sum
    have hx12_le := hH_chem.x12_le_x23_of_not_iso_pathGraph (not_iso_pathGraph_of_x22_zero hn7 hx22)
    have hev12_23 := hH_chem.even_x12_add_x23
    rcases hx : edgeCounts H with ⟨x12, x13, x22, x23, x33⟩
    rw [hx] at hx22 h6 hsum hx12_le hev12_23; dsimp only at hx22 h6 hsum hx12_le hev12_23
    have hcontra_F1 : ∀ w : EdgeCounts, f.evalGraph H < f.evalCounts w → w.x12 = 0 → w.x22 = 0 →
        Even w.x23 → 6 * Fintype.card V = 8 * w.x13 + 5 * w.x23 + 4 * w.x33 →
        H.edgeSet.ncard = w.x13 + w.x23 + w.x33 → False := by
      intro w hlt hw12 hw22 hw_ev hw6 hwm
      rcases exists_familyF1_ge_of_x12_x22_zero hV5 H.edgeSet.ncard hn7 (by omega) hm2
          w hw12 hw22 hw_ev hw6 hwm with hw_F1 | ⟨G', hG', hG'm, hG'lt⟩
      · obtain ⟨G', hG', hG'm, hG'x⟩ :=
            exists_inFamilyF1_of_inFamilyF1Counts hn7 (by omega) hm2 hw_F1
        have hle := hH_opt G' ((mem_familyF1_iff G').mp hG').1 hG'm
        rw [TopologicalIndex.evalGraph_def, hG'x] at hle; exact hle.not_gt hlt
      · exact (hH_opt G' ((mem_familyF1_iff G').mp hG').1 hG'm).not_gt (hlt.trans hG'lt)
    set k : ℕ := x12 / 2
    let y : EdgeCounts := ⟨x12 - 2 * k, x13 + 3 * k, 0, x23 - 2 * k, x33 + k⟩
    have hy_vec : y.toIntVec = akTransform ⟨-2, 3, 0, -2, 1⟩ k (edgeCounts H).toIntVec := by
      rw [hx]; simp only [y, EdgeCounts.toIntVec_def, akTransform_def]; ext <;> dsimp only <;> omega
    have hy_eval : f.evalCounts y = f.evalGraph H + (k : ℝ) * f.valV5 := by
      rw [TopologicalIndex.evalGraph_def, evalCounts_ak ⟨-2, 3, 0, -2, 1⟩ k hy_vec,
        TopologicalIndex.evalInt_mk, TopologicalIndex.valV5_def]
      rw [TopologicalIndex.valV7_def] at hV7; push_cast; linear_combination -2 * (k : ℝ) * hV7
    obtain ⟨t, ht⟩ := hev12_23
    rcases (by dsimp only [y]; omega : y.x12 = 0 ∨ y.x12 = 1) with hy0 | hy1
    · dsimp only [y] at hy0
      have hy_ev : Even y.x23 := ⟨t - 2 * k, by dsimp only [y]; omega⟩
      by_cases hk0 : k = 0
      · have hy_eq : edgeCounts H = y := by rw [hx]; ext <;> simp [y, hk0, hx22]
        rcases exists_familyF1_ge_of_x12_x22_zero hV5 H.edgeSet.ncard hn7 (by omega) hm2
            y hy0 rfl hy_ev (by dsimp only [y]; omega) (by dsimp only [y]; omega) with
            hy_F1 | ⟨G', hG', hG'm, hG'lt⟩
        · exact Or.inl ((mem_familyF1_iff H).mpr ⟨hH_chem, hy_eq ▸ hy_F1⟩)
        · have heq : f.evalGraph H = f.evalCounts y := by rw [TopologicalIndex.evalGraph_def, hy_eq]
          exact absurd (heq ▸ hH_opt G' ((mem_familyF1_iff G').mp hG').1 hG'm) hG'lt.not_ge
      · refine False.elim <| hcontra_F1 y ?_ hy0 rfl hy_ev
            (by dsimp only [y]; omega) (by dsimp only [y]; omega)
        rw [hy_eval]
        exact lt_add_of_pos_right _ (mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hk0) hV5)
    · dsimp only [y] at hy1
      rcases (by dsimp only [y]; omega : y.x23 = 1 ∨ 3 ≤ y.x23) with hy23_1 | hy23_3
      · dsimp only [y] at hy23_1
        have hodd : ¬ Even (Fintype.card V) := by rintro ⟨r, hr⟩; omega
        have hy_F3 : InFamilyF3Counts (Fintype.card V) H.edgeSet.ncard y := by
          rw [inFamilyF3Counts_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hodd)]
          exact ⟨by dsimp only [y]; omega, by dsimp only [y]; omega, hy1, rfl, hy23_1⟩
        by_cases hk0 : k = 0
        · have hy_eq : edgeCounts H = y := by rw [hx]; ext <;> simp [y, hk0, hx22]
          exact Or.inr ((mem_familyF3_iff H).mpr ⟨hH_chem, hy_eq ▸ hy_F3⟩)
        · obtain ⟨G', hG', hG'm, hG'x⟩ :=
            exists_inFamilyF3_of_inFamilyF3Counts hn7 (by omega) hm2 hy_F3
          have hlt' : f.evalGraph H < f.evalGraph G' := by
            rw [TopologicalIndex.evalGraph_def f G', hG'x, hy_eval]
            exact lt_add_of_pos_right _ (mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hk0) hV5)
          exact absurd (hH_opt G' ((mem_familyF3_iff G').mp hG').1 hG'm) hlt'.not_ge
      · dsimp only [y] at hy23_3
        let z : EdgeCounts := ⟨0, y.x13 + 2, 0, y.x23 - 3, y.x33 + 2⟩
        have hz_vec : z.toIntVec = akTransform ⟨-1, 2, 0, -3, 2⟩ 1 y.toIntVec := by
          simp only [z, y, EdgeCounts.toIntVec_def, akTransform_def]; ext <;> dsimp only <;> omega
        have hz_eval : f.evalCounts z = f.evalCounts y + f.valV5 := by
          rw [evalCounts_ak ⟨-1, 2, 0, -3, 2⟩ 1 hz_vec, TopologicalIndex.evalInt_mk,
            TopologicalIndex.valV5_def]
          rw [TopologicalIndex.valV7_def] at hV7; push_cast; linarith
        refine False.elim <| hcontra_F1 z ?_ rfl rfl ⟨t - 2 * k - 2, by dsimp only [z, y]; omega⟩
            (by dsimp only [z, y]; omega) (by dsimp only [z, y]; omega)
        have : 0 ≤ (k : ℝ) * f.valV5 := mul_nonneg (Nat.cast_nonneg k) hV5.le
        linarith
  · have hv1 := evalGraph_familyF1_or_F3_eq hV7 hH₁
    have hv2 := evalGraph_familyF1_or_F3_eq hV7 hH₂
    rw [hm] at hv1; linarith

/-- A chemical graph maximizes `f` whenever `0 < f.valV3`, `0 < f.valV4`, and `f.valV6 = 0`
if and only if it belongs to `familyF5 V`. -/
theorem maximizes_iff_mem_familyF5 {V : Type*} [Fintype V] {f : TopologicalIndex}
    (hV3 : 0 < f.valV3) (hV4 : 0 < f.valV4) (hV6 : f.valV6 = 0) (G : SimpleGraph V) :
    Maximizes f G ↔ G ∈ familyF5 V := by
  refine maximizes_iff_of_forward (fun H hH ↦ ((mem_familyF5_iff H).mp hH).1) (fun H hmax ↦ ?_)
    (fun H₁ hH₁ H₂ hH₂ hm ↦ ?_) G
  · obtain ⟨hH_chem, _⟩ := (maximizes_def f H).mp hmax
    rcases pathGraph_or_x12_x13_zero hV3 hV4 hmax with hpath | ⟨hnm, hx12, hx13⟩
    · exact (mem_familyF5_iff H).mpr ⟨hH_chem, Or.inl hpath⟩
    · rcases hx : edgeCounts H with ⟨x12, x13, x22, x23, x33⟩
      have hm2 := ((isChemicalGraph_iff_nat H).mp hH_chem).2.2.1
      have h6 := hH_chem.six_mul_card_eq; have hsum := hH_chem.ncard_edgeSet_eq_sum
      by_cases hm0 : H.edgeSet.ncard = Fintype.card V
      · rw [hx] at hx12 hx13 h6 hsum; dsimp only at hx12 hx13 h6 hsum
        refine (mem_familyF5_iff H).mpr ⟨hH_chem, Or.inr (Or.inl ⟨hm0, ?_⟩)⟩
        rw [hx, EdgeCounts.toIntVec_def]; ext <;> dsimp only <;> omega
      · by_cases hm1 : H.edgeSet.ncard = Fintype.card V + 1
        · have hx33 := x33_le_one_of_ncard_eq_add_one hH_chem hx12 hx13 hm1
          rw [hx] at hx12 hx13 hx33 h6 hsum; dsimp only at hx12 hx13 hx33 h6 hsum
          refine (mem_familyF5_iff H).mpr ⟨hH_chem, Or.inr (Or.inr (Or.inl ⟨hm1, ?_⟩))⟩
          rcases Nat.eq_zero_or_pos x33 with hx33_0 | hx33_pos <;>
            [left; right] <;> (rw [hx, EdgeCounts.toIntVec_def]; ext <;> dsimp only <;> omega)
        · have hgt : Fintype.card V + 1 < H.edgeSet.ncard := by omega
          have hx23_ge := two_le_x23_of_add_one_lt hH_chem hx12 hx13 hgt
          rw [hx] at hx12 hx13 hx23_ge h6 hsum; dsimp only at hx12 hx13 hx23_ge h6 hsum
          refine (mem_familyF5_iff H).mpr ⟨hH_chem, Or.inr (Or.inr (Or.inr ⟨hgt, hm2,
            (x22 : ℤ), by rw [max_le_iff]; omega, by omega, ?_⟩))⟩
          rw [hx, EdgeCounts.toIntVec_def]; ext <;> dsimp only <;> omega
  · have hval : ∀ H ∈ familyF5 V, f.evalGraph H =
        if (H.edgeSet.ncard : ℤ) = (Fintype.card V : ℤ) - 1 then
          2 * f.c12 + f.c22 * ((H.edgeSet.ncard : ℝ) - 2)
        else if H.edgeSet.ncard = Fintype.card V then f.c22 * (H.edgeSet.ncard : ℝ)
        else if H.edgeSet.ncard = Fintype.card V + 1 then
          f.c22 * ((H.edgeSet.ncard : ℝ) - 6) + 6 * f.c23
        else
          f.c23 * (6 * (Fintype.card V : ℝ) - 4 * (H.edgeSet.ncard : ℝ)) +
            f.c33 * (5 * (H.edgeSet.ncard : ℝ) - 6 * (Fintype.card V : ℝ)) := by
      intro H hH; rw [mem_familyF5_iff] at hH
      have hn7 := hH.1.seven_le_card; have hc := hH.2; rw [inFamilyF5Counts_def] at hc
      rw [TopologicalIndex.evalGraph_def, ← TopologicalIndex.evalInt_toIntVec]
      rw [TopologicalIndex.valV6_def] at hV6
      rcases hc with ⟨hm_e, hvec⟩ | ⟨hm_e, hvec⟩ | ⟨hm_e, hvec | hvec⟩ |
          ⟨hgt, _, a, _, _, hvec⟩ <;> (rw [hvec, TopologicalIndex.evalInt_mk]; split_ifs)
      all_goals first | (exfalso; omega) | (push_cast; ring1) |
        (push_cast; linear_combination hV6) | (push_cast; linear_combination (a : ℝ) * hV6)
    rw [hval H₁ hH₁, hval H₂ hH₂, hm]

/-! ### 3. Extremal Graph Characterizations for All 29 Indices (Corollaries 7, 10, 13) -/

private lemma cor7a {V : Type*} [Fintype V] {f : TopologicalIndex}
    (h : (0 < f.valV1 ∧ 0 < f.valV2 ∧ 0 < f.valV5) ∧
      (0 < f.compl.valV3 ∧ 0 < f.compl.valV4 ∧ 0 < f.compl.valV6)) :
    (∀ G, Maximizes f G ↔ G ∈ familyF1 V) ∧ (∀ G, Minimizes f G ↔ G ∈ familyF2 V) ∧
    extremalSet V f = familyF1 V ∪ familyF2 V :=
  let h1 := maximizes_iff_mem_familyF1 (V := V) h.1.1 h.1.2.1 h.1.2.2
  let h2 := maximizes_iff_mem_familyF2 (V := V) h.2.1 h.2.2.1 h.2.2.2
  ⟨h1, fun G ↦ (maximizes_compl_iff_minimizes f G).symm.trans (h2 G), extremalSet_eq_union h1 h2⟩

private lemma cor7b {V : Type*} [Fintype V] {f : TopologicalIndex}
    (h : (0 < f.compl.valV1 ∧ 0 < f.compl.valV2 ∧ 0 < f.compl.valV5) ∧
      (0 < f.valV3 ∧ 0 < f.valV4 ∧ 0 < f.valV6)) :
    (∀ G, Maximizes f G ↔ G ∈ familyF2 V) ∧ (∀ G, Minimizes f G ↔ G ∈ familyF1 V) ∧
    extremalSet V f = familyF1 V ∪ familyF2 V :=
  let h2 := maximizes_iff_mem_familyF2 (V := V) h.2.1 h.2.2.1 h.2.2.2
  let h1 := maximizes_iff_mem_familyF1 (V := V) h.1.1 h.1.2.1 h.1.2.2
  ⟨h2, fun G ↦ (maximizes_compl_iff_minimizes f G).symm.trans (h1 G),
    (extremalSet_eq_union h2 h1).trans (Set.union_comm _ _)⟩

private lemma cor10 {V : Type*} [Fintype V] {f : TopologicalIndex}
    (h : (0 < f.valV1 ∧ 0 < f.valV6 ∧ 0 < f.valV7 ∧ 0 < f.valV8) ∧
      (0 < f.compl.valV3 ∧ 0 < f.compl.valV4 ∧ f.compl.valV6 < 0)) :
    (∀ G, Maximizes f G ↔ G ∈ familyF3 V) ∧ (∀ G, Minimizes f G ↔ G ∈ familyF4 V) ∧
    extremalSet V f = familyF3 V ∪ familyF4 V :=
  let h3 := maximizes_iff_mem_familyF3 (V := V) h.1.1 h.1.2.1 h.1.2.2.1 h.1.2.2.2
  let h4 := maximizes_iff_mem_familyF4 (V := V) h.2.1 h.2.2.1 h.2.2.2
  ⟨h3, fun G ↦ (maximizes_compl_iff_minimizes f G).symm.trans (h4 G), extremalSet_eq_union h3 h4⟩

private lemma cor13a {V : Type*} [Fintype V] {f : TopologicalIndex}
    (h : (0 < f.valV1 ∧ 0 < f.valV5 ∧ f.valV7 = 0) ∧
      (0 < f.compl.valV3 ∧ 0 < f.compl.valV4 ∧ f.compl.valV6 = 0)) :
    (∀ G, Maximizes f G ↔ G ∈ familyF1 V ∪ familyF3 V) ∧
    (∀ G, Minimizes f G ↔ G ∈ familyF5 V) ∧
    extremalSet V f = familyF1 V ∪ familyF3 V ∪ familyF5 V :=
  let h13 := maximizes_iff_mem_familyF1_union_familyF3 (V := V) h.1.1 h.1.2.1 h.1.2.2
  let h5 := maximizes_iff_mem_familyF5 (V := V) h.2.1 h.2.2.1 h.2.2.2
  ⟨h13, fun G ↦ (maximizes_compl_iff_minimizes f G).symm.trans (h5 G), extremalSet_eq_union h13 h5⟩

private lemma cor13b {V : Type*} [Fintype V] {f : TopologicalIndex}
    (h : (0 < f.compl.valV1 ∧ 0 < f.compl.valV5 ∧ f.compl.valV7 = 0) ∧
      (0 < f.valV3 ∧ 0 < f.valV4 ∧ f.valV6 = 0)) :
    (∀ G, Maximizes f G ↔ G ∈ familyF5 V) ∧
    (∀ G, Minimizes f G ↔ G ∈ familyF1 V ∪ familyF3 V) ∧
    extremalSet V f = familyF1 V ∪ familyF3 V ∪ familyF5 V :=
  let h5 := maximizes_iff_mem_familyF5 (V := V) h.2.1 h.2.2.1 h.2.2.2
  let h13 := maximizes_iff_mem_familyF1_union_familyF3 (V := V) h.1.1 h.1.2.1 h.1.2.2
  ⟨h5, fun G ↦ (maximizes_compl_iff_minimizes f G).symm.trans (h13 G),
    (extremalSet_eq_union h5 h13).trans (Set.union_comm _ _)⟩

section
variable (V : Type*) [Fintype V]

theorem abscIndex_extremal : (∀ G, Maximizes abscIndex G ↔ G ∈ familyF1 V) ∧
    (∀ G, Minimizes abscIndex G ↔ G ∈ familyF2 V) ∧
    extremalSet V abscIndex = familyF1 V ∪ familyF2 V := cor7a abscIndex_discriminants
theorem extremalSet_abscIndex :
    extremalSet V abscIndex = familyF1 V ∪ familyF2 V := (abscIndex_extremal V).2.2
theorem agIndex_extremal : (∀ G, Maximizes agIndex G ↔ G ∈ familyF1 V) ∧
    (∀ G, Minimizes agIndex G ↔ G ∈ familyF2 V) ∧
    extremalSet V agIndex = familyF1 V ∪ familyF2 V := cor7a agIndex_discriminants
theorem extremalSet_agIndex :
    extremalSet V agIndex = familyF1 V ∪ familyF2 V := (agIndex_extremal V).2.2
theorem agGaDiffIndex_extremal : (∀ G, Maximizes agGaDiffIndex G ↔ G ∈ familyF1 V) ∧
    (∀ G, Minimizes agGaDiffIndex G ↔ G ∈ familyF2 V) ∧
    extremalSet V agGaDiffIndex = familyF1 V ∪ familyF2 V := cor7a agGaDiffIndex_discriminants
theorem extremalSet_agGaDiffIndex :
    extremalSet V agGaDiffIndex = familyF1 V ∪ familyF2 V := (agGaDiffIndex_extremal V).2.2
theorem extendedIndex_extremal : (∀ G, Maximizes extendedIndex G ↔ G ∈ familyF1 V) ∧
    (∀ G, Minimizes extendedIndex G ↔ G ∈ familyF2 V) ∧
    extremalSet V extendedIndex = familyF1 V ∪ familyF2 V := cor7a extendedIndex_discriminants
theorem extremalSet_extendedIndex :
    extremalSet V extendedIndex = familyF1 V ∪ familyF2 V := (extendedIndex_extremal V).2.2
theorem rSumConnIndex_extremal : (∀ G, Maximizes rSumConnIndex G ↔ G ∈ familyF1 V) ∧
    (∀ G, Minimizes rSumConnIndex G ↔ G ∈ familyF2 V) ∧
    extremalSet V rSumConnIndex = familyF1 V ∪ familyF2 V := cor7a rSumConnIndex_discriminants
theorem extremalSet_rSumConnIndex :
    extremalSet V rSumConnIndex = familyF1 V ∪ familyF2 V := (rSumConnIndex_extremal V).2.2
theorem somborTopIndex_extremal : (∀ G, Maximizes somborTopIndex G ↔ G ∈ familyF1 V) ∧
    (∀ G, Minimizes somborTopIndex G ↔ G ∈ familyF2 V) ∧
    extremalSet V somborTopIndex = familyF1 V ∪ familyF2 V := cor7a somborTopIndex_discriminants
theorem extremalSet_somborTopIndex :
    extremalSet V somborTopIndex = familyF1 V ∪ familyF2 V := (somborTopIndex_extremal V).2.2
theorem rSomborIndex_extremal : (∀ G, Maximizes rSomborIndex G ↔ G ∈ familyF1 V) ∧
    (∀ G, Minimizes rSomborIndex G ↔ G ∈ familyF2 V) ∧
    extremalSet V rSomborIndex = familyF1 V ∪ familyF2 V := cor7a rSomborIndex_discriminants
theorem extremalSet_rSomborIndex :
    extremalSet V rSomborIndex = familyF1 V ∪ familyF2 V := (rSomborIndex_extremal V).2.2
theorem lnZagreb1Index_extremal : (∀ G, Maximizes lnZagreb1Index G ↔ G ∈ familyF1 V) ∧
    (∀ G, Minimizes lnZagreb1Index G ↔ G ∈ familyF2 V) ∧
    extremalSet V lnZagreb1Index = familyF1 V ∪ familyF2 V := cor7a lnZagreb1Index_discriminants
theorem extremalSet_lnZagreb1Index :
    extremalSet V lnZagreb1Index = familyF1 V ∪ familyF2 V := (lnZagreb1Index_extremal V).2.2
theorem gaIndex_extremal : (∀ G, Maximizes gaIndex G ↔ G ∈ familyF2 V) ∧
    (∀ G, Minimizes gaIndex G ↔ G ∈ familyF1 V) ∧
    extremalSet V gaIndex = familyF1 V ∪ familyF2 V := cor7b gaIndex_discriminants
theorem extremalSet_gaIndex :
    extremalSet V gaIndex = familyF1 V ∪ familyF2 V := (gaIndex_extremal V).2.2
theorem gouravaSCIndex_extremal : (∀ G, Maximizes gouravaSCIndex G ↔ G ∈ familyF2 V) ∧
    (∀ G, Minimizes gouravaSCIndex G ↔ G ∈ familyF1 V) ∧
    extremalSet V gouravaSCIndex = familyF1 V ∪ familyF2 V := cor7b gouravaSCIndex_discriminants
theorem extremalSet_gouravaSCIndex :
    extremalSet V gouravaSCIndex = familyF1 V ∪ familyF2 V := (gouravaSCIndex_extremal V).2.2
theorem harmonicIndex_extremal : (∀ G, Maximizes harmonicIndex G ↔ G ∈ familyF2 V) ∧
    (∀ G, Minimizes harmonicIndex G ↔ G ∈ familyF1 V) ∧
    extremalSet V harmonicIndex = familyF1 V ∪ familyF2 V := cor7b harmonicIndex_discriminants
theorem extremalSet_harmonicIndex :
    extremalSet V harmonicIndex = familyF1 V ∪ familyF2 V := (harmonicIndex_extremal V).2.2
theorem randicTopIndex_extremal : (∀ G, Maximizes randicTopIndex G ↔ G ∈ familyF2 V) ∧
    (∀ G, Minimizes randicTopIndex G ↔ G ∈ familyF1 V) ∧
    extremalSet V randicTopIndex = familyF1 V ∪ familyF2 V := cor7b randicTopIndex_discriminants
theorem extremalSet_randicTopIndex :
    extremalSet V randicTopIndex = familyF1 V ∪ familyF2 V := (randicTopIndex_extremal V).2.2
theorem sumConnIndex_extremal : (∀ G, Maximizes sumConnIndex G ↔ G ∈ familyF2 V) ∧
    (∀ G, Minimizes sumConnIndex G ↔ G ∈ familyF1 V) ∧
    extremalSet V sumConnIndex = familyF1 V ∪ familyF2 V := cor7b sumConnIndex_discriminants
theorem extremalSet_sumConnIndex :
    extremalSet V sumConnIndex = familyF1 V ∪ familyF2 V := (sumConnIndex_extremal V).2.2

/-- Bundled `F₁ ∪ F₂` extremal characterization for all thirteen corresponding indices. -/
theorem extremal_familyF1_union_familyF2_indices :
    (∀ f ∈ ({abscIndex, agIndex, agGaDiffIndex, extendedIndex, rSumConnIndex, somborTopIndex,
        rSomborIndex, lnZagreb1Index} : Set TopologicalIndex),
      (∀ G : SimpleGraph V, Maximizes f G ↔ G ∈ familyF1 V) ∧
      (∀ G : SimpleGraph V, Minimizes f G ↔ G ∈ familyF2 V) ∧
      extremalSet V f = familyF1 V ∪ familyF2 V) ∧
    (∀ f ∈ ({gaIndex, gouravaSCIndex, harmonicIndex, randicTopIndex, sumConnIndex} :
        Set TopologicalIndex),
      (∀ G : SimpleGraph V, Maximizes f G ↔ G ∈ familyF2 V) ∧
      (∀ G : SimpleGraph V, Minimizes f G ↔ G ∈ familyF1 V) ∧
      extremalSet V f = familyF1 V ∪ familyF2 V) := by
  refine ⟨fun f hf ↦ ?_, fun f hf ↦ ?_⟩ <;>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  · rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact abscIndex_extremal V | exact agIndex_extremal V | exact agGaDiffIndex_extremal V
      | exact extendedIndex_extremal V | exact rSumConnIndex_extremal V
      | exact somborTopIndex_extremal V | exact rSomborIndex_extremal V
      | exact lnZagreb1Index_extremal V
  · rcases hf with rfl | rfl | rfl | rfl | rfl <;> first
      | exact gaIndex_extremal V | exact gouravaSCIndex_extremal V | exact harmonicIndex_extremal V
      | exact randicTopIndex_extremal V | exact sumConnIndex_extremal V

theorem gourava1Index_extremal : (∀ G, Maximizes gourava1Index G ↔ G ∈ familyF3 V) ∧
    (∀ G, Minimizes gourava1Index G ↔ G ∈ familyF4 V) ∧
    extremalSet V gourava1Index = familyF3 V ∪ familyF4 V := cor10 gourava1Index_discriminants
theorem extremalSet_gourava1Index :
    extremalSet V gourava1Index = familyF3 V ∪ familyF4 V := (gourava1Index_extremal V).2.2
theorem gourava2Index_extremal : (∀ G, Maximizes gourava2Index G ↔ G ∈ familyF3 V) ∧
    (∀ G, Minimizes gourava2Index G ↔ G ∈ familyF4 V) ∧
    extremalSet V gourava2Index = familyF3 V ∪ familyF4 V := cor10 gourava2Index_discriminants
theorem extremalSet_gourava2Index :
    extremalSet V gourava2Index = familyF3 V ∪ familyF4 V := (gourava2Index_extremal V).2.2
theorem hGourava1Index_extremal : (∀ G, Maximizes hGourava1Index G ↔ G ∈ familyF3 V) ∧
    (∀ G, Minimizes hGourava1Index G ↔ G ∈ familyF4 V) ∧
    extremalSet V hGourava1Index = familyF3 V ∪ familyF4 V := cor10 hGourava1Index_discriminants
theorem extremalSet_hGourava1Index :
    extremalSet V hGourava1Index = familyF3 V ∪ familyF4 V := (hGourava1Index_extremal V).2.2
theorem hGourava2Index_extremal : (∀ G, Maximizes hGourava2Index G ↔ G ∈ familyF3 V) ∧
    (∀ G, Minimizes hGourava2Index G ↔ G ∈ familyF4 V) ∧
    extremalSet V hGourava2Index = familyF3 V ∪ familyF4 V := cor10 hGourava2Index_discriminants
theorem extremalSet_hGourava2Index :
    extremalSet V hGourava2Index = familyF3 V ∪ familyF4 V := (hGourava2Index_extremal V).2.2
theorem gouravaPCIndex_extremal : (∀ G, Maximizes gouravaPCIndex G ↔ G ∈ familyF3 V) ∧
    (∀ G, Minimizes gouravaPCIndex G ↔ G ∈ familyF4 V) ∧
    extremalSet V gouravaPCIndex = familyF3 V ∪ familyF4 V := cor10 gouravaPCIndex_discriminants
theorem extremalSet_gouravaPCIndex :
    extremalSet V gouravaPCIndex = familyF3 V ∪ familyF4 V := (gouravaPCIndex_extremal V).2.2
theorem invSumDegIndex_extremal : (∀ G, Maximizes invSumDegIndex G ↔ G ∈ familyF3 V) ∧
    (∀ G, Minimizes invSumDegIndex G ↔ G ∈ familyF4 V) ∧
    extremalSet V invSumDegIndex = familyF3 V ∪ familyF4 V := cor10 invSumDegIndex_discriminants
theorem extremalSet_invSumDegIndex :
    extremalSet V invSumDegIndex = familyF3 V ∪ familyF4 V := (invSumDegIndex_extremal V).2.2
theorem rRandicIndex_extremal : (∀ G, Maximizes rRandicIndex G ↔ G ∈ familyF3 V) ∧
    (∀ G, Minimizes rRandicIndex G ↔ G ∈ familyF4 V) ∧
    extremalSet V rRandicIndex = familyF3 V ∪ familyF4 V := cor10 rRandicIndex_discriminants
theorem extremalSet_rRandicIndex :
    extremalSet V rRandicIndex = familyF3 V ∪ familyF4 V := (rRandicIndex_extremal V).2.2
theorem zagreb2Index_extremal : (∀ G, Maximizes zagreb2Index G ↔ G ∈ familyF3 V) ∧
    (∀ G, Minimizes zagreb2Index G ↔ G ∈ familyF4 V) ∧
    extremalSet V zagreb2Index = familyF3 V ∪ familyF4 V := cor10 zagreb2Index_discriminants
theorem extremalSet_zagreb2Index :
    extremalSet V zagreb2Index = familyF3 V ∪ familyF4 V := (zagreb2Index_extremal V).2.2
theorem hZagreb1Index_extremal : (∀ G, Maximizes hZagreb1Index G ↔ G ∈ familyF3 V) ∧
    (∀ G, Minimizes hZagreb1Index G ↔ G ∈ familyF4 V) ∧
    extremalSet V hZagreb1Index = familyF3 V ∪ familyF4 V := cor10 hZagreb1Index_discriminants
theorem extremalSet_hZagreb1Index :
    extremalSet V hZagreb1Index = familyF3 V ∪ familyF4 V := (hZagreb1Index_extremal V).2.2
theorem hZagreb2Index_extremal : (∀ G, Maximizes hZagreb2Index G ↔ G ∈ familyF3 V) ∧
    (∀ G, Minimizes hZagreb2Index G ↔ G ∈ familyF4 V) ∧
    extremalSet V hZagreb2Index = familyF3 V ∪ familyF4 V := cor10 hZagreb2Index_discriminants
theorem extremalSet_hZagreb2Index :
    extremalSet V hZagreb2Index = familyF3 V ∪ familyF4 V := (hZagreb2Index_extremal V).2.2

/-- Bundled `F₃ ∪ F₄` extremal characterization for all ten corresponding indices. -/
theorem extremal_familyF3_union_familyF4_indices :
    ∀ f ∈ ({gourava1Index, gourava2Index, hGourava1Index, hGourava2Index, gouravaPCIndex,
        invSumDegIndex, rRandicIndex, zagreb2Index, hZagreb1Index, hZagreb2Index} :
        Set TopologicalIndex),
      (∀ G : SimpleGraph V, Maximizes f G ↔ G ∈ familyF3 V) ∧
      (∀ G : SimpleGraph V, Minimizes f G ↔ G ∈ familyF4 V) ∧
      extremalSet V f = familyF3 V ∪ familyF4 V := by
  intro f hf; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact gourava1Index_extremal V | exact gourava2Index_extremal V
    | exact hGourava1Index_extremal V | exact hGourava2Index_extremal V
    | exact gouravaPCIndex_extremal V | exact invSumDegIndex_extremal V
    | exact rRandicIndex_extremal V | exact zagreb2Index_extremal V
    | exact hZagreb1Index_extremal V | exact hZagreb2Index_extremal V

theorem forgottenTopIndex_extremal :
    (∀ G, Maximizes forgottenTopIndex G ↔ G ∈ familyF1 V ∪ familyF3 V) ∧
    (∀ G, Minimizes forgottenTopIndex G ↔ G ∈ familyF5 V) ∧
    extremalSet V forgottenTopIndex = familyF1 V ∪ familyF3 V ∪ familyF5 V :=
  cor13a forgottenTopIndex_discriminants
theorem extremalSet_forgottenTopIndex :
    extremalSet V forgottenTopIndex = familyF1 V ∪ familyF3 V ∪ familyF5 V :=
  (forgottenTopIndex_extremal V).2.2
theorem invDegIndex_extremal : (∀ G, Maximizes invDegIndex G ↔ G ∈ familyF1 V ∪ familyF3 V) ∧
    (∀ G, Minimizes invDegIndex G ↔ G ∈ familyF5 V) ∧
    extremalSet V invDegIndex = familyF1 V ∪ familyF3 V ∪ familyF5 V :=
  cor13a invDegIndex_discriminants
theorem extremalSet_invDegIndex :
    extremalSet V invDegIndex = familyF1 V ∪ familyF3 V ∪ familyF5 V :=
  (invDegIndex_extremal V).2.2
theorem zagreb1Index_extremal : (∀ G, Maximizes zagreb1Index G ↔ G ∈ familyF1 V ∪ familyF3 V) ∧
    (∀ G, Minimizes zagreb1Index G ↔ G ∈ familyF5 V) ∧
    extremalSet V zagreb1Index = familyF1 V ∪ familyF3 V ∪ familyF5 V :=
  cor13a zagreb1Index_discriminants
theorem extremalSet_zagreb1Index :
    extremalSet V zagreb1Index = familyF1 V ∪ familyF3 V ∪ familyF5 V :=
  (zagreb1Index_extremal V).2.2
theorem lnZagreb3Index_extremal :
    (∀ G, Maximizes lnZagreb3Index G ↔ G ∈ familyF1 V ∪ familyF3 V) ∧
    (∀ G, Minimizes lnZagreb3Index G ↔ G ∈ familyF5 V) ∧
    extremalSet V lnZagreb3Index = familyF1 V ∪ familyF3 V ∪ familyF5 V :=
  cor13a lnZagreb3Index_discriminants
theorem extremalSet_lnZagreb3Index :
    extremalSet V lnZagreb3Index = familyF1 V ∪ familyF3 V ∪ familyF5 V :=
  (lnZagreb3Index_extremal V).2.2
theorem mZagrebIndex_extremal : (∀ G, Maximizes mZagrebIndex G ↔ G ∈ familyF1 V ∪ familyF3 V) ∧
    (∀ G, Minimizes mZagrebIndex G ↔ G ∈ familyF5 V) ∧
    extremalSet V mZagrebIndex = familyF1 V ∪ familyF3 V ∪ familyF5 V :=
  cor13a mZagrebIndex_discriminants
theorem extremalSet_mZagrebIndex :
    extremalSet V mZagrebIndex = familyF1 V ∪ familyF3 V ∪ familyF5 V :=
  (mZagrebIndex_extremal V).2.2
theorem lnZagreb2Index_extremal : (∀ G, Maximizes lnZagreb2Index G ↔ G ∈ familyF5 V) ∧
    (∀ G, Minimizes lnZagreb2Index G ↔ G ∈ familyF1 V ∪ familyF3 V) ∧
    extremalSet V lnZagreb2Index = familyF1 V ∪ familyF3 V ∪ familyF5 V :=
  cor13b lnZagreb2Index_discriminants
theorem extremalSet_lnZagreb2Index :
    extremalSet V lnZagreb2Index = familyF1 V ∪ familyF3 V ∪ familyF5 V :=
  (lnZagreb2Index_extremal V).2.2

/-- Bundled `F₁ ∪ F₃ ∪ F₅` extremal characterization for all six corresponding indices. -/
theorem extremal_familyF1_union_familyF3_union_familyF5_indices :
    (∀ f ∈ ({forgottenTopIndex, invDegIndex, zagreb1Index, lnZagreb3Index, mZagrebIndex} :
        Set TopologicalIndex),
      (∀ G : SimpleGraph V, Maximizes f G ↔ G ∈ familyF1 V ∪ familyF3 V) ∧
      (∀ G : SimpleGraph V, Minimizes f G ↔ G ∈ familyF5 V) ∧
      extremalSet V f = familyF1 V ∪ familyF3 V ∪ familyF5 V) ∧
    ((∀ G : SimpleGraph V, Maximizes lnZagreb2Index G ↔ G ∈ familyF5 V) ∧
     (∀ G : SimpleGraph V, Minimizes lnZagreb2Index G ↔ G ∈ familyF1 V ∪ familyF3 V) ∧
     extremalSet V lnZagreb2Index = familyF1 V ∪ familyF3 V ∪ familyF5 V) := by
  refine ⟨fun f hf ↦ ?_, lnZagreb2Index_extremal V⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;> first
    | exact forgottenTopIndex_extremal V | exact invDegIndex_extremal V
    | exact zagreb1Index_extremal V | exact lnZagreb3Index_extremal V
    | exact mZagrebIndex_extremal V

end

end Papers.arxiv_2501_02246
