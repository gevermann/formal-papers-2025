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

public import Papers.arxiv_2501_02246.AlbertsonExtremals
public import Papers.arxiv_2501_02246.AugmentedZagrebExtremals
public import Papers.arxiv_2501_02246.FiveFamilies
public import Papers.arxiv_2501_02246.ReducedReciprocalRandic

/-!
# Section 6 Conclusions and Joint Intended-Domain Witnesses

Formalizes the two mathematical remarks in Section 6 (Conclusion) of `arXiv:2501.02246v1` together
with unconditional non-degenerate joint-hypothesis witnesses for all switching lemmas and extremal
characterization theorems, all proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2501_02246.twentyNineIndices`: the 29 degree-based topological indices whose
  extremal chemical graphs are characterized by the five families `F₁`–`F₅`.
- `Papers.arxiv_2501_02246.mem_familyF1_inter_familyF3_and_extremal_twentyNineIndices`:
  chemical graphs of even order `n` with `2 x₁₃ = 3n - 2m`, `2 x₃₃ = 4m - 3n`, and
  `x₁₂ = x₂₂ = x₂₃ = 0` lie in `F₁ ∩ F₃` and are extremal for all 29 indices.
- `Papers.arxiv_2501_02246.extremalSet_aZagrebIndex_ssubset_extremalSet_rrRandicIndex`:
  strict containment `extremalSet V aZagrebIndex ⊂ extremalSet V rrRandicIndex` for all
  `10 ≤ Fintype.card V`.
- `Papers.arxiv_2501_02246.nonvacuity_switching_lemmas`,
  `Papers.arxiv_2501_02246.nonvacuity_five_families`,
  `Papers.arxiv_2501_02246.nonvacuity_additional_families`: unconditional non-degenerate
  joint-hypothesis witnesses confirming non-vacuity of every headline theorem.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2501.02246v1`), Section 6:
- Even-order `F₁ ∩ F₃` extremality across 29 indices (`main.tex:1076`):
  `mem_familyF1_inter_familyF3_and_extremal_twentyNineIndices`.
- Strict containment of `aZagreb` extremals inside `rrRandic` extremals for `n ≥ 10`
  (`main.tex:1078`): `extremalSet_aZagrebIndex_ssubset_extremalSet_rrRandicIndex`.
-/

public section

namespace Papers.arxiv_2501_02246

/-! ### 1. Even-Order `F₁ ∩ F₃` Graphs Are Extremal for All 29 Indices -/

/-- The 29 degree-based topological indices whose extremal chemical graphs are completely
characterized by the five families `F₁`–`F₅`. -/
noncomputable def twentyNineIndices : Set TopologicalIndex :=
  {abscIndex, agIndex, agGaDiffIndex, extendedIndex, rSumConnIndex, somborTopIndex, rSomborIndex,
    lnZagreb1Index, gaIndex, gouravaSCIndex, harmonicIndex, randicTopIndex, sumConnIndex,
    gourava1Index, gourava2Index, hGourava1Index, hGourava2Index, gouravaPCIndex, invSumDegIndex,
    rRandicIndex, zagreb2Index, hZagreb1Index, hZagreb2Index, forgottenTopIndex, invDegIndex,
    zagreb1Index, lnZagreb3Index, mZagrebIndex, lnZagreb2Index}

theorem twentyNineIndices_def :
    twentyNineIndices =
      {abscIndex, agIndex, agGaDiffIndex, extendedIndex, rSumConnIndex, somborTopIndex,
        rSomborIndex, lnZagreb1Index, gaIndex, gouravaSCIndex, harmonicIndex, randicTopIndex,
        sumConnIndex, gourava1Index, gourava2Index, hGourava1Index, hGourava2Index,
        gouravaPCIndex, invSumDegIndex, rRandicIndex, zagreb2Index, hZagreb1Index, hZagreb2Index,
        forgottenTopIndex, invDegIndex, zagreb1Index, lnZagreb3Index, mZagrebIndex,
        lnZagreb2Index} := by rfl

/-- Every chemical graph of even order `n` satisfying `2 x₁₃ = 3n - 2m`, `2 x₃₃ = 4m - 3n`, and
`x₁₂ = x₂₂ = x₂₃ = 0` lies in `F₁ ∩ F₃` and is extremal for all 29 topological indices of
Section 5.1 (`main.tex:1076`). -/
theorem mem_familyF1_inter_familyF3_and_extremal_twentyNineIndices {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : IsChemicalGraph G) (heven : Even (Fintype.card V))
    (hx13 : 2 * ((edgeCounts G).x13 : ℤ) = 3 * (Fintype.card V : ℤ) - 2 * (G.edgeSet.ncard : ℤ))
    (hx33 : 2 * ((edgeCounts G).x33 : ℤ) = 4 * (G.edgeSet.ncard : ℤ) - 3 * (Fintype.card V : ℤ))
    (hx12 : (edgeCounts G).x12 = 0) (hx22 : (edgeCounts G).x22 = 0)
    (hx23 : (edgeCounts G).x23 = 0) :
    G ∈ familyF1 V ∩ familyF3 V ∧
      ∀ f ∈ twentyNineIndices, G ∈ extremalSet V f := by
  have hF1 : G ∈ familyF1 V := by
    rw [mem_familyF1_iff, inFamilyF1Counts_def]
    simp only [heven, ↓reduceIte]
    exact ⟨hG, hx13, hx33, hx12, hx22, hx23⟩
  have hF3 : G ∈ familyF3 V := by
    rw [mem_familyF3_iff, inFamilyF3Counts_def]
    simp only [heven, ↓reduceIte]
    exact ⟨hG, hx13, hx33, hx12, hx22, hx23⟩
  refine ⟨⟨hF1, hF3⟩, fun f hf ↦ ?_⟩
  rw [twentyNineIndices_def] at hf
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl
  · rw [extremalSet_abscIndex]; exact Or.inl hF1
  · rw [extremalSet_agIndex]; exact Or.inl hF1
  · rw [extremalSet_agGaDiffIndex]; exact Or.inl hF1
  · rw [extremalSet_extendedIndex]; exact Or.inl hF1
  · rw [extremalSet_rSumConnIndex]; exact Or.inl hF1
  · rw [extremalSet_somborTopIndex]; exact Or.inl hF1
  · rw [extremalSet_rSomborIndex]; exact Or.inl hF1
  · rw [extremalSet_lnZagreb1Index]; exact Or.inl hF1
  · rw [extremalSet_gaIndex]; exact Or.inl hF1
  · rw [extremalSet_gouravaSCIndex]; exact Or.inl hF1
  · rw [extremalSet_harmonicIndex]; exact Or.inl hF1
  · rw [extremalSet_randicTopIndex]; exact Or.inl hF1
  · rw [extremalSet_sumConnIndex]; exact Or.inl hF1
  · rw [extremalSet_gourava1Index]; exact Or.inl hF3
  · rw [extremalSet_gourava2Index]; exact Or.inl hF3
  · rw [extremalSet_hGourava1Index]; exact Or.inl hF3
  · rw [extremalSet_hGourava2Index]; exact Or.inl hF3
  · rw [extremalSet_gouravaPCIndex]; exact Or.inl hF3
  · rw [extremalSet_invSumDegIndex]; exact Or.inl hF3
  · rw [extremalSet_rRandicIndex]; exact Or.inl hF3
  · rw [extremalSet_zagreb2Index]; exact Or.inl hF3
  · rw [extremalSet_hZagreb1Index]; exact Or.inl hF3
  · rw [extremalSet_hZagreb2Index]; exact Or.inl hF3
  · rw [extremalSet_forgottenTopIndex]; exact Or.inl (Or.inl hF1)
  · rw [extremalSet_invDegIndex]; exact Or.inl (Or.inl hF1)
  · rw [extremalSet_zagreb1Index]; exact Or.inl (Or.inl hF1)
  · rw [extremalSet_lnZagreb3Index]; exact Or.inl (Or.inl hF1)
  · rw [extremalSet_mZagrebIndex]; exact Or.inl (Or.inl hF1)
  · rw [extremalSet_lnZagreb2Index]; exact Or.inl (Or.inl hF1)

/-! ### 2. Strict Containment of `aZagreb` Extremals Inside `rrRandic` Extremals (`n ≥ 10`) -/

/-- For every finite vertex type `V` of order `n ≥ 10`, the set of extremal chemical graphs for
the augmented Zagreb index `aZagrebIndex` is strictly contained in the set of extremal chemical
graphs for the reduced reciprocal Randić index `rrRandicIndex` (`main.tex:1078`). -/
theorem extremalSet_aZagrebIndex_ssubset_extremalSet_rrRandicIndex {V : Type*} [Fintype V]
    (hn10 : 10 ≤ Fintype.card V) :
    extremalSet V aZagrebIndex ⊂ extremalSet V rrRandicIndex := by
  rw [extremalSet_aZagrebIndex V]
  exact aZagrebMaxFamily_union_familyF10_ssubset_extremalSet_rrRandicIndex hn10

/-! ### 3. Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Unconditional non-degenerate joint-hypothesis witness for the four switching lemmas
(Lemmas 1–4): real indices from Table 1 (`abscIndex` and `abscIndex.compl`)
together with explicit realized chemical graphs on `Fin 8` simultaneously satisfy the discriminant
and maximality hypotheses. -/
theorem nonvacuity_switching_lemmas :
    (∃ f : TopologicalIndex, ∃ G : SimpleGraph (Fin 8),
      0 < f.valV1 ∧ 0 < f.valV2 ∧ Maximizes f G) ∧
    (∃ f : TopologicalIndex, ∃ G : SimpleGraph (Fin 8),
      0 < f.valV3 ∧ 0 < f.valV4 ∧ Maximizes f G) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨G, hG, _⟩ := exists_mem_familyF1 (V := Fin 8) (m := 8) (by simp) (by simp) (by simp)
    exact ⟨abscIndex, G, abscIndex_discriminants.1.1, abscIndex_discriminants.1.2.1,
      ((abscIndex_extremal (Fin 8)).1 G).mpr hG⟩
  · obtain ⟨G, hG, _⟩ := exists_mem_familyF2 (V := Fin 8) (m := 8) (by simp) (by simp) (by simp)
    exact ⟨abscIndex.compl, G, abscIndex_discriminants.2.1, abscIndex_discriminants.2.2.1,
      (maximizes_compl_iff_minimizes abscIndex G).mpr
        (((abscIndex_extremal (Fin 8)).2.1 G).mpr hG)⟩

/-- Unconditional non-degenerate joint-hypothesis witness for the six main family theorems of
Section 5.1 (Theorems 5, 6, 8, 9, 11, 12): concrete Table 1 indices and realized `8`-vertex chemical
graphs inhabit every discriminant regime simultaneously. -/
theorem nonvacuity_five_families :
    (∃ f : TopologicalIndex, ∃ G : SimpleGraph (Fin 8),
      0 < f.valV1 ∧ 0 < f.valV2 ∧ 0 < f.valV5 ∧ G ∈ familyF1 (Fin 8)) ∧
    (∃ f : TopologicalIndex, ∃ G : SimpleGraph (Fin 8),
      0 < f.valV3 ∧ 0 < f.valV4 ∧ 0 < f.valV6 ∧ G ∈ familyF2 (Fin 8)) ∧
    (∃ f : TopologicalIndex, ∃ G : SimpleGraph (Fin 8),
      0 < f.valV1 ∧ 0 < f.valV6 ∧ 0 < f.valV7 ∧ 0 < f.valV8 ∧ G ∈ familyF3 (Fin 8)) ∧
    (∃ f : TopologicalIndex, ∃ G : SimpleGraph (Fin 8),
      0 < f.valV3 ∧ 0 < f.valV4 ∧ f.valV6 < 0 ∧ G ∈ familyF4 (Fin 8)) ∧
    (∃ f : TopologicalIndex, ∃ G : SimpleGraph (Fin 8),
      0 < f.valV1 ∧ 0 < f.valV5 ∧ f.valV7 = 0 ∧ G ∈ familyF1 (Fin 8) ∪ familyF3 (Fin 8)) ∧
    (∃ f : TopologicalIndex, ∃ G : SimpleGraph (Fin 8),
      0 < f.valV3 ∧ 0 < f.valV4 ∧ f.valV6 = 0 ∧ G ∈ familyF5 (Fin 8)) := by
  obtain ⟨G1, hG1, _⟩ := exists_mem_familyF1 (V := Fin 8) (m := 8) (by simp) (by simp) (by simp)
  obtain ⟨G2, hG2, _⟩ := exists_mem_familyF2 (V := Fin 8) (m := 8) (by simp) (by simp) (by simp)
  obtain ⟨G3, hG3, _⟩ := exists_mem_familyF3 (V := Fin 8) (m := 8) (by simp) (by simp) (by simp)
  obtain ⟨G4, hG4, _⟩ := exists_mem_familyF4 (V := Fin 8) (m := 8) (by simp) (by simp) (by simp)
  obtain ⟨G5, hG5, _⟩ := exists_mem_familyF5 (V := Fin 8) (m := 8) (by simp) (by simp) (by simp)
  exact ⟨⟨abscIndex, G1, abscIndex_discriminants.1.1, abscIndex_discriminants.1.2.1,
      abscIndex_discriminants.1.2.2, hG1⟩,
    ⟨abscIndex.compl, G2, abscIndex_discriminants.2.1, abscIndex_discriminants.2.2.1,
      abscIndex_discriminants.2.2.2, hG2⟩,
    ⟨gourava1Index, G3, gourava1Index_discriminants.1.1, gourava1Index_discriminants.1.2.1,
      gourava1Index_discriminants.1.2.2.1, gourava1Index_discriminants.1.2.2.2, hG3⟩,
    ⟨gourava1Index.compl, G4, gourava1Index_discriminants.2.1, gourava1Index_discriminants.2.2.1,
      gourava1Index_discriminants.2.2.2, hG4⟩,
    ⟨forgottenTopIndex, G1, forgottenTopIndex_discriminants.1.1,
      forgottenTopIndex_discriminants.1.2.1, forgottenTopIndex_discriminants.1.2.2, Or.inl hG1⟩,
    ⟨forgottenTopIndex.compl, G5, forgottenTopIndex_discriminants.2.1,
      forgottenTopIndex_discriminants.2.2.1, forgottenTopIndex_discriminants.2.2.2, hG5⟩⟩

/-- Unconditional non-degenerate joint-hypothesis witness for Section 5.2 (Theorems 14–23)
and Section 6 (`explicitF1Graph` in `F₁ ∩ F₃` and strict `aZagreb`/`rrRandic`
containment on `Fin 10`). -/
theorem nonvacuity_additional_families :
    (∃ f : TopologicalIndex, ∃ G : SimpleGraph (Fin 8),
      0 < f.valV1 ∧ 0 < f.valV2 ∧ f.valV5 = 0 ∧ G ∈ familyF6 (Fin 8)) ∧
    (∃ f : TopologicalIndex, ∃ G : SimpleGraph (Fin 8),
      0 < f.valV3 ∧ 0 < f.valV6 ∧ f.valV5 + f.valV7 = 2 * f.valV6 ∧ G ∈ familyF7 (Fin 8)) ∧
    (∃ f : TopologicalIndex, ∃ G : SimpleGraph (Fin 8),
      0 < f.valV3 ∧ 0 < f.valV6 ∧ f.valV5 + f.valV7 = 4 * f.valV6 ∧ G ∈ familyF8 (Fin 8)) ∧
    (∃ f : TopologicalIndex, ∃ G : SimpleGraph (Fin 8),
      0 < f.valV1 ∧ 0 < f.valV2 ∧ f.valV5 < 0 ∧ G ∈ familyF9 (Fin 8)) ∧
    (∃ G : SimpleGraph (Fin 10),
      G ∈ extremalSet (Fin 10) rrRandicIndex ∧ G ∉ extremalSet (Fin 10) aZagrebIndex) ∧
    (∃ G : SimpleGraph (Fin 8),
      G ∈ familyF10 (Fin 8) ∧ G ∈ familyF11 (Fin 8) ∧ G ∈ extremalSet (Fin 8) albertsonIndex) ∧
    (∃ G : SimpleGraph (CyclePlusMatchingVert 8 8),
      G ∈ familyF1 (CyclePlusMatchingVert 8 8) ∩ familyF3 (CyclePlusMatchingVert 8 8) ∧
      ∀ f ∈ twentyNineIndices, G ∈ extremalSet (CyclePlusMatchingVert 8 8) f) := by
  obtain ⟨G6, hG6, _⟩ := exists_mem_familyF6 (V := Fin 8) (m := 8) (by simp) (by simp) (by simp)
  obtain ⟨G7, hG7, _⟩ := exists_mem_familyF7 (V := Fin 8) (m := 8) (by simp) (by simp) (by simp)
  obtain ⟨G8, hG8, _⟩ := exists_mem_familyF8 (V := Fin 8) (m := 8) (by simp) (by simp) (by simp)
  obtain ⟨G9, hG9, _⟩ := exists_mem_familyF9 (V := Fin 8) (m := 8) (by simp) (by simp) (by simp)
  obtain ⟨G10, hG10, _⟩ := exists_mem_familyF10 (V := Fin 8) (m := 8) (by simp) (by simp) (by simp)
  obtain ⟨Grr, hGrr_max, hGrr_na, hGrr_n10⟩ :=
    exists_maximizes_rrRandicIndex_not_mem_aZagrebMaxFamily_and_not_mem_familyF10
      (V := Fin 10) (by simp)
  have hF1_exp : explicitF1Graph 8 8 ∈ familyF1 (CyclePlusMatchingVert 8 8) :=
    explicitF1Graph_mem_familyF1 ⟨4, rfl⟩ (by decide) (by decide) (by decide)
  have hF1_chem : IsChemicalGraph (explicitF1Graph 8 8) := ((mem_familyF1_iff _).mp hF1_exp).1
  have hcard8 : Fintype.card (CyclePlusMatchingVert 8 8) = 8 := by decide
  have hF1_cnts := ((mem_familyF1_iff _).mp hF1_exp).2
  have hev8 : Even (Fintype.card (CyclePlusMatchingVert 8 8)) := by rw [hcard8]; exact ⟨4, rfl⟩
  rw [inFamilyF1Counts_def] at hF1_cnts
  simp only [hev8, ↓reduceIte] at hF1_cnts
  have h29 := mem_familyF1_inter_familyF3_and_extremal_twentyNineIndices hF1_chem
    hev8 hF1_cnts.1 hF1_cnts.2.1 hF1_cnts.2.2.1 hF1_cnts.2.2.2.1 hF1_cnts.2.2.2.2
  refine ⟨⟨sigmaTopIndex, G6, sigmaTopIndex_discriminants.1.1, sigmaTopIndex_discriminants.1.2.1,
      sigmaTopIndex_discriminants.1.2.2, hG6⟩,
    ⟨sigmaTopIndex.compl, G7, sigmaTopIndex_discriminants.2.1, sigmaTopIndex_discriminants.2.2.1,
      sigmaTopIndex_discriminants.2.2.2, hG7⟩,
    ⟨abcIndex.compl, G8, abcIndex_discriminants.2.1, abcIndex_discriminants.2.2.1,
      abcIndex_discriminants.2.2.2, hG8⟩,
    ⟨abcIndex, G9, abcIndex_discriminants.1.1, abcIndex_discriminants.1.2.1,
      abcIndex_discriminants.1.2.2, hG9⟩,
    ⟨Grr, Or.inl hGrr_max, by
      rw [extremalSet_aZagrebIndex]; exact fun h ↦ h.elim hGrr_na hGrr_n10⟩,
    ⟨G10, hG10, familyF10_subset_familyF11 (Fin 8) hG10, by
      rw [extremalSet_albertsonIndex]; exact Or.inl (familyF10_subset_familyF11 (Fin 8) hG10)⟩,
    ⟨explicitF1Graph 8 8, h29⟩⟩

end Papers.arxiv_2501_02246
