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

public import Papers.arxiv_2501_02246.SwitchingLemmas
public import Papers.arxiv_2501_02246.FamilyRealizability
public import Papers.arxiv_2501_02246.Indices

/-!
# Additional Extremal Chemical Graph Families (`F₆`–`F₉`) for `Sigma` and `ABC`

Complete characterizations of the chemical graphs maximizing, minimizing, and extremal for indices
in the additional regimes `F₆`–`F₉`, specializing to the `Sigma` irregularity (`F₆ ∪ F₇`) and
atom-bond connectivity (`ABC`, `F₈ ∪ F₉`) indices, together with reusable equal-size constancy,
`(9 ≤ m)` count-transform, and `x₁₃ = 0` reduction lemmas for `F₈`, proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2501_02246.maximizes_iff_mem_familyF6`: characterization of `familyF6 V` under
  `0 < V₁`, `0 < V₂`, and `V₅ = 0`.
- `Papers.arxiv_2501_02246.maximizes_iff_mem_familyF7`: characterization of `familyF7 V` under
  `0 < V₃`, `0 < V₆`, and `V₅ + V₇ = 2 V₆`.
- `Papers.arxiv_2501_02246.maximizes_sigmaTopIndex_iff`,
  `Papers.arxiv_2501_02246.minimizes_sigmaTopIndex_iff`,
  `Papers.arxiv_2501_02246.extremalSet_sigmaTopIndex`: extremal characterizations of `Sigma`.
- `Papers.arxiv_2501_02246.evalCounts_const_on_inFamilyF8Counts`,
  `Papers.arxiv_2501_02246.evalCounts_const_on_familyF8`,
  `Papers.arxiv_2501_02246.edgeCounts_akTransform_to_inFamilyF8Counts_of_nine_le`,
  `Papers.arxiv_2501_02246.graph_akTransform_to_inFamilyF8Counts_of_nine_le`,
  `Papers.arxiv_2501_02246.mem_familyF8_of_evalGraph_ge_and_x13_eq_zero`: reusable `F₈`
  constancy, `(9 ≤ m)` transform, and `x₁₃ = 0` optimality reduction helpers.
- `Papers.arxiv_2501_02246.maximizes_iff_mem_familyF8`: characterization of `familyF8 V` under
  `0 < V₃`, `0 < V₆`, and `V₅ + V₇ = 4 V₆`.
- `Papers.arxiv_2501_02246.maximizes_iff_mem_familyF9`: characterization of `familyF9 V` under
  `0 < V₁`, `0 < V₂`, and `V₅ < 0`.
- `Papers.arxiv_2501_02246.maximizes_abcIndex_iff`,
  `Papers.arxiv_2501_02246.minimizes_abcIndex_iff`,
  `Papers.arxiv_2501_02246.extremalSet_abcIndex`: extremal characterizations of `ABC`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2501.02246v1`), Section 5.2:
- Theorem 14: `maximizes_iff_mem_familyF6`.
- Theorem 15: `maximizes_iff_mem_familyF7`.
- Corollary 16: `maximizes_sigmaTopIndex_iff`,
  `minimizes_sigmaTopIndex_iff`, and `extremalSet_sigmaTopIndex`.
- Theorem 17: `maximizes_iff_mem_familyF8` (via
  `mem_familyF8_of_evalGraph_ge_and_x13_eq_zero`, `evalCounts_const_on_familyF8`, and
  `edgeCounts_akTransform_to_inFamilyF8Counts_of_nine_le`).
- Theorem 18: `maximizes_iff_mem_familyF9`.
- Corollary 19: `maximizes_abcIndex_iff`, `minimizes_abcIndex_iff`, and
  `extremalSet_abcIndex`.

## Formalization Notes

None (when `m + 1 = n ≥ 10` in the `n₃ = 0` branch of `\label{thm_F8}`, comparing `P_n` against
an equal-size `F₈` graph uses `(1 + ⌊(n - 10) / 3⌋)` steps of value `V₆ > 0` so the general
`n ≥ 10` comparison covers `n ≥ 13` as well as `10 ≤ n ≤ 12`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2501_02246

/-! ### 1. Shared Backward-Direction and Transform Helpers -/

private lemma maximizes_iff_of_forward_aux {V : Type*} [Fintype V] {f : TopologicalIndex}
    {S : Set (SimpleGraph V)} (hS_chem : ∀ G ∈ S, IsChemicalGraph G)
    (hfwd : ∀ H : SimpleGraph V, Maximizes f H → H ∈ S)
    (hconst : ∀ H₁ ∈ S, ∀ H₂ ∈ S,
      H₁.edgeSet.ncard = H₂.edgeSet.ncard → f.evalGraph H₁ = f.evalGraph H₂)
    (G : SimpleGraph V) : Maximizes f G ↔ G ∈ S := by
  classical
  refine ⟨hfwd G, fun hGS ↦ ?_⟩
  have hG_chem : IsChemicalGraph G := hS_chem G hGS
  let F : Finset (SimpleGraph V) := (Set.toFinite
    {H : SimpleGraph V | IsChemicalGraph H ∧ H.edgeSet.ncard = G.edgeSet.ncard}).toFinset
  have hG_mem : G ∈ F := (Set.Finite.mem_toFinset _).mpr ⟨hG_chem, rfl⟩
  obtain ⟨G₀, hG₀_mem, hG₀_max⟩ := Finset.exists_max_image F f.evalGraph ⟨G, hG_mem⟩
  obtain ⟨hG₀_chem, hG₀_size⟩ := (Set.Finite.mem_toFinset _).mp hG₀_mem
  have hmax₀ : Maximizes f G₀ := (maximizes_def f G₀).mpr ⟨hG₀_chem, fun H hH hmH ↦
    hG₀_max H ((Set.Finite.mem_toFinset _).mpr ⟨hH, hmH.trans hG₀_size⟩)⟩
  have heq : f.evalGraph G₀ = f.evalGraph G := hconst G₀ (hfwd G₀ hmax₀) G hGS hG₀_size
  refine (maximizes_def f G).mpr ⟨hG_chem, fun H hH hmH ↦ ?_⟩
  rw [← heq]
  exact hG₀_max H ((Set.Finite.mem_toFinset _).mpr ⟨hH, hmH⟩)

private lemma extremalSet_eq_union_aux {V : Type*} [Fintype V] {f : TopologicalIndex}
    {A B : Set (SimpleGraph V)} (hmax : ∀ G, Maximizes f G ↔ G ∈ A)
    (hmin : ∀ G, Maximizes f.compl G ↔ G ∈ B) :
    extremalSet V f = A ∪ B := by
  ext G
  simp only [mem_extremalSet_iff, isExtremal_def, Set.mem_union, hmax G, hmin G]

private lemma extract_toIntVec_aux {x : EdgeCounts} {a12 a13 a22 a23 a33 : ℤ}
    (h : x.toIntVec = ⟨a12, a13, a22, a23, a33⟩) :
    (x.x12 : ℤ) = a12 ∧ (x.x13 : ℤ) = a13 ∧ (x.x22 : ℤ) = a22 ∧
      (x.x23 : ℤ) = a23 ∧ (x.x33 : ℤ) = a33 :=
  ⟨congrArg IntEdgeVec.a12 h, congrArg IntEdgeVec.a13 h, congrArg IntEdgeVec.a22 h,
    congrArg IntEdgeVec.a23 h, congrArg IntEdgeVec.a33 h⟩

private lemma evalGraph_gt_of_akTransform_aux {V : Type*} {f : TopologicalIndex}
    {G G' : SimpleGraph V} {A : IntEdgeVec} {k : ℤ} (hk : 0 < k) (hA : 0 < f.evalInt A)
    (hx' : (edgeCounts G').toIntVec = akTransform A k (edgeCounts G).toIntVec) :
    f.evalGraph G < f.evalGraph G' := by
  rw [TopologicalIndex.evalGraph_def, TopologicalIndex.evalGraph_def,
    ← TopologicalIndex.evalInt_toIntVec, ← TopologicalIndex.evalInt_toIntVec, hx',
    TopologicalIndex.evalInt_akTransform]
  have hm : (0 : ℝ) < (k : ℝ) * f.evalInt A := mul_pos (by exact_mod_cast hk) hA
  linarith only [hm]

private lemma evalGraph_gt_of_two_akTransforms_aux {V : Type*} {f : TopologicalIndex}
    {G G' : SimpleGraph V} {A₁ A₂ : IntEdgeVec} {k₁ k₂ : ℤ}
    (hpos : 0 < k₁ + k₂) (hV6 : 0 < f.valV6)
    (hA₁ : f.evalInt A₁ = f.valV6) (hA₂ : f.evalInt A₂ = f.valV6)
    (hx' : (edgeCounts G').toIntVec =
      akTransform A₂ k₂ (akTransform A₁ k₁ (edgeCounts G).toIntVec)) :
    f.evalGraph G < f.evalGraph G' := by
  rw [TopologicalIndex.evalGraph_def, TopologicalIndex.evalGraph_def,
    ← TopologicalIndex.evalInt_toIntVec, ← TopologicalIndex.evalInt_toIntVec, hx',
    TopologicalIndex.evalInt_akTransform, TopologicalIndex.evalInt_akTransform, hA₁, hA₂]
  have hk : (0 : ℝ) < ((k₁ + k₂ : ℤ) : ℝ) := by exact_mod_cast hpos
  have hm : (0 : ℝ) < ((k₁ : ℝ) + (k₂ : ℝ)) * f.valV6 :=
    mul_pos (by push_cast at hk; exact hk) hV6
  linarith only [hm]

private lemma edgeCounts_of_iso_pathGraph_aux {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hn7 : 7 ≤ Fintype.card V) (hiso : Nonempty (G ≃g SimpleGraph.pathGraph (Fintype.card V))) :
    edgeCounts G = ⟨2, 0, G.edgeSet.ncard - 2, 0, 0⟩ := by
  obtain ⟨iso⟩ := hiso
  rw [Iso.edgeCounts_eq iso, edgeCounts_pathGraph (by omega),
    Iso.ncard_edgeSet_eq iso, ncard_edgeSet_pathGraph (by omega)]
  congr 1

private lemma evalInt_vec_eq_of_2 {f : TopologicalIndex}
    (hrel : f.valV5 + f.valV7 = 2 * f.valV6) :
    f.evalInt ⟨0, 0, 1, -2, 1⟩ = f.valV6 ∧ f.evalInt ⟨-1, 0, 3, -1, -1⟩ = f.valV6 := by
  simp only [TopologicalIndex.evalInt_mk]
  rw [TopologicalIndex.valV5_def, TopologicalIndex.valV6_def, TopologicalIndex.valV7_def] at *
  push_cast; exact ⟨by linarith, by linarith⟩

private lemma evalInt_vec_eq_of_4 {f : TopologicalIndex}
    (hrel : f.valV5 + f.valV7 = 4 * f.valV6) :
    f.evalInt ⟨0, 0, 1, -2, 1⟩ = f.valV6 ∧ f.evalInt ⟨1, 0, -3, 1, 1⟩ = f.valV6 ∧
    f.evalInt ⟨2, 0, -7, 4, 1⟩ = f.valV6 ∧ f.evalInt ⟨1, 0, -1, -3, 3⟩ = 3 * f.valV6 ∧
    f.evalInt ⟨1, 0, -2, -1, 2⟩ = 2 * f.valV6 := by
  simp only [TopologicalIndex.evalInt_mk]
  rw [TopologicalIndex.valV5_def, TopologicalIndex.valV6_def, TopologicalIndex.valV7_def] at *
  push_cast
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-! ### 2. Family `F₆`, Family `F₇`, and `Sigma` Extremal Graphs -/

/-- A chemical graph maximizes `f` whenever `0 < f.valV1`, `0 < f.valV2`, and `f.valV5 = 0`
if and only if it belongs to `familyF6 V`. -/
theorem maximizes_iff_mem_familyF6 {V : Type*} [Fintype V] {f : TopologicalIndex}
    (hV1 : 0 < f.valV1) (hV2 : 0 < f.valV2) (hV5 : f.valV5 = 0) (G : SimpleGraph V) :
    Maximizes f G ↔ G ∈ familyF6 V := by
  refine maximizes_iff_of_forward_aux (fun _ hH ↦ ((mem_familyF6_iff _).mp hH).1)
    (fun H hmax ↦ ?_) (fun H₁ hH₁ H₂ hH₂ hm ↦ ?_) G
  · obtain ⟨hH_chem, _⟩ := (maximizes_def f H).mp hmax
    obtain ⟨hx12, hx22⟩ := edgeCounts_x12_eq_zero_and_x22_eq_zero_of_maximizes hV1 hV2 hmax
    have h6 := hH_chem.six_mul_card_eq
    have hsum := hH_chem.ncard_edgeSet_eq_sum
    rw [mem_familyF6_iff, inFamilyF6Counts_iff_int]
    refine ⟨hH_chem, ((edgeCounts H).x13 : ℤ), Int.natCast_nonneg _, by omega, by omega, ?_⟩
    rw [EdgeCounts.toIntVec_def]; ext <;> dsimp only <;> omega
  · rw [mem_familyF6_iff, inFamilyF6Counts_iff_int] at hH₁ hH₂
    obtain ⟨_, a₁, _, _, _, hv₁⟩ := hH₁
    obtain ⟨_, a₂, _, _, _, hv₂⟩ := hH₂
    have hev : ∀ (H' : SimpleGraph V) (a : ℤ),
        (edgeCounts H').toIntVec =
          ⟨0, a, 0, 6 * (Fintype.card V : ℤ) - 4 * (H'.edgeSet.ncard : ℤ) - 4 * a,
            5 * (H'.edgeSet.ncard : ℤ) - 6 * (Fintype.card V : ℤ) + 3 * a⟩ →
        f.evalGraph H' = f.c23 * (6 * (Fintype.card V : ℝ) - 4 * (H'.edgeSet.ncard : ℝ)) +
          f.c33 * (5 * (H'.edgeSet.ncard : ℝ) - 6 * (Fintype.card V : ℝ)) := by
      intro H' a hv'
      rw [TopologicalIndex.evalGraph_def, ← TopologicalIndex.evalInt_toIntVec, hv',
        TopologicalIndex.evalInt_mk, TopologicalIndex.valV5_def] at *
      push_cast; linear_combination (a : ℝ) * hV5
    rw [hev H₁ a₁ hv₁, hev H₂ a₂ hv₂, hm]

private lemma x13_eq_zero_of_inFamilyF7Counts {n m : ℕ} {x : EdgeCounts}
    (hx : InFamilyF7Counts n m x) : x.x13 = 0 := by
  rw [inFamilyF7Counts_def] at hx
  rcases hx with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h | h | ⟨_, h⟩⟩ | ⟨_, _, h | h⟩ <;>
    exact_mod_cast (extract_toIntVec_aux h).2.1

private lemma evalCounts_eq_of_ab_dominated_F7 {V : Type*} [Fintype V] {f : TopologicalIndex}
    (hV6 : 0 < f.valV6) (hrel : f.valV5 + f.valV7 = 2 * f.valV6) {H : SimpleGraph V}
    (hmax : Maximizes f H) (hx13 : (edgeCounts H).x13 = 0)
    {xT : EdgeCounts} (hxT : InFamilyF7Counts (Fintype.card V) H.edgeSet.ncard xT)
    (ha_le : xT.x12 ≤ (edgeCounts H).x12)
    (hb_le : xT.x23 + (edgeCounts H).x12 ≤ (edgeCounts H).x23 + xT.x12)
    (hne : (xT.x12, xT.x23) ≠ ((edgeCounts H).x12, (edgeCounts H).x23)) : False := by
  have hH_chem := (maximizes_def f H).mp hmax |>.1
  have hn7 := hH_chem.seven_le_card
  have hm1 := hH_chem.card_le_ncard_edgeSet_add_one
  have hm2 := ((isChemicalGraph_iff_nat H).mp hH_chem).2.2.1
  have h6 := hH_chem.six_mul_card_eq
  have hsum := hH_chem.ncard_edgeSet_eq_sum
  obtain ⟨xH, hxH_eq⟩ : ∃ x, edgeCounts H = x := ⟨_, rfl⟩
  have hxH13 := hx13
  rw [hxH_eq] at hxH13 h6 hsum ha_le hb_le hne
  obtain ⟨G', hG', hG'm, hG'x⟩ := exists_inFamilyF7_of_inFamilyF7Counts hn7 (by omega) hm2 hxT
  have hG'_chem := ((mem_familyF7_iff G').mp hG').1
  have h6T := hG'_chem.six_mul_card_eq
  have hmT := hG'_chem.ncard_edgeSet_eq_sum
  have hxT13 := x13_eq_zero_of_inFamilyF7Counts hxT
  rw [hG'x] at h6T; rw [hG'x, hG'm] at hmT
  let k1 : ℤ := ((xH.x23 : ℤ) - xH.x12 + xT.x12 - xT.x23) / 2
  let k2 : ℤ := (xH.x12 : ℤ) - xT.x12
  have hev_diff : 2 * k1 = (xH.x23 : ℤ) - xH.x12 + xT.x12 - xT.x23 := by dsimp [k1]; omega
  have hk1_nn : 0 ≤ k1 := by omega
  have hk2_nn : 0 ≤ k2 := by omega
  have hk_pos : 0 < k1 + k2 := by
    by_contra! hle
    exact hne (Prod.ext (by omega) (by omega))
  have hx2_eq : (edgeCounts G').toIntVec =
      akTransform ⟨-1, 0, 3, -1, -1⟩ k2
        (akTransform ⟨0, 0, 1, -2, 1⟩ k1 (edgeCounts H).toIntVec) := by
    rw [hG'x, hxH_eq, EdgeCounts.toIntVec_def, EdgeCounts.toIntVec_def,
      akTransform_def, akTransform_def]
    ext <;> dsimp only <;> omega
  obtain ⟨hvA, hvA'⟩ := evalInt_vec_eq_of_2 hrel
  have hle := hmax.2 G' hG'_chem hG'm
  have hgt := evalGraph_gt_of_two_akTransforms_aux hk_pos hV6 hvA hvA' hx2_eq
  linarith only [hle, hgt]

private lemma f7_dense_candidates {n m : ℕ} (hmgt : n + 1 < m) (hm2 : 2 * m + 3 ≤ 3 * n) :
    InFamilyF7Counts n m ⟨0, 0, 3 * n - 2 * m - 1, 2, 3 * m - 3 * n - 1⟩ ∧
    InFamilyF7Counts n m ⟨1, 0, 3 * n - 2 * m - 3, 1, 3 * m - 3 * n + 1⟩ := by
  refine ⟨Or.inr (Or.inr (Or.inr ⟨hmgt, hm2, Or.inl ?_⟩)),
      Or.inr (Or.inr (Or.inr ⟨hmgt, hm2, Or.inr ?_⟩))⟩ <;>
    · rw [EdgeCounts.toIntVec_def]; ext <;> dsimp <;> omega

private lemma f7_forward_cases {n m : ℕ} {x : EdgeCounts} (hm1 : n - 1 ≤ m)
    (hm2 : 2 * m + 3 ≤ 3 * n) (hx13 : x.x13 = 0)
    (h6 : 6 * n = 9 * x.x12 + 8 * x.x13 + 6 * x.x22 + 5 * x.x23 + 4 * x.x33)
    (hm : m = x.x12 + x.x13 + x.x22 + x.x23 + x.x33)
    (hxle : x.x12 ≤ x.x23) (hev : Even (x.x12 + x.x23))
    (hhansen : MeetsHansenConditions n m x)
    (hcontra : ∀ {xT : EdgeCounts}, InFamilyF7Counts n m xT →
      xT.x12 ≤ x.x12 → xT.x23 + x.x12 ≤ x.x23 + xT.x12 →
      (xT.x12, xT.x23) ≠ (x.x12, x.x23) → False) :
    InFamilyF7Counts n m x := by
  obtain ⟨n1, n2, n3, hn1, hn2, hn3, hnsum, hmsum, hc1, hc2, _, hc4, _⟩ := hhansen
  by_cases hm_sub : m = n - 1
  · have hxT : InFamilyF7Counts n m ⟨2, 0, m - 2, 0, 0⟩ :=
      Or.inl ⟨by omega, by rw [EdgeCounts.toIntVec_def]; ext <;> dsimp; omega⟩
    exact False.elim <| hcontra hxT (by dsimp; omega) (by dsimp; omega)
      (fun h ↦ by have := congrArg Prod.snd h; dsimp at this; omega)
  · by_cases hm_eq : m = n
    · by_cases hx12_0 : x.x12 = 0
      · refine Or.inr (Or.inl ⟨hm_eq, ?_⟩)
        rw [EdgeCounts.toIntVec_def]; ext <;> dsimp only <;> omega
      · have hxT : InFamilyF7Counts n m ⟨0, 0, m, 0, 0⟩ :=
          Or.inr (Or.inl ⟨hm_eq, by rw [EdgeCounts.toIntVec_def]; ext <;> dsimp⟩)
        exact False.elim <| hcontra hxT (by dsimp; omega) (by dsimp; omega)
          (fun h ↦ by have := congrArg Prod.fst h; dsimp at this; omega)
    · by_cases hm_add : m = n + 1
      · rcases (by omega : x.x12 = 0 ∨ x.x12 = 1 ∨ x.x12 = 2 ∨ 3 ≤ x.x12) with
            hx12 | hx12 | hx12 | hx12
        · have hn3_eq : n3 = 2 := by omega
          have hx33_le : x.x33 ≤ 1 := by
            have h := hc1 (by simp [hn3_eq]); rw [hn3_eq] at h; omega
          by_cases hx23_eq : x.x23 = 4
          · refine Or.inr (Or.inr (Or.inl ⟨hm_add, Or.inl ?_⟩))
            rw [EdgeCounts.toIntVec_def]; ext <;> dsimp only <;> omega
          · have hxT : InFamilyF7Counts n m ⟨0, 0, m - 5, 4, 1⟩ := Or.inr (Or.inr (Or.inl ⟨hm_add,
              Or.inl (by rw [EdgeCounts.toIntVec_def]; ext <;> dsimp; omega)⟩))
            exact False.elim <| hcontra hxT (by dsimp; omega) (by dsimp; omega)
              (fun h ↦ by have := congrArg Prod.snd h; dsimp at this; omega)
        · have hn3_eq : n3 = 3 := by omega
          have hx33_le : x.x33 ≤ 3 := by
            have h := hc1 (by simp [hn3_eq]); rw [hn3_eq] at h; omega
          by_cases hx23_eq : x.x23 = 3
          · refine Or.inr (Or.inr (Or.inl ⟨hm_add, Or.inr (Or.inl ?_)⟩))
            rw [EdgeCounts.toIntVec_def]; ext <;> dsimp only <;> omega
          · have hxT : InFamilyF7Counts n m ⟨1, 0, m - 7, 3, 3⟩ := Or.inr (Or.inr (Or.inl ⟨hm_add,
              Or.inr (Or.inl (by rw [EdgeCounts.toIntVec_def]; ext <;> dsimp; omega))⟩))
            exact False.elim <| hcontra hxT (by dsimp; omega) (by dsimp; omega)
              (fun h ↦ by have := congrArg Prod.snd h; dsimp at this; omega)
        · have hn8 : 8 ≤ n := by
            by_contra hn_lt
            have hn2_eq : n2 = 1 := by omega
            have hx22_0 : x.x22 = 0 := by
              have h := hc2 (by simp [hn2_eq]); rw [hn2_eq] at h; omega
            omega
          by_cases hx23_eq : x.x23 = 2
          · refine Or.inr (Or.inr (Or.inl ⟨hm_add, Or.inr (Or.inr ⟨hn8, ?_⟩)⟩))
            rw [EdgeCounts.toIntVec_def]; ext <;> dsimp only <;> omega
          · have hxT : InFamilyF7Counts n m ⟨2, 0, m - 9, 2, 5⟩ := Or.inr (Or.inr (Or.inl ⟨hm_add,
              Or.inr (Or.inr ⟨hn8, by
                rw [EdgeCounts.toIntVec_def]; ext <;> dsimp; omega⟩)⟩))
            exact False.elim <| hcontra hxT (by dsimp; omega) (by dsimp; omega)
              (fun h ↦ by have := congrArg Prod.snd h; dsimp at this; omega)
        · have hn8 : 8 ≤ n := by omega
          have hxT : InFamilyF7Counts n m ⟨2, 0, m - 9, 2, 5⟩ := Or.inr (Or.inr (Or.inl ⟨hm_add,
            Or.inr (Or.inr ⟨hn8, by rw [EdgeCounts.toIntVec_def]; ext <;> dsimp; omega⟩)⟩))
          exact False.elim <| hcontra hxT (by dsimp; omega) (by dsimp; omega)
            (fun h ↦ by have := congrArg Prod.fst h; dsimp at this; omega)
      · have hmgt : n + 1 < m := by omega
        obtain ⟨hxT0, hxT1⟩ := f7_dense_candidates hmgt hm2
        rcases (by omega : x.x12 = 0 ∨ x.x12 = 1 ∨ 2 ≤ x.x12) with hx12 | hx12 | hx12
        · have hx23_ne : x.x23 ≠ 0 := by
            intro hx0
            have hdn : min n2 1 + min n3 1 ≤ 1 := by simpa [deltaIndicator_eq_min, hx0] using hc4
            rcases (by omega : n2 = 0 ∨ n3 = 0) with rfl | rfl <;> omega
          obtain ⟨t, ht⟩ := hev
          have hx23_ge : 2 ≤ x.x23 := by omega
          by_cases hx23_eq : x.x23 = 2
          · refine Or.inr (Or.inr (Or.inr ⟨hmgt, hm2, Or.inl ?_⟩))
            rw [EdgeCounts.toIntVec_def]; ext <;> dsimp only <;> omega
          · exact False.elim <| hcontra hxT0 (by dsimp; omega) (by dsimp; omega)
              (fun h ↦ by have := congrArg Prod.snd h; dsimp at this; omega)
        · by_cases hx23_eq : x.x23 = 1
          · refine Or.inr (Or.inr (Or.inr ⟨hmgt, hm2, Or.inr ?_⟩))
            rw [EdgeCounts.toIntVec_def]; ext <;> dsimp only <;> omega
          · exact False.elim <| hcontra hxT1 (by dsimp; omega) (by dsimp; omega)
              (fun h ↦ by have := congrArg Prod.snd h; dsimp at this; omega)
        · exact False.elim <| hcontra hxT1 (by dsimp; omega) (by dsimp; omega)
            (fun h ↦ by have := congrArg Prod.fst h; dsimp at this; omega)

private lemma evalCounts_const_on_inFamilyF7Counts {f : TopologicalIndex}
    (hrel : f.valV5 + f.valV7 = 2 * f.valV6) {n m : ℕ} {x y : EdgeCounts}
    (hx : InFamilyF7Counts n m x) (hy : InFamilyF7Counts n m y) :
    f.evalCounts x = f.evalCounts y := by
  rw [inFamilyF7Counts_def] at hx hy
  rw [← TopologicalIndex.evalInt_toIntVec, ← TopologicalIndex.evalInt_toIntVec]
  rw [TopologicalIndex.valV5_def, TopologicalIndex.valV6_def, TopologicalIndex.valV7_def] at hrel
  rcases hx with ⟨hm1, hv1⟩ | ⟨hm1, hv1⟩ | ⟨hm1, hv1⟩ | ⟨hm1, _, hv1⟩ <;>
      rcases hy with ⟨hm2, hv2⟩ | ⟨hm2, hv2⟩ | ⟨hm2, hv2⟩ | ⟨hm2, _, hv2⟩ <;>
      try (exfalso; omega)
  · rw [hv1, hv2]
  · rw [hv1, hv2]
  · rcases hv1 with hv1 | hv1 | ⟨_, hv1⟩ <;> rcases hv2 with hv2 | hv2 | ⟨_, hv2⟩ <;>
      rw [hv1, hv2] <;> simp only [TopologicalIndex.evalInt_mk] <;> push_cast <;> linarith
  · rcases hv1 with hv1 | hv1 <;> rcases hv2 with hv2 | hv2 <;>
      rw [hv1, hv2] <;> simp only [TopologicalIndex.evalInt_mk] <;> push_cast <;> linarith

/-- A chemical graph maximizes `f` whenever `0 < f.valV3`, `0 < f.valV6`, and
`f.valV5 + f.valV7 = 2 * f.valV6` if and only if it belongs to `familyF7 V`. -/
theorem maximizes_iff_mem_familyF7 {V : Type*} [Fintype V] {f : TopologicalIndex}
    (hV3 : 0 < f.valV3) (hV6 : 0 < f.valV6) (hrel : f.valV5 + f.valV7 = 2 * f.valV6)
    (G : SimpleGraph V) : Maximizes f G ↔ G ∈ familyF7 V := by
  refine maximizes_iff_of_forward_aux (fun _ hH ↦ ((mem_familyF7_iff _).mp hH).1)
    (fun H hmax ↦ ?_) (fun _ hH₁ _ hH₂ hm ↦ ?_) G
  · obtain ⟨hH_chem, _⟩ := (maximizes_def f H).mp hmax
    have hx13 := edgeCounts_x13_eq_zero_of_maximizes hV3 hmax
    have hn7 := hH_chem.seven_le_card
    have hm1 := hH_chem.card_le_ncard_edgeSet_add_one
    have hm2 := ((isChemicalGraph_iff_nat H).mp hH_chem).2.2.1
    by_cases hiso : Nonempty (H ≃g SimpleGraph.pathGraph (Fintype.card V))
    · have hm_sub : H.edgeSet.ncard = Fintype.card V - 1 := by
        obtain ⟨iso⟩ := hiso
        exact (Iso.ncard_edgeSet_eq iso).trans (ncard_edgeSet_pathGraph (by omega))
      refine (mem_familyF7_iff H).mpr ⟨hH_chem, Or.inl ⟨by omega, ?_⟩⟩
      rw [edgeCounts_of_iso_pathGraph_aux hn7 hiso, EdgeCounts.toIntVec_def]
      ext <;> dsimp; omega
    · refine (mem_familyF7_iff H).mpr ⟨hH_chem, f7_forward_cases (by omega) hm2 hx13
        hH_chem.six_mul_card_eq hH_chem.ncard_edgeSet_eq_sum
        (hH_chem.x12_le_x23_of_not_iso_pathGraph hiso) hH_chem.even_x12_add_x23
        hH_chem.meetsHansenConditions fun {xT} hxT ha hb hne ↦
          evalCounts_eq_of_ab_dominated_F7 hV6 hrel hmax hx13 hxT ha hb hne⟩
  · rw [mem_familyF7_iff] at hH₁ hH₂
    rw [TopologicalIndex.evalGraph_def, TopologicalIndex.evalGraph_def]
    exact evalCounts_const_on_inFamilyF7Counts hrel hH₁.2 (hm ▸ hH₂.2)

/-- A chemical graph maximizes `sigmaTopIndex` if and only if it belongs to `familyF6 V`. -/
theorem maximizes_sigmaTopIndex_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Maximizes sigmaTopIndex G ↔ G ∈ familyF6 V :=
  let h := sigmaTopIndex_discriminants.1
  maximizes_iff_mem_familyF6 h.1 h.2.1 h.2.2 G

/-- A chemical graph minimizes `sigmaTopIndex` if and only if it belongs to `familyF7 V`. -/
theorem minimizes_sigmaTopIndex_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Minimizes sigmaTopIndex G ↔ G ∈ familyF7 V := by
  rw [← maximizes_compl_iff_minimizes]
  let h := sigmaTopIndex_discriminants.2
  exact maximizes_iff_mem_familyF7 h.1 h.2.1 h.2.2 G

/-- The set of extremal chemical graphs on `V` for `sigmaTopIndex` is `familyF6 V ∪ familyF7 V`. -/
theorem extremalSet_sigmaTopIndex (V : Type*) [Fintype V] :
    extremalSet V sigmaTopIndex = familyF6 V ∪ familyF7 V :=
  extremalSet_eq_union_aux (fun G ↦ maximizes_sigmaTopIndex_iff G)
    (fun G ↦ by simpa only [maximizes_compl_iff_minimizes] using minimizes_sigmaTopIndex_iff G)

/-! ### 3. Reusable `F₈` Constancy, Transform (`9 ≤ m`), and Reduction Helpers -/

/-- Any topological index satisfying `f.valV5 + f.valV7 = 4 * f.valV6` takes the same value on
any two edge-count records in `InFamilyF8Counts n m`. -/
theorem evalCounts_const_on_inFamilyF8Counts {f : TopologicalIndex}
    (hrel : f.valV5 + f.valV7 = 4 * f.valV6) {n m : ℕ} {x y : EdgeCounts}
    (hx : InFamilyF8Counts n m x) (hy : InFamilyF8Counts n m y) :
    f.evalCounts x = f.evalCounts y := by
  rw [inFamilyF8Counts_iff_int] at hx hy
  rw [← TopologicalIndex.evalInt_toIntVec, ← TopologicalIndex.evalInt_toIntVec]
  rw [TopologicalIndex.valV5_def, TopologicalIndex.valV6_def, TopologicalIndex.valV7_def] at hrel
  split_ifs at hx hy
  · rcases hx with hx | hx <;> rcases hy with hy | hy <;>
      rw [hx, hy] <;> simp only [TopologicalIndex.evalInt_mk] <;> push_cast <;> linarith
  · rw [hx, hy]
  · rw [hx, hy]
  · rw [hx, hy]

/-- If `f.valV5 + f.valV7 = 4 * f.valV6`, then `f.evalGraph` is constant across equal-size
graphs in `familyF8 V`. -/
theorem evalCounts_const_on_familyF8 {V : Type*} [Fintype V] {f : TopologicalIndex}
    (hrel : f.valV5 + f.valV7 = 4 * f.valV6) {G H : SimpleGraph V}
    (hG : G ∈ familyF8 V) (hH : H ∈ familyF8 V) (hm : G.edgeSet.ncard = H.edgeSet.ncard) :
    f.evalGraph G = f.evalGraph H := by
  rw [mem_familyF8_iff] at hG hH
  rw [TopologicalIndex.evalGraph_def, TopologicalIndex.evalGraph_def]
  exact evalCounts_const_on_inFamilyF8Counts hrel hG.2 (hm ▸ hH.2)

private lemma inFamilyF8Counts_of_nine_le_triple {n m a b c : ℕ} (hm9 : 9 ≤ m)
    (hb : b < 3) (h6 : 6 * n = 14 * a + 6 * b + 4 * c) (hm : m = 2 * a + b + c) :
    InFamilyF8Counts n m ⟨a, 0, b, a, c⟩ := by
  rw [inFamilyF8Counts_iff_int]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  split_ifs
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · have hm_mod : (m : ℤ) = 3 * (2 * (n : ℤ) - (m : ℤ) - 2 * (a : ℤ) - (b : ℤ)) + (b : ℤ) := by
      omega
    have ha : (a : ℤ) = (3 * (n : ℤ) - 2 * (m : ℤ)) / 3 := by omega
    have hb' : (b : ℤ) = ((m % 3 : ℕ) : ℤ) := by omega
    have hc : (c : ℤ) = (7 * (m : ℤ) - 6 * (n : ℤ)) / 3 := by omega
    rw [EdgeCounts.toIntVec_def]
    ext <;> dsimp <;> first | exact ha | exact hb' | exact hc

/-- Pure `EdgeCounts`/`IntEdgeVec` reduction for `9 ≤ m`: given an `(n, m)`-count vector `x` with
`x₁₃ = 0`, `x₁₂ ≤ x₂₃`, and `Even (x₁₂ + x₂₃)`, applying `(0, 0, 1, -2, 1)` `(x₂₃ - x₁₂) / 2`
times and `(1, 0, -3, 1, 1)` `x'₂₂ / 3` times yields a count vector `x''` in `InFamilyF8Counts n m`
whose value under `f` increases by `((x₂₃ - x₁₂) / 2 + x'₂₂ / 3) * f.valV6` whenever
`f.valV5 + f.valV7 = 4 * f.valV6`. -/
theorem edgeCounts_akTransform_to_inFamilyF8Counts_of_nine_le {f : TopologicalIndex}
    (hrel : f.valV5 + f.valV7 = 4 * f.valV6) {n m : ℕ} (hm9 : 9 ≤ m)
    {x : EdgeCounts} (hx13 : x.x13 = 0) (hle : x.x12 ≤ x.x23) (hev : Even (x.x12 + x.x23))
    (h6 : 6 * n = 9 * x.x12 + 6 * x.x22 + 5 * x.x23 + 4 * x.x33)
    (hm : m = x.x12 + x.x22 + x.x23 + x.x33) :
    let k1 : ℕ := (x.x23 - x.x12) / 2
    let k2 : ℕ := (x.x22 + k1) / 3
    let x1 : EdgeCounts := ⟨x.x12, 0, x.x22 + k1, x.x12, x.x33 + k1⟩
    let x2 : EdgeCounts := ⟨x.x12 + k2, 0, (x.x22 + k1) % 3, x.x12 + k2, x.x33 + k1 + k2⟩
    x1.toIntVec = akTransform ⟨0, 0, 1, -2, 1⟩ (k1 : ℤ) x.toIntVec ∧
    x2.toIntVec = akTransform ⟨1, 0, -3, 1, 1⟩ (k2 : ℤ) x1.toIntVec ∧
    InFamilyF8Counts n m x2 ∧
    f.evalCounts x2 = f.evalCounts x + ((k1 : ℝ) + (k2 : ℝ)) * f.valV6 ∧
    (k1 = 0 ∧ k2 = 0 → InFamilyF8Counts n m x) := by
  intro k1 k2 x1 x2
  have hk1 : 2 * k1 = x.x23 - x.x12 := by obtain ⟨t, ht⟩ := hev; dsimp [k1]; omega
  have hx1_vec : x1.toIntVec = akTransform ⟨0, 0, 1, -2, 1⟩ (k1 : ℤ) x.toIntVec := by
    rw [EdgeCounts.toIntVec_def, EdgeCounts.toIntVec_def, akTransform_def]
    ext <;> dsimp [x1] <;> omega
  have hx2_vec : x2.toIntVec = akTransform ⟨1, 0, -3, 1, 1⟩ (k2 : ℤ) x1.toIntVec := by
    rw [EdgeCounts.toIntVec_def, EdgeCounts.toIntVec_def, akTransform_def]
    ext <;> dsimp [x2, x1, k2] <;> omega
  have hx2_F8 : InFamilyF8Counts n m x2 :=
    inFamilyF8Counts_of_nine_le_triple hm9 (Nat.mod_lt _ (by omega))
      (by dsimp [x2, k2]; omega) (by dsimp [x2, k2]; omega)
  obtain ⟨hvA, hvB, _, _, _⟩ := evalInt_vec_eq_of_4 hrel
  have heval : f.evalCounts x2 = f.evalCounts x + ((k1 : ℝ) + (k2 : ℝ)) * f.valV6 := by
    rw [← TopologicalIndex.evalInt_toIntVec, hx2_vec, TopologicalIndex.evalInt_akTransform,
      hx1_vec, TopologicalIndex.evalInt_akTransform, TopologicalIndex.evalInt_toIntVec, hvA, hvB]
    push_cast; ring
  refine ⟨hx1_vec, hx2_vec, hx2_F8, heval, fun ⟨hk1_0, hk2_0⟩ ↦ ?_⟩
  have hx_eq : x = x2 := by
    ext <;> dsimp [x2] <;> [omega; exact hx13; (dsimp [k2] at hk2_0; omega); omega; omega]
  rwa [hx_eq]

/-- Graph-level `(9 ≤ m)` count-transform reduction for a non-path chemical graph with `x₁₃ = 0`,
producing an `InFamilyF8Counts n m` count vector via `(0, 0, 1, -2, 1)` and `(1, 0, -3, 1, 1)`,
with zero transform counts if and only if `G ∈ familyF8 V`. -/
theorem graph_akTransform_to_inFamilyF8Counts_of_nine_le {V : Type*} [Fintype V]
    {f : TopologicalIndex} (hrel : f.valV5 + f.valV7 = 4 * f.valV6) {G : SimpleGraph V}
    (hG : IsChemicalGraph G) (hm9 : 9 ≤ G.edgeSet.ncard) (hx13 : (edgeCounts G).x13 = 0)
    (hnot : ¬ Nonempty (G ≃g SimpleGraph.pathGraph (Fintype.card V))) :
    let k1 : ℕ := ((edgeCounts G).x23 - (edgeCounts G).x12) / 2
    let k2 : ℕ := ((edgeCounts G).x22 + k1) / 3
    let x1 : EdgeCounts :=
      ⟨(edgeCounts G).x12, 0, (edgeCounts G).x22 + k1, (edgeCounts G).x12,
        (edgeCounts G).x33 + k1⟩
    let x2 : EdgeCounts :=
      ⟨(edgeCounts G).x12 + k2, 0, ((edgeCounts G).x22 + k1) % 3, (edgeCounts G).x12 + k2,
        (edgeCounts G).x33 + k1 + k2⟩
    x1.toIntVec = akTransform ⟨0, 0, 1, -2, 1⟩ (k1 : ℤ) (edgeCounts G).toIntVec ∧
    x2.toIntVec = akTransform ⟨1, 0, -3, 1, 1⟩ (k2 : ℤ) x1.toIntVec ∧
    InFamilyF8Counts (Fintype.card V) G.edgeSet.ncard x2 ∧
    f.evalInt x2.toIntVec = f.evalGraph G + ((k1 : ℝ) + (k2 : ℝ)) * f.valV6 ∧
    (k1 = 0 ∧ k2 = 0 ↔ G ∈ familyF8 V) := by
  have hle := hG.x12_le_x23_of_not_iso_pathGraph hnot
  have hev : Even ((edgeCounts G).x12 + (edgeCounts G).x23) := hG.even_x12_add_x23
  have h6 := hG.six_mul_card_eq
  have hsum := hG.ncard_edgeSet_eq_sum
  rw [hx13] at h6 hsum
  have base := edgeCounts_akTransform_to_inFamilyF8Counts_of_nine_le
    (n := Fintype.card V) (m := G.edgeSet.ncard) hrel hm9
    hx13 hle hev (by omega) (by omega)
  dsimp only at base ⊢
  rcases base with ⟨hx1, hx2, hF8, heval, hzero⟩
  rw [TopologicalIndex.evalInt_toIntVec, TopologicalIndex.evalGraph_def]
  refine ⟨hx1, hx2, hF8, heval, ⟨fun hk ↦ (mem_familyF8_iff G).mpr ⟨hG, hzero hk⟩, fun hGF8 ↦ ?_⟩⟩
  have hc := ((mem_familyF8_iff G).mp hGF8).2
  rw [inFamilyF8Counts_iff_int] at hc
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  split_ifs at hc
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · obtain ⟨h12, _, h22, h23, _⟩ := extract_toIntVec_aux hc
    have h12_23 : (edgeCounts G).x12 = (edgeCounts G).x23 := by omega
    have h22_lt : (edgeCounts G).x22 < 3 := by
      have := Nat.mod_lt G.edgeSet.ncard (by omega : 0 < 3); omega
    refine ⟨by omega, ?_⟩
    rw [show ((edgeCounts G).x23 - (edgeCounts G).x12) / 2 = 0 by omega, add_zero]
    exact Nat.div_eq_of_lt h22_lt

private lemma inFamilyF8Counts_of_small_m {f : TopologicalIndex}
    (hV6 : 0 < f.valV6) (hrel : f.valV5 + f.valV7 = 4 * f.valV6)
    {n m : ℕ} (hn7 : 7 ≤ n) (hm1 : n - 1 ≤ m) (hm8 : m ≤ 8) (hm2 : 2 * m + 3 ≤ 3 * n)
    {x : EdgeCounts} (hx13 : x.x13 = 0)
    (h6 : 6 * n = 9 * x.x12 + 8 * x.x13 + 6 * x.x22 + 5 * x.x23 + 4 * x.x33)
    (hm : m = x.x12 + x.x13 + x.x22 + x.x23 + x.x33)
    (hhansen : MeetsHansenConditions n m x)
    (hcontra : ∀ {xT : EdgeCounts} {A : IntEdgeVec},
      InFamilyF8Counts n m xT → 0 < f.evalInt A →
      xT.toIntVec = akTransform A 1 x.toIntVec → False) :
    InFamilyF8Counts n m x := by
  by_cases hc1_case : m + 1 = n ∧ n ∈ ({7, 8, 9} : Set ℕ)
  · obtain ⟨_, _, n3, _, _, hn3, _, _, hc1, _, _, _, _⟩ := hhansen
    have hn3_le : n3 ≤ 1 := by
      by_contra hn3_ge
      rcases (by omega : n3 = 2 ∨ 3 ≤ n3) with rfl | hn3_3
      · have h := hc1 (by simp)
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc1_case; omega
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc1_case; omega
    rw [inFamilyF8Counts_iff_int]; split_ifs
    rcases (by omega : n3 = 0 ∨ n3 = 1) with rfl | rfl
    · left; rw [EdgeCounts.toIntVec_def]; ext <;> dsimp <;> omega
    · have hx33 : x.x33 = 0 := by have h := hc1 (by simp); omega
      right; rw [EdgeCounts.toIntVec_def]; ext <;> dsimp <;> omega
  · obtain ⟨hv6A, hv13, hv27, hv113, hv121⟩ := evalInt_vec_eq_of_4 hrel
    by_cases hc2_case : m = n ∧ n ∈ ({7, 8} : Set ℕ)
    · obtain ⟨_, _, n3, _, _, hn3, _, _, hc1, _, _, _, _⟩ := hhansen
      have hn3_le : n3 ≤ 2 := by
        by_contra hn3_ge
        rcases (by omega : n3 = 3 ∨ 4 ≤ n3) with rfl | hn3_4
        · have h := hc1 (by simp)
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc2_case; omega
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc2_case; omega
      have hxT : InFamilyF8Counts n m ⟨2, 0, m - 7, 4, 1⟩ := by
        rw [inFamilyF8Counts_iff_int]; split_ifs
        rw [EdgeCounts.toIntVec_def]; ext <;> dsimp; omega
      rcases (by omega : n3 = 0 ∨ n3 = 1 ∨ n3 = 2) with rfl | rfl | rfl
      · exfalso; refine hcontra hxT (by rw [hv27]; exact hV6) ?_
        rw [EdgeCounts.toIntVec_def, EdgeCounts.toIntVec_def, akTransform_def]
        ext <;> dsimp <;> omega
      · exfalso; have hx33 : x.x33 = 0 := by have h := hc1 (by simp); omega
        refine hcontra hxT (by rw [hv13]; exact hV6) ?_
        rw [EdgeCounts.toIntVec_def, EdgeCounts.toIntVec_def, akTransform_def]
        ext <;> dsimp <;> omega
      · have hx33_le : x.x33 ≤ 1 := by have h := hc1 (by simp); omega
        rcases (by omega : x.x33 = 0 ∨ x.x33 = 1) with hx33 | hx33
        · exfalso; refine hcontra hxT (by rw [hv6A]; exact hV6) ?_
          rw [EdgeCounts.toIntVec_def, EdgeCounts.toIntVec_def, akTransform_def]
          ext <;> dsimp <;> omega
        · rw [inFamilyF8Counts_iff_int]; split_ifs
          rw [EdgeCounts.toIntVec_def]; ext <;> dsimp <;> omega
    · have h78 : n = 7 ∧ m = 8 := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc1_case hc2_case
        rcases (by omega : n = 7 ∨ n = 8 ∨ n = 9 ∨ 10 ≤ n) with rfl | rfl | rfl | hn10 <;> omega
      rcases h78 with ⟨rfl, rfl⟩
      obtain ⟨n1, n2, n3, hn1, hn2, hn3, hnsum, hmsum, hc1, hc2, _, hc4, _⟩ := hhansen
      simp only [deltaIndicator_eq_min] at hc4
      have hxT : InFamilyF8Counts 7 8 ⟨1, 0, 1, 3, 3⟩ := by
        rw [inFamilyF8Counts_iff_int]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        norm_num
      have hx12_le : x.x12 ≤ 1 := by
        by_contra hx12_ge
        have hx12_2 : x.x12 = 2 := by omega
        have hn2_eq : n2 = 1 := by omega
        have hx22_0 : x.x22 = 0 := by have h := hc2 (by simp [hn2_eq]); rw [hn2_eq] at h; omega
        omega
      rcases (by omega : x.x12 = 0 ∨ x.x12 = 1) with hx12 | hx12
      · have hn3_eq : n3 = 2 := by omega
        have hx33_le : x.x33 ≤ 1 := by have h := hc1 (by simp [hn3_eq]); rw [hn3_eq] at h; omega
        rcases (by omega : x.x33 = 0 ∨ x.x33 = 1) with hx33 | hx33
        · exact False.elim <| hcontra hxT (by rw [hv113]; linarith only [hV6]) <| by
            rw [EdgeCounts.toIntVec_def, EdgeCounts.toIntVec_def, akTransform_def]
            ext <;> dsimp <;> omega
        · exact False.elim <| hcontra hxT (by rw [hv121]; linarith only [hV6]) <| by
            rw [EdgeCounts.toIntVec_def, EdgeCounts.toIntVec_def, akTransform_def]
            ext <;> dsimp <;> omega
      · have hn3_eq : n3 = 3 := by omega
        have hx33_le : x.x33 ≤ 3 := by have h := hc1 (by simp [hn3_eq]); rw [hn3_eq] at h; omega
        rcases (by omega : x.x33 = 2 ∨ x.x33 = 3) with hx33 | hx33
        · exact False.elim <| hcontra hxT (by rw [hv6A]; exact hV6) <| by
            rw [EdgeCounts.toIntVec_def, EdgeCounts.toIntVec_def, akTransform_def]
            ext <;> dsimp <;> omega
        · rw [inFamilyF8Counts_iff_int]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          norm_num; ext <;> dsimp <;> omega

/-- Core `x₁₃ = 0` reduction for `familyF8 V`: if `0 < f.valV6`, `f.valV5 + f.valV7 = 4 * f.valV6`,
`G` is a chemical graph with `x₁₃ = 0`, and `f.evalGraph G` is at least `f.evalGraph H` for every
equal-size `H ∈ familyF8 V`, then `G ∈ familyF8 V`. -/
theorem mem_familyF8_of_evalGraph_ge_and_x13_eq_zero {V : Type*} [Fintype V]
    {f : TopologicalIndex} (hV6 : 0 < f.valV6) (hrel : f.valV5 + f.valV7 = 4 * f.valV6)
    {G : SimpleGraph V} (hG : IsChemicalGraph G) (hx13 : (edgeCounts G).x13 = 0)
    (hopt : ∀ H : SimpleGraph V, H ∈ familyF8 V →
      H.edgeSet.ncard = G.edgeSet.ncard → f.evalGraph H ≤ f.evalGraph G) :
    G ∈ familyF8 V := by
  have hn7 := hG.seven_le_card
  have hm1 := hG.card_le_ncard_edgeSet_add_one
  have hm2 := ((isChemicalGraph_iff_nat G).mp hG).2.2.1
  by_cases hm9 : 9 ≤ G.edgeSet.ncard
  · by_cases hiso : Nonempty (G ≃g SimpleGraph.pathGraph (Fintype.card V))
    · have hm_sub : G.edgeSet.ncard = Fintype.card V - 1 := by
        obtain ⟨iso⟩ := hiso
        exact (Iso.ncard_edgeSet_eq iso).trans (ncard_edgeSet_pathGraph (by omega))
      have hn10 : 10 ≤ Fintype.card V := by omega
      obtain ⟨H, hHF8, hHm⟩ := exists_mem_familyF8 (V := V) hn7 (by omega) hm2
      have hH_le := hopt H hHF8 hHm
      have hHc := ((mem_familyF8_iff H).mp hHF8).2
      rw [inFamilyF8Counts_iff_int, hHm] at hHc
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hHc
      split_ifs at hHc
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · have hx_path := edgeCounts_of_iso_pathGraph_aux hn7 hiso
        let q : ℕ := (Fintype.card V - 10) / 3
        have hq : 3 * q + (Fintype.card V - 1) % 3 = Fintype.card V - 10 := by dsimp [q]; omega
        have hdiff : (edgeCounts H).toIntVec =
            akTransform ⟨2, 0, -7, 4, 1⟩ 1
              (akTransform ⟨1, 0, -3, 1, 1⟩ (q : ℤ) (edgeCounts G).toIntVec) := by
          rw [hHc, hx_path, EdgeCounts.toIntVec_def, akTransform_def, akTransform_def]
          ext <;> dsimp only <;> omega
        obtain ⟨_, hv1, hv2, _, _⟩ := evalInt_vec_eq_of_4 hrel
        have hgt := evalGraph_gt_of_two_akTransforms_aux (by omega) hV6 hv1 hv2 hdiff
        linarith only [hH_le, hgt]
    · have hred := graph_akTransform_to_inFamilyF8Counts_of_nine_le hrel hG hm9 hx13 hiso
      dsimp only at hred
      rcases hred with ⟨_, _, hx2_F8, heval, hzero⟩
      set k1 := ((edgeCounts G).x23 - (edgeCounts G).x12) / 2
      set k2 := ((edgeCounts G).x22 + k1) / 3
      by_cases hk0 : k1 = 0 ∧ k2 = 0
      · exact hzero.mp hk0
      · have hk_pos : 0 < k1 + k2 := by omega
        obtain ⟨H, hHF8, hHm, hHx⟩ :=
          exists_inFamilyF8_of_inFamilyF8Counts hn7 (by omega) hm2 hx2_F8
        have hH_le := hopt H hHF8 hHm
        have hevalH : f.evalGraph H = f.evalGraph G + ((k1 : ℝ) + (k2 : ℝ)) * f.valV6 := by
          rw [TopologicalIndex.evalGraph_def, hHx, ← TopologicalIndex.evalInt_toIntVec, heval]
        have hk_real : (0 : ℝ) < (k1 : ℝ) + (k2 : ℝ) := by
          have h' : (0 : ℝ) < ((k1 + k2 : ℕ) : ℝ) := by exact_mod_cast hk_pos
          simpa using h'
        have hm_pos : (0 : ℝ) < ((k1 : ℝ) + (k2 : ℝ)) * f.valV6 := mul_pos hk_real hV6
        linarith only [hH_le, hevalH, hm_pos]
  · refine (mem_familyF8_iff G).mpr ⟨hG, inFamilyF8Counts_of_small_m hV6 hrel hn7 (by omega)
      (by omega) hm2 hx13 hG.six_mul_card_eq hG.ncard_edgeSet_eq_sum
      hG.meetsHansenConditions ?_⟩
    intro xT A hxT hA hdiff
    obtain ⟨H, hHF8, hHm, hHx⟩ := exists_inFamilyF8_of_inFamilyF8Counts hn7 (by omega) hm2 hxT
    have hH_le := hopt H hHF8 hHm
    have hgt := evalGraph_gt_of_akTransform_aux zero_lt_one hA (hHx.symm ▸ hdiff)
    linarith only [hH_le, hgt]

/-! ### 4. Family `F₈`, Family `F₉`, and `ABC` Extremal Graphs -/

/-- A chemical graph maximizes `f` whenever `0 < f.valV3`, `0 < f.valV6`, and
`f.valV5 + f.valV7 = 4 * f.valV6` if and only if it belongs to `familyF8 V`. -/
theorem maximizes_iff_mem_familyF8 {V : Type*} [Fintype V] {f : TopologicalIndex}
    (hV3 : 0 < f.valV3) (hV6 : 0 < f.valV6) (hrel : f.valV5 + f.valV7 = 4 * f.valV6)
    (G : SimpleGraph V) : Maximizes f G ↔ G ∈ familyF8 V :=
  maximizes_iff_of_forward_aux (fun _ hH ↦ ((mem_familyF8_iff _).mp hH).1)
    (fun _ hmax ↦ mem_familyF8_of_evalGraph_ge_and_x13_eq_zero hV6 hrel hmax.1
      (edgeCounts_x13_eq_zero_of_maximizes hV3 hmax)
      (fun H' hH' hm' ↦ hmax.2 H' ((mem_familyF8_iff H').mp hH').1 hm'))
    (fun _ hH₁ _ hH₂ hm ↦ evalCounts_const_on_familyF8 hrel hH₁ hH₂ hm) G

private lemma inFamilyF9Counts_of_x33_le_two_or_x13_eq_zero {n m : ℕ} {x : EdgeCounts}
    (hm1 : n - 1 ≤ m) (hm2 : 2 * m + 3 ≤ 3 * n) (hx12 : x.x12 = 0) (hx22 : x.x22 = 0)
    (h6 : 6 * n = 8 * x.x13 + 5 * x.x23 + 4 * x.x33)
    (hm : m = x.x13 + x.x23 + x.x33) (hcase : x.x33 ≤ 2 ∨ x.x13 = 0) :
    InFamilyF9Counts n m x := by
  rw [inFamilyF9Counts_def]
  have h5m : (5 * (m : ℤ) - 6 * (n : ℤ)) = (x.x33 : ℤ) - 3 * (x.x13 : ℤ) := by omega
  rcases hcase with hx33 | hx13
  · have hx33_mod : x.x33 = (2 * m) % 3 := by omega
    refine Or.inl ⟨by omega, by omega, ?_, ?_, hx12, hx22, hx33_mod⟩ <;> dsimp <;> omega
  · by_cases hx33_2 : x.x33 ≤ 2
    · have hx33_mod : x.x33 = (2 * m) % 3 := by omega
      refine Or.inl ⟨by omega, by omega, ?_, ?_, hx12, hx22, hx33_mod⟩ <;> dsimp <;> omega
    · refine Or.inr ⟨by omega, hm2, ?_⟩
      rw [EdgeCounts.toIntVec_def]; ext <;> dsimp <;> omega

private lemma eq_of_inFamilyF9Counts {n m : ℕ} {x y : EdgeCounts}
    (hx : InFamilyF9Counts n m x) (hy : InFamilyF9Counts n m y) : x = y := by
  rw [inFamilyF9Counts_def] at hx hy
  rcases hx with ⟨_, _, hx13, hx23, hx12, hx22, hx33⟩ | ⟨_, _, hxv⟩ <;>
      rcases hy with ⟨_, _, hy13, hy23, hy12, hy22, hy33⟩ | ⟨_, _, hyv⟩ <;>
      try (exfalso; omega)
  · ext <;> omega
  · rw [← EdgeCounts.toIntVec_inj, hxv, hyv]

/-- A chemical graph maximizes `f` whenever `0 < f.valV1`, `0 < f.valV2`, and `f.valV5 < 0`
if and only if it belongs to `familyF9 V`. -/
theorem maximizes_iff_mem_familyF9 {V : Type*} [Fintype V] {f : TopologicalIndex}
    (hV1 : 0 < f.valV1) (hV2 : 0 < f.valV2) (hV5 : f.valV5 < 0) (G : SimpleGraph V) :
    Maximizes f G ↔ G ∈ familyF9 V := by
  refine maximizes_iff_of_forward_aux (fun _ hH ↦ ((mem_familyF9_iff _).mp hH).1)
    (fun H hmax ↦ ?_) (fun H₁ hH₁ H₂ hH₂ hm ↦ ?_) G
  · obtain ⟨hH_chem, _⟩ := (maximizes_def f H).mp hmax
    obtain ⟨hx12, hx22⟩ := edgeCounts_x12_eq_zero_and_x22_eq_zero_of_maximizes hV1 hV2 hmax
    have hn7 := hH_chem.seven_le_card
    have hm1 := hH_chem.card_le_ncard_edgeSet_add_one
    have hm2 := ((isChemicalGraph_iff_nat H).mp hH_chem).2.2.1
    have h6 := hH_chem.six_mul_card_eq
    have hsum := hH_chem.ncard_edgeSet_eq_sum
    rw [hx12, hx22] at h6 hsum
    by_cases hdone : (edgeCounts H).x33 ≤ 2 ∨ (edgeCounts H).x13 = 0
    · exact (mem_familyF9_iff H).mpr ⟨hH_chem,
        inFamilyF9Counts_of_x33_le_two_or_x13_eq_zero (by omega) hm2 hx12 hx22
          (by omega) (by omega) hdone⟩
    · exfalso
      obtain ⟨x13, hx13_eq⟩ : ∃ k, (edgeCounts H).x13 = k := ⟨_, rfl⟩
      obtain ⟨x23, hx23_eq⟩ : ∃ k, (edgeCounts H).x23 = k := ⟨_, rfl⟩
      obtain ⟨x33, hx33_eq⟩ : ∃ k, (edgeCounts H).x33 = k := ⟨_, rfl⟩
      rw [hx13_eq, hx23_eq, hx33_eq] at h6 hsum
      rw [hx13_eq, hx33_eq] at hdone
      rw [not_or] at hdone
      obtain ⟨hx33_ge, hx13_ne⟩ := hdone
      let a : ℕ := min x13 (x33 / 3)
      have ha_pos : 0 < a := by dsimp [a]; omega
      let x' : EdgeCounts := ⟨0, x13 - a, 0, x23 + 4 * a, x33 - 3 * a⟩
      have hx'_case : x'.x33 ≤ 2 ∨ x'.x13 = 0 := by dsimp [x', a]; omega
      have hx'_F9 : InFamilyF9Counts (Fintype.card V) H.edgeSet.ncard x' :=
        inFamilyF9Counts_of_x33_le_two_or_x13_eq_zero (by omega) hm2 rfl rfl
          (by dsimp [x']; omega) (by dsimp [x']; omega) hx'_case
      obtain ⟨G', hG', hG'm, hG'x⟩ :=
        exists_inFamilyF9_of_inFamilyF9Counts hn7 (by omega) hm2 hx'_F9
      have hG'_chem := ((mem_familyF9_iff G').mp hG').1
      have hle := hmax.2 G' hG'_chem hG'm
      have hdiff : (edgeCounts G').toIntVec =
          akTransform ⟨0, 1, 0, -4, 3⟩ (-(a : ℤ)) (edgeCounts H).toIntVec := by
        rw [hG'x, EdgeCounts.toIntVec_def, EdgeCounts.toIntVec_def, akTransform_def,
          hx12, hx22, hx13_eq, hx23_eq, hx33_eq]
        ext <;> dsimp [x'] <;> omega
      have hvA : f.evalInt ⟨0, 1, 0, -4, 3⟩ = f.valV5 := by
        rw [TopologicalIndex.evalInt_mk, TopologicalIndex.valV5_def]; push_cast; ring
      have hgt : f.evalGraph H < f.evalGraph G' := by
        rw [TopologicalIndex.evalGraph_def, TopologicalIndex.evalGraph_def,
          ← TopologicalIndex.evalInt_toIntVec, ← TopologicalIndex.evalInt_toIntVec, hdiff,
          TopologicalIndex.evalInt_akTransform, hvA]
        have hm_pos : (0 : ℝ) < ((-(a : ℤ) : ℤ) : ℝ) * f.valV5 :=
          mul_pos_of_neg_of_neg (by exact_mod_cast (by omega : -(a : ℤ) < 0)) hV5
        linarith only [hm_pos]
      linarith only [hle, hgt]
  · rw [mem_familyF9_iff] at hH₁ hH₂
    rw [TopologicalIndex.evalGraph_def, TopologicalIndex.evalGraph_def,
      eq_of_inFamilyF9Counts hH₁.2 (hm ▸ hH₂.2)]

/-- A chemical graph maximizes `abcIndex` if and only if it belongs to `familyF9 V`. -/
theorem maximizes_abcIndex_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Maximizes abcIndex G ↔ G ∈ familyF9 V :=
  let h := abcIndex_discriminants.1
  maximizes_iff_mem_familyF9 h.1 h.2.1 h.2.2 G

/-- A chemical graph minimizes `abcIndex` if and only if it belongs to `familyF8 V`. -/
theorem minimizes_abcIndex_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Minimizes abcIndex G ↔ G ∈ familyF8 V := by
  rw [← maximizes_compl_iff_minimizes]
  let h := abcIndex_discriminants.2
  exact maximizes_iff_mem_familyF8 h.1 h.2.1 h.2.2 G

/-- The set of extremal chemical graphs on `V` for `abcIndex` is `familyF8 V ∪ familyF9 V`. -/
theorem extremalSet_abcIndex (V : Type*) [Fintype V] :
    extremalSet V abcIndex = familyF8 V ∪ familyF9 V := by
  rw [Set.union_comm]
  exact extremalSet_eq_union_aux (fun G ↦ maximizes_abcIndex_iff G)
    (fun G ↦ by simpa only [maximizes_compl_iff_minimizes] using minimizes_abcIndex_iff G)

end Papers.arxiv_2501_02246
