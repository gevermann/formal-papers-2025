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
# Extremal Chemical Graphs for the Albertson Topological Index

Exact characterizations of chemical graphs maximizing (`familyF11`) and minimizing (`familyF12`)
the Albertson topological index `albertsonIndex`, together with its extremal graph set
`familyF11 V ∪ familyF12 V`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2501_02246.albertsonIndex_evalCounts_eq`,
  `Papers.arxiv_2501_02246.albertsonIndex_evalGraph_eq`: explicit formula
  `x₁₂ + 2 x₁₃ + x₂₃` for the Albertson index.
- `Papers.arxiv_2501_02246.albertsonIndex_evalCounts_of_inFamilyF11Counts`,
  `Papers.arxiv_2501_02246.albertsonIndex_evalCounts_of_inFamilyF12Counts`: constancy of
  `albertsonIndex` on `F₁₁` and `F₁₂` for fixed order and size.
- `Papers.arxiv_2501_02246.maximizes_albertsonIndex_iff`: characterization of chemical graphs
  maximizing `albertsonIndex` as `familyF11 V`.
- `Papers.arxiv_2501_02246.minimizes_albertsonIndex_iff`: characterization of chemical graphs
  minimizing `albertsonIndex` as `familyF12 V`.
- `Papers.arxiv_2501_02246.extremalSet_albertsonIndex`: characterization of
  `extremalSet V albertsonIndex` as `familyF11 V ∪ familyF12 V`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2501.02246v1`):
- Section 5.2: `\label{thm_F11}` (`maximizes_albertsonIndex_iff`), `\label{thmF12}`
  (`minimizes_albertsonIndex_iff`), and the combined extremal-set characterization
  (`extremalSet_albertsonIndex`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_02246

/-! ### 1. Evaluations and Constancy on `F₁₁` and `F₁₂` -/

private def albertsonNat (x : EdgeCounts) : ℕ :=
  x.x12 + 2 * x.x13 + x.x23

private lemma albertsonNat_eq (x : EdgeCounts) :
    albertsonNat x = x.x12 + 2 * x.x13 + x.x23 := rfl

/-- Explicit evaluation of `albertsonIndex` on an edge-count record: `x₁₂ + 2 x₁₃ + x₂₃`. -/
theorem albertsonIndex_evalCounts_eq (x : EdgeCounts) :
    albertsonIndex.evalCounts x = (x.x12 : ℝ) + 2 * (x.x13 : ℝ) + (x.x23 : ℝ) := by
  rw [TopologicalIndex.evalCounts_def, albertsonIndex_c12, albertsonIndex_c13,
    albertsonIndex_c22, albertsonIndex_c23, albertsonIndex_c33]
  ring

/-- Explicit evaluation of `albertsonIndex` on a simple graph via edge-type counts. -/
theorem albertsonIndex_evalGraph_eq {V : Type*} (G : SimpleGraph V) :
    albertsonIndex.evalGraph G =
      ((edgeCounts G).x12 : ℝ) + 2 * ((edgeCounts G).x13 : ℝ) + ((edgeCounts G).x23 : ℝ) := by
  rw [TopologicalIndex.evalGraph_def, albertsonIndex_evalCounts_eq]

private lemma albertsonIndex_evalInt_eq (v : IntEdgeVec) :
    albertsonIndex.evalInt v = (v.a12 : ℝ) + 2 * (v.a13 : ℝ) + (v.a23 : ℝ) := by
  rw [TopologicalIndex.evalInt_def, albertsonIndex_c12, albertsonIndex_c13,
    albertsonIndex_c22, albertsonIndex_c23, albertsonIndex_c33]
  ring

private lemma albertsonNat_cast (x : EdgeCounts) :
    (albertsonNat x : ℝ) = albertsonIndex.evalCounts x := by
  simp only [albertsonNat_eq, albertsonIndex_evalCounts_eq]
  push_cast
  ring

private lemma extract_toIntVec {x : EdgeCounts} {a12 a13 a22 a23 a33 : ℤ}
    (h : x.toIntVec = ⟨a12, a13, a22, a23, a33⟩) :
    (x.x12 : ℤ) = a12 ∧ (x.x13 : ℤ) = a13 ∧ (x.x22 : ℤ) = a22 ∧
      (x.x23 : ℤ) = a23 ∧ (x.x33 : ℤ) = a33 :=
  ⟨congrArg IntEdgeVec.a12 h, congrArg IntEdgeVec.a13 h, congrArg IntEdgeVec.a22 h,
    congrArg IntEdgeVec.a23 h, congrArg IntEdgeVec.a33 h⟩

private lemma toIntVec_eq_iff (x : EdgeCounts) (a12 a13 a22 a23 a33 : ℤ) :
    x.toIntVec = ⟨a12, a13, a22, a23, a33⟩ ↔
      (x.x12 : ℤ) = a12 ∧ (x.x13 : ℤ) = a13 ∧ (x.x22 : ℤ) = a22 ∧
        (x.x23 : ℤ) = a23 ∧ (x.x33 : ℤ) = a33 :=
  ⟨extract_toIntVec, fun ⟨h1, h2, h3, h4, h5⟩ ↦ by
    ext <;> simp only [EdgeCounts.toIntVec_a12, EdgeCounts.toIntVec_a13,
      EdgeCounts.toIntVec_a22, EdgeCounts.toIntVec_a23, EdgeCounts.toIntVec_a33,
      h1, h2, h3, h4, h5]⟩

private lemma three_mul_albertsonNat_of_inFamilyF11Counts {n m : ℕ} {x : EdgeCounts}
    (hx : InFamilyF11Counts n m x) :
    3 * (albertsonNat x : ℤ) =
      if 6 * (n : ℤ) ≤ 5 * (m : ℤ) then 18 * (n : ℤ) - 12 * (m : ℤ)
      else if 5 * (m : ℤ) + 1 = 6 * (n : ℤ) then 3 * (m : ℤ) - 3
      else if m % 3 = 0 then 6 * (n : ℤ) - 2 * (m : ℤ)
      else if m % 3 = 1 then 6 * (n : ℤ) - 2 * (m : ℤ) - 4
      else 6 * (n : ℤ) - 2 * (m : ℤ) - 2 := by
  rw [inFamilyF11Counts_def, inFamilyF10Counts_def] at hx
  rw [albertsonNat_eq]
  rcases hx with
      (⟨_, h56, hm3, h13, h23, h12, _, _⟩ |
       ⟨_, h56, hm3, h13, h23, h12, _, _⟩ |
       ⟨_, h56, hm3, h13, h23, h12, _, _⟩ |
       ⟨heq, hvec⟩ | ⟨h65', _, hvec⟩) |
      ⟨_, h56, hm3, ⟨h13, h23, h12, _, _⟩ | ⟨h13, h23, h12, _, _⟩⟩ |
      ⟨heq, hvec⟩
  · split_ifs <;> omega
  · split_ifs <;> omega
  · split_ifs <;> omega
  · obtain ⟨h12, h13, h22, h23, h33⟩ := extract_toIntVec hvec; split_ifs <;> omega
  · obtain ⟨h12, h13, h22, h23, h33⟩ := extract_toIntVec hvec; split_ifs <;> omega
  · split_ifs <;> omega
  · split_ifs <;> omega
  · obtain ⟨h12, h13, h22, h23, h33⟩ := extract_toIntVec hvec; split_ifs <;> omega

/-- `albertsonIndex` depends only on `(n, m)` for edge-count records in `InFamilyF11Counts`. -/
theorem albertsonIndex_evalCounts_of_inFamilyF11Counts {n m : ℕ} {x y : EdgeCounts}
    (hx : InFamilyF11Counts n m x) (hy : InFamilyF11Counts n m y) :
    albertsonIndex.evalCounts x = albertsonIndex.evalCounts y := by
  have hx3 := three_mul_albertsonNat_of_inFamilyF11Counts hx
  have hy3 := three_mul_albertsonNat_of_inFamilyF11Counts hy
  have hnat : albertsonNat x = albertsonNat y := by omega
  rw [← albertsonNat_cast, ← albertsonNat_cast, hnat]

private lemma albertsonNat_of_inFamilyF12Counts {n m : ℕ} {x : EdgeCounts}
    (hx : InFamilyF12Counts n m x) :
    albertsonNat x =
      if (m : ℤ) = (n : ℤ) - 1 then 2
      else if m = n then 0
      else if m = n + 1 then 4
      else 2 := by
  rw [inFamilyF12Counts_def] at hx
  rw [albertsonNat_eq]
  rcases hx with ⟨hm, hvec⟩ | ⟨rfl, hvec⟩ |
      ⟨rfl, ⟨_, hvec⟩ | hvec | hvec | hvec | hvec⟩ | ⟨hmgt, _, hvec | hvec⟩
  all_goals
    obtain ⟨h12, h13, h22, h23, h33⟩ := extract_toIntVec hvec
    split_ifs <;> omega

/-- `albertsonIndex` depends only on `(n, m)` for edge-count records in `InFamilyF12Counts`. -/
theorem albertsonIndex_evalCounts_of_inFamilyF12Counts {n m : ℕ} {x y : EdgeCounts}
    (hx : InFamilyF12Counts n m x) (hy : InFamilyF12Counts n m y) :
    albertsonIndex.evalCounts x = albertsonIndex.evalCounts y := by
  have hx' := albertsonNat_of_inFamilyF12Counts hx
  have hy' := albertsonNat_of_inFamilyF12Counts hy
  rw [← albertsonNat_cast, ← albertsonNat_cast, hx', hy']

/-! ### 2. Maximization Characterization (`familyF11`, Theorem 22) -/

private def albA1 : IntEdgeVec := ⟨-2, 3, 0, -2, 1⟩
private def albA2 : IntEdgeVec := ⟨-1, 2, -1, -1, 1⟩
private def albA3 : IntEdgeVec := ⟨0, 1, -2, 0, 1⟩
private def albA4 : IntEdgeVec := ⟨0, 0, -1, 2, -1⟩
private def albA5 : IntEdgeVec := ⟨-1, 1, 0, 1, -1⟩
private def albA6 : IntEdgeVec := ⟨0, -1, 0, 4, -3⟩

private lemma albA1_pres : IsOrderSizePreserving albA1 :=
  (isOrderSizePreserving_iff_int albA1).mpr ⟨rfl, rfl⟩
private lemma albA2_pres : IsOrderSizePreserving albA2 :=
  (isOrderSizePreserving_iff_int albA2).mpr ⟨rfl, rfl⟩
private lemma albA3_pres : IsOrderSizePreserving albA3 :=
  (isOrderSizePreserving_iff_int albA3).mpr ⟨rfl, rfl⟩
private lemma albA4_pres : IsOrderSizePreserving albA4 :=
  (isOrderSizePreserving_iff_int albA4).mpr ⟨rfl, rfl⟩
private lemma albA5_pres : IsOrderSizePreserving albA5 :=
  (isOrderSizePreserving_iff_int albA5).mpr ⟨rfl, rfl⟩
private lemma albA6_pres : IsOrderSizePreserving albA6 :=
  (isOrderSizePreserving_iff_int albA6).mpr ⟨rfl, rfl⟩

private lemma albA1_ev : albertsonIndex.evalInt albA1 = 2 := by
  rw [albertsonIndex_evalInt_eq]; dsimp [albA1]; norm_num
private lemma albA2_ev : albertsonIndex.evalInt albA2 = 2 := by
  rw [albertsonIndex_evalInt_eq]; dsimp [albA2]; norm_num
private lemma albA3_ev : albertsonIndex.evalInt albA3 = 2 := by
  rw [albertsonIndex_evalInt_eq]; dsimp [albA3]; norm_num
private lemma albA4_ev : albertsonIndex.evalInt albA4 = 2 := by
  rw [albertsonIndex_evalInt_eq]; dsimp [albA4]; norm_num
private lemma albA5_ev : albertsonIndex.evalInt albA5 = 2 := by
  rw [albertsonIndex_evalInt_eq]; dsimp [albA5]; norm_num
private lemma albA6_ev : albertsonIndex.evalInt albA6 = 2 := by
  rw [albertsonIndex_evalInt_eq]; dsimp [albA6]; norm_num

private lemma not_iso_pathGraph_of_maximizes_albertson {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hmax : Maximizes albertsonIndex G) :
    ¬ Nonempty (G ≃g SimpleGraph.pathGraph (Fintype.card V)) := by
  rintro ⟨iso⟩
  obtain ⟨hG_chem, hG_max⟩ := (maximizes_def albertsonIndex G).mp hmax
  have hn7 := hG_chem.seven_le_card
  set n := Fintype.card V
  have hm : G.edgeSet.ncard = n - 1 :=
    (Iso.ncard_edgeSet_eq iso).trans (ncard_edgeSet_pathGraph (by omega))
  have hGc : edgeCounts G = ⟨2, 0, n - 3, 0, 0⟩ :=
    (Iso.edgeCounts_eq iso).trans (edgeCounts_pathGraph (by omega))
  have hevG : albertsonIndex.evalGraph G = 2 := by
    rw [albertsonIndex_evalGraph_eq, hGc]; norm_num
  let x' : EdgeCounts := ⟨1, 2, (n - 1) - 4, 1, 0⟩
  have hM : MeetsHansenConditions n (n - 1) x' := by
    refine ⟨3, (n - 1) - 3, 1, rfl, by dsimp [x']; omega, rfl, by omega,
      by dsimp [x']; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _; dsimp [x']; omega
    · intro h2; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2; omega
    · rintro ⟨h2, _⟩; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2; omega
    · simp only [deltaIndicator_eq_min, x']; omega
    · simp only [deltaIndicator_eq_min, x']; omega
    · simp only [deltaIndicator_eq_min, x']; omega
    · dsimp [x']; omega
  have hm2 : 2 * (n - 1) + 3 ≤ 3 * n := by omega
  obtain ⟨G', hG'_chem, hG'm, hG'c⟩ :=
    (exists_chemicalGraph_iff_meetsHansenConditions hn7 hm2 x').mpr hM
  have hle := hG_max G' hG'_chem (hG'm.trans hm.symm)
  have hevG' : albertsonIndex.evalGraph G' = 6 := by
    rw [albertsonIndex_evalGraph_eq, hG'c]; dsimp [x']; norm_num
  linarith

private lemma akStep {A : IntEdgeVec} (hA : IsOrderSizePreserving A)
    (hA_ev : albertsonIndex.evalInt A = 2) (x : IntEdgeVec) {k : ℤ} (hk : 0 ≤ k) :
    ∃ x' : IntEdgeVec, ∃ kn : ℕ,
      x'.a12 = x.a12 + k * A.a12 ∧ x'.a13 = x.a13 + k * A.a13 ∧
      x'.a22 = x.a22 + k * A.a22 ∧ x'.a23 = x.a23 + k * A.a23 ∧
      x'.a33 = x.a33 + k * A.a33 ∧
      9 * x'.a12 + 8 * x'.a13 + 6 * x'.a22 + 5 * x'.a23 + 4 * x'.a33 =
        9 * x.a12 + 8 * x.a13 + 6 * x.a22 + 5 * x.a23 + 4 * x.a33 ∧
      x'.a12 + x'.a13 + x'.a22 + x'.a23 + x'.a33 = x.a12 + x.a13 + x.a22 + x.a23 + x.a33 ∧
      albertsonIndex.evalInt x' = albertsonIndex.evalInt x + 2 * (kn : ℝ) ∧
      (kn = 0 → x' = x) := by
  refine ⟨akTransform A k x, k.toNat, rfl, rfl, rfl, rfl, rfl,
    akTransform_order_int_eq hA k x, akTransform_size_int_eq hA k x, ?_, fun h0 ↦ ?_⟩
  · rw [TopologicalIndex.evalInt_akTransform, hA_ev]
    have hk_nat : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hk
    rw [hk_nat]; ring
  · have hk0 : k = 0 := by omega
    rw [hk0, akTransform_zero]

private lemma six_step_reduction_albertson {n m : ℕ} (hm1 : n - 1 ≤ m) (hm2 : 2 * m + 3 ≤ 3 * n)
    {x : EdgeCounts}
    (h6n : 6 * n = 9 * x.x12 + 8 * x.x13 + 6 * x.x22 + 5 * x.x23 + 4 * x.x33)
    (hm : m = x.x12 + x.x13 + x.x22 + x.x23 + x.x33)
    (hx12_le : x.x12 ≤ x.x23) :
    ∃ x' : EdgeCounts, ∃ ksum : ℕ,
      InFamilyF11Counts n m x' ∧
      albertsonIndex.evalCounts x' = albertsonIndex.evalCounts x + 2 * (ksum : ℝ) ∧
      (ksum = 0 → x' = x) := by
  have hnm1 : (n : ℤ) - 1 ≤ (m : ℤ) := by omega
  have hx0_nn : 0 ≤ x.toIntVec.a12 ∧ 0 ≤ x.toIntVec.a13 ∧ 0 ≤ x.toIntVec.a22 ∧
      0 ≤ x.toIntVec.a23 ∧ 0 ≤ x.toIntVec.a33 ∧ x.toIntVec.a12 ≤ x.toIntVec.a23 := by
    simp only [EdgeCounts.toIntVec_a12, EdgeCounts.toIntVec_a13, EdgeCounts.toIntVec_a22,
      EdgeCounts.toIntVec_a23, EdgeCounts.toIntVec_a33]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by exact_mod_cast hx12_le⟩
  have hx0_ord : 9 * x.toIntVec.a12 + 8 * x.toIntVec.a13 + 6 * x.toIntVec.a22 +
      5 * x.toIntVec.a23 + 4 * x.toIntVec.a33 = 6 * (n : ℤ) := by
    simp only [EdgeCounts.toIntVec_a12, EdgeCounts.toIntVec_a13, EdgeCounts.toIntVec_a22,
      EdgeCounts.toIntVec_a23, EdgeCounts.toIntVec_a33]
    exact_mod_cast h6n.symm
  have hx0_sz : x.toIntVec.a12 + x.toIntVec.a13 + x.toIntVec.a22 +
      x.toIntVec.a23 + x.toIntVec.a33 = (m : ℤ) := by
    simp only [EdgeCounts.toIntVec_a12, EdgeCounts.toIntVec_a13, EdgeCounts.toIntVec_a22,
      EdgeCounts.toIntVec_a23, EdgeCounts.toIntVec_a33]
    exact_mod_cast hm.symm
  obtain ⟨x1, k1, h1_12, h1_13, h1_22, h1_23, h1_33, h1_ord, h1_sz, h1_ev, h1_z⟩ :=
    akStep albA1_pres albA1_ev x.toIntVec (k := x.toIntVec.a12 / 2) (by omega)
  have hx1 : 0 ≤ x1.a12 ∧ x1.a12 ≤ 1 ∧ 0 ≤ x1.a13 ∧ 0 ≤ x1.a22 ∧ 0 ≤ x1.a23 ∧
      0 ≤ x1.a33 ∧ x1.a12 ≤ x1.a23 := by
    clear h1_ord h1_sz h1_ev h1_z hx0_ord hx0_sz h6n hm hx12_le hm1 hm2 hnm1
    dsimp only [albA1] at h1_12 h1_13 h1_22 h1_23 h1_33; omega
  clear h1_12 h1_13 h1_22 h1_23 h1_33 hx0_nn
  obtain ⟨x2, k2, h2_12, h2_13, h2_22, h2_23, h2_33, h2_ord, h2_sz, h2_ev, h2_z⟩ :=
    akStep albA2_pres albA2_ev x1 (k := min x1.a12 x1.a22) (by omega)
  have hx2 : 0 ≤ x2.a12 ∧ x2.a12 ≤ 1 ∧ 0 ≤ x2.a13 ∧ 0 ≤ x2.a22 ∧ 0 ≤ x2.a23 ∧
      0 ≤ x2.a33 ∧ x2.a12 ≤ x2.a23 ∧ (x2.a12 = 0 ∨ x2.a22 = 0) := by
    clear h1_ord h1_sz h1_ev h1_z h2_ord h2_sz h2_ev h2_z hx0_ord hx0_sz h6n hm hx12_le hm1 hm2 hnm1
    dsimp only [albA2] at h2_12 h2_13 h2_22 h2_23 h2_33; omega
  clear h2_12 h2_13 h2_22 h2_23 h2_33 hx1
  obtain ⟨x3, k3, h3_12, h3_13, h3_22, h3_23, h3_33, h3_ord, h3_sz, h3_ev, h3_z⟩ :=
    akStep albA3_pres albA3_ev x2 (k := x2.a22 / 2) (by omega)
  have hx3 : 0 ≤ x3.a12 ∧ 0 ≤ x3.a13 ∧ 0 ≤ x3.a22 ∧ x3.a22 ≤ 1 ∧ 0 ≤ x3.a23 ∧
      0 ≤ x3.a33 ∧ x3.a12 ≤ x3.a23 ∧ x3.a12 + x3.a22 ≤ 1 := by
    clear h1_ord h1_sz h1_ev h1_z h2_ord h2_sz h2_ev h2_z h3_ord h3_sz h3_ev h3_z
      hx0_ord hx0_sz h6n hm hx12_le hm1 hm2 hnm1
    dsimp only [albA3] at h3_12 h3_13 h3_22 h3_23 h3_33; omega
  clear h3_12 h3_13 h3_22 h3_23 h3_33 hx2
  obtain ⟨x4, k4, h4_12, h4_13, h4_22, h4_23, h4_33, h4_ord, h4_sz, h4_ev, h4_z⟩ :=
    akStep albA4_pres albA4_ev x3 (k := min x3.a22 x3.a33) (by omega)
  have hx4 : 0 ≤ x4.a12 ∧ 0 ≤ x4.a13 ∧ 0 ≤ x4.a22 ∧ 0 ≤ x4.a23 ∧ 0 ≤ x4.a33 ∧
      x4.a12 ≤ x4.a23 ∧ x4.a12 + x4.a22 ≤ 1 ∧ (x4.a22 = 0 ∨ x4.a33 = 0) := by
    clear h1_ord h1_sz h1_ev h1_z h2_ord h2_sz h2_ev h2_z h3_ord h3_sz h3_ev h3_z
      h4_ord h4_sz h4_ev h4_z hx0_ord hx0_sz h6n hm hx12_le hm1 hm2 hnm1
    dsimp only [albA4] at h4_12 h4_13 h4_22 h4_23 h4_33; omega
  clear h4_12 h4_13 h4_22 h4_23 h4_33 hx3
  obtain ⟨x5, k5, h5_12, h5_13, h5_22, h5_23, h5_33, h5_ord, h5_sz, h5_ev, h5_z⟩ :=
    akStep albA5_pres albA5_ev x4 (k := min x4.a12 x4.a33) (by omega)
  have hx5 : 0 ≤ x5.a12 ∧ 0 ≤ x5.a13 ∧ 0 ≤ x5.a22 ∧ 0 ≤ x5.a23 ∧ 0 ≤ x5.a33 ∧
      x5.a12 ≤ x5.a23 ∧ x5.a12 + x5.a22 ≤ 1 ∧
      (x5.a12 = 0 ∨ x5.a33 = 0) ∧ (x5.a22 = 0 ∨ x5.a33 = 0) := by
    clear h1_ord h1_sz h1_ev h1_z h2_ord h2_sz h2_ev h2_z h3_ord h3_sz h3_ev h3_z
      h4_ord h4_sz h4_ev h4_z h5_ord h5_sz h5_ev h5_z hx0_ord hx0_sz h6n hm hx12_le hm1 hm2 hnm1
    dsimp only [albA5] at h5_12 h5_13 h5_22 h5_23 h5_33; omega
  clear h5_12 h5_13 h5_22 h5_23 h5_33 hx4
  obtain ⟨x6, k6, h6_12, h6_13, h6_22, h6_23, h6_33, h6_ord, h6_sz, h6_ev, h6_z⟩ :=
    akStep albA6_pres albA6_ev x5 (k := min x5.a13 (x5.a33 / 3)) (by omega)
  have hx6 : 0 ≤ x6.a12 ∧ 0 ≤ x6.a13 ∧ 0 ≤ x6.a22 ∧ 0 ≤ x6.a23 ∧ 0 ≤ x6.a33 ∧
      x6.a12 ≤ x6.a23 ∧ x6.a12 + x6.a22 ≤ 1 ∧
      (x6.a12 = 0 ∨ x6.a33 = 0) ∧ (x6.a22 = 0 ∨ x6.a33 = 0) ∧
      (x6.a13 = 0 ∨ x6.a33 ≤ 2) := by
    clear h1_ord h1_sz h1_ev h1_z h2_ord h2_sz h2_ev h2_z h3_ord h3_sz h3_ev h3_z
      h4_ord h4_sz h4_ev h4_z h5_ord h5_sz h5_ev h5_z h6_ord h6_sz h6_ev h6_z
      hx0_ord hx0_sz h6n hm hx12_le hm1 hm2 hnm1
    dsimp only [albA6] at h6_12 h6_13 h6_22 h6_23 h6_33; omega
  clear h6_12 h6_13 h6_22 h6_23 h6_33 hx5
  have hx6_ord : 9 * x6.a12 + 8 * x6.a13 + 6 * x6.a22 + 5 * x6.a23 + 4 * x6.a33 = 6 * (n : ℤ) :=
    h6_ord.trans (h5_ord.trans (h4_ord.trans (h3_ord.trans (h2_ord.trans (h1_ord.trans hx0_ord)))))
  have hx6_sz : x6.a12 + x6.a13 + x6.a22 + x6.a23 + x6.a33 = (m : ℤ) :=
    h6_sz.trans (h5_sz.trans (h4_sz.trans (h3_sz.trans (h2_sz.trans (h1_sz.trans hx0_sz)))))
  let x' : EdgeCounts :=
    ⟨x6.a12.toNat, x6.a13.toNat, x6.a22.toNat, x6.a23.toNat, x6.a33.toNat⟩
  have hx'_vec : x'.toIntVec = x6 := by
    rw [show x6 = ⟨x6.a12, x6.a13, x6.a22, x6.a23, x6.a33⟩ from rfl, toIntVec_eq_iff]
    exact ⟨Int.toNat_of_nonneg hx6.1, Int.toNat_of_nonneg hx6.2.1,
      Int.toNat_of_nonneg hx6.2.2.1, Int.toNat_of_nonneg hx6.2.2.2.1,
      Int.toNat_of_nonneg hx6.2.2.2.2.1⟩
  obtain ⟨hx'12, hx'13, hx'22, hx'23, hx'33⟩ := extract_toIntVec hx'_vec
  have hx'11 : InFamilyF11Counts n m x' := by
    clear h1_ord h1_sz h1_ev h1_z h2_ord h2_sz h2_ev h2_z h3_ord h3_sz h3_ev h3_z
      h4_ord h4_sz h4_ev h4_z h5_ord h5_sz h5_ev h5_z h6_ord h6_sz h6_ev h6_z
      hx0_ord hx0_sz h6n hm hx12_le hm1 hx'_vec
    rw [inFamilyF11Counts_def, inFamilyF10Counts_def]
    rcases (by omega : (x6.a12 = 0 ∧ x6.a22 = 1) ∨ (x6.a12 = 1 ∧ x6.a22 = 0) ∨
        (x6.a12 = 0 ∧ x6.a22 = 0)) with ⟨ha12, ha22⟩ | ⟨ha12, ha22⟩ | ⟨ha12, ha22⟩
    · have ha33 : x6.a33 = 0 := by omega
      rcases (by omega : x6.a13 = 0 ∨ 1 ≤ x6.a13) with ha13 | ha13
      · refine Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, ?_⟩))))
        rw [toIntVec_eq_iff]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩
      · refine Or.inl (Or.inr (Or.inl ⟨hnm1, by omega, by omega,
          by omega, by omega, by omega, by omega, by omega⟩))
    · have ha33 : x6.a33 = 0 := by omega
      refine Or.inr (Or.inl ⟨hnm1, by omega, by omega, Or.inl
        ⟨by omega, by omega, by omega, by omega, by omega⟩⟩)
    · rcases (by omega : x6.a13 = 0 ∨ 1 ≤ x6.a13) with ha13 | ha13
      · refine Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, hm2, ?_⟩))))
        rw [toIntVec_eq_iff]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩
      · rcases (by omega : x6.a33 = 0 ∨ x6.a33 = 1 ∨ x6.a33 = 2) with ha33 | ha33 | ha33
        · refine Or.inl (Or.inl ⟨hnm1, by omega, by omega,
            by omega, by omega, by omega, by omega, by omega⟩)
        · refine Or.inl (Or.inr (Or.inr (Or.inl ⟨hnm1, by omega, by omega,
            by omega, by omega, by omega, by omega, by omega⟩)))
        · by_cases heq : 5 * m + 1 = 6 * n
          · refine Or.inr (Or.inr ⟨heq, ?_⟩)
            rw [toIntVec_eq_iff]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩
          · refine Or.inr (Or.inl ⟨hnm1, by omega, by omega, Or.inr
              ⟨by omega, by omega, by omega, by omega, by omega⟩⟩)
  refine ⟨x', k1 + k2 + k3 + k4 + k5 + k6, hx'11, ?_, ?_⟩
  · rw [← TopologicalIndex.evalInt_toIntVec, hx'_vec, ← TopologicalIndex.evalInt_toIntVec,
      h6_ev, h5_ev, h4_ev, h3_ev, h2_ev, h1_ev]
    push_cast; ring
  · intro hsum
    have hk_zero : k1 = 0 ∧ k2 = 0 ∧ k3 = 0 ∧ k4 = 0 ∧ k5 = 0 ∧ k6 = 0 := by omega
    rcases hk_zero with ⟨hk1, hk2, hk3, hk4, hk5, hk6⟩
    have hx6_eq : x6 = x.toIntVec := by
      rw [h6_z hk6, h5_z hk5, h4_z hk4, h3_z hk3, h2_z hk2, h1_z hk1]
    rw [← EdgeCounts.toIntVec_inj, hx'_vec, hx6_eq]

/-- A chemical graph maximizes `albertsonIndex` over all chemical graphs of the same order and
size if and only if it belongs to `familyF11 V`. -/
theorem maximizes_albertsonIndex_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Maximizes albertsonIndex G ↔ G ∈ familyF11 V := by
  have hfwd : ∀ H : SimpleGraph V, Maximizes albertsonIndex H → H ∈ familyF11 V := by
    intro H hmax
    have hH_chem := (maximizes_def albertsonIndex H).mp hmax |>.1
    have hnot := not_iso_pathGraph_of_maximizes_albertson hmax
    obtain ⟨x', ksum, hx'11, hev, hzero⟩ := six_step_reduction_albertson
      (by have := hH_chem.card_le_ncard_edgeSet_add_one; omega)
      ((isChemicalGraph_iff_nat H).mp hH_chem).2.2.1
      hH_chem.six_mul_card_eq hH_chem.ncard_edgeSet_eq_sum
      (hH_chem.x12_le_x23_of_not_iso_pathGraph hnot)
    have hksum0 : ksum = 0 := by
      by_contra hpos
      have hkpos : 0 < ksum := Nat.pos_of_ne_zero hpos
      obtain ⟨H', hH'11, hH'm, hH'c⟩ := exists_inFamilyF11_of_inFamilyF11Counts
        hH_chem.seven_le_card (by have := hH_chem.card_le_ncard_edgeSet_add_one; omega)
        ((isChemicalGraph_iff_nat H).mp hH_chem).2.2.1 hx'11
      have hH'_chem := (mem_familyF11_iff H').mp hH'11 |>.1
      have hle := ((maximizes_def albertsonIndex H).mp hmax).2 H' hH'_chem hH'm
      rw [TopologicalIndex.evalGraph_def, hH'c, hev, ← TopologicalIndex.evalGraph_def] at hle
      have hk_real : (0 : ℝ) < (ksum : ℝ) := by exact_mod_cast hkpos
      linarith
    rw [hzero hksum0] at hx'11
    exact (mem_familyF11_iff H).mpr ⟨hH_chem, hx'11⟩
  refine ⟨hfwd G, fun hG11 ↦ ?_⟩
  classical
  obtain ⟨hG_chem, hG_cnts⟩ := (mem_familyF11_iff G).mp hG11
  let S : Finset (SimpleGraph V) := (Set.toFinite
    {H : SimpleGraph V | IsChemicalGraph H ∧ H.edgeSet.ncard = G.edgeSet.ncard}).toFinset
  have hGS : G ∈ S := (Set.Finite.mem_toFinset _).mpr ⟨hG_chem, rfl⟩
  obtain ⟨H₀, hH₀S, hH₀_max⟩ :=
    Finset.exists_max_image S (fun H ↦ albertsonIndex.evalGraph H) ⟨G, hGS⟩
  obtain ⟨hH₀_chem, hH₀m⟩ := (Set.Finite.mem_toFinset _).mp hH₀S
  have hmaxH₀ : Maximizes albertsonIndex H₀ := by
    refine (maximizes_def albertsonIndex H₀).mpr ⟨hH₀_chem, fun H hH hHm ↦ ?_⟩
    exact hH₀_max H ((Set.Finite.mem_toFinset _).mpr ⟨hH, hHm.trans hH₀m⟩)
  obtain ⟨_, hH₀_cnts⟩ := (mem_familyF11_iff H₀).mp (hfwd H₀ hmaxH₀)
  have heq : albertsonIndex.evalGraph H₀ = albertsonIndex.evalGraph G := by
    rw [TopologicalIndex.evalGraph_def, TopologicalIndex.evalGraph_def]
    exact albertsonIndex_evalCounts_of_inFamilyF11Counts (hH₀m ▸ hH₀_cnts) hG_cnts
  refine (maximizes_def albertsonIndex G).mpr ⟨hG_chem, fun H hH hHm ↦ ?_⟩
  exact (hH₀_max H ((Set.Finite.mem_toFinset _).mpr ⟨hH, hHm⟩)).trans_eq heq

/-! ### 3. Minimization Characterization (`familyF12`, Theorem 23) -/

private lemma even_albertsonNat_of_isChemical {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsChemicalGraph G) : Even (albertsonNat (edgeCounts G)) := by
  obtain ⟨k, hk⟩ := hG.even_x12_add_x23
  refine ⟨k + (edgeCounts G).x13, ?_⟩
  rw [albertsonNat_eq]; omega

private lemma albertsonNat_ne_zero_of_card_lt_ncard {n m : ℕ} {x : EdgeCounts}
    (hmn : n + 1 ≤ m) (hm2 : 2 * m + 3 ≤ 3 * n) (hM : MeetsHansenConditions n m x) :
    albertsonNat x ≠ 0 := by
  intro h0
  rw [albertsonNat_eq] at h0
  have hx12 : x.x12 = 0 := by omega
  have hx13 : x.x13 = 0 := by omega
  have hx23 : x.x23 = 0 := by omega
  obtain ⟨n1, n2, n3, hn1, hn2, hn3, hnsum, hmsum, hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩ := hM
  clear hc1 hc2 hc3 hc5 hc6 hc7
  rw [deltaIndicator_eq_min, deltaIndicator_eq_min, hx23] at hc4
  have hx33 : 3 ≤ x.x33 := by omega
  have hn3_pos : 1 ≤ n3 := by omega
  have hn2_zero : n2 = 0 := by omega
  omega

private lemma not_x13_one_of_x12_zero_x23_zero {n m : ℕ} {x : EdgeCounts}
    (hm2 : 2 * m + 3 ≤ 3 * n)
    (h6n : 6 * n = 9 * x.x12 + 8 * x.x13 + 6 * x.x22 + 5 * x.x23 + 4 * x.x33)
    (hm : m = x.x12 + x.x13 + x.x22 + x.x23 + x.x33)
    (hM : MeetsHansenConditions n m x)
    (hx12 : x.x12 = 0) (hx13 : x.x13 = 1) (hx23 : x.x23 = 0) : False := by
  obtain ⟨n1, n2, n3, hn1, hn2, hn3, hnsum, hmsum, hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩ := hM
  clear hc1 hc2 hc3 hc5 hc6 hc7
  rw [deltaIndicator_eq_min, deltaIndicator_eq_min, hx23] at hc4
  have hn3_pos : 1 ≤ n3 := by omega
  have hn2_zero : n2 = 0 := by omega
  omega

private lemma minimizes_albertson_eq_card_sub_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hmin : Minimizes albertsonIndex G) (hm : G.edgeSet.ncard = Fintype.card V - 1) :
    InFamilyF12Counts (Fintype.card V) G.edgeSet.ncard (edgeCounts G) := by
  obtain ⟨hG_chem, hG_min⟩ := (minimizes_iff_forall_fintype.{0} albertsonIndex G).mp hmin
  have hn7 := hG_chem.seven_le_card
  obtain ⟨hp_chem, hpm, hpc⟩ := isChemicalGraph_pathGraph hn7
  have hle := hG_min (SimpleGraph.pathGraph (Fintype.card V)) hp_chem (by simp)
    (hpm.trans hm.symm)
  have hevP : albertsonIndex.evalGraph (SimpleGraph.pathGraph (Fintype.card V)) = 2 := by
    rw [albertsonIndex_evalGraph_eq, hpc]; norm_num
  have hal_le : albertsonNat (edgeCounts G) ≤ 2 := by
    rw [hevP, TopologicalIndex.evalGraph_def, ← albertsonNat_cast] at hle
    exact_mod_cast hle
  rw [albertsonNat_eq] at hal_le
  have h6n := hG_chem.six_mul_card_eq
  have hms := hG_chem.ncard_edgeSet_eq_sum
  have hx12 : (edgeCounts G).x12 = 2 := by omega
  have hx22 : ((edgeCounts G).x22 : ℤ) = (G.edgeSet.ncard : ℤ) - 2 := by omega
  have hx_zero : (edgeCounts G).x13 = 0 ∧ (edgeCounts G).x23 = 0 ∧
      (edgeCounts G).x33 = 0 := ⟨by omega, by omega, by omega⟩
  rw [inFamilyF12Counts_def]
  refine Or.inl ⟨by omega, ?_⟩
  rw [toIntVec_eq_iff]
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

private lemma minimizes_albertson_eq_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hmin : Minimizes albertsonIndex G) (hm : G.edgeSet.ncard = Fintype.card V) :
    InFamilyF12Counts (Fintype.card V) G.edgeSet.ncard (edgeCounts G) := by
  obtain ⟨hG_chem, hG_min⟩ := (minimizes_iff_forall_fintype.{0} albertsonIndex G).mp hmin
  have hn7 := hG_chem.seven_le_card
  obtain ⟨hc_chem, hcm, hcc⟩ := isChemicalGraph_cycleGraph hn7
  have hle := hG_min (SimpleGraph.cycleGraph (Fintype.card V)) hc_chem (by simp)
    (hcm.trans hm.symm)
  have hevC : albertsonIndex.evalGraph (SimpleGraph.cycleGraph (Fintype.card V)) = 0 := by
    rw [albertsonIndex_evalGraph_eq, hcc]; norm_num
  have hal_le : albertsonNat (edgeCounts G) = 0 := by
    rw [hevC, TopologicalIndex.evalGraph_def, ← albertsonNat_cast] at hle
    have h0 : albertsonNat (edgeCounts G) ≤ 0 := by exact_mod_cast hle
    omega
  rw [albertsonNat_eq] at hal_le
  have h6n := hG_chem.six_mul_card_eq
  have hms := hG_chem.ncard_edgeSet_eq_sum
  rw [inFamilyF12Counts_def]
  refine Or.inr (Or.inl ⟨hm, ?_⟩)
  rw [toIntVec_eq_iff]
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

private lemma inFamilyF12Counts_of_card_add_one {n m : ℕ} {x : EdgeCounts}
    (hn7 : 7 ≤ n) (hm : m = n + 1)
    (h6n : 6 * n = 9 * x.x12 + 8 * x.x13 + 6 * x.x22 + 5 * x.x23 + 4 * x.x33)
    (hms : m = x.x12 + x.x13 + x.x22 + x.x23 + x.x33)
    (hM : MeetsHansenConditions n m x) (hx12_le : x.x12 ≤ x.x23)
    (heven : Even (albertsonNat x)) (hne0 : albertsonNat x ≠ 0) (hle4 : albertsonNat x ≤ 4) :
    InFamilyF12Counts n m x := by
  obtain ⟨k, hk⟩ := heven
  have hal_cases : albertsonNat x = 2 ∨ albertsonNat x = 4 := by
    rw [albertsonNat_eq] at *; omega
  rw [albertsonNat_eq] at hal_cases
  obtain ⟨n1, n2, n3, hn1, hn2, hn3, hnsum, hmsum, hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩ := hM
  clear hc2 hc3 hc5 hc6 hc7
  rw [deltaIndicator_eq_min, deltaIndicator_eq_min] at hc4
  rcases hal_cases with h2 | h4
  · exfalso
    have hsplit2 : (x.x12 = 0 ∧ x.x13 = 1 ∧ x.x23 = 0) ∨
        (x.x12 = 1 ∧ x.x13 = 0 ∧ x.x23 = 1) ∨
        (x.x12 = 0 ∧ x.x13 = 0 ∧ x.x23 = 2) := by
      clear hn7 hm h6n hms hne0 hle4 k hk hn1 hn2 hn3 hnsum hmsum hc1 hc4
      omega
    rcases hsplit2 with ⟨hx12, hx13, hx23⟩ | ⟨hx12, hx13, hx23⟩ | ⟨hx12, hx13, hx23⟩
    · rw [hx23] at hc4
      have hn3_pos : 1 ≤ n3 := by omega
      have hn2_zero : n2 = 0 := by omega
      omega
    · have hn3_eq : n3 = 3 := by clear hc1 hc4 k hk; omega
      have hc1_3 := hc1 (by simp [hn3_eq])
      rw [hn3_eq] at hc1_3; clear hc4 k hk; omega
    · have hn3_eq : n3 = 2 := by clear hc1 hc4 k hk; omega
      have hc1_2 := hc1 (by simp [hn3_eq])
      rw [hn3_eq] at hc1_2; clear hc4 k hk; omega
  · rw [inFamilyF12Counts_def]
    have hsplit4 : (x.x12 = 0 ∧ x.x13 = 2 ∧ x.x23 = 0) ∨
        (x.x12 = 2 ∧ x.x13 = 0 ∧ x.x23 = 2) ∨
        (x.x12 = 1 ∧ x.x13 = 1 ∧ x.x23 = 1) ∨
        (x.x12 = 1 ∧ x.x13 = 0 ∧ x.x23 = 3) ∨
        (x.x12 = 0 ∧ x.x13 = 1 ∧ x.x23 = 2) ∨
        (x.x12 = 0 ∧ x.x13 = 0 ∧ x.x23 = 4) := by
      clear hn7 hm h6n hms hne0 hle4 k hk hn1 hn2 hn3 hnsum hmsum hc1 hc4
      omega
    rcases hsplit4 with ⟨hx12, hx13, hx23⟩ | ⟨hx12, hx13, hx23⟩ | ⟨hx12, hx13, hx23⟩ |
        ⟨hx12, hx13, hx23⟩ | ⟨hx12, hx13, hx23⟩ | ⟨hx12, hx13, hx23⟩
    · exfalso; clear hc1 k hk; rw [hx23] at hc4; omega
    all_goals
      clear hc1 hc4 n1 n2 n3 hn1 hn2 hn3 hnsum hmsum k hk hne0 hle4 hx12_le h4
    · refine Or.inr (Or.inr (Or.inl ⟨hm, Or.inl ⟨by omega, ?_⟩⟩))
      rw [toIntVec_eq_iff]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩
    · refine Or.inr (Or.inr (Or.inl ⟨hm, Or.inr (Or.inl ?_)⟩))
      rw [toIntVec_eq_iff]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩
    · refine Or.inr (Or.inr (Or.inl ⟨hm, Or.inr (Or.inr (Or.inl ?_))⟩))
      rw [toIntVec_eq_iff]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩
    · refine Or.inr (Or.inr (Or.inl ⟨hm, Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩))
      rw [toIntVec_eq_iff]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩
    · refine Or.inr (Or.inr (Or.inl ⟨hm, Or.inr (Or.inr (Or.inr (Or.inr ?_)))⟩))
      rw [toIntVec_eq_iff]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩

private lemma minimizes_albertson_eq_card_add_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hmin : Minimizes albertsonIndex G) (hm : G.edgeSet.ncard = Fintype.card V + 1) :
    InFamilyF12Counts (Fintype.card V) G.edgeSet.ncard (edgeCounts G) := by
  obtain ⟨hG_chem, hG_min⟩ := (minimizes_def albertsonIndex G).mp hmin
  have hn7 := hG_chem.seven_le_card
  have hm2 := ((isChemicalGraph_iff_nat G).mp hG_chem).2.2.1
  obtain ⟨H, hH12, hHm⟩ := exists_mem_familyF12 (V := V) hn7 (by omega) hm2
  obtain ⟨hH_chem, hH_cnts⟩ := (mem_familyF12_iff H).mp hH12
  have hle := hG_min H hH_chem hHm
  have hH_val : albertsonNat (edgeCounts H) = 4 := by
    have hval := albertsonNat_of_inFamilyF12Counts (hHm ▸ hH_cnts)
    split_ifs at hval <;> omega
  have hal_le : albertsonNat (edgeCounts G) ≤ 4 := by
    rw [TopologicalIndex.evalGraph_def, TopologicalIndex.evalGraph_def,
      ← albertsonNat_cast, ← albertsonNat_cast, hH_val] at hle
    exact_mod_cast hle
  have hM := hG_chem.meetsHansenConditions
  have hal_ne0 : albertsonNat (edgeCounts G) ≠ 0 :=
    albertsonNat_ne_zero_of_card_lt_ncard (by omega) hm2 hM
  have hnot_path : ¬ Nonempty (G ≃g SimpleGraph.pathGraph (Fintype.card V)) := by
    rintro ⟨iso⟩
    have := (Iso.ncard_edgeSet_eq iso).trans (ncard_edgeSet_pathGraph (by omega))
    omega
  exact inFamilyF12Counts_of_card_add_one hn7 hm hG_chem.six_mul_card_eq
    hG_chem.ncard_edgeSet_eq_sum hM (hG_chem.x12_le_x23_of_not_iso_pathGraph hnot_path)
    (even_albertsonNat_of_isChemical hG_chem) hal_ne0 hal_le

private lemma minimizes_albertson_card_add_one_lt {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hmin : Minimizes albertsonIndex G) (hm : Fintype.card V + 1 < G.edgeSet.ncard) :
    InFamilyF12Counts (Fintype.card V) G.edgeSet.ncard (edgeCounts G) := by
  obtain ⟨hG_chem, hG_min⟩ := (minimizes_def albertsonIndex G).mp hmin
  have hn7 := hG_chem.seven_le_card
  have hm2 := ((isChemicalGraph_iff_nat G).mp hG_chem).2.2.1
  obtain ⟨H, hH12, hHm⟩ := exists_mem_familyF12 (V := V) hn7 (by omega) hm2
  obtain ⟨hH_chem, hH_cnts⟩ := (mem_familyF12_iff H).mp hH12
  have hle := hG_min H hH_chem hHm
  have hH_val : albertsonNat (edgeCounts H) = 2 := by
    have hval := albertsonNat_of_inFamilyF12Counts (hHm ▸ hH_cnts)
    split_ifs at hval <;> omega
  have hal_le : albertsonNat (edgeCounts G) ≤ 2 := by
    rw [TopologicalIndex.evalGraph_def, TopologicalIndex.evalGraph_def,
      ← albertsonNat_cast, ← albertsonNat_cast, hH_val] at hle
    exact_mod_cast hle
  have hM := hG_chem.meetsHansenConditions
  have hal_ne0 : albertsonNat (edgeCounts G) ≠ 0 :=
    albertsonNat_ne_zero_of_card_lt_ncard (by omega) hm2 hM
  obtain ⟨k, hk⟩ := even_albertsonNat_of_isChemical hG_chem
  have hnot_path : ¬ Nonempty (G ≃g SimpleGraph.pathGraph (Fintype.card V)) := by
    rintro ⟨iso⟩
    have := (Iso.ncard_edgeSet_eq iso).trans (ncard_edgeSet_pathGraph (by omega))
    omega
  have hx12_le := hG_chem.x12_le_x23_of_not_iso_pathGraph hnot_path
  have h6n := hG_chem.six_mul_card_eq
  have hms := hG_chem.ncard_edgeSet_eq_sum
  have hal2 : albertsonNat (edgeCounts G) = 2 := by
    rw [albertsonNat_eq] at *; omega
  rw [albertsonNat_eq] at hal2
  rw [inFamilyF12Counts_def]
  rcases (by omega :
      ((edgeCounts G).x12 = 0 ∧ (edgeCounts G).x13 = 1 ∧ (edgeCounts G).x23 = 0) ∨
      ((edgeCounts G).x12 = 0 ∧ (edgeCounts G).x13 = 0 ∧ (edgeCounts G).x23 = 2) ∨
      ((edgeCounts G).x12 = 1 ∧ (edgeCounts G).x13 = 0 ∧ (edgeCounts G).x23 = 1)) with
      ⟨hx12, hx13, hx23⟩ | ⟨hx12, hx13, hx23⟩ | ⟨hx12, hx13, hx23⟩
  · exfalso
    exact not_x13_one_of_x12_zero_x23_zero hm2 h6n hms hM hx12 hx13 hx23
  · refine Or.inr (Or.inr (Or.inr ⟨hm, hm2, Or.inl ?_⟩))
    rw [toIntVec_eq_iff]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  · refine Or.inr (Or.inr (Or.inr ⟨hm, hm2, Or.inr ?_⟩))
    rw [toIntVec_eq_iff]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- A chemical graph minimizes `albertsonIndex` over all chemical graphs of the same order and
size if and only if it belongs to `familyF12 V`. -/
theorem minimizes_albertsonIndex_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Minimizes albertsonIndex G ↔ G ∈ familyF12 V := by
  have hfwd : ∀ H : SimpleGraph V, Minimizes albertsonIndex H → H ∈ familyF12 V := by
    intro H hmin
    have hH_chem := (minimizes_def albertsonIndex H).mp hmin |>.1
    have hn7 := hH_chem.seven_le_card
    have hm1 := hH_chem.card_le_ncard_edgeSet_add_one
    refine (mem_familyF12_iff H).mpr ⟨hH_chem, ?_⟩
    by_cases h1 : H.edgeSet.ncard = Fintype.card V - 1
    · exact minimizes_albertson_eq_card_sub_one hmin h1
    · by_cases h2 : H.edgeSet.ncard = Fintype.card V
      · exact minimizes_albertson_eq_card hmin h2
      · by_cases h3 : H.edgeSet.ncard = Fintype.card V + 1
        · exact minimizes_albertson_eq_card_add_one hmin h3
        · exact minimizes_albertson_card_add_one_lt hmin (by omega)
  refine ⟨hfwd G, fun hG12 ↦ ?_⟩
  classical
  obtain ⟨hG_chem, hG_cnts⟩ := (mem_familyF12_iff G).mp hG12
  let S : Finset (SimpleGraph V) := (Set.toFinite
    {H : SimpleGraph V | IsChemicalGraph H ∧ H.edgeSet.ncard = G.edgeSet.ncard}).toFinset
  have hGS : G ∈ S := (Set.Finite.mem_toFinset _).mpr ⟨hG_chem, rfl⟩
  obtain ⟨H₀, hH₀S, hH₀_min⟩ :=
    Finset.exists_min_image S (fun H ↦ albertsonIndex.evalGraph H) ⟨G, hGS⟩
  obtain ⟨hH₀_chem, hH₀m⟩ := (Set.Finite.mem_toFinset _).mp hH₀S
  have hminH₀ : Minimizes albertsonIndex H₀ := by
    refine (minimizes_def albertsonIndex H₀).mpr ⟨hH₀_chem, fun H hH hHm ↦ ?_⟩
    exact hH₀_min H ((Set.Finite.mem_toFinset _).mpr ⟨hH, hHm.trans hH₀m⟩)
  obtain ⟨_, hH₀_cnts⟩ := (mem_familyF12_iff H₀).mp (hfwd H₀ hminH₀)
  have heq : albertsonIndex.evalGraph G = albertsonIndex.evalGraph H₀ := by
    rw [TopologicalIndex.evalGraph_def, TopologicalIndex.evalGraph_def]
    exact albertsonIndex_evalCounts_of_inFamilyF12Counts hG_cnts (hH₀m ▸ hH₀_cnts)
  refine (minimizes_def albertsonIndex G).mpr ⟨hG_chem, fun H hH hHm ↦ ?_⟩
  exact heq.trans_le (hH₀_min H ((Set.Finite.mem_toFinset _).mpr ⟨hH, hHm⟩))

/-! ### 4. Extremal Graph Set for `albertsonIndex` -/

/-- The set of all extremal chemical graphs for `albertsonIndex` on `V` is
`familyF11 V ∪ familyF12 V`. -/
theorem extremalSet_albertsonIndex (V : Type*) [Fintype V] :
    extremalSet V albertsonIndex = familyF11 V ∪ familyF12 V := by
  ext G
  rw [mem_extremalSet_iff, isExtremal_iff_maximizes_or_minimizes, maximizes_albertsonIndex_iff,
    minimizes_albertsonIndex_iff, Set.mem_union]

end Papers.arxiv_2501_02246
