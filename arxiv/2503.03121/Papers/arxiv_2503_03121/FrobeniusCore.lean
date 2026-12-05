module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyunsoo Cho, Eunmi Kim, Ae Ja Yee, "The
   Littlewood decomposition via colored Frobenius partitions", arXiv:2503.03121,
   https://arxiv.org/abs/2503.03121, DOI: https://doi.org/10.1007/s11139-025-01186-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.CorePartition
public import PaperLib.Combinatorics.Young.FrobeniusSymbol
public import Mathlib.Data.Nat.ModEq
public import Papers.arxiv_2503_03121.ColoredFrobenius

/-!
# Frobenius Partition Representation of $t$-Core Partitions

This module formalizes the Frobenius partition analysis of hook lengths and $t$-core partitions
from Cho, Kim, and Yee, *The Littlewood decomposition via colored Frobenius partitions*
(`arXiv:2503.03121`, Section 3.2). All declarations live in `namespace Papers.arxiv_2503_03121`:

1. **Extended Frobenius arm and leg functions**: `frobeniusArmExt` and `frobeniusLegExt` extend
   `YoungDiagram.frobeniusArm` and `YoungDiagram.frobeniusLeg` by `-1` at and beyond the Durfee
   side length `μ.durfee`, with definitional and `@[simp, grind =]` evaluation, transpose, and
   bottom-diagram lemmas.
2. **Three-case hook-length analysis**: every cell `(i, j) ∈ μ` satisfies `i < μ.durfee` or
   `j < μ.durfee` (`lt_durfee_or_lt_durfee_of_mem`), partitioning `μ` into:
   - Case 1 (`i < μ.durfee ∧ j < μ.durfee`): exact formula
     `μ.hookLength (i, j) = μ.frobeniusArm i + μ.frobeniusLeg j + 1`.
   - Case 2 (`i < μ.durfee ∧ μ.durfee ≤ j`): tight Frobenius-arm bounds for `μ.hookLength (i, j)`,
     the row-wise existence equivalence `exists_col_hookLength_eq_iff_case2`, and unique witness
     `existsUnique_col_hookLength_eq_of_case2`.
   - Case 3 (`j < μ.durfee ∧ μ.durfee ≤ i`): dual Frobenius-leg bounds, column-wise existence
     equivalence `exists_row_hookLength_eq_iff_case3`, and unique witness
     `existsUnique_row_hookLength_eq_of_case3`.
3. **Frobenius and colored-Frobenius characterizations of $t$-cores**: proves the Frobenius
   characterization of $t$-core Young diagrams (`isCore_iff_frobenius`), its modular congruence
   form (`isCore_iff_frobenius_modEq`), its `Nat.Partition` specialization
   (`partition_isCore_iff_frobenius`), the residue-level equivalent
   (`isCore_iff_kolitsch_residue`), and Kolitsch's $t$-colored Frobenius $t$-core characterization
   directly on `kolitschMap` (`isCore_iff_kolitschMap`, `partition_isCore_iff_kolitschMap`).
4. **Worked examples and core witnesses**: verifies the Case 1 and Case 2 identities on the
   partition `(8, 7, 7, 4, 4, 2)` and checks positive and negative $t$-core witnesses on nontrivial
   diagrams.

## Main declarations

- `frobeniusArmExt`, `frobeniusLegExt`, `frobeniusArmExt_def`, `frobeniusLegExt_def`,
  `frobeniusArmExt_of_lt`, `frobeniusArmExt_of_le`, `frobeniusLegExt_of_lt`,
  `frobeniusLegExt_of_le`.
- `lt_durfee_or_lt_durfee_of_mem`, `mem_of_lt_durfee`,
  `hookLength_eq_frobeniusArm_add_frobeniusLeg_add_one`, `hookLength_eq_iff_case1`.
- `colLen_le_durfee_of_durfee_le`, `hookLength_case2_bounds`,
  `exists_col_hookLength_eq_iff_case2`, `existsUnique_col_hookLength_eq_of_case2`.
- `rowLen_le_durfee_of_durfee_le`, `hookLength_case3_bounds`,
  `exists_row_hookLength_eq_iff_case3`, `existsUnique_row_hookLength_eq_of_case3`.
- `isCore_iff_frobenius`, `isCore_iff_frobenius_modEq`, `partition_isCore_iff_frobenius`,
  `isCore_iff_kolitsch_residue`, `isCore_iff_kolitschMap`, `partition_isCore_iff_kolitschMap`.
- `exampleDiagram877442_hook_case1`, `exampleDiagram877442_hook_case2`, `isCore_three_fourTwo`,
  `not_isCore_five_exampleDiagram877442`.

## Source correspondence

Source file:
`Littlewood_decomposition_via_colored_Frobenius_partitions_re.tex`
(`arXiv:2503.03121`):
- Section 3.2:
  - Case 1 (lines 538–542): `mem_of_lt_durfee`,
    `hookLength_eq_frobeniusArm_add_frobeniusLeg_add_one`, `hookLength_eq_iff_case1`,
    `exampleDiagram877442_hook_case1`.
  - Case 2 (`\eqref{length2}`, $a_{s+1} = -1$, lines 577–605): `frobeniusArmExt`,
    `colLen_le_durfee_of_durfee_le`, `hookLength_case2_bounds`,
    `exists_col_hookLength_eq_iff_case2`, `existsUnique_col_hookLength_eq_of_case2`,
    `exampleDiagram877442_hook_case2`.
  - Case 3 ($b_{s+1} = -1$, lines 607–611): `frobeniusLegExt`,
    `rowLen_le_durfee_of_durfee_le`, `hookLength_case3_bounds`,
    `exists_row_hookLength_eq_iff_case3`, `existsUnique_row_hookLength_eq_of_case3`.
- Theorem `\ref{main1}` (lines 174–184 & 615–643): `isCore_iff_frobenius`,
  `isCore_iff_frobenius_modEq`, `partition_isCore_iff_frobenius`.
- Theorem `\ref{thm3.1}` (Kolitsch, lines 647–649):
  `isCore_iff_kolitsch_residue`, `isCore_iff_kolitschMap`, `partition_isCore_iff_kolitschMap`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_03121

/-! ### Extended Frobenius Arm and Leg Functions -/

/-- Extended Frobenius arm sequence of a Young diagram `μ`, taking `μ.frobeniusArm k` for
`k < μ.durfee` and `-1` for `μ.durfee ≤ k`. -/
def frobeniusArmExt (μ : YoungDiagram) (k : ℕ) : ℤ :=
  if k < μ.durfee then (μ.frobeniusArm k : ℤ) else -1

/-- Definitional formula for `frobeniusArmExt`. -/
theorem frobeniusArmExt_def (μ : YoungDiagram) (k : ℕ) :
    frobeniusArmExt μ k = if k < μ.durfee then (μ.frobeniusArm k : ℤ) else -1 := rfl

@[simp, grind =]
theorem frobeniusArmExt_of_lt {μ : YoungDiagram} {k : ℕ} (hk : k < μ.durfee) :
    frobeniusArmExt μ k = (μ.frobeniusArm k : ℤ) := by
  rw [frobeniusArmExt_def, ite_eq_left hk]

@[simp, grind =]
theorem frobeniusArmExt_of_le {μ : YoungDiagram} {k : ℕ} (hk : μ.durfee ≤ k) :
    frobeniusArmExt μ k = -1 := by
  rw [frobeniusArmExt_def, ite_eq_right (Nat.not_lt.mpr hk)]

/-- Extended Frobenius leg sequence of a Young diagram `μ`, taking `μ.frobeniusLeg k` for
`k < μ.durfee` and `-1` for `μ.durfee ≤ k`. -/
def frobeniusLegExt (μ : YoungDiagram) (k : ℕ) : ℤ :=
  if k < μ.durfee then (μ.frobeniusLeg k : ℤ) else -1

/-- Definitional formula for `frobeniusLegExt`. -/
theorem frobeniusLegExt_def (μ : YoungDiagram) (k : ℕ) :
    frobeniusLegExt μ k = if k < μ.durfee then (μ.frobeniusLeg k : ℤ) else -1 := rfl

@[simp, grind =]
theorem frobeniusLegExt_of_lt {μ : YoungDiagram} {k : ℕ} (hk : k < μ.durfee) :
    frobeniusLegExt μ k = (μ.frobeniusLeg k : ℤ) := by
  rw [frobeniusLegExt_def, ite_eq_left hk]

@[simp, grind =]
theorem frobeniusLegExt_of_le {μ : YoungDiagram} {k : ℕ} (hk : μ.durfee ≤ k) :
    frobeniusLegExt μ k = -1 := by
  rw [frobeniusLegExt_def, ite_eq_right (Nat.not_lt.mpr hk)]

/-- Transposing swaps `frobeniusArmExt` and `frobeniusLegExt`. -/
@[simp, grind =]
theorem frobeniusArmExt_transpose (μ : YoungDiagram) (k : ℕ) :
    frobeniusArmExt μ.transpose k = frobeniusLegExt μ k := by
  rw [frobeniusArmExt_def, frobeniusLegExt_def, YoungDiagram.durfee_transpose,
    YoungDiagram.frobeniusArm_transpose]

/-- Transposing swaps `frobeniusLegExt` and `frobeniusArmExt`. -/
@[simp, grind =]
theorem frobeniusLegExt_transpose (μ : YoungDiagram) (k : ℕ) :
    frobeniusLegExt μ.transpose k = frobeniusArmExt μ k := by
  rw [frobeniusLegExt_def, frobeniusArmExt_def, YoungDiagram.durfee_transpose,
    YoungDiagram.frobeniusLeg_transpose]

/-- Evaluation of `frobeniusArmExt` on the empty diagram `⊥`. -/
@[grind =]
theorem frobeniusArmExt_bot (k : ℕ) : frobeniusArmExt ⊥ k = -1 := by
  rw [frobeniusArmExt_def, YoungDiagram.durfee_bot]
  simp

/-- Evaluation of `frobeniusLegExt` on the empty diagram `⊥`. -/
@[grind =]
theorem frobeniusLegExt_bot (k : ℕ) : frobeniusLegExt ⊥ k = -1 := by
  rw [frobeniusLegExt_def, YoungDiagram.durfee_bot]
  simp

/-! ### Three-Case Hook-Length Analysis -/

private theorem durfee_le_rowLen_of_lt {μ : YoungDiagram} {i : ℕ} (hi : i < μ.durfee) :
    μ.durfee ≤ μ.rowLen i := by
  have hmem : (i, μ.durfee - 1) ∈ μ :=
    YoungDiagram.le_durfee_iff_subset.mp le_rfl i hi (μ.durfee - 1) (by omega)
  have hlt := YoungDiagram.mem_iff_lt_rowLen.mp hmem
  omega

private theorem durfee_le_colLen_of_lt {μ : YoungDiagram} {j : ℕ} (hj : j < μ.durfee) :
    μ.durfee ≤ μ.colLen j := by
  simpa [YoungDiagram.rowLen_transpose, YoungDiagram.durfee_transpose] using
    durfee_le_rowLen_of_lt (μ := μ.transpose) (i := j) (by simpa using hj)

/-- Every cell `(i, j)` of a Young diagram `μ` lies in row `< μ.durfee` or column `< μ.durfee`.
-/
theorem lt_durfee_or_lt_durfee_of_mem {μ : YoungDiagram} {i j : ℕ} (hij : (i, j) ∈ μ) :
    i < μ.durfee ∨ j < μ.durfee := by
  by_contra hnot
  have hi : μ.durfee ≤ i := by omega
  have hj : μ.durfee ≤ j := by omega
  have hdiag : (μ.durfee, μ.durfee) ∈ μ := μ.up_left_mem hi hj hij
  exact (Nat.lt_irrefl μ.durfee) (YoungDiagram.lt_durfee_iff.mpr hdiag)

/-- Every cell `(i, j)` inside the `μ.durfee × μ.durfee` Durfee square belongs to `μ`. -/
theorem mem_of_lt_durfee {μ : YoungDiagram} {i j : ℕ} (hi : i < μ.durfee) (hj : j < μ.durfee) :
    (i, j) ∈ μ :=
  YoungDiagram.le_durfee_iff_subset.mp le_rfl i hi j hj

/-- **Case 1 hook-length formula**: inside the Durfee square (`i < μ.durfee` and `j < μ.durfee`),
`μ.hookLength (i, j) = μ.frobeniusArm i + μ.frobeniusLeg j + 1`. -/
theorem hookLength_eq_frobeniusArm_add_frobeniusLeg_add_one {μ : YoungDiagram} {i j : ℕ}
    (hi : i < μ.durfee) (hj : j < μ.durfee) :
    μ.hookLength (i, j) = μ.frobeniusArm i + μ.frobeniusLeg j + 1 := by
  have hrow : μ.durfee ≤ μ.rowLen i := durfee_le_rowLen_of_lt hi
  have hcol : μ.durfee ≤ μ.colLen j := durfee_le_colLen_of_lt hj
  rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def,
    YoungDiagram.frobeniusArm_eq_rowLen_sub, YoungDiagram.frobeniusLeg_eq_colLen_sub]
  dsimp only
  omega

/-- Inside the Durfee square (`i < μ.durfee` and `j < μ.durfee`), `μ.hookLength (i, j) = h` holds
if and only if `μ.frobeniusArm i + μ.frobeniusLeg j + 1 = h`. -/
theorem hookLength_eq_iff_case1 {μ : YoungDiagram} {i j h : ℕ} (hi : i < μ.durfee)
    (hj : j < μ.durfee) :
    μ.hookLength (i, j) = h ↔ μ.frobeniusArm i + μ.frobeniusLeg j + 1 = h := by
  rw [hookLength_eq_frobeniusArm_add_frobeniusLeg_add_one hi hj]

/-- Any column `j ≥ μ.durfee` has height at most `μ.durfee`. -/
theorem colLen_le_durfee_of_durfee_le {μ : YoungDiagram} {j : ℕ} (hj : μ.durfee ≤ j) :
    μ.colLen j ≤ μ.durfee := by
  by_contra hgt
  have hmem : (μ.durfee, j) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
  have hdiag : (μ.durfee, μ.durfee) ∈ μ := μ.up_left_mem le_rfl hj hmem
  exact (Nat.lt_irrefl μ.durfee) (YoungDiagram.lt_durfee_iff.mpr hdiag)

/-- **Case 2 hook-length bounds**: for `(i, j) ∈ μ` with `i < μ.durfee ≤ j`, the hook length
satisfies `(a_i : ℤ) - (a_{μ'_j - 1} : ℤ) < h_{i,j} < (a_i : ℤ) - frobeniusArmExt μ μ'_j`. -/
theorem hookLength_case2_bounds {μ : YoungDiagram} {i j : ℕ} (hij : (i, j) ∈ μ)
    (hi : i < μ.durfee) (hj : μ.durfee ≤ j) :
    (μ.frobeniusArm i : ℤ) - (μ.frobeniusArm (μ.colLen j - 1) : ℤ) < (μ.hookLength (i, j) : ℤ) ∧
      (μ.hookLength (i, j) : ℤ) < (μ.frobeniusArm i : ℤ) - frobeniusArmExt μ (μ.colLen j) := by
  have hcol_le : μ.colLen j ≤ μ.durfee := colLen_le_durfee_of_durfee_le hj
  have hcol_pos : 0 < μ.colLen j := by
    have := YoungDiagram.mem_iff_lt_colLen.mp hij
    omega
  have hi_lt_col : i < μ.colLen j := YoungDiagram.mem_iff_lt_colLen.mp hij
  have hj_lt_row : j < μ.rowLen i := YoungDiagram.mem_iff_lt_rowLen.mp hij
  have hrow_i : μ.durfee ≤ μ.rowLen i := durfee_le_rowLen_of_lt hi
  have hk_lt : μ.colLen j - 1 < μ.durfee := by omega
  have hrow_k : μ.durfee ≤ μ.rowLen (μ.colLen j - 1) := durfee_le_rowLen_of_lt hk_lt
  have hmem_k : (μ.colLen j - 1, j) ∈ μ :=
    YoungDiagram.mem_iff_lt_colLen.mpr (Nat.sub_lt hcol_pos Nat.one_pos)
  have hj_lt_row_k : j < μ.rowLen (μ.colLen j - 1) := YoungDiagram.mem_iff_lt_rowLen.mp hmem_k
  have hhook : (μ.hookLength (i, j) : ℤ) =
      (μ.rowLen i : ℤ) - (j : ℤ) + (μ.colLen j : ℤ) - 1 - (i : ℤ) := by
    rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def]
    dsimp only
    omega
  have harm_i : (μ.frobeniusArm i : ℤ) = (μ.rowLen i : ℤ) - 1 - (i : ℤ) := by
    rw [YoungDiagram.frobeniusArm_eq_rowLen_sub]
    omega
  have harm_k : (μ.frobeniusArm (μ.colLen j - 1) : ℤ) =
      (μ.rowLen (μ.colLen j - 1) : ℤ) - 1 - ((μ.colLen j - 1 : ℕ) : ℤ) := by
    rw [YoungDiagram.frobeniusArm_eq_rowLen_sub]
    omega
  refine ⟨by omega, ?_⟩
  rcases lt_or_eq_of_le hcol_le with hcol_lt | hcol_eq
  · have hnot_mem : (μ.colLen j, j) ∉ μ := fun h ↦
      (Nat.lt_irrefl (μ.colLen j)) (YoungDiagram.mem_iff_lt_colLen.mp h)
    have hrow_col : μ.rowLen (μ.colLen j) ≤ j :=
      Nat.not_lt.mp (mt YoungDiagram.mem_iff_lt_rowLen.mpr hnot_mem)
    have hrow_col_durf : μ.durfee ≤ μ.rowLen (μ.colLen j) := durfee_le_rowLen_of_lt hcol_lt
    have harm_col : (μ.frobeniusArm (μ.colLen j) : ℤ) =
        (μ.rowLen (μ.colLen j) : ℤ) - 1 - (μ.colLen j : ℤ) := by
      rw [YoungDiagram.frobeniusArm_eq_rowLen_sub]
      omega
    rw [frobeniusArmExt_of_lt hcol_lt, harm_col]
    omega
  · rw [frobeniusArmExt_of_le (le_of_eq hcol_eq.symm)]
    omega

/-- **Case 2 row-wise hook existence**: for `i < μ.durfee` and `1 ≤ h`, row `i` contains a cell
`(i, j) ∈ μ` with `μ.durfee ≤ j` and `μ.hookLength (i, j) = h` if and only if `h ≤ μ.frobeniusArm i`
and `μ.frobeniusArm i - h ∉ μ.frobeniusTop`. -/
theorem exists_col_hookLength_eq_iff_case2 {μ : YoungDiagram} {i h : ℕ} (hi : i < μ.durfee)
    (hh : 1 ≤ h) :
    (∃ j, μ.durfee ≤ j ∧ (i, j) ∈ μ ∧ μ.hookLength (i, j) = h) ↔
      (h ≤ μ.frobeniusArm i ∧ μ.frobeniusArm i - h ∉ μ.frobeniusTop) := by
  constructor
  · rintro ⟨j, hj, hij, rfl⟩
    obtain ⟨hlo, hhi⟩ := hookLength_case2_bounds hij hi hj
    have hcol_le : μ.colLen j ≤ μ.durfee := colLen_le_durfee_of_durfee_le hj
    have hcol_pos : 0 < μ.colLen j := by
      have := YoungDiagram.mem_iff_lt_colLen.mp hij
      omega
    have hle : μ.hookLength (i, j) ≤ μ.frobeniusArm i := by
      rcases lt_or_eq_of_le hcol_le with hlt | heq
      · rw [frobeniusArmExt_of_lt hlt] at hhi
        omega
      · rw [frobeniusArmExt_of_le (le_of_eq heq.symm)] at hhi
        omega
    refine ⟨hle, fun hmem ↦ ?_⟩
    obtain ⟨k, hk, hkf⟩ := YoungDiagram.mem_frobeniusTop_iff.mp hmem
    have hkf_int : (μ.frobeniusArm k : ℤ) =
        (μ.frobeniusArm i : ℤ) - (μ.hookLength (i, j) : ℤ) := by
      rw [hkf]
      omega
    have hlow : frobeniusArmExt μ (μ.colLen j) < (μ.frobeniusArm k : ℤ) := by omega
    have hhigh : (μ.frobeniusArm k : ℤ) < (μ.frobeniusArm (μ.colLen j - 1) : ℤ) := by omega
    have hkl : μ.colLen j - 1 < k := by
      by_contra hnot
      have hle_k : k ≤ μ.colLen j - 1 := Nat.not_lt.mp hnot
      have hanti : μ.frobeniusArm (μ.colLen j - 1) ≤ μ.frobeniusArm k :=
        (μ.strictAntiOn_frobeniusArm).antitoneOn (Set.mem_Iio.mpr hk)
          (Set.mem_Iio.mpr (by omega)) hle_k
      omega
    rcases lt_or_eq_of_le hcol_le with hlt | heq
    · rw [frobeniusArmExt_of_lt hlt] at hlow
      have hanti : μ.frobeniusArm k ≤ μ.frobeniusArm (μ.colLen j) :=
        (μ.strictAntiOn_frobeniusArm).antitoneOn (Set.mem_Iio.mpr hlt)
          (Set.mem_Iio.mpr hk) (by omega)
      omega
    · omega
  · rintro ⟨hle, hnot⟩
    classical
    let a : ℕ := μ.frobeniusArm i - h
    have ha_lt : a < μ.frobeniusArm i := by omega
    have hex : ∃ m : ℕ, m = μ.durfee ∨ (m < μ.durfee ∧ μ.frobeniusArm m ≤ a) :=
      ⟨μ.durfee, Or.inl rfl⟩
    let l : ℕ := Nat.find hex
    have hl_spec : l = μ.durfee ∨ (l < μ.durfee ∧ μ.frobeniusArm l ≤ a) := Nat.find_spec hex
    have hl_le : l ≤ μ.durfee := by
      rcases hl_spec with heq | ⟨hlt, _⟩
      · exact le_of_eq heq
      · exact hlt.le
    have hi_lt_l : i < l := by
      by_contra hnot_lt
      have hl_le_i : l ≤ i := Nat.not_lt.mp hnot_lt
      have hanti : μ.frobeniusArm i ≤ μ.frobeniusArm l :=
        (μ.strictAntiOn_frobeniusArm).antitoneOn (Set.mem_Iio.mpr (hl_le_i.trans_lt hi))
          (Set.mem_Iio.mpr hi) hl_le_i
      rcases hl_spec with heq | ⟨_, hle_a⟩
      · omega
      · exact absurd (hle_a.trans_lt ha_lt) (not_lt_of_ge hanti)
    have hl_pos : 0 < l := lt_of_le_of_lt i.zero_le hi_lt_l
    have hl_pred_lt : l - 1 < μ.durfee := by omega
    have ha_lt_pred : a < μ.frobeniusArm (l - 1) := by
      have hnot_pred := Nat.find_min hex (Nat.sub_lt hl_pos Nat.one_pos)
      push Not at hnot_pred
      exact hnot_pred.2 hl_pred_lt
    have hrow_pred : μ.durfee ≤ μ.rowLen (l - 1) := durfee_le_rowLen_of_lt hl_pred_lt
    have ha_row_pred : a + l < μ.rowLen (l - 1) := by
      rw [YoungDiagram.frobeniusArm_eq_rowLen_sub] at ha_lt_pred
      omega
    have hmem_pred : (l - 1, a + l) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr ha_row_pred
    have hmem_ij : (i, a + l) ∈ μ := μ.up_left_mem (by omega) le_rfl hmem_pred
    have hl_le_col : l ≤ μ.colLen (a + l) := by
      have := YoungDiagram.mem_iff_lt_colLen.mp hmem_pred
      omega
    have hnot_l : (l, a + l) ∉ μ ∧ μ.durfee ≤ a + l := by
      rcases eq_or_lt_of_le hl_le with heq | hl_lt
      · refine ⟨fun hmem ↦ ?_, by rw [heq]; exact Nat.le_add_left _ _⟩
        have hdiag : (l, l) ∈ μ := μ.up_left_mem le_rfl (Nat.le_add_left _ _) hmem
        rw [heq] at hdiag
        exact (Nat.lt_irrefl μ.durfee) (YoungDiagram.lt_durfee_iff.mpr hdiag)
      · have hle_a : μ.frobeniusArm l ≤ a := by
          rcases hl_spec with heq | ⟨_, hle'⟩
          · omega
          · exact hle'
        have hne_a : μ.frobeniusArm l ≠ a := fun heq ↦
          hnot (YoungDiagram.mem_frobeniusTop_iff.mpr ⟨l, hl_lt, heq⟩)
        have hlt_a : μ.frobeniusArm l < a := lt_of_le_of_ne hle_a hne_a
        have hrow_l : μ.durfee ≤ μ.rowLen l := durfee_le_rowLen_of_lt hl_lt
        rw [YoungDiagram.frobeniusArm_eq_rowLen_sub] at hlt_a
        refine ⟨?_, by omega⟩
        rw [YoungDiagram.mem_iff_lt_rowLen]
        omega
    have hcol_le_l : μ.colLen (a + l) ≤ l :=
      Nat.not_lt.mp (mt YoungDiagram.mem_iff_lt_colLen.mpr hnot_l.1)
    have hcol_eq : μ.colLen (a + l) = l := le_antisymm hcol_le_l hl_le_col
    have hrow_i : μ.durfee ≤ μ.rowLen i := durfee_le_rowLen_of_lt hi
    have harm_i : μ.frobeniusArm i = μ.rowLen i - 1 - i :=
      YoungDiagram.frobeniusArm_eq_rowLen_sub μ i
    have ha_eq : a + h = μ.frobeniusArm i := Nat.sub_add_cancel hle
    have haj_lt_row : a + l < μ.rowLen i := YoungDiagram.mem_iff_lt_rowLen.mp hmem_ij
    have hhook_eq : μ.hookLength (i, a + l) = h := by
      rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def]
      dsimp only
      rw [hcol_eq]
      omega
    exact ⟨a + l, hnot_l.2, hmem_ij, hhook_eq⟩

/-- **Case 2 uniqueness**: for `i < μ.durfee` and `1 ≤ h` with `h ≤ μ.frobeniusArm i` and
`μ.frobeniusArm i - h ∉ μ.frobeniusTop`, there is a unique column `j ≥ μ.durfee` with
`(i, j) ∈ μ` and `μ.hookLength (i, j) = h`. -/
theorem existsUnique_col_hookLength_eq_of_case2 {μ : YoungDiagram} {i h : ℕ} (hi : i < μ.durfee)
    (hh : 1 ≤ h) (hle : h ≤ μ.frobeniusArm i) (hnot : μ.frobeniusArm i - h ∉ μ.frobeniusTop) :
    ∃! j, μ.durfee ≤ j ∧ (i, j) ∈ μ ∧ μ.hookLength (i, j) = h := by
  obtain ⟨j, hj, hij, hlen⟩ := (exists_col_hookLength_eq_iff_case2 hi hh).mpr ⟨hle, hnot⟩
  refine ⟨j, ⟨hj, hij, hlen⟩, fun j' ⟨_, hij', hlen'⟩ ↦ ?_⟩
  exact YoungDiagram.eq_of_hookLength_eq_row hij' hij (hlen'.trans hlen.symm)

/-- Any row `i ≥ μ.durfee` has length at most `μ.durfee`. -/
theorem rowLen_le_durfee_of_durfee_le {μ : YoungDiagram} {i : ℕ} (hi : μ.durfee ≤ i) :
    μ.rowLen i ≤ μ.durfee := by
  simpa [YoungDiagram.colLen_transpose, YoungDiagram.durfee_transpose] using
    colLen_le_durfee_of_durfee_le (μ := μ.transpose) (j := i) (by simpa using hi)

/-- **Case 3 hook-length bounds**: for `(i, j) ∈ μ` with `j < μ.durfee ≤ i`, the hook length
satisfies `(b_j : ℤ) - (b_{μ_i - 1} : ℤ) < h_{i,j} < (b_j : ℤ) - frobeniusLegExt μ μ_i`. -/
theorem hookLength_case3_bounds {μ : YoungDiagram} {i j : ℕ} (hij : (i, j) ∈ μ)
    (hj : j < μ.durfee) (hi : μ.durfee ≤ i) :
    (μ.frobeniusLeg j : ℤ) - (μ.frobeniusLeg (μ.rowLen i - 1) : ℤ) < (μ.hookLength (i, j) : ℤ) ∧
      (μ.hookLength (i, j) : ℤ) < (μ.frobeniusLeg j : ℤ) - frobeniusLegExt μ (μ.rowLen i) := by
  have h := hookLength_case2_bounds (μ := μ.transpose) (i := j) (j := i)
    (YoungDiagram.mem_transpose.mpr hij) (by simpa using hj) (by simpa using hi)
  simpa [YoungDiagram.hookLength_transpose, YoungDiagram.colLen_transpose,
    YoungDiagram.frobeniusArm_transpose, frobeniusArmExt_transpose] using h

/-- **Case 3 column-wise hook existence**: for `j < μ.durfee` and `1 ≤ h`, column `j` contains a
cell `(i, j) ∈ μ` with `μ.durfee ≤ i` and `μ.hookLength (i, j) = h` if and only if
`h ≤ μ.frobeniusLeg j` and `μ.frobeniusLeg j - h ∉ μ.frobeniusBot`. -/
theorem exists_row_hookLength_eq_iff_case3 {μ : YoungDiagram} {j h : ℕ} (hj : j < μ.durfee)
    (hh : 1 ≤ h) :
    (∃ i, μ.durfee ≤ i ∧ (i, j) ∈ μ ∧ μ.hookLength (i, j) = h) ↔
      (h ≤ μ.frobeniusLeg j ∧ μ.frobeniusLeg j - h ∉ μ.frobeniusBot) := by
    have hiff := exists_col_hookLength_eq_iff_case2 (μ := μ.transpose) (i := j) (h := h)
      (by simpa using hj) hh
    simpa [YoungDiagram.durfee_transpose, YoungDiagram.mem_transpose,
      YoungDiagram.hookLength_transpose, YoungDiagram.frobeniusArm_transpose,
      YoungDiagram.frobeniusTop_transpose] using hiff

/-- **Case 3 uniqueness**: for `j < μ.durfee` and `1 ≤ h` with `h ≤ μ.frobeniusLeg j` and
`μ.frobeniusLeg j - h ∉ μ.frobeniusBot`, there is a unique row `i ≥ μ.durfee` with
`(i, j) ∈ μ` and `μ.hookLength (i, j) = h`. -/
theorem existsUnique_row_hookLength_eq_of_case3 {μ : YoungDiagram} {j h : ℕ} (hj : j < μ.durfee)
    (hh : 1 ≤ h) (hle : h ≤ μ.frobeniusLeg j) (hnot : μ.frobeniusLeg j - h ∉ μ.frobeniusBot) :
    ∃! i, μ.durfee ≤ i ∧ (i, j) ∈ μ ∧ μ.hookLength (i, j) = h := by
  obtain ⟨i, hi, hij, hlen⟩ := (exists_row_hookLength_eq_iff_case3 hj hh).mpr ⟨hle, hnot⟩
  refine ⟨i, ⟨hi, hij, hlen⟩, fun i' ⟨_, hij', hlen'⟩ ↦ ?_⟩
  exact YoungDiagram.eq_of_hookLength_eq_row (YoungDiagram.mem_transpose.mpr hij')
    (YoungDiagram.mem_transpose.mpr hij)
    (by simpa [YoungDiagram.hookLength_transpose] using hlen'.trans hlen.symm)

/-! ### Frobenius and Residue Characterizations of $t$-Core Partitions -/

private theorem sub_mul_mem_of_sub_closed {S : Finset ℕ} {t : ℕ}
    (hstep : ∀ x ∈ S, t ≤ x → x - t ∈ S) :
    ∀ k x, x ∈ S → k * t ≤ x → x - k * t ∈ S
  | 0, x, hx, _ => by simpa using hx
  | k + 1, x, hx, hle => by
    have hkt : k * t ≤ x := by
      have : k * t ≤ (k + 1) * t := Nat.mul_le_mul_right t (Nat.le_succ k)
      exact this.trans hle
    have hmem : x - k * t ∈ S := sub_mul_mem_of_sub_closed hstep k x hx hkt
    have ht_le : t ≤ x - k * t := by
      rw [Nat.add_mul, one_mul] at hle
      omega
    have hsub := hstep (x - k * t) hmem ht_le
    have heq : x - k * t - t = x - (k + 1) * t := by
      rw [Nat.add_mul, one_mul, Nat.sub_sub]
    rwa [← heq]

/-- **Frobenius characterization of $t$-cores**: for `0 < t`, a Young diagram `μ` is a $t$-core if
and only if no `a + b + 1` with `a ∈ μ.frobeniusTop` and `b ∈ μ.frobeniusBot` is divisible by `t`,
and both `μ.frobeniusTop` and `μ.frobeniusBot` are closed under subtracting `t` whenever `t ≤ a`
(resp. `t ≤ b`). -/
theorem isCore_iff_frobenius {t : ℕ} (ht : 0 < t) (μ : YoungDiagram) :
    μ.IsCore t ↔
      (∀ a ∈ μ.frobeniusTop, ∀ b ∈ μ.frobeniusBot, ¬ t ∣ (a + b + 1)) ∧
        (∀ a ∈ μ.frobeniusTop, t ≤ a → a - t ∈ μ.frobeniusTop) ∧
        (∀ b ∈ μ.frobeniusBot, t ≤ b → b - t ∈ μ.frobeniusBot) := by
  constructor
  · intro hcore
    refine ⟨fun a ha b hb hdvd ↦ ?_, fun a ha hle ↦ ?_, fun b hb hle ↦ ?_⟩
    · obtain ⟨i, hi, rfl⟩ := YoungDiagram.mem_frobeniusTop_iff.mp ha
      obtain ⟨j, hj, rfl⟩ := YoungDiagram.mem_frobeniusBot_iff.mp hb
      have hmem := mem_of_lt_durfee hi hj
      rw [← hookLength_eq_frobeniusArm_add_frobeniusLeg_add_one hi hj] at hdvd
      exact (YoungDiagram.isCore_iff.mp hcore) (i, j) hmem hdvd
    · obtain ⟨i, hi, rfl⟩ := YoungDiagram.mem_frobeniusTop_iff.mp ha
      by_contra hnot
      obtain ⟨j, _, hij, hlen⟩ := (exists_col_hookLength_eq_iff_case2 hi ht).mpr ⟨hle, hnot⟩
      exact (YoungDiagram.isCore_iff.mp hcore) (i, j) hij (hlen ▸ dvd_rfl)
    · obtain ⟨j, hj, rfl⟩ := YoungDiagram.mem_frobeniusBot_iff.mp hb
      by_contra hnot
      obtain ⟨i, _, hij, hlen⟩ := (exists_row_hookLength_eq_iff_case3 hj ht).mpr ⟨hle, hnot⟩
      exact (YoungDiagram.isCore_iff.mp hcore) (i, j) hij (hlen ▸ dvd_rfl)
  · rintro ⟨h1, h2, h3⟩
    rw [YoungDiagram.isCore_iff]
    rintro ⟨i, j⟩ hij ⟨k, hk⟩
    have hpos : 0 < μ.hookLength (i, j) := μ.hookLength_pos (i, j)
    rcases lt_durfee_or_lt_durfee_of_mem hij with hi | hj
    · by_cases hj : j < μ.durfee
      · rw [hookLength_eq_frobeniusArm_add_frobeniusLeg_add_one hi hj] at hk
        exact h1 (μ.frobeniusArm i) (YoungDiagram.mem_frobeniusTop_iff.mpr ⟨i, hi, rfl⟩)
          (μ.frobeniusLeg j) (YoungDiagram.mem_frobeniusBot_iff.mpr ⟨j, hj, rfl⟩) ⟨k, hk⟩
      · have hjd : μ.durfee ≤ j := Nat.not_lt.mp hj
        obtain ⟨hle, hnot⟩ := (exists_col_hookLength_eq_iff_case2 hi hpos).mp ⟨j, hjd, hij, rfl⟩
        rw [hk, mul_comm] at hle hnot
        exact hnot (sub_mul_mem_of_sub_closed h2 k (μ.frobeniusArm i)
          (YoungDiagram.mem_frobeniusTop_iff.mpr ⟨i, hi, rfl⟩) hle)
    · by_cases hi : i < μ.durfee
      · rw [hookLength_eq_frobeniusArm_add_frobeniusLeg_add_one hi hj] at hk
        exact h1 (μ.frobeniusArm i) (YoungDiagram.mem_frobeniusTop_iff.mpr ⟨i, hi, rfl⟩)
          (μ.frobeniusLeg j) (YoungDiagram.mem_frobeniusBot_iff.mpr ⟨j, hj, rfl⟩) ⟨k, hk⟩
      · have hid : μ.durfee ≤ i := Nat.not_lt.mp hi
        obtain ⟨hle, hnot⟩ := (exists_row_hookLength_eq_iff_case3 hj hpos).mp ⟨i, hid, hij, rfl⟩
        rw [hk, mul_comm] at hle hnot
        exact hnot (sub_mul_mem_of_sub_closed h3 k (μ.frobeniusLeg j)
          (YoungDiagram.mem_frobeniusBot_iff.mpr ⟨j, hj, rfl⟩) hle)

/-- Modular congruence form of `isCore_iff_frobenius`. -/
theorem isCore_iff_frobenius_modEq {t : ℕ} (ht : 0 < t) (μ : YoungDiagram) :
    μ.IsCore t ↔
      (∀ a ∈ μ.frobeniusTop, ∀ b ∈ μ.frobeniusBot, ¬ (a + b + 1 ≡ 0 [MOD t])) ∧
        (∀ a ∈ μ.frobeniusTop, t ≤ a → a - t ∈ μ.frobeniusTop) ∧
        (∀ b ∈ μ.frobeniusBot, t ≤ b → b - t ∈ μ.frobeniusBot) := by
  simp_rw [Nat.modEq_zero_iff_dvd]
  exact isCore_iff_frobenius ht μ

/-- Frobenius characterization of $t$-core integer partitions `p : n.Partition`. -/
theorem partition_isCore_iff_frobenius {n t : ℕ} (ht : 0 < t) (p : n.Partition) :
    p.IsCore t ↔
      (∀ a ∈ (YoungDiagram.ofPartition p).frobeniusTop,
        ∀ b ∈ (YoungDiagram.ofPartition p).frobeniusBot, ¬ t ∣ (a + b + 1)) ∧
        (∀ a ∈ (YoungDiagram.ofPartition p).frobeniusTop,
          t ≤ a → a - t ∈ (YoungDiagram.ofPartition p).frobeniusTop) ∧
        (∀ b ∈ (YoungDiagram.ofPartition p).frobeniusBot,
          t ≤ b → b - t ∈ (YoungDiagram.ofPartition p).frobeniusBot) := by
  rw [Nat.Partition.isCore_iff]
  exact isCore_iff_frobenius ht (YoungDiagram.ofPartition p)

private theorem sub_closed_iff_residue_closed {S : Finset ℕ} {t : ℕ} (ht : 0 < t)
    (f : ℕ → ℕ) (hf_surj : ∀ m < t, ∃ r < t, f r = m) :
    (∀ x ∈ S, t ≤ x → x - t ∈ S) ↔
      (∀ q r, r < t → t * q + f r ∈ S → ∀ q' < q, t * q' + f r ∈ S) := by
  constructor
  · intro hstep q r _ hmem q' hlt
    have hle : (q - q') * t ≤ t * q + f r := calc
      (q - q') * t ≤ q * t := Nat.mul_le_mul_right t (Nat.sub_le q q')
      _ = t * q := Nat.mul_comm q t
      _ ≤ t * q + f r := Nat.le_add_right _ _
    have hmem' := sub_mul_mem_of_sub_closed hstep (q - q') (t * q + f r) hmem hle
    have heq : t * q + f r - (q - q') * t = t * q' + f r := by
      have hmul : (q - q') * t = t * q - t * q' := by
        rw [Nat.mul_comm, Nat.mul_sub]
      have hq' : t * q' ≤ t * q := Nat.mul_le_mul_left t hlt.le
      omega
    rwa [heq] at hmem'
  · intro hres x hx htx
    obtain ⟨r, hr, hfr⟩ := hf_surj (x % t) (Nat.mod_lt x ht)
    have hq_pos : 0 < x / t := Nat.div_pos htx ht
    have hx_eq : x = t * (x / t) + f r := by
      rw [hfr]
      exact (Nat.div_add_mod x t).symm
    have hx_sub : x - t = t * (x / t - 1) + f r := by
      have : t * (x / t) = t * (x / t - 1) + t := by
        conv_lhs => rw [← Nat.sub_add_cancel hq_pos, Nat.mul_add, Nat.mul_one]
      omega
    rw [hx_sub]
    exact hres (x / t) r hr (hx_eq ▸ hx) (x / t - 1) (Nat.sub_lt hq_pos Nat.one_pos)

/-- **Residue-level Kolitsch characterization of $t$-core partitions**: for `0 < t`, a Young diagram
`μ` is a $t$-core if and only if no residue color `r < t` appears in both rows of the $t$-colored
Frobenius symbol (`t * q₁ + r ∈ μ.frobeniusTop` and `t * q₂ + (t - 1 - r) ∈ μ.frobeniusBot`) and
both rows are downward-closed on quotients for every color `r < t`. -/
theorem isCore_iff_kolitsch_residue {t : ℕ} (ht : 0 < t) (μ : YoungDiagram) :
    μ.IsCore t ↔
      (∀ r < t, ∀ q₁ q₂,
        t * q₁ + r ∈ μ.frobeniusTop → t * q₂ + (t - 1 - r) ∉ μ.frobeniusBot) ∧
        (∀ q r, r < t → t * q + r ∈ μ.frobeniusTop → ∀ q' < q, t * q' + r ∈ μ.frobeniusTop) ∧
        (∀ q r, r < t →
          t * q + (t - 1 - r) ∈ μ.frobeniusBot → ∀ q' < q, t * q' + (t - 1 - r) ∈ μ.frobeniusBot)
    := by
  rw [isCore_iff_frobenius ht μ]
  have h1 :
      (∀ a ∈ μ.frobeniusTop, ∀ b ∈ μ.frobeniusBot, ¬ t ∣ (a + b + 1)) ↔
        (∀ r < t, ∀ q₁ q₂,
          t * q₁ + r ∈ μ.frobeniusTop → t * q₂ + (t - 1 - r) ∉ μ.frobeniusBot) := by
    constructor
    · intro hndvd r hr q₁ q₂ ha hb
      refine hndvd _ ha _ hb ⟨q₁ + q₂ + 1, ?_⟩
      have hrem : r + (t - 1 - r) + 1 = t := by omega
      calc
        (t * q₁ + r) + (t * q₂ + (t - 1 - r)) + 1
            = t * q₁ + t * q₂ + (r + (t - 1 - r) + 1) := by ring
        _ = t * q₁ + t * q₂ + t := by rw [hrem]
        _ = t * (q₁ + q₂ + 1) := by ring
    · intro hdisj a ha b hb hdvd
      have hr₁ : a % t < t := Nat.mod_lt a ht
      have hbmod : b % t < t := Nat.mod_lt b ht
      let r₁ : ℕ := a % t
      let r₂ : ℕ := t - 1 - b % t
      have hr₂ : r₂ < t := by omega
      have hbr₂ : t - 1 - r₂ = b % t := by omega
      have ha_eq : a = t * (a / t) + r₁ := (Nat.div_add_mod a t).symm
      have hb_eq : b = t * (b / t) + (t - 1 - r₂) := by
        rw [hbr₂]
        exact (Nat.div_add_mod b t).symm
      have hdvd_rem : t ∣ (r₁ + (t - 1 - r₂) + 1) := by
        obtain ⟨k, hk⟩ := hdvd
        have hsum : a + b + 1 = t * (a / t + b / t) + (r₁ + (t - 1 - r₂) + 1) := by
          calc
            a + b + 1 = (t * (a / t) + r₁) + (t * (b / t) + (t - 1 - r₂)) + 1 := by
              rw [← ha_eq, ← hb_eq]
            _ = t * (a / t + b / t) + (r₁ + (t - 1 - r₂) + 1) := by ring
        have hle_mul : t * (a / t + b / t) ≤ t * k := by omega
        have hk_ge : a / t + b / t ≤ k := Nat.le_of_mul_le_mul_left hle_mul ht
        refine ⟨k - (a / t + b / t), ?_⟩
        rw [Nat.mul_sub]
        omega
      obtain ⟨m, hm⟩ := hdvd_rem
      have hm_eq_one : m = 1 := by
        rcases Nat.lt_trichotomy m 1 with hm0 | rfl | hm2
        · have hm_zero : m = 0 := by omega
          rw [hm_zero, mul_zero] at hm
          omega
        · rfl
        · have hge : 2 * t ≤ t * m := by
            rw [Nat.mul_comm t m]
            exact Nat.mul_le_mul_right t hm2
          omega
      rw [hm_eq_one, mul_one] at hm
      have hr_eq : r₁ = r₂ := by omega
      exact hdisj r₁ hr₁ (a / t) (b / t) (ha_eq ▸ ha) (hr_eq ▸ hb_eq ▸ hb)
  have h2 :
      (∀ a ∈ μ.frobeniusTop, t ≤ a → a - t ∈ μ.frobeniusTop) ↔
        (∀ q r, r < t → t * q + r ∈ μ.frobeniusTop → ∀ q' < q, t * q' + r ∈ μ.frobeniusTop) :=
    sub_closed_iff_residue_closed ht (fun r ↦ r) fun m hm ↦ ⟨m, hm, rfl⟩
  have h3 :
      (∀ b ∈ μ.frobeniusBot, t ≤ b → b - t ∈ μ.frobeniusBot) ↔
        (∀ q r, r < t →
          t * q + (t - 1 - r) ∈ μ.frobeniusBot →
            ∀ q' < q, t * q' + (t - 1 - r) ∈ μ.frobeniusBot) :=
    sub_closed_iff_residue_closed ht (fun r ↦ t - 1 - r)
      fun m hm ↦ ⟨t - 1 - m, by omega, by omega⟩
  rw [h1, h2, h3]

/-- **Kolitsch's $t$-colored Frobenius characterization of $t$-core Young diagrams**: for `0 < t`,
a Young diagram `μ` is a $t$-core if and only if no color appears in both rows of
`kolitschMap ht μ` and whenever `⟨a, k⟩` appears in either row of `kolitschMap ht μ`, every
`⟨q', k⟩` with `q' < a` also appears in that same row. -/
theorem isCore_iff_kolitschMap {t : ℕ} (ht : 0 < t) (μ : YoungDiagram) :
    μ.IsCore t ↔
      (∀ x ∈ (kolitschMap ht μ).top, ∀ y ∈ (kolitschMap ht μ).bot, x.color ≠ y.color) ∧
        (∀ x ∈ (kolitschMap ht μ).top, ∀ q' < x.val,
          (⟨q', x.color⟩ : ColoredNat t) ∈ (kolitschMap ht μ).top) ∧
        (∀ y ∈ (kolitschMap ht μ).bot, ∀ q' < y.val,
          (⟨q', y.color⟩ : ColoredNat t) ∈ (kolitschMap ht μ).bot) := by
  rw [isCore_iff_kolitsch_residue ht μ]
  refine and_congr ?_ (and_congr ?_ ?_)
  · constructor
    · intro h x hx y hy heq
      rw [mem_kolitschMap_top_iff] at hx
      rw [mem_kolitschMap_bot_iff, ← heq] at hy
      exact h x.color.val x.color.isLt x.val y.val hx hy
    · intro h r hr q₁ q₂ ha hb
      exact h ⟨q₁, ⟨r, hr⟩⟩ (mem_kolitschMap_top_iff ht |>.mpr ha)
        ⟨q₂, ⟨r, hr⟩⟩ (mem_kolitschMap_bot_iff ht |>.mpr hb) rfl
  · constructor
    · intro h x hx q' hlt
      rw [mem_kolitschMap_top_iff] at hx ⊢
      exact h x.val x.color.val x.color.isLt hx q' hlt
    · intro h q r hr ha q' hlt
      exact mem_kolitschMap_top_iff ht |>.mp
        (h ⟨q, ⟨r, hr⟩⟩ (mem_kolitschMap_top_iff ht |>.mpr ha) q' hlt)
  · constructor
    · intro h y hy q' hlt
      rw [mem_kolitschMap_bot_iff] at hy ⊢
      exact h y.val y.color.val y.color.isLt hy q' hlt
    · intro h q r hr hb q' hlt
      exact mem_kolitschMap_bot_iff ht |>.mp
        (h ⟨q, ⟨r, hr⟩⟩ (mem_kolitschMap_bot_iff ht |>.mpr hb) q' hlt)

/-- **Kolitsch's $t$-colored Frobenius characterization of $t$-core integer partitions**:
specialization of `isCore_iff_kolitschMap` to `p : n.Partition`. -/
theorem partition_isCore_iff_kolitschMap {n t : ℕ} (ht : 0 < t) (p : n.Partition) :
    p.IsCore t ↔
      (∀ x ∈ (kolitschMap ht (YoungDiagram.ofPartition p)).top,
        ∀ y ∈ (kolitschMap ht (YoungDiagram.ofPartition p)).bot, x.color ≠ y.color) ∧
        (∀ x ∈ (kolitschMap ht (YoungDiagram.ofPartition p)).top, ∀ q' < x.val,
          (⟨q', x.color⟩ : ColoredNat t) ∈
            (kolitschMap ht (YoungDiagram.ofPartition p)).top) ∧
        (∀ y ∈ (kolitschMap ht (YoungDiagram.ofPartition p)).bot, ∀ q' < y.val,
          (⟨q', y.color⟩ : ColoredNat t) ∈
            (kolitschMap ht (YoungDiagram.ofPartition p)).bot) := by
  rw [Nat.Partition.isCore_iff]
  exact isCore_iff_kolitschMap ht (YoungDiagram.ofPartition p)

/-! ### Worked Example `(8, 7, 7, 4, 4, 2)` and Core Partition Witnesses -/

private theorem exampleDiagram877442_rowLen (i : Fin 6) :
    exampleDiagram877442.rowLen i = ![8, 7, 7, 4, 4, 2] i := by
  rw [exampleDiagram877442_def, YoungDiagram.rowLen_ofRowLensFin]

private theorem exampleDiagram877442_colLen (j : ℕ) :
    exampleDiagram877442.colLen j =
      (Finset.univ.filter fun i : Fin 6 ↦ j < ![8, 7, 7, 4, 4, 2] i).card := by
  rw [exampleDiagram877442_def, YoungDiagram.colLen_ofRowLensFin]

/-- Verification of Case 1 on `(8, 7, 7, 4, 4, 2)` at `(0, 1)`:
`hookLength (0, 1) = 12 = frobeniusArm 0 + frobeniusLeg 1 + 1`. -/
theorem exampleDiagram877442_hook_case1 :
    exampleDiagram877442.hookLength (0, 1) = 12 ∧
      exampleDiagram877442.frobeniusArm 0 + exampleDiagram877442.frobeniusLeg 1 + 1 = 12 := by
  have h1 : exampleDiagram877442.hookLength (0, 1) =
      exampleDiagram877442.frobeniusArm 0 + exampleDiagram877442.frobeniusLeg 1 + 1 :=
    hookLength_eq_frobeniusArm_add_frobeniusLeg_add_one
      (by rw [exampleDiagram877442_durfee]; decide)
      (by rw [exampleDiagram877442_durfee]; decide)
  have hval :
      exampleDiagram877442.frobeniusArm 0 + exampleDiagram877442.frobeniusLeg 1 + 1 = 12 := by
    rw [YoungDiagram.frobeniusArm_eq_rowLen_sub, YoungDiagram.frobeniusLeg_eq_colLen_sub,
      exampleDiagram877442_rowLen ⟨0, by decide⟩, exampleDiagram877442_colLen 1]
    decide
  exact ⟨h1.trans hval, hval⟩

/-- Verification of Case 2 on `(8, 7, 7, 4, 4, 2)` at `(0, 5)`: `hookLength (0, 5) = 5` and the
bounds `7 - 4 < 5 < 7 - 0` match `hookLength_case2_bounds`. -/
theorem exampleDiagram877442_hook_case2 :
    exampleDiagram877442.hookLength (0, 5) = 5 ∧
      (exampleDiagram877442.frobeniusArm 0 : ℤ) -
        (exampleDiagram877442.frobeniusArm (exampleDiagram877442.colLen 5 - 1) : ℤ) =
          (7 : ℤ) - 4 ∧
      (exampleDiagram877442.frobeniusArm 0 : ℤ) -
        frobeniusArmExt exampleDiagram877442 (exampleDiagram877442.colLen 5) =
          (7 : ℤ) - 0 ∧
      (7 : ℤ) - 4 < (exampleDiagram877442.hookLength (0, 5) : ℤ) ∧
      (exampleDiagram877442.hookLength (0, 5) : ℤ) < (7 : ℤ) - 0 := by
  have hmem : (0, 5) ∈ exampleDiagram877442 := by
    rw [exampleDiagram877442_def, YoungDiagram.mem_ofRowLensFin_iff]
    exact ⟨by decide, by decide⟩
  have hcol5 : exampleDiagram877442.colLen 5 = 3 := by
    rw [exampleDiagram877442_colLen]
    decide
  have hhook : exampleDiagram877442.hookLength (0, 5) = 5 := by
    rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def]
    dsimp only
    rw [exampleDiagram877442_rowLen ⟨0, by decide⟩, hcol5]
    decide
  have ha0 : exampleDiagram877442.frobeniusArm 0 = 7 := by
    rw [YoungDiagram.frobeniusArm_eq_rowLen_sub, exampleDiagram877442_rowLen ⟨0, by decide⟩]
    decide
  have ha2 : exampleDiagram877442.frobeniusArm 2 = 4 := by
    rw [YoungDiagram.frobeniusArm_eq_rowLen_sub, exampleDiagram877442_rowLen ⟨2, by decide⟩]
    decide
  have ha3 : exampleDiagram877442.frobeniusArm 3 = 0 := by
    rw [YoungDiagram.frobeniusArm_eq_rowLen_sub, exampleDiagram877442_rowLen ⟨3, by decide⟩]
    decide
  have hext : frobeniusArmExt exampleDiagram877442 3 = 0 := by
    rw [frobeniusArmExt_of_lt (by rw [exampleDiagram877442_durfee]; decide), ha3]
    norm_num
  have hbounds := hookLength_case2_bounds hmem (by rw [exampleDiagram877442_durfee]; decide)
    (by rw [exampleDiagram877442_durfee]; decide)
  rw [hhook, hcol5, ha0, ha2, hext] at hbounds ⊢
  refine ⟨rfl, rfl, rfl, by omega, by omega⟩

/-- Non-vacuity witness via `isCore_iff_frobenius`: `(4, 2)` is a `3`-core Young diagram. -/
theorem isCore_three_fourTwo :
    (YoungDiagram.ofRowLensFin ![4, 2] (Fin.antitone_iff_succ_le.mpr (by decide))).IsCore 3 := by
  let μ := YoungDiagram.ofRowLensFin ![4, 2] (Fin.antitone_iff_succ_le.mpr (by decide))
  have hdur : μ.durfee = 2 := by
    have hlt : 1 < μ.durfee := by
      rw [YoungDiagram.lt_durfee_iff, YoungDiagram.mem_ofRowLensFin_iff]
      exact ⟨by decide, by decide⟩
    have hnot : ¬ 2 < μ.durfee := by
      intro h
      obtain ⟨h2, _⟩ := (YoungDiagram.mem_ofRowLensFin_iff _ _).mp
        (YoungDiagram.lt_durfee_iff.mp h)
      omega
    omega
  have htop : μ.frobeniusTop = {3, 0} := by
    rw [YoungDiagram.frobeniusTop_def, hdur, show Finset.range 2 = {0, 1} by decide]
    simp only [Finset.image_insert, Finset.image_singleton, YoungDiagram.frobeniusArm_eq_rowLen_sub]
    rw [YoungDiagram.rowLen_ofRowLensFin _ _ ⟨0, by decide⟩,
      YoungDiagram.rowLen_ofRowLensFin _ _ ⟨1, by decide⟩]
    decide
  have hbot : μ.frobeniusBot = {1, 0} := by
    rw [YoungDiagram.frobeniusBot_def, hdur, show Finset.range 2 = {0, 1} by decide]
    simp only [Finset.image_insert, Finset.image_singleton, YoungDiagram.frobeniusLeg_eq_colLen_sub]
    rw [YoungDiagram.colLen_ofRowLensFin _ _ 0, YoungDiagram.colLen_ofRowLensFin _ _ 1]
    decide
  change μ.IsCore 3
  rw [isCore_iff_frobenius (by decide) μ, htop, hbot]
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- Non-tautology witness via `isCore_iff_frobenius`: `(8, 7, 7, 4, 4, 2)` is not a `5`-core. -/
theorem not_isCore_five_exampleDiagram877442 : ¬ exampleDiagram877442.IsCore 5 := by
  rw [isCore_iff_frobenius (by decide) exampleDiagram877442, exampleDiagram877442_frobeniusTop,
    exampleDiagram877442_frobeniusBot]
  decide

end Papers.arxiv_2503_03121
