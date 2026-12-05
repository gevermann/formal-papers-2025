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

public import PaperLib.Combinatorics.Young.HookMultiplicity
public import Papers.arxiv_2503_03121.LittlewoodBijection

/-!
# The Number of Hooks of Length $t$ via Colored Frobenius Partitions

This module formalizes Section 3.3 of Cho, Kim, and Yee, *The Littlewood decomposition via colored
Frobenius partitions* (`arXiv:2503.03121`), proving that the number of hooks of length $t$ in a
partition $\lambda$ equals the total number of hooks of length $1$ (corners) in its $t$-quotient
$(\lambda_{(0)}, \ldots, \lambda_{(t-1)})$. All declarations live in
`namespace Papers.arxiv_2503_03121`.

Following the paper's Frobenius-partition proof verbatim, we partition the set of cells
`(i, j) ∈ μ` with `μ.hookLength (i, j) = t` into three disjoint regions relative to the Durfee
square side length `s = μ.durfee`:

1. **Case 1** (`i < s ∧ j < s`): `μ.frobeniusArm i + μ.frobeniusLeg j + 1 = t`, forcing both
   quotients to vanish and the colors to agree, giving an exact bijection with colors `r : Fin t`
   having `0 ∈ (youngColorSlice ht μ r).1 ∧ 0 ∈ (youngColorSlice ht μ r).2`.
2. **Case 2** (`i < s ∧ s ≤ j`): by `exists_col_hookLength_eq_iff_case2` and
   `existsUnique_col_hookLength_eq_of_case2`, such cells correspond bijectively to Frobenius arms
   `a ∈ μ.frobeniusTop` with `t ≤ a ∧ a - t ∉ μ.frobeniusTop`, and hence across colors `r : Fin t`
   to positive entries `q ∈ (youngColorSlice ht μ r).1` with `q - 1 ∉ (youngColorSlice ht μ r).1`.
3. **Case 3** (`j < s ∧ s ≤ i`): dually via transposition, such cells correspond bijectively to
   Frobenius legs `b ∈ μ.frobeniusBot` with `t ≤ b ∧ b - t ∉ μ.frobeniusBot`, and across colors
   `r : Fin t` to positive entries `q ∈ (youngColorSlice ht μ r).2` with
   `q - 1 ∉ (youngColorSlice ht μ r).2`.

Summing the three cases and applying `hookCount_one_wrightPartition` yields the main theorem
`hookCount_eq_sum_hookCount_one_littlewoodQuotient` together with its `Nat.Partition`
specialization, $t$-core vanishing corollaries, and concrete worked-example verifications on
`exampleDiagram877442` (and its transpose) at $t = 3$.

## Main declarations

- `hookCount_eq_case1_add_case2_add_case3`: three-case Durfee partition of `μ.hookCount t`.
- `card_hookCells_case1`: exact Case 1 bijection with zero-zero color slices.
- `card_hookCells_case2_eq_frobeniusTop`, `card_frobeniusTop_filter_sub_notMem`,
  `card_hookCells_case2`: exact Case 2 bijection with top-row gap entries in `youngColorSlice`.
- `card_hookCells_case3_eq_frobeniusBot`, `card_hookCells_case3`: exact Case 3 bijection with
  bottom-row gap entries in `youngColorSlice`.
- `hookCount_eq_sum_hookCount_one_littlewoodQuotient`,
  `partition_hookCount_eq_sum_hookCount_one_littlewoodQuotient`,
  `natPartition_hookCount_eq_sum_hookCount_one_littlewoodQuotient`: main theorem on
  `YoungDiagram` and `Nat.Partition`.
- `hookCount_one_eq_zero_iff`, `hookCount_eq_zero_iff_littlewoodQuotient_eq_bot`,
  `isCore_iff_littlewoodQuotient_eq_bot`, `isCore_iff_hookCount_eq_zero`,
  `hookCount_eq_zero_of_isCore`: vanishing and $t$-core corollaries.
- `exampleDiagram877442_hookCount_three`, `exampleDiagram877442_hookCount_three_cases`,
  `exampleDiagram877442_transpose_hookCount_three_cases`: worked-example verifications at $t = 3$.

## Source correspondence

Source file:
`Littlewood_decomposition_via_colored_Frobenius_partitions_re.tex`
(`arXiv:2503.03121`, Section 3.3, lines 654–697):
- Theorem (lines 657–659): `hookCount_eq_sum_hookCount_one_littlewoodQuotient`,
  `partition_hookCount_eq_sum_hookCount_one_littlewoodQuotient`,
  `natPartition_hookCount_eq_sum_hookCount_one_littlewoodQuotient`.
- Three-case proof (lines 660–697): `hookCount_eq_case1_add_case2_add_case3`,
  `card_hookCells_case1`, `card_hookCells_case2_eq_frobeniusTop`,
  `card_frobeniusTop_filter_sub_notMem`, `card_hookCells_case2`,
  `card_hookCells_case3_eq_frobeniusBot`, `card_hookCells_case3`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Finset

namespace Papers.arxiv_2503_03121

/-! ### Three-Case Partition of $t$-Hook Cells -/

/-- The number of cells of hook length `t` in a Young diagram `μ` decomposes into three disjoint
regions relative to the Durfee square side length `μ.durfee`:
1. inside the Durfee square (`c.1 < μ.durfee ∧ c.2 < μ.durfee`),
2. right of the Durfee square (`c.1 < μ.durfee ∧ μ.durfee ≤ c.2`), and
3. below the Durfee square (`c.2 < μ.durfee ∧ μ.durfee ≤ c.1`). -/
theorem hookCount_eq_case1_add_case2_add_case3 (μ : YoungDiagram) (t : ℕ) :
    μ.hookCount t =
      (μ.cells.filter fun c ↦ μ.hookLength c = t ∧ c.1 < μ.durfee ∧ c.2 < μ.durfee).card +
        (μ.cells.filter fun c ↦ μ.hookLength c = t ∧ c.1 < μ.durfee ∧ μ.durfee ≤ c.2).card +
        (μ.cells.filter fun c ↦ μ.hookLength c = t ∧ c.2 < μ.durfee ∧ μ.durfee ≤ c.1).card := by
  rw [YoungDiagram.hookCount_def, YoungDiagram.hookCells_def]
  set H := μ.cells.filter fun c ↦ μ.hookLength c = t
  have hsplit1 :
      H.card = (H.filter fun c ↦ c.1 < μ.durfee).card +
        (H.filter fun c ↦ ¬ c.1 < μ.durfee).card :=
    (Finset.card_filter_add_card_filter_not (s := H) fun c ↦ c.1 < μ.durfee).symm
  have hsplit2 :
      (H.filter fun c ↦ c.1 < μ.durfee).card =
        ((H.filter fun c ↦ c.1 < μ.durfee).filter fun c ↦ c.2 < μ.durfee).card +
        ((H.filter fun c ↦ c.1 < μ.durfee).filter fun c ↦ ¬ c.2 < μ.durfee).card :=
    (Finset.card_filter_add_card_filter_not
      (s := H.filter fun c ↦ c.1 < μ.durfee) fun c ↦ c.2 < μ.durfee).symm
  have h1 :
      ((H.filter fun c ↦ c.1 < μ.durfee).filter fun c ↦ c.2 < μ.durfee) =
        μ.cells.filter fun c ↦ μ.hookLength c = t ∧ c.1 < μ.durfee ∧ c.2 < μ.durfee := by
    ext c
    simp only [H, Finset.mem_filter, and_assoc]
  have h2 :
      ((H.filter fun c ↦ c.1 < μ.durfee).filter fun c ↦ ¬ c.2 < μ.durfee) =
        μ.cells.filter fun c ↦ μ.hookLength c = t ∧ c.1 < μ.durfee ∧ μ.durfee ≤ c.2 := by
    ext c
    simp only [H, Finset.mem_filter, Nat.not_lt, and_assoc]
  have h3 :
      (H.filter fun c ↦ ¬ c.1 < μ.durfee) =
        μ.cells.filter fun c ↦ μ.hookLength c = t ∧ c.2 < μ.durfee ∧ μ.durfee ≤ c.1 := by
    ext ⟨i, j⟩
    simp only [H, Finset.mem_filter, YoungDiagram.mem_cells, Nat.not_lt]
    constructor
    · rintro ⟨⟨hij, hlen⟩, hi⟩
      refine ⟨hij, hlen, ?_, hi⟩
      rcases lt_durfee_or_lt_durfee_of_mem hij with hlt | hlt
      · omega
      · exact hlt
    · rintro ⟨hij, hlen, _, hi⟩
      exact ⟨⟨hij, hlen⟩, hi⟩
  rw [hsplit1, hsplit2, h1, h2, h3]

/-! ### Case 1: Cells Inside the Durfee Square -/

/-- **Case 1 bijection**: cells `(i, j) ∈ μ` inside the Durfee square (`i < μ.durfee` and
`j < μ.durfee`) with `μ.hookLength (i, j) = t` correspond bijectively to colors `r : Fin t` for
which `0` lies in both rows of `youngColorSlice ht μ r`. -/
theorem card_hookCells_case1 {t : ℕ} (ht : 0 < t) (μ : YoungDiagram) :
    (μ.cells.filter fun c ↦ μ.hookLength c = t ∧ c.1 < μ.durfee ∧ c.2 < μ.durfee).card =
      ∑ r : Fin t,
        if 0 ∈ (youngColorSlice ht μ r).1 ∧ 0 ∈ (youngColorSlice ht μ r).2 then 1 else 0 := by
  rw [Finset.sum_boole, Nat.cast_id]
  refine Finset.card_bij
    (fun c hc ↦
      have hcf := (Finset.mem_filter.mp hc).2
      have hsum : μ.frobeniusArm c.1 + μ.frobeniusLeg c.2 + 1 = t :=
        (hookLength_eq_iff_case1 hcf.2.1 hcf.2.2).mp hcf.1
      (⟨μ.frobeniusArm c.1, by omega⟩ : Fin t)) ?_ ?_ ?_
  · intro c hc
    obtain ⟨_, hlen, hi, hj⟩ := Finset.mem_filter.mp hc
    have hsum : μ.frobeniusArm c.1 + μ.frobeniusLeg c.2 + 1 = t :=
      (hookLength_eq_iff_case1 hi hj).mp hlen
    have hleg : t - 1 - μ.frobeniusArm c.1 = μ.frobeniusLeg c.2 := by omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [mem_youngColorSlice_fst_iff, mul_zero, zero_add]
      exact YoungDiagram.mem_frobeniusTop_iff.mpr ⟨c.1, hi, rfl⟩
    · rw [mem_youngColorSlice_snd_iff, mul_zero, zero_add]
      change t - 1 - μ.frobeniusArm c.1 ∈ μ.frobeniusBot
      rw [hleg]
      exact YoungDiagram.mem_frobeniusBot_iff.mpr ⟨c.2, hj, rfl⟩
  · intro c₁ hc₁ c₂ hc₂ heq
    obtain ⟨_, hlen₁, hi₁, hj₁⟩ := Finset.mem_filter.mp hc₁
    obtain ⟨_, hlen₂, hi₂, hj₂⟩ := Finset.mem_filter.mp hc₂
    have harm : μ.frobeniusArm c₁.1 = μ.frobeniusArm c₂.1 := congrArg Fin.val heq
    have hsum₁ : μ.frobeniusArm c₁.1 + μ.frobeniusLeg c₁.2 + 1 = t :=
      (hookLength_eq_iff_case1 hi₁ hj₁).mp hlen₁
    have hsum₂ : μ.frobeniusArm c₂.1 + μ.frobeniusLeg c₂.2 + 1 = t :=
      (hookLength_eq_iff_case1 hi₂ hj₂).mp hlen₂
    have hleg : μ.frobeniusLeg c₁.2 = μ.frobeniusLeg c₂.2 := by omega
    have hfst : c₁.1 = c₂.1 :=
      (μ.strictAntiOn_frobeniusArm).injOn (Set.mem_Iio.mpr hi₁) (Set.mem_Iio.mpr hi₂) harm
    have hsnd : c₁.2 = c₂.2 :=
      (μ.strictAntiOn_frobeniusLeg).injOn (Set.mem_Iio.mpr hj₁) (Set.mem_Iio.mpr hj₂) hleg
    exact Prod.ext hfst hsnd
  · intro r hr
    obtain ⟨_, htop0, hbot0⟩ := Finset.mem_filter.mp hr
    rw [mem_youngColorSlice_fst_iff, mul_zero, zero_add] at htop0
    rw [mem_youngColorSlice_snd_iff, mul_zero, zero_add] at hbot0
    obtain ⟨i, hi, hai⟩ := YoungDiagram.mem_frobeniusTop_iff.mp htop0
    obtain ⟨j, hj, hbj⟩ := YoungDiagram.mem_frobeniusBot_iff.mp hbot0
    have hlen : μ.hookLength (i, j) = t := by
      rw [hookLength_eq_frobeniusArm_add_frobeniusLeg_add_one hi hj, hai, hbj]
      have hrlt : r.val < t := r.isLt
      omega
    refine ⟨(i, j), Finset.mem_filter.mpr ⟨?_, hlen, hi, hj⟩, Fin.ext hai⟩
    rw [YoungDiagram.mem_cells]
    exact mem_of_lt_durfee hi hj

/-! ### Case 2: Cells to the Right of the Durfee Square -/

/-- **Case 2 Frobenius bijection**: cells `(i, j) ∈ μ` with `i < μ.durfee ≤ j` and
`μ.hookLength (i, j) = t` correspond bijectively to elements `a ∈ μ.frobeniusTop` satisfying
`t ≤ a` and `a - t ∉ μ.frobeniusTop`. -/
theorem card_hookCells_case2_eq_frobeniusTop {t : ℕ} (ht : 0 < t) (μ : YoungDiagram) :
    (μ.cells.filter fun c ↦ μ.hookLength c = t ∧ c.1 < μ.durfee ∧ μ.durfee ≤ c.2).card =
      (μ.frobeniusTop.filter fun a ↦ t ≤ a ∧ a - t ∉ μ.frobeniusTop).card := by
  refine Finset.card_bij (fun c _ ↦ μ.frobeniusArm c.1) ?_ ?_ ?_
  · intro c hc
    obtain ⟨hmem, hlen, hi, hj⟩ := Finset.mem_filter.mp hc
    rw [YoungDiagram.mem_cells] at hmem
    obtain ⟨hle, hnot⟩ :=
      (exists_col_hookLength_eq_iff_case2 hi ht).mp ⟨c.2, hj, hmem, hlen⟩
    exact Finset.mem_filter.mpr
      ⟨YoungDiagram.mem_frobeniusTop_iff.mpr ⟨c.1, hi, rfl⟩, hle, hnot⟩
  · intro c₁ hc₁ c₂ hc₂ heq
    obtain ⟨hmem₁, hlen₁, hi₁, _⟩ := Finset.mem_filter.mp hc₁
    obtain ⟨hmem₂, hlen₂, hi₂, _⟩ := Finset.mem_filter.mp hc₂
    rw [YoungDiagram.mem_cells] at hmem₁ hmem₂
    have hfst : c₁.1 = c₂.1 :=
      (μ.strictAntiOn_frobeniusArm).injOn (Set.mem_Iio.mpr hi₁) (Set.mem_Iio.mpr hi₂) heq
    have hmem₂' : (c₁.1, c₂.2) ∈ μ := hfst ▸ hmem₂
    have hlen₂' : μ.hookLength (c₁.1, c₂.2) = t := hfst ▸ hlen₂
    have hsnd : c₁.2 = c₂.2 :=
      YoungDiagram.eq_of_hookLength_eq_row hmem₁ hmem₂' (hlen₁.trans hlen₂'.symm)
    exact Prod.ext hfst hsnd
  · intro a ha
    obtain ⟨ha_mem, hle, hnot⟩ := Finset.mem_filter.mp ha
    obtain ⟨i, hi, rfl⟩ := YoungDiagram.mem_frobeniusTop_iff.mp ha_mem
    obtain ⟨j, hj, hij, hlen⟩ := (exists_col_hookLength_eq_iff_case2 hi ht).mpr ⟨hle, hnot⟩
    refine ⟨(i, j), Finset.mem_filter.mpr ⟨?_, hlen, hi, hj⟩, rfl⟩
    rw [YoungDiagram.mem_cells]
    exact hij

/-- Splitting `μ.frobeniusTop.filter (fun a ↦ t ≤ a ∧ a - t ∉ μ.frobeniusTop)` by residue class
modulo `t` identifies it with the sum across colors `r : Fin t` of positive entries
`q ∈ (youngColorSlice ht μ r).1` with `q - 1 ∉ (youngColorSlice ht μ r).1`. -/
theorem card_frobeniusTop_filter_sub_notMem {t : ℕ} (ht : 0 < t) (μ : YoungDiagram) :
    (μ.frobeniusTop.filter fun a ↦ t ≤ a ∧ a - t ∉ μ.frobeniusTop).card =
      ∑ r : Fin t,
        ((youngColorSlice ht μ r).1.filter fun q ↦
          0 < q ∧ q - 1 ∉ (youngColorSlice ht μ r).1).card := by
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun a : ℕ ↦ (⟨a % t, Nat.mod_lt a ht⟩ : Fin t)) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  refine Finset.card_bij (fun a _ ↦ a / t) ?_ ?_ ?_
  · intro a ha
    obtain ⟨ha_flt, hrem⟩ := Finset.mem_filter.mp ha
    obtain ⟨ha_top, hle, hnot⟩ := Finset.mem_filter.mp ha_flt
    have hmod : a % t = r.val := congrArg Fin.val hrem
    have hq_pos : 0 < a / t := Nat.div_pos hle ht
    have ha_eq : t * (a / t) + r.val = a := by
      rw [← hmod]
      exact Nat.div_add_mod a t
    have ha_sub : t * (a / t - 1) + r.val = a - t := by
      have hmul : t * (a / t) = t * (a / t - 1) + t := by
        conv_lhs => rw [← Nat.sub_add_cancel hq_pos, Nat.mul_add, Nat.mul_one]
      omega
    refine Finset.mem_filter.mpr ⟨?_, hq_pos, ?_⟩
    · rw [mem_youngColorSlice_fst_iff, ha_eq]
      exact ha_top
    · rw [mem_youngColorSlice_fst_iff, ha_sub]
      exact hnot
  · intro a₁ ha₁ a₂ ha₂ hdiv
    have hmod₁ : a₁ % t = r.val := congrArg Fin.val (Finset.mem_filter.mp ha₁).2
    have hmod₂ : a₂ % t = r.val := congrArg Fin.val (Finset.mem_filter.mp ha₂).2
    have h1 := Nat.div_add_mod a₁ t
    have h2 := Nat.div_add_mod a₂ t
    rw [hdiv, hmod₁] at h1
    rw [hmod₂] at h2
    omega
  · intro q hq
    obtain ⟨hq_mem, hq_pos, hq_not⟩ := Finset.mem_filter.mp hq
    rw [mem_youngColorSlice_fst_iff] at hq_mem hq_not
    have hrlt : r.val < t := r.isLt
    have hle : t ≤ t * q + r.val := by
      have h1 : t * 1 ≤ t * q := Nat.mul_le_mul_left t hq_pos
      omega
    have hsub : t * q + r.val - t = t * (q - 1) + r.val := by
      have hmul : t * q = t * (q - 1) + t := by
        conv_lhs => rw [← Nat.sub_add_cancel hq_pos, Nat.mul_add, Nat.mul_one]
      omega
    have hmod : (t * q + r.val) % t = r.val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrlt]
    have hdiv : (t * q + r.val) / t = q := by
      rw [Nat.mul_add_div ht, Nat.div_eq_of_lt hrlt, add_zero]
    refine ⟨t * q + r.val, Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨hq_mem, hle, hsub ▸ hq_not⟩, Fin.ext hmod⟩, hdiv⟩

/-- **Case 2 cardinality identity**: the number of cells `(i, j) ∈ μ` with `i < μ.durfee ≤ j` and
`μ.hookLength (i, j) = t` equals the sum over `r : Fin t` of the number of positive entries
`q ∈ (youngColorSlice ht μ r).1` whose predecessor `q - 1` is absent from
`(youngColorSlice ht μ r).1`. -/
theorem card_hookCells_case2 {t : ℕ} (ht : 0 < t) (μ : YoungDiagram) :
    (μ.cells.filter fun c ↦ μ.hookLength c = t ∧ c.1 < μ.durfee ∧ μ.durfee ≤ c.2).card =
      ∑ r : Fin t,
        ((youngColorSlice ht μ r).1.filter fun q ↦
          0 < q ∧ q - 1 ∉ (youngColorSlice ht μ r).1).card :=
  (card_hookCells_case2_eq_frobeniusTop ht μ).trans (card_frobeniusTop_filter_sub_notMem ht μ)

/-! ### Case 3: Cells Below the Durfee Square -/

private theorem card_hookCells_case3_eq_transpose_case2 (μ : YoungDiagram) (t : ℕ) :
    (μ.cells.filter fun c ↦ μ.hookLength c = t ∧ c.2 < μ.durfee ∧ μ.durfee ≤ c.1).card =
      (μ.transpose.cells.filter fun c ↦
        μ.transpose.hookLength c = t ∧ c.1 < μ.transpose.durfee ∧ μ.transpose.durfee ≤ c.2).card :=
  by
    refine Finset.card_bij (fun c _ ↦ (c.2, c.1)) ?_ ?_ ?_
    · rintro ⟨i, j⟩ hc
      obtain ⟨hmem, hlen, hj, hi⟩ := Finset.mem_filter.mp hc
      rw [YoungDiagram.mem_cells] at hmem
      refine Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩
      · rw [YoungDiagram.mem_cells]
        exact YoungDiagram.mem_transpose.mpr hmem
      · simpa [YoungDiagram.hookLength_transpose] using hlen
      · simpa [YoungDiagram.durfee_transpose] using hj
      · simpa [YoungDiagram.durfee_transpose] using hi
    · intro c₁ _ c₂ _ heq
      exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
    · rintro ⟨i, j⟩ hc
      obtain ⟨hmem, hlen, hj, hi⟩ := Finset.mem_filter.mp hc
      rw [YoungDiagram.mem_cells, YoungDiagram.mem_transpose] at hmem
      refine ⟨(j, i), Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩, rfl⟩
      · rw [YoungDiagram.mem_cells]
        exact hmem
      · simpa [YoungDiagram.hookLength_transpose] using hlen
      · simpa [YoungDiagram.durfee_transpose] using hj
      · simpa [YoungDiagram.durfee_transpose] using hi

/-- **Case 3 Frobenius bijection**: cells `(i, j) ∈ μ` with `j < μ.durfee ≤ i` and
`μ.hookLength (i, j) = t` correspond bijectively to elements `b ∈ μ.frobeniusBot` satisfying
`t ≤ b` and `b - t ∉ μ.frobeniusBot`. -/
theorem card_hookCells_case3_eq_frobeniusBot {t : ℕ} (ht : 0 < t) (μ : YoungDiagram) :
    (μ.cells.filter fun c ↦ μ.hookLength c = t ∧ c.2 < μ.durfee ∧ μ.durfee ≤ c.1).card =
      (μ.frobeniusBot.filter fun b ↦ t ≤ b ∧ b - t ∉ μ.frobeniusBot).card := by
  rw [card_hookCells_case3_eq_transpose_case2, card_hookCells_case2_eq_frobeniusTop ht μ.transpose,
    YoungDiagram.frobeniusTop_transpose]

/-- **Case 3 cardinality identity**: the number of cells `(i, j) ∈ μ` with `j < μ.durfee ≤ i` and
`μ.hookLength (i, j) = t` equals the sum over `r : Fin t` of the number of positive entries
`q ∈ (youngColorSlice ht μ r).2` whose predecessor `q - 1` is absent from
`(youngColorSlice ht μ r).2`. -/
theorem card_hookCells_case3 {t : ℕ} (ht : 0 < t) (μ : YoungDiagram) :
    (μ.cells.filter fun c ↦ μ.hookLength c = t ∧ c.2 < μ.durfee ∧ μ.durfee ≤ c.1).card =
      ∑ r : Fin t,
        ((youngColorSlice ht μ r).2.filter fun q ↦
          0 < q ∧ q - 1 ∉ (youngColorSlice ht μ r).2).card := by
  rw [card_hookCells_case3_eq_transpose_case2, card_hookCells_case2 ht μ.transpose]
  simp_rw [youngColorSlice_transpose_fst]
  let revEquiv : Fin t ≃ Fin t :=
    { toFun := Fin.rev
      invFun := Fin.rev
      left_inv := Fin.rev_rev
      right_inv := Fin.rev_rev }
  exact Equiv.sum_comp revEquiv fun r : Fin t ↦
    ((youngColorSlice ht μ r).2.filter fun q ↦ 0 < q ∧ q - 1 ∉ (youngColorSlice ht μ r).2).card

/-! ### Main Theorem and Corollaries -/

/-- **Main theorem (Section 3.3)**: for any `t > 0` and any Young diagram `μ`, the number of hooks
of length `t` in `μ` equals the sum of the numbers of hooks of length `1` across the $t$-quotient
components `littlewoodQuotient ht μ j`. -/
theorem hookCount_eq_sum_hookCount_one_littlewoodQuotient {t : ℕ} (ht : 0 < t)
    (μ : YoungDiagram) :
    μ.hookCount t = ∑ j : Fin t, (littlewoodQuotient ht μ j).hookCount 1 := by
  rw [hookCount_eq_case1_add_case2_add_case3, card_hookCells_case1 ht μ,
    card_hookCells_case2 ht μ, card_hookCells_case3 ht μ,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [littlewoodQuotient_def, hookCount_one_wrightPartition]

/-- Specialization of `hookCount_eq_sum_hookCount_one_littlewoodQuotient` to the Young diagram of
an integer partition `p : n.Partition`. -/
theorem partition_hookCount_eq_sum_hookCount_one_littlewoodQuotient {n t : ℕ} (ht : 0 < t)
    (p : n.Partition) :
    (YoungDiagram.ofPartition p).hookCount t =
      ∑ j : Fin t, (littlewoodQuotient ht (YoungDiagram.ofPartition p) j).hookCount 1 :=
  hookCount_eq_sum_hookCount_one_littlewoodQuotient ht (YoungDiagram.ofPartition p)

/-- Equivalent statement directly on `Nat.Partition.hookCount`. -/
theorem natPartition_hookCount_eq_sum_hookCount_one_littlewoodQuotient {n t : ℕ} (ht : 0 < t)
    (p : n.Partition) :
    p.hookCount t =
      ∑ j : Fin t, (littlewoodQuotient ht (YoungDiagram.ofPartition p) j).hookCount 1 := by
  rw [Nat.Partition.hookCount_def]
  exact partition_hookCount_eq_sum_hookCount_one_littlewoodQuotient ht p

/-- A Young diagram has no hooks of length `1` (corners) if and only if it is empty. -/
theorem hookCount_one_eq_zero_iff (μ : YoungDiagram) : μ.hookCount 1 = 0 ↔ μ = ⊥ := by
  constructor
  · intro h0
    by_contra hne
    have hcol_pos : 0 < μ.colLen 0 := by
      rcases Nat.eq_zero_or_pos (μ.colLen 0) with hc0 | hpos
      · exfalso
        apply hne
        ext ⟨i, j⟩
        constructor
        · intro hij
          have h00 : (0, 0) ∈ μ := μ.up_left_mem (Nat.zero_le i) (Nat.zero_le j) hij
          have hlt := YoungDiagram.mem_iff_lt_colLen.mp h00
          omega
        · intro hbot
          exact absurd hbot (YoungDiagram.notMem_bot _)
      · exact hpos
    let i : ℕ := μ.colLen 0 - 1
    have hi_lt : i < μ.colLen 0 := Nat.sub_lt hcol_pos Nat.one_pos
    have hrow_pos : 0 < μ.rowLen i :=
      YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hi_lt)
    let j : ℕ := μ.rowLen i - 1
    have hj_lt : j < μ.rowLen i := Nat.sub_lt hrow_pos Nat.one_pos
    have hmem : (i, j) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr hj_lt
    have hcol_j : μ.colLen j = i + 1 := by
      have hge : i + 1 ≤ μ.colLen j := YoungDiagram.mem_iff_lt_colLen.mp hmem
      have hle : μ.colLen j ≤ μ.colLen 0 := μ.colLen_anti 0 j (Nat.zero_le j)
      omega
    have hlen : μ.hookLength (i, j) = 1 := by
      rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def]
      dsimp only
      omega
    have hcell : (i, j) ∈ μ.hookCells 1 := YoungDiagram.mem_hookCells.mpr ⟨hmem, hlen⟩
    have hpos : 0 < μ.hookCount 1 := by
      rw [YoungDiagram.hookCount_def]
      exact Finset.card_pos.mpr ⟨(i, j), hcell⟩
    omega
  · rintro rfl
    exact YoungDiagram.hookCount_bot 1

/-- For `t > 0`, a Young diagram `μ` has no hooks of length `t` if and only if every component of
its $t$-quotient is empty. -/
theorem hookCount_eq_zero_iff_littlewoodQuotient_eq_bot {t : ℕ} (ht : 0 < t) (μ : YoungDiagram) :
    μ.hookCount t = 0 ↔ ∀ j : Fin t, littlewoodQuotient ht μ j = ⊥ := by
  rw [hookCount_eq_sum_hookCount_one_littlewoodQuotient ht μ, Finset.sum_eq_zero_iff]
  refine ⟨fun h j ↦ (hookCount_one_eq_zero_iff _).mp (h j (Finset.mem_univ j)),
    fun h j _ ↦ (hookCount_one_eq_zero_iff _).mpr (h j)⟩

/-- For `t > 0`, a Young diagram `μ` is a $t$-core if and only if every component of its
$t$-quotient is empty. -/
theorem isCore_iff_littlewoodQuotient_eq_bot {t : ℕ} (ht : 0 < t) (μ : YoungDiagram) :
    μ.IsCore t ↔ ∀ j : Fin t, littlewoodQuotient ht μ j = ⊥ := by
  constructor
  · intro hcore j
    exact littlewoodQuotient_of_isCore ht hcore j
  · intro hq
    have heq : littlewoodEquiv ht μ = littlewoodEquiv ht (littlewoodCore ht μ) := by
      rw [littlewoodEquiv_apply, littlewoodEquiv_apply]
      refine Prod.ext (Subtype.ext ?_) (funext fun j ↦ ?_)
      · exact (littlewoodCore_of_isCore ht (littlewoodCore_isCore ht μ)).symm
      · dsimp only
        rw [hq j, littlewoodQuotient_of_isCore ht (littlewoodCore_isCore ht μ) j]
    rw [(littlewoodEquiv ht).injective heq]
    exact littlewoodCore_isCore ht μ

/-- For `t > 0`, a Young diagram `μ` is a $t$-core (no hook lengths divisible by `t`) if and only
if `μ.hookCount t = 0` (no hooks of exact length `t`). -/
theorem isCore_iff_hookCount_eq_zero {t : ℕ} (ht : 0 < t) (μ : YoungDiagram) :
    μ.IsCore t ↔ μ.hookCount t = 0 :=
  (isCore_iff_littlewoodQuotient_eq_bot ht μ).trans
    (hookCount_eq_zero_iff_littlewoodQuotient_eq_bot ht μ).symm

/-- Every $t$-core Young diagram has zero hooks of length `t`. -/
theorem hookCount_eq_zero_of_isCore {t : ℕ} (ht : 0 < t) {μ : YoungDiagram} (hcore : μ.IsCore t) :
    μ.hookCount t = 0 :=
  (isCore_iff_hookCount_eq_zero ht μ).mp hcore

/-! ### Worked Example Verification on `(8, 7, 7, 4, 4, 2)` at $t = 3$ -/

/-- Worked example ($t = 3$, $\lambda = (8, 7, 7, 4, 4, 2)$): the three-case decomposition of
`3`-hooks yields `1` cell in Case 1, `2` cells in Case 2, and `0` cells in Case 3, for a total of
`3` hooks of length `3`. -/
theorem exampleDiagram877442_hookCount_three_cases :
    (exampleDiagram877442.cells.filter fun c ↦
      exampleDiagram877442.hookLength c = 3 ∧
        c.1 < exampleDiagram877442.durfee ∧ c.2 < exampleDiagram877442.durfee).card = 1 ∧
      (exampleDiagram877442.cells.filter fun c ↦
        exampleDiagram877442.hookLength c = 3 ∧
          c.1 < exampleDiagram877442.durfee ∧ exampleDiagram877442.durfee ≤ c.2).card = 2 ∧
      (exampleDiagram877442.cells.filter fun c ↦
        exampleDiagram877442.hookLength c = 3 ∧
          c.2 < exampleDiagram877442.durfee ∧ exampleDiagram877442.durfee ≤ c.1).card = 0 := by
  let ht : 0 < 3 := by decide
  have hs := exampleDiagram877442_colorSlices
  refine ⟨?_, ?_, ?_⟩
  · rw [card_hookCells_case1 ht exampleDiagram877442, Fin.sum_univ_three,
      hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2]
    decide
  · rw [card_hookCells_case2 ht exampleDiagram877442, Fin.sum_univ_three,
      hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2]
    decide
  · rw [card_hookCells_case3 ht exampleDiagram877442, Fin.sum_univ_three,
      hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2]
    decide

/-- Worked example ($t = 3$, $\lambda = (8, 7, 7, 4, 4, 2)$): `exampleDiagram877442` has exactly
`3` hooks of length `3`, matching `1 + 1 + 1 = 3` corners in its $3$-quotient
`((2), (3, 3), (1))`. -/
theorem exampleDiagram877442_hookCount_three :
    let ht : 0 < 3 := by decide
    exampleDiagram877442.hookCount 3 = 3 ∧
      (littlewoodQuotient ht exampleDiagram877442 0).hookCount 1 = 1 ∧
      (littlewoodQuotient ht exampleDiagram877442 1).hookCount 1 = 1 ∧
      (littlewoodQuotient ht exampleDiagram877442 2).hookCount 1 = 1 := by
  intro ht
  have hs := exampleDiagram877442_colorSlices
  have hq0 : (littlewoodQuotient ht exampleDiagram877442 0).hookCount 1 = 1 := by
    rw [littlewoodQuotient_def, hs.2.2.1, hookCount_one_wrightPartition]
    decide
  have hq1 : (littlewoodQuotient ht exampleDiagram877442 1).hookCount 1 = 1 := by
    rw [littlewoodQuotient_def, hs.2.2.2.1, hookCount_one_wrightPartition]
    decide
  have hq2 : (littlewoodQuotient ht exampleDiagram877442 2).hookCount 1 = 1 := by
    rw [littlewoodQuotient_def, hs.2.2.2.2, hookCount_one_wrightPartition]
    decide
  have htot : exampleDiagram877442.hookCount 3 = 3 := by
    rw [hookCount_eq_sum_hookCount_one_littlewoodQuotient ht, Fin.sum_univ_three, hq0, hq1, hq2]
  exact ⟨htot, hq0, hq1, hq2⟩

/-- Dual worked example ($t = 3$, transpose of `(8, 7, 7, 4, 4, 2)`): exhibits a nontrivial Case 3
contribution (`1` cell in Case 1, `0` cells in Case 2, and `2` cells in Case 3). -/
theorem exampleDiagram877442_transpose_hookCount_three_cases :
    let μ := exampleDiagram877442.transpose
    (μ.cells.filter fun c ↦ μ.hookLength c = 3 ∧ c.1 < μ.durfee ∧ c.2 < μ.durfee).card = 1 ∧
      (μ.cells.filter fun c ↦ μ.hookLength c = 3 ∧ c.1 < μ.durfee ∧ μ.durfee ≤ c.2).card = 0 ∧
      (μ.cells.filter fun c ↦ μ.hookLength c = 3 ∧ c.2 < μ.durfee ∧ μ.durfee ≤ c.1).card = 2 := by
  intro μ
  have hcases := exampleDiagram877442_hookCount_three_cases
  have h1 :
      (μ.cells.filter fun c ↦ μ.hookLength c = 3 ∧ c.1 < μ.durfee ∧ c.2 < μ.durfee).card =
        (exampleDiagram877442.cells.filter fun c ↦
          exampleDiagram877442.hookLength c = 3 ∧
            c.1 < exampleDiagram877442.durfee ∧ c.2 < exampleDiagram877442.durfee).card := by
    refine Finset.card_bij (fun c _ ↦ (c.2, c.1)) ?_ ?_ ?_
    · rintro ⟨i, j⟩ hc
      obtain ⟨hmem, hlen, hi, hj⟩ := Finset.mem_filter.mp hc
      rw [YoungDiagram.mem_cells, YoungDiagram.mem_transpose] at hmem
      refine Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩
      · rw [YoungDiagram.mem_cells]
        exact hmem
      · simpa [μ, YoungDiagram.hookLength_transpose] using hlen
      · simpa [μ, YoungDiagram.durfee_transpose] using hj
      · simpa [μ, YoungDiagram.durfee_transpose] using hi
    · intro c₁ _ c₂ _ heq
      exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
    · rintro ⟨i, j⟩ hc
      obtain ⟨hmem, hlen, hi, hj⟩ := Finset.mem_filter.mp hc
      rw [YoungDiagram.mem_cells] at hmem
      refine ⟨(j, i), Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩, rfl⟩
      · rw [YoungDiagram.mem_cells]
        exact YoungDiagram.mem_transpose.mpr hmem
      · simpa [μ, YoungDiagram.hookLength_transpose] using hlen
      · simpa [μ, YoungDiagram.durfee_transpose] using hj
      · simpa [μ, YoungDiagram.durfee_transpose] using hi
  have h2 := card_hookCells_case3_eq_transpose_case2 exampleDiagram877442 3
  have h3 := card_hookCells_case3_eq_transpose_case2 μ 3
  rw [YoungDiagram.transpose_transpose] at h3
  exact ⟨h1.trans hcases.1, h2.symm.trans hcases.2.2, h3.trans hcases.2.1⟩

end Papers.arxiv_2503_03121
