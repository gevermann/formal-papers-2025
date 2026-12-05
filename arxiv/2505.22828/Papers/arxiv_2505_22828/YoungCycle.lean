module

public import TauCeti.Combinatorics.Young.Partitions
public import TauCeti.GroupTheory.Perm.Partition

/-!
# Young-Diagram Column Filling and Row-Cycle Witness

This module constructs the column-by-column, bottom-to-top filling of the Young diagram
`YoungDiagram.ofPartition ν` and the associated row-shift permutation `youngCyclePerm ν` in
`Equiv.Perm (Fin n)` from Section 2 of Yisca Kares, *The Range of The Des Statistic for Conjugacy
Classes in $S_n$*, `arXiv:2505.22828` (`main.tex`, lines 130–178),
showing that `(youngCyclePerm ν).fullCycleType = ν.parts` and locating `youngCyclePerm` inside any
given conjugacy class `C : ConjClasses (Equiv.Perm (Fin n))`.

## Main declarations

* `Papers.arxiv_2505_22828.youngCellEquiv`, `Papers.arxiv_2505_22828.youngCellEquiv_val`,
  `Papers.arxiv_2505_22828.youngCellEquiv_lt_iff`: the bijection between the cells of
  `YoungDiagram.ofPartition ν` and `Fin n` that orders columns left-to-right and each column
  bottom-to-top.
* `Papers.arxiv_2505_22828.youngRowShift`, `Papers.arxiv_2505_22828.youngRowShift_def`,
  `Papers.arxiv_2505_22828.youngRowShift_apply_fst`,
  `Papers.arxiv_2505_22828.youngRowShift_apply_snd`,
  `Papers.arxiv_2505_22828.youngRowShift_symm_apply_fst`,
  `Papers.arxiv_2505_22828.youngRowShift_symm_apply_snd`: the cyclic left shift along each row
  of a Young diagram.
* `Papers.arxiv_2505_22828.youngCyclePerm`, `Papers.arxiv_2505_22828.youngCyclePerm_def`,
  `Papers.arxiv_2505_22828.youngCyclePerm_apply_youngCellEquiv`,
  `Papers.arxiv_2505_22828.youngCyclePerm_symm_apply_youngCellEquiv`,
  `Papers.arxiv_2505_22828.youngCyclePerm_inv_apply_youngCellEquiv`,
  `Papers.arxiv_2505_22828.youngCyclePerm_fullCycleType`,
  `Papers.arxiv_2505_22828.youngCyclePerm_mem_conjClass_of_parts_eq`,
  `Papers.arxiv_2505_22828.youngCyclePerm_mem_conjClass`: the Young-diagram witness permutation
  `youngCyclePerm ν`, whose inverse shifts rows cyclically to the right and whose full cycle type
  equals `ν.parts`.

## Source correspondence

- `main.tex` (`arXiv:2505.22828`, Section 2, CC0 1.0):
  - Young-diagram construction in the proof of  (lines 140–146, 171–177):
    `Papers.arxiv_2505_22828.youngCellEquiv`, `Papers.arxiv_2505_22828.youngRowShift`,
    `Papers.arxiv_2505_22828.youngCyclePerm`,
    `Papers.arxiv_2505_22828.youngCyclePerm_fullCycleType`,
    `Papers.arxiv_2505_22828.youngCyclePerm_mem_conjClass_of_parts_eq`,
    `Papers.arxiv_2505_22828.youngCyclePerm_mem_conjClass`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_22828

open Equiv Equiv.Perm

section YoungWitness

/-- The column-by-column, bottom-to-top numbering bijection between the cells of the Young
diagram `YoungDiagram.ofPartition ν` and `Fin n`. Columns are ordered left-to-right (`j = 0, 1, …`)
and within each column `j`, cells are ordered bottom-to-top (`i = μ.colLen j - 1` down to `0`). -/
noncomputable def youngCellEquiv {n : ℕ} (ν : Nat.Partition n) :
    ↥(YoungDiagram.ofPartition ν).cells ≃ Fin n :=
  let μ := YoungDiagram.ofPartition ν
  let f : ↥μ.cells → ℕ := fun c ↦
    (∑ j ∈ Finset.range c.1.2, μ.colLen j) + (μ.colLen c.1.2 - 1 - c.1.1)
  have hf_lt : ∀ c : ↥μ.cells, f c < n := fun c ↦ by
    have hi : c.1.1 < μ.colLen c.1.2 := YoungDiagram.mem_iff_lt_colLen.mp c.2
    have hj : c.1.2 < μ.rowLen 0 :=
      YoungDiagram.mem_iff_lt_rowLen.mp (μ.up_left_mem (Nat.zero_le c.1.1) le_rfl c.2)
    have hcard : μ.card = ∑ j ∈ Finset.range (μ.rowLen 0), μ.colLen j := by
      rw [← μ.card_transpose, μ.transpose.card_eq_sum_range_rowLen (N := μ.rowLen 0) (by simp)]
      simp [YoungDiagram.rowLen_transpose]
    have hsum : (∑ j ∈ Finset.range c.1.2, μ.colLen j) + μ.colLen c.1.2 ≤ n := by
      rw [← YoungDiagram.card_ofPartition ν, hcard, ← Finset.sum_range_succ]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_of_lt hj))
    dsimp only [f]
    omega
  have hlt_of : ∀ c₁ c₂ : ↥μ.cells,
      c₁.1.2 < c₂.1.2 ∨ (c₁.1.2 = c₂.1.2 ∧ c₂.1.1 < c₁.1.1) → f c₁ < f c₂ := by
    intro c₁ c₂ h
    have hi₁ : c₁.1.1 < μ.colLen c₁.1.2 := YoungDiagram.mem_iff_lt_colLen.mp c₁.2
    have hi₂ : c₂.1.1 < μ.colLen c₂.1.2 := YoungDiagram.mem_iff_lt_colLen.mp c₂.2
    rcases h with hlt | ⟨heq, hilt⟩
    · have hsub : (∑ j ∈ Finset.range c₁.1.2, μ.colLen j) + μ.colLen c₁.1.2 ≤
          ∑ j ∈ Finset.range c₂.1.2, μ.colLen j := by
        rw [← Finset.sum_range_succ]
        exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_of_lt hlt))
      dsimp only [f]
      omega
    · dsimp only [f]
      simp only [heq] at hi₁ ⊢
      omega
  Equiv.ofBijective (fun c ↦ ⟨f c, hf_lt c⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun c₁ c₂ h ↦ by
        by_contra hne
        have hval : f c₁ = f c₂ := congrArg Fin.val h
        rcases lt_trichotomy c₁.1.2 c₂.1.2 with hlt | heq | hgt
        · exact absurd hval (ne_of_lt (hlt_of c₁ c₂ (Or.inl hlt)))
        · have h1ne : c₁.1.1 ≠ c₂.1.1 :=
            fun hfst ↦ hne (Subtype.ext (Prod.ext hfst heq))
          rcases lt_or_gt_of_ne h1ne with h1lt | h1gt
          · exact absurd hval.symm (ne_of_lt (hlt_of c₂ c₁ (Or.inr ⟨heq.symm, h1lt⟩)))
          · exact absurd hval (ne_of_lt (hlt_of c₁ c₂ (Or.inr ⟨heq, h1gt⟩)))
        · exact absurd hval.symm (ne_of_lt (hlt_of c₂ c₁ (Or.inl hgt))),
      by simpa only [Fintype.card_coe, Fintype.card_fin] using
        YoungDiagram.card_ofPartition ν⟩)

/-- Underlying `ℕ`-valued index formula for `youngCellEquiv`. -/
@[simp, grind =]
theorem youngCellEquiv_val {n : ℕ} (ν : Nat.Partition n)
    (c : ↥(YoungDiagram.ofPartition ν).cells) :
    (youngCellEquiv ν c : ℕ) =
      (∑ j ∈ Finset.range c.1.2, (YoungDiagram.ofPartition ν).colLen j) +
        ((YoungDiagram.ofPartition ν).colLen c.1.2 - 1 - c.1.1) := by
  rfl

/-- Strict order characterization of `youngCellEquiv`: cell `c₁` precedes `c₂` if and only if
`c₁` lies in an earlier column or in the same column strictly below `c₂`. -/
theorem youngCellEquiv_lt_iff {n : ℕ} (ν : Nat.Partition n)
    (c₁ c₂ : ↥(YoungDiagram.ofPartition ν).cells) :
    youngCellEquiv ν c₁ < youngCellEquiv ν c₂ ↔
      c₁.1.2 < c₂.1.2 ∨ (c₁.1.2 = c₂.1.2 ∧ c₂.1.1 < c₁.1.1) := by
  let μ := YoungDiagram.ofPartition ν
  have hi₁ : c₁.1.1 < μ.colLen c₁.1.2 := YoungDiagram.mem_iff_lt_colLen.mp c₁.2
  have hi₂ : c₂.1.1 < μ.colLen c₂.1.2 := YoungDiagram.mem_iff_lt_colLen.mp c₂.2
  change (youngCellEquiv ν c₁ : ℕ) < (youngCellEquiv ν c₂ : ℕ) ↔ _
  rw [youngCellEquiv_val, youngCellEquiv_val]
  rcases lt_trichotomy c₁.1.2 c₂.1.2 with hlt | heq | hgt
  · have hsub : (∑ j ∈ Finset.range c₁.1.2, μ.colLen j) + μ.colLen c₁.1.2 ≤
        ∑ j ∈ Finset.range c₂.1.2, μ.colLen j := by
      rw [← Finset.sum_range_succ]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_of_lt hlt))
    exact ⟨fun _ ↦ Or.inl hlt, fun _ ↦ by dsimp only [μ] at hsub hi₁ hi₂; omega⟩
  · simp only [heq] at hi₁ ⊢
    simp only [Nat.add_lt_add_iff_left, lt_self_iff_false, true_and, false_or]
    dsimp only [μ] at hi₁ hi₂
    omega
  · have hsub : (∑ j ∈ Finset.range c₂.1.2, μ.colLen j) + μ.colLen c₂.1.2 ≤
        ∑ j ∈ Finset.range c₁.1.2, μ.colLen j := by
      rw [← Finset.sum_range_succ]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_of_lt hgt))
    refine ⟨fun hval ↦ by exfalso; dsimp only [μ] at hsub hi₁ hi₂; omega, ?_⟩
    rintro (hlt | ⟨heq, _⟩) <;> (exfalso; omega)

/-- The permutation on the cells of a Young diagram `μ` that shifts each row one column to the
left cyclically (sending column `0` to the rightmost cell of that row). Its inverse shifts each
row one column to the right cyclically. -/
def youngRowShift (μ : YoungDiagram) : Perm ↥μ.cells where
  toFun c :=
    if c.1.2 = 0 then
      ⟨(c.1.1, μ.rowLen c.1.1 - 1), by
        have hpos : 0 < μ.rowLen c.1.1 :=
          Nat.lt_of_le_of_lt (Nat.zero_le c.1.2) (YoungDiagram.mem_iff_lt_rowLen.mp c.2)
        exact YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.sub_lt hpos Nat.zero_lt_one)⟩
    else
      ⟨(c.1.1, c.1.2 - 1), by
        have hlt : c.1.2 < μ.rowLen c.1.1 := YoungDiagram.mem_iff_lt_rowLen.mp c.2
        exact YoungDiagram.mem_iff_lt_rowLen.mpr (lt_of_le_of_lt (Nat.sub_le _ _) hlt)⟩
  invFun c :=
    if hc : c.1.2 + 1 < μ.rowLen c.1.1 then
      ⟨(c.1.1, c.1.2 + 1), YoungDiagram.mem_iff_lt_rowLen.mpr hc⟩
    else
      ⟨(c.1.1, 0), by
        have hpos : 0 < μ.rowLen c.1.1 :=
          Nat.lt_of_le_of_lt (Nat.zero_le c.1.2) (YoungDiagram.mem_iff_lt_rowLen.mp c.2)
        exact YoungDiagram.mem_iff_lt_rowLen.mpr hpos⟩
  left_inv c := by
    obtain ⟨⟨i, j⟩, hc⟩ := c
    have hlt : j < μ.rowLen i := YoungDiagram.mem_iff_lt_rowLen.mp hc
    apply Subtype.ext
    dsimp only
    by_cases h0 : j = 0
    · simp only [h0, ↓reduceIte]
      rw [dite_eq_right (by omega)]
    · simp only [h0, ↓reduceIte]
      rw [dite_eq_left (by omega)]
      exact Prod.ext rfl (Nat.sub_add_cancel (Nat.pos_of_ne_zero h0))
  right_inv c := by
    obtain ⟨⟨i, j⟩, hc⟩ := c
    have hlt : j < μ.rowLen i := YoungDiagram.mem_iff_lt_rowLen.mp hc
    apply Subtype.ext
    dsimp only
    by_cases hlt1 : j + 1 < μ.rowLen i
    · simp only [hlt1, ↓reduceDIte]
      rw [ite_eq_right (by omega)]
      exact Prod.ext rfl rfl
    · simp only [hlt1, ↓reduceDIte, ↓reduceIte]
      exact Prod.ext rfl (by omega)

/-- Definitional description of `youngRowShift`. -/
theorem youngRowShift_def (μ : YoungDiagram) (c : ↥μ.cells) :
    youngRowShift μ c =
      if c.1.2 = 0 then
        ⟨(c.1.1, μ.rowLen c.1.1 - 1),
          YoungDiagram.mem_iff_lt_rowLen.mpr
            (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _)
              (YoungDiagram.mem_iff_lt_rowLen.mp c.2)) Nat.zero_lt_one)⟩
      else
        ⟨(c.1.1, c.1.2 - 1),
          YoungDiagram.mem_iff_lt_rowLen.mpr
            (lt_of_le_of_lt (Nat.sub_le _ _) (YoungDiagram.mem_iff_lt_rowLen.mp c.2))⟩ := by
  rfl

/-- `youngRowShift` preserves the row index of every cell. -/
@[simp, grind =]
theorem youngRowShift_apply_fst (μ : YoungDiagram) (c : ↥μ.cells) :
    ((youngRowShift μ c).1).1 = c.1.1 := by
  dsimp [youngRowShift]
  split_ifs <;> rfl

/-- `youngRowShift` shifts the column index one step left cyclically. -/
@[simp, grind =]
theorem youngRowShift_apply_snd (μ : YoungDiagram) (c : ↥μ.cells) :
    ((youngRowShift μ c).1).2 =
      if c.1.2 = 0 then μ.rowLen c.1.1 - 1 else c.1.2 - 1 := by
  dsimp [youngRowShift]
  split_ifs <;> rfl

/-- `(youngRowShift μ).symm` preserves the row index of every cell. -/
@[simp, grind =]
theorem youngRowShift_symm_apply_fst (μ : YoungDiagram) (c : ↥μ.cells) :
    (((youngRowShift μ).symm c).1).1 = c.1.1 := by
  dsimp [youngRowShift]
  split_ifs <;> rfl

/-- `(youngRowShift μ).symm` shifts the column index one step right cyclically. -/
@[simp, grind =]
theorem youngRowShift_symm_apply_snd (μ : YoungDiagram) (c : ↥μ.cells) :
    (((youngRowShift μ).symm c).1).2 =
      if c.1.2 + 1 < μ.rowLen c.1.1 then c.1.2 + 1 else 0 := by
  dsimp [youngRowShift]
  split_ifs <;> rfl

/-- The Young-diagram witness permutation in `Equiv.Perm (Fin n)` associated with a partition
`ν : Nat.Partition n`: its inverse shifts each entry in row `i` of the column-bottom-to-top
filling of `YoungDiagram.ofPartition ν` one column to the right cyclically, so `youngCyclePerm ν`
shifts each row one column to the left cyclically. -/
noncomputable def youngCyclePerm {n : ℕ} (ν : Nat.Partition n) : Perm (Fin n) :=
  (youngCellEquiv ν).permCongr (youngRowShift (YoungDiagram.ofPartition ν))

/-- Definitional description of `youngCyclePerm` as conjugation of `youngRowShift` by
`youngCellEquiv`. -/
theorem youngCyclePerm_def {n : ℕ} (ν : Nat.Partition n) :
    youngCyclePerm ν =
      (youngCellEquiv ν).permCongr (youngRowShift (YoungDiagram.ofPartition ν)) := by
  rfl

/-- `youngCyclePerm ν` acts on `youngCellEquiv ν c` by `youngRowShift`. -/
@[simp, grind =]
theorem youngCyclePerm_apply_youngCellEquiv {n : ℕ} (ν : Nat.Partition n)
    (c : ↥(YoungDiagram.ofPartition ν).cells) :
    youngCyclePerm ν (youngCellEquiv ν c) =
      youngCellEquiv ν (youngRowShift (YoungDiagram.ofPartition ν) c) := by
  rw [youngCyclePerm_def, Equiv.permCongr_apply, Equiv.symm_apply_apply]

/-- `(youngCyclePerm ν).symm` acts on `youngCellEquiv ν c` by `(youngRowShift _).symm`. -/
@[simp, grind =]
theorem youngCyclePerm_symm_apply_youngCellEquiv {n : ℕ} (ν : Nat.Partition n)
    (c : ↥(YoungDiagram.ofPartition ν).cells) :
    (youngCyclePerm ν).symm (youngCellEquiv ν c) =
      youngCellEquiv ν ((youngRowShift (YoungDiagram.ofPartition ν)).symm c) := by
  rw [youngCyclePerm_def, Equiv.permCongr_def]
  simp

/-- `(youngCyclePerm ν)⁻¹` shifts each entry in its row one column to the right cyclically. -/
theorem youngCyclePerm_inv_apply_youngCellEquiv {n : ℕ} (ν : Nat.Partition n)
    (c : ↥(YoungDiagram.ofPartition ν).cells) :
    (youngCyclePerm ν)⁻¹ (youngCellEquiv ν c) =
      youngCellEquiv ν ((youngRowShift (YoungDiagram.ofPartition ν))⁻¹ c) :=
  youngCyclePerm_symm_apply_youngCellEquiv ν c

private lemma youngRowShift_pow_eq_zero {μ : YoungDiagram} (i j : ℕ)
    (hc : (i, j) ∈ μ.cells) :
    ((youngRowShift μ ^ j) ⟨(i, j), hc⟩).1 = (i, 0) := by
  induction j with
  | zero => rfl
  | succ k ih =>
    have hkc : (i, k) ∈ μ.cells := μ.up_left_mem le_rfl (Nat.le_succ k) hc
    have hstep : youngRowShift μ ⟨(i, k + 1), hc⟩ = ⟨(i, k), hkc⟩ := by
      apply Subtype.ext
      apply Prod.ext
      · exact youngRowShift_apply_fst μ ⟨(i, k + 1), hc⟩
      · rw [youngRowShift_apply_snd]
        simp
    rw [pow_succ, Perm.mul_apply, hstep, ih hkc]

private lemma sameCycle_youngRowShift_iff (μ : YoungDiagram) (c₁ c₂ : ↥μ.cells) :
    (youngRowShift μ).SameCycle c₁ c₂ ↔ c₁.1.1 = c₂.1.1 := by
  refine ⟨fun h ↦ h.apply_eq_of_apply_eq (f := fun c : ↥μ.cells ↦ c.1.1)
      fun c ↦ youngRowShift_apply_fst μ c, fun hrow ↦ ?_⟩
  obtain ⟨⟨i, j₁⟩, h₁⟩ := c₁
  obtain ⟨⟨i₂, j₂⟩, h₂⟩ := c₂
  dsimp only at hrow
  subst hrow
  have h0 : (i, 0) ∈ μ.cells := μ.up_left_mem le_rfl (Nat.zero_le j₁) h₁
  have hc1 : (youngRowShift μ).SameCycle ⟨(i, j₁), h₁⟩ ⟨(i, 0), h0⟩ :=
    ⟨(j₁ : ℤ), by
      rw [zpow_natCast]
      exact Subtype.ext (youngRowShift_pow_eq_zero i j₁ h₁)⟩
  have hc2 : (youngRowShift μ).SameCycle ⟨(i, j₂), h₂⟩ ⟨(i, 0), h0⟩ :=
    ⟨(j₂ : ℤ), by
      rw [zpow_natCast]
      exact Subtype.ext (youngRowShift_pow_eq_zero i j₂ h₂)⟩
  exact hc1.trans hc2.symm

/-- The full cycle type of `youngCyclePerm ν` equals `ν.parts`. -/
theorem youngCyclePerm_fullCycleType {n : ℕ} (ν : Nat.Partition n) :
    (youngCyclePerm ν).fullCycleType = ν.parts := by
  classical
  let μ := YoungDiagram.ofPartition ν
  rw [youngCyclePerm_def, fullCycleType_permCongr,
    fullCycleType_eq_map_card_filter (youngRowShift μ) (fun c : ↥μ.cells ↦ c.1.1)
      (sameCycle_youngRowShift_iff μ)]
  have himg : ∀ (d : DecidableEq ℕ),
      @Finset.image ↥μ.cells ℕ d (fun c ↦ c.1.1) Finset.univ = Finset.range (μ.colLen 0) := by
    intro d
    ext i
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
    refine ⟨?_, fun hi ↦ ⟨⟨(i, 0), YoungDiagram.mem_iff_lt_colLen.mpr hi⟩, rfl⟩⟩
    rintro ⟨⟨⟨r, j⟩, hc⟩, rfl⟩
    exact YoungDiagram.lt_colLen_zero_of_mem hc
  have hfib : ∀ (i : ℕ) (d : DecidablePred fun c : ↥μ.cells ↦ c.1.1 = i),
      i ∈ Finset.range (μ.colLen 0) →
      (@Finset.filter ↥μ.cells (fun c ↦ c.1.1 = i) d Finset.univ).card = μ.rowLen i := by
    intro i d _
    rw [μ.rowLen_eq_card]
    refine Finset.card_bij (fun c _ ↦ c.1)
      (fun c hc ↦ YoungDiagram.mem_row_iff.mpr ⟨c.2, (Finset.mem_filter.mp hc).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    rintro ⟨r, j⟩ hc
    rw [YoungDiagram.mem_row_iff] at hc
    exact ⟨⟨(r, j), hc.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.2⟩, rfl⟩
  rw [himg _]
  refine (Multiset.map_congr rfl fun i hi ↦ hfib i _ (Finset.mem_val.mp hi)).trans ?_
  rw [← YoungDiagram.coe_rowLens, YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.sort_eq]

/-- Any partition `ν : Nat.Partition n` whose multiset of parts equals `σ.fullCycleType` yields
a witness `youngCyclePerm ν` in the same conjugacy class as `σ`. -/
theorem youngCyclePerm_mem_conjClass_of_parts_eq {n : ℕ} {C : ConjClasses (Perm (Fin n))}
    {σ : Perm (Fin n)} (hσ : σ ∈ C.carrier) {ν : Nat.Partition n}
    (hν : ν.parts = σ.fullCycleType) :
    youngCyclePerm ν ∈ C.carrier := by
  have hcyc : (youngCyclePerm ν).cycleType = σ.cycleType := by
    rw [← filter_fullCycleType_eq_cycleType, ← filter_fullCycleType_eq_cycleType,
      youngCyclePerm_fullCycleType, hν]
  have hconj : IsConj σ (youngCyclePerm ν) := isConj_iff_cycleType_eq.mpr hcyc.symm
  rw [ConjClasses.mem_carrier_iff_mk_eq] at hσ ⊢
  exact (ConjClasses.mk_eq_mk_iff_isConj.mpr hconj.symm).trans hσ

/-- For every `σ` in a conjugacy class `C` of `Equiv.Perm (Fin n)`, transporting `σ.partition`
to `Nat.Partition n` yields a witness `youngCyclePerm` lying in `C.carrier`. -/
theorem youngCyclePerm_mem_conjClass {n : ℕ} {C : ConjClasses (Perm (Fin n))}
    {σ : Perm (Fin n)} (hσ : σ ∈ C.carrier) :
    youngCyclePerm (Equiv.cast (congrArg Nat.Partition (Fintype.card_fin n)) σ.partition) ∈
      C.carrier :=
  youngCyclePerm_mem_conjClass_of_parts_eq hσ
    ((TauCeti.parts_equivCast (Fintype.card_fin n) σ.partition).trans (fullCycleType_def σ).symm)

end YoungWitness

end Papers.arxiv_2505_22828
