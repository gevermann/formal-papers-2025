module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Guru Sharan, "Rook decomposition of the
   Partition function", arXiv:2507.20260 (v1), https://arxiv.org/abs/2507.20260v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_20260.GeneratingSeriesTools

/-!
# Generating Function and Recurrence for $R_3(n)$

This module formalizes the generating function and linear recurrence for $R_3(n)$ in N. Guru
Sharan, "Rook decomposition of the Partition function" (`arXiv:2507.20260v1`) under standard Lean
axioms:

- **Partition classification (Figure `\ref{R_3Pic}`)**: predicates `isTypeA3` and `isTypeB3`,
  completeness of `isTypeA3 μ ∨ isTypeA3 μ.transpose ∨ isTypeB3 μ ∨ isTypeB3 μ.transpose` for
  `durfeeTriangle μ = 3` (`durfeeTriangle_eq_three_iff`), and cross-disjointness
  (`not_typeA3_and_typeB3`).
- **Component generating series in $\mathbb{Z}\llbracket X \rrbracket$**: Type A
  (`ydSeries_isTypeA3_mul_denom`, `\eqref{R3TA}`), Type B (`ydSeries_isTypeB3_mul_denom`,
  `\eqref{R3TB}`), self-overlaps (`ydSeries_isTypeA3_and_transpose_mul_denom` and
  `ydSeries_isTypeB3_and_transpose`), and combined rational equation
  `rookPartSeries_three_mul_denom`.
- **Analytic generating function (Theorem `\ref{F3T}`, `\eqref{ScrF3GF}`)**: summability and exact
  rational evaluation on $\lVert q \rVert < 1$ over any complete normed field `𝕜`
  (`tsum_rookPartCount_three_nat_eq`, `tsum_rookPartCount_three_eq`).
- **Linear recurrence (Corollary `\ref{R3RecCor}`, `\eqref{R3Rec}`)**: `rookPartCount_three_rec`
  for `14 < n`.

## Source correspondence

Source: `rook_paper_int_seq.tex` (`arXiv:2507.20260v1`):

- Section 3 (`Generating functions`, L314–447): `isTypeA3`, `isTypeB3`,
  `durfeeTriangle_eq_three_iff`, `ydSeries_isTypeA3_mul_denom` (`\eqref{R3TA}`),
  `ydSeries_isTypeB3_mul_denom` (`\eqref{R3TB}`), `ydSeries_isTypeA3_and_transpose_mul_denom`,
  `ydSeries_isTypeB3_and_transpose`, `rookPartSeries_three_mul_denom`,
  `tsum_rookPartCount_three_eq` (Theorem `\ref{F3T}`, `\eqref{ScrF3GF}`).
- Section 3 (L449–484): `rookPartCount_three_rec` (Corollary `\ref{R3RecCor}`, `\eqref{R3Rec}`).

## Formalization notes

On L444 of `rook_paper_int_seq.tex`, the self-overlap subtraction for Type A prints the summation
bounds as $m = 1, s = 1$; for $\ell = 0$, the self-overlap parameters satisfy $m, s \ge 0$
(matching L441 and the resulting identity `\eqref{ScrF3GF}`).
-/

public section

namespace Papers.arxiv_2507_20260

open scoped Finset PowerSeries

/-! ### Classification of partitions with Durfee triangle of size `3` (`Figure \ref{R_3Pic}`) -/

/-- Predicate selecting Type A Young diagrams with Durfee triangle of size `3`:
`durfeeTriangle μ = 3` and `μ.rowLen 2 = 1`. -/
def isTypeA3 (μ : YoungDiagram) : Prop :=
  durfeeTriangle μ = 3 ∧ μ.rowLen 2 = 1

/-- Characterization of `isTypeA3`. -/
theorem isTypeA3_iff {μ : YoungDiagram} :
    isTypeA3 μ ↔ durfeeTriangle μ = 3 ∧ μ.rowLen 2 = 1 :=
  Iff.rfl

/-- Definitional unfolding of `isTypeA3`. -/
theorem isTypeA3_def :
    isTypeA3 = fun μ : YoungDiagram ↦ durfeeTriangle μ = 3 ∧ μ.rowLen 2 = 1 := by
  funext μ; exact propext isTypeA3_iff

instance instDecidablePredIsTypeA3 : DecidablePred isTypeA3 := fun μ ↦
  decidable_of_iff (durfeeTriangle μ = 3 ∧ μ.rowLen 2 = 1) isTypeA3_iff.symm

/-- Predicate selecting Type B Young diagrams with Durfee triangle of size `3`:
`durfeeTriangle μ = 3`, `3 ≤ μ.rowLen 1`, `2 ≤ μ.rowLen 2`, and `μ.rowLen 3 = 0`. -/
def isTypeB3 (μ : YoungDiagram) : Prop :=
  durfeeTriangle μ = 3 ∧ 3 ≤ μ.rowLen 1 ∧ 2 ≤ μ.rowLen 2 ∧ μ.rowLen 3 = 0

/-- Characterization of `isTypeB3`. -/
theorem isTypeB3_iff {μ : YoungDiagram} :
    isTypeB3 μ ↔
      durfeeTriangle μ = 3 ∧ 3 ≤ μ.rowLen 1 ∧ 2 ≤ μ.rowLen 2 ∧ μ.rowLen 3 = 0 :=
  Iff.rfl

/-- Definitional unfolding of `isTypeB3`. -/
theorem isTypeB3_def :
    isTypeB3 = fun μ : YoungDiagram ↦
      durfeeTriangle μ = 3 ∧ 3 ≤ μ.rowLen 1 ∧ 2 ≤ μ.rowLen 2 ∧ μ.rowLen 3 = 0 := by
  funext μ; exact propext isTypeB3_iff

instance instDecidablePredIsTypeB3 : DecidablePred isTypeB3 := fun μ ↦
  decidable_of_iff
    (durfeeTriangle μ = 3 ∧ 3 ≤ μ.rowLen 1 ∧ 2 ≤ μ.rowLen 2 ∧ μ.rowLen 3 = 0)
    isTypeB3_iff.symm

/-- Exact classification of Young diagrams with `durfeeTriangle μ = 3` into Type A, Type B, and
their transposes. -/
theorem durfeeTriangle_eq_three_iff (μ : YoungDiagram) :
    durfeeTriangle μ = 3 ↔
      isTypeA3 μ ∨ isTypeA3 μ.transpose ∨ isTypeB3 μ ∨ isTypeB3 μ.transpose := by
  constructor
  · intro hd
    have h3 := le_durfeeTriangle_iff_forall_rowLen.mp (by rw [hd] : 3 ≤ durfeeTriangle μ)
    have h0 := h3 0 (by decide); have h1 := h3 1 (by decide); have h2 := h3 2 (by decide)
    have hnot4 : ¬ ∀ i < 4, 4 - i ≤ μ.rowLen i := by
      rw [← le_durfeeTriangle_iff_forall_rowLen]; omega
    push Not at hnot4
    by_cases hr2 : μ.rowLen 2 = 1
    · exact Or.inl (isTypeA3_iff.mpr ⟨hd, hr2⟩)
    · by_cases hc2 : μ.colLen 2 = 1
      · exact Or.inr (Or.inl (isTypeA3_iff.mpr
          ⟨by rw [durfeeTriangle_transpose, hd], by rw [YoungDiagram.rowLen_transpose, hc2]⟩))
      · have hc2_pos : 1 ≤ μ.colLen 2 := YoungDiagram.mem_iff_lt_colLen.mp
          (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega : 2 < μ.rowLen 0))
        have hr1_ge : 3 ≤ μ.rowLen 1 := YoungDiagram.mem_iff_lt_rowLen.mp
          (YoungDiagram.mem_iff_lt_colLen.mpr (by omega : 1 < μ.colLen 2))
        obtain ⟨i, hi, hlt⟩ := hnot4
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
        · have hcol3 : μ.colLen 3 = 0 := by
            by_contra! hpos
            have := YoungDiagram.mem_iff_lt_rowLen.mp
              (YoungDiagram.mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero hpos)); omega
          have hcol1 : 3 ≤ μ.colLen 1 := YoungDiagram.mem_iff_lt_colLen.mp
            (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega : 1 < μ.rowLen 2))
          refine Or.inr (Or.inr (Or.inr (isTypeB3_iff.mpr ?_)))
          simp only [durfeeTriangle_transpose, YoungDiagram.rowLen_transpose]
          exact ⟨hd, hcol1, by omega, hcol3⟩
        · omega
        · omega
        · exact Or.inr (Or.inr (Or.inl (isTypeB3_iff.mpr ⟨hd, hr1_ge, by omega, by omega⟩)))
  · rintro (h | h | h | h)
    · exact (isTypeA3_iff.mp h).1
    · rw [← durfeeTriangle_transpose μ]; exact (isTypeA3_iff.mp h).1
    · exact (isTypeB3_iff.mp h).1
    · rw [← durfeeTriangle_transpose μ]; exact (isTypeB3_iff.mp h).1

/-- Cross-disjointness between Type A (with its transpose) and Type B (with its transpose). -/
theorem not_typeA3_and_typeB3 (μ : YoungDiagram) :
    ¬ ((isTypeA3 μ ∨ isTypeA3 μ.transpose) ∧ (isTypeB3 μ ∨ isTypeB3 μ.transpose)) := by
  rintro ⟨hA | hAc, hB | hBc⟩
  · have := (isTypeA3_iff.mp hA).2; have := (isTypeB3_iff.mp hB).2.2.1; omega
  · have := (isTypeA3_iff.mp hA).2; have hbc := (isTypeB3_iff.mp hBc).2.1
    rw [YoungDiagram.rowLen_transpose] at hbc
    have := YoungDiagram.mem_iff_lt_rowLen.mp
      (YoungDiagram.mem_iff_lt_colLen.mpr (by omega : 2 < μ.colLen 1)); omega
  · have hac := (isTypeA3_iff.mp hAc).2; rw [YoungDiagram.rowLen_transpose] at hac
    have := (isTypeB3_iff.mp hB).2.1
    have := YoungDiagram.mem_iff_lt_colLen.mp
      (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega : 2 < μ.rowLen 1)); omega
  · have := (isTypeA3_iff.mp hAc).2; have := (isTypeB3_iff.mp hBc).2.2.1; omega

/-! ### Shared partition helpers -/

private lemma durfeeTriangle_eq_three_of_rowLen {μ : YoungDiagram}
    (h0 : 3 ≤ μ.rowLen 0) (h1 : 2 ≤ μ.rowLen 1) (h2 : 1 ≤ μ.rowLen 2)
    (hcap : μ.rowLen 2 < 2 ∨ μ.rowLen 3 = 0) : durfeeTriangle μ = 3 := by
  refine le_antisymm ?_ ?_
  · by_contra! hgt; have h4 := le_durfeeTriangle_iff_forall_rowLen.mp hgt
    rcases hcap with hlt2 | hr3 <;> [have := h4 2 (by decide); have := h4 3 (by decide)] <;> omega
  · rw [le_durfeeTriangle_iff_forall_rowLen]; intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> omega

private lemma sortedGE_pair_replicate_one {a b k : ℕ} (hab : b ≤ a) (hb : 1 ≤ b) :
    ([a, b] ++ List.replicate k 1).SortedGE := by
  rw [List.cons_append, List.cons_append, List.nil_append, List.sortedGE_iff_pairwise,
    List.pairwise_cons, List.pairwise_cons]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, List.pairwise_replicate.mpr (Or.inr le_rfl)⟩
  · rw [List.mem_cons, List.mem_replicate] at hx; rcases hx with rfl | ⟨_, rfl⟩ <;> omega
  · rw [List.mem_replicate] at hx; obtain ⟨_, rfl⟩ := hx; omega

private lemma pos_pair_replicate_one {a b k : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∀ y ∈ [a, b] ++ List.replicate k 1, 0 < y := fun y hy ↦ by
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_replicate] at hy
  rcases hy with (rfl | rfl) | ⟨_, rfl⟩ <;> omega

private lemma isTypeA3_mkPartition {n m l s : ℕ}
    (hl : l ≤ m + 1) (hsum : ([3 + m, 2 + l] ++ List.replicate (1 + s) 1).sum = n) :
    isTypeA3 (YoungDiagram.ofPartition (mkPartitionOfRowLens
      ([3 + m, 2 + l] ++ List.replicate (1 + s) 1)
      (sortedGE_pair_replicate_one (by omega) (by omega))
      (pos_pair_replicate_one (by omega) (by omega)) hsum)) := by
  set p := mkPartitionOfRowLens ([3 + m, 2 + l] ++ List.replicate (1 + s) 1)
    (sortedGE_pair_replicate_one (by omega) (by omega))
    (pos_pair_replicate_one (by omega) (by omega)) hsum
  have h0 : (YoungDiagram.ofPartition p).rowLen 0 = 3 + m := by
    rw [rowLen_mkPartitionOfRowLens]; simp
  have h1 : (YoungDiagram.ofPartition p).rowLen 1 = 2 + l := by
    rw [rowLen_mkPartitionOfRowLens]; simp
  have h2 : (YoungDiagram.ofPartition p).rowLen 2 = 1 := by
    rw [rowLen_mkPartitionOfRowLens]; simp
  exact isTypeA3_iff.mpr ⟨durfeeTriangle_eq_three_of_rowLen
    (by omega) (by omega) (by omega) (Or.inl (by omega)), h2⟩

/-! ### Type A generating series (`\eqref{R3TA}`) and self-overlap -/

private noncomputable def seriesG1 : PowerSeries ℤ :=
  stepSum 1 (fun _ ↦ (1 : PowerSeries ℤ))

private lemma one_sub_X_mul_seriesG1 : (1 - PowerSeries.X) * seriesG1 = 1 := by
  simpa [seriesG1] using one_sub_X_pow_mul_stepSum_const (by decide : 1 ≤ 1) (1 : PowerSeries ℤ)

private noncomputable def seriesA3Inner : PowerSeries ℤ :=
  stepSum 1 fun m ↦ ∑ l ∈ Finset.range (m + 2), PowerSeries.X ^ l * (1 : PowerSeries ℤ)

private lemma seriesA3Inner_mul_denom :
    seriesA3Inner * ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2)) =
      1 + PowerSeries.X - PowerSeries.X ^ 2 := by
  have h1 : (1 - PowerSeries.X) * seriesA3Inner =
      (1 + PowerSeries.X) + PowerSeries.X ^ 3 * stepSum 2 (fun _ ↦ (1 : PowerSeries ℤ)) := by
    simpa [seriesA3Inner, Finset.sum_range_succ, Finset.range_zero] using
      one_sub_X_pow_mul_stepSum_sum_range (by decide : 1 ≤ 1) 2 (fun _ ↦ (1 : PowerSeries ℤ))
  have h2 : (1 - PowerSeries.X ^ 2) * stepSum 2 (fun _ ↦ (1 : PowerSeries ℤ)) = 1 :=
    one_sub_X_pow_mul_stepSum_const (by decide : 1 ≤ 2) (1 : PowerSeries ℤ)
  calc seriesA3Inner * ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2))
      = (1 - PowerSeries.X ^ 2) * ((1 - PowerSeries.X) * seriesA3Inner) := by ring
    _ = (1 - PowerSeries.X ^ 2) * (1 + PowerSeries.X) +
          PowerSeries.X ^ 3 * ((1 - PowerSeries.X ^ 2) * stepSum 2 (fun _ ↦ 1)) := by
        rw [h1]; ring
    _ = 1 + PowerSeries.X - PowerSeries.X ^ 2 := by rw [h2]; ring

private lemma coeff_seriesA3Inner (j : ℕ) :
    seriesA3Inner.coeff j =
      ∑ m ∈ Finset.range (j + 1),
        ∑ l ∈ Finset.range (m + 2), if m + l = j then (1 : ℤ) else 0 := by
  rw [seriesA3Inner, coeff_stepSum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmj := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm); simp only [one_mul]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmj h), coeff_sum_range_X_pow_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hlm : l ≤ j - m
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlm h), PowerSeries.coeff_one]; split_ifs <;> omega
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlm), ite_eq_right_iff.mpr (fun h ↦ by omega)]

private lemma sum_coeff_seriesA3Inner (r : ℕ) :
    (∑ j ∈ Finset.range (r + 1), seriesA3Inner.coeff j) =
      ∑ m ∈ Finset.range (r + 1), ∑ l ∈ Finset.range (m + 2),
        if m + l ≤ r then (1 : ℤ) else 0 := by
  induction r with
  | zero => simp [coeff_seriesA3Inner]
  | succ r ih =>
    rw [Finset.sum_range_succ, ih, coeff_seriesA3Inner]
    conv_lhs => arg 2; rw [Finset.sum_range_succ]
    conv_rhs => rw [Finset.sum_range_succ]
    have hsplit : (∑ m ∈ Finset.range (r + 1), ∑ l ∈ Finset.range (m + 2),
          if m + l ≤ r + 1 then (1 : ℤ) else 0) =
        (∑ m ∈ Finset.range (r + 1), ∑ l ∈ Finset.range (m + 2),
          if m + l ≤ r then (1 : ℤ) else 0) +
        ∑ m ∈ Finset.range (r + 1), ∑ l ∈ Finset.range (m + 2),
          if m + l = r + 1 then (1 : ℤ) else 0 := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by split_ifs <;> omega
    have hlast : (∑ l ∈ Finset.range (r + 1 + 2), if (r + 1) + l = r + 1 then (1 : ℤ) else 0) =
        ∑ l ∈ Finset.range (r + 1 + 2), if (r + 1) + l ≤ r + 1 then (1 : ℤ) else 0 :=
      Finset.sum_congr rfl fun l _ ↦ by split_ifs <;> omega
    rw [hsplit, hlast]; ring

private def typeA3Set (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
    fun x ↦ x.2 ≤ x.1 + 1 ∧ 6 + x.1 + x.2 ≤ n

private lemma typeA3_rowLens {n : ℕ} {p : Nat.Partition n}
    (hp : isTypeA3 (YoungDiagram.ofPartition p)) :
    ((YoungDiagram.ofPartition p).rowLen 0 - 3,
      (YoungDiagram.ofPartition p).rowLen 1 - 2) ∈ typeA3Set n ∧
      (YoungDiagram.ofPartition p).rowLens =
        [3 + ((YoungDiagram.ofPartition p).rowLen 0 - 3),
         2 + ((YoungDiagram.ofPartition p).rowLen 1 - 2)] ++
          List.replicate (1 + ((YoungDiagram.ofPartition p).colLen 0 - 3)) 1 ∧
      6 + ((YoungDiagram.ofPartition p).rowLen 0 - 3) +
        ((YoungDiagram.ofPartition p).rowLen 1 - 2) +
        ((YoungDiagram.ofPartition p).colLen 0 - 3) = n := by
  set μ := YoungDiagram.ofPartition p; obtain ⟨hd, hr2⟩ := isTypeA3_iff.mp hp
  have h3 := le_durfeeTriangle_iff_forall_rowLen.mp (by rw [hd] : 3 ≤ durfeeTriangle μ)
  have hr0 := h3 0 (by decide); have hr1 := h3 1 (by decide)
  have hcol0 : 3 ≤ μ.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp
    (YoungDiagram.mem_iff_lt_rowLen.mpr (by rw [hr2]; decide))
  have hanti10 := μ.rowLen_anti 0 1 (by decide)
  have hrl : μ.rowLens = [3 + (μ.rowLen 0 - 3), 2 + (μ.rowLen 1 - 2)] ++
      List.replicate (1 + (μ.colLen 0 - 3)) 1 := by
    refine rowLens_eq_of_forall_rowLen (by simp; omega) fun i hi ↦ ?_
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate] at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ 2 ≤ i) with rfl | rfl | hi2
    · simp; omega
    · simp; omega
    · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
      have := YoungDiagram.mem_iff_lt_rowLen.mp
        (YoungDiagram.mem_iff_lt_colLen.mpr (by omega : i < μ.colLen 0))
      have := μ.rowLen_anti 2 i hi2; rw [hr2] at this; omega
  have hsum : 6 + (μ.rowLen 0 - 3) + (μ.rowLen 1 - 2) + (μ.colLen 0 - 3) = n := by
    have hs : μ.rowLens.sum = n := by
      rw [YoungDiagram.sum_rowLens_eq_card, YoungDiagram.card_ofPartition]
    rw [hrl] at hs; simp only [List.sum_append, List.sum_cons, List.sum_nil, List.sum_replicate,
      smul_eq_mul, mul_one] at hs; omega
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
    ⟨by omega, by omega⟩⟩, hrl, hsum⟩

private lemma ydSeries_isTypeA3_eq :
    ydSeries isTypeA3 = PowerSeries.X ^ 6 * (seriesG1 * seriesA3Inner) := by
  ext n; rw [coeff_ydSeries, coeff_X_pow_mul]
  have hcard_eq : #((Finset.univ : Finset (Nat.Partition n)).filter
      fun p ↦ isTypeA3 (YoungDiagram.ofPartition p)) = (typeA3Set n).card := by
    refine Finset.card_bij'
      (fun p _ ↦ ((YoungDiagram.ofPartition p).rowLen 0 - 3,
        (YoungDiagram.ofPartition p).rowLen 1 - 2))
      (fun x hx ↦
        have hx' := (Finset.mem_filter.mp hx).2
        let w := [3 + x.1, 2 + x.2] ++ List.replicate (1 + (n - (6 + x.1 + x.2))) 1
        mkPartitionOfRowLens w (sortedGE_pair_replicate_one (by omega) (by omega))
          (pos_pair_replicate_one (by omega) (by omega)) (by simp [w]; omega))
      (fun p hp ↦ (typeA3_rowLens (Finset.mem_filter.mp hp).2).1)
      (fun x hx ↦ by
        have hx' := (Finset.mem_filter.mp hx).2
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, isTypeA3_mkPartition hx'.1 (by simp; omega)⟩)
      (fun p hp ↦ by
        symm; rw [eq_mkPartitionOfRowLens_iff]
        obtain ⟨_, hrl, hsum⟩ := typeA3_rowLens (Finset.mem_filter.mp hp).2
        rw [hrl, show n - (6 + ((YoungDiagram.ofPartition p).rowLen 0 - 3) +
          ((YoungDiagram.ofPartition p).rowLen 1 - 2)) =
          (YoungDiagram.ofPartition p).colLen 0 - 3 by omega])
      (fun x _ ↦ by ext <;> dsimp only <;> rw [rowLen_mkPartitionOfRowLens] <;> simp)
  rw [hcard_eq]
  by_cases hn6 : 6 ≤ n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn6 h)]; set r := n - 6
    have hmul : (seriesG1 * seriesA3Inner).coeff r =
        ∑ j ∈ Finset.range (r + 1), seriesA3Inner.coeff j := by
      rw [mul_comm seriesG1 seriesA3Inner, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only; rw [seriesG1, coeff_stepSum_one_const_one, mul_one]
    have hcard : ((typeA3Set n).card : ℤ) =
        ∑ m ∈ Finset.range (r + 1), ∑ l ∈ Finset.range (m + 2),
          if m + l ≤ r then (1 : ℤ) else 0 := by
      rw [typeA3Set, Finset.card_filter, Nat.cast_sum, Finset.sum_product]; push_cast
      rw [← Finset.sum_subset (Finset.range_subset_range.mpr (by omega : r + 1 ≤ n + 1))]
      · refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmr := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        rw [← Finset.sum_subset (Finset.range_subset_range.mpr (by omega : m + 2 ≤ n + 1))]
        · refine Finset.sum_congr rfl fun l hl ↦ ?_
          have hlm := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl); split_ifs <;> omega
        · intro l hl hnot; rw [Finset.mem_range] at hl hnot
          exact ite_eq_right_iff.mpr fun h ↦ by omega
      · intro m hm hnot; rw [Finset.mem_range] at hm hnot
        exact Finset.sum_eq_zero fun l _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
    rw [hmul, sum_coeff_seriesA3Inner, hcard]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn6)]
    have hempty : typeA3Set n = ∅ := Finset.filter_eq_empty_iff.mpr fun x _ h ↦ by omega
    simp [hempty]

/-- Generating series of Type A partitions with triangular Durfee parameter `3`:
`ydSeries isTypeA3 * ((1 - X) ^ 2 * (1 - X ^ 2)) = X ^ 6 * (1 + X) - X ^ 8`. -/
theorem ydSeries_isTypeA3_mul_denom :
    ydSeries isTypeA3 * ((1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 2)) =
      PowerSeries.X ^ 6 * (1 + PowerSeries.X) - PowerSeries.X ^ 8 := by
  rw [ydSeries_isTypeA3_eq]
  calc (PowerSeries.X ^ 6 * (seriesG1 * seriesA3Inner)) *
        ((1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 2))
      = PowerSeries.X ^ 6 * (((1 - PowerSeries.X) * seriesG1) *
          (seriesA3Inner * ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2)))) := by ring
    _ = PowerSeries.X ^ 6 * (1 + PowerSeries.X) - PowerSeries.X ^ 8 := by
        rw [one_sub_X_mul_seriesG1, seriesA3Inner_mul_denom]; ring

private lemma isTypeA3_and_transpose_iff (μ : YoungDiagram) :
    isTypeA3 μ ∧ isTypeA3 μ.transpose ↔
      durfeeTriangle μ = 3 ∧ μ.rowLen 1 = 2 ∧ μ.rowLen 2 = 1 := by
  constructor
  · rintro ⟨hA, hAc⟩
    obtain ⟨hd, hr2⟩ := isTypeA3_iff.mp hA; obtain ⟨_, hc2⟩ := isTypeA3_iff.mp hAc
    rw [YoungDiagram.rowLen_transpose] at hc2
    have hr1_ge := le_durfeeTriangle_iff_forall_rowLen.mp (by rw [hd]) 1 (by decide)
    have hr1_le : μ.rowLen 1 ≤ 2 := by
      by_contra! hgt
      have := YoungDiagram.mem_iff_lt_colLen.mp
        (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega : 2 < μ.rowLen 1)); omega
    exact ⟨hd, by omega, hr2⟩
  · rintro ⟨hd, hr1, hr2⟩
    have hr0 := le_durfeeTriangle_iff_forall_rowLen.mp (by rw [hd]) 0 (by decide)
    have hc2_ge := YoungDiagram.mem_iff_lt_colLen.mp
      (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega : 2 < μ.rowLen 0))
    have hc2_le : μ.colLen 2 ≤ 1 := by
      by_contra! hgt
      have := YoungDiagram.mem_iff_lt_rowLen.mp
        (YoungDiagram.mem_iff_lt_colLen.mpr (by omega : 1 < μ.colLen 2)); omega
    exact ⟨isTypeA3_iff.mpr ⟨hd, hr2⟩, isTypeA3_iff.mpr
      ⟨by rw [durfeeTriangle_transpose, hd], by rw [YoungDiagram.rowLen_transpose]; omega⟩⟩

/-- Generating series of partitions that are both Type A and conjugate-Type A (with `ℓ = 0`
and `m, s ≥ 0`):
`ydSeries (fun μ ↦ isTypeA3 μ ∧ isTypeA3 μ.transpose) * (1 - X) ^ 2 = X ^ 6`. -/
theorem ydSeries_isTypeA3_and_transpose_mul_denom :
    ydSeries (fun μ ↦ isTypeA3 μ ∧ isTypeA3 μ.transpose) * (1 - PowerSeries.X) ^ 2 =
      PowerSeries.X ^ 6 := by
  have heq : ydSeries (fun μ ↦ isTypeA3 μ ∧ isTypeA3 μ.transpose) =
      PowerSeries.X ^ 6 * (seriesG1 * seriesG1) := by
    ext n; rw [coeff_ydSeries, coeff_X_pow_mul]
    by_cases hn6 : 6 ≤ n
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn6 h), PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have hs : ∑ x ∈ Finset.range (n - 6 + 1),
          seriesG1.coeff (x, n - 6 - x).1 * seriesG1.coeff (x, n - 6 - x).2 =
          ((n - 6 + 1 : ℕ) : ℤ) := by
        dsimp only; simp_rw [seriesG1, coeff_stepSum_one_const_one, mul_one]
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [hs, ← Finset.card_range (n - 6 + 1)]; congr 1
      refine Finset.card_bij'
        (fun p _ ↦ (YoungDiagram.ofPartition p).rowLen 0 - 3)
        (fun m hm ↦
          have hm' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          let w := [3 + m, 2] ++ List.replicate (1 + (n - 6 - m)) 1
          mkPartitionOfRowLens w (sortedGE_pair_replicate_one (by omega) (by decide))
            (pos_pair_replicate_one (by omega) (by decide)) (by simp [w]; omega))
        (fun p hp ↦ by
          obtain ⟨hmem, _, _⟩ := typeA3_rowLens ((Finset.mem_filter.mp hp).2.1)
          have hsum2 := (Finset.mem_filter.mp hmem).2.2; dsimp only at hsum2
          exact Finset.mem_range.mpr (by omega))
        (fun m _ ↦ by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, (isTypeA3_and_transpose_iff _).mpr ?_⟩
          dsimp only
          refine ⟨durfeeTriangle_eq_three_of_rowLen ?_ ?_ ?_ (Or.inl ?_), ?_, ?_⟩ <;>
            rw [rowLen_mkPartitionOfRowLens] <;> simp)
        (fun p hp ↦ by
          symm; rw [eq_mkPartitionOfRowLens_iff]
          obtain ⟨_, hrl, hsum⟩ := typeA3_rowLens ((Finset.mem_filter.mp hp).2.1)
          have hd := (isTypeA3_and_transpose_iff _).mp (Finset.mem_filter.mp hp).2
          have hl0 : (YoungDiagram.ofPartition p).rowLen 1 - 2 = 0 := by rw [hd.2.1]
          rw [hl0, add_zero] at hsum; rw [hd.2.1] at hrl
          rw [hrl, show n - 6 - ((YoungDiagram.ofPartition p).rowLen 0 - 3) =
            (YoungDiagram.ofPartition p).colLen 0 - 3 by omega])
        (fun m _ ↦ by dsimp only; rw [rowLen_mkPartitionOfRowLens]; simp)
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn6)]
      have hempty : ((Finset.univ : Finset (Nat.Partition n)).filter fun p ↦
          isTypeA3 (YoungDiagram.ofPartition p) ∧
            isTypeA3 (YoungDiagram.ofPartition p).transpose) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro p _ hp
        have htri := triNum_partDurfeeTriangle_le p
        rw [partDurfeeTriangle_def, (isTypeA3_iff.mp hp.1).1] at htri
        simp [triNum_def] at htri; omega
      simp [hempty]
  rw [heq]
  calc (PowerSeries.X ^ 6 * (seriesG1 * seriesG1)) * (1 - PowerSeries.X) ^ 2
      = PowerSeries.X ^ 6 * (((1 - PowerSeries.X) * seriesG1) *
          ((1 - PowerSeries.X) * seriesG1)) := by ring
    _ = PowerSeries.X ^ 6 := by rw [one_sub_X_mul_seriesG1, mul_one, mul_one]

/-! ### Type B generating series (`\eqref{R3TB}`) and self-overlap -/

private noncomputable def b3Term (l : ℕ) : PowerSeries ℤ :=
  if l = 0 then 0 else
    ∑ s ∈ Finset.range (l + 2), PowerSeries.X ^ s * if s = 0 then 0 else (1 : PowerSeries ℤ)

private noncomputable def seriesB3Inner : PowerSeries ℤ :=
  stepSum 1 fun m ↦ ∑ l ∈ Finset.range (m + 2), PowerSeries.X ^ l * b3Term l

private lemma seriesB3Inner_mul_denom :
    seriesB3Inner * ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3)) =
      PowerSeries.X ^ 2 + PowerSeries.X ^ 3 - PowerSeries.X ^ 5 := by
  have hb0 : b3Term 0 = 0 := by simp [b3Term]
  have hb1 : b3Term 1 = PowerSeries.X + PowerSeries.X ^ 2 := by
    simp [b3Term, Finset.sum_range_succ]
  have h1 : (1 - PowerSeries.X) * seriesB3Inner = (PowerSeries.X ^ 2 + PowerSeries.X ^ 3) +
      PowerSeries.X ^ 3 * stepSum 2 (fun m ↦ b3Term (m + 2)) := by
    have h := one_sub_X_pow_mul_stepSum_sum_range (by decide : 1 ≤ 1) 2 b3Term
    rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, one_mul, hb0, zero_add,
      pow_one, hb1, mul_add, ← pow_two,
      show PowerSeries.X * PowerSeries.X ^ 2 = PowerSeries.X ^ 3 by ring] at h
    simpa [seriesB3Inner] using h
  have h2 : (1 - PowerSeries.X ^ 2) * stepSum 2 (fun m ↦ b3Term (m + 2)) =
      (PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 3) +
        PowerSeries.X ^ 6 * stepSum 3 (fun _ ↦ (1 : PowerSeries ℤ)) := by
    have hs : stepSum 2 (fun m ↦ b3Term (m + 2)) = stepSum 2 fun m ↦ ∑ s ∈ Finset.range (m + 4),
        PowerSeries.X ^ s * if s = 0 then 0 else (1 : PowerSeries ℤ) := by simp [b3Term]
    rw [hs]
    have h := one_sub_X_pow_mul_stepSum_sum_range (by decide : 1 ≤ 2) 4
      (fun s ↦ if s = 0 then 0 else (1 : PowerSeries ℤ))
    have hsum : (∑ s ∈ Finset.range 4, PowerSeries.X ^ s *
        if s = 0 then 0 else (1 : PowerSeries ℤ)) =
        PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 3 := by simp [Finset.sum_range_succ]
    have htail : (fun m : ℕ ↦ if m + 4 = 0 then 0 else (1 : PowerSeries ℤ)) = fun _ ↦ 1 := by
      funext m; simp
    rw [hsum, htail] at h; exact h
  have h3 : (1 - PowerSeries.X ^ 3) * stepSum 3 (fun _ ↦ (1 : PowerSeries ℤ)) = 1 :=
    one_sub_X_pow_mul_stepSum_const (by decide : 1 ≤ 3) (1 : PowerSeries ℤ)
  calc seriesB3Inner * ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3))
      = (1 - PowerSeries.X ^ 3) * ((1 - PowerSeries.X ^ 2) *
          ((1 - PowerSeries.X) * seriesB3Inner)) := by ring
    _ = (1 - PowerSeries.X ^ 3) * ((1 - PowerSeries.X ^ 2) *
          (PowerSeries.X ^ 2 + PowerSeries.X ^ 3)) + (1 - PowerSeries.X ^ 3) * PowerSeries.X ^ 3 *
            ((1 - PowerSeries.X ^ 2) * stepSum 2 (fun m ↦ b3Term (m + 2))) := by rw [h1]; ring
    _ = (1 - PowerSeries.X ^ 3) * ((1 - PowerSeries.X ^ 2) *
          (PowerSeries.X ^ 2 + PowerSeries.X ^ 3)) + (1 - PowerSeries.X ^ 3) * PowerSeries.X ^ 3 *
            (PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 3) +
          PowerSeries.X ^ 9 * ((1 - PowerSeries.X ^ 3) * stepSum 3 (fun _ ↦ 1)) := by
        rw [h2]; ring
    _ = PowerSeries.X ^ 2 + PowerSeries.X ^ 3 - PowerSeries.X ^ 5 := by rw [h3]; ring

private lemma coeff_seriesB3Inner (r : ℕ) :
    seriesB3Inner.coeff r =
      ∑ m ∈ Finset.range (r + 1), ∑ l ∈ Finset.range (m + 2), ∑ s ∈ Finset.range (l + 2),
        if 1 ≤ l ∧ 1 ≤ s ∧ m + l + s = r then (1 : ℤ) else 0 := by
  rw [seriesB3Inner, coeff_stepSum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmr := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm); simp only [one_mul]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmr h), coeff_sum_range_X_pow_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hlm : l ≤ r - m
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlm h)]
    rcases Nat.eq_zero_or_pos l with rfl | hlpos
    · simp [b3Term]
    · simp only [b3Term, show l ≠ 0 by omega, ↓reduceIte, coeff_sum_range_X_pow_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hsl : s ≤ r - m - l
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsl h)]
        rcases Nat.eq_zero_or_pos s with rfl | hspos
        · simp
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), PowerSeries.coeff_one]
          split_ifs <;> omega
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hsl), ite_eq_right_iff.mpr (fun h ↦ by omega)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlm)]
    exact (Finset.sum_eq_zero fun s _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega).symm

private def typeB3Set (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
    fun x ↦ 1 ≤ x.2.1 ∧ x.2.1 ≤ x.1 + 1 ∧ 1 ≤ x.2.2 ∧ x.2.2 ≤ x.2.1 + 1 ∧
      6 + x.1 + x.2.1 + x.2.2 = n

private lemma typeB3_rowLens {n : ℕ} {p : Nat.Partition n}
    (hp : isTypeB3 (YoungDiagram.ofPartition p)) :
    ((YoungDiagram.ofPartition p).rowLen 0 - 3,
      (YoungDiagram.ofPartition p).rowLen 1 - 2,
      (YoungDiagram.ofPartition p).rowLen 2 - 1) ∈ typeB3Set n ∧
      (YoungDiagram.ofPartition p).rowLens =
        [3 + ((YoungDiagram.ofPartition p).rowLen 0 - 3),
         2 + ((YoungDiagram.ofPartition p).rowLen 1 - 2),
         1 + ((YoungDiagram.ofPartition p).rowLen 2 - 1)] := by
  obtain ⟨hd, hr1, hr2, hr3⟩ := isTypeB3_iff.mp hp
  have hr0 := le_durfeeTriangle_iff_forall_rowLen.mp (by rw [hd]) 0 (by decide)
  have hanti10 := (YoungDiagram.ofPartition p).rowLen_anti 0 1 (by decide)
  have hanti21 := (YoungDiagram.ofPartition p).rowLen_anti 1 2 (by decide)
  have hcol0 : (YoungDiagram.ofPartition p).colLen 0 = 3 := colLen_zero_eq_of_rowLen
    (fun i hi ↦ by rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> omega) hr3
  have hrl : (YoungDiagram.ofPartition p).rowLens =
      [3 + ((YoungDiagram.ofPartition p).rowLen 0 - 3),
       2 + ((YoungDiagram.ofPartition p).rowLen 1 - 2),
       1 + ((YoungDiagram.ofPartition p).rowLen 2 - 1)] := by
    refine rowLens_eq_of_forall_rowLen (by simp [hcol0]) fun i hi ↦ ?_
    simp only [List.length_cons, List.length_nil] at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · simp only [List.getElem_cons_zero]; omega
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero]; omega
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero]; omega
  have hsum : 6 + ((YoungDiagram.ofPartition p).rowLen 0 - 3) +
      ((YoungDiagram.ofPartition p).rowLen 1 - 2) +
      ((YoungDiagram.ofPartition p).rowLen 2 - 1) = n := by
    have hs : (YoungDiagram.ofPartition p).rowLens.sum = n := by
      rw [YoungDiagram.sum_rowLens_eq_card, YoungDiagram.card_ofPartition]
    rw [hrl] at hs; simp only [List.sum_cons, List.sum_nil] at hs; omega
  refine ⟨?_, hrl⟩
  simp only [typeB3Set, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨⟨by omega, by omega, by omega⟩, by omega, by omega, by omega, by omega, hsum⟩

private lemma isTypeB3_mkPartition {n m l s : ℕ}
    (hl1 : 1 ≤ l) (hlm : l ≤ m + 1) (hs1 : 1 ≤ s) (hsl : s ≤ l + 1)
    (hsum : ([3 + m, 2 + l, 1 + s] : List ℕ).sum = n) :
    isTypeB3 (YoungDiagram.ofPartition (mkPartitionOfRowLens [3 + m, 2 + l, 1 + s]
      (List.sortedGE_iff_pairwise.mpr (by simp; omega))
      (fun y hy ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl <;> omega) hsum)) := by
  set p := mkPartitionOfRowLens [3 + m, 2 + l, 1 + s]
    (List.sortedGE_iff_pairwise.mpr (by simp; omega))
    (fun y hy ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl <;> omega) hsum
  have h0 : (YoungDiagram.ofPartition p).rowLen 0 = 3 + m := by
    rw [rowLen_mkPartitionOfRowLens]; simp
  have h1 : (YoungDiagram.ofPartition p).rowLen 1 = 2 + l := by
    rw [rowLen_mkPartitionOfRowLens]; simp
  have h2 : (YoungDiagram.ofPartition p).rowLen 2 = 1 + s := by
    rw [rowLen_mkPartitionOfRowLens]; simp
  have h3 : (YoungDiagram.ofPartition p).rowLen 3 = 0 := by
    rw [rowLen_mkPartitionOfRowLens]; simp
  exact isTypeB3_iff.mpr ⟨durfeeTriangle_eq_three_of_rowLen
    (by omega) (by omega) (by omega) (Or.inr h3), by omega, by omega, h3⟩

private lemma ydSeries_isTypeB3_eq :
    ydSeries isTypeB3 = PowerSeries.X ^ 6 * seriesB3Inner := by
  ext n; rw [coeff_ydSeries, coeff_X_pow_mul]
  have hcard_eq : #((Finset.univ : Finset (Nat.Partition n)).filter
      fun p ↦ isTypeB3 (YoungDiagram.ofPartition p)) = (typeB3Set n).card := by
    refine Finset.card_bij'
      (fun p _ ↦ ((YoungDiagram.ofPartition p).rowLen 0 - 3,
        (YoungDiagram.ofPartition p).rowLen 1 - 2, (YoungDiagram.ofPartition p).rowLen 2 - 1))
      (fun x hx ↦
        have hx' := (Finset.mem_filter.mp hx).2
        let w : List ℕ := [3 + x.1, 2 + x.2.1, 1 + x.2.2]
        have hw : w.SortedGE := List.sortedGE_iff_pairwise.mpr (by simp [w]; omega)
        have hpos : ∀ y ∈ w, 0 < y := fun y hy ↦ by
          simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl <;> omega
        mkPartitionOfRowLens w hw hpos (by simp [w]; omega))
      (fun p hp ↦ (typeB3_rowLens (Finset.mem_filter.mp hp).2).1)
      (fun x hx ↦ by
        have hx' := (Finset.mem_filter.mp hx).2
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _,
          isTypeB3_mkPartition hx'.1 hx'.2.1 hx'.2.2.1 hx'.2.2.2.1 (by simp; omega)⟩)
      (fun p hp ↦ by
        symm; rw [eq_mkPartitionOfRowLens_iff]
        exact (typeB3_rowLens (Finset.mem_filter.mp hp).2).2)
      (fun x _ ↦ by ext <;> dsimp only <;> rw [rowLen_mkPartitionOfRowLens] <;> simp)
  rw [hcard_eq]
  by_cases hn6 : 6 ≤ n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn6 h), coeff_seriesB3Inner]; set r := n - 6
    rw [typeB3Set, Finset.card_filter, Nat.cast_sum, Finset.sum_product]
    simp_rw [Finset.sum_product]; push_cast
    rw [← Finset.sum_subset (Finset.range_subset_range.mpr (by omega : r + 1 ≤ n + 1))]
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmr := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [← Finset.sum_subset (Finset.range_subset_range.mpr (by omega : m + 2 ≤ n + 1))]
      · refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hlm := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        rw [← Finset.sum_subset (Finset.range_subset_range.mpr (by omega : l + 2 ≤ n + 1))]
        · refine Finset.sum_congr rfl fun s hs ↦ ?_
          have hsl := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs); split_ifs <;> omega
        · intro s hs hnot; rw [Finset.mem_range] at hs hnot
          exact ite_eq_right_iff.mpr fun h ↦ by omega
      · intro l hl hnot; rw [Finset.mem_range] at hl hnot
        exact Finset.sum_eq_zero fun s _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
    · intro m hm hnot; rw [Finset.mem_range] at hm hnot
      exact Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun s _ ↦
        ite_eq_right_iff.mpr fun h ↦ by omega
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn6)]
    have hempty : typeB3Set n = ∅ := Finset.filter_eq_empty_iff.mpr fun x _ h ↦ by omega
    simp [hempty]

/-- Generating series of Type B partitions with triangular Durfee parameter `3`:
`ydSeries isTypeB3 * ((1 - X) * (1 - X ^ 2) * (1 - X ^ 3)) = X ^ 8 + X ^ 9 - X ^ 11`. -/
theorem ydSeries_isTypeB3_mul_denom :
    ydSeries isTypeB3 * ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) *
        (1 - PowerSeries.X ^ 3)) =
      PowerSeries.X ^ 8 + PowerSeries.X ^ 9 - PowerSeries.X ^ 11 := by
  rw [ydSeries_isTypeB3_eq, mul_assoc, seriesB3Inner_mul_denom]; ring

private lemma isTypeB3_and_transpose_iff (μ : YoungDiagram) :
    isTypeB3 μ ∧ isTypeB3 μ.transpose ↔ μ.rowLens = [3, 3, 2] ∨ μ.rowLens = [3, 3, 3] := by
  constructor
  · rintro ⟨hB, hBc⟩
    obtain ⟨hd, hr1, hr2, hr3⟩ := isTypeB3_iff.mp hB
    obtain ⟨_, _, _, hc3⟩ := isTypeB3_iff.mp hBc; rw [YoungDiagram.rowLen_transpose] at hc3
    have hr0_ge := le_durfeeTriangle_iff_forall_rowLen.mp (by rw [hd]) 0 (by decide)
    have hr0_le : μ.rowLen 0 ≤ 3 := by
      by_contra! hgt
      have := YoungDiagram.mem_iff_lt_colLen.mp
        (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega : 3 < μ.rowLen 0)); omega
    have hanti10 := μ.rowLen_anti 0 1 (by decide); have hanti21 := μ.rowLen_anti 1 2 (by decide)
    have hcol0 : μ.colLen 0 = 3 := colLen_zero_eq_of_rowLen
      (fun i hi ↦ by rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> omega) hr3
    rcases (by omega : μ.rowLen 2 = 2 ∨ μ.rowLen 2 = 3) with hr2_eq | hr2_eq
    · left; refine rowLens_eq_of_forall_rowLen (by simp [hcol0]) fun i hi ↦ ?_
      simp only [List.length_cons, List.length_nil] at hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> simp [*] <;> omega
    · right; refine rowLens_eq_of_forall_rowLen (by simp [hcol0]) fun i hi ↦ ?_
      simp only [List.length_cons, List.length_nil] at hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> simp [*] <;> omega
  · have hstep : ∀ (w : List ℕ), w = [3, 3, 2] ∨ w = [3, 3, 3] →
        μ.rowLens = w → isTypeB3 μ ∧ isTypeB3 μ.transpose := fun w hw hrl ↦ by
      have hr : ∀ i : ℕ, μ.rowLen i = w.getD i 0 := fun i ↦ by
        rw [← YoungDiagram.getD_rowLens, hrl]
      have h0 : μ.rowLen 0 = 3 := by rw [hr]; rcases hw with rfl | rfl <;> rfl
      have h1 : μ.rowLen 1 = 3 := by rw [hr]; rcases hw with rfl | rfl <;> rfl
      have h2 : 2 ≤ μ.rowLen 2 := by rw [hr]; rcases hw with rfl | rfl <;> decide
      have h3 : μ.rowLen 3 = 0 := by rw [hr]; rcases hw with rfl | rfl <;> rfl
      have hd := durfeeTriangle_eq_three_of_rowLen (by omega) (by omega) (by omega) (Or.inr h3)
      have hc1 : 3 ≤ μ.colLen 1 := YoungDiagram.mem_iff_lt_colLen.mp
        (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega : 1 < μ.rowLen 2))
      have hc2 : 2 ≤ μ.colLen 2 := YoungDiagram.mem_iff_lt_colLen.mp
        (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega : 2 < μ.rowLen 1))
      have hc3 : μ.colLen 3 = 0 := by
        by_contra! hpos
        have := YoungDiagram.mem_iff_lt_rowLen.mp
          (YoungDiagram.mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero hpos)); omega
      refine ⟨isTypeB3_iff.mpr ⟨hd, by omega, h2, h3⟩, isTypeB3_iff.mpr ?_⟩
      simp only [durfeeTriangle_transpose, YoungDiagram.rowLen_transpose]
      exact ⟨hd, hc1, hc2, hc3⟩
    rintro (hrl | hrl) <;> [exact hstep [3, 3, 2] (Or.inl rfl) hrl;
      exact hstep [3, 3, 3] (Or.inr rfl) hrl]

/-- Generating series of partitions that are both Type B and Type B$^c$: only `(3, 3, 2)` and
`(3, 3, 3)` satisfy both conditions, giving `X ^ 8 + X ^ 9`. -/
theorem ydSeries_isTypeB3_and_transpose :
    ydSeries (fun μ ↦ isTypeB3 μ ∧ isTypeB3 μ.transpose) =
      PowerSeries.X ^ 8 + PowerSeries.X ^ 9 := by
  ext n; rw [coeff_ydSeries, map_add, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
  have hmem := fun p : Nat.Partition n ↦ isTypeB3_and_transpose_iff (YoungDiagram.ofPartition p)
  have hcard1 : ∀ {m : ℕ} (w : List ℕ) (hw : w.SortedGE) (hp : ∀ x ∈ w, 0 < x)
      (hs : w.sum = m)
      (honly : ∀ p : Nat.Partition m,
        isTypeB3 (YoungDiagram.ofPartition p) ∧ isTypeB3 (YoungDiagram.ofPartition p).transpose ↔
        (YoungDiagram.ofPartition p).rowLens = w),
      #((Finset.univ : Finset (Nat.Partition m)).filter fun p ↦
        isTypeB3 (YoungDiagram.ofPartition p) ∧ isTypeB3 (YoungDiagram.ofPartition p).transpose) =
          1 := by
    intro m w hw hp hs honly
    let pm := mkPartitionOfRowLens w hw hp hs
    have hset : ((Finset.univ : Finset (Nat.Partition m)).filter fun p ↦
        isTypeB3 (YoungDiagram.ofPartition p) ∧
          isTypeB3 (YoungDiagram.ofPartition p).transpose) = {pm} := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, honly]
      rw [Finset.mem_singleton, eq_mkPartitionOfRowLens_iff]
    rw [hset, Finset.card_singleton]
  by_cases hn8 : n = 8
  · subst hn8
    rw [hcard1 (m := 8) [3, 3, 2] (List.sortedGE_iff_pairwise.mpr (by decide)) (by decide) rfl
      fun p ↦ (hmem p).trans ⟨fun h ↦ h.elim id fun h9 ↦ by
        have hs : (YoungDiagram.ofPartition p).rowLens.sum = 8 := by
          rw [YoungDiagram.sum_rowLens_eq_card, YoungDiagram.card_ofPartition]
        rw [h9] at hs; simp at hs, Or.inl⟩]; simp
  · by_cases hn9 : n = 9
    · subst hn9
      rw [hcard1 (m := 9) [3, 3, 3] (List.sortedGE_iff_pairwise.mpr (by decide)) (by decide) rfl
        fun p ↦ (hmem p).trans ⟨fun h ↦ h.elim (fun h8 ↦ by
          have hs : (YoungDiagram.ofPartition p).rowLens.sum = 9 := by
            rw [YoungDiagram.sum_rowLens_eq_card, YoungDiagram.card_ofPartition]
          rw [h8] at hs; simp at hs) id, Or.inr⟩]; simp
    · have hset : ((Finset.univ : Finset (Nat.Partition n)).filter fun p ↦
          isTypeB3 (YoungDiagram.ofPartition p) ∧
            isTypeB3 (YoungDiagram.ofPartition p).transpose) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro p _ hp
        have hsum : (YoungDiagram.ofPartition p).rowLens.sum = n := by
          rw [YoungDiagram.sum_rowLens_eq_card, YoungDiagram.card_ofPartition]
        rcases (hmem p).mp hp with h | h <;> rw [h] at hsum <;> simp at hsum <;> omega
      rw [hset, Finset.card_empty]; simp [hn8, hn9]

/-! ### Combined formal identity, Theorem `\ref{F3T}`, and Corollary `\ref{R3RecCor}` -/

private lemma one_add_X_mul_cancel {f g : PowerSeries ℤ}
    (h : (1 + PowerSeries.X) * f = (1 + PowerSeries.X) * g) : f = g := by
  have hzero : ∀ n : ℕ, (f - g).coeff n = 0 := fun n ↦ by
    induction n with
    | zero =>
      have hc := congrArg PowerSeries.constantCoeff h
      simp only [map_mul, map_add, map_one, PowerSeries.constantCoeff_X, add_zero, one_mul,
        ← PowerSeries.coeff_zero_eq_constantCoeff] at hc
      rw [map_sub]; omega
    | succ n ih =>
      have hc := congrArg (PowerSeries.coeff (n + 1)) h
      simp only [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul] at hc
      rw [map_sub] at ih ⊢; omega
  ext n; have := hzero n; rw [map_sub] at this; omega

/-- Formal rational-function identity for $\mathscr{F}_3$ in $\mathbb{Z}\llbracket X \rrbracket$:
`rookPartSeries ℤ 3 * ((1 - X) ^ 3 * (1 + X + X ^ 2)) =
X ^ 6 * (1 + 2 * X + X ^ 2 + 2 * X ^ 3 - X ^ 4 - X ^ 6 - X ^ 7 + X ^ 8)`. -/
theorem rookPartSeries_three_mul_denom :
    rookPartSeries ℤ 3 * ((1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X + PowerSeries.X ^ 2)) =
      PowerSeries.X ^ 6 * (1 + 2 * PowerSeries.X + PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 -
        PowerSeries.X ^ 4 - PowerSeries.X ^ 6 - PowerSeries.X ^ 7 + PowerSeries.X ^ 8) := by
  have hsplit : rookPartSeries ℤ 3 =
      (2 * ydSeries isTypeA3 - ydSeries (fun μ ↦ isTypeA3 μ ∧ isTypeA3 μ.transpose)) +
        (2 * ydSeries isTypeB3 - ydSeries (fun μ ↦ isTypeB3 μ ∧ isTypeB3 μ.transpose)) := by
    rw [rookPartSeries_eq_ydSeries (by decide : 1 ≤ 3)]
    have hcongr := ydSeries_congr (P := fun μ ↦ durfeeTriangle μ = 3)
      (Q := fun μ ↦ (isTypeA3 μ ∨ isTypeA3 μ.transpose) ∨ (isTypeB3 μ ∨ isTypeB3 μ.transpose))
      fun μ ↦ by rw [durfeeTriangle_eq_three_iff, or_assoc]
    rw [hcongr, ydSeries_or_of_disjoint not_typeA3_and_typeB3,
      ydSeries_or isTypeA3 (fun μ ↦ isTypeA3 μ.transpose),
      ydSeries_or isTypeB3 (fun μ ↦ isTypeB3 μ.transpose),
      ydSeries_transpose isTypeA3, ydSeries_transpose isTypeB3, two_mul, two_mul]
  refine one_add_X_mul_cancel ?_; rw [hsplit]
  have hA : ydSeries isTypeA3 * ((1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X)) =
      PowerSeries.X ^ 6 * (1 + PowerSeries.X) - PowerSeries.X ^ 8 := by
    calc ydSeries isTypeA3 * ((1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X))
        = ydSeries isTypeA3 * ((1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 2)) := by ring
      _ = PowerSeries.X ^ 6 * (1 + PowerSeries.X) - PowerSeries.X ^ 8 :=
        ydSeries_isTypeA3_mul_denom
  have hB : ydSeries isTypeB3 * ((1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X) *
        (1 + PowerSeries.X + PowerSeries.X ^ 2)) =
      PowerSeries.X ^ 8 + PowerSeries.X ^ 9 - PowerSeries.X ^ 11 := by
    calc ydSeries isTypeB3 * ((1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X) *
          (1 + PowerSeries.X + PowerSeries.X ^ 2))
        = ydSeries isTypeB3 * ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) *
            (1 - PowerSeries.X ^ 3)) := by ring
      _ = PowerSeries.X ^ 8 + PowerSeries.X ^ 9 - PowerSeries.X ^ 11 :=
        ydSeries_isTypeB3_mul_denom
  calc (1 + PowerSeries.X) * (((2 * ydSeries isTypeA3 -
          ydSeries (fun μ ↦ isTypeA3 μ ∧ isTypeA3 μ.transpose)) +
        (2 * ydSeries isTypeB3 - ydSeries (fun μ ↦ isTypeB3 μ ∧ isTypeB3 μ.transpose))) *
        ((1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X + PowerSeries.X ^ 2)))
      = 2 * (ydSeries isTypeA3 * ((1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X))) *
          (1 + PowerSeries.X + PowerSeries.X ^ 2) -
        (ydSeries (fun μ ↦ isTypeA3 μ ∧ isTypeA3 μ.transpose) * (1 - PowerSeries.X) ^ 2) *
          ((1 - PowerSeries.X) * (1 + PowerSeries.X) * (1 + PowerSeries.X + PowerSeries.X ^ 2)) +
        2 * (ydSeries isTypeB3 * ((1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X) *
          (1 + PowerSeries.X + PowerSeries.X ^ 2))) -
        ydSeries (fun μ ↦ isTypeB3 μ ∧ isTypeB3 μ.transpose) *
          ((1 + PowerSeries.X) * (1 - PowerSeries.X) ^ 3 *
            (1 + PowerSeries.X + PowerSeries.X ^ 2)) := by ring
    _ = (1 + PowerSeries.X) * (PowerSeries.X ^ 6 * (1 + 2 * PowerSeries.X +
          PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 - PowerSeries.X ^ 4 -
          PowerSeries.X ^ 6 - PowerSeries.X ^ 7 + PowerSeries.X ^ 8)) := by
        rw [hA, ydSeries_isTypeA3_and_transpose_mul_denom, hB, ydSeries_isTypeB3_and_transpose]
        ring

/-- Vanishing below `t_3 = 6`: `rookPartCount 3 n = 0` for `n < 6`. -/
theorem rookPartCount_three_lt_six {n : ℕ} (hn : n < 6) : rookPartCount 3 n = 0 :=
  rookPartCount_eq_zero_of_lt_triNum (by simpa [triNum_def] using hn)

private noncomputable def polyDen3 : Polynomial ℤ :=
  (1 - Polynomial.X) ^ 3 * (1 + Polynomial.X + Polynomial.X ^ 2)

private noncomputable def polyNum3 : Polynomial ℤ :=
  Polynomial.X ^ 6 * (1 + 2 * Polynomial.X + Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 -
    Polynomial.X ^ 4 - Polynomial.X ^ 6 - Polynomial.X ^ 7 + Polynomial.X ^ 8)

private lemma polyDen3_dvd_prod :
    ∃ (ms : List ℕ) (R : Polynomial ℤ),
      (∀ m ∈ ms, 1 ≤ m) ∧ polyDen3 * R = (ms.map fun m ↦ 1 - Polynomial.X ^ m).prod := by
  refine ⟨[1, 1, 3], 1, by decide, ?_⟩
  simp only [polyDen3, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    pow_one]; ring

private lemma rookPartSeries_three_mul_poly :
    rookPartSeries ℤ 3 * polyDen3.toPowerSeries = polyNum3.toPowerSeries := by
  have hD : polyDen3.toPowerSeries =
      (1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X + PowerSeries.X ^ 2) := by
    simp only [polyDen3, ← Polynomial.coeToPowerSeries.ringHom_apply, map_mul, map_pow, map_sub,
      map_add, map_one]
    simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  have hN : polyNum3.toPowerSeries =
      PowerSeries.X ^ 6 * (1 + 2 * PowerSeries.X + PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 -
        PowerSeries.X ^ 4 - PowerSeries.X ^ 6 - PowerSeries.X ^ 7 + PowerSeries.X ^ 8) := by
    simp only [polyNum3, ← Polynomial.coeToPowerSeries.ringHom_apply, map_mul, map_pow, map_add,
      map_sub, map_one, map_ofNat]
    simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  rw [hD, hN]; exact rookPartSeries_three_mul_denom

private lemma polyDen3_eval₂_ne_zero {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    polyDen3.eval₂ (Int.castRingHom 𝕜) q ≠ 0 := by
  simp only [polyDen3, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_sub,
    Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_X]
  have h1 : 1 - q ≠ 0 := by simpa using one_sub_pow_ne_zero_of_norm_lt_one hq le_rfl
  exact mul_ne_zero (pow_ne_zero 3 h1) (one_add_add_sq_ne_zero_of_norm_lt_one hq)

/-- Summability of $\sum_{n=0}^{\infty} R_3(n) q^n$ on $\lVert q \rVert < 1$ over any complete
normed field `𝕜`. -/
theorem summable_rookPartCount_three_mul_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (rookPartCount 3 n : 𝕜) * q ^ n := by
  simpa [coeff_rookPartSeries_of_one_le ℤ (by decide : 1 ≤ 3)] using
    summable_coeff_mul_pow_of_mul_poly rookPartSeries_three_mul_poly polyDen3_dvd_prod hq

/-- Summability of $\sum_{n=0}^{\infty} R_3(n+1) q^{n+1}$ on $\lVert q \rVert < 1$ over any
complete normed field `𝕜`. -/
theorem summable_rookPartCount_three_succ_mul_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (rookPartCount 3 (n + 1) : 𝕜) * q ^ (n + 1) :=
  (summable_nat_add_iff (f := fun n : ℕ ↦ (rookPartCount 3 n : 𝕜) * q ^ n) 1).mpr
    (summable_rookPartCount_three_mul_pow hq)

/-- Zero-indexed rational generating function for `rookPartCount 3`: for $\lVert q \rVert < 1$ in a
complete normed field `𝕜`,
$\sum_{n=0}^{\infty} R_3(n) q^n =
\frac{q^6 (1 + 2q + q^2 + 2q^3 - q^4 - q^6 - q^7 + q^8)}{(1 - q)^3 (1 + q + q^2)}$. -/
theorem tsum_rookPartCount_three_nat_eq {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (rookPartCount 3 n : 𝕜) * q ^ n) =
      q ^ 6 * (1 + 2 * q + q ^ 2 + 2 * q ^ 3 - q ^ 4 - q ^ 6 - q ^ 7 + q ^ 8) /
        ((1 - q) ^ 3 * (1 + q + q ^ 2)) := by
  have h := tsum_coeff_eq_div_of_mul_poly rookPartSeries_three_mul_poly polyDen3_dvd_prod hq
    (polyDen3_eval₂_ne_zero hq)
  simpa [coeff_rookPartSeries_of_one_le ℤ (by decide : 1 ≤ 3), polyNum3, polyDen3,
    Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_sub,
    Polynomial.eval₂_one, Polynomial.eval₂_X, Polynomial.eval₂_ofNat] using h

/-- Rational generating function for `rookPartCount 3`: for $\lVert q \rVert < 1$ in a complete
normed field `𝕜`,
$\sum_{n=1}^{\infty} R_3(n) q^n =
\frac{q^6 (1 + 2q + q^2 + 2q^3 - q^4 - q^6 - q^7 + q^8)}{(1 - q)^3 (1 + q + q^2)}$. -/
theorem tsum_rookPartCount_three_eq {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (rookPartCount 3 (n + 1) : 𝕜) * q ^ (n + 1)) =
      q ^ 6 * (1 + 2 * q + q ^ 2 + 2 * q ^ 3 - q ^ 4 - q ^ 6 - q ^ 7 + q ^ 8) /
        ((1 - q) ^ 3 * (1 + q + q ^ 2)) := by
  have h := tsum_coeff_succ_eq_div_of_mul_poly (coeff_rookPartSeries_zero ℤ 3)
    rookPartSeries_three_mul_poly polyDen3_dvd_prod hq (polyDen3_eval₂_ne_zero hq)
  simpa [coeff_rookPartSeries_succ, polyNum3, polyDen3, Polynomial.eval₂_mul,
    Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_one,
    Polynomial.eval₂_X, Polynomial.eval₂_ofNat] using h

/-- Linear recurrence for max-rook `3` partitions: for `14 < n`,
`(rookPartCount 3 n : ℤ) = 2 * rookPartCount 3 (n - 1) - rookPartCount 3 (n - 2) +
rookPartCount 3 (n - 3) - 2 * rookPartCount 3 (n - 4) + rookPartCount 3 (n - 5)`. -/
theorem rookPartCount_three_rec {n : ℕ} (hn : 14 < n) :
    (rookPartCount 3 n : ℤ) =
      2 * rookPartCount 3 (n - 1) - rookPartCount 3 (n - 2) + rookPartCount 3 (n - 3) -
        2 * rookPartCount 3 (n - 4) + rookPartCount 3 (n - 5) := by
  let f : PowerSeries ℤ := rookPartSeries ℤ 3
  have h2 : (2 : ℤ⟦X⟧) = PowerSeries.C 2 := rfl
  have hlhs : f * ((1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X + PowerSeries.X ^ 2)) =
      f - PowerSeries.C 2 * (PowerSeries.X ^ 1 * f) + PowerSeries.X ^ 2 * f -
        PowerSeries.X ^ 3 * f + PowerSeries.C 2 * (PowerSeries.X ^ 4 * f) -
        PowerSeries.X ^ 5 * f := by rw [← h2]; ring
  have hrhs : (PowerSeries.X ^ 6 * (1 + 2 * PowerSeries.X + PowerSeries.X ^ 2 +
        2 * PowerSeries.X ^ 3 - PowerSeries.X ^ 4 - PowerSeries.X ^ 6 -
        PowerSeries.X ^ 7 + PowerSeries.X ^ 8) : ℤ⟦X⟧) =
      PowerSeries.X ^ 6 + PowerSeries.C 2 * PowerSeries.X ^ 7 + PowerSeries.X ^ 8 +
        PowerSeries.C 2 * PowerSeries.X ^ 9 - PowerSeries.X ^ 10 - PowerSeries.X ^ 12 -
        PowerSeries.X ^ 13 + PowerSeries.X ^ 14 := by rw [← h2]; ring
  have hcoeff := congrArg (PowerSeries.coeff n) rookPartSeries_three_mul_denom
  change (f * _).coeff n = _ at hcoeff; rw [hlhs, hrhs] at hcoeff
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_X_pow, show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega,
    show 4 ≤ n by omega, show 5 ≤ n by omega, ↓reduceIte,
    show n ≠ 6 by omega, show n ≠ 7 by omega, show n ≠ 8 by omega, show n ≠ 9 by omega,
    show n ≠ 10 by omega, show n ≠ 12 by omega, show n ≠ 13 by omega, show n ≠ 14 by omega]
    at hcoeff
  simp only [f, coeff_rookPartSeries_of_one_le ℤ (by decide : 1 ≤ 3)] at hcoeff; omega

end Papers.arxiv_2507_20260
