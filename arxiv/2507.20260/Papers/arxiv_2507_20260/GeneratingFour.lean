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
# Generating Function of $R_4(n)$ (`Theorem F4T`, `\eqref{ScrF4GF}`)

This module formalizes the classification of integer partitions of Durfee triangle size `4`
(Figure `R_4Pic`) and the rational generating function for $R_4(n)$ (`Theorem F4T`,
`\eqref{ScrF4GF}`) in N. Guru Sharan, "Rook decomposition of the Partition function"
(`arXiv:2507.20260v1`):

1. **Type classification (`Figure R_4Pic`)**: Young diagram predicates `isTypeA4`, `isTypeB4`, and
   `isTypeC4`, conjugate symmetry `isTypeB4_transpose`, full classification
   `durfeeTriangle_eq_four_iff`, and pairwise disjointness across `{A4, A4^c}`, `{B4}`, and
   `{C4, C4^c}`.
2. **Type and overlap generating series**: rational identities in `ℤ⟦X⟧` for `ydSeries isTypeA4`
   (`\eqref{F4TA}`), `ydSeries isTypeB4` (`\eqref{F4TB}`), `ydSeries isTypeC4` (`\eqref{F4TC}`),
   and the self-conjugate overlaps `A4 ∩ A4^c` and `C4 ∩ C4^c`.
3. **Theorem `F4T` (`\eqref{ScrF4GF}`)**: the formal identity `rookPartSeries_four_mul_denom` in
   `ℤ⟦X⟧`, vanishing `rookPartCount_four_lt_ten`, and absolute convergence on `‖q‖ < 1` over any
   complete normed field `𝕜` (`summable_rookPartCount_four_mul_pow`, `tsum_rookPartCount_four_eq`,
   and `tsum_rookPartCount_four_nat_eq`).

All declarations are proved from standard Lean axioms.

## Source correspondence

Source: `rook_paper_int_seq.tex` (`arXiv:2507.20260v1`):

- Section 3 (`Generating functions`, `\ref{SectionGF}`, L486–710): `Figure \ref{R_4Pic}`
  (`isTypeA4`, `isTypeB4`, `isTypeC4`), `\eqref{F4TA}`, `\eqref{F4TB}`, `\eqref{F4TC}`, and
  `Theorem \ref{F4T}` / `\eqref{ScrF4GF}`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_20260

open scoped Finset

/-! ### Type classification of Young diagrams with `durfeeTriangle μ = 4` (`Figure R_4Pic`) -/

/-- Type `A` Young diagrams with Durfee triangle of size `4`: `durfeeTriangle μ = 4` and
`μ.rowLen 3 = 1`. -/
def isTypeA4 (μ : YoungDiagram) : Prop :=
  durfeeTriangle μ = 4 ∧ μ.rowLen 3 = 1

/-- Definitional unfolding of `isTypeA4`. -/
theorem isTypeA4_def (μ : YoungDiagram) :
    isTypeA4 μ ↔ durfeeTriangle μ = 4 ∧ μ.rowLen 3 = 1 :=
  Iff.rfl

instance instDecidablePredIsTypeA4 : DecidablePred isTypeA4 := fun μ ↦
  inferInstanceAs (Decidable (durfeeTriangle μ = 4 ∧ μ.rowLen 3 = 1))

/-- Type `B` Young diagrams with Durfee triangle of size `4`: `durfeeTriangle μ = 4`,
`4 ≤ μ.rowLen 1`, `μ.rowLen 2 = 2`, and `2 ≤ μ.rowLen 3`. -/
def isTypeB4 (μ : YoungDiagram) : Prop :=
  durfeeTriangle μ = 4 ∧ 4 ≤ μ.rowLen 1 ∧ μ.rowLen 2 = 2 ∧ 2 ≤ μ.rowLen 3

/-- Definitional unfolding of `isTypeB4`. -/
theorem isTypeB4_def (μ : YoungDiagram) :
    isTypeB4 μ ↔ durfeeTriangle μ = 4 ∧ 4 ≤ μ.rowLen 1 ∧ μ.rowLen 2 = 2 ∧ 2 ≤ μ.rowLen 3 :=
  Iff.rfl

instance instDecidablePredIsTypeB4 : DecidablePred isTypeB4 := fun μ ↦
  inferInstanceAs (Decidable (durfeeTriangle μ = 4 ∧ 4 ≤ μ.rowLen 1 ∧ μ.rowLen 2 = 2 ∧
    2 ≤ μ.rowLen 3))

/-- Type `C` Young diagrams with Durfee triangle of size `4`: `durfeeTriangle μ = 4`,
`4 ≤ μ.rowLen 1`, `3 ≤ μ.rowLen 2`, `2 ≤ μ.rowLen 3`, and `μ.rowLen 4 = 0`. -/
def isTypeC4 (μ : YoungDiagram) : Prop :=
  durfeeTriangle μ = 4 ∧ 4 ≤ μ.rowLen 1 ∧ 3 ≤ μ.rowLen 2 ∧ 2 ≤ μ.rowLen 3 ∧ μ.rowLen 4 = 0

/-- Definitional unfolding of `isTypeC4`. -/
theorem isTypeC4_def (μ : YoungDiagram) :
    isTypeC4 μ ↔
      durfeeTriangle μ = 4 ∧ 4 ≤ μ.rowLen 1 ∧ 3 ≤ μ.rowLen 2 ∧ 2 ≤ μ.rowLen 3 ∧
        μ.rowLen 4 = 0 :=
  Iff.rfl

instance instDecidablePredIsTypeC4 : DecidablePred isTypeC4 := fun μ ↦
  inferInstanceAs (Decidable (durfeeTriangle μ = 4 ∧ 4 ≤ μ.rowLen 1 ∧ 3 ≤ μ.rowLen 2 ∧
    2 ≤ μ.rowLen 3 ∧ μ.rowLen 4 = 0))

private lemma lt_colLen_iff_lt_rowLen (μ : YoungDiagram) (i j : ℕ) :
    i < μ.colLen j ↔ j < μ.rowLen i :=
  YoungDiagram.mem_iff_lt_colLen.symm.trans YoungDiagram.mem_iff_lt_rowLen

private lemma durfeeTriangle_eq_four_iff_rowLens {μ : YoungDiagram} :
    durfeeTriangle μ = 4 ↔
      4 ≤ μ.rowLen 0 ∧ 3 ≤ μ.rowLen 1 ∧ 2 ≤ μ.rowLen 2 ∧ 1 ≤ μ.rowLen 3 ∧
        (μ.rowLen 0 = 4 ∨ μ.rowLen 1 = 3 ∨ μ.rowLen 2 = 2 ∨ μ.rowLen 3 = 1 ∨
          μ.rowLen 4 = 0) := by
  have h4 : 4 ≤ durfeeTriangle μ ↔
      4 ≤ μ.rowLen 0 ∧ 3 ≤ μ.rowLen 1 ∧ 2 ≤ μ.rowLen 2 ∧ 1 ≤ μ.rowLen 3 := by
    rw [le_durfeeTriangle_iff_forall_rowLen]
    refine ⟨fun h ↦ ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)⟩, ?_⟩
    rintro ⟨h0, h1, h2, h3⟩ i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> simpa
  have h5 : 5 ≤ durfeeTriangle μ ↔
      5 ≤ μ.rowLen 0 ∧ 4 ≤ μ.rowLen 1 ∧ 3 ≤ μ.rowLen 2 ∧ 2 ≤ μ.rowLen 3 ∧
        1 ≤ μ.rowLen 4 := by
    rw [le_durfeeTriangle_iff_forall_rowLen]
    refine ⟨fun h ↦ ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
      h 4 (by decide)⟩, ?_⟩
    rintro ⟨h0, h1, h2, h3, h4'⟩ i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with
      rfl | rfl | rfl | rfl | rfl <;> simpa
  have heq : durfeeTriangle μ = 4 ↔ 4 ≤ durfeeTriangle μ ∧ ¬ 5 ≤ durfeeTriangle μ := by omega
  rw [heq, h4, h5]; omega

private lemma isTypeA4_transpose_iff {μ : YoungDiagram} :
    isTypeA4 μ.transpose ↔ durfeeTriangle μ = 4 ∧ μ.rowLen 1 = 3 := by
  rw [isTypeA4_def, durfeeTriangle_transpose, YoungDiagram.rowLen_transpose]
  refine ⟨fun ⟨h4, hc⟩ ↦ ⟨h4, ?_⟩, fun ⟨h4, hr1⟩ ↦ ⟨h4, ?_⟩⟩
  · have hr := (durfeeTriangle_eq_four_iff_rowLens.mp h4).2.1
    have hle : μ.rowLen 1 ≤ 3 := by
      by_contra! hgt
      have := (lt_colLen_iff_lt_rowLen μ 1 3).mpr hgt; omega
    omega
  · have hr0 := (durfeeTriangle_eq_four_iff_rowLens.mp h4).1
    have h0 : 0 < μ.colLen 3 := (lt_colLen_iff_lt_rowLen μ 0 3).mpr (by omega)
    have h1 : ¬ 1 < μ.colLen 3 := by rw [lt_colLen_iff_lt_rowLen]; omega
    omega

private lemma isTypeC4_transpose_iff {μ : YoungDiagram} :
    isTypeC4 μ.transpose ↔
      durfeeTriangle μ = 4 ∧ μ.rowLen 0 = 4 ∧ 4 ≤ μ.rowLen 1 ∧ 3 ≤ μ.rowLen 2 ∧
        2 ≤ μ.rowLen 3 := by
  rw [isTypeC4_def, durfeeTriangle_transpose]
  simp only [YoungDiagram.rowLen_transpose]
  have h1 : 4 ≤ μ.colLen 1 ↔ 2 ≤ μ.rowLen 3 := by
    have := lt_colLen_iff_lt_rowLen μ 3 1; omega
  have h2 : 3 ≤ μ.colLen 2 ↔ 3 ≤ μ.rowLen 2 := by
    have := lt_colLen_iff_lt_rowLen μ 2 2; omega
  have h3 : 2 ≤ μ.colLen 3 ↔ 4 ≤ μ.rowLen 1 := by
    have := lt_colLen_iff_lt_rowLen μ 1 3; omega
  have h4 : μ.colLen 4 = 0 ↔ μ.rowLen 0 ≤ 4 := by
    have := lt_colLen_iff_lt_rowLen μ 0 4; omega
  rw [h1, h2, h3, h4]
  refine ⟨fun ⟨hd, h2', h3', h4', h0'⟩ ↦ ?_,
    fun ⟨hd, h0', h4', h3', h2'⟩ ↦ ⟨hd, h2', h3', h4', by omega⟩⟩
  have hr0 := (durfeeTriangle_eq_four_iff_rowLens.mp hd).1
  exact ⟨hd, by omega, h4', h3', h2'⟩

/-- Type `B` is invariant under conjugation (`isTypeB4 μ.transpose ↔ isTypeB4 μ`). -/
theorem isTypeB4_transpose (μ : YoungDiagram) : isTypeB4 μ.transpose ↔ isTypeB4 μ := by
  rw [isTypeB4_def, isTypeB4_def, durfeeTriangle_transpose]
  simp only [YoungDiagram.rowLen_transpose]
  have h1 : 4 ≤ μ.colLen 1 ↔ 2 ≤ μ.rowLen 3 := by
    have := lt_colLen_iff_lt_rowLen μ 3 1; omega
  have h3 : 2 ≤ μ.colLen 3 ↔ 4 ≤ μ.rowLen 1 := by
    have := lt_colLen_iff_lt_rowLen μ 1 3; omega
  have h2a : μ.colLen 2 ≤ 2 ↔ μ.rowLen 2 ≤ 2 := by
    have := lt_colLen_iff_lt_rowLen μ 2 2; omega
  have h2b : 4 ≤ μ.rowLen 1 → 2 ≤ μ.colLen 2 := fun h ↦ by
    have := (lt_colLen_iff_lt_rowLen μ 1 2).mpr (by omega); omega
  rw [h1, h3]
  refine ⟨fun ⟨hd, h2', hc2, h4'⟩ ↦ ?_, fun ⟨hd, h4', hr2, h2'⟩ ↦ ?_⟩
  · have hr2 := (durfeeTriangle_eq_four_iff_rowLens.mp hd).2.2.1
    exact ⟨hd, h4', by omega, h2'⟩
  · have := h2b h4'; exact ⟨hd, h2', by omega, h4'⟩

/-- Every Young diagram with Durfee triangle `4` falls into at least one of types `A`, `A^c`,
`B`, `C`, or `C^c`. -/
theorem durfeeTriangle_eq_four_iff (μ : YoungDiagram) :
    durfeeTriangle μ = 4 ↔
      isTypeA4 μ ∨ isTypeA4 μ.transpose ∨ isTypeB4 μ ∨ isTypeC4 μ ∨ isTypeC4 μ.transpose := by
  constructor
  · intro h
    obtain ⟨h0, h1, h2, h3, hcase⟩ := durfeeTriangle_eq_four_iff_rowLens.mp h
    by_cases ha : μ.rowLen 3 = 1
    · exact Or.inl ⟨h, ha⟩
    · by_cases hac : μ.rowLen 1 = 3
      · exact Or.inr (Or.inl (isTypeA4_transpose_iff.mpr ⟨h, hac⟩))
      · by_cases hb : μ.rowLen 2 = 2
        · exact Or.inr (Or.inr (Or.inl ⟨h, by omega, hb, by omega⟩))
        · by_cases hc : μ.rowLen 4 = 0
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, by omega, by omega, by omega, hc⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr
              (isTypeC4_transpose_iff.mpr ⟨h, by omega, by omega, by omega, by omega⟩))))
  · rintro (h | h | h | h | h)
    · exact h.1
    · simpa [durfeeTriangle_transpose] using h.1
    · exact h.1
    · exact h.1
    · simpa [durfeeTriangle_transpose] using h.1

/-- `A4 ∪ A4^c` is disjoint from `B4`. -/
theorem not_isTypeB4_of_isTypeA4_or_transpose {μ : YoungDiagram} :
    (isTypeA4 μ ∨ isTypeA4 μ.transpose) → ¬ isTypeB4 μ := by
  rintro (ha | hac) hb
  · rw [isTypeA4_def] at ha; rw [isTypeB4_def] at hb; omega
  · rw [isTypeA4_transpose_iff] at hac; rw [isTypeB4_def] at hb; omega

/-- `A4 ∪ A4^c` is disjoint from `C4 ∪ C4^c`. -/
theorem not_isTypeC4_or_transpose_of_isTypeA4_or_transpose {μ : YoungDiagram} :
    (isTypeA4 μ ∨ isTypeA4 μ.transpose) → ¬ (isTypeC4 μ ∨ isTypeC4 μ.transpose) := by
  rintro (ha | hac) (hc | hcc)
  · rw [isTypeA4_def] at ha; rw [isTypeC4_def] at hc; omega
  · rw [isTypeA4_def] at ha; rw [isTypeC4_transpose_iff] at hcc; omega
  · rw [isTypeA4_transpose_iff] at hac; rw [isTypeC4_def] at hc; omega
  · rw [isTypeA4_transpose_iff] at hac; rw [isTypeC4_transpose_iff] at hcc; omega

/-- `B4` is disjoint from `C4 ∪ C4^c`. -/
theorem not_isTypeC4_or_transpose_of_isTypeB4 {μ : YoungDiagram} :
    isTypeB4 μ → ¬ (isTypeC4 μ ∨ isTypeC4 μ.transpose) := by
  rintro hb (hc | hcc)
  · rw [isTypeB4_def] at hb; rw [isTypeC4_def] at hc; omega
  · rw [isTypeB4_def] at hb; rw [isTypeC4_transpose_iff] at hcc; omega

/-! ### Private partition-counting and `stepSum` helpers -/

private lemma sortedGE_replicate (k a : ℕ) : (List.replicate k a).SortedGE := by
  induction k with
  | zero => exact List.sortedGE_nil
  | succ k ih =>
    rw [List.replicate_succ, List.sortedGE_cons]
    exact ⟨fun b hb ↦ by rw [(List.mem_replicate.mp hb).2], ih⟩

private lemma card_partition_filter_eq_card_finset {n : ℕ} {α : Type*}
    (P : YoungDiagram → Prop) [DecidablePred P] (S : Finset α) (w : α → List ℕ)
    (hw : ∀ t ∈ S, (w t).SortedGE) (hpos : ∀ t ∈ S, ∀ x ∈ w t, 0 < x)
    (hsum : ∀ t ∈ S, (w t).sum = n)
    (hP : ∀ t (ht : t ∈ S), P (YoungDiagram.ofRowLens (w t) (hw t ht)))
    (hinj : ∀ t₁ ∈ S, ∀ t₂ ∈ S, w t₁ = w t₂ → t₁ = t₂)
    (hsurj : ∀ p : Nat.Partition n, P (YoungDiagram.ofPartition p) →
      ∃ t ∈ S, (YoungDiagram.ofPartition p).rowLens = w t) :
    #((Finset.univ : Finset (Nat.Partition n)).filter
        fun p ↦ P (YoungDiagram.ofPartition p)) = #S := by
  refine (Finset.card_bij
    (fun t ht ↦ mkPartitionOfRowLens (w t) (hw t ht) (hpos t ht) (hsum t ht))
    (fun t ht ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ofPartition_mkPartitionOfRowLens]
      exact hP t ht)
    (fun t₁ ht₁ t₂ ht₂ heq ↦ by
      have hrl := congrArg (fun p ↦ (YoungDiagram.ofPartition p).rowLens) heq
      rw [rowLens_mkPartitionOfRowLens, rowLens_mkPartitionOfRowLens] at hrl
      exact hinj t₁ ht₁ t₂ ht₂ hrl)
    (fun p hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨t, ht, hrl⟩ := hsurj p hp
      exact ⟨t, ht, ((eq_mkPartitionOfRowLens_iff p (w t) _ _ _).mpr hrl).symm⟩)).symm

private lemma coeff_sum_range_X_pow (U d : ℕ) :
    (∑ r ∈ Finset.range U, (PowerSeries.X ^ r : PowerSeries ℤ)).coeff d =
      if d < U then 1 else 0 := by
  rw [map_sum]; simp_rw [PowerSeries.coeff_X_pow]
  by_cases hd : d < U
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hd h), Finset.sum_eq_single d]
    · simp
    · intro r _ hne; exact ite_eq_right_iff.mpr fun h ↦ absurd h hne.symm
    · intro hnot; exact absurd (Finset.mem_range.mpr hd) hnot
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd)]
    refine Finset.sum_eq_zero fun r hr ↦ ite_eq_right_iff.mpr fun h ↦ ?_
    rw [Finset.mem_range] at hr; omega

private lemma coeff_stepSum_one_mul (f : PowerSeries ℤ) (n : ℕ) :
    (stepSum 1 (fun _ ↦ (1 : PowerSeries ℤ)) * f).coeff n =
      ∑ s ∈ Finset.range (n + 1), f.coeff (n - s) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [coeff_stepSum_one_const_one, one_mul]

private lemma sum_range_eq_ite {N a b : ℕ} (P : ℕ → Prop) [DecidablePred P] :
    (∑ x ∈ Finset.range (N + 1), if a + x = b ∧ P x then (1 : ℤ) else 0) =
      if a ≤ b ∧ b - a ≤ N ∧ P (b - a) then 1 else 0 := by
  by_cases h : a ≤ b ∧ b - a ≤ N ∧ P (b - a)
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn), Finset.sum_eq_single (b - a)]
    · exact ite_eq_left_iff.mpr fun hn ↦ absurd ⟨by omega, h.2.2⟩ hn
    · intro x _ hne; exact ite_eq_right_iff.mpr fun hx ↦ absurd (by omega) hne
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hn h)]
    refine Finset.sum_eq_zero fun x hx ↦ ite_eq_right_iff.mpr fun hx' ↦ ?_
    rw [Finset.mem_range] at hx
    exact absurd ⟨by omega, by omega, by simpa [show b - a = x by omega] using hx'.2⟩ h

private lemma sum_range_restrict {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℤ) :
    ∑ x ∈ Finset.range a, f x = ∑ x ∈ Finset.range b, if x < a then f x else 0 := by
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr hab)]
  · exact Finset.sum_congr rfl fun x hx ↦
      (ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hx) h).symm
  · exact fun x _ hnot ↦ ite_eq_right_iff.mpr (fun h ↦ absurd (Finset.mem_range.mpr h) hnot)

private noncomputable def box4 (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1)

private lemma mem_box4 {n a b c d : ℕ} :
    (a, b, c, d) ∈ box4 n ↔ a ≤ n ∧ b ≤ n ∧ c ≤ n ∧ d ≤ n := by
  simp only [box4, Finset.mem_product, Finset.mem_range]; omega

private lemma card_filter_box4 (n : ℕ) (P : ℕ × ℕ × ℕ × ℕ → Prop) [DecidablePred P] :
    (#((box4 n).filter P) : ℤ) =
      ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
        ∑ c ∈ Finset.range (n + 1), ∑ d ∈ Finset.range (n + 1),
          if P (a, b, c, d) then (1 : ℤ) else 0 := by
  rw [Finset.card_filter, Nat.cast_sum]
  simp only [box4, Finset.sum_product, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-! ### Type A4 generating function (`\eqref{F4TA}`) -/

private def wA (s m l r : ℕ) : List ℕ :=
  [4 + m, 3 + l, 2 + r] ++ List.replicate (s + 1) 1

private lemma wA_sortedGE {s m l r : ℕ} (hlm : l ≤ m + 1) (hrl : r ≤ l + 1) :
    (wA s m l r).SortedGE := by
  dsimp only [wA]
  rw [List.cons_append, List.cons_append, List.cons_append, List.nil_append,
    List.sortedGE_cons, List.sortedGE_cons, List.sortedGE_cons]
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_, fun b hb ↦ ?_, sortedGE_replicate _ _⟩
  · simp only [List.mem_cons, List.mem_replicate] at hb
    rcases hb with rfl | rfl | ⟨_, rfl⟩ <;> omega
  · simp only [List.mem_cons, List.mem_replicate] at hb
    rcases hb with rfl | ⟨_, rfl⟩ <;> omega
  · simp only [List.mem_replicate] at hb; omega

private lemma wA_pos (s m l r : ℕ) : ∀ x ∈ wA s m l r, 0 < x := by
  intro x hx; simp only [wA, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_replicate] at hx
  rcases hx with (rfl | rfl | rfl) | ⟨_, rfl⟩ <;> omega

private lemma wA_sum (s m l r : ℕ) : (wA s m l r).sum = 10 + s + m + l + r := by
  simp only [wA, List.sum_append, List.sum_cons, List.sum_nil, List.sum_replicate,
    smul_eq_mul, mul_one]; omega

private lemma wA_rowLen {s m l r : ℕ} (hw : (wA s m l r).SortedGE) (i : ℕ) :
    (YoungDiagram.ofRowLens (wA s m l r) hw).rowLen i = (wA s m l r).getD i 0 := by
  rw [← YoungDiagram.getD_rowLens, YoungDiagram.rowLens_ofRowLens_eq_self (wA_pos s m l r)]

private noncomputable def polyBA (l : ℕ) : PowerSeries ℤ :=
  ∑ r ∈ Finset.range (l + 2), PowerSeries.X ^ r

private noncomputable def seriesA4 : PowerSeries ℤ :=
  PowerSeries.X ^ 10 * stepSum 1 (fun _ ↦ 1) *
    stepSum 1 (fun m ↦ ∑ l ∈ Finset.range (m + 2), PowerSeries.X ^ l * polyBA l)

private lemma ydSeries_isTypeA4_eq : ydSeries isTypeA4 = seriesA4 := by
  ext n
  rw [coeff_ydSeries]
  let S := (box4 n).filter fun t : ℕ × ℕ × ℕ × ℕ ↦
    10 + t.1 + t.2.1 + t.2.2.1 + t.2.2.2 = n ∧ t.2.2.1 ≤ t.2.1 + 1 ∧ t.2.2.2 ≤ t.2.2.1 + 1
  have hbij :
      #((Finset.univ : Finset (Nat.Partition n)).filter
          fun p ↦ isTypeA4 (YoungDiagram.ofPartition p)) = #S := by
    refine card_partition_filter_eq_card_finset isTypeA4 S
      (fun t ↦ wA t.1 t.2.1 t.2.2.1 t.2.2.2)
      (fun t ht ↦ by simp only [S, Finset.mem_filter] at ht; exact wA_sortedGE ht.2.2.1 ht.2.2.2)
      (fun t _ ↦ wA_pos _ _ _ _)
      (fun t ht ↦ by simp only [S, Finset.mem_filter] at ht; rw [wA_sum]; exact ht.2.1)
      (fun t ht ↦ by
        simp only [S, Finset.mem_filter] at ht
        rw [isTypeA4_def, durfeeTriangle_eq_four_iff_rowLens]
        have hr := wA_rowLen (wA_sortedGE (s := t.1) ht.2.2.1 ht.2.2.2)
        refine ⟨⟨by rw [hr]; simp [wA], by rw [hr]; simp [wA], by rw [hr]; simp [wA],
          by rw [hr]; simp [wA],
          Or.inr (Or.inr (Or.inr (Or.inl (by rw [hr]; simp [wA]))))⟩,
          by rw [hr]; simp [wA]⟩)
      (fun t₁ _ t₂ _ heq ↦ by
        have h0 := congrArg (fun l : List ℕ ↦ l.getD 0 0) heq
        have h1 := congrArg (fun l : List ℕ ↦ l.getD 1 0) heq
        have h2 := congrArg (fun l : List ℕ ↦ l.getD 2 0) heq
        have hl := congrArg List.length heq
        simp [wA] at h0 h1 h2 hl; ext <;> omega)
      (fun p hp ↦ by
        rw [isTypeA4_def] at hp
        set μ := YoungDiagram.ofPartition p
        obtain ⟨h0, h1, h2, h3, _⟩ := durfeeTriangle_eq_four_iff_rowLens.mp hp.1
        have hcol : 4 ≤ μ.colLen 0 := by
          have := (lt_colLen_iff_lt_rowLen μ 3 0).mpr (by omega); omega
        let s := μ.colLen 0 - 4; let m := μ.rowLen 0 - 4
        let l := μ.rowLen 1 - 3; let r := μ.rowLen 2 - 2
        have hrl : μ.rowLens = wA s m l r :=
          rowLens_eq_of_forall_rowLen_getD (wA_pos s m l r) fun i ↦ by
            rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ (3 ≤ i ∧ i < 4 + s) ∨ 4 + s ≤ i) with
              rfl | rfl | rfl | ⟨hi3, his⟩ | his
            · simp [wA, m]; omega
            · simp [wA, l]; omega
            · simp [wA, r]; omega
            · have hle1 := (μ.rowLen_anti 3 i hi3).trans hp.2.le
              have hge1 : 1 ≤ μ.rowLen i := by
                have := (lt_colLen_iff_lt_rowLen μ i 0).mp (by omega); omega
              have hget : (wA s m l r).getD i 0 = 1 := by
                simp only [wA, List.getD_eq_getElem?_getD, List.getElem?_append,
                  List.length_cons, List.length_nil]
                rw [ite_eq_right_iff.mpr (fun h ↦ by omega), List.getElem?_replicate,
                  ite_eq_left_iff.mpr (fun h ↦ by omega)]
                rfl
              omega
            · have h0i := YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega : μ.colLen 0 ≤ i)
              have hget : (wA s m l r).getD i 0 = 0 := by
                simp only [wA, List.getD_eq_getElem?_getD, List.getElem?_append,
                  List.length_cons, List.length_nil]
                rw [ite_eq_right_iff.mpr (fun h ↦ by omega), List.getElem?_replicate,
                  ite_eq_right_iff.mpr (fun h ↦ by omega)]
                rfl
              omega
        have hsum : (wA s m l r).sum = n := by
          rw [← hrl, YoungDiagram.sum_rowLens_eq_card, YoungDiagram.card_ofPartition]
        rw [wA_sum] at hsum
        have hlm : l ≤ m + 1 := by have := μ.rowLen_anti 0 1 (by omega); omega
        have hrl' : r ≤ l + 1 := by have := μ.rowLen_anti 1 2 (by omega); omega
        exact ⟨(s, m, l, r), by simp only [S, Finset.mem_filter, mem_box4]; omega, hrl⟩)
  rw [hbij, card_filter_box4]
  have hsum_r :
      (∑ s ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
        ∑ l ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n + 1),
          if 10 + s + m + l + r = n ∧ l ≤ m + 1 ∧ r ≤ l + 1 then (1 : ℤ) else 0) =
      ∑ s ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
        ∑ l ∈ Finset.range (n + 1),
          if 10 + s + m + l ≤ n ∧ n - (10 + s + m + l) ≤ n ∧ l ≤ m + 1 ∧
            n - (10 + s + m + l) ≤ l + 1 then (1 : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun m _ ↦
      Finset.sum_congr rfl fun l _ ↦ ?_
    exact sum_range_eq_ite (N := n) (a := 10 + s + m + l) (b := n)
      fun r ↦ l ≤ m + 1 ∧ r ≤ l + 1
  rw [hsum_r]
  dsimp only [seriesA4]
  rw [mul_assoc, coeff_X_pow_mul]
  by_cases hn : 10 ≤ n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn h), coeff_stepSum_one_mul]
    simp_rw [coeff_stepSum_of_one_le le_rfl, Nat.div_one, Nat.one_mul,
      coeff_sum_range_X_pow_mul, polyBA, coeff_sum_range_X_pow]
    rw [sum_range_restrict (by omega : n - 10 + 1 ≤ n + 1)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hs' : s < n - 10 + 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs' h),
        sum_range_restrict (by omega : n - 10 - s + 1 ≤ n + 1)]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hm' : m < n - 10 - s + 1
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm' h),
          sum_range_restrict (by omega : m + 2 ≤ n + 1)]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        split_ifs <;> first | rfl | omega
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm')]
        exact Finset.sum_eq_zero fun l _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hs')]
      exact Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun l _ ↦
        ite_eq_right_iff.mpr fun h ↦ by omega
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn)]
    exact Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun m _ ↦
      Finset.sum_eq_zero fun l _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega

/-- Generating series for Type `A` partitions with Durfee triangle `4`. -/
theorem ydSeries_isTypeA4_mul_denom :
    ydSeries isTypeA4 *
        ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) *
          (1 + PowerSeries.X + PowerSeries.X ^ 2)) =
      PowerSeries.X ^ 10 *
        (1 + 2 * PowerSeries.X - PowerSeries.X ^ 3 - 2 * PowerSeries.X ^ 4 +
          PowerSeries.X ^ 6) := by
  rw [ydSeries_isTypeA4_eq]; dsimp only [seriesA4]
  set S_A := stepSum 1 (fun m ↦ ∑ l ∈ Finset.range (m + 2), PowerSeries.X ^ l * polyBA l)
  set S_s := stepSum 1 (fun _ ↦ (1 : PowerSeries ℤ))
  have hs : (1 - PowerSeries.X) * S_s = 1 := by
    simpa using one_sub_X_pow_mul_stepSum_const (k := 1) le_rfl (1 : PowerSeries ℤ)
  have h1 : (1 - PowerSeries.X) * S_A =
      (polyBA 0 + PowerSeries.X * polyBA 1) +
        PowerSeries.X ^ 3 * stepSum 2 (fun m ↦ polyBA (m + 2)) := by
    simpa [S_A, Finset.sum_range_succ] using
      one_sub_X_pow_mul_stepSum_sum_range (k := 1) le_rfl 2 polyBA
  have hdiff :
      (fun m ↦ polyBA (m + 3) - polyBA (m + 2)) = fun m ↦ PowerSeries.X ^ (m + 4) * 1 := by
    funext m; dsimp only [polyBA]
    rw [show m + 3 + 2 = (m + 2 + 2) + 1 by omega, Finset.sum_range_succ,
      add_sub_cancel_left, mul_one]
  have h2 : (1 - PowerSeries.X ^ 2) * stepSum 2 (fun m ↦ polyBA (m + 2)) =
      polyBA 2 + PowerSeries.X ^ 6 * stepSum 3 (fun _ ↦ 1) := by
    rw [one_sub_X_pow_mul_stepSum (k := 2) (by decide), hdiff, stepSum_shift_X_pow 2 4]; ring
  have h3 : (1 - PowerSeries.X ^ 3) * stepSum 3 (fun _ ↦ 1) = 1 :=
    one_sub_X_pow_mul_stepSum_const (k := 3) (by decide) 1
  have hSA :
      ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3)) * S_A =
        (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3) *
            (polyBA 0 + PowerSeries.X * polyBA 1) +
          PowerSeries.X ^ 3 * (1 - PowerSeries.X ^ 3) * polyBA 2 + PowerSeries.X ^ 9 := by
    calc
      ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3)) * S_A
        = (1 - PowerSeries.X ^ 3) * ((1 - PowerSeries.X ^ 2) * ((1 - PowerSeries.X) * S_A)) := by
            ring
      _ = (1 - PowerSeries.X ^ 3) *
            ((1 - PowerSeries.X ^ 2) * (polyBA 0 + PowerSeries.X * polyBA 1) +
              PowerSeries.X ^ 3 *
                ((1 - PowerSeries.X ^ 2) * stepSum 2 (fun m ↦ polyBA (m + 2)))) := by
            rw [h1]; ring
      _ = (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3) *
              (polyBA 0 + PowerSeries.X * polyBA 1) +
            PowerSeries.X ^ 3 * (1 - PowerSeries.X ^ 3) * polyBA 2 +
            PowerSeries.X ^ 9 * ((1 - PowerSeries.X ^ 3) * stepSum 3 (fun _ ↦ 1)) := by
            rw [h2]; ring
      _ = _ := by rw [h3, mul_one]
  have hfac :
      ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) *
          (1 + PowerSeries.X + PowerSeries.X ^ 2) : PowerSeries ℤ) =
        (1 - PowerSeries.X) *
          ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3)) := by ring
  rw [hfac]
  calc
    PowerSeries.X ^ 10 * S_s * S_A *
        ((1 - PowerSeries.X) *
          ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3)))
      = PowerSeries.X ^ 10 * ((1 - PowerSeries.X) * S_s) *
          (((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3)) * S_A) := by
          ring
    _ = PowerSeries.X ^ 10 *
          ((1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3) *
              (polyBA 0 + PowerSeries.X * polyBA 1) +
            PowerSeries.X ^ 3 * (1 - PowerSeries.X ^ 3) * polyBA 2 + PowerSeries.X ^ 9) := by
          rw [hs, mul_one, hSA]
    _ = _ := by
          simp only [polyBA, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
          ring

/-! ### Type B4 generating function (`\eqref{F4TB}`) -/

private def wB (m l s r : ℕ) : List ℕ :=
  [4 + m, 4 + l, 2] ++ List.replicate (r + 1) 2 ++ List.replicate (s - r) 1

private lemma wB_sortedGE {m l s r : ℕ} (hlm : l ≤ m) : (wB m l s r).SortedGE := by
  dsimp only [wB]
  rw [List.append_assoc, List.cons_append, List.cons_append, List.cons_append, List.nil_append,
    List.sortedGE_cons, List.sortedGE_cons, List.sortedGE_cons]
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_, fun b hb ↦ ?_, ?_⟩
  · simp only [List.mem_cons, List.mem_append, List.mem_replicate] at hb
    rcases hb with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  · simp only [List.mem_cons, List.mem_append, List.mem_replicate] at hb
    rcases hb with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  · simp only [List.mem_append, List.mem_replicate] at hb
    rcases hb with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  · rw [List.sortedGE_append]
    refine ⟨sortedGE_replicate _ _, sortedGE_replicate _ _, fun a ha b hb ↦ ?_⟩
    rw [(List.mem_replicate.mp ha).2, (List.mem_replicate.mp hb).2]
    omega

private lemma wB_pos (m l s r : ℕ) : ∀ x ∈ wB m l s r, 0 < x := by
  intro x hx
  simp only [wB, List.append_assoc, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_replicate] at hx
  rcases hx with (rfl | rfl | rfl) | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega

private lemma wB_sum {m l s r : ℕ} (hrs : r ≤ s) : (wB m l s r).sum = 12 + m + l + s + r := by
  simp only [wB, List.sum_append, List.sum_cons, List.sum_nil, List.sum_replicate,
    smul_eq_mul]; omega

private lemma wB_rowLen {m l s r : ℕ} (hw : (wB m l s r).SortedGE) (i : ℕ) :
    (YoungDiagram.ofRowLens (wB m l s r) hw).rowLen i = (wB m l s r).getD i 0 := by
  rw [← YoungDiagram.getD_rowLens, YoungDiagram.rowLens_ofRowLens_eq_self (wB_pos m l s r)]

private noncomputable def halfSeriesB4 : PowerSeries ℤ :=
  stepSum 1 (fun m ↦ ∑ l ∈ Finset.range (m + 1), PowerSeries.X ^ l)

private noncomputable def seriesB4 : PowerSeries ℤ :=
  PowerSeries.X ^ 12 * (halfSeriesB4 * halfSeriesB4)

private lemma coeff_halfSeriesB4 (a n : ℕ) (han : a ≤ n) :
    halfSeriesB4.coeff a =
      ∑ m ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
        if m + l = a ∧ l ≤ m then (1 : ℤ) else 0 := by
  dsimp only [halfSeriesB4]
  rw [coeff_stepSum_of_one_le le_rfl, Nat.div_one]
  simp_rw [coeff_sum_range_X_pow]
  rw [sum_range_restrict (by omega : a + 1 ≤ n + 1)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [sum_range_eq_ite (N := n) (a := m) (b := a) (fun l ↦ l ≤ m)]
  split_ifs <;> first | rfl | omega

private lemma ydSeries_isTypeB4_eq : ydSeries isTypeB4 = seriesB4 := by
  ext n
  rw [coeff_ydSeries]
  let S := (box4 n).filter fun t : ℕ × ℕ × ℕ × ℕ ↦
    12 + t.1 + t.2.1 + t.2.2.1 + t.2.2.2 = n ∧ t.2.1 ≤ t.1 ∧ t.2.2.2 ≤ t.2.2.1
  have hbij :
      #((Finset.univ : Finset (Nat.Partition n)).filter
          fun p ↦ isTypeB4 (YoungDiagram.ofPartition p)) = #S := by
    refine card_partition_filter_eq_card_finset isTypeB4 S
      (fun t ↦ wB t.1 t.2.1 t.2.2.1 t.2.2.2)
      (fun t ht ↦ by simp only [S, Finset.mem_filter] at ht; exact wB_sortedGE ht.2.2.1)
      (fun t _ ↦ wB_pos _ _ _ _)
      (fun t ht ↦ by simp only [S, Finset.mem_filter] at ht; rw [wB_sum ht.2.2.2]; exact ht.2.1)
      (fun t ht ↦ by
        simp only [S, Finset.mem_filter] at ht
        rw [isTypeB4_def, durfeeTriangle_eq_four_iff_rowLens]
        let hw := wB_sortedGE (s := t.2.2.1) (r := t.2.2.2) ht.2.2.1
        have hr := wB_rowLen hw
        have hr3 :
            (YoungDiagram.ofRowLens (wB t.1 t.2.1 t.2.2.1 t.2.2.2) hw).rowLen 3 = 2 := by
          rw [hr]; simp [wB, List.getD_eq_getElem?_getD]
        refine ⟨⟨by rw [hr]; simp [wB], by rw [hr]; simp [wB]; omega, by rw [hr]; simp [wB],
          by omega, Or.inr (Or.inr (Or.inl (by rw [hr]; simp [wB])))⟩,
          by rw [hr]; simp [wB], by rw [hr]; simp [wB], by omega⟩)
      (fun t₁ ht₁ t₂ ht₂ heq ↦ by
        simp only [S, Finset.mem_filter] at ht₁ ht₂
        have h0 := congrArg (fun l : List ℕ ↦ l.getD 0 0) heq
        have h1 := congrArg (fun l : List ℕ ↦ l.getD 1 0) heq
        have hl := congrArg List.length heq
        have hcp := congrArg (fun l : List ℕ ↦ l.countP fun x ↦ decide (1 < x)) heq
        simp only [wB, List.length_append, List.length_cons, List.length_nil,
          List.length_replicate, List.countP_append, List.countP_cons, List.countP_nil,
          List.countP_replicate] at h0 h1 hl hcp
        have hd1 : decide (1 < 4 + t₁.1) = true := decide_eq_true (by omega)
        have hd2 : decide (1 < 4 + t₁.2.1) = true := decide_eq_true (by omega)
        have hd3 : decide (1 < 4 + t₂.1) = true := decide_eq_true (by omega)
        have hd4 : decide (1 < 4 + t₂.2.1) = true := decide_eq_true (by omega)
        simp [hd1, hd2, hd3, hd4] at h0 h1 hcp
        ext <;> omega)
      (fun p hp ↦ by
        rw [isTypeB4_def] at hp
        set μ := YoungDiagram.ofPartition p
        obtain ⟨h0, _, _, h3, _⟩ := durfeeTriangle_eq_four_iff_rowLens.mp hp.1
        have hcol1 : 4 ≤ μ.colLen 1 := by
          have := (lt_colLen_iff_lt_rowLen μ 3 1).mpr (by omega); omega
        have hcol0 : 4 ≤ μ.colLen 0 := (μ.colLen_anti 0 1 (by omega)).trans' hcol1
        let m := μ.rowLen 0 - 4; let l := μ.rowLen 1 - 4
        let s := μ.colLen 0 - 4; let r := μ.colLen 1 - 4
        have hrs : r ≤ s := by have := μ.colLen_anti 0 1 (by omega); omega
        have hrl : μ.rowLens = wB m l s r :=
          rowLens_eq_of_forall_rowLen_getD (wB_pos m l s r) fun i ↦ by
            rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ (3 ≤ i ∧ i < 4 + r) ∨
                (4 + r ≤ i ∧ i < 4 + s) ∨ 4 + s ≤ i) with
              rfl | rfl | rfl | ⟨hi3, hir⟩ | ⟨hir, his⟩ | his
            · simp [wB, m]; omega
            · simp [wB, l]; omega
            · simp [wB, hp.2.2.1]
            · have hle2 := (μ.rowLen_anti 2 i (by omega)).trans hp.2.2.1.le
              have hge2 : 2 ≤ μ.rowLen i := by
                have := (lt_colLen_iff_lt_rowLen μ i 1).mp (by omega); omega
              have hget : (wB m l s r).getD i 0 = 2 := by
                simp only [wB, List.append_assoc, List.getD_eq_getElem?_getD,
                  List.getElem?_append, List.length_cons, List.length_nil, List.length_replicate]
                rw [ite_eq_right_iff.mpr (fun h ↦ by omega),
                  ite_eq_left_iff.mpr (fun h ↦ by omega), List.getElem?_replicate,
                  ite_eq_left_iff.mpr (fun h ↦ by omega)]
                rfl
              omega
            · have hle1 : μ.rowLen i ≤ 1 := by
                by_contra! hgt; have := (lt_colLen_iff_lt_rowLen μ i 1).mpr (by omega); omega
              have hge1 : 1 ≤ μ.rowLen i := by
                have := (lt_colLen_iff_lt_rowLen μ i 0).mp (by omega); omega
              have hget : (wB m l s r).getD i 0 = 1 := by
                simp only [wB, List.append_assoc, List.getD_eq_getElem?_getD,
                  List.getElem?_append, List.length_cons, List.length_nil, List.length_replicate]
                rw [ite_eq_right_iff.mpr (fun h ↦ by omega),
                  ite_eq_right_iff.mpr (fun h ↦ by omega), List.getElem?_replicate,
                  ite_eq_left_iff.mpr (fun h ↦ by omega)]
                rfl
              omega
            · have h0i := YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega : μ.colLen 0 ≤ i)
              have hget : (wB m l s r).getD i 0 = 0 := by
                simp only [wB, List.append_assoc, List.getD_eq_getElem?_getD,
                  List.getElem?_append, List.length_cons, List.length_nil, List.length_replicate]
                rw [ite_eq_right_iff.mpr (fun h ↦ by omega),
                  ite_eq_right_iff.mpr (fun h ↦ by omega), List.getElem?_replicate,
                  ite_eq_right_iff.mpr (fun h ↦ by omega)]
                rfl
              omega
        have hsum : (wB m l s r).sum = n := by
          rw [← hrl, YoungDiagram.sum_rowLens_eq_card, YoungDiagram.card_ofPartition]
        rw [wB_sum hrs] at hsum
        have hlm : l ≤ m := by have := μ.rowLen_anti 0 1 (by omega); omega
        exact ⟨(m, l, s, r), by simp only [S, Finset.mem_filter, mem_box4]; omega, hrl⟩)
  rw [hbij, card_filter_box4]
  dsimp only [seriesB4]
  rw [coeff_X_pow_mul]
  by_cases hn : 12 ≤ n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn h), PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hmul :
        (∑ a ∈ Finset.range (n - 12 + 1),
          halfSeriesB4.coeff a * halfSeriesB4.coeff (n - 12 - a)) =
        ∑ a ∈ Finset.range (n - 12 + 1),
          (∑ m ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
            if m + l = a ∧ l ≤ m then (1 : ℤ) else 0) *
          (∑ s ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n + 1),
            if s + r = n - 12 - a ∧ r ≤ s then (1 : ℤ) else 0) :=
      Finset.sum_congr rfl fun a ha ↦ by
        have := Finset.mem_range.mp ha
        rw [coeff_halfSeriesB4 a n (by omega), coeff_halfSeriesB4 (n - 12 - a) n (by omega)]
    rw [hmul]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    symm
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    symm
    by_cases hcond : 12 + m + l + s + r = n ∧ l ≤ m ∧ r ≤ s
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)]
      symm
      rw [Finset.sum_eq_single (m + l)]
      · simp [hcond.2.1, hcond.2.2, show s + r = n - 12 - (m + l) by omega]
      · intro a _ hne
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hne.symm), zero_mul]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)]
      exact (Finset.sum_eq_zero fun a ha ↦ by
        have := Finset.mem_range.mp ha
        split_ifs with h1 h2 <;> simp only [mul_zero, mul_one]
        exact absurd ⟨by omega, h1.2, h2.2⟩ hcond).symm
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn)]
    exact Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun l _ ↦
      Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun r _ ↦
        ite_eq_right_iff.mpr fun h ↦ by omega

/-- Generating series for Type `B` partitions with Durfee triangle `4`. -/
theorem ydSeries_isTypeB4_mul_denom :
    ydSeries isTypeB4 * ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) ^ 2) =
      PowerSeries.X ^ 12 := by
  rw [ydSeries_isTypeB4_eq]; dsimp only [seriesB4]
  have h1 : (1 - PowerSeries.X) * halfSeriesB4 =
      1 + PowerSeries.X ^ 2 * stepSum 2 (fun _ ↦ 1) := by
    simpa [halfSeriesB4] using
      one_sub_X_pow_mul_stepSum_sum_range (k := 1) le_rfl 1 (fun _ ↦ (1 : PowerSeries ℤ))
  have h2 : (1 - PowerSeries.X ^ 2) * stepSum 2 (fun _ ↦ 1) = 1 :=
    one_sub_X_pow_mul_stepSum_const (k := 2) (by decide) 1
  have hhalf : ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X)) * halfSeriesB4 = 1 := by
    calc
      ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X)) * halfSeriesB4
        = (1 - PowerSeries.X ^ 2) * ((1 - PowerSeries.X) * halfSeriesB4) := by ring
      _ = (1 - PowerSeries.X ^ 2) +
            PowerSeries.X ^ 2 * ((1 - PowerSeries.X ^ 2) * stepSum 2 (fun _ ↦ 1)) := by
          rw [h1]; ring
      _ = 1 := by rw [h2]; ring
  calc
    PowerSeries.X ^ 12 * (halfSeriesB4 * halfSeriesB4) *
        ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) ^ 2)
      = PowerSeries.X ^ 12 *
          ((((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X)) * halfSeriesB4) *
            (((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X)) * halfSeriesB4)) := by ring
    _ = PowerSeries.X ^ 12 := by rw [hhalf]; ring

/-! ### Type C4 generating function (`\eqref{F4TC}`) -/

private def wC (m l r s : ℕ) : List ℕ :=
  [4 + m, 4 + l, 3 + r, 2 + s]

private lemma wC_sortedGE {m l r s : ℕ} (hlm : l ≤ m) (hrl : r ≤ l + 1) (hsr : s ≤ r + 1) :
    (wC m l r s).SortedGE := by
  dsimp only [wC]
  rw [List.sortedGE_cons, List.sortedGE_cons, List.sortedGE_cons, List.sortedGE_cons]
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_, fun b hb ↦ ?_, fun b hb ↦ ?_, List.sortedGE_nil⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl; omega
  · simp at hb

private lemma wC_pos (m l r s : ℕ) : ∀ x ∈ wC m l r s, 0 < x := by
  intro x hx; simp only [wC, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> omega

private lemma wC_rowLen {m l r s : ℕ} (hw : (wC m l r s).SortedGE) (i : ℕ) :
    (YoungDiagram.ofRowLens (wC m l r s) hw).rowLen i = (wC m l r s).getD i 0 := by
  rw [← YoungDiagram.getD_rowLens, YoungDiagram.rowLens_ofRowLens_eq_self (wC_pos m l r s)]

private noncomputable def polyBC (r : ℕ) : PowerSeries ℤ :=
  ∑ s ∈ Finset.range (r + 2), PowerSeries.X ^ s

private noncomputable def polyCC (l : ℕ) : PowerSeries ℤ :=
  ∑ r ∈ Finset.range (l + 2), PowerSeries.X ^ r * polyBC r

private noncomputable def seriesC4 : PowerSeries ℤ :=
  PowerSeries.X ^ 13 *
    stepSum 1 (fun m ↦ ∑ l ∈ Finset.range (m + 1), PowerSeries.X ^ l * polyCC l)

private lemma ydSeries_isTypeC4_eq : ydSeries isTypeC4 = seriesC4 := by
  ext n
  rw [coeff_ydSeries]
  let S := (box4 n).filter fun t : ℕ × ℕ × ℕ × ℕ ↦
    13 + t.1 + t.2.1 + t.2.2.1 + t.2.2.2 = n ∧ t.2.1 ≤ t.1 ∧ t.2.2.1 ≤ t.2.1 + 1 ∧
      t.2.2.2 ≤ t.2.2.1 + 1
  have hbij :
      #((Finset.univ : Finset (Nat.Partition n)).filter
          fun p ↦ isTypeC4 (YoungDiagram.ofPartition p)) = #S := by
    refine card_partition_filter_eq_card_finset isTypeC4 S
      (fun t ↦ wC t.1 t.2.1 t.2.2.1 t.2.2.2)
      (fun t ht ↦ by
        simp only [S, Finset.mem_filter] at ht
        exact wC_sortedGE ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2)
      (fun t _ ↦ wC_pos _ _ _ _)
      (fun t ht ↦ by simp only [S, Finset.mem_filter] at ht; simp [wC]; omega)
      (fun t ht ↦ by
        simp only [S, Finset.mem_filter] at ht
        have hr := wC_rowLen (wC_sortedGE ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2)
        rw [isTypeC4_def, durfeeTriangle_eq_four_iff_rowLens]
        refine ⟨⟨by rw [hr]; simp [wC], by rw [hr]; simp [wC]; omega,
          by rw [hr]; simp [wC]; omega, by rw [hr]; simp [wC]; omega,
          Or.inr (Or.inr (Or.inr (Or.inr (by rw [hr]; simp [wC]))))⟩,
          by rw [hr]; simp [wC], by rw [hr]; simp [wC], by rw [hr]; simp [wC],
          by rw [hr]; simp [wC]⟩)
      (fun t₁ _ t₂ _ heq ↦ by
        simp only [wC, List.cons.injEq, and_true] at heq; ext <;> omega)
      (fun p hp ↦ by
        rw [isTypeC4_def] at hp
        set μ := YoungDiagram.ofPartition p
        obtain ⟨h0, _, _, _, _⟩ := durfeeTriangle_eq_four_iff_rowLens.mp hp.1
        let m := μ.rowLen 0 - 4; let l := μ.rowLen 1 - 4
        let r := μ.rowLen 2 - 3; let s := μ.rowLen 3 - 2
        have hrl : μ.rowLens = wC m l r s :=
          rowLens_eq_of_forall_rowLen_getD (wC_pos m l r s) fun i ↦ by
            rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i) with
              rfl | rfl | rfl | rfl | hi4
            · simp [wC, m]; omega
            · simp [wC, l]; omega
            · simp [wC, r]; omega
            · simp [wC, s]; omega
            · have := (μ.rowLen_anti 4 i hi4).trans hp.2.2.2.2.le
              have hget := List.getD_eq_default (wC m l r s) 0 (by simp [wC]; omega)
              omega
        have hsum : (wC m l r s).sum = n := by
          rw [← hrl, YoungDiagram.sum_rowLens_eq_card, YoungDiagram.card_ofPartition]
        simp only [wC, List.sum_cons, List.sum_nil, add_zero] at hsum
        have hlm : l ≤ m := by have := μ.rowLen_anti 0 1 (by omega); omega
        have hrl' : r ≤ l + 1 := by have := μ.rowLen_anti 1 2 (by omega); omega
        have hsr : s ≤ r + 1 := by have := μ.rowLen_anti 2 3 (by omega); omega
        exact ⟨(m, l, r, s), by simp only [S, Finset.mem_filter, mem_box4]; omega, hrl⟩)
  rw [hbij, card_filter_box4]
  have hsum_s :
      (∑ m ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
        ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1),
          if 13 + m + l + r + s = n ∧ l ≤ m ∧ r ≤ l + 1 ∧ s ≤ r + 1 then (1 : ℤ) else 0) =
      ∑ m ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
        ∑ r ∈ Finset.range (n + 1),
          if 13 + m + l + r ≤ n ∧ n - (13 + m + l + r) ≤ n ∧ l ≤ m ∧ r ≤ l + 1 ∧
            n - (13 + m + l + r) ≤ r + 1 then (1 : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦
      Finset.sum_congr rfl fun r _ ↦ ?_
    exact sum_range_eq_ite (N := n) (a := 13 + m + l + r) (b := n)
      fun s ↦ l ≤ m ∧ r ≤ l + 1 ∧ s ≤ r + 1
  rw [hsum_s]
  dsimp only [seriesC4]
  rw [coeff_X_pow_mul]
  by_cases hn : 13 ≤ n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn h), coeff_stepSum_of_one_le le_rfl, Nat.div_one]
    simp_rw [Nat.one_mul, coeff_sum_range_X_pow_mul, polyCC, coeff_sum_range_X_pow_mul, polyBC,
      coeff_sum_range_X_pow]
    rw [sum_range_restrict (by omega : n - 13 + 1 ≤ n + 1)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hm' : m < n - 13 + 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm' h),
        sum_range_restrict (by omega : m + 1 ≤ n + 1)]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      by_cases hl' : l < m + 1
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hl' h)]
        by_cases hl_le : l ≤ n - 13 - m
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hl_le h),
            sum_range_restrict (by omega : l + 2 ≤ n + 1)]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          split_ifs <;> first | rfl | omega
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hl_le)]
          exact Finset.sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hl')]
        exact Finset.sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm')]
      exact Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun r _ ↦
        ite_eq_right_iff.mpr fun h ↦ by omega
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn)]
    exact Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun l _ ↦
      Finset.sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega

/-- Generating series for Type `C` partitions with Durfee triangle `4`. -/
theorem ydSeries_isTypeC4_mul_denom :
    ydSeries isTypeC4 *
        ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) ^ 2 *
          (1 + PowerSeries.X ^ 2) * (1 + PowerSeries.X + PowerSeries.X ^ 2)) =
      PowerSeries.X ^ 13 *
        (1 + 2 * PowerSeries.X + PowerSeries.X ^ 2 - 2 * PowerSeries.X ^ 4 -
          2 * PowerSeries.X ^ 5 - PowerSeries.X ^ 6 + PowerSeries.X ^ 7 +
          PowerSeries.X ^ 8) := by
  rw [ydSeries_isTypeC4_eq]; dsimp only [seriesC4]
  set S_C := stepSum 1 (fun m ↦ ∑ l ∈ Finset.range (m + 1), PowerSeries.X ^ l * polyCC l)
  have h1 : (1 - PowerSeries.X) * S_C =
      polyCC 0 + PowerSeries.X ^ 2 * stepSum 2 (fun m ↦ polyCC (m + 1)) := by
    simpa [S_C] using one_sub_X_pow_mul_stepSum_sum_range (k := 1) le_rfl 1 polyCC
  have hdiff1 :
      (fun m ↦ polyCC (m + 2) - polyCC (m + 1)) =
        fun m ↦ PowerSeries.X ^ (m + 3) * polyBC (m + 3) := by
    funext m; dsimp only [polyCC]
    rw [show m + 2 + 2 = (m + 1 + 2) + 1 by omega, Finset.sum_range_succ, add_sub_cancel_left]
  have h2 : (1 - PowerSeries.X ^ 2) * stepSum 2 (fun m ↦ polyCC (m + 1)) =
      polyCC 1 + PowerSeries.X ^ 5 * stepSum 3 (fun m ↦ polyBC (m + 3)) := by
    rw [one_sub_X_pow_mul_stepSum (k := 2) (by decide), hdiff1, stepSum_shift_X_pow 2 3]; ring
  have hdiff2 :
      (fun m ↦ polyBC (m + 4) - polyBC (m + 3)) = fun m ↦ PowerSeries.X ^ (m + 5) * 1 := by
    funext m; dsimp only [polyBC]
    rw [show m + 4 + 2 = (m + 3 + 2) + 1 by omega, Finset.sum_range_succ,
      add_sub_cancel_left, mul_one]
  have h3 : (1 - PowerSeries.X ^ 3) * stepSum 3 (fun m ↦ polyBC (m + 3)) =
      polyBC 3 + PowerSeries.X ^ 8 * stepSum 4 (fun _ ↦ 1) := by
    rw [one_sub_X_pow_mul_stepSum (k := 3) (by decide), hdiff2, stepSum_shift_X_pow 3 5]; ring
  have h4 : (1 - PowerSeries.X ^ 4) * stepSum 4 (fun _ ↦ 1) = 1 :=
    one_sub_X_pow_mul_stepSum_const (k := 4) (by decide) 1
  have hfac :
      ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) ^ 2 *
          (1 + PowerSeries.X ^ 2) * (1 + PowerSeries.X + PowerSeries.X ^ 2) :
          PowerSeries ℤ) =
        (1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3) *
          (1 - PowerSeries.X ^ 4) := by ring
  have stepA :
      (1 - PowerSeries.X ^ 2) * ((1 - PowerSeries.X) * S_C) =
        (1 - PowerSeries.X ^ 2) * polyCC 0 +
          PowerSeries.X ^ 2 *
            (polyCC 1 + PowerSeries.X ^ 5 * stepSum 3 (fun m ↦ polyBC (m + 3))) := by
    rw [h1, mul_add, ← mul_assoc _ (PowerSeries.X ^ 2),
      mul_comm (1 - PowerSeries.X ^ 2) (PowerSeries.X ^ 2), mul_assoc (PowerSeries.X ^ 2), h2]
  have stepB :
      (1 - PowerSeries.X ^ 3) * ((1 - PowerSeries.X ^ 2) * ((1 - PowerSeries.X) * S_C)) =
        (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3) * polyCC 0 +
          PowerSeries.X ^ 2 * (1 - PowerSeries.X ^ 3) * polyCC 1 +
          PowerSeries.X ^ 7 * (polyBC 3 + PowerSeries.X ^ 8 * stepSum 4 (fun _ ↦ 1)) := by
    rw [stepA]
    calc
      (1 - PowerSeries.X ^ 3) *
          ((1 - PowerSeries.X ^ 2) * polyCC 0 +
            PowerSeries.X ^ 2 *
              (polyCC 1 + PowerSeries.X ^ 5 * stepSum 3 (fun m ↦ polyBC (m + 3))))
        = (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3) * polyCC 0 +
            PowerSeries.X ^ 2 * (1 - PowerSeries.X ^ 3) * polyCC 1 +
            PowerSeries.X ^ 7 *
              ((1 - PowerSeries.X ^ 3) * stepSum 3 (fun m ↦ polyBC (m + 3))) := by
            ring
      _ = _ := by rw [h3]
  rw [hfac]
  calc
    PowerSeries.X ^ 13 * S_C *
        ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3) *
          (1 - PowerSeries.X ^ 4))
      = PowerSeries.X ^ 13 *
          ((1 - PowerSeries.X ^ 4) * ((1 - PowerSeries.X ^ 3) * ((1 - PowerSeries.X ^ 2) *
            ((1 - PowerSeries.X) * S_C)))) := by ring
    _ = PowerSeries.X ^ 13 *
          ((1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3) * (1 - PowerSeries.X ^ 4) *
              polyCC 0 +
            PowerSeries.X ^ 2 * (1 - PowerSeries.X ^ 3) * (1 - PowerSeries.X ^ 4) * polyCC 1 +
            PowerSeries.X ^ 7 * (1 - PowerSeries.X ^ 4) * polyBC 3 +
            PowerSeries.X ^ 15 * ((1 - PowerSeries.X ^ 4) * stepSum 4 (fun _ ↦ 1))) := by
          rw [stepB]; ring
    _ = _ := by
          rw [h4, mul_one]
          simp only [polyCC, polyBC, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
            zero_add]
          ring

/-! ### Self-conjugate overlaps (`A4 ∩ A4^c` and `C4 ∩ C4^c`) -/

private noncomputable def seriesAA4 : PowerSeries ℤ :=
  PowerSeries.X ^ 10 * (1 + PowerSeries.X) *
    (stepSum 1 (fun _ ↦ 1) * stepSum 1 (fun _ ↦ 1))

private lemma ydSeries_isTypeA4_inter_transpose_eq :
    ydSeries (fun μ ↦ isTypeA4 μ ∧ isTypeA4 μ.transpose) = seriesAA4 := by
  ext n
  rw [coeff_ydSeries]
  by_cases hn : 10 ≤ n
  · set k := n - 10
    let S := (Finset.range 2 ×ˢ Finset.range (k + 1)).filter fun t : ℕ × ℕ ↦
      t.1 + t.2 ≤ k
    have hbij :
        #((Finset.univ : Finset (Nat.Partition n)).filter
            fun p ↦ isTypeA4 (YoungDiagram.ofPartition p) ∧
              isTypeA4 (YoungDiagram.ofPartition p).transpose) = #S := by
      refine card_partition_filter_eq_card_finset
        (fun μ ↦ isTypeA4 μ ∧ isTypeA4 μ.transpose) S
        (fun t ↦ wA t.2 (k - t.1 - t.2) 0 t.1)
        (fun t ht ↦ by
          simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
          exact wA_sortedGE (by omega) (by omega))
        (fun t _ ↦ wA_pos _ _ _ _)
        (fun t ht ↦ by
          simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
          rw [wA_sum]; omega)
        (fun t ht ↦ by
          simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
          rw [isTypeA4_transpose_iff, isTypeA4_def, durfeeTriangle_eq_four_iff_rowLens]
          let hw := wA_sortedGE (s := t.2) (m := k - t.1 - t.2) (l := 0) (by omega)
            (r := t.1) (by omega)
          have hr := wA_rowLen hw
          have h3 : (YoungDiagram.ofRowLens (wA t.2 (k - t.1 - t.2) 0 t.1) hw).rowLen 3 = 1 :=
            by rw [hr]; simp [wA]
          refine ⟨⟨⟨by rw [hr]; simp [wA], by rw [hr]; simp [wA], by rw [hr]; simp [wA],
            by omega, Or.inr (Or.inl (by rw [hr]; simp [wA]))⟩, h3⟩,
            ⟨by rw [hr]; simp [wA], by rw [hr]; simp [wA], by rw [hr]; simp [wA],
              by omega, Or.inr (Or.inl (by rw [hr]; simp [wA]))⟩, by rw [hr]; simp [wA]⟩)
        (fun t₁ _ t₂ _ heq ↦ by
          have h2 := congrArg (fun l : List ℕ ↦ l.getD 2 0) heq
          have hl := congrArg List.length heq
          simp [wA] at h2 hl; ext <;> omega)
        (fun p hp ↦ by
          rw [isTypeA4_transpose_iff, isTypeA4_def] at hp
          set μ := YoungDiagram.ofPartition p
          obtain ⟨_, _, _, _, _⟩ := durfeeTriangle_eq_four_iff_rowLens.mp hp.1.1
          have hcol : 4 ≤ μ.colLen 0 := by
            have := (lt_colLen_iff_lt_rowLen μ 3 0).mpr (by omega); omega
          let s := μ.colLen 0 - 4; let m := μ.rowLen 0 - 4; let r := μ.rowLen 2 - 2
          have hr1 : r ≤ 1 := by have := μ.rowLen_anti 1 2 (by omega); omega
          have hrl : μ.rowLens = wA s m 0 r :=
            rowLens_eq_of_forall_rowLen_getD (wA_pos s m 0 r) fun i ↦ by
              rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ (3 ≤ i ∧ i < 4 + s) ∨ 4 + s ≤ i) with
                rfl | rfl | rfl | ⟨hi3, his⟩ | his
              · simp [wA, m]; omega
              · simp [wA, hp.2]
              · simp [wA, r]; omega
              · have hle1 := (μ.rowLen_anti 3 i hi3).trans hp.1.2.le
                have hge1 : 1 ≤ μ.rowLen i := by
                  have := (lt_colLen_iff_lt_rowLen μ i 0).mp (by omega); omega
                have hget : (wA s m 0 r).getD i 0 = 1 := by
                  simp only [wA, List.getD_eq_getElem?_getD, List.getElem?_append,
                    List.length_cons, List.length_nil]
                  rw [ite_eq_right_iff.mpr (fun h ↦ by omega), List.getElem?_replicate,
                    ite_eq_left_iff.mpr (fun h ↦ by omega)]
                  rfl
                omega
              · have h0i := YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega : μ.colLen 0 ≤ i)
                have hget : (wA s m 0 r).getD i 0 = 0 := by
                  simp only [wA, List.getD_eq_getElem?_getD, List.getElem?_append,
                    List.length_cons, List.length_nil]
                  rw [ite_eq_right_iff.mpr (fun h ↦ by omega), List.getElem?_replicate,
                    ite_eq_right_iff.mpr (fun h ↦ by omega)]
                  rfl
                omega
          have hsum : (wA s m 0 r).sum = n := by
            rw [← hrl, YoungDiagram.sum_rowLens_eq_card, YoungDiagram.card_ofPartition]
          rw [wA_sum] at hsum
          have hm : m = k - r - s := by omega
          exact ⟨(r, s), by simp only [S, Finset.mem_filter, Finset.mem_product,
            Finset.mem_range]; omega, by rw [hrl, ← hm]⟩)
    rw [hbij]
    have hS : (↑(#S) : ℤ) = (k : ℤ) + 1 + if 1 ≤ k then (k : ℤ) else 0 := by
      rw [Finset.card_filter, Nat.cast_sum, Finset.sum_product,
        Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, zero_add]
      have h0 : ∑ x ∈ Finset.range (k + 1), (if x ≤ k then (1 : ℤ) else 0) = (k : ℤ) + 1 := by
        rw [Finset.sum_congr rfl fun x hx ↦
          ite_eq_left_iff.mpr fun h ↦ absurd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)) h]
        simp
      have h1 : ∑ x ∈ Finset.range (k + 1), (if 1 + x ≤ k then (1 : ℤ) else 0) =
          if 1 ≤ k then (k : ℤ) else 0 := by
        split_ifs with hk1
        · rw [Finset.sum_range_succ, ite_eq_right_iff.mpr (fun h ↦ by omega), add_zero,
            Finset.sum_congr rfl fun x hx ↦
              ite_eq_left_iff.mpr fun h ↦ by rw [Finset.mem_range] at hx; omega]
          simp
        · exact Finset.sum_eq_zero fun x _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
      rw [h0, h1]
    have hss : ∀ j,
        (stepSum 1 (fun _ ↦ 1) * stepSum 1 (fun _ ↦ (1 : PowerSeries ℤ))).coeff j =
          (j : ℤ) + 1 := fun j ↦ by
      rw [coeff_stepSum_one_mul]
      simp_rw [coeff_stepSum_one_const_one]
      simp
    dsimp only [seriesAA4]
    rw [hS, mul_assoc, coeff_X_pow_mul, ite_eq_left_iff.mpr (fun h ↦ absurd hn h),
      add_mul, one_mul, map_add, ← pow_one (PowerSeries.X : PowerSeries ℤ),
      coeff_X_pow_mul (c := 1), hss]
    split_ifs with hk1
    · rw [hss]; have : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      rw [this]; ring
    · omega
  · have hemp :
        ((Finset.univ : Finset (Nat.Partition n)).filter
          fun p ↦ isTypeA4 (YoungDiagram.ofPartition p) ∧
            isTypeA4 (YoungDiagram.ofPartition p).transpose) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro p _ ⟨hp, _⟩
      have hle := triNum_partDurfeeTriangle_le p
      rw [partDurfeeTriangle_def, hp.1, triNum_def] at hle; omega
    dsimp only [seriesAA4]
    rw [hemp, Finset.card_empty, Nat.cast_zero, mul_assoc, coeff_X_pow_mul,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hn)]

/-- Generating series for partitions of both Type `A` and `A^c` with Durfee triangle `4`. -/
theorem ydSeries_isTypeA4_inter_transpose_mul_denom :
    ydSeries (fun μ ↦ isTypeA4 μ ∧ isTypeA4 μ.transpose) * (1 - PowerSeries.X) ^ 2 =
      PowerSeries.X ^ 10 * (1 + PowerSeries.X) := by
  rw [ydSeries_isTypeA4_inter_transpose_eq]; dsimp only [seriesAA4]
  have hs : (1 - PowerSeries.X) * stepSum 1 (fun _ ↦ (1 : PowerSeries ℤ)) = 1 := by
    simpa using one_sub_X_pow_mul_stepSum_const (k := 1) le_rfl (1 : PowerSeries ℤ)
  calc
    PowerSeries.X ^ 10 * (1 + PowerSeries.X) *
        (stepSum 1 (fun _ ↦ 1) * stepSum 1 (fun _ ↦ 1)) * (1 - PowerSeries.X) ^ 2
      = PowerSeries.X ^ 10 * (1 + PowerSeries.X) *
          (((1 - PowerSeries.X) * stepSum 1 (fun _ ↦ 1)) *
            ((1 - PowerSeries.X) * stepSum 1 (fun _ ↦ 1))) := by ring
    _ = PowerSeries.X ^ 10 * (1 + PowerSeries.X) := by rw [hs, mul_one, mul_one]

/-- Generating series for partitions of both Type `C` and `C^c` with Durfee triangle `4`. -/
theorem ydSeries_isTypeC4_inter_transpose :
    ydSeries (fun μ ↦ isTypeC4 μ ∧ isTypeC4 μ.transpose) =
      PowerSeries.X ^ 13 + PowerSeries.C 2 * PowerSeries.X ^ 14 +
        PowerSeries.X ^ 15 + PowerSeries.X ^ 16 := by
  ext n
  rw [coeff_ydSeries]
  let S := ((Finset.Icc 3 4) ×ˢ (Finset.Icc 2 4)).filter
    fun t : ℕ × ℕ ↦ t.2 ≤ t.1 ∧ 8 + t.1 + t.2 = n
  have hbij :
      #((Finset.univ : Finset (Nat.Partition n)).filter
          fun p ↦ isTypeC4 (YoungDiagram.ofPartition p) ∧
            isTypeC4 (YoungDiagram.ofPartition p).transpose) = #S := by
    refine card_partition_filter_eq_card_finset
      (fun μ ↦ isTypeC4 μ ∧ isTypeC4 μ.transpose) S
      (fun t ↦ wC 0 0 (t.1 - 3) (t.2 - 2))
      (fun t ht ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at ht
        exact wC_sortedGE (by omega) (by omega) (by omega))
      (fun t _ ↦ wC_pos _ _ _ _)
      (fun t ht ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at ht
        simp [wC]; omega)
      (fun t ht ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at ht
        have hr := wC_rowLen (wC_sortedGE (m := 0) (l := 0) (r := t.1 - 3) (s := t.2 - 2)
          (by omega) (by omega) (by omega))
        rw [isTypeC4_transpose_iff, isTypeC4_def, durfeeTriangle_eq_four_iff_rowLens]
        refine ⟨⟨⟨?_, ?_, ?_, ?_, Or.inl ?_⟩, ?_, ?_, ?_, ?_⟩,
          ⟨?_, ?_, ?_, ?_, Or.inl ?_⟩, ?_, ?_, ?_, ?_⟩
        all_goals (rw [hr]; simp [wC])
        all_goals omega)
      (fun t₁ ht₁ t₂ ht₂ heq ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at ht₁ ht₂
        simp only [wC, List.cons.injEq, true_and, and_true] at heq; ext <;> omega)
      (fun p hp ↦ by
        rw [isTypeC4_transpose_iff, isTypeC4_def] at hp
        set μ := YoungDiagram.ofPartition p
        let r := μ.rowLen 2; let s := μ.rowLen 3
        have hr : 3 ≤ r ∧ r ≤ 4 :=
          ⟨hp.1.2.2.1, (μ.rowLen_anti 0 2 (by decide)).trans hp.2.2.1.le⟩
        have hs : 2 ≤ s ∧ s ≤ r :=
          ⟨hp.1.2.2.2.1, μ.rowLen_anti 2 3 (by omega)⟩
        have hrl : μ.rowLens = wC 0 0 (r - 3) (s - 2) :=
          rowLens_eq_of_forall_rowLen_getD (wC_pos 0 0 (r - 3) (s - 2)) fun i ↦ by
            rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i) with
              rfl | rfl | rfl | rfl | hi4
            · simp [wC, hp.2.2.1]
            · have := μ.rowLen_anti 0 1 (by omega); simp [wC]; omega
            · simp [wC, r]; omega
            · simp [wC, s]; omega
            · have := (μ.rowLen_anti 4 i hi4).trans hp.1.2.2.2.2.le
              have hget := List.getD_eq_default (wC 0 0 (r - 3) (s - 2)) 0 (by simp [wC]; omega)
              omega
        have hsum : (wC 0 0 (r - 3) (s - 2)).sum = n := by
          rw [← hrl, YoungDiagram.sum_rowLens_eq_card, YoungDiagram.card_ofPartition]
        simp only [wC, List.sum_cons, List.sum_nil, add_zero] at hsum
        exact ⟨(r, s),
          (by simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]; omega), hrl⟩)
  rw [hbij]
  simp only [map_add, PowerSeries.coeff_X_pow, PowerSeries.coeff_C_mul]
  have hS :
      (↑(#S) : ℤ) =
        ∑ r ∈ Finset.Icc 3 4, ∑ s ∈ Finset.Icc 2 4,
          if s ≤ r ∧ 8 + r + s = n then (1 : ℤ) else 0 := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_product]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [hS]
  rcases (by omega : n < 13 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ 16 < n) with
    hn | rfl | rfl | rfl | rfl | hn
  · rw [Finset.sum_eq_zero fun r hr ↦ Finset.sum_eq_zero fun s hs ↦
      ite_eq_right_iff.mpr fun h ↦ by rw [Finset.mem_Icc] at hr hs; omega]
    simp [show n ≠ 13 by omega, show n ≠ 14 by omega,
      show n ≠ 15 by omega, show n ≠ 16 by omega]
  · decide
  · decide
  · decide
  · decide
  · rw [Finset.sum_eq_zero fun r hr ↦ Finset.sum_eq_zero fun s hs ↦
      ite_eq_right_iff.mpr fun h ↦ by rw [Finset.mem_Icc] at hr hs; omega]
    simp [show n ≠ 13 by omega, show n ≠ 14 by omega,
      show n ≠ 15 by omega, show n ≠ 16 by omega]

/-! ### Theorem `F4T` (`\eqref{ScrF4GF}`): formal identity and analytic evaluation on `‖q‖ < 1` -/

/-- Cleared-denominator formal generating series identity for `rookPartSeries ℤ 4`. -/
theorem rookPartSeries_four_mul_denom :
    rookPartSeries ℤ 4 *
        ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) *
          (1 - PowerSeries.X ^ 3) * (1 - PowerSeries.X ^ 4)) =
      PowerSeries.X ^ 10 *
        (1 + 4 * PowerSeries.X + 6 * PowerSeries.X ^ 2 + 7 * PowerSeries.X ^ 3 +
          6 * PowerSeries.X ^ 4 + 2 * PowerSeries.X ^ 5 - 5 * PowerSeries.X ^ 7 -
          5 * PowerSeries.X ^ 8 - 5 * PowerSeries.X ^ 9 + PowerSeries.X ^ 11 +
          3 * PowerSeries.X ^ 12 + 2 * PowerSeries.X ^ 13 - PowerSeries.X ^ 16) := by
  have hcongr :
      ydSeries (fun μ ↦ durfeeTriangle μ = 4) =
        ydSeries (fun μ ↦ (isTypeA4 μ ∨ isTypeA4 μ.transpose) ∨
          (isTypeB4 μ ∨ (isTypeC4 μ ∨ isTypeC4 μ.transpose))) :=
    ydSeries_congr fun μ ↦ by rw [durfeeTriangle_eq_four_iff]; tauto
  have hor1 :
      ydSeries (fun μ ↦ (isTypeA4 μ ∨ isTypeA4 μ.transpose) ∨
          (isTypeB4 μ ∨ (isTypeC4 μ ∨ isTypeC4 μ.transpose))) =
        ydSeries (fun μ ↦ isTypeA4 μ ∨ isTypeA4 μ.transpose) +
          ydSeries (fun μ ↦ isTypeB4 μ ∨ (isTypeC4 μ ∨ isTypeC4 μ.transpose)) := by
    refine ydSeries_or_of_disjoint fun μ ⟨hA, hBC⟩ ↦ ?_
    rcases hBC with hB | hC
    · exact not_isTypeB4_of_isTypeA4_or_transpose hA hB
    · exact not_isTypeC4_or_transpose_of_isTypeA4_or_transpose hA hC
  have hor2 :
      ydSeries (fun μ ↦ isTypeB4 μ ∨ (isTypeC4 μ ∨ isTypeC4 μ.transpose)) =
        ydSeries isTypeB4 + ydSeries (fun μ ↦ isTypeC4 μ ∨ isTypeC4 μ.transpose) :=
    ydSeries_or_of_disjoint fun μ ⟨hB, hC⟩ ↦ not_isTypeC4_or_transpose_of_isTypeB4 hB hC
  have hA :
      ydSeries (fun μ ↦ isTypeA4 μ ∨ isTypeA4 μ.transpose) =
        2 * ydSeries isTypeA4 - ydSeries (fun μ ↦ isTypeA4 μ ∧ isTypeA4 μ.transpose) := by
    rw [ydSeries_or]
    have ht : ydSeries (fun μ ↦ isTypeA4 μ.transpose) = ydSeries isTypeA4 :=
      ydSeries_transpose isTypeA4
    rw [ht]; ring
  have hC :
      ydSeries (fun μ ↦ isTypeC4 μ ∨ isTypeC4 μ.transpose) =
        2 * ydSeries isTypeC4 - ydSeries (fun μ ↦ isTypeC4 μ ∧ isTypeC4 μ.transpose) := by
    rw [ydSeries_or]
    have ht : ydSeries (fun μ ↦ isTypeC4 μ.transpose) = ydSeries isTypeC4 :=
      ydSeries_transpose isTypeC4
    rw [ht]; ring
  have hsplit :
      rookPartSeries ℤ 4 =
        2 * ydSeries isTypeA4 - ydSeries (fun μ ↦ isTypeA4 μ ∧ isTypeA4 μ.transpose) +
          ydSeries isTypeB4 + 2 * ydSeries isTypeC4 -
          ydSeries (fun μ ↦ isTypeC4 μ ∧ isTypeC4 μ.transpose) := by
    rw [rookPartSeries_eq_ydSeries (by decide), hcongr, hor1, hor2, hA, hC]; ring
  set D4 : PowerSeries ℤ :=
    (1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) *
      (1 - PowerSeries.X ^ 3) * (1 - PowerSeries.X ^ 4)
  have hDA :
      D4 = ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) *
        (1 + PowerSeries.X + PowerSeries.X ^ 2)) *
          ((1 + PowerSeries.X) * (1 + PowerSeries.X ^ 2)) := by dsimp only [D4]; ring
  have hDAA :
      D4 = (1 - PowerSeries.X) ^ 2 *
        ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X) ^ 2 *
          (1 + PowerSeries.X ^ 2) * (1 + PowerSeries.X + PowerSeries.X ^ 2)) := by
    dsimp only [D4]; ring
  have hDB :
      D4 = ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) ^ 2) *
        ((1 + PowerSeries.X ^ 2) * (1 + PowerSeries.X + PowerSeries.X ^ 2)) := by
    dsimp only [D4]; ring
  have hDC :
      D4 = (1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) ^ 2 *
        (1 + PowerSeries.X ^ 2) * (1 + PowerSeries.X + PowerSeries.X ^ 2) := by
    dsimp only [D4]; ring
  have hmA : ydSeries isTypeA4 * D4 =
      PowerSeries.X ^ 10 *
        (1 + 2 * PowerSeries.X - PowerSeries.X ^ 3 - 2 * PowerSeries.X ^ 4 +
          PowerSeries.X ^ 6) * ((1 + PowerSeries.X) * (1 + PowerSeries.X ^ 2)) := by
    rw [hDA, ← mul_assoc, ydSeries_isTypeA4_mul_denom]
  have hmAA : ydSeries (fun μ ↦ isTypeA4 μ ∧ isTypeA4 μ.transpose) * D4 =
      PowerSeries.X ^ 10 * (1 + PowerSeries.X) *
        ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X) ^ 2 *
          (1 + PowerSeries.X ^ 2) * (1 + PowerSeries.X + PowerSeries.X ^ 2)) := by
    rw [hDAA, ← mul_assoc, ydSeries_isTypeA4_inter_transpose_mul_denom]
  have hmB : ydSeries isTypeB4 * D4 =
      PowerSeries.X ^ 12 *
        ((1 + PowerSeries.X ^ 2) * (1 + PowerSeries.X + PowerSeries.X ^ 2)) := by
    rw [hDB, ← mul_assoc, ydSeries_isTypeB4_mul_denom]
  have hmC : ydSeries isTypeC4 * D4 =
      PowerSeries.X ^ 13 *
        (1 + 2 * PowerSeries.X + PowerSeries.X ^ 2 - 2 * PowerSeries.X ^ 4 -
          2 * PowerSeries.X ^ 5 - PowerSeries.X ^ 6 + PowerSeries.X ^ 7 +
          PowerSeries.X ^ 8) := by
    rw [hDC, ydSeries_isTypeC4_mul_denom]
  have hmCC : ydSeries (fun μ ↦ isTypeC4 μ ∧ isTypeC4 μ.transpose) * D4 =
      (PowerSeries.X ^ 13 + PowerSeries.C 2 * PowerSeries.X ^ 14 +
        PowerSeries.X ^ 15 + PowerSeries.X ^ 16) * D4 := by
    rw [ydSeries_isTypeC4_inter_transpose]
  change rookPartSeries ℤ 4 * D4 = _
  rw [hsplit, sub_mul, add_mul, add_mul, sub_mul, mul_assoc (2 : PowerSeries ℤ),
    mul_assoc (2 : PowerSeries ℤ), hmA, hmAA, hmB, hmC, hmCC]
  have hc2 : PowerSeries.C (2 : ℤ) = (2 : PowerSeries ℤ) := map_ofNat PowerSeries.C 2
  rw [hc2]; dsimp only [D4]; ring

/-- Vanishing below `10`: `R_4(n) = 0` for all `n < 10`. -/
theorem rookPartCount_four_lt_ten {n : ℕ} (hn : n < 10) : rookPartCount 4 n = 0 :=
  rookPartCount_eq_zero_of_lt_triNum (by rw [triNum_def]; omega)

private noncomputable def denom4Poly : Polynomial ℤ :=
  (1 - Polynomial.X) * (1 - Polynomial.X ^ 2) * (1 - Polynomial.X ^ 3) * (1 - Polynomial.X ^ 4)

private noncomputable def num4Poly : Polynomial ℤ :=
  Polynomial.X ^ 10 *
    (1 + 4 * Polynomial.X + 6 * Polynomial.X ^ 2 + 7 * Polynomial.X ^ 3 +
      6 * Polynomial.X ^ 4 + 2 * Polynomial.X ^ 5 - 5 * Polynomial.X ^ 7 -
      5 * Polynomial.X ^ 8 - 5 * Polynomial.X ^ 9 + Polynomial.X ^ 11 +
      3 * Polynomial.X ^ 12 + 2 * Polynomial.X ^ 13 - Polynomial.X ^ 16)

private lemma rookPartSeries_four_mul_denom4Poly :
    rookPartSeries ℤ 4 * denom4Poly.toPowerSeries = num4Poly.toPowerSeries := by
  rw [denom4Poly, num4Poly]
  change rookPartSeries ℤ 4 * Polynomial.coeToPowerSeries.ringHom _ =
    Polynomial.coeToPowerSeries.ringHom _
  simp only [map_mul, map_add, map_sub, map_pow, map_one, map_ofNat,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  exact rookPartSeries_four_mul_denom

private lemma denom4Poly_div :
    ∃ (ms : List ℕ) (R : Polynomial ℤ),
      (∀ m ∈ ms, 1 ≤ m) ∧ denom4Poly * R = (ms.map fun m ↦ 1 - Polynomial.X ^ m).prod := by
  refine ⟨[1, 2, 3, 4], 1, fun m hm ↦ ?_, by simp [denom4Poly, mul_assoc]⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl <;> omega

/-- Absolute summability of `∑' n, R_4(n) q ^ n` for `‖q‖ < 1` in any complete normed field. -/
theorem summable_rookPartCount_four_mul_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (rookPartCount 4 n : 𝕜) * q ^ n := by
  have h := summable_coeff_mul_pow_of_mul_poly
    rookPartSeries_four_mul_denom4Poly denom4Poly_div hq
  exact h.congr fun n ↦ by rw [coeff_rookPartSeries_of_one_le ℤ (by decide) n, Int.cast_natCast]

/-- Shifted summability of `∑' n, R_4(n + 1) q ^ (n + 1)` for `‖q‖ < 1`. -/
theorem summable_rookPartCount_four_succ_mul_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (rookPartCount 4 (n + 1) : 𝕜) * q ^ (n + 1) :=
  (summable_nat_add_iff (f := fun n : ℕ ↦ (rookPartCount 4 n : 𝕜) * q ^ n) 1).mpr
    (summable_rookPartCount_four_mul_pow hq)

/-- Rational generating function for `rookPartCount 4` over any complete normed field `𝕜` at
`‖q‖ < 1` (`n ≥ 1`). -/
theorem tsum_rookPartCount_four_eq {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (rookPartCount 4 (n + 1) : 𝕜) * q ^ (n + 1)) =
      (q ^ 10 *
        (1 + 4 * q + 6 * q ^ 2 + 7 * q ^ 3 + 6 * q ^ 4 + 2 * q ^ 5 - 5 * q ^ 7 -
          5 * q ^ 8 - 5 * q ^ 9 + q ^ 11 + 3 * q ^ 12 + 2 * q ^ 13 - q ^ 16)) /
        ((1 - q) * (1 - q ^ 2) * (1 - q ^ 3) * (1 - q ^ 4)) := by
  have hDq : denom4Poly.eval₂ (Int.castRingHom 𝕜) q ≠ 0 := by
    simp only [denom4Poly, Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_one,
      Polynomial.eval₂_X, Polynomial.eval₂_pow]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (by simpa using one_sub_pow_ne_zero_of_norm_lt_one hq (m := 1) (by decide))
      (one_sub_pow_ne_zero_of_norm_lt_one hq (by decide)))
      (one_sub_pow_ne_zero_of_norm_lt_one hq (by decide)))
      (one_sub_pow_ne_zero_of_norm_lt_one hq (by decide))
  have htsum := tsum_coeff_succ_eq_div_of_mul_poly (coeff_rookPartSeries_zero ℤ 4)
    rookPartSeries_four_mul_denom4Poly denom4Poly_div hq hDq
  simp only [coeff_rookPartSeries_succ, Int.cast_natCast] at htsum
  rw [htsum, num4Poly, denom4Poly]
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_add, Polynomial.eval₂_sub,
    Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one, Polynomial.eval₂_ofNat]

/-- Zero-indexed variant of `tsum_rookPartCount_four_eq` (`n = 0..∞`). -/
theorem tsum_rookPartCount_four_nat_eq {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (rookPartCount 4 n : 𝕜) * q ^ n) =
      (q ^ 10 *
        (1 + 4 * q + 6 * q ^ 2 + 7 * q ^ 3 + 6 * q ^ 4 + 2 * q ^ 5 - 5 * q ^ 7 -
          5 * q ^ 8 - 5 * q ^ 9 + q ^ 11 + 3 * q ^ 12 + 2 * q ^ 13 - q ^ 16)) /
        ((1 - q) * (1 - q ^ 2) * (1 - q ^ 3) * (1 - q ^ 4)) := by
  have hsplit := (summable_rookPartCount_four_mul_pow hq).tsum_eq_zero_add
  rw [rookPartCount_zero_of_pos (by decide), Nat.cast_zero, zero_mul, zero_add] at hsplit
  rw [hsplit]
  exact tsum_rookPartCount_four_eq hq

end Papers.arxiv_2507_20260
