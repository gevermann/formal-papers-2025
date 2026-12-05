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
# Durfee-Triangle-5 Families and Classification

This module formalizes the three partition families (`isTypeA5`, `isTypeB5`, `isTypeC5`) and
their classification and disjointness properties from the proof of Theorem `\ref{F5T}` in
N. Guru Sharan, "Rook decomposition of the Partition function" (`arXiv:2507.20260v1`):

1. **Family predicates and APIs**: `isTypeA5`, `isTypeB5`, `isTypeC5`, their `DecidablePred`
   instances, `*_def` / `*_iff` unfolding lemmas, row-length characterizations
   (`isTypeA5_rowLen_iff`, `isTypeB5_rowLen_iff`, `isTypeC5_rowLen_iff`), transpose
   characterizations (`isTypeA5_transpose_iff`, `isTypeB5_transpose_iff`,
   `isTypeC5_transpose_iff`), and self-conjugate overlap characterizations
   (`isTypeA5_and_transpose_iff`, `isTypeB5_and_transpose_iff`,
   `isTypeC5_and_transpose_iff`).
2. **Classification and cross-disjointness**: `durfeeTriangle_eq_five_iff` decomposing
   `durfeeTriangle μ = 5` into the six families `A5, A5^c, B5, B5^c, C5, C5^c`, together with
   pairwise cross-disjointness theorems (`disjoint_isTypeA5_or_transpose_isTypeB5_or_transpose`,
   `disjoint_isTypeA5_or_transpose_isTypeC5_or_transpose`,
   `disjoint_isTypeB5_or_transpose_isTypeC5_or_transpose`,
   `disjoint_isTypeA5_or_transpose_isTypeB5_or_C5`).

All declarations are proved from standard Lean axioms.

## Source correspondence

Source: `rook_paper_int_seq.tex` (`arXiv:2507.20260v1`):

- Section 3 (`Generating functions`, Theorem `\ref{F5T}`, Figure `\ref{R_5Pic}`, L712–964 &
  L978): `isTypeA5`, `isTypeB5`, `isTypeC5`, `durfeeTriangle_eq_five_iff`, transpose/overlap
  characterizations, and cross-disjointness lemmas.

## Formalization notes

On L721 of `rook_paper_int_seq.tex` (proof of Theorem `\ref{F5T}`), the prose prints `"size 4"`
where Durfee triangle size `5` is intended.
-/

public section

namespace Papers.arxiv_2507_20260

open scoped Finset

/-! ### Family predicates, row-length characterizations, and transpose APIs -/

/-- Type A Young diagrams with Durfee triangle of size `5`: `durfeeTriangle μ = 5` and row `5`
is empty. -/
def isTypeA5 (μ : YoungDiagram) : Prop :=
  durfeeTriangle μ = 5 ∧ μ.rowLen 5 = 0

/-- Definitional unfolding of `isTypeA5`. -/
theorem isTypeA5_def (μ : YoungDiagram) :
    isTypeA5 μ ↔ durfeeTriangle μ = 5 ∧ μ.rowLen 5 = 0 :=
  Iff.rfl

/-- Characterization of `isTypeA5`. -/
theorem isTypeA5_iff {μ : YoungDiagram} :
    isTypeA5 μ ↔ durfeeTriangle μ = 5 ∧ μ.rowLen 5 = 0 :=
  Iff.rfl

instance instDecidablePredIsTypeA5 : DecidablePred isTypeA5 := fun μ ↦
  inferInstanceAs (Decidable (durfeeTriangle μ = 5 ∧ μ.rowLen 5 = 0))

/-- Type B Young diagrams with Durfee triangle of size `5`: `durfeeTriangle μ = 5`,
`6 ≤ μ.rowLen 0`, `1 ≤ μ.rowLen 5`, and `μ.rowLen 4 = 1`. -/
def isTypeB5 (μ : YoungDiagram) : Prop :=
  durfeeTriangle μ = 5 ∧ 6 ≤ μ.rowLen 0 ∧ 1 ≤ μ.rowLen 5 ∧ μ.rowLen 4 = 1

/-- Definitional unfolding of `isTypeB5`. -/
theorem isTypeB5_def (μ : YoungDiagram) :
    isTypeB5 μ ↔ durfeeTriangle μ = 5 ∧ 6 ≤ μ.rowLen 0 ∧ 1 ≤ μ.rowLen 5 ∧ μ.rowLen 4 = 1 :=
  Iff.rfl

/-- Characterization of `isTypeB5`. -/
theorem isTypeB5_iff {μ : YoungDiagram} :
    isTypeB5 μ ↔ durfeeTriangle μ = 5 ∧ 6 ≤ μ.rowLen 0 ∧ 1 ≤ μ.rowLen 5 ∧ μ.rowLen 4 = 1 :=
  Iff.rfl

instance instDecidablePredIsTypeB5 : DecidablePred isTypeB5 := fun μ ↦
  inferInstanceAs (Decidable (durfeeTriangle μ = 5 ∧ 6 ≤ μ.rowLen 0 ∧
    1 ≤ μ.rowLen 5 ∧ μ.rowLen 4 = 1))

/-- Type C Young diagrams with Durfee triangle of size `5`: `durfeeTriangle μ = 5`,
`6 ≤ μ.rowLen 0`, `5 ≤ μ.rowLen 1`, `2 ≤ μ.rowLen 4`, `1 ≤ μ.rowLen 5`, and
`μ.rowLen 3 = 2`. -/
def isTypeC5 (μ : YoungDiagram) : Prop :=
  durfeeTriangle μ = 5 ∧ 6 ≤ μ.rowLen 0 ∧ 5 ≤ μ.rowLen 1 ∧ 2 ≤ μ.rowLen 4 ∧
    1 ≤ μ.rowLen 5 ∧ μ.rowLen 3 = 2

/-- Definitional unfolding of `isTypeC5`. -/
theorem isTypeC5_def (μ : YoungDiagram) :
    isTypeC5 μ ↔
      durfeeTriangle μ = 5 ∧ 6 ≤ μ.rowLen 0 ∧ 5 ≤ μ.rowLen 1 ∧ 2 ≤ μ.rowLen 4 ∧
        1 ≤ μ.rowLen 5 ∧ μ.rowLen 3 = 2 :=
  Iff.rfl

/-- Characterization of `isTypeC5`. -/
theorem isTypeC5_iff {μ : YoungDiagram} :
    isTypeC5 μ ↔
      durfeeTriangle μ = 5 ∧ 6 ≤ μ.rowLen 0 ∧ 5 ≤ μ.rowLen 1 ∧ 2 ≤ μ.rowLen 4 ∧
        1 ≤ μ.rowLen 5 ∧ μ.rowLen 3 = 2 :=
  Iff.rfl

instance instDecidablePredIsTypeC5 : DecidablePred isTypeC5 := fun μ ↦
  inferInstanceAs (Decidable (durfeeTriangle μ = 5 ∧ 6 ≤ μ.rowLen 0 ∧
    5 ≤ μ.rowLen 1 ∧ 2 ≤ μ.rowLen 4 ∧ 1 ≤ μ.rowLen 5 ∧ μ.rowLen 3 = 2))

private lemma lt_colLen_iff_lt_rowLen (μ : YoungDiagram) (i j : ℕ) :
    i < μ.colLen j ↔ j < μ.rowLen i :=
  YoungDiagram.mem_iff_lt_colLen.symm.trans YoungDiagram.mem_iff_lt_rowLen

private lemma five_le_durfeeTriangle_iff {μ : YoungDiagram} :
    5 ≤ durfeeTriangle μ ↔
      5 ≤ μ.rowLen 0 ∧ 4 ≤ μ.rowLen 1 ∧ 3 ≤ μ.rowLen 2 ∧ 2 ≤ μ.rowLen 3 ∧ 1 ≤ μ.rowLen 4 := by
  rw [le_durfeeTriangle_iff_forall_rowLen]
  constructor
  · intro h
    exact ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide)⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩ i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with
      rfl | rfl | rfl | rfl | rfl <;> omega

private lemma not_six_le_durfeeTriangle_iff {μ : YoungDiagram} :
    ¬ 6 ≤ durfeeTriangle μ ↔
      μ.rowLen 0 < 6 ∨ μ.rowLen 1 < 5 ∨ μ.rowLen 2 < 4 ∨ μ.rowLen 3 < 3 ∨
        μ.rowLen 4 < 2 ∨ μ.rowLen 5 < 1 := by
  rw [le_durfeeTriangle_iff_forall_rowLen]
  push Not
  constructor
  · rintro ⟨i, hi, hlt⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · rintro (h | h | h | h | h | h)
    · exact ⟨0, by decide, h⟩
    · exact ⟨1, by decide, h⟩
    · exact ⟨2, by decide, h⟩
    · exact ⟨3, by decide, h⟩
    · exact ⟨4, by decide, h⟩
    · exact ⟨5, by decide, h⟩

private lemma durfeeTriangle_eq_five_rowLen_iff {μ : YoungDiagram} :
    durfeeTriangle μ = 5 ↔
      (5 ≤ μ.rowLen 0 ∧ 4 ≤ μ.rowLen 1 ∧ 3 ≤ μ.rowLen 2 ∧ 2 ≤ μ.rowLen 3 ∧
        1 ≤ μ.rowLen 4) ∧
      (μ.rowLen 0 = 5 ∨ μ.rowLen 1 = 4 ∨ μ.rowLen 2 = 3 ∨ μ.rowLen 3 = 2 ∨
        μ.rowLen 4 = 1 ∨ μ.rowLen 5 = 0) := by
  constructor
  · intro hd
    have h5 := five_le_durfeeTriangle_iff.mp hd.symm.le
    have hlt6 := not_six_le_durfeeTriangle_iff.mp (by omega : ¬ 6 ≤ durfeeTriangle μ)
    refine ⟨h5, ?_⟩
    rcases hlt6 with h | h | h | h | h | h
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))
  · rintro ⟨h5, hlt⟩
    have hge : 5 ≤ durfeeTriangle μ := five_le_durfeeTriangle_iff.mpr h5
    have hnot : ¬ 6 ≤ durfeeTriangle μ := by
      apply not_six_le_durfeeTriangle_iff.mpr
      rcases hlt with h | h | h | h | h | h
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))
    omega

/-- Row-length characterization of `isTypeA5`. -/
theorem isTypeA5_rowLen_iff {μ : YoungDiagram} :
    isTypeA5 μ ↔
      5 ≤ μ.rowLen 0 ∧ 4 ≤ μ.rowLen 1 ∧ 3 ≤ μ.rowLen 2 ∧ 2 ≤ μ.rowLen 3 ∧
        1 ≤ μ.rowLen 4 ∧ μ.rowLen 5 = 0 := by
  rw [isTypeA5_iff, durfeeTriangle_eq_five_rowLen_iff]
  constructor
  · rintro ⟨⟨h5, _⟩, h0⟩
    exact ⟨h5.1, h5.2.1, h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2, h0⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩
    exact ⟨⟨⟨h0, h1, h2, h3, h4⟩, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h5))))⟩, h5⟩

/-- Row-length characterization of `isTypeB5`. -/
theorem isTypeB5_rowLen_iff {μ : YoungDiagram} :
    isTypeB5 μ ↔
      6 ≤ μ.rowLen 0 ∧ 4 ≤ μ.rowLen 1 ∧ 3 ≤ μ.rowLen 2 ∧ 2 ≤ μ.rowLen 3 ∧
        μ.rowLen 4 = 1 ∧ 1 ≤ μ.rowLen 5 := by
  rw [isTypeB5_iff, durfeeTriangle_eq_five_rowLen_iff]
  constructor
  · rintro ⟨⟨h5, _⟩, h0, h5pos, h4⟩
    exact ⟨h0, h5.2.1, h5.2.2.1, h5.2.2.2.1, h4, h5pos⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩
    exact ⟨⟨⟨by omega, h1, h2, h3, by omega⟩,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))⟩, h0, h5, h4⟩

/-- Row-length characterization of `isTypeC5`. -/
theorem isTypeC5_rowLen_iff {μ : YoungDiagram} :
    isTypeC5 μ ↔
      6 ≤ μ.rowLen 0 ∧ 5 ≤ μ.rowLen 1 ∧ 3 ≤ μ.rowLen 2 ∧ μ.rowLen 3 = 2 ∧
        μ.rowLen 4 = 2 ∧ 1 ≤ μ.rowLen 5 := by
  have hanti : μ.rowLen 4 ≤ μ.rowLen 3 := μ.rowLen_anti 3 4 (by decide)
  rw [isTypeC5_iff, durfeeTriangle_eq_five_rowLen_iff]
  constructor
  · rintro ⟨⟨h5, _⟩, h0, h1, h4, h5pos, h3⟩
    exact ⟨h0, h1, h5.2.2.1, h3, by omega, h5pos⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩
    exact ⟨⟨⟨by omega, by omega, h2, by omega, by omega⟩,
      Or.inr (Or.inr (Or.inr (Or.inl h3)))⟩, h0, h1, by omega, h5, h3⟩

/-- Characterization of `isTypeA5 μ.transpose` in terms of `μ`. -/
theorem isTypeA5_transpose_iff {μ : YoungDiagram} :
    isTypeA5 μ.transpose ↔ durfeeTriangle μ = 5 ∧ μ.rowLen 0 = 5 := by
  rw [isTypeA5_iff, durfeeTriangle_transpose, YoungDiagram.rowLen_transpose]
  have h05 := lt_colLen_iff_lt_rowLen μ 0 5
  constructor
  · rintro ⟨hd, hc⟩
    have hge : 5 ≤ μ.rowLen 0 := (five_le_durfeeTriangle_iff.mp hd.symm.le).1
    exact ⟨hd, by omega⟩
  · rintro ⟨hd, hr⟩
    exact ⟨hd, by omega⟩

/-- Characterization of `isTypeB5 μ.transpose` in terms of `μ`. -/
theorem isTypeB5_transpose_iff {μ : YoungDiagram} :
    isTypeB5 μ.transpose ↔
      durfeeTriangle μ = 5 ∧ 6 ≤ μ.rowLen 0 ∧ 1 ≤ μ.rowLen 5 ∧ μ.rowLen 1 = 4 := by
  rw [isTypeB5_iff, durfeeTriangle_transpose, YoungDiagram.rowLen_transpose,
    YoungDiagram.rowLen_transpose, YoungDiagram.rowLen_transpose]
  have h50 := lt_colLen_iff_lt_rowLen μ 5 0
  have h05 := lt_colLen_iff_lt_rowLen μ 0 5
  have h04 := lt_colLen_iff_lt_rowLen μ 0 4
  have h14 := lt_colLen_iff_lt_rowLen μ 1 4
  constructor
  · rintro ⟨hd, hc0, hc5, hc4⟩
    have hge : 4 ≤ μ.rowLen 1 := (five_le_durfeeTriangle_iff.mp hd.symm.le).2.1
    exact ⟨hd, by omega, by omega, by omega⟩
  · rintro ⟨hd, hr0, hr5, hr1⟩
    exact ⟨hd, by omega, by omega, by omega⟩

/-- Characterization of `isTypeC5 μ.transpose` in terms of `μ`. -/
theorem isTypeC5_transpose_iff {μ : YoungDiagram} :
    isTypeC5 μ.transpose ↔
      durfeeTriangle μ = 5 ∧ 6 ≤ μ.rowLen 0 ∧ 5 ≤ μ.rowLen 1 ∧ 2 ≤ μ.rowLen 4 ∧
        1 ≤ μ.rowLen 5 ∧ μ.rowLen 2 = 3 := by
  rw [isTypeC5_iff, durfeeTriangle_transpose, YoungDiagram.rowLen_transpose,
    YoungDiagram.rowLen_transpose, YoungDiagram.rowLen_transpose,
    YoungDiagram.rowLen_transpose, YoungDiagram.rowLen_transpose]
  have h50 := lt_colLen_iff_lt_rowLen μ 5 0
  have h41 := lt_colLen_iff_lt_rowLen μ 4 1
  have h14 := lt_colLen_iff_lt_rowLen μ 1 4
  have h05 := lt_colLen_iff_lt_rowLen μ 0 5
  have h13 := lt_colLen_iff_lt_rowLen μ 1 3
  have h23 := lt_colLen_iff_lt_rowLen μ 2 3
  constructor
  · rintro ⟨hd, hc0, hc1, hc4, hc5, hc3⟩
    have hge : 3 ≤ μ.rowLen 2 := (five_le_durfeeTriangle_iff.mp hd.symm.le).2.2.1
    exact ⟨hd, by omega, by omega, by omega, by omega, by omega⟩
  · rintro ⟨hd, hr0, hr1, hr4, hr5, hr2⟩
    exact ⟨hd, by omega, by omega, by omega, by omega, by omega⟩

/-- Overlap characterization for `isTypeA5 μ ∧ isTypeA5 μ.transpose` (`m = 0` in Type A5). -/
theorem isTypeA5_and_transpose_iff {μ : YoungDiagram} :
    isTypeA5 μ ∧ isTypeA5 μ.transpose ↔
      durfeeTriangle μ = 5 ∧ μ.rowLen 0 = 5 ∧ μ.rowLen 5 = 0 := by
  rw [isTypeA5_iff, isTypeA5_transpose_iff]; tauto

/-- Overlap characterization for `isTypeB5 μ ∧ isTypeB5 μ.transpose` (`ℓ = 0` in Type B5). -/
theorem isTypeB5_and_transpose_iff {μ : YoungDiagram} :
    isTypeB5 μ ∧ isTypeB5 μ.transpose ↔
      durfeeTriangle μ = 5 ∧ 6 ≤ μ.rowLen 0 ∧ μ.rowLen 1 = 4 ∧
        μ.rowLen 4 = 1 ∧ 1 ≤ μ.rowLen 5 := by
  rw [isTypeB5_iff, isTypeB5_transpose_iff]; tauto

/-- Overlap characterization for `isTypeC5 μ ∧ isTypeC5 μ.transpose` (`r = 0` in Type C5). -/
theorem isTypeC5_and_transpose_iff {μ : YoungDiagram} :
    isTypeC5 μ ∧ isTypeC5 μ.transpose ↔
      durfeeTriangle μ = 5 ∧ 6 ≤ μ.rowLen 0 ∧ 5 ≤ μ.rowLen 1 ∧ μ.rowLen 2 = 3 ∧
        μ.rowLen 3 = 2 ∧ 2 ≤ μ.rowLen 4 ∧ 1 ≤ μ.rowLen 5 := by
  rw [isTypeC5_iff, isTypeC5_transpose_iff]; tauto

/-! ### Complete classification and cross-disjointness for Durfee triangle `5` -/

/-- Every Young diagram with Durfee triangle size `5` belongs to at least one of the six
families `A5, A5^c, B5, B5^c, C5, C5^c`. -/
theorem durfeeTriangle_eq_five_iff (μ : YoungDiagram) :
    durfeeTriangle μ = 5 ↔
      isTypeA5 μ ∨ isTypeA5 μ.transpose ∨
      isTypeB5 μ ∨ isTypeB5 μ.transpose ∨
      isTypeC5 μ ∨ isTypeC5 μ.transpose := by
  constructor
  · intro hd
    obtain ⟨⟨h0, h1, h2, h3, h4⟩, hlt⟩ := durfeeTriangle_eq_five_rowLen_iff.mp hd
    by_cases h5 : μ.rowLen 5 = 0
    · exact Or.inl (isTypeA5_iff.mpr ⟨hd, h5⟩)
    · by_cases hr0 : μ.rowLen 0 = 5
      · exact Or.inr (Or.inl (isTypeA5_transpose_iff.mpr ⟨hd, hr0⟩))
      · by_cases hr4 : μ.rowLen 4 = 1
        · exact Or.inr (Or.inr (Or.inl (isTypeB5_iff.mpr ⟨hd, by omega, by omega, hr4⟩)))
        · by_cases hr1 : μ.rowLen 1 = 4
          · exact Or.inr (Or.inr (Or.inr (Or.inl
              (isTypeB5_transpose_iff.mpr ⟨hd, by omega, by omega, hr1⟩))))
          · by_cases hr3 : μ.rowLen 3 = 2
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                (isTypeC5_iff.mpr ⟨hd, by omega, by omega, by omega, by omega, hr3⟩)))))
            · have hr2 : μ.rowLen 2 = 3 := by
                rcases hlt with h | h | h | h | h | h
                · exact absurd h hr0
                · exact absurd h hr1
                · exact h
                · exact absurd h hr3
                · exact absurd h hr4
                · exact absurd h h5
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                (isTypeC5_transpose_iff.mpr ⟨hd, by omega, by omega, by omega, by omega, hr2⟩)))))
  · rintro (h | h | h | h | h | h)
    · exact (isTypeA5_iff.mp h).1
    · exact (isTypeA5_transpose_iff.mp h).1
    · exact (isTypeB5_iff.mp h).1
    · exact (isTypeB5_transpose_iff.mp h).1
    · exact (isTypeC5_iff.mp h).1
    · exact (isTypeC5_transpose_iff.mp h).1

/-- `{A5, A5^c}` is disjoint from `{B5, B5^c}`. -/
theorem disjoint_isTypeA5_or_transpose_isTypeB5_or_transpose (μ : YoungDiagram) :
    ¬ ((isTypeA5 μ ∨ isTypeA5 μ.transpose) ∧ (isTypeB5 μ ∨ isTypeB5 μ.transpose)) := by
  rw [isTypeA5_iff, isTypeA5_transpose_iff, isTypeB5_iff, isTypeB5_transpose_iff]
  rintro ⟨hA, hB⟩
  rcases hA with ⟨_, hA⟩ | ⟨_, hA⟩ <;> rcases hB with ⟨_, hB⟩ | ⟨_, hB⟩ <;> omega

/-- `{A5, A5^c}` is disjoint from `{C5, C5^c}`. -/
theorem disjoint_isTypeA5_or_transpose_isTypeC5_or_transpose (μ : YoungDiagram) :
    ¬ ((isTypeA5 μ ∨ isTypeA5 μ.transpose) ∧ (isTypeC5 μ ∨ isTypeC5 μ.transpose)) := by
  rw [isTypeA5_iff, isTypeA5_transpose_iff, isTypeC5_iff, isTypeC5_transpose_iff]
  rintro ⟨hA, hC⟩
  rcases hA with ⟨_, hA⟩ | ⟨_, hA⟩ <;> rcases hC with ⟨_, hC⟩ | ⟨_, hC⟩ <;> omega

/-- `{B5, B5^c}` is disjoint from `{C5, C5^c}`. -/
theorem disjoint_isTypeB5_or_transpose_isTypeC5_or_transpose (μ : YoungDiagram) :
    ¬ ((isTypeB5 μ ∨ isTypeB5 μ.transpose) ∧ (isTypeC5 μ ∨ isTypeC5 μ.transpose)) := by
  rw [isTypeB5_iff, isTypeB5_transpose_iff, isTypeC5_iff, isTypeC5_transpose_iff]
  rintro ⟨hB, hC⟩
  rcases hB with ⟨_, hB⟩ | ⟨_, hB⟩ <;> rcases hC with ⟨_, hC⟩ | ⟨_, hC⟩ <;> omega

/-- `{A5, A5^c}` is disjoint from `{B5, B5^c, C5, C5^c}`. -/
theorem disjoint_isTypeA5_or_transpose_isTypeB5_or_C5 (μ : YoungDiagram) :
    ¬ ((isTypeA5 μ ∨ isTypeA5 μ.transpose) ∧
      ((isTypeB5 μ ∨ isTypeB5 μ.transpose) ∨ (isTypeC5 μ ∨ isTypeC5 μ.transpose))) := by
  intro ⟨hA, hBC⟩
  rcases hBC with hB | hC
  · exact disjoint_isTypeA5_or_transpose_isTypeB5_or_transpose μ ⟨hA, hB⟩
  · exact disjoint_isTypeA5_or_transpose_isTypeC5_or_transpose μ ⟨hA, hC⟩

end Papers.arxiv_2507_20260
