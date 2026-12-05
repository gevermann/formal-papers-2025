module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Reiher and Bjarne Schülke, "Minimum degree in simplicial complexes",
arXiv:2501.01294 (v1), https://arxiv.org/abs/2501.01294. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Combinatorics.Colex
public import Papers.arxiv_2501_01294.UpperBounds

import Mathlib.Combinatorics.SetFamily.KruskalKatona
import Mathlib.Tactic.Positivity

/-!
# Variants of Katona's Theorem and Frankl's Lower Bound

Formalization of Section 3.2 (and the exact threshold evaluations for `2 ^ d - 1` and `2 ^ d - 2`
from Section 1) of Christian Reiher and Bjarne Schülke, *Minimum degree in simplicial complexes*
(`arXiv:2501.01294v1`).

## Main declarations

- `Papers.arxiv_2501_01294.IsColexInitSegOn`, `Papers.arxiv_2501_01294.colexInitSegOn`,
  `Papers.arxiv_2501_01294.colexInitSeg`, `Papers.arxiv_2501_01294.colexInitSegLayer`:
  colexicographic initial segments of `{F : Finset ℕ | #F ∈ M}`, all finite subsets of `ℕ`, and
  the `m`-uniform layer `{F : Finset ℕ | #F = m}`, together with explicit evaluations at powers of
  `2` and uniform layers.
- `Papers.arxiv_2501_01294.lShadow`,
  `Papers.arxiv_2501_01294.card_lShadow_colexInitSegLayer_le`,
  `Papers.arxiv_2501_01294.isColexInitSegOn_lShadow_colexInitSegLayer`: the `ℓ`-shadow operator
  and the Kruskal–Katona theorem on `Finset ℕ`.
- `Papers.arxiv_2501_01294.IsMComplex`,
  `Papers.arxiv_2501_01294.IsMComplex.biUnion_colexInitSegLayer`: `M`-complexes and preservation
  of the `M`-complex property under layerwise replacement by colexicographic initial segments.
- `Papers.arxiv_2501_01294.weighted_katona_sum`,
  `Papers.arxiv_2501_01294.IsMComplex.weighted_katona`: the weighted Kruskal–Katona inequality for
  `M`-complexes in both polymorphic elementwise form and `finsum` layerwise form.
- `Papers.arxiv_2501_01294.beta`, `Papers.arxiv_2501_01294.beta_le_alpha`,
  `Papers.arxiv_2501_01294.sum_powerset_inv_card_add_one`,
  `Papers.arxiv_2501_01294.beta_two_pow_sub_one`,
  `Papers.arxiv_2501_01294.alpha_two_pow_sub_one_eq`,
  `Papers.arxiv_2501_01294.beta_two_pow_sub_two`,
  `Papers.arxiv_2501_01294.alpha_two_pow_sub_two_eq`: Frankl's lower bound `β(m) ≤ α(m)` and the
  exact formulas for `α(2 ^ d - 1)` and `α(2 ^ d - 2)`.

## Source correspondence

- `main.tex`, Section 1:
  - `\eqref{eq:Franklresult}`: `alpha_two_pow_sub_one_eq`.
  - `\eqref{eq:FranklWatanaberesult}`: `alpha_two_pow_sub_two_eq`.
- Section 3.2 (lines 953–1140):
  - Definition 3.5: `IsColexInitSegOn`, `colexInitSegOn`, `colexInitSeg`,
    `colexInitSegLayer`.
  - Lines 972–982 (`ℓ`-shadow and Kruskal–Katona): `lShadow`,
    `card_lShadow_colexInitSegLayer_le`, `isColexInitSegOn_lShadow_colexInitSegLayer`.
  - Definition 3.6: `IsMComplex`, `isMComplex_univ_iff`,
    `isMComplex_atLeastTwo_iff`.
  - Remark 3.7: `IsMComplex.biUnion_colexInitSegLayer`.
  - Lemma 3.8 (`\label{lem:Katona}`, `\eqref{eq:weightedKatona}`): `weighted_katona_sum`,
    `IsMComplex.weighted_katona`.
  - Lemma 3.9: `beta`, `beta_le_alpha`.
  - Example 3.10: `colexInitSeg_two_pow`, `sum_powerset_inv_card_add_one`,
    `beta_two_pow_sub_one`, `alpha_two_pow_sub_one_eq`.
  - Example 3.11: `colexInitSeg_two_pow_sub_one`, `beta_two_pow_sub_two`,
    `alpha_two_pow_sub_two_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Colex

namespace Papers.arxiv_2501_01294

section ColexInitSeg

/-- A finite family `𝒜` of finite subsets of `ℕ` is an initial segment of the colexicographic order
restricted to sets whose cardinality lies in `M`. -/
def IsColexInitSegOn (M : Set ℕ) (𝒜 : Finset (Finset ℕ)) : Prop :=
  (∀ A ∈ 𝒜, #A ∈ M) ∧
    ∀ ⦃A B : Finset ℕ⦄, A ∈ 𝒜 → #B ∈ M → toColex B < toColex A → B ∈ 𝒜

/-- Definitional unfolding of `IsColexInitSegOn`. -/
theorem isColexInitSegOn_def (M : Set ℕ) (𝒜 : Finset (Finset ℕ)) :
    IsColexInitSegOn M 𝒜 ↔
      (∀ A ∈ 𝒜, #A ∈ M) ∧
        ∀ ⦃A B : Finset ℕ⦄, A ∈ 𝒜 → #B ∈ M → toColex B < toColex A → B ∈ 𝒜 :=
  Iff.rfl

@[simp, grind =]
theorem isColexInitSegOn_iff {M : Set ℕ} {𝒜 : Finset (Finset ℕ)} :
    IsColexInitSegOn M 𝒜 ↔
      (∀ A ∈ 𝒜, #A ∈ M) ∧
        ∀ ⦃A B : Finset ℕ⦄, A ∈ 𝒜 → #B ∈ M → toColex B < toColex A → B ∈ 𝒜 :=
  Iff.rfl

/-- The empty family is trivially a colexicographic initial segment for any `M`. -/
theorem isColexInitSegOn_empty (M : Set ℕ) :
    IsColexInitSegOn M (∅ : Finset (Finset ℕ)) := by
  simp [isColexInitSegOn_def]

/-- Any two colexicographic initial segments on the same cardinality set `M` are nested. -/
theorem IsColexInitSegOn.total {M : Set ℕ} {𝒜₁ 𝒜₂ : Finset (Finset ℕ)}
    (h₁ : IsColexInitSegOn M 𝒜₁) (h₂ : IsColexInitSegOn M 𝒜₂) :
    𝒜₁ ⊆ 𝒜₂ ∨ 𝒜₂ ⊆ 𝒜₁ := by
  by_contra h
  push Not at h
  obtain ⟨A, hA₁, hA₂⟩ := Finset.not_subset.mp h.1
  obtain ⟨B, hB₂, hB₁⟩ := Finset.not_subset.mp h.2
  rcases lt_trichotomy (toColex A) (toColex B) with hAB | hEq | hBA
  · exact hA₂ (h₂.2 hB₂ (h₁.1 A hA₁) hAB)
  · exact hB₁ (toColex_inj.mp hEq ▸ hA₁)
  · exact hB₁ (h₁.2 hA₁ (h₂.1 B hB₂) hBA)

/-- If two colexicographic initial segments on `M` satisfy `#𝒜₁ ≤ #𝒜₂`, then `𝒜₁ ⊆ 𝒜₂`. -/
theorem IsColexInitSegOn.subset_of_card_le {M : Set ℕ} {𝒜₁ 𝒜₂ : Finset (Finset ℕ)}
    (h₁ : IsColexInitSegOn M 𝒜₁) (h₂ : IsColexInitSegOn M 𝒜₂) (hcard : #𝒜₁ ≤ #𝒜₂) :
    𝒜₁ ⊆ 𝒜₂ := by
  rcases h₁.total h₂ with hsub | hsub
  · exact hsub
  · exact (Finset.eq_of_subset_of_card_le hsub hcard).symm.subset

/-- Two colexicographic initial segments on `M` of equal cardinality coincide. -/
theorem IsColexInitSegOn.eq_of_card_eq {M : Set ℕ} {𝒜₁ 𝒜₂ : Finset (Finset ℕ)}
    (h₁ : IsColexInitSegOn M 𝒜₁) (h₂ : IsColexInitSegOn M 𝒜₂) (hcard : #𝒜₁ = #𝒜₂) :
    𝒜₁ = 𝒜₂ :=
  Finset.eq_of_subset_of_card_le (h₁.subset_of_card_le h₂ hcard.le) hcard.ge

/-- Intersecting a colexicographic initial segment on `M` with the `m`-uniform layer yields a
colexicographic initial segment on `{m}`. -/
theorem IsColexInitSegOn.filter_card_eq {M : Set ℕ} {𝒜 : Finset (Finset ℕ)}
    (h𝒜 : IsColexInitSegOn M 𝒜) (m : ℕ) :
    IsColexInitSegOn {m} (𝒜.filter (#· = m)) := by
  by_cases hm : m ∈ M
  · refine ⟨fun A hA ↦ (Finset.mem_filter.mp hA).2, fun A B hA hB hBA ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hB
    exact Finset.mem_filter.mpr ⟨h𝒜.2 (Finset.mem_filter.mp hA).1 (hB ▸ hm) hBA, hB⟩
  · have hemp : 𝒜.filter (#· = m) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro A hA hcard
      exact hm (hcard ▸ h𝒜.1 A hA)
    rw [hemp]
    exact isColexInitSegOn_empty {m}

/-- Filtering `(Finset.range d).powerset` by `#· ∈ M` gives a colexicographic initial segment on
`M`. -/
theorem isColexInitSegOn_powerset_filter (M : Set ℕ) [DecidablePred (· ∈ M)] (d : ℕ) :
    IsColexInitSegOn M ((Finset.range d).powerset.filter (#· ∈ M)) := by
  refine ⟨fun A hA ↦ (Finset.mem_filter.mp hA).2, fun A B hA hBM hBA ↦ ?_⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hA ⊢
  refine ⟨fun x hx ↦ ?_, hBM⟩
  rw [Finset.mem_range]
  exact Colex.forall_lt_mono hBA.le (fun y hy ↦ Finset.mem_range.mp (hA.1 hy)) x hx

/-- The colexicographic initial segment `ℛ_M(ℓ)` consisting of the first `ℓ` finite subsets of `ℕ`
whose cardinality belongs to `M` (saturating if fewer than `ℓ` such subsets exist). -/
noncomputable def colexInitSegOn (M : Set ℕ) : ℕ → Finset (Finset ℕ)
  | 0 => ∅
  | ℓ + 1 => by
      classical
      exact
        if h : ∃ n : ℕ, #(Finset.equivBitIndices n) ∈ M ∧
            Finset.equivBitIndices n ∉ colexInitSegOn M ℓ then
          insert (Finset.equivBitIndices (Nat.find h)) (colexInitSegOn M ℓ)
        else
          colexInitSegOn M ℓ

@[simp]
theorem colexInitSegOn_zero (M : Set ℕ) :
    colexInitSegOn M 0 = ∅ :=
  rfl

/-- Successor step of `colexInitSegOn`. -/
theorem colexInitSegOn_succ (M : Set ℕ) (ℓ : ℕ) :
    colexInitSegOn M (ℓ + 1) = by
      classical
      exact
        if h : ∃ n : ℕ, #(Finset.equivBitIndices n) ∈ M ∧
            Finset.equivBitIndices n ∉ colexInitSegOn M ℓ then
          insert (Finset.equivBitIndices (Nat.find h)) (colexInitSegOn M ℓ)
        else
          colexInitSegOn M ℓ :=
  rfl

/-- `colexInitSegOn M ℓ` is always a colexicographic initial segment on `M`. -/
theorem isColexInitSegOn_colexInitSegOn (M : Set ℕ) (ℓ : ℕ) :
    IsColexInitSegOn M (colexInitSegOn M ℓ) := by
  induction ℓ with
  | zero => exact isColexInitSegOn_empty M
  | succ ℓ ih =>
    classical
    rw [colexInitSegOn_succ]
    split_ifs with h
    · have hspec := Nat.find_spec h
      refine ⟨fun A hA ↦ ?_, fun A B hA hBM hBA ↦ ?_⟩
      · rcases Finset.mem_insert.mp hA with rfl | hA
        · exact hspec.1
        · exact ih.1 A hA
      · rcases Finset.mem_insert.mp hA with rfl | hA
        · refine Finset.mem_insert_of_mem ?_
          by_contra hBnot
          have hlt : Finset.equivBitIndices.symm B < Nat.find h := by
            have hcolex : Finset.orderIsoColex (Finset.equivBitIndices.symm B) <
                Finset.orderIsoColex (Nat.find h) := by
              simpa [Finset.orderIsoColex_apply] using hBA
            exact Finset.orderIsoColex.lt_iff_lt.mp hcolex
          exact Nat.find_min h hlt ⟨by simpa using hBM, by simpa using hBnot⟩
        · exact Finset.mem_insert_of_mem (ih.2 hA hBM hBA)
    · exact ih

/-- `colexInitSegOn M` is monotone with respect to inclusion. -/
theorem colexInitSegOn_mono {M : Set ℕ} {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂) :
    colexInitSegOn M ℓ₁ ⊆ colexInitSegOn M ℓ₂ := by
  induction h with
  | refl => exact Subset.rfl
  | @step k _ ih =>
    refine ih.trans ?_
    classical
    rw [colexInitSegOn_succ]
    split_ifs
    · exact Finset.subset_insert _ _
    · exact Subset.rfl

/-- For every `ℓ`, `#(colexInitSegOn M ℓ) ≤ ℓ`. -/
theorem card_colexInitSegOn_le (M : Set ℕ) (ℓ : ℕ) :
    #(colexInitSegOn M ℓ) ≤ ℓ := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    classical
    rw [colexInitSegOn_succ]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (Nat.find_spec h).2]
      exact Nat.add_le_add_right ih 1
    · exact ih.trans (Nat.le_succ ℓ)

/-- Whenever there exists a finite family `ℱ` of sets with cardinalities in `M` and `ℓ ≤ #ℱ`,
`colexInitSegOn M ℓ` has cardinality `ℓ`. -/
theorem card_colexInitSegOn_of_exists {M : Set ℕ} {ℓ : ℕ} {ℱ : Finset (Finset ℕ)}
    (hM : ∀ A ∈ ℱ, #A ∈ M) (hℓ : ℓ ≤ #ℱ) :
    #(colexInitSegOn M ℓ) = ℓ := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    have ih' : #(colexInitSegOn M ℓ) = ℓ := ih (Nat.le_of_succ_le hℓ)
    have hexists : ∃ n : ℕ, #(Finset.equivBitIndices n) ∈ M ∧
        Finset.equivBitIndices n ∉ colexInitSegOn M ℓ := by
      have hnot_sub : ¬ℱ ⊆ colexInitSegOn M ℓ := by
        intro hsub
        have hcard := Finset.card_le_card hsub
        omega
      obtain ⟨A, hAℱ, hAnot⟩ := Finset.not_subset.mp hnot_sub
      refine ⟨Finset.equivBitIndices.symm A, ?_, ?_⟩
      · simpa using hM A hAℱ
      · simpa using hAnot
    classical
    rw [colexInitSegOn_succ, dite_eq_left hexists,
      Finset.card_insert_of_notMem (Nat.find_spec hexists).2, ih']

/-- Whenever `M` contains a positive integer, `#(colexInitSegOn M ℓ) = ℓ` for every `ℓ : ℕ`. -/
theorem card_colexInitSegOn_of_pos_mem {M : Set ℕ} (hM : ∃ m ∈ M, 1 ≤ m) (ℓ : ℕ) :
    #(colexInitSegOn M ℓ) = ℓ := by
  obtain ⟨m, hmM, hm1⟩ := hM
  let f : ℕ → Finset ℕ := fun i ↦ insert (m - 1 + i) (Finset.range (m - 1))
  have hfinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hmem : m - 1 + i ∈ f j := hij ▸ Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hmem with hEq | hlt
    · omega
    · rw [Finset.mem_range] at hlt
      omega
  let ℱ : Finset (Finset ℕ) := (Finset.range ℓ).image f
  have hcardℱ : #ℱ = ℓ := by
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_range]
  refine card_colexInitSegOn_of_exists (ℱ := ℱ) (fun A hA ↦ ?_) hcardℱ.ge
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
  have hnot : m - 1 + i ∉ Finset.range (m - 1) := by
    rw [Finset.mem_range]
    omega
  have hcard : #(f i) = m := by
    dsimp only [f]
    rw [Finset.card_insert_of_notMem hnot, Finset.card_range]
    omega
  exact hcard ▸ hmM

/-- Every colexicographic initial segment `𝒜` on `M` equals `colexInitSegOn M #𝒜`. -/
theorem IsColexInitSegOn.eq_colexInitSegOn {M : Set ℕ} {𝒜 : Finset (Finset ℕ)}
    (h𝒜 : IsColexInitSegOn M 𝒜) :
    𝒜 = colexInitSegOn M #𝒜 :=
  h𝒜.eq_of_card_eq (isColexInitSegOn_colexInitSegOn M #𝒜)
    (card_colexInitSegOn_of_exists h𝒜.1 le_rfl).symm

/-- The colexicographic initial segment `ℛ(ℓ)` of the first `ℓ` finite subsets of `ℕ`. -/
noncomputable def colexInitSeg (ℓ : ℕ) : Finset (Finset ℕ) :=
  colexInitSegOn Set.univ ℓ

/-- Definitional unfolding of `colexInitSeg`. -/
theorem colexInitSeg_def (ℓ : ℕ) :
    colexInitSeg ℓ = colexInitSegOn Set.univ ℓ :=
  rfl

@[simp]
theorem colexInitSeg_zero : colexInitSeg 0 = ∅ :=
  rfl

/-- `colexInitSeg ℓ` is a colexicographic initial segment on `Set.univ`. -/
theorem isColexInitSegOn_colexInitSeg (ℓ : ℕ) :
    IsColexInitSegOn Set.univ (colexInitSeg ℓ) :=
  isColexInitSegOn_colexInitSegOn Set.univ ℓ

/-- `colexInitSeg ℓ` has cardinality `ℓ`. -/
@[simp]
theorem card_colexInitSeg (ℓ : ℕ) :
    #(colexInitSeg ℓ) = ℓ :=
  card_colexInitSegOn_of_pos_mem ⟨1, Set.mem_univ 1, le_rfl⟩ ℓ

/-- `colexInitSeg` is monotone with respect to inclusion. -/
theorem colexInitSeg_mono {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂) :
    colexInitSeg ℓ₁ ⊆ colexInitSeg ℓ₂ :=
  colexInitSegOn_mono h

/-- `colexInitSeg ℓ` is the image of `{0, ..., ℓ - 1}` under `Finset.equivBitIndices`. -/
theorem colexInitSeg_eq_map_range (ℓ : ℕ) :
    colexInitSeg ℓ = (Finset.range ℓ).map Finset.equivBitIndices.toEmbedding := by
  refine (isColexInitSegOn_colexInitSeg ℓ).eq_of_card_eq ?_ ?_
  · refine ⟨fun _ _ ↦ Set.mem_univ _, fun A B hA _ hBA ↦ ?_⟩
    rw [Finset.mem_map] at hA ⊢
    obtain ⟨n, hn, rfl⟩ := hA
    rw [Finset.mem_range] at hn
    refine ⟨Finset.equivBitIndices.symm B, Finset.mem_range.mpr ?_, by simp⟩
    have hlt : Finset.orderIsoColex (Finset.equivBitIndices.symm B) < Finset.orderIsoColex n := by
      simpa [Finset.orderIsoColex_apply] using hBA
    exact (Finset.orderIsoColex.lt_iff_lt.mp hlt).trans hn
  · rw [card_colexInitSeg, Finset.card_map, Finset.card_range]

/-- The `m`-uniform colexicographic initial segment `ℛ_m(ℓ)` consisting of the first `ℓ` subsets
of `ℕ` of cardinality `m`. -/
noncomputable def colexInitSegLayer (m ℓ : ℕ) : Finset (Finset ℕ) :=
  colexInitSegOn {m} ℓ

/-- Definitional unfolding of `colexInitSegLayer`. -/
theorem colexInitSegLayer_def (m ℓ : ℕ) :
    colexInitSegLayer m ℓ = colexInitSegOn {m} ℓ :=
  rfl

@[simp]
theorem colexInitSegLayer_zero (m : ℕ) :
    colexInitSegLayer m 0 = ∅ :=
  rfl

/-- `colexInitSegLayer m ℓ` is a colexicographic initial segment on `{m}`. -/
theorem isColexInitSegOn_colexInitSegLayer (m ℓ : ℕ) :
    IsColexInitSegOn {m} (colexInitSegLayer m ℓ) :=
  isColexInitSegOn_colexInitSegOn {m} ℓ

/-- Every element of `colexInitSegLayer m ℓ` has cardinality `m`. -/
theorem card_eq_of_mem_colexInitSegLayer {m ℓ : ℕ} {A : Finset ℕ}
    (hA : A ∈ colexInitSegLayer m ℓ) :
    #A = m :=
  (isColexInitSegOn_colexInitSegLayer m ℓ).1 A hA

/-- `colexInitSegLayer m` is monotone in `ℓ`. -/
theorem colexInitSegLayer_mono {m ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂) :
    colexInitSegLayer m ℓ₁ ⊆ colexInitSegLayer m ℓ₂ :=
  colexInitSegOn_mono h

/-- For `1 ≤ m`, `#(colexInitSegLayer m ℓ) = ℓ` for all `ℓ : ℕ`. -/
theorem card_colexInitSegLayer_of_pos {m : ℕ} (hm : 1 ≤ m) (ℓ : ℕ) :
    #(colexInitSegLayer m ℓ) = ℓ :=
  card_colexInitSegOn_of_pos_mem ⟨m, Set.mem_singleton m, hm⟩ ℓ

/-- When `m = 0` and `ℓ ≤ 1`, `#(colexInitSegLayer 0 ℓ) = ℓ`. -/
theorem card_colexInitSegLayer_zero_of_le_one {ℓ : ℕ} (hℓ : ℓ ≤ 1) :
    #(colexInitSegLayer 0 ℓ) = ℓ :=
  card_colexInitSegOn_of_exists (ℱ := {∅})
    (fun A hA ↦ by rw [Finset.mem_singleton.mp hA]; simp)
    (by simpa using hℓ)

/-- Whenever `ℱ : Finset (Finset ℕ)` is `m`-uniform, `#(colexInitSegLayer m #ℱ) = #ℱ`. -/
theorem card_colexInitSegLayer_card {m : ℕ} {ℱ : Finset (Finset ℕ)}
    (hℱ : ∀ F ∈ ℱ, #F = m) :
    #(colexInitSegLayer m #ℱ) = #ℱ :=
  card_colexInitSegOn_of_exists hℱ le_rfl

/-- For every nonnegative integer `d`, `ℛ(2 ^ d) = 𝒫([d])`. -/
theorem colexInitSeg_two_pow (d : ℕ) :
    colexInitSeg (2 ^ d) = (Finset.range d).powerset := by
  have hinit : IsColexInitSegOn Set.univ (Finset.range d).powerset := by
    simpa using isColexInitSegOn_powerset_filter Set.univ d
  refine (isColexInitSegOn_colexInitSeg (2 ^ d)).eq_of_card_eq hinit ?_
  rw [card_colexInitSeg, Finset.card_powerset, Finset.card_range]

/-- For every nonnegative integer `d`, `ℛ(2 ^ d - 1) = 𝒫([d]) \ {[d]}`. -/
theorem colexInitSeg_two_pow_sub_one (d : ℕ) :
    colexInitSeg (2 ^ d - 1) = (Finset.range d).powerset.erase (Finset.range d) := by
  set V := Finset.range d
  have hinit : IsColexInitSegOn Set.univ (V.powerset.erase V) := by
    refine ⟨fun _ _ ↦ Set.mem_univ _, fun A B hA _ hBA ↦ ?_⟩
    rw [Finset.mem_erase, Finset.mem_powerset] at hA ⊢
    have hBV : B ⊆ V := fun x hx ↦ by
      rw [Finset.mem_range]
      exact Colex.forall_lt_mono hBA.le (fun y hy ↦ Finset.mem_range.mp (hA.2 hy)) x hx
    refine ⟨fun hEq ↦ ?_, hBV⟩
    subst hEq
    exact not_le.mpr hBA (Colex.toColex_le_toColex_of_subset hA.2)
  refine (isColexInitSegOn_colexInitSeg (2 ^ d - 1)).eq_of_card_eq hinit ?_
  rw [card_colexInitSeg, Finset.card_erase_of_mem (Finset.mem_powerset_self V),
    Finset.card_powerset, Finset.card_range]

/-- The `1`-uniform initial segment `ℛ_1(D)` consists of the singletons `{i}` for `i < D`. -/
theorem colexInitSegLayer_one (D : ℕ) :
    colexInitSegLayer 1 D = (Finset.range D).image (fun i ↦ ({i} : Finset ℕ)) := by
  have hinit : IsColexInitSegOn {1} ((Finset.range D).image (fun i ↦ ({i} : Finset ℕ))) := by
    refine ⟨fun A hA ↦ ?_, fun A B hA hB hBA ↦ ?_⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
      exact Finset.card_singleton i
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hA
      rw [Finset.mem_range] at hi
      obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hB
      rw [Colex.singleton_lt_singleton] at hBA
      exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (hBA.trans hi), rfl⟩
  refine (isColexInitSegOn_colexInitSegLayer 1 D).eq_of_card_eq hinit ?_
  rw [card_colexInitSegLayer_of_pos le_rfl,
    Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_range]

/-- For `1 ≤ d` and `k ≤ d`, the `(d - 1)`-uniform initial segment `ℛ_{d - 1}(k)` consists of
`[d] \ {i}` for `d - k ≤ i < d`. -/
theorem colexInitSegLayer_pred_of_le {d k : ℕ} (hd : 1 ≤ d) (hk : k ≤ d) :
    colexInitSegLayer (d - 1) k =
      (Finset.Ico (d - k) d).image (fun i ↦ (Finset.range d).erase i) := by
  set V := Finset.range d
  have hinit : IsColexInitSegOn {d - 1} ((Finset.Ico (d - k) d).image (V.erase ·)) := by
    refine ⟨fun A hA ↦ ?_, fun A B hA hB hBA ↦ ?_⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hA
      rw [Finset.mem_Ico] at hi
      rw [Set.mem_singleton_iff, Finset.card_erase_of_mem (Finset.mem_range.mpr hi.2),
        Finset.card_range]
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hA
      rw [Finset.mem_Ico] at hi
      rw [Set.mem_singleton_iff] at hB
      have hBV : B ⊆ V := fun x hx ↦ by
        rw [Finset.mem_range]
        exact Colex.forall_lt_mono hBA.le
          (fun y hy ↦ Finset.mem_range.mp (Finset.erase_subset i V hy)) x hx
      have hcard_sdiff : #(V \ B) = 1 := by
        rw [Finset.card_sdiff_of_subset hBV, Finset.card_range, hB]
        omega
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard_sdiff
      have hjV : j ∈ V := by
        have hmem : j ∈ V \ B := hj ▸ Finset.mem_singleton_self j
        exact (Finset.mem_sdiff.mp hmem).1
      have hjnotB : j ∉ B := by
        have hmem : j ∈ V \ B := hj ▸ Finset.mem_singleton_self j
        exact (Finset.mem_sdiff.mp hmem).2
      have hBeq : B = V.erase j := by
        apply Finset.eq_of_subset_of_card_le (Finset.subset_erase.mpr ⟨hBV, hjnotB⟩)
        rw [Finset.card_erase_of_mem hjV, Finset.card_range, hB]
      rw [hBeq, Colex.erase_lt_erase hjV (Finset.mem_range.mpr hi.2)] at hBA
      have hjlt : j < d := Finset.mem_range.mp hjV
      exact hBeq ▸ Finset.mem_image.mpr ⟨j, Finset.mem_Ico.mpr ⟨by omega, hjlt⟩, rfl⟩
  have hinj : Set.InjOn (V.erase ·) ↑(Finset.Ico (d - k) d) := by
    intro i hi j hj hEq
    rw [Finset.mem_coe, Finset.mem_Ico] at hi hj
    dsimp only at hEq
    by_contra hij
    have hmem : j ∈ V.erase i :=
      Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_range.mpr hj.2⟩
    rw [hEq] at hmem
    exact Finset.notMem_erase j V hmem
  have hcard_rhs : #((Finset.Ico (d - k) d).image (V.erase ·)) = k := by
    rw [Finset.card_image_of_injOn hinj, Nat.card_Ico]
    omega
  refine (isColexInitSegOn_colexInitSegLayer (d - 1) k).eq_of_card_eq hinit ?_
  rw [colexInitSegLayer_def, card_colexInitSegOn_of_exists hinit.1 hcard_rhs.ge, hcard_rhs]

end ColexInitSeg

section LShadow

/-- The `ℓ`-shadow `∂_ℓ ℱ = {F' ⊆ F : F ∈ ℱ ∧ |F'| = ℓ}` of a finite family of finite sets. -/
def lShadow {α : Type*} [DecidableEq α] (ℓ : ℕ) (ℱ : Finset (Finset α)) : Finset (Finset α) :=
  ℱ.biUnion (fun F ↦ F.powersetCard ℓ)

/-- Definitional unfolding of `lShadow`. -/
theorem lShadow_def {α : Type*} [DecidableEq α] (ℓ : ℕ) (ℱ : Finset (Finset α)) :
    lShadow ℓ ℱ = ℱ.biUnion (fun F ↦ F.powersetCard ℓ) :=
  rfl

@[simp, grind =]
theorem mem_lShadow_iff {α : Type*} [DecidableEq α] {ℓ : ℕ} {ℱ : Finset (Finset α)}
    {F' : Finset α} :
    F' ∈ lShadow ℓ ℱ ↔ ∃ F ∈ ℱ, F' ⊆ F ∧ #F' = ℓ := by
  simp [lShadow_def, Finset.mem_powersetCard]

@[simp]
theorem lShadow_empty {α : Type*} [DecidableEq α] (ℓ : ℕ) :
    lShadow ℓ (∅ : Finset (Finset α)) = ∅ :=
  rfl

/-- `lShadow ℓ` is monotone with respect to family inclusion. -/
theorem lShadow_mono {α : Type*} [DecidableEq α] {ℓ : ℕ} {ℱ₁ ℱ₂ : Finset (Finset α)}
    (h : ℱ₁ ⊆ ℱ₂) :
    lShadow ℓ ℱ₁ ⊆ lShadow ℓ ℱ₂ := by
  intro F' hF'
  obtain ⟨F, hF, hsub, hcard⟩ := mem_lShadow_iff.mp hF'
  exact mem_lShadow_iff.mpr ⟨F, h hF, hsub, hcard⟩

private lemma liftToFin_mem {N : ℕ} (𝒜 : Finset (Finset ℕ))
    (hN : ∀ A ∈ 𝒜, ∀ x ∈ A, x < N) :
    ∃ 𝒜' : Finset (Finset (Fin N)),
      𝒜'.image (Finset.image Fin.val) = 𝒜 ∧ #𝒜' = #𝒜 := by
  let liftSet : Finset ℕ → Finset (Fin N) := fun A ↦ (Finset.univ : Finset (Fin N)).filter (↑· ∈ A)
  have hleft : ∀ A ∈ 𝒜, (liftSet A).image Fin.val = A := by
    intro A hA
    ext x
    simp only [liftSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hx
      exact ⟨⟨x, hN A hA x hx⟩, hx, rfl⟩
  let 𝒜' := 𝒜.image liftSet
  have hinj_val : Function.Injective (Finset.image (Fin.val : Fin N → ℕ)) := by
    intro S₁ S₂ hEq
    ext i
    have hmem := Finset.ext_iff.mp hEq i.val
    simpa [Fin.val_injective.eq_iff] using hmem
  have himg : 𝒜'.image (Finset.image Fin.val) = 𝒜 := by
    ext A
    simp only [𝒜', Finset.mem_image]
    constructor
    · rintro ⟨S, ⟨B, hB, rfl⟩, rfl⟩
      rwa [hleft B hB]
    · intro hA
      exact ⟨liftSet A, ⟨A, hA, rfl⟩, hleft A hA⟩
  refine ⟨𝒜', himg, ?_⟩
  have hcard : #(𝒜'.image (Finset.image Fin.val)) = #𝒜' :=
    Finset.card_image_of_injective _ hinj_val
  rw [← hcard, himg]

private lemma image_val_shadow_iterate {N k m : ℕ} (𝒜' : Finset (Finset (Fin N)))
    (hSized : (𝒜' : Set (Finset (Fin N))).Sized m) (hk : k ≤ m) :
    (Finset.shadow^[k] 𝒜').image (Finset.image Fin.val) =
      lShadow (m - k) (𝒜'.image (Finset.image Fin.val)) := by
  ext B
  simp only [Finset.mem_image, Finset.mem_shadow_iterate_iff_exists_mem_card_add, mem_lShadow_iff]
  constructor
  · rintro ⟨T, ⟨S, hS, hTS, hcardS⟩, rfl⟩
    have hSm : #S = m := hSized hS
    have hcardT : #T = m - k := by omega
    refine ⟨S.image Fin.val, ⟨S, hS, rfl⟩, Finset.image_subset_image hTS, ?_⟩
    rw [Finset.card_image_of_injective _ Fin.val_injective, hcardT]
  · rintro ⟨A, ⟨S, hS, rfl⟩, hBA, hcardB⟩
    let T : Finset (Fin N) := S.filter (↑· ∈ B)
    have hTS : T ⊆ S := Finset.filter_subset _ S
    have himgT : T.image Fin.val = B := by
      ext x
      simp only [T, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨i, ⟨_, hiB⟩, rfl⟩
        exact hiB
      · intro hxB
        obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp (hBA hxB)
        exact ⟨i, ⟨hiS, hxB⟩, rfl⟩
    have hcardT : #T = m - k := by
      have hc := Finset.card_image_of_injective T Fin.val_injective
      rw [himgT, hcardB] at hc
      exact hc.symm
    have hSm : #S = m := hSized hS
    exact ⟨T, ⟨S, hS, hTS, by omega⟩, himgT⟩

private lemma exists_strict_bound (𝒜 : Finset (Finset ℕ)) :
    ∃ N : ℕ, ∀ A ∈ 𝒜, ∀ x ∈ A, x < N := by
  refine ⟨(𝒜.biUnion id).sup id + 1, fun A hA x hx ↦ ?_⟩
  have hxU : x ∈ 𝒜.biUnion id := Finset.mem_biUnion.mpr ⟨A, hA, hx⟩
  have hle : x ≤ (𝒜.biUnion id).sup id := Finset.le_sup (f := id) hxU
  exact Nat.lt_succ_of_le hle

private lemma isInitSeg_of_image_val {N r : ℕ} {𝒞' : Finset (Finset (Fin N))}
    (hinit : IsColexInitSegOn {r} (𝒞'.image (Finset.image Fin.val))) :
    Colex.IsInitSeg 𝒞' r := by
  refine ⟨fun S hS ↦ ?_, fun S T hS ⟨hTS, hcardT⟩ ↦ ?_⟩
  · have hmem : S.image Fin.val ∈ 𝒞'.image (Finset.image Fin.val) :=
      Finset.mem_image_of_mem _ hS
    have hc := hinit.1 _ hmem
    rwa [Set.mem_singleton_iff, Finset.card_image_of_injective _ Fin.val_injective] at hc
  · have hSmem : S.image Fin.val ∈ 𝒞'.image (Finset.image Fin.val) :=
      Finset.mem_image_of_mem _ hS
    have hlt : toColex (T.image Fin.val) < toColex (S.image Fin.val) :=
      (Colex.toColex_image_lt_toColex_image Fin.val_strictMono).mpr hTS
    have hcard_img : #(T.image Fin.val) ∈ ({r} : Set ℕ) := by
      rw [Set.mem_singleton_iff, Finset.card_image_of_injective _ Fin.val_injective]
      exact hcardT
    have hTmem := hinit.2 hSmem hcard_img hlt
    obtain ⟨T', hT', hEq⟩ := Finset.mem_image.mp hTmem
    have hinj : Function.Injective (Finset.image (Fin.val : Fin N → ℕ)) := by
      intro U₁ U₂ hU
      ext i
      simpa [Fin.val_injective.eq_iff] using Finset.ext_iff.mp hU i.val
    rwa [hinj hEq] at hT'

private lemma isColexInitSegOn_of_isInitSeg {N r : ℕ} {𝒟' : Finset (Finset (Fin N))}
    (hinit : Colex.IsInitSeg 𝒟' r) :
    IsColexInitSegOn {r} (𝒟'.image (Finset.image Fin.val)) := by
  refine ⟨fun A hA ↦ ?_, fun A B hA hB hBA ↦ ?_⟩
  · obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hA
    rw [Set.mem_singleton_iff, Finset.card_image_of_injective _ Fin.val_injective]
    exact hinit.1 hS
  · obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hA
    rw [Set.mem_singleton_iff] at hB
    have hBN : ∀ x ∈ B, x < N :=
      Colex.forall_lt_mono hBA.le (fun y hy ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
        exact i.isLt)
    let T : Finset (Fin N) := (Finset.univ : Finset (Fin N)).filter (↑· ∈ B)
    have himgT : T.image Fin.val = B := by
      ext x
      simp only [T, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi, hEq⟩ ↦ hEq ▸ hi, fun hx ↦ ⟨⟨x, hBN x hx⟩, hx, rfl⟩⟩
    have hlt : toColex T < toColex S := by
      rw [← Colex.toColex_image_lt_toColex_image Fin.val_strictMono, himgT]
      exact hBA
    have hcardT : #T = r := by
      have hc := Finset.card_image_of_injective T Fin.val_injective
      rw [himgT, hB] at hc
      exact hc.symm
    exact Finset.mem_image.mpr ⟨T, hinit.2 hS ⟨hlt, hcardT⟩, himgT⟩

/-- The `ℓ`-shadow of an `m`-uniform colexicographic initial segment (`ℓ ≤ m`) is an `ℓ`-uniform
colexicographic initial segment. -/
theorem isColexInitSegOn_lShadow_colexInitSegLayer {ℓ m : ℕ} (hℓm : ℓ ≤ m) (k : ℕ) :
    IsColexInitSegOn {ℓ} (lShadow ℓ (colexInitSegLayer m k)) := by
  set 𝒞 := colexInitSegLayer m k
  obtain ⟨N, hN⟩ := exists_strict_bound 𝒞
  obtain ⟨𝒞', himg𝒞, _⟩ := liftToFin_mem 𝒞 hN
  have hinit𝒞' : Colex.IsInitSeg 𝒞' m :=
    isInitSeg_of_image_val (himg𝒞.symm ▸ isColexInitSegOn_colexInitSegLayer m k)
  have hiter : ∀ j : ℕ, Colex.IsInitSeg (Finset.shadow^[j] 𝒞') (m - j) := by
    intro j
    induction j with
    | zero => simpa using hinit𝒞'
    | succ j ih =>
      rw [Function.iterate_succ_apply', Nat.sub_succ]
      exact ih.shadow
  have hshadow := isColexInitSegOn_of_isInitSeg (hiter (m - ℓ))
  rw [image_val_shadow_iterate 𝒞' hinit𝒞'.1 (Nat.sub_le m ℓ), himg𝒞,
    Nat.sub_sub_self hℓm] at hshadow
  exact hshadow

/-- Kruskal–Katona theorem on `Finset ℕ`: for `ℓ ≤ m` and any finite `m`-uniform family
`ℱ : Finset (Finset ℕ)`, `#(lShadow ℓ (colexInitSegLayer m #ℱ)) ≤ #(lShadow ℓ ℱ)`. -/
theorem card_lShadow_colexInitSegLayer_le {ℓ m : ℕ} (hℓm : ℓ ≤ m)
    {ℱ : Finset (Finset ℕ)} (hℱ : ∀ F ∈ ℱ, #F = m) :
    #(lShadow ℓ (colexInitSegLayer m #ℱ)) ≤ #(lShadow ℓ ℱ) := by
  set 𝒞 := colexInitSegLayer m #ℱ
  obtain ⟨N, hN⟩ := exists_strict_bound (ℱ ∪ 𝒞)
  obtain ⟨ℱ', himgℱ, hcardℱ⟩ := liftToFin_mem ℱ
    (fun A hA ↦ hN A (Finset.mem_union_left _ hA))
  obtain ⟨𝒞', himg𝒞, hcard𝒞⟩ := liftToFin_mem 𝒞
    (fun A hA ↦ hN A (Finset.mem_union_right _ hA))
  have hinit𝒞' : Colex.IsInitSeg 𝒞' m :=
    isInitSeg_of_image_val (himg𝒞.symm ▸ isColexInitSegOn_colexInitSegLayer m #ℱ)
  have hSizedℱ' : (ℱ' : Set (Finset (Fin N))).Sized m := by
    intro S hS
    have hmem : S.image Fin.val ∈ ℱ := himgℱ ▸ Finset.mem_image_of_mem _ hS
    have hc := hℱ _ hmem
    rwa [Finset.card_image_of_injective _ Fin.val_injective] at hc
  have hle_card : #𝒞' ≤ #ℱ' := by
    rw [hcard𝒞, hcardℱ]
    exact card_colexInitSegOn_le {m} #ℱ
  have hkk := Finset.iterated_kk (k := m - ℓ) hSizedℱ' hle_card hinit𝒞'
  have hinj : Function.Injective (Finset.image (Fin.val : Fin N → ℕ)) := by
    intro U₁ U₂ hU
    ext i
    simpa [Fin.val_injective.eq_iff] using Finset.ext_iff.mp hU i.val
  have hc1 : #(lShadow ℓ 𝒞) = #(Finset.shadow^[m - ℓ] 𝒞') := by
    have hEq := image_val_shadow_iterate 𝒞' hinit𝒞'.1 (Nat.sub_le m ℓ)
    rw [himg𝒞, Nat.sub_sub_self hℓm] at hEq
    rw [← hEq, Finset.card_image_of_injective _ hinj]
  have hc2 : #(lShadow ℓ ℱ) = #(Finset.shadow^[m - ℓ] ℱ') := by
    have hEq := image_val_shadow_iterate ℱ' hSizedℱ' (Nat.sub_le m ℓ)
    rw [himgℱ, Nat.sub_sub_self hℓm] at hEq
    rw [← hEq, Finset.card_image_of_injective _ hinj]
  rw [hc1, hc2]
  exact hkk

end LShadow

section MComplexAndKatona

/-- An `M`-complex (`M : Set ℕ`) on vertex type `α`: a non-empty finite collection `𝒦` of finite
sets whose cardinalities lie in `M` and that is closed under subsets whose cardinality lies in
`M`. -/
def IsMComplex (M : Set ℕ) {α : Type*} (𝒦 : Finset (Finset α)) : Prop :=
  𝒦.Nonempty ∧ (∀ x ∈ 𝒦, #x ∈ M) ∧
    ∀ ⦃x y : Finset α⦄, y ∈ 𝒦 → x ⊆ y → #x ∈ M → x ∈ 𝒦

/-- Definitional unfolding of `IsMComplex`. -/
theorem isMComplex_def (M : Set ℕ) {α : Type*} (𝒦 : Finset (Finset α)) :
    IsMComplex M 𝒦 ↔
      𝒦.Nonempty ∧ (∀ x ∈ 𝒦, #x ∈ M) ∧
        ∀ ⦃x y : Finset α⦄, y ∈ 𝒦 → x ⊆ y → #x ∈ M → x ∈ 𝒦 :=
  Iff.rfl

/-- `Set.univ`-complexes coincide with non-empty downward-closed finite set families (simplicial
complexes). -/
theorem isMComplex_univ_iff {α : Type*} {𝒦 : Finset (Finset α)} :
    IsMComplex Set.univ 𝒦 ↔
      𝒦.Nonempty ∧ ∀ ⦃x y : Finset α⦄, y ∈ 𝒦 → x ⊆ y → x ∈ 𝒦 := by
  simp [isMComplex_def]

/-- `{m : ℕ | 2 ≤ m}`-complexes coincide with non-empty mountains. -/
theorem isMComplex_atLeastTwo_iff {α : Type*} {𝒦 : Finset (Finset α)} :
    IsMComplex {m : ℕ | 2 ≤ m} 𝒦 ↔
      𝒦.Nonempty ∧ (∀ x ∈ 𝒦, 2 ≤ #x) ∧
        ∀ ⦃x y : Finset α⦄, y ∈ 𝒦 → x ⊆ y → 2 ≤ #x → x ∈ 𝒦 := by
  simp [isMComplex_def]

/-- Every finite simplicial complex `𝒮` has edge family satisfying `IsMComplex Set.univ`. -/
theorem FinSimplicialComplex.isMComplex_edges {α : Type*} (𝒮 : FinSimplicialComplex α) :
    IsMComplex Set.univ 𝒮.edges :=
  isMComplex_univ_iff.mpr ⟨𝒮.nonempty, fun _ _ hy hxy ↦ 𝒮.down_closed hy hxy⟩

/-- Layerwise replacement of a (possibly empty) `M`-downward-closed family `ℱ : Finset (Finset ℕ)`
by colexicographic initial segments preserves layer cardinalities and `M`-downward closure. -/
theorem biUnion_colexInitSegLayer_spec {M : Set ℕ} {ℱ : Finset (Finset ℕ)}
    (hM : ∀ x ∈ ℱ, #x ∈ M)
    (hdown : ∀ ⦃x y : Finset ℕ⦄, y ∈ ℱ → x ⊆ y → #x ∈ M → x ∈ ℱ) :
    let ℱ' := (ℱ.image Finset.card).biUnion (fun m ↦ colexInitSegLayer m #(ℱ.filter (#· = m)))
    (∀ x ∈ ℱ', #x ∈ M) ∧
      (∀ ⦃x y : Finset ℕ⦄, y ∈ ℱ' → x ⊆ y → #x ∈ M → x ∈ ℱ') ∧
      (∀ m : ℕ, ℱ'.filter (#· = m) = colexInitSegLayer m #(ℱ.filter (#· = m))) ∧
      (∀ m : ℕ, #(ℱ'.filter (#· = m)) = #(ℱ.filter (#· = m))) ∧
      #ℱ' = #ℱ := by
  intro ℱ'
  have hlayer : ∀ m : ℕ, ℱ'.filter (#· = m) = colexInitSegLayer m #(ℱ.filter (#· = m)) := by
    intro m
    by_cases hm : m ∈ ℱ.image Finset.card
    · ext A
      simp only [ℱ', Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨m', _, hAm'⟩, rfl⟩
        have hEq := card_eq_of_mem_colexInitSegLayer hAm'
        rwa [hEq]
      · intro hAm
        exact ⟨⟨m, hm, hAm⟩, card_eq_of_mem_colexInitSegLayer hAm⟩
    · have hfilt_empty : ℱ.filter (#· = m) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro A hA hcard
        exact hm (Finset.mem_image.mpr ⟨A, hA, hcard⟩)
      rw [hfilt_empty, Finset.card_empty, colexInitSegLayer_zero, Finset.filter_eq_empty_iff]
      intro A hA hcard
      obtain ⟨m', hm', hAm'⟩ := Finset.mem_biUnion.mp hA
      have hEq := card_eq_of_mem_colexInitSegLayer hAm'
      exact hm (hcard ▸ hEq ▸ hm')
  have hcard_layer : ∀ m : ℕ, #(ℱ'.filter (#· = m)) = #(ℱ.filter (#· = m)) := by
    intro m
    rw [hlayer m]
    exact card_colexInitSegLayer_card (fun F hF ↦ (Finset.mem_filter.mp hF).2)
  have hM' : ∀ x ∈ ℱ', #x ∈ M := by
    intro x hx
    obtain ⟨m, hm, hxm⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hm
    rw [card_eq_of_mem_colexInitSegLayer hxm]
    exact hM y hy
  have hdown' : ∀ ⦃x y : Finset ℕ⦄, y ∈ ℱ' → x ⊆ y → #x ∈ M → x ∈ ℱ' := by
    intro x y hy hxy hxM
    obtain ⟨m, hm_img, hym⟩ := Finset.mem_biUnion.mp hy
    have hym_card : #y = m := card_eq_of_mem_colexInitSegLayer hym
    set ℓ := #x
    have hℓm : ℓ ≤ m := hym_card ▸ Finset.card_le_card hxy
    have hx_shad : x ∈ lShadow ℓ (colexInitSegLayer m #(ℱ.filter (#· = m))) :=
      mem_lShadow_iff.mpr ⟨y, hym, hxy, rfl⟩
    have hshad_sub : lShadow ℓ (ℱ.filter (#· = m)) ⊆ ℱ.filter (#· = ℓ) := by
      intro z hz
      obtain ⟨w, hw, hzw, hcardz⟩ := mem_lShadow_iff.mp hz
      exact Finset.mem_filter.mpr
        ⟨hdown (Finset.mem_filter.mp hw).1 hzw (hcardz.symm ▸ hxM), hcardz⟩
    have hcard_le : #(lShadow ℓ (colexInitSegLayer m #(ℱ.filter (#· = m)))) ≤
        #(colexInitSegLayer ℓ #(ℱ.filter (#· = ℓ))) := by
      have hkk := card_lShadow_colexInitSegLayer_le hℓm
        (ℱ := ℱ.filter (#· = m)) (fun F hF ↦ (Finset.mem_filter.mp hF).2)
      have hc := Finset.card_le_card hshad_sub
      have hcl := card_colexInitSegLayer_card
        (ℱ := ℱ.filter (#· = ℓ)) (fun F hF ↦ (Finset.mem_filter.mp hF).2)
      omega
    have hsub_init : lShadow ℓ (colexInitSegLayer m #(ℱ.filter (#· = m))) ⊆
        colexInitSegLayer ℓ #(ℱ.filter (#· = ℓ)) :=
      (isColexInitSegOn_lShadow_colexInitSegLayer hℓm _).subset_of_card_le
        (isColexInitSegOn_colexInitSegLayer ℓ _) hcard_le
    have hx_layer : x ∈ colexInitSegLayer ℓ #(ℱ.filter (#· = ℓ)) := hsub_init hx_shad
    have hne : (ℱ.filter (#· = ℓ)).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Finset.card_empty, colexInitSegLayer_zero] at hx_layer
      exact Finset.notMem_empty x hx_layer
    obtain ⟨u, hu⟩ := hne
    rw [Finset.mem_filter] at hu
    exact Finset.mem_biUnion.mpr ⟨ℓ, Finset.mem_image.mpr ⟨u, hu.1, hu.2⟩, hx_layer⟩
  have hcard_tot : #ℱ' = #ℱ := by
    have h1 := Finset.card_eq_sum_card_image Finset.card ℱ'
    have h2 := Finset.card_eq_sum_card_image Finset.card ℱ
    have himg_eq : ℱ'.image Finset.card = ℱ.image Finset.card := by
      ext m
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨A, hA, rfl⟩
        have hpos : 0 < #(ℱ'.filter (#· = #A)) :=
          Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, rfl⟩⟩
        rw [hcard_layer #A, Finset.card_pos] at hpos
        obtain ⟨B, hB⟩ := hpos
        exact ⟨B, (Finset.mem_filter.mp hB).1, (Finset.mem_filter.mp hB).2⟩
      · rintro ⟨B, hB, rfl⟩
        have hpos : 0 < #(ℱ.filter (#· = #B)) :=
          Finset.card_pos.mpr ⟨B, Finset.mem_filter.mpr ⟨hB, rfl⟩⟩
        rw [← hcard_layer #B, Finset.card_pos] at hpos
        obtain ⟨A, hA⟩ := hpos
        exact ⟨A, (Finset.mem_filter.mp hA).1, (Finset.mem_filter.mp hA).2⟩
    rw [h1, h2, himg_eq]
    exact Finset.sum_congr rfl fun m _ ↦ hcard_layer m
  exact ⟨hM', hdown', hlayer, hcard_layer, hcard_tot⟩

/-- If `ℱ : Finset (Finset ℕ)` is an `M`-complex, then replacing each uniform layer `ℱ ∩ ℕ^{(m)}`
by `ℛ_m(|ℱ ∩ ℕ^{(m)}|)` yields an `M`-complex with identical layer cardinalities. -/
theorem IsMComplex.biUnion_colexInitSegLayer {M : Set ℕ} {ℱ : Finset (Finset ℕ)}
    (hℱ : IsMComplex M ℱ) :
    let ℱ' := (ℱ.image Finset.card).biUnion (fun m ↦ colexInitSegLayer m #(ℱ.filter (#· = m)))
    IsMComplex M ℱ' ∧ ∀ m : ℕ, #(ℱ'.filter (#· = m)) = #(ℱ.filter (#· = m)) := by
  intro ℱ'
  obtain ⟨hM', hdown', _, hcard_layer, hcard_tot⟩ := biUnion_colexInitSegLayer_spec hℱ.2.1 hℱ.2.2
  have hne' : ℱ'.Nonempty := by
    rw [← Finset.card_pos, hcard_tot]
    exact hℱ.1.card_pos
  exact ⟨⟨hne', hM', hdown'⟩, hcard_layer⟩

private lemma exists_top_elements {x : Finset ℕ} {m : ℕ} (hm1 : 1 ≤ m) (hmx : m < #x) :
    ∃ (y : Finset ℕ) (hy : y.Nonempty),
      y ⊆ x ∧ #y = m ∧ ∀ a ∈ x \ y, a < y.min' hy := by
  have haux : ∀ (d : ℕ) (s : Finset ℕ), #s - m = d → 1 ≤ m → m ≤ #s →
      ∃ (y : Finset ℕ) (hy : y.Nonempty),
        y ⊆ s ∧ #y = m ∧ ∀ a ∈ s \ y, a < y.min' hy := by
    intro d
    induction d with
    | zero =>
      intro s hd hm_pos hms
      have hEq : #s = m := by omega
      refine ⟨s, Finset.card_pos.mp (hEq.symm ▸ hm_pos), Subset.rfl, hEq, fun a ha ↦ ?_⟩
      simp at ha
    | succ d ih =>
      intro s hd hm_pos hms
      have hlt : m < #s := by omega
      have hsne : s.Nonempty := Finset.card_pos.mp (hm_pos.trans hlt.le)
      let u := s.min' hsne
      have hu : u ∈ s := s.min'_mem hsne
      let s' := s.erase u
      have hcards' : #s' = #s - 1 := Finset.card_erase_of_mem hu
      obtain ⟨y, hy, hys', hycard, hmin⟩ := ih s' (by omega) hm_pos (by omega)
      refine ⟨y, hy, hys'.trans (Finset.erase_subset u s), hycard, fun a ha ↦ ?_⟩
      rw [Finset.mem_sdiff] at ha
      by_cases hau : a = u
      · rw [hau]
        have hmin_mem : y.min' hy ∈ s' := hys' (y.min'_mem hy)
        rw [Finset.mem_erase] at hmin_mem
        exact (s.min'_le (y.min' hy) hmin_mem.2).lt_of_ne hmin_mem.1.symm
      · exact hmin a (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hau, ha.1⟩, ha.2⟩)
  exact haux (#x - m) x rfl hm1 hmx.le

open scoped symmDiff in
private lemma claim_layer_ge_of_colex_layers {M : Set ℕ} {ℱ : Finset (Finset ℕ)}
    (hM : ∀ x ∈ ℱ, #x ∈ M)
    (hdown : ∀ ⦃x y : Finset ℕ⦄, y ∈ ℱ → x ⊆ y → #x ∈ M → x ∈ ℱ)
    (hlayer : ∀ m : ℕ, IsColexInitSegOn {m} (ℱ.filter (#· = m)))
    {m mStar : ℕ} (hmM : m ∈ M) (hmm : m ≤ mStar)
    (hgt : #((colexInitSegOn M #ℱ).filter (#· = mStar)) < #(ℱ.filter (#· = mStar))) :
    #((colexInitSegOn M #ℱ).filter (#· = m)) ≤ #(ℱ.filter (#· = m)) := by
  set ℛ := colexInitSegOn M #ℱ
  have hℛ : IsColexInitSegOn M ℛ := isColexInitSegOn_colexInitSegOn M #ℱ
  rcases eq_or_lt_of_le hmm with rfl | hlt_m
  · exact hgt.le
  · have hnot_sub : ¬ℱ.filter (#· = mStar) ⊆ ℛ.filter (#· = mStar) := fun hsub ↦
      not_le.mpr hgt (Finset.card_le_card hsub)
    obtain ⟨x, hx_mem, hx_not⟩ := Finset.not_subset.mp hnot_sub
    have hxℱ : x ∈ ℱ := (Finset.mem_filter.mp hx_mem).1
    have hxcard : #x = mStar := (Finset.mem_filter.mp hx_mem).2
    have hxnotℛ : x ∉ ℛ := fun h ↦ hx_not (Finset.mem_filter.mpr ⟨h, hxcard⟩)
    rcases Nat.eq_zero_or_pos m with rfl | hm1
    · have hempℱ : (∅ : Finset ℕ) ∈ ℱ.filter (#· = 0) :=
        Finset.mem_filter.mpr ⟨hdown hxℱ (Finset.empty_subset x) hmM, Finset.card_empty⟩
      have hsub0 : ℛ.filter (#· = 0) ⊆ {∅} := by
        intro z hz
        rw [Finset.mem_singleton, ← Finset.card_eq_zero]
        exact (Finset.mem_filter.mp hz).2
      have hle1 : #(ℛ.filter (#· = 0)) ≤ 1 := by
        simpa using Finset.card_le_card hsub0
      have hge1 : 1 ≤ #(ℱ.filter (#· = 0)) := Finset.card_pos.mpr ⟨∅, hempℱ⟩
      exact hle1.trans hge1
    · obtain ⟨y, hyne, hyx, hycard, hymin⟩ := exists_top_elements hm1 (hxcard ▸ hlt_m)
      have hyℱ : y ∈ ℱ.filter (#· = m) :=
        Finset.mem_filter.mpr ⟨hdown hxℱ hyx (hycard ▸ hmM), hycard⟩
      by_contra hlt_rm
      push Not at hlt_rm
      have hnot_sub_m : ¬ℛ.filter (#· = m) ⊆ ℱ.filter (#· = m) := fun hsub ↦
        not_le.mpr hlt_rm (Finset.card_le_card hsub)
      obtain ⟨z, hz_mem, hz_not⟩ := Finset.not_subset.mp hnot_sub_m
      have hzℛ : z ∈ ℛ := (Finset.mem_filter.mp hz_mem).1
      have hzcard : #z = m := (Finset.mem_filter.mp hz_mem).2
      have hyz_lt : toColex y < toColex z := by
        rcases lt_trichotomy (toColex y) (toColex z) with hlt | hEq | hgt_yz
        · exact hlt
        · exact absurd (toColex_inj.mp hEq ▸ hyℱ) hz_not
        · exact absurd ((hlayer m).2 hyℱ hzcard hgt_yz) hz_not
      obtain ⟨hyz_ne, hw_mem_z⟩ := Colex.toColex_lt_toColex_iff_max'_mem.mp hyz_lt
      set hsymm : (y ∆ z).Nonempty := Finset.symmDiff_nonempty.mpr hyz_ne
      set w := (y ∆ z).max' hsymm
      have hw_symm : w ∈ y ∆ z := Finset.max'_mem (y ∆ z) hsymm
      have hw_not_y : w ∉ y := by
        rw [Finset.mem_symmDiff] at hw_symm
        rcases hw_symm with ⟨_, hnot⟩ | ⟨_, hnot⟩
        · exact absurd hw_mem_z hnot
        · exact hnot
      by_cases hw_le : w ≤ y.min' hyne
      · have hw_lt_min : w < y.min' hyne :=
          hw_le.lt_of_ne (fun hEq ↦ hw_not_y (hEq ▸ y.min'_mem hyne))
        have hysubz : y ⊆ z := by
          intro b hb
          by_contra hbz
          have hb_le_w : b ≤ w :=
            Finset.le_max' (y ∆ z) b (Finset.mem_symmDiff.mpr (Or.inl ⟨hb, hbz⟩))
          exact not_lt_of_ge (y.min'_le b hb) (hb_le_w.trans_lt hw_lt_min)
        have hEq_yz : y = z := Finset.eq_of_subset_of_card_le hysubz (by omega)
        exact hw_not_y (hEq_yz ▸ hw_mem_z)
      · have hmin_lt_w : y.min' hyne < w := not_le.mp hw_le
        have hw_not_x : w ∉ x := by
          intro hwx
          have hw_sdiff : w ∈ x \ y := Finset.mem_sdiff.mpr ⟨hwx, hw_not_y⟩
          exact (lt_asymm hmin_lt_w) (hymin w hw_sdiff)
        have hxz_lt : toColex x < toColex z := by
          rw [Colex.toColex_lt_toColex_iff_exists_forall_lt]
          refine ⟨w, hw_mem_z, hw_not_x, fun b hbx hbz ↦ ?_⟩
          by_cases hby : b ∈ y
          · have hb_symm : b ∈ y ∆ z := Finset.mem_symmDiff.mpr (Or.inl ⟨hby, hbz⟩)
            exact (Finset.le_max' (y ∆ z) b hb_symm).lt_of_ne (fun hEq ↦ hbz (hEq ▸ hw_mem_z))
          · exact (hymin b (Finset.mem_sdiff.mpr ⟨hbx, hby⟩)).trans hmin_lt_w
        exact hxnotℛ (hℛ.2 hzℛ (hM x hxℱ) hxz_lt)

private lemma sum_weight_card_eq_sum_layer (𝒜 : Finset (Finset ℕ)) (S : Finset ℕ)
    (hS : ∀ F ∈ 𝒜, #F ∈ S) (w : ℕ → ℝ) :
    ∑ F ∈ 𝒜, w #F = ∑ m ∈ S, w m * (#(𝒜.filter (#· = m)) : ℝ) := by
  rw [← Finset.sum_fiberwise_of_maps_to hS]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hc : ∀ F ∈ 𝒜.filter (#· = m), w #F = w m := fun F hF ↦
    congrArg w (Finset.mem_filter.mp hF).2
  rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma weighted_katona_nat {M : Set ℕ} {ℱ : Finset (Finset ℕ)}
    (hM : ∀ x ∈ ℱ, #x ∈ M)
    (hdown : ∀ ⦃x y : Finset ℕ⦄, y ∈ ℱ → x ⊆ y → #x ∈ M → x ∈ ℱ)
    {w : ℕ → ℝ} (hw : ∀ ⦃m m' : ℕ⦄, m ∈ M → m' ∈ M → m ≤ m' → w m' ≤ w m) :
    ∑ F ∈ colexInitSegOn M #ℱ, w #F ≤ ∑ F ∈ ℱ, w #F := by
  obtain ⟨hM', hdown', hlayer_eq, hcard_layer, hcard_tot⟩ := biUnion_colexInitSegLayer_spec hM hdown
  set ℱ' := (ℱ.image Finset.card).biUnion (fun m ↦ colexInitSegLayer m #(ℱ.filter (#· = m)))
  let U : Finset ℕ := ℱ'.image Finset.card ∪ ℱ.image Finset.card
  have hsum_eq : ∑ F ∈ ℱ', w #F = ∑ F ∈ ℱ, w #F := by
    rw [sum_weight_card_eq_sum_layer ℱ' U
        (fun F hF ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem Finset.card hF)),
      sum_weight_card_eq_sum_layer ℱ U
        (fun F hF ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem Finset.card hF))]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [hcard_layer m]
  rw [← hsum_eq, ← hcard_tot]
  set ℛ := colexInitSegOn M #ℱ'
  have hℛ : IsColexInitSegOn M ℛ := isColexInitSegOn_colexInitSegOn M #ℱ'
  have hcardℛ : #ℛ = #ℱ' := card_colexInitSegOn_of_exists hM' le_rfl
  let S : Finset ℕ := ℱ'.image Finset.card ∪ ℛ.image Finset.card
  have hSM : ∀ m ∈ S, m ∈ M := by
    intro m hm
    rcases Finset.mem_union.mp hm with hm | hm
    · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hm
      exact hM' A hA
    · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hm
      exact hℛ.1 A hA
  let f : ℕ → ℝ := fun m ↦ (#(ℱ'.filter (#· = m)) : ℝ)
  let r : ℕ → ℝ := fun m ↦ (#(ℛ.filter (#· = m)) : ℝ)
  have hsum_f : ∑ F ∈ ℱ', w #F = ∑ m ∈ S, w m * f m :=
    sum_weight_card_eq_sum_layer ℱ' S
      (fun F hF ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem Finset.card hF)) w
  have hsum_r : ∑ F ∈ ℛ, w #F = ∑ m ∈ S, w m * r m :=
    sum_weight_card_eq_sum_layer ℛ S
      (fun F hF ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem Finset.card hF)) w
  have htot_eq : ∑ m ∈ S, f m = ∑ m ∈ S, r m := by
    have hf1 := sum_weight_card_eq_sum_layer ℱ' S
      (fun F hF ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem Finset.card hF)) (fun _ ↦ 1)
    have hr1 := sum_weight_card_eq_sum_layer ℛ S
      (fun F hF ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem Finset.card hF)) (fun _ ↦ 1)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, one_mul] at hf1 hr1
    rw [← hf1, ← hr1, hcardℛ]
  rw [hsum_r, hsum_f]
  let Bad : Finset ℕ := S.filter (fun m ↦ #(ℛ.filter (#· = m)) < #(ℱ'.filter (#· = m)))
  by_cases hBad : Bad.Nonempty
  · let mStar := Bad.max' hBad
    have hmStar_mem : mStar ∈ Bad := Bad.max'_mem hBad
    have hmStarS : mStar ∈ S := (Finset.mem_filter.mp hmStar_mem).1
    have hmStarM : mStar ∈ M := hSM mStar hmStarS
    have hmStar_gt : #(ℛ.filter (#· = mStar)) < #(ℱ'.filter (#· = mStar)) :=
      (Finset.mem_filter.mp hmStar_mem).2
    have hlayer_init : ∀ m : ℕ, IsColexInitSegOn {m} (ℱ'.filter (#· = m)) := fun m ↦ by
      rw [hlayer_eq m]
      exact isColexInitSegOn_colexInitSegLayer m _
    have hterm_nonneg : ∀ m ∈ S, 0 ≤ (w m - w mStar) * (f m - r m) := by
      intro m hmS
      have hmM : m ∈ M := hSM m hmS
      by_cases hmm : m ≤ mStar
      · have hge := claim_layer_ge_of_colex_layers hM' hdown' hlayer_init hmM hmm hmStar_gt
        have hf_ge_r : 0 ≤ f m - r m :=
          sub_nonneg.mpr (Nat.cast_le.mpr hge)
        have hw_ge : 0 ≤ w m - w mStar := sub_nonneg.mpr (hw hmM hmStarM hmm)
        exact mul_nonneg hw_ge hf_ge_r
      · have hgt : mStar < m := not_le.mp hmm
        have hnot_bad : m ∉ Bad := fun hmB ↦ not_le.mpr hgt (Bad.le_max' m hmB)
        have hle : #(ℱ'.filter (#· = m)) ≤ #(ℛ.filter (#· = m)) := by
          by_contra hlt
          exact hnot_bad (Finset.mem_filter.mpr ⟨hmS, not_le.mp hlt⟩)
        have hf_le_r : f m - r m ≤ 0 :=
          sub_nonpos.mpr (Nat.cast_le.mpr hle)
        have hw_le : w m - w mStar ≤ 0 := sub_nonpos.mpr (hw hmStarM hmM hgt.le)
        exact mul_nonneg_of_nonpos_of_nonpos hw_le hf_le_r
    have hsum_nonneg : 0 ≤ ∑ m ∈ S, (w m - w mStar) * (f m - r m) :=
      Finset.sum_nonneg hterm_nonneg
    have hexpand : ∑ m ∈ S, (w m - w mStar) * (f m - r m) =
        (∑ m ∈ S, w m * f m - ∑ m ∈ S, w m * r m) -
          w mStar * (∑ m ∈ S, f m - ∑ m ∈ S, r m) := by
      have hterm : ∀ m : ℕ, (w m - w mStar) * (f m - r m) =
          (w m * f m - w m * r m) - w mStar * (f m - r m) := fun _ ↦ by ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    rw [htot_eq, sub_self, mul_zero, sub_zero] at hexpand
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hBad
    have hle_all : ∀ m ∈ S, f m ≤ r m := by
      intro m hmS
      by_contra hlt
      have hltN : #(ℛ.filter (#· = m)) < #(ℱ'.filter (#· = m)) :=
        Nat.cast_lt.mp (not_le.mp hlt)
      have hmB : m ∈ Bad := Finset.mem_filter.mpr ⟨hmS, hltN⟩
      rw [hBad] at hmB
      exact Finset.notMem_empty m hmB
    have hEq_all : ∀ m ∈ S, f m = r m := by
      by_contra hne
      push Not at hne
      obtain ⟨m₀, hm₀S, hm₀ne⟩ := hne
      have hlt₀ : f m₀ < r m₀ := (hle_all m₀ hm₀S).lt_of_ne hm₀ne
      have hsum_lt : ∑ m ∈ S, f m < ∑ m ∈ S, r m :=
        Finset.sum_lt_sum hle_all ⟨m₀, hm₀S, hlt₀⟩
      linarith
    exact le_of_eq (Finset.sum_congr rfl fun m hmS ↦ by rw [hEq_all m hmS])

/-- Polymorphic elementwise form of the weighted Kruskal–Katona inequality: for any (possibly
empty) finite family `ℱ : Finset (Finset α)` whose member cardinalities lie in `M`, closed under
subsets of cardinality in `M`, and any weight `w : ℕ → ℝ` that is antitone on `M`,
`∑ F ∈ colexInitSegOn M #ℱ, w #F ≤ ∑ F ∈ ℱ, w #F`. -/
theorem weighted_katona_sum {α : Type*} {M : Set ℕ} {ℱ : Finset (Finset α)}
    (hM : ∀ x ∈ ℱ, #x ∈ M)
    (hdown : ∀ ⦃x y : Finset α⦄, y ∈ ℱ → x ⊆ y → #x ∈ M → x ∈ ℱ)
    {w : ℕ → ℝ} (hw : ∀ ⦃m m' : ℕ⦄, m ∈ M → m' ∈ M → m ≤ m' → w m' ≤ w m) :
    ∑ F ∈ colexInitSegOn M #ℱ, w #F ≤ ∑ F ∈ ℱ, w #F := by
  classical
  let V : Finset α := ℱ.biUnion id
  let e : ↥V ≃ Fin #V := Fintype.equivFinOfCardEq (Fintype.card_coe V)
  let f : α → ℕ := fun x ↦ if hx : x ∈ V then (e ⟨x, hx⟩).val else 0
  have hfinj : Set.InjOn f V := by
    intro x hx y hy hxy
    rw [Finset.mem_coe] at hx hy
    dsimp only [f] at hxy
    simp only [hx, hy, ↓reduceDIte] at hxy
    exact congrArg Subtype.val (e.injective (Fin.ext hxy))
  have hsubV : ∀ S ∈ ℱ, S ⊆ V := fun S hS x hx ↦ Finset.mem_biUnion.mpr ⟨S, hS, hx⟩
  have hinj_img : Set.InjOn (Finset.image f) ℱ := by
    intro S₁ hS₁ S₂ hS₂ hEq
    rw [Finset.mem_coe] at hS₁ hS₂
    ext x
    constructor
    · intro hx₁
      have hmem : f x ∈ S₂.image f := hEq ▸ Finset.mem_image_of_mem f hx₁
      obtain ⟨y, hy₂, hfyx⟩ := Finset.mem_image.mp hmem
      exact hfinj (hsubV S₂ hS₂ hy₂) (hsubV S₁ hS₁ hx₁) hfyx ▸ hy₂
    · intro hx₂
      have hmem : f x ∈ S₁.image f := hEq.symm ▸ Finset.mem_image_of_mem f hx₂
      obtain ⟨y, hy₁, hfyx⟩ := Finset.mem_image.mp hmem
      exact hfinj (hsubV S₁ hS₁ hy₁) (hsubV S₂ hS₂ hx₂) hfyx ▸ hy₁
  let ℱ₀ : Finset (Finset ℕ) := ℱ.image (Finset.image f)
  have hcard_img : ∀ S ∈ ℱ, #(S.image f) = #S := fun S hS ↦
    Finset.card_image_of_injOn (hfinj.mono (hsubV S hS))
  have hcardℱ₀ : #ℱ₀ = #ℱ := Finset.card_image_of_injOn hinj_img
  have hM₀ : ∀ x ∈ ℱ₀, #x ∈ M := by
    intro x hx
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hx
    rw [hcard_img S hS]
    exact hM S hS
  have hdown₀ : ∀ ⦃x y : Finset ℕ⦄, y ∈ ℱ₀ → x ⊆ y → #x ∈ M → x ∈ ℱ₀ := by
    intro x y hy hxy hxM
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hy
    let S' : Finset α := S.filter (f · ∈ x)
    have hS'sub : S' ⊆ S := Finset.filter_subset _ S
    have himgS' : S'.image f = x := by
      ext n
      simp only [S', Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨a, ⟨_, hfa⟩, rfl⟩
        exact hfa
      · intro hn
        obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp (hxy hn)
        exact ⟨a, ⟨haS, hn⟩, rfl⟩
    have hcardS' : #S' = #x := by
      have hc := Finset.card_image_of_injOn (hfinj.mono (hS'sub.trans (hsubV S hS)))
      rw [himgS'] at hc
      exact hc.symm
    exact Finset.mem_image.mpr ⟨S', hdown hS hS'sub (hcardS'.symm ▸ hxM), himgS'⟩
  have hnat := weighted_katona_nat hM₀ hdown₀ hw
  rw [hcardℱ₀] at hnat
  have hsum_eq : ∑ F ∈ ℱ₀, w #F = ∑ S ∈ ℱ, w #S := by
    rw [Finset.sum_image hinj_img]
    exact Finset.sum_congr rfl fun S hS ↦ congrArg w (hcard_img S hS)
  rwa [hsum_eq] at hnat

private lemma finsum_layer_eq_sum {M : Set ℕ} (𝒜 : Finset (Finset ℕ))
    (hM : ∀ x ∈ 𝒜, #x ∈ M) (w : M → ℝ) (w' : ℕ → ℝ) (hw' : ∀ m : M, w' m.1 = w m) :
    (∑ᶠ m : M, w m * (#(𝒜.filter (#· = (m : ℕ))) : ℝ)) = ∑ F ∈ 𝒜, w' #F := by
  classical
  let S : Finset M := 𝒜.attach.image (fun F ↦ ⟨#F.1, hM F.1 F.2⟩)
  have hsupp : Function.support (fun m : M ↦ w m * (#(𝒜.filter (#· = (m : ℕ))) : ℝ)) ⊆
      (S : Set M) := by
    intro m hm
    rw [Function.mem_support] at hm
    have hne : #(𝒜.filter (#· = (m : ℕ))) ≠ 0 := by
      intro h0
      rw [h0, Nat.cast_zero, mul_zero] at hm
      exact hm rfl
    obtain ⟨F, hF⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
    rw [Finset.mem_filter] at hF
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨⟨F, hF.1⟩, Finset.mem_attach _ _, ?_⟩
    exact Subtype.ext hF.2
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  let S_nat : Finset ℕ := S.map ⟨Subtype.val, Subtype.val_injective⟩
  have hmap : ∑ m ∈ S, w m * (#(𝒜.filter (#· = (m : ℕ))) : ℝ) =
      ∑ k ∈ S_nat, w' k * (#(𝒜.filter (#· = k)) : ℝ) := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [hw' m]
  rw [hmap]
  have hmaps : ∀ F ∈ 𝒜, #F ∈ S_nat := by
    intro F hF
    rw [Finset.mem_map]
    exact ⟨⟨#F, hM F hF⟩, Finset.mem_image.mpr ⟨⟨F, hF⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩
  exact (sum_weight_card_eq_sum_layer 𝒜 S_nat hmaps w').symm

/-- Layerwise `finsum` form of the weighted Kruskal–Katona inequality: for any `M`-complex
`ℱ : Finset (Finset ℕ)` and any antitone weight family `w : M → ℝ`,
`∑ᶠ m : M, w m * |ℛ_M(|ℱ|) ∩ ℕ^{(m)}| ≤ ∑ᶠ m : M, w m * |ℱ ∩ ℕ^{(m)}|`. -/
theorem IsMComplex.weighted_katona {M : Set ℕ} {ℱ : Finset (Finset ℕ)}
    (hℱ : IsMComplex M ℱ) {w : M → ℝ} (hw : Antitone w) :
    (∑ᶠ m : M, w m * (#((colexInitSegOn M #ℱ).filter (#· = (m : ℕ))) : ℝ)) ≤
      ∑ᶠ m : M, w m * (#(ℱ.filter (#· = (m : ℕ))) : ℝ) := by
  classical
  let w' : ℕ → ℝ := fun k ↦ if hk : k ∈ M then w ⟨k, hk⟩ else 0
  have hw'_eq : ∀ m : M, w' m.1 = w m := fun m ↦ dite_eq_left m.2
  have hw'_anti : ∀ ⦃m m' : ℕ⦄, m ∈ M → m' ∈ M → m ≤ m' → w' m' ≤ w' m := by
    intro m m' hm hm' hmm'
    simp only [w', dite_eq_left hm, dite_eq_left hm']
    exact hw hmm'
  rw [finsum_layer_eq_sum (colexInitSegOn M #ℱ)
      (isColexInitSegOn_colexInitSegOn M #ℱ).1 w w' hw'_eq,
    finsum_layer_eq_sum ℱ hℱ.2.1 w w' hw'_eq]
  exact weighted_katona_sum hℱ.2.1 hℱ.2.2 hw'_anti

end MComplexAndKatona

section FranklBound

/-- Frankl's lower-bound function `β(m) = ∑_{F ∈ ℛ(m + 1)} 1 / (|F| + 1)`. -/
noncomputable def beta (m : ℕ) : ℝ :=
  ∑ F ∈ colexInitSeg (m + 1), (1 : ℝ) / ((#F : ℝ) + 1)

/-- Definitional unfolding of `beta`. -/
theorem beta_def (m : ℕ) :
    beta m = ∑ F ∈ colexInitSeg (m + 1), (1 : ℝ) / ((#F : ℝ) + 1) :=
  rfl

/-- `beta` is monotone on `ℕ`. -/
theorem beta_mono : Monotone beta := by
  intro m₁ m₂ h
  rw [beta_def, beta_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (colexInitSeg_mono (Nat.add_le_add_right h 1))
    (fun F _ _ ↦ by positivity)

/-- Frankl's lower bound: `β(m) ≤ α(m)` for every `m : ℕ`. -/
theorem beta_le_alpha (m : ℕ) : beta m ≤ alpha m := by
  rw [le_alpha_iff]
  intro 𝒮 hdeg
  rw [FinSimplicialComplex.lt_minDegree_iff] at hdeg
  have hw_ge : ∀ x ∈ 𝒮.vertices, beta m ≤ 𝒮.weight x := by
    intro x hx
    have hdx : m + 1 ≤ 𝒮.degree x := hdeg x hx
    have hlink_card : #(𝒮.link x).edges = 𝒮.degree x := 𝒮.card_edges_link hx
    have hkat := weighted_katona_sum (M := Set.univ) (ℱ := (𝒮.link x).edges)
      (fun _ _ ↦ Set.mem_univ _) (fun _ _ hy hxy _ ↦ (𝒮.link x).down_closed hy hxy)
      (w := fun k ↦ (1 : ℝ) / ((k : ℝ) + 1))
      (fun k k' _ _ hkk' ↦ one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hkk' 1))
    rw [← colexInitSeg_def, hlink_card, 𝒮.sum_link_eq_weight hx] at hkat
    have hmono : beta m ≤ ∑ F ∈ colexInitSeg (𝒮.degree x), (1 : ℝ) / ((#F : ℝ) + 1) := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt (Nat.zero_lt_of_lt hdx))
      rw [hk, ← beta_def]
      exact beta_mono (by omega)
    exact hmono.trans hkat
  have hsum_ge : beta m * (#𝒮.vertices : ℝ) ≤ ∑ x ∈ 𝒮.vertices, 𝒮.weight x := by
    have hs := Finset.sum_le_sum hw_ge
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm] at hs
    exact hs
  rw [𝒮.card_edges_eq_one_add_sum_weight]
  linarith

private lemma sum_powerset_inv_card_add_one_attach {γ : Type*} (S : Finset γ) :
    ∑ F ∈ S.powerset, (1 : ℝ) / ((#F : ℝ) + 1) =
      ∑ F ∈ S.attach.powerset, (1 : ℝ) / ((#F : ℝ) + 1) := by
  classical
  have hpow : S.powerset = S.attach.powerset.map
      (Finset.mapEmbedding ⟨Subtype.val, Subtype.val_injective⟩).toEmbedding := by
    ext F
    simp only [Finset.mem_powerset, Finset.mem_map, RelEmbedding.coe_toEmbedding,
      Finset.mapEmbedding_apply]
    constructor
    · intro hFS
      refine ⟨S.attach.filter (fun x ↦ x.1 ∈ F), Finset.filter_subset _ _, ?_⟩
      ext y
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
        Function.Embedding.coeFn_mk, Subtype.exists]
      exact ⟨fun ⟨a, _, haF, hEq⟩ ↦ hEq ▸ haF, fun hyF ↦ ⟨y, hFS hyF, hyF, rfl⟩⟩
    · rintro ⟨G, _, rfl⟩ x hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
      exact y.2
  rw [hpow, Finset.sum_map]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  simp

private lemma sum_powerset_inv_card_add_one_eq_of_card_eq {α β : Type*}
    {U : Finset α} {W : Finset β} (hUW : #U = #W) :
    ∑ F ∈ U.powerset, (1 : ℝ) / ((#F : ℝ) + 1) =
      ∑ G ∈ W.powerset, (1 : ℝ) / ((#G : ℝ) + 1) := by
  classical
  rw [sum_powerset_inv_card_add_one_attach U, sum_powerset_inv_card_add_one_attach W]
  have heq_card : Fintype.card ↥U = Fintype.card ↥W := by
    rw [Fintype.card_coe, Fintype.card_coe, hUW]
  let e : ↥U ≃ ↥W := Fintype.equivOfCardEq heq_card
  have hpow_e : W.attach.powerset = U.attach.powerset.map
      (Finset.mapEmbedding e.toEmbedding).toEmbedding := by
    ext G
    simp only [Finset.mem_powerset, Finset.mem_map, RelEmbedding.coe_toEmbedding,
      Finset.mapEmbedding_apply, Finset.subset_iff, Finset.mem_attach, implies_true, true_and,
      true_iff]
    refine ⟨G.map e.symm.toEmbedding, ?_⟩
    ext w
    simp
  rw [hpow_e, Finset.sum_map]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  simp

/-- Binomial identity `∑_{F ⊆ V} 1 / (|F| + 1) = (2 ^ (#V + 1) - 1) / (#V + 1)`. -/
theorem sum_powerset_inv_card_add_one {α : Type*} (V : Finset α) :
    ∑ F ∈ V.powerset, (1 : ℝ) / ((#F : ℝ) + 1) =
      ((2 : ℝ) ^ (#V + 1) - 1) / ((#V : ℝ) + 1) := by
  set n := #V
  rw [sum_powerset_inv_card_add_one_eq_of_card_eq (W := Finset.range n)
    (Finset.card_range n).symm]
  let 𝒮 := powerComplex (n + 1)
  have hdbl := 𝒮.card_edges_eq_one_add_sum_weight
  rw [card_edges_powerComplex, vertices_powerComplex] at hdbl
  have hlink_eq : ∀ x ∈ Finset.range (n + 1),
      ∑ F ∈ (Finset.range n).powerset, (1 : ℝ) / ((#F : ℝ) + 1) = 𝒮.weight x := by
    intro x hx
    have hxV : x ∈ 𝒮.vertices := by rwa [vertices_powerComplex]
    rw [← 𝒮.sum_link_eq_weight hxV]
    have hlink_edges : (𝒮.link x).edges = ((Finset.range (n + 1)).erase x).powerset := by
      rw [𝒮.edges_link_of_mem_vertices hxV, edges_powerComplex]
      ext S
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_powerset, Finset.subset_erase]
      exact ⟨fun ⟨F, ⟨hF, _⟩, hEq⟩ ↦ hEq ▸ ⟨(Finset.erase_subset x F).trans hF,
          Finset.notMem_erase x F⟩,
        fun ⟨hS, hxS⟩ ↦ ⟨insert x S, ⟨Finset.insert_subset hx hS, Finset.mem_insert_self x S⟩,
          Finset.erase_insert hxS⟩⟩
    rw [hlink_edges]
    exact sum_powerset_inv_card_add_one_eq_of_card_eq (by
      rw [Finset.card_range, Finset.card_erase_of_mem hx, Finset.card_range, Nat.add_sub_cancel])
  have hconst : ∑ x ∈ Finset.range (n + 1), 𝒮.weight x =
      ((n : ℝ) + 1) * ∑ F ∈ (Finset.range n).powerset, (1 : ℝ) / ((#F : ℝ) + 1) := by
    rw [← Finset.sum_congr rfl hlink_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
  rw [hconst, Nat.cast_pow, Nat.cast_ofNat] at hdbl
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  exact (eq_div_iff hpos.ne').mpr (by linarith)

/-- Evaluation of `beta` at `2 ^ d - 1`: `β(2 ^ d - 1) = (2 ^ (d + 1) - 1) / (d + 1)`. -/
theorem beta_two_pow_sub_one (d : ℕ) :
    beta (2 ^ d - 1) = ((2 : ℝ) ^ (d + 1) - 1) / ((d : ℝ) + 1) := by
  have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  rw [beta_def, Nat.sub_add_cancel hpos, colexInitSeg_two_pow, sum_powerset_inv_card_add_one,
    Finset.card_range]

/-- Frankl's exact evaluation: `α(2 ^ d - 1) = (2 ^ (d + 1) - 1) / (d + 1)` for every `d : ℕ`. -/
theorem alpha_two_pow_sub_one_eq (d : ℕ) :
    alpha (2 ^ d - 1) = ((2 : ℝ) ^ (d + 1) - 1) / ((d : ℝ) + 1) :=
  le_antisymm (alpha_two_pow_sub_one_le d) ((beta_two_pow_sub_one d) ▸ beta_le_alpha (2 ^ d - 1))

/-- Evaluation of `beta` at `2 ^ d - 2` (`1 ≤ d`):
`β(2 ^ d - 2) = (2 ^ (d + 1) - 2) / (d + 1)`. -/
theorem beta_two_pow_sub_two {d : ℕ} (hd : 1 ≤ d) :
    beta (2 ^ d - 2) = ((2 : ℝ) ^ (d + 1) - 2) / ((d : ℝ) + 1) := by
  have h2d : 2 ≤ 2 ^ d := by
    have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hd
    simpa using this
  have hsub : 2 ^ d - 2 + 1 = 2 ^ d - 1 := by omega
  rw [beta_def, hsub, colexInitSeg_two_pow_sub_one]
  set V := Finset.range d
  have hmem : V ∈ V.powerset := Finset.mem_powerset_self V
  have hsum := Finset.add_sum_erase V.powerset (fun F ↦ (1 : ℝ) / ((#F : ℝ) + 1)) hmem
  rw [sum_powerset_inv_card_add_one V, Finset.card_range] at hsum
  have hpos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hcalc : ∑ x ∈ V.powerset.erase V, (1 : ℝ) / ((#x : ℝ) + 1) =
      ((2 : ℝ) ^ (d + 1) - 1) / ((d : ℝ) + 1) - (1 : ℝ) / ((d : ℝ) + 1) := by
    linarith
  rw [hcalc]
  field_simp
  ring

/-- Frankl–Watanabe exact evaluation: `α(2 ^ d - 2) = (2 ^ (d + 1) - 2) / (d + 1)` for `1 ≤ d`. -/
theorem alpha_two_pow_sub_two_eq {d : ℕ} (hd : 1 ≤ d) :
    alpha (2 ^ d - 2) = ((2 : ℝ) ^ (d + 1) - 2) / ((d : ℝ) + 1) := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · have hle : alpha 0 ≤ 1 := by
      have h0 := alpha_two_pow_sub_one_le 0
      norm_num at h0
      exact h0
    have hge : (1 : ℝ) ≤ alpha 0 := by
      have hb := beta_two_pow_sub_two (le_rfl : 1 ≤ 1)
      have hba := beta_le_alpha 0
      norm_num at hb hba ⊢
      linarith
    norm_num
    linarith
  · apply le_antisymm
    · simpa using alpha_two_pow_sub_le d 2 (by norm_num) hd2
    · exact (beta_two_pow_sub_two hd) ▸ beta_le_alpha (2 ^ d - 2)

end FranklBound

end Papers.arxiv_2501_01294
