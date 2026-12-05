/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjaye Ramgoolam, Michał Studziński,
   "Simple harmonic oscillators from non-semisimple walled Brauer algebras", arXiv:2509.04234
   (v1), https://arxiv.org/abs/2509.04234. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_04234.BratteliSchurWeyl
public import Papers.arxiv_2509_04234.RedStructure

import Mathlib.Tactic

/-!
# Modified Dimensions and Dimension-Square Deficits for l = 2, 3

Formalizes Section 5 of `arXiv:2509.04234v1` for `l = 2` and `l = 3`:
* Explicit hook and two-column Young diagram families (`hookTwoDiagram`, `hookThreeDiagram`,
  `twoColTwoDiagram`, `colLen_one_ofPartition_ones`) and their `standardCount` formulas.
* Level-by-level inadmissible path recursion (`inadmPathCountAt`, `inadmDim`, `inadmDim_succ_eq`)
  and `BrauerStep`/`predAddFirstCol` infrastructure.
* Exact modified triples, `stableDim`, `deltaMod`, `IsMod`, `deficitDelta` polynomials, and
  concrete check sequences for `l = 2` and `l = 3` (`(2, n)`, `(3, n)`, general `(m, n)`, and
  sequences).

The `l = 4` case (`N = m + n - 4`, including the boxed `DiagFormula` disproof and sharp repair)
lives in `Papers/arxiv_2509_04234/ModifiedDimsL4.lean`.
-/

public section

namespace Papers.arxiv_2509_04234

open TauCeti
open scoped Nat

/-! ### 1. Explicit Hook and Two-Column Young Diagram Families -/

section DiagramFamilies

theorem mem_ofPartition_ones_iff (r : ℕ) (c : ℕ × ℕ) :
    c ∈ YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones r) ↔ c.1 < r ∧ c.2 = 0 := by
  have hrow := YoungDiagram.rowLen_ofPartition_ones_le_one r c.1
  rw [YoungDiagram.mem_iff_lt_rowLen]
  refine ⟨fun h ↦ ⟨?_, by omega⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have h0 := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega :
      0 < (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones r)).rowLen c.1)
    rwa [YoungDiagram.mem_iff_lt_colLen, colLen_zero_ofPartition_ones] at h0
  · have h0 := YoungDiagram.mem_iff_lt_colLen.mpr
      (by rw [colLen_zero_ofPartition_ones]; exact h1)
    rw [YoungDiagram.mem_iff_lt_rowLen] at h0; omega

theorem ofPartition_ones_le_iff (a b : ℕ) :
    YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones a) ≤
      YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones b) ↔ a ≤ b := by
  refine ⟨fun h ↦ ?_, fun h c hc ↦ ?_⟩
  · have hc := YoungDiagram.colLen_le_of_le h 0
    rwa [colLen_zero_ofPartition_ones, colLen_zero_ofPartition_ones] at hc
  · rw [mem_ofPartition_ones_iff] at hc ⊢; exact ⟨hc.1.trans_le h, hc.2⟩

theorem standardCount_ofPartition_ones (r : ℕ) :
    standardCount (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones r)) = 1 :=
  TauCeti.standardCount_eq_one_iff.mpr
    (Or.inl (YoungDiagram.rowLen_ofPartition_ones_le_one r 0))

@[simp]
theorem delFirstCol_ofPartition_ones (r : ℕ) :
    delFirstCol (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones r)) = ⊥ := by
  ext ⟨i, j⟩; change (i, j) ∈ delFirstCol _ ↔ (i, j) ∈ (⊥ : YoungDiagram)
  simp [mem_delFirstCol, mem_ofPartition_ones_iff]

theorem card_delFirstCol_ofPartition_ones (r : ℕ) :
    (delFirstCol (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones r))).card = 0 := by
  simp [delFirstCol_ofPartition_ones, YoungDiagram.card]

theorem colLen_one_ofPartition_ones (r : ℕ) :
    (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones r)).colLen 1 = 0 := by
  rw [← colLen_delFirstCol _ 0, delFirstCol_ofPartition_ones]; simp

theorem eq_ofPartition_ones_of_card_eq_one {μ : YoungDiagram} (h : μ.card = 1) :
    μ = YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 1) := by
  have h1 := card_delFirstCol_add_colLen μ
  have hcol : 0 < μ.colLen 0 := by
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by change 0 < μ.card; omega)
    exact YoungDiagram.mem_iff_lt_colLen.mp (μ.up_left_mem c.1.zero_le c.2.zero_le hc)
  exact eq_ofPartition_ones_of_card_delFirstCol_eq_zero h (by omega)

theorem prependFirstCol_congr {c₁ c₁' : ℕ} {μ μ' : YoungDiagram}
    (hc : μ.colLen 0 ≤ c₁) (hc' : μ'.colLen 0 ≤ c₁') (h1 : c₁ = c₁') (h2 : μ = μ') :
    prependFirstCol c₁ μ hc = prependFirstCol c₁' μ' hc' := by
  subst h1 h2; rfl

/-- Hook Young diagram `[2, 1^r]` of cardinality `r + 2` and first column length `r + 1`. -/
def hookTwoDiagram (r : ℕ) : YoungDiagram :=
  prependFirstCol (r + 1) (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 1))
    (by rw [colLen_zero_ofPartition_ones]; omega)

/-- Definitional expansion of `hookTwoDiagram`. -/
theorem hookTwoDiagram_def (r : ℕ) :
    hookTwoDiagram r =
      prependFirstCol (r + 1) (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 1))
        (by rw [colLen_zero_ofPartition_ones]; omega) := by rfl

@[simp] theorem card_hookTwoDiagram (r : ℕ) : (hookTwoDiagram r).card = r + 2 := by
  rw [hookTwoDiagram_def, card_prependFirstCol, YoungDiagram.card_ofPartition]
@[simp] theorem colLen_zero_hookTwoDiagram (r : ℕ) : (hookTwoDiagram r).colLen 0 = r + 1 := by
  rw [hookTwoDiagram_def, colLen_zero_prependFirstCol]
@[simp] theorem delFirstCol_hookTwoDiagram (r : ℕ) :
    delFirstCol (hookTwoDiagram r) = YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 1) := by
  rw [hookTwoDiagram_def, delFirstCol_prependFirstCol]
@[simp] theorem colLen_one_hookTwoDiagram (r : ℕ) : (hookTwoDiagram r).colLen 1 = 1 := by
  rw [← colLen_delFirstCol _ 0, delFirstCol_hookTwoDiagram, colLen_zero_ofPartition_ones]

theorem mem_hookTwoDiagram_iff (r : ℕ) (c : ℕ × ℕ) :
    c ∈ hookTwoDiagram r ↔ (c.2 = 0 ∧ c.1 < r + 1) ∨ c = (0, 1) := by
  rw [hookTwoDiagram_def, mem_prependFirstCol, mem_ofPartition_ones_iff]
  constructor
  · rintro (h | ⟨hc2, hc1, _⟩)
    · exact Or.inl h
    · right; ext <;> omega
  · rintro (h | rfl)
    · exact Or.inl h
    · exact Or.inr ⟨Nat.zero_lt_one, by omega⟩

theorem hookTwoDiagram_le_iff (a b : ℕ) : hookTwoDiagram a ≤ hookTwoDiagram b ↔ a ≤ b := by
  rw [hookTwoDiagram_def, hookTwoDiagram_def, prependFirstCol_le_iff]; simp

theorem ofPartition_ones_le_hookTwoDiagram_iff (a b : ℕ) :
    YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones a) ≤ hookTwoDiagram b ↔ a ≤ b + 1 := by
  refine ⟨fun h ↦ ?_, fun h c hc ↦ ?_⟩
  · have hc := YoungDiagram.colLen_le_of_le h 0
    rwa [colLen_zero_ofPartition_ones, colLen_zero_hookTwoDiagram] at hc
  · rw [mem_ofPartition_ones_iff] at hc; rw [mem_hookTwoDiagram_iff]
    exact Or.inl ⟨hc.2, hc.1.trans_le h⟩

theorem standardCount_hookTwoDiagram (r : ℕ) :
    standardCount (hookTwoDiagram r) = r + 1 := by
  induction r with
  | zero => exact TauCeti.standardCount_eq_one_iff.mpr (Or.inr (by simp))
  | succ r ih =>
    have hc : (hookTwoDiagram (r + 1)).corners = {(0, 1), (r + 1, 0)} := by
      ext ⟨i, j⟩
      simp only [YoungDiagram.mem_corners, YoungDiagram.isCorner_def, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, mem_hookTwoDiagram_iff]; omega
    have hc1 : (hookTwoDiagram (r + 1)).IsCorner (0, 1) := by
      rw [← YoungDiagram.mem_corners, hc]; simp
    have hc2 : (hookTwoDiagram (r + 1)).IsCorner (r + 1, 0) := by
      rw [← YoungDiagram.mem_corners, hc]; simp
    have he1 : (hookTwoDiagram (r + 1)).erase (0, 1) =
        YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (r + 2)) := by
      ext ⟨i, j⟩
      simp only [YoungDiagram.mem_cells, hc1.mem_erase_iff, mem_hookTwoDiagram_iff,
        mem_ofPartition_ones_iff, ne_eq, Prod.mk.injEq]; omega
    have he2 : (hookTwoDiagram (r + 1)).erase (r + 1, 0) = hookTwoDiagram r := by
      ext ⟨i, j⟩
      simp only [YoungDiagram.mem_cells, hc2.mem_erase_iff, mem_hookTwoDiagram_iff,
        ne_eq, Prod.mk.injEq]; omega
    rw [TauCeti.standardCount_eq_sum_corners (by rw [card_hookTwoDiagram]; omega), hc,
      Finset.sum_pair (by simp [Prod.ext_iff]), he1, he2, standardCount_ofPartition_ones, ih]
    ring

/-- Hook Young diagram `[3, 1^r]` of cardinality `r + 3` and first column length `r + 1`. -/
def hookThreeDiagram (r : ℕ) : YoungDiagram :=
  prependFirstCol (r + 1) (hookTwoDiagram 0) (by rw [colLen_zero_hookTwoDiagram]; omega)

/-- Definitional expansion of `hookThreeDiagram`. -/
theorem hookThreeDiagram_def (r : ℕ) :
    hookThreeDiagram r =
      prependFirstCol (r + 1) (hookTwoDiagram 0) (by rw [colLen_zero_hookTwoDiagram]; omega) := by
  rfl

@[simp] theorem card_hookThreeDiagram (r : ℕ) : (hookThreeDiagram r).card = r + 3 := by
  rw [hookThreeDiagram_def, card_prependFirstCol, card_hookTwoDiagram]
@[simp] theorem colLen_zero_hookThreeDiagram (r : ℕ) : (hookThreeDiagram r).colLen 0 = r + 1 := by
  rw [hookThreeDiagram_def, colLen_zero_prependFirstCol]
@[simp] theorem delFirstCol_hookThreeDiagram (r : ℕ) :
    delFirstCol (hookThreeDiagram r) = hookTwoDiagram 0 := by
  rw [hookThreeDiagram_def, delFirstCol_prependFirstCol]
@[simp] theorem colLen_one_hookThreeDiagram (r : ℕ) : (hookThreeDiagram r).colLen 1 = 1 := by
  rw [← colLen_delFirstCol _ 0, delFirstCol_hookThreeDiagram, colLen_zero_hookTwoDiagram]

theorem mem_hookThreeDiagram_iff (r : ℕ) (c : ℕ × ℕ) :
    c ∈ hookThreeDiagram r ↔ (c.2 = 0 ∧ c.1 < r + 1) ∨ c = (0, 1) ∨ c = (0, 2) := by
  rw [hookThreeDiagram_def, mem_prependFirstCol, mem_hookTwoDiagram_iff]
  constructor
  · rintro (h | ⟨_, ⟨_, _⟩ | h01⟩)
    · exact Or.inl h
    · right; left; ext <;> omega
    · simp only [Prod.mk.injEq] at h01; right; right; ext <;> omega
  · rintro (h | rfl | rfl)
    · exact Or.inl h
    · exact Or.inr ⟨Nat.zero_lt_one, Or.inl ⟨rfl, Nat.zero_lt_one⟩⟩
    · exact Or.inr ⟨by omega, Or.inr (by simp)⟩

theorem two_mul_standardCount_hookThreeDiagram (r : ℕ) :
    2 * standardCount (hookThreeDiagram r) = (r + 2) * (r + 1) := by
  induction r with
  | zero => rw [TauCeti.standardCount_eq_one_iff.mpr (Or.inr (by simp))]
  | succ r ih =>
    have hc : (hookThreeDiagram (r + 1)).corners = {(0, 2), (r + 1, 0)} := by
      ext ⟨i, j⟩
      simp only [YoungDiagram.mem_corners, YoungDiagram.isCorner_def, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, mem_hookThreeDiagram_iff]; omega
    have hc1 : (hookThreeDiagram (r + 1)).IsCorner (0, 2) := by
      rw [← YoungDiagram.mem_corners, hc]; simp
    have hc2 : (hookThreeDiagram (r + 1)).IsCorner (r + 1, 0) := by
      rw [← YoungDiagram.mem_corners, hc]; simp
    have he1 : (hookThreeDiagram (r + 1)).erase (0, 2) = hookTwoDiagram (r + 1) := by
      ext ⟨i, j⟩
      simp only [YoungDiagram.mem_cells, hc1.mem_erase_iff, mem_hookThreeDiagram_iff,
        mem_hookTwoDiagram_iff, ne_eq, Prod.mk.injEq]; omega
    have he2 : (hookThreeDiagram (r + 1)).erase (r + 1, 0) = hookThreeDiagram r := by
      ext ⟨i, j⟩
      simp only [YoungDiagram.mem_cells, hc2.mem_erase_iff, mem_hookThreeDiagram_iff,
        ne_eq, Prod.mk.injEq]; omega
    rw [TauCeti.standardCount_eq_sum_corners (by rw [card_hookThreeDiagram]; omega), hc,
      Finset.sum_pair (by simp [Prod.ext_iff]), he1, he2, standardCount_hookTwoDiagram]
    linarith

theorem standardCount_hookThreeDiagram (r : ℕ) :
    standardCount (hookThreeDiagram r) = (r + 2) * (r + 1) / 2 := by
  have h := two_mul_standardCount_hookThreeDiagram r; omega

/-- Two-column Young diagram `[2^2, 1^r]` of cardinality `r + 4` and first column length `r + 2`.
-/
def twoColTwoDiagram (r : ℕ) : YoungDiagram :=
  prependFirstCol (r + 2) (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 2))
    (by rw [colLen_zero_ofPartition_ones]; omega)

/-- Definitional expansion of `twoColTwoDiagram`. -/
theorem twoColTwoDiagram_def (r : ℕ) :
    twoColTwoDiagram r =
      prependFirstCol (r + 2) (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 2))
        (by rw [colLen_zero_ofPartition_ones]; omega) := by rfl

@[simp] theorem card_twoColTwoDiagram (r : ℕ) : (twoColTwoDiagram r).card = r + 4 := by
  rw [twoColTwoDiagram_def, card_prependFirstCol, YoungDiagram.card_ofPartition]
@[simp] theorem colLen_zero_twoColTwoDiagram (r : ℕ) : (twoColTwoDiagram r).colLen 0 = r + 2 := by
  rw [twoColTwoDiagram_def, colLen_zero_prependFirstCol]
@[simp] theorem delFirstCol_twoColTwoDiagram (r : ℕ) :
    delFirstCol (twoColTwoDiagram r) =
      YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 2) := by
  rw [twoColTwoDiagram_def, delFirstCol_prependFirstCol]
@[simp] theorem colLen_one_twoColTwoDiagram (r : ℕ) : (twoColTwoDiagram r).colLen 1 = 2 := by
  rw [← colLen_delFirstCol _ 0, delFirstCol_twoColTwoDiagram, colLen_zero_ofPartition_ones]

theorem mem_twoColTwoDiagram_iff (r : ℕ) (c : ℕ × ℕ) :
    c ∈ twoColTwoDiagram r ↔ (c.2 = 0 ∧ c.1 < r + 2) ∨ c = (0, 1) ∨ c = (1, 1) := by
  rw [twoColTwoDiagram_def, mem_prependFirstCol, mem_ofPartition_ones_iff]
  constructor
  · rintro (h | ⟨_, hc1, _⟩)
    · exact Or.inl h
    · rcases (by omega : c.1 = 0 ∨ c.1 = 1) with h0 | h1
      · right; left; ext <;> omega
      · right; right; ext <;> omega
  · rintro (h | rfl | rfl)
    · exact Or.inl h
    · exact Or.inr ⟨Nat.zero_lt_one, by omega⟩
    · exact Or.inr ⟨Nat.zero_lt_one, by omega⟩

theorem two_mul_standardCount_twoColTwoDiagram (r : ℕ) :
    2 * standardCount (twoColTwoDiagram r) = (r + 4) * (r + 1) := by
  induction r with
  | zero =>
    have hc : (twoColTwoDiagram 0).corners = {(1, 1)} := by
      ext ⟨i, j⟩
      simp only [YoungDiagram.mem_corners, YoungDiagram.isCorner_def, Finset.mem_singleton,
        Prod.mk.injEq, mem_twoColTwoDiagram_iff]; omega
    have hc1 : (twoColTwoDiagram 0).IsCorner (1, 1) := by
      rw [← YoungDiagram.mem_corners, hc]; simp
    have he1 : (twoColTwoDiagram 0).erase (1, 1) = hookTwoDiagram 1 := by
      ext ⟨i, j⟩
      simp only [YoungDiagram.mem_cells, hc1.mem_erase_iff, mem_twoColTwoDiagram_iff,
        mem_hookTwoDiagram_iff, ne_eq, Prod.mk.injEq]; omega
    rw [TauCeti.standardCount_eq_sum_corners (by rw [card_twoColTwoDiagram]; omega), hc,
      Finset.sum_singleton, he1, standardCount_hookTwoDiagram]
  | succ r ih =>
    have hc : (twoColTwoDiagram (r + 1)).corners = {(1, 1), (r + 2, 0)} := by
      ext ⟨i, j⟩
      simp only [YoungDiagram.mem_corners, YoungDiagram.isCorner_def, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, mem_twoColTwoDiagram_iff]; omega
    have hc1 : (twoColTwoDiagram (r + 1)).IsCorner (1, 1) := by
      rw [← YoungDiagram.mem_corners, hc]; simp
    have hc2 : (twoColTwoDiagram (r + 1)).IsCorner (r + 2, 0) := by
      rw [← YoungDiagram.mem_corners, hc]; simp
    have he1 : (twoColTwoDiagram (r + 1)).erase (1, 1) = hookTwoDiagram (r + 2) := by
      ext ⟨i, j⟩
      simp only [YoungDiagram.mem_cells, hc1.mem_erase_iff, mem_twoColTwoDiagram_iff,
        mem_hookTwoDiagram_iff, ne_eq, Prod.mk.injEq]; omega
    have he2 : (twoColTwoDiagram (r + 1)).erase (r + 2, 0) = twoColTwoDiagram r := by
      ext ⟨i, j⟩
      simp only [YoungDiagram.mem_cells, hc2.mem_erase_iff, mem_twoColTwoDiagram_iff,
        ne_eq, Prod.mk.injEq]; omega
    rw [TauCeti.standardCount_eq_sum_corners (by rw [card_twoColTwoDiagram]; omega), hc,
      Finset.sum_pair (by simp [Prod.ext_iff]), he1, he2, standardCount_hookTwoDiagram]
    linarith

theorem standardCount_twoColTwoDiagram (r : ℕ) :
    standardCount (twoColTwoDiagram r) = (r + 4) * (r + 1) / 2 := by
  have h := two_mul_standardCount_twoColTwoDiagram r; omega

theorem hookTwoDiagram_le_hookThreeDiagram_iff (a b : ℕ) :
    hookTwoDiagram a ≤ hookThreeDiagram b ↔ a ≤ b := by
  rw [hookTwoDiagram_def, hookThreeDiagram_def, prependFirstCol_le_iff]
  exact ⟨fun h ↦ by omega,
    fun h ↦ ⟨by omega, (ofPartition_ones_le_hookTwoDiagram_iff 1 0).mpr le_rfl⟩⟩

theorem hookTwoDiagram_le_twoColTwoDiagram_iff (a b : ℕ) :
    hookTwoDiagram a ≤ twoColTwoDiagram b ↔ a ≤ b + 1 := by
  rw [hookTwoDiagram_def, twoColTwoDiagram_def, prependFirstCol_le_iff]
  exact ⟨fun h ↦ by omega, fun h ↦ ⟨by omega, (ofPartition_ones_le_iff 1 2).mpr (by omega)⟩⟩

theorem addFirstColBox_ofPartition_ones (r : ℕ) :
    addFirstColBox (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones r)) =
      YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (r + 1)) := by
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, addFirstColBox_def,
    (isAddable_colLen_zero _).mem_addCell_iff, colLen_zero_ofPartition_ones,
    mem_ofPartition_ones_iff, mem_ofPartition_ones_iff]
  simp only [Prod.mk.injEq]; omega

theorem addFirstColBox_hookTwoDiagram (r : ℕ) :
    addFirstColBox (hookTwoDiagram r) = hookTwoDiagram (r + 1) := by
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, addFirstColBox_def,
    (isAddable_colLen_zero _).mem_addCell_iff, colLen_zero_hookTwoDiagram,
    mem_hookTwoDiagram_iff, mem_hookTwoDiagram_iff]
  simp only [Prod.mk.injEq]; omega

theorem addFirstColBox_hookThreeDiagram (r : ℕ) :
    addFirstColBox (hookThreeDiagram r) = hookThreeDiagram (r + 1) := by
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, addFirstColBox_def,
    (isAddable_colLen_zero _).mem_addCell_iff, colLen_zero_hookThreeDiagram,
    mem_hookThreeDiagram_iff, mem_hookThreeDiagram_iff]
  simp only [Prod.mk.injEq]; omega

theorem addFirstColBox_twoColTwoDiagram (r : ℕ) :
    addFirstColBox (twoColTwoDiagram r) = twoColTwoDiagram (r + 1) := by
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, addFirstColBox_def,
    (isAddable_colLen_zero _).mem_addCell_iff, colLen_zero_twoColTwoDiagram,
    mem_twoColTwoDiagram_iff, mem_twoColTwoDiagram_iff]
  simp only [Prod.mk.injEq]; omega

theorem two_mul_choose_two (n : ℕ) : 2 * Nat.choose n 2 = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]
    rcases n with _ | n
    · simp
    · simp; ring

theorem six_mul_choose_three (n : ℕ) : 6 * Nat.choose n 3 = n * (n - 1) * (n - 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, mul_add, ih, show (6 : ℕ) = 3 * 2 from rfl, mul_assoc,
      two_mul_choose_two]
    rcases n with _ | _ | n
    · simp
    · simp
    · simp; ring

theorem le_ofPartition_ones_of_card {μ : YoungDiagram} {r : ℕ}
    (hle : μ ≤ YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones r)) :
    μ = YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones μ.card) := by
  have hd : (delFirstCol μ).card = 0 := by
    rw [YoungDiagram.card, Finset.card_eq_zero]
    refine Finset.eq_empty_of_forall_notMem fun ⟨i, j⟩ hm ↦ ?_
    have := (mem_ofPartition_ones_iff r (i, j + 1)).mp (hle (mem_delFirstCol.mp hm)); omega
  exact eq_ofPartition_ones_of_card_delFirstCol_eq_zero rfl hd

theorem eq_hookTwoDiagram_of_card_delFirstCol_eq_one {μ : YoungDiagram}
    (hdel : (delFirstCol μ).card = 1) : 2 ≤ μ.card ∧ μ = hookTwoDiagram (μ.card - 2) := by
  have hsum := card_delFirstCol_add_colLen μ
  have hcol0 : 1 ≤ μ.colLen 0 := (colLen_one_le_zero μ).trans' (by
    rw [← colLen_delFirstCol μ 0]
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by change 0 < (delFirstCol μ).card; omega)
    exact YoungDiagram.mem_iff_lt_colLen.mp
      ((delFirstCol μ).up_left_mem c.1.zero_le c.2.zero_le hc))
  refine ⟨by omega, ?_⟩
  conv_lhs => rw [← prependFirstCol_delFirstCol μ]
  rw [hookTwoDiagram_def]
  exact prependFirstCol_congr _ _ (by omega) (eq_ofPartition_ones_of_card_eq_one hdel)

theorem le_hookTwoDiagram_of_card {μ : YoungDiagram} {r : ℕ}
    (hle : μ ≤ hookTwoDiagram r) (hc : μ.card = r + 1) :
    μ = YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (r + 1)) ∨
      (1 ≤ r ∧ μ = hookTwoDiagram (r - 1)) := by
  have hdel : (delFirstCol μ).card ≤ 1 := by
    have hcard := Finset.card_le_card (delFirstCol_mono hle)
    change (delFirstCol μ).card ≤ (delFirstCol (hookTwoDiagram r)).card at hcard
    rwa [delFirstCol_hookTwoDiagram, YoungDiagram.card_ofPartition] at hcard
  rcases (by omega : (delFirstCol μ).card = 0 ∨ (delFirstCol μ).card = 1) with h0 | h1
  · exact Or.inl (eq_ofPartition_ones_of_card_delFirstCol_eq_zero hc h0)
  · obtain ⟨h2, heq⟩ := eq_hookTwoDiagram_of_card_delFirstCol_eq_one h1
    exact Or.inr ⟨by omega, by rw [hc, show r + 1 - 2 = r - 1 by omega] at heq; exact heq⟩

theorem eq_hookThree_or_twoColTwo_of_card_delFirstCol_eq_two {μ : YoungDiagram}
    (hdel : (delFirstCol μ).card = 2) :
    (3 ≤ μ.card ∧ μ = hookThreeDiagram (μ.card - 3)) ∨
      (4 ≤ μ.card ∧ μ = twoColTwoDiagram (μ.card - 4)) := by
  let ν := delFirstCol μ
  have hν_card : ν.card = 2 := hdel
  have hν_sum := card_delFirstCol_add_colLen ν
  have hν_pos : 0 < ν.colLen 0 := by
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by change 0 < ν.card; omega)
    exact YoungDiagram.mem_iff_lt_colLen.mp (ν.up_left_mem c.1.zero_le c.2.zero_le hc)
  have hμ_sum := card_delFirstCol_add_colLen μ
  have hμ_col : ν.colLen 0 ≤ μ.colLen 0 := by
    change (delFirstCol μ).colLen 0 ≤ μ.colLen 0
    rw [colLen_delFirstCol]; exact colLen_one_le_zero μ
  rcases (by omega : (delFirstCol ν).card = 0 ∨ (delFirstCol ν).card = 1) with h0 | h1
  · right
    have hν_eq := eq_ofPartition_ones_of_card_delFirstCol_eq_zero hdel h0
    have hν_col0 : ν.colLen 0 = 2 := by
      change (delFirstCol μ).colLen 0 = 2; rw [hν_eq, colLen_zero_ofPartition_ones]
    refine ⟨by omega, ?_⟩
    conv_lhs => rw [← prependFirstCol_delFirstCol μ]
    rw [twoColTwoDiagram_def]
    exact prependFirstCol_congr _ _ (by omega) hν_eq
  · left
    obtain ⟨_, hν_eq⟩ := eq_hookTwoDiagram_of_card_delFirstCol_eq_one h1
    rw [hν_card] at hν_eq
    have hν_col0 : ν.colLen 0 = 1 := by rw [hν_eq, colLen_zero_hookTwoDiagram]
    refine ⟨by omega, ?_⟩
    conv_lhs => rw [← prependFirstCol_delFirstCol μ]
    rw [hookThreeDiagram_def]
    exact prependFirstCol_congr _ _ (by omega) hν_eq

end DiagramFamilies

/-! ### 2. Level-by-Level Inadmissible Path Recursion (`inadmPathCountAt`) -/

section InadmissiblePathRecursion

private lemma sum_ite_eq_sum_subtype {α : Type*} [Fintype α] (p : α → Prop)
    [DecidablePred p] (f : α → ℕ) :
    (∑ a : α, if p a then f a else 0) = ∑ a : { a : α // p a }, f a.1 := by
  rw [← Finset.sum_filter, Finset.sum_subtype (Finset.univ.filter p) (p := p) (fun _ ↦ by simp)]

private lemma bratteliPath_heq {m L : ℕ} {a b : NodeAt m L} (hab : a = b)
    {p : BratteliPath m L a} {q : BratteliPath m L b} (hpq : ∀ i, p i = q i) : HEq p q := by
  subst hab; exact heq_of_eq (DFunLike.ext p q hpq)

private lemma bratteliPath_apply_eq_rootNode {m L : ℕ} {a : NodeAt m L} (q : BratteliPath m L a)
    (i : Fin (L + 1)) (hi : (i : ℕ) = 0) :
    (q i).k = (rootNode m).k ∧ (q i).pos = (rootNode m).pos ∧ (q i).neg = (rootNode m).neg := by
  obtain rfl : i = 0 := Fin.ext hi; rw [bratteliPath_apply_zero]; exact ⟨rfl, rfl, rfl⟩

private lemma bratteliPath_apply_eq_last {m L : ℕ} {a : NodeAt m L} (q : BratteliPath m L a)
    (i : Fin (L + 1)) (hi : (i : ℕ) = L) :
    (q i).k = a.k ∧ (q i).pos = a.pos ∧ (q i).neg = a.neg := by
  obtain rfl : i = Fin.last L := Fin.ext hi; rw [bratteliPath_apply_last]; exact ⟨rfl, rfl, rfl⟩

private lemma bratteliEdge_of_cast {m L k : ℕ} (hk : k = L) {a : NodeAt m L}
    {b : NodeAt m (L + 1)} (hab : BratteliEdge m L a b) {a' : NodeAt m k}
    {b' : NodeAt m (k + 1)} (ha' : a'.k = a.k ∧ a'.pos = a.pos ∧ a'.neg = a.neg)
    (hb' : b'.k = b.k ∧ b'.pos = b.pos ∧ b'.neg = b.neg) : BratteliEdge m k a' b' := by
  subst hk
  exact (BrauerTriple.ext ha'.1 ha'.2.1 ha'.2.2).symm ▸
    (BrauerTriple.ext hb'.1 hb'.2.1 hb'.2.2).symm ▸ hab

private def bratteliPathSnoc {m L : ℕ} {a : NodeAt m L} {target : NodeAt m (L + 1)}
    (q : BratteliPath m L a) (ha : BratteliEdge m L a target) :
    BratteliPath m (L + 1) target where
  toFun i := if hi : (i : ℕ) < L + 1 then q ⟨i, hi⟩ else target.cast (by omega) (by omega)
  apply_zero' := by
    split_ifs with h0
    · have hq := bratteliPath_apply_eq_rootNode q ⟨_, h0⟩ (by simp)
      exact BrauerTriple.ext hq.1 hq.2.1 hq.2.2
    · simp at h0
  apply_last' := by
    split_ifs with hl
    · simp at hl
    · refine BrauerTriple.ext ?_ ?_ ?_ <;> simp
  step_edge' := fun ⟨k, hk⟩ ↦ by
    split_ifs with hk1 hk2
    · exact bratteliEdge_of_cast rfl (bratteliPath_step_edge q ⟨k, by simp at hk2; omega⟩)
        (by simp) (by simp)
    · have hkL : k = L := by simp at hk2; omega
      exact bratteliEdge_of_cast hkL ha
        (bratteliPath_apply_eq_last q _ (by simp [hkL])) (by simp)
    · simp at hk1; omega
    · simp at hk1; omega

private lemma bratteliPathSnoc_apply_lt {m L : ℕ} {a : NodeAt m L} {target : NodeAt m (L + 1)}
    (q : BratteliPath m L a) (ha : BratteliEdge m L a target) (i : Fin (L + 2))
    (hi : (i : ℕ) < L + 1) : bratteliPathSnoc q ha i = q ⟨i, hi⟩ := dite_eq_left hi

private lemma bratteliPathSnoc_apply_castSucc {m L : ℕ} {a : NodeAt m L}
    {target : NodeAt m (L + 1)} (q : BratteliPath m L a) (ha : BratteliEdge m L a target)
    (i : Fin (L + 1)) : bratteliPathSnoc q ha i.castSucc = q i := dite_eq_left i.isLt

private def bratteliPathSuccEquiv (m L : ℕ) (target : NodeAt m (L + 1)) :
    BratteliPath m (L + 1) target ≃
      Σ a : { a : NodeAt m L // BratteliEdge m L a target }, BratteliPath m L a.1 where
  toFun p := ⟨⟨p (Fin.last L).castSucc, by simpa only [Fin.val_last, Fin.succ_last,
    bratteliPath_apply_last] using bratteliPath_step_edge p (Fin.last L)⟩,
    ⟨fun i ↦ p i.castSucc, p.apply_zero', rfl, fun i ↦ p.step_edge' i.castSucc⟩⟩
  invFun x := bratteliPathSnoc x.2 x.1.2
  left_inv p := DFunLike.ext _ _ fun ⟨k, hk⟩ ↦ by
    by_cases hkl : k < L + 1
    · rw [bratteliPathSnoc_apply_lt _ _ ⟨k, hk⟩ hkl]; rfl
    · obtain rfl : k = L + 1 := by omega
      exact (bratteliPathSnoc _ _).apply_last'.trans p.apply_last'.symm
  right_inv := fun ⟨⟨a, ha⟩, q⟩ ↦ by
    have hfst : bratteliPathSnoc q ha (Fin.last L).castSucc = a := by
      rw [bratteliPathSnoc_apply_castSucc, bratteliPath_apply_last]
    exact Sigma.ext (Subtype.ext hfst)
      (bratteliPath_heq hfst fun i ↦ bratteliPathSnoc_apply_castSucc q ha i)

private lemma pathCount_succ (m L : ℕ) (y : NodeAt m (L + 1)) :
    pathCount m (L + 1) y =
      ∑ x : NodeAt m L, if BratteliEdge m L x y then pathCount m L x else 0 := by
  rw [pathCount_def, Fintype.card_congr (bratteliPathSuccEquiv m L y), Fintype.card_sigma]
  simp_rw [← pathCount_def]
  exact (sum_ite_eq_sum_subtype (fun x : NodeAt m L ↦ BratteliEdge m L x y)
    (fun x ↦ pathCount m L x)).symm

/-- Number of `N`-inadmissible Bratteli paths from `rootNode m` to `x : NodeAt m L`. -/
noncomputable def inadmPathCountAt (N m L : ℕ) (x : NodeAt m L) : ℕ :=
  pathCount m L x - admissiblePathCountAt N m L x

/-- Definitional expansion of `inadmPathCountAt`. -/
theorem inadmPathCountAt_def (N m L : ℕ) (x : NodeAt m L) :
    inadmPathCountAt N m L x = pathCount m L x - admissiblePathCountAt N m L x := by
  rfl

theorem admissiblePathCountAt_le_pathCount (N m L : ℕ) (x : NodeAt m L) :
    admissiblePathCountAt N m L x ≤ pathCount m L x := by
  rw [admissiblePathCountAt_def, pathCount_def]
  exact Fintype.card_subtype_le _

theorem inadmPathCountAt_end (N m n : ℕ) (γ : BrauerTriple m n) :
    inadmPathCountAt N m (m + n) (toNodeAtEnd m n γ) = deltaMod m n N γ := by
  rw [inadmPathCountAt_def, admissiblePathCountAt_end]
  have h := admissiblePathCount_add_deltaMod m n N γ
  omega

theorem inadmPathCountAt_eq_zero_of_le (N m L : ℕ) (hL : L ≤ N) (x : NodeAt m L) :
    inadmPathCountAt N m L x = 0 := by
  have hadm : ∀ p : BratteliPath m L x, IsAdmissiblePath N p := fun p ↦
    (isAdmissiblePath_def N p).mpr fun i ↦ by
      rw [isAdmissible_def]
      have h1 := ht_nodeAt_le m i (p i)
      have h2 : i.1 ≤ L := Nat.lt_succ_iff.mp i.isLt
      omega
  rw [inadmPathCountAt_def, admissiblePathCountAt_def, pathCount_def,
    Fintype.card_congr (Equiv.subtypeUnivEquiv hadm), Nat.sub_self]

theorem inadmPathCountAt_of_isExcluded {N m L : ℕ} {x : NodeAt m L} (hx : IsExcluded N x) :
    inadmPathCountAt N m L x = pathCount m L x := by
  have hx' := (not_isAdmissible_iff_isExcluded N x).mpr hx
  rw [inadmPathCountAt_def, admissiblePathCountAt_eq_zero_of_not_isAdmissible hx', Nat.sub_zero]

theorem inadmPathCountAt_succ_of_isAdmissible {N m L : ℕ} {y : NodeAt m (L + 1)}
    (hy : IsAdmissible N y) :
    inadmPathCountAt N m (L + 1) y =
      ∑ x : NodeAt m L, if BratteliEdge m L x y then inadmPathCountAt N m L x else 0 := by
  have hadm := admissiblePathCountAt_succ N m L y
  rw [ite_eq_left hy] at hadm
  have htot := pathCount_succ m L y
  have hsum :
      admissiblePathCountAt N m (L + 1) y +
          (∑ x : NodeAt m L, if BratteliEdge m L x y then inadmPathCountAt N m L x else 0) =
        pathCount m (L + 1) y := by
    rw [hadm, htot, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases he : BratteliEdge m L x y
    · simp only [he, ite_true, inadmPathCountAt_def]
      have hle := admissiblePathCountAt_le_pathCount N m L x
      omega
    · simp [he]
  rw [inadmPathCountAt_def]
  omega

/-- Number of `N`-inadmissible Bratteli paths to `γ : BrauerTriple m r` at level `m + r`. -/
noncomputable def inadmDim (N m r : ℕ) (γ : BrauerTriple m r) : ℕ :=
  inadmPathCountAt N m (m + r) (toNodeAtEnd m r γ)

/-- Definitional expansion of `inadmDim`. -/
theorem inadmDim_def (N m r : ℕ) (γ : BrauerTriple m r) :
    inadmDim N m r γ = inadmPathCountAt N m (m + r) (toNodeAtEnd m r γ) := by
  rfl

theorem inadmDim_end (N m n : ℕ) (γ : BrauerTriple m n) :
    inadmDim N m n γ = deltaMod m n N γ :=
  inadmPathCountAt_end N m n γ

theorem inadmDim_eq_zero_of_le (N m r : ℕ) (hr : m + r ≤ N) (γ : BrauerTriple m r) :
    inadmDim N m r γ = 0 :=
  inadmPathCountAt_eq_zero_of_le N m (m + r) hr _

theorem inadmDim_of_isExcluded {N m r : ℕ} {γ : BrauerTriple m r} (hγ : IsExcluded N γ) :
    inadmDim N m r γ = stableDim γ := by
  rw [inadmDim_def, inadmPathCountAt_of_isExcluded (by simpa using hγ), pathCount_eq_stableDim]

theorem inadmDim_cast {N m r r' : ℕ} (hr : r = r') (γ : BrauerTriple m r) :
    inadmDim N m r' (γ.cast rfl hr) = inadmDim N m r γ := by
  subst hr; rw [BrauerTriple.cast_rfl]

/-- Single Bratteli step from `BrauerTriple m r` to `BrauerTriple m (r + 1)` at level
`m + r`. -/
abbrev BrauerStep (m : ℕ) {r : ℕ} (a : BrauerTriple m r) (b : BrauerTriple m (r + 1)) :
    Prop :=
  BratteliEdge m (m + r) (toNodeAtEnd m r a) (toNodeAtEnd m (r + 1) b)

theorem brauerStep_iff (m : ℕ) {r : ℕ} (a : BrauerTriple m r) (b : BrauerTriple m (r + 1)) :
    BrauerStep m a b ↔
      (b.k = a.k ∧ b.pos = a.pos ∧ a.neg ≤ b.neg ∧ b.neg.card = a.neg.card + 1) ∨
        (b.k = a.k + 1 ∧ b.neg = a.neg ∧ b.pos ≤ a.pos ∧ a.pos.card = b.pos.card + 1) := by
  simpa [BrauerStep] using
    bratteliEdge_iff_ge (Nat.le_add_right m r) (toNodeAtEnd m r a) (toNodeAtEnd m (r + 1) b)

/-- Predecessor triple obtained by prepending a box to the first column of `y.pos` and
decrementing `y.k`. -/
def predAddFirstCol {m r : ℕ} (y : BrauerTriple m (r + 1)) (hk : 0 < y.k) :
    BrauerTriple m r where
  k := y.k - 1
  hk := by have := y.hk; omega
  pos := addFirstColBox y.pos
  neg := y.neg
  card_pos := by rw [card_addFirstColBox, y.card_pos]; have := y.hk.trans (min_le_left _ _); omega
  card_neg := by rw [y.card_neg]; omega

@[simp] theorem predAddFirstCol_k {m r : ℕ} (y : BrauerTriple m (r + 1)) (hk : 0 < y.k) :
    (predAddFirstCol y hk).k = y.k - 1 := by rfl

@[simp] theorem predAddFirstCol_pos {m r : ℕ} (y : BrauerTriple m (r + 1)) (hk : 0 < y.k) :
    (predAddFirstCol y hk).pos = addFirstColBox y.pos := by rfl

@[simp] theorem predAddFirstCol_neg {m r : ℕ} (y : BrauerTriple m (r + 1)) (hk : 0 < y.k) :
    (predAddFirstCol y hk).neg = y.neg := by rfl

theorem ht_predAddFirstCol {m r : ℕ} (y : BrauerTriple m (r + 1)) (hk : 0 < y.k) :
    ht (predAddFirstCol y hk) = ht y + 1 := by
  rw [ht_def, ht_def, predAddFirstCol_pos, predAddFirstCol_neg, colLen_addFirstColBox]
  simp only [ite_true]; omega

private lemma isExcluded_and_brauerStep_iff {N m r : ℕ} {y : BrauerTriple m (r + 1)}
    (hy : IsAdmissible N y) (a : BrauerTriple m r) :
    (IsExcluded N a ∧ BrauerStep m a y) ↔
      ∃ hk : 0 < y.k, ht y = N ∧ a = predAddFirstCol y hk := by
  constructor
  · rintro ⟨ha_ex, hedge⟩
    obtain ⟨hk, hneg, hpos⟩ :=
      eq_addFirstColBox_of_bratteliEdge_isExcluded_isAdmissible (Nat.le_add_right m r)
        hedge (by simpa using ha_ex) (by simpa using hy)
    simp only [toNodeAtEnd_k, toNodeAtEnd_neg, toNodeAtEnd_pos] at hk hneg hpos
    have hyk : 0 < y.k := by omega
    have ha_eq : a = predAddFirstCol y hyk :=
      BrauerTriple.ext (by rw [predAddFirstCol_k]; omega) hpos hneg
    have hht_a : ht a = ht y + 1 := by rw [ha_eq, ht_predAddFirstCol]
    rw [isExcluded_def] at ha_ex; rw [isAdmissible_def] at hy
    exact ⟨hyk, by omega, ha_eq⟩
  · rintro ⟨hk, hht, rfl⟩
    refine ⟨by rw [isExcluded_def, ht_predAddFirstCol, hht]; omega, ?_⟩
    rw [brauerStep_iff]; right
    refine ⟨by simp; omega, rfl, ?_, by rw [predAddFirstCol_pos, card_addFirstColBox]⟩
    rw [predAddFirstCol_pos, addFirstColBox_def]; exact YoungDiagram.le_addCell _ _

theorem inadmDim_succ_eq (N m r : ℕ) {y : BrauerTriple m (r + 1)} (hy : IsAdmissible N y) :
    inadmDim N m (r + 1) y =
      (∑ a : BrauerTriple m r,
        if IsAdmissible N a ∧ BrauerStep m a y then inadmDim N m r a else 0) +
      (if h : 0 < y.k ∧ ht y = N then stableDim (predAddFirstCol y h.1) else 0) := by
  classical
  rw [inadmDim_def]
  let y' : NodeAt m ((m + r) + 1) := toNodeAtEnd m (r + 1) y
  have hy' : IsAdmissible N y' := by simpa [y'] using hy
  change inadmPathCountAt N m ((m + r) + 1) y' = _
  rw [inadmPathCountAt_succ_of_isAdmissible hy']
  rw [Fintype.sum_equiv (equivNodeAtEnd m r) _ (fun a : BrauerTriple m r ↦
    if BratteliEdge m (m + r) (toNodeAtEnd m r a) y' then inadmDim N m r a else 0) fun x ↦ by
    have hx : toNodeAtEnd m r (equivNodeAtEnd m r x) = x := by simp
    rw [inadmDim_def, hx]]
  have hsum_split :
      (∑ a : BrauerTriple m r,
        if BratteliEdge m (m + r) (toNodeAtEnd m r a) y' then inadmDim N m r a else 0) =
      (∑ a : BrauerTriple m r,
        if IsAdmissible N a ∧ BrauerStep m a y then inadmDim N m r a else 0) +
      (∑ a : BrauerTriple m r,
        if IsExcluded N a ∧ BrauerStep m a y then stableDim a else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : IsAdmissible N a
    · have hex : ¬ IsExcluded N a := (not_isExcluded_iff_isAdmissible N a).mpr ha
      by_cases he : BrauerStep m a y
      · have he' : BratteliEdge m (m + r) (toNodeAtEnd m r a) y' := he
        simp [ha, hex, he, he']
      · have he' : ¬ BratteliEdge m (m + r) (toNodeAtEnd m r a) y' := he
        simp [ha, hex, he, he']
    · have hex : IsExcluded N a := (not_isAdmissible_iff_isExcluded N a).mp ha
      by_cases he : BrauerStep m a y
      · have he' : BratteliEdge m (m + r) (toNodeAtEnd m r a) y' := he
        simp [ha, hex, he, he', inadmDim_of_isExcluded hex]
      · have he' : ¬ BratteliEdge m (m + r) (toNodeAtEnd m r a) y' := he
        simp [ha, hex, he, he']
  rw [hsum_split]
  congr 1
  by_cases hcond : 0 < y.k ∧ ht y = N
  · rw [dite_eq_left hcond]
    have hpt : ∀ a : BrauerTriple m r,
        (if IsExcluded N a ∧ BrauerStep m a y then stableDim a else 0) =
          if a = predAddFirstCol y hcond.1 then stableDim a else 0 := fun a ↦ by
      by_cases ha : a = predAddFirstCol y hcond.1
      · have h := (isExcluded_and_brauerStep_iff hy a).mpr ⟨hcond.1, hcond.2, ha⟩
        rw [ha] at h; simp [ha, h.1, h.2]
      · have h : ¬ (IsExcluded N a ∧ BrauerStep m a y) :=
          fun h' ↦ ha ((isExcluded_and_brauerStep_iff hy a).mp h').2.2
        simp [ha, h]
    simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · rw [dite_eq_right hcond]
    refine Finset.sum_eq_zero fun a _ ↦ ite_eq_right fun h ↦ ?_
    obtain ⟨hk, hht, _⟩ := (isExcluded_and_brauerStep_iff hy a).mp h
    exact False.elim (hcond ⟨hk, hht⟩)

private noncomputable def predTerm (N m n : ℕ) (hn : 1 ≤ n) (γ : BrauerTriple m n) : ℕ :=
  if h : 0 < γ.k ∧ ht γ = N then
    stableDim (predAddFirstCol (γ.cast rfl (by omega : n = (n - 1) + 1))
      (by simp only [BrauerTriple.cast_k]; exact h.1))
  else 0

private lemma predTerm_eq_zero {N m n : ℕ} (hn : 1 ≤ n) {γ : BrauerTriple m n}
    (h : ¬ (0 < γ.k ∧ ht γ = N)) : predTerm N m n hn γ = 0 := dite_eq_right h

private lemma predTerm_eq {N m n : ℕ} (hn : 1 ≤ n) {γ : BrauerTriple m n}
    (h : 0 < γ.k ∧ ht γ = N) (hr : n = (n - 1) + 1) :
    predTerm N m n hn γ =
      stableDim (predAddFirstCol (γ.cast rfl hr)
        (by simp only [BrauerTriple.cast_k]; exact h.1)) := by
  simp only [predTerm, dite_eq_left h]

theorem sum_adm_ite_eq {N m r : ℕ} {a₀ : BrauerTriple m r} (ha₀ : IsAdmissible N a₀)
    (y : BrauerTriple m (r + 1)) (c : ℕ) :
    (∑ a : BrauerTriple m r,
      if IsAdmissible N a ∧ BrauerStep m a y then (if a = a₀ then c else 0) else 0) =
      if BrauerStep m a₀ y then c else 0 := by
  have hpt : ∀ a : BrauerTriple m r,
      (if IsAdmissible N a ∧ BrauerStep m a y then (if a = a₀ then c else 0) else 0) =
        if a = a₀ then (if BrauerStep m a₀ y then c else 0) else 0 := fun a ↦ by
    by_cases ha : a = a₀
    · subst ha; simp [ha₀]
    · simp [ha]
  simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem sum_adm_ite_add {N m r : ℕ} (y : BrauerTriple m (r + 1))
    (f g : BrauerTriple m r → ℕ) :
    (∑ a : BrauerTriple m r,
      if IsAdmissible N a ∧ BrauerStep m a y then f a + g a else 0) =
      (∑ a : BrauerTriple m r, if IsAdmissible N a ∧ BrauerStep m a y then f a else 0) +
        (∑ a : BrauerTriple m r, if IsAdmissible N a ∧ BrauerStep m a y then g a else 0) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_; split_ifs <;> simp

private lemma sum_toFinset_eq_list_sum {α : Type*} [DecidableEq α] (f : α → ℕ) :
    ∀ L : List α, L.Nodup → (∑ x ∈ L.toFinset, f x) = (L.map f).sum
  | [], _ => by simp
  | a :: t, hnd => by
    simp only [List.nodup_cons] at hnd
    rw [List.toFinset_cons, Finset.sum_insert (by simp [hnd.1]), List.map_cons, List.sum_cons,
      sum_toFinset_eq_list_sum f t hnd.2]

theorem sum_ite_eq_list_sum {α : Type*} [Fintype α]
    (P : α → Prop) [DecidablePred P] (f : α → ℕ) (L : List α)
    (hP : ∀ x, P x ↔ x ∈ L) (hnd : L.Nodup) :
    (∑ x : α, if P x then f x else 0) = (L.map f).sum := by
  classical
  rw [← Finset.sum_filter, show Finset.univ.filter P = L.toFinset from by ext x; simp [hP]]
  exact sum_toFinset_eq_list_sum f L hnd

private lemma deltaMod_le_stableDim (m n N : ℕ) (γ : BrauerTriple m n) :
    deltaMod m n N γ ≤ stableDim γ := by
  have h := admissiblePathCount_add_deltaMod m n N γ
  rw [pathCount_eq_stableDim] at h; omega

private lemma isMod_iff_inadmDim_pos {m n N : ℕ} (γ : BrauerTriple m n) :
    IsMod m n N γ ↔ IsAdmissible N γ ∧ 0 < inadmDim N m n γ := by
  rw [isMod_def, inadmDim_end]

theorem deficitTerm_eq_sq_sub (d δ : ℕ) (h : δ ≤ d) :
    ((d ^ 2 - (d - δ) ^ 2 : ℕ) : ℤ) = 2 * (d : ℤ) * δ - (δ : ℤ) ^ 2 := by
  have h2 : (d - δ) ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left (Nat.sub_le d δ) 2
  zify [h, h2]; ring

/-- Five-tuple invariant `(k, |γ₊ \ c₁|, c₂(γ₊), |γ₋ \ c₁|, c₂(γ₋))` distinguishing triples. -/
def tripleTag {m n : ℕ} (γ : BrauerTriple m n) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (γ.k, (delFirstCol γ.pos).card, γ.pos.colLen 1, (delFirstCol γ.neg).card, γ.neg.colLen 1)

/-- Definitional expansion of `tripleTag`. -/
theorem tripleTag_def {m n : ℕ} (γ : BrauerTriple m n) :
    tripleTag γ =
      (γ.k, (delFirstCol γ.pos).card, γ.pos.colLen 1,
        (delFirstCol γ.neg).card, γ.neg.colLen 1) := by
  rfl

theorem ne_of_tripleTag_ne {m n : ℕ} {a b : BrauerTriple m n}
    (h : tripleTag a ≠ tripleTag b) : a ≠ b :=
  fun heq ↦ h (congrArg tripleTag heq)

end InadmissiblePathRecursion

/-! ### 3. `l = 2` (`N = m + n - 2`, `2 ≤ m`, `2 ≤ n`) -/

section CaseL2

/-- Unique modified triple `(1, [1^{m-1}], [1^{n-1}]) ∈ Mod(m, n, m + n - 2)`
(`\eqref{leq2gam}`). -/
def l2ModTriple (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) : BrauerTriple m n where
  k := 1; hk := le_min (by omega) (by omega)
  pos := YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (m - 1))
  neg := YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (n - 1))
  card_pos := by rw [YoungDiagram.card_ofPartition]
  card_neg := by rw [YoungDiagram.card_ofPartition]

@[simp] theorem l2ModTriple_k (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (l2ModTriple m n hm hn).k = 1 := by rfl

@[simp] theorem l2ModTriple_pos (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (l2ModTriple m n hm hn).pos =
      YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (m - 1)) := by rfl

@[simp] theorem l2ModTriple_neg (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (l2ModTriple m n hm hn).neg =
      YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (n - 1)) := by rfl

@[simp] theorem ht_l2ModTriple (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ht (l2ModTriple m n hm hn) = m + n - 2 := by
  rw [ht_def, l2ModTriple_pos, l2ModTriple_neg, colLen_zero_ofPartition_ones,
    colLen_zero_ofPartition_ones]; omega

/-- Dimension `d_{m, n}(γ) = m * n` for `γ = (1, [1^{m-1}], [1^{n-1}])` (`\eqref{leq2gam}`). -/
theorem stableDim_l2ModTriple (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    stableDim (l2ModTriple m n hm hn) = m * n := by
  rw [stableDim_eq_choose_mul_standardCount, l2ModTriple_k, l2ModTriple_pos, l2ModTriple_neg,
    standardCount_ofPartition_ones, standardCount_ofPartition_ones]; simp

private lemma inadmDim_l2_depth1 {m n : ℕ} (_hm : 2 ≤ m) (hn : 2 ≤ n)
    {a : BrauerTriple m (n - 1)} (ha : IsAdmissible (m + n - 2) a) :
    inadmDim (m + n - 2) m (n - 1) a = 0 := by
  have hr : n - 1 = (n - 2) + 1 := by omega
  let a' : BrauerTriple m ((n - 2) + 1) := a.cast rfl hr
  have ha' : IsAdmissible (m + n - 2) a' := by simpa [a'] using ha
  rw [← inadmDim_cast hr a, inadmDim_succ_eq _ _ _ ha']
  have hsum0 : (∑ x : BrauerTriple m (n - 2),
      if IsAdmissible (m + n - 2) x ∧ BrauerStep m x a' then
        inadmDim (m + n - 2) m (n - 2) x else 0) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by
      split_ifs <;> simp [inadmDim_eq_zero_of_le (m + n - 2) m (n - 2) (by omega) x]
  have hno : ¬ (0 < a'.k ∧ ht a' = m + n - 2) := by
    rintro ⟨hk, hht⟩; have := ht_add_delFirstCol_cards a'; omega
  rw [hsum0, zero_add, dite_eq_right hno]

private lemma inadmDim_l2_depth0 {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {γ : BrauerTriple m n} (hγ : IsAdmissible (m + n - 2) γ) :
    inadmDim (m + n - 2) m n γ = if γ = l2ModTriple m n hm hn then 1 else 0 := by
  have hn1 : n = (n - 1) + 1 := by omega
  let γ' : BrauerTriple m ((n - 1) + 1) := γ.cast rfl hn1
  have hγ' : IsAdmissible (m + n - 2) γ' := by simpa [γ'] using hγ
  rw [← inadmDim_cast hn1 γ, inadmDim_succ_eq _ _ _ hγ']
  have hsum0 : (∑ a : BrauerTriple m (n - 1),
      if IsAdmissible (m + n - 2) a ∧ BrauerStep m a γ' then
        inadmDim (m + n - 2) m (n - 1) a else 0) = 0 :=
    Finset.sum_eq_zero fun a _ ↦ by split_ifs with h <;> [exact inadmDim_l2_depth1 hm hn h.1; rfl]
  rw [hsum0, zero_add]
  by_cases hγ_eq : γ = l2ModTriple m n hm hn
  · rw [hγ_eq, ite_eq_left rfl]
    have hcond : 0 < γ'.k ∧ ht γ' = m + n - 2 := by simp [γ', hγ_eq]
    rw [dite_eq_left hcond, stableDim_eq_choose_mul_standardCount]
    simp only [γ', hγ_eq, predAddFirstCol_k, predAddFirstCol_pos, predAddFirstCol_neg,
      BrauerTriple.cast_k, BrauerTriple.cast_pos, BrauerTriple.cast_neg, l2ModTriple_k,
      l2ModTriple_pos, l2ModTriple_neg, addFirstColBox_ofPartition_ones,
      standardCount_ofPartition_ones]
    simp
  · rw [ite_eq_right hγ_eq]
    refine dite_eq_right fun ⟨hk, hht⟩ ↦ hγ_eq ?_
    have hcards := ht_add_delFirstCol_cards γ'
    simp only [γ', BrauerTriple.cast_k, BrauerTriple.cast_pos, BrauerTriple.cast_neg,
      ht_cast] at hk hht hcards
    have hk1 : γ.k = 1 := by omega
    ext1
    · exact hk1
    · exact eq_ofPartition_ones_of_card_delFirstCol_eq_zero (by rw [γ.card_pos, hk1]) (by omega)
    · exact eq_ofPartition_ones_of_card_delFirstCol_eq_zero (by rw [γ.card_neg, hk1]) (by omega)

/-- For `l = 2` (`2 ≤ m`, `2 ≤ n`), `δ_{m,n,m+n-2}(1, [1^{m-1}], [1^{n-1}]) = 1`
(`\eqref{leq2delt}`). -/
theorem deltaMod_l2_triple (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    deltaMod m n (m + n - 2) (l2ModTriple m n hm hn) = 1 := by
  have hadm : IsAdmissible (m + n - 2) (l2ModTriple m n hm hn) := by
    rw [isAdmissible_def, ht_l2ModTriple]
  rw [← inadmDim_end, inadmDim_l2_depth0 hm hn hadm, ite_eq_left rfl]

/-- For `l = 2` (`2 ≤ m`, `2 ≤ n`), `Mod(m, n, m + n - 2) = {(1, [1^{m-1}], [1^{n-1}])}`. -/
theorem isMod_l2_iff (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) (γ : BrauerTriple m n) :
    IsMod m n (m + n - 2) γ ↔ γ = l2ModTriple m n hm hn := by
  rw [isMod_iff_inadmDim_pos]
  refine ⟨fun ⟨hadm, hpos⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [inadmDim_l2_depth0 hm hn hadm] at hpos; by_contra hne; simp [hne] at hpos
  · subst h
    have hadm : IsAdmissible (m + n - 2) (l2ModTriple m n hm hn) := by
      rw [isAdmissible_def, ht_l2ModTriple]
    exact ⟨hadm, by rw [inadmDim_l2_depth0 hm hn hadm]; simp⟩

/-- Exact `l = 2` deficit polynomial (`\eqref{eq:mod1}`): `Δ(m, n; m + n - 2) = 2 * m * n - 1`
for `2 ≤ m`, `2 ≤ n`. -/
theorem deficitDelta_l2_eq (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    deficitDelta m n (m + n - 2) = 2 * m * n - 1 := by
  classical
  rw [deficitDelta_def, sum_ite_eq_list_sum (IsMod m n (m + n - 2))
    (fun γ ↦ stableDim γ ^ 2 - (stableDim γ - deltaMod m n (m + n - 2) γ) ^ 2)
    [l2ModTriple m n hm hn] (fun γ ↦ by simp [isMod_l2_iff m n hm hn]) (by simp)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    stableDim_l2ModTriple, deltaMod_l2_triple]
  have h1 : 1 ≤ m * n := by nlinarith
  have h2 : 1 ≤ 2 * m * n := by nlinarith
  have hz := deficitTerm_eq_sq_sub (m * n) 1 h1
  push_cast at hz; zify [h2]; linarith

/-- Check sequence for `l = 2`, `m = 2`, `2 ≤ n ≤ 14` (`L1060`). -/
theorem deficitDelta_l2_seq :
    (List.range' 2 13).map (fun n ↦ deficitDelta 2 n (2 + n - 2)) =
      [7, 11, 15, 19, 23, 27, 31, 35, 39, 43, 47, 51, 55] := by
  have h : (List.range' 2 13).map (fun n ↦ deficitDelta 2 n (2 + n - 2)) =
      (List.range' 2 13).map (fun n ↦ 2 * 2 * n - 1) := by
    refine List.map_congr_left fun n hn ↦ ?_
    rcases List.mem_range'.mp hn with ⟨i, _, rfl⟩
    exact deficitDelta_l2_eq 2 (2 + 1 * i) le_rfl (by omega)
  rw [h]; decide

end CaseL2

/-! ### 4. `l = 3` (`N = m + n - 3`) -/

section CaseL3

/-- Modified triple `γ₁ = (1, [2, 1^{m-3}], [1^{n-1}])` for `l = 3` (`3 ≤ m`, `1 ≤ n`). -/
def l3ModTriple1 (m n : ℕ) (hm : 3 ≤ m) (hn : 1 ≤ n) : BrauerTriple m n where
  k := 1; hk := le_min (by omega) (by omega)
  pos := hookTwoDiagram (m - 3)
  neg := YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (n - 1))
  card_pos := by rw [card_hookTwoDiagram]; omega
  card_neg := by rw [YoungDiagram.card_ofPartition]

/-- Modified triple `γ₂ = (1, [1^{m-1}], [2, 1^{n-3}])` for `l = 3` (`1 ≤ m`, `3 ≤ n`). -/
def l3ModTriple2 (m n : ℕ) (hm : 1 ≤ m) (hn : 3 ≤ n) : BrauerTriple m n where
  k := 1; hk := le_min (by omega) (by omega)
  pos := YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (m - 1))
  neg := hookTwoDiagram (n - 3)
  card_pos := by rw [YoungDiagram.card_ofPartition]
  card_neg := by rw [card_hookTwoDiagram]; omega

/-- Modified triple `γ₃ = (2, [1^{m-2}], [1^{n-2}])` for `l = 3` (`2 ≤ m`, `2 ≤ n`). -/
def l3ModTriple3 (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) : BrauerTriple m n where
  k := 2; hk := le_min hm hn
  pos := YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (m - 2))
  neg := YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (n - 2))
  card_pos := by rw [YoungDiagram.card_ofPartition]
  card_neg := by rw [YoungDiagram.card_ofPartition]

@[simp] theorem l3ModTriple1_k (m n : ℕ) (hm : 3 ≤ m) (hn : 1 ≤ n) :
    (l3ModTriple1 m n hm hn).k = 1 := by rfl
@[simp] theorem l3ModTriple1_pos (m n : ℕ) (hm : 3 ≤ m) (hn : 1 ≤ n) :
    (l3ModTriple1 m n hm hn).pos = hookTwoDiagram (m - 3) := by rfl
@[simp] theorem l3ModTriple1_neg (m n : ℕ) (hm : 3 ≤ m) (hn : 1 ≤ n) :
    (l3ModTriple1 m n hm hn).neg =
      YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (n - 1)) := by rfl

@[simp] theorem l3ModTriple2_k (m n : ℕ) (hm : 1 ≤ m) (hn : 3 ≤ n) :
    (l3ModTriple2 m n hm hn).k = 1 := by rfl
@[simp] theorem l3ModTriple2_pos (m n : ℕ) (hm : 1 ≤ m) (hn : 3 ≤ n) :
    (l3ModTriple2 m n hm hn).pos =
      YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (m - 1)) := by rfl
@[simp] theorem l3ModTriple2_neg (m n : ℕ) (hm : 1 ≤ m) (hn : 3 ≤ n) :
    (l3ModTriple2 m n hm hn).neg = hookTwoDiagram (n - 3) := by rfl

@[simp] theorem l3ModTriple3_k (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (l3ModTriple3 m n hm hn).k = 2 := by rfl
@[simp] theorem l3ModTriple3_pos (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (l3ModTriple3 m n hm hn).pos =
      YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (m - 2)) := by rfl
@[simp] theorem l3ModTriple3_neg (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (l3ModTriple3 m n hm hn).neg =
      YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (n - 2)) := by rfl

@[simp] theorem ht_l3ModTriple1 (m n : ℕ) (hm : 3 ≤ m) (hn : 1 ≤ n) :
    ht (l3ModTriple1 m n hm hn) = m + n - 3 := by
  rw [ht_def, l3ModTriple1_pos, l3ModTriple1_neg, colLen_zero_hookTwoDiagram,
    colLen_zero_ofPartition_ones]; omega
@[simp] theorem ht_l3ModTriple2 (m n : ℕ) (hm : 1 ≤ m) (hn : 3 ≤ n) :
    ht (l3ModTriple2 m n hm hn) = m + n - 3 := by
  rw [ht_def, l3ModTriple2_pos, l3ModTriple2_neg, colLen_zero_ofPartition_ones,
    colLen_zero_hookTwoDiagram]; omega
@[simp] theorem ht_l3ModTriple3 (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ht (l3ModTriple3 m n hm hn) = m + n - 4 := by
  rw [ht_def, l3ModTriple3_pos, l3ModTriple3_neg, colLen_zero_ofPartition_ones,
    colLen_zero_ofPartition_ones]; omega

/-- `d_{m, n}(γ₁) = m * n * (m - 2)` (`L1138`, `L1204`). -/
theorem stableDim_l3ModTriple1 (m n : ℕ) (hm : 3 ≤ m) (hn : 1 ≤ n) :
    stableDim (l3ModTriple1 m n hm hn) = m * n * (m - 2) := by
  rw [stableDim_eq_choose_mul_standardCount, l3ModTriple1_k, l3ModTriple1_pos, l3ModTriple1_neg,
    standardCount_hookTwoDiagram, standardCount_ofPartition_ones]
  simp only [Nat.choose_one_right, Nat.factorial_one, mul_one, show m - 3 + 1 = m - 2 by omega]

/-- `d_{m, n}(γ₂) = m * n * (n - 2)` (`L1084`, `L1139`, `L1205`). -/
theorem stableDim_l3ModTriple2 (m n : ℕ) (hm : 1 ≤ m) (hn : 3 ≤ n) :
    stableDim (l3ModTriple2 m n hm hn) = m * n * (n - 2) := by
  rw [stableDim_eq_choose_mul_standardCount, l3ModTriple2_k, l3ModTriple2_pos, l3ModTriple2_neg,
    standardCount_ofPartition_ones, standardCount_hookTwoDiagram]
  simp only [Nat.choose_one_right, Nat.factorial_one, mul_one, show n - 3 + 1 = n - 2 by omega]

/-- `2 * d_{m, n}(γ₃) = m * (m - 1) * n * (n - 1)` (`L1085`, `L1140`, `L1206`). -/
theorem two_mul_stableDim_l3ModTriple3 (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    2 * stableDim (l3ModTriple3 m n hm hn) = m * (m - 1) * n * (n - 1) := by
  rw [stableDim_eq_choose_mul_standardCount, l3ModTriple3_k, l3ModTriple3_pos, l3ModTriple3_neg,
    standardCount_ofPartition_ones, standardCount_ofPartition_ones, show (2 : ℕ)! = 2 from rfl,
    mul_one, mul_one]
  calc 2 * (m.choose 2 * n.choose 2 * 2) = (2 * m.choose 2) * (2 * n.choose 2) := by ring
    _ = _ := by rw [two_mul_choose_two, two_mul_choose_two]; ring

private lemma l3ModTriple1_ne_2 (m n : ℕ) (hm : 3 ≤ m) (hn : 3 ≤ n) :
    l3ModTriple1 m n hm (by omega) ≠ l3ModTriple2 m n (by omega) hn :=
  ne_of_tripleTag_ne (by simp [tripleTag, YoungDiagram.card])
private lemma l3ModTriple1_ne_3 (m n : ℕ) (hm : 3 ≤ m) (hn : 2 ≤ n) :
    l3ModTriple1 m n hm (by omega) ≠ l3ModTriple3 m n (by omega) hn :=
  ne_of_tripleTag_ne (by simp [tripleTag, YoungDiagram.card])
private lemma l3ModTriple2_ne_3 (m n : ℕ) (hm : 2 ≤ m) (hn : 3 ≤ n) :
    l3ModTriple2 m n (by omega) hn ≠ l3ModTriple3 m n hm (by omega) :=
  ne_of_tripleTag_ne (by simp [tripleTag, YoungDiagram.card])

private def l3Depth1Adm (m n : ℕ) (hm : 1 ≤ m) (hn : 2 ≤ n) : BrauerTriple m (n - 1) where
  k := 1; hk := le_min hm (by omega)
  pos := YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (m - 1))
  neg := YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (n - 2))
  card_pos := by rw [YoungDiagram.card_ofPartition]
  card_neg := by rw [YoungDiagram.card_ofPartition]; omega

@[simp] private lemma l3Depth1Adm_k (m n : ℕ) (hm : 1 ≤ m) (hn : 2 ≤ n) :
    (l3Depth1Adm m n hm hn).k = 1 := rfl
@[simp] private lemma l3Depth1Adm_pos (m n : ℕ) (hm : 1 ≤ m) (hn : 2 ≤ n) :
    (l3Depth1Adm m n hm hn).pos =
      YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (m - 1)) := rfl
@[simp] private lemma l3Depth1Adm_neg (m n : ℕ) (hm : 1 ≤ m) (hn : 2 ≤ n) :
    (l3Depth1Adm m n hm hn).neg =
      YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (n - 2)) := rfl

private lemma inadmDim_l3_depth2 {m n : ℕ} (_hm : 2 ≤ m) (hn : 3 ≤ n)
    {x : BrauerTriple m (n - 2)} (hx : IsAdmissible (m + n - 3) x) :
    inadmDim (m + n - 3) m (n - 2) x = 0 := by
  have hr : n - 2 = (n - 3) + 1 := by omega
  let x' : BrauerTriple m ((n - 3) + 1) := x.cast rfl hr
  have hx' : IsAdmissible (m + n - 3) x' := by simpa [x'] using hx
  rw [← inadmDim_cast hr x, inadmDim_succ_eq _ _ _ hx']
  have hsum0 : (∑ y : BrauerTriple m (n - 3),
      if IsAdmissible (m + n - 3) y ∧ BrauerStep m y x' then
        inadmDim (m + n - 3) m (n - 3) y else 0) = 0 :=
    Finset.sum_eq_zero fun y _ ↦ by
      split_ifs <;> simp [inadmDim_eq_zero_of_le (m + n - 3) m (n - 3) (by omega) y]
  have hno : ¬ (0 < x'.k ∧ ht x' = m + n - 3) := by
    rintro ⟨hk, hht⟩; have := ht_add_delFirstCol_cards x'; omega
  rw [hsum0, zero_add, dite_eq_right hno]

private lemma inadmDim_l3_depth1 {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n)
    {a : BrauerTriple m (n - 1)} (ha : IsAdmissible (m + n - 3) a) :
    inadmDim (m + n - 3) m (n - 1) a =
      if a = l3Depth1Adm m n (by omega) (by omega) then 1 else 0 := by
  have hr : n - 1 = (n - 2) + 1 := by omega
  let a' : BrauerTriple m ((n - 2) + 1) := a.cast rfl hr
  have ha' : IsAdmissible (m + n - 3) a' := by simpa [a'] using ha
  rw [← inadmDim_cast hr a, inadmDim_succ_eq _ _ _ ha']
  have hsum0 : (∑ x : BrauerTriple m (n - 2),
      if IsAdmissible (m + n - 3) x ∧ BrauerStep m x a' then
        inadmDim (m + n - 3) m (n - 2) x else 0) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by split_ifs with h <;> [exact inadmDim_l3_depth2 hm hn h.1; rfl]
  rw [hsum0, zero_add]
  by_cases ha_eq : a = l3Depth1Adm m n (by omega) (by omega)
  · rw [ha_eq, ite_eq_left rfl]
    have hcond : 0 < a'.k ∧ ht a' = m + n - 3 := by
      refine ⟨by simp [a', ha_eq], ?_⟩
      dsimp only [a']
      rw [ht_cast, ha_eq, ht_def, l3Depth1Adm_pos, l3Depth1Adm_neg, colLen_zero_ofPartition_ones,
        colLen_zero_ofPartition_ones]
      omega
    rw [dite_eq_left hcond, stableDim_eq_choose_mul_standardCount]
    simp only [a', ha_eq, predAddFirstCol_k, predAddFirstCol_pos, predAddFirstCol_neg,
      BrauerTriple.cast_k, BrauerTriple.cast_pos, BrauerTriple.cast_neg, l3Depth1Adm_k,
      l3Depth1Adm_pos, l3Depth1Adm_neg, addFirstColBox_ofPartition_ones,
      standardCount_ofPartition_ones]
    simp
  · rw [ite_eq_right ha_eq]; refine dite_eq_right fun ⟨hk, hht⟩ ↦ ha_eq ?_
    have hcards := ht_add_delFirstCol_cards a'
    simp only [a', BrauerTriple.cast_k, BrauerTriple.cast_pos, BrauerTriple.cast_neg,
      ht_cast] at hk hht hcards
    have hk1 : a.k = 1 := by omega
    ext1
    · exact hk1
    · exact eq_ofPartition_ones_of_card_delFirstCol_eq_zero (by rw [a.card_pos, hk1]) (by omega)
    · exact eq_ofPartition_ones_of_card_delFirstCol_eq_zero (by rw [a.card_neg, hk1]; omega)
        (by omega)

private lemma brauerStep_l3Depth1Adm_iff {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n)
    {γ : BrauerTriple m n} (hγ : IsAdmissible (m + n - 3) γ) :
    BrauerStep m (l3Depth1Adm m n (by omega) (by omega))
        (γ.cast rfl (by omega : n = (n - 1) + 1)) ↔
      γ = l3ModTriple2 m n (by omega) hn ∨ γ = l3ModTriple3 m n hm (by omega) := by
  rw [brauerStep_iff]
  simp only [BrauerTriple.cast_k, BrauerTriple.cast_pos, BrauerTriple.cast_neg]
  constructor
  · rintro (⟨hk, hpos, hle, _⟩ | ⟨hk, hneg, hle, _⟩)
    · left
      simp only [l3Depth1Adm_k, l3Depth1Adm_pos, l3Depth1Adm_neg] at hk hpos hle
      have hcol_le := YoungDiagram.colLen_le_of_le hle 0
      rw [colLen_zero_ofPartition_ones] at hcol_le
      rw [isAdmissible_def, ht_def, hpos, colLen_zero_ofPartition_ones] at hγ
      have hsum := card_delFirstCol_add_colLen γ.neg
      have hcard := γ.card_neg
      have hdel1 : (delFirstCol γ.neg).card = 1 := by omega
      obtain ⟨_, hneg_eq⟩ := eq_hookTwoDiagram_of_card_delFirstCol_eq_one hdel1
      rw [hcard, hk] at hneg_eq
      ext1 <;> simp [hk, hpos, hneg_eq, show n - 1 - 2 = n - 3 by omega]
    · right
      simp only [l3Depth1Adm_k, l3Depth1Adm_pos, l3Depth1Adm_neg] at hk hneg hle
      have hpos_eq := le_ofPartition_ones_of_card hle
      rw [γ.card_pos, hk] at hpos_eq
      ext1 <;> simp [hk, hpos_eq, hneg]
  · rintro (rfl | rfl)
    · left; refine ⟨rfl, rfl, ?_, by simp; omega⟩
      rw [l3ModTriple2_neg]; exact (ofPartition_ones_le_hookTwoDiagram_iff _ _).mpr (by omega)
    · right; refine ⟨rfl, rfl, ?_, by simp; omega⟩
      exact (ofPartition_ones_le_iff _ _).mpr (by omega)

private lemma l3PredCond_iff {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n) (γ : BrauerTriple m n) :
    (0 < γ.k ∧ ht γ = m + n - 3) ↔
      (∃ hm3 : 3 ≤ m, γ = l3ModTriple1 m n hm3 (by omega)) ∨
        γ = l3ModTriple2 m n (by omega) hn := by
  constructor
  · rintro ⟨hk, hht⟩; have hcards := ht_add_delFirstCol_cards γ
    have hk1 : γ.k = 1 := by omega
    rcases (by omega : ((delFirstCol γ.pos).card = 1 ∧ (delFirstCol γ.neg).card = 0) ∨
        ((delFirstCol γ.pos).card = 0 ∧ (delFirstCol γ.neg).card = 1)) with
        ⟨hp1, hn0⟩ | ⟨hp0, hn1⟩
    · obtain ⟨hp2, hpos_eq⟩ := eq_hookTwoDiagram_of_card_delFirstCol_eq_one hp1
      have hm3 : 3 ≤ m := by rw [γ.card_pos, hk1] at hp2; omega
      rw [γ.card_pos, hk1, show m - 1 - 2 = m - 3 by omega] at hpos_eq
      exact Or.inl ⟨hm3, by
        ext1
        · exact hk1
        · exact hpos_eq
        · exact eq_ofPartition_ones_of_card_delFirstCol_eq_zero (by rw [γ.card_neg, hk1]) hn0⟩
    · obtain ⟨_, hneg_eq⟩ := eq_hookTwoDiagram_of_card_delFirstCol_eq_one hn1
      rw [γ.card_neg, hk1, show n - 1 - 2 = n - 3 by omega] at hneg_eq
      exact Or.inr (by
        ext1
        · exact hk1
        · exact eq_ofPartition_ones_of_card_delFirstCol_eq_zero (by rw [γ.card_pos, hk1]) hp0
        · exact hneg_eq)
  · rintro (⟨hm3, rfl⟩ | rfl) <;> simp

private lemma inadmDim_l3_depth0_eq {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n)
    {γ : BrauerTriple m n} (hγ : IsAdmissible (m + n - 3) γ) :
    inadmDim (m + n - 3) m n γ =
      (if BrauerStep m (l3Depth1Adm m n (by omega) (by omega))
          (γ.cast rfl (by omega : n = (n - 1) + 1)) then 1 else 0) +
      (if h : 0 < γ.k ∧ ht γ = m + n - 3 then
        stableDim (predAddFirstCol (γ.cast rfl (by omega : n = (n - 1) + 1))
          (by simp only [BrauerTriple.cast_k]; exact h.1)) else 0) := by
  have hn1 : n = (n - 1) + 1 := by omega
  let γ' : BrauerTriple m ((n - 1) + 1) := γ.cast rfl hn1
  have hγ' : IsAdmissible (m + n - 3) γ' := by simpa [γ'] using hγ
  rw [← inadmDim_cast hn1 γ, inadmDim_succ_eq _ _ _ hγ']
  let d1 := l3Depth1Adm m n (by omega) (by omega)
  have hd1_adm : IsAdmissible (m + n - 3) d1 := by
    rw [isAdmissible_def, ht_def]
    simp only [d1, l3Depth1Adm_pos, l3Depth1Adm_neg, colLen_zero_ofPartition_ones]; omega
  have hcongr : (∑ a : BrauerTriple m (n - 1),
      if IsAdmissible (m + n - 3) a ∧ BrauerStep m a γ' then
        inadmDim (m + n - 3) m (n - 1) a else 0) =
      ∑ a : BrauerTriple m (n - 1),
        if IsAdmissible (m + n - 3) a ∧ BrauerStep m a γ' then
          (if a = d1 then 1 else 0) else 0 := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases h : IsAdmissible (m + n - 3) a ∧ BrauerStep m a γ'
    · simp only [h, and_self, ite_true, d1, inadmDim_l3_depth1 hm hn h.1]
    · simp [h]
  rw [hcongr, sum_adm_ite_eq hd1_adm]
  simp only [d1, γ']
  by_cases hcond : 0 < γ.k ∧ ht γ = m + n - 3
  · have hcond' : 0 < (γ.cast rfl hn1).k ∧ ht (γ.cast rfl hn1) = m + n - 3 := by
      simpa [BrauerTriple.cast_k, ht_cast] using hcond
    simp only [hcond, hcond']
  · have hcond' : ¬ (0 < (γ.cast rfl hn1).k ∧ ht (γ.cast rfl hn1) = m + n - 3) := by
      simpa [BrauerTriple.cast_k, ht_cast] using hcond
    simp only [hcond, hcond', dite_false]

private lemma stableDim_pred_l3_1 {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n)
    (hr : n = (n - 1) + 1) (h : 0 < ((l3ModTriple1 m n hm hn).cast rfl hr).k) :
    stableDim (predAddFirstCol ((l3ModTriple1 m n hm hn).cast rfl hr) h) = m - 1 := by
  rw [stableDim_eq_choose_mul_standardCount, predAddFirstCol_k, predAddFirstCol_pos,
    predAddFirstCol_neg, BrauerTriple.cast_k, BrauerTriple.cast_pos, BrauerTriple.cast_neg,
    l3ModTriple1_k, l3ModTriple1_pos, l3ModTriple1_neg, addFirstColBox_hookTwoDiagram,
    show m - 3 + 1 = m - 2 by omega, standardCount_hookTwoDiagram,
    standardCount_ofPartition_ones]
  simp; omega

private lemma stableDim_pred_l3_2 {m n : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n)
    (hr : n = (n - 1) + 1) (h : 0 < ((l3ModTriple2 m n hm hn).cast rfl hr).k) :
    stableDim (predAddFirstCol ((l3ModTriple2 m n hm hn).cast rfl hr) h) = n - 2 := by
  rw [stableDim_eq_choose_mul_standardCount, predAddFirstCol_k, predAddFirstCol_pos,
    predAddFirstCol_neg, BrauerTriple.cast_k, BrauerTriple.cast_pos, BrauerTriple.cast_neg,
    l3ModTriple2_k, l3ModTriple2_pos, l3ModTriple2_neg, addFirstColBox_ofPartition_ones,
    show m - 1 + 1 = m by omega, standardCount_ofPartition_ones, standardCount_hookTwoDiagram]
  simp; omega

/-- For `l = 3`, `(2, n, N = n - 1)` (`3 ≤ n`): `δ(γ₁) = n - 1` (`\eqref{modleq3delts}`). -/
theorem deltaMod_l3_2n_triple1 (n : ℕ) (hn : 3 ≤ n) :
    deltaMod 2 n (n - 1) (l3ModTriple2 2 n (by omega) hn) = n - 1 := by
  have hadm : IsAdmissible (2 + n - 3) (l3ModTriple2 2 n (by omega) hn) := by
    rw [isAdmissible_def, ht_l3ModTriple2]
  rw [show n - 1 = 2 + n - 3 by omega, ← inadmDim_end, inadmDim_l3_depth0_eq le_rfl hn hadm,
    ite_eq_left ((brauerStep_l3Depth1Adm_iff le_rfl hn hadm).mpr (Or.inl rfl)),
    dite_eq_left ((l3PredCond_iff le_rfl hn _).mpr (Or.inr rfl)),
    stableDim_pred_l3_2 (by omega) hn]; omega

/-- For `l = 3`, `(2, n, N = n - 1)` (`3 ≤ n`): `δ(γ₂) = 1` (`\eqref{modleq3delts}`). -/
theorem deltaMod_l3_2n_triple2 (n : ℕ) (hn : 3 ≤ n) :
    deltaMod 2 n (n - 1) (l3ModTriple3 2 n le_rfl (by omega)) = 1 := by
  have hadm : IsAdmissible (2 + n - 3) (l3ModTriple3 2 n le_rfl (by omega)) := by
    rw [isAdmissible_def, ht_l3ModTriple3]; omega
  have hno : ¬ (0 < (l3ModTriple3 2 n le_rfl (by omega)).k ∧
      ht (l3ModTriple3 2 n le_rfl (by omega)) = 2 + n - 3) := by simp; omega
  rw [show n - 1 = 2 + n - 3 by omega, ← inadmDim_end, inadmDim_l3_depth0_eq le_rfl hn hadm,
    ite_eq_left ((brauerStep_l3Depth1Adm_iff le_rfl hn hadm).mpr (Or.inr rfl)),
    dite_eq_right hno]

/-- For `l = 3`, `(2, n, N = n - 1)` (`3 ≤ n`), `Mod(2, n, n - 1) = {γ₁, γ₂}`
(`\eqref{modleq3gams}`). -/
theorem isMod_l3_2n_iff (n : ℕ) (hn : 3 ≤ n) (γ : BrauerTriple 2 n) :
    IsMod 2 n (n - 1) γ ↔
      γ = l3ModTriple2 2 n (by omega) hn ∨ γ = l3ModTriple3 2 n le_rfl (by omega) := by
  rw [show n - 1 = 2 + n - 3 by omega, isMod_iff_inadmDim_pos]
  refine ⟨fun ⟨hadm, hpos⟩ ↦ ?_, ?_⟩
  · rw [inadmDim_l3_depth0_eq le_rfl hn hadm] at hpos
    by_cases hstep : BrauerStep 2 (l3Depth1Adm 2 n (by omega) (by omega))
        (γ.cast rfl (by omega : n = (n - 1) + 1))
    · exact (brauerStep_l3Depth1Adm_iff le_rfl hn hadm).mp hstep
    · rw [ite_eq_right hstep, zero_add] at hpos
      have hcond : 0 < γ.k ∧ ht γ = 2 + n - 3 := by
        by_contra hnc; rw [dite_eq_right hnc] at hpos; simp at hpos
      rcases (l3PredCond_iff le_rfl hn γ).mp hcond with ⟨hm3, _⟩ | rfl
      · omega
      · exact Or.inl rfl
  · rintro (rfl | rfl)
    · refine ⟨by rw [isAdmissible_def, ht_l3ModTriple2], ?_⟩
      rw [inadmDim_end, show 2 + n - 3 = n - 1 by omega, deltaMod_l3_2n_triple1 n hn]; omega
    · refine ⟨by rw [isAdmissible_def, ht_l3ModTriple3]; omega, ?_⟩
      rw [inadmDim_end, show 2 + n - 3 = n - 1 by omega, deltaMod_l3_2n_triple2 n hn]; omega

/-- Exact deficit polynomial for `l = 3`, `(2, n, N = n - 1)` (`3 ≤ n`, `\eqref{eq:delta2}`):
`Δ(2, n; n - 1) = 4n^3 - 11n^2 + 8n - 2`. -/
theorem deficitDelta_l3_2n_eq (n : ℕ) (hn : 3 ≤ n) :
    deficitDelta 2 n (n - 1) = 4 * n ^ 3 - 11 * n ^ 2 + 8 * n - 2 := by
  classical
  let g1 := l3ModTriple2 2 n (by omega) hn; let g2 := l3ModTriple3 2 n le_rfl (by omega)
  rw [deficitDelta_def, sum_ite_eq_list_sum (IsMod 2 n (n - 1))
    (fun γ ↦ stableDim γ ^ 2 - (stableDim γ - deltaMod 2 n (n - 1) γ) ^ 2)
    [g1, g2] (fun γ ↦ by simp [isMod_l3_2n_iff n hn, g1, g2])
    (by simp [g1, g2, l3ModTriple2_ne_3 2 n le_rfl hn])]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, g1, g2,
    stableDim_l3ModTriple2, deltaMod_l3_2n_triple1 n hn, deltaMod_l3_2n_triple2 n hn]
  have hd2 : stableDim (l3ModTriple3 2 n le_rfl (by omega)) = n * (n - 1) := by
    have h := two_mul_stableDim_l3ModTriple3 2 n le_rfl (by omega)
    rw [show 2 * (2 - 1) * n * (n - 1) = 2 * (n * (n - 1)) by ring] at h; omega
  rw [hd2]
  have hle1 : n - 1 ≤ 2 * n * (n - 2) :=
    (by omega : n - 1 ≤ 2 * (n - 2)).trans
      (Nat.mul_le_mul_right (n - 2) (by omega : 2 ≤ 2 * n))
  have hle2 : 1 ≤ n * (n - 1) := Nat.mul_pos (by omega) (by omega)
  have hz1 := deficitTerm_eq_sq_sub (2 * n * (n - 2)) (n - 1) hle1
  have hz2 := deficitTerm_eq_sq_sub (n * (n - 1)) 1 hle2
  have h5 : 11 * n ^ 2 ≤ 4 * n ^ 3 := by nlinarith
  have h6 : 2 ≤ 4 * n ^ 3 - 11 * n ^ 2 + 8 * n := by nlinarith
  zify [h5, h6]
  rw [hz1, hz2]
  push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)]
  ring

/-- Check sequence for `l = 3`, `(2, n, N = n - 1)`, `3 ≤ n ≤ 13` (`L1124`). -/
theorem deficitDelta_l3_2n_seq :
    (List.range' 3 11).map (fun n ↦ deficitDelta 2 n (n - 1)) =
      [31, 110, 263, 514, 887, 1406, 2095, 2978, 4079, 5422, 7031] := by
  have h : (List.range' 3 11).map (fun n ↦ deficitDelta 2 n (n - 1)) =
      (List.range' 3 11).map (fun n ↦ 4 * n ^ 3 - 11 * n ^ 2 + 8 * n - 2) := by
    refine List.map_congr_left fun n hn ↦ ?_
    rcases List.mem_range'.mp hn with ⟨i, _, rfl⟩
    exact deficitDelta_l3_2n_eq (3 + 1 * i) (by omega)
  rw [h]; decide

/-- For `l = 3`, `3 ≤ m`, `3 ≤ n`: `δ_{m,n,m+n-3}(γ₁) = m - 1` (`L1214`). -/
theorem deltaMod_l3_triple1 (m n : ℕ) (hm : 3 ≤ m) (hn : 3 ≤ n) :
    deltaMod m n (m + n - 3) (l3ModTriple1 m n hm (by omega)) = m - 1 := by
  have hadm : IsAdmissible (m + n - 3) (l3ModTriple1 m n hm (by omega)) := by
    rw [isAdmissible_def, ht_l3ModTriple1]
  have hno : ¬ BrauerStep m (l3Depth1Adm m n (by omega) (by omega))
      ((l3ModTriple1 m n hm (by omega)).cast rfl (by omega : n = (n - 1) + 1)) := by
    rw [brauerStep_l3Depth1Adm_iff (by omega) hn hadm]; push Not
    exact ⟨l3ModTriple1_ne_2 m n hm hn, l3ModTriple1_ne_3 m n hm (by omega)⟩
  rw [← inadmDim_end, inadmDim_l3_depth0_eq (by omega) hn hadm, ite_eq_right hno, zero_add,
    dite_eq_left ((l3PredCond_iff (by omega) hn _).mpr (Or.inl ⟨hm, rfl⟩)),
    stableDim_pred_l3_1 hm (by omega)]

/-- For `l = 3`, `3 ≤ m`, `3 ≤ n`: `δ_{m,n,m+n-3}(γ₂) = n - 1` (`L1215`). -/
theorem deltaMod_l3_triple2 (m n : ℕ) (hm : 3 ≤ m) (hn : 3 ≤ n) :
    deltaMod m n (m + n - 3) (l3ModTriple2 m n (by omega) hn) = n - 1 := by
  have hadm : IsAdmissible (m + n - 3) (l3ModTriple2 m n (by omega) hn) := by
    rw [isAdmissible_def, ht_l3ModTriple2]
  rw [← inadmDim_end, inadmDim_l3_depth0_eq (by omega) hn hadm,
    ite_eq_left ((brauerStep_l3Depth1Adm_iff (by omega) hn hadm).mpr (Or.inl rfl)),
    dite_eq_left ((l3PredCond_iff (by omega) hn _).mpr (Or.inr rfl)),
    stableDim_pred_l3_2 (by omega) hn]; omega

/-- For `l = 3`, `3 ≤ m`, `3 ≤ n`: `δ_{m,n,m+n-3}(γ₃) = 1` (`L1216`). -/
theorem deltaMod_l3_triple3 (m n : ℕ) (hm : 3 ≤ m) (hn : 3 ≤ n) :
    deltaMod m n (m + n - 3) (l3ModTriple3 m n (by omega) (by omega)) = 1 := by
  have hadm : IsAdmissible (m + n - 3) (l3ModTriple3 m n (by omega) (by omega)) := by
    rw [isAdmissible_def, ht_l3ModTriple3]; omega
  have hno : ¬ (0 < (l3ModTriple3 m n (by omega) (by omega)).k ∧
      ht (l3ModTriple3 m n (by omega) (by omega)) = m + n - 3) := by simp; omega
  rw [← inadmDim_end, inadmDim_l3_depth0_eq (by omega) hn hadm,
    ite_eq_left ((brauerStep_l3Depth1Adm_iff (by omega) hn hadm).mpr (Or.inr rfl)),
    dite_eq_right hno]

/-- For `l = 3`, `3 ≤ m`, `3 ≤ n`, `Mod(m, n, m + n - 3) = {γ₁, γ₂, γ₃}` (`L1197–1201`). -/
theorem isMod_l3_iff (m n : ℕ) (hm : 3 ≤ m) (hn : 3 ≤ n) (γ : BrauerTriple m n) :
    IsMod m n (m + n - 3) γ ↔
      γ = l3ModTriple1 m n hm (by omega) ∨ γ = l3ModTriple2 m n (by omega) hn ∨
        γ = l3ModTriple3 m n (by omega) (by omega) := by
  rw [isMod_iff_inadmDim_pos]
  refine ⟨fun ⟨hadm, hpos⟩ ↦ ?_, ?_⟩
  · rw [inadmDim_l3_depth0_eq (by omega) hn hadm] at hpos
    by_cases hstep : BrauerStep m (l3Depth1Adm m n (by omega) (by omega))
        (γ.cast rfl (by omega : n = (n - 1) + 1))
    · exact Or.inr ((brauerStep_l3Depth1Adm_iff (by omega) hn hadm).mp hstep)
    · rw [ite_eq_right hstep, zero_add] at hpos
      have hcond : 0 < γ.k ∧ ht γ = m + n - 3 := by
        by_contra hnc; rw [dite_eq_right hnc] at hpos; simp at hpos
      rcases (l3PredCond_iff (by omega) hn γ).mp hcond with ⟨_, rfl⟩ | h2
      · exact Or.inl rfl
      · exact Or.inr (Or.inl h2)
  · rintro (rfl | rfl | rfl)
    · refine ⟨by rw [isAdmissible_def, ht_l3ModTriple1], ?_⟩
      rw [inadmDim_end, deltaMod_l3_triple1 m n hm hn]; omega
    · refine ⟨by rw [isAdmissible_def, ht_l3ModTriple2], ?_⟩
      rw [inadmDim_end, deltaMod_l3_triple2 m n hm hn]; omega
    · refine ⟨by rw [isAdmissible_def, ht_l3ModTriple3]; omega, ?_⟩
      rw [inadmDim_end, deltaMod_l3_triple3 m n hm hn]; omega

/-- Exact general `l = 3` deficit polynomial (`L1244`, `3 ≤ m`, `3 ≤ n`):
`Δ(m, n; m + n - 3) = m*(2n^3 - 7n^2 + 9n + 2) + m^2*(n^2 - 7n - 1) + 2m^3n + 2n - n^2 - 3`. -/
theorem deficitDelta_l3_eq (m n : ℕ) (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (deficitDelta m n (m + n - 3) : ℤ) =
      (m : ℤ) * (2 * (n : ℤ) ^ 3 - 7 * n ^ 2 + 9 * n + 2) +
        (m : ℤ) ^ 2 * ((n : ℤ) ^ 2 - 7 * n - 1) + 2 * (m : ℤ) ^ 3 * n + 2 * n - n ^ 2 - 3 := by
  classical
  let g1 := l3ModTriple1 m n hm (by omega); let g2 := l3ModTriple2 m n (by omega) hn
  let g3 := l3ModTriple3 m n (by omega) (by omega)
  have hnd : [g1, g2, g3].Nodup := by
    simp [g1, g2, g3, l3ModTriple1_ne_2 m n hm hn, l3ModTriple1_ne_3 m n hm (by omega),
      l3ModTriple2_ne_3 m n (by omega) hn]
  rw [deficitDelta_def, sum_ite_eq_list_sum (IsMod m n (m + n - 3))
    (fun γ ↦ stableDim γ ^ 2 - (stableDim γ - deltaMod m n (m + n - 3) γ) ^ 2)
    [g1, g2, g3] (fun γ ↦ by simp [isMod_l3_iff m n hm hn, g1, g2, g3]) hnd]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, g1, g2, g3,
    stableDim_l3ModTriple1, stableDim_l3ModTriple2, deltaMod_l3_triple1 m n hm hn,
    deltaMod_l3_triple2 m n hm hn, deltaMod_l3_triple3 m n hm hn]
  have hd3 := two_mul_stableDim_l3ModTriple3 m n (by omega : 2 ≤ m) (by omega : 2 ≤ n)
  have hd3z : 2 * (stableDim (l3ModTriple3 m n (by omega) (by omega)) : ℤ) =
      (m : ℤ) * (m - 1) * n * (n - 1) := by
    zify [show 1 ≤ m by omega, show 1 ≤ n by omega] at hd3; exact hd3
  have hmn : 2 ≤ m * n := by nlinarith
  have hle1 : m - 1 ≤ m * n * (m - 2) :=
    (by omega : m - 1 ≤ 2 * (m - 2)).trans (Nat.mul_le_mul_right _ hmn)
  have hle2 : n - 1 ≤ m * n * (n - 2) :=
    (by omega : n - 1 ≤ 2 * (n - 2)).trans (Nat.mul_le_mul_right _ hmn)
  have hz1 := deficitTerm_eq_sq_sub (m * n * (m - 2)) (m - 1) hle1
  have hz2 := deficitTerm_eq_sq_sub (m * n * (n - 2)) (n - 1) hle2
  have hz3 := deficitTerm_eq_sq_sub (stableDim (l3ModTriple3 m n (by omega) (by omega))) 1
    (stableDim_pos _)
  push_cast [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_sub (by omega : 1 ≤ n),
    Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_sub (by omega : 2 ≤ n)] at hz1 hz2 hz3 ⊢
  linarith

/-- Specialization `l = 3`, `(3, n, N = n)` (`3 ≤ n`, `\eqref{eq:3nN=n}`):
`Δ(3, n; n) = 6n^3 - 13n^2 + 20n - 6`. -/
theorem deficitDelta_l3_3n_eq (n : ℕ) (hn : 3 ≤ n) :
    deficitDelta 3 n n = 6 * n ^ 3 - 13 * n ^ 2 + 20 * n - 6 := by
  have hz := deficitDelta_l3_eq 3 n le_rfl hn
  rw [show 3 + n - 3 = n by omega] at hz
  have h1 : 13 * n ^ 2 ≤ 6 * n ^ 3 := by nlinarith
  have h2 : 6 ≤ 6 * n ^ 3 - 13 * n ^ 2 + 20 * n := by nlinarith
  zify [h1, h2]; norm_num at hz; linarith

/-- Check sequence for `l = 3`, `m = 3`, `3 ≤ n ≤ 13` (`L1191`). -/
theorem deficitDelta_l3_3n_seq :
    (List.range' 3 11).map (fun n ↦ deficitDelta 3 n n) =
      [99, 250, 519, 942, 1555, 2394, 3495, 4894, 6627, 8730, 11239] := by
  have h : (List.range' 3 11).map (fun n ↦ deficitDelta 3 n n) =
      (List.range' 3 11).map (fun n ↦ 6 * n ^ 3 - 13 * n ^ 2 + 20 * n - 6) := by
    refine List.map_congr_left fun n hn ↦ ?_
    rcases List.mem_range'.mp hn with ⟨i, _, rfl⟩
    exact deficitDelta_l3_3n_eq (3 + 1 * i) (by omega)
  rw [h]; decide

/-- Check sequence for `l = 3`, `m = 4`, `3 ≤ n ≤ 13` (`L1250`). -/
theorem deficitDelta_l3_m4_seq :
    (List.range' 3 11).map (fun n ↦ deficitDelta 4 n (4 + n - 3)) =
      [250, 509, 934, 1573, 2474, 3685, 5254, 7229, 9658, 12589, 16070] := by
  have h : (List.range' 3 11).map (fun n ↦ (deficitDelta 4 n (4 + n - 3) : ℤ)) =
      (List.range' 3 11).map (fun n : ℕ ↦
        (4 : ℤ) * (2 * (n : ℤ) ^ 3 - 7 * n ^ 2 + 9 * n + 2) +
          16 * ((n : ℤ) ^ 2 - 7 * n - 1) + 128 * n + 2 * n - n ^ 2 - 3) := by
    refine List.map_congr_left fun n hn ↦ ?_
    rcases List.mem_range'.mp hn with ⟨i, _, rfl⟩
    have hz := deficitDelta_l3_eq 4 (3 + 1 * i) (by omega) (by omega)
    norm_num at hz ⊢; linarith
  have hz : (List.range' 3 11).map (fun n ↦ (deficitDelta 4 n (4 + n - 3) : ℤ)) =
      ([250, 509, 934, 1573, 2474, 3685, 5254, 7229, 9658, 12589, 16070] : List ℤ) := by
    rw [h]; decide
  exact List.map_injective_iff.mpr Nat.cast_injective hz

end CaseL3

end Papers.arxiv_2509_04234
