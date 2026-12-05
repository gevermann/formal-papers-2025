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

public import PaperLib.Combinatorics.Young.LatticeChain
public import PaperLib.RepresentationTheory.ClassicalGroups.Koike
public import PaperLib.RingTheory.PowerSeries.BinomialEuler
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import TauCeti.Combinatorics.Young.Addable
public import TauCeti.Combinatorics.Young.Corner
public import TauCeti.Combinatorics.Young.HookLength.Formula
public import TauCeti.Combinatorics.Young.Partitions

/-!
# Core Definitions for Walled Brauer Restricted Bratteli Diagrams and Oscillator Counting

This module defines the combinatorial and representation-theoretic objects of Ramgoolam and
Studziński (`arXiv:2509.04234v1`, Sections 2–8):

* Partition numbers `partitionCount` (`p(n)`), column-deletion `delFirstCol` (`γ \ c₁`),
  two-column deletion `delTwoCols` (`γ \ {c₁, c₂}`), and first-column box addition/removal
  `addFirstColBox`, `delFirstColBox`.
* Brauer representation triples `BrauerTriple m n` (`BRT(m, n)`), heights `ht`, admissibility
  `IsAdmissible` (`\widehat{BRT}(m, n, N)`), exclusion `IsExcluded` (`Excl(m, n, N)`), excess
  height `excess` (`Δ`), mixed highest weight `mixedWeight` (`Γ(γ, N)`), Weyl dimension `weylDim`,
  and stable-range walled Brauer irrep dimension `stableDim` (`d_{m,n}(γ)`).
* Walled Brauer Bratteli diagrams (`NodeAt`, `BratteliEdge`, `BratteliPath`, `BratteliReach`),
  path counts `pathCount`, admissible path counts `admissiblePathCount` (`\widehat{d}_{m,n,N}(γ)`),
  modifications `deltaMod` (`δ_{m,n,N}(γ)`), `IsUnmod`/`IsMod`, deficit `deficitDelta` (`Δ(m,n;N)`),
  and Restricted Bratteli Diagrams (`InRBDAtLevel`, `InRBD`).
* Red-node counting functions `redNodeCount` (`\mathcal{R}(l, d)`), `redNodeCountAtDelta`,
  `redNodeCountAbove` (`\mathcal{R}(l, d^+, Δ = 1)`), `deepRedCount` (`\mathcal{R}_{deep}(s)`),
  universal harmonic-oscillator exponents `univOscExponent`, and formal series
  `deepRedSeries`, `univOscSeries` (`\mathcal{Z}_{univ}(x)`).
-/

public section

namespace Papers.arxiv_2509_04234

open TauCeti PowerSeries
open scoped Nat

/-! ### 1. Partition Counts and Column Operations on Young Diagrams -/

section YoungOps

/-- Number of integer partitions of `n`, `p(n)`. -/
def partitionCount (n : ℕ) : ℕ := Fintype.card n.Partition

/-- Definitional expansion of `partitionCount`. -/
theorem partitionCount_def (n : ℕ) : partitionCount n = Fintype.card n.Partition := by rfl

theorem partitionCount_pos (n : ℕ) : 0 < partitionCount n := by
  rw [partitionCount_def]
  exact Fintype.card_pos

@[simp]
theorem partitionCount_zero : partitionCount 0 = 1 := by
  rw [partitionCount_def]
  exact Fintype.card_eq_one_iff.mpr ⟨default, fun p ↦ Subsingleton.elim p _⟩

@[simp]
theorem partitionCount_one : partitionCount 1 = 1 := by
  rw [partitionCount_def]
  exact Fintype.card_eq_one_iff.mpr ⟨default, fun p ↦ Subsingleton.elim p _⟩

/-- Delete the first column `c₁` of a Young diagram `μ`, yielding `μ \ c₁`. -/
def delFirstCol (μ : YoungDiagram) : YoungDiagram where
  cells := (μ.cells.filter (fun c : ℕ × ℕ ↦ 0 < c.2)).image (fun c : ℕ × ℕ ↦ (c.1, c.2 - 1))
  isLowerSet c₁ c₂ hle hc₂ := by
    rw [Finset.mem_coe, Finset.mem_image] at hc₂ ⊢
    rcases hc₂ with ⟨⟨a, b⟩, hab, hcd⟩
    rw [Finset.mem_filter, YoungDiagram.mem_cells] at hab
    have hc1 : c₁.1 = a ∧ c₁.2 = b - 1 := Prod.ext_iff.mp hcd.symm
    have hle1 : c₂.1 ≤ c₁.1 := hle.1
    have hle2 : c₂.2 ≤ c₁.2 := hle.2
    refine ⟨(c₂.1, c₂.2 + 1), Finset.mem_filter.mpr ⟨?_, Nat.succ_pos _⟩, rfl⟩
    exact μ.isLowerSet (Prod.mk_le_mk.mpr ⟨hle1.trans_eq hc1.1, by omega⟩) hab.1

@[simp]
theorem mem_delFirstCol {μ : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ delFirstCol μ ↔ (c.1, c.2 + 1) ∈ μ := by
  change c ∈ (μ.cells.filter _).image _ ↔ (c.1, c.2 + 1) ∈ μ
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨a, b⟩, hab, hcd⟩
    rw [Finset.mem_filter, YoungDiagram.mem_cells] at hab
    have hce : c.1 = a ∧ c.2 = b - 1 := Prod.ext_iff.mp hcd.symm
    rw [hce.1, hce.2, Nat.sub_add_cancel hab.2]
    exact hab.1
  · intro hc
    exact ⟨(c.1, c.2 + 1), Finset.mem_filter.mpr ⟨hc, Nat.succ_pos _⟩, rfl⟩

theorem delFirstCol_le (μ : YoungDiagram) : delFirstCol μ ≤ μ := fun _ hc ↦
  μ.up_left_mem le_rfl (Nat.le_succ _) (mem_delFirstCol.mp hc)

@[simp]
theorem rowLen_delFirstCol (μ : YoungDiagram) (i : ℕ) :
    (delFirstCol μ).rowLen i = μ.rowLen i - 1 := by
  apply le_antisymm
  · by_contra hlt
    have hmem : (i, μ.rowLen i - 1) ∈ delFirstCol μ :=
      YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.lt_of_not_ge hlt)
    rw [mem_delFirstCol, YoungDiagram.mem_iff_lt_rowLen] at hmem
    dsimp only at hmem
    omega
  · exact YoungDiagram.le_rowLen_of_forall_mem fun j hj ↦ by
      rw [mem_delFirstCol, YoungDiagram.mem_iff_lt_rowLen]
      dsimp only
      omega

@[simp]
theorem colLen_delFirstCol (μ : YoungDiagram) (j : ℕ) :
    (delFirstCol μ).colLen j = μ.colLen (j + 1) := by
  refine le_antisymm (Nat.le_of_not_lt fun hlt ↦ ?_) (Nat.le_of_not_lt fun hlt ↦ ?_)
  · have h := YoungDiagram.mem_iff_lt_colLen.mpr hlt
    rw [mem_delFirstCol, YoungDiagram.mem_iff_lt_colLen] at h
    exact lt_irrefl _ h
  · have h := YoungDiagram.mem_iff_lt_colLen.mpr hlt
    have h' : ((delFirstCol μ).colLen j, j) ∈ delFirstCol μ := mem_delFirstCol.mpr h
    rw [YoungDiagram.mem_iff_lt_colLen] at h'
    exact lt_irrefl _ h'

theorem card_delFirstCol_add_colLen (μ : YoungDiagram) :
    (delFirstCol μ).card + μ.colLen 0 = μ.card := by
  have himg : (delFirstCol μ).cells.image (fun c : ℕ × ℕ ↦ (c.1, c.2 + 1)) =
      μ.cells.filter (fun c : ℕ × ℕ ↦ c.2 ≠ 0) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_image, YoungDiagram.mem_cells, mem_delFirstCol, Finset.mem_filter,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨a, b⟩, hab, rfl, rfl⟩
      exact ⟨hab, Nat.succ_ne_zero b⟩
    · rintro ⟨hij, hj0⟩
      obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      exact ⟨(i, b), hij, rfl, rfl⟩
  have hinj : Function.Injective (fun c : ℕ × ℕ ↦ (c.1, c.2 + 1)) := fun a b h ↦ by
    simpa [Prod.ext_iff] using h
  have hcol : (μ.cells.filter (fun c : ℕ × ℕ ↦ ¬ c.2 ≠ 0)).card = μ.colLen 0 := by
    rw [YoungDiagram.colLen_eq_card, YoungDiagram.col]
    congr 1
    ext ⟨i, j⟩
    simp
  rw [YoungDiagram.card, ← Finset.card_image_of_injective (delFirstCol μ).cells hinj, himg, ← hcol]
  exact Finset.card_filter_add_card_filter_not _

@[simp]
theorem card_delFirstCol (μ : YoungDiagram) : (delFirstCol μ).card = μ.card - μ.colLen 0 := by
  have h := card_delFirstCol_add_colLen μ
  omega

@[simp]
theorem delFirstCol_bot : delFirstCol ⊥ = ⊥ := by
  ext c
  simp

/-- Delete the first two columns `{c₁, c₂}` of a Young diagram `μ`. -/
def delTwoCols (μ : YoungDiagram) : YoungDiagram := delFirstCol (delFirstCol μ)

/-- Definitional expansion of `delTwoCols`. -/
theorem delTwoCols_def (μ : YoungDiagram) : delTwoCols μ = delFirstCol (delFirstCol μ) := by rfl

@[simp]
theorem mem_delTwoCols {μ : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ delTwoCols μ ↔ (c.1, c.2 + 2) ∈ μ := by
  simp [delTwoCols_def]

@[simp]
theorem colLen_delTwoCols (μ : YoungDiagram) (j : ℕ) :
    (delTwoCols μ).colLen j = μ.colLen (j + 2) := by
  simp [delTwoCols_def]

@[simp]
theorem rowLen_delTwoCols (μ : YoungDiagram) (i : ℕ) :
    (delTwoCols μ).rowLen i = μ.rowLen i - 2 := by
  simp [delTwoCols_def]
  omega

theorem card_delTwoCols_add_colLen (μ : YoungDiagram) :
    (delTwoCols μ).card + μ.colLen 0 + μ.colLen 1 = μ.card := by
  have h1 := card_delFirstCol_add_colLen μ
  have h2 := card_delFirstCol_add_colLen (delFirstCol μ)
  rw [← delTwoCols_def, colLen_delFirstCol] at h2
  simp only [Nat.zero_add] at h2
  omega

/-- The bottom cell of the first column `(μ.colLen 0, 0)` is always addable to `μ`. -/
theorem isAddable_colLen_zero (μ : YoungDiagram) : μ.IsAddable (μ.colLen 0, 0) := by
  rw [YoungDiagram.isAddable_iff_rowLen]
  refine ⟨?_, fun i' hi' ↦ ?_⟩
  · by_contra hne
    have hpos : 0 < μ.rowLen (μ.colLen 0) := Nat.pos_of_ne_zero (Ne.symm hne)
    have hmem : (μ.colLen 0, 0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr hpos
    exact lt_irrefl _ (YoungDiagram.mem_iff_lt_colLen.mp hmem)
  · have hlt : i' < μ.colLen 0 := by omega
    exact YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hlt)

/-- Append one box to the first column `c₁` of `μ` (the `C⁺` move). -/
def addFirstColBox (μ : YoungDiagram) : YoungDiagram := μ.addCell (μ.colLen 0, 0)

/-- Definitional expansion of `addFirstColBox`. -/
theorem addFirstColBox_def (μ : YoungDiagram) :
    addFirstColBox μ = μ.addCell (μ.colLen 0, 0) := by rfl

@[simp]
theorem card_addFirstColBox (μ : YoungDiagram) : (addFirstColBox μ).card = μ.card + 1 :=
  (isAddable_colLen_zero μ).card_addCell

@[simp]
theorem colLen_addFirstColBox (μ : YoungDiagram) (j : ℕ) :
    (addFirstColBox μ).colLen j = if j = 0 then μ.colLen 0 + 1 else μ.colLen j := by
  by_cases hj : j = 0
  · subst hj
    simp [addFirstColBox_def, (isAddable_colLen_zero μ).colLen_addCell]
  · simp [addFirstColBox_def, (isAddable_colLen_zero μ).colLen_addCell, hj, Ne.symm hj]

@[simp]
theorem rowLen_addFirstColBox (μ : YoungDiagram) (i : ℕ) :
    (addFirstColBox μ).rowLen i = if i = μ.colLen 0 then 1 else μ.rowLen i := by
  by_cases hi : i = μ.colLen 0
  · subst hi
    have h0 : μ.rowLen (μ.colLen 0) = 0 := by
      by_contra hne
      have hmem : (μ.colLen 0, 0) ∈ μ :=
        YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)
      exact lt_irrefl _ (YoungDiagram.mem_iff_lt_colLen.mp hmem)
    simp [addFirstColBox_def, (isAddable_colLen_zero μ).rowLen_addCell, h0]
  · simp [addFirstColBox_def, (isAddable_colLen_zero μ).rowLen_addCell, hi, Ne.symm hi]

@[simp]
theorem delFirstCol_addFirstColBox (μ : YoungDiagram) :
    delFirstCol (addFirstColBox μ) = delFirstCol μ := by
  ext ⟨i, j⟩
  change (i, j) ∈ delFirstCol (addFirstColBox μ) ↔ (i, j) ∈ delFirstCol μ
  rw [mem_delFirstCol, mem_delFirstCol, addFirstColBox_def,
    (isAddable_colLen_zero μ).mem_addCell_iff]
  simp [Prod.ext_iff]

/-- Remove the bottom box `(μ.colLen 0 - 1, 0)` from the first column `c₁` of `μ`. -/
def delFirstColBox (μ : YoungDiagram) : YoungDiagram := μ.erase (μ.colLen 0 - 1, 0)

/-- Definitional expansion of `delFirstColBox`. -/
theorem delFirstColBox_def (μ : YoungDiagram) :
    delFirstColBox μ = μ.erase (μ.colLen 0 - 1, 0) := by rfl

/-- When `μ.colLen 1 < μ.colLen 0`, `(μ.colLen 0 - 1, 0)` is a removable corner of `μ`. -/
theorem isCorner_colLen_zero_sub_one {μ : YoungDiagram} (h : μ.colLen 1 < μ.colLen 0) :
    μ.IsCorner (μ.colLen 0 - 1, 0) := by
  rw [YoungDiagram.isCorner_def]
  refine ⟨YoungDiagram.mem_iff_lt_colLen.mpr (by omega), ?_, ?_⟩
  · intro h1
    have hlt := YoungDiagram.mem_iff_lt_colLen.mp h1
    dsimp only at hlt
    simp only [Nat.zero_add] at hlt
    omega
  · intro h2
    have hlt := YoungDiagram.mem_iff_lt_colLen.mp h2
    dsimp only at hlt
    omega

theorem card_delFirstColBox {μ : YoungDiagram} (h : μ.colLen 1 < μ.colLen 0) :
    (delFirstColBox μ).card + 1 = μ.card :=
  (isCorner_colLen_zero_sub_one h).card_erase

theorem colLen_delFirstColBox {μ : YoungDiagram} (h : μ.colLen 1 < μ.colLen 0) (j : ℕ) :
    (delFirstColBox μ).colLen j = if j = 0 then μ.colLen 0 - 1 else μ.colLen j := by
  by_cases hj : j = 0
  · subst hj
    simp [delFirstColBox_def, (isCorner_colLen_zero_sub_one h).colLen_erase]
  · simp [delFirstColBox_def, (isCorner_colLen_zero_sub_one h).colLen_erase, hj, Ne.symm hj]

theorem rowLen_delFirstColBox {μ : YoungDiagram} (h : μ.colLen 1 < μ.colLen 0) (i : ℕ) :
    (delFirstColBox μ).rowLen i = if i = μ.colLen 0 - 1 then 0 else μ.rowLen i := by
  by_cases hi : i = μ.colLen 0 - 1
  · subst hi
    have hrow : μ.rowLen (μ.colLen 0 - 1) = 1 := by
      have h1 : (μ.colLen 0 - 1, 0) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
      have h2 : (μ.colLen 0 - 1, 1) ∉ μ := fun hm ↦ by
        have := YoungDiagram.mem_iff_lt_colLen.mp hm
        omega
      rw [YoungDiagram.mem_iff_lt_rowLen] at h1 h2
      omega
    simp [delFirstColBox_def, (isCorner_colLen_zero_sub_one h).rowLen_erase, hrow]
  · simp [delFirstColBox_def, (isCorner_colLen_zero_sub_one h).rowLen_erase, hi, Ne.symm hi]

@[simp]
theorem delFirstColBox_addFirstColBox (μ : YoungDiagram) :
    delFirstColBox (addFirstColBox μ) = μ := by
  rw [delFirstColBox_def, colLen_addFirstColBox, ite_eq_left rfl, Nat.add_sub_cancel,
    addFirstColBox_def]
  exact (isAddable_colLen_zero μ).erase_addCell

theorem addFirstColBox_delFirstColBox {μ : YoungDiagram} (h : μ.colLen 1 < μ.colLen 0) :
    addFirstColBox (delFirstColBox μ) = μ := by
  rw [addFirstColBox_def, colLen_delFirstColBox h, ite_eq_left rfl, delFirstColBox_def]
  exact (isCorner_colLen_zero_sub_one h).addCell_erase

@[simp]
theorem delFirstCol_delFirstColBox {μ : YoungDiagram} (h : μ.colLen 1 < μ.colLen 0) :
    delFirstCol (delFirstColBox μ) = delFirstCol μ := by
  ext ⟨i, j⟩
  change (i, j) ∈ delFirstCol (delFirstColBox μ) ↔ (i, j) ∈ delFirstCol μ
  rw [mem_delFirstCol, mem_delFirstCol, delFirstColBox_def,
    (isCorner_colLen_zero_sub_one h).mem_erase_iff]
  simp [Prod.ext_iff]

theorem colLen_one_le_card_delFirstCol (μ : YoungDiagram) :
    μ.colLen 1 ≤ (delFirstCol μ).card := by
  rw [← colLen_delFirstCol μ 0, YoungDiagram.colLen_eq_card, YoungDiagram.card, YoungDiagram.col]
  exact Finset.card_le_card (Finset.filter_subset _ _)

end YoungOps

/-! ### 2. Brauer Representation Triples, Heights, and Dimensions -/

section TriplesAndDims

/-- Brauer representation triple `(k, γ₊, γ₋) ∈ BRT(m, n)` with `0 ≤ k ≤ min m n`,
`γ₊ ⊢ m - k`, and `γ₋ ⊢ n - k` (`\eqref{eq:WBAlabelling}`). -/
@[ext]
structure BrauerTriple (m n : ℕ) where
  /-- Number of contracted pairs `k`. -/
  k : ℕ
  /-- Upper bound `k ≤ min m n`. -/
  hk : k ≤ min m n
  /-- Positive partition `γ₊ ⊢ m - k`. -/
  pos : YoungDiagram
  /-- Negative partition `γ₋ ⊢ n - k`. -/
  neg : YoungDiagram
  /-- Size invariant `|γ₊| = m - k`. -/
  card_pos : pos.card = m - k
  /-- Size invariant `|γ₋| = n - k`. -/
  card_neg : neg.card = n - k

instance instDecidableEqBrauerTriple (m n : ℕ) : DecidableEq (BrauerTriple m n) := fun a b ↦
  decidable_of_iff (a.k = b.k ∧ a.pos.cells = b.pos.cells ∧ a.neg.cells = b.neg.cells) <| by
    constructor
    · rintro ⟨hk, hpos, hneg⟩
      ext
      · exact hk
      · exact Finset.ext_iff.mp hpos _
      · exact Finset.ext_iff.mp hneg _
    · rintro rfl
      exact ⟨rfl, rfl, rfl⟩

/-- Explicit equivalence between `BrauerTriple m n` and the disjoint union of partition pairs
`Σ k : Fin (min m n + 1), (m - k.1).Partition × (n - k.1).Partition`. -/
def brauerTripleEquiv (m n : ℕ) :
    BrauerTriple m n ≃ Σ k : Fin (min m n + 1), (m - k.1).Partition × (n - k.1).Partition where
  toFun γ :=
    ⟨⟨γ.k, Nat.lt_succ_of_le γ.hk⟩, γ.pos.toPartition γ.card_pos, γ.neg.toPartition γ.card_neg⟩
  invFun x :=
    { k := x.1.1
      hk := Nat.le_of_lt_succ x.1.2
      pos := YoungDiagram.ofPartition x.2.1
      neg := YoungDiagram.ofPartition x.2.2
      card_pos := YoungDiagram.card_ofPartition _
      card_neg := YoungDiagram.card_ofPartition _ }
  left_inv γ := by
    ext <;> simp [YoungDiagram.ofPartition_toPartition]
  right_inv x := by
    rcases x with ⟨⟨k, hk⟩, p, q⟩
    ext
    · rfl
    · simp

@[simp]
theorem brauerTripleEquiv_apply (m n : ℕ) (γ : BrauerTriple m n) :
    brauerTripleEquiv m n γ =
      ⟨⟨γ.k, Nat.lt_succ_of_le γ.hk⟩,
        γ.pos.toPartition γ.card_pos, γ.neg.toPartition γ.card_neg⟩ := by
  rfl

@[simp]
theorem brauerTripleEquiv_symm_apply (m n : ℕ)
    (x : Σ k : Fin (min m n + 1), (m - k.1).Partition × (n - k.1).Partition) :
    (brauerTripleEquiv m n).symm x =
      { k := x.1.1
        hk := Nat.le_of_lt_succ x.1.2
        pos := YoungDiagram.ofPartition x.2.1
        neg := YoungDiagram.ofPartition x.2.2
        card_pos := YoungDiagram.card_ofPartition _
        card_neg := YoungDiagram.card_ofPartition _ } := by
  rfl

instance instFintypeBrauerTriple (m n : ℕ) : Fintype (BrauerTriple m n) :=
  Fintype.ofEquiv _ (brauerTripleEquiv m n).symm

/-- Cardinality of `BRT(m, n)`: `|BRT(m, n)| = ∑ k=0^{min(m,n)} p(m-k) p(n-k)`. -/
theorem card_brauerTriple (m n : ℕ) :
    Fintype.card (BrauerTriple m n) =
      ∑ k ∈ Finset.range (min m n + 1), partitionCount (m - k) * partitionCount (n - k) := by
  rw [Fintype.card_congr (brauerTripleEquiv m n), Fintype.card_sigma,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fintype.card_prod, partitionCount_def, partitionCount_def]

/-- Transport a `BrauerTriple m n` along equalities `m = m'` and `n = n'`. -/
def BrauerTriple.cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n')
    (γ : BrauerTriple m n) : BrauerTriple m' n' where
  k := γ.k
  hk := hm ▸ hn ▸ γ.hk
  pos := γ.pos
  neg := γ.neg
  card_pos := hm ▸ γ.card_pos
  card_neg := hn ▸ γ.card_neg

@[simp]
theorem BrauerTriple.cast_k {m n m' n' : ℕ} (hm : m = m') (hn : n = n')
    (γ : BrauerTriple m n) : (γ.cast hm hn).k = γ.k := by
  rfl

@[simp]
theorem BrauerTriple.cast_pos {m n m' n' : ℕ} (hm : m = m') (hn : n = n')
    (γ : BrauerTriple m n) : (γ.cast hm hn).pos = γ.pos := by
  rfl

@[simp]
theorem BrauerTriple.cast_neg {m n m' n' : ℕ} (hm : m = m') (hn : n = n')
    (γ : BrauerTriple m n) : (γ.cast hm hn).neg = γ.neg := by
  rfl

@[simp]
theorem BrauerTriple.cast_rfl {m n : ℕ} (γ : BrauerTriple m n) : γ.cast rfl rfl = γ := by
  rfl

@[simp]
theorem BrauerTriple.cast_cast {m₁ n₁ m₂ n₂ m₃ n₃ : ℕ}
    (hm₁ : m₁ = m₂) (hn₁ : n₁ = n₂) (hm₂ : m₂ = m₃) (hn₂ : n₂ = n₃)
    (γ : BrauerTriple m₁ n₁) :
    (γ.cast hm₁ hn₁).cast hm₂ hn₂ = γ.cast (hm₁.trans hm₂) (hn₁.trans hn₂) := by
  subst hm₁ hn₁ hm₂ hn₂
  rfl

/-- Height of a Brauer triple `γ = (k, γ₊, γ₋)`: `ht(γ) = c₁(γ₊) + c₁(γ₋)` (`\eqref{defhBRTExcl}`).
-/
def ht {m n : ℕ} (γ : BrauerTriple m n) : ℕ := γ.pos.colLen 0 + γ.neg.colLen 0

/-- Definitional expansion of `ht`. -/
theorem ht_def {m n : ℕ} (γ : BrauerTriple m n) :
    ht γ = γ.pos.colLen 0 + γ.neg.colLen 0 := by
  rfl

@[simp]
theorem ht_cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n') (γ : BrauerTriple m n) :
    ht (γ.cast hm hn) = ht γ := by
  rfl

theorem ht_add_delFirstCol_cards {m n : ℕ} (γ : BrauerTriple m n) :
    ht γ + (delFirstCol γ.pos).card + (delFirstCol γ.neg).card + 2 * γ.k = m + n := by
  have h1 := card_delFirstCol_add_colLen γ.pos
  have h2 := card_delFirstCol_add_colLen γ.neg
  have hp := γ.card_pos
  have hn := γ.card_neg
  have hk := γ.hk
  rw [ht_def]
  omega

theorem ht_le_sub_two_mul_k {m n : ℕ} (γ : BrauerTriple m n) :
    ht γ ≤ m + n - 2 * γ.k := by
  have h := ht_add_delFirstCol_cards γ
  omega

/-- Admissibility predicate `IsAdmissible N γ` (`γ ∈ \widehat{BRT}(m, n, N)`):
`c₁(γ₊) + c₁(γ₋) ≤ N` (`\eqref{defhBRTExcl}`). -/
def IsAdmissible {m n : ℕ} (N : ℕ) (γ : BrauerTriple m n) : Prop := ht γ ≤ N

/-- Definitional expansion of `IsAdmissible`. -/
theorem isAdmissible_def {m n : ℕ} (N : ℕ) (γ : BrauerTriple m n) :
    IsAdmissible N γ ↔ ht γ ≤ N := by
  rfl

instance instDecidablePredIsAdmissible {m n : ℕ} (N : ℕ) :
    DecidablePred (IsAdmissible (m := m) (n := n) N) :=
  fun γ ↦ inferInstanceAs (Decidable (ht γ ≤ N))

@[simp]
theorem isAdmissible_cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n') (N : ℕ)
    (γ : BrauerTriple m n) : IsAdmissible N (γ.cast hm hn) ↔ IsAdmissible N γ := by
  rfl

/-- Exclusion predicate `IsExcluded N γ` (`γ ∈ Excl(m, n, N)`):
`N < c₁(γ₊) + c₁(γ₋)` (`\eqref{defhBRTExcl}`). -/
def IsExcluded {m n : ℕ} (N : ℕ) (γ : BrauerTriple m n) : Prop := N < ht γ

/-- Definitional expansion of `IsExcluded`. -/
theorem isExcluded_def {m n : ℕ} (N : ℕ) (γ : BrauerTriple m n) :
    IsExcluded N γ ↔ N < ht γ := by
  rfl

instance instDecidablePredIsExcluded {m n : ℕ} (N : ℕ) :
    DecidablePred (IsExcluded (m := m) (n := n) N) :=
  fun γ ↦ inferInstanceAs (Decidable (N < ht γ))

@[simp]
theorem isExcluded_cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n') (N : ℕ)
    (γ : BrauerTriple m n) : IsExcluded N (γ.cast hm hn) ↔ IsExcluded N γ := by
  rfl

@[simp]
theorem not_isAdmissible_iff_isExcluded {m n : ℕ} (N : ℕ) (γ : BrauerTriple m n) :
    ¬ IsAdmissible N γ ↔ IsExcluded N γ :=
  Nat.not_le

@[simp]
theorem not_isExcluded_iff_isAdmissible {m n : ℕ} (N : ℕ) (γ : BrauerTriple m n) :
    ¬ IsExcluded N γ ↔ IsAdmissible N γ :=
  Nat.not_lt

/-- Signed excess height `Δ = c₁(γ₊) + c₁(γ₋) - N` (`\eqref{defDeltxs}`), negative or zero for
green nodes and positive for red nodes. -/
def excess {m n : ℕ} (N : ℕ) (γ : BrauerTriple m n) : ℤ := (ht γ : ℤ) - N

/-- Definitional expansion of `excess`. -/
theorem excess_def {m n : ℕ} (N : ℕ) (γ : BrauerTriple m n) :
    excess N γ = (ht γ : ℤ) - N := by
  rfl

@[simp]
theorem excess_cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n') (N : ℕ)
    (γ : BrauerTriple m n) : excess N (γ.cast hm hn) = excess N γ := by
  rfl

theorem isExcluded_iff_zero_lt_excess {m n : ℕ} (N : ℕ) (γ : BrauerTriple m n) :
    IsExcluded N γ ↔ 0 < excess N γ := by
  rw [isExcluded_def, excess_def]
  omega

theorem isAdmissible_iff_excess_le_zero {m n : ℕ} (N : ℕ) (γ : BrauerTriple m n) :
    IsAdmissible N γ ↔ excess N γ ≤ 0 := by
  rw [isAdmissible_def, excess_def]
  omega

theorem isAdmissible_colLen_le {m n N : ℕ} {γ : BrauerTriple m n} (hγ : IsAdmissible N γ) :
    γ.pos.colLen 0 + γ.neg.colLen 0 ≤ N := by
  rw [← ht_def, ← isAdmissible_def]
  exact hγ

/-- The mixed highest weight `Γ(γ, N) ∈ X⁺(T_N)` (`\eqref{mixedYD}`), realizing the `U(N)` irrep
`V_γ^{U(N)}` as `TauCeti.DominantWeight.composite N γ.pos γ.neg 0`. -/
def mixedWeight {m n : ℕ} (N : ℕ) (γ : BrauerTriple m n) (hγ : IsAdmissible N γ) :
    DominantWeight N :=
  DominantWeight.composite N γ.pos γ.neg 0 (isAdmissible_colLen_le hγ)

/-- Definitional expansion of `mixedWeight`. -/
theorem mixedWeight_def {m n : ℕ} (N : ℕ) (γ : BrauerTriple m n) (hγ : IsAdmissible N γ) :
    mixedWeight N γ hγ =
      DominantWeight.composite N γ.pos γ.neg 0 (isAdmissible_colLen_le hγ) := by
  rfl

theorem mixedWeight_apply {m n : ℕ} (N : ℕ) (γ : BrauerTriple m n) (hγ : IsAdmissible N γ)
    (i : Fin N) :
    (mixedWeight N γ hγ).1 i =
      if (i : ℕ) < γ.pos.colLen 0 then (γ.pos.rowLen i : ℤ)
      else if (i : ℕ) < N - γ.neg.colLen 0 then 0
      else -(γ.neg.rowLen (N - 1 - i) : ℤ) := by
  rw [mixedWeight_def]
  simp [DominantWeight.composite_apply]

theorem mixedWeight_apply_eq_sub {m n : ℕ} (N : ℕ) (γ : BrauerTriple m n)
    (hγ : IsAdmissible N γ) (i : Fin N) :
    (mixedWeight N γ hγ).1 i = (γ.pos.rowLen i : ℤ) - (γ.neg.rowLen (N - 1 - i) : ℤ) := by
  rw [mixedWeight_def]
  have h := DominantWeight.composite_apply_eq_add_sub N γ.pos γ.neg 0
    (isAdmissible_colLen_le hγ) i
  rw [add_zero] at h
  exact h

/-- Dimension of the `U(N)` irreducible representation `V_γ^{U(N)}` via the Weyl dimension
formula. -/
def weylDim {m n : ℕ} (N : ℕ) (γ : BrauerTriple m n) (hγ : IsAdmissible N γ) : ℕ :=
  weylDimension (mixedWeight N γ hγ)

/-- Definitional expansion of `weylDim`. -/
theorem weylDim_def {m n : ℕ} (N : ℕ) (γ : BrauerTriple m n) (hγ : IsAdmissible N γ) :
    weylDim N γ hγ = weylDimension (mixedWeight N γ hγ) := by
  rfl

@[simp]
theorem weylDim_cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n') (N : ℕ)
    (γ : BrauerTriple m n) (hγ : IsAdmissible N (γ.cast hm hn)) :
    weylDim N (γ.cast hm hn) hγ = weylDim N γ ((isAdmissible_cast hm hn N γ).mp hγ) := by
  subst hm hn
  rfl

/-- Stable-range walled Brauer irrep dimension `d_{m,n}(γ) = m! n! / (k! h(γ₊) h(γ₋))`
(`\eqref{eq:dimWBA}`). -/
def stableDim {m n : ℕ} (γ : BrauerTriple m n) : ℕ :=
  (m ! * n !) /
    (γ.k ! * (∏ c ∈ γ.pos.cells, γ.pos.hookLength c) *
      (∏ c ∈ γ.neg.cells, γ.neg.hookLength c))

/-- Definitional expansion of `stableDim`. -/
theorem stableDim_def {m n : ℕ} (γ : BrauerTriple m n) :
    stableDim γ =
      (m ! * n !) /
        (γ.k ! * (∏ c ∈ γ.pos.cells, γ.pos.hookLength c) *
          (∏ c ∈ γ.neg.cells, γ.neg.hookLength c)) := by
  rfl

/-- Product formula `d_{m,n}(γ) = C(m, k) * C(n, k) * k! * f^{γ₊} * f^{γ₋}` avoiding division. -/
theorem stableDim_eq_choose_mul_standardCount {m n : ℕ} (γ : BrauerTriple m n) :
    stableDim γ =
      Nat.choose m γ.k * Nat.choose n γ.k * γ.k ! *
        standardCount γ.pos * standardCount γ.neg := by
  have hk_m : γ.k ≤ m := γ.hk.trans (min_le_left m n)
  have hk_n : γ.k ≤ n := γ.hk.trans (min_le_right m n)
  have hm : m ! = Nat.choose m γ.k * (γ.k ! * (m - γ.k)!) := by
    rw [← mul_assoc]
    exact (Nat.choose_mul_factorial_mul_factorial hk_m).symm
  have hn : n ! = Nat.choose n γ.k * (γ.k ! * (n - γ.k)!) := by
    rw [← mul_assoc]
    exact (Nat.choose_mul_factorial_mul_factorial hk_n).symm
  have hp : (m - γ.k)! = standardCount γ.pos * ∏ c ∈ γ.pos.cells, γ.pos.hookLength c := by
    rw [← γ.card_pos]
    exact (standardCount_mul_prod_hookLength γ.pos).symm
  have hq : (n - γ.k)! = standardCount γ.neg * ∏ c ∈ γ.neg.cells, γ.neg.hookLength c := by
    rw [← γ.card_neg]
    exact (standardCount_mul_prod_hookLength γ.neg).symm
  let H := γ.k ! * (∏ c ∈ γ.pos.cells, γ.pos.hookLength c) *
    (∏ c ∈ γ.neg.cells, γ.neg.hookLength c)
  have hHpos : 0 < H :=
    Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) γ.pos.prod_hookLength_pos)
      γ.neg.prod_hookLength_pos
  have hnum : m ! * n ! =
      (Nat.choose m γ.k * Nat.choose n γ.k * γ.k ! * standardCount γ.pos * standardCount γ.neg) *
        H := by
    rw [hm, hn, hp, hq]
    dsimp only [H]
    ring
  rw [stableDim_def]
  change (m ! * n !) / H = _
  rw [hnum, Nat.mul_div_cancel _ hHpos]

theorem stableDim_pos {m n : ℕ} (γ : BrauerTriple m n) : 0 < stableDim γ := by
  rw [stableDim_eq_choose_mul_standardCount]
  have hk_m : γ.k ≤ m := γ.hk.trans (min_le_left m n)
  have hk_n : γ.k ≤ n := γ.hk.trans (min_le_right m n)
  exact Nat.mul_pos
    (Nat.mul_pos
      (Nat.mul_pos
        (Nat.mul_pos (Nat.choose_pos hk_m) (Nat.choose_pos hk_n))
        (Nat.factorial_pos _))
      (Nat.pos_of_ne_zero (standardCount_ne_zero _)))
    (Nat.pos_of_ne_zero (standardCount_ne_zero _))

@[simp]
theorem stableDim_cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n') (γ : BrauerTriple m n) :
    stableDim (γ.cast hm hn) = stableDim γ := by
  subst hm hn
  rfl

end TriplesAndDims

/-! ### 3. Bratteli Diagrams, Admissible Paths, and Restricted Bratteli Diagrams -/

section BratteliAndRBD

/-- Layer-`L` vertices in the Bratteli diagram of `(m, n)`: triples for `(L, 0)` when `L ≤ m`
and `(m, L - m)` when `m ≤ L`. -/
abbrev NodeAt (m L : ℕ) : Type := BrauerTriple (min L m) (L - m)

/-- Unique root vertex at level `L = 0`. -/
def rootNode (m : ℕ) : NodeAt m 0 :=
  { k := 0
    hk := by simp
    pos := ⊥
    neg := ⊥
    card_pos := by simp
    card_neg := by simp }

@[simp]
theorem rootNode_k (m : ℕ) : (rootNode m).k = 0 := by rfl

@[simp]
theorem rootNode_pos (m : ℕ) : (rootNode m).pos = ⊥ := by rfl

@[simp]
theorem rootNode_neg (m : ℕ) : (rootNode m).neg = ⊥ := by rfl

theorem nodeAt_zero_eq_rootNode {m : ℕ} (x : NodeAt m 0) : x = rootNode m := by
  have hk0 : x.k = 0 := by
    have := x.hk
    omega
  ext
  · exact hk0
  · have hc : x.pos.card = 0 := by rw [x.card_pos, hk0]; simp
    have hbot := Finset.card_eq_zero.mp hc
    rw [rootNode_pos]
    change _ ∈ x.pos.cells ↔ _ ∈ (⊥ : YoungDiagram).cells
    rw [hbot, YoungDiagram.cells_bot]
  · have hc : x.neg.card = 0 := by rw [x.card_neg, hk0]; simp
    have hbot := Finset.card_eq_zero.mp hc
    rw [rootNode_neg]
    change _ ∈ x.neg.cells ↔ _ ∈ (⊥ : YoungDiagram).cells
    rw [hbot, YoungDiagram.cells_bot]

/-- Transport `BrauerTriple m n` into `NodeAt m (m + n)`. -/
def toNodeAtEnd (m n : ℕ) (γ : BrauerTriple m n) : NodeAt m (m + n) :=
  γ.cast (by omega) (by omega)

@[simp]
theorem toNodeAtEnd_k (m n : ℕ) (γ : BrauerTriple m n) :
    (toNodeAtEnd m n γ).k = γ.k := by rfl

@[simp]
theorem toNodeAtEnd_pos (m n : ℕ) (γ : BrauerTriple m n) :
    (toNodeAtEnd m n γ).pos = γ.pos := by rfl

@[simp]
theorem toNodeAtEnd_neg (m n : ℕ) (γ : BrauerTriple m n) :
    (toNodeAtEnd m n γ).neg = γ.neg := by rfl

@[simp]
theorem ht_toNodeAtEnd (m n : ℕ) (γ : BrauerTriple m n) :
    ht (toNodeAtEnd m n γ) = ht γ := by rfl

@[simp]
theorem excess_toNodeAtEnd (m n N : ℕ) (γ : BrauerTriple m n) :
    excess N (toNodeAtEnd m n γ) = excess N γ := by rfl

@[simp]
theorem isAdmissible_toNodeAtEnd (m n N : ℕ) (γ : BrauerTriple m n) :
    IsAdmissible N (toNodeAtEnd m n γ) ↔ IsAdmissible N γ := by rfl

@[simp]
theorem isExcluded_toNodeAtEnd (m n N : ℕ) (γ : BrauerTriple m n) :
    IsExcluded N (toNodeAtEnd m n γ) ↔ IsExcluded N γ := by rfl

/-- Transport `NodeAt m (m + n)` back to `BrauerTriple m n`. -/
def ofNodeAtEnd (m n : ℕ) (x : NodeAt m (m + n)) : BrauerTriple m n :=
  x.cast (by omega) (by omega)

@[simp]
theorem ofNodeAtEnd_k (m n : ℕ) (x : NodeAt m (m + n)) :
    (ofNodeAtEnd m n x).k = x.k := by rfl

@[simp]
theorem ofNodeAtEnd_pos (m n : ℕ) (x : NodeAt m (m + n)) :
    (ofNodeAtEnd m n x).pos = x.pos := by rfl

@[simp]
theorem ofNodeAtEnd_neg (m n : ℕ) (x : NodeAt m (m + n)) :
    (ofNodeAtEnd m n x).neg = x.neg := by rfl

@[simp]
theorem toNodeAtEnd_ofNodeAtEnd {m n : ℕ} (x : NodeAt m (m + n)) :
    toNodeAtEnd m n (ofNodeAtEnd m n x) = x := by
  ext <;> rfl

@[simp]
theorem ofNodeAtEnd_toNodeAtEnd {m n : ℕ} (γ : BrauerTriple m n) :
    ofNodeAtEnd m n (toNodeAtEnd m n γ) = γ := by
  ext <;> rfl

/-- Explicit bijection `NodeAt m (m + n) ≃ BrauerTriple m n`. -/
def equivNodeAtEnd (m n : ℕ) : NodeAt m (m + n) ≃ BrauerTriple m n where
  toFun := ofNodeAtEnd m n
  invFun := toNodeAtEnd m n
  left_inv := toNodeAtEnd_ofNodeAtEnd
  right_inv := ofNodeAtEnd_toNodeAtEnd

@[simp]
theorem equivNodeAtEnd_apply (m n : ℕ) (x : NodeAt m (m + n)) :
    equivNodeAtEnd m n x = ofNodeAtEnd m n x := by rfl

@[simp]
theorem equivNodeAtEnd_symm_apply (m n : ℕ) (γ : BrauerTriple m n) :
    (equivNodeAtEnd m n).symm γ = toNodeAtEnd m n γ := by rfl

/-- Transport `BrauerTriple m (n - d)` into `NodeAt m (m + n - d)` for `d ≤ n`. -/
def toNodeAtDepth (m n d : ℕ) (hd : d ≤ n) (γ : BrauerTriple m (n - d)) :
    NodeAt m (m + n - d) :=
  γ.cast (by omega) (by omega)

@[simp]
theorem toNodeAtDepth_k (m n d : ℕ) (hd : d ≤ n) (γ : BrauerTriple m (n - d)) :
    (toNodeAtDepth m n d hd γ).k = γ.k := by rfl

@[simp]
theorem toNodeAtDepth_pos (m n d : ℕ) (hd : d ≤ n) (γ : BrauerTriple m (n - d)) :
    (toNodeAtDepth m n d hd γ).pos = γ.pos := by rfl

@[simp]
theorem toNodeAtDepth_neg (m n d : ℕ) (hd : d ≤ n) (γ : BrauerTriple m (n - d)) :
    (toNodeAtDepth m n d hd γ).neg = γ.neg := by rfl

@[simp]
theorem ht_toNodeAtDepth (m n d : ℕ) (hd : d ≤ n) (γ : BrauerTriple m (n - d)) :
    ht (toNodeAtDepth m n d hd γ) = ht γ := by rfl

@[simp]
theorem excess_toNodeAtDepth (m n d N : ℕ) (hd : d ≤ n) (γ : BrauerTriple m (n - d)) :
    excess N (toNodeAtDepth m n d hd γ) = excess N γ := by rfl

@[simp]
theorem isAdmissible_toNodeAtDepth (m n d N : ℕ) (hd : d ≤ n) (γ : BrauerTriple m (n - d)) :
    IsAdmissible N (toNodeAtDepth m n d hd γ) ↔ IsAdmissible N γ := by rfl

@[simp]
theorem isExcluded_toNodeAtDepth (m n d N : ℕ) (hd : d ≤ n) (γ : BrauerTriple m (n - d)) :
    IsExcluded N (toNodeAtDepth m n d hd γ) ↔ IsExcluded N γ := by rfl

/-- Transport `NodeAt m (m + n - d)` to `BrauerTriple m (n - d)` for `d ≤ n`. -/
def ofNodeAtDepth (m n d : ℕ) (hd : d ≤ n) (x : NodeAt m (m + n - d)) :
    BrauerTriple m (n - d) :=
  x.cast (by omega) (by omega)

@[simp]
theorem ofNodeAtDepth_k (m n d : ℕ) (hd : d ≤ n) (x : NodeAt m (m + n - d)) :
    (ofNodeAtDepth m n d hd x).k = x.k := by rfl

@[simp]
theorem ofNodeAtDepth_pos (m n d : ℕ) (hd : d ≤ n) (x : NodeAt m (m + n - d)) :
    (ofNodeAtDepth m n d hd x).pos = x.pos := by rfl

@[simp]
theorem ofNodeAtDepth_neg (m n d : ℕ) (hd : d ≤ n) (x : NodeAt m (m + n - d)) :
    (ofNodeAtDepth m n d hd x).neg = x.neg := by rfl

@[simp]
theorem toNodeAtDepth_ofNodeAtDepth {m n d : ℕ} (hd : d ≤ n) (x : NodeAt m (m + n - d)) :
    toNodeAtDepth m n d hd (ofNodeAtDepth m n d hd x) = x := by
  ext <;> rfl

@[simp]
theorem ofNodeAtDepth_toNodeAtDepth {m n d : ℕ} (hd : d ≤ n) (γ : BrauerTriple m (n - d)) :
    ofNodeAtDepth m n d hd (toNodeAtDepth m n d hd γ) = γ := by
  ext <;> rfl

theorem toNodeAtDepth_zero (m n : ℕ) (γ : BrauerTriple m (n - 0)) :
    toNodeAtDepth m n 0 (Nat.zero_le n) γ = toNodeAtEnd m n (γ.cast rfl (Nat.sub_zero n)) := by
  ext <;> rfl

/-- Directed Bratteli move from level `L` to level `L + 1`: adding a box to `γ₊` when `L < m`,
and either adding a box to `γ₋` (preserving `k`) or removing a box from `γ₊` (incrementing `k`)
when `m ≤ L`. -/
def BratteliEdge (m L : ℕ) (a : NodeAt m L) (b : NodeAt m (L + 1)) : Prop :=
  if L < m then
    b.k = a.k ∧ b.neg = a.neg ∧ a.pos ≤ b.pos ∧ b.pos.card = a.pos.card + 1
  else
    (b.k = a.k ∧ b.pos = a.pos ∧ a.neg ≤ b.neg ∧ b.neg.card = a.neg.card + 1) ∨
      (b.k = a.k + 1 ∧ b.neg = a.neg ∧ b.pos ≤ a.pos ∧ a.pos.card = b.pos.card + 1)

/-- Definitional expansion of `BratteliEdge`. -/
theorem bratteliEdge_def (m L : ℕ) (a : NodeAt m L) (b : NodeAt m (L + 1)) :
    BratteliEdge m L a b ↔
      if L < m then
        b.k = a.k ∧ b.neg = a.neg ∧ a.pos ≤ b.pos ∧ b.pos.card = a.pos.card + 1
      else
        (b.k = a.k ∧ b.pos = a.pos ∧ a.neg ≤ b.neg ∧ b.neg.card = a.neg.card + 1) ∨
          (b.k = a.k + 1 ∧ b.neg = a.neg ∧ b.pos ≤ a.pos ∧ a.pos.card = b.pos.card + 1) := by
  rfl

theorem bratteliEdge_iff_lt {m L : ℕ} (hL : L < m) (a : NodeAt m L) (b : NodeAt m (L + 1)) :
    BratteliEdge m L a b ↔
      b.k = a.k ∧ b.neg = a.neg ∧ a.pos ≤ b.pos ∧ b.pos.card = a.pos.card + 1 := by
  rw [bratteliEdge_def, ite_eq_left hL]

theorem bratteliEdge_iff_ge {m L : ℕ} (hL : m ≤ L) (a : NodeAt m L) (b : NodeAt m (L + 1)) :
    BratteliEdge m L a b ↔
      (b.k = a.k ∧ b.pos = a.pos ∧ a.neg ≤ b.neg ∧ b.neg.card = a.neg.card + 1) ∨
        (b.k = a.k + 1 ∧ b.neg = a.neg ∧ b.pos ≤ a.pos ∧ a.pos.card = b.pos.card + 1) := by
  rw [bratteliEdge_def, ite_eq_right (Nat.not_lt.mpr hL)]

instance instDecidableBratteliEdge (m L : ℕ) (a : NodeAt m L) (b : NodeAt m (L + 1)) :
    Decidable (BratteliEdge m L a b) := by
  let _ : DecidableEq YoungDiagram := fun μ ν ↦
    decidable_of_iff (μ.cells = ν.cells) (by simp [YoungDiagram.ext_iff, Finset.ext_iff])
  rw [bratteliEdge_def]
  simp only [← YoungDiagram.cells_subset_iff]
  infer_instance

theorem k_le_of_bratteliEdge {m L : ℕ} {a : NodeAt m L} {b : NodeAt m (L + 1)}
    (h : BratteliEdge m L a b) : a.k ≤ b.k := by
  rw [bratteliEdge_def] at h
  split_ifs at h with hL
  · omega
  · rcases h with h1 | h2 <;> omega

theorem colLen_add_box_le {μ ν : YoungDiagram} (hle : μ ≤ ν) (hcard : ν.card = μ.card + 1) :
    ν.colLen 0 ≤ μ.colLen 0 + 1 := by
  by_contra hlt
  have h1 : (μ.colLen 0, 0) ∈ ν := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
  have h2 : (μ.colLen 0 + 1, 0) ∈ ν := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
  have h3 : (μ.colLen 0, 0) ∉ μ := by
    rw [YoungDiagram.mem_iff_lt_colLen]
    exact lt_irrefl _
  have hsub : μ.cells ⊆ ν.cells := hle
  have hdisj1 : (μ.colLen 0, 0) ∈ ν.cells \ μ.cells := Finset.mem_sdiff.mpr ⟨h1, h3⟩
  have h4 : (μ.colLen 0 + 1, 0) ∉ μ := fun hm ↦ by
    have := YoungDiagram.mem_iff_lt_colLen.mp hm
    omega
  have hdisj2 : (μ.colLen 0 + 1, 0) ∈ ν.cells \ μ.cells := Finset.mem_sdiff.mpr ⟨h2, h4⟩
  have hne : ((μ.colLen 0, 0) : ℕ × ℕ) ≠ (μ.colLen 0 + 1, 0) := by simp
  have hle2 : 2 ≤ (ν.cells \ μ.cells).card :=
    Finset.one_lt_card.mpr ⟨_, hdisj1, _, hdisj2, hne⟩
  have hsdiff : (ν.cells \ μ.cells).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub]
    change ν.card - μ.card = 1
    omega
  omega

theorem ht_diff_le_one_of_bratteliEdge {m L : ℕ} {a : NodeAt m L} {b : NodeAt m (L + 1)}
    (h : BratteliEdge m L a b) :
    (ht a : ℤ) - 1 ≤ ht b ∧ (ht b : ℤ) ≤ ht a + 1 := by
  have hmono {μ ν : YoungDiagram} (hle : μ ≤ ν) (hcard : ν.card = μ.card + 1) :
      μ.colLen 0 ≤ ν.colLen 0 ∧ ν.colLen 0 ≤ μ.colLen 0 + 1 := by
    refine ⟨?_, colLen_add_box_le hle hcard⟩
    by_contra hlt
    have hm : (ν.colLen 0, 0) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
    have hn := hle hm
    rw [YoungDiagram.mem_iff_lt_colLen] at hn
    exact lt_irrefl _ hn
  rw [bratteliEdge_def] at h
  split_ifs at h with hL
  · rcases h with ⟨_, hneg, hle, hcard⟩
    have := hmono hle hcard
    rw [ht_def, ht_def, hneg]
    omega
  · rcases h with ⟨_, hpos, hle, hcard⟩ | ⟨_, hneg, hle, hcard⟩
    · have := hmono hle hcard
      rw [ht_def, ht_def, hpos]
      omega
    · have := hmono hle hcard
      rw [ht_def, ht_def, hneg]
      omega

theorem excess_diff_of_bratteliEdge {m L : ℕ} (N : ℕ) {a : NodeAt m L} {b : NodeAt m (L + 1)}
    (h : BratteliEdge m L a b) :
    excess N a - 1 ≤ excess N b ∧ excess N b ≤ excess N a + 1 := by
  have ht := ht_diff_le_one_of_bratteliEdge h
  rw [excess_def, excess_def]
  omega

theorem excess_sub_k_step {m L : ℕ} (N : ℕ) {a : NodeAt m L} {b : NodeAt m (L + 1)}
    (h : BratteliEdge m L a b) :
    excess N a - excess N b ≤ (b.k : ℤ) - a.k := by
  rw [bratteliEdge_def] at h
  split_ifs at h with hL
  · rcases h with ⟨hk, hneg, hle, hcard⟩
    have hc : a.pos.colLen 0 ≤ b.pos.colLen 0 := by
      by_contra hlt
      have hm : (b.pos.colLen 0, 0) ∈ a.pos := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
      exact lt_irrefl _ (YoungDiagram.mem_iff_lt_colLen.mp (hle hm))
    rw [excess_def, excess_def, ht_def, ht_def, hneg, hk]
    omega
  · rcases h with ⟨hk, hpos, hle, hcard⟩ | ⟨hk, hneg, hle, hcard⟩
    · have hc : a.neg.colLen 0 ≤ b.neg.colLen 0 := by
        by_contra hlt
        have hm : (b.neg.colLen 0, 0) ∈ a.neg := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
        exact lt_irrefl _ (YoungDiagram.mem_iff_lt_colLen.mp (hle hm))
      rw [excess_def, excess_def, ht_def, ht_def, hpos, hk]
      omega
    · have hc : a.pos.colLen 0 ≤ b.pos.colLen 0 + 1 := colLen_add_box_le hle hcard
      rw [excess_def, excess_def, ht_def, ht_def, hneg, hk]
      omega

/-- Reachability relation in the Bratteli diagram of `m` from level `L₁` to level `L₂`. -/
inductive BratteliReach (m : ℕ) : ∀ {L₁ L₂ : ℕ}, NodeAt m L₁ → NodeAt m L₂ → Prop
  | refl {L : ℕ} (a : NodeAt m L) : BratteliReach m a a
  | tail {L₁ L₂ : ℕ} {a : NodeAt m L₁} {b : NodeAt m L₂} {c : NodeAt m (L₂ + 1)} :
      BratteliReach m a b → BratteliEdge m L₂ b c → BratteliReach m a c

theorem bratteliReach_le {m L₁ L₂ : ℕ} {a : NodeAt m L₁} {b : NodeAt m L₂}
    (h : BratteliReach m a b) : L₁ ≤ L₂ := by
  induction h with
  | refl => exact le_rfl
  | tail _ _ ih => omega

theorem bratteliReach_trans {m L₁ L₂ L₃ : ℕ} {a : NodeAt m L₁} {b : NodeAt m L₂}
    {c : NodeAt m L₃} (h₁ : BratteliReach m a b) (h₂ : BratteliReach m b c) :
    BratteliReach m a c :=
  match h₂ with
  | .refl _ => h₁
  | .tail h' he => BratteliReach.tail (bratteliReach_trans h₁ h') he

theorem bratteliReach_eq_of_eq {m L : ℕ} {a b : NodeAt m L} (h : BratteliReach m a b) : a = b := by
  cases h with
  | refl => rfl
  | tail h' _ =>
    exfalso
    have hle := bratteliReach_le h'
    omega

theorem k_le_of_bratteliReach {m L₁ L₂ : ℕ} {a : NodeAt m L₁} {b : NodeAt m L₂}
    (h : BratteliReach m a b) : a.k ≤ b.k := by
  induction h with
  | refl => exact le_rfl
  | tail _ he ih => exact ih.trans (k_le_of_bratteliEdge he)

theorem excess_sub_le_steps_of_bratteliReach {m L₁ L₂ : ℕ} (N : ℕ)
    {a : NodeAt m L₁} {b : NodeAt m L₂} (h : BratteliReach m a b) :
    excess N a - excess N b ≤ (L₂ : ℤ) - L₁ := by
  induction h with
  | refl => simp
  | @tail L₂' L₃' b' c' h' he ih =>
    have hle := bratteliReach_le h'
    have hd := excess_diff_of_bratteliEdge N he
    omega

theorem excess_sub_le_k_sub_of_bratteliReach {m L₁ L₂ : ℕ} (N : ℕ)
    {a : NodeAt m L₁} {b : NodeAt m L₂} (h : BratteliReach m a b) :
    excess N a - excess N b ≤ (b.k : ℤ) - a.k := by
  induction h with
  | refl => simp
  | tail _ he ih =>
    have hs := excess_sub_k_step N he
    omega

/-- Path in the Bratteli diagram from the root at level `0` to `target : NodeAt m L`. -/
@[ext]
structure BratteliPath (m L : ℕ) (target : NodeAt m L) where
  /-- Sequence of vertices visited along levels `0 ≤ i ≤ L`. -/
  toFun : (i : Fin (L + 1)) → NodeAt m i
  /-- Starts at the unique root at level `0`. -/
  apply_zero' : toFun 0 = rootNode m
  /-- Ends at `target` at level `L`. -/
  apply_last' : toFun (Fin.last L) = target
  /-- Adjacent levels are connected by valid Bratteli edges. -/
  step_edge' : ∀ i : Fin L, BratteliEdge m i (toFun i.castSucc) (toFun i.succ)

instance instDFunLikeBratteliPath (m L : ℕ) (target : NodeAt m L) :
    DFunLike (BratteliPath m L target) (Fin (L + 1)) (fun i ↦ NodeAt m i) where
  coe p i := p.toFun i
  coe_injective p q h := by
    cases p
    cases q
    simp only [BratteliPath.mk.injEq]
    exact h

@[simp]
theorem bratteliPath_apply_zero {m L : ℕ} {target : NodeAt m L} (p : BratteliPath m L target) :
    p 0 = rootNode m :=
  p.apply_zero'

@[simp]
theorem bratteliPath_apply_last {m L : ℕ} {target : NodeAt m L} (p : BratteliPath m L target) :
    p (Fin.last L) = target :=
  p.apply_last'

theorem bratteliPath_step_edge {m L : ℕ} {target : NodeAt m L} (p : BratteliPath m L target)
    (i : Fin L) : BratteliEdge m i (p i.castSucc) (p i.succ) :=
  p.step_edge' i

instance instDecidableEqBratteliPath (m L : ℕ) (target : NodeAt m L) :
    DecidableEq (BratteliPath m L target) := fun p q ↦
  decidable_of_iff (p.toFun = q.toFun)
    ⟨fun h ↦ by cases p; cases q; simp only [BratteliPath.mk.injEq]; exact h,
      fun h ↦ by subst h; rfl⟩

noncomputable instance instFintypeBratteliPath (m L : ℕ) (target : NodeAt m L) :
    Fintype (BratteliPath m L target) :=
  Fintype.ofInjective (fun p : BratteliPath m L target ↦ p.toFun)
    fun p q h ↦ by cases p; cases q; simp only [BratteliPath.mk.injEq]; exact h

/-- Number of paths in the Bratteli diagram from the root to `target : NodeAt m L`. -/
noncomputable def pathCount (m L : ℕ) (target : NodeAt m L) : ℕ :=
  Fintype.card (BratteliPath m L target)

/-- Definitional expansion of `pathCount`. -/
theorem pathCount_def (m L : ℕ) (target : NodeAt m L) :
    pathCount m L target = Fintype.card (BratteliPath m L target) := by
  rfl

/-- Predicate stating that every vertex visited by a Bratteli path `p` is `N`-admissible (green).
-/
def IsAdmissiblePath {m L : ℕ} (N : ℕ) {target : NodeAt m L} (p : BratteliPath m L target) :
    Prop :=
  ∀ i : Fin (L + 1), IsAdmissible N (p i)

/-- Definitional expansion of `IsAdmissiblePath`. -/
theorem isAdmissiblePath_def {m L : ℕ} (N : ℕ) {target : NodeAt m L}
    (p : BratteliPath m L target) :
    IsAdmissiblePath N p ↔ ∀ i : Fin (L + 1), IsAdmissible N (p i) := by
  rfl

instance instDecidablePredIsAdmissiblePath {m L : ℕ} (N : ℕ) (target : NodeAt m L) :
    DecidablePred (IsAdmissiblePath (m := m) (L := L) (target := target) N) :=
  fun p ↦ inferInstanceAs (Decidable (∀ i : Fin (L + 1), IsAdmissible N (p i)))

/-- Modified dimension `\widehat{d}_{m,n,N}(γ)`: number of paths from the root to `γ` avoiding
all `N`-excluded (red) nodes. -/
noncomputable def admissiblePathCount (m n N : ℕ) (γ : BrauerTriple m n) : ℕ :=
  Fintype.card { p : BratteliPath m (m + n) (toNodeAtEnd m n γ) // IsAdmissiblePath N p }

/-- Definitional expansion of `admissiblePathCount`. -/
theorem admissiblePathCount_def (m n N : ℕ) (γ : BrauerTriple m n) :
    admissiblePathCount m n N γ =
      Fintype.card { p : BratteliPath m (m + n) (toNodeAtEnd m n γ) // IsAdmissiblePath N p } := by
  rfl

/-- Dimension modification `δ_{m,n,N}(γ)` (`\eqref{dimcor}`): number of paths from the root to `γ`
passing through at least one `N`-excluded (red) node. -/
noncomputable def deltaMod (m n N : ℕ) (γ : BrauerTriple m n) : ℕ :=
  Fintype.card { p : BratteliPath m (m + n) (toNodeAtEnd m n γ) // ¬ IsAdmissiblePath N p }

/-- Definitional expansion of `deltaMod`. -/
theorem deltaMod_def (m n N : ℕ) (γ : BrauerTriple m n) :
    deltaMod m n N γ =
      Fintype.card
        { p : BratteliPath m (m + n) (toNodeAtEnd m n γ) // ¬ IsAdmissiblePath N p } := by
  rfl

theorem admissiblePathCount_add_deltaMod (m n N : ℕ) (γ : BrauerTriple m n) :
    admissiblePathCount m n N γ + deltaMod m n N γ =
      pathCount m (m + n) (toNodeAtEnd m n γ) := by
  rw [admissiblePathCount_def, deltaMod_def, pathCount_def, Fintype.card_subtype_compl]
  have hle := Fintype.card_subtype_le
    (IsAdmissiblePath (m := m) (L := m + n) (target := toNodeAtEnd m n γ) N)
  omega

/-- Unmodified admissible Brauer triples `Unmod(m, n, N)` (`\eqref{DisjBRTmnN0}`). -/
def IsUnmod (m n N : ℕ) (γ : BrauerTriple m n) : Prop :=
  IsAdmissible N γ ∧ deltaMod m n N γ = 0

/-- Definitional expansion of `IsUnmod`. -/
theorem isUnmod_def (m n N : ℕ) (γ : BrauerTriple m n) :
    IsUnmod m n N γ ↔ IsAdmissible N γ ∧ deltaMod m n N γ = 0 := by
  rfl

noncomputable instance instDecidablePredIsUnmod (m n N : ℕ) : DecidablePred (IsUnmod m n N) :=
  fun γ ↦ inferInstanceAs (Decidable (IsAdmissible N γ ∧ deltaMod m n N γ = 0))

/-- Modified admissible Brauer triples `Mod(m, n, N)` (`\eqref{DisjBRTmnN0}`): green nodes at depth
`0` admitting at least one path passing through a red node. -/
def IsMod (m n N : ℕ) (γ : BrauerTriple m n) : Prop :=
  IsAdmissible N γ ∧ 0 < deltaMod m n N γ

/-- Definitional expansion of `IsMod`. -/
theorem isMod_def (m n N : ℕ) (γ : BrauerTriple m n) :
    IsMod m n N γ ↔ IsAdmissible N γ ∧ 0 < deltaMod m n N γ := by
  rfl

noncomputable instance instDecidablePredIsMod (m n N : ℕ) : DecidablePred (IsMod m n N) :=
  fun γ ↦ inferInstanceAs (Decidable (IsAdmissible N γ ∧ 0 < deltaMod m n N γ))

theorem isAdmissible_iff_isUnmod_or_isMod (m n N : ℕ) (γ : BrauerTriple m n) :
    IsAdmissible N γ ↔ IsUnmod m n N γ ∨ IsMod m n N γ := by
  rw [isUnmod_def, isMod_def]
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos (deltaMod m n N γ) with h0 | hp
    · exact Or.inl ⟨h, h0⟩
    · exact Or.inr ⟨h, hp⟩
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h

/-- Dimension-square deficit `Δ(m, n; N)` (`\eqref{eq:deficit}`), summed over `γ ∈ Mod(m, n, N)`. -/
noncomputable def deficitDelta (m n N : ℕ) : ℕ :=
  ∑ γ : BrauerTriple m n,
    if IsMod m n N γ then stableDim γ ^ 2 - (stableDim γ - deltaMod m n N γ) ^ 2 else 0

/-- Definitional expansion of `deficitDelta`. -/
theorem deficitDelta_def (m n N : ℕ) :
    deficitDelta m n N =
      ∑ γ : BrauerTriple m n,
        if IsMod m n N γ then stableDim γ ^ 2 - (stableDim γ - deltaMod m n N γ) ^ 2 else 0 := by
  rfl

/-- Vertex membership at level `L ≤ m + n` in the Restricted Bratteli Diagram `RBD` of
`B_N(m, n)` (`\ref{DefRBDB}`). -/
def InRBDAtLevel (m n N L : ℕ) (x : NodeAt m L) : Prop :=
  L ≤ m + n ∧
    (∃ g : NodeAt m (m + n), IsAdmissible N g ∧ BratteliReach m x g) ∧
    (IsExcluded N x ∨
      ∃ L' : ℕ, L' < L ∧ ∃ r : NodeAt m L', IsExcluded N r ∧ BratteliReach m r x)

/-- Definitional expansion of `InRBDAtLevel`. -/
theorem inRBDAtLevel_def (m n N L : ℕ) (x : NodeAt m L) :
    InRBDAtLevel m n N L x ↔
      L ≤ m + n ∧
        (∃ g : NodeAt m (m + n), IsAdmissible N g ∧ BratteliReach m x g) ∧
        (IsExcluded N x ∨
          ∃ L' : ℕ, L' < L ∧ ∃ r : NodeAt m L', IsExcluded N r ∧ BratteliReach m r x) := by
  rfl

/-- Depth-`d` vertex membership in the Restricted Bratteli Diagram `RBD` of `B_N(m, n)` (`d ≤ n`).
-/
def InRBD (m n N d : ℕ) (γ : BrauerTriple m (n - d)) : Prop :=
  ∃ hd : d ≤ n, InRBDAtLevel m n N (m + n - d) (toNodeAtDepth m n d hd γ)

/-- Definitional expansion of `InRBD`. -/
theorem inRBD_def (m n N d : ℕ) (γ : BrauerTriple m (n - d)) :
    InRBD m n N d γ ↔
      ∃ hd : d ≤ n, InRBDAtLevel m n N (m + n - d) (toNodeAtDepth m n d hd γ) := by
  rfl

end BratteliAndRBD

/-! ### 4. Red-Node Counts and the Universal Harmonic-Oscillator Series -/

section RedAndOscCounts

/-- Number of red nodes `\mathcal{R}(l, d, Δ)` at depth `d` and excess height `Δ` in the
`(m, n)`-stable RBD (`1 ≤ Δ ≤ l - d`). -/
def redNodeCountAtDelta (l d delta : ℕ) : ℕ :=
  if delta ∈ Finset.Icc 1 (l - d) then
    ∑ k ∈ Finset.range ((l - d - delta) / 2 + 1),
      ∑ l1 ∈ Finset.range (l - d - 2 * k - delta + 1),
        partitionCount l1 * partitionCount (l - d - 2 * k - delta - l1)
  else 0

/-- Definitional expansion of `redNodeCountAtDelta`. -/
theorem redNodeCountAtDelta_def (l d delta : ℕ) :
    redNodeCountAtDelta l d delta =
      if delta ∈ Finset.Icc 1 (l - d) then
        ∑ k ∈ Finset.range ((l - d - delta) / 2 + 1),
          ∑ l1 ∈ Finset.range (l - d - 2 * k - delta + 1),
            partitionCount l1 * partitionCount (l - d - 2 * k - delta - l1)
      else 0 := by
  rfl

/-- Total red-node count `\mathcal{R}(l, d)` at depth `d` in the `(m, n)`-stable RBD
(`\eqref{Redcount1}`). -/
def redNodeCount (l d : ℕ) : ℕ :=
  ∑ delta ∈ Finset.Icc 1 (min (l - d) d), redNodeCountAtDelta l d delta

/-- Definitional expansion of `redNodeCount`. -/
theorem redNodeCount_def (l d : ℕ) :
    redNodeCount l d = ∑ delta ∈ Finset.Icc 1 (min (l - d) d), redNodeCountAtDelta l d delta := by
  rfl

/-- Number of red nodes `\mathcal{R}(l, d⁺, Δ)` at all strictly greater depths `d' > d`
(`d + 1 ≤ d' ≤ l - 1`). -/
def redNodeCountAbove (l d delta : ℕ) : ℕ :=
  ∑ d' ∈ Finset.Icc (d + 1) (l - 1), redNodeCountAtDelta l d' delta

/-- Definitional expansion of `redNodeCountAbove`. -/
theorem redNodeCountAbove_def (l d delta : ℕ) :
    redNodeCountAbove l d delta =
      ∑ d' ∈ Finset.Icc (d + 1) (l - 1), redNodeCountAtDelta l d' delta := by
  rfl

/-- High-depth universal red-node count `\mathcal{R}_{deep}(s)` (`\eqref{Rdeps2}`). -/
def deepRedCount (s : ℕ) : ℕ :=
  ∑ delta ∈ Finset.Icc 1 s, redNodeCountAtDelta s 0 delta

/-- Definitional expansion of `deepRedCount`. -/
theorem deepRedCount_def (s : ℕ) :
    deepRedCount s = ∑ delta ∈ Finset.Icc 1 s, redNodeCountAtDelta s 0 delta := by
  rfl

@[simp]
theorem deepRedCount_zero : deepRedCount 0 = 0 := by
  simp [deepRedCount_def]

/-- Formal generating series `\mathcal{R}_{deep}(x) = ∑_{s ≥ 1} x^s \mathcal{R}_{deep}(s)`. -/
noncomputable def deepRedSeries (R : Type*) [CommRing R] : PowerSeries R :=
  PowerSeries.mk fun s ↦ (deepRedCount s : R)

/-- Definitional expansion of `deepRedSeries`. -/
theorem deepRedSeries_def (R : Type*) [CommRing R] :
    deepRedSeries R = PowerSeries.mk fun s ↦ (deepRedCount s : R) := by
  rfl

@[simp]
theorem coeff_deepRedSeries (R : Type*) [CommRing R] (s : ℕ) :
    PowerSeries.coeff s (deepRedSeries R) = (deepRedCount s : R) :=
  PowerSeries.coeff_mk s _

/-- Exponent sequence for the Euler product of the universal harmonic-oscillator generating
function: `b(1) = b(2) = 3` and `b(i) = 2` for `i ≥ 3` (`\eqref{genfunOsc}`). -/
def univOscExponent (i : ℕ) : ℤ :=
  if i = 0 then 0 else if i ≤ 2 then 3 else 2

/-- Definitional expansion of `univOscExponent`. -/
theorem univOscExponent_def (i : ℕ) :
    univOscExponent i = if i = 0 then 0 else if i ≤ 2 then 3 else 2 := by
  rfl

/-- Universal simple-harmonic-oscillator generating function `\mathcal{Z}_{univ}(x)`
(`\eqref{Zuniv}`, OEIS A000714). -/
noncomputable def univOscSeries (R : Type*) [CommRing R] [BinomialRing R] : PowerSeries R :=
  PowerSeries.X * PowerSeries.eulerProdBinomial fun i ↦ (univOscExponent i : R)

/-- Definitional expansion of `univOscSeries`. -/
theorem univOscSeries_def (R : Type*) [CommRing R] [BinomialRing R] :
    univOscSeries R =
      PowerSeries.X * PowerSeries.eulerProdBinomial fun i ↦ (univOscExponent i : R) := by
  rfl

end RedAndOscCounts

end Papers.arxiv_2509_04234
