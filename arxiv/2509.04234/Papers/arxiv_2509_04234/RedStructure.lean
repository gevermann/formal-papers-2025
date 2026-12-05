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

public import Papers.arxiv_2509_04234.Defs
import Mathlib.Tactic

/-!
# Structure and Counting of Red Nodes in Restricted Bratteli Diagrams

This module formalizes Section 6 of Ramgoolam and Studziński (`arXiv:2509.04234v1`):

* Fundamental height-conservation invariant (`simpEq`, `\eqref{simpEq}`) and exclusion inequality
  (`simpImp`, `\eqref{simpImp}`).
* Deepest excluded node (`deepestRedTriple`, `\eqref{dmaxres}`, `\eqref{deepestred}`, Proposition
  `depstruc`), layer bounds and inhabitation (`depth_le_sub_one_of_inRBD`, `exists_inRBD_of_le`,
  Observation `ObsdepRBDB`), and unique single-step red predecessors (`Remark 2`).
* Upper bound `excess N γ ≤ min (l - d) d` on excess heights in the RBD (`excess_le_min_of_inRBD`,
  Proposition `bndexcess`, `\eqref{UPD}`).
* `(m, n)`-stability of the RBD for `2 * l - 3 ≤ min m n` (`stableRBDEquiv`, Proposition `mnstab`).
* Exact red-node counting formulas (`card_redNodes_inRBD_eq_redNodeCountAtDelta`,
  `card_redNodes_inRBD_eq_redNodeCount`, `redNodeCount_eq_sum_k`, `\eqref{Redcount1}`,
  `\eqref{Redcount}`).
-/

public section

namespace Papers.arxiv_2509_04234

open TauCeti
open scoped Nat

/-! ### 1. Young Diagram Column Operations for Shifting and Stepping -/

section YoungColOps

theorem delFirstCol_mono {μ ν : YoungDiagram} (h : μ ≤ ν) : delFirstCol μ ≤ delFirstCol ν :=
  fun _ hc ↦ mem_delFirstCol.mpr (h (mem_delFirstCol.mp hc))

theorem colLen_one_le_zero (μ : YoungDiagram) : μ.colLen 1 ≤ μ.colLen 0 := by
  refine Nat.le_of_not_lt fun hlt ↦ ?_
  exact lt_irrefl _ (YoungDiagram.mem_iff_lt_colLen.mp
    (μ.up_left_mem le_rfl (Nat.zero_le 1) (YoungDiagram.mem_iff_lt_colLen.mpr hlt)))

theorem colLen_zero_ofPartition_ones (t : ℕ) :
    (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones t)).colLen 0 = t := by
  rw [YoungDiagram.colLen_zero_ofPartition, TauCeti.Nat.Partition.ones_parts,
    Multiset.card_replicate]

theorem eq_ofPartition_ones_of_card_delFirstCol_eq_zero {μ : YoungDiagram} {t : ℕ}
    (hcard : μ.card = t) (hdel : (delFirstCol μ).card = 0) :
    μ = YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones t) := by
  have hcol1 : μ.colLen 1 = 0 := by have := colLen_one_le_card_delFirstCol μ; omega
  have hrow0 : μ.rowLen 0 ≤ 1 := by
    by_contra hlt
    have hmem : (0, 1) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
    have := YoungDiagram.mem_iff_lt_colLen.mp hmem
    omega
  have hcol0 : μ.colLen 0 = t := by
    rw [← YoungDiagram.card_eq_colLen_of_rowLen_le_one hrow0, hcard]
  have hrow1 : (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones t)).rowLen 0 ≤ 1 :=
    YoungDiagram.rowLen_ofPartition_ones_le_one t 0
  ext ⟨i, j⟩
  change (i, j) ∈ μ ↔ (i, j) ∈ YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones t)
  rw [YoungDiagram.mem_iff_of_rowLen_le_one hrow0, YoungDiagram.mem_iff_of_rowLen_le_one hrow1,
    hcol0, colLen_zero_ofPartition_ones]

/-- Prepend a first column of length `c₁ ≥ μ.colLen 0` to a Young diagram `μ`. -/
def prependFirstCol (c₁ : ℕ) (μ : YoungDiagram) (hc : μ.colLen 0 ≤ c₁) : YoungDiagram where
  cells := (Finset.range c₁).image (fun i ↦ (i, 0)) ∪ μ.cells.image (fun c ↦ (c.1, c.2 + 1))
  isLowerSet := by
    intro y x hle hy
    have h1 : x.1 ≤ y.1 := hle.1
    have h2 : x.2 ≤ y.2 := hle.2
    rw [Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hy ⊢
    rcases hy with ⟨i, hi, rfl⟩ | ⟨⟨a, b⟩, hab, rfl⟩
    · rw [Finset.mem_range] at hi
      exact Or.inl ⟨x.1, Finset.mem_range.mpr (h1.trans_lt hi),
        Prod.ext rfl (Nat.eq_zero_of_le_zero h2).symm⟩
    · rw [YoungDiagram.mem_cells] at hab
      by_cases hx2 : x.2 = 0
      · have ha : a < μ.colLen 0 :=
          YoungDiagram.mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le b) hab)
        exact Or.inl ⟨x.1, Finset.mem_range.mpr (lt_of_le_of_lt h1 (ha.trans_le hc)),
          Prod.ext rfl hx2.symm⟩
      · exact Or.inr ⟨(x.1, x.2 - 1),
          by rw [YoungDiagram.mem_cells]; exact μ.isLowerSet (Prod.mk_le_mk.mpr ⟨h1, by omega⟩) hab,
          Prod.ext rfl (by dsimp only; omega)⟩

@[simp]
theorem mem_prependFirstCol {c₁ : ℕ} {μ : YoungDiagram} (hc : μ.colLen 0 ≤ c₁) {c : ℕ × ℕ} :
    c ∈ prependFirstCol c₁ μ hc ↔ (c.2 = 0 ∧ c.1 < c₁) ∨ (0 < c.2 ∧ (c.1, c.2 - 1) ∈ μ) := by
  change c ∈ (Finset.range c₁).image _ ∪ μ.cells.image _ ↔ _
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨⟨a, b⟩, hab, rfl⟩)
    · exact Or.inl ⟨rfl, Finset.mem_range.mp hi⟩
    · exact Or.inr ⟨Nat.succ_pos b, by simpa using hab⟩
  · rintro (⟨hc2, hc1⟩ | ⟨hc2, hmem⟩)
    · exact Or.inl ⟨c.1, Finset.mem_range.mpr hc1, Prod.ext rfl hc2.symm⟩
    · exact Or.inr ⟨(c.1, c.2 - 1), hmem, Prod.ext rfl (by dsimp only; omega)⟩

@[simp]
theorem colLen_zero_prependFirstCol {c₁ : ℕ} {μ : YoungDiagram} (hc : μ.colLen 0 ≤ c₁) :
    (prependFirstCol c₁ μ hc).colLen 0 = c₁ := by
  refine le_antisymm (Nat.le_of_not_lt fun h ↦ ?_) (Nat.le_of_not_lt fun h ↦ ?_)
  · have := (mem_prependFirstCol hc).mp (YoungDiagram.mem_iff_lt_colLen.mpr h); omega
  · have := YoungDiagram.mem_iff_lt_colLen.mp
      ((mem_prependFirstCol hc).mpr (Or.inl ⟨rfl, by omega⟩))
    omega

@[simp]
theorem delFirstCol_prependFirstCol {c₁ : ℕ} {μ : YoungDiagram} (hc : μ.colLen 0 ≤ c₁) :
    delFirstCol (prependFirstCol c₁ μ hc) = μ := by
  ext ⟨i, j⟩
  change (i, j) ∈ delFirstCol (prependFirstCol c₁ μ hc) ↔ (i, j) ∈ μ
  rw [mem_delFirstCol, mem_prependFirstCol]; simp

@[simp]
theorem card_prependFirstCol {c₁ : ℕ} {μ : YoungDiagram} (hc : μ.colLen 0 ≤ c₁) :
    (prependFirstCol c₁ μ hc).card = c₁ + μ.card := by
  have h := card_delFirstCol_add_colLen (prependFirstCol c₁ μ hc)
  rw [delFirstCol_prependFirstCol, colLen_zero_prependFirstCol] at h; omega

theorem prependFirstCol_delFirstCol (μ : YoungDiagram) :
    prependFirstCol (μ.colLen 0) (delFirstCol μ)
      (by rw [colLen_delFirstCol]; exact colLen_one_le_zero μ) = μ := by
  ext ⟨i, j⟩
  change (i, j) ∈ prependFirstCol (μ.colLen 0) (delFirstCol μ) _ ↔ (i, j) ∈ μ
  rw [mem_prependFirstCol]
  by_cases hj : j = 0
  · subst hj; simp [YoungDiagram.mem_iff_lt_colLen]
  · have hpos : 0 < j := Nat.pos_of_ne_zero hj
    rw [mem_delFirstCol]
    simp only [hj, false_and, hpos, true_and, false_or, Nat.sub_add_cancel hpos]

theorem prependFirstCol_le_iff {c₁ c₁' : ℕ} {μ μ' : YoungDiagram}
    (hc : μ.colLen 0 ≤ c₁) (hc' : μ'.colLen 0 ≤ c₁') :
    prependFirstCol c₁ μ hc ≤ prependFirstCol c₁' μ' hc' ↔ c₁ ≤ c₁' ∧ μ ≤ μ' := by
  constructor
  · intro hle
    refine ⟨by simpa using YoungDiagram.colLen_le_of_le hle 0, fun ⟨i, j⟩ hij ↦ ?_⟩
    have hmem : (i, j + 1) ∈ prependFirstCol c₁ μ hc :=
      (mem_prependFirstCol hc).mpr (Or.inr ⟨Nat.succ_pos j, by simpa using hij⟩)
    have hm := (mem_prependFirstCol hc').mp (hle hmem)
    rcases hm with ⟨h0, _⟩ | ⟨_, hmem'⟩
    · simp at h0
    · simpa using hmem'
  · rintro ⟨hc1, hμ⟩ ⟨i, j⟩ hij
    rw [mem_prependFirstCol] at hij ⊢
    rcases hij with ⟨hj0, hi⟩ | ⟨hj0, hmem⟩
    · exact Or.inl ⟨hj0, hi.trans_le hc1⟩
    · exact Or.inr ⟨hj0, hμ hmem⟩

theorem isAddable_zero_rowLen (μ : YoungDiagram) : μ.IsAddable (0, μ.rowLen 0) := by
  rw [YoungDiagram.isAddable_iff_rowLen]
  exact ⟨rfl, fun _ h ↦ absurd h (Nat.zero_ne_add_one _).elim⟩

/-- Append one box at the end of row `0` of `μ` (the `B₂⁻` move on `γ₋`). -/
def addFirstRowBox (μ : YoungDiagram) : YoungDiagram := μ.addCell (0, μ.rowLen 0)

/-- Definitional expansion of `addFirstRowBox`. -/
theorem addFirstRowBox_def (μ : YoungDiagram) : addFirstRowBox μ = μ.addCell (0, μ.rowLen 0) := by
  rfl

@[simp]
theorem card_addFirstRowBox (μ : YoungDiagram) : (addFirstRowBox μ).card = μ.card + 1 :=
  (isAddable_zero_rowLen μ).card_addCell

theorem le_addFirstRowBox (μ : YoungDiagram) : μ ≤ addFirstRowBox μ :=
  YoungDiagram.le_addCell μ (0, μ.rowLen 0)

@[simp]
theorem colLen_zero_addFirstRowBox (μ : YoungDiagram) :
    (addFirstRowBox μ).colLen 0 = if 0 < μ.colLen 0 then μ.colLen 0 else 1 := by
  rw [addFirstRowBox_def, (isAddable_zero_rowLen μ).colLen_addCell 0]
  by_cases hpos : 0 < μ.colLen 0
  · have hr := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hpos)
    simp [hpos, Nat.ne_of_gt hr]
  · have hcol0 : μ.colLen 0 = 0 := Nat.eq_zero_of_not_pos hpos
    have hr : μ.rowLen 0 = 0 := by
      by_contra hne
      have := YoungDiagram.mem_iff_lt_colLen.mp
        (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne))
      omega
    simp [hcol0, hr]

theorem colLen_zero_addFirstRowBox_of_pos {μ : YoungDiagram} (h : 0 < μ.colLen 0) :
    (addFirstRowBox μ).colLen 0 = μ.colLen 0 := by simp [h]

end YoungColOps

/-! ### 2. Fundamental Invariant, Deepest Excluded Node, and RBD Layer Depth -/

section DeepestAndLayers

/-- Fundamental invariant `\eqref{simpEq}` (`L1749`):
`d + 2k + |γ₊ \ c₁| + |γ₋ \ c₁| + Δ = l`. -/
theorem simpEq {m n l d : ℕ} (hl : l ≤ m + n) (hd : d ≤ n) (γ : BrauerTriple m (n - d)) :
    (d : ℤ) + 2 * γ.k + (delFirstCol γ.pos).card + (delFirstCol γ.neg).card +
      excess (m + n - l) γ = l := by
  have hht := ht_add_delFirstCol_cards γ
  rw [excess_def]; omega

/-- Fundamental exclusion inequality `\eqref{simpImp}` (`L1685`):
`d + 2k + |γ₊ \ c₁| + |γ₋ \ c₁| < l`. -/
theorem simpImp {m n l d : ℕ} (hd : d ≤ n) {γ : BrauerTriple m (n - d)}
    (hγ : IsExcluded (m + n - l) γ) :
    d + 2 * γ.k + (delFirstCol γ.pos).card + (delFirstCol γ.neg).card < l := by
  have hht := ht_add_delFirstCol_cards γ
  rw [isExcluded_def] at hγ; omega

theorem depth_lt_of_isExcluded {m n l d : ℕ} (hd : d ≤ n) {γ : BrauerTriple m (n - d)}
    (hγ : IsExcluded (m + n - l) γ) : d < l := by
  have := simpImp hd hγ; omega

theorem two_mul_k_lt_sub_of_isExcluded {m n l d : ℕ} (hd : d ≤ n) {γ : BrauerTriple m (n - d)}
    (hγ : IsExcluded (m + n - l) γ) : 2 * γ.k < l - d := by
  have := simpImp hd hγ; omega

theorem ht_nodeAt_le (m L : ℕ) (x : NodeAt m L) : ht x ≤ L := by
  have := ht_le_sub_two_mul_k x; omega

/-- Remark 2 (`L1718`): any `BratteliEdge` from an excluded node `r` at level `L ≥ m` to an
admissible node `g` at level `L + 1` removes the bottom box of `c₁(g₊)`, so `r₊ = addFirstColBox g₊`
and `r₋ = g₋`. -/
theorem eq_addFirstColBox_of_bratteliEdge_isExcluded_isAdmissible {m L N : ℕ} (hL : m ≤ L)
    {r : NodeAt m L} {g : NodeAt m (L + 1)} (he : BratteliEdge m L r g)
    (hr : IsExcluded N r) (hg : IsAdmissible N g) :
    g.k = r.k + 1 ∧ r.neg = g.neg ∧ r.pos = addFirstColBox g.pos := by
  rw [bratteliEdge_iff_ge hL] at he
  rw [isExcluded_def, ht_def] at hr
  rw [isAdmissible_def, ht_def] at hg
  rcases he with ⟨_, hpos, hle, _⟩ | ⟨hk, hneg, hle, hcard⟩
  · have hc := YoungDiagram.colLen_le_of_le hle 0
    rw [← hpos] at hr; omega
  · have hc_le := colLen_add_box_le hle hcard
    have hc_gt : g.pos.colLen 0 < r.pos.colLen 0 := by rw [← hneg] at hr; omega
    have hmem : (g.pos.colLen 0, 0) ∈ r.pos := YoungDiagram.mem_iff_lt_colLen.mpr hc_gt
    have hnmem : (g.pos.colLen 0, 0) ∉ g.pos := by
      rw [YoungDiagram.mem_iff_lt_colLen]; exact lt_irrefl _
    have hsub : insert (g.pos.colLen 0, 0) g.pos.cells ⊆ r.pos.cells := by
      intro c hc; rcases Finset.mem_insert.mp hc with rfl | hc'
      · exact hmem
      · exact hle hc'
    have hcard_ins : (insert (g.pos.colLen 0, 0) g.pos.cells).card = r.pos.cells.card := by
      rw [Finset.card_insert_of_notMem hnmem]; exact hcard.symm
    have hcells := Finset.eq_of_subset_of_card_le hsub hcard_ins.ge
    refine ⟨hk, hneg.symm, ?_⟩
    rw [YoungDiagram.ext_iff, ← hcells, addFirstColBox_def,
      (isAddable_colLen_zero g.pos).cells_addCell_eq_insert]

/-- The unique deepest `N`-excluded triple `(0, [1^m], [1^{n - l + 1}])` at depth `d = l - 1`
(`\\eqref{deepestred}`). -/
def deepestRedTriple (m n l : ℕ) (_hl : 1 ≤ l) (_hn : l - 1 ≤ n) :
    BrauerTriple m (n - (l - 1)) where
  k := 0
  hk := Nat.zero_le _
  pos := YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones m)
  neg := YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (n - (l - 1)))
  card_pos := by rw [YoungDiagram.card_ofPartition]; simp
  card_neg := by rw [YoungDiagram.card_ofPartition]; simp

@[simp]
theorem deepestRedTriple_k (m n l : ℕ) (hl : 1 ≤ l) (hn : l - 1 ≤ n) :
    (deepestRedTriple m n l hl hn).k = 0 := by rfl

@[simp]
theorem deepestRedTriple_pos (m n l : ℕ) (hl : 1 ≤ l) (hn : l - 1 ≤ n) :
    (deepestRedTriple m n l hl hn).pos =
      YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones m) := by rfl

@[simp]
theorem deepestRedTriple_neg (m n l : ℕ) (hl : 1 ≤ l) (hn : l - 1 ≤ n) :
    (deepestRedTriple m n l hl hn).neg =
      YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (n - (l - 1))) := by rfl

@[simp]
theorem ht_deepestRedTriple (m n l : ℕ) (hl : 1 ≤ l) (hn : l - 1 ≤ n) :
    ht (deepestRedTriple m n l hl hn) = m + (n - (l - 1)) := by
  rw [ht_def, deepestRedTriple_pos, deepestRedTriple_neg,
    colLen_zero_ofPartition_ones, colLen_zero_ofPartition_ones]

theorem excess_deepestRedTriple {m n l : ℕ} (hl : 1 ≤ l) (hn : l - 1 ≤ n) (hlmn : l ≤ m + n) :
    excess (m + n - l) (deepestRedTriple m n l hl hn) = 1 := by
  rw [excess_def, ht_deepestRedTriple]; omega

theorem isExcluded_deepestRedTriple {m n l : ℕ} (hl : 1 ≤ l) (hn : l - 1 ≤ n)
    (hlmn : l ≤ m + n) :
    IsExcluded (m + n - l) (deepestRedTriple m n l hl hn) := by
  rw [isExcluded_iff_zero_lt_excess, excess_deepestRedTriple hl hn hlmn]; omega

/-- Proposition `depstruc` (`L1608–1618`, `\eqref{deepestred}`): `(0, [1^m], [1^{n - l + 1}])` is
the unique `N`-excluded triple at depth `d = l - 1`. -/
theorem eq_deepestRedTriple_of_isExcluded {m n l : ℕ} (hl : 1 ≤ l) (hn : l - 1 ≤ n)
    {γ : BrauerTriple m (n - (l - 1))} (hγ : IsExcluded (m + n - l) γ) :
    γ = deepestRedTriple m n l hl hn := by
  have hsimp := simpImp hn hγ
  have hk0 : γ.k = 0 := by omega
  ext1
  · exact hk0
  · rw [deepestRedTriple_pos]
    exact eq_ofPartition_ones_of_card_delFirstCol_eq_zero (by rw [γ.card_pos, hk0]; simp)
      (by omega)
  · rw [deepestRedTriple_neg]
    exact eq_ofPartition_ones_of_card_delFirstCol_eq_zero (by rw [γ.card_neg, hk0]; simp)
      (by omega)

/-- Proposition `depstruc` (`L1608–1618`, `\eqref{dmaxres}`): no `N`-excluded triple exists at
depth `d > l - 1`. -/
theorem not_isExcluded_of_depth_gt {m n l d : ℕ} (_hl : 1 ≤ l) (hd_gt : l - 1 < d) (hd : d ≤ n)
    (γ : BrauerTriple m (n - d)) : ¬ IsExcluded (m + n - l) γ := by
  intro hγ
  have := depth_lt_of_isExcluded hd hγ; omega

private theorem bratteliReach_of_edge_eq {m L L' : ℕ} (hL : L + 1 = L')
    {a : NodeAt m L} {b : NodeAt m L'}
    (h : BratteliEdge m L a (b.cast (by omega) (by omega))) : BratteliReach m a b := by
  subst hL; exact BratteliReach.tail (BratteliReach.refl a) (by simpa using h)

private theorem bratteliReach_depth_step {m n d₁ d₂ d₃ L₄ : ℕ} (hd₂ : d₂ = d₃)
    {hd1 : d₁ ≤ n} {hd2 : d₂ ≤ n} {hd3 : d₃ ≤ n}
    {a : BrauerTriple m (n - d₁)} {b : BrauerTriple m (n - d₂)} {c : NodeAt m L₄}
    (h1 : BratteliReach m (toNodeAtDepth m n d₁ hd1 a) (toNodeAtDepth m n d₂ hd2 b))
    (h2 : BratteliReach m (toNodeAtDepth m n d₃ hd3 (b.cast rfl (by rw [hd₂]))) c) :
    BratteliReach m (toNodeAtDepth m n d₁ hd1 a) c := by
  subst hd₂; rw [BrauerTriple.cast_rfl] at h2; exact bratteliReach_trans h1 h2

private theorem bratteliReach_depth_zero {m n d₀ d₁ : ℕ} (hd₁ : d₁ = 0)
    {hd₀ : d₀ ≤ n} {hd1 : d₁ ≤ n} {a : BrauerTriple m (n - d₀)}
    {g₀ : BrauerTriple m (n - d₁)}
    (h : BratteliReach m (toNodeAtDepth m n d₀ hd₀ a) (toNodeAtDepth m n d₁ hd1 g₀)) :
    BratteliReach m (toNodeAtDepth m n d₀ hd₀ a)
      (toNodeAtEnd m n (g₀.cast rfl (by rw [hd₁, Nat.sub_zero]))) := by
  subst hd₁; simpa [toNodeAtDepth_zero] using h

/-- Single `A⁻` Bratteli move from depth `d + 1` to depth `d`, removing the bottom box of
`c₁(γ₊)` and incrementing `k`. -/
def stepAMinus {m n d : ℕ} (hd1 : d + 1 ≤ n) (a : BrauerTriple m (n - (d + 1)))
    (hcol : a.pos.colLen 1 < a.pos.colLen 0) : BrauerTriple m (n - d) where
  k := a.k + 1
  hk := by
    have ha := a.hk
    have hpos : 0 < a.pos.card := Finset.card_pos.mpr
      ⟨(0, 0), YoungDiagram.mem_iff_lt_colLen.mpr (by omega)⟩
    have := a.card_pos; omega
  pos := delFirstColBox a.pos
  neg := a.neg
  card_pos := by have := card_delFirstColBox hcol; have := a.card_pos; omega
  card_neg := by have := a.hk; have := a.card_neg; omega

@[simp]
theorem stepAMinus_k {m n d : ℕ} (hd1 : d + 1 ≤ n) (a : BrauerTriple m (n - (d + 1)))
    (hcol : a.pos.colLen 1 < a.pos.colLen 0) : (stepAMinus hd1 a hcol).k = a.k + 1 := by rfl

@[simp]
theorem stepAMinus_pos {m n d : ℕ} (hd1 : d + 1 ≤ n) (a : BrauerTriple m (n - (d + 1)))
    (hcol : a.pos.colLen 1 < a.pos.colLen 0) :
    (stepAMinus hd1 a hcol).pos = delFirstColBox a.pos := by rfl

@[simp]
theorem stepAMinus_neg {m n d : ℕ} (hd1 : d + 1 ≤ n) (a : BrauerTriple m (n - (d + 1)))
    (hcol : a.pos.colLen 1 < a.pos.colLen 0) : (stepAMinus hd1 a hcol).neg = a.neg := by rfl

theorem bratteliReach_stepAMinus {m n d : ℕ} (hd1 : d + 1 ≤ n) (a : BrauerTriple m (n - (d + 1)))
    (hcol : a.pos.colLen 1 < a.pos.colLen 0) :
    BratteliReach m (toNodeAtDepth m n (d + 1) hd1 a)
      (toNodeAtDepth m n d (by omega) (stepAMinus hd1 a hcol)) := by
  refine bratteliReach_of_edge_eq (by omega) ?_
  rw [bratteliEdge_iff_ge (by omega)]; right
  refine ⟨by simp, by simp, ?_, ?_⟩
  · simpa [delFirstColBox_def] using YoungDiagram.erase_le a.pos (a.pos.colLen 0 - 1, 0)
  · simpa using (card_delFirstColBox hcol).symm

/-- Single `B₂⁻` Bratteli move from depth `d + 1` to depth `d`, adding a box at the end of row `0`
of `γ₋` and preserving `k`. -/
def stepB2Minus {m n d : ℕ} (hd1 : d + 1 ≤ n) (a : BrauerTriple m (n - (d + 1))) :
    BrauerTriple m (n - d) where
  k := a.k
  hk := by have := a.hk; omega
  pos := a.pos
  neg := addFirstRowBox a.neg
  card_pos := a.card_pos
  card_neg := by have := a.hk; have := a.card_neg; rw [card_addFirstRowBox]; omega

@[simp]
theorem stepB2Minus_k {m n d : ℕ} (hd1 : d + 1 ≤ n) (a : BrauerTriple m (n - (d + 1))) :
    (stepB2Minus hd1 a).k = a.k := by rfl

@[simp]
theorem stepB2Minus_pos {m n d : ℕ} (hd1 : d + 1 ≤ n) (a : BrauerTriple m (n - (d + 1))) :
    (stepB2Minus hd1 a).pos = a.pos := by rfl

@[simp]
theorem stepB2Minus_neg {m n d : ℕ} (hd1 : d + 1 ≤ n) (a : BrauerTriple m (n - (d + 1))) :
    (stepB2Minus hd1 a).neg = addFirstRowBox a.neg := by rfl

theorem bratteliReach_stepB2Minus {m n d : ℕ} (hd1 : d + 1 ≤ n) (a : BrauerTriple m (n - (d + 1))) :
    BratteliReach m (toNodeAtDepth m n (d + 1) hd1 a)
      (toNodeAtDepth m n d (by omega) (stepB2Minus hd1 a)) := by
  refine bratteliReach_of_edge_eq (by omega) ?_
  rw [bratteliEdge_iff_ge (by omega)]; left
  refine ⟨by simp, by simp, ?_, ?_⟩
  · simpa using le_addFirstRowBox a.neg
  · simp

/-- Iterating `t` `A⁻` moves from depth `d` to depth `d - t` when `a.pos.colLen 1 + t ≤
a.pos.colLen 0`. -/
theorem reach_iter_stepAMinus {m n : ℕ} :
    ∀ (t d : ℕ) (htd : t ≤ d) (hd : d ≤ n) (a : BrauerTriple m (n - d)),
      a.pos.colLen 1 + t ≤ a.pos.colLen 0 →
      ∃ b : BrauerTriple m (n - (d - t)),
        BratteliReach m (toNodeAtDepth m n d hd a) (toNodeAtDepth m n (d - t) (by omega) b) ∧
        b.k = a.k + t ∧ b.pos.colLen 0 = a.pos.colLen 0 - t ∧
        b.pos.colLen 1 = a.pos.colLen 1 ∧ delFirstCol b.pos = delFirstCol a.pos ∧ b.neg = a.neg
  | 0, d, _, hd, a, _ =>
    ⟨a.cast rfl (by simp), by simpa using BratteliReach.refl (toNodeAtDepth m n d hd a), by simp⟩
  | t + 1, d, htd, hd, a, hcol => by
    obtain ⟨b0, hr0, hk0, hc0, hc1, hdel0, hneg0⟩ :=
      reach_iter_stepAMinus t d (by omega) hd a (by omega)
    have hdt : d - t = (d - (t + 1)) + 1 := by omega
    let b0' : BrauerTriple m (n - ((d - (t + 1)) + 1)) := b0.cast rfl (by rw [hdt])
    have hcol0 : b0.pos.colLen 1 < b0.pos.colLen 0 := by omega
    have hcol' : b0'.pos.colLen 1 < b0'.pos.colLen 0 := by simpa [b0'] using hcol0
    refine ⟨stepAMinus (by omega) b0' hcol',
      bratteliReach_depth_step hdt hr0 (bratteliReach_stepAMinus (by omega) b0' hcol'),
      by simp [b0', hk0]; omega, ?_, ?_, ?_, by simpa [b0'] using hneg0⟩
    · simp only [stepAMinus_pos, b0', BrauerTriple.cast_pos]
      rw [colLen_delFirstColBox hcol0 0, ite_eq_left rfl]; omega
    · rw [← colLen_delFirstCol _ 0, stepAMinus_pos]
      simp only [b0', BrauerTriple.cast_pos]
      rw [delFirstCol_delFirstColBox hcol0, colLen_delFirstCol]; exact hc1
    · rw [stepAMinus_pos]; simp only [b0', BrauerTriple.cast_pos]
      rw [delFirstCol_delFirstColBox hcol0]; exact hdel0

/-- Iterating `q` `B₂⁻` moves from depth `d` to depth `d - q`. -/
theorem reach_iter_stepB2Minus {m n : ℕ} :
    ∀ (q d : ℕ) (hqd : q ≤ d) (hd : d ≤ n) (a : BrauerTriple m (n - d)),
      ∃ b : BrauerTriple m (n - (d - q)),
        BratteliReach m (toNodeAtDepth m n d hd a) (toNodeAtDepth m n (d - q) (by omega) b) ∧
        b.k = a.k ∧ b.pos = a.pos ∧
        b.neg.colLen 0 =
          if 0 < a.neg.colLen 0 then a.neg.colLen 0 else if q = 0 then 0 else 1
  | 0, d, _, hd, a =>
    ⟨a.cast rfl (by simp), by simpa using BratteliReach.refl (toNodeAtDepth m n d hd a),
      by simp, by simp, by simp only [BrauerTriple.cast_neg]; split_ifs <;> omega⟩
  | q + 1, d, hqd, hd, a => by
    obtain ⟨b0, hr0, hk0, hpos0, hcol0⟩ := reach_iter_stepB2Minus q d (by omega) hd a
    have hdt : d - q = (d - (q + 1)) + 1 := by omega
    let b0' : BrauerTriple m (n - ((d - (q + 1)) + 1)) := b0.cast rfl (by rw [hdt])
    refine ⟨stepB2Minus (by omega) b0',
      bratteliReach_depth_step hdt hr0 (bratteliReach_stepB2Minus (by omega) b0'),
      by simp [b0', hk0], by simp [b0', hpos0], ?_⟩
    simp only [stepB2Minus_neg, colLen_zero_addFirstRowBox, b0', BrauerTriple.cast_neg, hcol0]
    split_ifs <;> omega

private theorem colLen_zero_pos_of_card_pos {μ : YoungDiagram} (h : 0 < μ.card) :
    0 < μ.colLen 0 := by
  obtain ⟨c, hc⟩ := Finset.card_pos.mp h
  exact YoungDiagram.mem_iff_lt_colLen.mp (μ.up_left_mem c.1.zero_le c.2.zero_le hc)

private theorem deepestRed_reach_admissible {m n l : ℕ} (hl : 2 ≤ l) (hn : l - 1 ≤ n)
    (hm1 : 1 ≤ m) (hcase : l - 1 ≤ m ∨ l ≤ n ∨ 2 ≤ m) :
    ∃ g : NodeAt m (m + n), IsAdmissible (m + n - l) g ∧
      BratteliReach m (toNodeAtDepth m n (l - 1) hn (deepestRedTriple m n l (by omega) hn)) g := by
  let r := deepestRedTriple m n l (by omega) hn
  let t := min (l - 1) m
  have hcol : r.pos.colLen 1 + t ≤ r.pos.colLen 0 := by
    have := colLen_one_le_card_delFirstCol r.pos
    have h0 : (delFirstCol r.pos).card = 0 := by
      rw [card_delFirstCol, r.card_pos]
      simp only [r, deepestRedTriple_pos, colLen_zero_ofPartition_ones]
      omega
    have hc0 : r.pos.colLen 0 = m := by
      simp only [r, deepestRedTriple_pos, colLen_zero_ofPartition_ones]
    omega
  obtain ⟨b1, hr1, _, hpos1, _, _, hneg1⟩ :=
    reach_iter_stepAMinus t (l - 1) (min_le_left _ _) hn r hcol
  let q := l - 1 - t
  obtain ⟨g0, hr2, _, hpos2, hneg2⟩ := reach_iter_stepB2Minus q (l - 1 - t) le_rfl (by omega) b1
  let g := toNodeAtEnd m n (g0.cast rfl (by rw [show l - 1 - t - q = 0 by omega, Nat.sub_zero]))
  refine ⟨g, ?_, bratteliReach_trans hr1 (bratteliReach_depth_zero (by omega) hr2)⟩
  rw [isAdmissible_def, ht_def]
  have hrpos : r.pos.colLen 0 = m := by
    simp only [r, deepestRedTriple_pos, colLen_zero_ofPartition_ones]
  have hgpos : g.pos.colLen 0 = m - t := by simpa [g, hpos2, hrpos] using hpos1
  have hb1neg : b1.neg.colLen 0 = n - (l - 1) := by
    simp only [hneg1, r, deepestRedTriple_neg, colLen_zero_ofPartition_ones]
  have hgneg : g.neg.colLen 0 =
      if 0 < n - (l - 1) then n - (l - 1) else if q = 0 then 0 else 1 := by
    simpa [g, hb1neg] using hneg2
  rw [hgpos, hgneg]
  rcases hcase with hm_ge | hn_ge | hm2
  · have : t = l - 1 := min_eq_left hm_ge
    have : q = 0 := by omega
    split_ifs <;> omega
  · have hpos : 0 < n - (l - 1) := by omega
    rw [ite_eq_left hpos]; omega
  · by_cases hpos : 0 < n - (l - 1)
    · rw [ite_eq_left hpos]; omega
    · rw [ite_eq_right hpos]; split_ifs <;> omega

/-- Sharp characterization of when `(0, [1^m], [1^{n - l + 1}])` belongs to `RBD` for `2 ≤ l`
and `l - 1 ≤ n`. -/
theorem inRBD_deepestRedTriple_iff {m n l : ℕ} (hl : 2 ≤ l) (hn : l - 1 ≤ n) (hlmn : l ≤ m + n) :
    InRBD m n (m + n - l) (l - 1) (deepestRedTriple m n l (by omega) hn) ↔
      1 ≤ m ∧ (l - 1 ≤ m ∨ l ≤ n ∨ 2 ≤ m) := by
  rw [inRBD_def]
  constructor
  · rintro ⟨hd, hrbd⟩
    rw [inRBDAtLevel_def] at hrbd
    rcases hrbd with ⟨_, ⟨g, hg_adm, hreach⟩, _⟩
    have hk_le := excess_sub_le_k_sub_of_bratteliReach (m + n - l) hreach
    have hex_r := excess_deepestRedTriple (by omega : 1 ≤ l) hn hlmn
    have hex_g : excess (m + n - l) g ≤ 0 := (isAdmissible_iff_excess_le_zero _ _).mp hg_adm
    rw [excess_toNodeAtDepth] at hk_le
    simp only [toNodeAtDepth_k, deepestRedTriple_k] at hk_le
    have hm1 : 1 ≤ m := by have := g.hk; omega
    refine ⟨hm1, ?_⟩
    by_cases hn_ge : l ≤ n
    · exact Or.inr (Or.inl hn_ge)
    · by_cases hm_ge : l - 1 ≤ m
      · exact Or.inl hm_ge
      · right; right
        have hgk_le : g.k ≤ m := g.hk.trans (by simp)
        have hneg_card : 1 ≤ g.neg.card := by
          rw [g.card_neg]; simp only [Nat.add_sub_cancel_left]; omega
        have hcol1 := colLen_zero_pos_of_card_pos hneg_card
        rw [isAdmissible_def, ht_def] at hg_adm
        omega
  · rintro ⟨hm1, hcase⟩
    refine ⟨hn, ?_⟩
    rw [inRBDAtLevel_def]
    refine ⟨by omega, deepestRed_reach_admissible hl hn hm1 hcase,
      Or.inl (by simpa using isExcluded_deepestRedTriple (by omega) hn hlmn)⟩

theorem inRBD_deepestRedTriple {m n l : ℕ} (hl : 2 ≤ l) (hn : l - 1 ≤ n) (hlmn : l ≤ m + n)
    (hm1 : 1 ≤ m) (hcase : l - 1 ≤ m ∨ l ≤ n ∨ 2 ≤ m) :
    InRBD m n (m + n - l) (l - 1) (deepestRedTriple m n l (by omega) hn) :=
  (inRBD_deepestRedTriple_iff hl hn hlmn).mpr ⟨hm1, hcase⟩

theorem inRBD_deepestRedTriple_of_le_min {m n l : ℕ} (hl : 2 ≤ l) (hm : l - 1 ≤ m)
    (hn : l - 1 ≤ n) :
    InRBD m n (m + n - l) (l - 1) (deepestRedTriple m n l (by omega) hn) :=
  inRBD_deepestRedTriple hl hn (by omega) (by omega) (Or.inl hm)

/-- Observation `ObsdepRBDB` (`L1622–1623`, upper bound): every node in `RBD` has depth
`d ≤ l - 1`. -/
theorem depth_le_sub_one_of_inRBD {m n l d : ℕ} {γ : BrauerTriple m (n - d)} (_hl : 1 ≤ l)
    (hγ : InRBD m n (m + n - l) d γ) : d ≤ l - 1 := by
  rw [inRBD_def] at hγ
  rcases hγ with ⟨hd, hrbd⟩
  rw [inRBDAtLevel_def] at hrbd
  rcases hrbd with ⟨_, _, hx | ⟨L', hL', r, hr, _⟩⟩
  · have := depth_lt_of_isExcluded hd (by simpa using hx); omega
  · have := ht_nodeAt_le m L' r; rw [isExcluded_def] at hr; omega

/-- Observation `ObsdepRBDB` (`l = 1`): for `N = m + n - 1`, the `RBD` is empty. -/
theorem not_inRBD_of_l_eq_one {m n d : ℕ} (γ : BrauerTriple m (n - d)) :
    ¬ InRBD m n (m + n - 1) d γ := by
  rw [inRBD_def]
  rintro ⟨hd, hrbd⟩
  rw [inRBDAtLevel_def] at hrbd
  rcases hrbd with ⟨_, ⟨g, hg, hreach⟩, hx | ⟨L', hL', r, hr, _⟩⟩
  · have hex : IsExcluded (m + n - 1) γ := by simpa using hx
    have hd0 : d = 0 := by have := depth_lt_of_isExcluded hd hex; omega
    subst hd0
    have heq := bratteliReach_eq_of_eq (by simpa using hreach : BratteliReach m _ g)
    rw [isExcluded_def] at hex; rw [isAdmissible_def] at hg
    have hht : ht g = ht γ := by rw [← heq]; simp
    omega
  · have := ht_nodeAt_le m L' r; rw [isExcluded_def] at hr; omega

private theorem exists_intermediate_of_bratteliReach {m : ℕ} :
    ∀ {L₁ L₂ : ℕ} {a : NodeAt m L₁} {b : NodeAt m L₂},
      BratteliReach m a b → ∀ L : ℕ, L₁ ≤ L → L ≤ L₂ →
      ∃ y : NodeAt m L, BratteliReach m a y ∧ BratteliReach m y b
  | L₁, _, a, _, .refl _, L, h1, h2 => by
    have hL : L = L₁ := by omega
    subst hL; exact ⟨a, BratteliReach.refl _, BratteliReach.refl _⟩
  | L₁, L₃ + 1, a, c, @BratteliReach.tail _ _ _ _ b _ hab hbc, L, h1, h2 => by
    by_cases htop : L = L₃ + 1
    · subst htop; exact ⟨c, BratteliReach.tail hab hbc, BratteliReach.refl _⟩
    · obtain ⟨y, hay, hyb⟩ := exists_intermediate_of_bratteliReach hab L h1 (by omega)
      exact ⟨y, hay, BratteliReach.tail hyb hbc⟩

/-- Observation `ObsdepRBDB` (`L1622–1623`, inhabitation): for `2 ≤ l` and `l - 1 ≤ min m n`,
every depth `0 ≤ d ≤ l - 1` is inhabited in the `RBD`. -/
theorem exists_inRBD_of_le {m n l d : ℕ} (hl : 2 ≤ l) (hn : l - 1 ≤ n) (hlmn : l ≤ m + n)
    (hm1 : 1 ≤ m) (hcase : l - 1 ≤ m ∨ l ≤ n ∨ 2 ≤ m) (hd : d ≤ l - 1) :
    ∃ γ : BrauerTriple m (n - d), InRBD m n (m + n - l) d γ := by
  rcases Nat.eq_or_lt_of_le hd with rfl | hlt
  · exact ⟨deepestRedTriple m n l (by omega) hn, inRBD_deepestRedTriple hl hn hlmn hm1 hcase⟩
  · obtain ⟨g, hg, hreach⟩ := deepestRed_reach_admissible hl hn hm1 hcase
    have hdn : d ≤ n := hd.trans hn
    obtain ⟨y, hry, hyg⟩ :=
      exists_intermediate_of_bratteliReach hreach (m + n - d) (by omega) (by omega)
    refine ⟨ofNodeAtDepth m n d hdn y, (inRBD_def _ _ _ _ _).mpr ⟨hdn, ?_⟩⟩
    rw [inRBDAtLevel_def]
    refine ⟨by omega, ⟨g, hg, by simpa using hyg⟩, Or.inr ⟨m + n - (l - 1), by omega,
      toNodeAtDepth m n (l - 1) hn (deepestRedTriple m n l (by omega) hn),
      by simpa using isExcluded_deepestRedTriple (by omega) hn hlmn, by simpa using hry⟩⟩

theorem exists_inRBD_of_le_min {m n l d : ℕ} (hl : 2 ≤ l) (hm : l - 1 ≤ m) (hn : l - 1 ≤ n)
    (hd : d ≤ l - 1) : ∃ γ : BrauerTriple m (n - d), InRBD m n (m + n - l) d γ :=
  exists_inRBD_of_le hl hn (by omega) (by omega) (Or.inl hm) hd

/-- Depth-`0` nodes in the RBD are all admissible (green) (`L1606`). -/
theorem isAdmissible_of_inRBD_zero {m n N : ℕ} {γ : BrauerTriple m (n - 0)}
    (hγ : InRBD m n N 0 γ) : IsAdmissible N γ := by
  rw [inRBD_def] at hγ; rcases hγ with ⟨hd, hrbd⟩; rw [inRBDAtLevel_def] at hrbd
  rcases hrbd with ⟨_, ⟨g, hg, hreach⟩, _⟩
  have heq := bratteliReach_eq_of_eq (by simpa using hreach : BratteliReach m _ g)
  rw [isAdmissible_def] at hg ⊢
  have hht : ht γ = ht g := by rw [← heq]; simp
  omega

/-- Every depth-`0` node in the RBD has an excluded (red) ancestor at strictly smaller level
(`L1606`). -/
theorem exists_red_above_of_inRBD_zero {m n N : ℕ} {γ : BrauerTriple m (n - 0)}
    (hγ : InRBD m n N 0 γ) :
    ∃ L' : ℕ, L' < m + n ∧ ∃ r : NodeAt m L',
      IsExcluded N r ∧ BratteliReach m r (toNodeAtDepth m n 0 (Nat.zero_le n) γ) := by
  have hadm := isAdmissible_of_inRBD_zero hγ
  rw [inRBD_def] at hγ; rcases hγ with ⟨hd, hrbd⟩; rw [inRBDAtLevel_def] at hrbd
  rcases hrbd with ⟨_, _, hx | ⟨L', hL', r, hr, hreach⟩⟩
  · exact absurd (by simpa using hx : IsExcluded N γ)
      ((not_isExcluded_iff_isAdmissible N γ).mpr hadm)
  · exact ⟨L', by simpa using hL', r, hr, by simpa using hreach⟩

end DeepestAndLayers

/-! ### 3. Bounds on the Excess Height (`\eqref{UPD}`, Proposition `bndexcess`) -/

section ExcessBounds

theorem excess_le_sub {m n l d : ℕ} (_hd : d ≤ n) (γ : BrauerTriple m (n - d)) :
    excess (m + n - l) γ ≤ (l : ℤ) - d := by
  have := ht_le_sub_two_mul_k γ; rw [excess_def]; omega

theorem excess_le_depth_of_reach_admissible {m n d N : ℕ} (hd : d ≤ n) {γ : BrauerTriple m (n - d)}
    {g : NodeAt m (m + n)} (hg : IsAdmissible N g)
    (hreach : BratteliReach m (toNodeAtDepth m n d hd γ) g) : excess N γ ≤ d := by
  have h1 := excess_sub_le_steps_of_bratteliReach N hreach
  have h2 := (isAdmissible_iff_excess_le_zero N g).mp hg
  rw [excess_toNodeAtDepth] at h1; omega

/-- Proposition `bndexcess` (`L1735–1767`, `\eqref{UPD}`): every node `γ` at depth `d` in the RBD
satisfies `excess (m + n - l) γ ≤ min (l - d) d`. -/
theorem excess_le_min_of_inRBD {m n l d : ℕ} {γ : BrauerTriple m (n - d)}
    (hγ : InRBD m n (m + n - l) d γ) :
    excess (m + n - l) γ ≤ min ((l : ℤ) - d) d := by
  rw [inRBD_def] at hγ; rcases hγ with ⟨hd, hrbd⟩; rw [inRBDAtLevel_def] at hrbd
  rcases hrbd with ⟨_, ⟨g, hg, hreach⟩, _⟩
  exact le_min (excess_le_sub hd γ) (excess_le_depth_of_reach_admissible hd hg hreach)

end ExcessBounds

/-! ### 4. `(m, n)`-Stability of the RBD (`L1786–1840`, Proposition `mnstab`) -/

section Stability

theorem pos_le_of_bratteliReach {m L₁ L₂ : ℕ} (hm : m ≤ L₁) {a : NodeAt m L₁} {b : NodeAt m L₂}
    (h : BratteliReach m a b) : b.pos ≤ a.pos := by
  induction h with
  | refl => exact le_rfl
  | tail h' he ih =>
    rw [bratteliEdge_iff_ge (hm.trans (bratteliReach_le h'))] at he
    rcases he with ⟨_, hpos, _, _⟩ | ⟨_, _, hle_pos, _⟩
    · exact hpos.symm ▸ ih
    · exact hle_pos.trans ih

theorem k_add_le_of_bratteliReach {m L₁ L₂ : ℕ} {a : NodeAt m L₁} {b : NodeAt m L₂}
    (h : BratteliReach m a b) : b.k + L₁ ≤ a.k + L₂ := by
  induction h with
  | refl => exact le_rfl
  | tail h' he ih =>
    rw [bratteliEdge_def] at he
    split_ifs at he
    · rcases he with ⟨hk, _⟩; omega
    · rcases he with ⟨hk, _⟩ | ⟨hk, _⟩ <;> omega

theorem card_delFirstCol_neg_add_k_le_of_bratteliReach {m L₁ L₂ : ℕ} (hm : m ≤ L₁)
    {a : NodeAt m L₁} {b : NodeAt m L₂} (h : BratteliReach m a b) :
    (delFirstCol b.neg).card + b.k + L₁ ≤ (delFirstCol a.neg).card + a.k + L₂ := by
  induction h with
  | refl => exact le_rfl
  | @tail _ _ b' c' h' he ih =>
    rw [bratteliEdge_iff_ge (hm.trans (bratteliReach_le h'))] at he
    rcases he with ⟨hk, _, hneg, hcard⟩ | ⟨hk, hneg, _, _⟩
    · have hc_le := YoungDiagram.colLen_le_of_le hneg 0
      have hcb := card_delFirstCol_add_colLen b'.neg
      have hcc := card_delFirstCol_add_colLen c'.neg
      omega
    · rw [hneg]; omega

private theorem inRBD_ancestors_and_bounds {m n l d : ℕ} (_hl : 2 ≤ l) (_hm : 2 * l - 3 ≤ m)
    (_hn : 2 * l - 3 ≤ n) {γ : BrauerTriple m (n - d)} (hγ : InRBD m n (m + n - l) d γ) :
    γ.k + 2 * (delFirstCol γ.pos).card ≤ 2 * l - 3 ∧
      d + γ.k + 2 * (delFirstCol γ.neg).card ≤ 2 * l - 3 := by
  rw [inRBD_def] at hγ; rcases hγ with ⟨hd, hrbd⟩; rw [inRBDAtLevel_def] at hrbd
  rcases hrbd with ⟨_, ⟨g, hg, hreach_g⟩, hx | ⟨L', hL', r, hr, hreach_r⟩⟩
  · have hex : IsExcluded (m + n - l) γ := by simpa using hx
    have hsimp := simpImp hd hex
    have hr_k := excess_sub_le_k_sub_of_bratteliReach (m + n - l) hreach_g
    have hex_r := (isExcluded_iff_zero_lt_excess _ _).mp hex
    have hex_g := (isAdmissible_iff_excess_le_zero _ _).mp hg
    have hkg := k_add_le_of_bratteliReach hreach_g
    rw [excess_toNodeAtDepth] at hr_k
    simp only [toNodeAtDepth_k] at hr_k hkg
    have hd1 : 1 ≤ d := by
      by_contra hd0
      have : d = 0 := by omega
      subst this
      have heq := bratteliReach_eq_of_eq (by simpa using hreach_g : BratteliReach m _ g)
      rw [← heq] at hg
      exact (not_isExcluded_iff_isAdmissible _ _).mpr (by simpa using hg) hex
    omega
  · have hmL' : m ≤ L' := by have := ht_nodeAt_le m L' r; rw [isExcluded_def] at hr; omega
    have hL'le : L' ≤ m + n := by have := bratteliReach_le hreach_r; omega
    obtain ⟨d', hd'n, hL'eq⟩ : ∃ d' ≤ n, L' = m + n - d' := ⟨m + n - L', by omega, by omega⟩
    subst hL'eq
    let rT := ofNodeAtDepth m n d' hd'n r
    have hrt : toNodeAtDepth m n d' hd'n rT = r := toNodeAtDepth_ofNodeAtDepth hd'n r
    have hr_ex : IsExcluded (m + n - l) rT := by
      rw [← isExcluded_toNodeAtDepth m n d' (m + n - l) hd'n, hrt]; exact hr
    have hsimp := simpImp hd'n hr_ex
    have hpos_le := pos_le_of_bratteliReach hmL' hreach_r
    have hdel_pos : (delFirstCol γ.pos).card ≤ (delFirstCol rT.pos).card := by
      dsimp only [rT]; rw [← toNodeAtDepth_pos m n d hd γ, ofNodeAtDepth_pos]
      exact Finset.card_le_card (delFirstCol_mono hpos_le)
    have hkr := k_add_le_of_bratteliReach hreach_r
    have hk_neg := card_delFirstCol_neg_add_k_le_of_bratteliReach hmL' hreach_r
    have hkg := k_add_le_of_bratteliReach hreach_g
    have hrk_gk := excess_sub_le_k_sub_of_bratteliReach (m + n - l)
      (bratteliReach_trans hreach_r hreach_g)
    have hex_r := (isExcluded_iff_zero_lt_excess _ _).mp hr
    have hex_g := (isAdmissible_iff_excess_le_zero _ _).mp hg
    have hrk_eq : rT.k = r.k := ofNodeAtDepth_k m n d' hd'n r
    have hrneg_eq : rT.neg = r.neg := ofNodeAtDepth_neg m n d' hd'n r
    rw [hrk_eq, hrneg_eq] at hsimp
    simp only [toNodeAtDepth_k, toNodeAtDepth_neg] at hkr hk_neg hkg hrk_gk
    omega

theorem inRBD_pos_bound {m n l d : ℕ} (hl : 2 ≤ l) (hm : 2 * l - 3 ≤ m) (hn : 2 * l - 3 ≤ n)
    {γ : BrauerTriple m (n - d)} (hγ : InRBD m n (m + n - l) d γ) :
    γ.k + 2 * (delFirstCol γ.pos).card ≤ 2 * l - 3 :=
  (inRBD_ancestors_and_bounds hl hm hn hγ).1

theorem inRBD_neg_bound {m n l d : ℕ} (hl : 2 ≤ l) (hm : 2 * l - 3 ≤ m) (hn : 2 * l - 3 ≤ n)
    {γ : BrauerTriple m (n - d)} (hγ : InRBD m n (m + n - l) d γ) :
    d + γ.k + 2 * (delFirstCol γ.neg).card ≤ 2 * l - 3 :=
  (inRBD_ancestors_and_bounds hl hm hn hγ).2

theorem inRBD_pos_bound_colLen1 {m n l d : ℕ} (hl : 2 ≤ l) (hm : 2 * l - 3 ≤ m)
    (hn : 2 * l - 3 ≤ n) {γ : BrauerTriple m (n - d)} (hγ : InRBD m n (m + n - l) d γ)
    {m' : ℕ} (hm' : 2 * l - 3 ≤ m') :
    γ.k + (delFirstCol γ.pos).card + (delFirstCol γ.pos).colLen 0 ≤ m' := by
  have h1 := inRBD_pos_bound hl hm hn hγ
  have h2 : (delFirstCol γ.pos).colLen 0 ≤ (delFirstCol γ.pos).card := by
    rw [colLen_delFirstCol]; exact colLen_one_le_card_delFirstCol γ.pos
  omega

theorem inRBD_neg_bound_colLen1 {m n l d : ℕ} (hl : 2 ≤ l) (hm : 2 * l - 3 ≤ m)
    (hn : 2 * l - 3 ≤ n) {γ : BrauerTriple m (n - d)} (hγ : InRBD m n (m + n - l) d γ)
    {n' : ℕ} (hn' : 2 * l - 3 ≤ n') :
    d + γ.k + (delFirstCol γ.neg).card + (delFirstCol γ.neg).colLen 0 ≤ n' := by
  have h1 := inRBD_neg_bound hl hm hn hγ
  have h2 : (delFirstCol γ.neg).colLen 0 ≤ (delFirstCol γ.neg).card := by
    rw [colLen_delFirstCol]; exact colLen_one_le_card_delFirstCol γ.neg
  omega

/-- Shift a `BrauerTriple m (n - d)` to `BrauerTriple m' (n' - d)` preserving `k`, `γ₊ \ c₁`, and
`γ₋ \ c₁`. -/
def shiftTriple {m n d : ℕ} (m' n' : ℕ) (γ : BrauerTriple m (n - d))
    (hpos : γ.k + (delFirstCol γ.pos).card + (delFirstCol γ.pos).colLen 0 ≤ m')
    (hneg : d + γ.k + (delFirstCol γ.neg).card + (delFirstCol γ.neg).colLen 0 ≤ n') :
    BrauerTriple m' (n' - d) where
  k := γ.k
  hk := by omega
  pos := prependFirstCol (m' - γ.k - (delFirstCol γ.pos).card) (delFirstCol γ.pos) (by omega)
  neg := prependFirstCol (n' - d - γ.k - (delFirstCol γ.neg).card) (delFirstCol γ.neg) (by omega)
  card_pos := by rw [card_prependFirstCol]; omega
  card_neg := by rw [card_prependFirstCol]; omega

private theorem shiftTriple_pos_eq {m n d : ℕ} (m' n' : ℕ) (γ : BrauerTriple m (n - d))
    (hpos : γ.k + (delFirstCol γ.pos).card + (delFirstCol γ.pos).colLen 0 ≤ m')
    (hneg : d + γ.k + (delFirstCol γ.neg).card + (delFirstCol γ.neg).colLen 0 ≤ n') :
    (shiftTriple m' n' γ hpos hneg).pos =
      prependFirstCol (m' - γ.k - (delFirstCol γ.pos).card) (delFirstCol γ.pos) (by omega) := rfl

private theorem shiftTriple_neg_eq {m n d : ℕ} (m' n' : ℕ) (γ : BrauerTriple m (n - d))
    (hpos : γ.k + (delFirstCol γ.pos).card + (delFirstCol γ.pos).colLen 0 ≤ m')
    (hneg : d + γ.k + (delFirstCol γ.neg).card + (delFirstCol γ.neg).colLen 0 ≤ n') :
    (shiftTriple m' n' γ hpos hneg).neg =
      prependFirstCol (n' - d - γ.k - (delFirstCol γ.neg).card) (delFirstCol γ.neg) (by omega) :=
  rfl

@[simp]
theorem shiftTriple_k {m n d : ℕ} (m' n' : ℕ) (γ : BrauerTriple m (n - d))
    (hpos : γ.k + (delFirstCol γ.pos).card + (delFirstCol γ.pos).colLen 0 ≤ m')
    (hneg : d + γ.k + (delFirstCol γ.neg).card + (delFirstCol γ.neg).colLen 0 ≤ n') :
    (shiftTriple m' n' γ hpos hneg).k = γ.k := by rfl

@[simp]
theorem delFirstCol_shiftTriple_pos {m n d : ℕ} (m' n' : ℕ) (γ : BrauerTriple m (n - d))
    (hpos : γ.k + (delFirstCol γ.pos).card + (delFirstCol γ.pos).colLen 0 ≤ m')
    (hneg : d + γ.k + (delFirstCol γ.neg).card + (delFirstCol γ.neg).colLen 0 ≤ n') :
    delFirstCol (shiftTriple m' n' γ hpos hneg).pos = delFirstCol γ.pos := by
  rw [shiftTriple_pos_eq, delFirstCol_prependFirstCol]

@[simp]
theorem delFirstCol_shiftTriple_neg {m n d : ℕ} (m' n' : ℕ) (γ : BrauerTriple m (n - d))
    (hpos : γ.k + (delFirstCol γ.pos).card + (delFirstCol γ.pos).colLen 0 ≤ m')
    (hneg : d + γ.k + (delFirstCol γ.neg).card + (delFirstCol γ.neg).colLen 0 ≤ n') :
    delFirstCol (shiftTriple m' n' γ hpos hneg).neg = delFirstCol γ.neg := by
  rw [shiftTriple_neg_eq, delFirstCol_prependFirstCol]

@[simp]
theorem colLen_zero_shiftTriple_pos {m n d : ℕ} (m' n' : ℕ) (γ : BrauerTriple m (n - d))
    (hpos : γ.k + (delFirstCol γ.pos).card + (delFirstCol γ.pos).colLen 0 ≤ m')
    (hneg : d + γ.k + (delFirstCol γ.neg).card + (delFirstCol γ.neg).colLen 0 ≤ n') :
    (shiftTriple m' n' γ hpos hneg).pos.colLen 0 = m' - γ.k - (delFirstCol γ.pos).card := by
  rw [shiftTriple_pos_eq, colLen_zero_prependFirstCol]

@[simp]
theorem colLen_zero_shiftTriple_neg {m n d : ℕ} (m' n' : ℕ) (γ : BrauerTriple m (n - d))
    (hpos : γ.k + (delFirstCol γ.pos).card + (delFirstCol γ.pos).colLen 0 ≤ m')
    (hneg : d + γ.k + (delFirstCol γ.neg).card + (delFirstCol γ.neg).colLen 0 ≤ n') :
    (shiftTriple m' n' γ hpos hneg).neg.colLen 0 = n' - d - γ.k - (delFirstCol γ.neg).card := by
  rw [shiftTriple_neg_eq, colLen_zero_prependFirstCol]

theorem excess_shiftTriple {m n l d : ℕ} (m' n' : ℕ) (hl : l ≤ m + n) (hl' : l ≤ m' + n')
    (hd : d ≤ n) (hd' : d ≤ n') (γ : BrauerTriple m (n - d))
    (hpos : γ.k + (delFirstCol γ.pos).card + (delFirstCol γ.pos).colLen 0 ≤ m')
    (hneg : d + γ.k + (delFirstCol γ.neg).card + (delFirstCol γ.neg).colLen 0 ≤ n') :
    excess (m' + n' - l) (shiftTriple m' n' γ hpos hneg) = excess (m + n - l) γ := by
  have h1 := simpEq hl hd γ
  have h2 := simpEq hl' hd' (shiftTriple m' n' γ hpos hneg)
  simp only [shiftTriple_k, delFirstCol_shiftTriple_pos, delFirstCol_shiftTriple_neg] at h2
  omega

private theorem shiftTriple_inv {m n d : ℕ} (m' n' : ℕ) (γ : BrauerTriple m (n - d))
    (hpos : γ.k + (delFirstCol γ.pos).card + (delFirstCol γ.pos).colLen 0 ≤ m')
    (hneg : d + γ.k + (delFirstCol γ.neg).card + (delFirstCol γ.neg).colLen 0 ≤ n')
    (hpos' : (shiftTriple m' n' γ hpos hneg).k +
      (delFirstCol (shiftTriple m' n' γ hpos hneg).pos).card +
      (delFirstCol (shiftTriple m' n' γ hpos hneg).pos).colLen 0 ≤ m)
    (hneg' : d + (shiftTriple m' n' γ hpos hneg).k +
      (delFirstCol (shiftTriple m' n' γ hpos hneg).neg).card +
      (delFirstCol (shiftTriple m' n' γ hpos hneg).neg).colLen 0 ≤ n) :
    shiftTriple m n (shiftTriple m' n' γ hpos hneg) hpos' hneg' = γ := by
  ext1
  · simp
  · have hcp := card_delFirstCol_add_colLen γ.pos; have hcard := γ.card_pos
    have hc : m - γ.k - (delFirstCol γ.pos).card = γ.pos.colLen 0 := by omega
    rw [shiftTriple_pos_eq]; simp only [shiftTriple_k, delFirstCol_shiftTriple_pos, hc]
    exact prependFirstCol_delFirstCol γ.pos
  · have hcn := card_delFirstCol_add_colLen γ.neg; have hcard := γ.card_neg
    have hc : n - d - γ.k - (delFirstCol γ.neg).card = γ.neg.colLen 0 := by omega
    rw [shiftTriple_neg_eq]; simp only [shiftTriple_k, delFirstCol_shiftTriple_neg, hc]
    exact prependFirstCol_delFirstCol γ.neg

private theorem shiftTriple_edge {m n m' n' d : ℕ} (hd1 : d + 1 ≤ n) (hd1' : d + 1 ≤ n')
    {a : BrauerTriple m (n - (d + 1))} {b : BrauerTriple m (n - d)}
    (hpos_a : a.k + (delFirstCol a.pos).card + (delFirstCol a.pos).colLen 0 ≤ m')
    (hneg_a : d + 1 + a.k + (delFirstCol a.neg).card + (delFirstCol a.neg).colLen 0 ≤ n')
    (hpos_b : b.k + (delFirstCol b.pos).card + (delFirstCol b.pos).colLen 0 ≤ m')
    (hneg_b : d + b.k + (delFirstCol b.neg).card + (delFirstCol b.neg).colLen 0 ≤ n')
    (he : BratteliEdge m (m + n - (d + 1)) (toNodeAtDepth m n (d + 1) hd1 a)
      ((toNodeAtDepth m n d (by omega) b).cast (by omega) (by omega))) :
    BratteliEdge m' (m' + n' - (d + 1))
      (toNodeAtDepth m' n' (d + 1) hd1' (shiftTriple m' n' a hpos_a hneg_a))
      ((toNodeAtDepth m' n' d (by omega) (shiftTriple m' n' b hpos_b hneg_b)).cast
        (by omega) (by omega)) := by
  rw [bratteliEdge_iff_ge (by omega)] at he ⊢
  simp only [BrauerTriple.cast_k, BrauerTriple.cast_pos, BrauerTriple.cast_neg,
    toNodeAtDepth_k, toNodeAtDepth_pos, toNodeAtDepth_neg] at he ⊢
  rcases he with ⟨hk, hpos, hle, hcard⟩ | ⟨hk, hneg, hle, hcard⟩
  · left
    have hpa : (shiftTriple m' n' a hpos_a hneg_a).pos =
        prependFirstCol (m' - b.k - (delFirstCol b.pos).card) (delFirstCol b.pos) (by omega) := by
      rw [shiftTriple_pos_eq]; simp [hk, hpos]
    refine ⟨by simp [hk], by rw [hpa, shiftTriple_pos_eq], ?_, ?_⟩
    · rw [shiftTriple_neg_eq, shiftTriple_neg_eq, prependFirstCol_le_iff]
      have ha1 := card_delFirstCol_add_colLen a.neg
      have hb1 := card_delFirstCol_add_colLen b.neg
      have hca := a.card_neg; have hcb := b.card_neg
      have hc_le := YoungDiagram.colLen_le_of_le hle 0
      exact ⟨by omega, delFirstCol_mono hle⟩
    · simp only [shiftTriple_neg_eq, card_prependFirstCol]; omega
  · right
    have hnb : (shiftTriple m' n' b hpos_b hneg_b).neg =
        prependFirstCol (n' - (d + 1) - a.k - (delFirstCol a.neg).card)
          (delFirstCol a.neg) (by omega) := by
      rw [shiftTriple_neg_eq]; simp only [hk, hneg]; congr 1; omega
    refine ⟨by simp [hk], by rw [hnb, shiftTriple_neg_eq], ?_, ?_⟩
    · rw [shiftTriple_pos_eq, shiftTriple_pos_eq, prependFirstCol_le_iff]
      have ha1 := card_delFirstCol_add_colLen a.pos
      have hb1 := card_delFirstCol_add_colLen b.pos
      have hca := a.card_pos; have hcb := b.card_pos
      have hc_le := YoungDiagram.colLen_le_of_le hle 0
      exact ⟨by omega, delFirstCol_mono hle⟩
    · simp only [shiftTriple_pos_eq, card_prependFirstCol]; omega

private theorem inRBD_of_between {m n N d₁ d₂ d₃ : ℕ} (hd₁ : d₁ ≤ n) (hd₂ : d₂ ≤ n)
    (hd₃ : d₃ ≤ n) {a : BrauerTriple m (n - d₁)} {b : BrauerTriple m (n - d₂)}
    {c : BrauerTriple m (n - d₃)} (ha : InRBD m n N d₁ a) (hc : InRBD m n N d₃ c)
    (h1 : BratteliReach m (toNodeAtDepth m n d₁ hd₁ a) (toNodeAtDepth m n d₂ hd₂ b))
    (h2 : BratteliReach m (toNodeAtDepth m n d₂ hd₂ b) (toNodeAtDepth m n d₃ hd₃ c)) :
    InRBD m n N d₂ b := by
  refine (inRBD_def _ _ _ _ _).mpr ⟨hd₂, ?_⟩
  rw [inRBD_def] at ha hc; rcases ha with ⟨_, ha_rbd⟩; rcases hc with ⟨_, hc_rbd⟩
  rw [inRBDAtLevel_def] at ha_rbd hc_rbd ⊢
  rcases hc_rbd with ⟨_, ⟨g, hg, hcg⟩, _⟩
  refine ⟨by omega, ⟨g, hg, bratteliReach_trans h2 hcg⟩, ?_⟩
  rcases ha_rbd with ⟨_, _, hax | ⟨La, hLa, ra, hra, hra_reach⟩⟩
  · by_cases heq : d₁ = d₂
    · subst heq; exact Or.inl (by simpa [bratteliReach_eq_of_eq h1] using hax)
    · have hle := bratteliReach_le h1
      exact Or.inr ⟨m + n - d₁, by omega, toNodeAtDepth m n d₁ hd₁ a, hax, h1⟩
  · exact Or.inr ⟨La, hLa.trans_le (bratteliReach_le h1), ra, hra,
      bratteliReach_trans hra_reach h1⟩

private theorem bratteliReach_pred_of_lt_aux {m : ℕ} :
    ∀ {L₁ L₂ : ℕ} {a : NodeAt m L₁} {c : NodeAt m (L₂ + 1)},
      L₁ < L₂ + 1 → BratteliReach m a c →
      ∃ b : NodeAt m L₂, BratteliReach m a b ∧ BratteliEdge m L₂ b c
  | _, _, _, _, hlt, .refl _ => absurd hlt (lt_irrefl _)
  | _, _, _, _, _, .tail hab hbc => ⟨_, hab, hbc⟩

private theorem bratteliReach_pred_of_lt {m L₁ L₂ L₃ : ℕ} (hL : L₃ = L₂ + 1)
    {a : NodeAt m L₁} {c : NodeAt m L₃} (hlt : L₁ < L₃) (h : BratteliReach m a c) :
    ∃ b : NodeAt m L₂, BratteliReach m a b ∧
      BratteliEdge m L₂ b (c.cast (by omega) (by omega)) := by
  subst hL
  obtain ⟨b, hab, hbc⟩ := bratteliReach_pred_of_lt_aux hlt h
  exact ⟨b, hab, by simpa using hbc⟩

private theorem bratteliReach_shift_depth {m n m' n' l : ℕ} (hl : 2 ≤ l)
    (hm : 2 * l - 3 ≤ m) (hn : 2 * l - 3 ≤ n) (hm' : 2 * l - 3 ≤ m') (hn' : 2 * l - 3 ≤ n')
    (k : ℕ) :
    ∀ (d₁ d₂ : ℕ) (hd₁ : d₁ ≤ n) (hd₂ : d₂ ≤ n) (hd₁' : d₁ ≤ n') (hd₂' : d₂ ≤ n')
      (_hk : d₁ = d₂ + k) (a : BrauerTriple m (n - d₁)) (b : BrauerTriple m (n - d₂))
      (haR : InRBD m n (m + n - l) d₁ a) (hbR : InRBD m n (m + n - l) d₂ b),
      BratteliReach m (toNodeAtDepth m n d₁ hd₁ a) (toNodeAtDepth m n d₂ hd₂ b) →
      BratteliReach m'
        (toNodeAtDepth m' n' d₁ hd₁'
          (shiftTriple m' n' a (inRBD_pos_bound_colLen1 hl hm hn haR hm')
            (inRBD_neg_bound_colLen1 hl hm hn haR hn')))
        (toNodeAtDepth m' n' d₂ hd₂'
          (shiftTriple m' n' b (inRBD_pos_bound_colLen1 hl hm hn hbR hm')
            (inRBD_neg_bound_colLen1 hl hm hn hbR hn'))) := by
  induction k with
  | zero =>
    intro d₁ d₂ hd₁ hd₂ hd₁' hd₂' hk a b haR hbR hab
    simp only [Nat.add_zero] at hk; subst hk
    have ha_eq : a = b := by
      have heq := bratteliReach_eq_of_eq hab
      ext1
      · simpa using congrArg BrauerTriple.k heq
      · simpa using congrArg BrauerTriple.pos heq
      · simpa using congrArg BrauerTriple.neg heq
    subst ha_eq; exact BratteliReach.refl _
  | succ k ih =>
    intro d₁ d₂ hd₁ hd₂ hd₁' hd₂' hk a b haR hbR hab
    have ha_d := depth_le_sub_one_of_inRBD (by omega) haR
    have hb_d := depth_le_sub_one_of_inRBD (by omega) hbR
    have hd₂1 : d₂ + 1 ≤ n := by omega
    have hd₂1' : d₂ + 1 ≤ n' := by omega
    have hm_le : m ≤ m + n - (d₂ + 1) := by omega
    have hm_le' : m + n - d₂ = m + n - (d₂ + 1) + 1 := by omega
    have hlt_reach := bratteliReach_le hab
    obtain ⟨b₀, hab₀, hbc⟩ := bratteliReach_pred_of_lt hm_le' (by omega) hab
    let b₀T := ofNodeAtDepth m n (d₂ + 1) hd₂1 b₀
    have hb₀_node : toNodeAtDepth m n (d₂ + 1) hd₂1 b₀T = b₀ :=
      toNodeAtDepth_ofNodeAtDepth hd₂1 b₀
    have he_orig : BratteliEdge m (m + n - (d₂ + 1)) (toNodeAtDepth m n (d₂ + 1) hd₂1 b₀T)
        ((toNodeAtDepth m n d₂ hd₂ b).cast (by omega) (by omega)) := by
      rw [hb₀_node]; exact hbc
    have hb₀R : InRBD m n (m + n - l) (d₂ + 1) b₀T :=
      inRBD_of_between hd₁ hd₂1 hd₂ haR hbR (hb₀_node ▸ hab₀)
        (bratteliReach_of_edge_eq (by omega) he_orig)
    have ih_reach := ih d₁ (d₂ + 1) hd₁ hd₂1 hd₁' hd₂1' (by omega)
      a b₀T haR hb₀R (hb₀_node ▸ hab₀)
    have hstep := bratteliReach_of_edge_eq (by omega)
      (shiftTriple_edge (m := m) (n := n) (m' := m') (n' := n') (d := d₂)
        hd₂1 hd₂1' (inRBD_pos_bound_colLen1 hl hm hn hb₀R hm')
        (inRBD_neg_bound_colLen1 hl hm hn hb₀R hn')
        (inRBD_pos_bound_colLen1 hl hm hn hbR hm')
        (inRBD_neg_bound_colLen1 hl hm hn hbR hn') he_orig)
    exact bratteliReach_trans ih_reach hstep

private theorem inRBD_shiftTriple {m n m' n' l d : ℕ} (hl : 2 ≤ l) (hm : 2 * l - 3 ≤ m)
    (hn : 2 * l - 3 ≤ n) (hm' : 2 * l - 3 ≤ m') (hn' : 2 * l - 3 ≤ n')
    {γ : BrauerTriple m (n - d)} (hγ : InRBD m n (m + n - l) d γ) :
    InRBD m' n' (m' + n' - l) d
      (shiftTriple m' n' γ (inRBD_pos_bound_colLen1 hl hm hn hγ hm')
        (inRBD_neg_bound_colLen1 hl hm hn hγ hn')) := by
  have hd_le : d ≤ l - 1 := depth_le_sub_one_of_inRBD (by omega) hγ
  have hd' : d ≤ n' := by omega
  have hγ' := hγ
  rw [inRBD_def] at hγ'; rcases hγ' with ⟨hd, hrbd⟩; rw [inRBDAtLevel_def] at hrbd
  rcases hrbd with ⟨_, ⟨g, hg, hreach_g⟩, hx | ⟨L', hL', r, hr, hreach_r⟩⟩
  · have hex : IsExcluded (m + n - l) γ := by simpa using hx
    have hd1 : 0 < d := by
      by_contra hd0
      have : d = 0 := by omega
      subst this
      have heq := bratteliReach_eq_of_eq (by simpa using hreach_g : BratteliReach m _ g)
      rw [← heq] at hg
      exact (not_isExcluded_iff_isAdmissible _ _).mpr (by simpa using hg) hex
    let gT := ofNodeAtDepth m n 0 (Nat.zero_le n) g
    have hg_node : toNodeAtDepth m n 0 (Nat.zero_le n) gT = g :=
      toNodeAtDepth_ofNodeAtDepth (Nat.zero_le n) g
    have hgR : InRBD m n (m + n - l) 0 gT := by
      refine (inRBD_def _ _ _ _ _).mpr ⟨Nat.zero_le n, ?_⟩; rw [inRBDAtLevel_def]
      exact ⟨by omega, ⟨g, hg, hg_node.symm ▸ BratteliReach.refl g⟩,
        Or.inr ⟨m + n - d, by omega, toNodeAtDepth m n d hd γ, hx, hg_node.symm ▸ hreach_g⟩⟩
    have hreach_g' := bratteliReach_shift_depth hl hm hn hm' hn' d d 0 hd (Nat.zero_le n) hd'
      (Nat.zero_le n') (by omega) γ gT hγ hgR (hg_node.symm ▸ hreach_g)
    have hg' : IsAdmissible (m' + n' - l)
        (toNodeAtDepth m' n' 0 (Nat.zero_le n') (shiftTriple m' n' gT
          (inRBD_pos_bound_colLen1 hl hm hn hgR hm')
          (inRBD_neg_bound_colLen1 hl hm hn hgR hn'))) := by
      rw [isAdmissible_toNodeAtDepth, isAdmissible_iff_excess_le_zero,
        excess_shiftTriple m' n' (by omega) (by omega) (Nat.zero_le n) (Nat.zero_le n')]
      rw [← hg_node, isAdmissible_toNodeAtDepth, isAdmissible_iff_excess_le_zero] at hg
      exact hg
    have hx' : IsExcluded (m' + n' - l) (shiftTriple m' n' γ
        (inRBD_pos_bound_colLen1 hl hm hn hγ hm')
        (inRBD_neg_bound_colLen1 hl hm hn hγ hn')) := by
      rw [isExcluded_iff_zero_lt_excess, excess_shiftTriple m' n' (by omega) (by omega) hd hd']
      exact (isExcluded_iff_zero_lt_excess _ _).mp hex
    refine (inRBD_def _ _ _ _ _).mpr ⟨hd', ?_⟩; rw [inRBDAtLevel_def]
    exact ⟨by omega, ⟨_, hg', hreach_g'⟩, Or.inl (by simpa using hx')⟩
  · have hmL' : m ≤ L' := by have := ht_nodeAt_le m L' r; rw [isExcluded_def] at hr; omega
    have hL'le : L' ≤ m + n := by have := bratteliReach_le hreach_r; omega
    obtain ⟨d', hd'n, hL'eq⟩ : ∃ d' ≤ n, L' = m + n - d' := ⟨m + n - L', by omega, by omega⟩
    subst hL'eq
    let rT := ofNodeAtDepth m n d' hd'n r
    have hr_node : toNodeAtDepth m n d' hd'n rT = r := toNodeAtDepth_ofNodeAtDepth hd'n r
    have hrR : InRBD m n (m + n - l) d' rT := by
      refine (inRBD_def _ _ _ _ _).mpr ⟨hd'n, ?_⟩; rw [inRBDAtLevel_def]
      exact ⟨by omega, ⟨g, hg, hr_node.symm ▸ bratteliReach_trans hreach_r hreach_g⟩,
        Or.inl (by simpa [hr_node] using hr)⟩
    have hd'le : d' ≤ l - 1 := depth_le_sub_one_of_inRBD (by omega) hrR
    let gT := ofNodeAtDepth m n 0 (Nat.zero_le n) g
    have hg_node : toNodeAtDepth m n 0 (Nat.zero_le n) gT = g :=
      toNodeAtDepth_ofNodeAtDepth (Nat.zero_le n) g
    have hgR : InRBD m n (m + n - l) 0 gT := by
      refine (inRBD_def _ _ _ _ _).mpr ⟨Nat.zero_le n, ?_⟩; rw [inRBDAtLevel_def]
      exact ⟨by omega, ⟨g, hg, hg_node.symm ▸ BratteliReach.refl g⟩,
        Or.inr ⟨m + n - d', by omega, r, hr, hg_node.symm ▸ bratteliReach_trans hreach_r hreach_g⟩⟩
    have hreach_r' := bratteliReach_shift_depth hl hm hn hm' hn' (d' - d) d' d hd'n hd
      (by omega) hd' (by omega) rT γ hrR hγ (hr_node.symm ▸ hreach_r)
    have hreach_g' := bratteliReach_shift_depth hl hm hn hm' hn' d d 0 hd (Nat.zero_le n) hd'
      (Nat.zero_le n') (by omega) γ gT hγ hgR (hg_node.symm ▸ hreach_g)
    have hg' : IsAdmissible (m' + n' - l)
        (toNodeAtDepth m' n' 0 (Nat.zero_le n') (shiftTriple m' n' gT
          (inRBD_pos_bound_colLen1 hl hm hn hgR hm')
          (inRBD_neg_bound_colLen1 hl hm hn hgR hn'))) := by
      rw [isAdmissible_toNodeAtDepth, isAdmissible_iff_excess_le_zero,
        excess_shiftTriple m' n' (by omega) (by omega) (Nat.zero_le n) (Nat.zero_le n')]
      rw [← hg_node, isAdmissible_toNodeAtDepth, isAdmissible_iff_excess_le_zero] at hg
      exact hg
    have hr' : IsExcluded (m' + n' - l)
        (toNodeAtDepth m' n' d' (by omega) (shiftTriple m' n' rT
          (inRBD_pos_bound_colLen1 hl hm hn hrR hm')
          (inRBD_neg_bound_colLen1 hl hm hn hrR hn'))) := by
      rw [isExcluded_toNodeAtDepth, isExcluded_iff_zero_lt_excess,
        excess_shiftTriple m' n' (by omega) (by omega) hd'n (by omega)]
      rw [← hr_node, isExcluded_toNodeAtDepth, isExcluded_iff_zero_lt_excess] at hr
      exact hr
    refine (inRBD_def _ _ _ _ _).mpr ⟨hd', ?_⟩; rw [inRBDAtLevel_def]
    exact ⟨by omega, ⟨_, hg', hreach_g'⟩, Or.inr ⟨m' + n' - d', by omega, _, hr', hreach_r'⟩⟩

private theorem shiftTriple_roundtrip {m n d m' n' : ℕ} {γ : BrauerTriple m (n - d)}
    {γ' : BrauerTriple m' (n' - d)}
    {h1 : γ.k + (delFirstCol γ.pos).card + (delFirstCol γ.pos).colLen 0 ≤ m'}
    {h2 : d + γ.k + (delFirstCol γ.neg).card + (delFirstCol γ.neg).colLen 0 ≤ n'}
    (hγ' : γ' = shiftTriple m' n' γ h1 h2)
    (h3 : γ'.k + (delFirstCol γ'.pos).card + (delFirstCol γ'.pos).colLen 0 ≤ m)
    (h4 : d + γ'.k + (delFirstCol γ'.neg).card + (delFirstCol γ'.neg).colLen 0 ≤ n) :
    shiftTriple m n γ' h3 h4 = γ := by
  subst hγ'; exact shiftTriple_inv m' n' γ h1 h2 h3 h4

/-- Shift an `InRBD m n (m + n - l) d` triple to `(m', n')` in the stable regime `2 * l - 3 ≤
min m n` (`2 * l - 3 ≤ min m' n'`). -/
def shiftRBDTriple {m n m' n' l d : ℕ} (hl : 2 ≤ l) (hm : 2 * l - 3 ≤ m) (hn : 2 * l - 3 ≤ n)
    (hm' : 2 * l - 3 ≤ m') (hn' : 2 * l - 3 ≤ n')
    (γ : { γ : BrauerTriple m (n - d) // InRBD m n (m + n - l) d γ }) :
    { γ' : BrauerTriple m' (n' - d) // InRBD m' n' (m' + n' - l) d γ' } :=
  ⟨shiftTriple m' n' γ.1
      (inRBD_pos_bound_colLen1 hl hm hn γ.2 hm')
      (inRBD_neg_bound_colLen1 hl hm hn γ.2 hn'),
    inRBD_shiftTriple hl hm hn hm' hn' γ.2⟩

/-- Definitional expansion of `shiftRBDTriple`. -/
theorem shiftRBDTriple_def {m n m' n' l d : ℕ} (hl : 2 ≤ l) (hm : 2 * l - 3 ≤ m)
    (hn : 2 * l - 3 ≤ n) (hm' : 2 * l - 3 ≤ m') (hn' : 2 * l - 3 ≤ n')
    (γ : { γ : BrauerTriple m (n - d) // InRBD m n (m + n - l) d γ }) :
    (shiftRBDTriple hl hm hn hm' hn' γ).1 =
      shiftTriple m' n' γ.1
        (inRBD_pos_bound_colLen1 hl hm hn γ.2 hm')
        (inRBD_neg_bound_colLen1 hl hm hn γ.2 hn') := by rfl

/-- Proposition `mnstab` (`L1786–1840`): canonical bijection between depth-`d` `RBD` nodes of
`B_{m + n - l}(m, n)` and `B_{m' + n' - l}(m', n')` for `2 * l - 3 ≤ min m n, min m' n'`. -/
def stableRBDEquiv {m n m' n' l d : ℕ} (hl : 2 ≤ l) (hm : 2 * l - 3 ≤ m)
    (hn : 2 * l - 3 ≤ n) (hm' : 2 * l - 3 ≤ m') (hn' : 2 * l - 3 ≤ n') :
    { γ : BrauerTriple m (n - d) // InRBD m n (m + n - l) d γ } ≃
      { γ' : BrauerTriple m' (n' - d) // InRBD m' n' (m' + n' - l) d γ' } where
  toFun := shiftRBDTriple hl hm hn hm' hn'
  invFun := shiftRBDTriple hl hm' hn' hm hn
  left_inv γ := Subtype.ext <| by
    rw [shiftRBDTriple_def]
    exact shiftTriple_roundtrip (shiftRBDTriple_def hl hm hn hm' hn' γ) _ _
  right_inv γ' := Subtype.ext <| by
    rw [shiftRBDTriple_def]
    exact shiftTriple_roundtrip (shiftRBDTriple_def hl hm' hn' hm hn γ') _ _

@[simp]
theorem stableRBDEquiv_apply {m n m' n' l d : ℕ} (hl : 2 ≤ l) (hm : 2 * l - 3 ≤ m)
    (hn : 2 * l - 3 ≤ n) (hm' : 2 * l - 3 ≤ m') (hn' : 2 * l - 3 ≤ n')
    (γ : { γ : BrauerTriple m (n - d) // InRBD m n (m + n - l) d γ }) :
    stableRBDEquiv hl hm hn hm' hn' γ = shiftRBDTriple hl hm hn hm' hn' γ := by rfl

@[simp]
theorem stableRBDEquiv_symm_apply {m n m' n' l d : ℕ} (hl : 2 ≤ l) (hm : 2 * l - 3 ≤ m)
    (hn : 2 * l - 3 ≤ n) (hm' : 2 * l - 3 ≤ m') (hn' : 2 * l - 3 ≤ n')
    (γ' : { γ' : BrauerTriple m' (n' - d) // InRBD m' n' (m' + n' - l) d γ' }) :
    (stableRBDEquiv hl hm hn hm' hn').symm γ' = shiftRBDTriple hl hm' hn' hm hn γ' := by rfl

theorem stableRBDEquiv_k {m n m' n' l d : ℕ} (hl : 2 ≤ l) (hm : 2 * l - 3 ≤ m)
    (hn : 2 * l - 3 ≤ n) (hm' : 2 * l - 3 ≤ m') (hn' : 2 * l - 3 ≤ n')
    (γ : { γ : BrauerTriple m (n - d) // InRBD m n (m + n - l) d γ }) :
    (stableRBDEquiv hl hm hn hm' hn' γ).1.k = γ.1.k := by simp [shiftRBDTriple_def]

theorem stableRBDEquiv_delFirstCol_pos {m n m' n' l d : ℕ} (hl : 2 ≤ l) (hm : 2 * l - 3 ≤ m)
    (hn : 2 * l - 3 ≤ n) (hm' : 2 * l - 3 ≤ m') (hn' : 2 * l - 3 ≤ n')
    (γ : { γ : BrauerTriple m (n - d) // InRBD m n (m + n - l) d γ }) :
    delFirstCol (stableRBDEquiv hl hm hn hm' hn' γ).1.pos = delFirstCol γ.1.pos := by
  simp [shiftRBDTriple_def]

theorem stableRBDEquiv_delFirstCol_neg {m n m' n' l d : ℕ} (hl : 2 ≤ l) (hm : 2 * l - 3 ≤ m)
    (hn : 2 * l - 3 ≤ n) (hm' : 2 * l - 3 ≤ m') (hn' : 2 * l - 3 ≤ n')
    (γ : { γ : BrauerTriple m (n - d) // InRBD m n (m + n - l) d γ }) :
    delFirstCol (stableRBDEquiv hl hm hn hm' hn' γ).1.neg = delFirstCol γ.1.neg := by
  simp [shiftRBDTriple_def]

theorem stableRBDEquiv_excess {m n m' n' l d : ℕ} (hl : 2 ≤ l) (hm : 2 * l - 3 ≤ m)
    (hn : 2 * l - 3 ≤ n) (hm' : 2 * l - 3 ≤ m') (hn' : 2 * l - 3 ≤ n')
    (γ : { γ : BrauerTriple m (n - d) // InRBD m n (m + n - l) d γ }) :
    excess (m' + n' - l) (stableRBDEquiv hl hm hn hm' hn' γ).1 = excess (m + n - l) γ.1 := by
  have hd := depth_le_sub_one_of_inRBD (by omega) γ.2
  rw [stableRBDEquiv_apply, shiftRBDTriple_def]
  exact excess_shiftTriple m' n' (by omega) (by omega) (by omega) (by omega) _ _ _

theorem stableRBDEquiv_isAdmissible_iff {m n m' n' l d : ℕ} (hl : 2 ≤ l) (hm : 2 * l - 3 ≤ m)
    (hn : 2 * l - 3 ≤ n) (hm' : 2 * l - 3 ≤ m') (hn' : 2 * l - 3 ≤ n')
    (γ : { γ : BrauerTriple m (n - d) // InRBD m n (m + n - l) d γ }) :
    IsAdmissible (m' + n' - l) (stableRBDEquiv hl hm hn hm' hn' γ).1 ↔
      IsAdmissible (m + n - l) γ.1 := by
  rw [isAdmissible_iff_excess_le_zero, isAdmissible_iff_excess_le_zero, stableRBDEquiv_excess]

theorem stableRBDEquiv_isExcluded_iff {m n m' n' l d : ℕ} (hl : 2 ≤ l) (hm : 2 * l - 3 ≤ m)
    (hn : 2 * l - 3 ≤ n) (hm' : 2 * l - 3 ≤ m') (hn' : 2 * l - 3 ≤ n')
    (γ : { γ : BrauerTriple m (n - d) // InRBD m n (m + n - l) d γ }) :
    IsExcluded (m' + n' - l) (stableRBDEquiv hl hm hn hm' hn' γ).1 ↔
      IsExcluded (m + n - l) γ.1 := by
  rw [isExcluded_iff_zero_lt_excess, isExcluded_iff_zero_lt_excess, stableRBDEquiv_excess]

theorem stableRBDEquiv_edge_iff {m n m' n' l d : ℕ} (hl : 2 ≤ l) (hm : 2 * l - 3 ≤ m)
    (hn : 2 * l - 3 ≤ n) (hm' : 2 * l - 3 ≤ m') (hn' : 2 * l - 3 ≤ n')
    (hd1 : d + 1 ≤ n) (hd1' : d + 1 ≤ n')
    (a : { a : BrauerTriple m (n - (d + 1)) // InRBD m n (m + n - l) (d + 1) a })
    (b : { b : BrauerTriple m (n - d) // InRBD m n (m + n - l) d b }) :
    BratteliEdge m (m + n - (d + 1)) (toNodeAtDepth m n (d + 1) hd1 a.1)
        ((toNodeAtDepth m n d (by omega) b.1).cast (by omega) (by omega)) ↔
      BratteliEdge m' (m' + n' - (d + 1))
        (toNodeAtDepth m' n' (d + 1) hd1' (stableRBDEquiv hl hm hn hm' hn' a).1)
        ((toNodeAtDepth m' n' d (by omega) (stableRBDEquiv hl hm hn hm' hn' b).1).cast
          (by omega) (by omega)) := by
  constructor
  · simp only [stableRBDEquiv_apply, shiftRBDTriple_def]
    exact shiftTriple_edge hd1 hd1' _ _ _ _
  · intro he
    simp only [stableRBDEquiv_apply, shiftRBDTriple_def] at he
    have hback := shiftTriple_edge (m := m') (n := n') (m' := m) (n' := n) hd1' hd1
      (inRBD_pos_bound_colLen1 hl hm' hn' (inRBD_shiftTriple hl hm hn hm' hn' a.2) hm)
      (inRBD_neg_bound_colLen1 hl hm' hn' (inRBD_shiftTriple hl hm hn hm' hn' a.2) hn)
      (inRBD_pos_bound_colLen1 hl hm' hn' (inRBD_shiftTriple hl hm hn hm' hn' b.2) hm)
      (inRBD_neg_bound_colLen1 hl hm' hn' (inRBD_shiftTriple hl hm hn hm' hn' b.2) hn)
      he
    rwa [shiftTriple_inv, shiftTriple_inv] at hback

end Stability

/-! ### 5. General Red-Node Counting Formulas (`\eqref{Redcount1}`, `\eqref{Redcount}`) -/

section RedNodeCounting

/-- Construct a depth-`d` red node in the `(m, n)`-stable RBD from partition remainders `μ₊ ⊢ l₁`
and `μ₋ ⊢ l - d - 2k - Δ - l₁` (`L1849–1878`). -/
theorem inRBD_of_red_params {m n l d delta k l1 : ℕ} (hl : 2 ≤ l)
    (hdelta1 : 1 ≤ delta) (hdelta_le : delta ≤ min (l - d) d) (hm : 2 * l - 3 ≤ m)
    (hn : 2 * l - 3 ≤ n) (hk : k ≤ (l - d - delta) / 2) (hl1 : l1 ≤ l - d - 2 * k - delta)
    (μ1 : l1.Partition) (μ2 : (l - d - 2 * k - delta - l1).Partition) :
    let ν1 := YoungDiagram.ofPartition μ1
    let ν2 := YoungDiagram.ofPartition μ2
    have hν1 : ν1.colLen 0 ≤ m - k - l1 := by
      have := card_delFirstCol_add_colLen ν1; rw [YoungDiagram.card_ofPartition] at this; omega
    have hν2 : ν2.colLen 0 ≤ n - d - k - (l - d - 2 * k - delta - l1) := by
      have := card_delFirstCol_add_colLen ν2; rw [YoungDiagram.card_ofPartition] at this
      have := hdelta_le.trans (min_le_left _ _); have := hdelta_le.trans (min_le_right _ _)
      omega
    let γ : BrauerTriple m (n - d) :=
      { k := k
        hk := by have := hdelta_le.trans (min_le_left _ _); omega
        pos := prependFirstCol (m - k - l1) ν1 hν1
        neg := prependFirstCol (n - d - k - (l - d - 2 * k - delta - l1)) ν2 hν2
        card_pos := by rw [card_prependFirstCol, YoungDiagram.card_ofPartition]; omega
        card_neg := by
          rw [card_prependFirstCol, YoungDiagram.card_ofPartition]
          have := hdelta_le.trans (min_le_left _ _); have := hdelta_le.trans (min_le_right _ _)
          omega }
    InRBD m n (m + n - l) d γ ∧ excess (m + n - l) γ = delta := by
  intro ν1 ν2 hν1 hν2 γ
  have hdl : delta ≤ l - d := hdelta_le.trans (min_le_left _ _)
  have hdd : delta ≤ d := hdelta_le.trans (min_le_right _ _)
  have hd_n : d ≤ n := by omega
  have hp : (delFirstCol γ.pos).card = l1 := by
    dsimp only [γ, ν1]; rw [delFirstCol_prependFirstCol, YoungDiagram.card_ofPartition]
  have hq : (delFirstCol γ.neg).card = l - d - 2 * k - delta - l1 := by
    dsimp only [γ, ν2]; rw [delFirstCol_prependFirstCol, YoungDiagram.card_ofPartition]
  have hγk : γ.k = k := rfl
  have hex : excess (m + n - l) γ = delta := by
    have h1 := simpEq (m := m) (n := n) (l := l) (d := d) (by omega) hd_n γ
    rw [hp, hq, hγk] at h1; omega
  refine ⟨(inRBD_def _ _ _ _ _).mpr ⟨hd_n, ?_⟩, hex⟩
  rw [inRBDAtLevel_def]
  have hcol_A : γ.pos.colLen 1 + delta ≤ γ.pos.colLen 0 := by
    have h1 : γ.pos.colLen 1 ≤ (delFirstCol γ.pos).card := colLen_one_le_card_delFirstCol _
    have h0 : γ.pos.colLen 0 = m - k - l1 := by
      dsimp only [γ]; exact colLen_zero_prependFirstCol _
    omega
  obtain ⟨b1, hr1, _, hc1, _, _, hneg1⟩ := reach_iter_stepAMinus delta d hdd hd_n γ hcol_A
  obtain ⟨g0, hr2, _, hpos2, hneg2⟩ :=
    reach_iter_stepB2Minus (d - delta) (d - delta) le_rfl (by omega) b1
  let g := toNodeAtEnd m n (g0.cast rfl (by rw [Nat.sub_self, Nat.sub_zero]))
  refine ⟨by omega, ⟨g, ?_, bratteliReach_trans hr1 (bratteliReach_depth_zero (by omega) hr2)⟩,
    Or.inl (by rw [isExcluded_toNodeAtDepth, isExcluded_iff_zero_lt_excess, hex]; omega)⟩
  rw [isAdmissible_def, ht_def]
  have hγpos : γ.pos.colLen 0 = m - k - l1 := by
    dsimp only [γ]; exact colLen_zero_prependFirstCol _
  have hgpos : g.pos.colLen 0 = m - k - l1 - delta := by simpa [g, hpos2, hγpos] using hc1
  have hb1neg : b1.neg.colLen 0 = n - d - k - (l - d - 2 * k - delta - l1) := by
    rw [hneg1]; dsimp only [γ]; exact colLen_zero_prependFirstCol _
  have hgneg : g.neg.colLen 0 =
      if 0 < b1.neg.colLen 0 then b1.neg.colLen 0 else if d - delta = 0 then 0 else 1 := by
    simpa [g] using hneg2
  have h2k : 2 * k ≤ l - d - delta := by omega
  rw [hgpos, hgneg, hb1neg]
  by_cases hdd0 : d - delta = 0
  · by_cases hpos_neg : 0 < n - d - k - (l - d - 2 * k - delta - l1)
    · rw [ite_eq_left hpos_neg]; omega
    · rw [ite_eq_right hpos_neg, ite_eq_left hdd0]; omega
  · have hpos_neg : 0 < n - d - k - (l - d - 2 * k - delta - l1) := by omega
    rw [ite_eq_left hpos_neg]; omega

private theorem inner_sigma_partition_eq {s : ℕ} {P : ℕ → Prop} {a b : ℕ} (ha : P a) (hb : P b)
    (hab : a = b) {μ₁ μ₂ : YoungDiagram} (h₁ : μ₁.card = a) (h₂ : μ₂.card = s - a)
    (p₁ : b.Partition) (p₂ : (s - b).Partition)
    (hp₁ : μ₁ = YoungDiagram.ofPartition p₁) (hp₂ : μ₂ = YoungDiagram.ofPartition p₂) :
    (⟨⟨a, ha⟩, (μ₁.toPartition h₁, μ₂.toPartition h₂)⟩ :
      Σ t : { t : ℕ // P t }, t.1.Partition × (s - t.1).Partition) =
      ⟨⟨b, hb⟩, (p₁, p₂)⟩ := by
  subst hab
  refine Sigma.ext rfl (heq_of_eq ?_)
  exact Prod.ext
    (YoungDiagram.ofPartition_injective (by simp [hp₁]))
    (YoungDiagram.ofPartition_injective (by simp [hp₂]))

private def redAtDeltaEquiv {m n l d delta : ℕ} (hl : 2 ≤ l)
    (hdelta1 : 1 ≤ delta) (hdelta_le : delta ≤ min (l - d) d) (hm : 2 * l - 3 ≤ m)
    (hn : 2 * l - 3 ≤ n) :
    { γ : BrauerTriple m (n - d) // InRBD m n (m + n - l) d γ ∧ excess (m + n - l) γ = delta } ≃
      Σ k : { k : ℕ // k ≤ (l - d - delta) / 2 },
        Σ l1 : { l1 : ℕ // l1 ≤ l - d - 2 * k.1 - delta },
          l1.1.Partition × (l - d - 2 * k.1 - delta - l1.1).Partition where
  toFun γ :=
    have hd_le : d ≤ l - 1 := depth_le_sub_one_of_inRBD (by omega) γ.2.1
    have hd_n : d ≤ n := by omega
    have hsimp := simpEq (m := m) (n := n) (l := l) (d := d) (by omega) hd_n γ.1
    have hex : excess (m + n - l) γ.1 = delta := γ.2.2
    ⟨⟨γ.1.k, by omega⟩, ⟨(delFirstCol γ.1.pos).card, by dsimp only; omega⟩,
      ((delFirstCol γ.1.pos).toPartition rfl,
        (delFirstCol γ.1.neg).toPartition (by dsimp only; omega))⟩
  invFun x :=
    let k := x.1.1; let l1 := x.2.1.1
    let ν1 := YoungDiagram.ofPartition x.2.2.1; let ν2 := YoungDiagram.ofPartition x.2.2.2
    have hdl : delta ≤ l - d := hdelta_le.trans (min_le_left _ _)
    have hdd : delta ≤ d := hdelta_le.trans (min_le_right _ _)
    have hν1 : ν1.colLen 0 ≤ m - k - l1 := by
      have := card_delFirstCol_add_colLen ν1; rw [YoungDiagram.card_ofPartition] at this
      have := x.1.2; have := x.2.1.2; omega
    have hν2 : ν2.colLen 0 ≤ n - d - k - (l - d - 2 * k - delta - l1) := by
      have := card_delFirstCol_add_colLen ν2; rw [YoungDiagram.card_ofPartition] at this
      have := x.1.2; have := x.2.1.2; omega
    ⟨{ k := k
       hk := by have := x.1.2; omega
       pos := prependFirstCol (m - k - l1) ν1 hν1
       neg := prependFirstCol (n - d - k - (l - d - 2 * k - delta - l1)) ν2 hν2
       card_pos := by
         rw [card_prependFirstCol, YoungDiagram.card_ofPartition]
         have := x.1.2; have := x.2.1.2; omega
       card_neg := by
         rw [card_prependFirstCol, YoungDiagram.card_ofPartition]
         have := x.1.2; have := x.2.1.2; omega },
      inRBD_of_red_params hl hdelta1 hdelta_le hm hn x.1.2 x.2.1.2 x.2.2.1 x.2.2.2⟩
  left_inv γ := by
    ext1
    have hd_le : d ≤ l - 1 := depth_le_sub_one_of_inRBD (by omega) γ.2.1
    have hsimp := simpEq (m := m) (n := n) (l := l) (d := d) (by omega) (by omega) γ.1
    have hex : excess (m + n - l) γ.1 = delta := γ.2.2
    ext1
    · rfl
    · have hcp := card_delFirstCol_add_colLen γ.1.pos; have hcard := γ.1.card_pos
      have hc : m - γ.1.k - (delFirstCol γ.1.pos).card = γ.1.pos.colLen 0 := by omega
      dsimp only; simp only [YoungDiagram.ofPartition_toPartition, hc]
      exact prependFirstCol_delFirstCol γ.1.pos
    · have hcn := card_delFirstCol_add_colLen γ.1.neg; have hcard := γ.1.card_neg
      have hc : n - d - γ.1.k - (l - d - 2 * γ.1.k - delta - (delFirstCol γ.1.pos).card) =
          γ.1.neg.colLen 0 := by omega
      dsimp only; simp only [YoungDiagram.ofPartition_toPartition, hc]
      exact prependFirstCol_delFirstCol γ.1.neg
  right_inv x := by
    rcases x with ⟨⟨k, hk⟩, ⟨l1, hl1⟩, ⟨μ1, μ2⟩⟩
    dsimp only at hk hl1 μ1 μ2
    have hdl : delta ≤ l - d := hdelta_le.trans (min_le_left _ _)
    have hdd : delta ≤ d := hdelta_le.trans (min_le_right _ _)
    have hd1 : 1 ≤ d := hdelta1.trans hdd
    have hdl1 : d ≤ l - 1 := by omega
    have hν1 : (YoungDiagram.ofPartition μ1).colLen 0 ≤ m - k - l1 := by
      have := card_delFirstCol_add_colLen (YoungDiagram.ofPartition μ1)
      rw [YoungDiagram.card_ofPartition] at this; omega
    have hν2 : (YoungDiagram.ofPartition μ2).colLen 0 ≤
        n - d - k - (l - d - 2 * k - delta - l1) := by
      have := card_delFirstCol_add_colLen (YoungDiagram.ofPartition μ2)
      rw [YoungDiagram.card_ofPartition] at this; omega
    have hcard1 : (delFirstCol (prependFirstCol (m - k - l1)
        (YoungDiagram.ofPartition μ1) hν1)).card = l1 := by
      rw [delFirstCol_prependFirstCol, YoungDiagram.card_ofPartition]
    refine Sigma.ext rfl (heq_of_eq ?_)
    exact inner_sigma_partition_eq (s := l - d - 2 * k - delta)
      (P := fun l1 ↦ l1 ≤ l - d - 2 * k - delta) (b := l1) _ hl1 hcard1 _ _ μ1 μ2
      (delFirstCol_prependFirstCol hν1) (delFirstCol_prependFirstCol hν2)

noncomputable instance instDecidablePredInRBD (m n N d : ℕ) : DecidablePred (InRBD m n N d) :=
  Classical.decPred _

/-- Counting formula for red `RBD` nodes at fixed depth `d` and excess `delta`
(`card_redNodes_inRBD_eq_redNodeCountAtDelta`). -/
theorem card_redNodes_inRBD_eq_redNodeCountAtDelta {m n l d delta : ℕ} (hl : 2 ≤ l)
    (hdelta1 : 1 ≤ delta) (hdelta_le : delta ≤ min (l - d) d) (hm : 2 * l - 3 ≤ m)
    (hn : 2 * l - 3 ≤ n) :
    Fintype.card { γ : BrauerTriple m (n - d) //
        InRBD m n (m + n - l) d γ ∧ excess (m + n - l) γ = delta } =
      redNodeCountAtDelta l d delta := by
  classical
  let hk_equiv : { k : ℕ // k ≤ (l - d - delta) / 2 } ≃
      ↥(Finset.range ((l - d - delta) / 2 + 1)) :=
    { toFun := fun ⟨k, hk⟩ ↦ ⟨k, Finset.mem_range.mpr (by omega)⟩
      invFun := fun ⟨k, hk⟩ ↦ ⟨k, by have := Finset.mem_range.mp hk; omega⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  let hl_equiv (k : ℕ) : { l1 : ℕ // l1 ≤ l - d - 2 * k - delta } ≃
      ↥(Finset.range (l - d - 2 * k - delta + 1)) :=
    { toFun := fun ⟨l1, hl1⟩ ↦ ⟨l1, Finset.mem_range.mpr (by omega)⟩
      invFun := fun ⟨l1, hl1⟩ ↦ ⟨l1, by have := Finset.mem_range.mp hl1; omega⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  let _ : Fintype { k : ℕ // k ≤ (l - d - delta) / 2 } := Fintype.ofEquiv _ hk_equiv.symm
  let _ (k : ℕ) : Fintype { l1 : ℕ // l1 ≤ l - d - 2 * k - delta } :=
    Fintype.ofEquiv _ (hl_equiv k).symm
  rw [Fintype.card_congr (redAtDeltaEquiv hl hdelta1 hdelta_le hm hn), redNodeCountAtDelta_def,
    ite_eq_left (Finset.mem_Icc.mpr ⟨hdelta1, hdelta_le.trans (min_le_left _ _)⟩),
    Fintype.card_sigma, ← Finset.sum_coe_sort (Finset.range ((l - d - delta) / 2 + 1))]
  rw [Fintype.sum_equiv hk_equiv _ (fun k ↦ ∑ l1 ∈ Finset.range (l - d - 2 * k.1 - delta + 1),
      partitionCount l1 * partitionCount (l - d - 2 * k.1 - delta - l1))]
  intro ⟨k, hk⟩
  have hk_val : (hk_equiv ⟨k, hk⟩).1 = k := rfl
  rw [hk_val, Fintype.card_sigma, ← Finset.sum_coe_sort (Finset.range (l - d - 2 * k - delta + 1))]
  rw [Fintype.sum_equiv (hl_equiv k) _ (fun l1 ↦
      partitionCount l1.1 * partitionCount (l - d - 2 * k - delta - l1.1))]
  intro ⟨l1, hl1⟩
  rw [Fintype.card_prod, partitionCount_def, partitionCount_def]; rfl

/-- Total red-node count in the RBD at depth `d` equals `redNodeCount l d` (`\eqref{Redcount1}`).
-/
theorem card_redNodes_inRBD_eq_redNodeCount {m n l d : ℕ} (hl : 2 ≤ l)
    (_hd1 : 1 ≤ d) (_hd_le : d ≤ l - 1) (hm : 2 * l - 3 ≤ m) (hn : 2 * l - 3 ≤ n) :
    Fintype.card { γ : BrauerTriple m (n - d) //
        InRBD m n (m + n - l) d γ ∧ IsExcluded (m + n - l) γ } =
      redNodeCount l d := by
  classical
  let E : { γ : BrauerTriple m (n - d) // InRBD m n (m + n - l) d γ ∧ IsExcluded (m + n - l) γ } ≃
      Σ delta : Finset.Icc 1 (min (l - d) d),
        { γ : BrauerTriple m (n - d) //
          InRBD m n (m + n - l) d γ ∧ excess (m + n - l) γ = delta.1 } :=
    { toFun := fun γ ↦
        have hpos := (isExcluded_iff_zero_lt_excess _ _).mp γ.2.2
        have hbnd := excess_le_min_of_inRBD γ.2.1
        have h1 : excess (m + n - l) γ.1 ≤ (min (l - d) d : ℕ) := by omega
        have hnat : ((excess (m + n - l) γ.1).toNat : ℤ) = excess (m + n - l) γ.1 :=
          Int.toNat_of_nonneg (by omega)
        ⟨⟨(excess (m + n - l) γ.1).toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩,
          ⟨γ.1, γ.2.1, hnat.symm⟩⟩
      invFun := fun ⟨delta, γ⟩ ↦
        ⟨γ.1, γ.2.1, by
          have := (Finset.mem_Icc.mp delta.2).1
          rw [isExcluded_iff_zero_lt_excess, γ.2.2]; omega⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨delta, hmem⟩, ⟨γ, hrbd, hex⟩⟩ ↦ by
        have h1 : (excess (m + n - l) γ).toNat = delta := by
          rw [hex]; exact Int.toNat_natCast delta
        subst h1; rfl }
  rw [Fintype.card_congr E, Fintype.card_sigma, redNodeCount_def]
  rw [Finset.sum_coe_sort (Finset.Icc 1 (min (l - d) d)) (fun delta : ℕ ↦
      Fintype.card { γ : BrauerTriple m (n - d) //
        InRBD m n (m + n - l) d γ ∧ excess (m + n - l) γ = delta })]
  refine Finset.sum_congr rfl fun delta hmem ↦ ?_
  have hd_mem := Finset.mem_Icc.mp hmem
  exact card_redNodes_inRBD_eq_redNodeCountAtDelta hl hd_mem.1 hd_mem.2 hm hn

/-- Alternative summation order `\eqref{Redcount}` (`L1880–1884`). -/
theorem redNodeCount_eq_sum_k (l d : ℕ) :
    redNodeCount l d =
      ∑ k ∈ Finset.range ((l - d) / 2 + 1),
        ∑ delta ∈ Finset.Icc 1 (min (l - d - 2 * k) d),
          ∑ l1 ∈ Finset.range (l - d - 2 * k - delta + 1),
            partitionCount l1 * partitionCount (l - d - 2 * k - delta - l1) := by
  rw [redNodeCount_def]
  have h1 : ∀ delta ∈ Finset.Icc 1 (min (l - d) d),
      redNodeCountAtDelta l d delta =
        ∑ k ∈ Finset.range ((l - d) / 2 + 1),
          if k ≤ (l - d - delta) / 2 then
            ∑ l1 ∈ Finset.range (l - d - 2 * k - delta + 1),
              partitionCount l1 * partitionCount (l - d - 2 * k - delta - l1)
          else 0 := by
    intro delta hmem
    have hmem' := Finset.mem_Icc.mp hmem
    rw [redNodeCountAtDelta_def,
      ite_eq_left (Finset.mem_Icc.mpr ⟨hmem'.1, hmem'.2.trans (min_le_left _ _)⟩),
      ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k; simp only [Finset.mem_filter, Finset.mem_range]; constructor <;> intro hk <;> omega
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext delta; simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hd1, hd2⟩, hkd⟩
    exact ⟨hd1, le_min (by omega) (hd2.trans (min_le_right _ _))⟩
  · rintro ⟨hd1, hd2⟩
    exact ⟨⟨hd1, le_min (by omega) (hd2.trans (min_le_right _ _))⟩, by omega⟩

end RedNodeCounting

end Papers.arxiv_2509_04234
