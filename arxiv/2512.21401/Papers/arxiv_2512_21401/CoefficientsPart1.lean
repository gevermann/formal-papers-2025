module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruce E. Sagan, Chenchen Zhao, "Properties
   of plactic monoid centralizers", arXiv:2512.21401, https://arxiv.org/abs/2512.21401. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Plactic.PPartition
public import PaperLib.Combinatorics.Plactic.TableauEquiv
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Papers.arxiv_2512_21401.Defs

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Young.HookLength.Formula

/-!
# Section 4 (Part 1): RSK and `(P, ω)`-Partition Decomposition of `c_{n,m}(1)`

This module provides the `dropFirstRow` Young-diagram API and establishes the RSK and
`(P, ω)`-partition decompositions of `c_{n,m}(1)` (`[SW25, eq. (2)]`):

- `dropFirstRow` and its basic row/column/cardinality lemmas (`mem_dropFirstRow_iff`,
  `rowLen_dropFirstRow`, `colLen_zero_dropFirstRow`, `card_dropFirstRow_add`,
  `dropFirstRow_ofPartition_ones`).
- `centralizerCard_one_eq_sum_ssyt`, `centralizerCard_one_eq_sum_boundedSSYT`, and
  `centralizerCard_one_eq_sum_pPartitionPoly`.

## Formalization Notes

* `ppm.tex:1307` contains a prose direction slip writing `i' ≥ i` and `j' ≥ j` for the order on
  `\mathfrak{P}_λ`, whereas Figure 2 and the proof of Theorem 4.2 (e) (`ppm.tex:1420`)
  use the `OrderDual` poset order `i' ≤ i` and `j' ≤ j`, matching
  `OrderDual ↥μ.cells` and `YoungDiagram.rowRightToLeftLabeling`.
-/

public section

namespace Papers.arxiv_2512_21401

open scoped Polynomial
open Plactic TauCeti

/-! ### Removing the first row of a Young diagram -/

/-- Young diagram obtained by deleting row `0` of `μ` and shifting all remaining rows up by `1`. -/
@[expose] def dropFirstRow (μ : YoungDiagram) : YoungDiagram where
  cells := (μ.cells.filter fun c ↦ 0 < c.1).image fun c ↦ (c.1 - 1, c.2)
  isLowerSet := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hle hmem
    rcases Finset.mem_coe.mp hmem with hmem'
    rcases Finset.mem_image.mp hmem' with ⟨⟨a, b⟩, hab, heq⟩
    have ha : 0 < a := (Finset.mem_filter.mp hab).2
    have hab_mem : (a, b) ∈ μ := (YoungDiagram.mem_cells _).mp (Finset.mem_filter.mp hab).1
    have h1 : i₂ + 1 ≤ a := by
      have hfst : i₂ ≤ i₁ := hle.1
      have ha1 : a - 1 = i₁ := congrArg Prod.fst heq
      omega
    have h2 : j₂ ≤ b := by
      have hsnd : j₂ ≤ j₁ := hle.2
      have hb1 : b = j₁ := congrArg Prod.snd heq
      omega
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(i₂ + 1, j₂), ?_, by simp⟩)
    exact Finset.mem_filter.mpr ⟨(YoungDiagram.mem_cells _).mpr
      (μ.up_left_mem h1 h2 hab_mem), Nat.succ_pos i₂⟩

@[simp]
theorem mem_dropFirstRow_iff {μ : YoungDiagram} {i j : ℕ} :
    (i, j) ∈ dropFirstRow μ ↔ (i + 1, j) ∈ μ := by
  change (i, j) ∈ (μ.cells.filter fun c ↦ 0 < c.1).image (fun c ↦ (c.1 - 1, c.2)) ↔ _
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨a, b⟩, hab, heq⟩
    have ha : 0 < a := (Finset.mem_filter.mp hab).2
    have hab_mem : (a, b) ∈ μ := (YoungDiagram.mem_cells _).mp (Finset.mem_filter.mp hab).1
    have hfst : a - 1 = i := congrArg Prod.fst heq
    have hsnd : b = j := congrArg Prod.snd heq
    have ha' : a = i + 1 := by omega
    rwa [← ha', ← hsnd]
  · intro hmem
    refine ⟨(i + 1, j), Finset.mem_filter.mpr ⟨(YoungDiagram.mem_cells _).mpr hmem, by omega⟩, ?_⟩
    simp

@[simp]
theorem rowLen_dropFirstRow (μ : YoungDiagram) (i : ℕ) :
    (dropFirstRow μ).rowLen i = μ.rowLen (i + 1) := by
  refine le_antisymm ?_ ?_
  · refine Nat.le_of_not_lt fun hlt ↦ ?_
    have hmem : (i, μ.rowLen (i + 1)) ∈ dropFirstRow μ :=
      YoungDiagram.mem_iff_lt_rowLen.mpr hlt
    rw [mem_dropFirstRow_iff, YoungDiagram.mem_iff_lt_rowLen] at hmem
    exact Nat.lt_irrefl _ hmem
  · exact YoungDiagram.le_rowLen_of_forall_mem fun j hj ↦
      mem_dropFirstRow_iff.mpr (YoungDiagram.mem_iff_lt_rowLen.mpr hj)

@[simp]
theorem colLen_zero_dropFirstRow (μ : YoungDiagram) :
    (dropFirstRow μ).colLen 0 = μ.colLen 0 - 1 := by
  refine le_antisymm ?_ ?_
  · refine Nat.le_of_not_lt fun hlt ↦ ?_
    have hmem : (μ.colLen 0 - 1, 0) ∈ dropFirstRow μ :=
      YoungDiagram.mem_iff_lt_colLen.mpr hlt
    rw [mem_dropFirstRow_iff, YoungDiagram.mem_iff_lt_colLen] at hmem
    omega
  · by_cases h0 : μ.colLen 0 ≤ 1
    · omega
    · have hpos : 0 < μ.colLen 0 - 1 := by omega
      have hmem : ((μ.colLen 0 - 1 - 1) + 1, 0) ∈ μ := by
        rw [YoungDiagram.mem_iff_lt_colLen]; omega
      have hmem' : (μ.colLen 0 - 1 - 1, 0) ∈ dropFirstRow μ :=
        mem_dropFirstRow_iff.mpr hmem
      have hlt := YoungDiagram.mem_iff_lt_colLen.mp hmem'
      omega

theorem card_dropFirstRow_add (μ : YoungDiagram) :
    (dropFirstRow μ).card + μ.rowLen 0 = μ.card := by
  let N := μ.colLen 0 + 1
  have h1 : (dropFirstRow μ).colLen 0 ≤ μ.colLen 0 := by rw [colLen_zero_dropFirstRow]; omega
  rw [YoungDiagram.card_eq_sum_range_rowLen (dropFirstRow μ) h1,
    YoungDiagram.card_eq_sum_range_rowLen μ (Nat.le_succ (μ.colLen 0)),
    Finset.sum_range_succ']
  simp [rowLen_dropFirstRow]

@[simp]
theorem dropFirstRow_ofPartition_ones (k : ℕ) :
    dropFirstRow (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (k + 1))) =
      YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones k) := by
  apply YoungDiagram.rowLen_injective
  funext i
  rw [rowLen_dropFirstRow, YoungDiagram.rowLen_ofPartition, YoungDiagram.rowLen_ofPartition,
    TauCeti.Nat.Partition.ones_parts, TauCeti.Nat.Partition.ones_parts]
  have hsort : ∀ m : ℕ, (Multiset.replicate m (1 : ℕ)).sort (· ≥ ·) = List.replicate m 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Multiset.replicate_succ, Multiset.sort_cons _ _ _ (fun b hb ↦ by
        rcases Multiset.mem_replicate.mp hb with ⟨-, rfl⟩; exact le_rfl), ih, List.replicate_succ]
  rw [hsort (k + 1), hsort k, List.replicate_succ, List.getD_cons_succ]

/-! ### RSK and `(P, ω)`-partition decomposition (`[SW:cpm, eq (2)]`) -/

private theorem getD_zero_map {α β : Type*} (f : α → β) (L : List (List α)) :
    (L.map (List.map f)).getD 0 [] = (L.getD 0 []).map f := by
  cases L <;> simp

private theorem mem_centralizer_one_iff_wordRSKEquiv {w : List ℕ+} :
    w ∈ centralizer [(1 : ℕ+)] ↔
      ∀ c ∈ (wordRSKEquiv (w.map PNat.val)).1.cells,
        c.1 = 0 → (wordRSKEquiv (w.map PNat.val)).2.1 c.1 c.2 = 1 := by
  rw [mem_centralizer_one_iff_forall_row0]
  set w₀ := w.map PNat.val
  have htab : insertionTableau w₀ = (insertionTableau w).map (List.map PNat.val) :=
    insertionTableau_map_of_strictMono (fun a b h ↦ (PNat.coe_lt_coe a b).mpr h) w
  have hrow0 : (wordRSKEquiv w₀).2.1.toRows.getD 0 [] =
      ((insertionTableau w).getD 0 []).map PNat.val := by
    rw [toRows_wordRSKEquiv_snd_fst, ← insertionTableau_def, htab, getD_zero_map]
  constructor
  · intro h c hc hc0
    obtain ⟨i, j⟩ := c
    dsimp only at hc0
    subst hc0
    have hj : j < (wordRSKEquiv w₀).1.rowLen 0 :=
      YoungDiagram.mem_iff_lt_rowLen.mp ((YoungDiagram.mem_cells _).mp hc)
    have hmem : (wordRSKEquiv w₀).2.1 0 j ∈ (wordRSKEquiv w₀).2.1.toRows.getD 0 [] := by
      rw [(wordRSKEquiv w₀).2.1.getD_toRows 0, List.mem_ofFn]
      exact ⟨⟨j, hj⟩, rfl⟩
    rw [hrow0, List.mem_map] at hmem
    obtain ⟨x, hx, hval⟩ := hmem
    have hx1 : x = 1 := h x hx
    rw [hx1] at hval
    exact hval.symm
  · intro h x hx
    have hmem : (x : ℕ) ∈ (wordRSKEquiv w₀).2.1.toRows.getD 0 [] := by
      rw [hrow0, List.mem_map]
      exact ⟨x, hx, rfl⟩
    rw [(wordRSKEquiv w₀).2.1.getD_toRows 0, List.mem_ofFn] at hmem
    obtain ⟨⟨j, hj⟩, heq⟩ := hmem
    have hcell : (0, j) ∈ (wordRSKEquiv w₀).1.cells :=
      (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_rowLen.mpr hj)
    have h1 := h (0, j) hcell rfl
    rw [heq] at h1
    exact PNat.coe_injective h1

private def toPNatPos (x : ℕ) : ℕ+ :=
  if h : 0 < x then (⟨x, h⟩ : ℕ+) else 1

private theorem toPNatPos_val {x : ℕ} (hx : 1 ≤ x) : (toPNatPos x : ℕ) = x := by
  by_cases h : 0 < x
  · simp [toPNatPos, h]
  · omega

private theorem toPNatPos_pnat (x : ℕ+) : toPNatPos (x : ℕ) = x := by
  apply PNat.coe_injective
  exact toPNatPos_val x.pos

private def wordPNatEquivListNat (n m : ℕ) :
    {w : List ℕ+ // w.length = n ∧ (∀ x ∈ w, (x : ℕ) ≤ m) ∧ w ∈ centralizer [(1 : ℕ+)]} ≃
      {w : List ℕ // w.length = n ∧ (∀ x ∈ w, 1 ≤ x ∧ x ≤ m) ∧
        ∀ c ∈ (wordRSKEquiv w).1.cells, c.1 = 0 → (wordRSKEquiv w).2.1 c.1 c.2 = 1} where
  toFun w := ⟨w.1.map PNat.val, by simp [w.2.1],
    fun y hy ↦ by
      rw [List.mem_map] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨x.pos, w.2.2.1 x hx⟩,
    mem_centralizer_one_iff_wordRSKEquiv.mp w.2.2.2⟩
  invFun u := ⟨u.1.map toPNatPos,
    by simp [u.2.1],
    fun x hx ↦ by
      rw [List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      rw [toPNatPos_val (u.2.2.1 y hy).1]
      exact (u.2.2.1 y hy).2,
    by
      rw [mem_centralizer_one_iff_wordRSKEquiv]
      have hmap : (u.1.map toPNatPos).map PNat.val = u.1 := by
        rw [List.map_map]
        exact (List.map_congr_left fun y hy ↦ toPNatPos_val (u.2.2.1 y hy).1).trans (List.map_id _)
      rw [hmap]
      exact u.2.2.2⟩
  left_inv w := by
    apply Subtype.ext
    change (w.1.map PNat.val).map toPNatPos = w.1
    rw [List.map_map]
    exact (List.map_congr_left fun x _ ↦ toPNatPos_pnat x).trans (List.map_id _)
  right_inv u := by
    apply Subtype.ext
    change (u.1.map toPNatPos).map PNat.val = u.1
    rw [List.map_map]
    exact (List.map_congr_left fun y hy ↦ toPNatPos_val (u.2.2.1 y hy).1).trans (List.map_id _)

/-- **RSK decomposition of `c_{n,m}(1)` (`[SW:cpm, eq (2)]`)**: the count of length-`n` words in
`C(1)` with letters in `[m]` equals `∑ λ ⊢ n, g_m^λ * f^λ`, where `g_m^λ` counts semistandard
Young tableaux of shape `λ` with entries in `[m]` whose first row consists solely of `1`s. -/
theorem centralizerCard_one_eq_sum_ssyt (n m : ℕ) :
    centralizerCard n m [(1 : ℕ+)] =
      ∑ lam : n.Partition,
        Nat.card {P : SemistandardYoungTableau (YoungDiagram.ofPartition lam) //
          (∀ c ∈ (YoungDiagram.ofPartition lam).cells, 1 ≤ P c.1 c.2 ∧ P c.1 c.2 ≤ m) ∧
            ∀ c ∈ (YoungDiagram.ofPartition lam).cells, c.1 = 0 → P c.1 c.2 = 1} *
          TauCeti.standardCount (YoungDiagram.ofPartition lam) := by
  rw [centralizerCard_def, Nat.card_congr (wordPNatEquivListNat n m)]
  exact Plactic.card_words_Icc_of_diagram_tableau_pred n m
    (fun μ P ↦ ∀ c ∈ μ.cells, c.1 = 0 → P c.1 c.2 = 1)

private def ssytRowZeroOnesEquivShifted (μ : YoungDiagram) {m : ℕ} (hm : 1 ≤ m) :
    {P : SemistandardYoungTableau μ //
      (∀ c ∈ μ.cells, 1 ≤ P c.1 c.2 ∧ P c.1 c.2 ≤ m) ∧
        ∀ c ∈ μ.cells, c.1 = 0 → P c.1 c.2 = 1} ≃
      {T : SemistandardYoungTableau (dropFirstRow μ) //
        ∀ c ∈ (dropFirstRow μ).cells, 1 < T c.1 c.2 ∧ T c.1 c.2 ≤ m} where
  toFun P :=
    ⟨{ entry := fun i j ↦ P.1 (i + 1) j
       row_weak' := fun {i j₁ j₂} hj h₂ ↦
         P.1.row_weak hj (mem_dropFirstRow_iff.mp h₂)
       col_strict' := fun {i₁ i₂ j} hi h₂ ↦
         P.1.col_strict (Nat.succ_lt_succ hi) (mem_dropFirstRow_iff.mp h₂)
       zeros' := fun hnot ↦
         P.1.zeros (mt mem_dropFirstRow_iff.mpr hnot) },
      fun c hc ↦ by
        obtain ⟨i, j⟩ := c
        have hcμ : (i + 1, j) ∈ μ := mem_dropFirstRow_iff.mp ((YoungDiagram.mem_cells _).mp hc)
        have h0μ : (0, j) ∈ μ := μ.up_left_mem (Nat.zero_le _) le_rfl hcμ
        have h01 : P.1 0 j = 1 := P.2.2 (0, j) ((YoungDiagram.mem_cells _).mpr h0μ) rfl
        have hlt : P.1 0 j < P.1 (i + 1) j := P.1.col_strict (Nat.succ_pos i) hcμ
        have hle : P.1 (i + 1) j ≤ m :=
          (P.2.1 (i + 1, j) ((YoungDiagram.mem_cells _).mpr hcμ)).2
        change 1 < P.1 (i + 1) j ∧ P.1 (i + 1) j ≤ m
        omega⟩
  invFun T :=
    ⟨{ entry := fun i j ↦
          match i with
          | 0 => if (0, j) ∈ μ then 1 else 0
          | i' + 1 => T.1 i' j
       row_weak' := fun {i j₁ j₂} hj h₂ ↦ by
         cases i with
         | zero =>
           have h₁ := μ.up_left_mem le_rfl hj.le h₂
           simp [h₁, h₂]
         | succ i' =>
           exact T.1.row_weak hj (mem_dropFirstRow_iff.mpr h₂)
       col_strict' := fun {i₁ i₂ j} hi h₂ ↦ by
         cases i₂ with
         | zero => omega
         | succ i₂' =>
           have h₂' : (i₂', j) ∈ dropFirstRow μ := mem_dropFirstRow_iff.mpr h₂
           cases i₁ with
           | zero =>
             have h0μ : (0, j) ∈ μ := μ.up_left_mem (Nat.zero_le _) le_rfl h₂
             simpa [h0μ] using (T.2 (i₂', j) ((YoungDiagram.mem_cells _).mpr h₂')).1
           | succ i₁' =>
             exact T.1.col_strict (Nat.lt_of_succ_lt_succ hi) h₂'
       zeros' := fun {i j} hnot ↦ by
         cases i with
         | zero => simp [hnot]
         | succ i' => exact T.1.zeros (mt mem_dropFirstRow_iff.mp hnot) },
      ⟨fun c hc ↦ by
        obtain ⟨i, j⟩ := c
        have hcμ : (i, j) ∈ μ := (YoungDiagram.mem_cells _).mp hc
        cases i with
        | zero =>
          change 1 ≤ (if (0, j) ∈ μ then 1 else 0) ∧ (if (0, j) ∈ μ then 1 else 0) ≤ m
          rw [ite_eq_left hcμ]
          exact ⟨le_rfl, hm⟩
        | succ i' =>
          have h := T.2 (i', j) ((YoungDiagram.mem_cells _).mpr (mem_dropFirstRow_iff.mpr hcμ))
          dsimp only at h
          change 1 ≤ T.1 i' j ∧ T.1 i' j ≤ m
          omega,
      fun c hc hc0 ↦ by
        obtain ⟨i, j⟩ := c
        dsimp only at hc0
        subst hc0
        have hcμ : (0, j) ∈ μ := (YoungDiagram.mem_cells _).mp hc
        change (if (0, j) ∈ μ then 1 else 0) = 1
        rw [ite_eq_left hcμ]⟩⟩
  left_inv P := by
    apply Subtype.ext
    apply SemistandardYoungTableau.ext
    intro i j
    cases i with
    | zero =>
      change (if (0, j) ∈ μ then 1 else 0) = P.1 0 j
      by_cases h0 : (0, j) ∈ μ
      · rw [ite_eq_left h0, P.2.2 (0, j) ((YoungDiagram.mem_cells _).mpr h0) rfl]
      · rw [ite_eq_right h0, P.1.zeros h0]
    | succ i' => rfl
  right_inv T := by
    apply Subtype.ext
    apply SemistandardYoungTableau.ext
    intro i j
    rfl

/-- **Bounded-SSYT form of `[SW:cpm, eq (2)]`**: for `m ≥ 1`, `c_{n,m}(1)` equals
`∑ λ ⊢ n, Nat.card (BoundedSSYT (m - 1) (dropFirstRow λ)) * f^λ`. -/
theorem centralizerCard_one_eq_sum_boundedSSYT {n m : ℕ} (hm : 1 ≤ m) :
    centralizerCard n m [(1 : ℕ+)] =
      ∑ lam : n.Partition,
        Nat.card (TauCeti.BoundedSSYT (m - 1) (dropFirstRow (YoungDiagram.ofPartition lam))) *
          TauCeti.standardCount (YoungDiagram.ofPartition lam) := by
  rw [centralizerCard_one_eq_sum_ssyt]
  refine Finset.sum_congr rfl fun lam _ ↦ congrArg (· * _) ?_
  exact Nat.card_congr ((ssytRowZeroOnesEquivShifted (YoungDiagram.ofPartition lam) hm).trans
    (YoungDiagram.shiftedSSYTEquivBoundedSSYT (dropFirstRow (YoungDiagram.ofPartition lam)) 1 m))

/-- **`(P, ω)`-partition polynomial form of `[SW:cpm, eq (2)]`**: for `m ≥ 2`, `c_{n,m}(1)`
equals `∑ λ ⊢ n, f^λ * Ω_{λ'', ω_{λ''}}(m - 2)` where `λ'' = dropFirstRow λ` carries the
`OrderDual` cell order (`i' ≤ i, j' ≤ j`) and `YoungDiagram.rowRightToLeftLabeling`. -/
theorem centralizerCard_one_eq_sum_pPartitionPoly {n m : ℕ} (hm : 2 ≤ m) :
    (centralizerCard n m [(1 : ℕ+)] : ℚ) =
      ∑ lam : n.Partition,
        (TauCeti.standardCount (YoungDiagram.ofPartition lam) : ℚ) *
          (Order.pPartitionPoly
            (OrderDual ↥(dropFirstRow (YoungDiagram.ofPartition lam)).cells)
            (YoungDiagram.rowRightToLeftLabeling
              (dropFirstRow (YoungDiagram.ofPartition lam)))).eval
            ((m - 2 : ℕ) : ℚ) := by
  rw [centralizerCard_one_eq_sum_boundedSSYT (by omega), Nat.cast_sum]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [Nat.cast_mul, mul_comm, YoungDiagram.card_boundedSSYT_eq_pPartitionPoly _ (by omega),
    show m - 1 - 1 = m - 2 by omega]

end Papers.arxiv_2512_21401
