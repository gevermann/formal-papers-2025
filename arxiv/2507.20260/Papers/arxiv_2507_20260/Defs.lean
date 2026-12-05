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

public import PaperLib.AlgebraicGeometry.Enumerative.PfaffianDegree
public import PaperLib.Combinatorics.Enumerative.Partition
public import PaperLib.Combinatorics.Enumerative.FerrersRook.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Definitions, Ferrers Boards, Durfee Triangles, and Max-Rook Equivalence

This module formalizes the foundational definitions and structural results of N. Guru Sharan,
"Rook decomposition of the Partition function" (`arXiv:2507.20260v1`):

- Triangular numbers `triNum n = n * (n + 1) / 2`.
- The Durfee triangle size `durfeeTriangle` of a `YoungDiagram` and `partDurfeeTriangle` of a
  partition `p : Nat.Partition n` (largest `k` with `YoungDiagram.staircase k ≤ μ`).
- The max-rook number `maxRookBoard B` of a finite board `B : Finset (ℕ × ℕ)` and `maxRook p` of
  the Ferrers board `(YoungDiagram.ofPartition p).cells`.
- The fundamental equality `maxRook_eq_partDurfeeTriangle : maxRook p = partDurfeeTriangle p`.
- The extremal sequence `maxRookMax n` ($F(n)$), the decomposition counts `rookPartCount k n`
  ($R_k(n)$), the formal generating series `rookPartSeries R k` ($\mathscr{F}_k$), the rook
  decomposition identity `card_partition_eq_sum_rookPartCount` ($P(n) = \sum_{k=1}^n R_k(n)$ for
  $n \ge 1$), and the closed formula `rookPartCount_one_of_two_le` ($R_1(n) = 2$ for $n \ge 2$).

## Source correspondence

Source: `rook_paper_int_seq.tex` (`arXiv:2507.20260v1`):

- Section 1 (`Definitions and Notations`, L54–80) and Section 2 (`Introduction`, L81–265):
  `triNum`, `durfeeTriangle`, `partDurfeeTriangle`, `maxRookBoard`, `maxRook`,
  `maxRookBoard_cells_eq_durfeeTriangle`, `maxRook_eq_partDurfeeTriangle`, `maxRookMax`,
  `rookPartCount`, `rookPartSeries`, `rookPartCount_eq_zero_of_lt_triNum`,
  `card_partition_eq_sum_rookPartCount` (`\eqref{PR_j}`), `rookPartCount_one_one` &
  `rookPartCount_one_of_two_le` (`\eqref{R1E}`), and `maxRook_fiveThreeTwoOne` (Figure `ExPic`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_20260

open PaperLib
open scoped Finset

/-! ### Triangular numbers -/

/-- The `n`-th triangular number `t_n = n * (n + 1) / 2`. -/
def triNum (n : ℕ) : ℕ :=
  n * (n + 1) / 2

/-- Definitional unfolding of `triNum`. -/
theorem triNum_def (n : ℕ) : triNum n = n * (n + 1) / 2 := by
  rfl

@[simp]
theorem triNum_zero : triNum 0 = 0 := by
  rfl

@[simp]
theorem triNum_one : triNum 1 = 1 := by
  rfl

/-- Twice `triNum n` equals `n * (n + 1)`. -/
theorem two_mul_triNum (n : ℕ) : 2 * triNum n = n * (n + 1) := by
  rw [triNum_def]
  exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))

/-- Successor recurrence `triNum (n + 1) = triNum n + (n + 1)`. -/
theorem triNum_succ (n : ℕ) : triNum (n + 1) = triNum n + (n + 1) := by
  apply Nat.eq_of_mul_eq_mul_left two_pos
  rw [Nat.mul_add, two_mul_triNum, two_mul_triNum]
  ring

/-- The cardinality of `YoungDiagram.staircase n` equals `triNum n`. -/
theorem card_staircase_eq_triNum (n : ℕ) : (YoungDiagram.staircase n).card = triNum n := by
  rw [YoungDiagram.card_staircase, triNum_def]

/-- `triNum` is strictly monotone on `ℕ`. -/
theorem triNum_strictMono : StrictMono triNum := by
  intro a b hab
  induction b with
  | zero => omega
  | succ b ih =>
    rw [triNum_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hab with hlt | rfl
    · exact (ih hlt).trans_le (Nat.le_add_right _ _)
    · exact Nat.lt_add_of_pos_right (Nat.succ_pos _)

/-- `triNum` is monotone on `ℕ`. -/
theorem triNum_mono : Monotone triNum :=
  triNum_strictMono.monotone

@[simp]
theorem triNum_le_triNum_iff {a b : ℕ} : triNum a ≤ triNum b ↔ a ≤ b :=
  triNum_strictMono.le_iff_le

@[simp]
theorem triNum_lt_triNum_iff {a b : ℕ} : triNum a < triNum b ↔ a < b :=
  triNum_strictMono.lt_iff_lt

theorem le_triNum_self (n : ℕ) : n ≤ triNum n := by
  have h := two_mul_triNum n
  rcases n with _ | n
  · simp
  · nlinarith

/-- Every positive integer `n` lies in a unique triangular interval `[triNum m, triNum (m + 1))`
with `1 ≤ m`. -/
theorem exists_unique_triNum_interval {n : ℕ} (hn : 1 ≤ n) :
    ∃! m : ℕ, 1 ≤ m ∧ triNum m ≤ n ∧ n < triNum (m + 1) := by
  have hex : ∃ m : ℕ, n < triNum (m + 1) := ⟨n, by
    have h1 := le_triNum_self (n + 1)
    omega⟩
  let m := Nat.find hex
  have hm_lt : n < triNum (m + 1) := Nat.find_spec hex
  have hm_le : triNum m ≤ n := by
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · rw [hm0]; simp
    · have hmin : ¬ n < triNum ((m - 1) + 1) :=
        Nat.find_min hex (Nat.sub_lt hmpos Nat.zero_lt_one)
      rw [Nat.sub_add_cancel hmpos] at hmin
      exact Nat.le_of_not_lt hmin
  have hm_pos : 1 ≤ m := by
    by_contra! h0
    have hm0 : m = 0 := by omega
    rw [hm0] at hm_lt
    simp at hm_lt
    omega
  refine ⟨m, ⟨hm_pos, hm_le, hm_lt⟩, ?_⟩
  intro k ⟨_, hk1, hk2⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hkm : k + 1 ≤ m := hlt
    have htri := triNum_mono hkm
    omega
  · have hmk : m + 1 ≤ k := hgt
    have htri := triNum_mono hmk
    omega

/-! ### Durfee triangles of Young diagrams and integer partitions -/

/-- The **Durfee triangle size** `durfeeTriangle μ` of a Young diagram `μ`: the largest `k : ℕ`
such that `YoungDiagram.staircase k ≤ μ`. -/
def durfeeTriangle (μ : YoungDiagram) : ℕ :=
  (Finset.range (μ.card + 1)).sup fun k ↦
    if (YoungDiagram.staircase k).cells ⊆ μ.cells then k else 0

/-- Definitional unfolding of `durfeeTriangle`. -/
theorem durfeeTriangle_def (μ : YoungDiagram) :
    durfeeTriangle μ =
      (Finset.range (μ.card + 1)).sup fun k ↦
        if (YoungDiagram.staircase k).cells ⊆ μ.cells then k else 0 := by
  rfl

private theorem le_card_of_staircase_le {μ : YoungDiagram} {k : ℕ}
    (hk : YoungDiagram.staircase k ≤ μ) : k ≤ μ.card := by
  have h1 : k ≤ (YoungDiagram.staircase k).card := by
    rw [card_staircase_eq_triNum]
    exact le_triNum_self k
  have h2 : (YoungDiagram.staircase k).card ≤ μ.card :=
    Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hk)
  omega

/-- `k ≤ durfeeTriangle μ` holds if and only if `YoungDiagram.staircase k ≤ μ`. -/
@[simp]
theorem le_durfeeTriangle_iff {μ : YoungDiagram} {k : ℕ} :
    k ≤ durfeeTriangle μ ↔ YoungDiagram.staircase k ≤ μ := by
  constructor
  · intro hk
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp
    · have hsup_pos : 0 < durfeeTriangle μ := hkpos.trans_le hk
      rw [durfeeTriangle_def] at hk hsup_pos
      have hne : (Finset.range (μ.card + 1)).Nonempty :=
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
      obtain ⟨m, _, hm_eq⟩ := Finset.exists_mem_eq_sup (Finset.range (μ.card + 1)) hne
        (fun j ↦ if (YoungDiagram.staircase j).cells ⊆ μ.cells then j else 0)
      rw [hm_eq] at hk hsup_pos
      split_ifs at hsup_pos hk with hsub
      · have hkm : k ≤ m := hk
        exact (YoungDiagram.staircase_mono hkm).trans (YoungDiagram.cells_subset_iff.mp hsub)
      · omega
  · intro hk
    have hmem : k ∈ Finset.range (μ.card + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (le_card_of_staircase_le hk))
    have hle := Finset.le_sup (f := fun j ↦
      if (YoungDiagram.staircase j).cells ⊆ μ.cells then j else 0) hmem
    split_ifs at hle with hsub
    · exact hle
    · exact absurd (YoungDiagram.cells_subset_iff.mpr hk) hsub

/-- Row-length characterization of `durfeeTriangle`: `k ≤ durfeeTriangle μ` iff row `i` has length
at least `k - i` for all `i < k`. -/
theorem le_durfeeTriangle_iff_forall_rowLen {μ : YoungDiagram} {k : ℕ} :
    k ≤ durfeeTriangle μ ↔ ∀ i < k, k - i ≤ μ.rowLen i := by
  rw [le_durfeeTriangle_iff]
  constructor
  · intro h i hi
    have hmem : (i, k - i - 1) ∈ YoungDiagram.staircase k := by
      rw [YoungDiagram.mem_staircase_iff]
      omega
    exact YoungDiagram.mem_iff_lt_rowLen.mp (h hmem) |> fun hlt ↦ by omega
  · rintro h ⟨i, j⟩ hij
    rw [YoungDiagram.mem_staircase_iff] at hij
    have hi : i < k := by omega
    have hj : j < μ.rowLen i := by
      have := h i hi
      omega
    exact YoungDiagram.mem_iff_lt_rowLen.mpr hj

/-- Column-length characterization of `durfeeTriangle`: `k ≤ durfeeTriangle μ` iff column `j` has
length at least `k - j` for all `j < k`. -/
theorem le_durfeeTriangle_iff_forall_colLen {μ : YoungDiagram} {k : ℕ} :
    k ≤ durfeeTriangle μ ↔ ∀ j < k, k - j ≤ μ.colLen j := by
  rw [le_durfeeTriangle_iff]
  constructor
  · intro h j hj
    have hmem : (k - j - 1, j) ∈ YoungDiagram.staircase k := by
      rw [YoungDiagram.mem_staircase_iff]
      omega
    exact YoungDiagram.mem_iff_lt_colLen.mp (h hmem) |> fun hlt ↦ by omega
  · rintro h ⟨i, j⟩ hij
    rw [YoungDiagram.mem_staircase_iff] at hij
    have hj : j < k := by omega
    have hi : i < μ.colLen j := by
      have := h j hj
      omega
    exact YoungDiagram.mem_iff_lt_colLen.mpr hi

/-- The Durfee triangle of `μ` fits inside `μ`. -/
theorem staircase_durfeeTriangle_le (μ : YoungDiagram) :
    YoungDiagram.staircase (durfeeTriangle μ) ≤ μ :=
  le_durfeeTriangle_iff.mp le_rfl

/-- Strict bound: `durfeeTriangle μ < k` iff `¬ YoungDiagram.staircase k ≤ μ`. -/
theorem lt_durfeeTriangle_iff {μ : YoungDiagram} {k : ℕ} :
    k < durfeeTriangle μ ↔ YoungDiagram.staircase (k + 1) ≤ μ :=
  le_durfeeTriangle_iff

/-- Monotonicity of `durfeeTriangle` under Young diagram containment. -/
theorem durfeeTriangle_mono : Monotone durfeeTriangle := by
  intro μ ν h
  rw [le_durfeeTriangle_iff]
  exact (staircase_durfeeTriangle_le μ).trans h

/-- Transposition preserves `durfeeTriangle`. -/
@[simp]
theorem durfeeTriangle_transpose (μ : YoungDiagram) :
    durfeeTriangle μ.transpose = durfeeTriangle μ := by
  apply le_antisymm <;> rw [le_durfeeTriangle_iff]
  · calc
      YoungDiagram.staircase (durfeeTriangle μ.transpose)
        = (YoungDiagram.staircase (durfeeTriangle μ.transpose)).transpose :=
          (YoungDiagram.staircase_transpose _).symm
      _ ≤ μ.transpose.transpose := YoungDiagram.transpose_mono (staircase_durfeeTriangle_le _)
      _ = μ := μ.transpose_transpose
  · calc
      YoungDiagram.staircase (durfeeTriangle μ)
        = (YoungDiagram.staircase (durfeeTriangle μ)).transpose :=
          (YoungDiagram.staircase_transpose _).symm
      _ ≤ μ.transpose := YoungDiagram.transpose_mono (staircase_durfeeTriangle_le _)

/-- The triangular area `triNum (durfeeTriangle μ)` is at most `μ.card`. -/
theorem triNum_durfeeTriangle_le (μ : YoungDiagram) :
    triNum (durfeeTriangle μ) ≤ μ.card := by
  rw [← card_staircase_eq_triNum]
  exact Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr (staircase_durfeeTriangle_le μ))

@[simp]
theorem durfeeTriangle_bot : durfeeTriangle ⊥ = 0 := by
  have h := triNum_durfeeTriangle_le ⊥
  have hbot : (⊥ : YoungDiagram).card = 0 := Finset.card_eq_zero.mpr YoungDiagram.cells_bot
  rw [hbot, Nat.le_zero] at h
  by_contra! hpos
  have : 1 ≤ triNum (durfeeTriangle ⊥) := by
    calc
      1 = triNum 1 := triNum_one.symm
      _ ≤ triNum (durfeeTriangle ⊥) := triNum_mono (Nat.pos_of_ne_zero hpos)
  omega

@[simp]
theorem durfeeTriangle_eq_zero_iff {μ : YoungDiagram} :
    durfeeTriangle μ = 0 ↔ μ = ⊥ := by
  constructor
  · intro h
    ext ⟨i, j⟩
    simp only [YoungDiagram.mem_cells, YoungDiagram.notMem_bot, iff_false]
    intro hij
    have h00 : (0, 0) ∈ μ := μ.up_left_mem (Nat.zero_le i) (Nat.zero_le j) hij
    have h1 : YoungDiagram.staircase 1 ≤ μ := by
      rintro ⟨a, b⟩ hab
      rw [YoungDiagram.mem_staircase_iff] at hab
      obtain rfl : a = 0 := by omega
      obtain rfl : b = 0 := by omega
      exact h00
    have hle : 1 ≤ durfeeTriangle μ := le_durfeeTriangle_iff.mpr h1
    omega
  · rintro rfl
    exact durfeeTriangle_bot

/-- `μ.durfee ≤ durfeeTriangle μ`. -/
theorem durfee_le_durfeeTriangle (μ : YoungDiagram) : μ.durfee ≤ durfeeTriangle μ := by
  rw [le_durfeeTriangle_iff]
  rintro ⟨i, j⟩ hij
  rw [YoungDiagram.mem_staircase_iff] at hij
  exact YoungDiagram.le_durfee_iff_subset.mp le_rfl i (by omega) j (by omega)

/-- The **Durfee triangle size** `partDurfeeTriangle p` of an integer partition `p : n.Partition`,
defined as `durfeeTriangle (YoungDiagram.ofPartition p)`. -/
def partDurfeeTriangle {n : ℕ} (p : Nat.Partition n) : ℕ :=
  durfeeTriangle (YoungDiagram.ofPartition p)

/-- Definitional unfolding of `partDurfeeTriangle`. -/
theorem partDurfeeTriangle_def {n : ℕ} (p : Nat.Partition n) :
    partDurfeeTriangle p = durfeeTriangle (YoungDiagram.ofPartition p) := by
  rfl

@[simp]
theorem durfeeTriangle_ofPartition {n : ℕ} (p : Nat.Partition n) :
    durfeeTriangle (YoungDiagram.ofPartition p) = partDurfeeTriangle p := by
  rfl

theorem le_partDurfeeTriangle_iff {n k : ℕ} {p : Nat.Partition n} :
    k ≤ partDurfeeTriangle p ↔ YoungDiagram.staircase k ≤ YoungDiagram.ofPartition p :=
  le_durfeeTriangle_iff

@[simp]
theorem partDurfeeTriangle_conjugate {n : ℕ} (p : Nat.Partition n) :
    partDurfeeTriangle p.conjugate = partDurfeeTriangle p := by
  rw [partDurfeeTriangle_def, YoungDiagram.ofPartition_conjugate, durfeeTriangle_transpose,
    ← partDurfeeTriangle_def]

theorem triNum_partDurfeeTriangle_le {n : ℕ} (p : Nat.Partition n) :
    triNum (partDurfeeTriangle p) ≤ n := by
  simpa [YoungDiagram.card_ofPartition] using
    triNum_durfeeTriangle_le (YoungDiagram.ofPartition p)

@[simp]
theorem partDurfeeTriangle_eq_zero_iff {n : ℕ} (p : Nat.Partition n) :
    partDurfeeTriangle p = 0 ↔ n = 0 := by
  rw [partDurfeeTriangle_def, durfeeTriangle_eq_zero_iff]
  constructor
  · intro h
    have hc := YoungDiagram.card_ofPartition p
    rw [h] at hc
    exact hc.symm
  · rintro rfl
    ext ⟨i, j⟩
    simp only [YoungDiagram.mem_cells, YoungDiagram.notMem_bot, iff_false]
    intro hij
    have hlt := YoungDiagram.lt_durfee_iff.mpr
      ((YoungDiagram.ofPartition p).up_left_mem (Nat.zero_le i) (Nat.zero_le j) hij)
    have hsq := (YoungDiagram.ofPartition p).durfee_sq_le_card
    rw [YoungDiagram.card_ofPartition] at hsq
    nlinarith

/-! ### Max-rook number of a finite board and Ferrers boards -/

private lemma mem_rookPlacements_iff {B ψ : Finset (ℕ × ℕ)} :
    ψ ∈ RookBoard.rookPlacements B ↔ RookBoard.IsRookPlacement B ψ := by
  rw [RookBoard.rookPlacements_def, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨And.right, fun h ↦ ⟨((RookBoard.isRookPlacement_def B ψ).mp h).1, h⟩⟩

private lemma mem_rookPlacementsOfCard_iff {B : Finset (ℕ × ℕ)} {k : ℕ} {ψ : Finset (ℕ × ℕ)} :
    ψ ∈ RookBoard.rookPlacementsOfCard B k ↔
      RookBoard.IsRookPlacement B ψ ∧ ψ.card = k := by
  rw [RookBoard.rookPlacementsOfCard_def, Finset.mem_filter, mem_rookPlacements_iff]

private lemma isRookPlacement_empty (B : Finset (ℕ × ℕ)) :
    RookBoard.IsRookPlacement B ∅ :=
  (RookBoard.isRookPlacement_def B ∅).mpr
    ⟨Finset.empty_subset B, fun _ hc ↦ absurd hc (Finset.notMem_empty _)⟩

/-- The **max-rook number** `maxRookBoard B` of a finite board `B : Finset (ℕ × ℕ)`, defined as
the maximum number of pairwise non-attacking rooks that can be placed on `B`. -/
def maxRookBoard (B : Finset (ℕ × ℕ)) : ℕ :=
  (RookBoard.rookPlacements B).sup Finset.card

/-- Definitional unfolding of `maxRookBoard`. -/
theorem maxRookBoard_def (B : Finset (ℕ × ℕ)) :
    maxRookBoard B = (RookBoard.rookPlacements B).sup Finset.card := by
  rfl

/-- `k ≤ maxRookBoard B` iff there exists a `k`-rook non-attacking placement on `B`. -/
theorem le_maxRookBoard_iff {B : Finset (ℕ × ℕ)} {k : ℕ} :
    k ≤ maxRookBoard B ↔ ∃ ψ, RookBoard.IsRookPlacement B ψ ∧ ψ.card = k := by
  constructor
  · intro hk
    have hne : (RookBoard.rookPlacements B).Nonempty :=
      ⟨∅, mem_rookPlacements_iff.mpr (isRookPlacement_empty B)⟩
    obtain ⟨φ, hφ_mem, hφ_sup⟩ := Finset.exists_mem_eq_sup (RookBoard.rookPlacements B) hne
      Finset.card
    rw [maxRookBoard_def, hφ_sup] at hk
    have hrook : RookBoard.IsRookPlacement B φ := mem_rookPlacements_iff.mp hφ_mem
    obtain ⟨ψ, hψ_sub, hψ_card⟩ := Finset.exists_subset_card_eq hk
    exact ⟨ψ, hrook.subset hψ_sub, hψ_card⟩
  · rintro ⟨ψ, hψ, rfl⟩
    rw [maxRookBoard_def]
    exact Finset.le_sup (mem_rookPlacements_iff.mpr hψ)

/-- `k ≤ maxRookBoard B` iff the `k`-th rook number `RookBoard.rookNumber B k` is positive. -/
theorem le_maxRookBoard_iff_rookNumber_pos {B : Finset (ℕ × ℕ)} {k : ℕ} :
    k ≤ maxRookBoard B ↔ 0 < RookBoard.rookNumber B k := by
  rw [le_maxRookBoard_iff, RookBoard.rookNumber_def, Finset.card_pos, Finset.Nonempty]
  simp only [mem_rookPlacementsOfCard_iff]

@[simp]
theorem maxRookBoard_empty : maxRookBoard ∅ = 0 := by
  rw [maxRookBoard_def]
  have h : RookBoard.rookPlacements ∅ = {∅} := by
    ext ψ
    simp only [mem_rookPlacements_iff, RookBoard.isRookPlacement_def,
      Finset.subset_empty, Finset.mem_singleton]
    exact ⟨And.left, fun h ↦ by subst h; exact ⟨rfl, fun _ hc ↦ absurd hc (Finset.notMem_empty _)⟩⟩
  simp [h]

theorem maxRookBoard_le_card (B : Finset (ℕ × ℕ)) : maxRookBoard B ≤ B.card := by
  rw [maxRookBoard_def]
  refine Finset.sup_le fun ψ hψ ↦ ?_
  have hsub := ((RookBoard.isRookPlacement_def B ψ).mp (mem_rookPlacements_iff.mp hψ)).1
  exact Finset.card_le_card hsub

/-- The **max-rook number** `maxRook p` of an integer partition `p : n.Partition`, defined as the
max-rook number of its Ferrers board `(YoungDiagram.ofPartition p).cells`. -/
def maxRook {n : ℕ} (p : Nat.Partition n) : ℕ :=
  maxRookBoard (YoungDiagram.ofPartition p).cells

/-- Definitional unfolding of `maxRook`. -/
theorem maxRook_def {n : ℕ} (p : Nat.Partition n) :
    maxRook p = maxRookBoard (YoungDiagram.ofPartition p).cells := by
  rfl

theorem maxRook_le_self {n : ℕ} (p : Nat.Partition n) : maxRook p ≤ n := by
  rw [maxRook_def]
  exact (maxRookBoard_le_card _).trans_eq (YoungDiagram.card_ofPartition p)

/-! ### Fundamental equivalence: max-rook number equals Durfee triangle size -/

private lemma card_row_lt_le_of_rookPlacement {μ : YoungDiagram} {ψ : Finset (ℕ × ℕ)}
    (hψ : RookBoard.IsRookPlacement μ.cells ψ) (i : ℕ) :
    #(ψ.filter fun c ↦ i ≤ c.1) ≤ μ.rowLen i := by
  obtain ⟨hsub_cells, hnonatt⟩ := (RookBoard.isRookPlacement_def μ.cells ψ).mp hψ
  let S := ψ.filter fun c ↦ i ≤ c.1
  have hinj : Set.InjOn Prod.snd (S : Set (ℕ × ℕ)) := by
    intro c₁ hc₁ c₂ hc₂ hcol
    by_contra hne
    exact (hnonatt c₁ (Finset.mem_filter.mp hc₁).1 c₂ (Finset.mem_filter.mp hc₂).1 hne).2 hcol
  have hsub : S.image Prod.snd ⊆ Finset.range (μ.rowLen i) := by
    intro j hj
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hj
    have hmem : c ∈ μ := (YoungDiagram.mem_cells c).mp (hsub_cells (Finset.mem_filter.mp hc).1)
    have hci : i ≤ c.1 := (Finset.mem_filter.mp hc).2
    have him : (i, c.2) ∈ μ := μ.up_left_mem hci le_rfl hmem
    exact Finset.mem_range.mpr (YoungDiagram.mem_iff_lt_rowLen.mp him)
  calc
    #S = #(S.image Prod.snd) := (Finset.card_image_of_injOn hinj).symm
    _ ≤ #(Finset.range (μ.rowLen i)) := Finset.card_le_card hsub
    _ = μ.rowLen i := Finset.card_range _

private lemma rookPlacement_le_durfeeTriangle {μ : YoungDiagram} {ψ : Finset (ℕ × ℕ)}
    (hψ : RookBoard.IsRookPlacement μ.cells ψ) : ψ.card ≤ durfeeTriangle μ := by
  have hnonatt := ((RookBoard.isRookPlacement_def μ.cells ψ).mp hψ).2
  rw [le_durfeeTriangle_iff_forall_rowLen]
  intro i hi
  let ltSet := ψ.filter fun c ↦ c.1 < i
  let geSet := ψ.filter fun c ↦ i ≤ c.1
  have hinj_fst : Set.InjOn Prod.fst (ltSet : Set (ℕ × ℕ)) := by
    intro c₁ hc₁ c₂ hc₂ hrow
    by_contra hne
    exact (hnonatt c₁ (Finset.mem_filter.mp hc₁).1 c₂ (Finset.mem_filter.mp hc₂).1 hne).1 hrow
  have hlt_sub : ltSet.image Prod.fst ⊆ Finset.range i := by
    intro r hr
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hc).2
  have hlt_le : #ltSet ≤ i := by
    calc
      #ltSet = #(ltSet.image Prod.fst) := (Finset.card_image_of_injOn hinj_fst).symm
      _ ≤ #(Finset.range i) := Finset.card_le_card hlt_sub
      _ = i := Finset.card_range i
  have hdisj : Disjoint ltSet geSet := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    simp only [ltSet, geSet, Finset.mem_filter] at hc1 hc2
    omega
  have hunion : ltSet ∪ geSet = ψ := by
    ext c
    simp only [ltSet, geSet, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hc ↦ (lt_or_ge c.1 i).imp (fun hlt ↦ ⟨hc, hlt⟩) (fun hle ↦ ⟨hc, hle⟩)⟩
  have hsplit : #ltSet + #geSet = #ψ := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hge_le : #geSet ≤ μ.rowLen i := card_row_lt_le_of_rookPlacement hψ i
  omega

private lemma exists_rookPlacement_of_le_durfeeTriangle {μ : YoungDiagram} {k : ℕ}
    (hk : k ≤ durfeeTriangle μ) :
    ∃ ψ, RookBoard.IsRookPlacement μ.cells ψ ∧ ψ.card = k := by
  have htri : YoungDiagram.staircase k ≤ μ := le_durfeeTriangle_iff.mp hk
  let ψ : Finset (ℕ × ℕ) := (Finset.range k).image fun i ↦ (i, k - 1 - i)
  refine ⟨ψ, (RookBoard.isRookPlacement_def μ.cells ψ).mpr ⟨?_, ?_⟩, ?_⟩
  · intro c hc
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
    rw [Finset.mem_range] at hi
    rw [YoungDiagram.mem_cells]
    exact htri (YoungDiagram.mem_staircase_iff.mpr (by dsimp; omega))
  · intro c₁ hc₁ c₂ hc₂ hne
    obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp hc₁
    obtain ⟨i₂, hi₂, rfl⟩ := Finset.mem_image.mp hc₂
    rw [Finset.mem_range] at hi₁ hi₂
    have hi_ne : i₁ ≠ i₂ := fun h ↦ hne (by subst h; rfl)
    exact ⟨hi_ne, by dsimp; omega⟩
  · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_range]

/-- **Main structural equivalence**: on any Young diagram `μ`, the max-rook number of its cell
board `μ.cells` equals its Durfee triangle size `durfeeTriangle μ`. -/
theorem maxRookBoard_cells_eq_durfeeTriangle (μ : YoungDiagram) :
    maxRookBoard μ.cells = durfeeTriangle μ := by
  apply le_antisymm
  · rw [maxRookBoard_def]
    refine Finset.sup_le fun ψ hψ ↦ ?_
    exact rookPlacement_le_durfeeTriangle (mem_rookPlacements_iff.mp hψ)
  · rw [le_maxRookBoard_iff]
    exact exists_rookPlacement_of_le_durfeeTriangle le_rfl

/-- **Main equivalence on partitions**: for every partition `p : n.Partition`, its max-rook number
`maxRook p` equals its Durfee triangle size `partDurfeeTriangle p`. -/
theorem maxRook_eq_partDurfeeTriangle {n : ℕ} (p : Nat.Partition n) :
    maxRook p = partDurfeeTriangle p :=
  maxRookBoard_cells_eq_durfeeTriangle (YoungDiagram.ofPartition p)

@[simp]
theorem maxRook_conjugate {n : ℕ} (p : Nat.Partition n) :
    maxRook p.conjugate = maxRook p := by
  rw [maxRook_eq_partDurfeeTriangle, maxRook_eq_partDurfeeTriangle, partDurfeeTriangle_conjugate]

/-! ### Central functions `F(n)`, `R_k(n)`, and `\mathscr{F}_k` -/

/-- The maximum max-rook number `maxRookMax n` over all partitions of `n`, with convention
`maxRookMax 0 = 1`. -/
def maxRookMax (n : ℕ) : ℕ :=
  if n = 0 then 1 else (Finset.univ : Finset (Nat.Partition n)).sup maxRook

/-- Definitional unfolding of `maxRookMax`. -/
theorem maxRookMax_def (n : ℕ) :
    maxRookMax n =
      if n = 0 then 1 else (Finset.univ : Finset (Nat.Partition n)).sup maxRook := by
  rfl

@[simp]
theorem maxRookMax_zero : maxRookMax 0 = 1 := by
  rfl

theorem maxRookMax_eq_sup {n : ℕ} (hn : 1 ≤ n) :
    maxRookMax n = (Finset.univ : Finset (Nat.Partition n)).sup maxRook := by
  rw [maxRookMax_def]
  split_ifs with h
  · omega
  · rfl

theorem maxRookMax_le_self {n : ℕ} (hn : 1 ≤ n) : maxRookMax n ≤ n := by
  rw [maxRookMax_eq_sup hn]
  exact Finset.sup_le fun p _ ↦ maxRook_le_self p

/-- The number `rookPartCount k n` of partitions of `n` whose Ferrers board has max-rook number
`k`. -/
def rookPartCount (k n : ℕ) : ℕ :=
  #((Finset.univ : Finset (Nat.Partition n)).filter fun p ↦ maxRook p = k)

/-- Definitional unfolding of `rookPartCount`. -/
theorem rookPartCount_def (k n : ℕ) :
    rookPartCount k n =
      #((Finset.univ : Finset (Nat.Partition n)).filter fun p ↦ maxRook p = k) := by
  rfl

/-- Characterization of `rookPartCount k n` by Durfee triangle size. -/
theorem rookPartCount_eq_card_filter_partDurfeeTriangle (k n : ℕ) :
    rookPartCount k n =
      #((Finset.univ : Finset (Nat.Partition n)).filter fun p ↦ partDurfeeTriangle p = k) := by
  rw [rookPartCount_def]
  simp_rw [maxRook_eq_partDurfeeTriangle]

/-- The formal power series $\sum_{n=1}^{\infty} R_k(n) X^n \in R\llbracket X \rrbracket$. -/
noncomputable def rookPartSeries (R : Type*) [Semiring R] (k : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else (rookPartCount k n : R)

/-- Definitional unfolding of `rookPartSeries`. -/
theorem rookPartSeries_def (R : Type*) [Semiring R] (k : ℕ) :
    rookPartSeries R k =
      PowerSeries.mk fun n ↦ if n = 0 then 0 else (rookPartCount k n : R) := by
  rfl

@[simp]
theorem coeff_rookPartSeries_zero (R : Type*) [Semiring R] (k : ℕ) :
    (rookPartSeries R k).coeff 0 = 0 := by
  rw [rookPartSeries_def, PowerSeries.coeff_mk]
  simp

@[simp]
theorem coeff_rookPartSeries_succ (R : Type*) [Semiring R] (k n : ℕ) :
    (rookPartSeries R k).coeff (n + 1) = (rookPartCount k (n + 1) : R) := by
  rw [rookPartSeries_def, PowerSeries.coeff_mk]
  simp

theorem coeff_rookPartSeries_of_pos (R : Type*) [Semiring R] (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (rookPartSeries R k).coeff n = (rookPartCount k n : R) := by
  rw [rookPartSeries_def, PowerSeries.coeff_mk]
  split_ifs with h
  · omega
  · rfl

@[simp]
theorem map_rookPartSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (k : ℕ) :
    PowerSeries.map f (rookPartSeries R k) = rookPartSeries S k := by
  ext n
  rcases n with _ | n
  · simp
  · simp

/-- For `k ≥ 1`, `rookPartCount k 0 = 0`. -/
@[simp]
theorem rookPartCount_zero_of_pos {k : ℕ} (hk : 1 ≤ k) : rookPartCount k 0 = 0 := by
  rw [rookPartCount_eq_card_filter_partDurfeeTriangle, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  intro p _ hp
  have h0 : partDurfeeTriangle p = 0 := (partDurfeeTriangle_eq_zero_iff p).mpr rfl
  omega

/-- For `k ≥ 1`, `coeff n (rookPartSeries R k) = rookPartCount k n` holds for all `n : ℕ`
(including `n = 0`). -/
theorem coeff_rookPartSeries_of_one_le (R : Type*) [Semiring R] {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (rookPartSeries R k).coeff n = (rookPartCount k n : R) := by
  rcases n with _ | n
  · simp [rookPartCount_zero_of_pos hk]
  · simp

/-- Vanishing below triangular numbers: `R_k(n) = 0` whenever `n < t_k`. -/
theorem rookPartCount_eq_zero_of_lt_triNum {k n : ℕ} (hn : n < triNum k) :
    rookPartCount k n = 0 := by
  rw [rookPartCount_eq_card_filter_partDurfeeTriangle, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  intro p _ hp
  have hle := triNum_partDurfeeTriangle_le p
  rw [hp] at hle
  omega

/-- **Rook decomposition of the partition function**: for all `n ≥ 1`,
`Fintype.card n.Partition = ∑ k ∈ Finset.Icc 1 n, rookPartCount k n`. -/
theorem card_partition_eq_sum_rookPartCount {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card n.Partition = ∑ k ∈ Finset.Icc 1 n, rookPartCount k n := by
  rw [← Finset.card_univ]
  have hmaps : ∀ p ∈ (Finset.univ : Finset (Nat.Partition n)), maxRook p ∈ Finset.Icc 1 n := by
    intro p _
    rw [Finset.mem_Icc]
    have hpos : 1 ≤ maxRook p := by
      rw [maxRook_eq_partDurfeeTriangle]
      by_contra! h0
      have hp0 : partDurfeeTriangle p = 0 := by omega
      rw [partDurfeeTriangle_eq_zero_iff] at hp0
      omega
    exact ⟨hpos, maxRook_le_self p⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [rookPartCount_def]

/-! ### Exact values of `R_1(n)` (`\eqref{R1E}`) and Figure 1 witness -/

private lemma rowLen_one_ofPartition_ones (n i : ℕ) :
    (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones n)).rowLen i =
      if i < n then 1 else 0 := by
  rw [YoungDiagram.rowLen_ofPartition, TauCeti.Nat.Partition.ones_parts]
  have hsort : (Multiset.replicate n 1).sort (· ≥ ·) = List.replicate n 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Multiset.replicate_succ, Multiset.sort_cons _ _ _
        (fun b hb ↦ by rw [(Multiset.mem_replicate.mp hb).2]), ih]
      rfl
  rw [hsort]
  split_ifs with hi
  · simp [hi]
  · rw [List.getD_eq_default _ _ (by simp; omega)]

private lemma rowLen_zero_ofPartition_indiscrete {n : ℕ} (hn : 1 ≤ n) :
    (YoungDiagram.ofPartition (Nat.Partition.indiscrete n)).rowLen 0 = n := by
  rw [YoungDiagram.rowLen_ofPartition, Nat.Partition.indiscrete_parts (by omega)]
  simp

private lemma partDurfeeTriangle_eq_one_iff {n : ℕ} (hn : 1 ≤ n) (p : Nat.Partition n) :
    partDurfeeTriangle p = 1 ↔
      p = Nat.Partition.indiscrete n ∨ p = TauCeti.Nat.Partition.ones n := by
  have hge1 : 1 ≤ partDurfeeTriangle p := by
    by_contra! h0
    have hp0 : partDurfeeTriangle p = 0 := by omega
    rw [partDurfeeTriangle_eq_zero_iff] at hp0
    omega
  constructor
  · intro hp1
    have hnot2 : ¬ 2 ≤ partDurfeeTriangle p := by omega
    rw [le_partDurfeeTriangle_iff, ← le_durfeeTriangle_iff,
      le_durfeeTriangle_iff_forall_rowLen] at hnot2
    push Not at hnot2
    obtain ⟨i, hi, hlt⟩ := hnot2
    have hcases : i = 0 ∨ i = 1 := by omega
    rcases hcases with rfl | rfl
    · right
      apply YoungDiagram.ofPartition_injective
      ext ⟨r, c⟩
      rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
        YoungDiagram.mem_iff_lt_rowLen, rowLen_one_ofPartition_ones]
      have h0 : (YoungDiagram.ofPartition p).rowLen 0 ≤ 1 := by omega
      have hanti : ∀ k, (YoungDiagram.ofPartition p).rowLen k ≤ 1 := fun k ↦
        ((YoungDiagram.ofPartition p).rowLen_anti 0 k (Nat.zero_le k)).trans h0
      have hsum : ∑ k ∈ Finset.range ((YoungDiagram.ofPartition p).colLen 0),
          (YoungDiagram.ofPartition p).rowLen k = n := by
        rw [← YoungDiagram.card_eq_sum_range_rowLen _ le_rfl, YoungDiagram.card_ofPartition]
      have hpos : ∀ k < (YoungDiagram.ofPartition p).colLen 0,
          (YoungDiagram.ofPartition p).rowLen k = 1 := by
        intro k hk
        have h1 : 1 ≤ (YoungDiagram.ofPartition p).rowLen k :=
          Nat.succ_le_of_lt
            (YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hk))
        have h2 := hanti k
        omega
      have hcol : (YoungDiagram.ofPartition p).colLen 0 = n := by
        calc
          (YoungDiagram.ofPartition p).colLen 0
            = ∑ _k ∈ Finset.range ((YoungDiagram.ofPartition p).colLen 0), 1 := by simp
          _ = ∑ k ∈ Finset.range ((YoungDiagram.ofPartition p).colLen 0),
              (YoungDiagram.ofPartition p).rowLen k :=
            Finset.sum_congr rfl fun k hk ↦ (hpos k (Finset.mem_range.mp hk)).symm
          _ = n := hsum
      split_ifs with hr
      · rw [hpos r (by omega)]
      · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)]
    · left
      have h1 : (YoungDiagram.ofPartition p).rowLen 1 = 0 := by omega
      have hcol : (YoungDiagram.ofPartition p).colLen 0 ≤ 1 := by
        by_contra! hgt
        have hmem : (1, 0) ∈ YoungDiagram.ofPartition p := YoungDiagram.mem_iff_lt_colLen.mpr hgt
        have hlen := YoungDiagram.mem_iff_lt_rowLen.mp hmem
        omega
      have hcard : (YoungDiagram.ofPartition p).rowLens.length ≤ 1 := by
        rwa [YoungDiagram.length_rowLens]
      have hpos : 0 < (YoungDiagram.ofPartition p).rowLens.length := by
        rw [YoungDiagram.length_rowLens]
        by_contra! h0
        have heq0 : (YoungDiagram.ofPartition p).colLen 0 = 0 := by omega
        have hcard0 := YoungDiagram.card_eq_sum_range_rowLen (YoungDiagram.ofPartition p)
          (by omega : (YoungDiagram.ofPartition p).colLen 0 ≤ 0)
        simp [YoungDiagram.card_ofPartition] at hcard0
        omega
      have hlen1 : (YoungDiagram.ofPartition p).rowLens.length = 1 := by omega
      ext1
      rw [Nat.Partition.indiscrete_parts (by omega)]
      have hsort : p.parts.sort (· ≥ ·) = [n] := by
        rw [← YoungDiagram.rowLens_ofPartition_eq_sort_parts]
        have hsum : (YoungDiagram.ofPartition p).rowLens.sum = n := by
          rw [YoungDiagram.sum_rowLens_eq_card, YoungDiagram.card_ofPartition]
        rcases hlist : (YoungDiagram.ofPartition p).rowLens with _ | ⟨x, xs⟩
        · rw [hlist] at hlen1; simp at hlen1
        · rw [hlist] at hlen1 hsum
          have hxs : xs = [] := List.length_eq_zero_iff.mp (by simpa using hlen1)
          subst hxs
          simp at hsum
          simp [hsum]
      have hcoe : (p.parts : Multiset ℕ) = ↑(p.parts.sort (· ≥ ·)) :=
        (Multiset.sort_eq p.parts (· ≥ ·)).symm
      rw [hcoe, hsort]
      rfl
  · rintro (rfl | rfl)
    · apply le_antisymm _ hge1
      by_contra! hgt
      have h2 := le_partDurfeeTriangle_iff.mp hgt
      have hmem : (1, 0) ∈ YoungDiagram.ofPartition (Nat.Partition.indiscrete n) :=
        h2 (YoungDiagram.mem_staircase_iff.mpr (by decide))
      have hcol := YoungDiagram.colLen_ofPartition_indiscrete_le_one n
      have hlt := YoungDiagram.mem_iff_lt_colLen.mp hmem
      omega
    · apply le_antisymm _ hge1
      by_contra! hgt
      have h2 := le_partDurfeeTriangle_iff.mp hgt
      have hmem : (0, 1) ∈ YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones n) :=
        h2 (YoungDiagram.mem_staircase_iff.mpr (by decide))
      have hrow := YoungDiagram.rowLen_ofPartition_ones_le_one n 0
      have hlt := YoungDiagram.mem_iff_lt_rowLen.mp hmem
      omega

@[simp]
theorem rookPartCount_one_one : rookPartCount 1 1 = 1 := by
  rw [rookPartCount_eq_card_filter_partDurfeeTriangle]
  have h : ((Finset.univ : Finset (Nat.Partition 1)).filter fun p ↦ partDurfeeTriangle p = 1) =
      Finset.univ := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rw [partDurfeeTriangle_eq_one_iff le_rfl]
    left
    exact Subsingleton.elim _ _
  rw [h, Finset.card_univ, Fintype.card_unique]

/-- Exact formula for max-rook `1` partitions: `rookPartCount 1 n = 2` for all `n ≥ 2`. -/
theorem rookPartCount_one_of_two_le {n : ℕ} (hn : 2 ≤ n) : rookPartCount 1 n = 2 := by
  rw [rookPartCount_eq_card_filter_partDurfeeTriangle]
  have hne : Nat.Partition.indiscrete n ≠ TauCeti.Nat.Partition.ones n := by
    intro heq
    have h1 := congrArg (fun p ↦ (YoungDiagram.ofPartition p).rowLen 0) heq
    rw [rowLen_zero_ofPartition_indiscrete (by omega), rowLen_one_ofPartition_ones] at h1
    split_ifs at h1 <;> omega
  have hset : ((Finset.univ : Finset (Nat.Partition n)).filter fun p ↦ partDurfeeTriangle p = 1) =
      {Nat.Partition.indiscrete n, TauCeti.Nat.Partition.ones n} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact partDurfeeTriangle_eq_one_iff (by omega) p
  rw [hset, Finset.card_pair hne]

/-! ### Figure 1 (`ExPic`) witness: `(5, 3, 2, 1)` of `11` -/

/-- The partition `(5, 3, 2, 1)` of `11` has Durfee square side length `2`, Durfee triangle size
`4`, and max-rook number `4`. -/
theorem maxRook_fiveThreeTwoOne :
    let p : Nat.Partition 11 := Nat.Partition.ofSums 11 {5, 3, 2, 1} rfl
    p.durfee = 2 ∧ partDurfeeTriangle p = 4 ∧ maxRook p = 4 := by
  intro p
  have hparts : p.parts = ({5, 3, 2, 1} : Multiset ℕ) := by
    ext x
    rcases eq_or_ne x 0 with rfl | hx
    · simp [p]
    · exact Nat.Partition.count_ofSums_of_ne_zero rfl hx
  have hsort : p.parts.sort (· ≥ ·) = [5, 3, 2, 1] := by
    rw [hparts, Multiset.insert_eq_cons, Multiset.sort_cons _ _ _ (by simp),
      Multiset.insert_eq_cons, Multiset.sort_cons _ _ _ (by simp),
      Multiset.insert_eq_cons, Multiset.sort_cons _ _ _ (by simp),
      Multiset.sort_singleton]
  have hrow : ∀ i : ℕ, (YoungDiagram.ofPartition p).rowLen i = [5, 3, 2, 1].getD i 0 := fun i ↦ by
    rw [YoungDiagram.rowLen_ofPartition, hsort]
  have hdur : p.durfee = 2 := by
    rw [Nat.Partition.durfee_def]
    apply le_antisymm
    · by_contra! hgt
      have hmem : (2, 2) ∈ YoungDiagram.ofPartition p := YoungDiagram.lt_durfee_iff.mp hgt
      have hlen := YoungDiagram.mem_iff_lt_rowLen.mp hmem
      rw [hrow 2] at hlen
      simp at hlen
    · rw [YoungDiagram.le_durfee_iff_subset]
      intro i hi j hj
      rw [YoungDiagram.mem_iff_lt_rowLen, hrow]
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp <;> omega
  have htri : partDurfeeTriangle p = 4 := by
    rw [partDurfeeTriangle_def]
    apply le_antisymm
    · by_contra! hgt
      have h5 : ∀ i < 5, 5 - i ≤ (YoungDiagram.ofPartition p).rowLen i :=
        le_durfeeTriangle_iff_forall_rowLen.mp hgt
      have h1 := h5 1 (by decide)
      rw [hrow 1] at h1
      simp at h1
    · rw [le_durfeeTriangle_iff_forall_rowLen]
      intro i hi
      rw [hrow]
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> simp
  exact ⟨hdur, htri, (maxRook_eq_partDurfeeTriangle p).trans htri⟩

end Papers.arxiv_2507_20260
