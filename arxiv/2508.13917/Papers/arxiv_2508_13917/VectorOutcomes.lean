module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Ferreri, Pamela E. Harris, Lucy
   Martinez, Eric Swartz, "Enumerating Vector Parking Functions and their Outcomes Based on
   Specified Lucky Cars", arXiv:2508.13917, https://arxiv.org/abs/2508.13917. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13917.VectorOutcomeCharacterization
public import PaperLib.Combinatorics.Derangements.Excedance
public import Mathlib.Data.Nat.Choose.Multinomial

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Vector Parking Outcomes for Distinct-Entry Vectors and Unavailable Spots

This module formalizes distinct-entry `u`-parking outcome enumeration from
Ferreri–Harris–Martinez–Swartz (`arXiv:2508.13917`), counting distinct outcomes of `u`-parking
functions with `k` lucky cars when `m` spots on `[1, n + m]` are unavailable, its classical
specialization (`m = 0`), and concrete vector parking outcome examples. All results are proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_13917.availableSpots`, `Papers.arxiv_2508_13917.availableVector`,
  `Papers.arxiv_2508_13917.gapLengths`:
  strictly increasing vector of `n` available spots avoiding `s : Fin m → ℕ`, and contiguous
  available-spot block lengths `δ : Fin (m + 1) → ℕ`.
* `Papers.arxiv_2508_13917.uOutcomesExact`, `Papers.arxiv_2508_13917.forcedLuckyCars`,
  `Papers.arxiv_2508_13917.card_uOutcomesExact_unavailable`:
  multinomial–Eulerian count of distinct outcomes with `k` lucky cars for `availableVector s`.
* `Papers.arxiv_2508_13917.availableVector_empty`,
  `Papers.arxiv_2508_13917.card_uOutcomesExact_empty`:
  classical staircase specialization (`m = 0`) recovering the Eulerian number prefix sum.
* `Papers.arxiv_2508_13917.example_figure1_uOutcome`,
  `Papers.arxiv_2508_13917.example_uOutcome_lucky_1_1_3_3_3`,
  `Papers.arxiv_2508_13917.example_non_uOutcomeSet_2_3_5_5`,
  `Papers.arxiv_2508_13917.example_parkingCompletions_2_4_6`,
  `Papers.arxiv_2508_13917.example_shared_uOutcome_1_2_3_5`:
  concrete vector parking outcome and lucky-set examples.

## Source correspondence

* `Article.tex` (`arXiv:2508.13917`):
  - Section 1 (`L204–242`): `example_figure1_uOutcome`.
  - Section 3 (`L609–624`, Examples 3.5 `\label{ex:outcome def and lucky}` & 3.6):
    `example_uOutcome_lucky_1_1_3_3_3`, `example_non_uOutcomeSet_2_3_5_5`.
  - Section 3.1 (`L659–750`, Examples 3.8 & 3.9 `\label{ex: same outcome}`,
    Theorem 3.10 `\label{thm:outcomes with m unavailable spots}`, & Classical Remark):
    `availableSpots`, `availableVector`, `gapLengths`, `uOutcomesExact`,
    `card_uOutcomesExact_unavailable`, `availableVector_empty`, `card_uOutcomesExact_empty`,
    `example_parkingCompletions_2_4_6`, `example_shared_uOutcome_1_2_3_5`.
-/

public section

namespace Papers.arxiv_2508_13917

open Combinatorics

/-! ### Distinct-entry vectors from unavailable spots and block gap lengths -/

section AvailableAndGaps

/-- The finset of `n` available spots in `[1, n + m]` avoiding `s : Fin m → ℕ`. -/
def availableSpots (n m : ℕ) (s : Fin m → ℕ) : Finset ℕ :=
  Finset.Icc 1 (n + m) \ Finset.univ.image s

/-- Definitional unfolding of `availableSpots`. -/
theorem availableSpots_def (n m : ℕ) (s : Fin m → ℕ) :
    availableSpots n m s = Finset.Icc 1 (n + m) \ Finset.univ.image s := by rfl

/-- Membership characterization for `availableSpots`. -/
@[simp, grind =]
theorem mem_availableSpots (n m : ℕ) (s : Fin m → ℕ) (t : ℕ) :
    t ∈ availableSpots n m s ↔ 1 ≤ t ∧ t ≤ n + m ∧ t ∉ Finset.univ.image s := by
  simp [availableSpots_def, and_assoc]

/-- When `s : Fin m → ℕ` is strictly increasing inside `[1, n + m]`, `availableSpots n m s` has
cardinality `n`. -/
theorem card_availableSpots {n m : ℕ} (s : Fin m → ℕ) (hs_mono : StrictMono s)
    (hs_bounds : ∀ j : Fin m, 1 ≤ s j ∧ s j ≤ n + m) :
    (availableSpots n m s).card = n := by
  rw [availableSpots_def, Finset.card_sdiff_of_subset]
  · rw [Nat.card_Icc, Finset.card_image_of_injective _ hs_mono.injective, Finset.card_univ,
      Fintype.card_fin]
    omega
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    exact Finset.mem_Icc.mpr (hs_bounds j)

/-- The strictly increasing vector `u : Fin n → ℕ` enumerating the `n` available spots in
`[1, n + m]` outside `s : Fin m → ℕ`. -/
def availableVector {n m : ℕ} (s : Fin m → ℕ) (hs_mono : StrictMono s)
    (hs_bounds : ∀ j : Fin m, 1 ≤ s j ∧ s j ≤ n + m) : Fin n → ℕ :=
  fun i ↦ ((availableSpots n m s).orderIsoOfFin (card_availableSpots s hs_mono hs_bounds) i).1

/-- Definitional unfolding of `availableVector`. -/
theorem availableVector_def {n m : ℕ} (s : Fin m → ℕ) (hs_mono : StrictMono s)
    (hs_bounds : ∀ j : Fin m, 1 ≤ s j ∧ s j ≤ n + m) :
    availableVector s hs_mono hs_bounds =
      fun i ↦ ((availableSpots n m s).orderIsoOfFin
        (card_availableSpots s hs_mono hs_bounds) i).1 := by rfl

/-- Every entry of `availableVector s` lies in `availableSpots n m s`. -/
theorem availableVector_mem {n m : ℕ} (s : Fin m → ℕ) (hs_mono : StrictMono s)
    (hs_bounds : ∀ j : Fin m, 1 ≤ s j ∧ s j ≤ n + m) (i : Fin n) :
    availableVector s hs_mono hs_bounds i ∈ availableSpots n m s :=
  ((availableSpots n m s).orderIsoOfFin (card_availableSpots s hs_mono hs_bounds) i).2

/-- Every entry of `availableVector s` is at least `1`. -/
theorem availableVector_pos {n m : ℕ} (s : Fin m → ℕ) (hs_mono : StrictMono s)
    (hs_bounds : ∀ j : Fin m, 1 ≤ s j ∧ s j ≤ n + m) (i : Fin n) :
    1 ≤ availableVector s hs_mono hs_bounds i :=
  ((mem_availableSpots n m s _).mp (availableVector_mem s hs_mono hs_bounds i)).1

/-- Every entry of `availableVector s` is at most `n + m`. -/
theorem availableVector_le {n m : ℕ} (s : Fin m → ℕ) (hs_mono : StrictMono s)
    (hs_bounds : ∀ j : Fin m, 1 ≤ s j ∧ s j ≤ n + m) (i : Fin n) :
    availableVector s hs_mono hs_bounds i ≤ n + m :=
  ((mem_availableSpots n m s _).mp (availableVector_mem s hs_mono hs_bounds i)).2.1

/-- `availableVector s` is strictly increasing. -/
theorem strictMono_availableVector {n m : ℕ} (s : Fin m → ℕ) (hs_mono : StrictMono s)
    (hs_bounds : ∀ j : Fin m, 1 ≤ s j ∧ s j ≤ n + m) :
    StrictMono (availableVector s hs_mono hs_bounds) := fun _ _ hij ↦
  ((availableSpots n m s).orderIsoOfFin (card_availableSpots s hs_mono hs_bounds)).strictMono hij

/-- `availableVector s` is monotone. -/
theorem monotone_availableVector {n m : ℕ} (s : Fin m → ℕ) (hs_mono : StrictMono s)
    (hs_bounds : ∀ j : Fin m, 1 ≤ s j ∧ s j ≤ n + m) :
    Monotone (availableVector s hs_mono hs_bounds) :=
  (strictMono_availableVector s hs_mono hs_bounds).monotone

/-- Spot capacity for `availableVector s` is `1` on `[1, n + m] \ range s` and `0` elsewhere. -/
@[simp, grind =]
theorem spotCapacity_availableVector {n m : ℕ} (s : Fin m → ℕ) (hs_mono : StrictMono s)
    (hs_bounds : ∀ j : Fin m, 1 ≤ s j ∧ s j ≤ n + m) (t : ℕ) :
    spotCapacity (availableVector s hs_mono hs_bounds) t =
      if 1 ≤ t ∧ t ≤ n + m ∧ t ∉ Finset.univ.image s then 1 else 0 := by
  rw [spotCapacity_def]
  let iso := (availableSpots n m s).orderIsoOfFin (card_availableSpots s hs_mono hs_bounds)
  split_ifs with ht
  · have hmem : t ∈ availableSpots n m s := (mem_availableSpots n m s t).mpr ht
    rw [Finset.card_eq_one]
    refine ⟨iso.symm ⟨t, hmem⟩, ?_⟩
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hi ↦ iso.injective (Subtype.ext (hi.trans
      (congrArg Subtype.val (iso.apply_symm_apply ⟨t, hmem⟩)).symm)),
      fun hi ↦ hi ▸ congrArg Subtype.val (iso.apply_symm_apply ⟨t, hmem⟩)⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun i _ hti ↦ ht ((mem_availableSpots n m s t).mp
      (hti ▸ availableVector_mem s hs_mono hs_bounds i))

/-- Every spot in `availableSpots n m s` is at most `maxSpot (availableVector s ...)`. -/
theorem mem_availableSpots_le_maxSpot {n m : ℕ} (s : Fin m → ℕ) (hs_mono : StrictMono s)
    (hs_bounds : ∀ j : Fin m, 1 ≤ s j ∧ s j ≤ n + m) {t : ℕ}
    (ht : t ∈ availableSpots n m s) :
    t ≤ maxSpot (availableVector s hs_mono hs_bounds) := by
  let iso := (availableSpots n m s).orderIsoOfFin (card_availableSpots s hs_mono hs_bounds)
  have hle := le_maxSpot (availableVector s hs_mono hs_bounds) (iso.symm ⟨t, ht⟩)
  have heq : availableVector s hs_mono hs_bounds (iso.symm ⟨t, ht⟩) = t :=
    congrArg Subtype.val (iso.apply_symm_apply ⟨t, ht⟩)
  exact heq ▸ hle

/-- Lower open endpoint of the `j`-th gap block (`0` for `j = 0`, `s (j - 1)` for `j > 0`). -/
def gapLo {m : ℕ} (s : Fin m → ℕ) (j : Fin (m + 1)) : ℕ :=
  if h : j.1 = 0 then 0 else s ⟨j.1 - 1, by omega⟩

/-- Definitional unfolding of `gapLo`. -/
theorem gapLo_def {m : ℕ} (s : Fin m → ℕ) (j : Fin (m + 1)) :
    gapLo s j = if h : j.1 = 0 then 0 else s ⟨j.1 - 1, by omega⟩ := by rfl

/-- Upper open endpoint of the `j`-th gap block (`s j` for `j < m`, `n + m + 1` for `j = m`). -/
def gapHi (n : ℕ) {m : ℕ} (s : Fin m → ℕ) (j : Fin (m + 1)) : ℕ :=
  if h : j.1 < m then s ⟨j.1, h⟩ else n + m + 1

/-- Definitional unfolding of `gapHi`. -/
theorem gapHi_def (n : ℕ) {m : ℕ} (s : Fin m → ℕ) (j : Fin (m + 1)) :
    gapHi n s j = if h : j.1 < m then s ⟨j.1, h⟩ else n + m + 1 := by rfl

/-- Contiguous available-spot block lengths `δ : Fin (m + 1) → ℕ` determined by `m` unavailable
spots `s : Fin m → ℕ` in `[1, n + m]`. -/
def gapLengths (n : ℕ) {m : ℕ} (s : Fin m → ℕ) : Fin (m + 1) → ℕ :=
  fun j ↦ gapHi n s j - gapLo s j - 1

/-- Definitional unfolding of `gapLengths`. -/
theorem gapLengths_def (n : ℕ) {m : ℕ} (s : Fin m → ℕ) :
    gapLengths n s = fun j ↦ gapHi n s j - gapLo s j - 1 := by rfl

/-- For `m = 0`, the unique block length `gapLengths n s 0` equals `n`. -/
@[simp, grind =]
theorem gapLengths_m_zero (n : ℕ) (s : Fin 0 → ℕ) : gapLengths n s 0 = n := by
  simp [gapLengths_def, gapHi_def, gapLo_def]

/-- For `0 < m`, the first block length `gapLengths n s 0` equals `s 0 - 1`. -/
theorem gapLengths_zero {n m : ℕ} (hm : 0 < m) (s : Fin m → ℕ) :
    gapLengths n s ⟨0, Nat.succ_pos m⟩ = s ⟨0, hm⟩ - 1 := by
  simp [gapLengths_def, gapHi_def, gapLo_def, hm]

/-- For `0 < j < m`, `gapLengths n s j` equals `s j - s (j - 1) - 1`. -/
theorem gapLengths_mid {n m : ℕ} (s : Fin m → ℕ) {j : ℕ} (hj0 : 0 < j) (hjm : j < m) :
    gapLengths n s ⟨j, Nat.lt_succ_of_lt hjm⟩ =
      s ⟨j, hjm⟩ - s ⟨j - 1, Nat.lt_trans (Nat.sub_lt hj0 Nat.one_pos) hjm⟩ - 1 := by
  simp [gapLengths_def, gapHi_def, gapLo_def, hj0.ne', hjm]

/-- For `0 < m`, the final block length `gapLengths n s m` equals `n + m - s (m - 1)`. -/
theorem gapLengths_last {n m : ℕ} (hm : 0 < m) (s : Fin m → ℕ) :
    gapLengths n s ⟨m, Nat.lt_succ_self m⟩ =
      n + m - s ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ := by
  simp [gapLengths_def, gapHi_def, gapLo_def, hm.ne']; omega

/-- The finset of available spots in the `j`-th contiguous block `(gapLo s j, gapHi n s j)`. -/
def gapSpots (n : ℕ) {m : ℕ} (s : Fin m → ℕ) (j : Fin (m + 1)) : Finset ℕ :=
  Finset.Ioo (gapLo s j) (gapHi n s j)

/-- Definitional unfolding of `gapSpots`. -/
theorem gapSpots_def (n : ℕ) {m : ℕ} (s : Fin m → ℕ) (j : Fin (m + 1)) :
    gapSpots n s j = Finset.Ioo (gapLo s j) (gapHi n s j) := by rfl

/-- Strict inequality `gapLo s j < gapHi n s j` for strictly increasing `s` in `[1, n + m]`. -/
theorem gapLo_lt_gapHi {n m : ℕ} (s : Fin m → ℕ) (hs_mono : StrictMono s)
    (hs_bounds : ∀ j : Fin m, 1 ≤ s j ∧ s j ≤ n + m) (j : Fin (m + 1)) :
    gapLo s j < gapHi n s j := by
  rw [gapLo_def, gapHi_def]
  split_ifs with h0 hm hm
  · exact (hs_bounds ⟨j.1, hm⟩).1
  · omega
  · exact hs_mono (Fin.lt_def.mpr (by dsimp only; omega))
  · have := (hs_bounds ⟨j.1 - 1, by omega⟩).2; omega

/-- Cardinality of `gapSpots n s j` equals `gapLengths n s j`. -/
@[simp, grind =]
theorem card_gapSpots (n : ℕ) {m : ℕ} (s : Fin m → ℕ) (j : Fin (m + 1)) :
    (gapSpots n s j).card = gapLengths n s j := by
  rw [gapSpots_def, gapLengths_def, Nat.card_Ioo]

/-- Distinct gap blocks `gapSpots n s j₁` and `gapSpots n s j₂` are disjoint. -/
theorem gapSpots_disjoint {n m : ℕ} (s : Fin m → ℕ) (hs_mono : StrictMono s) :
    ∀ ⦃j₁ j₂ : Fin (m + 1)⦄, j₁ ≠ j₂ → Disjoint (gapSpots n s j₁) (gapSpots n s j₂) := by
  suffices h : ∀ ⦃j₁ j₂ : Fin (m + 1)⦄, j₁ < j₂ →
      Disjoint (gapSpots n s j₁) (gapSpots n s j₂) by
    intro j₁ j₂ hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h hlt
    · exact (h hgt).symm
  intro j₁ j₂ hlt
  rw [Finset.disjoint_left]
  intro t ht₁ ht₂
  rw [gapSpots_def, Finset.mem_Ioo] at ht₁ ht₂
  have h1 : gapHi n s j₁ ≤ gapLo s j₂ := by
    have hj1m : j₁.1 < m := by omega
    have hj20 : j₂.1 ≠ 0 := by omega
    rw [gapHi_def, gapLo_def, dite_eq_left hj1m, dite_eq_right hj20]
    exact hs_mono.monotone (Fin.le_def.mpr (by dsimp only; omega))
  omega

/-- The union of `gapSpots n s j` over all `j : Fin (m + 1)` is `availableSpots n m s`. -/
theorem biUnion_gapSpots {n m : ℕ} (s : Fin m → ℕ) (hs_mono : StrictMono s)
    (hs_bounds : ∀ j : Fin m, 1 ≤ s j ∧ s j ≤ n + m) :
    Finset.univ.biUnion (gapSpots n s) = availableSpots n m s := by
  ext t
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, gapSpots_def, Finset.mem_Ioo,
    mem_availableSpots, Finset.mem_image, not_exists]
  constructor
  · rintro ⟨j, hlo, hhi⟩
    have h1 : 1 ≤ t := by
      rw [gapLo_def] at hlo
      split_ifs at hlo with h0
      · omega
      · have := (hs_bounds ⟨j.1 - 1, by omega⟩).1; omega
    have h2 : t ≤ n + m := by
      rw [gapHi_def] at hhi
      split_ifs at hhi with hm
      · have := (hs_bounds ⟨j.1, hm⟩).2; omega
      · omega
    refine ⟨h1, h2, fun r hreq ↦ ?_⟩
    subst hreq
    rcases lt_or_ge r.1 j.1 with hlt | hge
    · have hj0 : j.1 ≠ 0 := by omega
      rw [gapLo_def, dite_eq_right hj0] at hlo
      have := hs_mono.monotone (Fin.le_def.mpr (by dsimp only; omega) :
        r ≤ ⟨j.1 - 1, by omega⟩)
      omega
    · have hjm : j.1 < m := lt_of_le_of_lt hge r.isLt
      rw [gapHi_def, dite_eq_left hjm] at hhi
      have := hs_mono.monotone (Fin.le_def.mpr hge : ⟨j.1, hjm⟩ ≤ r)
      omega
  · rintro ⟨ht1, htm, hnot⟩
    let S : Finset (Fin (m + 1)) := Finset.univ.filter fun j ↦ t < gapHi n s j
    have hlast : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ∈ S := by
      simp [S, gapHi_def, htm]
    let j : Fin (m + 1) := S.min' ⟨_, hlast⟩
    have hj_mem : j ∈ S := S.min'_mem ⟨_, hlast⟩
    have hhi : t < gapHi n s j := (Finset.mem_filter.mp hj_mem).2
    refine ⟨j, ?_, hhi⟩
    rw [gapLo_def]
    split_ifs with h0
    · omega
    · let jprev : Fin (m + 1) := ⟨j.1 - 1, by omega⟩
      have hjprev_lt : jprev < j := Fin.lt_def.mpr (by dsimp only [jprev]; omega)
      have hjprev_not : jprev ∉ S := fun hm ↦ not_le_of_gt hjprev_lt (S.min'_le jprev hm)
      have hge : gapHi n s jprev ≤ t := by
        by_contra hlt
        exact hjprev_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hlt⟩)
      rw [gapHi_def, dite_eq_left (by dsimp only [jprev]; omega)] at hge
      have hne : s ⟨j.1 - 1, by omega⟩ ≠ t := hnot ⟨j.1 - 1, by omega⟩
      exact lt_of_le_of_ne hge hne

/-- The block lengths `gapLengths n s j` sum to `n`. -/
theorem sum_gapLengths {n m : ℕ} (s : Fin m → ℕ) (hs_mono : StrictMono s)
    (hs_bounds : ∀ j : Fin m, 1 ≤ s j ∧ s j ≤ n + m) :
    ∑ j : Fin (m + 1), gapLengths n s j = n := by
  calc ∑ j : Fin (m + 1), gapLengths n s j
      = ∑ j : Fin (m + 1), (gapSpots n s j).card :=
        Finset.sum_congr rfl fun j _ ↦ (card_gapSpots n s j).symm
    _ = (Finset.univ.biUnion (gapSpots n s)).card :=
        (Finset.card_biUnion fun _ _ _ _ hne ↦ gapSpots_disjoint s hs_mono hne).symm
    _ = (availableSpots n m s).card := by rw [biUnion_gapSpots s hs_mono hs_bounds]
    _ = n := card_availableSpots s hs_mono hs_bounds

end AvailableAndGaps

/-! ### Counting outcomes with `k` lucky cars and `m` unavailable spots -/

section UnavailableSpotsEnumeration

/-- The finset of distinct outcomes of `u`-parking functions having exactly `k` lucky cars. -/
def uOutcomesExact {n : ℕ} (u : Fin n → ℕ)
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (k : ℕ) :
    Finset (Fin (maxSpot u) → Finset (Fin n)) :=
  (Finset.univ.filter fun I : Finset (Fin n) ↦ I.card = k).biUnion
    (uOutcomeSet u hu_pos hu_mono)

/-- Definitional unfolding of `uOutcomesExact`. -/
theorem uOutcomesExact_def {n : ℕ} (u : Fin n → ℕ)
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (k : ℕ) :
    uOutcomesExact u hu_pos hu_mono k =
      (Finset.univ.filter fun I : Finset (Fin n) ↦ I.card = k).biUnion
        (uOutcomeSet u hu_pos hu_mono) := by
  rfl

/-- Membership characterization for `uOutcomesExact`. -/
@[simp, grind =]
theorem mem_uOutcomesExact {n : ℕ} {u : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (k : ℕ)
    (B : Fin (maxSpot u) → Finset (Fin n)) :
    B ∈ uOutcomesExact u hu_pos hu_mono k ↔
      ∃ I : Finset (Fin n), I.card = k ∧ B ∈ uOutcomeSet u hu_pos hu_mono I := by
  simp [uOutcomesExact_def]

/-- The minimal set of cars forced to be lucky in an outcome `B : Fin M → Finset (Fin n)`:
cars in spot `1` together with cars creating a descent across consecutive spots. -/
def forcedLuckyCars {n M : ℕ} (hM : 0 < M) (B : Fin M → Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun b : Fin n ↦
    b ∈ B ⟨0, hM⟩ ∨
      ∃ i : Fin M, ∃ hi : i.1 + 1 < M,
        (∃ b₁ ∈ B i, b < b₁) ∧ b ∈ B ⟨i.1 + 1, hi⟩

/-- Definitional unfolding of `forcedLuckyCars`. -/
theorem forcedLuckyCars_def {n M : ℕ} (hM : 0 < M) (B : Fin M → Finset (Fin n)) :
    forcedLuckyCars hM B = Finset.univ.filter fun b : Fin n ↦
      b ∈ B ⟨0, hM⟩ ∨
        ∃ i : Fin M, ∃ hi : i.1 + 1 < M,
          (∃ b₁ ∈ B i, b < b₁) ∧ b ∈ B ⟨i.1 + 1, hi⟩ := by
  rfl

/-- Membership characterization for `forcedLuckyCars`. -/
@[simp, grind =]
theorem mem_forcedLuckyCars {n M : ℕ} (hM : 0 < M) (B : Fin M → Finset (Fin n)) (b : Fin n) :
    b ∈ forcedLuckyCars hM B ↔
      b ∈ B ⟨0, hM⟩ ∨
        ∃ i : Fin M, ∃ hi : i.1 + 1 < M,
          (∃ b₁ ∈ B i, b < b₁) ∧ b ∈ B ⟨i.1 + 1, hi⟩ := by
  simp [forcedLuckyCars_def]

private theorem mem_uOutcomesExact_iff {n : ℕ} (hn : 0 < n) {u : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) {k : ℕ} (hk : k ≤ n)
    (B : Fin (maxSpot u) → Finset (Fin n)) :
    B ∈ uOutcomesExact u hu_pos hu_mono k ↔
      B ∈ uOutcomeSpace u hu_pos hu_mono ∧
        (forcedLuckyCars (one_le_maxSpot hn hu_pos) B).card ≤ k := by
  classical
  let hM := one_le_maxSpot hn hu_pos
  rw [mem_uOutcomesExact]
  constructor
  · rintro ⟨I, rfl, hB⟩
    rw [mem_uOutcomeSet_iff hn hu_pos hu_mono] at hB
    refine ⟨hB.1, Finset.card_le_card fun b hb ↦ ?_⟩
    rcases (mem_forcedLuckyCars hM B b).mp hb with hb0 | ⟨i, hi, ⟨b₁, hb₁, hlt⟩, hb₂⟩
    · exact hB.2.1 b hb0
    · exact hB.2.2 i.1 hi b₁ hb₁ b hb₂ hlt
  · rintro ⟨hBsp, hcard⟩
    let F := forcedLuckyCars hM B
    have hsub : (Finset.univ \ F).card ≥ k - F.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨E, hEF, hEcard⟩ := Finset.exists_subset_card_eq hsub
    have hdisj : Disjoint F E := Finset.disjoint_left.mpr fun x hxF hxE ↦
      (Finset.mem_sdiff.mp (hEF hxE)).2 hxF
    refine ⟨F ∪ E, ?_, (mem_uOutcomeSet_iff hn hu_pos hu_mono (F ∪ E) B).mpr ⟨hBsp, ?_, ?_⟩⟩
    · rw [Finset.card_union_of_disjoint hdisj, hEcard]
      exact Nat.add_sub_of_le hcard
    · intro b hb0
      exact Finset.mem_union_left E ((mem_forcedLuckyCars hM B b).mpr (Or.inl hb0))
    · intro i hi b₁ hb₁ b₂ hb₂ hlt
      exact Finset.mem_union_left E ((mem_forcedLuckyCars hM B b₂).mpr
        (Or.inr ⟨⟨i, Nat.lt_of_succ_lt hi⟩, hi, ⟨b₁, hb₁, hlt⟩, hb₂⟩))

private lemma spot_mem_maxSpot {n m : ℕ} (s : Fin m → ℕ) (hs_mono : StrictMono s)
    (hs_bounds : ∀ j : Fin m, 1 ≤ s j ∧ s j ≤ n + m)
    {j : Fin (m + 1)} {r : Fin (gapLengths n s j)} :
    gapLo s j + 1 + r.1 ∈ availableSpots n m s ∧
      gapLo s j + 1 + r.1 ≤ maxSpot (availableVector s hs_mono hs_bounds) := by
  have hlt : gapLo s j < gapHi n s j := gapLo_lt_gapHi s hs_mono hs_bounds j
  have hmem_gap : gapLo s j + 1 + r.1 ∈ gapSpots n s j := by
    rw [gapSpots_def, Finset.mem_Ioo]
    have hr : r.1 < gapHi n s j - gapLo s j - 1 := r.isLt
    omega
  have hmem : gapLo s j + 1 + r.1 ∈ availableSpots n m s :=
    biUnion_gapSpots s hs_mono hs_bounds ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hmem_gap⟩
  exact ⟨hmem, mem_availableSpots_le_maxSpot s hs_mono hs_bounds hmem⟩

private lemma spot_inj {n m : ℕ} (s : Fin m → ℕ) (hs_mono : StrictMono s)
    {j₁ j₂ : Fin (m + 1)} {r₁ : Fin (gapLengths n s j₁)} {r₂ : Fin (gapLengths n s j₂)}
    (h : gapLo s j₁ + r₁.1 = gapLo s j₂ + r₂.1) :
    j₁ = j₂ ∧ r₁.1 = r₂.1 := by
  have hm₁ : gapLo s j₁ + 1 + r₁.1 ∈ gapSpots n s j₁ := by
    rw [gapSpots_def, Finset.mem_Ioo]
    have : r₁.1 < gapHi n s j₁ - gapLo s j₁ - 1 := r₁.isLt
    omega
  have hm₂ : gapLo s j₂ + 1 + r₂.1 ∈ gapSpots n s j₂ := by
    rw [gapSpots_def, Finset.mem_Ioo]
    have : r₂.1 < gapHi n s j₂ - gapLo s j₂ - 1 := r₂.isLt
    omega
  have heq : gapLo s j₁ + 1 + r₁.1 = gapLo s j₂ + 1 + r₂.1 := by omega
  by_cases hj : j₁ = j₂
  · subst hj; exact ⟨rfl, by omega⟩
  · exfalso; exact Finset.disjoint_left.mp (gapSpots_disjoint s hs_mono hj) hm₁ (heq ▸ hm₂)

private lemma exists_gapIdx_of_mem_availableSpots {n m : ℕ} (s : Fin m → ℕ) (hs_mono : StrictMono s)
    (hs_bounds : ∀ j : Fin m, 1 ≤ s j ∧ s j ≤ n + m)
    {t : ℕ} (ht : t ∈ availableSpots n m s) :
    ∃ (j : Fin (m + 1)) (r : Fin (gapLengths n s j)), gapLo s j + 1 + r.1 = t := by
  have ht' := biUnion_gapSpots s hs_mono hs_bounds ▸ ht
  rcases Finset.mem_biUnion.mp ht' with ⟨j, _, hj⟩
  rw [gapSpots_def, Finset.mem_Ioo] at hj
  have hr_lt : t - gapLo s j - 1 < gapLengths n s j := by rw [gapLengths_def]; dsimp only; omega
  exact ⟨j, ⟨t - gapLo s j - 1, hr_lt⟩, by dsimp only; omega⟩

private lemma consecutive_available_same_gap {n m : ℕ} (s : Fin m → ℕ) (hs_mono : StrictMono s)
    {j₁ j₂ : Fin (m + 1)} {r₁ : Fin (gapLengths n s j₁)} {r₂ : Fin (gapLengths n s j₂)}
    (h : gapLo s j₁ + 1 + r₁.1 + 1 = gapLo s j₂ + 1 + r₂.1) :
    j₁ = j₂ ∧ r₁.1 + 1 = r₂.1 := by
  have hm₁ : gapLo s j₁ + 1 + r₁.1 ∈ gapSpots n s j₁ := by
    rw [gapSpots_def, Finset.mem_Ioo]
    have : r₁.1 < gapHi n s j₁ - gapLo s j₁ - 1 := r₁.isLt
    omega
  have hm₂ : gapLo s j₂ + 1 + r₂.1 ∈ gapSpots n s j₂ := by
    rw [gapSpots_def, Finset.mem_Ioo]
    have : r₂.1 < gapHi n s j₂ - gapLo s j₂ - 1 := r₂.isLt
    omega
  rw [gapSpots_def, Finset.mem_Ioo] at hm₁ hm₂
  by_cases hj : j₁ = j₂
  · subst hj; exact ⟨rfl, by omega⟩
  · exfalso
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · have hle : gapHi n s j₁ ≤ gapLo s j₂ := by
        rw [gapHi_def, gapLo_def, dite_eq_left (by omega), dite_eq_right (by omega)]
        exact hs_mono.monotone (Fin.le_def.mpr (by dsimp only; omega))
      omega
    · have hle : gapHi n s j₂ ≤ gapLo s j₁ := by
        rw [gapHi_def, gapLo_def, dite_eq_left (by omega), dite_eq_right (by omega)]
        exact hs_mono.monotone (Fin.le_def.mpr (by dsimp only; omega))
      omega

private noncomputable def buildOutcome {n m : ℕ} (s : Fin m → ℕ) (hs_mono : StrictMono s)
    (hs_bounds : ∀ j : Fin m, 1 ≤ s j ∧ s j ≤ n + m) (P : Fin (m + 1) → Finset (Fin n))
    (σ : (j : Fin (m + 1)) → Equiv.Perm (Fin (gapLengths n s j))) :
    Fin (maxSpot (availableVector s hs_mono hs_bounds)) → Finset (Fin n) :=
  fun x ↦ Finset.univ.filter fun c : Fin n ↦
    ∃ (j : Fin (m + 1)) (r : Fin (gapLengths n s j)) (hc : (P j).card = gapLengths n s j),
      gapLo s j + r.1 = x.1 ∧ ((P j).orderIsoOfFin hc (σ j r)).1 = c

private lemma mem_buildOutcome {n m : ℕ} (s : Fin m → ℕ) (hs_mono : StrictMono s)
    (hs_bounds : ∀ j : Fin m, 1 ≤ s j ∧ s j ≤ n + m)
    {P : Fin (m + 1) → Finset (Fin n)} (hP : ∀ j, (P j).card = gapLengths n s j)
    (σ : (j : Fin (m + 1)) → Equiv.Perm (Fin (gapLengths n s j)))
    (x : Fin (maxSpot (availableVector s hs_mono hs_bounds))) (c : Fin n) :
    c ∈ buildOutcome s hs_mono hs_bounds P σ x ↔
      ∃ (j : Fin (m + 1)) (r : Fin (gapLengths n s j)),
        gapLo s j + r.1 = x.1 ∧ ((P j).orderIsoOfFin (hP j) (σ j r)).1 = c := by
  simp only [buildOutcome, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨j, r, _, hx, hc⟩ ↦ ⟨j, r, hx, hc⟩, fun ⟨j, r, hx, hc⟩ ↦ ⟨j, r, hP j, hx, hc⟩⟩

private lemma buildOutcome_mem_uOutcomeSpace {n m : ℕ} (s : Fin m → ℕ)
    (hs_mono : StrictMono s) (hs_bounds : ∀ j : Fin m, 1 ≤ s j ∧ s j ≤ n + m)
    {P : Fin (m + 1) → Finset (Fin n)} (hPc : ∀ j, (P j).card = gapLengths n s j)
    (hPdisj : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (P j₁) (P j₂))
    (hPuni : Finset.univ.biUnion P = Finset.univ)
    (σ : (j : Fin (m + 1)) → Equiv.Perm (Fin (gapLengths n s j))) :
    buildOutcome s hs_mono hs_bounds P σ ∈
      uOutcomeSpace (availableVector s hs_mono hs_bounds)
        (availableVector_pos s hs_mono hs_bounds)
        (monotone_availableVector s hs_mono hs_bounds) := by
  rw [mem_uOutcomeSpace_iff (availableVector_pos s hs_mono hs_bounds)
    (monotone_availableVector s hs_mono hs_bounds)]
  refine ⟨fun x ↦ ?_, fun c ↦ ?_⟩
  · rw [spotCapacity_availableVector]
    split_ifs with hx'
    · have hx : x.1 + 1 ∈ availableSpots n m s := (mem_availableSpots n m s (x.1 + 1)).mpr hx'
      obtain ⟨j, r, hjr⟩ := exists_gapIdx_of_mem_availableSpots s hs_mono hs_bounds hx
      rw [Finset.card_eq_one]
      refine ⟨((P j).orderIsoOfFin (hPc j) (σ j r)).1, ?_⟩
      ext c
      simp only [mem_buildOutcome s hs_mono hs_bounds hPc, Finset.mem_singleton]
      constructor
      · rintro ⟨j', r', hjr', rfl⟩
        have heq' : gapLo s j' + r'.1 = gapLo s j + r.1 := by omega
        obtain ⟨rfl, hr⟩ := spot_inj s hs_mono heq'
        obtain rfl : r' = r := Fin.ext hr
        rfl
      · rintro rfl; exact ⟨j, r, by omega, rfl⟩
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro c hc
      rw [mem_buildOutcome s hs_mono hs_bounds hPc] at hc
      rcases hc with ⟨j, r, hjr, _⟩
      have hmem := (spot_mem_maxSpot s hs_mono hs_bounds (j := j) (r := r)).1
      have hmem' : gapLo s j + 1 + r.1 = x.1 + 1 := by omega
      exact hx' ((mem_availableSpots n m s _).mp (hmem' ▸ hmem))
  · have hcuni : c ∈ Finset.univ.biUnion P := hPuni ▸ Finset.mem_univ c
    rcases Finset.mem_biUnion.mp hcuni with ⟨j, _, hcj⟩
    let iso := (P j).orderIsoOfFin (hPc j)
    let r : Fin (gapLengths n s j) := (σ j).symm (iso.symm ⟨c, hcj⟩)
    have hcr : (iso (σ j r)).1 = c := by
      simp only [r, Equiv.apply_symm_apply]
      exact congrArg Subtype.val (iso.apply_symm_apply ⟨c, hcj⟩)
    have hsm := spot_mem_maxSpot s hs_mono hs_bounds (j := j) (r := r)
    let x : Fin (maxSpot (availableVector s hs_mono hs_bounds)) := ⟨gapLo s j + r.1, by omega⟩
    refine ⟨x, (mem_buildOutcome s hs_mono hs_bounds hPc σ x c).mpr ⟨j, r, rfl, hcr⟩, ?_⟩
    intro x' hx'
    rcases (mem_buildOutcome s hs_mono hs_bounds hPc σ x' c).mp hx' with ⟨j', r', hjr', hcr'⟩
    have hc_j' : c ∈ P j' := hcr' ▸ ((P j').orderIsoOfFin (hPc j') (σ j' r')).2
    have hj_eq : j' = j := by
      by_contra hne
      exact Finset.disjoint_left.mp (hPdisj j' j hne) hc_j' hcj
    subst j'
    have hr_eq : σ j r' = σ j r :=
      (P j).orderIsoOfFin (hPc j) |>.injective (Subtype.ext (hcr'.trans hcr.symm))
    have hr' : r' = r := (σ j).injective hr_eq
    subst hr'
    exact Fin.ext hjr'.symm

private lemma card_forcedLuckyCars_buildOutcome {n m : ℕ} (hn : 0 < n) (s : Fin m → ℕ)
    (hs_mono : StrictMono s) (hs_bounds : ∀ j : Fin m, 1 ≤ s j ∧ s j ≤ n + m)
    {P : Fin (m + 1) → Finset (Fin n)} (hPc : ∀ j, (P j).card = gapLengths n s j)
    (hPdisj : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (P j₁) (P j₂))
    (σ : (j : Fin (m + 1)) → Equiv.Perm (Fin (gapLengths n s j))) :
    (forcedLuckyCars (one_le_maxSpot hn (availableVector_pos s hs_mono hs_bounds))
      (buildOutcome s hs_mono hs_bounds P σ)).card =
      (if 0 < gapLengths n s 0 then 1 else 0) +
        ∑ j : Fin (m + 1), (σ j).descentCount := by
  classical
  let hM := one_le_maxSpot hn (availableVector_pos s hs_mono hs_bounds)
  let B := buildOutcome s hs_mono hs_bounds P σ
  let decMap : (j : Fin (m + 1)) × Fin (gapLengths n s j) → Fin n :=
    fun jr ↦ ((P jr.1).orderIsoOfFin (hPc jr.1) (σ jr.1 jr.2)).1
  have hdecInj : Function.Injective decMap := by
    rintro ⟨j₁, r₁⟩ ⟨j₂, r₂⟩ heq
    have hm₁ : decMap ⟨j₁, r₁⟩ ∈ P j₁ := ((P j₁).orderIsoOfFin (hPc j₁) (σ j₁ r₁)).2
    have hm₂ : decMap ⟨j₂, r₂⟩ ∈ P j₂ := ((P j₂).orderIsoOfFin (hPc j₂) (σ j₂ r₂)).2
    have hj : j₁ = j₂ := by
      by_contra hne
      exact Finset.disjoint_left.mp (hPdisj j₁ j₂ hne) hm₁ (heq ▸ hm₂)
    subst hj
    have hr : σ j₁ r₁ = σ j₁ r₂ :=
      (P j₁).orderIsoOfFin (hPc j₁) |>.injective (Subtype.ext heq)
    have hr' := (σ j₁).injective hr
    subst hr'; rfl
  let S0 : Finset ((j : Fin (m + 1)) × Fin (gapLengths n s j)) :=
    Finset.univ.filter fun jr ↦ jr.1 = 0 ∧ jr.2.1 = 0
  let S1 : Finset ((j : Fin (m + 1)) × Fin (gapLengths n s j)) :=
    Finset.univ.filter fun jr ↦
      ∃ (hm : 0 < jr.2.1),
        ⟨jr.2.1 - 1, Nat.lt_trans (Nat.sub_lt hm Nat.one_pos) jr.2.isLt⟩ ∈
          (σ jr.1).descentSet
  have hF_eq : forcedLuckyCars hM B = (S0 ∪ S1).image decMap := by
    ext c
    simp only [mem_forcedLuckyCars, Finset.mem_image, Finset.mem_union]
    constructor
    · rintro (hc0 | ⟨i, hi, ⟨b₁, hb₁, hlt⟩, hc1⟩)
      · rcases (mem_buildOutcome s hs_mono hs_bounds hPc σ ⟨0, hM⟩ c).mp hc0 with
          ⟨j, r, hjr, rfl⟩
        change gapLo s j + r.1 = 0 at hjr
        have hj0 : j = 0 := by
          by_contra hne
          have hne' : j.1 ≠ 0 := Fin.val_ne_of_ne hne
          have hm0 : 0 < m := by omega
          have h1 := (hs_bounds ⟨0, hm0⟩).1
          rw [gapLo_def, dite_eq_right hne'] at hjr
          have := hs_mono.monotone
            (Fin.le_def.mpr (Nat.zero_le _) : ⟨0, hm0⟩ ≤ ⟨j.1 - 1, by omega⟩)
          omega
        subst hj0
        have hr0 : r.1 = 0 := by simpa [gapLo_def] using hjr
        exact ⟨⟨0, r⟩, Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hr0⟩), rfl⟩
      · rcases (mem_buildOutcome s hs_mono hs_bounds hPc σ i b₁).mp hb₁ with ⟨j₁, r₁, hjr₁, rfl⟩
        rcases (mem_buildOutcome s hs_mono hs_bounds hPc σ ⟨i.1 + 1, hi⟩ c).mp hc1 with
          ⟨j₂, r₂, hjr₂, rfl⟩
        change gapLo s j₁ + r₁.1 = i.1 at hjr₁
        change gapLo s j₂ + r₂.1 = i.1 + 1 at hjr₂
        have hcons : gapLo s j₁ + 1 + r₁.1 + 1 = gapLo s j₂ + 1 + r₂.1 := by omega
        obtain ⟨rfl, hr⟩ := consecutive_available_same_gap s hs_mono hcons
        have hσlt : σ j₁ r₂ < σ j₁ r₁ := by
          by_contra hge
          exact not_le_of_gt hlt ((P j₁).orderIsoOfFin (hPc j₁) |>.monotone (not_lt.mp hge))
        have hr2pos : 0 < r₂.1 := by omega
        have hdes : ⟨r₂.1 - 1, Nat.lt_trans (Nat.sub_lt hr2pos Nat.one_pos) r₂.isLt⟩ ∈
            (σ j₁).descentSet := by
          rw [Equiv.Perm.mem_descentSet_iff, Equiv.Perm.isDescentAt_iff]
          have hlt2 : (r₂.1 - 1) + 1 < gapLengths n s j₁ := by
            have := r₂.isLt; omega
          refine ⟨hlt2, ?_⟩
          have h1 : σ j₁ ⟨(r₂.1 - 1) + 1, hlt2⟩ = σ j₁ r₂ :=
            congrArg (σ j₁) (Fin.ext (by dsimp only; omega))
          have h2 : σ j₁ ⟨r₂.1 - 1, Nat.lt_trans (Nat.sub_lt hr2pos Nat.one_pos) r₂.isLt⟩ =
              σ j₁ r₁ := congrArg (σ j₁) (Fin.ext (by dsimp only; omega))
          rwa [h1, h2]
        exact ⟨⟨j₁, r₂⟩, Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr2pos, hdes⟩), rfl⟩
    · rintro ⟨⟨j, r⟩, hmem, rfl⟩
      rcases hmem with h0 | h1
      · obtain ⟨hj0, hr0⟩ := (Finset.mem_filter.mp h0).2
        dsimp only at hj0 hr0
        subst hj0
        left
        rw [mem_buildOutcome s hs_mono hs_bounds hPc]
        exact ⟨0, r, by simp [gapLo_def, hr0], rfl⟩
      · obtain ⟨hm, hdes⟩ := (Finset.mem_filter.mp h1).2
        dsimp only at hm hdes
        right
        have hsm := spot_mem_maxSpot s hs_mono hs_bounds (j := j) (r := r)
        have hpos : 0 < gapLo s j + r.1 := by
          rcases eq_or_ne j.1 0 with hj0 | hj0
          · omega
          · rw [gapLo_def, dite_eq_right hj0]
            have := (hs_bounds ⟨j.1 - 1, by omega⟩).1; omega
        have hprev_lt : r.1 - 1 < gapLengths n s j :=
          Nat.lt_trans (Nat.sub_lt hm Nat.one_pos) r.isLt
        refine ⟨⟨gapLo s j + r.1 - 1, by omega⟩, by dsimp only; omega,
          ⟨decMap ⟨j, ⟨r.1 - 1, hprev_lt⟩⟩, ?_, ?_⟩, ?_⟩
        · rw [mem_buildOutcome s hs_mono hs_bounds hPc]
          exact ⟨j, ⟨r.1 - 1, hprev_lt⟩, by dsimp only; omega, rfl⟩
        · rw [Equiv.Perm.mem_descentSet_iff, Equiv.Perm.isDescentAt_iff] at hdes
          obtain ⟨hlt1, hlt2⟩ := hdes
          have hreq : (⟨(r.1 - 1) + 1, hlt1⟩ : Fin (gapLengths n s j)) = r :=
            Fin.ext (by dsimp only; omega)
          rw [hreq] at hlt2
          exact (P j).orderIsoOfFin (hPc j) |>.strictMono hlt2
        · rw [mem_buildOutcome s hs_mono hs_bounds hPc]
          exact ⟨j, r, by dsimp only; omega, rfl⟩
  have hSdisj : Disjoint S0 S1 := Finset.disjoint_left.mpr fun ⟨j, r⟩ h0 h1 ↦ by
    obtain ⟨_, hr0⟩ := (Finset.mem_filter.mp h0).2
    obtain ⟨hm, _⟩ := (Finset.mem_filter.mp h1).2
    dsimp only at hr0 hm
    omega
  have hS0 : S0.card = if 0 < gapLengths n s 0 then 1 else 0 := by
    split_ifs with h0
    · rw [Finset.card_eq_one]
      refine ⟨⟨0, ⟨0, h0⟩⟩, ?_⟩
      ext ⟨j, r⟩
      simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl, hr0⟩; exact Sigma.ext rfl (heq_of_eq (Fin.ext hr0))
      · rintro h; cases h; exact ⟨rfl, rfl⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨j, r⟩ _ ⟨rfl, _⟩
      exact h0 r.pos
  have hS1 : S1.card = ∑ j : Fin (m + 1), (σ j).descentCount := by
    have hS1_eq : S1 = Finset.univ.biUnion fun j : Fin (m + 1) ↦
        ((σ j).descentSet.attach).image fun r ↦
          ⟨j, ⟨r.1.1 + 1, by
            have hlt := (Equiv.Perm.mem_descentSet_iff (σ j) r.1).mp r.2
            rw [Equiv.Perm.isDescentAt_iff] at hlt; exact hlt.1⟩⟩ := by
      ext ⟨j, r⟩
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_image, Finset.mem_attach, Subtype.exists]
      constructor
      · rintro ⟨hm, hdes⟩
        exact ⟨j, ⟨r.1 - 1, Nat.lt_trans (Nat.sub_lt hm Nat.one_pos) r.isLt⟩, hdes,
          Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))⟩
      · rintro ⟨j', r', hr', heq⟩
        have hj' : j' = j := congrArg Sigma.fst heq
        subst hj'
        have hr_eq : (⟨r'.1 + 1, by
            have hlt := (Equiv.Perm.mem_descentSet_iff (σ j') r').mp hr'
            rw [Equiv.Perm.isDescentAt_iff] at hlt; exact hlt.1⟩ : Fin (gapLengths n s j')) = r :=
          eq_of_heq (Sigma.ext_iff.mp heq).2
        subst hr_eq
        refine ⟨Nat.succ_pos _, ?_⟩
        have hr'_eq : (⟨(r'.1 + 1) - 1, by
            have := r'.isLt; omega⟩ : Fin (gapLengths n s j')) = r' := Fin.ext (by simp)
        rwa [hr'_eq]
    rw [hS1_eq, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.card_image_of_injective, Finset.card_attach, Equiv.Perm.descentCount_def]
      intro a b hab
      have h1 := congrArg (fun p : (j : Fin (m + 1)) × Fin (gapLengths n s j) ↦ p.2.1) hab
      exact Subtype.ext (Fin.ext (by dsimp only at h1; omega))
    · intro j₁ _ j₂ _ hne
      exact Finset.disjoint_left.mpr fun jr h₁ h₂ ↦ by
        simp only [Finset.mem_image, Finset.mem_attach, Subtype.exists, true_and] at h₁ h₂
        rcases h₁ with ⟨_, _, hj₁⟩
        rcases h₂ with ⟨_, _, hj₂⟩
        exact hne ((congrArg Sigma.fst hj₁).trans (congrArg Sigma.fst hj₂).symm)
  rw [hF_eq, Finset.card_image_of_injective _ hdecInj, Finset.card_union_of_disjoint hSdisj,
    hS0, hS1]

/-- For `0 < n`, `k ≤ n`, and `m` strictly increasing unavailable spots `s : Fin m → ℕ` in
`[1, n + m]`, the number of distinct outcomes of `availableVector s`-parking functions with `k`
lucky cars equals `Nat.multinomial Finset.univ δ * ∑ idx, ∏ j, (δ j).eulerianNumber (idx j)`
summed over nonnegative `idx` with `idx j ≤ δ j` and `∑ p, (idx p : ℤ) ≤ max (k - δ 0) (k - 1)`. -/
theorem card_uOutcomesExact_unavailable {n m k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    (s : Fin m → ℕ) (hs_mono : StrictMono s)
    (hs_bounds : ∀ j : Fin m, 1 ≤ s j ∧ s j ≤ n + m) :
    (uOutcomesExact (availableVector s hs_mono hs_bounds)
      (availableVector_pos s hs_mono hs_bounds)
      (monotone_availableVector s hs_mono hs_bounds) k).card =
      Nat.multinomial Finset.univ (gapLengths n s) *
        ∑ idx ∈ (Fintype.piFinset fun j : Fin (m + 1) ↦
            Finset.range (gapLengths n s j + 1)).filter
            (fun idx ↦ (∑ p : Fin (m + 1), (idx p : ℤ)) ≤
              max ((k : ℤ) - (gapLengths n s 0 : ℤ)) ((k : ℤ) - 1)),
          ∏ j : Fin (m + 1), (gapLengths n s j).eulerianNumber (idx j) := by
  classical
  let δ := gapLengths n s
  let Parts : Finset (Fin (m + 1) → Finset (Fin n)) := Finset.univ.filter fun P ↦
    (∀ j, (P j).card = δ j) ∧ (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (P j₁) (P j₂)) ∧
      Finset.univ.biUnion P = Finset.univ
  let Perms : Finset ((j : Fin (m + 1)) → Equiv.Perm (Fin (δ j))) := Finset.univ.filter fun σ ↦
    (∑ j : Fin (m + 1), ((σ j).descentCount : ℤ)) ≤ max ((k : ℤ) - (δ 0 : ℤ)) ((k : ℤ) - 1)
  have hbij : (uOutcomesExact (availableVector s hs_mono hs_bounds)
      (availableVector_pos s hs_mono hs_bounds)
      (monotone_availableVector s hs_mono hs_bounds) k).card = (Parts ×ˢ Perms).card := by
    symm
    refine Finset.card_bij (fun p _ ↦ buildOutcome s hs_mono hs_bounds p.1 p.2) ?_ ?_ ?_
    · rintro ⟨P, σ⟩ hp
      obtain ⟨hPmem, hσmem⟩ := Finset.mem_product.mp hp
      obtain ⟨hPc, hPdisj, hPuni⟩ := (Finset.mem_filter.mp hPmem).2
      have hσ_bd : (∑ j : Fin (m + 1), ((σ j).descentCount : ℤ)) ≤
          max ((k : ℤ) - (δ 0 : ℤ)) ((k : ℤ) - 1) := (Finset.mem_filter.mp hσmem).2
      rw [mem_uOutcomesExact_iff hn _ _ hk]
      refine ⟨buildOutcome_mem_uOutcomeSpace s hs_mono hs_bounds hPc hPdisj hPuni σ, ?_⟩
      rw [card_forcedLuckyCars_buildOutcome hn s hs_mono hs_bounds hPc hPdisj σ]
      change (if 0 < δ 0 then 1 else 0) + ∑ j : Fin (m + 1), (σ j).descentCount ≤ k
      by_cases h0 : 0 < δ 0
      · simp only [h0, ↓reduceIte]
        have : (∑ j : Fin (m + 1), ((σ j).descentCount : ℤ)) =
            ↑(∑ j : Fin (m + 1), (σ j).descentCount) := by push_cast; rfl
        omega
      · simp only [h0, ↓reduceIte, zero_add]
        have : (∑ j : Fin (m + 1), ((σ j).descentCount : ℤ)) =
            ↑(∑ j : Fin (m + 1), (σ j).descentCount) := by push_cast; rfl
        omega
    · rintro ⟨P₁, σ₁⟩ hp₁ ⟨P₂, σ₂⟩ hp₂ heq
      obtain ⟨hPc₁, _, _⟩ := (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).1).2
      obtain ⟨hPc₂, _, _⟩ := (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).1).2
      have hspot_eq : ∀ (j : Fin (m + 1)) (r : Fin (δ j)),
          ((P₁ j).orderIsoOfFin (hPc₁ j) (σ₁ j r)).1 =
            ((P₂ j).orderIsoOfFin (hPc₂ j) (σ₂ j r)).1 := fun j r ↦ by
        have hsm := spot_mem_maxSpot s hs_mono hs_bounds (j := j) (r := r)
        let x : Fin (maxSpot (availableVector s hs_mono hs_bounds)) := ⟨gapLo s j + r.1, by omega⟩
        have hmem1 : ((P₁ j).orderIsoOfFin (hPc₁ j) (σ₁ j r)).1 ∈
            buildOutcome s hs_mono hs_bounds P₁ σ₁ x :=
          (mem_buildOutcome s hs_mono hs_bounds hPc₁ σ₁ x _).mpr ⟨j, r, rfl, rfl⟩
        rw [heq, mem_buildOutcome s hs_mono hs_bounds hPc₂] at hmem1
        rcases hmem1 with ⟨j', r', hjr', hcr'⟩
        obtain ⟨rfl, hr⟩ := spot_inj s hs_mono hjr'
        have hrr' : r' = r := Fin.ext hr
        subst hrr'
        exact hcr'.symm
      have hP_eq : P₁ = P₂ := by
        funext j
        ext c
        constructor
        · intro hc
          let r := (σ₁ j).symm (((P₁ j).orderIsoOfFin (hPc₁ j)).symm ⟨c, hc⟩)
          have h1 := hspot_eq j r
          have hc1 : ((P₁ j).orderIsoOfFin (hPc₁ j) (σ₁ j r)).1 = c := by
            simp only [r, Equiv.apply_symm_apply]
            exact congrArg Subtype.val (((P₁ j).orderIsoOfFin (hPc₁ j)).apply_symm_apply ⟨c, hc⟩)
          rw [hc1] at h1
          exact h1 ▸ ((P₂ j).orderIsoOfFin (hPc₂ j) (σ₂ j r)).2
        · intro hc
          let r := (σ₂ j).symm (((P₂ j).orderIsoOfFin (hPc₂ j)).symm ⟨c, hc⟩)
          have h1 := hspot_eq j r
          have hc2 : ((P₂ j).orderIsoOfFin (hPc₂ j) (σ₂ j r)).1 = c := by
            simp only [r, Equiv.apply_symm_apply]
            exact congrArg Subtype.val (((P₂ j).orderIsoOfFin (hPc₂ j)).apply_symm_apply ⟨c, hc⟩)
          rw [hc2] at h1
          exact h1.symm ▸ ((P₁ j).orderIsoOfFin (hPc₁ j) (σ₁ j r)).2
      subst hP_eq
      refine Prod.ext rfl ?_
      funext j
      ext r
      have h1 := (P₁ j).orderIsoOfFin (hPc₁ j) |>.injective (Subtype.ext (hspot_eq j r))
      exact congrArg Fin.val h1
    · intro B hB
      rw [mem_uOutcomesExact_iff hn _ _ hk] at hB
      obtain ⟨hBsp, hFcard⟩ := hB
      obtain ⟨hBcap, hBuniq⟩ := (mem_uOutcomeSpace_iff _ _ B).mp hBsp
      have hcAt_ex : ∀ (j : Fin (m + 1)) (r : Fin (δ j)),
          ∃ c : Fin n, B ⟨gapLo s j + r.1,
            by have := (spot_mem_maxSpot s hs_mono hs_bounds (j := j) (r := r)).2; omega⟩ = {c} :=
        fun j r ↦ by
          have hsm := spot_mem_maxSpot s hs_mono hs_bounds (j := j) (r := r)
          have hcard1 : (B ⟨gapLo s j + r.1, by omega⟩).card = 1 := by
            rw [hBcap, spotCapacity_availableVector]
            have heq1 : gapLo s j + r.1 + 1 = gapLo s j + 1 + r.1 := by omega
            rw [heq1]
            split_ifs with hx'
            · rfl
            · exfalso; exact hx' ((mem_availableSpots n m s _).mp hsm.1)
          exact Finset.card_eq_one.mp hcard1
      let cAt : (j : Fin (m + 1)) → Fin (δ j) → Fin n :=
        fun j r ↦ Classical.choose (hcAt_ex j r)
      have hcAt_mem : ∀ j r, cAt j r ∈ B ⟨gapLo s j + r.1,
          by have := (spot_mem_maxSpot s hs_mono hs_bounds (j := j) (r := r)).2; omega⟩ :=
        fun j r ↦ by
          rw [Classical.choose_spec (hcAt_ex j r)]
          exact Finset.mem_singleton_self _
      have hcAt_inj :
          Function.Injective (fun jr : (j : Fin (m + 1)) × Fin (δ j) ↦ cAt jr.1 jr.2) := by
        rintro ⟨j₁, r₁⟩ ⟨j₂, r₂⟩ heq
        change cAt j₁ r₁ = cAt j₂ r₂ at heq
        have hu := (hBuniq (cAt j₁ r₁)).unique (hcAt_mem j₁ r₁) (heq ▸ hcAt_mem j₂ r₂)
        obtain ⟨rfl, hr⟩ := spot_inj s hs_mono (Fin.mk.inj hu)
        exact Sigma.ext rfl (heq_of_eq (Fin.ext hr))
      let P : Fin (m + 1) → Finset (Fin n) := fun j ↦ Finset.univ.image (cAt j)
      have hPc : ∀ j, (P j).card = δ j := fun j ↦ by
        dsimp only [P]
        rw [Finset.card_image_of_injective Finset.univ (fun r₁ r₂ h ↦
          eq_of_heq (Sigma.ext_iff.mp (hcAt_inj (a₁ := ⟨j, r₁⟩) (a₂ := ⟨j, r₂⟩) h)).2),
          Finset.card_univ, Fintype.card_fin]
      have hPdisj : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (P j₁) (P j₂) := fun j₁ j₂ hne ↦
        Finset.disjoint_left.mpr fun c hc₁ hc₂ ↦ by
          rcases Finset.mem_image.mp hc₁ with ⟨r₁, _, rfl⟩
          rcases Finset.mem_image.mp hc₂ with ⟨r₂, _, heq⟩
          have hsig := hcAt_inj (a₁ := ⟨j₁, r₁⟩) (a₂ := ⟨j₂, r₂⟩) heq.symm
          exact hne (congrArg Sigma.fst hsig)
      have hPuni : Finset.univ.biUnion P = Finset.univ := by
        rw [Finset.eq_univ_iff_forall]
        intro c
        rcases hBuniq c with ⟨x, hx, _⟩
        have hxpos : 0 < (B x).card := Finset.card_pos.mpr ⟨c, hx⟩
        rw [hBcap, spotCapacity_availableVector] at hxpos
        have hx_av : x.1 + 1 ∈ availableSpots n m s := by
          rw [mem_availableSpots]
          split_ifs at hxpos with hcond
          · exact hcond
          · omega
        obtain ⟨j, r, hjr⟩ := exists_gapIdx_of_mem_availableSpots s hs_mono hs_bounds hx_av
        have hsm := spot_mem_maxSpot s hs_mono hs_bounds (j := j) (r := r)
        have hval_eq : gapLo s j + r.1 = x.1 := by omega
        have hx_eq : (⟨gapLo s j + r.1, by omega⟩ :
            Fin (maxSpot (availableVector s hs_mono hs_bounds))) = x := Fin.ext hval_eq
        have hmem_c : c ∈ B ⟨gapLo s j + r.1, by omega⟩ := by convert hx using 2
        rw [Classical.choose_spec (hcAt_ex j r), Finset.mem_singleton] at hmem_c
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨r, Finset.mem_univ _, hmem_c.symm⟩⟩
      let σ : (j : Fin (m + 1)) → Equiv.Perm (Fin (δ j)) := fun j ↦
        Equiv.ofBijective (fun r ↦ ((P j).orderIsoOfFin (hPc j)).symm
          ⟨cAt j r, Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩⟩) <| by
          rw [Fintype.bijective_iff_injective_and_card]
          refine ⟨fun r₁ r₂ h ↦ ?_, rfl⟩
          have h1 := congrArg (fun a ↦ ((P j).orderIsoOfFin (hPc j) a).1) h
          simp only [OrderIso.apply_symm_apply] at h1
          exact eq_of_heq (Sigma.ext_iff.mp (hcAt_inj (a₁ := ⟨j, r₁⟩) (a₂ := ⟨j, r₂⟩) h1)).2
      have hB_eq : buildOutcome s hs_mono hs_bounds P σ = B := by
        funext x
        ext c
        rw [mem_buildOutcome s hs_mono hs_bounds hPc]
        constructor
        · rintro ⟨j, r, hjr, rfl⟩
          have hval : ((P j).orderIsoOfFin (hPc j) (σ j r)).1 = cAt j r := by
            dsimp only [σ, Equiv.coe_ofBijective]
            exact congrArg Subtype.val (((P j).orderIsoOfFin (hPc j)).apply_symm_apply _)
          rw [hval]
          have hsm := spot_mem_maxSpot s hs_mono hs_bounds (j := j) (r := r)
          have hx_eq : (⟨gapLo s j + r.1, by omega⟩ :
              Fin (maxSpot (availableVector s hs_mono hs_bounds))) = x := Fin.ext hjr
          exact hx_eq ▸ hcAt_mem j r
        · intro hx
          have hcuni : c ∈ Finset.univ.biUnion P := hPuni ▸ Finset.mem_univ c
          rcases Finset.mem_biUnion.mp hcuni with ⟨j, _, hcj⟩
          rcases Finset.mem_image.mp hcj with ⟨r, _, rfl⟩
          have hu := (hBuniq (cAt j r)).unique (hcAt_mem j r) hx
          refine ⟨j, r, congrArg Fin.val hu, ?_⟩
          dsimp only [σ, Equiv.coe_ofBijective]
          exact congrArg Subtype.val (((P j).orderIsoOfFin (hPc j)).apply_symm_apply _)
      refine ⟨(P, σ), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hPc, hPdisj, hPuni⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, hB_eq⟩
      have hcard_eq := card_forcedLuckyCars_buildOutcome hn s hs_mono hs_bounds hPc hPdisj σ
      rw [hB_eq] at hcard_eq
      change (∑ j : Fin (m + 1), ((σ j).descentCount : ℤ)) ≤
        max ((k : ℤ) - (δ 0 : ℤ)) ((k : ℤ) - 1)
      have hsum_cast : (∑ j : Fin (m + 1), ((σ j).descentCount : ℤ)) =
          ↑(∑ j : Fin (m + 1), (σ j).descentCount) := by push_cast; rfl
      rw [hsum_cast]
      have hcard_eq' :
          (forcedLuckyCars (one_le_maxSpot hn (availableVector_pos s hs_mono hs_bounds)) B).card =
            (if 0 < δ 0 then 1 else 0) + ∑ j : Fin (m + 1), (σ j).descentCount := hcard_eq
      by_cases h0 : 0 < δ 0
      · simp only [h0, ↓reduceIte] at hcard_eq'; omega
      · simp only [h0, ↓reduceIte, zero_add] at hcard_eq'; omega
  rw [hbij, Finset.card_product]
  have hParts : Parts.card = Nat.multinomial Finset.univ δ :=
    card_orderedPartitions_eq_multinomial (m + 1) Finset.univ δ (by
      simpa using sum_gapLengths s hs_mono hs_bounds)
  rw [hParts]
  congr 1
  let Idx := (Fintype.piFinset fun j : Fin (m + 1) ↦ Finset.range (δ j + 1)).filter
    (fun idx ↦ (∑ p : Fin (m + 1), (idx p : ℤ)) ≤ max ((k : ℤ) - (δ 0 : ℤ)) ((k : ℤ) - 1))
  have hmaps : ∀ σ ∈ Perms, (fun j ↦ (σ j).descentCount) ∈ Idx := fun σ hσ ↦ by
    refine Finset.mem_filter.mpr
      ⟨Fintype.mem_piFinset.mpr fun j ↦ ?_, (Finset.mem_filter.mp hσ).2⟩
    rw [Finset.mem_range]
    have hle := (σ j).descentCount_le_pred
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun idx hidx ↦ ?_
  have hidx_bd : (∑ p : Fin (m + 1), (idx p : ℤ)) ≤
      max ((k : ℤ) - (gapLengths n s 0 : ℤ)) ((k : ℤ) - 1) :=
    (Finset.mem_filter.mp hidx).2
  have hfib_eq : (Perms.filter fun σ ↦ (fun j ↦ (σ j).descentCount) = idx) =
      Fintype.piFinset fun j : Fin (m + 1) ↦
        Finset.univ.filter fun τ : Equiv.Perm (Fin (δ j)) ↦ τ.descentCount = idx j := by
    ext σ
    simp only [Perms, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
      funext_iff]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h
      refine ⟨?_, h⟩
      simpa [fun j ↦ h j] using hidx_bd
  rw [hfib_eq, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  exact Equiv.Perm.card_filter_descentCount_eq_eulerianNumber (δ j) (idx j)

/-- With `m = 0` unavailable spots (`s = Fin.elim0`), `availableVector` equals the classical
staircase `fun i : Fin n ↦ i.1 + 1`. -/
@[simp, grind =]
theorem availableVector_empty {n : ℕ}
    (hs_mono : StrictMono (Fin.elim0 : Fin 0 → ℕ))
    (hs_bounds : ∀ j : Fin 0, 1 ≤ Fin.elim0 j ∧ Fin.elim0 j ≤ n + 0) (i : Fin n) :
    availableVector Fin.elim0 hs_mono hs_bounds i = i.1 + 1 := by
  have hemb := Finset.orderEmbOfFin_unique
    (card_availableSpots (n := n) (m := 0) Fin.elim0 hs_mono hs_bounds)
    (f := fun k : Fin n ↦ k.1 + 1)
    (fun k ↦ (mem_availableSpots n 0 Fin.elim0 (k.1 + 1)).mpr
      ⟨Nat.le_add_left 1 k.1, by omega, by simp⟩)
    (fun _ _ hab ↦ Nat.add_lt_add_right hab 1)
  rw [availableVector_def]; dsimp only
  rw [Finset.coe_orderIsoOfFin_apply, ← congrFun hemb i]

/-- Specializing `card_uOutcomesExact_unavailable` to `m = 0` (`s = Fin.elim0`) recovers the
Eulerian number prefix sum `∑ i ∈ Finset.range k, n.eulerianNumber i` for `0 < n` and `k ≤ n`. -/
theorem card_uOutcomesExact_empty {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    (uOutcomesExact
      (availableVector (n := n) (m := 0) Fin.elim0 (fun j ↦ j.elim0) (fun j ↦ j.elim0))
      (availableVector_pos Fin.elim0 (fun j ↦ j.elim0) (fun j ↦ j.elim0))
      (monotone_availableVector Fin.elim0 (fun j ↦ j.elim0) (fun j ↦ j.elim0)) k).card =
      ∑ i ∈ Finset.range k, n.eulerianNumber i := by
  rw [card_uOutcomesExact_unavailable hn hk Fin.elim0 (fun j ↦ j.elim0) (fun j ↦ j.elim0)]
  have hmult : Nat.multinomial Finset.univ (gapLengths n (Fin.elim0 : Fin 0 → ℕ)) = 1 := by
    rw [show (Finset.univ : Finset (Fin 1)) = {0} from rfl, Nat.multinomial_singleton]
  rw [hmult, one_mul]
  refine Finset.sum_bij (fun idx _ ↦ idx 0) ?_ ?_ ?_ ?_
  · intro idx hidx
    have hbd := (Finset.mem_filter.mp hidx).2
    rw [Fin.sum_univ_one, gapLengths_m_zero] at hbd
    rw [Finset.mem_range]; omega
  · intro idx₁ _ idx₂ _ h
    funext j; fin_cases j; exact h
  · intro i hi
    rw [Finset.mem_range] at hi
    refine ⟨fun _ ↦ i, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦ ?_, ?_⟩, rfl⟩
    · fin_cases j; rw [Finset.mem_range]; dsimp only; rw [Fin.zero_eta, gapLengths_m_zero]; omega
    · rw [Fin.sum_univ_one, gapLengths_m_zero]; dsimp only; omega
  · intro idx _
    rw [Fin.prod_univ_one, gapLengths_m_zero]

end UnavailableSpotsEnumeration

/-! ### Concrete vector parking outcome and lucky-set examples -/

section Examples

private lemma isUParkingFunction_and_spot_of_check {n M : ℕ} {u a p : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u)
    (hM : Finset.univ.sup u = M)
    (h1 : ∀ i : Fin n, 1 ≤ a i ∧ a i ≤ p i ∧ p i ≤ M)
    (h2 : ∀ s ∈ Finset.Icc 1 M,
      (Finset.univ.filter fun j : Fin n ↦ p j = s).card =
        (Finset.univ.filter fun j : Fin n ↦ u j = s).card)
    (h3 : ∀ i : Fin n, ∀ t ∈ Finset.Icc (a i) (p i - 1),
      (Finset.univ.filter fun j : Fin n ↦ j < i ∧ p j = t).card =
        (Finset.univ.filter fun j : Fin n ↦ u j = t).card) :
    ∃ ha : IsUParkingFunction u a, uParkSpotOf hu_pos hu_mono ha = p := by
  have hcap : ∀ s : ℕ, (Finset.univ.filter fun j : Fin n ↦ p j = s).card = spotCapacity u s :=
    fun s ↦ by
      rw [spotCapacity_def]
      by_cases hs : s ∈ Finset.Icc 1 M
      · exact h2 s hs
      · have hp0 : (Finset.univ.filter fun j : Fin n ↦ p j = s) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun j _ hpj ↦
            hs (Finset.mem_Icc.mpr ⟨hpj ▸ (h1 j).1.trans (h1 j).2.1, hpj ▸ (h1 j).2.2⟩)
        have hu0 : (Finset.univ.filter fun j : Fin n ↦ u j = s) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun j _ huj ↦
            hs (Finset.mem_Icc.mpr ⟨huj ▸ hu_pos j, huj ▸ hM ▸ Finset.le_sup (Finset.mem_univ j)⟩)
        rw [hp0, hu0]
  have hp_upf : IsUParkingFunction u p :=
    isUParkingFunction_of_card_filter_eq (fun i ↦ (h1 i).1.trans (h1 i).2.1) hu_mono hcap
  have ha : IsUParkingFunction u a :=
    isUParkingFunction_of_le hp_upf (fun i ↦ (h1 i).1) (fun i ↦ (h1 i).2.1) (fun _ ↦ le_rfl)
  refine ⟨ha, (uParkSpotOf_eq_iff hu_pos hu_mono ha p).mpr
    ⟨fun i ↦ ⟨(h1 i).2.1, maxSpot_def u ▸ hM ▸ (h1 i).2.2⟩, hcap, fun i t hat htp ↦ ?_⟩⟩
  rw [spotCapacity_def]; exact h3 i t (Finset.mem_Icc.mpr ⟨hat, by omega⟩)

/-- For `u = ![2, 2, 3, 3]` and `a = ![1, 3, 3, 1]`, spot capacities on `{1, 2, 3}` are `0, 2, 2`
and the cars park at spots `![2, 3, 3, 2]`. -/
theorem example_figure1_uOutcome :
    ∃ (hu_pos : ∀ i : Fin 4, 1 ≤ (![2, 2, 3, 3] : Fin 4 → ℕ) i)
      (hu_mono : Monotone (![2, 2, 3, 3] : Fin 4 → ℕ))
      (ha : IsUParkingFunction ![2, 2, 3, 3] ![1, 3, 3, 1]),
      spotCapacity ![2, 2, 3, 3] 1 = 0 ∧ spotCapacity ![2, 2, 3, 3] 2 = 2 ∧
        spotCapacity ![2, 2, 3, 3] 3 = 2 ∧
        uParkSpotOf hu_pos hu_mono ha = ![2, 3, 3, 2] := by
  have hu_pos : ∀ i : Fin 4, 1 ≤ (![2, 2, 3, 3] : Fin 4 → ℕ) i := by decide
  have hu_mono : Monotone (![2, 2, 3, 3] : Fin 4 → ℕ) := by decide
  obtain ⟨ha, hp⟩ := isUParkingFunction_and_spot_of_check (a := ![1, 3, 3, 1])
    (p := ![2, 3, 3, 2]) hu_pos hu_mono (M := 3) (by decide) (by decide) (by decide) (by decide)
  exact ⟨hu_pos, hu_mono, ha, by rw [spotCapacity_def]; decide,
    by rw [spotCapacity_def]; decide, by rw [spotCapacity_def]; decide, hp⟩

/-- For `u = ![1, 1, 3, 3, 3]` and `a = ![2, 1, 2, 1, 2]`, the cars park at `![3, 1, 3, 1, 3]`,
spot `2` is empty, and the lucky car set is `{1, 3}` (`{2, 4}` in 1-indexed notation). -/
theorem example_uOutcome_lucky_1_1_3_3_3 :
    ∃ (hu_pos : ∀ i : Fin 5, 1 ≤ (![1, 1, 3, 3, 3] : Fin 5 → ℕ) i)
      (hu_mono : Monotone (![1, 1, 3, 3, 3] : Fin 5 → ℕ))
      (ha : IsUParkingFunction ![1, 1, 3, 3, 3] ![2, 1, 2, 1, 2]),
      uParkSpotOf hu_pos hu_mono ha = ![3, 1, 3, 1, 3] ∧
        uLuckySet hu_pos hu_mono ha = ({1, 3} : Finset (Fin 5)) := by
  have hu_pos : ∀ i : Fin 5, 1 ≤ (![1, 1, 3, 3, 3] : Fin 5 → ℕ) i := by decide
  have hu_mono : Monotone (![1, 1, 3, 3, 3] : Fin 5 → ℕ) := by decide
  obtain ⟨ha, hp⟩ := isUParkingFunction_and_spot_of_check (a := ![2, 1, 2, 1, 2])
    (p := ![3, 1, 3, 1, 3]) hu_pos hu_mono (M := 3) (by decide) (by decide) (by decide) (by decide)
  refine ⟨hu_pos, hu_mono, ha, hp, ?_⟩
  ext i; simp only [mem_uLuckySet, hp]; revert i; decide

/-- For `u = ![2, 3, 5, 5]`, the capacity-valid partition `B` placing `{3}` at spot `2`, `{1}` at
spot `3`, and `{0, 2}` at spot `5` (`X{4}{2}X{1,3}` in 1-indexed notation) lies in
`uOutcomeSpace u` yet is not in `uOutcomeSet u _ _ {2}`. -/
theorem example_non_uOutcomeSet_2_3_5_5 :
    let u : Fin 4 → ℕ := ![2, 3, 5, 5]
    ∃ (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u),
      let B : Fin (maxSpot u) → Finset (Fin 4) := fun s ↦
        if s.1 = 1 then {3} else if s.1 = 2 then {1} else if s.1 = 4 then {0, 2} else ∅
      B ∈ uOutcomeSpace u hu_pos hu_mono ∧
        B ∉ uOutcomeSet u hu_pos hu_mono ({2} : Finset (Fin 4)) := by
  dsimp only
  have hu_pos : ∀ i : Fin 4, 1 ≤ (![2, 3, 5, 5] : Fin 4 → ℕ) i := by decide
  have hu_mono : Monotone (![2, 3, 5, 5] : Fin 4 → ℕ) := by decide
  have hM : maxSpot (![2, 3, 5, 5] : Fin 4 → ℕ) = 5 := by rw [maxSpot_def]; decide
  refine ⟨hu_pos, hu_mono, ?_, ?_⟩
  · rw [mem_uOutcomeSpace_iff]
    refine ⟨fun s ↦ ?_, fun i ↦ ?_⟩
    · have hs : s.1 < 5 := s.2.trans_eq hM
      rw [spotCapacity_def]
      rcases (by omega : s.1 = 0 ∨ s.1 = 1 ∨ s.1 = 2 ∨ s.1 = 3 ∨ s.1 = 4) with
        h | h | h | h | h <;> rw [h] <;> decide
    · fin_cases i
      · refine ⟨⟨4, by omega⟩, by simp, fun s hs ↦ Fin.ext ?_⟩
        dsimp only at hs ⊢; split_ifs at hs <;> simp_all
      · refine ⟨⟨2, by omega⟩, by simp, fun s hs ↦ Fin.ext ?_⟩
        dsimp only at hs ⊢; split_ifs at hs <;> simp_all
      · refine ⟨⟨4, by omega⟩, by simp, fun s hs ↦ Fin.ext ?_⟩
        dsimp only at hs ⊢; split_ifs at hs <;> simp_all
      · refine ⟨⟨1, by omega⟩, by simp, fun s hs ↦ Fin.ext ?_⟩
        dsimp only at hs ⊢; split_ifs at hs <;> simp_all
  · rw [mem_uOutcomeSet_iff (by decide : 0 < 4)]
    rintro ⟨_, _, hdesc⟩
    have h2 : (1 : Fin 4) ∈ ({2} : Finset (Fin 4)) :=
      hdesc 1 (by omega) 3 (by simp) 1 (by simp) (by decide)
    revert h2; decide

/-- For `n = 3` and unavailable spots `s = ![1, 3, 5]`, `availableVector` equals `![2, 4, 6]` and
each of `![1, 1, 1]`, `![1, 1, 6]`, `![1, 3, 6]`, `![1, 5, 2]`, `![1, 5, 3]`, `![1, 5, 4]` is a
`![2, 4, 6]`-parking function. -/
theorem example_parkingCompletions_2_4_6 :
    availableVector (n := 3) (m := 3) ![1, 3, 5] (by decide) (by decide) = ![2, 4, 6] ∧
      IsUParkingFunction ![2, 4, 6] ![1, 1, 1] ∧ IsUParkingFunction ![2, 4, 6] ![1, 1, 6] ∧
      IsUParkingFunction ![2, 4, 6] ![1, 3, 6] ∧ IsUParkingFunction ![2, 4, 6] ![1, 5, 2] ∧
      IsUParkingFunction ![2, 4, 6] ![1, 5, 3] ∧ IsUParkingFunction ![2, 4, 6] ![1, 5, 4] := by
  have hu_pos : ∀ i : Fin 3, 1 ≤ (![2, 4, 6] : Fin 3 → ℕ) i := by decide
  have hu_mono : Monotone (![2, 4, 6] : Fin 3 → ℕ) := by decide
  have hp1 : IsUParkingFunction ![2, 4, 6] ![2, 4, 6] :=
    (isUParkingFunction_and_spot_of_check (a := ![2, 4, 6]) (p := ![2, 4, 6])
      hu_pos hu_mono (M := 6) (by decide) (by decide) (by decide) (by decide)).1
  have hp2 : IsUParkingFunction ![2, 4, 6] ![2, 6, 4] :=
    (isUParkingFunction_and_spot_of_check (a := ![2, 6, 4]) (p := ![2, 6, 4])
      hu_pos hu_mono (M := 6) (by decide) (by decide) (by decide) (by decide)).1
  refine ⟨?_,
    isUParkingFunction_of_le hp1 (by decide) (by decide) (fun _ ↦ le_rfl),
    isUParkingFunction_of_le hp1 (by decide) (by decide) (fun _ ↦ le_rfl),
    isUParkingFunction_of_le hp1 (by decide) (by decide) (fun _ ↦ le_rfl),
    isUParkingFunction_of_le hp2 (by decide) (by decide) (fun _ ↦ le_rfl),
    isUParkingFunction_of_le hp2 (by decide) (by decide) (fun _ ↦ le_rfl),
    isUParkingFunction_of_le hp2 (by decide) (by decide) (fun _ ↦ le_rfl)⟩
  have hemb := Finset.orderEmbOfFin_unique
    (card_availableSpots (n := 3) (m := 3) ![1, 3, 5] (by decide) (by decide))
    (f := (![2, 4, 6] : Fin 3 → ℕ))
    (by decide) (by decide)
  funext i; rw [availableVector_def]; dsimp only
  rw [Finset.coe_orderIsoOfFin_apply, ← congrFun hemb i]

/-- For `u = ![1, 2, 3, 5]`, `a = ![1, 1, 5, 1]` has lucky set `{0, 2}` (`{1, 3}` in 1-indexed
notation) and `a' = ![1, 1, 4, 3]` has lucky set `{0, 3}` (`{1, 4}`), while both produce the same
parking outcome `![1, 2, 5, 3]` (`{1}{2}{4}X{3}`). -/
theorem example_shared_uOutcome_1_2_3_5 :
    ∃ (hu_pos : ∀ i : Fin 4, 1 ≤ (![1, 2, 3, 5] : Fin 4 → ℕ) i)
      (hu_mono : Monotone (![1, 2, 3, 5] : Fin 4 → ℕ))
      (ha : IsUParkingFunction ![1, 2, 3, 5] ![1, 1, 5, 1])
      (ha' : IsUParkingFunction ![1, 2, 3, 5] ![1, 1, 4, 3]),
      uLuckySet hu_pos hu_mono ha = ({0, 2} : Finset (Fin 4)) ∧
        uLuckySet hu_pos hu_mono ha' = ({0, 3} : Finset (Fin 4)) ∧
        uParkSpotOf hu_pos hu_mono ha = ![1, 2, 5, 3] ∧
        uOutcome hu_pos hu_mono ha = uOutcome hu_pos hu_mono ha' ∧
        uOutcome hu_pos hu_mono ha ∈ uOutcomeSet ![1, 2, 3, 5] hu_pos hu_mono {0, 2} ∧
        uOutcome hu_pos hu_mono ha ∈ uOutcomeSet ![1, 2, 3, 5] hu_pos hu_mono {0, 3} := by
  have hu_pos : ∀ i : Fin 4, 1 ≤ (![1, 2, 3, 5] : Fin 4 → ℕ) i := by decide
  have hu_mono : Monotone (![1, 2, 3, 5] : Fin 4 → ℕ) := by decide
  obtain ⟨ha, hp⟩ := isUParkingFunction_and_spot_of_check (a := ![1, 1, 5, 1])
    (p := ![1, 2, 5, 3]) hu_pos hu_mono (M := 5) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨ha', hp'⟩ := isUParkingFunction_and_spot_of_check (a := ![1, 1, 4, 3])
    (p := ![1, 2, 5, 3]) hu_pos hu_mono (M := 5) (by decide) (by decide) (by decide) (by decide)
  have hl : uLuckySet hu_pos hu_mono ha = ({0, 2} : Finset (Fin 4)) := by
    ext i; simp only [mem_uLuckySet, hp]; revert i; decide
  have hl' : uLuckySet hu_pos hu_mono ha' = ({0, 3} : Finset (Fin 4)) := by
    ext i; simp only [mem_uLuckySet, hp']; revert i; decide
  have hout : uOutcome hu_pos hu_mono ha = uOutcome hu_pos hu_mono ha' := by
    funext s; ext i; simp only [mem_uOutcome, hp, hp']
  exact ⟨hu_pos, hu_mono, ha, ha', hl, hl', hp, hout,
    (mem_uOutcomeSet hu_pos hu_mono _ _).mpr ⟨_, ha, hl, rfl⟩,
    (mem_uOutcomeSet hu_pos hu_mono _ _).mpr ⟨_, ha', hl', hout.symm⟩⟩

end Examples

end Papers.arxiv_2508_13917
