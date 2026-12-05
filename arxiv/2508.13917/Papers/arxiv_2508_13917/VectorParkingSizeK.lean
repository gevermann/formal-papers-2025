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

public import Papers.arxiv_2508_13917.VectorParkingFixedLucky
public import PaperLib.Combinatorics.Enumerative.BoundedWeakComposition
public import Mathlib.Data.Nat.Choose.Sum

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Enumerating Vector Parking Functions with `k` Lucky Cars

This module formalizes Section 5.2 of Ferreri–Harris–Martinez–Swartz (`arXiv:2508.13917`),
enumerating generalized `u`-parking functions whose lucky car set has fixed cardinality `k`.
All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_13917.uLuckyPFSizeSet`, `Papers.arxiv_2508_13917.uLuckyPFSizeCount`:
  the union `\bigcup_{|I| = k} LPF_u(I)` of `u`-parking functions with `k` lucky cars and its
  cardinality.
* `Papers.arxiv_2508_13917.expandVector`, `Papers.arxiv_2508_13917.compressedOutcomes`,
  `Papers.arxiv_2508_13917.uOutcomeCompressedEquiv`:
  compressed run-length presentation `(v_1^{m_1}, …, v_r^{m_r})`, compressed outcomes omitting
  unavailable spots, and equivalence with `uOutcomeSpace`.
* `Papers.arxiv_2508_13917.ellCount`, `Papers.arxiv_2508_13917.ellCount_eq_card_filter_max'`,
  `Papers.arxiv_2508_13917.tailLuckyPrefCount`:
  the count `ℓ_{j, t}` and the tail preference sum `S(B; κ)` over capacity-bounded weak
  compositions `Combinatorics.boundedWeakCompositions`.
* `Papers.arxiv_2508_13917.card_uLuckyPFSizeSet_eq`:
  closed-form enumeration formula for `|⋃_{|I| = k} LPF_u(I)|`.
* `Papers.arxiv_2508_13917.almostConstVector`,
  `Papers.arxiv_2508_13917.card_uLuckyPFSizeSet_almostConst_all`,
  `Papers.arxiv_2508_13917.card_uLuckyPFSizeSet_almostConst`,
  `Papers.arxiv_2508_13917.card_uLuckyPFSizeSet_almostConst_three_cases`:
  the two-value threshold vector `u = (i^{n-1}, j)`, its closed-form `k`-lucky count, and the
  three-case combinatorial decomposition remark.

* `Papers.arxiv_2508_13917.card_parkingFunctions_lucky_eq_staircase`:
  classical staircase specialization (`u = (1, 2, …, n)`) counting classical parking functions
  with `k` lucky cars.

## Source correspondence

* `Article.tex` (`arXiv:2508.13917`, Section 5.2, `L1118–1298`):
  - Example 5.8 (`\label{ex: dropping the unavailable spots}`, `L1122–1124`): `example_5_8`.
  - Definition 5.9 (`L1135–1137`): `spot0`, `ellCount`.
  - Lemma 5.10 (`L1138–1150`): `ellCount_eq_card_filter_max'`.
  - Theorem 5.11 (`\label{thm:countforupfs}`, `L1153–1220`): `tailLuckyFinset`,
    `tailLuckyPrefCount`, `card_uLuckyPFSizeSet_eq`.
  - Corollary 5.11.1 & First Remark (`L1225–1293`): `almostConstVector`,
    `card_uLuckyPFSizeSet_almostConst_all`, `card_uLuckyPFSizeSet_almostConst`,
    `card_uLuckyPFSizeSet_almostConst_three_cases`.
  - Second Remark (`L1296–1298`): `card_parkingFunctions_lucky_eq_staircase`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_13917

open Combinatorics

/-! ### Fixed-size lucky sets -/

section SizeKSet

/-- The union `\bigcup_{|I| = k} LPF_u(I)` of `u`-parking functions having `k` lucky cars. -/
def uLuckyPFSizeSet {n : ℕ} (u : Fin n → ℕ)
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (k : ℕ) : Finset (Fin n → ℕ) :=
  ((Finset.univ : Finset (Fin n)).powersetCard k).biUnion (uLuckyPF u hu_pos hu_mono)

theorem uLuckyPFSizeSet_def {n : ℕ} (u : Fin n → ℕ)
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (k : ℕ) :
    uLuckyPFSizeSet u hu_pos hu_mono k =
      ((Finset.univ : Finset (Fin n)).powersetCard k).biUnion (uLuckyPF u hu_pos hu_mono) := by
  rfl

@[simp, grind =]
theorem mem_uLuckyPFSizeSet {n : ℕ} {u : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (k : ℕ) (a : Fin n → ℕ) :
    a ∈ uLuckyPFSizeSet u hu_pos hu_mono k ↔
      ∃ ha : IsUParkingFunction u a, (uLuckySet hu_pos hu_mono ha).card = k := by
  rw [uLuckyPFSizeSet_def, Finset.mem_biUnion]
  refine ⟨fun ⟨I, hI, haI⟩ ↦ ?_, fun ⟨ha, hcard⟩ ↦ ?_⟩
  · obtain ⟨ha, rfl⟩ := (mem_uLuckyPF hu_pos hu_mono I a).mp haI
    exact ⟨ha, (Finset.mem_powersetCard.mp hI).2⟩
  · exact ⟨uLuckySet hu_pos hu_mono ha,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩,
      (mem_uLuckyPF hu_pos hu_mono _ a).mpr ⟨ha, rfl⟩⟩

/-- The number of `u`-parking functions having exactly `k` lucky cars. -/
def uLuckyPFSizeCount {n : ℕ} (u : Fin n → ℕ)
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (k : ℕ) : ℕ :=
  (uLuckyPFSizeSet u hu_pos hu_mono k).card

theorem uLuckyPFSizeCount_def {n : ℕ} (u : Fin n → ℕ)
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (k : ℕ) :
    uLuckyPFSizeCount u hu_pos hu_mono k = (uLuckyPFSizeSet u hu_pos hu_mono k).card := by rfl

/-- `uLuckyPFSizeCount` equals the sum of `(uLuckyPF u hu_pos hu_mono I).card` over `k`-sets. -/
theorem uLuckyPFSizeCount_eq_sum_card_uLuckyPF {n : ℕ} (u : Fin n → ℕ)
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (k : ℕ) :
    uLuckyPFSizeCount u hu_pos hu_mono k =
      ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (uLuckyPF u hu_pos hu_mono I).card := by
  rw [uLuckyPFSizeCount_def, uLuckyPFSizeSet_def, Finset.card_biUnion]
  intro I₁ _ I₂ _ hne
  refine Finset.disjoint_left.mpr fun a ha₁ ha₂ ↦ hne ?_
  exact ((mem_uLuckyPF hu_pos hu_mono I₁ a).mp ha₁).2.symm.trans
    ((mem_uLuckyPF hu_pos hu_mono I₂ a).mp ha₂).2

end SizeKSet

/-! ### Run-length vector expansion and compressed outcomes -/

section Compressed

/-- Prefix sum of run multiplicities `m 0 + … + m (k - 1)`. -/
def runPrefix {r : ℕ} (m : Fin r → ℕ) (k : ℕ) : ℕ :=
  ∑ j : Fin r, if j.1 < k then m j else 0

theorem runPrefix_def {r : ℕ} (m : Fin r → ℕ) (k : ℕ) :
    runPrefix m k = ∑ j : Fin r, if j.1 < k then m j else 0 := by rfl

@[simp, grind =]
theorem runPrefix_zero {r : ℕ} (m : Fin r → ℕ) : runPrefix m 0 = 0 := by simp [runPrefix_def]

/-- At `k = r`, `runPrefix m r` sums all multiplicities `∑ j : Fin r, m j`. -/
theorem runPrefix_eq_sum {r : ℕ} (m : Fin r → ℕ) : runPrefix m r = ∑ j : Fin r, m j := by
  simp [runPrefix_def]

/-- Advancing the cutoff from `j.1` to `j.1 + 1` adds `m j` to `runPrefix m`. -/
theorem runPrefix_succ_fin {r : ℕ} (m : Fin r → ℕ) (j : Fin r) :
    runPrefix m (j.1 + 1) = runPrefix m j.1 + m j := by
  have hm : m j = ∑ d : Fin r, if d = j then m d else 0 := by simp
  rw [runPrefix_def, runPrefix_def, hm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  by_cases hd : d = j
  · subst hd; simp
  · have hval : d.1 ≠ j.1 := fun h ↦ hd (Fin.ext h)
    by_cases hlt : d.1 < j.1
    · simp [hd, hlt, Nat.lt_succ_of_lt hlt]
    · have hlt' : ¬ d.1 < j.1 + 1 := by omega
      simp [hd, hlt, hlt']

/-- `runPrefix m` is monotone in its cutoff argument. -/
theorem monotone_runPrefix {r : ℕ} (m : Fin r → ℕ) : Monotone (runPrefix m) := fun _ _ hab ↦
  Finset.sum_le_sum fun _ _ ↦ by
    split_ifs with h1 h2 <;> first | exact le_rfl | exact Nat.zero_le _ | omega

/-- Run index `j : Fin r` containing `i : Fin n`, i.e., greatest `j` with `runPrefix m j.1 ≤ i.1`.
-/
def runIndex {r n : ℕ} (hr : 0 < r) (m : Fin r → ℕ) (i : Fin n) : Fin r :=
  (Finset.univ.filter fun j : Fin r ↦ runPrefix m j.1 ≤ i.1).max'
    ⟨⟨0, hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩

theorem runIndex_def {r n : ℕ} (hr : 0 < r) (m : Fin r → ℕ) (i : Fin n) :
    runIndex hr m i =
      (Finset.univ.filter fun j : Fin r ↦ runPrefix m j.1 ≤ i.1).max'
        ⟨⟨0, hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩ := by rfl

/-- Every index `i : Fin n` lies in `[runPrefix m (runIndex hr m i).1, runPrefix m (_ + 1))`. -/
theorem runPrefix_runIndex_le_and_lt {r n : ℕ} (hr : 0 < r) (m : Fin r → ℕ)
    (hm_sum : ∑ j, m j = n) (i : Fin n) :
    runPrefix m (runIndex hr m i).1 ≤ i.1 ∧
      i.1 < runPrefix m ((runIndex hr m i).1 + 1) := by
  let S := Finset.univ.filter fun j : Fin r ↦ runPrefix m j.1 ≤ i.1
  have hS_ne : S.Nonempty := ⟨⟨0, hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  let j₀ := runIndex hr m i
  refine ⟨(Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2, ?_⟩
  by_cases hlast : j₀.1 + 1 < r
  · by_contra hle; push Not at hle
    have hmax := Finset.le_max' S ⟨j₀.1 + 1, hlast⟩
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
    change j₀.1 + 1 ≤ j₀.1 at hmax; omega
  · have heq : j₀.1 + 1 = r := by have := j₀.2; omega
    rw [heq, runPrefix_eq_sum, hm_sum]; exact i.2

/-- Characterization of `runIndex hr m i = j` by `[runPrefix m j.1, runPrefix m (j.1 + 1))`. -/
theorem runIndex_eq_iff {r n : ℕ} (hr : 0 < r) (m : Fin r → ℕ) (hm_sum : ∑ j, m j = n)
    (i : Fin n) (j : Fin r) :
    runIndex hr m i = j ↔ runPrefix m j.1 ≤ i.1 ∧ i.1 < runPrefix m (j.1 + 1) := by
  refine ⟨fun h ↦ h ▸ runPrefix_runIndex_le_and_lt hr m hm_sum i, fun ⟨h1, h2⟩ ↦ ?_⟩
  have hb := runPrefix_runIndex_le_and_lt hr m hm_sum i
  refine Fin.ext (le_antisymm ?_ ?_)
  · by_contra hgt
    have := monotone_runPrefix m (by omega : j.1 + 1 ≤ (runIndex hr m i).1); omega
  · by_contra hgt
    have := monotone_runPrefix m (by omega : (runIndex hr m i).1 + 1 ≤ j.1); omega

/-- `runIndex hr m` is monotone on `Fin n` whenever `∑ j, m j = n`. -/
theorem monotone_runIndex {r n : ℕ} (hr : 0 < r) (m : Fin r → ℕ) (hm_sum : ∑ j, m j = n) :
    Monotone (runIndex hr m : Fin n → Fin r) := fun i₁ i₂ hi ↦ by
  have h1 := (runPrefix_runIndex_le_and_lt hr m hm_sum i₁).1
  have h2 := (runPrefix_runIndex_le_and_lt hr m hm_sum i₂).2
  by_contra hgt
  have hlt : (runIndex hr m i₂).1 < (runIndex hr m i₁).1 := Fin.lt_def.mp (not_le.mp hgt)
  have := monotone_runPrefix m (by omega : (runIndex hr m i₂).1 + 1 ≤ (runIndex hr m i₁).1)
  have : i₁.1 ≤ i₂.1 := hi; omega

/-- Expansion of compressed distinct spots `v : Fin r → ℕ` with multiplicities `m : Fin r → ℕ`
into a length-`n` vector `u = (v_0^{m_0}, …, v_{r-1}^{m_{r-1}})`. -/
def expandVector {r n : ℕ} (hr : 0 < r) (v m : Fin r → ℕ) (_hm_sum : ∑ j, m j = n) :
    Fin n → ℕ :=
  fun i ↦ v (runIndex hr m i)

theorem expandVector_def {r n : ℕ} (hr : 0 < r) (v m : Fin r → ℕ) (hm_sum : ∑ j, m j = n) :
    expandVector hr v m hm_sum = fun i ↦ v (runIndex hr m i) := by rfl

@[simp, grind =]
theorem expandVector_apply {r n : ℕ} (hr : 0 < r) (v m : Fin r → ℕ) (hm_sum : ∑ j, m j = n)
    (i : Fin n) :
    expandVector hr v m hm_sum i = v (runIndex hr m i) := by rfl

/-- Every coordinate of `expandVector` is at least `1` when `1 ≤ v 0` and `StrictMono v`. -/
theorem one_le_expandVector {r n : ℕ} (hr : 0 < r) (v m : Fin r → ℕ) (hm_sum : ∑ j, m j = n)
    (hv_pos : 1 ≤ v ⟨0, hr⟩) (hv_strict : StrictMono v) (i : Fin n) :
    1 ≤ expandVector hr v m hm_sum i :=
  hv_pos.trans (hv_strict.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)))

/-- `expandVector` is monotone when `v` is strictly increasing. -/
theorem monotone_expandVector {r n : ℕ} (hr : 0 < r) (v m : Fin r → ℕ) (hm_sum : ∑ j, m j = n)
    (hv_strict : StrictMono v) :
    Monotone (expandVector hr v m hm_sum) :=
  hv_strict.monotone.comp (monotone_runIndex hr m hm_sum)

/-- For positive multiplicities `m`, `maxSpot (expandVector ...)` equals `v ⟨r - 1, _⟩`. -/
theorem maxSpot_expandVector {r n : ℕ} (hr : 0 < r) (v m : Fin r → ℕ)
    (hm_pos : ∀ j, 1 ≤ m j) (hm_sum : ∑ j, m j = n) (hv_strict : StrictMono v) :
    maxSpot (expandVector hr v m hm_sum) = v ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ := by
  have hn : 0 < n := by
    have := hm_pos ⟨0, hr⟩
    have := Finset.single_le_sum (f := m) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ (⟨0, hr⟩ : Fin r))
    omega
  rw [maxSpot_eq_last hn (monotone_expandVector hr v m hm_sum hv_strict), expandVector_apply]
  congr 1; rw [runIndex_eq_iff hr m hm_sum]
  have h1 := runPrefix_succ_fin m ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
  dsimp only at h1 ⊢
  rw [Nat.sub_add_cancel hr, runPrefix_eq_sum, hm_sum] at h1 ⊢
  have := hm_pos ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩; omega

/-- At each distinct spot `v j`, `spotCapacity` of `expandVector` equals `m j`. -/
theorem spotCapacity_expandVector_apply {r n : ℕ} (hr : 0 < r) (v m : Fin r → ℕ)
    (hm_sum : ∑ j, m j = n) (hv_strict : StrictMono v) (j : Fin r) :
    spotCapacity (expandVector hr v m hm_sum) (v j) = m j := by
  rw [spotCapacity_def]
  have hflt : (Finset.univ.filter fun i : Fin n ↦ expandVector hr v m hm_sum i = v j) =
      Finset.univ.filter fun i : Fin n ↦ runIndex hr m i = j := by
    ext i; simp [hv_strict.injective.eq_iff]
  rw [hflt]
  trans (Finset.Ico (runPrefix m j.1) (runPrefix m (j.1 + 1))).card
  · refine Finset.card_bij (fun i _ ↦ i.1)
      (fun i hi ↦ Finset.mem_Ico.mpr ((runIndex_eq_iff hr m hm_sum i j).mp
        (Finset.mem_filter.mp hi).2))
      (fun _ _ _ _ h ↦ Fin.ext h) (fun x hx ↦ ?_)
    have hx' := Finset.mem_Ico.mp hx
    have hxn : x < n :=
      lt_of_lt_of_le hx'.2 (hm_sum ▸ runPrefix_eq_sum m ▸ monotone_runPrefix m j.2)
    exact ⟨⟨x, hxn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (runIndex_eq_iff hr m hm_sum ⟨x, hxn⟩ j).mpr hx'⟩, rfl⟩
  · rw [Nat.card_Ico, runPrefix_succ_fin, Nat.add_sub_cancel_left]

/-- Outside the range of `v`, `spotCapacity` of `expandVector` vanishes. -/
theorem spotCapacity_expandVector_eq_zero {r n : ℕ} (hr : 0 < r) (v m : Fin r → ℕ)
    (hm_sum : ∑ j, m j = n) {s : ℕ} (hs : ∀ j : Fin r, v j ≠ s) :
    spotCapacity (expandVector hr v m hm_sum) s = 0 :=
  (spotCapacity_eq_zero_iff _ _).mpr fun i ↦ hs (runIndex hr m i)

/-- Compressed outcomes `B : Fin r → Finset (Fin n)`: ordered set partitions of `Fin n` with
block sizes `m : Fin r → ℕ`, omitting unavailable spots. -/
def compressedOutcomes (n : ℕ) {r : ℕ} (m : Fin r → ℕ) :
    Finset (Fin r → Finset (Fin n)) :=
  Finset.univ.filter fun B : Fin r → Finset (Fin n) ↦
    (∀ j : Fin r, (B j).card = m j) ∧
      (∀ i j : Fin r, i ≠ j → Disjoint (B i) (B j)) ∧
      Finset.univ.biUnion B = Finset.univ

theorem compressedOutcomes_def (n : ℕ) {r : ℕ} (m : Fin r → ℕ) :
    compressedOutcomes n m =
      Finset.univ.filter fun B : Fin r → Finset (Fin n) ↦
        (∀ j : Fin r, (B j).card = m j) ∧
          (∀ i j : Fin r, i ≠ j → Disjoint (B i) (B j)) ∧
          Finset.univ.biUnion B = Finset.univ := by rfl

@[simp, grind =]
theorem mem_compressedOutcomes {n r : ℕ} {m : Fin r → ℕ} {B : Fin r → Finset (Fin n)} :
    B ∈ compressedOutcomes n m ↔
      (∀ j : Fin r, (B j).card = m j) ∧
        (∀ i j : Fin r, i ≠ j → Disjoint (B i) (B j)) ∧
        Finset.univ.biUnion B = Finset.univ := by
  simp [compressedOutcomes_def]

/-- Drop unavailable blocks from `B_full : Fin M → Finset (Fin n)` by sampling at `v j - 1`. -/
def compressOutcome {r M n : ℕ} (v : Fin r → ℕ) (hv_pos : ∀ j, 1 ≤ v j) (hv_le : ∀ j, v j ≤ M)
    (B_full : Fin M → Finset (Fin n)) : Fin r → Finset (Fin n) :=
  fun j ↦ B_full ⟨v j - 1, by have := hv_pos j; have := hv_le j; omega⟩

theorem compressOutcome_def {r M n : ℕ} (v : Fin r → ℕ) (hv_pos : ∀ j, 1 ≤ v j)
    (hv_le : ∀ j, v j ≤ M) (B_full : Fin M → Finset (Fin n)) :
    compressOutcome v hv_pos hv_le B_full =
      fun j ↦ B_full ⟨v j - 1, by have := hv_pos j; have := hv_le j; omega⟩ := by rfl

@[simp, grind =]
theorem compressOutcome_apply {r M n : ℕ} (v : Fin r → ℕ) (hv_pos : ∀ j, 1 ≤ v j)
    (hv_le : ∀ j, v j ≤ M) (B_full : Fin M → Finset (Fin n)) (j : Fin r) :
    compressOutcome v hv_pos hv_le B_full j =
      B_full ⟨v j - 1, by have := hv_pos j; have := hv_le j; omega⟩ := by rfl

/-- Expand a compressed outcome `B : Fin r → Finset (Fin n)` to `Fin M → Finset (Fin n)` by
inserting `∅` at unavailable spots `s.1 + 1 ∉ Set.range v`. -/
def expandOutcome {r n : ℕ} (v : Fin r → ℕ) (M : ℕ) (B : Fin r → Finset (Fin n)) :
    Fin M → Finset (Fin n) :=
  fun s ↦ (Finset.univ.filter fun j : Fin r ↦ v j = s.1 + 1).biUnion B

theorem expandOutcome_def {r n : ℕ} (v : Fin r → ℕ) (M : ℕ) (B : Fin r → Finset (Fin n)) :
    expandOutcome v M B =
      fun s ↦ (Finset.univ.filter fun j : Fin r ↦ v j = s.1 + 1).biUnion B := by rfl

@[simp, grind =]
theorem expandOutcome_apply {r n : ℕ} (v : Fin r → ℕ) (M : ℕ) (B : Fin r → Finset (Fin n))
    (s : Fin M) :
    expandOutcome v M B s =
      (Finset.univ.filter fun j : Fin r ↦ v j = s.1 + 1).biUnion B := by rfl

/-- Evaluating `expandOutcome` at an available spot index `v j - 1` recovers block `B j`. -/
theorem expandOutcome_apply_v {r M n : ℕ} {v : Fin r → ℕ} (hv_strict : StrictMono v)
    (hv_pos : ∀ j, 1 ≤ v j) (hv_le : ∀ j, v j ≤ M) (B : Fin r → Finset (Fin n)) (j : Fin r) :
    expandOutcome v M B ⟨v j - 1, by have := hv_pos j; have := hv_le j; omega⟩ = B j := by
  rw [expandOutcome_apply]
  have hflt : (Finset.univ.filter fun d : Fin r ↦ v d = (v j - 1) + 1) = {j} := by
    ext d; simp [Nat.sub_add_cancel (hv_pos j), hv_strict.injective.eq_iff]
  dsimp only; rw [hflt, Finset.singleton_biUnion]

/-- Evaluating `expandOutcome` at an unavailable spot `s` returns `∅`. -/
theorem expandOutcome_apply_empty {r M n : ℕ} {v : Fin r → ℕ} (B : Fin r → Finset (Fin n))
    {s : Fin M} (hs : ∀ j : Fin r, v j ≠ s.1 + 1) :
    expandOutcome v M B s = ∅ := by
  rw [expandOutcome_apply, Finset.filter_eq_empty_iff.mpr fun j _ ↦ hs j, Finset.biUnion_empty]

/-- Equivalence between `uOutcomeSpace (expandVector ...)` and `compressedOutcomes n m`. -/
def uOutcomeCompressedEquiv {r n : ℕ} (hr : 0 < r) (v m : Fin r → ℕ)
    (hv_pos : 1 ≤ v ⟨0, hr⟩) (hv_strict : StrictMono v)
    (hm_pos : ∀ j, 1 ≤ m j) (hm_sum : ∑ j, m j = n) :
    {B_full // B_full ∈ uOutcomeSpace (expandVector hr v m hm_sum)
      (one_le_expandVector hr v m hm_sum hv_pos hv_strict)
      (monotone_expandVector hr v m hm_sum hv_strict)} ≃
      {B // B ∈ compressedOutcomes n m} :=
  have hv_all_pos : ∀ j : Fin r, 1 ≤ v j :=
    fun j ↦ hv_pos.trans (hv_strict.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)))
  have hv_le : ∀ j : Fin r, v j ≤ maxSpot (expandVector hr v m hm_sum) := fun j ↦ by
    rw [maxSpot_expandVector hr v m hm_pos hm_sum hv_strict]
    exact hv_strict.monotone (Fin.le_def.mpr (Nat.le_sub_one_of_lt j.isLt))
  { toFun := fun B_full ↦
      ⟨compressOutcome v hv_all_pos hv_le B_full.1, by
        obtain ⟨hcap, huniq⟩ := (mem_uOutcomeSpace_iff _ _ B_full.1).mp B_full.2
        rw [mem_compressedOutcomes]
        refine ⟨fun j ↦ ?_, fun i j hij ↦ ?_, ?_⟩
        · rw [compressOutcome_apply, hcap, Nat.sub_add_cancel (hv_all_pos j),
            spotCapacity_expandVector_apply hr v m hm_sum hv_strict j]
        · refine Finset.disjoint_left.mpr fun x hxi hxj ↦ hij ?_
          rw [compressOutcome_apply] at hxi hxj
          have hval : v i - 1 = v j - 1 := congrArg Fin.val ((huniq x).unique hxi hxj)
          have := hv_all_pos i; have := hv_all_pos j
          exact hv_strict.injective (by omega)
        · ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
          obtain ⟨s, hxs, _⟩ := huniq x
          have hne0 : spotCapacity (expandVector hr v m hm_sum) (s.1 + 1) ≠ 0 :=
            hcap s ▸ Finset.card_ne_zero.mpr ⟨x, hxs⟩
          have hex : ∃ j : Fin r, v j = s.1 + 1 := by
            by_contra hnot; push Not at hnot
            exact hne0 (spotCapacity_expandVector_eq_zero hr v m hm_sum hnot)
          obtain ⟨j, hj⟩ := hex
          refine ⟨j, ?_⟩; rw [compressOutcome_apply]
          have hs_eq : (⟨v j - 1, by have := hv_all_pos j; have := hv_le j; omega⟩ :
              Fin (maxSpot (expandVector hr v m hm_sum))) = s := Fin.ext (by dsimp only; omega)
          rwa [hs_eq]⟩
    invFun := fun B ↦
      ⟨expandOutcome v (maxSpot (expandVector hr v m hm_sum)) B.1, by
        obtain ⟨hBcard, hBdisj, hBunion⟩ := mem_compressedOutcomes.mp B.2
        rw [mem_uOutcomeSpace_iff]
        refine ⟨fun s ↦ ?_, fun x ↦ ?_⟩
        · by_cases hex : ∃ j : Fin r, v j = s.1 + 1
          · obtain ⟨j, hj⟩ := hex
            have hs_eq : s = ⟨v j - 1, by have := hv_all_pos j; have := hv_le j; omega⟩ :=
              Fin.ext (by dsimp only; omega)
            have hlhs : expandOutcome v (maxSpot (expandVector hr v m hm_sum)) B.1 s = B.1 j := by
              rw [hs_eq, expandOutcome_apply_v hv_strict hv_all_pos hv_le]
            rw [hlhs, hBcard j, ← hj, spotCapacity_expandVector_apply hr v m hm_sum hv_strict j]
          · push Not at hex
            rw [expandOutcome_apply_empty B.1 hex,
              spotCapacity_expandVector_eq_zero hr v m hm_sum hex, Finset.card_empty]
        · have hxU : x ∈ Finset.univ.biUnion B.1 := hBunion.symm ▸ Finset.mem_univ x
          obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hxU
          refine ⟨⟨v j - 1, by have := hv_all_pos j; have := hv_le j; omega⟩, ?_, fun s' hs' ↦ ?_⟩
          · dsimp only; rw [expandOutcome_apply_v hv_strict hv_all_pos hv_le]; exact hxj
          · dsimp only at hs'
            rw [expandOutcome_apply, Finset.mem_biUnion] at hs'
            obtain ⟨j', hj'f, hxj'⟩ := hs'
            have hj'_eq := (Finset.mem_filter.mp hj'f).2
            have heq : j' = j := by
              by_contra hne
              exact Finset.disjoint_left.mp (hBdisj j j' (Ne.symm hne)) hxj hxj'
            subst heq; exact Fin.ext (by dsimp only; omega)⟩
    left_inv := fun B_full ↦ Subtype.ext (funext fun s ↦ by
      dsimp only
      obtain ⟨hcap, _⟩ := (mem_uOutcomeSpace_iff _ _ B_full.1).mp B_full.2
      by_cases hex : ∃ j : Fin r, v j = s.1 + 1
      · obtain ⟨j, hj⟩ := hex
        have hs_eq : s = ⟨v j - 1, by have := hv_all_pos j; have := hv_le j; omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hs_eq, expandOutcome_apply_v hv_strict hv_all_pos hv_le, compressOutcome_apply]
      · push Not at hex
        have h0 : B_full.1 s = ∅ := Finset.card_eq_zero.mp
          (hcap s ▸ spotCapacity_expandVector_eq_zero hr v m hm_sum hex)
        rw [expandOutcome_apply_empty _ hex, h0])
    right_inv := fun B ↦ Subtype.ext (funext fun j ↦ by
      dsimp only; rw [compressOutcome_apply, expandOutcome_apply_v hv_strict hv_all_pos hv_le]) }

@[simp, grind =]
theorem uOutcomeCompressedEquiv_apply_coe {r n : ℕ} (hr : 0 < r) (v m : Fin r → ℕ)
    (hv_pos : 1 ≤ v ⟨0, hr⟩) (hv_strict : StrictMono v)
    (hm_pos : ∀ j, 1 ≤ m j) (hm_sum : ∑ j, m j = n)
    (B_full : {B_full // B_full ∈ uOutcomeSpace (expandVector hr v m hm_sum)
      (one_le_expandVector hr v m hm_sum hv_pos hv_strict)
      (monotone_expandVector hr v m hm_sum hv_strict)}) :
    (uOutcomeCompressedEquiv hr v m hv_pos hv_strict hm_pos hm_sum B_full).1 =
      compressOutcome v
        (fun j ↦ hv_pos.trans (hv_strict.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))))
        (fun j ↦ by
          rw [maxSpot_expandVector hr v m hm_pos hm_sum hv_strict]
          exact hv_strict.monotone (Fin.le_def.mpr (Nat.le_sub_one_of_lt j.isLt)))
        B_full.1 := by rfl

@[simp, grind =]
theorem uOutcomeCompressedEquiv_symm_coe {r n : ℕ} (hr : 0 < r) (v m : Fin r → ℕ)
    (hv_pos : 1 ≤ v ⟨0, hr⟩) (hv_strict : StrictMono v)
    (hm_pos : ∀ j, 1 ≤ m j) (hm_sum : ∑ j, m j = n)
    (B : {B // B ∈ compressedOutcomes n m}) :
    ((uOutcomeCompressedEquiv hr v m hv_pos hv_strict hm_pos hm_sum).symm B).1 =
      expandOutcome v (maxSpot (expandVector hr v m hm_sum)) B.1 := by rfl

/-- For `v = ![3, 5]`, compressing `![∅, ∅, {1, 2}, ∅, {0, 3}]` drops unavailable spots `1, 2, 4`
and leaves `![{1, 2}, {0, 3}]`. -/
theorem example_5_8 :
    let v : Fin 2 → ℕ := ![3, 5]
    let B_full : Fin 5 → Finset (Fin 4) := ![∅, ∅, {1, 2}, ∅, {0, 3}]
    compressOutcome v (fun j ↦ by fin_cases j <;> decide) (fun j ↦ by fin_cases j <;> decide)
      B_full = ![{1, 2}, {0, 3}] := by
  intro v B_full; funext j; fin_cases j <;> decide

end Compressed

/-! ### The `ℓ_{j, t}` count and `S(B; κ)` -/

section EllAndTail

/-- The sequence `0, v 0, …, v (r - 1)` prepending `0` to the available spot values `v`. -/
def spot0 {r : ℕ} (v : Fin r → ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => if h : t < r then v ⟨t, h⟩ else 0

@[simp, grind =]
theorem spot0_zero {r : ℕ} (v : Fin r → ℕ) : spot0 v 0 = 0 := by rfl

/-- At `t + 1` with `t < r`, `spot0 v (t + 1)` evaluates to `v ⟨t, ht⟩`. -/
theorem spot0_succ {r : ℕ} (v : Fin r → ℕ) {t : ℕ} (ht : t < r) :
    spot0 v (t + 1) = v ⟨t, ht⟩ := by
  rw [spot0]; split_ifs; rfl

/-- For a compressed outcome `B`, lucky block subsets `L`, block `j`, and step `t`
(`0 ≤ t ≤ j.1 + 1`), `ellCount B L j t` counts unlucky cars `b ∈ B j \ L j` that exceed every
car in `B d` for `t - 1 ≤ d.1 < j.1` (returning `0` at `t = 0`). -/
def ellCount {r n : ℕ} (B L : Fin r → Finset (Fin n)) (j : Fin r) (t : ℕ) : ℕ :=
  if t = 0 then 0
  else ((B j \ L j).filter fun b ↦
    ∀ d : Fin r, t - 1 ≤ d.1 → d.1 < j.1 → ∀ c ∈ B d, c < b).card

theorem ellCount_def {r n : ℕ} (B L : Fin r → Finset (Fin n)) (j : Fin r) (t : ℕ) :
    ellCount B L j t =
      if t = 0 then 0
      else ((B j \ L j).filter fun b ↦
        ∀ d : Fin r, t - 1 ≤ d.1 → d.1 < j.1 → ∀ c ∈ B d, c < b).card := by rfl

@[simp, grind =]
theorem ellCount_zero {r n : ℕ} (B L : Fin r → Finset (Fin n)) (j : Fin r) :
    ellCount B L j 0 = 0 := by simp [ellCount_def]

@[simp, grind =]
theorem ellCount_self {r n : ℕ} (B L : Fin r → Finset (Fin n)) (j : Fin r) :
    ellCount B L j (j.1 + 1) = (B j \ L j).card := by
  rw [ellCount_def]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
  congr 1; ext b; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro _ _ hd1 hd2; omega

/-- `ellCount B L j` is monotone in the step index `t`. -/
theorem ellCount_mono {r n : ℕ} (B L : Fin r → Finset (Fin n)) (j : Fin r)
    {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    ellCount B L j t₁ ≤ ellCount B L j t₂ := by
  rw [ellCount_def, ellCount_def]; split_ifs with h1 h2
  · exact le_rfl
  · exact Nat.zero_le _
  · omega
  · exact Finset.card_le_card fun b hb ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).1,
      fun d hd1 hd2 ↦ (Finset.mem_filter.mp hb).2 d (by omega) hd2⟩

/-- For `0 < t ≤ j.1` and positive multiplicities `m`, `ellCount B L j t` equals the cardinality
of `{b ∈ B j | max (⋃ d ∈ [t - 1, j.1), B d) < b} ∩ (B j \ L j)`. -/
theorem ellCount_eq_card_filter_max' {r n : ℕ} {m : Fin r → ℕ}
    (hm_pos : ∀ d : Fin r, 1 ≤ m d) {B : Fin r → Finset (Fin n)} (hB : B ∈ compressedOutcomes n m)
    (L : Fin r → Finset (Fin n)) (j : Fin r) {t : ℕ} (ht1 : 0 < t) (ht2 : t ≤ j.1) :
    let U := (Finset.Ico (t - 1) j.1).biUnion fun d ↦ if hd : d < r then B ⟨d, hd⟩ else ∅
    ∃ hU : U.Nonempty,
      ellCount B L j t = (((B j).filter fun b ↦ U.max' hU < b) ∩ (B j \ L j)).card := by
  intro U
  have hBcard := (mem_compressedOutcomes.mp hB).1
  have hlt_r : t - 1 < r := by have := j.2; omega
  obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp (hBcard ⟨t - 1, hlt_r⟩ ▸ hm_pos ⟨t - 1, hlt_r⟩)
  have hU_ne : U.Nonempty := ⟨c₀, Finset.mem_biUnion.mpr
    ⟨t - 1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, by simp [hlt_r, hc₀]⟩⟩
  refine ⟨hU_ne, ?_⟩
  rw [ellCount_def]; simp only [Nat.ne_of_gt ht1, ↓reduceIte]; congr 1; ext b
  simp only [U, Finset.mem_filter, Finset.mem_inter, Finset.mem_sdiff, Finset.max'_lt_iff,
    Finset.mem_biUnion, Finset.mem_Ico]
  refine ⟨fun ⟨⟨hbB, hbL⟩, hfor⟩ ↦ ⟨⟨hbB, fun c ⟨d, hd, hcd⟩ ↦ ?_⟩, hbB, hbL⟩,
    fun ⟨⟨_, hmax⟩, hbB, hbL⟩ ↦
      ⟨⟨hbB, hbL⟩, fun d hd1 hd2 c hc ↦ hmax c ⟨d.1, ⟨hd1, hd2⟩, by simp [d.2, hc]⟩⟩⟩
  split_ifs at hcd with hdr
  · exact hfor ⟨d, hdr⟩ hd.1 hd.2 c hcd
  · simp at hcd

/-- Tuples `L : Fin r → Finset (Fin n)` choosing `κ j` lucky cars in `B j` for `1 ≤ j.1`, with
`L 0 = ∅`. -/
def tailLuckyFinset {r n : ℕ} (B : Fin r → Finset (Fin n)) (κ : Fin r → ℕ) :
    Finset (Fin r → Finset (Fin n)) :=
  Fintype.piFinset fun j : Fin r ↦ if j.1 = 0 then {∅} else (B j).powersetCard (κ j)

theorem tailLuckyFinset_def {r n : ℕ} (B : Fin r → Finset (Fin n)) (κ : Fin r → ℕ) :
    tailLuckyFinset B κ =
      Fintype.piFinset fun j : Fin r ↦ if j.1 = 0 then {∅} else (B j).powersetCard (κ j) := by rfl

@[simp, grind =]
theorem mem_tailLuckyFinset {r n : ℕ} (B : Fin r → Finset (Fin n)) (κ : Fin r → ℕ)
    (L : Fin r → Finset (Fin n)) :
    L ∈ tailLuckyFinset B κ ↔
      ∀ j : Fin r, if j.1 = 0 then L j = ∅ else L j ⊆ B j ∧ (L j).card = κ j := by
  simp only [tailLuckyFinset_def, Fintype.mem_piFinset]
  exact forall_congr' fun _ ↦ by split_ifs <;> simp

/-- Tail preference sum `S(B; κ)` over lucky-car choices in blocks `j` with `1 ≤ j.1`, multiplying
`(v j - spot0 v (t - 1) - 1) ^ (ellCount B L j t - ellCount B L j (t - 1))` across
`t ∈ Finset.Icc 1 (j.1 + 1)`. -/
def tailLuckyPrefCount {r n : ℕ} (v : Fin r → ℕ) (B : Fin r → Finset (Fin n))
    (κ : Fin r → ℕ) : ℕ :=
  ∑ L ∈ tailLuckyFinset B κ,
    ∏ j ∈ (Finset.univ : Finset (Fin r)).filter (fun j ↦ 1 ≤ j.1),
      ∏ t ∈ Finset.Icc 1 (j.1 + 1),
        (v j - spot0 v (t - 1) - 1) ^ (ellCount B L j t - ellCount B L j (t - 1))

theorem tailLuckyPrefCount_def {r n : ℕ} (v : Fin r → ℕ) (B : Fin r → Finset (Fin n))
    (κ : Fin r → ℕ) :
    tailLuckyPrefCount v B κ =
      ∑ L ∈ tailLuckyFinset B κ,
        ∏ j ∈ (Finset.univ : Finset (Fin r)).filter (fun j ↦ 1 ≤ j.1),
          ∏ t ∈ Finset.Icc 1 (j.1 + 1),
            (v j - spot0 v (t - 1) - 1) ^ (ellCount B L j t - ellCount B L j (t - 1)) := by rfl

end EllAndTail

/-! ### Enumerating `u`-parking functions with `k` lucky cars -/

section Enumeration

private theorem sum_uOutcomeSet_eq_sum_uOutcomeSpace {n : ℕ} (hn : 0 < n) {u : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (I : Finset (Fin n)) :
    ∑ B_full ∈ uOutcomeSet u hu_pos hu_mono I,
        ∏ b ∈ Finset.univ \ I, leftStreak B_full (spotOf (one_le_maxSpot hn hu_pos) B_full b) b =
      ∑ B_full ∈ uOutcomeSpace u hu_pos hu_mono,
        ∏ b ∈ Finset.univ \ I,
          leftStreak B_full (spotOf (one_le_maxSpot hn hu_pos) B_full b) b := by
  have hM := one_le_maxSpot hn hu_pos
  refine Finset.sum_subset
    (fun B_full hB ↦ ((mem_uOutcomeSet_iff hn hu_pos hu_mono I B_full).mp hB).1)
    (fun B_full hBsp hBnot ↦ ?_)
  obtain ⟨_, hBuniq⟩ := (mem_uOutcomeSpace_iff hu_pos hu_mono B_full).mp hBsp
  rw [mem_uOutcomeSet_iff hn hu_pos hu_mono I B_full] at hBnot
  have hfail : ¬ ((∀ b ∈ B_full ⟨0, hM⟩, b ∈ I) ∧
      ∀ (i : ℕ) (hi : i + 1 < maxSpot u),
        ∀ b₁ ∈ B_full ⟨i, Nat.lt_of_succ_lt hi⟩, ∀ b₂ ∈ B_full ⟨i + 1, hi⟩, b₂ < b₁ → b₂ ∈ I) :=
    fun hc ↦ hBnot ⟨hBsp, hc⟩
  rw [not_and_or] at hfail; rcases hfail with h1 | h2
  · push Not at h1; rcases h1 with ⟨b, hb0, hbI⟩
    refine Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hbI⟩) ?_
    rw [(mem_iff_spotOf_eq hM hBuniq ⟨0, hM⟩ b).mp hb0, leftStreak_zero]
  · push Not at h2; rcases h2 with ⟨i, hi, b₁, hb₁, b₂, hb₂, hlt, hb₂I⟩
    refine Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ b₂, hb₂I⟩) ?_
    rw [(mem_iff_spotOf_eq hM hBuniq ⟨i + 1, hi⟩ b₂).mp hb₂, leftStreak_succ]
    exact ite_eq_right_iff.mpr fun h ↦
      False.elim (lt_asymm hlt (((blockMax?_lt_coe_iff _ b₂).mp h) b₁ hb₁))

private theorem sum_powersetCard_eq_sum_split {r n : ℕ} (hr : 0 < r) {m : Fin r → ℕ}
    {B : Fin r → Finset (Fin n)} (hB : B ∈ compressedOutcomes n m) (k : ℕ) (w : Fin n → ℕ) :
    ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ b ∈ Finset.univ \ I, w b =
      ∑ κ ∈ boundedWeakCompositions m k,
        ∑ L₀ ∈ (B ⟨0, hr⟩).powersetCard (κ ⟨0, hr⟩),
          ∑ L ∈ tailLuckyFinset B κ,
            (∏ b ∈ B ⟨0, hr⟩ \ L₀, w b) *
              ∏ j ∈ (Finset.univ : Finset (Fin r)).filter (fun j ↦ 1 ≤ j.1),
                ∏ b ∈ B j \ L j, w b := by
  classical
  obtain ⟨hBcard, hBdisj, hBunion⟩ := mem_compressedOutcomes.mp hB
  let κOf : Finset (Fin n) → Fin r → ℕ := fun I j ↦ (I ∩ B j).card
  have hbiI : ∀ I : Finset (Fin n), (Finset.univ.biUnion fun j : Fin r ↦ I ∩ B j) = I := fun I ↦ by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
    refine ⟨fun ⟨_, hxI, _⟩ ↦ hxI, fun hxI ↦ ?_⟩
    obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp (hBunion.symm ▸ Finset.mem_univ x)
    exact ⟨j, hxI, hxj⟩
  have hmaps : ∀ I ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      κOf I ∈ boundedWeakCompositions m k := fun I hI ↦ by
    rw [mem_boundedWeakCompositions_iff]
    refine ⟨fun j ↦ (Finset.card_le_card Finset.inter_subset_right).trans_eq (hBcard j), ?_⟩
    rw [← Finset.card_biUnion (fun i _ j _ hij ↦
      (hBdisj i j hij).mono Finset.inter_subset_right Finset.inter_subset_right), hbiI I,
      (Finset.mem_powersetCard.mp hI).2]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun κ hκ ↦ ?_
  obtain ⟨_, hκsum⟩ := mem_boundedWeakCompositions_iff.mp hκ
  rw [← Finset.sum_product']
  let mkM : Finset (Fin n) × (Fin r → Finset (Fin n)) → Fin r → Finset (Fin n) :=
    fun p j ↦ if j.1 = 0 then p.1 else p.2 j
  have hinter : ∀ (M : Fin r → Finset (Fin n)), (∀ j, M j ⊆ B j) → ∀ j : Fin r,
      (Finset.univ.biUnion M) ∩ B j = M j := fun M hMB j ↦ by
    ext x; simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨fun ⟨⟨i, hxi⟩, hxj⟩ ↦ ?_, fun hxj ↦ ⟨⟨j, hxj⟩, hMB j hxj⟩⟩
    by_cases hij : i = j
    · exact hij ▸ hxi
    · exact absurd hxj (Finset.disjoint_left.mp (hBdisj i j hij) (hMB i hxi))
  have huniv : (Finset.univ : Finset (Fin r)) =
      insert ⟨0, hr⟩ ((Finset.univ : Finset (Fin r)).filter fun j ↦ 1 ≤ j.1) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, Fin.ext_iff,
      true_iff]
    omega
  refine Finset.sum_bij'
    (fun I _ ↦ (I ∩ B ⟨0, hr⟩, fun j ↦ if j.1 = 0 then ∅ else I ∩ B j))
    (fun p _ ↦ Finset.univ.biUnion (mkM p))
    (fun I hIf ↦ ?_) (fun p hp ↦ ?_) (fun I _ ↦ ?_) (fun p hp ↦ ?_) (fun I _ ↦ ?_)
  · have hIκ := (Finset.mem_filter.mp hIf).2
    refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.inter_subset_right, congrFun hIκ ⟨0, hr⟩⟩, (mem_tailLuckyFinset B κ _).mpr fun j ↦ ?_⟩
    simp only; split_ifs with hj0
    · rfl
    · exact ⟨Finset.inter_subset_right, congrFun hIκ j⟩
  · obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp; rw [mem_tailLuckyFinset] at hp2
    have hMB : ∀ j, mkM p j ⊆ B j ∧ (mkM p j).card = κ j := fun j ↦ by
      dsimp only [mkM]; split_ifs with hj0
      · exact (Fin.ext hj0 : j = ⟨0, hr⟩) ▸ Finset.mem_powersetCard.mp hp1
      · have hj := hp2 j; simp only [hj0, ↓reduceIte] at hj; exact hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [Finset.card_biUnion (fun i _ j _ hij ↦ (hBdisj i j hij).mono (hMB i).1 (hMB j).1),
        ← hκsum]
      exact Finset.sum_congr rfl fun j _ ↦ (hMB j).2
    · funext j; dsimp only [κOf]; rw [hinter (mkM p) (fun i ↦ (hMB i).1) j, (hMB j).2]
  · refine (Finset.biUnion_congr rfl fun j _ ↦ ?_).trans (hbiI I)
    simp only [mkM]; split_ifs with hj0
    · exact congrArg (I ∩ B ·) (Fin.ext hj0 : j = ⟨0, hr⟩).symm
    · rfl
  · obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp; rw [mem_tailLuckyFinset] at hp2
    have hMB : ∀ j, mkM p j ⊆ B j := fun j ↦ by
      dsimp only [mkM]; split_ifs with hj0
      · exact (Fin.ext hj0 : j = ⟨0, hr⟩) ▸ (Finset.mem_powersetCard.mp hp1).1
      · have hj := hp2 j; simp only [hj0, ↓reduceIte] at hj; exact hj.1
    ext1
    · simpa [mkM] using hinter (mkM p) hMB ⟨0, hr⟩
    · funext j; simp only; split_ifs with hj0
      · have hj := hp2 j; simp only [hj0, ↓reduceIte] at hj; exact hj.symm
      · simpa [mkM, hj0] using hinter (mkM p) hMB j
  · have hsdiff : Finset.univ \ I = Finset.univ.biUnion (fun j : Fin r ↦ B j \ (I ∩ B j)) := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_inter]
      refine ⟨fun hxI ↦ ?_, fun ⟨_, hxj, hnot⟩ hxI ↦ hnot ⟨hxI, hxj⟩⟩
      obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp (hBunion.symm ▸ Finset.mem_univ x)
      exact ⟨j, hxj, fun ⟨hxI', _⟩ ↦ hxI hxI'⟩
    rw [hsdiff, Finset.prod_biUnion (fun i _ j _ hij ↦
      (hBdisj i j hij).mono Finset.sdiff_subset Finset.sdiff_subset)]
    conv_lhs => rw [huniv]
    rw [Finset.prod_insert (by simp)]; congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj1 : j.1 ≠ 0 := by have := (Finset.mem_filter.mp hj).2; omega
    simp [hj1]

private theorem leftStreak_expandOutcome_step {r M n : ℕ} {v : Fin r → ℕ}
    (hv_all_pos : ∀ d : Fin r, 1 ≤ v d) (hv_strict : StrictMono v) (hv_le : ∀ d : Fin r, v d ≤ M)
    (B L : Fin r → Finset (Fin n)) {j : Fin r} {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ j.1 + 1)
    {b : Fin n}
    (hb_hi : b ∈ (B j \ L j).filter fun b ↦
      ∀ d : Fin r, t - 1 ≤ d.1 → d.1 < j.1 → ∀ c ∈ B d, c < b)
    (hb_lo : b ∉ if t - 1 = 0 then ∅ else (B j \ L j).filter fun b ↦
      ∀ d : Fin r, t - 2 ≤ d.1 → d.1 < j.1 → ∀ c ∈ B d, c < b) :
    leftStreak (expandOutcome v M B) ⟨v j - 1, by have := hv_all_pos j; have := hv_le j; omega⟩ b =
      v j - spot0 v (t - 1) - 1 := by
  let sj : Fin M := ⟨v j - 1, by have := hv_all_pos j; have := hv_le j; omega⟩
  obtain ⟨hbBL, hfor⟩ := Finset.mem_filter.mp hb_hi
  rcases eq_or_lt_of_le ht1 with rfl | ht_gt1
  · simp only [Nat.sub_self, spot0_zero, Nat.sub_zero]
    refine le_antisymm (leftStreak_le _ sj b) ((le_leftStreak_iff _ sj b le_rfl).mpr fun s hs ↦ ?_)
    by_cases hex : ∃ d : Fin r, v d = s + 1
    · obtain ⟨d, hd⟩ := hex
      have hdj : d.1 < j.1 :=
        Fin.lt_def.mp (hv_strict.lt_iff_lt.mp (by dsimp only [sj] at hs; omega))
      have hs_eq : (⟨s, lt_trans hs.2 sj.2⟩ : Fin M) =
          ⟨v d - 1, by have := hv_all_pos d; have := hv_le d; omega⟩ := Fin.ext (by dsimp; omega)
      rw [hs_eq, expandOutcome_apply_v hv_strict hv_all_pos hv_le B d, blockMax?_lt_coe_iff]
      exact hfor d (Nat.zero_le _) hdj
    · push Not at hex
      rw [expandOutcome_apply_empty B hex, blockMax?_empty]; exact WithBot.bot_lt_coe b
  · have ht2_lt : t - 2 < r := by have := j.2; omega
    let d₀ : Fin r := ⟨t - 2, ht2_lt⟩
    rw [show t - 1 = (t - 2) + 1 by omega, spot0_succ v ht2_lt]
    have hvd₀_lt : v d₀ < v j := hv_strict (Fin.lt_def.mpr (by dsimp only [d₀]; omega))
    refine le_antisymm ?_
      ((le_leftStreak_iff _ sj b (by dsimp only [sj, d₀] at *; omega)).mpr fun s hs ↦ ?_)
    · by_contra hgt; push Not at hgt
      have hs₀_lt : v d₀ - 1 < sj.1 := by have := hv_all_pos d₀; dsimp only [sj]; omega
      have hs₀_ge : sj.1 - leftStreak (expandOutcome v M B) sj b ≤ v d₀ - 1 := by
        have := hv_all_pos d₀; dsimp only [sj, d₀] at *; omega
      have hmax := blockMax?_lt_of_leftStreak (expandOutcome v M B) sj b hs₀_ge hs₀_lt
      have hs₀_eq : (⟨v d₀ - 1, lt_trans hs₀_lt sj.2⟩ : Fin M) =
          ⟨v d₀ - 1, by have := hv_all_pos d₀; have := hv_le d₀; omega⟩ := rfl
      rw [hs₀_eq, expandOutcome_apply_v hv_strict hv_all_pos hv_le B d₀,
        blockMax?_lt_coe_iff] at hmax
      have hb_lo' : b ∉ (B j \ L j).filter fun b ↦
          ∀ d : Fin r, t - 2 ≤ d.1 → d.1 < j.1 → ∀ c ∈ B d, c < b := by
        have : t - 1 ≠ 0 := by omega
        simpa [this] using hb_lo
      refine hb_lo' (Finset.mem_filter.mpr ⟨hbBL, fun d hd1 hd2 c hc ↦ ?_⟩)
      rcases eq_or_lt_of_le hd1 with heq | hgt_d
      · exact hmax c ((Fin.ext (by dsimp only [d₀]; omega) : d = d₀) ▸ hc)
      · exact hfor d (by omega) hd2 c hc
    · by_cases hex : ∃ d : Fin r, v d = s + 1
      · obtain ⟨d, hd⟩ := hex
        have hvd_gt : v d₀ < v d := by
          have := hv_all_pos d₀; dsimp only [sj, d₀] at *; omega
        have hd_ge : t - 1 ≤ d.1 := by
          have := Fin.lt_def.mp (hv_strict.lt_iff_lt.mp hvd_gt); dsimp only [d₀] at this; omega
        have hd_lt : d.1 < j.1 :=
          Fin.lt_def.mp (hv_strict.lt_iff_lt.mp (by dsimp only [sj] at hs; omega))
        have hs_eq : (⟨s, lt_trans hs.2 sj.2⟩ : Fin M) =
            ⟨v d - 1, by have := hv_all_pos d; have := hv_le d; omega⟩ := Fin.ext (by dsimp; omega)
        rw [hs_eq, expandOutcome_apply_v hv_strict hv_all_pos hv_le B d, blockMax?_lt_coe_iff]
        exact hfor d hd_ge hd_lt
      · push Not at hex
        rw [expandOutcome_apply_empty B hex, blockMax?_empty]; exact WithBot.bot_lt_coe b

private theorem prod_leftStreak_block_eq {r M n : ℕ} {v : Fin r → ℕ}
    (hv_all_pos : ∀ d : Fin r, 1 ≤ v d) (hv_strict : StrictMono v) (hv_le : ∀ d : Fin r, v d ≤ M)
    (B L : Fin r → Finset (Fin n)) (j : Fin r) :
    (∏ b ∈ B j \ L j,
        leftStreak (expandOutcome v M B)
          ⟨v j - 1, by have := hv_all_pos j; have := hv_le j; omega⟩ b) =
      ∏ t ∈ Finset.Icc 1 (j.1 + 1),
        (v j - spot0 v (t - 1) - 1) ^ (ellCount B L j t - ellCount B L j (t - 1)) := by
  classical
  let E : ℕ → Finset (Fin n) := fun t ↦
    if t = 0 then ∅
    else (B j \ L j).filter fun b ↦
      ∀ d : Fin r, t - 1 ≤ d.1 → d.1 < j.1 → ∀ c ∈ B d, c < b
  have hE_card : ∀ t : ℕ, (E t).card = ellCount B L j t := fun t ↦ by
    rw [ellCount_def]; dsimp only [E]; split_ifs <;> rfl
  have hE_mono : ∀ {t₁ t₂ : ℕ}, t₁ ≤ t₂ → E t₁ ⊆ E t₂ := fun ht ↦ by
    dsimp only [E]; split_ifs with h1 h2
    · exact Finset.Subset.refl _
    · exact Finset.empty_subset _
    · omega
    · exact fun b hb ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).1,
        fun d hd1 hd2 ↦ (Finset.mem_filter.mp hb).2 d (by omega) hd2⟩
  have hE_top : E (j.1 + 1) = B j \ L j := by
    dsimp only [E]; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    ext b; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro _ _ hd1 hd2; omega
  let sj : Fin M := ⟨v j - 1, by have := hv_all_pos j; have := hv_le j; omega⟩
  have hrec : ∀ (N : ℕ), N ≤ j.1 + 1 →
      (∏ b ∈ E N, leftStreak (expandOutcome v M B) sj b) =
        ∏ t ∈ Finset.Icc 1 N,
          (v j - spot0 v (t - 1) - 1) ^ (ellCount B L j t - ellCount B L j (t - 1)) := by
    intro N; induction N with
    | zero => intro _; simp [E]
    | succ t ih =>
      intro ht_le
      have hsub : E t ⊆ E (t + 1) := hE_mono (Nat.le_succ t)
      rw [← Finset.prod_sdiff hsub, mul_comm, ih (Nat.le_of_succ_le ht_le)]
      have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp), mul_comm]; congr 1
      have hconst : ∀ b ∈ E (t + 1) \ E t,
          leftStreak (expandOutcome v M B) sj b = v j - spot0 v t - 1 := fun b hb ↦ by
        obtain ⟨hb1, hb0⟩ := Finset.mem_sdiff.mp hb
        simpa using leftStreak_expandOutcome_step hv_all_pos hv_strict hv_le B L
          (Nat.le_add_left 1 t) ht_le (by simpa [E] using hb1) (by simpa [E] using hb0)
      rw [Finset.prod_congr rfl hconst, Finset.prod_const, Finset.card_sdiff_of_subset hsub,
        hE_card (t + 1), hE_card t, Nat.add_sub_cancel]
  rw [← hE_top]; exact hrec (j.1 + 1) le_rfl

/-- For `u = (v_0^{m_0}, …, v_{r-1}^{m_{r-1}})` with `0 < r`, `1 ≤ v 0`, strictly increasing `v`,
and positive multiplicities `m` summing to `n`, the number of `u`-parking functions with `k` lucky
cars equals the sum over `κ ∈ boundedWeakCompositions m k` and `B ∈ compressedOutcomes n m` of
`(m 0).choose (κ 0) * (v 0 - 1) ^ (m 0 - κ 0) * tailLuckyPrefCount v B κ`. -/
theorem card_uLuckyPFSizeSet_eq {r n : ℕ} (hr : 0 < r) (v m : Fin r → ℕ)
    (hv_pos : 1 ≤ v ⟨0, hr⟩) (hv_strict : StrictMono v)
    (hm_pos : ∀ j, 1 ≤ m j) (hm_sum : ∑ j, m j = n) (k : ℕ) :
    (uLuckyPFSizeSet (expandVector hr v m hm_sum)
      (one_le_expandVector hr v m hm_sum hv_pos hv_strict)
      (monotone_expandVector hr v m hm_sum hv_strict) k).card =
      ∑ κ ∈ boundedWeakCompositions m k,
        ∑ B ∈ compressedOutcomes n m,
          (m ⟨0, hr⟩).choose (κ ⟨0, hr⟩) *
            (v ⟨0, hr⟩ - 1) ^ (m ⟨0, hr⟩ - κ ⟨0, hr⟩) *
            tailLuckyPrefCount v B κ := by
  have hn : 0 < n := by
    have := hm_pos ⟨0, hr⟩
    have := Finset.single_le_sum (f := m) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ (⟨0, hr⟩ : Fin r))
    omega
  have hu_pos := one_le_expandVector hr v m hm_sum hv_pos hv_strict
  have hu_mono := monotone_expandVector hr v m hm_sum hv_strict
  have hM := one_le_maxSpot hn hu_pos
  have hv_all_pos : ∀ j : Fin r, 1 ≤ v j :=
    fun j ↦ hv_pos.trans (hv_strict.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)))
  have hv_le : ∀ j : Fin r, v j ≤ maxSpot (expandVector hr v m hm_sum) := fun j ↦ by
    rw [maxSpot_expandVector hr v m hm_pos hm_sum hv_strict]
    exact hv_strict.monotone (Fin.le_def.mpr (Nat.le_sub_one_of_lt j.isLt))
  rw [← uLuckyPFSizeCount_def, uLuckyPFSizeCount_eq_sum_card_uLuckyPF]
  simp_rw [card_uLuckyPF_eq_sum_prod_leftStreak hn hu_pos hu_mono,
    sum_uOutcomeSet_eq_sum_uOutcomeSpace hn hu_pos hu_mono]
  rw [Finset.sum_comm]
  let eqv := uOutcomeCompressedEquiv hr v m hv_pos hv_strict hm_pos hm_sum
  have hbij :
      ∑ B_full ∈ uOutcomeSpace (expandVector hr v m hm_sum) hu_pos hu_mono,
          ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            ∏ b ∈ Finset.univ \ I, leftStreak B_full (spotOf hM B_full b) b =
        ∑ B ∈ compressedOutcomes n m,
          ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            ∏ b ∈ Finset.univ \ I,
              leftStreak (expandOutcome v (maxSpot (expandVector hr v m hm_sum)) B)
                (spotOf hM (expandOutcome v (maxSpot (expandVector hr v m hm_sum)) B) b) b := by
    refine Finset.sum_bij'
      (fun B_full hBf ↦ (eqv ⟨B_full, hBf⟩).1) (fun B hB ↦ (eqv.symm ⟨B, hB⟩).1)
      (fun B_full hBf ↦ (eqv ⟨B_full, hBf⟩).2) (fun B hB ↦ (eqv.symm ⟨B, hB⟩).2)
      (fun B_full hBf ↦ congrArg Subtype.val (eqv.symm_apply_apply ⟨B_full, hBf⟩))
      (fun B hB ↦ congrArg Subtype.val (eqv.apply_symm_apply ⟨B, hB⟩))
      (fun B_full hBf ↦ ?_)
    have hexp : expandOutcome v (maxSpot (expandVector hr v m hm_sum))
        (eqv ⟨B_full, hBf⟩).1 = B_full :=
      congrArg Subtype.val (eqv.symm_apply_apply ⟨B_full, hBf⟩)
    rw [hexp]
  rw [hbij]
  trans ∑ B ∈ compressedOutcomes n m, ∑ κ ∈ boundedWeakCompositions m k,
      (m ⟨0, hr⟩).choose (κ ⟨0, hr⟩) * (v ⟨0, hr⟩ - 1) ^ (m ⟨0, hr⟩ - κ ⟨0, hr⟩) *
        tailLuckyPrefCount v B κ
  · refine Finset.sum_congr rfl fun B hB ↦ ?_
    obtain ⟨_, hBuniq⟩ := (mem_uOutcomeSpace_iff hu_pos hu_mono _).mp (eqv.symm ⟨B, hB⟩).2
    obtain ⟨hBcard, _, _⟩ := mem_compressedOutcomes.mp hB
    have hspot_block : ∀ (j : Fin r) (b : Fin n), b ∈ B j →
        spotOf hM (expandOutcome v (maxSpot (expandVector hr v m hm_sum)) B) b =
          ⟨v j - 1, by have := hv_all_pos j; have := hv_le j; omega⟩ :=
      fun j b hbj ↦ by
        have hBuniq' : ∀ i : Fin n,
            ∃! s, i ∈ expandOutcome v (maxSpot (expandVector hr v m hm_sum)) B s := by
          simpa [eqv] using hBuniq
        exact (mem_iff_spotOf_eq hM hBuniq' _ b).mp
          (by rw [expandOutcome_apply_v hv_strict hv_all_pos hv_le B j]; exact hbj)
    rw [sum_powersetCard_eq_sum_split hr hB k (fun b ↦
      leftStreak (expandOutcome v (maxSpot (expandVector hr v m hm_sum)) B)
        (spotOf hM (expandOutcome v (maxSpot (expandVector hr v m hm_sum)) B) b) b)]
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    have hinner : ∀ L₀ ∈ (B ⟨0, hr⟩).powersetCard (κ ⟨0, hr⟩),
        (∑ L ∈ tailLuckyFinset B κ,
            (∏ b ∈ B ⟨0, hr⟩ \ L₀,
                leftStreak (expandOutcome v (maxSpot (expandVector hr v m hm_sum)) B)
                  (spotOf hM (expandOutcome v (maxSpot (expandVector hr v m hm_sum)) B) b) b) *
              ∏ j ∈ (Finset.univ : Finset (Fin r)).filter (fun j ↦ 1 ≤ j.1),
                ∏ b ∈ B j \ L j,
                  leftStreak (expandOutcome v (maxSpot (expandVector hr v m hm_sum)) B)
                    (spotOf hM (expandOutcome v (maxSpot (expandVector hr v m hm_sum)) B) b) b) =
          (v ⟨0, hr⟩ - 1) ^ (m ⟨0, hr⟩ - κ ⟨0, hr⟩) * tailLuckyPrefCount v B κ :=
      fun L₀ hL₀ ↦ by
        obtain ⟨hL₀_sub, hL₀_card⟩ := Finset.mem_powersetCard.mp hL₀
        have hL₀_eq : (∏ b ∈ B ⟨0, hr⟩ \ L₀,
            leftStreak (expandOutcome v (maxSpot (expandVector hr v m hm_sum)) B)
              (spotOf hM (expandOutcome v (maxSpot (expandVector hr v m hm_sum)) B) b) b) =
            (v ⟨0, hr⟩ - 1) ^ (m ⟨0, hr⟩ - κ ⟨0, hr⟩) := by
          have hsp0 : ∀ b ∈ B ⟨0, hr⟩ \ L₀,
              leftStreak (expandOutcome v (maxSpot (expandVector hr v m hm_sum)) B)
                (spotOf hM (expandOutcome v (maxSpot (expandVector hr v m hm_sum)) B) b) b =
              leftStreak (expandOutcome v (maxSpot (expandVector hr v m hm_sum)) B)
                ⟨v ⟨0, hr⟩ - 1, by have := hv_all_pos ⟨0, hr⟩; have := hv_le ⟨0, hr⟩; omega⟩ b :=
            fun b hb ↦ by rw [hspot_block ⟨0, hr⟩ b (Finset.mem_sdiff.mp hb).1]
          let Lz : Fin r → Finset (Fin n) := fun _ ↦ L₀
          rw [Finset.prod_congr rfl hsp0,
            prod_leftStreak_block_eq hv_all_pos hv_strict hv_le B Lz ⟨0, hr⟩]
          simp [Lz, Finset.card_sdiff_of_subset hL₀_sub, hBcard ⟨0, hr⟩, hL₀_card]
        rw [hL₀_eq, tailLuckyPrefCount_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun L _ ↦ congrArg _ (Finset.prod_congr rfl fun j _ ↦ ?_)
        have hsp : ∀ b ∈ B j \ L j,
            leftStreak (expandOutcome v (maxSpot (expandVector hr v m hm_sum)) B)
              (spotOf hM (expandOutcome v (maxSpot (expandVector hr v m hm_sum)) B) b) b =
            leftStreak (expandOutcome v (maxSpot (expandVector hr v m hm_sum)) B)
              ⟨v j - 1, by have := hv_all_pos j; have := hv_le j; omega⟩ b :=
          fun b hb ↦ by rw [hspot_block j b (Finset.mem_sdiff.mp hb).1]
        rw [Finset.prod_congr rfl hsp, prod_leftStreak_block_eq hv_all_pos hv_strict hv_le B L j]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard,
      hBcard ⟨0, hr⟩, smul_eq_mul, ← mul_assoc]
  · exact Finset.sum_comm

end Enumeration

/-! ### Closed-form specialization to `u = (i^{n-1}, j)` -/

section AlmostConst

/-- The two-level vector `u = (i, …, i, j)` of length `n` having `i` in the first `n - 1`
coordinates and `j` in the final coordinate. -/
def almostConstVector (n i j : ℕ) : Fin n → ℕ :=
  fun p ↦ if p.1 + 1 < n then i else j

theorem almostConstVector_def (n i j : ℕ) :
    almostConstVector n i j = fun p ↦ if p.1 + 1 < n then i else j := by rfl

@[simp, grind =]
theorem almostConstVector_apply (n i j : ℕ) (p : Fin n) :
    almostConstVector n i j p = if p.1 + 1 < n then i else j := by rfl

/-- When `1 ≤ i` and `i ≤ j`, every entry of `almostConstVector n i j` is at least `1`. -/
theorem almostConstVector_pos {n i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (p : Fin n) :
    1 ≤ almostConstVector n i j p := by
  rw [almostConstVector_apply]; split_ifs; exacts [hi, hi.trans hij]

/-- When `i ≤ j`, `almostConstVector n i j` is monotone. -/
theorem monotone_almostConstVector {n i j : ℕ} (hij : i ≤ j) :
    Monotone (almostConstVector n i j) := fun p q hpq ↦ by
  rw [almostConstVector_apply, almostConstVector_apply]
  have : p.1 ≤ q.1 := hpq
  split_ifs <;> first | exact le_rfl | exact hij | omega

/-- For `2 ≤ n`, `almostConstVector n i j` coincides with `expandVector` of `v = ![i, j]` and
`m = ![n - 1, 1]`. -/
theorem almostConstVector_eq_expandVector {n i j : ℕ} (hn : 2 ≤ n) :
    almostConstVector n i j =
      expandVector (by decide : 0 < 2) ![i, j] ![n - 1, 1]
        (by simp [Fin.sum_univ_two]; omega) := by
  have hm_sum : ∑ d : Fin 2, (![n - 1, 1] : Fin 2 → ℕ) d = n := by
    simp [Fin.sum_univ_two]; omega
  have hrp1 : runPrefix (![n - 1, 1] : Fin 2 → ℕ) 1 = n - 1 := by simp [runPrefix_def]
  have hrp2 : runPrefix (![n - 1, 1] : Fin 2 → ℕ) 2 = n := by rw [runPrefix_eq_sum, hm_sum]
  funext p; rw [almostConstVector_apply, expandVector_apply]
  split_ifs with hp
  · have hidx : runIndex (by decide : 0 < 2) (![n - 1, 1] : Fin 2 → ℕ) p = 0 := by
      rw [runIndex_eq_iff (by decide : 0 < 2) ![n - 1, 1] hm_sum p 0]
      simp only [Fin.val_zero, runPrefix_zero, zero_add, hrp1, zero_le, true_and]; omega
    rw [hidx]; rfl
  · have hidx : runIndex (by decide : 0 < 2) (![n - 1, 1] : Fin 2 → ℕ) p = 1 := by
      rw [runIndex_eq_iff (by decide : 0 < 2) ![n - 1, 1] hm_sum p 1]
      simp only [Fin.val_one, hrp1, hrp2]; have := p.2; omega
    rw [hidx]; rfl

private lemma uLuckyPFSizeSet_congr {n : ℕ} {u₁ u₂ : Fin n → ℕ} (hu : u₁ = u₂)
    (hpos₁ : ∀ p, 1 ≤ u₁ p) (hmono₁ : Monotone u₁)
    (hpos₂ : ∀ p, 1 ≤ u₂ p) (hmono₂ : Monotone u₂) (k : ℕ) :
    uLuckyPFSizeSet u₁ hpos₁ hmono₁ k = uLuckyPFSizeSet u₂ hpos₂ hmono₂ k := by
  subst hu; rfl

private theorem sum_compressedOutcomes_two_one {n : ℕ}
    (f : (Fin 2 → Finset (Fin n)) → ℕ) :
    ∑ B ∈ compressedOutcomes n (![n - 1, 1] : Fin 2 → ℕ), f B =
      ∑ a : Fin n, f ![Finset.univ.erase a, {a}] := by
  classical
  have hm_pos1 : ∀ B ∈ compressedOutcomes n (![n - 1, 1] : Fin 2 → ℕ), (B 1).Nonempty :=
    fun B hB ↦ Finset.card_pos.mp (by rw [(mem_compressedOutcomes.mp hB).1 1]; simp)
  refine (Finset.sum_bij' (fun a _ ↦ ![Finset.univ.erase a, {a}])
    (fun B hB ↦ (B 1).min' (hm_pos1 B hB))
    (fun a _ ↦ ?_) (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ by simp)
    (fun B hB ↦ ?_) (fun _ _ ↦ rfl)).symm
  · rw [mem_compressedOutcomes]
    refine ⟨fun d ↦ by fin_cases d <;> simp,
      fun d₁ d₂ hne ↦ by fin_cases d₁ <;> fin_cases d₂ <;> first | exact absurd rfl hne | simp,
      ?_⟩
    ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    by_cases hxa : x = a
    · exact ⟨1, by simp [hxa]⟩
    · exact ⟨0, by simp [hxa]⟩
  · obtain ⟨hBcard, hBdisj, hBunion⟩ := mem_compressedOutcomes.mp hB
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (hBcard 1)
    have hmin : (B 1).min' (hm_pos1 B hB) = a := by simp [ha]
    rw [hmin]
    have hB0 : B 0 = Finset.univ.erase a := by
      ext x; simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      refine ⟨fun hx0 hxa ↦ Finset.disjoint_left.mp (hBdisj 0 1 (by decide)) hx0
        (ha ▸ Finset.mem_singleton.mpr hxa), fun hxa ↦ ?_⟩
      obtain ⟨d, _, hxd⟩ := Finset.mem_biUnion.mp (hBunion.symm ▸ Finset.mem_univ x)
      fin_cases d
      · exact hxd
      · change x ∈ B 1 at hxd; rw [ha, Finset.mem_singleton] at hxd; exact absurd hxd hxa
    funext d; fin_cases d
    · simpa using hB0.symm
    · simpa using ha.symm

private lemma tailLuckyPrefCount_fin_two {n : ℕ} (i j : ℕ) (B : Fin 2 → Finset (Fin n))
    (κ : Fin 2 → ℕ) :
    tailLuckyPrefCount (![i, j] : Fin 2 → ℕ) B κ =
      ∑ L ∈ tailLuckyFinset B κ,
        (j - 1) ^ ellCount B L 1 1 *
          (j - i - 1) ^ ((B 1 \ L 1).card - ellCount B L 1 1) := by
  have hflt : ((Finset.univ : Finset (Fin 2)).filter fun d : Fin 2 ↦ 1 ≤ d.1) = {1} := by
    ext d; fin_cases d <;> decide
  have hIcc : Finset.Icc 1 ((1 : Fin 2).1 + 1) = {1, 2} := by decide
  have hs0 : spot0 (![i, j] : Fin 2 → ℕ) 0 = 0 := by rfl
  have hs1 : spot0 (![i, j] : Fin 2 → ℕ) 1 = i := by
    rw [spot0_succ (![i, j] : Fin 2 → ℕ) (by decide : 0 < 2)]; rfl
  rw [tailLuckyPrefCount_def]
  refine Finset.sum_congr rfl fun L _ ↦ ?_
  rw [hflt, Finset.prod_singleton, hIcc, Finset.prod_pair (by decide), ellCount_zero]
  have hself : ellCount B L 1 2 = (B 1 \ L 1).card := ellCount_self B L 1
  rw [hself]
  simp [hs0, hs1]

private theorem tailLuckyPrefCount_two_zero {n : ℕ} (hn : 2 ≤ n) (i j k : ℕ) (a : Fin n) :
    tailLuckyPrefCount (![i, j] : Fin 2 → ℕ) ![Finset.univ.erase a, {a}] ![k, 0] =
      if a = ⟨n - 1, by omega⟩ then j - 1 else j - i - 1 := by
  classical
  let B : Fin 2 → Finset (Fin n) := ![Finset.univ.erase a, {a}]
  have htail : tailLuckyFinset B ![k, 0] = {![∅, ∅]} := by
    ext L; rw [mem_tailLuckyFinset, Finset.mem_singleton]
    refine ⟨fun hL ↦ funext fun d ↦ ?_, fun h d ↦ by subst h; fin_cases d <;> simp⟩
    fin_cases d
    · simpa using hL 0
    · exact (by simpa using hL 1 : L 1 ⊆ B 1 ∧ L 1 = ∅).2
  change tailLuckyPrefCount ![i, j] B ![k, 0] = _
  rw [tailLuckyPrefCount_fin_two, htail, Finset.sum_singleton]
  have hc2 : (B 1 \ (![∅, ∅] : Fin 2 → Finset (Fin n)) 1).card = 1 := by simp [B]
  rw [hc2]
  split_ifs with ha_max
  · have hell1 : ellCount B ![∅, ∅] 1 1 = 1 := by
      rw [ellCount_def]
      simp only [one_ne_zero, ↓reduceIte, Nat.sub_self, B, Matrix.cons_val_one,
        Matrix.cons_val_zero, Finset.sdiff_empty]
      have hfilt : (({a} : Finset (Fin n)).filter fun b ↦
          ∀ d : Fin 2, 0 ≤ d.1 → d.1 < (1 : Fin 2).1 → ∀ c ∈ B d, c < b) = {a} := by
        ext b; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
        rintro rfl d _ hd2 c hc
        have hd0 : d = 0 := by fin_cases d <;> simp_all
        subst hd0 ha_max
        simp only [B, Matrix.cons_val_zero, Finset.mem_erase, Finset.mem_univ, and_true] at hc
        have := c.2; have : c.1 ≠ n - 1 := fun h ↦ hc (Fin.ext h)
        exact Fin.lt_def.mpr (by dsimp only; omega)
      rw [hfilt, Finset.card_singleton]
    rw [hell1]; simp
  · have hell1 : ellCount B ![∅, ∅] 1 1 = 0 := by
      rw [ellCount_def]
      simp only [one_ne_zero, ↓reduceIte, Nat.sub_self, B, Matrix.cons_val_one,
        Matrix.cons_val_zero, Finset.sdiff_empty, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro b hb hall; rw [Finset.mem_singleton] at hb; subst hb
      let top : Fin n := ⟨n - 1, by omega⟩
      have hmem : top ∈ B 0 := Finset.mem_erase.mpr ⟨Ne.symm ha_max, Finset.mem_univ top⟩
      have hlt := hall 0 (Nat.zero_le _) (by decide) top hmem
      have := b.2; rw [Fin.lt_def] at hlt; dsimp only [top] at hlt; omega
    rw [hell1]; simp

private theorem tailLuckyPrefCount_two_one {n : ℕ} (i j k₀ : ℕ) (a : Fin n) :
    tailLuckyPrefCount (![i, j] : Fin 2 → ℕ) ![Finset.univ.erase a, {a}] ![k₀, 1] = 1 := by
  classical
  let B : Fin 2 → Finset (Fin n) := ![Finset.univ.erase a, {a}]
  have htail : tailLuckyFinset B ![k₀, 1] = {![∅, {a}]} := by
    ext L; rw [mem_tailLuckyFinset, Finset.mem_singleton]
    refine ⟨fun hL ↦ funext fun d ↦ ?_, fun h d ↦ by subst h; fin_cases d <;> simp [B]⟩
    fin_cases d
    · simpa using hL 0
    · have h1 := hL 1
      simp only [Fin.val_one, one_ne_zero, ↓reduceIte, Matrix.cons_val_one,
        Matrix.cons_val_zero, B] at h1
      simpa using Finset.eq_of_subset_of_card_le h1.1 (by rw [h1.2]; simp)
  change tailLuckyPrefCount ![i, j] B ![k₀, 1] = 1
  rw [tailLuckyPrefCount_fin_two, htail, Finset.sum_singleton]
  have hc2 : (B 1 \ (![∅, {a}] : Fin 2 → Finset (Fin n)) 1).card = 0 := by simp [B]
  have hell1 : ellCount B ![∅, {a}] 1 1 = 0 := Nat.eq_zero_of_le_zero
    ((ellCount_mono B ![∅, {a}] 1 (by decide : 1 ≤ 2)).trans_eq
      ((ellCount_self B ![∅, {a}] 1).trans hc2))
  rw [hc2, hell1]; simp

private lemma sum_boundedWeakCompositions_two_one {m₀ k : ℕ} {f : (Fin 2 → ℕ) → ℕ}
    (hf : ∀ κ : Fin 2 → ℕ, m₀ < κ 0 → f κ = 0) :
    ∑ κ ∈ boundedWeakCompositions (![m₀, 1] : Fin 2 → ℕ) k, f κ =
      f ![k, 0] + if 1 ≤ k then f ![k - 1, 1] else 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rw [boundedWeakCompositions_zero, Finset.sum_singleton, ite_eq_right_iff.mpr (by omega),
      add_zero]
    congr 1; funext d; fin_cases d <;> rfl
  · rw [ite_eq_left_iff.mpr (fun h : ¬ 1 ≤ k ↦ absurd hk_pos h)]
    have hne : (![k, 0] : Fin 2 → ℕ) ≠ ![k - 1, 1] := fun h ↦ by
      have := congrFun h 1; simp at this
    rw [← Finset.sum_pair hne]
    refine Finset.sum_subset (fun κ hκ ↦ ?_) (fun κ hκ_pair hκ_not ↦ ?_)
    · simp only [mem_boundedWeakCompositions_iff, Fin.forall_fin_two, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one] at hκ
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hκ.1.2 with h0 | h1
      · left; funext d; fin_cases d <;> simp <;> omega
      · right; funext d; fin_cases d <;> simp <;> omega
    · apply hf κ; by_contra hle; push Not at hle
      apply hκ_not; rw [mem_boundedWeakCompositions_iff, Fin.forall_fin_two, Fin.sum_univ_two]
      rcases Finset.mem_insert.mp hκ_pair with rfl | hsingleton
      · exact ⟨⟨hle, Nat.zero_le 1⟩, by simp⟩
      · rw [Finset.mem_singleton] at hsingleton; subst hsingleton
        exact ⟨⟨hle, le_rfl⟩, by simp; omega⟩

/-- For `2 ≤ n`, `1 ≤ i`, `i < j`, and every `k : ℕ` (including `k = 0`), the number of
`(i^{n-1}, j)`-parking functions with `k` lucky cars equals
`(n - 1).choose k * (i - 1) ^ (n - 1 - k) * ((n - 1) * (j - i - 1) + (j - 1))` plus
`n * (n - 1).choose (k - 1) * (i - 1) ^ (n - k)` when `1 ≤ k`. -/
theorem card_uLuckyPFSizeSet_almostConst_all {n i j : ℕ} (hn : 2 ≤ n) (hi : 1 ≤ i) (hij : i < j)
    (k : ℕ) :
    (uLuckyPFSizeSet (almostConstVector n i j)
      (almostConstVector_pos hi hij.le)
      (monotone_almostConstVector hij.le) k).card =
      (n - 1).choose k * (i - 1) ^ (n - 1 - k) * ((n - 1) * (j - i - 1) + (j - 1)) +
        if 1 ≤ k then n * (n - 1).choose (k - 1) * (i - 1) ^ (n - k) else 0 := by
  have hr : 0 < 2 := by decide
  have hm_sum : ∑ d : Fin 2, (![n - 1, 1] : Fin 2 → ℕ) d = n := by
    simp [Fin.sum_univ_two]; omega
  have hv_strict : StrictMono (![i, j] : Fin 2 → ℕ) := fun d₁ d₂ hlt ↦ by
    fin_cases d₁ <;> fin_cases d₂ <;> simp_all
  have hm_pos : ∀ d : Fin 2, 1 ≤ (![n - 1, 1] : Fin 2 → ℕ) d := fun d ↦ by
    fin_cases d
    · simp; omega
    · simp
  rw [uLuckyPFSizeSet_congr (almostConstVector_eq_expandVector hn) _ _
      (one_le_expandVector hr ![i, j] ![n - 1, 1] hm_sum hi hv_strict)
      (monotone_expandVector hr ![i, j] ![n - 1, 1] hm_sum hv_strict) k,
    card_uLuckyPFSizeSet_eq hr ![i, j] ![n - 1, 1] hi hv_strict hm_pos hm_sum k]
  rw [sum_boundedWeakCompositions_two_one fun κ hlt ↦ by
    simp [Nat.choose_eq_zero_of_lt hlt]]
  congr 1
  · rw [sum_compressedOutcomes_two_one]
    simp only [Fin.zero_eta, Matrix.cons_val_zero, tailLuckyPrefCount_two_zero hn i j k,
      ← Finset.mul_sum]
    congr 1
    let top : Fin n := ⟨n - 1, by omega⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ top)]
    simp only [top, ↓reduceIte]
    have herase : ∀ a ∈ (Finset.univ : Finset (Fin n)).erase ⟨n - 1, by omega⟩,
        (if a = ⟨n - 1, by omega⟩ then j - 1 else j - i - 1) = j - i - 1 :=
      fun a ha ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp ha).1
    rw [Finset.sum_congr rfl herase, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, add_comm]
  · split_ifs with hk1
    · rw [sum_compressedOutcomes_two_one]
      have hsub_eq : n - 1 - (k - 1) = n - k := by omega
      simp only [Fin.zero_eta, Matrix.cons_val_zero, tailLuckyPrefCount_two_one i j (k - 1),
        mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hsub_eq]
      ring
    · rfl

/-- For `2 ≤ n`, `1 ≤ i`, `i < j`, and `1 ≤ k`, the number of `(i^{n-1}, j)`-parking functions
with `k` lucky cars equals
`(n - 1).choose k * (i - 1) ^ (n - 1 - k) * ((n - 1) * (j - i - 1) + (j - 1)) +
n * (n - 1).choose (k - 1) * (i - 1) ^ (n - k)`. -/
theorem card_uLuckyPFSizeSet_almostConst {n i j k : ℕ} (hn : 2 ≤ n) (hi : 1 ≤ i) (hij : i < j)
    (hk : 1 ≤ k) :
    (uLuckyPFSizeSet (almostConstVector n i j)
      (almostConstVector_pos hi hij.le)
      (monotone_almostConstVector hij.le) k).card =
      (n - 1).choose k * (i - 1) ^ (n - 1 - k) * ((n - 1) * (j - i - 1) + (j - 1)) +
        n * (n - 1).choose (k - 1) * (i - 1) ^ (n - k) := by
  rw [card_uLuckyPFSizeSet_almostConst_all hn hi hij k,
    ite_eq_left_iff.mpr fun h ↦ absurd hk h]

/-- Three-case combinatorial decomposition of the `(i^{n-1}, j)`-parking function count for
`2 ≤ n`, `1 ≤ i`, `i < j`, and `1 ≤ k`: unlucky non-last car in spot `j`, unlucky car `n` in
spot `j`, and a lucky car in spot `j`. -/
theorem card_uLuckyPFSizeSet_almostConst_three_cases {n i j k : ℕ} (hn : 2 ≤ n) (hi : 1 ≤ i)
    (hij : i < j) (hk : 1 ≤ k) :
    (uLuckyPFSizeSet (almostConstVector n i j)
      (almostConstVector_pos hi hij.le)
      (monotone_almostConstVector hij.le) k).card =
      (n - 1).choose k * (i - 1) ^ (n - 1 - k) * (n - 1) * (j - i - 1) +
        (n - 1).choose k * (i - 1) ^ (n - 1 - k) * (j - 1) +
        n * (n - 1).choose (k - 1) * (i - 1) ^ (n - k) := by
  rw [card_uLuckyPFSizeSet_almostConst hn hi hij hk]
  ring

/-- For `0 < n` and any `k : ℕ`, the number of classical parking functions `x ∈ parkingFunctions n`
with `k` lucky cars equals the staircase `(1, 2, …, n)` specialization (`v j = j.1 + 1`, `m j = 1`)
of the run-length enumeration formula. -/
theorem card_parkingFunctions_lucky_eq_staircase {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ((parkingFunctions n).attach.filter fun x ↦
        (Finset.univ.filter (IsLuckyCar (mem_parkingFunctions.mp x.2))).card = k).card =
      ∑ κ ∈ boundedWeakCompositions (fun _ : Fin n ↦ 1) k,
        ∑ B ∈ compressedOutcomes n (fun _ : Fin n ↦ 1),
          (1 : ℕ).choose (κ ⟨0, hn⟩) * 0 ^ (1 - κ ⟨0, hn⟩) *
            tailLuckyPrefCount (fun j : Fin n ↦ j.1 + 1) B κ := by
  let v : Fin n → ℕ := fun j ↦ j.1 + 1
  let m : Fin n → ℕ := fun _ ↦ 1
  have hm_sum : ∑ j : Fin n, m j = n := by simp [m]
  have hv_pos : 1 ≤ v ⟨0, hn⟩ := by simp [v]
  have hv_strict : StrictMono v := fun i j hij ↦ Nat.add_lt_add_right (Fin.lt_def.mp hij) 1
  have hm_pos : ∀ j : Fin n, 1 ≤ m j := fun _ ↦ le_rfl
  have hu_pos : ∀ j : Fin n, 1 ≤ v j := fun j ↦ Nat.le_add_left 1 j.1
  have hu_mono : Monotone v := fun _ _ hcd ↦ Nat.add_le_add_right (Fin.le_def.mp hcd) 1
  have hrp : ∀ {t : ℕ}, t ≤ n → runPrefix m t = t := fun {t} ht ↦ by
    rw [runPrefix_def]
    simp only [m, Finset.sum_boole, Nat.cast_id]
    refine (Finset.card_bij (fun j _ ↦ j.1)
      (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun a ha ↦ ⟨⟨a, lt_of_lt_of_le (Finset.mem_range.mp ha) ht⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩)).trans
      (Finset.card_range t)
  have hexp : v = expandVector hn v m hm_sum := by
    funext i
    rw [expandVector_apply, (runIndex_eq_iff hn m hm_sum i i).mpr
      ⟨by rw [hrp i.2.le], by rw [hrp i.2]; omega⟩]
  have hcard :
      ((parkingFunctions n).attach.filter fun x ↦
          (Finset.univ.filter (IsLuckyCar (mem_parkingFunctions.mp x.2))).card = k).card =
        (uLuckyPFSizeSet v hu_pos hu_mono k).card := by
    refine Finset.card_bij (fun x _ i ↦ (x.1 i).1 + 1) (fun x hx ↦ ?_) (fun x₁ _ x₂ _ h ↦ ?_)
      (fun a ha ↦ ?_)
    · obtain ⟨_, hck⟩ := Finset.mem_filter.mp hx
      have hx_pf := mem_parkingFunctions.mp x.2
      exact (mem_uLuckyPFSizeSet hu_pos hu_mono k _).mpr
        ⟨(isUParkingFunction_staircase_iff x.1).mpr hx_pf,
          (congrArg Finset.card (uLuckySet_staircase_eq_filter_isLuckyCar hx_pf)).trans hck⟩
    · refine Subtype.ext (funext fun i ↦ Fin.ext ?_)
      have hi := congrFun h i
      omega
    · obtain ⟨ha_pf, hck⟩ := (mem_uLuckyPFSizeSet hu_pos hu_mono k a).mp ha
      obtain ⟨y, rfl⟩ : ∃ y : parkingFunctions n, (fun i : Fin n ↦ (y.1 i).1 + 1) = a := by
        let y := uParkingStaircaseEquiv n ⟨a, mem_uParkingFunctions.mpr ha_pf⟩
        refine ⟨y, funext fun i ↦ ?_⟩
        have hsymm := uParkingStaircaseEquiv_symm_apply y i
        rw [Equiv.symm_apply_apply] at hsymm
        exact hsymm.symm
      refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_attach _ y, ?_⟩, rfl⟩
      have hy_pf := mem_parkingFunctions.mp y.2
      rw [← uLuckySet_staircase_eq_filter_isLuckyCar hy_pf]
      exact hck
  rw [hcard, uLuckyPFSizeSet_congr hexp hu_pos hu_mono
      (one_le_expandVector hn v m hm_sum hv_pos hv_strict)
      (monotone_expandVector hn v m hm_sum hv_strict) k,
    card_uLuckyPFSizeSet_eq hn v m hv_pos hv_strict hm_pos hm_sum k]
  rfl

end AlmostConst

end Papers.arxiv_2508_13917
