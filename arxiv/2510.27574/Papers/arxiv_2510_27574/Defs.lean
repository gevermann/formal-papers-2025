module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Camilo Barreto, Melissa Beerbower, Jennifer
   Elder, Pamela E. Harris, Lucy Martinez, José L. Ramírez, Samuel Ramírez, Grant Shirley,
   Julio C. Vásquez, "Lucky Cars in Fubini Rankings and Unit Fubini Rankings",
   arXiv:2510.27574, https://arxiv.org/abs/2510.27574. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.BooleanChainSum
public import PaperLib.Combinatorics.ParkingFunction.UnitInterval
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Fubini Rankings, Unit Interval Parking Functions, and Lucky Statistics

This module defines the combinatorial objects, statistics, polynomials, expectations, and lucky
sets studied in `arXiv:2510.27574` (*Lucky Cars in Fubini Rankings and Unit Fubini Rankings*),
together with decidability instances and basic `@[simp]` / `_def` / `_iff` API lemmas, built on
canonical `PaperLib` carriers (`Combinatorics.IsParkingFunction`,
`Combinatorics.IsUnitIntervalParkingFunction`, `Combinatorics.unitIntervalParkingFunctions`,
`Combinatorics.parkingOutcome`, `Combinatorics.IsLuckyCar`, `BooleanChain.IsOrderedPartition`):

* `luckyCars`, `luckyCount`: lucky car finset and lucky car count under sequential greedy parking
  `Combinatorics.parkCar?`.
* `IsFubiniRanking`, `fubiniRankings`, `weaklyIncFubiniRankings`, `fubiniLuckyCount`,
  `weakIncFubiniLuckyCount`: Fubini rankings on `Fin n → Fin n` (`0`-indexed ranks).
* `IsOrderedSetPartition`, `orderedSetPartitions`, `isOrderedSetPartition_iff_booleanChain`:
  ordered set partitions of `Fin n` into `k` nonempty pairwise disjoint blocks.
* `weaklyIncUnitIntervalPFs`, `upfLuckyCount`, `weakIncUpfLuckyCount`: weakly increasing subset
  and lucky-car counts for canonical `Combinatorics.unitIntervalParkingFunctions`.
* `IsUnitFubiniRanking`, `unitFubiniRankings`, `weaklyIncUnitFubiniRankings`, `ufrLuckyCount`,
  `weakIncUfrLuckyCount`: unit Fubini rankings on `Fin n → Fin n`.
* `restrictedOrderedSetPartitions`, `restrictedSetPartitions`, `stirlingSecondLeTwo`:
  restricted ordered and unordered set partitions with block sizes at most `2`.
* `luckyPoly`, `expectedLucky`, `IsLuckySet`, `withLuckySet`:
  lucky polynomials, expected lucky car counts, and fixed lucky sets.

## Source correspondence

* `main.tex` (`arXiv:2510.27574`):
  `\label{def:fubini_rank}`, Section 2 ordered set partitions, Section 2.1, Section 2.2
  (`\Lucky_X(I)`),
  Section 3 restricted set partitions ($S_{\le 2}(n, k)$), lucky polynomials $L_X(q)$, and
  expected values $\mathbb{E}[\lucky(\alpha) : \alpha \in X]$.

## Formalization Notes

* `main.tex:745` states $S_{\le 2}(n, k)$ counts restricted *ordered* set partitions, whereas
  `\label{coro: k lucky unit fub}` and `\label{EGFUFR}` require *unordered* restricted set
  partitions (`restrictedSetPartitions` vs `restrictedOrderedSetPartitions`).
-/

public section

namespace Papers.arxiv_2510_27574

open Finset

/-! ### 0. Lucky cars and lucky car counts -/

section LuckyCars

/-- The finset `Lucky(x)` of lucky cars in a preference vector `x : Fin n → Fin n`:
cars `i` that park in their preferred spot `x i` under sequential greedy parking
`Combinatorics.parkCar?`. -/
def luckyCars {n : ℕ} (x : Fin n → Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ Combinatorics.parkCar? x i = some (x i)

/-- Definitional unfolding of `luckyCars`. -/
theorem luckyCars_def {n : ℕ} (x : Fin n → Fin n) :
    luckyCars x = Finset.univ.filter fun i : Fin n ↦ Combinatorics.parkCar? x i = some (x i) := by
  rfl

/-- Membership characterization for `luckyCars`. -/
@[simp, grind =]
theorem mem_luckyCars {n : ℕ} {x : Fin n → Fin n} {i : Fin n} :
    i ∈ luckyCars x ↔ Combinatorics.parkCar? x i = some (x i) := by
  simp [luckyCars_def]

/-- For a parking function `x`, car `i` lies in `luckyCars x` iff
`Combinatorics.parkingOutcome hx i = x i`. -/
theorem mem_luckyCars_iff_parkingOutcome_eq {n : ℕ} {x : Fin n → Fin n}
    (hx : Combinatorics.IsParkingFunction x) {i : Fin n} :
    i ∈ luckyCars x ↔ Combinatorics.parkingOutcome hx i = x i := by
  rw [mem_luckyCars, Combinatorics.parkCar?_eq_some_parkingOutcome hx i, Option.some.injEq]

/-- For a parking function `x`, car `i` lies in `luckyCars x` iff
`Combinatorics.IsLuckyCar hx i`. -/
theorem mem_luckyCars_iff_isLuckyCar {n : ℕ} {x : Fin n → Fin n}
    (hx : Combinatorics.IsParkingFunction x) {i : Fin n} :
    i ∈ luckyCars x ↔ Combinatorics.IsLuckyCar hx i := by
  rw [mem_luckyCars_iff_parkingOutcome_eq hx, Combinatorics.isLuckyCar_iff_parkingOutcome_eq hx i]

/-- Car `0` (when `0 < n`) is always in `luckyCars x`. -/
theorem zero_mem_luckyCars {n : ℕ} (x : Fin n → Fin n) (hn : 0 < n) :
    (⟨0, hn⟩ : Fin n) ∈ luckyCars x := by
  rw [mem_luckyCars, Combinatorics.parkCar?_def, Combinatorics.parkPrefix_zero, Option.bind_some,
    Combinatorics.parkSpot?_eq_some_iff]
  exact ⟨le_rfl, Finset.notMem_empty _, fun _ h₁ h₂ ↦ absurd h₁ (not_le_of_gt h₂)⟩

/-- The number `lucky(x)` of lucky cars in `x : Fin n → Fin n`. -/
def luckyCount {n : ℕ} (x : Fin n → Fin n) : ℕ :=
  (luckyCars x).card

/-- Definitional unfolding of `luckyCount`. -/
theorem luckyCount_def {n : ℕ} (x : Fin n → Fin n) :
    luckyCount x = (luckyCars x).card := by
  rfl

/-- For `0 < n`, every preference vector has at least one lucky car (car `0`). -/
theorem one_le_luckyCount {n : ℕ} (x : Fin n → Fin n) (hn : 0 < n) :
    1 ≤ luckyCount x := by
  rw [luckyCount_def, Finset.one_le_card]
  exact ⟨⟨0, hn⟩, zero_mem_luckyCars x hn⟩

/-- The number of lucky cars in `x : Fin n → Fin n` is at most `n`. -/
theorem luckyCount_le {n : ℕ} (x : Fin n → Fin n) :
    luckyCount x ≤ n := by
  simpa [luckyCount_def, Fintype.card_fin] using Finset.card_le_univ (luckyCars x)

/-- An empty preference vector has `0` lucky cars. -/
@[simp]
theorem luckyCount_zero (x : Fin 0 → Fin 0) :
    luckyCount x = 0 :=
  Nat.le_zero.mp (luckyCount_le x)

end LuckyCars

/-! ### 1. Fubini rankings and weakly increasing Fubini rankings -/

section FubiniRankings

/-- A preference/ranking tuple `x : Fin n → Fin n` (`0`-indexed ranks representing
`(x i).1 + 1 ∈ {1, ..., n}`) is a *Fubini ranking* with `n` competitors if each rank `(x i).1`
equals the number of competitors strictly ahead of it (having rank `< x i`). Equivalently, if `k`
competitors tie at rank `r`, the next `k - 1` ranks are omitted. -/
def IsFubiniRanking {n : ℕ} (x : Fin n → Fin n) : Prop :=
  ∀ i : Fin n, (Finset.univ.filter fun j : Fin n ↦ x j < x i).card = (x i).1

/-- Definitional unfolding of `IsFubiniRanking`. -/
theorem isFubiniRanking_def {n : ℕ} (x : Fin n → Fin n) :
    IsFubiniRanking x =
      ∀ i : Fin n, (Finset.univ.filter fun j : Fin n ↦ x j < x i).card = (x i).1 := by
  rfl

/-- Characterization of `IsFubiniRanking`. -/
theorem isFubiniRanking_iff {n : ℕ} {x : Fin n → Fin n} :
    IsFubiniRanking x ↔
      ∀ i : Fin n, (Finset.univ.filter fun j : Fin n ↦ x j < x i).card = (x i).1 := by
  rfl

/-- Decidability instance for `IsFubiniRanking`. -/
instance instDecidableIsFubiniRanking {n : ℕ} (x : Fin n → Fin n) :
    Decidable (IsFubiniRanking x) :=
  decidable_of_iff
    (∀ i : Fin n, (Finset.univ.filter fun j : Fin n ↦ x j < x i).card = (x i).1)
    isFubiniRanking_iff.symm

/-- Rank-range characterization of `IsFubiniRanking`: every value `r` appearing in `x` satisfies
`#{j | x j < r} = r.1`. -/
theorem isFubiniRanking_iff_of_mem_range {n : ℕ} {x : Fin n → Fin n} :
    IsFubiniRanking x ↔
      ∀ r : Fin n, (∃ i : Fin n, x i = r) →
        (Finset.univ.filter fun j : Fin n ↦ x j < r).card = r.1 :=
  ⟨fun hx _ ⟨i, hi⟩ ↦ hi ▸ hx i, fun h i ↦ h (x i) ⟨i, rfl⟩⟩

/-- Occupation-count characterization of `IsFubiniRanking`: every rank `r` with positive
multiplicity has `∑ s < r, occupationCount x s = r.1`. -/
theorem isFubiniRanking_iff_occupationCount {n : ℕ} {x : Fin n → Fin n} :
    IsFubiniRanking x ↔
      ∀ r : Fin n, 0 < Combinatorics.occupationCount x r →
        ∑ s ∈ Finset.univ.filter (· < r), Combinatorics.occupationCount x s = r.1 := by
  have hsum : ∀ r : Fin n,
      ∑ s ∈ Finset.univ.filter (· < r), Combinatorics.occupationCount x s =
        (Finset.univ.filter fun j : Fin n ↦ x j < r).card := fun r ↦ by
    simp only [Combinatorics.occupationCount_apply]
    rw [← Finset.card_biUnion]
    · congr 1
      ext j
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨s, hs, hxs⟩ ↦ hxs ▸ hs, fun hxr ↦ ⟨x j, hxr, rfl⟩⟩
    · intro s₁ _ s₂ _ hne
      exact Finset.disjoint_filter.mpr fun j _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  rw [isFubiniRanking_iff_of_mem_range]
  refine ⟨fun h r hr ↦ ?_, fun h r ⟨i, hi⟩ ↦ ?_⟩
  · rw [Combinatorics.occupationCount_apply, Finset.card_pos] at hr
    obtain ⟨i, hi⟩ := hr
    rw [hsum r]
    exact h r ⟨i, (Finset.mem_filter.mp hi).2⟩
  · rw [← hsum r]
    refine h r ?_
    rw [Combinatorics.occupationCount_apply, Finset.card_pos]
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

/-- Fubini rankings are invariant under permuting competitor indices. -/
@[simp, grind =]
theorem isFubiniRanking_comp_equiv {n : ℕ} (x : Fin n → Fin n) (σ : Equiv.Perm (Fin n)) :
    IsFubiniRanking (x ∘ σ) ↔ IsFubiniRanking x := by
  have hcard : ∀ r : Fin n,
      (Finset.univ.filter fun j : Fin n ↦ x (σ j) < r).card =
        (Finset.univ.filter fun j : Fin n ↦ x j < r).card := fun r ↦
    Finset.card_bij (fun j _ ↦ σ j)
      (fun j hj ↦ by simpa using hj)
      (fun _ _ _ _ h ↦ σ.injective h)
      (fun j hj ↦ ⟨σ.symm j, by simpa using hj, by simp⟩)
  rw [isFubiniRanking_iff, isFubiniRanking_iff]
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · simpa [hcard (x i)] using h (σ.symm i)
  · simpa [hcard (x (σ i))] using h (σ i)

/-- In any Fubini ranking of positive length `n`, rank `0` (`1` in `1`-indexed notation) occurs. -/
theorem isFubiniRanking_zero_mem_range {n : ℕ} (hn : 0 < n) {x : Fin n → Fin n}
    (hx : IsFubiniRanking x) : ∃ i : Fin n, x i = ⟨0, hn⟩ := by
  have hne : (Finset.univ.image x).Nonempty := ⟨x ⟨0, hn⟩, mem_image_of_mem x (mem_univ _)⟩
  let r₀ := (Finset.univ.image x).min' hne
  obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp (Finset.min'_mem _ hne)
  have hr₀_eq : x i₀ = r₀ := hi₀
  have hlt : Finset.univ.filter (fun j : Fin n ↦ x j < x i₀) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro j hj
    have hxj_lt : x j < r₀ := by
      rw [← hr₀_eq]
      exact (Finset.mem_filter.mp hj).2
    have hr₀_le : r₀ ≤ x j := Finset.min'_le _ (x j) (mem_image_of_mem x (mem_univ j))
    exact not_lt_of_ge hr₀_le hxj_lt
  have h0 : (x i₀).1 = 0 := by simpa [hlt] using (hx i₀).symm
  exact ⟨i₀, Fin.ext h0⟩

/-- Equivalence with the direct tie-omission definition: `x` is a Fubini ranking if and only if
(when `0 < n`) rank `0` occurs, and whenever `c := occupationCount x r > 0`, the next `c - 1`
ranks are omitted (`occupationCount x t = 0` for `r.1 < t.1 < r.1 + c`) and if `r.1 + c < n`
then rank `r.1 + c` occurs. -/
theorem isFubiniRanking_iff_omitted_ranks {n : ℕ} {x : Fin n → Fin n} :
    IsFubiniRanking x ↔
      ((hn : 0 < n) → ∃ i : Fin n, x i = ⟨0, hn⟩) ∧
        ∀ r : Fin n, 0 < Combinatorics.occupationCount x r →
          (∀ t : Fin n, r.1 < t.1 → t.1 < r.1 + Combinatorics.occupationCount x r →
            Combinatorics.occupationCount x t = 0) ∧
          (∀ h : r.1 + Combinatorics.occupationCount x r < n,
            0 < Combinatorics.occupationCount x ⟨r.1 + Combinatorics.occupationCount x r, h⟩) := by
  constructor
  · intro hx
    refine ⟨fun hn ↦ isFubiniRanking_zero_mem_range hn hx, fun r hr ↦ ?_⟩
    have hsum_r :
        ∑ s ∈ Finset.univ.filter (· < r), Combinatorics.occupationCount x s = r.1 :=
      isFubiniRanking_iff_occupationCount.mp hx r hr
    have hsplit : ∀ t : Fin n, r < t →
        ∑ s ∈ Finset.univ.filter (· < t), Combinatorics.occupationCount x s =
          r.1 + Combinatorics.occupationCount x r +
            ∑ s ∈ Finset.univ.filter (fun s : Fin n ↦ r < s ∧ s < t),
              Combinatorics.occupationCount x s := fun t hrt ↦ by
      have hunion : Finset.univ.filter (· < t) =
          (Finset.univ.filter (· < r) ∪ {r}) ∪
            Finset.univ.filter (fun s : Fin n ↦ r < s ∧ s < t) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_singleton]
        omega
      have hd₁ : Disjoint (Finset.univ.filter (· < r)) {r} :=
        Finset.disjoint_singleton_right.mpr (by simp)
      have hd₂ : Disjoint (Finset.univ.filter (· < r) ∪ {r})
          (Finset.univ.filter (fun s : Fin n ↦ r < s ∧ s < t)) := by
        rw [Finset.disjoint_left]
        intro s hs₁ hs₂
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton] at hs₁ hs₂
        omega
      rw [hunion, Finset.sum_union hd₂, Finset.sum_union hd₁, Finset.sum_singleton, hsum_r]
    refine ⟨fun t hrt htc ↦ ?_, fun hlt ↦ ?_⟩
    · by_contra hne
      have ht_pos : 0 < Combinatorics.occupationCount x t := Nat.pos_of_ne_zero hne
      have hsum_t := isFubiniRanking_iff_occupationCount.mp hx t ht_pos
      rw [hsplit t (Fin.lt_def.mpr hrt)] at hsum_t
      omega
    · set c := Combinatorics.occupationCount x r
      let u : Fin n := ⟨r.1 + c, hlt⟩
      have hrem : (Finset.univ.filter fun j : Fin n ↦ u ≤ x j).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty, Finset.eq_empty_iff_forall_notMem] at hempty
        have hall : Finset.univ.filter (fun j : Fin n ↦ x j ≤ r) = Finset.univ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          by_contra hxj
          have hr_lt : r < x j := lt_of_not_ge hxj
          have hxj_lt : x j < u := lt_of_not_ge fun hu ↦ hempty j (by simpa using hu)
          have hzero : Combinatorics.occupationCount x (x j) = 0 := by
            by_contra hc0
            have hx_pos : 0 < Combinatorics.occupationCount x (x j) := Nat.pos_of_ne_zero hc0
            have hsum_xj := isFubiniRanking_iff_occupationCount.mp hx (x j) hx_pos
            rw [hsplit (x j) hr_lt] at hsum_xj
            have hlt' : (x j).1 < r.1 + c := Fin.lt_def.mp hxj_lt
            omega
          rw [Combinatorics.occupationCount_apply, Finset.card_eq_zero,
            Finset.eq_empty_iff_forall_notMem] at hzero
          exact hzero j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩)
        have hsum_le : (Finset.univ.filter fun j : Fin n ↦ x j ≤ r).card = r.1 + c := by
          have hunion : Finset.univ.filter (fun j : Fin n ↦ x j ≤ r) =
              Finset.univ.filter (fun j : Fin n ↦ x j < r) ∪
                Finset.univ.filter (fun j : Fin n ↦ x j = r) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
            exact le_iff_lt_or_eq
          have hdisj : Disjoint (Finset.univ.filter fun j : Fin n ↦ x j < r)
              (Finset.univ.filter fun j : Fin n ↦ x j = r) :=
            Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ (ne_of_lt h₁) h₂
          have hsum_lt_card : (Finset.univ.filter fun j : Fin n ↦ x j < r).card = r.1 := by
            have hr_ne : (Finset.univ.filter fun j : Fin n ↦ x j = r).Nonempty :=
              Finset.card_pos.mp (by rw [← Combinatorics.occupationCount_apply]; exact hr)
            obtain ⟨i, hi⟩ := hr_ne
            have hxi_r : x i = r := (Finset.mem_filter.mp hi).2
            rw [← hxi_r]
            exact hx i
          rw [hunion, Finset.card_union_of_disjoint hdisj, hsum_lt_card,
            ← Combinatorics.occupationCount_apply]
        rw [hall, Finset.card_univ, Fintype.card_fin] at hsum_le
        omega
      let S_ge := Finset.univ.filter fun s : Fin n ↦ u ≤ s ∧ 0 < Combinatorics.occupationCount x s
      have hS_ne : S_ge.Nonempty := by
        obtain ⟨j, hj⟩ := hrem
        have hj' : u ≤ x j := (Finset.mem_filter.mp hj).2
        refine ⟨x j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj', ?_⟩⟩
        rw [Combinatorics.occupationCount_apply, Finset.card_pos]
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
      let t := S_ge.min' hS_ne
      have ht_mem := Finset.mem_filter.mp (Finset.min'_mem S_ge hS_ne)
      have hut : u ≤ t := ht_mem.2.1
      have ht_pos : 0 < Combinatorics.occupationCount x t := ht_mem.2.2
      have hmid_zero : ∀ s : Fin n, r < s → s < t → Combinatorics.occupationCount x s = 0 := by
        intro s hrs hst
        by_contra hs_ne
        have hs_pos : 0 < Combinatorics.occupationCount x s := Nat.pos_of_ne_zero hs_ne
        have hus : u ≤ s := by
          by_contra hlt_su
          have hslt : s.1 < r.1 + c := Nat.lt_of_not_ge (fun h ↦ hlt_su (Fin.le_def.mpr h))
          have hsum_s := isFubiniRanking_iff_occupationCount.mp hx s hs_pos
          rw [hsplit s hrs] at hsum_s
          omega
        have hs_mem : s ∈ S_ge := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hus, hs_pos⟩
        exact not_lt_of_ge (Finset.min'_le S_ge s hs_mem) hst
      have hsum_t := isFubiniRanking_iff_occupationCount.mp hx t ht_pos
      have hrt : r < t := lt_of_lt_of_le (Fin.lt_def.mpr (by dsimp [u]; omega)) hut
      rw [hsplit t hrt] at hsum_t
      have hmid_sum : ∑ s ∈ Finset.univ.filter (fun s : Fin n ↦ r < s ∧ s < t),
          Combinatorics.occupationCount x s = 0 :=
        Finset.sum_eq_zero fun s hs ↦
          hmid_zero s (Finset.mem_filter.mp hs).2.1 (Finset.mem_filter.mp hs).2.2
      rw [hmid_sum, add_zero] at hsum_t
      have hut_eq : t = u := Fin.ext hsum_t.symm
      exact show 0 < Combinatorics.occupationCount x u from hut_eq ▸ ht_pos
  · rintro ⟨h0, hstep⟩
    rw [isFubiniRanking_iff_occupationCount]
    intro r hr
    induction hval : r.1 using Nat.strong_induction_on generalizing r with
    | ind m ih =>
      rcases eq_or_ne m 0 with rfl | hm_pos
      · have hn0 : 0 < n := hval ▸ r.2
        have hr0 : r = ⟨0, hn0⟩ := Fin.ext hval
        rw [hr0]
        simp [Fin.lt_def]
      · have hm_lt : m < n := hval ▸ r.2
        have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le m) hm_lt
        let S_lt := Finset.univ.filter fun s : Fin n ↦
          s < r ∧ 0 < Combinatorics.occupationCount x s
        have hS_ne : S_lt.Nonempty := by
          obtain ⟨i, hi⟩ := h0 hn_pos
          have hr_pos : 0 < r.1 := Nat.pos_of_ne_zero (hval ▸ hm_pos)
          have h0r : ⟨0, hn_pos⟩ < r := Fin.lt_def.mpr hr_pos
          refine ⟨⟨0, hn_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0r, ?_⟩⟩
          rw [Combinatorics.occupationCount_apply, Finset.card_pos]
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
        let s₀ := S_lt.max' hS_ne
        have hs₀_mem := Finset.mem_filter.mp (Finset.max'_mem S_lt hS_ne)
        have hs₀_lt : s₀ < r := hs₀_mem.2.1
        have hs₀_pos : 0 < Combinatorics.occupationCount x s₀ := hs₀_mem.2.2
        have hih := ih s₀.1 (hval ▸ Fin.lt_def.mp hs₀_lt) s₀ hs₀_pos rfl
        set c₀ := Combinatorics.occupationCount x s₀
        have hc₀_pos : 0 < c₀ := hs₀_pos
        have hstep_s₀ := hstep s₀ hs₀_pos
        have hr_ge : s₀.1 + c₀ ≤ r.1 := by
          by_contra hlt_rc
          have hr_between : r.1 < s₀.1 + c₀ := Nat.lt_of_not_ge hlt_rc
          have hzero := hstep_s₀.1 r (Fin.lt_def.mp hs₀_lt) hr_between
          omega
        have hr_le : r.1 ≤ s₀.1 + c₀ := by
          by_contra hlt_cr
          have hlt_n : s₀.1 + c₀ < n := by omega
          have hpos_next := hstep_s₀.2 hlt_n
          let u : Fin n := ⟨s₀.1 + c₀, hlt_n⟩
          have hu_lt : u < r := Fin.lt_def.mpr (by dsimp [u]; omega)
          have hu_mem : u ∈ S_lt :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_lt, hpos_next⟩
          have hle_max := Finset.le_max' S_lt u hu_mem
          have hle' : (u : ℕ) ≤ s₀.1 := Fin.le_def.mp hle_max
          dsimp [u] at hle'
          omega
        have hr_eq : r.1 = s₀.1 + c₀ := le_antisymm hr_le hr_ge
        have hmid_zero : ∀ s : Fin n, s₀ < s → s < r →
            Combinatorics.occupationCount x s = 0 := fun s hs₁ hs₂ ↦ by
          by_contra hne
          have hs_mem : s ∈ S_lt :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₂, Nat.pos_of_ne_zero hne⟩
          exact not_lt_of_ge (Finset.le_max' S_lt s hs_mem) hs₁
        have hunion : Finset.univ.filter (· < r) =
            (Finset.univ.filter (· < s₀) ∪ {s₀}) ∪
              Finset.univ.filter (fun s : Fin n ↦ s₀ < s ∧ s < r) := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_singleton]
          omega
        have hd₁ : Disjoint (Finset.univ.filter (· < s₀)) {s₀} :=
          Finset.disjoint_singleton_right.mpr (by simp)
        have hd₂ : Disjoint (Finset.univ.filter (· < s₀) ∪ {s₀})
            (Finset.univ.filter (fun s : Fin n ↦ s₀ < s ∧ s < r)) := by
          rw [Finset.disjoint_left]
          intro s hs₁ hs₂
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton] at hs₁ hs₂
          omega
        have hmid_sum : ∑ s ∈ Finset.univ.filter (fun s : Fin n ↦ s₀ < s ∧ s < r),
            Combinatorics.occupationCount x s = 0 :=
          Finset.sum_eq_zero fun s hs ↦
            hmid_zero s (Finset.mem_filter.mp hs).2.1 (Finset.mem_filter.mp hs).2.2
        rw [hunion, Finset.sum_union hd₂, Finset.sum_union hd₁, Finset.sum_singleton,
          hih, hmid_sum, add_zero, ← hr_eq, hval]

/-- The finset `FR_n` of all Fubini rankings with `n` competitors. -/
def fubiniRankings (n : ℕ) : Finset (Fin n → Fin n) :=
  Finset.univ.filter IsFubiniRanking

/-- Definitional unfolding of `fubiniRankings`. -/
theorem fubiniRankings_def (n : ℕ) :
    fubiniRankings n = Finset.univ.filter IsFubiniRanking := by
  rfl

/-- Membership characterization for `fubiniRankings`. -/
@[simp, grind =]
theorem mem_fubiniRankings {n : ℕ} {x : Fin n → Fin n} :
    x ∈ fubiniRankings n ↔ IsFubiniRanking x := by
  simp [fubiniRankings_def]

/-- The finset `FR_n^↑` of weakly increasing (`Monotone`) Fubini rankings with `n` competitors. -/
def weaklyIncFubiniRankings (n : ℕ) : Finset (Fin n → Fin n) :=
  (fubiniRankings n).filter Monotone

/-- Definitional unfolding of `weaklyIncFubiniRankings`. -/
theorem weaklyIncFubiniRankings_def (n : ℕ) :
    weaklyIncFubiniRankings n = (fubiniRankings n).filter Monotone := by
  rfl

/-- Membership characterization for `weaklyIncFubiniRankings`. -/
@[simp, grind =]
theorem mem_weaklyIncFubiniRankings {n : ℕ} {x : Fin n → Fin n} :
    x ∈ weaklyIncFubiniRankings n ↔ IsFubiniRanking x ∧ Monotone x := by
  simp [weaklyIncFubiniRankings_def]

/-- `f_FR(n, k)`: the number of Fubini rankings with `n` competitors and `k` lucky cars. -/
def fubiniLuckyCount (n k : ℕ) : ℕ :=
  ((fubiniRankings n).filter fun x ↦ luckyCount x = k).card

/-- Definitional unfolding of `fubiniLuckyCount`. -/
theorem fubiniLuckyCount_def (n k : ℕ) :
    fubiniLuckyCount n k =
      ((fubiniRankings n).filter fun x ↦ luckyCount x = k).card := by
  rfl

/-- `f_FR^↑(n, k)`: the number of weakly increasing Fubini rankings with `n` competitors and `k`
lucky cars. -/
def weakIncFubiniLuckyCount (n k : ℕ) : ℕ :=
  ((weaklyIncFubiniRankings n).filter fun x ↦ luckyCount x = k).card

/-- Definitional unfolding of `weakIncFubiniLuckyCount`. -/
theorem weakIncFubiniLuckyCount_def (n k : ℕ) :
    weakIncFubiniLuckyCount n k =
      ((weaklyIncFubiniRankings n).filter fun x ↦ luckyCount x = k).card := by
  rfl

end FubiniRankings

/-! ### 2. Ordered set partitions -/

section OrderedSetPartitions

/-- An *ordered set partition* of `Fin n` into `k` blocks is a `k`-tuple
`B : Fin k → Finset (Fin n)` of nonempty, pairwise disjoint subsets whose union is all of
`Fin n`. -/
def IsOrderedSetPartition {n k : ℕ} (B : Fin k → Finset (Fin n)) : Prop :=
  (∀ i : Fin k, (B i).Nonempty) ∧
    Pairwise (Function.onFun Disjoint B) ∧
    Finset.univ.biUnion B = Finset.univ

/-- Definitional unfolding of `IsOrderedSetPartition`. -/
theorem isOrderedSetPartition_def {n k : ℕ} (B : Fin k → Finset (Fin n)) :
    IsOrderedSetPartition B =
      ((∀ i : Fin k, (B i).Nonempty) ∧
        Pairwise (Function.onFun Disjoint B) ∧
        Finset.univ.biUnion B = Finset.univ) := by
  rfl

/-- Characterization of `IsOrderedSetPartition`. -/
theorem isOrderedSetPartition_iff {n k : ℕ} {B : Fin k → Finset (Fin n)} :
    IsOrderedSetPartition B ↔
      (∀ i : Fin k, (B i).Nonempty) ∧
        Pairwise (Function.onFun Disjoint B) ∧
        Finset.univ.biUnion B = Finset.univ := by
  rfl

/-- Decidability instance for `IsOrderedSetPartition`. -/
instance instDecidableIsOrderedSetPartition {n k : ℕ} (B : Fin k → Finset (Fin n)) :
    Decidable (IsOrderedSetPartition B) :=
  decidable_of_iff
    ((∀ i : Fin k, (B i).Nonempty) ∧
      (∀ i j : Fin k, i ≠ j → Disjoint (B i) (B j)) ∧
      Finset.univ.biUnion B = Finset.univ)
    (by simp only [isOrderedSetPartition_iff, Pairwise, Function.onFun])

/-- Equivalence between `IsOrderedSetPartition B` and `BooleanChain.IsOrderedPartition` applied to
`List.ofFn B` on `Finset.univ : Finset (Fin n)`. -/
theorem isOrderedSetPartition_iff_booleanChain {n k : ℕ} (B : Fin k → Finset (Fin n)) :
    IsOrderedSetPartition B ↔ BooleanChain.IsOrderedPartition Finset.univ (List.ofFn B) := by
  rw [isOrderedSetPartition_iff, BooleanChain.isOrderedPartition_iff]
  have hne : (∀ i : Fin k, (B i).Nonempty) ↔ ∀ C ∈ List.ofFn B, C.Nonempty := by
    simp [List.mem_ofFn]
  have hpw : Pairwise (Function.onFun Disjoint B) ↔ (List.ofFn B).Pairwise Disjoint := by
    rw [List.pairwise_iff_getElem]
    constructor
    · intro h i j hi hj hij
      simp only [List.length_ofFn] at hi hj
      simp only [List.getElem_ofFn]
      exact h (Fin.ne_of_lt (Fin.mk_lt_mk.mpr hij))
    · intro h i j hij
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have h1 := h i.1 j.1 (by simp) (by simp) hlt
        simpa only [List.getElem_ofFn, Function.onFun] using h1
      · have h1 := h j.1 i.1 (by simp) (by simp) hgt
        have h2 : Disjoint (B j) (B i) := by simpa only [List.getElem_ofFn] using h1
        exact h2.symm
  have hfold : (List.ofFn B).foldr (· ∪ ·) ∅ = Finset.univ.biUnion B := by
    have hmem_fold : ∀ (L : List (Finset (Fin n))) (x : Fin n),
        x ∈ L.foldr (· ∪ ·) ∅ ↔ ∃ C ∈ L, x ∈ C := fun L x ↦ by
      induction L with | nil => simp | cons a L ih => simp [ih]
    ext x; simp [hmem_fold, List.mem_ofFn]
  rw [hne, hpw, hfold]

/-- The finset of all ordered set partitions of `Fin n` into `k` blocks. -/
def orderedSetPartitions (n k : ℕ) : Finset (Fin k → Finset (Fin n)) :=
  Finset.univ.filter IsOrderedSetPartition

/-- Definitional unfolding of `orderedSetPartitions`. -/
theorem orderedSetPartitions_def (n k : ℕ) :
    orderedSetPartitions n k = Finset.univ.filter IsOrderedSetPartition := by
  rfl

/-- Membership characterization for `orderedSetPartitions`. -/
@[simp, grind =]
theorem mem_orderedSetPartitions {n k : ℕ} {B : Fin k → Finset (Fin n)} :
    B ∈ orderedSetPartitions n k ↔ IsOrderedSetPartition B := by
  simp [orderedSetPartitions_def]

end OrderedSetPartitions

/-! ### 3. Unit interval parking functions and unit Fubini rankings -/

section UnitIntervalAndUnitFubini

/-- Sequential outcome characterization of `Combinatorics.IsUnitIntervalParkingFunction`: `x` is a
parking function in which every car `i` parks at `x i` or `x i + 1`. -/
theorem isUnitIntervalParkingFunction_iff_exists_parkingOutcome_le {n : ℕ} {x : Fin n → Fin n} :
    Combinatorics.IsUnitIntervalParkingFunction x ↔
      ∃ hx : Combinatorics.IsParkingFunction x,
        ∀ i : Fin n, (Combinatorics.parkingOutcome hx i).1 ≤ (x i).1 + 1 := by
  rw [Combinatorics.isUnitIntervalParkingFunction_iff_exists_carDisplacement_le_one]
  refine exists_congr fun hx ↦ forall_congr' fun i ↦ ?_
  have hadd := Combinatorics.add_carDisplacement hx i
  omega

/-- Given `hx : Combinatorics.IsParkingFunction x`, `x` is a unit interval parking function if and
only if `(Combinatorics.parkingOutcome hx i).1 ≤ (x i).1 + 1` for every car `i`. -/
theorem isUnitIntervalParkingFunction_iff_parkingOutcome_le {n : ℕ} {x : Fin n → Fin n}
    (hx : Combinatorics.IsParkingFunction x) :
    Combinatorics.IsUnitIntervalParkingFunction x ↔
      ∀ i : Fin n, (Combinatorics.parkingOutcome hx i).1 ≤ (x i).1 + 1 := by
  rw [Combinatorics.isUnitIntervalParkingFunction_iff_carDisplacement_le_one hx]
  refine forall_congr' fun i ↦ ?_
  have hadd := Combinatorics.add_carDisplacement hx i
  omega

/-- The finset `UPF_n^↑` of weakly increasing (`Monotone`) unit interval parking functions of
length `n`. -/
def weaklyIncUnitIntervalPFs (n : ℕ) : Finset (Fin n → Fin n) :=
  (Combinatorics.unitIntervalParkingFunctions n).filter Monotone

/-- Definitional unfolding of `weaklyIncUnitIntervalPFs`. -/
theorem weaklyIncUnitIntervalPFs_def (n : ℕ) :
    weaklyIncUnitIntervalPFs n =
      (Combinatorics.unitIntervalParkingFunctions n).filter Monotone := by
  rfl

/-- Membership characterization for `weaklyIncUnitIntervalPFs`. -/
@[simp, grind =]
theorem mem_weaklyIncUnitIntervalPFs {n : ℕ} {x : Fin n → Fin n} :
    x ∈ weaklyIncUnitIntervalPFs n ↔
      Combinatorics.IsUnitIntervalParkingFunction x ∧ Monotone x := by
  simp [weaklyIncUnitIntervalPFs_def]

/-- `f_UPF(n, k)`: the number of unit interval parking functions of length `n` with `k` lucky
cars. -/
def upfLuckyCount (n k : ℕ) : ℕ :=
  ((Combinatorics.unitIntervalParkingFunctions n).filter fun x ↦ luckyCount x = k).card

/-- Definitional unfolding of `upfLuckyCount`. -/
theorem upfLuckyCount_def (n k : ℕ) :
    upfLuckyCount n k =
      ((Combinatorics.unitIntervalParkingFunctions n).filter fun x ↦ luckyCount x = k).card := by
  rfl

/-- `f_UPF^↑(n, k)`: the number of weakly increasing unit interval parking functions of length `n`
with `k` lucky cars. -/
def weakIncUpfLuckyCount (n k : ℕ) : ℕ :=
  ((weaklyIncUnitIntervalPFs n).filter fun x ↦ luckyCount x = k).card

/-- Definitional unfolding of `weakIncUpfLuckyCount`. -/
theorem weakIncUpfLuckyCount_def (n k : ℕ) :
    weakIncUpfLuckyCount n k =
      ((weaklyIncUnitIntervalPFs n).filter fun x ↦ luckyCount x = k).card := by
  rfl

/-- A preference/ranking tuple `x : Fin n → Fin n` is a *unit Fubini ranking* (`UFR_n`) if it is
a Fubini ranking in which each rank appears at most twice. -/
def IsUnitFubiniRanking {n : ℕ} (x : Fin n → Fin n) : Prop :=
  IsFubiniRanking x ∧ ∀ j : Fin n, (Finset.univ.filter fun i : Fin n ↦ x i = j).card ≤ 2

/-- Definitional unfolding of `IsUnitFubiniRanking`. -/
theorem isUnitFubiniRanking_def {n : ℕ} (x : Fin n → Fin n) :
    IsUnitFubiniRanking x =
      (IsFubiniRanking x ∧
        ∀ j : Fin n, (Finset.univ.filter fun i : Fin n ↦ x i = j).card ≤ 2) := by
  rfl

/-- Characterization of `IsUnitFubiniRanking` via `Combinatorics.occupationCount`. -/
theorem isUnitFubiniRanking_iff {n : ℕ} {x : Fin n → Fin n} :
    IsUnitFubiniRanking x ↔
      IsFubiniRanking x ∧ ∀ j : Fin n, Combinatorics.occupationCount x j ≤ 2 := by
  simp only [isUnitFubiniRanking_def, Combinatorics.occupationCount_apply]

/-- Decidability instance for `IsUnitFubiniRanking`. -/
instance instDecidableIsUnitFubiniRanking {n : ℕ} (x : Fin n → Fin n) :
    Decidable (IsUnitFubiniRanking x) :=
  decidable_of_iff
    (IsFubiniRanking x ∧ ∀ j : Fin n, (Finset.univ.filter fun i : Fin n ↦ x i = j).card ≤ 2)
    (by rw [isUnitFubiniRanking_def])

/-- Unit Fubini rankings are invariant under permuting competitor indices. -/
@[simp, grind =]
theorem isUnitFubiniRanking_comp_equiv {n : ℕ} (x : Fin n → Fin n) (σ : Equiv.Perm (Fin n)) :
    IsUnitFubiniRanking (x ∘ σ) ↔ IsUnitFubiniRanking x := by
  simp only [isUnitFubiniRanking_iff, isFubiniRanking_comp_equiv,
    Combinatorics.occupationCount_comp_equiv]

/-- The finset `UFR_n` of unit Fubini rankings with `n` competitors. -/
def unitFubiniRankings (n : ℕ) : Finset (Fin n → Fin n) :=
  Finset.univ.filter IsUnitFubiniRanking

/-- Definitional unfolding of `unitFubiniRankings`. -/
theorem unitFubiniRankings_def (n : ℕ) :
    unitFubiniRankings n = Finset.univ.filter IsUnitFubiniRanking := by
  rfl

/-- Membership characterization for `unitFubiniRankings`. -/
@[simp, grind =]
theorem mem_unitFubiniRankings {n : ℕ} {x : Fin n → Fin n} :
    x ∈ unitFubiniRankings n ↔ IsUnitFubiniRanking x := by
  simp [unitFubiniRankings_def]

/-- The finset `UFR_n^↑` of weakly increasing (`Monotone`) unit Fubini rankings with `n`
competitors. -/
def weaklyIncUnitFubiniRankings (n : ℕ) : Finset (Fin n → Fin n) :=
  (unitFubiniRankings n).filter Monotone

/-- Definitional unfolding of `weaklyIncUnitFubiniRankings`. -/
theorem weaklyIncUnitFubiniRankings_def (n : ℕ) :
    weaklyIncUnitFubiniRankings n = (unitFubiniRankings n).filter Monotone := by
  rfl

/-- Membership characterization for `weaklyIncUnitFubiniRankings`. -/
@[simp, grind =]
theorem mem_weaklyIncUnitFubiniRankings {n : ℕ} {x : Fin n → Fin n} :
    x ∈ weaklyIncUnitFubiniRankings n ↔ IsUnitFubiniRanking x ∧ Monotone x := by
  simp [weaklyIncUnitFubiniRankings_def]

/-- `f_UFR(n, k)`: the number of unit Fubini rankings with `n` competitors and `k` lucky cars. -/
def ufrLuckyCount (n k : ℕ) : ℕ :=
  ((unitFubiniRankings n).filter fun x ↦ luckyCount x = k).card

/-- Definitional unfolding of `ufrLuckyCount`. -/
theorem ufrLuckyCount_def (n k : ℕ) :
    ufrLuckyCount n k =
      ((unitFubiniRankings n).filter fun x ↦ luckyCount x = k).card := by
  rfl

/-- `f_UFR^↑(n, k)`: the number of weakly increasing unit Fubini rankings with `n` competitors and
`k` lucky cars. -/
def weakIncUfrLuckyCount (n k : ℕ) : ℕ :=
  ((weaklyIncUnitFubiniRankings n).filter fun x ↦ luckyCount x = k).card

/-- Definitional unfolding of `weakIncUfrLuckyCount`. -/
theorem weakIncUfrLuckyCount_def (n k : ℕ) :
    weakIncUfrLuckyCount n k =
      ((weaklyIncUnitFubiniRankings n).filter fun x ↦ luckyCount x = k).card := by
  rfl

end UnitIntervalAndUnitFubini

/-! ### 4. Restricted set partitions, lucky polynomials, expected lucky count, and lucky sets -/

section PartitionsPolyAndLuckySets

/-- The finset of restricted ordered set partitions of `Fin n` into `k` nonempty blocks each of
cardinality at most `2`. -/
def restrictedOrderedSetPartitions (n k : ℕ) : Finset (Fin k → Finset (Fin n)) :=
  (orderedSetPartitions n k).filter fun B ↦ ∀ i : Fin k, (B i).card ≤ 2

/-- Definitional unfolding of `restrictedOrderedSetPartitions`. -/
theorem restrictedOrderedSetPartitions_def (n k : ℕ) :
    restrictedOrderedSetPartitions n k =
      (orderedSetPartitions n k).filter fun B ↦ ∀ i : Fin k, (B i).card ≤ 2 := by
  rfl

/-- Membership characterization for `restrictedOrderedSetPartitions`. -/
@[simp, grind =]
theorem mem_restrictedOrderedSetPartitions {n k : ℕ} {B : Fin k → Finset (Fin n)} :
    B ∈ restrictedOrderedSetPartitions n k ↔
      IsOrderedSetPartition B ∧ ∀ i : Fin k, (B i).card ≤ 2 := by
  simp [restrictedOrderedSetPartitions_def]

/-- The finset of unordered restricted set partitions of `Fin n` into `k` nonempty blocks each of
cardinality at most `2`. -/
def restrictedSetPartitions (n k : ℕ) : Finset (Finpartition (Finset.univ : Finset (Fin n))) :=
  Finset.univ.filter fun P ↦ P.parts.card = k ∧ ∀ B ∈ P.parts, B.card ≤ 2

/-- Definitional unfolding of `restrictedSetPartitions`. -/
theorem restrictedSetPartitions_def (n k : ℕ) :
    restrictedSetPartitions n k =
      Finset.univ.filter fun P : Finpartition (Finset.univ : Finset (Fin n)) ↦
        P.parts.card = k ∧ ∀ B ∈ P.parts, B.card ≤ 2 := by
  rfl

/-- Membership characterization for `restrictedSetPartitions`. -/
@[simp, grind =]
theorem mem_restrictedSetPartitions {n k : ℕ} {P : Finpartition (Finset.univ : Finset (Fin n))} :
    P ∈ restrictedSetPartitions n k ↔ P.parts.card = k ∧ ∀ B ∈ P.parts, B.card ≤ 2 := by
  simp [restrictedSetPartitions_def]

/-- The restricted Stirling number of the second kind `S_{≤ 2}(n, k)`: the number of unordered
set partitions of `Fin n` into `k` nonempty blocks of size at most `2`. -/
def stirlingSecondLeTwo (n k : ℕ) : ℕ :=
  (restrictedSetPartitions n k).card

/-- Definitional unfolding of `stirlingSecondLeTwo`. -/
theorem stirlingSecondLeTwo_def (n k : ℕ) :
    stirlingSecondLeTwo n k = (restrictedSetPartitions n k).card := by
  rfl

/-- The lucky polynomial `L_X(q) = ∑ α ∈ X, q ^ (lucky α)` over any semiring `R`. -/
noncomputable def luckyPoly (R : Type*) [Semiring R] {n : ℕ}
    (X : Finset (Fin n → Fin n)) : Polynomial R :=
  ∑ x ∈ X, (Polynomial.X : Polynomial R) ^ luckyCount x

/-- Definitional unfolding of `luckyPoly`. -/
theorem luckyPoly_def (R : Type*) [Semiring R] {n : ℕ} (X : Finset (Fin n → Fin n)) :
    luckyPoly R X = ∑ x ∈ X, (Polynomial.X : Polynomial R) ^ luckyCount x := by
  rfl

/-- Evaluation of `luckyPoly R X` at `q : R`. -/
@[simp]
theorem eval_luckyPoly {R : Type*} [CommSemiring R] {n : ℕ}
    (X : Finset (Fin n → Fin n)) (q : R) :
    (luckyPoly R X).eval q = ∑ x ∈ X, q ^ luckyCount x := by
  rw [luckyPoly_def, Polynomial.eval_finsetSum]
  simp

/-- Evaluating `luckyPoly R X` at `1` gives `X.card` in `R`. -/
theorem eval_one_luckyPoly {R : Type*} [CommSemiring R] {n : ℕ}
    (X : Finset (Fin n → Fin n)) :
    (luckyPoly R X).eval 1 = (X.card : R) := by
  simp

/-- Evaluating the formal derivative of `luckyPoly R X` at `1` gives the total lucky count over
`X`. -/
@[simp]
theorem eval_derivative_one_luckyPoly {R : Type*} [CommSemiring R] {n : ℕ}
    (X : Finset (Fin n → Fin n)) :
    (Polynomial.derivative (luckyPoly R X)).eval 1 =
      ∑ x ∈ X, (luckyCount x : R) := by
  rw [luckyPoly_def, map_sum, Polynomial.eval_finsetSum]
  simp [Polynomial.derivative_X_pow]

/-- Stratifying `luckyPoly R X` by the lucky count `k ∈ {0, ..., n}`. -/
theorem luckyPoly_eq_sum_filter {R : Type*} [CommSemiring R] {n : ℕ}
    (X : Finset (Fin n → Fin n)) :
    luckyPoly R X =
      ∑ k ∈ Finset.range (n + 1),
        (((X.filter fun x ↦ luckyCount x = k).card : ℕ) : Polynomial R) *
          (Polynomial.X : Polynomial R) ^ k := by
  rw [luckyPoly_def]
  have hmaps : ∀ x ∈ X, luckyCount x ∈ Finset.range (n + 1) := fun x _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (luckyCount_le x))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hconst : ∑ x ∈ X.filter (fun x ↦ luckyCount x = k),
      (Polynomial.X : Polynomial R) ^ luckyCount x =
      ∑ _x ∈ X.filter (fun x ↦ luckyCount x = k),
        (Polynomial.X : Polynomial R) ^ k :=
    Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul]

/-- Stratifying `(luckyPoly R X).eval q` by the lucky count `k ∈ {0, ..., n}`. -/
theorem eval_luckyPoly_eq_sum_filter {R : Type*} [CommSemiring R] {n : ℕ}
    (X : Finset (Fin n → Fin n)) (q : R) :
    (luckyPoly R X).eval q =
      ∑ k ∈ Finset.range (n + 1),
        (((X.filter fun x ↦ luckyCount x = k).card : ℕ) : R) * q ^ k := by
  have h := congrArg (Polynomial.eval q) (luckyPoly_eq_sum_filter (R := R) X)
  simpa [Polynomial.eval_finsetSum] using h

/-- The expected number of lucky cars in a finite set `X` of preference vectors (with default `0`
when `X` is empty, guarded in theorems by `X.Nonempty` / `0 < X.card`):
`𝔼[lucky(α) : α ∈ X] = (∑ α ∈ X, lucky α) / |X|`. -/
noncomputable def expectedLucky {n : ℕ} (X : Finset (Fin n → Fin n)) : ℝ :=
  (∑ x ∈ X, (luckyCount x : ℝ)) / (X.card : ℝ)

/-- Definitional unfolding of `expectedLucky`. -/
theorem expectedLucky_def {n : ℕ} (X : Finset (Fin n → Fin n)) :
    expectedLucky X = (∑ x ∈ X, (luckyCount x : ℝ)) / (X.card : ℝ) := by
  rfl

/-- Expressing `expectedLucky X` as `L_X'(1) / L_X(1)` over `ℝ`. -/
theorem expectedLucky_eq_eval_derivative_div {n : ℕ} (X : Finset (Fin n → Fin n)) :
    expectedLucky X =
      (Polynomial.derivative (luckyPoly ℝ X)).eval 1 / (luckyPoly ℝ X).eval 1 := by
  rw [expectedLucky_def, eval_derivative_one_luckyPoly, eval_one_luckyPoly]

/-- Stratifying `expectedLucky X` by the number of lucky cars `k ∈ {0, ..., n}`. -/
theorem expectedLucky_eq_sum_filter {n : ℕ} (X : Finset (Fin n → Fin n)) :
    expectedLucky X =
      (∑ k ∈ Finset.range (n + 1),
        (k : ℝ) * ((X.filter fun x ↦ luckyCount x = k).card : ℝ)) /
          (X.card : ℝ) := by
  rw [expectedLucky_def]
  congr 1
  have hmaps : ∀ x ∈ X, luckyCount x ∈ Finset.range (n + 1) := fun x _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (luckyCount_le x))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hconst : ∑ x ∈ X.filter (fun x ↦ luckyCount x = k),
      (luckyCount x : ℝ) =
      ∑ _x ∈ X.filter (fun x ↦ luckyCount x = k), (k : ℝ) :=
    Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- A subset `I : Finset (Fin n)` is an `n`-admissible *lucky set* of `X` if some `x ∈ X` has
`luckyCars x = I`. -/
def IsLuckySet {n : ℕ} (X : Finset (Fin n → Fin n)) (I : Finset (Fin n)) : Prop :=
  ∃ x ∈ X, luckyCars x = I

/-- Definitional unfolding of `IsLuckySet`. -/
theorem isLuckySet_def {n : ℕ} (X : Finset (Fin n → Fin n)) (I : Finset (Fin n)) :
    IsLuckySet X I = (∃ x ∈ X, luckyCars x = I) := by
  rfl

/-- Characterization of `IsLuckySet`. -/
theorem isLuckySet_iff {n : ℕ} {X : Finset (Fin n → Fin n)} {I : Finset (Fin n)} :
    IsLuckySet X I ↔ ∃ x ∈ X, luckyCars x = I := by
  rfl

/-- Decidability instance for `IsLuckySet`. -/
instance instDecidableIsLuckySet {n : ℕ} (X : Finset (Fin n → Fin n)) (I : Finset (Fin n)) :
    Decidable (IsLuckySet X I) :=
  decidable_of_iff (∃ x ∈ X, luckyCars x = I) isLuckySet_iff.symm

/-- `Lucky_X(I)`: the finset of elements `x ∈ X` whose lucky car set is exactly `I`. -/
def withLuckySet {n : ℕ} (X : Finset (Fin n → Fin n)) (I : Finset (Fin n)) :
    Finset (Fin n → Fin n) :=
  X.filter fun x ↦ luckyCars x = I

/-- Definitional unfolding of `withLuckySet`. -/
theorem withLuckySet_def {n : ℕ} (X : Finset (Fin n → Fin n)) (I : Finset (Fin n)) :
    withLuckySet X I = X.filter fun x ↦ luckyCars x = I := by
  rfl

/-- Membership characterization for `withLuckySet`. -/
@[simp, grind =]
theorem mem_withLuckySet {n : ℕ} {X : Finset (Fin n → Fin n)} {I : Finset (Fin n)}
    {x : Fin n → Fin n} :
    x ∈ withLuckySet X I ↔ x ∈ X ∧ luckyCars x = I := by
  simp [withLuckySet_def]

/-- `I` is a lucky set of `X` if and only if `withLuckySet X I` is nonempty. -/
theorem isLuckySet_iff_withLuckySet_nonempty {n : ℕ} {X : Finset (Fin n → Fin n)}
    {I : Finset (Fin n)} :
    IsLuckySet X I ↔ (withLuckySet X I).Nonempty := by
  simp [isLuckySet_iff, withLuckySet_def, Finset.Nonempty]

end PartitionsPolyAndLuckySets

end Papers.arxiv_2510_27574
