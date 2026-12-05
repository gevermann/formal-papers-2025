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

public import PaperLib.Combinatorics.ParkingFunction.UParking

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Sequential Vector Parking Process and Capacity Simulation

This module formalizes spot capacities, street length, and the deterministic capacity-constrained
parking process for generalized `u`-parking functions (`Combinatorics.IsUParkingFunction`) from
Ferreri–Harris–Martinez–Swartz (`arXiv:2508.13917`).

## Main declarations

* `Papers.arxiv_2508_13917.spotCapacity`, `Papers.arxiv_2508_13917.maxSpot`:
  spot capacities `m_s(u)` and street length `max(u)`.
* `Papers.arxiv_2508_13917.uParkSpot?`, `Papers.arxiv_2508_13917.uParkPrefix`,
  `Papers.arxiv_2508_13917.uParkCar?`,
  `Papers.arxiv_2508_13917.uParkPrefix_isSome_iff_isUParkingFunction`:
  sequential capacity parking simulation and equivalence with `Combinatorics.IsUParkingFunction`.
* `Papers.arxiv_2508_13917.uParkSpotOf`, `Papers.arxiv_2508_13917.uParkSpotOf_eq_iff`:
  assigned spot for each car and its uniqueness characterization.
* `Papers.arxiv_2508_13917.isUParkingFunction_of_card_filter_eq`:
  rearrangement criterion showing any tuple matching `spotCapacity u` is a `u`-parking function.

## Source correspondence

* `Article.tex` (`arXiv:2508.13917`):
  - Section 1 (`L194–251`): spot capacities `m_i(u)`, street length `M = max(u)`, and
    deterministic sequential capacity-constrained parking rule.
  - Section 3 (`L565–591`): capacity parking rules on `[1, max(u)]`.

## Formalization Notes

None in this module (Lemma 3.3 and its counterexample appear in
`Papers.arxiv-2508.13917.VectorOutcomeCharacterization`).
-/

public section

namespace Papers.arxiv_2508_13917

open Combinatorics

/-! ### Spot capacities and maximum spot -/

section Capacities

/-- Capacity `m_s(u)` of spot `s : ℕ`, defined as the multiplicity of `s` in `u`. -/
def spotCapacity {n : ℕ} (u : Fin n → ℕ) (s : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ u i = s).card

/-- Definitional unfolding of `spotCapacity`. -/
theorem spotCapacity_def {n : ℕ} (u : Fin n → ℕ) (s : ℕ) :
    spotCapacity u s = (Finset.univ.filter fun i : Fin n ↦ u i = s).card := by
  rfl

/-- `spotCapacity u s` is positive if and only if some index `i` satisfies `u i = s`. -/
@[simp, grind =]
theorem spotCapacity_pos_iff {n : ℕ} (u : Fin n → ℕ) (s : ℕ) :
    0 < spotCapacity u s ↔ ∃ i : Fin n, u i = s := by
  simp [spotCapacity_def, Finset.card_pos, Finset.Nonempty]

/-- `spotCapacity u s` vanishes if and only if no index `i` satisfies `u i = s`. -/
@[simp, grind =]
theorem spotCapacity_eq_zero_iff {n : ℕ} (u : Fin n → ℕ) (s : ℕ) :
    spotCapacity u s = 0 ↔ ∀ i : Fin n, u i ≠ s := by
  rw [spotCapacity_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp

/-- The maximum spot index `M = max(u)` appearing in `u` (or `0` when `n = 0`). -/
def maxSpot {n : ℕ} (u : Fin n → ℕ) : ℕ :=
  Finset.univ.sup u

/-- Definitional unfolding of `maxSpot`. -/
theorem maxSpot_def {n : ℕ} (u : Fin n → ℕ) :
    maxSpot u = Finset.univ.sup u := by
  rfl

/-- Every coordinate of `u` is at most `maxSpot u`. -/
theorem le_maxSpot {n : ℕ} (u : Fin n → ℕ) (i : Fin n) :
    u i ≤ maxSpot u :=
  Finset.le_sup (Finset.mem_univ i)

/-- When `0 < n` and `∀ i, 1 ≤ u i`, we have `1 ≤ maxSpot u`. -/
theorem one_le_maxSpot {n : ℕ} {u : Fin n → ℕ} (hn : 0 < n) (hu_pos : ∀ i, 1 ≤ u i) :
    1 ≤ maxSpot u :=
  (hu_pos ⟨0, hn⟩).trans (le_maxSpot u ⟨0, hn⟩)

/-- For monotone `u` and `0 < n`, `maxSpot u` equals the last entry `u ⟨n - 1, _⟩`. -/
theorem maxSpot_eq_last {n : ℕ} {u : Fin n → ℕ} (hn : 0 < n) (hu_mono : Monotone u) :
    maxSpot u = u ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ :=
  le_antisymm (Finset.sup_le fun i _ ↦ hu_mono (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.isLt)))
    (le_maxSpot u ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)

/-- If `s > maxSpot u`, then `spotCapacity u s = 0`. -/
theorem spotCapacity_eq_zero_of_gt {n : ℕ} {u : Fin n → ℕ} {s : ℕ} (hs : maxSpot u < s) :
    spotCapacity u s = 0 := by
  rw [spotCapacity_eq_zero_iff]
  intro i h
  have hle := le_maxSpot u i
  omega

/-- If `∀ i, 1 ≤ u i`, then `spotCapacity u 0 = 0`. -/
@[simp]
theorem spotCapacity_zero {n : ℕ} {u : Fin n → ℕ} (hu_pos : ∀ i, 1 ≤ u i) :
    spotCapacity u 0 = 0 := by
  rw [spotCapacity_eq_zero_iff]
  intro i
  have := hu_pos i
  omega

/-- The sum of `spotCapacity u s` over `s ∈ Finset.Icc 1 (maxSpot u)` equals `n` whenever
`∀ i, 1 ≤ u i`. -/
theorem sum_spotCapacity_Icc {n : ℕ} {u : Fin n → ℕ} (hu_pos : ∀ i, 1 ≤ u i) :
    ∑ s ∈ Finset.Icc 1 (maxSpot u), spotCapacity u s = n := by
  simp only [spotCapacity_def]
  rw [← Finset.card_biUnion]
  · have huniv :
        (Finset.Icc 1 (maxSpot u)).biUnion
            (fun s ↦ Finset.univ.filter fun i : Fin n ↦ u i = s) = Finset.univ := by
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      exact ⟨u i, ⟨hu_pos i, le_maxSpot u i⟩, rfl⟩
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  · intro s₁ _ s₂ _ hne
    exact Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
      hne ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2)

/-- Tail sum of capacities above a threshold `s₀`: the sum of `spotCapacity u s` over
`s ∈ Finset.Ioc s₀ (maxSpot u)` equals `#{i : Fin n | s₀ < u i}`. -/
theorem sum_spotCapacity_Ioc {n : ℕ} (u : Fin n → ℕ) (s₀ : ℕ) :
    ∑ s ∈ Finset.Ioc s₀ (maxSpot u), spotCapacity u s =
      (Finset.univ.filter fun i : Fin n ↦ s₀ < u i).card := by
  simp only [spotCapacity_def]
  rw [← Finset.card_biUnion]
  · congr 1
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_Ioc, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨s, ⟨hs0, _⟩, hus⟩ ↦ hus ▸ hs0, fun h ↦ ⟨u i, ⟨h, le_maxSpot u i⟩, rfl⟩⟩
  · intro s₁ _ s₂ _ hne
    exact Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
      hne ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2)

end Capacities

/-! ### Sequential capacity-constrained parking simulation -/

section Simulation

/-- One-step capacity-constrained parking spot search: for `1 ≤ pref`, returns the smallest spot
`s ∈ [pref, maxSpot u]` with occupancy strictly below `spotCapacity u s`, or `none`. -/
def uParkSpot? {n : ℕ} (u : Fin n → ℕ) (occ : ℕ → ℕ) (pref : ℕ) : Option ℕ :=
  if pref = 0 then none
  else (List.range (maxSpot u + 1)).find? fun s ↦
    decide (pref ≤ s ∧ occ s < spotCapacity u s)

/-- Definitional unfolding of `uParkSpot?`. -/
theorem uParkSpot?_def {n : ℕ} (u : Fin n → ℕ) (occ : ℕ → ℕ) (pref : ℕ) :
    uParkSpot? u occ pref =
      if pref = 0 then none
      else (List.range (maxSpot u + 1)).find? fun s ↦
        decide (pref ≤ s ∧ occ s < spotCapacity u s) := by
  rfl

/-- `uParkSpot? u occ pref` succeeds if and only if `1 ≤ pref` and there is an available spot
`s ∈ [pref, maxSpot u]` with `occ s < spotCapacity u s`. -/
@[simp, grind =]
theorem uParkSpot?_isSome_iff {n : ℕ} (u : Fin n → ℕ) (occ : ℕ → ℕ) (pref : ℕ) :
    (uParkSpot? u occ pref).isSome ↔
      1 ≤ pref ∧ ∃ s : ℕ, pref ≤ s ∧ s ≤ maxSpot u ∧ occ s < spotCapacity u s := by
  rw [uParkSpot?_def]
  by_cases hp : pref = 0
  · simp [hp]
  · simp only [hp, ↓reduceIte, List.find?_isSome, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨s, hs, hps, hcap⟩
      exact ⟨Nat.pos_of_ne_zero hp, s, hps, Nat.lt_succ_iff.mp hs, hcap⟩
    · rintro ⟨_, s, hps, hs, hcap⟩
      exact ⟨s, Nat.lt_succ_of_le hs, hps, hcap⟩

/-- `uParkSpot? u occ pref = none` if and only if either `pref = 0` or every `s ∈ [pref, maxSpot u]`
satisfies `spotCapacity u s ≤ occ s`. -/
@[simp, grind =]
theorem uParkSpot?_eq_none_iff {n : ℕ} (u : Fin n → ℕ) (occ : ℕ → ℕ) (pref : ℕ) :
    uParkSpot? u occ pref = none ↔
      pref = 0 ∨ ∀ s : ℕ, pref ≤ s → s ≤ maxSpot u → spotCapacity u s ≤ occ s := by
  rw [uParkSpot?_def]
  by_cases hp : pref = 0
  · simp [hp]
  · simp only [hp, ↓reduceIte, List.find?_eq_none, List.mem_range, decide_eq_true_eq, not_and,
      not_lt, false_or]
    exact ⟨fun h s hps hs ↦ h s (Nat.lt_succ_of_le hs) hps,
      fun h s hs hps ↦ h s hps (Nat.lt_succ_iff.mp hs)⟩

/-- Characterization of `uParkSpot? u occ pref = some s`. -/
theorem uParkSpot?_eq_some_iff {n : ℕ} (u : Fin n → ℕ) (occ : ℕ → ℕ) (pref s : ℕ) :
    uParkSpot? u occ pref = some s ↔
      1 ≤ pref ∧ pref ≤ s ∧ s ≤ maxSpot u ∧ occ s < spotCapacity u s ∧
        ∀ t : ℕ, pref ≤ t → t < s → spotCapacity u t ≤ occ t := by
  rw [uParkSpot?_def]
  by_cases hp : pref = 0
  · simp only [hp, ↓reduceIte, reduceCtorEq, false_iff]
    rintro ⟨h1, _⟩
    omega
  · simp only [hp, ↓reduceIte, List.find?_eq_some_iff_getElem, decide_eq_true_eq,
      List.length_range, List.getElem_range]
    constructor
    · rintro ⟨⟨hps, hcap⟩, i, hi, rfl, hprev⟩
      refine ⟨Nat.pos_of_ne_zero hp, hps, Nat.lt_succ_iff.mp hi, hcap, fun t hpt hti ↦ ?_⟩
      have hnt := hprev t hti
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_and, not_lt] at hnt
      exact hnt hpt
    · rintro ⟨_, hps, hmax, hcap, hprev⟩
      refine ⟨⟨hps, hcap⟩, s, Nat.lt_succ_of_le hmax, rfl, fun j hj ↦ ?_⟩
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_and, not_lt]
      exact fun hjp ↦ hprev j hjp hj

/-- Sequential simulation of the first `k` cars (`0 ≤ k ≤ n`) under `u` and preferences `a`:
returns `some occ` giving the occupancy count at each spot, or `none` if any car fails. -/
def uParkPrefix {n : ℕ} (u a : Fin n → ℕ) : (k : ℕ) → k ≤ n → Option (ℕ → ℕ)
  | 0, _ => some (fun _ ↦ 0)
  | k + 1, hk =>
    (uParkPrefix u a k (Nat.le_of_succ_le hk)).bind fun occ ↦
      (uParkSpot? u occ (a ⟨k, hk⟩)).map fun s ↦ Function.update occ s (occ s + 1)

/-- After cars `0, ..., i - 1` park, `uParkCar? u a i` returns the spot assigned to car `i`. -/
def uParkCar? {n : ℕ} (u a : Fin n → ℕ) (i : Fin n) : Option ℕ :=
  (uParkPrefix u a i.1 i.isLt.le).bind fun occ ↦ uParkSpot? u occ (a i)

/-- Prefix simulation of `0` cars always returns `some (fun _ ↦ 0)`. -/
@[simp, grind =]
theorem uParkPrefix_zero {n : ℕ} (u a : Fin n → ℕ) (h0 : 0 ≤ n := Nat.zero_le n) :
    uParkPrefix u a 0 h0 = some (fun _ ↦ 0) := by
  rfl

/-- One-step recursion for `uParkPrefix`. -/
theorem uParkPrefix_succ {n : ℕ} (u a : Fin n → ℕ) {k : ℕ} (hk : k + 1 ≤ n) :
    uParkPrefix u a (k + 1) hk =
      (uParkPrefix u a k (Nat.le_of_succ_le hk)).bind fun occ ↦
        (uParkSpot? u occ (a ⟨k, hk⟩)).map fun s ↦ Function.update occ s (occ s + 1) := by
  rfl

/-- Definitional unfolding of `uParkCar?`. -/
theorem uParkCar?_def {n : ℕ} (u a : Fin n → ℕ) (i : Fin n) :
    uParkCar? u a i = (uParkPrefix u a i.1 i.isLt.le).bind fun occ ↦ uParkSpot? u occ (a i) := by
  rfl

/-- Success of `uParkPrefix` is downward closed in the prefix length `k`. -/
theorem uParkPrefix_isSome_mono {n : ℕ} {u a : Fin n → ℕ} {j k : ℕ}
    {hj : j ≤ n} {hk : k ≤ n} (hjk : j ≤ k) :
    (uParkPrefix u a k hk).isSome → (uParkPrefix u a j hj).isSome := by
  induction k generalizing j with
  | zero =>
    intro _
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hjk
    simp
  | succ k ih =>
    intro hsucc
    rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
    · exact hsucc
    · rw [uParkPrefix_succ] at hsucc
      rcases Option.isSome_iff_exists.mp hsucc with ⟨occ', hocc'⟩
      rw [Option.bind_eq_some_iff] at hocc'
      rcases hocc' with ⟨occ, hocc, _⟩
      exact ih (Nat.lt_succ_iff.mp hlt) (Option.isSome_iff_exists.mpr ⟨occ, hocc⟩)

/-- `uParkPrefix u a k hk` succeeds iff every car `i` with `i.1 < k` successfully parks. -/
theorem uParkPrefix_isSome_iff_forall {n : ℕ} (u a : Fin n → ℕ) {k : ℕ} (hk : k ≤ n) :
    (uParkPrefix u a k hk).isSome ↔ ∀ i : Fin n, i.1 < k → (uParkCar? u a i).isSome := by
  induction k with
  | zero => simp
  | succ k ih =>
    constructor
    · intro hsucc i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact (ih (Nat.le_of_succ_le hk)).mp
          (uParkPrefix_isSome_mono (Nat.le_succ k) hsucc) i hlt
      · have hieq : i = ⟨k, hk⟩ := Fin.ext heq
        subst hieq
        rw [uParkPrefix_succ] at hsucc
        rcases Option.isSome_iff_exists.mp hsucc with ⟨occ', hocc'⟩
        rw [Option.bind_eq_some_iff] at hocc'
        rcases hocc' with ⟨occ, hocc, hmap⟩
        rw [Option.map_eq_some_iff] at hmap
        rcases hmap with ⟨s, hs, _⟩
        rw [uParkCar?_def, hocc]
        exact Option.isSome_iff_exists.mpr ⟨s, hs⟩
    · intro hfor
      have hprev : (uParkPrefix u a k (Nat.le_of_succ_le hk)).isSome :=
        (ih (Nat.le_of_succ_le hk)).mpr fun i hi ↦ hfor i (Nat.lt_succ_of_lt hi)
      rcases Option.isSome_iff_exists.mp hprev with ⟨occ, hocc⟩
      have hcar := hfor ⟨k, hk⟩ (Nat.lt_succ_self k)
      rw [uParkCar?_def, hocc] at hcar
      rcases Option.isSome_iff_exists.mp hcar with ⟨s, hs⟩
      simp only [Option.bind_some] at hs
      rw [uParkPrefix_succ]
      exact Option.isSome_iff_exists.mpr ⟨Function.update occ s (occ s + 1), by simp [hocc, hs]⟩

/-- When `uParkPrefix u a k hk = some occ`, `occ s` equals the number of cars `i < k` assigned
to spot `s`. -/
theorem uParkPrefix_apply_eq_card {n : ℕ} {u a : Fin n → ℕ} {k : ℕ} {hk : k ≤ n}
    {occ : ℕ → ℕ} (h : uParkPrefix u a k hk = some occ) (s : ℕ) :
    occ s = (Finset.univ.filter fun i : Fin n ↦ i.1 < k ∧ uParkCar? u a i = some s).card := by
  induction k generalizing occ with
  | zero =>
    rw [uParkPrefix_zero] at h
    injection h with hocc
    subst hocc
    simp
  | succ k ih =>
    rw [uParkPrefix_succ, Option.bind_eq_some_iff] at h
    rcases h with ⟨occ₀, hocc₀, hmap⟩
    rw [Option.map_eq_some_iff] at hmap
    rcases hmap with ⟨s₀, hs₀, rfl⟩
    have hcar : uParkCar? u a ⟨k, hk⟩ = some s₀ := by rw [uParkCar?_def, hocc₀]; exact hs₀
    by_cases hss : s = s₀
    · subst hss
      rw [Function.update_self, ih hocc₀]
      have hfilt :
          (Finset.univ.filter fun i : Fin n ↦ i.1 < k + 1 ∧ uParkCar? u a i = some s) =
            insert ⟨k, hk⟩
              (Finset.univ.filter fun i : Fin n ↦ i.1 < k ∧ uParkCar? u a i = some s) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        constructor
        · rintro ⟨hi, hci⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
          · exact Or.inr ⟨hlt, hci⟩
          · exact Or.inl heq
        · rintro (heq | ⟨hlt, hci⟩)
          · have : i = ⟨k, hk⟩ := Fin.ext heq
            exact ⟨by omega, this ▸ hcar⟩
          · exact ⟨Nat.lt_succ_of_lt hlt, hci⟩
      have hnot :
          (⟨k, hk⟩ : Fin n) ∉
            Finset.univ.filter fun i : Fin n ↦ i.1 < k ∧ uParkCar? u a i = some s := by
        simp
      rw [hfilt, Finset.card_insert_of_notMem hnot]
    · rw [Function.update_of_ne hss, ih hocc₀]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hlt, hci⟩
        exact ⟨Nat.lt_succ_of_lt hlt, hci⟩
      · rintro ⟨hi, hci⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · exact ⟨hlt, hci⟩
        · have hieq : i = ⟨k, hk⟩ := Fin.ext heq
          subst hieq
          rw [hcar, Option.some.injEq] at hci
          exact absurd hci.symm hss

private theorem uParkPrefix_le_spotCapacity {n : ℕ} {u a : Fin n → ℕ} {k : ℕ} {hk : k ≤ n}
    {occ : ℕ → ℕ} (h : uParkPrefix u a k hk = some occ) (s : ℕ) :
    occ s ≤ spotCapacity u s := by
  induction k generalizing occ with
  | zero =>
    rw [uParkPrefix_zero] at h
    injection h with hocc
    subst hocc
    simp
  | succ k ih =>
    rw [uParkPrefix_succ, Option.bind_eq_some_iff] at h
    rcases h with ⟨occ₀, hocc₀, hmap⟩
    rw [Option.map_eq_some_iff] at hmap
    rcases hmap with ⟨s₀, hs₀, rfl⟩
    have hlt := ((uParkSpot?_eq_some_iff u occ₀ (a ⟨k, hk⟩) s₀).mp hs₀).2.2.2.1
    by_cases hss : s = s₀
    · subst hss; rw [Function.update_self]; omega
    · rw [Function.update_of_ne hss]; exact ih hocc₀

private lemma card_biUnion_filter_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset β) (f : α → β) (P : α → Prop) [DecidablePred P] (A : Finset α) :
    (s.biUnion fun b ↦ A.filter fun x ↦ P x ∧ f x = b).card =
      ∑ b ∈ s, (A.filter fun x ↦ P x ∧ f x = b).card :=
  Finset.card_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    hne ((Finset.mem_filter.mp h₁).2.2.symm.trans (Finset.mem_filter.mp h₂).2.2)

private theorem uParkPrefix_sum_eq {n : ℕ} {u a : Fin n → ℕ} {k : ℕ} {hk : k ≤ n}
    {occ : ℕ → ℕ} (h : uParkPrefix u a k hk = some occ) :
    ∑ s ∈ Finset.Icc 1 (maxSpot u), occ s = k := by
  simp only [uParkPrefix_apply_eq_card h]
  rw [← Finset.card_biUnion]
  · have hflt :
        (Finset.Icc 1 (maxSpot u)).biUnion
            (fun s ↦ Finset.univ.filter fun i : Fin n ↦ i.1 < k ∧ uParkCar? u a i = some s) =
          Finset.univ.filter fun i : Fin n ↦ i.1 < k := by
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, _, hi, _⟩; exact hi
      · intro hik
        have hpi : (uParkPrefix u a i.1 i.isLt.le).isSome :=
          uParkPrefix_isSome_mono (Nat.le_of_lt hik) (Option.isSome_iff_exists.mpr ⟨occ, h⟩)
        have hci : (uParkCar? u a i).isSome :=
          (uParkPrefix_isSome_iff_forall u a hk).mp (Option.isSome_iff_exists.mpr ⟨occ, h⟩) i hik
        rcases Option.isSome_iff_exists.mp hci with ⟨s, hs⟩
        rcases Option.isSome_iff_exists.mp hpi with ⟨occ_i, hocc_i⟩
        have hs' := hs
        rw [uParkCar?_def, hocc_i, Option.bind_some] at hs'
        have hspot := (uParkSpot?_eq_some_iff u occ_i (a i) s).mp hs'
        exact ⟨s, ⟨hspot.1.trans hspot.2.1, hspot.2.2.1⟩, hik, hs⟩
    rw [hflt]
    trans (Finset.range k).card
    · refine Finset.card_bij (fun i _ ↦ i.1)
        (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hk⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
    · exact Finset.card_range k
  · intro s₁ _ s₂ _ hne
    exact Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
      hne (Option.some.inj ((Finset.mem_filter.mp hi₁).2.2.symm.trans
        (Finset.mem_filter.mp hi₂).2.2))

private theorem monotone_eq_of_card_filter_eq {n : ℕ} {f g : Fin n → ℕ}
    (hf : Monotone f) (hg : Monotone g)
    (hcard : ∀ s : ℕ, (Finset.univ.filter fun i : Fin n ↦ f i = s).card =
      (Finset.univ.filter fun i : Fin n ↦ g i = s).card) :
    f = g := by
  have hle_card : ∀ s : ℕ, (Finset.univ.filter fun i : Fin n ↦ f i ≤ s).card =
      (Finset.univ.filter fun i : Fin n ↦ g i ≤ s).card := fun s ↦ by
    have hbi : ∀ h : Fin n → ℕ, (Finset.univ.filter fun i : Fin n ↦ h i ≤ s) =
        (Finset.range (s + 1)).biUnion
          (fun t ↦ Finset.univ.filter fun i : Fin n ↦ True ∧ h i = t) := fun h ↦ by
      ext i; simp
    rw [hbi f, hbi g, card_biUnion_filter_eq, card_biUnion_filter_eq]
    exact Finset.sum_congr rfl fun t _ ↦ by simpa using hcard t
  have hle_pt : ∀ (p q : Fin n → ℕ), Monotone p → Monotone q →
      (∀ s : ℕ, (Finset.univ.filter fun i : Fin n ↦ p i ≤ s).card =
        (Finset.univ.filter fun i : Fin n ↦ q i ≤ s).card) →
      ∀ i : Fin n, q i ≤ p i := fun p q hp hq hce i ↦ by
    by_contra hlt
    push Not at hlt
    have hsub : (Finset.univ.filter fun j : Fin n ↦ q j ≤ p i) ⊆
        Finset.Iio i := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio] at hj ⊢
      by_contra hge
      exact not_lt_of_ge ((hq (not_lt.mp hge)).trans hj) hlt
    have hsup : Finset.Iic i ⊆ Finset.univ.filter fun j : Fin n ↦ p j ≤ p i := by
      intro j hj
      simp only [Finset.mem_Iic, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hp hj
    have h1 : i.1 + 1 ≤ (Finset.univ.filter fun j : Fin n ↦ p j ≤ p i).card := by
      calc i.1 + 1 = (Finset.Iic i).card := (Fin.card_Iic i).symm
        _ ≤ (Finset.univ.filter fun j : Fin n ↦ p j ≤ p i).card := Finset.card_le_card hsup
    have h2 : (Finset.univ.filter fun j : Fin n ↦ q j ≤ p i).card ≤ i.1 := by
      calc (Finset.univ.filter fun j : Fin n ↦ q j ≤ p i).card
          ≤ (Finset.Iio i).card := Finset.card_le_card hsub
        _ = i.1 := Fin.card_Iio i
    have h3 := hce (p i)
    omega
  funext i
  exact le_antisymm (hle_pt g f hg hf (fun s ↦ (hle_card s).symm) i) (hle_pt f g hf hg hle_card i)

/-- Any positive tuple `p : Fin n → ℕ` whose value multiplicities agree with `spotCapacity u`
for monotone `u` is a `u`-parking function. -/
theorem isUParkingFunction_of_card_filter_eq {n : ℕ} {u p : Fin n → ℕ}
    (hp_pos : ∀ i : Fin n, 1 ≤ p i) (hu_mono : Monotone u)
    (hcap : ∀ s : ℕ, (Finset.univ.filter fun j : Fin n ↦ p j = s).card = spotCapacity u s) :
    IsUParkingFunction u p := by
  have hsort : p ∘ Tuple.sort p = u :=
    monotone_eq_of_card_filter_eq (Tuple.monotone_sort p) hu_mono fun s ↦ by
      rw [← spotCapacity_def u s, ← hcap s]
      exact Finset.card_equiv (Tuple.sort p) fun i ↦ by simp
  exact isUParkingFunction_iff.mpr ⟨hp_pos, fun i ↦ by rw [hsort]⟩

private theorem uParkPrefix_isSome_of_isUParkingFunction {n : ℕ} {u a : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (ha : IsUParkingFunction u a) :
    ∀ (k : ℕ) (hk : k ≤ n), (uParkPrefix u a k hk).isSome := by
  classical
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih (Nat.le_of_succ_le hk)
    rcases Option.isSome_iff_exists.mp hprev with ⟨occ, hocc⟩
    rw [uParkPrefix_succ, hocc, Option.bind_some]
    by_contra hnone
    have hspot : uParkSpot? u occ (a ⟨k, hk⟩) = none := by
      cases hq : uParkSpot? u occ (a ⟨k, hk⟩) with
      | none => rfl
      | some s => exfalso; apply hnone; simp [hq]
    have hnone_all := ((uParkSpot?_eq_none_iff u occ (a ⟨k, hk⟩)).mp hspot).resolve_left
      (by have := (isUParkingFunction_iff.mp ha).1 ⟨k, hk⟩; omega)
    let E : Finset ℕ := (Finset.Icc 1 (maxSpot u)).filter fun s ↦ occ s < spotCapacity u s
    have hE_ne : E.Nonempty := by
      by_contra hE_empty
      rw [Finset.not_nonempty_iff_eq_empty] at hE_empty
      have hfull : ∀ s ∈ Finset.Icc 1 (maxSpot u), occ s = spotCapacity u s := fun s hs ↦ by
        have hnot : ¬ occ s < spotCapacity u s := fun hlt ↦ by
          have hm : s ∈ E := Finset.mem_filter.mpr ⟨hs, hlt⟩
          rw [hE_empty] at hm
          exact Finset.notMem_empty s hm
        exact le_antisymm (uParkPrefix_le_spotCapacity hocc s) (not_lt.mp hnot)
      have hsum_occ := uParkPrefix_sum_eq hocc
      have hsum_cap := sum_spotCapacity_Icc hu_pos
      have heq_sum : ∑ s ∈ Finset.Icc 1 (maxSpot u), occ s =
          ∑ s ∈ Finset.Icc 1 (maxSpot u), spotCapacity u s := Finset.sum_congr rfl hfull
      omega
    let s₀ : ℕ := E.max' hE_ne
    have hs₀_mem : s₀ ∈ E := Finset.max'_mem E hE_ne
    have hs₀_1 : 1 ≤ s₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs₀_mem).1).1
    have hs₀_max : s₀ ≤ maxSpot u := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs₀_mem).1).2
    have hs₀_lt_cap : occ s₀ < spotCapacity u s₀ := (Finset.mem_filter.mp hs₀_mem).2
    have hgt_full : ∀ s : ℕ, s₀ < s → s ≤ maxSpot u → occ s = spotCapacity u s := by
      intro s hgt hsmax
      have hnot : ¬ occ s < spotCapacity u s := fun hlt ↦ by
        have hm : s ∈ E :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hsmax⟩, hlt⟩
        exact not_le_of_gt hgt (Finset.le_max' E s hm)
      exact le_antisymm (uParkPrefix_le_spotCapacity hocc s) (not_lt.mp hnot)
    have hs₀_lt_pref : s₀ < a ⟨k, hk⟩ := by
      by_contra hle
      exact not_le_of_gt hs₀_lt_cap (hnone_all s₀ (not_lt.mp hle) hs₀_max)
    let C : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < k ∧
      ∃ s : ℕ, s₀ < s ∧ uParkCar? u a i = some s
    have hC_card : C.card = ∑ s ∈ Finset.Ioc s₀ (maxSpot u), spotCapacity u s := by
      have hC_eq : C = (Finset.Ioc s₀ (maxSpot u)).biUnion
          (fun s ↦ Finset.univ.filter fun i : Fin n ↦ i.1 < k ∧ uParkCar? u a i = some s) := by
        ext i
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_Ioc]
        constructor
        · rintro ⟨hik, s, hs0, hci⟩
          have hpi : (uParkPrefix u a i.1 i.isLt.le).isSome :=
            uParkPrefix_isSome_mono (Nat.le_of_lt hik) hprev
          rcases Option.isSome_iff_exists.mp hpi with ⟨occ_i, hocc_i⟩
          have hci' := hci
          rw [uParkCar?_def, hocc_i, Option.bind_some] at hci'
          have hspot := (uParkSpot?_eq_some_iff u occ_i (a i) s).mp hci'
          exact ⟨s, ⟨hs0, hspot.2.2.1⟩, hik, hci⟩
        · rintro ⟨s, ⟨hs0, _⟩, hik, hci⟩
          exact ⟨hik, s, hs0, hci⟩
      rw [hC_eq, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hs' := Finset.mem_Ioc.mp hs
        rw [← uParkPrefix_apply_eq_card hocc s, hgt_full s hs'.1 hs'.2]
      · intro s₁ _ s₂ _ hne
        exact Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
          hne (Option.some.inj ((Finset.mem_filter.mp hi₁).2.2.symm.trans
            (Finset.mem_filter.mp hi₂).2.2))
    have hC_sub : C ⊆ (Finset.univ.filter fun i : Fin n ↦ s₀ < a i).erase ⟨k, hk⟩ := by
      intro i hi
      obtain ⟨hik, s, hs0, hci⟩ := (Finset.mem_filter.mp hi).2
      refine Finset.mem_erase.mpr ⟨fun hki ↦ Nat.ne_of_lt hik (congrArg Fin.val hki),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have hpi : (uParkPrefix u a i.1 i.isLt.le).isSome :=
        uParkPrefix_isSome_mono (Nat.le_of_lt hik) hprev
      rcases Option.isSome_iff_exists.mp hpi with ⟨occ_i, hocc_i⟩
      rw [uParkCar?_def, hocc_i, Option.bind_some] at hci
      have hspot := (uParkSpot?_eq_some_iff u occ_i (a i) s).mp hci
      by_contra hle
      push Not at hle
      have hcap_le_occi : spotCapacity u s₀ ≤ occ_i s₀ := hspot.2.2.2.2 s₀ hle hs0
      have hocci_le_occ : occ_i s₀ ≤ occ s₀ := by
        rw [uParkPrefix_apply_eq_card hocc_i s₀, uParkPrefix_apply_eq_card hocc s₀]
        refine Finset.card_le_card fun j hj ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact ⟨hj.1.trans hik, hj.2⟩
      omega
    have hk_mem : ⟨k, hk⟩ ∈ Finset.univ.filter fun i : Fin n ↦ s₀ < a i :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₀_lt_pref⟩
    have hlt_filter : C.card < (Finset.univ.filter fun i : Fin n ↦ s₀ < a i).card := by
      have h1 := Finset.card_le_card hC_sub
      rw [Finset.card_erase_of_mem hk_mem] at h1
      have hpos : 0 < (Finset.univ.filter fun i : Fin n ↦ s₀ < a i).card :=
        Finset.card_pos.mpr ⟨⟨k, hk⟩, hk_mem⟩
      omega
    rw [hC_card, sum_spotCapacity_Ioc] at hlt_filter
    have hcompl_a :
        (Finset.univ.filter fun i : Fin n ↦ a i ≤ s₀).card +
          (Finset.univ.filter fun i : Fin n ↦ s₀ < a i).card = n := by
      have hnot : (Finset.univ.filter fun i : Fin n ↦ s₀ < a i) =
          Finset.univ.filter fun i : Fin n ↦ ¬ a i ≤ s₀ := by ext i; simp [not_le]
      rw [hnot, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
    have hcompl_u :
        (Finset.univ.filter fun i : Fin n ↦ u i ≤ s₀).card +
          (Finset.univ.filter fun i : Fin n ↦ s₀ < u i).card = n := by
      have hnot : (Finset.univ.filter fun i : Fin n ↦ s₀ < u i) =
          Finset.univ.filter fun i : Fin n ↦ ¬ u i ≤ s₀ := by ext i; simp [not_le]
      rw [hnot, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
    have hle_a :
        (Finset.univ.filter fun i : Fin n ↦ u i ≤ s₀).card ≤
          (Finset.univ.filter fun i : Fin n ↦ a i ≤ s₀).card := by
      have hsort :
          (Finset.univ.filter fun i : Fin n ↦ a i ≤ s₀).card =
            (Finset.univ.filter fun i : Fin n ↦ (a ∘ Tuple.sort a) i ≤ s₀).card :=
        (Finset.card_equiv (Tuple.sort a) fun i ↦ by simp).symm
      rw [hsort]
      refine Finset.card_le_card fun i hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
      exact ((isUParkingFunction_iff.mp ha).2 i).trans hi
    omega

/-- **Simulation characterization of `Combinatorics.IsUParkingFunction`**: for positive monotone
`u : Fin n → ℕ`, all `n` cars succeed under sequential capacity-constrained parking if and only if
`IsUParkingFunction u a`. -/
theorem uParkPrefix_isSome_iff_isUParkingFunction {n : ℕ} {u a : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) :
    (uParkPrefix u a n le_rfl).isSome ↔ IsUParkingFunction u a := by
  classical
  constructor
  · intro hsucc
    rcases Option.isSome_iff_exists.mp hsucc with ⟨occ, hocc⟩
    have hall : ∀ i : Fin n, (uParkCar? u a i).isSome :=
      fun i ↦ (uParkPrefix_isSome_iff_forall u a le_rfl).mp hsucc i i.isLt
    let p : Fin n → ℕ := fun i ↦ (uParkCar? u a i).get (hall i)
    have hp_eq : ∀ i : Fin n, uParkCar? u a i = some (p i) := fun i ↦ (Option.some_get _).symm
    have hp_spec : ∀ i : Fin n,
        1 ≤ a i ∧ a i ≤ p i ∧ p i ≤ maxSpot u ∧ 0 < spotCapacity u (p i) := fun i ↦ by
      have hpi : (uParkPrefix u a i.1 i.isLt.le).isSome :=
        uParkPrefix_isSome_mono i.isLt.le hsucc
      rcases Option.isSome_iff_exists.mp hpi with ⟨occ_i, hocc_i⟩
      have hci := hp_eq i
      rw [uParkCar?_def, hocc_i, Option.bind_some] at hci
      have hs := (uParkSpot?_eq_some_iff u occ_i (a i) (p i)).mp hci
      exact ⟨hs.1, hs.2.1, hs.2.2.1, Nat.zero_lt_of_lt hs.2.2.2.1⟩
    have ha_pos : ∀ i : Fin n, 1 ≤ a i := fun i ↦ (hp_spec i).1
    have hp_pos : ∀ i : Fin n, 1 ≤ p i := fun i ↦ (ha_pos i).trans (hp_spec i).2.1
    have hp_card : ∀ s : ℕ, (Finset.univ.filter fun j : Fin n ↦ p j = s).card = occ s :=
      fun s ↦ by
        rw [uParkPrefix_apply_eq_card hocc s]
        congr 1; ext j; simp [hp_eq j]
    have hfull_eq : ∀ s ∈ Finset.Icc 1 (maxSpot u), occ s = spotCapacity u s := fun s hs ↦ by
      by_contra hne
      have hlt := lt_of_le_of_ne (uParkPrefix_le_spotCapacity hocc s) hne
      have hsum1 := uParkPrefix_sum_eq hocc
      have hsum2 := sum_spotCapacity_Icc hu_pos
      have hlt_sum := Finset.sum_lt_sum (fun t _ ↦ uParkPrefix_le_spotCapacity hocc t) ⟨s, hs, hlt⟩
      omega
    have hcap_eq : ∀ s : ℕ, (Finset.univ.filter fun j : Fin n ↦ p j = s).card =
        spotCapacity u s := fun s ↦ by
      rw [hp_card s]
      by_cases hs1 : 1 ≤ s
      · by_cases hsM : s ≤ maxSpot u
        · exact hfull_eq s (Finset.mem_Icc.mpr ⟨hs1, hsM⟩)
        · have hmax : maxSpot u < s := not_le.mp hsM
          have h0 : spotCapacity u s = 0 := spotCapacity_eq_zero_of_gt hmax
          have hle := uParkPrefix_le_spotCapacity hocc s
          omega
      · have hs0 : s = 0 := by omega
        subst hs0
        have h0 : spotCapacity u 0 = 0 := spotCapacity_zero hu_pos
        have hle := uParkPrefix_le_spotCapacity hocc 0
        omega
    have hp_upf : IsUParkingFunction u p :=
      isUParkingFunction_of_card_filter_eq hp_pos hu_mono hcap_eq
    exact isUParkingFunction_of_le hp_upf ha_pos (fun i ↦ (hp_spec i).2.1) (fun _ ↦ le_rfl)
  · intro ha
    exact uParkPrefix_isSome_of_isUParkingFunction hu_pos ha n le_rfl

/-- Every car of a positive monotone `u`-parking function succeeds under sequential parking. -/
theorem uParkCar?_isSome_of_isUParkingFunction {n : ℕ} {u a : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (ha : IsUParkingFunction u a) (i : Fin n) :
    (uParkCar? u a i).isSome :=
  (uParkPrefix_isSome_iff_forall u a le_rfl).mp
    ((uParkPrefix_isSome_iff_isUParkingFunction hu_pos hu_mono).mpr ha) i i.isLt

/-- The spot `s : ℕ` where car `i` parks under the sequential `u`-parking process. -/
def uParkSpotOf {n : ℕ} {u a : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (ha : IsUParkingFunction u a)
    (i : Fin n) : ℕ :=
  (uParkCar? u a i).get (uParkCar?_isSome_of_isUParkingFunction hu_pos hu_mono ha i)

/-- For a `u`-parking function `a`, `uParkCar? u a i = some (uParkSpotOf hu_pos hu_mono ha i)`. -/
theorem uParkCar?_eq_some_uParkSpotOf {n : ℕ} {u a : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (ha : IsUParkingFunction u a)
    (i : Fin n) :
    uParkCar? u a i = some (uParkSpotOf hu_pos hu_mono ha i) :=
  (Option.some_get _).symm

private lemma exists_uParkPrefix_uParkSpot?_eq_some {n : ℕ} {u a : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (ha : IsUParkingFunction u a)
    (i : Fin n) :
    ∃ occ, uParkPrefix u a i.1 i.isLt.le = some occ ∧
      uParkSpot? u occ (a i) = some (uParkSpotOf hu_pos hu_mono ha i) := by
  have hpi : (uParkPrefix u a i.1 i.isLt.le).isSome :=
    uParkPrefix_isSome_mono i.isLt.le
      ((uParkPrefix_isSome_iff_isUParkingFunction hu_pos hu_mono).mpr ha)
  rcases Option.isSome_iff_exists.mp hpi with ⟨occ, hocc⟩
  have hcar := uParkCar?_eq_some_uParkSpotOf hu_pos hu_mono ha i
  rw [uParkCar?_def, hocc, Option.bind_some] at hcar
  exact ⟨occ, hocc, hcar⟩

/-- Every car parks at or after its preferred spot: `a i ≤ uParkSpotOf hu_pos hu_mono ha i`. -/
theorem le_uParkSpotOf {n : ℕ} {u a : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (ha : IsUParkingFunction u a)
    (i : Fin n) :
    a i ≤ uParkSpotOf hu_pos hu_mono ha i := by
  obtain ⟨occ, _, hcar⟩ := exists_uParkPrefix_uParkSpot?_eq_some hu_pos hu_mono ha i
  exact ((uParkSpot?_eq_some_iff u occ (a i) _).mp hcar).2.1

/-- Every car parks in `[1, maxSpot u]`. -/
theorem uParkSpotOf_mem_Icc {n : ℕ} {u a : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (ha : IsUParkingFunction u a)
    (i : Fin n) :
    1 ≤ uParkSpotOf hu_pos hu_mono ha i ∧ uParkSpotOf hu_pos hu_mono ha i ≤ maxSpot u := by
  obtain ⟨occ, _, hcar⟩ := exists_uParkPrefix_uParkSpot?_eq_some hu_pos hu_mono ha i
  have hs := (uParkSpot?_eq_some_iff u occ (a i) _).mp hcar
  exact ⟨hs.1.trans hs.2.1, hs.2.2.1⟩

/-- The number of cars parking at each spot `s` equals `spotCapacity u s`. -/
theorem card_filter_uParkSpotOf_eq {n : ℕ} {u a : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (ha : IsUParkingFunction u a) (s : ℕ) :
    (Finset.univ.filter fun i : Fin n ↦ uParkSpotOf hu_pos hu_mono ha i = s).card =
      spotCapacity u s := by
  have hsucc := (uParkPrefix_isSome_iff_isUParkingFunction hu_pos hu_mono).mpr ha
  rcases Option.isSome_iff_exists.mp hsucc with ⟨occ, hocc⟩
  have hocce : (Finset.univ.filter fun i : Fin n ↦ uParkSpotOf hu_pos hu_mono ha i = s).card =
      occ s := by
    rw [uParkPrefix_apply_eq_card hocc s]
    congr 1; ext j; simp [uParkCar?_eq_some_uParkSpotOf hu_pos hu_mono ha j]
  rw [hocce]
  by_cases hs1 : 1 ≤ s
  · by_cases hsM : s ≤ maxSpot u
    · by_contra hne
      have hlt := lt_of_le_of_ne (uParkPrefix_le_spotCapacity hocc s) hne
      have hsum1 := uParkPrefix_sum_eq hocc
      have hsum2 := sum_spotCapacity_Icc hu_pos
      have hlt_sum := Finset.sum_lt_sum (fun t _ ↦ uParkPrefix_le_spotCapacity hocc t)
        ⟨s, Finset.mem_Icc.mpr ⟨hs1, hsM⟩, hlt⟩
      omega
    · have h0 := spotCapacity_eq_zero_of_gt (not_le.mp hsM)
      have hle := uParkPrefix_le_spotCapacity hocc s
      omega
  · have hs0 : s = 0 := by omega
    subst hs0
    have h0 := spotCapacity_zero hu_pos
    have hle := uParkPrefix_le_spotCapacity hocc 0
    omega

/-- Every spot `t` strictly between `a i` and `uParkSpotOf hu_pos hu_mono ha i` (inclusive of
`a i`) is already filled to capacity `spotCapacity u t` by earlier cars `j < i`. -/
theorem card_filter_lt_uParkSpotOf_eq {n : ℕ} {u a : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (ha : IsUParkingFunction u a)
    {i : Fin n} {t : ℕ} (hat : a i ≤ t) (htp : t < uParkSpotOf hu_pos hu_mono ha i) :
    (Finset.univ.filter fun j : Fin n ↦ j < i ∧ uParkSpotOf hu_pos hu_mono ha j = t).card =
      spotCapacity u t := by
  obtain ⟨occ, hocc, hcar⟩ := exists_uParkPrefix_uParkSpot?_eq_some hu_pos hu_mono ha i
  have hspot := (uParkSpot?_eq_some_iff u occ (a i) _).mp hcar
  have hge : spotCapacity u t ≤ occ t := hspot.2.2.2.2 t hat htp
  have hle : occ t ≤ spotCapacity u t := uParkPrefix_le_spotCapacity hocc t
  have hocce : occ t =
      (Finset.univ.filter fun j : Fin n ↦ j < i ∧ uParkSpotOf hu_pos hu_mono ha j = t).card := by
    rw [uParkPrefix_apply_eq_card hocc t]
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      uParkCar?_eq_some_uParkSpotOf hu_pos hu_mono ha j, Option.some.injEq]
    exact and_congr_left fun _ ↦ Fin.lt_def
  omega

private lemma card_filter_lt_lt_card_filter {n : ℕ} (f : Fin n → ℕ) (i : Fin n) :
    (Finset.univ.filter fun j : Fin n ↦ j < i ∧ f j = f i).card <
      (Finset.univ.filter fun j : Fin n ↦ f j = f i).card := by
  have hsub :
      insert i (Finset.univ.filter fun j : Fin n ↦ j < i ∧ f j = f i) ⊆
        Finset.univ.filter fun j : Fin n ↦ f j = f i := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx').2.2⟩
  have hnot : i ∉ Finset.univ.filter fun j : Fin n ↦ j < i ∧ f j = f i := by simp
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot] at hc
  omega

/-- Uniqueness characterization of `uParkSpotOf`: `p : Fin n → ℕ` equals
`uParkSpotOf hu_pos hu_mono ha` if and only if for every `i`, `a i ≤ p i ≤ maxSpot u`, total
counts match `spotCapacity u`, and every skipped spot `a i ≤ t < p i` is full before car `i`. -/
theorem uParkSpotOf_eq_iff {n : ℕ} {u a : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (ha : IsUParkingFunction u a)
    (p : Fin n → ℕ) :
    uParkSpotOf hu_pos hu_mono ha = p ↔
      (∀ i : Fin n, a i ≤ p i ∧ p i ≤ maxSpot u) ∧
        (∀ s : ℕ, (Finset.univ.filter fun j : Fin n ↦ p j = s).card = spotCapacity u s) ∧
        (∀ (i : Fin n) (t : ℕ), a i ≤ t → t < p i →
          (Finset.univ.filter fun j : Fin n ↦ j < i ∧ p j = t).card = spotCapacity u t) := by
  constructor
  · rintro rfl
    refine ⟨fun i ↦ ⟨le_uParkSpotOf hu_pos hu_mono ha i,
        (uParkSpotOf_mem_Icc hu_pos hu_mono ha i).2⟩,
      card_filter_uParkSpotOf_eq hu_pos hu_mono ha,
      fun i t hat htp ↦ card_filter_lt_uParkSpotOf_eq hu_pos hu_mono ha hat htp⟩
  · rintro ⟨hp_bounds, hp_cap, hp_skip⟩
    funext i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have heq_f : ∀ t : ℕ,
          (Finset.univ.filter fun j : Fin n ↦ j < i ∧ uParkSpotOf hu_pos hu_mono ha j = t) =
            Finset.univ.filter fun j : Fin n ↦ j < i ∧ p j = t := fun t ↦ by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact and_congr_right fun hji ↦ by rw [ih j hji]
      rcases lt_trichotomy (uParkSpotOf hu_pos hu_mono ha i) (p i) with hlt | heq | hgt
      · have hfull := hp_skip i _ (le_uParkSpotOf hu_pos hu_mono ha i) hlt
        have hlt_c := card_filter_lt_lt_card_filter (uParkSpotOf hu_pos hu_mono ha) i
        rw [card_filter_uParkSpotOf_eq hu_pos hu_mono ha, heq_f, hfull] at hlt_c
        exact absurd hlt_c (lt_irrefl _)
      · exact heq
      · have hfull := card_filter_lt_uParkSpotOf_eq hu_pos hu_mono ha (hp_bounds i).1 hgt
        have hlt_c := card_filter_lt_lt_card_filter p i
        rw [hp_cap, ← heq_f, hfull] at hlt_c
        exact absurd hlt_c (lt_irrefl _)

end Simulation

end Papers.arxiv_2508_13917
