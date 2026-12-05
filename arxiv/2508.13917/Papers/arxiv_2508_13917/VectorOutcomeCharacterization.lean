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

public import Papers.arxiv_2508_13917.VectorParkingProcess
public import PaperLib.Combinatorics.ParkingFunction.UnitInterval
public import Mathlib.Data.Nat.Choose.Multinomial

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Vector Parking Outcomes, Lucky Cars, and Characterization

This module defines lucky car sets `uLuckySet`, lucky `u`-parking functions `uLuckyPF`, vector
parking outcomes `uOutcome`, outcome spaces `uOutcomeSpace`, and lucky-car outcome spaces
`uOutcomeSet` from Ferreri–Harris–Martinez–Swartz (`arXiv:2508.13917`). It formalizes the repaired
Lemma 3.3 (with counterexample), Theorem 3.7 characterizing `uOutcomeSet`, the bridge to classical
`Combinatorics.parkingOutcome` and `Combinatorics.IsLuckyCar`, and the multinomial
ordered-partition counting identity.

## Main declarations

* `Papers.arxiv_2508_13917.uLuckySet`, `Papers.arxiv_2508_13917.uLuckyPF`,
  `Papers.arxiv_2508_13917.uOutcome`, `Papers.arxiv_2508_13917.uOutcomeSpace`,
  `Papers.arxiv_2508_13917.uOutcomeSet`:
  lucky car sets, `u`-parking functions with lucky set `I`, and parking outcomes.
* `Papers.arxiv_2508_13917.mem_uLuckySet_of_uParkSpotOf_eq_one`,
  `Papers.arxiv_2508_13917.erratum_lemma_3_3_counterexample`:
  repaired Lemma 3.3 and counterexample to the literal preference-1 statement.
* `Papers.arxiv_2508_13917.mem_uOutcomeSet_iff`:
  characterization of outcomes with lucky set `I` (Theorem 3.7).
* `Papers.arxiv_2508_13917.isUParkingFunction_staircase_iff`,
  `Papers.arxiv_2508_13917.uParkSpotOf_staircase_eq_parkingOutcome`,
  `Papers.arxiv_2508_13917.uLuckySet_staircase_eq_filter_isLuckyCar`:
  bridge between the classical staircase `u i = i.1 + 1` and `Combinatorics.parkingOutcome`.
* `Papers.arxiv_2508_13917.card_orderedPartitions_eq_multinomial`:
  multinomial count of ordered partitions of prescribed block sizes.

## Source correspondence

* `Article.tex` (`arXiv:2508.13917`):
  - Section 1 (`L253–288`) & Section 3 (Definition 3.1, Lemma 3.3
    `\label{lemma: if spot 1 is available}`, Definition 3.4
    `\label{def:outcome of vector parking}`, Theorem 3.7 `\label{thm:upfs characterization}`).

## Formalization Notes

* Lemma 3.3 (`Article.tex:585–587`) asserts that if
  `m_1(u) = m`, then every car with preference `1` is lucky. For `u = (1, 2)` and `a = (1, 1)`,
  car `2` prefers `1` yet parks in spot `2` (`erratum_lemma_3_3_counterexample`). The proof
  establishes—and Theorem 3.7 uses—that every car parking in spot `1` is lucky
  (`mem_uLuckySet_of_uParkSpotOf_eq_one`).
-/

public section

namespace Papers.arxiv_2508_13917

open Combinatorics

/-! ### Lucky car sets and outcome spaces -/

section LuckyAndOutcomes

/-- The lucky set `Lucky_u(a)` of cars that park in their preferred spot. -/
def uLuckySet {n : ℕ} {u a : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (ha : IsUParkingFunction u a) :
    Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ uParkSpotOf hu_pos hu_mono ha i = a i

/-- Definitional unfolding of `uLuckySet`. -/
theorem uLuckySet_def {n : ℕ} {u a : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (ha : IsUParkingFunction u a) :
    uLuckySet hu_pos hu_mono ha =
      Finset.univ.filter fun i : Fin n ↦ uParkSpotOf hu_pos hu_mono ha i = a i := by
  rfl

/-- Membership characterization for `uLuckySet`. -/
@[simp, grind =]
theorem mem_uLuckySet {n : ℕ} {u a : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (ha : IsUParkingFunction u a) (i : Fin n) :
    i ∈ uLuckySet hu_pos hu_mono ha ↔ uParkSpotOf hu_pos hu_mono ha i = a i := by
  simp [uLuckySet_def]

/-- The finset `LuckyPF_u(I)` of `u`-parking functions having exact lucky car set `I`. -/
def uLuckyPF {n : ℕ} (u : Fin n → ℕ)
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (I : Finset (Fin n)) :
    Finset (Fin n → ℕ) :=
  (uParkingFunctions u).filter fun a ↦
    if ha : IsUParkingFunction u a then uLuckySet hu_pos hu_mono ha = I else False

/-- Definitional unfolding of `uLuckyPF`. -/
theorem uLuckyPF_def {n : ℕ} (u : Fin n → ℕ)
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (I : Finset (Fin n)) :
    uLuckyPF u hu_pos hu_mono I =
      (uParkingFunctions u).filter fun a ↦
        if ha : IsUParkingFunction u a then uLuckySet hu_pos hu_mono ha = I else False := by
  rfl

/-- Membership characterization for `uLuckyPF`. -/
@[simp, grind =]
theorem mem_uLuckyPF {n : ℕ} {u : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (I : Finset (Fin n)) (a : Fin n → ℕ) :
    a ∈ uLuckyPF u hu_pos hu_mono I ↔
      ∃ ha : IsUParkingFunction u a, uLuckySet hu_pos hu_mono ha = I := by
  rw [uLuckyPF_def, Finset.mem_filter, mem_uParkingFunctions]
  constructor
  · rintro ⟨ha, hcond⟩
    simp only [ha, ↓reduceDIte] at hcond
    exact ⟨ha, hcond⟩
  · rintro ⟨ha, hI⟩
    exact ⟨ha, by simp [ha, hI]⟩

/-- Every element of `uLuckyPF u hu_pos hu_mono I` belongs to `uParkingFunctions u`. -/
theorem uLuckyPF_subset_uParkingFunctions {n : ℕ} (u : Fin n → ℕ)
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (I : Finset (Fin n)) :
    uLuckyPF u hu_pos hu_mono I ⊆ uParkingFunctions u :=
  Finset.filter_subset _ _

/-- The parking outcome `O_u(a) : Fin (maxSpot u) → Finset (Fin n)`, where coordinate
`s : Fin (maxSpot u)` holds the set of cars parked in `1`-indexed spot `s.1 + 1` (so `∅` marks
an unavailable spot `X`). -/
def uOutcome {n : ℕ} {u a : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (ha : IsUParkingFunction u a) :
    Fin (maxSpot u) → Finset (Fin n) :=
  fun s ↦ Finset.univ.filter fun i : Fin n ↦ uParkSpotOf hu_pos hu_mono ha i = s.1 + 1

/-- Definitional unfolding of `uOutcome`. -/
theorem uOutcome_def {n : ℕ} {u a : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (ha : IsUParkingFunction u a) :
    uOutcome hu_pos hu_mono ha =
      fun s ↦ Finset.univ.filter fun i : Fin n ↦ uParkSpotOf hu_pos hu_mono ha i = s.1 + 1 := by
  rfl

/-- Membership characterization for `uOutcome`. -/
@[simp, grind =]
theorem mem_uOutcome {n : ℕ} {u a : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (ha : IsUParkingFunction u a)
    (s : Fin (maxSpot u)) (i : Fin n) :
    i ∈ uOutcome hu_pos hu_mono ha s ↔ uParkSpotOf hu_pos hu_mono ha i = s.1 + 1 := by
  simp [uOutcome_def]

/-- Each block `uOutcome hu_pos hu_mono ha s` has cardinality `spotCapacity u (s.1 + 1)`. -/
theorem card_uOutcome {n : ℕ} {u a : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (ha : IsUParkingFunction u a)
    (s : Fin (maxSpot u)) :
    (uOutcome hu_pos hu_mono ha s).card = spotCapacity u (s.1 + 1) := by
  rw [uOutcome_def, card_filter_uParkSpotOf_eq hu_pos hu_mono ha (s.1 + 1)]

/-- Every car `i : Fin n` belongs to a unique block of `uOutcome hu_pos hu_mono ha`. -/
theorem existsUnique_mem_uOutcome {n : ℕ} {u a : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (ha : IsUParkingFunction u a)
    (i : Fin n) :
    ∃! s : Fin (maxSpot u), i ∈ uOutcome hu_pos hu_mono ha s := by
  have hmem := uParkSpotOf_mem_Icc hu_pos hu_mono ha i
  refine ⟨⟨uParkSpotOf hu_pos hu_mono ha i - 1, by omega⟩, ?_, ?_⟩
  · dsimp only; rw [mem_uOutcome]; exact (Nat.sub_add_cancel hmem.1).symm
  · intro s hs
    rw [mem_uOutcome] at hs
    ext
    dsimp only
    omega

/-- The set `O_u` of all possible outcomes of `u`-parking functions. -/
def uOutcomeSpace {n : ℕ} (u : Fin n → ℕ)
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) :
    Finset (Fin (maxSpot u) → Finset (Fin n)) :=
  (uParkingFunctions u).attach.image fun a ↦
    uOutcome hu_pos hu_mono (mem_uParkingFunctions.mp a.2)

/-- Definitional unfolding of `uOutcomeSpace`. -/
theorem uOutcomeSpace_def {n : ℕ} (u : Fin n → ℕ)
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) :
    uOutcomeSpace u hu_pos hu_mono =
      (uParkingFunctions u).attach.image fun a ↦
        uOutcome hu_pos hu_mono (mem_uParkingFunctions.mp a.2) := by
  rfl

/-- Membership in `uOutcomeSpace u` holds iff `B = uOutcome ha` for some
`ha : IsUParkingFunction u a`. -/
theorem mem_uOutcomeSpace {n : ℕ} {u : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (B : Fin (maxSpot u) → Finset (Fin n)) :
    B ∈ uOutcomeSpace u hu_pos hu_mono ↔
      ∃ (a : Fin n → ℕ) (ha : IsUParkingFunction u a), uOutcome hu_pos hu_mono ha = B := by
  rw [uOutcomeSpace_def, Finset.mem_image]
  constructor
  · rintro ⟨a, _, rfl⟩
    exact ⟨a.1, mem_uParkingFunctions.mp a.2, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, mem_uParkingFunctions.mpr ha⟩, Finset.mem_attach _ _, rfl⟩

/-- `uOutcomeSpace` consists precisely of all partitions `B : Fin (maxSpot u) → Finset (Fin n)` of
`Fin n` into blocks of sizes `spotCapacity u (s.1 + 1)`. -/
theorem mem_uOutcomeSpace_iff {n : ℕ} {u : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (B : Fin (maxSpot u) → Finset (Fin n)) :
    B ∈ uOutcomeSpace u hu_pos hu_mono ↔
      (∀ s : Fin (maxSpot u), (B s).card = spotCapacity u (s.1 + 1)) ∧
        (∀ i : Fin n, ∃! s : Fin (maxSpot u), i ∈ B s) := by
  rw [mem_uOutcomeSpace]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨card_uOutcome hu_pos hu_mono ha, existsUnique_mem_uOutcome hu_pos hu_mono ha⟩
  · rintro ⟨hcard, huniq⟩
    classical
    let a : Fin n → ℕ := fun i ↦ (Classical.choose (huniq i)).1 + 1
    have ha_mem : ∀ i : Fin n, i ∈ B (Classical.choose (huniq i)) :=
      fun i ↦ (Classical.choose_spec (huniq i)).1
    have ha_eq : ∀ i s, i ∈ B s ↔ s.1 + 1 = a i := fun i s ↦ by
      constructor
      · intro his
        have hs := (Classical.choose_spec (huniq i)).2 s his
        rw [hs]
      · intro hs
        have heq : s = Classical.choose (huniq i) := Fin.ext (by dsimp only [a] at hs; omega)
        rw [heq]; exact ha_mem i
    have ha_pos : ∀ i : Fin n, 1 ≤ a i := fun _ ↦ Nat.le_add_left 1 _
    have ha_cap : ∀ s : ℕ, (Finset.univ.filter fun j : Fin n ↦ a j = s).card =
        spotCapacity u s := fun s ↦ by
      by_cases hs1 : 1 ≤ s
      · by_cases hsM : s ≤ maxSpot u
        · let sf : Fin (maxSpot u) := ⟨s - 1, by omega⟩
          have hflt : (Finset.univ.filter fun j : Fin n ↦ a j = s) = B sf := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ha_eq j sf, sf]
            omega
          rw [hflt, hcard sf]; congr 1; dsimp only [sf]; omega
        · have h0 : spotCapacity u s = 0 := spotCapacity_eq_zero_of_gt (not_le.mp hsM)
          rw [h0, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j _
          have hlt := (Classical.choose (huniq j)).2
          dsimp only [a]; omega
      · have hs0 : s = 0 := by omega
        subst hs0; rw [spotCapacity_zero hu_pos, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _; have := ha_pos j; omega
    have ha_upf : IsUParkingFunction u a :=
      isUParkingFunction_of_card_filter_eq ha_pos hu_mono ha_cap
    have ha_spot : uParkSpotOf hu_pos hu_mono ha_upf = a := by
      rw [uParkSpotOf_eq_iff hu_pos hu_mono ha_upf a]
      refine ⟨fun i ↦ ⟨le_rfl, ?_⟩, ha_cap, fun i t hat htp ↦ absurd hat (not_le_of_gt htp)⟩
      have := (Classical.choose (huniq i)).2
      dsimp only [a]; omega
    refine ⟨a, ha_upf, ?_⟩
    funext s
    ext i
    rw [mem_uOutcome, ha_spot, ha_eq i s, eq_comm]

/-- The finset `O_u(I)` of outcomes of `u`-parking functions having exact lucky set `I`. -/
def uOutcomeSet {n : ℕ} (u : Fin n → ℕ)
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (I : Finset (Fin n)) :
    Finset (Fin (maxSpot u) → Finset (Fin n)) :=
  (uLuckyPF u hu_pos hu_mono I).attach.image fun a ↦
    uOutcome hu_pos hu_mono (mem_uParkingFunctions.mp (uLuckyPF_subset_uParkingFunctions u hu_pos
      hu_mono I a.2))

/-- Definitional unfolding of `uOutcomeSet`. -/
theorem uOutcomeSet_def {n : ℕ} (u : Fin n → ℕ)
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (I : Finset (Fin n)) :
    uOutcomeSet u hu_pos hu_mono I =
      (uLuckyPF u hu_pos hu_mono I).attach.image fun a ↦
        uOutcome hu_pos hu_mono (mem_uParkingFunctions.mp (uLuckyPF_subset_uParkingFunctions u
          hu_pos hu_mono I a.2)) := by
  rfl

/-- Membership characterization for `uOutcomeSet u hu_pos hu_mono I`. -/
@[simp, grind =]
theorem mem_uOutcomeSet {n : ℕ} {u : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (I : Finset (Fin n))
    (B : Fin (maxSpot u) → Finset (Fin n)) :
    B ∈ uOutcomeSet u hu_pos hu_mono I ↔
      ∃ (a : Fin n → ℕ) (ha : IsUParkingFunction u a),
        uLuckySet hu_pos hu_mono ha = I ∧ uOutcome hu_pos hu_mono ha = B := by
  rw [uOutcomeSet_def, Finset.mem_image]
  constructor
  · rintro ⟨a, _, rfl⟩
    have ha_lpf := (mem_uLuckyPF hu_pos hu_mono I a.1).mp a.2
    obtain ⟨ha, hI⟩ := ha_lpf
    refine ⟨a.1,
      mem_uParkingFunctions.mp (uLuckyPF_subset_uParkingFunctions u hu_pos hu_mono I a.2),
      ?_, rfl⟩
    exact hI
  · rintro ⟨a, ha, hI, rfl⟩
    have ha_mem : a ∈ uLuckyPF u hu_pos hu_mono I :=
      (mem_uLuckyPF hu_pos hu_mono I a).mpr ⟨ha, hI⟩
    exact ⟨⟨a, ha_mem⟩, Finset.mem_attach _ _, rfl⟩

/-- Every car that parks in spot `1` belongs to `uLuckySet`. -/
theorem mem_uLuckySet_of_uParkSpotOf_eq_one {n : ℕ} {u a : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (ha : IsUParkingFunction u a)
    {i : Fin n} (hspot : uParkSpotOf hu_pos hu_mono ha i = 1) :
    i ∈ uLuckySet hu_pos hu_mono ha := by
  rw [mem_uLuckySet, hspot]
  have h1 : 1 ≤ a i := (isUParkingFunction_iff.mp ha).1 i
  have hle : a i ≤ uParkSpotOf hu_pos hu_mono ha i := le_uParkSpotOf hu_pos hu_mono ha i
  omega

/-- Counterexample showing preference `1` alone does not force luckiness: for `u = ![1, 2]` and
`a = ![1, 1]`, spot `1` has capacity `1` and car `1` (0-indexed; car `2` in 1-indexed notation)
has preference `1`, yet car `1` parks in spot `2` and is not lucky. -/
theorem erratum_lemma_3_3_counterexample :
    ∃ (u a : Fin 2 → ℕ) (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u)
      (ha : IsUParkingFunction u a),
      spotCapacity u 1 = 1 ∧ a 1 = 1 ∧ 1 ∉ uLuckySet hu_pos hu_mono ha := by
  have hcap : ∀ s : ℕ, (Finset.univ.filter fun j : Fin 2 ↦ (![1, 2] : Fin 2 → ℕ) j = s).card =
      spotCapacity ![1, 2] s := fun s ↦ by rw [spotCapacity_def]
  have h1 : spotCapacity ![1, 2] 1 = 1 := by rw [spotCapacity_def]; decide
  have hpos : ∀ i : Fin 2, 1 ≤ (![1, 2] : Fin 2 → ℕ) i := fun i ↦ by fin_cases i <;> decide
  have hmono : Monotone (![1, 2] : Fin 2 → ℕ) :=
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all
  have ha : IsUParkingFunction ![1, 2] ![1, 1] := by
    rw [isUParkingFunction_of_monotone_iff (fun i j _ ↦ by fin_cases i <;> fin_cases j <;> simp)]
    exact ⟨fun i ↦ by fin_cases i <;> decide, fun i ↦ by fin_cases i <;> decide⟩
  have hspot : uParkSpotOf hpos hmono ha = ![1, 2] := by
    rw [uParkSpotOf_eq_iff hpos hmono ha]
    refine ⟨fun i ↦ ⟨by fin_cases i <;> decide, ?_⟩, hcap, fun i t hat htp ↦ ?_⟩
    · rw [maxSpot_def]; fin_cases i <;> decide
    · fin_cases i
      · simp at hat htp; omega
      · simp at hat htp
        have ht1 : t = 1 := by omega
        subst ht1
        rw [h1]; decide
  refine ⟨![1, 2], ![1, 1], hpos, hmono, ha, h1, rfl, ?_⟩
  rw [mem_uLuckySet, hspot]
  decide

/-- Given `0 < n`, `B ∈ uOutcomeSpace u hu_pos hu_mono` belongs to `uOutcomeSet u hu_pos hu_mono I`
if and only if every car in spot `1` (`B 0`) belongs to `I`, and whenever `b₁ ∈ B i` and
`b₂ ∈ B (i + 1)` satisfy `b₂ < b₁`, we have `b₂ ∈ I`. -/
theorem mem_uOutcomeSet_iff {n : ℕ} (hn : 0 < n) {u : Fin n → ℕ}
    (hu_pos : ∀ i, 1 ≤ u i) (hu_mono : Monotone u) (I : Finset (Fin n))
    (B : Fin (maxSpot u) → Finset (Fin n)) :
    B ∈ uOutcomeSet u hu_pos hu_mono I ↔
      B ∈ uOutcomeSpace u hu_pos hu_mono ∧
        (∀ b ∈ B ⟨0, one_le_maxSpot hn hu_pos⟩, b ∈ I) ∧
        (∀ (i : ℕ) (hi : i + 1 < maxSpot u),
          ∀ b₁ ∈ B ⟨i, Nat.lt_of_succ_lt hi⟩, ∀ b₂ ∈ B ⟨i + 1, hi⟩, b₂ < b₁ → b₂ ∈ I) := by
  have hM : 0 < maxSpot u := one_le_maxSpot hn hu_pos
  constructor
  · intro hB
    obtain ⟨a, ha, rfl, rfl⟩ := (mem_uOutcomeSet hu_pos hu_mono I B).mp hB
    refine ⟨(mem_uOutcomeSpace hu_pos hu_mono _).mpr ⟨a, ha, rfl⟩, fun b hb ↦ ?_,
      fun i hi b₁ hb₁ b₂ hb₂ hlt ↦ ?_⟩
    · rw [mem_uOutcome] at hb
      exact mem_uLuckySet_of_uParkSpotOf_eq_one hu_pos hu_mono ha hb
    · rw [mem_uOutcome] at hb₁ hb₂
      change uParkSpotOf hu_pos hu_mono ha b₁ = i + 1 at hb₁
      change uParkSpotOf hu_pos hu_mono ha b₂ = (i + 1) + 1 at hb₂
      rw [mem_uLuckySet]
      by_contra hne
      have hat : a b₂ ≤ i + 1 := by
        have := le_uParkSpotOf hu_pos hu_mono ha b₂
        omega
      have hfull := card_filter_lt_uParkSpotOf_eq hu_pos hu_mono ha hat (by omega : i + 1 < _)
      have hlt_sub :
          insert b₁ (Finset.univ.filter fun j : Fin n ↦
              j < b₂ ∧ uParkSpotOf hu_pos hu_mono ha j = i + 1) ⊆
            Finset.univ.filter fun j : Fin n ↦ uParkSpotOf hu_pos hu_mono ha j = i + 1 := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb₁⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx').2.2⟩
      have hnot : b₁ ∉ Finset.univ.filter fun j : Fin n ↦
          j < b₂ ∧ uParkSpotOf hu_pos hu_mono ha j = i + 1 := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
        intro h12 _; exact not_lt_of_gt hlt h12
      have hcard := Finset.card_le_card hlt_sub
      rw [Finset.card_insert_of_notMem hnot, hfull,
        card_filter_uParkSpotOf_eq hu_pos hu_mono ha (i + 1)] at hcard
      omega
  · rintro ⟨hBspace, h1, h2⟩
    obtain ⟨hBcap, hBuniq⟩ := (mem_uOutcomeSpace_iff hu_pos hu_mono B).mp hBspace
    classical
    let spot : Fin n → Fin (maxSpot u) := fun c ↦ Classical.choose (hBuniq c)
    have hspot_mem : ∀ c : Fin n, c ∈ B (spot c) := fun c ↦ (Classical.choose_spec (hBuniq c)).1
    have hspot_eq : ∀ c s, c ∈ B s ↔ spot c = s := fun c s ↦
      ⟨fun hcs ↦ ((Classical.choose_spec (hBuniq c)).2 s hcs).symm, fun h ↦ h ▸ hspot_mem c⟩
    let a : Fin n → ℕ := fun c ↦ if c ∈ I then (spot c).1 + 1 else (spot c).1
    have ha_pos : ∀ c : Fin n, 1 ≤ a c := fun c ↦ by
      dsimp only [a]
      split_ifs with hcI
      · exact Nat.le_add_left 1 _
      · by_cases h0 : (spot c).1 = 0
        · exfalso
          have hcb : c ∈ B ⟨0, hM⟩ := (hspot_eq c ⟨0, hM⟩).mpr (Fin.ext h0)
          exact hcI (h1 c hcb)
        · omega
    have ha_le : ∀ c : Fin n, a c ≤ (spot c).1 + 1 := fun c ↦ by
      dsimp only [a]; split_ifs <;> omega
    have ha_cap : ∀ s : ℕ, (Finset.univ.filter fun c : Fin n ↦ (spot c).1 + 1 = s).card =
        spotCapacity u s := fun s ↦ by
      by_cases hs1 : 1 ≤ s
      · by_cases hsM : s ≤ maxSpot u
        · let sf : Fin (maxSpot u) := ⟨s - 1, by omega⟩
          have hflt : (Finset.univ.filter fun c : Fin n ↦ (spot c).1 + 1 = s) = B sf := by
            ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hspot_eq c sf, sf]
            rw [Fin.ext_iff]; dsimp only; omega
          rw [hflt, hBcap sf]; congr 1; dsimp only [sf]; omega
        · rw [spotCapacity_eq_zero_of_gt (not_le.mp hsM), Finset.card_eq_zero,
            Finset.filter_eq_empty_iff]
          intro c _
          have := (spot c).2
          omega
      · have hs0 : s = 0 := by omega
        subst hs0; rw [spotCapacity_zero hu_pos, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro c _; omega
    have hspot_upf : IsUParkingFunction u (fun c ↦ (spot c).1 + 1) :=
      isUParkingFunction_of_card_filter_eq (fun _ ↦ Nat.le_add_left 1 _) hu_mono ha_cap
    have ha_upf : IsUParkingFunction u a :=
      isUParkingFunction_of_le hspot_upf ha_pos ha_le (fun _ ↦ le_rfl)
    have hp_eq : uParkSpotOf hu_pos hu_mono ha_upf = fun c ↦ (spot c).1 + 1 := by
      rw [uParkSpotOf_eq_iff hu_pos hu_mono ha_upf]
      refine ⟨fun c ↦ ⟨ha_le c, (spot c).2⟩, ha_cap, fun c t hat htp ↦ ?_⟩
      by_cases hcI : c ∈ I
      · simp only [a, hcI, ↓reduceIte] at hat; omega
      · have hc0 : (spot c).1 ≠ 0 := by
          intro h0
          exact hcI (h1 c ((hspot_eq c ⟨0, hM⟩).mpr (Fin.ext h0)))
        simp only [a, hcI, ↓reduceIte] at hat
        have ht_eq : t = (spot c).1 := by omega
        subst ht_eq
        let prev : Fin (maxSpot u) := ⟨(spot c).1 - 1, by omega⟩
        have hlt_max : (spot c).1 - 1 + 1 < maxSpot u := by
          have := (spot c).2; omega
        have hflt :
            (Finset.univ.filter fun j : Fin n ↦ j < c ∧ (spot j).1 + 1 = (spot c).1) = B prev := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hspot_eq j prev, Fin.ext_iff]
          constructor
          · rintro ⟨_, hj⟩; dsimp only [prev]; omega
          · intro hj
            refine ⟨?_, by dsimp only [prev] at hj; omega⟩
            by_contra hge
            push Not at hge
            rcases eq_or_lt_of_le hge with rfl | hlt
            · dsimp only [prev] at hj; omega
            · have hj_prev : j ∈ B ⟨(spot c).1 - 1, Nat.lt_of_succ_lt hlt_max⟩ :=
                (hspot_eq j _).mpr (Fin.ext hj)
              have hc_curr : c ∈ B ⟨(spot c).1 - 1 + 1, hlt_max⟩ :=
                (hspot_eq c _).mpr (Fin.ext (by dsimp only; omega))
              exact hcI (h2 ((spot c).1 - 1) hlt_max j hj_prev c hc_curr hlt)
        rw [hflt, hBcap prev]
        congr 1; dsimp only [prev]; omega
    rw [mem_uOutcomeSet]
    refine ⟨a, ha_upf, ?_, ?_⟩
    · ext c
      rw [mem_uLuckySet, hp_eq]
      dsimp only [a]
      split_ifs with hcI <;> simp [hcI]
    · funext s
      ext c
      rw [mem_uOutcome, hp_eq, hspot_eq c s, Fin.ext_iff]
      exact Nat.add_right_cancel_iff

end LuckyAndOutcomes

/-! ### Classical staircase bridge and ordered-partition multinomial count -/

section BridgesAndCounting

/-- A tuple `fun k : Fin n ↦ (x k).1 + 1` is a `(fun k ↦ k.1 + 1)`-parking function if and only
if `x : Fin n → Fin n` is a classical parking function. -/
theorem isUParkingFunction_staircase_iff {n : ℕ} (x : Fin n → Fin n) :
    IsUParkingFunction (fun k : Fin n ↦ k.1 + 1) (fun k : Fin n ↦ (x k).1 + 1) ↔
      IsParkingFunction x := by
  constructor
  · intro ha
    let y : uParkingFunctions (fun k : Fin n ↦ k.1 + 1) := ⟨_, mem_uParkingFunctions.mpr ha⟩
    have hy : (fun k : Fin n ↦ ((uParkingStaircaseEquiv n y : Fin n → Fin n) k : Fin n)) = x := by
      funext k
      ext
      have h := uParkingStaircaseEquiv_apply y k
      change ((uParkingStaircaseEquiv n y : Fin n → Fin n) k : ℕ) = (x k).1 + 1 - 1 at h
      omega
    rw [← hy]
    exact mem_parkingFunctions.mp (uParkingStaircaseEquiv n y).2
  · intro hx
    let y : parkingFunctions n := ⟨x, mem_parkingFunctions.mpr hx⟩
    have hy : ((uParkingStaircaseEquiv n).symm y : Fin n → ℕ) = fun k ↦ (x k).1 + 1 := by
      funext k
      exact uParkingStaircaseEquiv_symm_apply y k
    rw [← hy]
    exact mem_uParkingFunctions.mp ((uParkingStaircaseEquiv n).symm y).2

/-- For the classical staircase `u i = i.1 + 1`, `uParkSpotOf` matches
`Combinatorics.parkingOutcome` shifted by `1`. -/
theorem uParkSpotOf_staircase_eq_parkingOutcome {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) (i : Fin n) :
    uParkSpotOf (fun k : Fin n ↦ Nat.le_add_left 1 k.1)
      (fun ⦃_ _⦄ hcd ↦ Nat.add_le_add_right (Fin.le_def.mp hcd) 1)
      ((isUParkingFunction_staircase_iff x).mpr hx) i = (parkingOutcome hx i).1 + 1 := by
  let u : Fin n → ℕ := fun k ↦ k.1 + 1
  let a : Fin n → ℕ := fun k ↦ (x k).1 + 1
  have hu_pos : ∀ k, 1 ≤ u k := fun k ↦ Nat.le_add_left 1 k.1
  have hu_mono : Monotone u := fun _ _ hcd ↦ Nat.add_le_add_right (Fin.le_def.mp hcd) 1
  have ha : IsUParkingFunction u a := (isUParkingFunction_staircase_iff x).mpr hx
  have hmax : maxSpot u = n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [maxSpot_def]
    · rw [maxSpot_eq_last hn hu_mono]
      dsimp only [u]; omega
  have hcap : ∀ s : ℕ, spotCapacity u s = if 1 ≤ s ∧ s ≤ n then 1 else 0 := fun s ↦ by
    rw [spotCapacity_def]
    split_ifs with hs
    · rw [Finset.card_eq_one]
      refine ⟨⟨s - 1, by omega⟩, ?_⟩
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff, u]
      omega
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k _; dsimp only [u]; have hk : (k : ℕ) < n := k.isLt; omega
  have heq : uParkSpotOf hu_pos hu_mono ha = fun k ↦ (parkingOutcome hx k).1 + 1 := by
    rw [uParkSpotOf_eq_iff hu_pos hu_mono ha]
    refine ⟨fun k ↦ ⟨Nat.add_le_add_right (Fin.le_def.mp (le_parkingOutcome hx k)) 1,
        by rw [hmax]; exact (parkingOutcome hx k).2⟩, fun s ↦ ?_, fun k t hat htp ↦ ?_⟩
    · rw [hcap s]
      split_ifs with hs
      · rw [Finset.card_eq_one]
        let t : Fin n := ⟨s - 1, by omega⟩
        refine ⟨(parkingOutcome hx).symm t, ?_⟩
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        rw [eq_comm, Equiv.eq_symm_apply, Fin.ext_iff]
        dsimp only [t]; omega
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _; have := (parkingOutcome hx j).2; omega
    · have ht1 : 1 ≤ t := (Nat.le_add_left 1 _).trans hat
      have htn : t ≤ n := (lt_of_lt_of_le htp (parkingOutcome hx k).2).le
      have hcap1 : spotCapacity u t = 1 := by rw [hcap t]; simp [ht1, htn]
      rw [hcap1, Finset.card_eq_one]
      let tf : Fin n := ⟨t - 1, by omega⟩
      have hsymm := parkingOutcome_symm_lt_of_lt hx (i := k) (s := tf)
        (Fin.le_def.mpr (by dsimp only [a, tf] at hat ⊢; omega))
        (Fin.lt_def.mpr (by dsimp only [tf] at htp ⊢; omega))
      refine ⟨(parkingOutcome hx).symm tf, ?_⟩
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hj⟩
        apply (parkingOutcome hx).injective
        ext; rw [Equiv.apply_symm_apply]; dsimp only [tf]; omega
      · rintro rfl
        refine ⟨hsymm, ?_⟩
        rw [Equiv.apply_symm_apply]; dsimp only [tf]; omega
  exact congrFun heq i

/-- Under the staircase `u i = i.1 + 1`, `uLuckySet` coincides with `{i | IsLuckyCar hx i}`. -/
theorem uLuckySet_staircase_eq_filter_isLuckyCar {n : ℕ} {x : Fin n → Fin n}
    (hx : IsParkingFunction x) :
    uLuckySet (fun k : Fin n ↦ Nat.le_add_left 1 k.1)
      (fun ⦃_ _⦄ hcd ↦ Nat.add_le_add_right (Fin.le_def.mp hcd) 1)
      ((isUParkingFunction_staircase_iff x).mpr hx) =
      Finset.univ.filter (IsLuckyCar hx) := by
  ext i
  have hmem := mem_uLuckySet (fun k : Fin n ↦ Nat.le_add_left 1 k.1)
    (fun ⦃_ _⦄ hcd ↦ Nat.add_le_add_right (Fin.le_def.mp hcd) 1)
    ((isUParkingFunction_staircase_iff x).mpr hx) i
  rw [hmem, Finset.mem_filter, and_iff_right (Finset.mem_univ _),
    isLuckyCar_iff_parkingOutcome_eq, uParkSpotOf_staircase_eq_parkingOutcome hx i]
  change (parkingOutcome hx i).1 + 1 = (x i).1 + 1 ↔ parkingOutcome hx i = x i
  rw [Fin.ext_iff]
  exact Nat.add_right_cancel_iff

/-- The number of ordered partitions `B : Fin k → Finset α` of a finset `S : Finset α`
with block sizes `d : Fin k → ℕ` summing to `S.card` equals `Nat.multinomial Finset.univ d`. -/
theorem card_orderedPartitions_eq_multinomial {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ (k : ℕ) (S : Finset α) (d : Fin k → ℕ), (∑ i : Fin k, d i = S.card) →
      (Finset.univ.filter fun B : Fin k → Finset α ↦
        (∀ i : Fin k, (B i).card = d i) ∧
        (∀ i j : Fin k, i ≠ j → Disjoint (B i) (B j)) ∧
        (Finset.univ.biUnion B = S)).card = Nat.multinomial Finset.univ d
  | 0, S, d, hsum => by
    have hS0 : S.card = 0 := by simpa using hsum.symm
    have hS : S = ∅ := Finset.card_eq_zero.mp hS0
    subst hS
    have hfilt :
        (Finset.univ.filter fun B : Fin 0 → Finset α ↦
          (∀ i : Fin 0, (B i).card = d i) ∧
          (∀ i j : Fin 0, i ≠ j → Disjoint (B i) (B j)) ∧
          (Finset.univ.biUnion B = (∅ : Finset α))) = Finset.univ := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, by simp⟩
    rw [hfilt, Finset.card_univ, Fintype.card_unique, Finset.univ_eq_empty, Nat.multinomial_empty]
  | k + 1, S, d, hsum => by
    classical
    let P := Finset.univ.filter fun B : Fin (k + 1) → Finset α ↦
      (∀ i : Fin (k + 1), (B i).card = d i) ∧
      (∀ i j : Fin (k + 1), i ≠ j → Disjoint (B i) (B j)) ∧
      (Finset.univ.biUnion B = S)
    have hmap : ∀ B ∈ P, B 0 ∈ S.powersetCard (d 0) := fun B hB ↦ by
      obtain ⟨hc, _, hbi⟩ := (Finset.mem_filter.mp hB).2
      refine Finset.mem_powersetCard.mpr ⟨?_, hc 0⟩
      rw [← hbi]
      exact Finset.subset_biUnion_of_mem B (Finset.mem_univ 0)
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    have hfib : ∀ A ∈ S.powersetCard (d 0),
        (P.filter fun B ↦ B 0 = A).card = Nat.multinomial Finset.univ (d ∘ Fin.succ) :=
      fun A hA ↦ by
        obtain ⟨hAS, hAc⟩ := Finset.mem_powersetCard.mp hA
        have hsum' : ∑ j : Fin k, d j.succ = (S \ A).card := by
          rw [Fin.sum_univ_succ] at hsum
          rw [Finset.card_sdiff_of_subset hAS, hAc]
          omega
        rw [← card_orderedPartitions_eq_multinomial k (S \ A) (d ∘ Fin.succ) hsum']
        refine Finset.card_bij (fun B _ j ↦ B j.succ) (fun B hB ↦ ?_)
          (fun B₁ hB₁ B₂ hB₂ heq ↦ ?_) (fun B' hB' ↦ ?_)
        · obtain ⟨hBP, hB0⟩ := Finset.mem_filter.mp hB
          obtain ⟨hc, hdisj, hbi⟩ := (Finset.mem_filter.mp hBP).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ hc j.succ,
            fun i j hij ↦ hdisj i.succ j.succ (fun h ↦ hij (Fin.succ_inj.mp h)), ?_⟩
          ext x
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff]
          constructor
          · rintro ⟨j, hxj⟩
            refine ⟨hbi ▸ Finset.mem_biUnion.mpr ⟨j.succ, Finset.mem_univ _, hxj⟩, fun hxA ↦ ?_⟩
            rw [← hB0] at hxA
            exact Finset.disjoint_left.mp (hdisj 0 j.succ (Fin.succ_ne_zero j).symm) hxA hxj
          · rintro ⟨hxS, hxA⟩
            rw [← hbi, Finset.mem_biUnion] at hxS
            rcases hxS with ⟨i, _, hxi⟩
            refine Fin.cases (fun h ↦ absurd (hB0 ▸ h) hxA) (fun j h ↦ ⟨j, h⟩) i hxi
        · obtain ⟨_, hB₁0⟩ := Finset.mem_filter.mp hB₁
          obtain ⟨_, hB₂0⟩ := Finset.mem_filter.mp hB₂
          funext i
          exact Fin.cases (hB₁0.trans hB₂0.symm) (fun j ↦ congrFun heq j) i
        · obtain ⟨hc', hdisj', hbi'⟩ := (Finset.mem_filter.mp hB').2
          refine ⟨Fin.cons A B', Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Fin.cases hAc hc', ?_, ?_⟩, rfl⟩, funext fun j ↦ rfl⟩
          · intro i j hij
            rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
              rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
            · exact absurd rfl hij
            · simp only [Fin.cons_zero, Fin.cons_succ, Finset.disjoint_left]
              intro x hxA hxB
              have hxSA : x ∈ S \ A := hbi' ▸ Finset.mem_biUnion.mpr ⟨j', Finset.mem_univ _, hxB⟩
              exact (Finset.mem_sdiff.mp hxSA).2 hxA
            · simp only [Fin.cons_succ, Fin.cons_zero, Finset.disjoint_right]
              intro x hxA hxB
              have hxSA : x ∈ S \ A := hbi' ▸ Finset.mem_biUnion.mpr ⟨i', Finset.mem_univ _, hxB⟩
              exact (Finset.mem_sdiff.mp hxSA).2 hxA
            · exact hdisj' i' j' (fun h ↦ hij (congrArg Fin.succ h))
          · ext x
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨i, hxi⟩
              refine Fin.cases (fun h ↦ hAS h) (fun j h ↦ ?_) i hxi
              have hxSA : x ∈ S \ A :=
                hbi' ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, h⟩
              exact (Finset.mem_sdiff.mp hxSA).1
            · intro hxS
              by_cases hxA : x ∈ A
              · exact ⟨0, hxA⟩
              · have hxSA : x ∈ S \ A := Finset.mem_sdiff.mpr ⟨hxS, hxA⟩
                rw [← hbi', Finset.mem_biUnion] at hxSA
                rcases hxSA with ⟨j, _, hxj⟩
                exact ⟨j.succ, hxj⟩
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_powersetCard, smul_eq_mul,
      ← hsum, Fin.sum_univ_succ]
    have hmul : Nat.multinomial (Finset.univ : Finset (Fin (k + 1))) d =
        (d 0 + ∑ i : Fin k, d i.succ).choose (d 0) *
          Nat.multinomial (Finset.univ : Finset (Fin k)) (d ∘ Fin.succ) := by
      have h0not : (0 : Fin (k + 1)) ∉ (Finset.univ : Finset (Fin k)).map
          ⟨Fin.succ, Fin.succ_injective k⟩ := by simp
      have huniv : (Finset.univ : Finset (Fin (k + 1))) =
          insert 0 ((Finset.univ : Finset (Fin k)).map ⟨Fin.succ, Fin.succ_injective k⟩) := by
        ext i; refine Fin.cases (by simp) (fun j ↦ by simp) i
      rw [huniv, Nat.multinomial_insert h0not d, Finset.sum_map]
      congr 1
      rw [Nat.multinomial, Nat.multinomial, Finset.sum_map, Finset.prod_map]
      rfl
    exact hmul.symm

end BridgesAndCounting

end Papers.arxiv_2508_13917
