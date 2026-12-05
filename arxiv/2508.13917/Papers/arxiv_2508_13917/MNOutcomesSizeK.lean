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

public import Papers.arxiv_2508_13917.MNOutcomes
public import PaperLib.Combinatorics.Derangements.Excedance
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Sum

/-!
# Outcomes of `(m, n)`-Parking Functions with `k` Lucky Cars

This module formalizes the `k`-lucky `(m, n)`-parking outcome results in Section 2 (`L501–562`) of
Ferreri–Harris–Martinez–Swartz (`arXiv:2508.13917`), exhibiting distinct lucky sets of equal size
that share a common parking outcome, proving the monotonicity of `(m, n)`-outcome sets with respect
to the number of lucky cars, and enumerating `(m, n)`-parking outcomes and classical parking
outcomes with `k` lucky cars in terms of Eulerian numbers `Nat.eulerianNumber`. All results are
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_13917.example_two_lucky_sets_same_outcome`:
  Example 2.9, exhibiting `(5, 5)`-parking functions with
  distinct size-`2` lucky sets `{0, 1}` and `{0, 2}` realizing the same identity outcome.
* `Papers.arxiv_2508_13917.mnOutcomesExact`, `Papers.arxiv_2508_13917.mnOutcomesAtMost`,
  `Papers.arxiv_2508_13917.mnOutcomesExact_subset_of_le`,
  `Papers.arxiv_2508_13917.mnOutcomesAtMost_eq_mnOutcomesExact`:
  Lemma 2.10 (`L507–518`), showing that `(m, n)`-outcome sets with `k` lucky cars nest
  monotonically in `k` and coincide with outcome sets having at most `k` lucky cars.
* `Papers.arxiv_2508_13917.card_mnOutcomesExact`:
  Theorem 2.11, enumerating `(m, n)`-parking outcomes with
  `k` lucky cars via binomial coefficients and `Nat.eulerianNumber`.
* `Papers.arxiv_2508_13917.classicalOutcomesExact`,
  `Papers.arxiv_2508_13917.card_mnOutcomesExact_self`,
  `Papers.arxiv_2508_13917.card_classicalOutcomesExact`,
  `Papers.arxiv_2508_13917.card_classicalOutcomesExact_eq_card_descentCount_lt`:
  Corollary 2.11.1 (`L557–561`), specializing `m = n` to the Eulerian prefix sum counting
  permutations with fewer than `k` descents.

## Source correspondence

* `Article.tex` (`arXiv:2508.13917`):
  - Section 2 (`L501–562`): Example 2.9,
    Lemma 2.10 (`L507–518`), Theorem 2.11, and
    Corollary 2.11.1 (`L557–561`).

## Formalization Notes

None in the formalized statements (`Article.tex:543` has a typographical `\binom{m - j}{d}` on the
final summary line of the proof of Theorem 2.11 where `Article.tex:524, 536` correctly have
`\binom{m - j - 1}{d}`).
-/

public section

namespace Papers.arxiv_2508_13917

open Combinatorics

/-! ### Distinct lucky sets sharing an outcome and monotonicity in `k` -/

section Monotonicity

/-- Concrete `(5, 5)`-parking functions `![0, 1, 0, 0, 0]` and `![0, 0, 2, 0, 0]` have distinct
size-`2` lucky sets `{0, 1}` and `{0, 2}` while producing the same identity outcome `some`. -/
theorem example_two_lucky_sets_same_outcome :
    let α : Fin 5 → Fin 5 := ![0, 1, 0, 0, 0]
    let α' : Fin 5 → Fin 5 := ![0, 0, 2, 0, 0]
    ∃ (hα : IsMNParkingFunction α) (hα' : IsMNParkingFunction α'),
      mnLuckySet hα = ({0, 1} : Finset (Fin 5)) ∧
      mnLuckySet hα' = ({0, 2} : Finset (Fin 5)) ∧
      mnOutcome hα = (fun s ↦ some s) ∧
      mnOutcome hα = mnOutcome hα' := by
  dsimp only
  let α : Fin 5 → Fin 5 := ![0, 1, 0, 0, 0]
  let α' : Fin 5 → Fin 5 := ![0, 0, 2, 0, 0]
  have hle : ∀ i : Fin 5, α i ≤ i := by decide
  have hle' : ∀ i : Fin 5, α' i ≤ i := by decide
  have hα : IsMNParkingFunction α :=
    (isMNParkingFunction_iff_exists_injective_le α).mpr ⟨id, Function.injective_id, hle⟩
  have hα' : IsMNParkingFunction α' :=
    (isMNParkingFunction_iff_exists_injective_le α').mpr ⟨id, Function.injective_id, hle'⟩
  have hspot : mnParkSpotOf hα = id :=
    (mnParkSpotOf_eq_iff hα id).mpr ⟨Function.injective_id, hle, fun _ s _ h2 ↦ ⟨s, h2, rfl⟩⟩
  have hspot' : mnParkSpotOf hα' = id :=
    (mnParkSpotOf_eq_iff hα' id).mpr ⟨Function.injective_id, hle', fun _ s _ h2 ↦ ⟨s, h2, rfl⟩⟩
  have hout : mnOutcome hα = fun s ↦ some s := by
    funext s; exact (mnOutcome_eq_some_iff hα s s).mpr (by rw [hspot]; rfl)
  have hout' : mnOutcome hα' = fun s ↦ some s := by
    funext s; exact (mnOutcome_eq_some_iff hα' s s).mpr (by rw [hspot']; rfl)
  refine ⟨hα, hα', ?_, ?_, hout, hout.trans hout'.symm⟩
  · ext i; rw [mem_mnLuckySet, hspot]; revert i; decide
  · ext i; rw [mem_mnLuckySet, hspot']; revert i; decide

/-- The finset of `(m, n)`-parking outcomes realizable by some lucky car set of cardinality `k`. -/
def mnOutcomesExact (m n k : ℕ) : Finset (Fin n → Option (Fin m)) :=
  ((Finset.univ : Finset (Fin m)).powersetCard k).biUnion (mnOutcomeSet m n)

/-- Definitional unfolding of `mnOutcomesExact`. -/
theorem mnOutcomesExact_def (m n k : ℕ) :
    mnOutcomesExact m n k =
      ((Finset.univ : Finset (Fin m)).powersetCard k).biUnion (mnOutcomeSet m n) := by rfl

/-- Membership characterization for `mnOutcomesExact`. -/
@[simp, grind =]
theorem mem_mnOutcomesExact {m n k : ℕ} {π : Fin n → Option (Fin m)} :
    π ∈ mnOutcomesExact m n k ↔
      ∃ I : Finset (Fin m), I.card = k ∧ π ∈ mnOutcomeSet m n I := by
  simp [mnOutcomesExact_def]

/-- The finset of `(m, n)`-parking outcomes realizable with between `1` and `k` lucky cars. -/
def mnOutcomesAtMost (m n k : ℕ) : Finset (Fin n → Option (Fin m)) :=
  (Finset.Icc 1 k).biUnion (mnOutcomesExact m n)

/-- Definitional unfolding of `mnOutcomesAtMost`. -/
theorem mnOutcomesAtMost_def (m n k : ℕ) :
    mnOutcomesAtMost m n k = (Finset.Icc 1 k).biUnion (mnOutcomesExact m n) := by rfl

/-- Membership characterization for `mnOutcomesAtMost`. -/
@[simp, grind =]
theorem mem_mnOutcomesAtMost {m n k : ℕ} {π : Fin n → Option (Fin m)} :
    π ∈ mnOutcomesAtMost m n k ↔
      ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ π ∈ mnOutcomesExact m n i := by
  simp only [mnOutcomesAtMost_def, Finset.mem_biUnion, Finset.mem_Icc]
  exact ⟨fun ⟨i, ⟨h1, h2⟩, h3⟩ ↦ ⟨i, h1, h2, h3⟩, fun ⟨i, h1, h2, h3⟩ ↦ ⟨i, ⟨h1, h2⟩, h3⟩⟩

/-- Every `(m, n)`-parking outcome realizable with `k` lucky cars is also realizable with `ℓ`
lucky cars whenever `1 ≤ m ≤ n` and `k ≤ ℓ ≤ m`. -/
theorem mnOutcomesExact_subset_of_le {m n k ℓ : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hkℓ : k ≤ ℓ) (hℓm : ℓ ≤ m) :
    mnOutcomesExact m n k ⊆ mnOutcomesExact m n ℓ := by
  intro π hπ
  obtain ⟨I, rfl, hI⟩ := mem_mnOutcomesExact.mp hπ
  obtain ⟨J, hIJ, hJcard⟩ := Finset.exists_superset_card_eq hkℓ
    (by simpa [Fintype.card_fin] using hℓm)
  obtain ⟨hperm, h1a, h1b, h3⟩ := (mem_mnOutcomeSet_iff_one_three hm hmn I π).mp hI
  refine mem_mnOutcomesExact.mpr ⟨J, hJcard, (mem_mnOutcomeSet_iff_one_three hm hmn J π).mpr
    ⟨hperm, fun c hc ↦ hIJ (h1a c hc), fun s hs c hn hc ↦ hIJ (h1b s hs c hn hc),
      fun s hs c₁ c₂ h₁ h₂ hlt ↦ hIJ (h3 s hs c₁ c₂ h₁ h₂ hlt)⟩⟩

/-- For `1 ≤ k ≤ m ≤ n`, the finset of `(m, n)`-parking outcomes with at most `k` lucky cars
coincides with the finset of outcomes with `k` lucky cars. -/
theorem mnOutcomesAtMost_eq_mnOutcomesExact {m n k : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    mnOutcomesAtMost m n k = mnOutcomesExact m n k := by
  apply Finset.Subset.antisymm
  · intro π hπ
    obtain ⟨i, _, hik, hi⟩ := mem_mnOutcomesAtMost.mp hπ
    exact mnOutcomesExact_subset_of_le hm hmn hik hkm hi
  · intro π hπ
    exact mem_mnOutcomesAtMost.mpr ⟨k, hk1, le_rfl, hπ⟩

end Monotonicity

/-! ### Eulerian enumeration of `(m, n)`-outcomes with `k` lucky cars -/

section EnumerationSizeK

private def mnForcedLucky (m n : ℕ) (π : Fin n → Option (Fin m)) : Finset (Fin m) :=
  Finset.univ.filter fun c : Fin m ↦
    (∃ h0 : 0 < n, π ⟨0, h0⟩ = some c) ∨
    (∃ (s : Fin n) (hs : s.1 + 1 < n), π s = none ∧ π ⟨s.1 + 1, hs⟩ = some c) ∨
    (∃ (s : Fin n) (hs : s.1 + 1 < n) (c₁ : Fin m),
      π s = some c₁ ∧ π ⟨s.1 + 1, hs⟩ = some c ∧ c < c₁)

private lemma mem_mnOutcomeSet_iff_forcedLucky_subset {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (I : Finset (Fin m)) (π : Fin n → Option (Fin m)) :
    π ∈ mnOutcomeSet m n I ↔ π ∈ mnMultisetPerms m n ∧ mnForcedLucky m n π ⊆ I := by
  rw [mem_mnOutcomeSet_iff_one_three hm hmn I π]
  refine and_congr_right fun _ ↦ ⟨fun ⟨h1a, h1b, h3⟩ c hc ↦ ?_, fun hsub ↦ ⟨?_, ?_, ?_⟩⟩
  · simp only [mnForcedLucky, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    rcases hc with ⟨_, hc0⟩ | ⟨s, hs, hn, hc⟩ | ⟨s, hs, c₁, h₁, h₂, hlt⟩
    · exact h1a c hc0
    · exact h1b s hs c hn hc
    · exact h3 s hs c₁ c h₁ h₂ hlt
  · intro c hc0
    exact hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ c, Or.inl ⟨lt_of_lt_of_le hm hmn, hc0⟩⟩)
  · intro s hs c hn hc
    exact hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ c, Or.inr (Or.inl ⟨s, hs, hn, hc⟩)⟩)
  · intro s hs c₁ c₂ h₁ h₂ hlt
    exact hsub (Finset.mem_filter.mpr
      ⟨Finset.mem_univ c₂, Or.inr (Or.inr ⟨s, hs, c₁, h₁, h₂, hlt⟩)⟩)

private lemma mem_mnOutcomesExact_iff_card_forcedLucky_le {m n k : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hkm : k ≤ m) (π : Fin n → Option (Fin m)) :
    π ∈ mnOutcomesExact m n k ↔
      π ∈ mnMultisetPerms m n ∧ (mnForcedLucky m n π).card ≤ k := by
  rw [mem_mnOutcomesExact]
  constructor
  · rintro ⟨I, rfl, hI⟩
    obtain ⟨hperm, hsub⟩ := (mem_mnOutcomeSet_iff_forcedLucky_subset hm hmn I π).mp hI
    exact ⟨hperm, Finset.card_le_card hsub⟩
  · rintro ⟨hperm, hle⟩
    obtain ⟨I, hsub, hcard⟩ := Finset.exists_superset_card_eq hle
      (by simpa [Fintype.card_fin] using hkm)
    exact ⟨I, hcard, (mem_mnOutcomeSet_iff_forcedLucky_subset hm hmn I π).mpr ⟨hperm, hsub⟩⟩

private def occSpotVal {m' : ℕ} (g : Fin (m' + 2) → ℕ) (r : Fin (m' + 1)) : ℕ :=
  r.1 + ∑ t ∈ Finset.univ.filter (fun t : Fin (m' + 2) ↦ t.1 ≤ r.1), g t

private lemma occSpotVal_zero {m' : ℕ} (g : Fin (m' + 2) → ℕ) :
    occSpotVal g 0 = g 0 := by
  have hset : (Finset.univ.filter fun t : Fin (m' + 2) ↦ t.1 ≤ (0 : Fin (m' + 1)).1) = {0} := by
    ext t
    rw [Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff]
    simp only [Finset.mem_univ, true_and, Fin.val_zero]
    omega
  rw [occSpotVal, hset, Fin.val_zero, zero_add, Finset.sum_singleton]

private lemma occSpotVal_succ {m' : ℕ} (g : Fin (m' + 2) → ℕ) (i : Fin m') :
    occSpotVal g i.succ = occSpotVal g i.castSucc + 1 + g i.succ.castSucc := by
  have hset : (Finset.univ.filter fun t : Fin (m' + 2) ↦ t.1 ≤ i.succ.1) =
      insert i.succ.castSucc
        (Finset.univ.filter fun t : Fin (m' + 2) ↦ t.1 ≤ i.castSucc.1) := by
    ext t
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    omega
  have hnot : i.succ.castSucc ∉ Finset.univ.filter (fun t : Fin (m' + 2) ↦ t.1 ≤ i.castSucc.1) := by
    rw [Finset.mem_filter]; simp
  dsimp only [occSpotVal]
  rw [hset, Finset.sum_insert hnot, Fin.val_succ, Fin.val_castSucc]
  ac_rfl

private lemma occSpotVal_last_add {m' : ℕ} (g : Fin (m' + 2) → ℕ) :
    occSpotVal g (Fin.last m') + 1 + g (Fin.last (m' + 1)) =
      (m' + 1) + ∑ t : Fin (m' + 2), g t := by
  have hset : (Finset.univ.filter fun t : Fin (m' + 2) ↦ t.1 ≤ m') =
      (Finset.univ : Finset (Fin (m' + 2))).erase (Fin.last (m' + 1)) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true,
      ne_eq, Fin.ext_iff, Fin.val_last]
    have := t.2; omega
  simp only [occSpotVal, Fin.val_last]
  rw [hset]
  have hsum := Finset.add_sum_erase (Finset.univ : Finset (Fin (m' + 2))) g
    (Finset.mem_univ (Fin.last (m' + 1)))
  omega

private lemma occSpotVal_strictMono {m' : ℕ} (g : Fin (m' + 2) → ℕ) :
    StrictMono (occSpotVal g) := by
  intro r₁ r₂ hlt
  have hsub : (Finset.univ.filter fun t : Fin (m' + 2) ↦ t.1 ≤ r₁.1) ⊆
      Finset.univ.filter fun t : Fin (m' + 2) ↦ t.1 ≤ r₂.1 := fun t ht ↦
    Finset.mem_filter.mpr
      ⟨Finset.mem_univ t, (Finset.mem_filter.mp ht).2.trans (Fin.lt_def.mp hlt).le⟩
  have hle := Finset.sum_le_sum_of_subset hsub (f := g)
  have hr : r₁.1 < r₂.1 := Fin.lt_def.mp hlt
  dsimp only [occSpotVal]; omega

private lemma occSpotVal_lt {m' n : ℕ} (hmn : m' + 1 ≤ n) {g : Fin (m' + 2) → ℕ}
    (hg : ∑ t : Fin (m' + 2), g t = n - (m' + 1)) (r : Fin (m' + 1)) :
    occSpotVal g r < n := by
  have hle : occSpotVal g r ≤ occSpotVal g (Fin.last m') :=
    (occSpotVal_strictMono g).monotone (Fin.le_last r)
  have hlast := occSpotVal_last_add g
  rw [hg] at hlast; omega

private def wordOfPermGaps {m' n : ℕ} (σ : Equiv.Perm (Fin (m' + 1))) (g : Fin (m' + 2) → ℕ)
    (s : Fin n) : Option (Fin (m' + 1)) :=
  ((List.finRange (m' + 1)).find? fun r ↦ occSpotVal g r == s.1).map σ

private lemma wordOfPermGaps_eq_some_iff {m' n : ℕ} (σ : Equiv.Perm (Fin (m' + 1)))
    (g : Fin (m' + 2) → ℕ) (s : Fin n) (c : Fin (m' + 1)) :
    wordOfPermGaps σ g s = some c ↔ occSpotVal g (σ.symm c) = s.1 := by
  rw [wordOfPermGaps, Option.map_eq_some_iff]
  constructor
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨hpred, _⟩ := List.find?_eq_some_iff_append.mp hr
    simpa using beq_iff_eq.mp hpred
  · intro hcs
    have hisSome : ((List.finRange (m' + 1)).find? fun r ↦ occSpotVal g r == s.1).isSome :=
      List.find?_isSome.mpr ⟨σ.symm c, List.mem_finRange _, beq_iff_eq.mpr hcs⟩
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hisSome
    obtain ⟨hpred, _⟩ := List.find?_eq_some_iff_append.mp hr
    have hr_eq : occSpotVal g r = s.1 := beq_iff_eq.mp hpred
    have hrr : r = σ.symm c := (occSpotVal_strictMono g).injective (hr_eq.trans hcs.symm)
    exact ⟨r, hr, by rw [hrr, σ.apply_symm_apply]⟩

private lemma wordOfPermGaps_eq_none_iff {m' n : ℕ} (σ : Equiv.Perm (Fin (m' + 1)))
    (g : Fin (m' + 2) → ℕ) (s : Fin n) :
    wordOfPermGaps σ g s = none ↔ ∀ r : Fin (m' + 1), occSpotVal g r ≠ s.1 := by
  cases hw : wordOfPermGaps σ g s with
  | none =>
    simp only [true_iff]
    intro r hr
    have := (wordOfPermGaps_eq_some_iff σ g s (σ r)).mpr (by simpa using hr)
    rw [hw] at this; cases this
  | some c =>
    simp only [reduceCtorEq, false_iff, not_forall, not_ne_iff]
    exact ⟨σ.symm c, (wordOfPermGaps_eq_some_iff σ g s c).mp hw⟩

private lemma wordOfPermGaps_mem_mnMultisetPerms {m' n : ℕ} (hmn : m' + 1 ≤ n)
    (σ : Equiv.Perm (Fin (m' + 1))) {g : Fin (m' + 2) → ℕ}
    (hg : ∑ t : Fin (m' + 2), g t = n - (m' + 1)) :
    wordOfPermGaps σ g ∈ mnMultisetPerms (m' + 1) n := by
  rw [mem_mnMultisetPerms]
  intro c
  refine ⟨⟨occSpotVal g (σ.symm c), occSpotVal_lt hmn hg (σ.symm c)⟩,
    (wordOfPermGaps_eq_some_iff σ g _ c).mpr rfl, fun s hs ↦ ?_⟩
  exact Fin.ext ((wordOfPermGaps_eq_some_iff σ g s c).mp hs).symm

private def gapAsc {m' : ℕ} (σ : Equiv.Perm (Fin (m' + 1))) (g : Fin (m' + 2) → ℕ) :
    Finset (Fin m') :=
  Finset.univ.filter fun i : Fin m' ↦ ¬ (σ i.succ < σ i.castSucc) ∧ 0 < g i.succ.castSucc

private lemma apply_mem_mnForcedLucky_wordOfPermGaps_zero {m' n : ℕ} (hmn : m' + 1 ≤ n)
    (σ : Equiv.Perm (Fin (m' + 1))) {g : Fin (m' + 2) → ℕ}
    (hg : ∑ t : Fin (m' + 2), g t = n - (m' + 1)) :
    σ 0 ∈ mnForcedLucky (m' + 1) n (wordOfPermGaps σ g) := by
  have hs₀_lt : occSpotVal g 0 < n := occSpotVal_lt hmn hg 0
  rw [occSpotVal_zero] at hs₀_lt
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  rcases Nat.eq_zero_or_pos (g 0) with hg0 | hg0
  · refine Or.inl ⟨lt_of_lt_of_le (Nat.succ_pos m') hmn, ?_⟩
    exact (wordOfPermGaps_eq_some_iff σ g _ (σ 0)).mpr
      (by rw [σ.symm_apply_apply, occSpotVal_zero, hg0])
  · refine Or.inr (Or.inl ⟨⟨g 0 - 1, by omega⟩, by dsimp; omega, ?_, ?_⟩)
    · rw [wordOfPermGaps_eq_none_iff]
      intro r hr
      have hge : g 0 ≤ occSpotVal g r := by
        rw [← occSpotVal_zero g]; exact (occSpotVal_strictMono g).monotone (Fin.zero_le r)
      dsimp only at hr; omega
    · refine (wordOfPermGaps_eq_some_iff σ g _ (σ 0)).mpr ?_
      rw [σ.symm_apply_apply, occSpotVal_zero]; dsimp only; omega

private lemma apply_mem_mnForcedLucky_wordOfPermGaps_succ_iff {m' n : ℕ} (hmn : m' + 1 ≤ n)
    (σ : Equiv.Perm (Fin (m' + 1))) {g : Fin (m' + 2) → ℕ}
    (hg : ∑ t : Fin (m' + 2), g t = n - (m' + 1)) (i : Fin m') :
    σ i.succ ∈ mnForcedLucky (m' + 1) n (wordOfPermGaps σ g) ↔
      σ i.succ < σ i.castSucc ∨ 0 < g i.succ.castSucc := by
  simp only [mnForcedLucky, Finset.mem_filter, Finset.mem_univ, true_and]
  have hstep := occSpotVal_succ g i
  have hpos_succ : 0 < occSpotVal g i.succ := by omega
  have hlt_n : occSpotVal g i.succ < n := occSpotVal_lt hmn hg i.succ
  let prev : Fin n := ⟨occSpotVal g i.succ - 1, by omega⟩
  have hprev_succ : prev.1 + 1 < n := by dsimp [prev]; omega
  constructor
  · rintro (⟨h0, hc0⟩ | ⟨s, hs, hnone, hsome⟩ | ⟨s, hs, c₁, hs₁, hs₂, hlt⟩)
    · have := (wordOfPermGaps_eq_some_iff σ g ⟨0, h0⟩ (σ i.succ)).mp hc0
      rw [σ.symm_apply_apply] at this; dsimp only at this; omega
    · have hs_eq : occSpotVal g i.succ = s.1 + 1 := by
        have := (wordOfPermGaps_eq_some_iff σ g ⟨s.1 + 1, hs⟩ (σ i.succ)).mp hsome
        simpa using this
      refine Or.inr (Nat.pos_of_ne_zero fun hgz ↦ ?_)
      have hsc : s.1 = occSpotVal g i.castSucc := by omega
      exact (wordOfPermGaps_eq_none_iff σ g s).mp hnone i.castSucc hsc.symm
    · have hs_eq : occSpotVal g i.succ = s.1 + 1 := by
        have := (wordOfPermGaps_eq_some_iff σ g ⟨s.1 + 1, hs⟩ (σ i.succ)).mp hs₂
        simpa using this
      rcases Nat.eq_zero_or_pos (g i.succ.castSucc) with hgz | hgp
      · have hs1_eq := (wordOfPermGaps_eq_some_iff σ g s c₁).mp hs₁
        have hcast_eq : occSpotVal g (σ.symm c₁) = occSpotVal g i.castSucc := by omega
        have hc₁_eq : c₁ = σ i.castSucc := by
          rw [← (occSpotVal_strictMono g).injective hcast_eq, σ.apply_symm_apply]
        exact Or.inl (hc₁_eq ▸ hlt)
      · exact Or.inr hgp
  · intro hor
    have hsome_succ : wordOfPermGaps σ g ⟨prev.1 + 1, hprev_succ⟩ = some (σ i.succ) :=
      (wordOfPermGaps_eq_some_iff σ g _ (σ i.succ)).mpr
        (by rw [σ.symm_apply_apply]; dsimp [prev]; omega)
    rcases Nat.eq_zero_or_pos (g i.succ.castSucc) with hgz | hgp
    · have hlt : σ i.succ < σ i.castSucc := hor.resolve_right (by omega)
      have hprev_eq : prev.1 = occSpotVal g i.castSucc := by dsimp [prev]; omega
      have hsome_prev : wordOfPermGaps σ g prev = some (σ i.castSucc) :=
        (wordOfPermGaps_eq_some_iff σ g prev (σ i.castSucc)).mpr
          (by rw [σ.symm_apply_apply, hprev_eq])
      exact Or.inr (Or.inr ⟨prev, hprev_succ, σ i.castSucc, hsome_prev, hsome_succ, hlt⟩)
    · refine Or.inr (Or.inl ⟨prev, hprev_succ, ?_, hsome_succ⟩)
      rw [wordOfPermGaps_eq_none_iff]
      intro r hr
      rcases le_or_gt r i.castSucc with hle | hgt
      · have := (occSpotVal_strictMono g).monotone hle
        dsimp [prev] at hr; omega
      · have hge : i.succ ≤ r := Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hgt))
        have := (occSpotVal_strictMono g).monotone hge
        dsimp [prev] at hr; omega

private lemma card_mnForcedLucky_wordOfPermGaps {m' n : ℕ} (hmn : m' + 1 ≤ n)
    (σ : Equiv.Perm (Fin (m' + 1))) {g : Fin (m' + 2) → ℕ}
    (hg : ∑ t : Fin (m' + 2), g t = n - (m' + 1)) :
    (mnForcedLucky (m' + 1) n (wordOfPermGaps σ g)).card =
      1 + σ.descentCount + (gapAsc σ g).card := by
  let F := mnForcedLucky (m' + 1) n (wordOfPermGaps σ g)
  have hpre : F.card = (Finset.univ.filter fun r : Fin (m' + 1) ↦ σ r ∈ F).card :=
    Finset.card_bij (fun c _ ↦ σ.symm c)
      (fun c hc ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hc⟩)
      (fun _ _ _ _ h ↦ σ.symm.injective h)
      (fun r hr ↦ ⟨σ r, (Finset.mem_filter.mp hr).2, σ.symm_apply_apply r⟩)
  let U : Finset (Fin m') :=
    Finset.univ.filter fun i : Fin m' ↦ σ i.succ < σ i.castSucc ∨ 0 < g i.succ.castSucc
  have hsplit : (Finset.univ.filter fun r : Fin (m' + 1) ↦ σ r ∈ F) =
      insert 0 (U.map (Fin.succEmb m')) := by
    ext r
    refine Fin.cases ?_ (fun i ↦ ?_) r
    · simp [F, apply_mem_mnForcedLucky_wordOfPermGaps_zero hmn σ hg]
    · simp [F, U, apply_mem_mnForcedLucky_wordOfPermGaps_succ_iff hmn σ hg i]
  let D : Finset (Fin m') := Finset.univ.filter fun i : Fin m' ↦ σ i.succ < σ i.castSucc
  have hU_union : U = D ∪ gapAsc σ g := by
    ext i; simp only [U, D, gapAsc, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hU_disj : Disjoint D (gapAsc σ g) := by
    rw [Finset.disjoint_left]; intro i hiD hiG
    exact (Finset.mem_filter.mp hiG).2.1 (Finset.mem_filter.mp hiD).2
  rw [hpre, hsplit, Finset.card_insert_of_notMem (by simp), Finset.card_map, hU_union,
    Finset.card_union_of_disjoint hU_disj, ← Equiv.Perm.descentCount_succ_eq_card_filter,
    Nat.add_comm _ 1, Nat.add_assoc]

private lemma card_piAntidiag_fin :
    ∀ (L N : ℕ), ((Finset.univ : Finset (Fin (L + 1))).piAntidiag N).card = (N + L).choose L
  | 0, N => by
    have heq : (Finset.univ : Finset (Fin 1)).piAntidiag N = {fun _ ↦ N} := by
      ext h
      simp only [Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true,
        Finset.mem_singleton, Fin.sum_univ_one]
      exact ⟨fun h0 ↦ funext fun i ↦ (Fin.eq_zero i) ▸ h0, fun hh ↦ congrFun hh 0⟩
    rw [heq, Finset.card_singleton, Nat.choose_zero_right]
  | L + 1, N => by
    let P := (Finset.univ : Finset (Fin (L + 2))).piAntidiag N
    let pref : (Fin (L + 2) → ℕ) → ℕ := fun h ↦ ∑ i : Fin (L + 1), h i.castSucc
    have hmaps : ∀ h ∈ P, pref h ∈ Finset.range (N + 1) := fun h hh ↦ by
      have hsum := (Finset.mem_piAntidiag.mp hh).1
      rw [Fin.sum_univ_castSucc] at hsum
      exact Finset.mem_range.mpr (by dsimp [pref]; omega)
    rw [Finset.card_eq_sum_card_fiberwise hmaps, ← Nat.add_assoc, ← Nat.sum_range_add_choose N L]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hbn : b ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    rw [← card_piAntidiag_fin L b]
    refine Finset.card_bij (fun h _ ↦ h ∘ Fin.castSucc)
      (fun h hh ↦ Finset.mem_piAntidiag.mpr ⟨(Finset.mem_filter.mp hh).2,
        fun _ _ ↦ Finset.mem_univ _⟩)
      (fun h₁ hh₁ h₂ hh₂ heq ↦ ?_)
      (fun f hf ↦ ⟨Fin.snoc f (N - b), ?_, by ext i; simp [Fin.snoc_castSucc]⟩)
    · have hs₁ := (Finset.mem_piAntidiag.mp (Finset.mem_filter.mp hh₁).1).1
      have hs₂ := (Finset.mem_piAntidiag.mp (Finset.mem_filter.mp hh₂).1).1
      have hp₁ : pref h₁ = b := (Finset.mem_filter.mp hh₁).2
      have hp₂ : pref h₂ = b := (Finset.mem_filter.mp hh₂).2
      rw [Fin.sum_univ_castSucc] at hs₁ hs₂
      dsimp only [pref] at hp₁ hp₂
      funext r
      refine Fin.lastCases (by omega) (fun i ↦ congrFun heq i) r
    · have hfs := (Finset.mem_piAntidiag.mp hf).1
      refine Finset.mem_filter.mpr ⟨Finset.mem_piAntidiag.mpr ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩, ?_⟩
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        rw [hfs]; omega
      · dsimp only [pref]; simp only [Fin.snoc_castSucc]; exact hfs

private lemma card_filter_gapAsc_eq {m' : ℕ} (N : ℕ) (σ : Equiv.Perm (Fin (m' + 1)))
    {S : Finset (Fin m')}
    (hS : S ⊆ Finset.univ \ (Finset.univ.filter fun i : Fin m' ↦ σ i.succ < σ i.castSucc)) :
    ((Finset.univ : Finset (Fin (m' + 2))).piAntidiag N |>.filter
        fun g ↦ gapAsc σ g = S).card =
      (N + σ.descentCount + 1).choose (σ.descentCount + 1 + S.card) := by
  let D : Finset (Fin m') := Finset.univ.filter fun i : Fin m' ↦ σ i.succ < σ i.castSucc
  have hD_card : D.card = σ.descentCount := (Equiv.Perm.descentCount_succ_eq_card_filter σ).symm
  let midEmb : Fin m' ↪ Fin (m' + 2) := (Fin.succEmb m').trans Fin.castSuccEmb
  let S_emb : Finset (Fin (m' + 2)) := S.map midEmb
  let F_set : Finset (Fin (m' + 2)) := insert 0 (insert (Fin.last (m' + 1)) ((D ∪ S).map midEmb))
  have hDS_disj : Disjoint D S := Finset.disjoint_left.mpr fun i hiD hiS ↦
    (Finset.mem_sdiff.mp (hS hiS)).2 hiD
  have h0_not : (0 : Fin (m' + 2)) ∉ insert (Fin.last (m' + 1)) ((D ∪ S).map midEmb) := by
    simp [midEmb, Fin.ext_iff, Fin.val_last]
  have hlast_not : Fin.last (m' + 1) ∉ (D ∪ S).map midEmb := by
    simp only [Finset.mem_map, midEmb, Function.Embedding.trans_apply, Fin.coe_castSuccEmb,
      Fin.coe_succEmb, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc, Fin.val_last, not_exists,
      not_and]
    intro i _; have := i.2; omega
  have hF_card : F_set.card = (σ.descentCount + 1 + S.card) + 1 := by
    rw [Finset.card_insert_of_notMem h0_not, Finset.card_insert_of_notMem hlast_not,
      Finset.card_map, Finset.card_union_of_disjoint hDS_disj, hD_card]; omega
  have hmem_F_mid : ∀ i : Fin m', midEmb i ∈ F_set ↔ i ∈ D ∪ S := fun i ↦ by
    simp only [F_set, Finset.mem_insert, Finset.mem_map, midEmb.injective.eq_iff, exists_eq_right]
    have h1 : midEmb i ≠ 0 := by simp [midEmb, Fin.ext_iff]
    have h2 : midEmb i ≠ Fin.last (m' + 1) := by
      simp [midEmb, Fin.ext_iff, Fin.val_last]; have := i.2; omega
    simp [h1, h2]
  have hgap_iff : ∀ g : Fin (m' + 2) → ℕ, gapAsc σ g = S ↔
      (∀ t ∈ S_emb, 1 ≤ g t) ∧ ∀ t ∉ F_set, g t = 0 := fun g ↦ by
    constructor
    · intro hgap
      refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
      · obtain ⟨i, hiS, rfl⟩ := Finset.mem_map.mp ht
        rw [← hgap] at hiS
        exact (Finset.mem_filter.mp hiS).2.2
      · induction t using Fin.cases with
        | zero => exact absurd (by simp [F_set]) ht
        | succ r =>
          induction r using Fin.lastCases with
          | last =>
            have hl : (Fin.last m').succ = Fin.last (m' + 1) := Fin.ext (by simp)
            rw [hl] at ht
            exact absurd (by simp [F_set]) ht
          | cast i =>
            have hcs : i.castSucc.succ = midEmb i := Fin.ext (by simp [midEmb])
            rw [hcs] at ht ⊢
            have hi_not : i ∉ D ∪ S := fun h ↦ ht ((hmem_F_mid i).mpr h)
            have hi_notD : ¬ (σ i.succ < σ i.castSucc) := fun h ↦
              hi_not (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
            have hi_notS : i ∉ S := fun h ↦ hi_not (Finset.mem_union_right _ h)
            rw [← hgap] at hi_notS
            by_contra hpos
            exact hi_notS (Finset.mem_filter.mpr
              ⟨Finset.mem_univ i, hi_notD, Nat.pos_of_ne_zero hpos⟩)
    · rintro ⟨h1, h0⟩
      ext i
      simp only [gapAsc, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨hnotD, hpos⟩ ↦ ?_, fun hiS ↦ ?_⟩
      · by_contra hiS
        have hnotDS : i ∉ D ∪ S := fun h ↦ by
          rcases Finset.mem_union.mp h with hD | hS'
          · exact hnotD (Finset.mem_filter.mp hD).2
          · exact hiS hS'
        have hzero := h0 (midEmb i) (mt (hmem_F_mid i).mp hnotDS)
        change g i.succ.castSucc = 0 at hzero
        omega
      · refine ⟨fun hlt ↦ (Finset.mem_sdiff.mp (hS hiS)).2
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩), ?_⟩
        exact h1 (midEmb i) (Finset.mem_map_of_mem midEmb hiS)
  by_cases hdN : S.card ≤ N
  · let L := σ.descentCount + 1 + S.card
    let eF : Fin (L + 1) ≃o F_set := F_set.orderIsoOfFin hF_card
    have hcard_W := card_piAntidiag_fin L (N - S.card)
    have hNL : N - S.card + L = N + σ.descentCount + 1 := by dsimp [L]; omega
    rw [hNL] at hcard_W
    rw [← hcard_W]
    have hS_sub_F : S_emb ⊆ F_set := fun t ht ↦ by
      obtain ⟨i, hiS, rfl⟩ := Finset.mem_map.mp ht
      exact (hmem_F_mid i).mpr (Finset.mem_union_right _ hiS)
    refine Finset.card_bij
      (fun g _ r ↦ g (eF r).1 - if (eF r).1 ∈ S_emb then 1 else 0)
      (fun g hg ↦ ?_) (fun g₁ hg₁ g₂ hg₂ heq ↦ ?_) (fun f hf ↦ ?_)
    · obtain ⟨hg_anti, hgap⟩ := Finset.mem_filter.mp hg
      obtain ⟨h1, h0⟩ := (hgap_iff g).mp hgap
      refine Finset.mem_piAntidiag.mpr ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩
      have hsum_F : ∑ r : Fin (L + 1), g (eF r).1 = N := by
        have hbij : ∑ r : Fin (L + 1), g (eF r).1 = ∑ t ∈ F_set, g t :=
          Finset.sum_bij (fun r _ ↦ (eF r).1) (fun r _ ↦ (eF r).2)
            (fun _ _ _ _ h ↦ eF.injective (Subtype.ext h))
            (fun t ht ↦ ⟨eF.symm ⟨t, ht⟩, Finset.mem_univ _, by simp⟩) (fun _ _ ↦ rfl)
        rw [hbij, Finset.sum_subset (Finset.subset_univ F_set) (fun t _ ht ↦ h0 t ht)]
        exact (Finset.mem_piAntidiag.mp hg_anti).1
      have hsum_ind : ∑ r : Fin (L + 1), (if (eF r).1 ∈ S_emb then (1 : ℕ) else 0) = S.card := by
        have hbij : (∑ r : Fin (L + 1), if (eF r).1 ∈ S_emb then (1 : ℕ) else 0) =
            ∑ t ∈ F_set, if t ∈ S_emb then 1 else 0 :=
          Finset.sum_bij (fun r _ ↦ (eF r).1) (fun r _ ↦ (eF r).2)
            (fun _ _ _ _ h ↦ eF.injective (Subtype.ext h))
            (fun t ht ↦ ⟨eF.symm ⟨t, ht⟩, Finset.mem_univ _, by simp⟩) (fun _ _ ↦ rfl)
        rw [hbij, Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr hS_sub_F, Finset.card_map]
      have hadd : (∑ r : Fin (L + 1), (g (eF r).1 - if (eF r).1 ∈ S_emb then 1 else 0)) +
          ∑ r : Fin (L + 1), (if (eF r).1 ∈ S_emb then 1 else 0) =
          ∑ r : Fin (L + 1), g (eF r).1 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        split_ifs with hmem
        · exact Nat.sub_add_cancel (h1 _ hmem)
        · simp
      omega
    · obtain ⟨_, hgap₁⟩ := Finset.mem_filter.mp hg₁
      obtain ⟨_, hgap₂⟩ := Finset.mem_filter.mp hg₂
      obtain ⟨h1₁, h0₁⟩ := (hgap_iff g₁).mp hgap₁
      obtain ⟨h1₂, h0₂⟩ := (hgap_iff g₂).mp hgap₂
      funext t
      by_cases htF : t ∈ F_set
      · let r := eF.symm ⟨t, htF⟩
        have hr := congrFun heq r
        simp only [r, OrderIso.apply_symm_apply, Subtype.coe_mk] at hr
        split_ifs at hr with htS
        · have := h1₁ t htS; have := h1₂ t htS; omega
        · simpa using hr
      · rw [h0₁ t htF, h0₂ t htF]
    · let g : Fin (m' + 2) → ℕ := fun t ↦
        if htF : t ∈ F_set then f (eF.symm ⟨t, htF⟩) + (if t ∈ S_emb then 1 else 0) else 0
      have hg_gap : gapAsc σ g = S := by
        rw [hgap_iff]
        refine ⟨fun t htS ↦ ?_, fun t htF ↦ by simp [g, htF]⟩
        have htF : t ∈ F_set := hS_sub_F htS
        simp only [g, htF, ↓reduceDIte, htS, ↓reduceIte]; omega
      refine ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_piAntidiag.mpr
        ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩, hg_gap⟩, ?_⟩
      · have hzero_out : ∀ t ∈ (Finset.univ : Finset (Fin (m' + 2))), t ∉ F_set → g t = 0 :=
          fun t _ htF ↦ by simp [g, htF]
        rw [← Finset.sum_subset (Finset.subset_univ F_set) hzero_out]
        have hbij : ∑ t ∈ F_set, g t =
            ∑ r : Fin (L + 1), (f r + if (eF r).1 ∈ S_emb then 1 else 0) :=
          Finset.sum_bij (fun t ht ↦ eF.symm ⟨t, ht⟩) (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ congrArg Subtype.val (eF.symm.injective h))
            (fun r _ ↦ ⟨(eF r).1, (eF r).2, by simp⟩)
            (fun t ht ↦ by simp [g, ht])
        have hsum_ind : ∑ r : Fin (L + 1), (if (eF r).1 ∈ S_emb then (1 : ℕ) else 0) = S.card := by
          have hb : (∑ r : Fin (L + 1), if (eF r).1 ∈ S_emb then (1 : ℕ) else 0) =
              ∑ t ∈ F_set, if t ∈ S_emb then 1 else 0 :=
            Finset.sum_bij (fun r _ ↦ (eF r).1) (fun r _ ↦ (eF r).2)
              (fun _ _ _ _ h ↦ eF.injective (Subtype.ext h))
              (fun t ht ↦ ⟨eF.symm ⟨t, ht⟩, Finset.mem_univ _, by simp⟩) (fun _ _ ↦ rfl)
          rw [hb, Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr hS_sub_F, Finset.card_map]
        rw [hbij, Finset.sum_add_distrib, (Finset.mem_piAntidiag.mp hf).1, hsum_ind]
        omega
      · funext r
        simp [g, (eF r).2]
  · rw [Nat.choose_eq_zero_of_lt (by omega), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro g hg hgap
    obtain ⟨h1, _⟩ := (hgap_iff g).mp hgap
    have hle : S.card ≤ ∑ t : Fin (m' + 2), g t := by
      calc S.card = ∑ t ∈ S_emb, 1 := by
            rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_map]
        _ ≤ ∑ t ∈ S_emb, g t := Finset.sum_le_sum h1
        _ ≤ ∑ t : Fin (m' + 2), g t := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    rw [(Finset.mem_piAntidiag.mp hg).1] at hle
    omega

/-- For `1 ≤ m ≤ n` and `k ≤ m`, the number of `(m, n)`-parking outcomes realizable by a lucky
car set of cardinality `k` equals
`∑ j < k, (∑ d < k - j, (m - j - 1).choose d * (n - m + j + 1).choose (j + 1 + d)) * E(m, j)`. -/
theorem card_mnOutcomesExact {m n k : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hkm : k ≤ m) :
    (mnOutcomesExact m n k).card =
      ∑ j ∈ Finset.range k,
        (∑ d ∈ Finset.range (k - j),
          (m - j - 1).choose d * (n - m + j + 1).choose (j + 1 + d)) *
          m.eulerianNumber j := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp only [Finset.range_zero, Finset.sum_empty, Finset.card_eq_zero]
    rw [Finset.eq_empty_iff_forall_notMem]
    intro π hπ
    obtain ⟨I, hI0, hI⟩ := mem_mnOutcomesExact.mp hπ
    rw [Finset.card_eq_zero.mp hI0] at hI
    exact Finset.notMem_empty (⟨0, hm⟩ : Fin m) ((mnOutcomeSet_nonempty_iff hm hmn ∅).mp ⟨π, hI⟩)
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  let N := n - (m' + 1)
  let Pairs := ((Finset.univ : Finset (Equiv.Perm (Fin (m' + 1)))) ×ˢ
      (Finset.univ : Finset (Fin (m' + 2))).piAntidiag N).filter
    fun p ↦ 1 + p.1.descentCount + (gapAsc p.1 p.2).card ≤ k
  have hbij : (mnOutcomesExact (m' + 1) n k).card = Pairs.card := by
    symm
    refine Finset.card_bij (fun p _ ↦ wordOfPermGaps p.1 p.2)
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun π hπ ↦ ?_)
    · obtain ⟨hp_mem, hle⟩ := Finset.mem_filter.mp hp
      have hg := (Finset.mem_piAntidiag.mp (Finset.mem_product.mp hp_mem).2).1
      rw [mem_mnOutcomesExact_iff_card_forcedLucky_le hm hmn hkm]
      exact ⟨wordOfPermGaps_mem_mnMultisetPerms hmn p.1 hg,
        (card_mnForcedLucky_wordOfPermGaps hmn p.1 hg).trans_le hle⟩
    · rcases p₁ with ⟨σ₁, g₁⟩; rcases p₂ with ⟨σ₂, g₂⟩
      have hg₁ := (Finset.mem_piAntidiag.mp
        (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).2).1
      have hg₂ := (Finset.mem_piAntidiag.mp
        (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).2).1
      let e₁ : Fin (m' + 1) → Fin n := fun r ↦ ⟨occSpotVal g₁ r, occSpotVal_lt hmn hg₁ r⟩
      let e₂ : Fin (m' + 1) → Fin n := fun r ↦ ⟨occSpotVal g₂ r, occSpotVal_lt hmn hg₂ r⟩
      have himg : (Finset.univ : Finset (Fin (m' + 1))).image e₁ = Finset.univ.image e₂ := by
        ext s; simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.ext_iff, e₁, e₂]
        constructor
        · rintro ⟨r, hr⟩
          have hs₁ := (wordOfPermGaps_eq_some_iff σ₁ g₁ s (σ₁ r)).mpr (by simpa using hr)
          rw [heq] at hs₁
          exact ⟨σ₂.symm (σ₁ r), (wordOfPermGaps_eq_some_iff σ₂ g₂ s (σ₁ r)).mp hs₁⟩
        · rintro ⟨r, hr⟩
          have hs₂ := (wordOfPermGaps_eq_some_iff σ₂ g₂ s (σ₂ r)).mpr (by simpa using hr)
          rw [← heq] at hs₂
          exact ⟨σ₁.symm (σ₂ r), (wordOfPermGaps_eq_some_iff σ₁ g₁ s (σ₂ r)).mp hs₂⟩
      have hm₁ : StrictMono e₁ := fun a b hab ↦ Fin.lt_def.mpr (occSpotVal_strictMono g₁ hab)
      have hm₂ : StrictMono e₂ := fun a b hab ↦ Fin.lt_def.mpr (occSpotVal_strictMono g₂ hab)
      have hc₁ : ((Finset.univ : Finset (Fin (m' + 1))).image e₁).card = m' + 1 := by
        rw [Finset.card_image_of_injective _ hm₁.injective, Finset.card_univ, Fintype.card_fin]
      have he_eq : e₁ = e₂ :=
        (Finset.orderEmbOfFin_unique hc₁
          (fun r ↦ Finset.mem_image_of_mem e₁ (Finset.mem_univ r)) hm₁).trans
        (Finset.orderEmbOfFin_unique hc₁
          (fun r ↦ himg ▸ Finset.mem_image_of_mem e₂ (Finset.mem_univ r)) hm₂).symm
      have hocc_eq : ∀ r : Fin (m' + 1), occSpotVal g₁ r = occSpotVal g₂ r :=
        fun r ↦ congrArg Fin.val (congrFun he_eq r)
      have hg_eq : g₁ = g₂ := by
        funext t
        refine Fin.cases ?_ (fun r ↦ ?_) t
        · rw [← occSpotVal_zero g₁, ← occSpotVal_zero g₂, hocc_eq 0]
        · refine Fin.lastCases ?_ (fun i ↦ ?_) r
          · have hl : (Fin.last m').succ = Fin.last (m' + 1) := Fin.ext (by simp)
            rw [hl]
            have h1 := occSpotVal_last_add g₁; have h2 := occSpotVal_last_add g₂
            rw [hg₁] at h1; rw [hg₂, ← hocc_eq (Fin.last m')] at h2; omega
          · have hcs : i.castSucc.succ = i.succ.castSucc := Fin.ext (by simp)
            rw [hcs]
            have h1 := occSpotVal_succ g₁ i; have h2 := occSpotVal_succ g₂ i
            rw [hocc_eq i.succ, hocc_eq i.castSucc] at h1; omega
      subst hg_eq
      refine Prod.ext (Equiv.ext fun r ↦ ?_) rfl
      have hs₁ := (wordOfPermGaps_eq_some_iff σ₁ g₁ (e₁ r) (σ₁ r)).mpr (by simp [e₁])
      rw [heq] at hs₁
      have hs₂ := (wordOfPermGaps_eq_some_iff σ₂ g₁ (e₁ r) (σ₂ r)).mpr (by simp [e₁])
      exact Option.some.inj (hs₁.symm.trans hs₂)
    · obtain ⟨hperm, hle_π⟩ := (mem_mnOutcomesExact_iff_card_forcedLucky_le hm hmn hkm π).mp hπ
      let Occ := Finset.univ.filter fun s : Fin n ↦ (π s).isSome
      have hOcc_compl : Occ = (Finset.univ.filter fun s : Fin n ↦ π s = none)ᶜ := by
        ext s; simp [Occ, Option.isSome_iff_ne_none]
      have hOcc_card : Occ.card = m' + 1 := by
        rw [hOcc_compl, Finset.card_compl, Fintype.card_fin,
          card_filter_none_of_mem_mnMultisetPerms hperm]; omega
      let eOcc : Fin (m' + 1) ≃o Occ := Occ.orderIsoOfFin hOcc_card
      let σ_fun : Fin (m' + 1) → Fin (m' + 1) :=
        fun r ↦ (π (eOcc r).1).get (Finset.mem_filter.mp (eOcc r).2).2
      have hσ_bij : Function.Bijective σ_fun := by
        rw [Fintype.bijective_iff_injective_and_card]
        refine ⟨fun r₁ r₂ h ↦ ?_, rfl⟩
        have h1 : π (eOcc r₁).1 = some (σ_fun r₁) := (Option.some_get _).symm
        have h2 : π (eOcc r₂).1 = some (σ_fun r₂) := (Option.some_get _).symm
        rw [h] at h1
        obtain ⟨_, _, huniq⟩ := mem_mnMultisetPerms.mp hperm (σ_fun r₂)
        exact eOcc.injective (Subtype.ext ((huniq _ h1).trans (huniq _ h2).symm))
      let σ : Equiv.Perm (Fin (m' + 1)) := Equiv.ofBijective σ_fun hσ_bij
      let g : Fin (m' + 2) → ℕ :=
        Fin.cases (eOcc 0).1.1
          (Fin.lastCases (n - 1 - (eOcc (Fin.last m')).1.1)
            fun i ↦ (eOcc i.succ).1.1 - (eOcc i.castSucc).1.1 - 1)
      have hocc_val : ∀ r : Fin (m' + 1), occSpotVal g r = (eOcc r).1.1 := fun r ↦ by
        induction r using Fin.induction with
        | zero => rw [occSpotVal_zero]; simp [g]
        | succ i ih =>
          rw [occSpotVal_succ, ih]
          have hlt := Fin.lt_def.mp (eOcc.lt_iff_lt.mpr (Fin.castSucc_lt_succ (i := i)))
          have hcs : i.succ.castSucc = i.castSucc.succ := Fin.ext (by simp)
          have hgi : g i.succ.castSucc = (eOcc i.succ).1.1 - (eOcc i.castSucc).1.1 - 1 := by
            dsimp only [g]
            rw [hcs, Fin.cases_succ, Fin.lastCases_castSucc]
          rw [hgi]; omega
      have hg_sum : ∑ t : Fin (m' + 2), g t = N := by
        have hlast := occSpotVal_last_add g
        rw [hocc_val (Fin.last m')] at hlast
        have hl : Fin.last (m' + 1) = (Fin.last m').succ := Fin.ext (by simp)
        have hglast : g (Fin.last (m' + 1)) = n - 1 - (eOcc (Fin.last m')).1.1 := by
          dsimp only [g]
          rw [hl, Fin.cases_succ, Fin.lastCases_last]
        rw [hglast] at hlast
        have := (eOcc (Fin.last m')).1.2
        dsimp [N]; omega
      have hword_eq : wordOfPermGaps σ g = π := by
        funext s
        cases hs : π s with
        | none =>
          rw [wordOfPermGaps_eq_none_iff]
          intro r hr
          rw [hocc_val r] at hr
          have hs_occ : (eOcc r).1 = s := Fin.ext hr
          have his := (Finset.mem_filter.mp (eOcc r).2).2
          rw [hs_occ, hs] at his; simp at his
        | some c =>
          have hs_mem : s ∈ Occ := Finset.mem_filter.mpr ⟨Finset.mem_univ s, by simp [hs]⟩
          let r := eOcc.symm ⟨s, hs_mem⟩
          have hσr : σ r = c := by
            change (π (eOcc r).1).get _ = c
            simp [r, hs]
          refine (wordOfPermGaps_eq_some_iff σ g s c).mpr ?_
          rw [← hσr, σ.symm_apply_apply, hocc_val r]
          simp [r]
      refine ⟨(σ, g), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ σ,
        Finset.mem_piAntidiag.mpr ⟨hg_sum, fun _ _ ↦ Finset.mem_univ _⟩⟩, ?_⟩, hword_eq⟩
      have hfc := card_mnForcedLucky_wordOfPermGaps hmn σ hg_sum
      rw [hword_eq] at hfc; dsimp only; omega
  rw [hbij]
  have hpart_σ : Pairs.card =
      ∑ σ : Equiv.Perm (Fin (m' + 1)),
        (if σ.descentCount < k then
          (((Finset.univ : Finset (Fin (m' + 2))).piAntidiag N).filter
            fun g ↦ (gapAsc σ g).card < k - σ.descentCount).card
        else 0) := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    split_ifs with hlt
    · rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      dsimp only
      exact if_congr (by omega) rfl rfl
    · refine Finset.sum_eq_zero fun g _ ↦ ?_
      dsimp only
      split_ifs <;> omega
  rw [hpart_σ]
  have hinner_σ : ∀ (σ : Equiv.Perm (Fin (m' + 1))), σ.descentCount < k →
      (((Finset.univ : Finset (Fin (m' + 2))).piAntidiag N).filter
        fun g ↦ (gapAsc σ g).card < k - σ.descentCount).card =
      ∑ d ∈ Finset.range (k - σ.descentCount),
        (m' + 1 - σ.descentCount - 1).choose d *
          (n - (m' + 1) + σ.descentCount + 1).choose (σ.descentCount + 1 + d) := by
    intro σ hlt
    let D : Finset (Fin m') := Finset.univ.filter fun i : Fin m' ↦ σ i.succ < σ i.castSucc
    have hD_card : D.card = σ.descentCount := (Equiv.Perm.descentCount_succ_eq_card_filter σ).symm
    let Comp := (Finset.univ : Finset (Fin m')) \ D
    have hComp_card : Comp.card = m' + 1 - σ.descentCount - 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hD_card]
      omega
    let TargetS := (Finset.range (k - σ.descentCount)).biUnion Comp.powersetCard
    have hmaps_S : ∀ g ∈ (((Finset.univ : Finset (Fin (m' + 2))).piAntidiag N).filter
        fun g ↦ (gapAsc σ g).card < k - σ.descentCount), gapAsc σ g ∈ TargetS := by
      intro g hg
      have hlt_g := (Finset.mem_filter.mp hg).2
      refine Finset.mem_biUnion.mpr ⟨(gapAsc σ g).card, Finset.mem_range.mpr hlt_g,
        Finset.mem_powersetCard.mpr ⟨fun i hi ↦ Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ i, fun hiD ↦ (Finset.mem_filter.mp hi).2.1
            (Finset.mem_filter.mp hiD).2⟩, rfl⟩⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps_S]
    have hfilter_collapse : ∀ S ∈ TargetS,
        ((((Finset.univ : Finset (Fin (m' + 2))).piAntidiag N).filter
          fun g ↦ (gapAsc σ g).card < k - σ.descentCount).filter
            fun g ↦ gapAsc σ g = S).card =
        (n - (m' + 1) + σ.descentCount + 1).choose (σ.descentCount + 1 + S.card) := by
      intro S hS
      obtain ⟨d, hd, hSpow⟩ := Finset.mem_biUnion.mp hS
      obtain ⟨hSsub, rfl⟩ := Finset.mem_powersetCard.mp hSpow
      have hd_lt := Finset.mem_range.mp hd
      have hfeq : ((((Finset.univ : Finset (Fin (m' + 2))).piAntidiag N).filter
          fun g ↦ (gapAsc σ g).card < k - σ.descentCount).filter
            fun g ↦ gapAsc σ g = S) =
          (((Finset.univ : Finset (Fin (m' + 2))).piAntidiag N).filter
            fun g ↦ gapAsc σ g = S) := by
        ext g; simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨⟨h1, h3 ▸ hd_lt⟩, h3⟩⟩
      rw [hfeq, card_filter_gapAsc_eq N σ hSsub]
    rw [Finset.sum_congr rfl hfilter_collapse,
      Finset.sum_biUnion (fun d₁ _ d₂ _ hne ↦ by
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro S h₁ h₂
        exact hne ((Finset.mem_powersetCard.mp h₁).2.symm.trans (Finset.mem_powersetCard.mp h₂).2))]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.sum_congr rfl (g := fun _ ↦
        (n - (m' + 1) + σ.descentCount + 1).choose (σ.descentCount + 1 + d))
      (fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2]),
      Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, hComp_card]
  have hsum_eq : (∑ σ : Equiv.Perm (Fin (m' + 1)),
      if σ.descentCount < k then
        (((Finset.univ : Finset (Fin (m' + 2))).piAntidiag N).filter
          fun g ↦ (gapAsc σ g).card < k - σ.descentCount).card
      else 0) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (m' + 1)) ↦ σ.descentCount < k),
        ∑ d ∈ Finset.range (k - σ.descentCount),
          (m' + 1 - σ.descentCount - 1).choose d *
            (n - (m' + 1) + σ.descentCount + 1).choose (σ.descentCount + 1 + d) := by
    rw [← Finset.sum_filter]
    exact Finset.sum_congr rfl fun σ hσ ↦ hinner_σ σ (Finset.mem_filter.mp hσ).2
  rw [hsum_eq, ← Finset.sum_fiberwise_of_maps_to
    (t := Finset.range k) (g := Equiv.Perm.descentCount)
    (fun σ hσ ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hσ).2)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < k := Finset.mem_range.mp hj
  have hfeq : ((Finset.univ.filter fun σ : Equiv.Perm (Fin (m' + 1)) ↦ σ.descentCount < k).filter
      fun σ ↦ σ.descentCount = j) =
      Finset.univ.filter fun σ : Equiv.Perm (Fin (m' + 1)) ↦ σ.descentCount = j := by
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hj_lt, h⟩⟩
  rw [hfeq, Finset.sum_congr rfl (g := fun _ ↦ ∑ d ∈ Finset.range (k - j),
      (m' + 1 - j - 1).choose d * (n - (m' + 1) + j + 1).choose (j + 1 + d))
    (fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]),
    Finset.sum_const, smul_eq_mul, mul_comm,
    Equiv.Perm.card_filter_descentCount_eq_eulerianNumber]

/-! ### Classical `m = n` specialization -/

/-- The finset of classical parking outcomes in `Equiv.Perm (Fin n)` realizable by a lucky car
set of cardinality `k`. -/
noncomputable def classicalOutcomesExact (n k : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard k).biUnion (classicalOutcomeSet n)

/-- Definitional unfolding of `classicalOutcomesExact`. -/
theorem classicalOutcomesExact_def (n k : ℕ) :
    classicalOutcomesExact n k =
      ((Finset.univ : Finset (Fin n)).powersetCard k).biUnion (classicalOutcomeSet n) := by rfl

/-- Membership characterization for `classicalOutcomesExact`. -/
@[simp, grind =]
theorem mem_classicalOutcomesExact {n k : ℕ} {π : Equiv.Perm (Fin n)} :
    π ∈ classicalOutcomesExact n k ↔
      ∃ I : Finset (Fin n), I.card = k ∧ π ∈ classicalOutcomeSet n I := by
  simp [classicalOutcomesExact_def]

/-- At `m = n` (`1 ≤ n`, `k ≤ n`), the number of `(n, n)`-parking outcomes with `k` lucky cars
simplifies to the Eulerian prefix sum `∑ j ∈ Finset.range k, n.eulerianNumber j`. -/
theorem card_mnOutcomesExact_self {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n) :
    (mnOutcomesExact n n k).card = ∑ j ∈ Finset.range k, n.eulerianNumber j := by
  rw [card_mnOutcomesExact hn le_rfl hkn]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < k := Finset.mem_range.mp hj
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k - j ≠ 0)
  rw [hr, Finset.sum_range_succ', Nat.sub_self, zero_add, Nat.choose_zero_right, add_zero,
    Nat.choose_self, one_mul]
  have hzero : ∑ d ∈ Finset.range r,
      (n - j - 1).choose (d + 1) * (j + 1).choose (j + 1 + (d + 1)) = 0 :=
    Finset.sum_eq_zero fun d _ ↦ by
      rw [Nat.choose_eq_zero_of_lt (by omega : j + 1 < j + 1 + (d + 1)), mul_zero]
  rw [hzero, zero_add, one_mul]

/-- For `1 ≤ n` and `k ≤ n`, the number of classical parking outcomes of length `n` realizable
with `k` lucky cars equals `∑ j ∈ Finset.range k, n.eulerianNumber j`. -/
theorem card_classicalOutcomesExact {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n) :
    (classicalOutcomesExact n k).card = ∑ j ∈ Finset.range k, n.eulerianNumber j := by
  rw [← card_mnOutcomesExact_self hn hkn]
  refine Finset.card_bij (fun π _ s ↦ some (π s))
    (fun π hπ ↦ ?_) (fun π₁ _ π₂ _ h ↦ Equiv.ext fun s ↦ Option.some.inj (congrFun h s))
    (fun w hw ↦ ?_)
  · obtain ⟨I, rfl, hI⟩ := mem_classicalOutcomesExact.mp hπ
    obtain ⟨h1, h3⟩ := (mem_classicalOutcomeSet_iff_one_three hn I π).mp hI
    refine mem_mnOutcomesExact.mpr ⟨I, rfl,
      (mem_mnOutcomeSet_iff_one_three hn le_rfl I _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · rw [mem_mnMultisetPerms]
      exact fun c ↦ ⟨π.symm c, by simp, fun s hs ↦ by
        simpa using congrArg π.symm (Option.some.inj hs)⟩
    · intro c hc; exact (Option.some.inj hc) ▸ h1
    · intro s _ _ hn; cases hn
    · intro s hs c₁ c₂ hs₁ hs₂ hlt
      cases Option.some.inj hs₁; cases Option.some.inj hs₂
      exact h3 s hs hlt
  · obtain ⟨I, rfl, hI⟩ := mem_mnOutcomesExact.mp hw
    obtain ⟨hperm, h1a, _, h3⟩ := (mem_mnOutcomeSet_iff_one_three hn le_rfl I w).mp hI
    have hnot_none : ∀ s : Fin n, (w s).isSome := fun s ↦ by
      rw [Option.isSome_iff_ne_none]; intro hns
      have hcard := card_filter_none_of_mem_mnMultisetPerms hperm
      rw [Nat.sub_self, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard
      exact hcard (Finset.mem_univ s) hns
    let f : Fin n → Fin n := fun s ↦ (w s).get (hnot_none s)
    have hf_bij : Function.Bijective f := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun s₁ s₂ heq ↦ ?_, rfl⟩
      have h1 : w s₁ = some (f s₁) := (Option.some_get _).symm
      have h2 : w s₂ = some (f s₂) := (Option.some_get _).symm
      rw [heq] at h1
      obtain ⟨_, _, huniq⟩ := mem_mnMultisetPerms.mp hperm (f s₂)
      exact (huniq s₁ h1).trans (huniq s₂ h2).symm
    let π : Equiv.Perm (Fin n) := Equiv.ofBijective f hf_bij
    have hw_eq : (fun s ↦ some (π s)) = w := funext fun s ↦ Option.some_get (hnot_none s)
    refine ⟨π, mem_classicalOutcomesExact.mpr ⟨I, rfl,
      (mem_classicalOutcomeSet_iff_one_three hn I π).mpr ⟨?_, ?_⟩⟩, hw_eq⟩
    · exact h1a (π ⟨0, hn⟩) (congrFun hw_eq ⟨0, hn⟩).symm
    · intro s hs hlt
      exact h3 s hs (π s) (π ⟨s.1 + 1, hs⟩)
        (congrFun hw_eq s).symm (congrFun hw_eq ⟨s.1 + 1, hs⟩).symm hlt

/-- For `1 ≤ n` and `k ≤ n`, the number of classical parking outcomes of length `n` realizable
with `k` lucky cars equals the number of permutations in `Equiv.Perm (Fin n)` with fewer than
`k` descents. -/
theorem card_classicalOutcomesExact_eq_card_descentCount_lt {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n) :
    (classicalOutcomesExact n k).card =
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π.descentCount < k).card := by
  rw [card_classicalOutcomesExact hn hkn,
    Finset.card_eq_sum_card_fiberwise (t := Finset.range k) (f := Equiv.Perm.descentCount)
      (fun π hπ ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hπ).2)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < k := Finset.mem_range.mp hj
  have hfeq : ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π.descentCount < k).filter
      fun π ↦ π.descentCount = j) =
      Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π.descentCount = j := by
    ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hj_lt, h⟩⟩
  rw [hfeq, Equiv.Perm.card_filter_descentCount_eq_eulerianNumber]

end EnumerationSizeK

end Papers.arxiv_2508_13917
