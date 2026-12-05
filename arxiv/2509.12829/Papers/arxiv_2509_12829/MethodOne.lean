module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yorick Herrmann, Connor Hill, Merlin
   Phillips, Daniel Flores, Steven J. Miller, Steven Senger, "Additional Constructions of
   Sequences of Alternating Sum and Difference Dominated Sets", arXiv:2509.12829 (v1),
   https://arxiv.org/abs/2509.12829v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12829.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Non-Filling-In Method 1 for Alternating Sum- and Difference-Dominated Chains

This module formalizes under standard Lean axioms the first non-filling-in construction of
alternating MSTD/MDTS chains from Herrmann, Hill, Phillips, Flores, Miller, and Senger,
*Additional Constructions of Sequences of Alternating Sum and Difference Dominated Sets*
(`arXiv:2509.12829v1`).

Given an initial MSTD set `A₁ ⊆ ℤ≥0` containing `0` and a modulus `n > max A₁`, Method 1 defines a
1-indexed tower `methodOneSeq A₁ n` by adjoining the singleton `{l * n}` at even steps `2 * l` and
the translated copy `A₁ + {l * n}` at odd steps `2 * l + 1`. Under equal residue counts of
`A₁ + A₁` and `A₁ - A₁` modulo `n` together with the fringe inequality `|A₁ + A₁| - |A₁ - A₁| <
2 * y - x - 1`, the resulting chain strictly increases without filling in missing interior elements
and alternates indefinitely between MSTD odd terms and MDTS even terms, with linear cardinality and
diameter growth across consecutive MSTD sets.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2509_12829`:

* `modUniqueCount`, `modUniqueCount_def`, `methodOneNewSums`, `methodOneNewSums_def`,
  `methodOneNewDiffs`, `methodOneNewDiffs_def`: residue-class count modulo `n` and new-sum /
  new-difference parameters `x` and `y`.
* `methodOneSeq`, `methodOneSeq_zero`, `methodOneSeq_one`, `methodOneSeq_two_mul`,
  `methodOneSeq_two_mul_add_one`, `methodOneSeq_two_mul_add_one_eq_even_union`,
  `methodOneSeq_odd_eq_add_range`: 1-indexed Method 1 sequence recurrence and closed-form block
  sumset representation at odd indices.
* `card_add_self_methodOneSeq_odd`, `card_sub_self_methodOneSeq_odd`,
  `methodOneSeq_odd_imbalance_eq`, `card_add_self_methodOneSeq_even`,
  `card_sub_self_methodOneSeq_even`: exact sumset and difference-set cardinality recurrences at odd
  and even steps under `0 ∈ A₁`, `∀ a ∈ A₁, 0 ≤ a`, and `max A₁ < n`.
* `methodOne_isAlternatingChain`, `methodOne_isNonFillingIn`, `methodOneSeq_even_sdiff_odd`,
  `methodOneSeq_odd_sdiff_even_subset`, `card_methodOneSeq_odd`, `card_methodOneSeq_even`,
  `setDiameter_methodOneSeq_odd`, `setDiameter_methodOneSeq_even`, `setDensity_methodOneSeq_odd`:
  alternating chain theorem, non-filling-in property, step differences, and linear cardinality and
  diameter formulas.
* `shiftedConwayNeg`, `shiftedConwayNeg_def`, `shiftedConwayNeg_counterexample`: negative-element
  translation `conwaySet + {-14}` with `n = 3` satisfying every literal hypothesis of the
  unrepaired statement while failing both `IsMSTD (A₃)` (`#(A₃ + A₃) = #(A₃ - A₃) = 33`) and
  `IsNonFillingIn`.
* `conway_methodOne_isAlternatingChain_17`, `conway_methodOne_isNonFillingIn_17`,
  `conway_methodOne_isAlternatingChain_18`, `conway_methodOne_isAlternatingChain_20`,
  `conway_methodOne_table_17`, `modUniqueCount_add_self_eq_of_two_mul_max_lt`,
  `modUniqueCount_sub_self_eq_of_two_mul_max_lt`, `modUniqueCount_ne_of_two_mul_max_lt`: Conway
  benchmarks for `n ∈ {17, 18, 20}`, exact verification of the first seven terms for `n = 17`, and
  impossibility of the equal-residue condition when `n > 2 * max A₁`.

## Source correspondence

Corresponds to `AdditionalConstructionsOfAlternatingSequences.tex`,
Subsection 2.1 (lines 167–345):

* Theorem 2.1 (`\label{NFIMethod1Theorem}`, lines 172–293), including
  `\eqref{Sec3Method1EqualDiffBWsSumAndDiff}` (line 262), `\eqref{+x+1}` (line 269), and line 279:
  `modUniqueCount`, `methodOneNewSums`, `methodOneNewDiffs`, `methodOneSeq`,
  `card_add_self_methodOneSeq_odd`, `card_sub_self_methodOneSeq_odd`,
  `methodOneSeq_odd_imbalance_eq`, `card_add_self_methodOneSeq_even`,
  `card_sub_self_methodOneSeq_even`, `methodOne_isAlternatingChain`.
* Non-filling-in verification (lines 295–306):
  `methodOneSeq_even_sdiff_odd`, `methodOneSeq_odd_sdiff_even_subset`, `methodOne_isNonFillingIn`.
* Conway example, Table 2.2, and linear growth (lines 308–340):
  `conway_methodOne_isAlternatingChain_17`, `conway_methodOne_isNonFillingIn_17`,
  `conway_methodOne_table_17`, `card_methodOneSeq_odd`, `card_methodOneSeq_even`,
  `setDiameter_methodOneSeq_odd`, `setDiameter_methodOneSeq_even`.
* Closing remark on `n = 17, 18, 20` and `n > 2 * max A₁` (lines 341–345):
  `conway_methodOne_isAlternatingChain_18`, `conway_methodOne_isAlternatingChain_20`,
  `modUniqueCount_add_self_eq_of_two_mul_max_lt`, `modUniqueCount_sub_self_eq_of_two_mul_max_lt`,
  `modUniqueCount_ne_of_two_mul_max_lt`.

## Formalization Notes

* In `arXiv:2509.12829v1`, Theorem 2.1 (`\label{NFIMethod1Theorem}`, lines 172–186) states only that
  `A₁` is an MSTD set with `0 ∈ A₁` and `n > max A₁`, omitting nonnegativity `∀ a ∈ A₁, 0 ≤ a`.
  When `A₁` contains negative integers, `A₁ + A₁` need not lie in `[0, 2 * n - 2]` (used at line
  212 to limit each residue class modulo `n` to at most two sums in `A₁ + A₁`), and shifted copies
  `A₁ + {l * n}` can land inside `[min A₁, max A₁]`. Specifically, `shiftedConwayNeg =
  conwaySet + {-14} = {-14, -12, -11, -10, -7, -3, -2, 0}` with `n = 3` satisfies `IsMSTD A₁`,
  `0 ∈ A₁`, `max A₁ = 0 < 3`, `modUniqueCount (A₁ + A₁) 3 = modUniqueCount (A₁ - A₁) 3 = 3`, and
  `|A₁ + A₁| - |A₁ - A₁| = 1 < 2 * 4 - 3 - 1 = 4`, yet `A₃` is sum-difference balanced (`33 = 33`,
  not MSTD) and `-9 ∈ [-14, 0] \ A₁` enters `A₃` (`shiftedConwayNeg_counterexample`). Adding
  `∀ a ∈ A₁, 0 ≤ a` makes all step formulas and `methodOne_isAlternatingChain` exact.
* Line 198 writes `|A₂ - A₂| = |A₁ + A₁| + 2y` with a typographical `+` in place of `-`; the
  immediately following display at line 202 and the general formula at line 279 use the intended
  `|A₁ - A₁| + 2y` (`card_sub_self_methodOneSeq_even`).
-/

@[expose] public section

open Finset
open PaperLib.Finset (Icc_add_Icc_int)
open scoped Pointwise

namespace Papers.arxiv_2509_12829

/-! ### Method 1 Parameters and Sequence Recurrence -/

/-- Number of distinct Euclidean residue classes modulo `n` represented by `S : Finset ℤ`. -/
def modUniqueCount (S : Finset ℤ) (n : ℤ) : ℕ :=
  #(S.image (fun z ↦ z % n))

/-- Definitional unfolding of `modUniqueCount`. -/
theorem modUniqueCount_def (S : Finset ℤ) (n : ℤ) :
    modUniqueCount S n = #(S.image (fun z ↦ z % n)) :=
  rfl

/-- Number of elements `a ∈ A₁` such that `n + a ∉ A₁ + A₁`. -/
def methodOneNewSums (A₁ : Finset ℤ) (n : ℤ) : ℕ :=
  #{a ∈ A₁ | n + a ∉ A₁ + A₁}

/-- Definitional unfolding of `methodOneNewSums`. -/
theorem methodOneNewSums_def (A₁ : Finset ℤ) (n : ℤ) :
    methodOneNewSums A₁ n = #{a ∈ A₁ | n + a ∉ A₁ + A₁} :=
  rfl

/-- Number of elements `b ∈ A₁` such that `n - b ∉ A₁ - A₁`. -/
def methodOneNewDiffs (A₁ : Finset ℤ) (n : ℤ) : ℕ :=
  #{b ∈ A₁ | n - b ∉ A₁ - A₁}

/-- Definitional unfolding of `methodOneNewDiffs`. -/
theorem methodOneNewDiffs_def (A₁ : Finset ℤ) (n : ℤ) :
    methodOneNewDiffs A₁ n = #{b ∈ A₁ | n - b ∉ A₁ - A₁} :=
  rfl

/-- The 1-indexed sequence of finite integer sets generated from an initial set `A₁` and modulus
`n` by adjoining `{l * n}` at even indices `2 * l` (`1 ≤ l`) and `A₁ + {l * n}` at odd indices
`2 * l + 1` (`1 ≤ l`), with `0 ↦ ∅` and `1 ↦ A₁`. -/
def methodOneSeq (A₁ : Finset ℤ) (n : ℤ) : ℕ → Finset ℤ
  | 0 => ∅
  | 1 => A₁
  | k + 2 =>
    if (k + 2) % 2 = 0 then
      methodOneSeq A₁ n (k + 1) ∪ {(((k + 2) / 2 : ℕ) : ℤ) * n}
    else
      methodOneSeq A₁ n k ∪ (A₁ + {(((k + 2) / 2 : ℕ) : ℤ) * n})

/-- Value of `methodOneSeq` at unused index `0`. -/
@[simp, grind =]
theorem methodOneSeq_zero (A₁ : Finset ℤ) (n : ℤ) : methodOneSeq A₁ n 0 = ∅ :=
  rfl

/-- Initial set of `methodOneSeq` at index `1`. -/
@[simp, grind =]
theorem methodOneSeq_one (A₁ : Finset ℤ) (n : ℤ) : methodOneSeq A₁ n 1 = A₁ :=
  rfl

/-- Even-step recurrence `methodOneSeq A₁ n (2 * l) = methodOneSeq A₁ n (2 * l - 1) ∪ {l * n}`
for `1 ≤ l`. -/
theorem methodOneSeq_two_mul (A₁ : Finset ℤ) (n : ℤ) {l : ℕ} (hl : 1 ≤ l) :
    methodOneSeq A₁ n (2 * l) = methodOneSeq A₁ n (2 * l - 1) ∪ {(l : ℤ) * n} := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl
  have h2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  have h1 : 2 * (m + 1) = (2 * m) + 2 := by omega
  have hmod : (2 * m + 2) % 2 = 0 := by omega
  have hdiv : (2 * m + 2) / 2 = m + 1 := by omega
  rw [h2, h1, methodOneSeq]
  split_ifs
  rw [hdiv]

/-- Odd-step recurrence
`methodOneSeq A₁ n (2 * l + 1) = methodOneSeq A₁ n (2 * l - 1) ∪ (A₁ + {l * n})` for `1 ≤ l`. -/
theorem methodOneSeq_two_mul_add_one (A₁ : Finset ℤ) (n : ℤ) {l : ℕ} (hl : 1 ≤ l) :
    methodOneSeq A₁ n (2 * l + 1) =
      methodOneSeq A₁ n (2 * l - 1) ∪ (A₁ + {(l : ℤ) * n}) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl
  have h2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  have h1 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
  have hdiv : (2 * m + 1 + 2) / 2 = m + 1 := by omega
  rw [h2, h1, methodOneSeq]
  split_ifs
  · omega
  · rw [hdiv]

/-- When `0 ∈ A₁`, adjoining `A₁ + {l * n}` to `methodOneSeq A₁ n (2 * l - 1)` coincides with
adjoining `A₁ + {l * n}` to `methodOneSeq A₁ n (2 * l)`. -/
theorem methodOneSeq_two_mul_add_one_eq_even_union {A₁ : Finset ℤ} {n : ℤ} (h0 : (0 : ℤ) ∈ A₁)
    {l : ℕ} (hl : 1 ≤ l) :
    methodOneSeq A₁ n (2 * l + 1) =
      methodOneSeq A₁ n (2 * l) ∪ (A₁ + {(l : ℤ) * n}) := by
  rw [methodOneSeq_two_mul_add_one A₁ n hl, methodOneSeq_two_mul A₁ n hl, union_assoc]
  congr 1
  ext z
  simp only [mem_union, mem_singleton, mem_add]
  constructor
  · intro hz
    exact Or.inr hz
  · rintro (rfl | hz)
    · exact ⟨0, h0, (l : ℤ) * n, rfl, zero_add _⟩
    · exact hz

/-- Closed-form block decomposition of odd-indexed terms:
`methodOneSeq A₁ n (2 * l + 1) = A₁ + {0, n, ..., l * n}`. -/
theorem methodOneSeq_odd_eq_add_range (A₁ : Finset ℤ) (n : ℤ) (l : ℕ) :
    methodOneSeq A₁ n (2 * l + 1) = A₁ + (range (l + 1)).image (fun k : ℕ ↦ (k : ℤ) * n) := by
  induction l with
  | zero =>
    ext z
    simp [mem_add]
  | succ m ih =>
    rw [methodOneSeq_two_mul_add_one A₁ n (by omega)]
    have hprev : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [hprev, ih]
    conv_rhs => rw [range_add_one, image_insert, insert_eq]
    ext z
    simp only [mem_union, mem_add, mem_singleton]
    constructor
    · rintro (⟨a, ha, b, hb, rfl⟩ | ⟨a, ha, b, rfl, rfl⟩)
      · exact ⟨a, ha, b, Or.inr hb, rfl⟩
      · exact ⟨a, ha, ((m + 1 : ℕ) : ℤ) * n, Or.inl rfl, rfl⟩
    · rintro ⟨a, ha, b, rfl | hb, rfl⟩
      · exact Or.inr ⟨a, ha, ((m + 1 : ℕ) : ℤ) * n, rfl, rfl⟩
      · exact Or.inl ⟨a, ha, b, hb, rfl⟩

/-! ### Quotient-Residue Fiber Counting for Block Sumsets and Difference Sets -/

private lemma range_mul_eq_dilateSet_Icc (n : ℤ) (l : ℕ) :
    (range (l + 1)).image (fun k : ℕ ↦ (k : ℤ) * n) = dilateSet n (Icc 0 (l : ℤ)) := by
  ext z
  simp only [mem_image, mem_range, mem_dilateSet, mem_Icc]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨(k : ℤ), ⟨Nat.cast_nonneg k, by omega⟩, by ring⟩
  · rintro ⟨j, ⟨hj0, hjl⟩, rfl⟩
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hj0
    exact ⟨k, by omega, by ring⟩

private lemma dilateSet_add_dilateSet (n : ℤ) (X Y : Finset ℤ) :
    dilateSet n X + dilateSet n Y = dilateSet n (X + Y) := by
  ext z
  simp only [mem_add, mem_dilateSet]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, by ring⟩
  · rintro ⟨s, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨n * x, ⟨x, hx, rfl⟩, n * y, ⟨y, hy, rfl⟩, by ring⟩

private lemma dilateSet_sub_dilateSet (n : ℤ) (X Y : Finset ℤ) :
    dilateSet n X - dilateSet n Y = dilateSet n (X - Y) := by
  ext z
  simp only [mem_sub, mem_dilateSet]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x - y, ⟨x, hx, y, hy, rfl⟩, by ring⟩
  · rintro ⟨d, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨n * x, ⟨x, hx, rfl⟩, n * y, ⟨y, hy, rfl⟩, by ring⟩

private lemma add_add_add_comm_finset (A B C D : Finset ℤ) :
    (A + B) + (C + D) = (A + C) + (B + D) := by
  ext z
  simp only [mem_add]
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, _, ⟨c, hc, d, hd, rfl⟩, rfl⟩
    exact ⟨a + c, ⟨a, ha, c, hc, rfl⟩, b + d, ⟨b, hb, d, hd, rfl⟩, by ring⟩
  · rintro ⟨_, ⟨a, ha, c, hc, rfl⟩, _, ⟨b, hb, d, hd, rfl⟩, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, c + d, ⟨c, hc, d, hd, rfl⟩, by ring⟩

private lemma add_sub_add_comm_finset (A B C D : Finset ℤ) :
    (A + B) - (C + D) = (A - C) + (B - D) := by
  ext z
  simp only [mem_add, mem_sub]
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, _, ⟨c, hc, d, hd, rfl⟩, rfl⟩
    exact ⟨a - c, ⟨a, ha, c, hc, rfl⟩, b - d, ⟨b, hb, d, hd, rfl⟩, by ring⟩
  · rintro ⟨_, ⟨a, ha, c, hc, rfl⟩, _, ⟨b, hb, d, hd, rfl⟩, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, c + d, ⟨c, hc, d, hd, rfl⟩, by ring⟩

private lemma card_singleton_add_Icc (q a : ℤ) (K : ℕ) :
    #(({q} : Finset ℤ) + Icc a (a + (K : ℤ))) = 1 + K := by
  have hsingle : ({q} : Finset ℤ) = Icc q q := by ext x; simp
  rw [hsingle, Icc_add_Icc_int le_rfl (by omega)]
  have hc : (#(Icc (q + a) (q + (a + (K : ℤ)))) : ℤ) = 1 + (K : ℤ) := by
    rw [Int.card_Icc_of_le _ _ (by omega)]; ring
  omega

/-- Adding a discrete interval `Icc a (a + K)` to any nonempty subset `Q₀ ⊆ {m, m + 1}` increases
cardinality by `K`. -/
private lemma card_add_Icc_of_subset_pair {Q₀ : Finset ℤ} {m : ℤ} (hne : Q₀.Nonempty)
    (hsub : Q₀ ⊆ {m, m + 1}) (a : ℤ) (K : ℕ) :
    #(Q₀ + Icc a (a + (K : ℤ))) = #Q₀ + K := by
  by_cases hm : m ∈ Q₀
  · by_cases hm1 : m + 1 ∈ Q₀
    · have hQ : Q₀ = Icc m (m + 1) := by
        ext x; simp only [mem_Icc]; constructor
        · intro hx; have h := hsub hx; simp only [mem_insert, mem_singleton] at h; omega
        · intro ⟨h1, h2⟩
          rcases (by omega : x = m ∨ x = m + 1) with rfl | rfl
          · exact hm
          · exact hm1
      rw [hQ, Icc_add_Icc_int (by omega) (by omega)]
      have hc1 : (#(Icc m (m + 1)) : ℤ) = 2 := by rw [Int.card_Icc_of_le _ _ (by omega)]; ring
      have hc2 : (#(Icc (m + a) (m + 1 + (a + (K : ℤ)))) : ℤ) = 2 + (K : ℤ) := by
        rw [Int.card_Icc_of_le _ _ (by omega)]; ring
      omega
    · have hQ : Q₀ = {m} := by
        ext x; simp only [mem_singleton]; constructor
        · intro hx
          rcases mem_insert.mp (hsub hx) with rfl | h
          · rfl
          · exact False.elim (hm1 (mem_singleton.mp h ▸ hx))
        · rintro rfl; exact hm
      rw [hQ, card_singleton, card_singleton_add_Icc]
  · have hQ : Q₀ = {m + 1} := by
      obtain ⟨q, hq⟩ := hne
      have hm1 : m + 1 ∈ Q₀ := by
        rcases mem_insert.mp (hsub hq) with rfl | h
        · exact False.elim (hm hq)
        · exact mem_singleton.mp h ▸ hq
      ext x; simp only [mem_singleton]; constructor
      · intro hx
        rcases mem_insert.mp (hsub hx) with rfl | h
        · exact False.elim (hm hx)
        · exact mem_singleton.mp h
      · rintro rfl; exact hm1
    rw [hQ, card_singleton, card_singleton_add_Icc]

private lemma card_fiberwise_emod (S : Finset ℤ) (n : ℤ) :
    #S = ∑ r ∈ S.image (fun z ↦ z % n), #{z ∈ S | z % n = r} := by
  have hbi : S = (S.image (fun z ↦ z % n)).biUnion (fun r ↦ {z ∈ S | z % n = r}) := by
    ext z
    simp only [mem_biUnion, mem_image, mem_filter]
    constructor
    · intro hz
      exact ⟨z % n, ⟨z, hz, rfl⟩, hz, rfl⟩
    · rintro ⟨_, _, hz, _⟩
      exact hz
  conv_lhs => rw [hbi]
  refine card_biUnion fun r₁ _ r₂ _ hne ↦ disjoint_left.mpr fun z hz₁ hz₂ ↦ hne ?_
  rw [mem_filter] at hz₁ hz₂
  exact hz₁.2.symm.trans hz₂.2

/-- Master residue-fiber cardinality formula: if `0 < n` and all Euclidean quotients `t / n` for
`t ∈ T` lie in `{m, m + 1}`, then adding `n · Icc a (a + K)` increases `#T` by
`K * modUniqueCount T n`. -/
private lemma card_add_dilateSet_Icc {T : Finset ℤ} {n m : ℤ} (hn : 0 < n)
    (hq : ∀ t ∈ T, m ≤ t / n ∧ t / n ≤ m + 1) (a : ℤ) (K : ℕ) :
    #(T + dilateSet n (Icc a (a + (K : ℤ)))) = #T + K * modUniqueCount T n := by
  let U := T + dilateSet n (Icc a (a + (K : ℤ)))
  have hn_ne : n ≠ 0 := by omega
  have ha_mem : a ∈ Icc a (a + (K : ℤ)) := mem_Icc.mpr ⟨le_rfl, by omega⟩
  have himg : U.image (fun z ↦ z % n) = T.image (fun z ↦ z % n) := by
    ext r
    simp only [U, mem_image, mem_add, mem_dilateSet]
    constructor
    · rintro ⟨u, ⟨t, ht, _, ⟨k, _, rfl⟩, rfl⟩, rfl⟩
      exact ⟨t, ht, (Int.add_mul_emod_self_left t n k).symm⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨t + n * a, ⟨t, ht, n * a, ⟨a, ha_mem, rfl⟩, rfl⟩, ?_⟩
      exact Int.add_mul_emod_self_left t n a
  have hinj_ediv : ∀ (S : Finset ℤ) (r : ℤ),
      Set.InjOn (fun z : ℤ ↦ z / n) ↑{z ∈ S | z % n = r} := by
    intro S r z₁ hz₁ z₂ hz₂ hdiv
    dsimp only at hdiv
    have hz₁' := mem_filter.mp (mem_coe.mp hz₁)
    have hz₂' := mem_filter.mp (mem_coe.mp hz₂)
    have h₁ := Int.mul_ediv_add_emod z₁ n
    have h₂ := Int.mul_ediv_add_emod z₂ n
    rw [hdiv, hz₁'.2] at h₁
    rw [hz₂'.2] at h₂
    omega
  have hfiber : ∀ r ∈ T.image (fun z ↦ z % n),
      #{u ∈ U | u % n = r} = #{t ∈ T | t % n = r} + K := by
    intro r hr
    let FT := {t ∈ T | t % n = r}
    let FU := {u ∈ U | u % n = r}
    let QT := FT.image (fun z ↦ z / n)
    let QU := FU.image (fun z ↦ z / n)
    have hcT : #QT = #FT := card_image_of_injOn (hinj_ediv T r)
    have hcU : #QU = #FU := card_image_of_injOn (hinj_ediv U r)
    have hQU_eq : QU = QT + Icc a (a + (K : ℤ)) := by
      ext q
      simp only [QU, QT, FU, FT, U, mem_image, mem_filter, mem_add, mem_dilateSet]
      constructor
      · rintro ⟨u, ⟨⟨t, ht, _, ⟨k, hk, rfl⟩, rfl⟩, hmod⟩, rfl⟩
        have htmod : t % n = r := by rwa [Int.add_mul_emod_self_left] at hmod
        exact ⟨t / n, ⟨t, ⟨ht, htmod⟩, rfl⟩, k, hk, (Int.add_mul_ediv_left t k hn_ne).symm⟩
      · rintro ⟨_, ⟨t, ⟨ht, htmod⟩, rfl⟩, k, hk, rfl⟩
        refine ⟨t + n * k, ⟨⟨t, ht, n * k, ⟨k, hk, rfl⟩, rfl⟩, ?_⟩,
          Int.add_mul_ediv_left t k hn_ne⟩
        rw [Int.add_mul_emod_self_left, htmod]
    have hQT_ne : QT.Nonempty := by
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hr
      exact ⟨t / n, mem_image.mpr ⟨t, mem_filter.mpr ⟨ht, rfl⟩, rfl⟩⟩
    have hQT_sub : QT ⊆ {m, m + 1} := by
      intro q hqQT
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hqQT
      have hbounds := hq t (mem_filter.mp ht).1
      simp only [mem_insert, mem_singleton]
      omega
    rw [← hcU, ← hcT, hQU_eq]
    exact card_add_Icc_of_subset_pair hQT_ne hQT_sub a K
  rw [card_fiberwise_emod U n, himg, sum_congr rfl hfiber, sum_add_distrib,
    ← card_fiberwise_emod T n, sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm, modUniqueCount_def]

/-! ### Bounds and Exact Step Cardinality Identities -/

private lemma pos_of_max'_lt {A₁ : Finset ℤ} {n : ℤ} (h0 : (0 : ℤ) ∈ A₁)
    (hn : A₁.max' ⟨0, h0⟩ < n) : 0 < n := by
  have hle : 0 ≤ A₁.max' ⟨0, h0⟩ := le_max' A₁ 0 h0
  omega

private lemma mem_bounds_of_mem_base {A₁ : Finset ℤ} {n a : ℤ} (h0 : (0 : ℤ) ∈ A₁)
    (hnonneg : ∀ x ∈ A₁, 0 ≤ x) (hn : A₁.max' ⟨0, h0⟩ < n) (ha : a ∈ A₁) :
    0 ≤ a ∧ a ≤ n - 1 := by
  have hmax := le_max' A₁ a ha
  exact ⟨hnonneg a ha, by omega⟩

private lemma add_ediv_bounds {A₁ : Finset ℤ} {n s : ℤ} (h0 : (0 : ℤ) ∈ A₁)
    (hnonneg : ∀ x ∈ A₁, 0 ≤ x) (hn : A₁.max' ⟨0, h0⟩ < n) (hs : s ∈ A₁ + A₁) :
    0 ≤ s / n ∧ s / n ≤ 0 + 1 := by
  have hn_pos := pos_of_max'_lt h0 hn
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hs
  have ha' := mem_bounds_of_mem_base h0 hnonneg hn ha
  have hb' := mem_bounds_of_mem_base h0 hnonneg hn hb
  have hdiv_mod := Int.mul_ediv_add_emod (a + b) n
  have hmod_lo := Int.emod_nonneg (a + b) (by omega : n ≠ 0)
  have hmod_hi := Int.emod_lt_of_pos (a + b) hn_pos
  constructor <;> nlinarith

private lemma sub_ediv_bounds {A₁ : Finset ℤ} {n d : ℤ} (h0 : (0 : ℤ) ∈ A₁)
    (hnonneg : ∀ x ∈ A₁, 0 ≤ x) (hn : A₁.max' ⟨0, h0⟩ < n) (hd : d ∈ A₁ - A₁) :
    -1 ≤ d / n ∧ d / n ≤ -1 + 1 := by
  have hn_pos := pos_of_max'_lt h0 hn
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.mp hd
  have ha' := mem_bounds_of_mem_base h0 hnonneg hn ha
  have hb' := mem_bounds_of_mem_base h0 hnonneg hn hb
  have hdiv_mod := Int.mul_ediv_add_emod (a - b) n
  have hmod_lo := Int.emod_nonneg (a - b) (by omega : n ≠ 0)
  have hmod_hi := Int.emod_lt_of_pos (a - b) hn_pos
  constructor <;> nlinarith

/-- Exact odd-step sumset cardinality formula:
`#(A_{2l+1} + A_{2l+1}) = #(A₁ + A₁) + 2 * l * modUniqueCount (A₁ + A₁) n`. -/
theorem card_add_self_methodOneSeq_odd {A₁ : Finset ℤ} {n : ℤ}
    (h0 : (0 : ℤ) ∈ A₁) (hnonneg : ∀ a ∈ A₁, 0 ≤ a) (hn : A₁.max' ⟨0, h0⟩ < n) (l : ℕ) :
    #(methodOneSeq A₁ n (2 * l + 1) + methodOneSeq A₁ n (2 * l + 1)) =
      #(A₁ + A₁) + 2 * l * modUniqueCount (A₁ + A₁) n := by
  rw [methodOneSeq_odd_eq_add_range, range_mul_eq_dilateSet_Icc, add_add_add_comm_finset,
    dilateSet_add_dilateSet, Icc_add_Icc_int (Nat.cast_nonneg l) (Nat.cast_nonneg l), add_zero]
  have heq : (l : ℤ) + (l : ℤ) = 0 + ((2 * l : ℕ) : ℤ) := by push_cast; ring
  rw [heq]
  exact card_add_dilateSet_Icc (pos_of_max'_lt h0 hn) (fun s hs ↦ add_ediv_bounds h0 hnonneg hn hs)
    0 (2 * l)

/-- Exact odd-step difference-set cardinality formula:
`#(A_{2l+1} - A_{2l+1}) = #(A₁ - A₁) + 2 * l * modUniqueCount (A₁ - A₁) n`. -/
theorem card_sub_self_methodOneSeq_odd {A₁ : Finset ℤ} {n : ℤ}
    (h0 : (0 : ℤ) ∈ A₁) (hnonneg : ∀ a ∈ A₁, 0 ≤ a) (hn : A₁.max' ⟨0, h0⟩ < n) (l : ℕ) :
    #(methodOneSeq A₁ n (2 * l + 1) - methodOneSeq A₁ n (2 * l + 1)) =
      #(A₁ - A₁) + 2 * l * modUniqueCount (A₁ - A₁) n := by
  rw [methodOneSeq_odd_eq_add_range, range_mul_eq_dilateSet_Icc, add_sub_add_comm_finset,
    dilateSet_sub_dilateSet, Icc_sub_Icc_int (Nat.cast_nonneg l) (Nat.cast_nonneg l),
    zero_sub, sub_zero]
  have heq : (l : ℤ) = -(l : ℤ) + ((2 * l : ℕ) : ℤ) := by push_cast; ring
  conv_lhs => arg 1; arg 2; arg 2; arg 2; rw [heq]
  exact card_add_dilateSet_Icc (pos_of_max'_lt h0 hn) (fun d hd ↦ sub_ediv_bounds h0 hnonneg hn hd)
    (-(l : ℤ)) (2 * l)

/-- When `A₁ + A₁` and `A₁ - A₁` represent equally many residue classes modulo `n`, every odd term
`methodOneSeq A₁ n (2 * l + 1)` preserves the sum-difference imbalance of `A₁`. -/
theorem methodOneSeq_odd_imbalance_eq {A₁ : Finset ℤ} {n : ℤ}
    (h0 : (0 : ℤ) ∈ A₁) (hnonneg : ∀ a ∈ A₁, 0 ≤ a) (hn : A₁.max' ⟨0, h0⟩ < n)
    (hmod : modUniqueCount (A₁ + A₁) n = modUniqueCount (A₁ - A₁) n) (l : ℕ) :
    (#(methodOneSeq A₁ n (2 * l + 1) + methodOneSeq A₁ n (2 * l + 1)) : ℤ) -
        #(methodOneSeq A₁ n (2 * l + 1) - methodOneSeq A₁ n (2 * l + 1)) =
      (#(A₁ + A₁) : ℤ) - #(A₁ - A₁) := by
  rw [card_add_self_methodOneSeq_odd h0 hnonneg hn l,
    card_sub_self_methodOneSeq_odd h0 hnonneg hn l, hmod]
  push_cast
  ring

private lemma odd_elem_bounds {A₁ : Finset ℤ} {n u : ℤ} (h0 : (0 : ℤ) ∈ A₁)
    (hnonneg : ∀ a ∈ A₁, 0 ≤ a) (hn : A₁.max' ⟨0, h0⟩ < n) {m : ℕ}
    (hu : u ∈ methodOneSeq A₁ n (2 * m + 1)) :
    0 ≤ u ∧ u ≤ A₁.max' ⟨0, h0⟩ + (m : ℤ) * n := by
  have hn_pos := pos_of_max'_lt h0 hn
  rw [methodOneSeq_odd_eq_add_range] at hu
  obtain ⟨a, ha, _, hk, rfl⟩ := mem_add.mp hu
  obtain ⟨k, hk_range, rfl⟩ := mem_image.mp hk
  rw [mem_range] at hk_range
  have ha0 := hnonneg a ha
  have hamax := le_max' A₁ a ha
  have hkle : (k : ℤ) ≤ (m : ℤ) := by omega
  constructor
  · nlinarith
  · nlinarith

/-- Exact even-step sumset cardinality recurrence:
`#(A_{2l} + A_{2l}) = #(A_{2l-1} + A_{2l-1}) + methodOneNewSums A₁ n + 1` for `1 ≤ l`. -/
theorem card_add_self_methodOneSeq_even {A₁ : Finset ℤ} {n : ℤ}
    (h0 : (0 : ℤ) ∈ A₁) (hnonneg : ∀ a ∈ A₁, 0 ≤ a) (hn : A₁.max' ⟨0, h0⟩ < n)
    {l : ℕ} (hl : 1 ≤ l) :
    #(methodOneSeq A₁ n (2 * l) + methodOneSeq A₁ n (2 * l)) =
      #(methodOneSeq A₁ n (2 * l - 1) + methodOneSeq A₁ n (2 * l - 1)) +
        methodOneNewSums A₁ n + 1 := by
  have hn_pos := pos_of_max'_lt h0 hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl
  have hodd_idx : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  rw [methodOneSeq_two_mul A₁ n hl, hodd_idx]
  set M := methodOneSeq A₁ n (2 * m + 1) with hM_def
  let c : ℤ := ((m + 1 : ℕ) : ℤ) * n
  let N := ({a ∈ A₁ | n + a ∉ A₁ + A₁}).image (fun a ↦ a + (2 * (m : ℤ) + 1) * n)
  have hM_mem : ∀ a ∈ A₁, ∀ k : ℕ, k ≤ m → a + (k : ℤ) * n ∈ M := by
    intro a ha k hkm
    rw [hM_def, methodOneSeq_odd_eq_add_range]
    exact add_mem_add ha (mem_image.mpr ⟨k, mem_range.mpr (by omega), rfl⟩)
  have hM_hi : ∀ u ∈ M, 0 ≤ u ∧ u ≤ c - 1 := by
    intro u hu
    rw [hM_def] at hu
    have hb := odd_elem_bounds h0 hnonneg hn hu
    refine ⟨hb.1, ?_⟩
    push_cast [c]
    nlinarith
  have huc : ∀ u ∈ M, u + c ∈ (M + M) ∪ N := by
    intro u hu
    rw [hM_def, methodOneSeq_odd_eq_add_range] at hu
    obtain ⟨a, ha, _, hk, rfl⟩ := mem_add.mp hu
    obtain ⟨k, hk_range, rfl⟩ := mem_image.mp hk
    rw [mem_range] at hk_range; rw [mem_union]
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk_range) with hkm | hlt
    · subst k
      by_cases hna : n + a ∈ A₁ + A₁
      · obtain ⟨a₁, ha₁, a₂, ha₂, hsum⟩ := mem_add.mp hna
        refine Or.inl (mem_add.mpr ⟨a₁ + (m : ℤ) * n, hM_mem a₁ ha₁ m le_rfl,
          a₂ + (m : ℤ) * n, hM_mem a₂ ha₂ m le_rfl, ?_⟩)
        push_cast [c]; linarith
      · refine Or.inr (mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, hna⟩, ?_⟩)
        push_cast [c]; ring
    · refine Or.inl (mem_add.mpr ⟨a + (m : ℤ) * n, hM_mem a ha m le_rfl,
        0 + ((k + 1 : ℕ) : ℤ) * n, hM_mem 0 h0 (k + 1) (by omega), ?_⟩)
      push_cast [c]; ring
  have hdecomp : (M ∪ {c}) + (M ∪ {c}) = (M + M) ∪ insert (2 * c) N := by
    ext z; simp only [mem_union, mem_add, mem_insert, mem_singleton]; constructor
    · rintro ⟨u, hu | rfl, v, hv | rfl, rfl⟩
      · exact Or.inl ⟨u, hu, v, hv, rfl⟩
      · rcases mem_union.mp (huc u hu) with hMM | hN
        · exact Or.inl (mem_add.mp hMM)
        · exact Or.inr (Or.inr hN)
      · rw [add_comm]
        rcases mem_union.mp (huc v hv) with hMM | hN
        · exact Or.inl (mem_add.mp hMM)
        · exact Or.inr (Or.inr hN)
      · exact Or.inr (Or.inl (by ring))
    · rintro (⟨u, hu, v, hv, rfl⟩ | rfl | hN)
      · exact ⟨u, Or.inl hu, v, Or.inl hv, rfl⟩
      · exact ⟨c, Or.inr rfl, c, Or.inr rfl, by ring⟩
      · obtain ⟨a, ha_f, rfl⟩ := mem_image.mp hN
        refine ⟨a + (m : ℤ) * n, Or.inl (hM_mem a (mem_filter.mp ha_f).1 m le_rfl),
          c, Or.inr rfl, ?_⟩
        push_cast [c]; ring
  have hdisj : Disjoint (M + M) (insert (2 * c) N) := by
    rw [disjoint_left]; intro z hzMM hz_new
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hzMM
    have hu' := hM_hi u hu; have hv' := hM_hi v hv
    simp only [N, mem_insert, mem_image, mem_filter] at hz_new
    rcases hz_new with h2c | ⟨a, ⟨ha, hna⟩, heq⟩
    · omega
    · rw [hM_def, methodOneSeq_odd_eq_add_range] at hu hv
      obtain ⟨a₁, ha₁, _, hk₁, rfl⟩ := mem_add.mp hu
      obtain ⟨k₁, hk₁_r, rfl⟩ := mem_image.mp hk₁
      obtain ⟨a₂, ha₂, _, hk₂, rfl⟩ := mem_add.mp hv
      obtain ⟨k₂, hk₂_r, rfl⟩ := mem_image.mp hk₂
      rw [mem_range] at hk₁_r hk₂_r
      have ha_b := mem_bounds_of_mem_base h0 hnonneg hn ha
      have ha₁_b := mem_bounds_of_mem_base h0 hnonneg hn ha₁
      have ha₂_b := mem_bounds_of_mem_base h0 hnonneg hn ha₂
      have hk_sum : (k₁ : ℤ) + (k₂ : ℤ) = 2 * (m : ℤ) := by
        by_contra hne
        have : (k₁ : ℤ) + (k₂ : ℤ) ≤ 2 * (m : ℤ) - 1 := by omega
        nlinarith
      have hsum_eq : n + a = a₁ + a₂ := by nlinarith
      exact hna (hsum_eq ▸ add_mem_add ha₁ ha₂)
  have h2c_not_mem : 2 * c ∉ N := by
    simp only [N, mem_image, mem_filter]; rintro ⟨a, ⟨ha, _⟩, heq⟩
    have ha_b := mem_bounds_of_mem_base h0 hnonneg hn ha
    push_cast [c] at heq; nlinarith
  have hcN : #N = methodOneNewSums A₁ n := by
    rw [methodOneNewSums_def]; exact card_image_of_injective _ fun x y hxy ↦ by omega
  rw [hdecomp, card_union_of_disjoint hdisj, card_insert_of_notMem h2c_not_mem, hcN]; omega

/-- Exact even-step difference-set cardinality recurrence:
`#(A_{2l} - A_{2l}) = #(A_{2l-1} - A_{2l-1}) + 2 * methodOneNewDiffs A₁ n` for `1 ≤ l`. -/
theorem card_sub_self_methodOneSeq_even {A₁ : Finset ℤ} {n : ℤ}
    (h0 : (0 : ℤ) ∈ A₁) (hnonneg : ∀ a ∈ A₁, 0 ≤ a) (hn : A₁.max' ⟨0, h0⟩ < n)
    {l : ℕ} (hl : 1 ≤ l) :
    #(methodOneSeq A₁ n (2 * l) - methodOneSeq A₁ n (2 * l)) =
      #(methodOneSeq A₁ n (2 * l - 1) - methodOneSeq A₁ n (2 * l - 1)) +
        2 * methodOneNewDiffs A₁ n := by
  have hn_pos := pos_of_max'_lt h0 hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl
  have hodd_idx : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  rw [methodOneSeq_two_mul A₁ n hl, hodd_idx]
  set M := methodOneSeq A₁ n (2 * m + 1) with hM_def
  let c : ℤ := ((m + 1 : ℕ) : ℤ) * n
  let P := ({b ∈ A₁ | n - b ∉ A₁ - A₁}).image (fun b ↦ c - b)
  let Q := P.image Neg.neg
  have hM_mem : ∀ a ∈ A₁, ∀ k : ℕ, k ≤ m → a + (k : ℤ) * n ∈ M := by
    intro a ha k hkm; rw [hM_def, methodOneSeq_odd_eq_add_range]
    exact add_mem_add ha (mem_image.mpr ⟨k, mem_range.mpr (by omega), rfl⟩)
  have hc_sub_M : ∀ u ∈ M, c - u ∈ (M - M) ∪ P := by
    intro u hu; rw [hM_def, methodOneSeq_odd_eq_add_range] at hu
    obtain ⟨b, hb, _, hk, rfl⟩ := mem_add.mp hu
    obtain ⟨k, hk_r, rfl⟩ := mem_image.mp hk
    rw [mem_range] at hk_r; rw [mem_union]
    by_cases hk0 : k = 0
    · subst hk0; simp only [Nat.cast_zero, zero_mul, add_zero]
      by_cases hnb : n - b ∈ A₁ - A₁
      · obtain ⟨a₁, ha₁, a₂, ha₂, hdiff⟩ := mem_sub.mp hnb
        refine Or.inl (mem_sub.mpr ⟨a₁ + (m : ℤ) * n, hM_mem a₁ ha₁ m le_rfl,
          a₂ + (0 : ℕ) * n, hM_mem a₂ ha₂ 0 (Nat.zero_le m), ?_⟩)
        push_cast [c]; linarith
      · exact Or.inr (mem_image.mpr ⟨b, mem_filter.mpr ⟨hb, hnb⟩, rfl⟩)
    · refine Or.inl (mem_sub.mpr ⟨0 + ((m + 1 - k : ℕ) : ℤ) * n,
        hM_mem 0 h0 (m + 1 - k) (by omega), b + (0 : ℕ) * n, hM_mem b hb 0 (Nat.zero_le m), ?_⟩)
      have hk_cast : ((m + 1 - k : ℕ) : ℤ) = (m : ℤ) + 1 - (k : ℤ) := by omega
      rw [hk_cast]; push_cast [c]; ring
  have hdecomp : (M ∪ {c}) - (M ∪ {c}) = (M - M) ∪ (P ∪ Q) := by
    ext z; simp only [mem_union, mem_sub, mem_singleton]; constructor
    · rintro ⟨u, hu | rfl, v, hv | rfl, rfl⟩
      · exact Or.inl ⟨u, hu, v, hv, rfl⟩
      · rcases mem_union.mp (hc_sub_M u hu) with hMM | hP
        · exact Or.inl (mem_sub.mp (neg_mem_sub_self.mp (by simpa using hMM)))
        · exact Or.inr (Or.inr (mem_image.mpr ⟨c - u, hP, by ring⟩))
      · rcases mem_union.mp (hc_sub_M v hv) with hMM | hP
        · exact Or.inl (mem_sub.mp hMM)
        · exact Or.inr (Or.inl hP)
      · have h0M : (0 : ℤ) ∈ M := by simpa using hM_mem 0 h0 0 (Nat.zero_le m)
        exact Or.inl ⟨0, h0M, 0, h0M, by ring⟩
    · rintro (⟨u, hu, v, hv, rfl⟩ | hP | hQ)
      · exact ⟨u, Or.inl hu, v, Or.inl hv, rfl⟩
      · obtain ⟨b, hb, rfl⟩ := mem_image.mp hP
        have hbM : b ∈ M := by simpa using hM_mem b (mem_filter.mp hb).1 0 (Nat.zero_le m)
        exact ⟨c, Or.inr rfl, b, Or.inl hbM, rfl⟩
      · obtain ⟨_, hP, rfl⟩ := mem_image.mp hQ
        obtain ⟨b, hb, rfl⟩ := mem_image.mp hP
        have hbM : b ∈ M := by simpa using hM_mem b (mem_filter.mp hb).1 0 (Nat.zero_le m)
        exact ⟨b, Or.inl hbM, c, Or.inr rfl, by ring⟩
  have hP_not_MM : ∀ z ∈ P, z ∉ M - M := by
    intro z hzP hzMM
    obtain ⟨b, hb_f, rfl⟩ := mem_image.mp hzP
    obtain ⟨hb, hnb⟩ := mem_filter.mp hb_f
    obtain ⟨u, hu, v, hv, heq⟩ := mem_sub.mp hzMM
    rw [hM_def, methodOneSeq_odd_eq_add_range] at hu hv
    obtain ⟨a₁, ha₁, _, hk₁, rfl⟩ := mem_add.mp hu
    obtain ⟨k₁, hk₁_r, rfl⟩ := mem_image.mp hk₁
    obtain ⟨a₂, ha₂, _, hk₂, rfl⟩ := mem_add.mp hv
    obtain ⟨k₂, hk₂_r, rfl⟩ := mem_image.mp hk₂
    rw [mem_range] at hk₁_r hk₂_r
    have hb_b := mem_bounds_of_mem_base h0 hnonneg hn hb
    have ha₁_b := mem_bounds_of_mem_base h0 hnonneg hn ha₁
    have ha₂_b := mem_bounds_of_mem_base h0 hnonneg hn ha₂
    push_cast [c] at heq
    have hk_diff : (k₁ : ℤ) - (k₂ : ℤ) = (m : ℤ) := by
      by_contra hne
      have : (k₁ : ℤ) - (k₂ : ℤ) ≤ (m : ℤ) - 1 := by omega
      nlinarith
    have hdiff_eq : n - b = a₁ - a₂ := by nlinarith
    exact hnb (hdiff_eq ▸ sub_mem_sub ha₁ ha₂)
  have hdisj_MM : Disjoint (M - M) (P ∪ Q) := by
    rw [disjoint_left]; intro z hzMM hzPQ
    rcases mem_union.mp hzPQ with hzP | hzQ
    · exact hP_not_MM z hzP hzMM
    · obtain ⟨w, hwP, rfl⟩ := mem_image.mp hzQ
      exact hP_not_MM w hwP (neg_mem_sub_self.mp hzMM)
  have hP_pos : ∀ z ∈ P, 0 < z := by
    intro z hzP; obtain ⟨b, hb_f, rfl⟩ := mem_image.mp hzP
    have hb_b := mem_bounds_of_mem_base h0 hnonneg hn (mem_filter.mp hb_f).1
    push_cast [c]; nlinarith
  have hdisj_PQ : Disjoint P Q := by
    rw [disjoint_left]; intro z hzP hzQ
    obtain ⟨w, hwP, rfl⟩ := mem_image.mp hzQ
    have := hP_pos (-w) hzP; have := hP_pos w hwP; omega
  have hcP : #P = methodOneNewDiffs A₁ n := by
    rw [methodOneNewDiffs_def]; exact card_image_of_injective _ fun x y hxy ↦ by omega
  have hcQ : #Q = #P := card_image_of_injective P neg_injective
  rw [hdecomp, card_union_of_disjoint hdisj_MM, card_union_of_disjoint hdisj_PQ, hcQ, hcP]
  omega

/-! ### Alternating Chain, Non-Filling-In, Cardinality, and Diameter Theorems -/

private lemma exists_mem_ne_zero_of_isMSTD {A₁ : Finset ℤ} (hMSTD : IsMSTD A₁) :
    ∃ a ∈ A₁, a ≠ 0 := by
  by_contra hall
  push Not at hall
  have hsub : A₁ ⊆ {0} := fun a ha ↦ mem_singleton.mpr (hall a ha)
  rcases subset_singleton_iff.mp hsub with rfl | rfl
  · exact not_isMSTD_empty hMSTD
  · exact hMSTD.not_isSumDiffBalanced (isSumDiffBalanced_singleton 0)

/-- If `A₁` is an MSTD set of nonnegative integers containing `0` and `n > max A₁` satisfies the
equal residue-count condition and `|A₁ + A₁| - |A₁ - A₁| < 2 * y - x - 1`, then
`methodOneSeq A₁ n` is a strict alternating MSTD/MDTS chain. -/
theorem methodOne_isAlternatingChain {A₁ : Finset ℤ} {n : ℤ}
    (hMSTD : IsMSTD A₁) (h0 : (0 : ℤ) ∈ A₁) (hnonneg : ∀ a ∈ A₁, 0 ≤ a)
    (hn : A₁.max' ⟨0, h0⟩ < n)
    (hmod : modUniqueCount (A₁ + A₁) n = modUniqueCount (A₁ - A₁) n)
    (himb : (#(A₁ + A₁) : ℤ) - #(A₁ - A₁) <
      2 * (methodOneNewDiffs A₁ n : ℤ) - (methodOneNewSums A₁ n : ℤ) - 1) :
    IsAlternatingChain (methodOneSeq A₁ n) := by
  have hn_pos := pos_of_max'_lt h0 hn
  rw [isAlternatingChain_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rcases Nat.even_or_odd' i with ⟨l, rfl | rfl⟩
    · have hl : 1 ≤ l := by omega
      rw [methodOneSeq_two_mul_add_one_eq_even_union h0 hl]
      refine Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left, fun heq ↦ ?_⟩
      obtain ⟨a, ha, ha0⟩ := exists_mem_ne_zero_of_isMSTD hMSTD
      have ha_pos : 1 ≤ a := by
        have h := hnonneg a ha
        omega
      have hmem : a + (l : ℤ) * n ∈ methodOneSeq A₁ n (2 * l) ∪ (A₁ + {(l : ℤ) * n}) :=
        mem_union_right _ (add_mem_add ha (mem_singleton_self _))
      rw [← heq, methodOneSeq_two_mul A₁ n hl, mem_union, mem_singleton] at hmem
      rcases hmem with hodd | hln
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl
        have hidx : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
        rw [hidx] at hodd
        have hb := odd_elem_bounds h0 hnonneg hn hodd
        push_cast at hb ⊢
        nlinarith
      · omega
    · have heven_eq : 2 * l + 1 + 1 = 2 * (l + 1) := by omega
      have hodd_eq : 2 * (l + 1) - 1 = 2 * l + 1 := by omega
      rw [heven_eq, methodOneSeq_two_mul A₁ n (by omega), hodd_eq]
      refine Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left, fun heq ↦ ?_⟩
      have hmem : ((l + 1 : ℕ) : ℤ) * n ∈
          methodOneSeq A₁ n (2 * l + 1) ∪ {((l + 1 : ℕ) : ℤ) * n} :=
        mem_union_right _ (mem_singleton_self _)
      rw [← heq] at hmem
      have hb := odd_elem_bounds h0 hnonneg hn hmem
      push_cast at hb
      nlinarith
  · intro r hr
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hr
    have hidx : 2 * (l + 1) - 1 = 2 * l + 1 := by omega
    rw [hidx, isMSTD_iff]
    have himb_l := methodOneSeq_odd_imbalance_eq h0 hnonneg hn hmod l
    have hA₁ := isMSTD_iff.mp hMSTD
    omega
  · intro r hr
    rw [isMDTS_iff, card_add_self_methodOneSeq_even h0 hnonneg hn hr,
      card_sub_self_methodOneSeq_even h0 hnonneg hn hr]
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hr
    have hidx : 2 * (l + 1) - 1 = 2 * l + 1 := by omega
    rw [hidx]
    have himb_l := methodOneSeq_odd_imbalance_eq h0 hnonneg hn hmod l
    omega

/-- At every even step `2 * l` (`1 ≤ l`), the newly added set difference is `{l * n}`. -/
theorem methodOneSeq_even_sdiff_odd {A₁ : Finset ℤ} {n : ℤ}
    (h0 : (0 : ℤ) ∈ A₁) (hnonneg : ∀ a ∈ A₁, 0 ≤ a) (hn : A₁.max' ⟨0, h0⟩ < n)
    {l : ℕ} (hl : 1 ≤ l) :
    methodOneSeq A₁ n (2 * l) \ methodOneSeq A₁ n (2 * l - 1) = {(l : ℤ) * n} := by
  have hn_pos := pos_of_max'_lt h0 hn
  rw [methodOneSeq_two_mul A₁ n hl]
  ext z
  simp only [mem_sdiff, mem_union, mem_singleton]
  constructor
  · rintro ⟨hz | rfl, hnot⟩
    · exact False.elim (hnot hz)
    · rfl
  · rintro rfl
    refine ⟨Or.inr rfl, fun hodd ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl
    have hidx : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [hidx] at hodd
    have hb := odd_elem_bounds h0 hnonneg hn hodd
    push_cast at hb
    nlinarith

/-- At every odd step `2 * l + 1` (`1 ≤ l`), the newly added elements lie in
`[l * n + 1, (l + 1) * n - 1]`. -/
theorem methodOneSeq_odd_sdiff_even_subset {A₁ : Finset ℤ} {n : ℤ}
    (h0 : (0 : ℤ) ∈ A₁) (hnonneg : ∀ a ∈ A₁, 0 ≤ a) (hn : A₁.max' ⟨0, h0⟩ < n)
    {l : ℕ} (hl : 1 ≤ l) :
    methodOneSeq A₁ n (2 * l + 1) \ methodOneSeq A₁ n (2 * l) ⊆
      Icc ((l : ℤ) * n + 1) (((l + 1 : ℕ) : ℤ) * n - 1) := by
  intro z hz
  rw [methodOneSeq_two_mul_add_one_eq_even_union h0 hl, mem_sdiff, mem_union] at hz
  rcases hz with ⟨hz_even | hz_shift, hnot⟩
  · exact False.elim (hnot hz_even)
  · obtain ⟨a, ha, _, hc, rfl⟩ := mem_add.mp hz_shift
    rw [mem_singleton.mp hc] at hnot ⊢
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [zero_add, methodOneSeq_two_mul A₁ n hl] at hnot
      exact hnot (mem_union_right _ (mem_singleton_self _))
    have hab := mem_bounds_of_mem_base h0 hnonneg hn ha
    have hc_eq : ((l + 1 : ℕ) : ℤ) * n = (l : ℤ) * n + n := by push_cast; ring
    rw [mem_Icc, hc_eq]
    omega

/-- Zero belongs to `methodOneSeq A₁ n i` for every `i ≥ 1` whenever `0 ∈ A₁`. -/
theorem zero_mem_methodOneSeq {A₁ : Finset ℤ} {n : ℤ} (h0 : (0 : ℤ) ∈ A₁) {i : ℕ} (hi : 1 ≤ i) :
    (0 : ℤ) ∈ methodOneSeq A₁ n i := by
  rcases Nat.even_or_odd' i with ⟨l, rfl | rfl⟩
  · rw [methodOneSeq_two_mul A₁ n (by omega)]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ l)
    have hidx : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [hidx, methodOneSeq_odd_eq_add_range]
    exact mem_union_left _ (mem_add.mpr ⟨0, h0, 0,
      mem_image.mpr ⟨0, mem_range.mpr (by omega), zero_mul n⟩, zero_add 0⟩)
  · rw [methodOneSeq_odd_eq_add_range]
    exact mem_add.mpr ⟨0, h0, 0,
      mem_image.mpr ⟨0, mem_range.mpr (by omega), zero_mul n⟩, zero_add 0⟩

/-- Every term `methodOneSeq A₁ n i` (`1 ≤ i`) is nonempty when `0 ∈ A₁`. -/
theorem methodOneSeq_nonempty {A₁ : Finset ℤ} {n : ℤ} (h0 : (0 : ℤ) ∈ A₁) {i : ℕ} (hi : 1 ≤ i) :
    (methodOneSeq A₁ n i).Nonempty :=
  ⟨0, zero_mem_methodOneSeq h0 hi⟩

private lemma max'_methodOneSeq_odd {A₁ : Finset ℤ} {n : ℤ}
    (h0 : (0 : ℤ) ∈ A₁) (hnonneg : ∀ a ∈ A₁, 0 ≤ a) (hn : A₁.max' ⟨0, h0⟩ < n) (l : ℕ)
    (hne : (methodOneSeq A₁ n (2 * l + 1)).Nonempty) :
    (methodOneSeq A₁ n (2 * l + 1)).max' hne = A₁.max' ⟨0, h0⟩ + (l : ℤ) * n := by
  refine le_antisymm (max'_le _ _ _ fun z hz ↦ (odd_elem_bounds h0 hnonneg hn hz).2) ?_
  refine le_max' _ _ ?_
  rw [methodOneSeq_odd_eq_add_range]
  exact add_mem_add (max'_mem A₁ ⟨0, h0⟩) (mem_image.mpr ⟨l, mem_range.mpr (by omega), rfl⟩)

private lemma max'_methodOneSeq_even {A₁ : Finset ℤ} {n : ℤ}
    (h0 : (0 : ℤ) ∈ A₁) (hnonneg : ∀ a ∈ A₁, 0 ≤ a) (hn : A₁.max' ⟨0, h0⟩ < n)
    {l : ℕ} (hl : 1 ≤ l) (hne : (methodOneSeq A₁ n (2 * l)).Nonempty) :
    (methodOneSeq A₁ n (2 * l)).max' hne = (l : ℤ) * n := by
  have hn_pos := pos_of_max'_lt h0 hn
  refine le_antisymm (max'_le _ _ _ fun z hz ↦ ?_) ?_
  · rw [methodOneSeq_two_mul A₁ n hl, mem_union, mem_singleton] at hz
    rcases hz with hodd | rfl
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl
      have hidx : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [hidx] at hodd
      have hb := odd_elem_bounds h0 hnonneg hn hodd
      push_cast at hb ⊢
      nlinarith
    · exact le_rfl
  · refine le_max' _ _ ?_
    rw [methodOneSeq_two_mul A₁ n hl]
    exact mem_union_right _ (mem_singleton_self _)

private lemma min'_methodOneSeq {A₁ : Finset ℤ} {n : ℤ}
    (h0 : (0 : ℤ) ∈ A₁) (hnonneg : ∀ a ∈ A₁, 0 ≤ a) (hn : A₁.max' ⟨0, h0⟩ < n)
    {i : ℕ} (hi : 1 ≤ i) (hne : (methodOneSeq A₁ n i).Nonempty) :
    (methodOneSeq A₁ n i).min' hne = 0 := by
  have hn_pos := pos_of_max'_lt h0 hn
  refine le_antisymm (min'_le _ 0 (zero_mem_methodOneSeq h0 hi)) (le_min' _ _ _ fun z hz ↦ ?_)
  rcases Nat.even_or_odd' i with ⟨l, rfl | rfl⟩
  · rw [methodOneSeq_two_mul A₁ n (by omega), mem_union, mem_singleton] at hz
    rcases hz with hodd | rfl
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ l)
      have hidx : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [hidx] at hodd
      exact (odd_elem_bounds h0 hnonneg hn hodd).1
    · nlinarith
  · exact (odd_elem_bounds h0 hnonneg hn hz).1

/-- For any nonnegative integer finset `A₁` containing `0` and any `n > max A₁`, the sequence
`methodOneSeq A₁ n` satisfies the non-filling-in constraint. -/
theorem methodOne_isNonFillingIn {A₁ : Finset ℤ} {n : ℤ}
    (h0 : (0 : ℤ) ∈ A₁) (hnonneg : ∀ a ∈ A₁, 0 ≤ a) (hn : A₁.max' ⟨0, h0⟩ < n) :
    IsNonFillingIn (methodOneSeq A₁ n) := by
  have hn_pos := pos_of_max'_lt h0 hn
  refine isNonFillingIn_of_step_outside_Icc (fun i hi ↦ ?_) (fun i hi hne z hz ↦ ?_)
  · rcases Nat.even_or_odd' i with ⟨l, rfl | rfl⟩
    · rw [methodOneSeq_two_mul_add_one_eq_even_union h0 (by omega)]
      exact subset_union_left
    · have heven_eq : 2 * l + 1 + 1 = 2 * (l + 1) := by omega
      have hodd_eq : 2 * (l + 1) - 1 = 2 * l + 1 := by omega
      rw [heven_eq, methodOneSeq_two_mul A₁ n (by omega), hodd_eq]
      exact subset_union_left
  · right
    rcases Nat.even_or_odd' i with ⟨l, rfl | rfl⟩
    · have hl : 1 ≤ l := by omega
      have hmax := max'_methodOneSeq_even h0 hnonneg hn hl hne
      have hmem := methodOneSeq_odd_sdiff_even_subset h0 hnonneg hn hl hz
      rw [mem_Icc] at hmem
      omega
    · have heven_eq : 2 * l + 1 + 1 = 2 * (l + 1) := by omega
      have hodd_eq : 2 * l + 1 = 2 * (l + 1) - 1 := by omega
      have hmax := max'_methodOneSeq_odd h0 hnonneg hn l hne
      rw [heven_eq] at hz
      conv at hz => arg 1; arg 2; rw [hodd_eq]
      rw [methodOneSeq_even_sdiff_odd h0 hnonneg hn (by omega), mem_singleton] at hz
      rw [hmax, hz]
      push_cast
      linarith

/-- Exact cardinality `(l + 1) * #A₁` of odd-indexed Method 1 sets `methodOneSeq A₁ n (2 * l + 1)`.
-/
theorem card_methodOneSeq_odd {A₁ : Finset ℤ} {n : ℤ}
    (h0 : (0 : ℤ) ∈ A₁) (hnonneg : ∀ a ∈ A₁, 0 ≤ a) (hn : A₁.max' ⟨0, h0⟩ < n) (l : ℕ) :
    #(methodOneSeq A₁ n (2 * l + 1)) = (l + 1) * #A₁ := by
  have hn_pos := pos_of_max'_lt h0 hn
  induction l with
  | zero => simp
  | succ m ih =>
    have hprev : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [methodOneSeq_two_mul_add_one A₁ n (by omega), hprev]
    have hdisj : Disjoint (methodOneSeq A₁ n (2 * m + 1)) (A₁ + {((m + 1 : ℕ) : ℤ) * n}) := by
      rw [disjoint_left]
      intro z hz₁ hz₂
      have hb := odd_elem_bounds h0 hnonneg hn hz₁
      obtain ⟨a, ha, _, hc, rfl⟩ := mem_add.mp hz₂
      rw [mem_singleton.mp hc] at hb
      have ha0 := hnonneg a ha
      push_cast at hb
      nlinarith
    have hc_shift : #(A₁ + {((m + 1 : ℕ) : ℤ) * n}) = #A₁ := by
      rw [← affineImage_one, card_affineImage one_ne_zero]
    rw [card_union_of_disjoint hdisj, ih, hc_shift]
    ring

/-- Exact cardinality `l * #A₁ + 1` of even-indexed Method 1 sets `methodOneSeq A₁ n (2 * l)` for
`1 ≤ l`. -/
theorem card_methodOneSeq_even {A₁ : Finset ℤ} {n : ℤ}
    (h0 : (0 : ℤ) ∈ A₁) (hnonneg : ∀ a ∈ A₁, 0 ≤ a) (hn : A₁.max' ⟨0, h0⟩ < n)
    {l : ℕ} (hl : 1 ≤ l) :
    #(methodOneSeq A₁ n (2 * l)) = l * #A₁ + 1 := by
  have hn_pos := pos_of_max'_lt h0 hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl
  have hidx : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  rw [methodOneSeq_two_mul A₁ n hl, hidx]
  have hdisj : Disjoint (methodOneSeq A₁ n (2 * m + 1)) {((m + 1 : ℕ) : ℤ) * n} := by
    rw [disjoint_singleton_right]
    intro hmem
    have hb := odd_elem_bounds h0 hnonneg hn hmem
    push_cast at hb
    nlinarith
  rw [card_union_of_disjoint hdisj, card_methodOneSeq_odd h0 hnonneg hn m, card_singleton]

/-- Exact linear diameter formula `setDiameter A₁ + l * n` for odd-indexed Method 1 sets
`methodOneSeq A₁ n (2 * l + 1)`. -/
theorem setDiameter_methodOneSeq_odd {A₁ : Finset ℤ} {n : ℤ}
    (h0 : (0 : ℤ) ∈ A₁) (hnonneg : ∀ a ∈ A₁, 0 ≤ a) (hn : A₁.max' ⟨0, h0⟩ < n) (l : ℕ)
    (hA : A₁.Nonempty := ⟨0, h0⟩)
    (hl_ne : (methodOneSeq A₁ n (2 * l + 1)).Nonempty :=
      methodOneSeq_nonempty h0 (by omega)) :
    setDiameter (methodOneSeq A₁ n (2 * l + 1)) hl_ne = setDiameter A₁ hA + (l : ℤ) * n := by
  have hminA : A₁.min' hA = 0 :=
    le_antisymm (min'_le A₁ 0 h0) (le_min' A₁ _ _ fun a ha ↦ hnonneg a ha)
  rw [setDiameter_def, setDiameter_def, max'_methodOneSeq_odd h0 hnonneg hn l hl_ne,
    min'_methodOneSeq h0 hnonneg hn (by omega) hl_ne, hminA]
  ring

/-- Exact diameter `l * n` for even-indexed Method 1 sets `methodOneSeq A₁ n (2 * l)` (`1 ≤ l`). -/
theorem setDiameter_methodOneSeq_even {A₁ : Finset ℤ} {n : ℤ}
    (h0 : (0 : ℤ) ∈ A₁) (hnonneg : ∀ a ∈ A₁, 0 ≤ a) (hn : A₁.max' ⟨0, h0⟩ < n)
    {l : ℕ} (hl : 1 ≤ l)
    (hl_ne : (methodOneSeq A₁ n (2 * l)).Nonempty := methodOneSeq_nonempty h0 (by omega)) :
    setDiameter (methodOneSeq A₁ n (2 * l)) hl_ne = (l : ℤ) * n := by
  rw [setDiameter_def, max'_methodOneSeq_even h0 hnonneg hn hl hl_ne,
    min'_methodOneSeq h0 hnonneg hn (by omega) hl_ne, sub_zero]

/-- Exact rational density formula for odd-indexed Method 1 sets. -/
theorem setDensity_methodOneSeq_odd {A₁ : Finset ℤ} {n : ℤ}
    (h0 : (0 : ℤ) ∈ A₁) (hnonneg : ∀ a ∈ A₁, 0 ≤ a) (hn : A₁.max' ⟨0, h0⟩ < n) (l : ℕ)
    (hA : A₁.Nonempty := ⟨0, h0⟩)
    (hl_ne : (methodOneSeq A₁ n (2 * l + 1)).Nonempty :=
      methodOneSeq_nonempty h0 (by omega)) :
    setDensity (methodOneSeq A₁ n (2 * l + 1)) hl_ne =
      (((l + 1) * #A₁ : ℕ) : ℚ) / ((setDiameter A₁ hA + (l : ℤ) * n : ℤ) : ℚ) := by
  rw [setDensity_def, card_methodOneSeq_odd h0 hnonneg hn l,
    setDiameter_methodOneSeq_odd h0 hnonneg hn l hA hl_ne]

/-! ### Conway Sumset/Difference-Set Structure and Shifted Negative Counterexample -/

/-- Zero belongs to Conway's set `conwaySet`. -/
theorem zero_mem_conwaySet : (0 : ℤ) ∈ conwaySet := by
  decide

private lemma mem_conwaySet_iff {z : ℤ} :
    z ∈ conwaySet ↔
      z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 7 ∨ z = 11 ∨ z = 12 ∨ z = 14 := by
  have hf : ∀ a ∈ conwaySet,
      a = 0 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 7 ∨ a = 11 ∨ a = 12 ∨ a = 14 := by decide
  have hb : (0 : ℤ) ∈ conwaySet ∧ (2 : ℤ) ∈ conwaySet ∧ (3 : ℤ) ∈ conwaySet ∧
      (4 : ℤ) ∈ conwaySet ∧ (7 : ℤ) ∈ conwaySet ∧ (11 : ℤ) ∈ conwaySet ∧
      (12 : ℤ) ∈ conwaySet ∧ (14 : ℤ) ∈ conwaySet := by decide
  refine ⟨hf z, ?_⟩
  rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  exacts [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1,
    hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2]

private lemma nonneg_conwaySet : ∀ a ∈ conwaySet, 0 ≤ a := fun a ha ↦ by
  rw [mem_conwaySet_iff] at ha; omega

private lemma max'_conwaySet : conwaySet.max' ⟨0, zero_mem_conwaySet⟩ = 14 := by
  refine le_antisymm (max'_le _ _ _ fun a ha ↦ ?_)
    (le_max' _ 14 (mem_conwaySet_iff.mpr (by omega)))
  rw [mem_conwaySet_iff] at ha; omega

private lemma conwaySet_add_self_eq :
    conwaySet + conwaySet = (((Icc (0 : ℤ) 28).erase 1).erase 20).erase 27 := by
  have hsub : ∀ x ∈ conwaySet, ∀ y ∈ conwaySet,
      0 ≤ x + y ∧ x + y ≤ 28 ∧ x + y ≠ 1 ∧ x + y ≠ 20 ∧ x + y ≠ 27 := by decide
  have hsup₁ : ∀ z ∈ Icc (0 : ℤ) 14, z ≠ 1 → ∃ x ∈ conwaySet, z - x ∈ conwaySet := by decide
  have hsup₂ : ∀ z ∈ Icc (15 : ℤ) 28, z ≠ 20 → z ≠ 27 →
      ∃ x ∈ conwaySet, z - x ∈ conwaySet := by decide
  ext z; simp only [mem_add, mem_erase, mem_Icc]; constructor
  · rintro ⟨x, hx, y, hy, rfl⟩; have := hsub x hx y hy; omega
  · rintro ⟨hz27, hz20, hz1, hz0, hz28⟩
    by_cases h14 : z ≤ 14
    · obtain ⟨x, hx, hzx⟩ := hsup₁ z (mem_Icc.mpr ⟨hz0, h14⟩) hz1
      exact ⟨x, hx, z - x, hzx, by omega⟩
    · obtain ⟨x, hx, hzx⟩ := hsup₂ z (mem_Icc.mpr ⟨by omega, hz28⟩) hz20 hz27
      exact ⟨x, hx, z - x, hzx, by omega⟩

private lemma conwaySet_sub_self_eq :
    conwaySet - conwaySet =
      ((((Icc (-14 : ℤ) 14).erase (-13)).erase (-6)).erase 6).erase 13 := by
  have hsub : ∀ x ∈ conwaySet, ∀ y ∈ conwaySet,
      -14 ≤ x - y ∧ x - y ≤ 14 ∧
        x - y ≠ -13 ∧ x - y ≠ -6 ∧ x - y ≠ 6 ∧ x - y ≠ 13 := by decide
  have hsup_nn : ∀ z ∈ Icc (0 : ℤ) 14, z ≠ 6 → z ≠ 13 →
      ∃ x ∈ conwaySet, x - z ∈ conwaySet := by decide
  ext z; simp only [mem_erase, mem_Icc]; constructor
  · intro hz; obtain ⟨x, hx, y, hy, rfl⟩ := mem_sub.mp hz; have := hsub x hx y hy; omega
  · rintro ⟨hz13, hz6, hzn6, hzn13, hlo, hhi⟩
    by_cases hz0 : 0 ≤ z
    · obtain ⟨x, hx, hxz⟩ := hsup_nn z (mem_Icc.mpr ⟨hz0, hhi⟩) hz6 hz13
      exact mem_sub.mpr ⟨x, hx, x - z, hxz, by omega⟩
    · rw [← neg_mem_sub_self]
      obtain ⟨x, hx, hxz⟩ := hsup_nn (-z) (mem_Icc.mpr ⟨by omega, by omega⟩) (by omega) (by omega)
      exact mem_sub.mpr ⟨x, hx, x - (-z), hxz, by omega⟩

private lemma modUniqueCount_eq_of_forall_Icc {S : Finset ℤ} {n : ℕ} (hn : 1 ≤ n)
    (hsurj : ∀ r, 0 ≤ r → r < (n : ℤ) → ∃ z ∈ S, z % (n : ℤ) = r) :
    modUniqueCount S (n : ℤ) = n := by
  have heq : S.image (fun z ↦ z % (n : ℤ)) = Icc 0 ((n : ℤ) - 1) := by
    ext r; simp only [mem_image, mem_Icc]; constructor
    · rintro ⟨z, _, rfl⟩
      have hlo := Int.emod_nonneg z (by omega : (n : ℤ) ≠ 0)
      have hhi := Int.emod_lt_of_pos z (by omega : (0 : ℤ) < (n : ℤ))
      omega
    · rintro ⟨hlo, hhi⟩; exact hsurj r hlo (by omega)
  rw [modUniqueCount_def, heq]
  have hc : (#(Icc (0 : ℤ) ((n : ℤ) - 1)) : ℤ) = (n : ℤ) := by
    rw [Int.card_Icc_of_le _ _ (by omega)]; ring
  omega

/-- Conway's 8-element set translated by `-14`, yielding `{-14, -12, -11, -10, -7, -3, -2, 0}`
with `0 ∈ shiftedConwayNeg` and `max = 0`. -/
def shiftedConwayNeg : Finset ℤ :=
  affineImage 1 (-14) conwaySet

/-- Definitional unfolding of `shiftedConwayNeg`. -/
theorem shiftedConwayNeg_def : shiftedConwayNeg = affineImage 1 (-14) conwaySet :=
  rfl

private lemma mem_shiftedConwayNeg_iff {z : ℤ} :
    z ∈ shiftedConwayNeg ↔
      z = -14 ∨ z = -12 ∨ z = -11 ∨ z = -10 ∨ z = -7 ∨ z = -3 ∨ z = -2 ∨ z = 0 := by
  rw [shiftedConwayNeg_def, mem_affineImage]; constructor
  · rintro ⟨a, ha, rfl⟩; rw [mem_conwaySet_iff] at ha; omega
  · intro hz; refine ⟨z + 14, ?_, by omega⟩; rw [mem_conwaySet_iff]; omega

/-- Zero belongs to `shiftedConwayNeg`. -/
theorem zero_mem_shiftedConwayNeg : (0 : ℤ) ∈ shiftedConwayNeg :=
  mem_shiftedConwayNeg_iff.mpr (by omega)

private lemma shiftedConwayNeg_add_self_eq :
    shiftedConwayNeg + shiftedConwayNeg =
      (((Icc (-28 : ℤ) 0).erase (-27)).erase (-8)).erase (-1) := by
  rw [shiftedConwayNeg_def, affineImage_add_affineImage, conwaySet_add_self_eq]
  ext z; rw [mem_affineImage]; simp only [mem_erase, mem_Icc]
  exact ⟨fun ⟨s, hs, hsz⟩ ↦ by omega, fun hz ↦ ⟨z + 28, by omega, by omega⟩⟩

private lemma shiftedConwayNeg_sub_self_eq :
    shiftedConwayNeg - shiftedConwayNeg =
      ((((Icc (-14 : ℤ) 14).erase (-13)).erase (-6)).erase 6).erase 13 := by
  rw [shiftedConwayNeg_def, affineImage_sub_affineImage, dilateSet_one, conwaySet_sub_self_eq]

private lemma card_add_self_shiftedConwayNeg_three :
    #(methodOneSeq shiftedConwayNeg 3 3 + methodOneSeq shiftedConwayNeg 3 3) = 33 := by
  have h3 : (3 : ℕ) = 2 * 1 + 1 := rfl
  have h1 : 2 * 1 - 1 = 1 := rfl
  have hc1 : ((1 : ℕ) : ℤ) * 3 = 3 := by norm_num
  rw [h3, methodOneSeq_two_mul_add_one shiftedConwayNeg 3 le_rfl, h1, methodOneSeq_one, hc1]
  set X := shiftedConwayNeg
  have hXX : ∀ x ∈ X, ∀ y ∈ X, -28 ≤ x + y ∧ x + y ≤ 0 ∧ x + y ≠ -27 ∧ x + y ≠ -8 ∧ x + y ≠ -1 := by
    intro x hx y hy
    have h : x + y ∈ X + X := add_mem_add hx hy
    rw [shiftedConwayNeg_add_self_eq] at h; simp only [mem_erase, mem_Icc] at h; omega
  have heq : (X ∪ (X + {3})) + (X ∪ (X + {3})) = ((Icc (-28 : ℤ) 6).erase (-27)).erase 5 := by
    ext z; simp only [mem_add, mem_union, mem_singleton, mem_erase, mem_Icc]; constructor
    · rintro ⟨u, hu | ⟨a, ha, _, rfl, rfl⟩, v, hv | ⟨b, hb, _, rfl, rfl⟩, rfl⟩
      · have := hXX u hu v hv; omega
      · have := hXX u hu b hb; omega
      · have := hXX a ha v hv; omega
      · have := hXX a ha b hb; omega
    · rintro ⟨hz5, hzn27, hlo, hhi⟩
      by_cases h0 : z ≤ 0 ∧ z ≠ -8 ∧ z ≠ -1
      · have hmem : z ∈ X + X := by
          rw [shiftedConwayNeg_add_self_eq]; simp only [mem_erase, mem_Icc]; omega
        obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hmem
        exact ⟨a, Or.inl ha, b, Or.inl hb, rfl⟩
      · by_cases h2 : -25 ≤ z ∧ z ≤ 3 ∧ z ≠ -24 ∧ z ≠ -5 ∧ z ≠ 2
        · have hmem : z - 3 ∈ X + X := by
            rw [shiftedConwayNeg_add_self_eq]; simp only [mem_erase, mem_Icc]; omega
          obtain ⟨a, ha, b, hb, hab⟩ := mem_add.mp hmem
          exact ⟨a, Or.inl ha, b + 3, Or.inr ⟨b, hb, 3, rfl, rfl⟩, by omega⟩
        · have hmem : z - 6 ∈ X + X := by
            rw [shiftedConwayNeg_add_self_eq]; simp only [mem_erase, mem_Icc]; omega
          obtain ⟨a, ha, b, hb, hab⟩ := mem_add.mp hmem
          exact ⟨a + 3, Or.inr ⟨a, ha, 3, rfl, rfl⟩, b + 3, Or.inr ⟨b, hb, 3, rfl, rfl⟩, by omega⟩
  rw [heq]
  have hm5 : (5 : ℤ) ∈ (Icc (-28 : ℤ) 6).erase (-27) := by simp only [mem_erase, mem_Icc]; omega
  have hmn27 : (-27 : ℤ) ∈ Icc (-28 : ℤ) 6 := mem_Icc.mpr ⟨by omega, by omega⟩
  have hc : (#(Icc (-28 : ℤ) 6) : ℤ) = 35 := by rw [Int.card_Icc_of_le _ _ (by omega)]; norm_num
  rw [card_erase_of_mem hm5, card_erase_of_mem hmn27]; omega

private lemma card_sub_self_shiftedConwayNeg_three :
    #(methodOneSeq shiftedConwayNeg 3 3 - methodOneSeq shiftedConwayNeg 3 3) = 33 := by
  have h3 : (3 : ℕ) = 2 * 1 + 1 := rfl
  have h1 : 2 * 1 - 1 = 1 := rfl
  have hc1 : ((1 : ℕ) : ℤ) * 3 = 3 := by norm_num
  rw [h3, methodOneSeq_two_mul_add_one shiftedConwayNeg 3 le_rfl, h1, methodOneSeq_one, hc1]
  set X := shiftedConwayNeg
  have hXX : ∀ x ∈ X, ∀ y ∈ X,
      -14 ≤ x - y ∧ x - y ≤ 14 ∧ x - y ≠ -13 ∧ x - y ≠ -6 ∧ x - y ≠ 6 ∧ x - y ≠ 13 := by
    intro x hx y hy
    have h : x - y ∈ X - X := sub_mem_sub hx hy
    rw [shiftedConwayNeg_sub_self_eq] at h; simp only [mem_erase, mem_Icc] at h; omega
  have heq : (X ∪ (X + {3})) - (X ∪ (X + {3})) = ((Icc (-17 : ℤ) 17).erase (-16)).erase 16 := by
    ext z; simp only [mem_sub, mem_union, mem_add, mem_singleton, mem_erase, mem_Icc]; constructor
    · rintro ⟨u, hu | ⟨a, ha, _, rfl, rfl⟩, v, hv | ⟨b, hb, _, rfl, rfl⟩, rfl⟩
      · have := hXX u hu v hv; omega
      · have := hXX u hu b hb; omega
      · have := hXX a ha v hv; omega
      · have := hXX a ha b hb; omega
    · rintro ⟨hz16, hzn16, hlo, hhi⟩
      by_cases h0 : -14 ≤ z ∧ z ≤ 14 ∧ z ≠ -13 ∧ z ≠ -6 ∧ z ≠ 6 ∧ z ≠ 13
      · have hmem : z ∈ X - X := by
          rw [shiftedConwayNeg_sub_self_eq]; simp only [mem_erase, mem_Icc]; omega
        obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.mp hmem
        exact ⟨a, Or.inl ha, b, Or.inl hb, rfl⟩
      · by_cases hpos : 0 ≤ z
        · have hmem : z - 3 ∈ X - X := by
            rw [shiftedConwayNeg_sub_self_eq]; simp only [mem_erase, mem_Icc]; omega
          obtain ⟨a, ha, b, hb, hab⟩ := mem_sub.mp hmem
          exact ⟨a + 3, Or.inr ⟨a, ha, 3, rfl, rfl⟩, b, Or.inl hb, by omega⟩
        · have hmem : z + 3 ∈ X - X := by
            rw [shiftedConwayNeg_sub_self_eq]; simp only [mem_erase, mem_Icc]; omega
          obtain ⟨a, ha, b, hb, hab⟩ := mem_sub.mp hmem
          exact ⟨a, Or.inl ha, b + 3, Or.inr ⟨b, hb, 3, rfl, rfl⟩, by omega⟩
  rw [heq]
  have hm16 : (16 : ℤ) ∈ (Icc (-17 : ℤ) 17).erase (-16) := by simp only [mem_erase, mem_Icc]; omega
  have hmn16 : (-16 : ℤ) ∈ Icc (-17 : ℤ) 17 := mem_Icc.mpr ⟨by omega, by omega⟩
  have hc : (#(Icc (-17 : ℤ) 17) : ℤ) = 35 := by rw [Int.card_Icc_of_le _ _ (by omega)]; norm_num
  rw [card_erase_of_mem hm16, card_erase_of_mem hmn16]; omega

/-- Sharpness of nonnegativity in `methodOne_isAlternatingChain` and `methodOne_isNonFillingIn`:
`A₁ = shiftedConwayNeg` and `n = 3` satisfy `IsMSTD A₁`, `0 ∈ A₁`, `max A₁ < 3`, equal unique
residue counts modulo `3`, and `|A₁ + A₁| - |A₁ - A₁| < 2 * y - x - 1`, yet `A₃` is sum-difference
balanced (`#(A₃ + A₃) = #(A₃ - A₃) = 33`, hence neither MSTD nor part of an alternating chain)
and `methodOneSeq shiftedConwayNeg 3` violates `IsNonFillingIn` (since `-9 ∈ [-14, 0] \ A₁` enters
`A₃`). -/
theorem shiftedConwayNeg_counterexample :
    IsMSTD shiftedConwayNeg ∧
      (0 : ℤ) ∈ shiftedConwayNeg ∧
      shiftedConwayNeg.max' ⟨0, zero_mem_shiftedConwayNeg⟩ < 3 ∧
      modUniqueCount (shiftedConwayNeg + shiftedConwayNeg) 3 =
        modUniqueCount (shiftedConwayNeg - shiftedConwayNeg) 3 ∧
      (#(shiftedConwayNeg + shiftedConwayNeg) : ℤ) -
          #(shiftedConwayNeg - shiftedConwayNeg) <
        2 * (methodOneNewDiffs shiftedConwayNeg 3 : ℤ) -
          (methodOneNewSums shiftedConwayNeg 3 : ℤ) - 1 ∧
      IsSumDiffBalanced (methodOneSeq shiftedConwayNeg 3 3) ∧
      ¬ IsMSTD (methodOneSeq shiftedConwayNeg 3 3) ∧
      ¬ IsAlternatingChain (methodOneSeq shiftedConwayNeg 3) ∧
      ¬ IsNonFillingIn (methodOneSeq shiftedConwayNeg 3) := by
  have hmstd : IsMSTD shiftedConwayNeg :=
    (isMSTD_affineImage_iff one_ne_zero).mpr isMSTD_conwaySet
  have hmax : shiftedConwayNeg.max' ⟨0, zero_mem_shiftedConwayNeg⟩ = 0 := by
    refine le_antisymm (max'_le _ _ _ fun a ha ↦ ?_) (le_max' _ 0 zero_mem_shiftedConwayNeg)
    rw [mem_shiftedConwayNeg_iff] at ha; omega
  have hmod_add : modUniqueCount (shiftedConwayNeg + shiftedConwayNeg) 3 = 3 := by
    refine modUniqueCount_eq_of_forall_Icc (n := 3) (by omega) fun r hlo hhi ↦ ?_
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
    · refine ⟨-24, ?_, by norm_num⟩; rw [shiftedConwayNeg_add_self_eq]; simp [mem_Icc]
    · refine ⟨-26, ?_, by norm_num⟩; rw [shiftedConwayNeg_add_self_eq]; simp [mem_Icc]
    · refine ⟨-25, ?_, by norm_num⟩; rw [shiftedConwayNeg_add_self_eq]; simp [mem_Icc]
  have hmod_sub : modUniqueCount (shiftedConwayNeg - shiftedConwayNeg) 3 = 3 := by
    refine modUniqueCount_eq_of_forall_Icc (n := 3) (by omega) fun r hlo hhi ↦ ?_
    refine ⟨r, ?_, Int.emod_eq_of_lt hlo hhi⟩
    rw [shiftedConwayNeg_sub_self_eq]; simp only [mem_erase, mem_Icc]; omega
  have hcard_add : #(shiftedConwayNeg + shiftedConwayNeg) = 26 := by
    rw [shiftedConwayNeg_def, card_add_self_affineImage one_ne_zero, card_add_self_conwaySet]
  have hcard_sub : #(shiftedConwayNeg - shiftedConwayNeg) = 25 := by
    rw [shiftedConwayNeg_def, card_sub_self_affineImage one_ne_zero, card_sub_self_conwaySet]
  have hx : methodOneNewSums shiftedConwayNeg 3 = 3 := by
    rw [methodOneNewSums_def]
    have hfilt : {a ∈ shiftedConwayNeg | 3 + a ∉ shiftedConwayNeg + shiftedConwayNeg} =
        {-11, -2, 0} := by
      ext a
      simp only [mem_filter, mem_shiftedConwayNeg_iff, shiftedConwayNeg_add_self_eq,
        mem_erase, mem_Icc, mem_insert, mem_singleton]; omega
    rw [hfilt]; decide
  have hy : methodOneNewDiffs shiftedConwayNeg 3 = 4 := by
    rw [methodOneNewDiffs_def]
    have hfilt : {b ∈ shiftedConwayNeg | 3 - b ∉ shiftedConwayNeg - shiftedConwayNeg} =
        {-14, -12, -10, -3} := by
      ext b
      simp only [mem_filter, mem_shiftedConwayNeg_iff, shiftedConwayNeg_sub_self_eq,
        mem_erase, mem_Icc, mem_insert, mem_singleton]; omega
    rw [hfilt]; decide
  have hbal : IsSumDiffBalanced (methodOneSeq shiftedConwayNeg 3 3) := by
    rw [isSumDiffBalanced_iff, card_add_self_shiftedConwayNeg_three,
      card_sub_self_shiftedConwayNeg_three]
  have hnot_mstd : ¬ IsMSTD (methodOneSeq shiftedConwayNeg 3 3) := fun h ↦
    h.not_isSumDiffBalanced hbal
  have hnot_alt : ¬ IsAlternatingChain (methodOneSeq shiftedConwayNeg 3) := fun halt ↦
    hnot_mstd (halt.isMSTD_two_mul_add_one 1)
  have hnot_nfi : ¬ IsNonFillingIn (methodOneSeq shiftedConwayNeg 3) := by
    rw [isNonFillingIn_iff]; intro hnfi
    let hne₁ : (methodOneSeq shiftedConwayNeg 3 1).Nonempty := ⟨0, zero_mem_shiftedConwayNeg⟩
    have hmin₁ : (methodOneSeq shiftedConwayNeg 3 1).min' hne₁ ≤ -14 :=
      min'_le shiftedConwayNeg (-14) (mem_shiftedConwayNeg_iff.mpr (by omega))
    have hmax₁ : (0 : ℤ) ≤ (methodOneSeq shiftedConwayNeg 3 1).max' hne₁ :=
      le_max' shiftedConwayNeg 0 zero_mem_shiftedConwayNeg
    have h_in_Icc : (-9 : ℤ) ∈
        Icc ((methodOneSeq shiftedConwayNeg 3 1).min' hne₁)
          ((methodOneSeq shiftedConwayNeg 3 1).max' hne₁) :=
      mem_Icc.mpr ⟨by omega, by omega⟩
    have h_not_1 : (-9 : ℤ) ∉ methodOneSeq shiftedConwayNeg 3 1 := by
      rw [methodOneSeq_one, mem_shiftedConwayNeg_iff]; omega
    have h_in_3 : (-9 : ℤ) ∈ methodOneSeq shiftedConwayNeg 3 3 := by
      have h3 : (3 : ℕ) = 2 * 1 + 1 := rfl
      rw [h3, methodOneSeq_two_mul_add_one shiftedConwayNeg 3 le_rfl]
      exact mem_union_right _ (mem_add.mpr ⟨-12, mem_shiftedConwayNeg_iff.mpr (by omega),
        ((1 : ℕ) : ℤ) * 3, mem_singleton_self _, by norm_num⟩)
    exact hnfi 1 le_rfl hne₁ (-9) h_in_Icc h_not_1 3 (by omega) h_in_3
  refine ⟨hmstd, zero_mem_shiftedConwayNeg, by omega, hmod_add.trans hmod_sub.symm, ?_, hbal,
    hnot_mstd, hnot_alt, hnot_nfi⟩
  rw [hcard_add, hcard_sub, hx, hy]; norm_num

/-! ### Conway Benchmarks (`n = 17, 18, 20`), Table Values, and Large-Modulus Impossibility -/

private lemma modUniqueCount_add_conwaySet {n : ℕ} (hn : n = 17 ∨ n = 18 ∨ n = 20) :
    modUniqueCount (conwaySet + conwaySet) (n : ℤ) = n := by
  refine modUniqueCount_eq_of_forall_Icc (by omega) fun r hlo hhi ↦ ?_
  by_cases hr1 : r = 1
  · subst hr1; refine ⟨(n : ℤ) + 1, ?_, ?_⟩
    · rw [conwaySet_add_self_eq]; simp only [mem_erase, mem_Icc]; omega
    · have h : ((n : ℤ) + 1) % (n : ℤ) = (1 + (n : ℤ) * 1) % (n : ℤ) := by ring_nf
      rw [h, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  · refine ⟨r, ?_, Int.emod_eq_of_lt hlo hhi⟩
    rw [conwaySet_add_self_eq]; simp only [mem_erase, mem_Icc]; omega

private lemma modUniqueCount_sub_conwaySet {n : ℕ} (hn : n = 17 ∨ n = 18 ∨ n = 20) :
    modUniqueCount (conwaySet - conwaySet) (n : ℤ) = n := by
  refine modUniqueCount_eq_of_forall_Icc (by omega) fun r hlo hhi ↦ ?_
  by_cases hgood : r ≤ 14 ∧ r ≠ 6 ∧ r ≠ 13
  · refine ⟨r, ?_, Int.emod_eq_of_lt hlo hhi⟩
    rw [conwaySet_sub_self_eq]; simp only [mem_erase, mem_Icc]; omega
  · refine ⟨r - (n : ℤ), ?_, ?_⟩
    · rw [conwaySet_sub_self_eq]; simp only [mem_erase, mem_Icc]; omega
    · have h : (r - (n : ℤ)) % (n : ℤ) = (r + (n : ℤ) * (-1)) % (n : ℤ) := by ring_nf
      rw [h, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hlo hhi]

private lemma conway_newSums_eq_card (n : ℤ) (F : Finset ℤ)
    (hF : ∀ a, a ∈ F ↔ (a = 0 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 7 ∨ a = 11 ∨ a = 12 ∨ a = 14) ∧
      ¬(0 ≤ n + a ∧ n + a ≤ 28 ∧ n + a ≠ 1 ∧ n + a ≠ 20 ∧ n + a ≠ 27)) :
    methodOneNewSums conwaySet n = #F := by
  rw [methodOneNewSums_def]; congr 1; ext a
  simp only [mem_filter, mem_conwaySet_iff, conwaySet_add_self_eq, mem_erase, mem_Icc, hF]; omega

private lemma conway_newDiffs_eq_card (n : ℤ) (F : Finset ℤ)
    (hF : ∀ b, b ∈ F ↔ (b = 0 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 7 ∨ b = 11 ∨ b = 12 ∨ b = 14) ∧
      ¬(-14 ≤ n - b ∧ n - b ≤ 14 ∧ n - b ≠ -13 ∧ n - b ≠ -6 ∧ n - b ≠ 6 ∧ n - b ≠ 13)) :
    methodOneNewDiffs conwaySet n = #F := by
  rw [methodOneNewDiffs_def]; congr 1; ext b
  simp only [mem_filter, mem_conwaySet_iff, conwaySet_sub_self_eq, mem_erase, mem_Icc, hF]; omega

/-- Residue-class counts and new-sum / new-difference counts for `conwaySet` at `n = 17`. -/
theorem conway_methodOne_params_17 :
    modUniqueCount (conwaySet + conwaySet) 17 = 17 ∧
      modUniqueCount (conwaySet - conwaySet) 17 = 17 ∧
      methodOneNewSums conwaySet 17 = 3 ∧
      methodOneNewDiffs conwaySet 17 = 4 := by
  have hx : methodOneNewSums conwaySet 17 = 3 := by
    rw [conway_newSums_eq_card 17 {3, 12, 14}
      (fun a ↦ by simp only [mem_insert, mem_singleton]; omega)]
    decide
  have hy : methodOneNewDiffs conwaySet 17 = 4 := by
    rw [conway_newDiffs_eq_card 17 {0, 2, 4, 11}
      (fun b ↦ by simp only [mem_insert, mem_singleton]; omega)]
    decide
  exact ⟨modUniqueCount_add_conwaySet (n := 17) (Or.inl rfl),
    modUniqueCount_sub_conwaySet (n := 17) (Or.inl rfl), hx, hy⟩

/-- Conway's set with modulus `n = 17` generates an alternating MSTD/MDTS chain under Method 1. -/
theorem conway_methodOne_isAlternatingChain_17 :
    IsAlternatingChain (methodOneSeq conwaySet 17) := by
  obtain ⟨hmod₁, hmod₂, hx, hy⟩ := conway_methodOne_params_17
  refine methodOne_isAlternatingChain isMSTD_conwaySet zero_mem_conwaySet nonneg_conwaySet
    (by rw [max'_conwaySet]; norm_num) (hmod₁.trans hmod₂.symm) ?_
  rw [card_add_self_conwaySet, card_sub_self_conwaySet, hx, hy]; norm_num

/-- Conway's set with modulus `n = 17` satisfies the non-filling-in constraint under Method 1. -/
theorem conway_methodOne_isNonFillingIn_17 :
    IsNonFillingIn (methodOneSeq conwaySet 17) :=
  methodOne_isNonFillingIn zero_mem_conwaySet nonneg_conwaySet (by rw [max'_conwaySet]; norm_num)

/-- Conway's set with modulus `n = 18` generates an alternating MSTD/MDTS chain under Method 1. -/
theorem conway_methodOne_isAlternatingChain_18 :
    IsAlternatingChain (methodOneSeq conwaySet 18) := by
  have hmod₁ := modUniqueCount_add_conwaySet (n := 18) (Or.inr (Or.inl rfl))
  have hmod₂ := modUniqueCount_sub_conwaySet (n := 18) (Or.inr (Or.inl rfl))
  have hx : methodOneNewSums conwaySet 18 = 4 := by
    rw [conway_newSums_eq_card 18 {2, 11, 12, 14}
      (fun a ↦ by simp only [mem_insert, mem_singleton]; omega)]; decide
  have hy : methodOneNewDiffs conwaySet 18 = 4 := by
    rw [conway_newDiffs_eq_card 18 {0, 2, 3, 12}
      (fun b ↦ by simp only [mem_insert, mem_singleton]; omega)]; decide
  refine methodOne_isAlternatingChain isMSTD_conwaySet zero_mem_conwaySet nonneg_conwaySet
    (by rw [max'_conwaySet]; norm_num) (hmod₁.trans hmod₂.symm) ?_
  rw [card_add_self_conwaySet, card_sub_self_conwaySet, hx, hy]; norm_num

/-- Conway's set with modulus `n = 20` generates an alternating MSTD/MDTS chain under Method 1. -/
theorem conway_methodOne_isAlternatingChain_20 :
    IsAlternatingChain (methodOneSeq conwaySet 20) := by
  have hmod₁ := modUniqueCount_add_conwaySet (n := 20) (Or.inr (Or.inr rfl))
  have hmod₂ := modUniqueCount_sub_conwaySet (n := 20) (Or.inr (Or.inr rfl))
  have hx : methodOneNewSums conwaySet 20 = 5 := by
    rw [conway_newSums_eq_card 20 {0, 7, 11, 12, 14}
      (fun a ↦ by simp only [mem_insert, mem_singleton]; omega)]; decide
  have hy : methodOneNewDiffs conwaySet 20 = 6 := by
    rw [conway_newDiffs_eq_card 20 {0, 2, 3, 4, 7, 14}
      (fun b ↦ by simp only [mem_insert, mem_singleton]; omega)]; decide
  refine methodOne_isAlternatingChain isMSTD_conwaySet zero_mem_conwaySet nonneg_conwaySet
    (by rw [max'_conwaySet]; norm_num) (hmod₁.trans hmod₂.symm) ?_
  rw [card_add_self_conwaySet, card_sub_self_conwaySet, hx, hy]; norm_num

/-- Exact sumset cardinalities, difference-set cardinalities, set cardinalities, and integer
diameters for the first seven terms `A₁, ..., A₇` of `methodOneSeq conwaySet 17`. -/
theorem conway_methodOne_table_17 :
    let seq := methodOneSeq conwaySet 17
    let hne (i : ℕ) (hi : 1 ≤ i) : (seq i).Nonempty := methodOneSeq_nonempty zero_mem_conwaySet hi
    (#(seq 1 + seq 1), #(seq 1 - seq 1), #(seq 1), setDiameter (seq 1) (hne 1 (by omega))) =
        (26, 25, 8, 14) ∧
      (#(seq 2 + seq 2), #(seq 2 - seq 2), #(seq 2), setDiameter (seq 2) (hne 2 (by omega))) =
        (30, 33, 9, 17) ∧
      (#(seq 3 + seq 3), #(seq 3 - seq 3), #(seq 3), setDiameter (seq 3) (hne 3 (by omega))) =
        (60, 59, 16, 31) ∧
      (#(seq 4 + seq 4), #(seq 4 - seq 4), #(seq 4), setDiameter (seq 4) (hne 4 (by omega))) =
        (64, 67, 17, 34) ∧
      (#(seq 5 + seq 5), #(seq 5 - seq 5), #(seq 5), setDiameter (seq 5) (hne 5 (by omega))) =
        (94, 93, 24, 48) ∧
      (#(seq 6 + seq 6), #(seq 6 - seq 6), #(seq 6), setDiameter (seq 6) (hne 6 (by omega))) =
        (98, 101, 25, 51) ∧
      (#(seq 7 + seq 7), #(seq 7 - seq 7), #(seq 7), setDiameter (seq 7) (hne 7 (by omega))) =
        (128, 127, 32, 65) := by
  intro seq hne
  have hn17 : conwaySet.max' ⟨0, zero_mem_conwaySet⟩ < 17 := by rw [max'_conwaySet]; norm_num
  obtain ⟨hmod₁, hmod₂, hx, hy⟩ := conway_methodOne_params_17
  have hodd_row : ∀ l : ℕ,
      #(seq (2 * l + 1) + seq (2 * l + 1)) = 26 + 34 * l ∧
        #(seq (2 * l + 1) - seq (2 * l + 1)) = 25 + 34 * l ∧
        #(seq (2 * l + 1)) = 8 * (l + 1) ∧
        setDiameter (seq (2 * l + 1)) (hne (2 * l + 1) (by omega)) = 14 + 17 * (l : ℤ) := by
    intro l
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [card_add_self_methodOneSeq_odd zero_mem_conwaySet nonneg_conwaySet hn17 l,
        card_add_self_conwaySet, hmod₁]; ring
    · rw [card_sub_self_methodOneSeq_odd zero_mem_conwaySet nonneg_conwaySet hn17 l,
        card_sub_self_conwaySet, hmod₂]; ring
    · rw [card_methodOneSeq_odd zero_mem_conwaySet nonneg_conwaySet hn17 l, card_conwaySet]; ring
    · rw [setDiameter_methodOneSeq_odd zero_mem_conwaySet nonneg_conwaySet hn17 l
        conwaySet_nonempty (hne (2 * l + 1) (by omega)), setDiameter_conwaySet]; ring
  have heven_row : ∀ {l : ℕ} (hl : 1 ≤ l),
      #(seq (2 * l) + seq (2 * l)) = #(seq (2 * l - 1) + seq (2 * l - 1)) + 4 ∧
        #(seq (2 * l) - seq (2 * l)) = #(seq (2 * l - 1) - seq (2 * l - 1)) + 8 ∧
        #(seq (2 * l)) = 8 * l + 1 ∧
        setDiameter (seq (2 * l)) (hne (2 * l) (by omega)) = 17 * (l : ℤ) := by
    intro l hl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [card_add_self_methodOneSeq_even zero_mem_conwaySet nonneg_conwaySet hn17 hl, hx]
    · rw [card_sub_self_methodOneSeq_even zero_mem_conwaySet nonneg_conwaySet hn17 hl, hy]
    · rw [card_methodOneSeq_even zero_mem_conwaySet nonneg_conwaySet hn17 hl, card_conwaySet]; ring
    · rw [setDiameter_methodOneSeq_even zero_mem_conwaySet nonneg_conwaySet hn17 hl]; ring
  have r1 := hodd_row 0
  have r3 := hodd_row 1
  have r5 := hodd_row 2
  have r7 := hodd_row 3
  have r2 := heven_row (l := 1) le_rfl
  have r4 := heven_row (l := 2) (by omega)
  have r6 := heven_row (l := 3) (by omega)
  norm_num at r1 r2 r3 r4 r5 r6 r7
  simp only [Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- When `n > 2 * max A₁` for a nonnegative finset `A₁` containing `0`, all elements of `A₁ + A₁`
are pairwise incongruent modulo `n`, so `modUniqueCount (A₁ + A₁) n = #(A₁ + A₁)`. -/
theorem modUniqueCount_add_self_eq_of_two_mul_max_lt {A₁ : Finset ℤ} {n : ℤ}
    (h0 : (0 : ℤ) ∈ A₁) (hnonneg : ∀ a ∈ A₁, 0 ≤ a) (hn : 2 * A₁.max' ⟨0, h0⟩ < n) :
    modUniqueCount (A₁ + A₁) n = #(A₁ + A₁) := by
  have hmax0 : 0 ≤ A₁.max' ⟨0, h0⟩ := le_max' A₁ 0 h0
  rw [modUniqueCount_def]
  refine card_image_of_injOn fun s₁ hs₁ s₂ hs₂ hmod ↦ ?_
  obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := mem_add.mp (mem_coe.mp hs₁)
  obtain ⟨a₂, ha₂, b₂, hb₂, rfl⟩ := mem_add.mp (mem_coe.mp hs₂)
  have h1 : a₁ + b₁ < n := by
    have := le_max' A₁ a₁ ha₁
    have := le_max' A₁ b₁ hb₁
    omega
  have h2 : a₂ + b₂ < n := by
    have := le_max' A₁ a₂ ha₂
    have := le_max' A₁ b₂ hb₂
    omega
  have h1_nn : 0 ≤ a₁ + b₁ := add_nonneg (hnonneg a₁ ha₁) (hnonneg b₁ hb₁)
  have h2_nn : 0 ≤ a₂ + b₂ := add_nonneg (hnonneg a₂ ha₂) (hnonneg b₂ hb₂)
  rwa [Int.emod_eq_of_lt h1_nn h1, Int.emod_eq_of_lt h2_nn h2] at hmod

/-- When `n > 2 * max A₁` for a nonnegative finset `A₁` containing `0`, all elements of `A₁ - A₁`
are pairwise incongruent modulo `n`, so `modUniqueCount (A₁ - A₁) n = #(A₁ - A₁)`. -/
theorem modUniqueCount_sub_self_eq_of_two_mul_max_lt {A₁ : Finset ℤ} {n : ℤ}
    (h0 : (0 : ℤ) ∈ A₁) (hnonneg : ∀ a ∈ A₁, 0 ≤ a) (hn : 2 * A₁.max' ⟨0, h0⟩ < n) :
    modUniqueCount (A₁ - A₁) n = #(A₁ - A₁) := by
  have hmax0 : 0 ≤ A₁.max' ⟨0, h0⟩ := le_max' A₁ 0 h0
  have hn_pos : 0 < n := by omega
  rw [modUniqueCount_def]
  refine card_image_of_injOn fun d₁ hd₁ d₂ hd₂ hmod ↦ ?_
  obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := mem_sub.mp (mem_coe.mp hd₁)
  obtain ⟨a₂, ha₂, b₂, hb₂, rfl⟩ := mem_sub.mp (mem_coe.mp hd₂)
  have ha₁_le := le_max' A₁ a₁ ha₁
  have hb₁_le := le_max' A₁ b₁ hb₁
  have ha₂_le := le_max' A₁ a₂ ha₂
  have hb₂_le := le_max' A₁ b₂ hb₂
  have ha₁_nn := hnonneg a₁ ha₁
  have hb₁_nn := hnonneg b₁ hb₁
  have ha₂_nn := hnonneg a₂ ha₂
  have hb₂_nn := hnonneg b₂ hb₂
  have hdiv₁ := Int.mul_ediv_add_emod (a₁ - b₁) n
  have hdiv₂ := Int.mul_ediv_add_emod (a₂ - b₂) n
  have hq_eq : (a₁ - b₁) / n = (a₂ - b₂) / n := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (a₁ - b₁) / n - (a₂ - b₂) / n ≤ -1 := by omega
      nlinarith
    · have hge : 1 ≤ (a₁ - b₁) / n - (a₂ - b₂) / n := by omega
      nlinarith
  rw [hq_eq, hmod] at hdiv₁
  linarith

/-- For any nonnegative MSTD set `A₁` containing `0`, no modulus `n > 2 * max A₁` can satisfy
`modUniqueCount (A₁ + A₁) n = modUniqueCount (A₁ - A₁) n`. -/
theorem modUniqueCount_ne_of_two_mul_max_lt {A₁ : Finset ℤ} {n : ℤ}
    (hMSTD : IsMSTD A₁) (h0 : (0 : ℤ) ∈ A₁) (hnonneg : ∀ a ∈ A₁, 0 ≤ a)
    (hn : 2 * A₁.max' ⟨0, h0⟩ < n) :
    modUniqueCount (A₁ + A₁) n ≠ modUniqueCount (A₁ - A₁) n := by
  rw [modUniqueCount_add_self_eq_of_two_mul_max_lt h0 hnonneg hn,
    modUniqueCount_sub_self_eq_of_two_mul_max_lt h0 hnonneg hn]
  have hlt := isMSTD_iff.mp hMSTD
  omega

end Papers.arxiv_2509_12829
