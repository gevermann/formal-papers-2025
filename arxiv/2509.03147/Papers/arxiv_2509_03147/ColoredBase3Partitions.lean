module

/- Source paper attribution (adapted work):
   Title: Colored base-3 partitions, sequences of polynomials, and perfect numbers
   Authors: Karl Dilcher, Larry Ericksen
   Source: https://arxiv.org/abs/2509.03147 (arXiv:2509.03147, 2025-09-03)
   Copyright © 2025 Karl Dilcher, Larry Ericksen.
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   (legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
   Provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   No endorsement by the authors or licensor is implied. -/

public import PaperLib.Combinatorics.Enumerative.ColoredPartition
public import Mathlib.Data.Finsupp.Notation

/-!
# Colored Base-3 Partitions and Polynomial Analogues

Formalization of Sections 1 and 2 of Karl Dilcher and Larry Ericksen, *Colored base-3
partitions, sequences of polynomials, and perfect numbers* (`arXiv:2509.03147`,
`perfect7.tex`).

We model 3-colored base-3 integer partitions directly on `Combinatorics.ColoredPartition` with
color multiplicity `base3ColorMult` (`0` = overlined, `1` = tilded, `2` = unmarked) and
multiplicity bounds `(1, 1, 2)` (`IsRestrictedBase3`), construct the four-variable polynomial
sequence `base3Poly` and its universal commutative-semiring specialization `base3Seq`, prove the
infinite-product generating function in `PowerSeries.WithPiTopology`, establish the combinatorial
expansion over `restrictedBase3Partitions`, and derive Table 1, Propositions 2.2–2.4, Examples 1–3,
and Corollary 2.5 (including the $4^n$ enumeration for $3^n - 1$).

## Main declarations

- Carrier & counts: `base3ColorMult`, `IsRestrictedBase3`, `restrictedBase3Partitions`,
  `restrictedBase3Count` (all under `Papers.arxiv_2509_03147`).
- Statistics: `overlineCount`, `tildeCount`, `singleUnmarkedCount`, `pairUnmarkedCount`,
  `totalParts`, `unmarkedParts`, `nonOverlineParts`, `nonTildeParts`,
  `totalParts_eq_of_isRestrictedBase3`.
- Generating function, polynomials & expansion: `base3Factor`, `base3Seq`, `base3Poly`,
  `base3Seq_eq_eval_base3Poly`, `map_base3Seq`, `hasProd_base3GenFun`, `tprod_base3Factor_eq`,
  `base3Seq_eq_sum_restrictedBase3Partitions`.
- Section 2 results & examples: `base3Poly_zero` .. `base3Poly_six`,
  `restrictedBase3Count_eq_base3Seq`, `restrictedBase3Count_three`,
  `restrictedBase3Count_twelve`, `restrictedBase3Count_values_lt_sixteen`, `coeff_base3Poly_eq`,
  `coeff_base3Poly_twelve_w_sq_x_y_z`, `coeff_base3Poly_twelve_w_x_z`, `base3Seq_zero`,
  `base3Seq_one`, `base3Seq_two`, `base3Seq_three_mul`, `base3Seq_three_mul_add_one`,
  `base3Seq_three_mul_add_two`, `base3Seq_mul_three_pow_sub_one`, `base3Seq_three_pow_sub_one`,
  `restrictedBase3Count_three_pow_sub_one`.

## Source correspondence

Anchored to `perfect7.tex` (Sections 1–2):
- `\eqref{1.1}`: `base3ColorMult`, `IsRestrictedBase3`, `restrictedBase3Partitions`,
  `restrictedBase3Count`.
- Example 1 (`n = 3`) & Example 2 (`n = 12`): `restrictedBase3Count_three`,
  `restrictedBase3Count_twelve`.
- Definition (`\eqref{2.1}`): `base3Factor`, `base3Seq`, `base3Poly`, `hasProd_base3GenFun`,
  `tprod_base3Factor_eq`, `base3Seq_eq_sum_restrictedBase3Partitions`.
- Table 1 (`0 ≤ n ≤ 6`): `base3Seq_zero`..`base3Seq_six`, `base3Poly_zero`..`base3Poly_six`.
- Proposition 2.2 & `\eqref{2.2}`: `restrictedBase3Count_eq_base3Seq`,
  `restrictedBase3Count_values_lt_sixteen`.
- Proposition 2.3 (`\label{prop:2.3}`, `\eqref{2.3}`) & Example 3: `coeff_base3Poly_eq`,
  `coeff_base3Poly_twelve_w_sq_x_y_z`, `coeff_base3Poly_twelve_w_x_z`.
- Proposition 2.4 (`\label{prop:2.4}`, `\eqref{2.4}`–`\eqref{2.6}`): `base3Seq_zero`,
  `base3Seq_one`, `base3Seq_two`, `base3Seq_three_mul`, `base3Seq_three_mul_add_one`,
  `base3Seq_three_mul_add_two`.
- Corollary 2.5 (`\label{cor:2.5}`, `\eqref{2.7}`–`\eqref{2.8}`): `base3Seq_mul_three_pow_sub_one`,
  `base3Seq_three_pow_sub_one`, `restrictedBase3Count_three_pow_sub_one`.

## Formalization notes

- In `\eqref{2.7}`, the printed source writes `S(k - 1; N)` with `N` in place
  of `Z` and uses commas instead of semicolons in `\eqref{2.7}`–`\eqref{2.8}`;
  `base3Seq_mul_three_pow_sub_one` formalizes the intended identity with `(w, x, y, z)` on both
  sides.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_03147

open Combinatorics
open scoped BigOperators Finset PowerSeries PowerSeries.WithPiTopology

/-! ### Restricted base-3 partitions -/

private lemma lt_three_pow (j : ℕ) : j < 3 ^ j := by
  induction j with
  | zero => decide
  | succ k ih => have := Nat.one_le_pow k 3 (by decide); rw [pow_succ]; omega

private lemma lt_succ_of_three_pow_le {j n : ℕ} (h : 3 ^ j ≤ n) : j < n + 1 :=
  (lt_three_pow j).trans_le (h.trans (Nat.le_succ n))

private lemma three_pow_inj {a b : ℕ} (h : (3 : ℕ) ^ a = 3 ^ b) : a = b := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact absurd h (Nat.pow_lt_pow_right (by decide : 1 < 3) hlt).ne
  · rfl
  · exact absurd h.symm (Nat.pow_lt_pow_right (by decide : 1 < 3) hgt).ne

/-- Color multiplicity sequence for base-3 partitions with 3 colors (`0` = overlined,
`1` = tilded, `2` = unmarked) supported on powers of `3`. -/
noncomputable def base3ColorMult (m : ℕ) : ℕ := by
  classical exact if ∃ j : ℕ, m = 3 ^ j then 3 else 0
theorem base3ColorMult_def (m : ℕ) :
    base3ColorMult m = by classical exact if ∃ j : ℕ, m = 3 ^ j then 3 else 0 := rfl
@[simp, grind =] theorem base3ColorMult_pow (j : ℕ) : base3ColorMult (3 ^ j) = 3 := by
  classical simp [base3ColorMult]

/-- `base3ColorMult m = 3` if and only if `m` is a power of `3`. -/
theorem base3ColorMult_eq_three_iff (m : ℕ) :
    base3ColorMult m = 3 ↔ ∃ j : ℕ, m = 3 ^ j := by
  classical rw [base3ColorMult_def]; split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h0 ↦ absurd h0 (by decide), fun hm ↦ absurd hm h⟩

/-- `base3ColorMult m = 0` when `m` is not a power of `3`. -/
theorem base3ColorMult_eq_zero_of_not_pow {m : ℕ} (h : ∀ j : ℕ, m ≠ 3 ^ j) :
    base3ColorMult m = 0 := by
  classical rw [base3ColorMult_def, ite_eq_right (fun ⟨j, hj⟩ ↦ h j hj)]

/-- Every color multiplicity in `base3ColorMult` is at most `3`. -/
theorem base3ColorMult_le_three (m : ℕ) : base3ColorMult m ≤ 3 := by
  classical rw [base3ColorMult_def]; split_ifs <;> decide

private lemma mem_parts_spec {n : ℕ} {Λ : ColoredPartition base3ColorMult n} {p : ℕ × ℕ}
    (hp : p ∈ Λ.parts) : ∃ j ∈ Finset.range (n + 1), p.1 = 3 ^ j ∧ p.2 < 3 := by
  have hc := Λ.parts_color hp
  have hne : base3ColorMult p.1 ≠ 0 := Nat.ne_of_gt ((Nat.zero_le p.2).trans_lt hc)
  have hex : ∃ j : ℕ, p.1 = 3 ^ j := by
    by_contra hnot; push Not at hnot; exact hne (base3ColorMult_eq_zero_of_not_pow hnot)
  obtain ⟨j, hj⟩ := hex
  exact ⟨j, Finset.mem_range.mpr (lt_succ_of_three_pow_le (hj ▸ Λ.le_of_mem_parts hp)),
    hj, by rwa [hj, base3ColorMult_pow] at hc⟩

private lemma count_eq_zero_of_not_mem_range {n : ℕ} (Λ : ColoredPartition base3ColorMult n)
    {j c : ℕ} (hj : n + 1 ≤ j) : Λ.parts.count (3 ^ j, c) = 0 := by
  refine Multiset.count_eq_zero.mpr fun hmem ↦ ?_
  have hlt := lt_succ_of_three_pow_le (Λ.le_of_mem_parts hmem); omega

/-- Restriction predicate of type `(1, 1, 2)` on `ColoredPartition base3ColorMult n`: at most one
overlined (`0`), one tilded (`1`), and two unmarked (`2`) occurrences of each power `3 ^ j`. -/
def IsRestrictedBase3 {n : ℕ} (Λ : ColoredPartition base3ColorMult n) : Prop :=
  ∀ j : ℕ, Λ.parts.count (3 ^ j, 0) ≤ 1 ∧ Λ.parts.count (3 ^ j, 1) ≤ 1 ∧
    Λ.parts.count (3 ^ j, 2) ≤ 2
theorem isRestrictedBase3_def {n : ℕ} (Λ : ColoredPartition base3ColorMult n) :
    IsRestrictedBase3 Λ = (∀ j : ℕ, Λ.parts.count (3 ^ j, 0) ≤ 1 ∧
      Λ.parts.count (3 ^ j, 1) ≤ 1 ∧ Λ.parts.count (3 ^ j, 2) ≤ 2) := rfl
@[simp, grind =] theorem isRestrictedBase3_iff {n : ℕ}
    (Λ : ColoredPartition base3ColorMult n) :
    IsRestrictedBase3 Λ ↔ ∀ j : ℕ, Λ.parts.count (3 ^ j, 0) ≤ 1 ∧
      Λ.parts.count (3 ^ j, 1) ≤ 1 ∧ Λ.parts.count (3 ^ j, 2) ≤ 2 := Iff.rfl

/-- Bounded characterization of `IsRestrictedBase3 Λ` over `j ∈ Finset.range (n + 1)` using
`ColoredPartition.le_of_mem_parts`. -/
theorem isRestrictedBase3_iff_ball {n : ℕ} (Λ : ColoredPartition base3ColorMult n) :
    IsRestrictedBase3 Λ ↔ ∀ j ∈ Finset.range (n + 1), Λ.parts.count (3 ^ j, 0) ≤ 1 ∧
      Λ.parts.count (3 ^ j, 1) ≤ 1 ∧ Λ.parts.count (3 ^ j, 2) ≤ 2 := by
  refine ⟨fun h j _ ↦ h j, fun h j ↦ ?_⟩
  by_cases hj : j ∈ Finset.range (n + 1)
  · exact h j hj
  · rw [Finset.mem_range, not_lt] at hj; simp [count_eq_zero_of_not_mem_range Λ hj]

/-- Decidability of `IsRestrictedBase3` via bounded search on `Finset.range (n + 1)`. -/
instance instDecidablePredIsRestrictedBase3 (n : ℕ) :
    DecidablePred (IsRestrictedBase3 (n := n)) :=
  fun Λ ↦ decidable_of_iff' _ (isRestrictedBase3_iff_ball Λ)

/-- The empty base-3 partition satisfies `IsRestrictedBase3`. -/
theorem isRestrictedBase3_empty : IsRestrictedBase3 (ColoredPartition.empty base3ColorMult) :=
  fun _ ↦ by simp [ColoredPartition.empty_parts]

/-- Finset of all colored base-3 partitions of `n` satisfying the `(1, 1, 2)` restriction. -/
noncomputable def restrictedBase3Partitions (n : ℕ) :
    Finset (ColoredPartition base3ColorMult n) :=
  (Finset.univ : Finset (ColoredPartition base3ColorMult n)).filter IsRestrictedBase3
theorem restrictedBase3Partitions_def (n : ℕ) :
    restrictedBase3Partitions n =
      (Finset.univ : Finset (ColoredPartition base3ColorMult n)).filter IsRestrictedBase3 :=
  rfl
@[simp, grind =] theorem mem_restrictedBase3Partitions {n : ℕ}
    {Λ : ColoredPartition base3ColorMult n} :
    Λ ∈ restrictedBase3Partitions n ↔ IsRestrictedBase3 Λ := by
  simp [restrictedBase3Partitions_def]

/-- Number `S(n)` of restricted colored base-3 partitions of `n`. -/
noncomputable def restrictedBase3Count (n : ℕ) : ℕ := (restrictedBase3Partitions n).card
theorem restrictedBase3Count_def (n : ℕ) :
    restrictedBase3Count n = (restrictedBase3Partitions n).card := rfl

/-- The unique restricted base-3 partition of `0` is `ColoredPartition.empty base3ColorMult`. -/
theorem restrictedBase3Partitions_zero :
    restrictedBase3Partitions 0 = {ColoredPartition.empty base3ColorMult} := by
  ext Λ; simp [Subsingleton.elim Λ (ColoredPartition.empty base3ColorMult)]

@[simp] theorem restrictedBase3Count_zero : restrictedBase3Count 0 = 1 := by
  rw [restrictedBase3Count_def, restrictedBase3Partitions_zero, Finset.card_singleton]

/-! ### Part-type statistics -/

/-- Number of overlined parts (color `0`) in `Λ`. -/
def overlineCount {n : ℕ} (Λ : ColoredPartition base3ColorMult n) : ℕ :=
  (Λ.parts.filter (·.2 = 0)).card
theorem overlineCount_def {n : ℕ} (Λ : ColoredPartition base3ColorMult n) :
    overlineCount Λ = (Λ.parts.filter (·.2 = 0)).card := rfl

/-- Number of tilded parts (color `1`) in `Λ`. -/
def tildeCount {n : ℕ} (Λ : ColoredPartition base3ColorMult n) : ℕ :=
  (Λ.parts.filter (·.2 = 1)).card
theorem tildeCount_def {n : ℕ} (Λ : ColoredPartition base3ColorMult n) :
    tildeCount Λ = (Λ.parts.filter (·.2 = 1)).card := rfl

/-- Number of unmarked parts (color `2`) in `Λ`. -/
def unmarkedParts {n : ℕ} (Λ : ColoredPartition base3ColorMult n) : ℕ :=
  (Λ.parts.filter (·.2 = 2)).card
theorem unmarkedParts_def {n : ℕ} (Λ : ColoredPartition base3ColorMult n) :
    unmarkedParts Λ = (Λ.parts.filter (·.2 = 2)).card := rfl

/-- Total number of parts in `Λ`. -/
def totalParts {n : ℕ} (Λ : ColoredPartition base3ColorMult n) : ℕ := Λ.parts.card
theorem totalParts_def {n : ℕ} (Λ : ColoredPartition base3ColorMult n) :
    totalParts Λ = Λ.parts.card := rfl

/-- Number of parts in `Λ` that are not overlined (color `≠ 0`). -/
def nonOverlineParts {n : ℕ} (Λ : ColoredPartition base3ColorMult n) : ℕ :=
  (Λ.parts.filter (·.2 ≠ 0)).card
theorem nonOverlineParts_def {n : ℕ} (Λ : ColoredPartition base3ColorMult n) :
    nonOverlineParts Λ = (Λ.parts.filter (·.2 ≠ 0)).card := rfl

/-- Number of parts in `Λ` that are not tilded (color `≠ 1`). -/
def nonTildeParts {n : ℕ} (Λ : ColoredPartition base3ColorMult n) : ℕ :=
  (Λ.parts.filter (·.2 ≠ 1)).card
theorem nonTildeParts_def {n : ℕ} (Λ : ColoredPartition base3ColorMult n) :
    nonTildeParts Λ = (Λ.parts.filter (·.2 ≠ 1)).card := rfl

/-- Number of powers `3 ^ j` appearing as a single unmarked part (color `2` with count `1`). -/
def singleUnmarkedCount {n : ℕ} (Λ : ColoredPartition base3ColorMult n) : ℕ :=
  #{j ∈ Finset.range (n + 1) | Λ.parts.count (3 ^ j, 2) = 1}
theorem singleUnmarkedCount_def {n : ℕ} (Λ : ColoredPartition base3ColorMult n) :
    singleUnmarkedCount Λ = #{j ∈ Finset.range (n + 1) | Λ.parts.count (3 ^ j, 2) = 1} := rfl

/-- Number of powers `3 ^ j` appearing as a pair of unmarked parts (color `2` with count `2`). -/
def pairUnmarkedCount {n : ℕ} (Λ : ColoredPartition base3ColorMult n) : ℕ :=
  #{j ∈ Finset.range (n + 1) | Λ.parts.count (3 ^ j, 2) = 2}
theorem pairUnmarkedCount_def {n : ℕ} (Λ : ColoredPartition base3ColorMult n) :
    pairUnmarkedCount Λ = #{j ∈ Finset.range (n + 1) | Λ.parts.count (3 ^ j, 2) = 2} := rfl

@[simp] theorem overlineCount_empty :
    overlineCount (ColoredPartition.empty base3ColorMult) = 0 := by simp [overlineCount_def]
@[simp] theorem tildeCount_empty :
    tildeCount (ColoredPartition.empty base3ColorMult) = 0 := by simp [tildeCount_def]
@[simp] theorem unmarkedParts_empty :
    unmarkedParts (ColoredPartition.empty base3ColorMult) = 0 := by simp [unmarkedParts_def]
@[simp] theorem totalParts_empty :
    totalParts (ColoredPartition.empty base3ColorMult) = 0 := by simp [totalParts_def]
@[simp] theorem nonOverlineParts_empty :
    nonOverlineParts (ColoredPartition.empty base3ColorMult) = 0 := by simp [nonOverlineParts_def]
@[simp] theorem nonTildeParts_empty :
    nonTildeParts (ColoredPartition.empty base3ColorMult) = 0 := by simp [nonTildeParts_def]
@[simp] theorem singleUnmarkedCount_empty :
    singleUnmarkedCount (ColoredPartition.empty base3ColorMult) = 0 := by
  simp [singleUnmarkedCount_def]
@[simp] theorem pairUnmarkedCount_empty :
    pairUnmarkedCount (ColoredPartition.empty base3ColorMult) = 0 := by simp [pairUnmarkedCount_def]

private lemma card_filter_cons_ite (P : ℕ × ℕ → Prop) [DecidablePred P]
    (p : ℕ × ℕ) (s : Multiset (ℕ × ℕ)) :
    ((p ::ₘ s).filter P).card = (s.filter P).card + if P p then 1 else 0 := by
  split_ifs with hp <;>
    simp [Multiset.filter_cons_of_pos, Multiset.filter_cons_of_neg, hp]

@[simp] theorem overlineCount_insertPart {n : ℕ} (Λ : ColoredPartition base3ColorMult n)
    (m c : ℕ) (hm : 0 < m) (hc : c < base3ColorMult m) :
    overlineCount (Λ.insertPart m c hm hc) = overlineCount Λ + if c = 0 then 1 else 0 := by
  simpa [overlineCount_def] using card_filter_cons_ite (·.2 = 0) (m, c) Λ.parts
@[simp] theorem tildeCount_insertPart {n : ℕ} (Λ : ColoredPartition base3ColorMult n)
    (m c : ℕ) (hm : 0 < m) (hc : c < base3ColorMult m) :
    tildeCount (Λ.insertPart m c hm hc) = tildeCount Λ + if c = 1 then 1 else 0 := by
  simpa [tildeCount_def] using card_filter_cons_ite (·.2 = 1) (m, c) Λ.parts
@[simp] theorem unmarkedParts_insertPart {n : ℕ} (Λ : ColoredPartition base3ColorMult n)
    (m c : ℕ) (hm : 0 < m) (hc : c < base3ColorMult m) :
    unmarkedParts (Λ.insertPart m c hm hc) = unmarkedParts Λ + if c = 2 then 1 else 0 := by
  simpa [unmarkedParts_def] using card_filter_cons_ite (·.2 = 2) (m, c) Λ.parts
@[simp] theorem totalParts_insertPart {n : ℕ} (Λ : ColoredPartition base3ColorMult n)
    (m c : ℕ) (hm : 0 < m) (hc : c < base3ColorMult m) :
    totalParts (Λ.insertPart m c hm hc) = totalParts Λ + 1 := by simp [totalParts_def]
@[simp] theorem nonOverlineParts_insertPart {n : ℕ} (Λ : ColoredPartition base3ColorMult n)
    (m c : ℕ) (hm : 0 < m) (hc : c < base3ColorMult m) :
    nonOverlineParts (Λ.insertPart m c hm hc) =
      nonOverlineParts Λ + if c ≠ 0 then 1 else 0 := by
  simpa [nonOverlineParts_def] using card_filter_cons_ite (·.2 ≠ 0) (m, c) Λ.parts
@[simp] theorem nonTildeParts_insertPart {n : ℕ} (Λ : ColoredPartition base3ColorMult n)
    (m c : ℕ) (hm : 0 < m) (hc : c < base3ColorMult m) :
    nonTildeParts (Λ.insertPart m c hm hc) = nonTildeParts Λ + if c ≠ 1 then 1 else 0 := by
  simpa [nonTildeParts_def] using card_filter_cons_ite (·.2 ≠ 1) (m, c) Λ.parts

private lemma card_filter_color_eq_sum_count {n : ℕ} (s : Multiset (ℕ × ℕ))
    (hs : ∀ p ∈ s, ∃ j ∈ Finset.range (n + 1), p.1 = 3 ^ j ∧ p.2 < 3) (c : ℕ) :
    (s.filter (·.2 = c)).card = ∑ j ∈ Finset.range (n + 1), s.count (3 ^ j, c) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons p s ih =>
    obtain ⟨j₀, hj₀, hp1, _⟩ := hs p (Multiset.mem_cons_self p s)
    have ih' := ih fun q hq ↦ hs q (Multiset.mem_cons_of_mem hq)
    by_cases hpc : p.2 = c
    · have hp_eq : p = (3 ^ j₀, c) := Prod.ext hp1 hpc
      simp only [Multiset.filter_cons, hpc, ↓reduceIte, Multiset.card_add, Multiset.card_singleton,
        ih']
      simp_rw [Multiset.count_cons, hp_eq]
      have hsum : (∑ j ∈ Finset.range (n + 1),
          (s.count (3 ^ j, c) + if (3 ^ j, c) = (3 ^ j₀, c) then 1 else 0)) =
          (∑ j ∈ Finset.range (n + 1), s.count (3 ^ j, c)) +
            ∑ j ∈ Finset.range (n + 1), if j = j₀ then 1 else 0 := by
        rw [Finset.sum_add_distrib]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hinj : ∀ x y : ℕ, (3 : ℕ) ^ x = 3 ^ y ↔ x = y := fun x y ↦ ⟨three_pow_inj, congrArg _⟩
        simp [Prod.ext_iff, hinj]
      rw [hsum, Finset.sum_ite_eq', ite_eq_left hj₀, add_comm 1]
    · simp only [Multiset.filter_cons, hpc, ↓reduceIte, zero_add, ih']
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [Multiset.count_cons_of_ne (fun h ↦ hpc (congrArg Prod.snd h).symm)]

/-- Sum-of-counts expression for `overlineCount`. -/
theorem overlineCount_eq_sum_count {n : ℕ} (Λ : ColoredPartition base3ColorMult n) :
    overlineCount Λ = ∑ j ∈ Finset.range (n + 1), Λ.parts.count (3 ^ j, 0) :=
  card_filter_color_eq_sum_count Λ.parts (fun _ hp ↦ mem_parts_spec hp) 0
/-- Sum-of-counts expression for `tildeCount`. -/
theorem tildeCount_eq_sum_count {n : ℕ} (Λ : ColoredPartition base3ColorMult n) :
    tildeCount Λ = ∑ j ∈ Finset.range (n + 1), Λ.parts.count (3 ^ j, 1) :=
  card_filter_color_eq_sum_count Λ.parts (fun _ hp ↦ mem_parts_spec hp) 1
/-- Sum-of-counts expression for `unmarkedParts`. -/
theorem unmarkedParts_eq_sum_count {n : ℕ} (Λ : ColoredPartition base3ColorMult n) :
    unmarkedParts Λ = ∑ j ∈ Finset.range (n + 1), Λ.parts.count (3 ^ j, 2) :=
  card_filter_color_eq_sum_count Λ.parts (fun _ hp ↦ mem_parts_spec hp) 2
/-- Partition of `totalParts Λ` into overlined and non-overlined parts. -/
theorem overlineCount_add_nonOverlineParts_eq_totalParts {n : ℕ}
    (Λ : ColoredPartition base3ColorMult n) :
    overlineCount Λ + nonOverlineParts Λ = totalParts Λ := by
  rw [overlineCount_def, nonOverlineParts_def, totalParts_def, ← Multiset.countP_eq_card_filter,
    ← Multiset.countP_eq_card_filter, ← Multiset.card_eq_countP_add_countP]
/-- Partition of `totalParts Λ` into tilded and non-tilded parts. -/
theorem tildeCount_add_nonTildeParts_eq_totalParts {n : ℕ}
    (Λ : ColoredPartition base3ColorMult n) :
    tildeCount Λ + nonTildeParts Λ = totalParts Λ := by
  rw [tildeCount_def, nonTildeParts_def, totalParts_def, ← Multiset.countP_eq_card_filter,
    ← Multiset.countP_eq_card_filter, ← Multiset.card_eq_countP_add_countP]

private lemma card_filter_color_partition {s : Multiset (ℕ × ℕ)} (hs : ∀ p ∈ s, p.2 < 3) :
    (s.filter (·.2 = 0)).card + (s.filter (·.2 = 1)).card + (s.filter (·.2 = 2)).card =
      s.card ∧
    (s.filter (·.2 ≠ 0)).card = (s.filter (·.2 = 1)).card + (s.filter (·.2 = 2)).card ∧
    (s.filter (·.2 ≠ 1)).card = (s.filter (·.2 = 0)).card + (s.filter (·.2 = 2)).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons p s ih =>
    have hp := hs p (Multiset.mem_cons_self p s)
    obtain ⟨h1, h2, h3⟩ := ih fun q hq ↦ hs q (Multiset.mem_cons_of_mem hq)
    rw [card_filter_cons_ite (·.2 = 0), card_filter_cons_ite (·.2 = 1),
      card_filter_cons_ite (·.2 = 2), card_filter_cons_ite (·.2 ≠ 0),
      card_filter_cons_ite (·.2 ≠ 1), Multiset.card_cons]
    rcases (by omega : p.2 = 0 ∨ p.2 = 1 ∨ p.2 = 2) with h | h | h
    · rw [ite_eq_left h, ite_eq_right (by omega : ¬ p.2 = 1), ite_eq_right (by omega : ¬ p.2 = 2),
        ite_eq_right (by omega : ¬ p.2 ≠ 0), ite_eq_left (by omega : p.2 ≠ 1)]
      exact ⟨by omega, by omega, by omega⟩
    · rw [ite_eq_right (by omega : ¬ p.2 = 0), ite_eq_left h, ite_eq_right (by omega : ¬ p.2 = 2),
        ite_eq_left (by omega : p.2 ≠ 0), ite_eq_right (by omega : ¬ p.2 ≠ 1)]
      exact ⟨by omega, by omega, by omega⟩
    · rw [ite_eq_right (by omega : ¬ p.2 = 0), ite_eq_right (by omega : ¬ p.2 = 1), ite_eq_left h,
        ite_eq_left (by omega : p.2 ≠ 0), ite_eq_left (by omega : p.2 ≠ 1)]
      exact ⟨by omega, by omega, by omega⟩

private lemma part_color_lt_three {n : ℕ} {Λ : ColoredPartition base3ColorMult n}
    {p : ℕ × ℕ} (hp : p ∈ Λ.parts) : p.2 < 3 := by
  obtain ⟨_, _, _, hc⟩ := mem_parts_spec hp; exact hc

/-- Decomposition of non-overlined parts into tilded and unmarked parts. -/
theorem nonOverlineParts_eq_tildeCount_add_unmarkedParts {n : ℕ}
    (Λ : ColoredPartition base3ColorMult n) :
    nonOverlineParts Λ = tildeCount Λ + unmarkedParts Λ :=
  (card_filter_color_partition fun _ hp ↦ part_color_lt_three hp).2.1
/-- Decomposition of non-tilded parts into overlined and unmarked parts. -/
theorem nonTildeParts_eq_overlineCount_add_unmarkedParts {n : ℕ}
    (Λ : ColoredPartition base3ColorMult n) :
    nonTildeParts Λ = overlineCount Λ + unmarkedParts Λ :=
  (card_filter_color_partition fun _ hp ↦ part_color_lt_three hp).2.2
/-- Total parts equals the sum of overlined, tilded, and unmarked parts. -/
theorem overlineCount_add_tildeCount_add_unmarkedParts_eq_totalParts {n : ℕ}
    (Λ : ColoredPartition base3ColorMult n) :
    overlineCount Λ + tildeCount Λ + unmarkedParts Λ = totalParts Λ :=
  (card_filter_color_partition fun _ hp ↦ part_color_lt_three hp).1

/-- Under `IsRestrictedBase3 Λ`, unmarked parts split into single unmarked parts and pairs of
unmarked parts. -/
theorem unmarkedParts_eq_of_isRestrictedBase3 {n : ℕ}
    {Λ : ColoredPartition base3ColorMult n} (hΛ : IsRestrictedBase3 Λ) :
    unmarkedParts Λ = singleUnmarkedCount Λ + 2 * pairUnmarkedCount Λ := by
  rw [unmarkedParts_eq_sum_count, singleUnmarkedCount_def, pairUnmarkedCount_def,
    Finset.card_filter, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hle : Λ.parts.count (3 ^ j, 2) ≤ 2 := (hΛ j).2.2
  rcases (by omega : Λ.parts.count (3 ^ j, 2) = 0 ∨ Λ.parts.count (3 ^ j, 2) = 1 ∨
    Λ.parts.count (3 ^ j, 2) = 2) with h | h | h <;> simp [h]

/-- Under `IsRestrictedBase3 Λ`, `overlineCount + tildeCount + singleUnmarkedCount + 2 *
pairUnmarkedCount = totalParts`. -/
theorem totalParts_eq_of_isRestrictedBase3 {n : ℕ}
    {Λ : ColoredPartition base3ColorMult n} (hΛ : IsRestrictedBase3 Λ) :
    overlineCount Λ + tildeCount Λ + singleUnmarkedCount Λ + 2 * pairUnmarkedCount Λ =
      totalParts Λ := by
  rw [← overlineCount_add_tildeCount_add_unmarkedParts_eq_totalParts Λ,
    unmarkedParts_eq_of_isRestrictedBase3 hΛ]; ring

/-! ### Generating function factors, polynomials, and infinite product -/

/-- Single-power factor `(1 + w X^{3^j})(1 + x X^{3^j})(1 + y X^{3^j} + z X^{2 \cdot 3^j})` of
the colored base-3 partition generating product over any commutative semiring `R`. -/
noncomputable def base3Factor {R : Type*} [CommSemiring R] (w x y z : R) (j : ℕ) :
    PowerSeries R :=
  (1 + PowerSeries.C w * PowerSeries.X ^ (3 ^ j)) *
    (1 + PowerSeries.C x * PowerSeries.X ^ (3 ^ j)) *
    (1 + PowerSeries.C y * PowerSeries.X ^ (3 ^ j) + PowerSeries.C z * PowerSeries.X ^ (2 * 3 ^ j))

theorem base3Factor_def {R : Type*} [CommSemiring R] (w x y z : R) (j : ℕ) :
    base3Factor w x y z j =
      (1 + PowerSeries.C w * PowerSeries.X ^ (3 ^ j)) *
        (1 + PowerSeries.C x * PowerSeries.X ^ (3 ^ j)) *
        (1 + PowerSeries.C y * PowerSeries.X ^ (3 ^ j) +
          PowerSeries.C z * PowerSeries.X ^ (2 * 3 ^ j)) := rfl

@[simp] theorem constantCoeff_base3Factor {R : Type*} [CommSemiring R] (w x y z : R) (j : ℕ) :
    (base3Factor w x y z j).constantCoeff = 1 := by
  have h1 : (3 : ℕ) ^ j ≠ 0 := pow_ne_zero j (by decide)
  have h2 : 2 * (3 : ℕ) ^ j ≠ 0 := mul_ne_zero (by decide) h1
  simp [base3Factor_def, h2]
@[simp] theorem map_base3Factor {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (w x y z : R) (j : ℕ) :
    PowerSeries.map φ (base3Factor w x y z j) = base3Factor (φ w) (φ x) (φ y) (φ z) j := by
  simp [base3Factor_def]

/-- Expanded form of the `j = 0` factor `base3Factor w x y z 0`. -/
theorem base3Factor_zero_eq {R : Type*} [CommSemiring R] (w x y z : R) :
    base3Factor w x y z 0 = 1 + PowerSeries.C (w + x + y) * PowerSeries.X +
      PowerSeries.C (w * x + w * y + x * y + z) * PowerSeries.X ^ 2 +
      PowerSeries.C (w * x * y + w * z + x * z) * PowerSeries.X ^ 3 +
      PowerSeries.C (w * x * z) * PowerSeries.X ^ 4 := by
  simp only [base3Factor_def, pow_zero, pow_one, mul_one, map_add, map_mul]; ring

/-- Universal four-variable sequence `S(n; (w, x, y, z))` over any commutative semiring `R`. -/
noncomputable def base3Seq {R : Type*} [CommSemiring R] (w x y z : R) (n : ℕ) : R :=
  (∏ j ∈ Finset.range (n + 1), base3Factor w x y z j).coeff n
theorem base3Seq_def {R : Type*} [CommSemiring R] (w x y z : R) (n : ℕ) :
    base3Seq w x y z n = (∏ j ∈ Finset.range (n + 1), base3Factor w x y z j).coeff n := rfl

/-- Semiring-homomorphism functoriality of `base3Seq`. -/
@[simp] theorem map_base3Seq {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (w x y z : R) (n : ℕ) :
    φ (base3Seq w x y z n) = base3Seq (φ w) (φ x) (φ y) (φ z) n := by
  rw [base3Seq_def, base3Seq_def, ← PowerSeries.coeff_map, map_prod]; simp_rw [map_base3Factor]

/-- Four-variable polynomial `S(n; Z) ∈ ℤ[w, x, y, z]` with variables `0 ↦ w`, `1 ↦ x`, `2 ↦ y`,
`3 ↦ z`. -/
noncomputable def base3Poly (n : ℕ) : MvPolynomial (Fin 4) ℤ :=
  base3Seq (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3) n
theorem base3Poly_def (n : ℕ) :
    base3Poly n =
      base3Seq (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3) n := rfl

/-- Evaluating `base3Poly n` at `(w, x, y, z)` in any commutative ring `R` yields
`base3Seq w x y z n`. -/
theorem base3Seq_eq_eval_base3Poly {R : Type*} [CommRing R] (w x y z : R) (n : ℕ) :
    base3Seq w x y z n = MvPolynomial.aeval ![w, x, y, z] (base3Poly n) := by
  rw [base3Poly_def, ← AlgHom.coe_toRingHom, map_base3Seq]; simp

/-- `eval₂ (Int.castRingHom R)` evaluation of `base3Poly n` equals `base3Seq w x y z n`. -/
theorem base3Seq_eq_eval₂_base3Poly {R : Type*} [CommRing R] (w x y z : R) (n : ℕ) :
    base3Seq w x y z n = MvPolynomial.eval₂ (Int.castRingHom R) ![w, x, y, z] (base3Poly n) := by
  rw [base3Seq_eq_eval_base3Poly, MvPolynomial.aeval_def]; rfl

/-- Integer evaluation of `base3Poly n` equals `base3Seq w x y z n` over `ℤ`. -/
theorem base3Seq_int_eq_eval_base3Poly (w x y z : ℤ) (n : ℕ) :
    base3Seq w x y z n = MvPolynomial.eval ![w, x, y, z] (base3Poly n) := by
  simpa using base3Seq_eq_eval_base3Poly w x y z n

private lemma exists_one_add_X_pow_mul_base3Factor {R : Type*} [CommSemiring R]
    (w x y z : R) {n j : ℕ} (hj : n + 1 ≤ j) :
    ∃ q : R⟦X⟧, base3Factor w x y z j = 1 + PowerSeries.X ^ (n + 1) * q := by
  have hj3 : n + 1 ≤ 3 ^ j := hj.trans (lt_three_pow j).le
  set t : R⟦X⟧ := PowerSeries.X ^ (n + 1); set u : R⟦X⟧ := PowerSeries.X ^ (3 ^ j - (n + 1))
  set v : R⟦X⟧ := PowerSeries.X ^ (3 ^ j - (n + 1) + 3 ^ j)
  have hx1 : (PowerSeries.X : R⟦X⟧) ^ (3 ^ j) = t * u := by rw [← pow_add, Nat.add_sub_of_le hj3]
  have hx2 : (PowerSeries.X : R⟦X⟧) ^ (2 * 3 ^ j) = t * v := by
    rw [← pow_add, show (n + 1) + (3 ^ j - (n + 1) + 3 ^ j) = 2 * 3 ^ j by omega]
  rw [base3Factor_def, hx1, hx2]
  refine ⟨PowerSeries.C w * u + PowerSeries.C x * u + (PowerSeries.C y * u + PowerSeries.C z * v) +
      t * (PowerSeries.C w * u * (PowerSeries.C x * u) +
        PowerSeries.C w * u * (PowerSeries.C y * u + PowerSeries.C z * v) +
        PowerSeries.C x * u * (PowerSeries.C y * u + PowerSeries.C z * v)) +
      t * t * (PowerSeries.C w * u * (PowerSeries.C x * u) *
        (PowerSeries.C y * u + PowerSeries.C z * v)), by ring⟩

private lemma coeff_prod_base3Factor_eq_of_subset {R : Type*} [CommSemiring R]
    (w x y z : R) {n : ℕ} {s : Finset ℕ} (hs : Finset.range (n + 1) ⊆ s) :
    (∏ j ∈ s, base3Factor w x y z j).coeff n = base3Seq w x y z n := by
  classical
  have hprod : ∃ q : R⟦X⟧, (∏ j ∈ s \ Finset.range (n + 1), base3Factor w x y z j) =
      1 + PowerSeries.X ^ (n + 1) * q := by
    refine Finset.prod_induction (fun j ↦ base3Factor w x y z j)
      (fun g ↦ ∃ q : R⟦X⟧, g = 1 + PowerSeries.X ^ (n + 1) * q) ?_ ⟨0, by simp⟩ fun j hj ↦ ?_
    · rintro g₁ g₂ ⟨q₁, rfl⟩ ⟨q₂, rfl⟩
      exact ⟨q₁ + q₂ + PowerSeries.X ^ (n + 1) * q₁ * q₂, by ring⟩
    · have hnot := (Finset.mem_sdiff.mp hj).2; rw [Finset.mem_range, not_lt] at hnot
      exact exists_one_add_X_pow_mul_base3Factor w x y z hnot
  obtain ⟨q, hq⟩ := hprod
  rw [← Finset.prod_sdiff hs, mul_comm, hq, mul_add, mul_one, map_add,
    show (∏ j ∈ Finset.range (n + 1), base3Factor w x y z j) * (PowerSeries.X ^ (n + 1) * q) =
      PowerSeries.X ^ (n + 1) * ((∏ j ∈ Finset.range (n + 1), base3Factor w x y z j) * q) by ring,
    PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega : ¬ n + 1 ≤ n), add_zero, base3Seq_def]

/-- Finite-cutoff stability for `base3Seq`: any finite product through `N ≥ n` has the same
`n`-th coefficient as `base3Seq w x y z n`. -/
theorem coeff_prod_base3Factor_of_le {R : Type*} [CommSemiring R] (w x y z : R)
    {n N : ℕ} (hn : n ≤ N) :
    (∏ j ∈ Finset.range (N + 1), base3Factor w x y z j).coeff n = base3Seq w x y z n :=
  coeff_prod_base3Factor_eq_of_subset w x y z (Finset.range_mono (Nat.succ_le_succ hn))

/-- Coefficientwise convergence (`HasProd`) of the infinite product of `base3Factor w x y z` to
`PowerSeries.mk (base3Seq w x y z)` in `PowerSeries.WithPiTopology` over any topological
commutative semiring `R`. -/
theorem hasProd_base3GenFun {R : Type*} [CommSemiring R] [TopologicalSpace R] (w x y z : R) :
    HasProd (base3Factor w x y z) (PowerSeries.mk (base3Seq w x y z)) := by
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  refine fun n ↦ tendsto_atTop_of_eventually_const (i₀ := Finset.range (n + 1)) fun s hs ↦ ?_
  rw [PowerSeries.coeff_mk]; exact coeff_prod_base3Factor_eq_of_subset w x y z hs

/-- Infinite product identity (`tprod` form) equating `∏' j, base3Factor w x y z j` to
`PowerSeries.mk (base3Seq w x y z)` over any Hausdorff topological commutative semiring `R`. -/
theorem tprod_base3Factor_eq {R : Type*} [CommSemiring R] [TopologicalSpace R] [T2Space R]
    (w x y z : R) : ∏' j : ℕ, base3Factor w x y z j = PowerSeries.mk (base3Seq w x y z) :=
  (hasProd_base3GenFun w x y z).tprod_eq

/-! ### Central combinatorial expansion -/

private def choiceWeight {R : Type*} [CommSemiring R] (w x y z : R)
    (u : Fin 2 × Fin 2 × Fin 3) : R :=
  w ^ u.1.1 * x ^ u.2.1.1 * (if u.2.2.1 = 1 then y else if u.2.2.1 = 2 then z else 1)

private def choiceDeg (j : ℕ) (u : Fin 2 × Fin 2 × Fin 3) : ℕ :=
  (u.1.1 + u.2.1.1 + u.2.2.1) * 3 ^ j

private lemma base3Factor_eq_sum_choice {R : Type*} [CommSemiring R] (w x y z : R) (j : ℕ) :
    base3Factor w x y z j = ∑ u : Fin 2 × Fin 2 × Fin 3,
      PowerSeries.C (choiceWeight w x y z u) * PowerSeries.X ^ choiceDeg j u := by
  have ha : (1 + PowerSeries.C w * PowerSeries.X ^ (3 ^ j)) =
      ∑ a : Fin 2, PowerSeries.C (w ^ a.1) * PowerSeries.X ^ (a.1 * 3 ^ j) := by
    rw [Fin.sum_univ_two]; simp
  have hb : (1 + PowerSeries.C x * PowerSeries.X ^ (3 ^ j)) =
      ∑ b : Fin 2, PowerSeries.C (x ^ b.1) * PowerSeries.X ^ (b.1 * 3 ^ j) := by
    rw [Fin.sum_univ_two]; simp
  have hc : (1 + PowerSeries.C y * PowerSeries.X ^ (3 ^ j) +
      PowerSeries.C z * PowerSeries.X ^ (2 * 3 ^ j)) = ∑ c : Fin 3,
      PowerSeries.C (if c.1 = 1 then y else if c.1 = 2 then z else 1) *
        PowerSeries.X ^ (c.1 * 3 ^ j) := by
    rw [Fin.sum_univ_three]; simp
  have hab : (∑ a : Fin 2, PowerSeries.C (w ^ a.1) * PowerSeries.X ^ (a.1 * 3 ^ j)) *
      (∑ b : Fin 2, PowerSeries.C (x ^ b.1) * PowerSeries.X ^ (b.1 * 3 ^ j)) =
      ∑ a : Fin 2, ∑ b : Fin 2, PowerSeries.C (w ^ a.1) * PowerSeries.X ^ (a.1 * 3 ^ j) *
        (PowerSeries.C (x ^ b.1) * PowerSeries.X ^ (b.1 * 3 ^ j)) := by
    rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
  rw [base3Factor_def, ha, hb, hc, hab, Finset.sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_; simp only [choiceWeight, choiceDeg, map_mul]
  have hdeg : a.1 * 3 ^ j + b.1 * 3 ^ j + c.1 * 3 ^ j = (a.1 + b.1 + c.1) * 3 ^ j := by ring
  rw [← hdeg]; ring

private def partitionToChoice (n : ℕ) (Λ : ColoredPartition base3ColorMult n)
    (hΛ : IsRestrictedBase3 Λ) : Fin (n + 1) → Fin 2 × Fin 2 × Fin 3 :=
  fun j ↦ (⟨Λ.parts.count (3 ^ j.1, 0), Nat.lt_succ_of_le (hΛ j.1).1⟩,
    ⟨Λ.parts.count (3 ^ j.1, 1), Nat.lt_succ_of_le (hΛ j.1).2.1⟩,
    ⟨Λ.parts.count (3 ^ j.1, 2), Nat.lt_succ_of_le (hΛ j.1).2.2⟩)

private def choiceToParts (n : ℕ) (f : Fin (n + 1) → Fin 2 × Fin 2 × Fin 3) :
    Multiset (ℕ × ℕ) :=
  ∑ j : Fin (n + 1), (Multiset.replicate (f j).1.1 (3 ^ j.1, 0) +
    Multiset.replicate (f j).2.1.1 (3 ^ j.1, 1) + Multiset.replicate (f j).2.2.1 (3 ^ j.1, 2))

private lemma sum_map_fst_choiceToParts (n : ℕ) (f : Fin (n + 1) → Fin 2 × Fin 2 × Fin 3) :
    ((choiceToParts n f).map Prod.fst).sum = ∑ j : Fin (n + 1), choiceDeg j.1 (f j) := by
  classical
  have hmap_sum : ∀ (s : Finset (Fin (n + 1))) (g : Fin (n + 1) → Multiset (ℕ × ℕ)),
      ((∑ j ∈ s, g j).map Prod.fst).sum = ∑ j ∈ s, ((g j).map Prod.fst).sum := by
    intro s g; induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Multiset.map_add, Multiset.sum_add, ih, Finset.sum_insert ha]
  rw [choiceToParts, hmap_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate,
    smul_eq_mul, choiceDeg]; ring

private lemma count_choiceToParts (n : ℕ) (f : Fin (n + 1) → Fin 2 × Fin 2 × Fin 3)
    (k : Fin (n + 1)) (c : ℕ) :
    (choiceToParts n f).count (3 ^ k.1, c) =
      if c = 0 then (f k).1.1 else if c = 1 then (f k).2.1.1
      else if c = 2 then (f k).2.2.1 else 0 := by
  classical
  rw [choiceToParts, Multiset.count_sum', Finset.sum_eq_single k]
  · simp only [Multiset.count_add, Multiset.count_replicate]
    rcases eq_or_ne c 0 with rfl | h0
    · simp
    · rcases eq_or_ne c 1 with rfl | h1
      · simp
      · rcases eq_or_ne c 2 with rfl | h2
        · simp
        · simp [h0, h1, h2, h0.symm, h1.symm, h2.symm]
  · intro j _ hjk
    have hne : (3 ^ j.1 : ℕ) ≠ 3 ^ k.1 := fun h ↦ hjk (Fin.ext (three_pow_inj h))
    simp [Multiset.count_add, Multiset.count_replicate, hne]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma count_choiceToParts_ge (n : ℕ) (f : Fin (n + 1) → Fin 2 × Fin 2 × Fin 3)
    {k c : ℕ} (hk : n + 1 ≤ k) : (choiceToParts n f).count (3 ^ k, c) = 0 := by
  rw [choiceToParts, Multiset.count_sum']
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hne : (3 ^ j.1 : ℕ) ≠ 3 ^ k := fun h ↦ by have := three_pow_inj h; omega
  simp [Multiset.count_add, Multiset.count_replicate, hne]

private lemma mem_choiceToParts {n : ℕ} {f : Fin (n + 1) → Fin 2 × Fin 2 × Fin 3} {p : ℕ × ℕ}
    (hp : p ∈ choiceToParts n f) : ∃ j : Fin (n + 1), p.1 = 3 ^ j.1 ∧ p.2 < 3 := by
  rw [choiceToParts, Multiset.mem_sum] at hp; obtain ⟨j, _, hj⟩ := hp
  simp only [Multiset.mem_add, Multiset.mem_replicate] at hj
  rcases hj with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> exact ⟨j, rfl, by simp⟩

private def choiceToPartition (n : ℕ) (f : Fin (n + 1) → Fin 2 × Fin 2 × Fin 3)
    (hf : ∑ j : Fin (n + 1), choiceDeg j.1 (f j) = n) : ColoredPartition base3ColorMult n where
  parts := choiceToParts n f
  parts_pos hp := by
    obtain ⟨j, hj, _⟩ := mem_choiceToParts hp; rw [hj]; exact Nat.pow_pos (by decide)
  parts_color hp := by obtain ⟨j, hj, hc⟩ := mem_choiceToParts hp; rwa [hj, base3ColorMult_pow]
  parts_sum := (sum_map_fst_choiceToParts n f).trans hf

private lemma isRestrictedBase3_choiceToPartition (n : ℕ)
    (f : Fin (n + 1) → Fin 2 × Fin 2 × Fin 3)
    (hf : ∑ j : Fin (n + 1), choiceDeg j.1 (f j) = n) :
    IsRestrictedBase3 (choiceToPartition n f hf) := by
  intro k; by_cases hk : k < n + 1
  · let k' : Fin (n + 1) := ⟨k, hk⟩; dsimp [choiceToPartition]
    rw [count_choiceToParts n f k' 0, count_choiceToParts n f k' 1, count_choiceToParts n f k' 2]
    exact ⟨Nat.le_of_lt_succ (f k').1.2, Nat.le_of_lt_succ (f k').2.1.2,
      Nat.le_of_lt_succ (f k').2.2.2⟩
  · dsimp [choiceToPartition]; simp [count_choiceToParts_ge n f (not_lt.mp hk)]

private lemma choiceToParts_partitionToChoice {n : ℕ} (Λ : ColoredPartition base3ColorMult n)
    (hΛ : IsRestrictedBase3 Λ) : choiceToParts n (partitionToChoice n Λ hΛ) = Λ.parts := by
  ext q; by_cases hq : q ∈ Λ.parts
  · obtain ⟨j, hj_mem, h1, h3⟩ := mem_parts_spec hq
    let j' : Fin (n + 1) := ⟨j, Finset.mem_range.mp hj_mem⟩
    have hq_eq : q = (3 ^ j'.1, q.2) := Prod.ext h1 rfl
    have hq' : ∀ c, q.2 = c → (3 ^ j'.1, c) = q := fun c hc ↦ by rw [hq_eq, hc]
    conv_lhs => rw [hq_eq, count_choiceToParts]
    rcases (by omega : q.2 = 0 ∨ q.2 = 1 ∨ q.2 = 2) with hc | hc | hc <;>
      simp [hc, partitionToChoice, hq' _ hc]
  · rw [Multiset.count_eq_zero.mpr hq]; refine Multiset.count_eq_zero.mpr fun hmem ↦ ?_
    obtain ⟨j', hj1, hj3⟩ := mem_choiceToParts hmem
    have hpos := Multiset.count_pos.mpr hmem
    have hq_eq : q = (3 ^ j'.1, q.2) := Prod.ext hj1 rfl
    have hq' : ∀ c, q.2 = c → (3 ^ j'.1, c) = q := fun c hc ↦ by rw [hq_eq, hc]
    rw [hq_eq, count_choiceToParts] at hpos
    rcases (by omega : q.2 = 0 ∨ q.2 = 1 ∨ q.2 = 2) with hc | hc | hc <;>
      simp [hc, partitionToChoice, hq' _ hc, Multiset.count_eq_zero.mpr hq] at hpos

private lemma partitionToChoice_choiceToPartition (n : ℕ)
    (f : Fin (n + 1) → Fin 2 × Fin 2 × Fin 3)
    (hf : ∑ j : Fin (n + 1), choiceDeg j.1 (f j) = n) :
    partitionToChoice n (choiceToPartition n f hf)
      (isRestrictedBase3_choiceToPartition n f hf) = f := by
  ext j <;> dsimp [partitionToChoice, choiceToPartition] <;> simp [count_choiceToParts]

private lemma sum_choiceDeg_partitionToChoice {n : ℕ} (Λ : ColoredPartition base3ColorMult n)
    (hΛ : IsRestrictedBase3 Λ) :
    ∑ j : Fin (n + 1), choiceDeg j.1 (partitionToChoice n Λ hΛ j) = n := by
  rw [← sum_map_fst_choiceToParts, choiceToParts_partitionToChoice Λ hΛ, Λ.parts_sum]

private lemma choiceWeight_prod_eq {R : Type*} [CommSemiring R] (w x y z : R) {n : ℕ}
    (Λ : ColoredPartition base3ColorMult n) (hΛ : IsRestrictedBase3 Λ) :
    (∏ j : Fin (n + 1), choiceWeight w x y z (partitionToChoice n Λ hΛ j)) =
      w ^ overlineCount Λ * x ^ tildeCount Λ * y ^ singleUnmarkedCount Λ *
        z ^ pairUnmarkedCount Λ := by
  have hsplit : ∀ j : Fin (n + 1), choiceWeight w x y z (partitionToChoice n Λ hΛ j) =
      w ^ Λ.parts.count (3 ^ j.1, 0) * x ^ Λ.parts.count (3 ^ j.1, 1) *
        (y ^ (if Λ.parts.count (3 ^ j.1, 2) = 1 then 1 else 0) *
          z ^ (if Λ.parts.count (3 ^ j.1, 2) = 2 then 1 else 0)) := by
    intro j; dsimp [choiceWeight, partitionToChoice]
    have hle : Λ.parts.count (3 ^ j.1, 2) ≤ 2 := (hΛ j.1).2.2
    rcases (by omega : Λ.parts.count (3 ^ j.1, 2) = 0 ∨ Λ.parts.count (3 ^ j.1, 2) = 1 ∨
      Λ.parts.count (3 ^ j.1, 2) = 2) with h | h | h <;> simp [h]
  simp_rw [hsplit, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ Λ.parts.count (3 ^ j, 0)),
    Fin.sum_univ_eq_sum_range (fun j ↦ Λ.parts.count (3 ^ j, 1)),
    Fin.sum_univ_eq_sum_range (fun j ↦ if Λ.parts.count (3 ^ j, 2) = 1 then 1 else 0),
    Fin.sum_univ_eq_sum_range (fun j ↦ if Λ.parts.count (3 ^ j, 2) = 2 then 1 else 0),
    ← overlineCount_eq_sum_count, ← tildeCount_eq_sum_count, ← Finset.card_filter,
    ← singleUnmarkedCount_def, ← Finset.card_filter, ← pairUnmarkedCount_def]; ring

/-- **Combinatorial expansion of `base3Seq`** over `restrictedBase3Partitions n` in any
commutative semiring `R`. -/
theorem base3Seq_eq_sum_restrictedBase3Partitions {R : Type*} [CommSemiring R]
    (w x y z : R) (n : ℕ) :
    base3Seq w x y z n = ∑ Λ ∈ restrictedBase3Partitions n,
      w ^ overlineCount Λ * x ^ tildeCount Λ * y ^ singleUnmarkedCount Λ *
        z ^ pairUnmarkedCount Λ := by
  classical
  rw [base3Seq_def, ← Fin.prod_univ_eq_prod_range (fun j ↦ base3Factor w x y z j) (n + 1)]
  simp_rw [base3Factor_eq_sum_choice]
  rw [Finset.prod_univ_sum (fun _ : Fin (n + 1) ↦ (Finset.univ : Finset (Fin 2 × Fin 2 × Fin 3))),
    Fintype.piFinset_univ, map_sum]
  have hterm : ∀ f : Fin (n + 1) → Fin 2 × Fin 2 × Fin 3,
      (∏ j : Fin (n + 1), PowerSeries.C (choiceWeight w x y z (f j)) *
        PowerSeries.X ^ choiceDeg j.1 (f j)) =
        PowerSeries.C (∏ j : Fin (n + 1), choiceWeight w x y z (f j)) *
          PowerSeries.X ^ (∑ j : Fin (n + 1), choiceDeg j.1 (f j)) := fun f ↦ by
    rw [Finset.prod_mul_distrib, map_prod, Finset.prod_pow_eq_pow_sum]
  simp_rw [hterm, PowerSeries.coeff_C_mul_X_pow]; rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun f hf ↦ choiceToPartition n f (Finset.mem_filter.mp hf).2.symm)
    (fun f hf ↦ mem_restrictedBase3Partitions.mpr
      (isRestrictedBase3_choiceToPartition n f (Finset.mem_filter.mp hf).2.symm))
    (fun f₁ _ f₂ _ heq ↦ ?_) (fun Λ hΛ ↦ ?_) (fun f hf ↦ ?_)
  · have hparts := congrArg ColoredPartition.parts heq
    have hc (k : Fin (n + 1)) (c : ℕ) :=
      congrArg (fun s : Multiset (ℕ × ℕ) ↦ s.count (3 ^ k.1, c)) hparts
    ext k
    · have h := hc k 0; dsimp [choiceToPartition] at h
      rw [count_choiceToParts, count_choiceToParts] at h; simpa using h
    · have h := hc k 1; dsimp [choiceToPartition] at h
      rw [count_choiceToParts, count_choiceToParts] at h; simpa using h
    · have h := hc k 2; dsimp [choiceToPartition] at h
      rw [count_choiceToParts, count_choiceToParts] at h; simpa using h
  · have hres := mem_restrictedBase3Partitions.mp hΛ
    refine ⟨partitionToChoice n Λ hres,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (sum_choiceDeg_partitionToChoice Λ hres).symm⟩,
      ColoredPartition.ext (choiceToParts_partitionToChoice Λ hres)⟩
  · have hdeg := (Finset.mem_filter.mp hf).2.symm
    have hres := isRestrictedBase3_choiceToPartition n f hdeg
    have hw := choiceWeight_prod_eq w x y z (choiceToPartition n f hdeg) hres
    rwa [partitionToChoice_choiceToPartition] at hw

/-! ### Recurrence relations (Proposition 2.4) -/

private lemma base3Factor_expand_three {R : Type*} [CommRing R] (w x y z : R) (j : ℕ) :
    PowerSeries.expand 3 (NeZero.ne 3) (base3Factor w x y z j) = base3Factor w x y z (j + 1) := by
  simp only [base3Factor_def, map_mul, map_add, map_one, PowerSeries.expand_C, map_pow,
    PowerSeries.expand_X, ← pow_mul]
  rw [show 3 * 3 ^ j = 3 ^ (j + 1) by rw [pow_succ'],
    show 3 * (2 * 3 ^ j) = 2 * 3 ^ (j + 1) by rw [pow_succ']; ring]

private lemma base3GenFun_eq_factor_zero_mul_expand {R : Type*} [CommRing R] (w x y z : R) :
    PowerSeries.mk (base3Seq w x y z) = base3Factor w x y z 0 *
      PowerSeries.expand 3 (NeZero.ne 3) (PowerSeries.mk (base3Seq w x y z)) := by
  ext n; let Q : R⟦X⟧ := ∏ j ∈ Finset.range (n + 1), base3Factor w x y z j
  have hexp : ∀ m ≤ n, (PowerSeries.expand 3 (NeZero.ne 3) Q).coeff m =
      (PowerSeries.expand 3 (NeZero.ne 3) (PowerSeries.mk (base3Seq w x y z))).coeff m := by
    intro m hm; rw [PowerSeries.coeff_expand, PowerSeries.coeff_expand]; split_ifs
    · rw [coeff_prod_base3Factor_of_le w x y z ((Nat.div_le_self m 3).trans hm),
        PowerSeries.coeff_mk]
    · rfl
  have hmul : (base3Factor w x y z 0 * PowerSeries.expand 3 (NeZero.ne 3) Q).coeff n =
      (base3Factor w x y z 0 *
        PowerSeries.expand 3 (NeZero.ne 3) (PowerSeries.mk (base3Seq w x y z))).coeff n := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    exact Finset.sum_congr rfl fun ij hij ↦ by
      rw [hexp ij.2 (Finset.mem_antidiagonal.mp hij ▸ Nat.le_add_left ij.2 ij.1)]
  have hprod : base3Factor w x y z 0 * PowerSeries.expand 3 (NeZero.ne 3) Q =
      ∏ j ∈ Finset.range (n + 2), base3Factor w x y z j := by
    rw [Finset.prod_range_succ' (fun j ↦ base3Factor w x y z j) (n + 1), mul_comm, map_prod]
    simp_rw [base3Factor_expand_three]
  rw [PowerSeries.coeff_mk, ← hmul, hprod, coeff_prod_base3Factor_of_le w x y z (Nat.le_succ n)]

private lemma coeff_X_pow_mul_expand_eq {R : Type*} [CommRing R] (w x y z : R) (d m : ℕ) :
    (PowerSeries.X ^ d *
      PowerSeries.expand 3 (NeZero.ne 3) (PowerSeries.mk (base3Seq w x y z))).coeff m =
      if d ≤ m ∧ 3 ∣ m - d then base3Seq w x y z ((m - d) / 3) else 0 := by
  rw [PowerSeries.coeff_X_pow_mul']; by_cases h1 : d ≤ m
  · rw [ite_eq_left h1, PowerSeries.coeff_expand, PowerSeries.coeff_mk]
    by_cases h2 : 3 ∣ m - d
    · rw [ite_eq_left h2, ite_eq_left ⟨h1, h2⟩]
    · rw [ite_eq_right h2, ite_eq_right (fun h ↦ h2 h.2)]
  · rw [ite_eq_right h1, ite_eq_right (fun h ↦ h1 h.1)]

private lemma coeff_base3GenFun_expand_eq {R : Type*} [CommRing R] (w x y z : R) (m : ℕ) :
    base3Seq w x y z m = (if 3 ∣ m then base3Seq w x y z (m / 3) else 0) +
      (w + x + y) * (if 1 ≤ m ∧ 3 ∣ m - 1 then base3Seq w x y z ((m - 1) / 3) else 0) +
      (w * x + w * y + x * y + z) *
        (if 2 ≤ m ∧ 3 ∣ m - 2 then base3Seq w x y z ((m - 2) / 3) else 0) +
      (w * x * y + w * z + x * z) *
        (if 3 ≤ m ∧ 3 ∣ m - 3 then base3Seq w x y z ((m - 3) / 3) else 0) +
      (w * x * z) * (if 4 ≤ m ∧ 3 ∣ m - 4 then base3Seq w x y z ((m - 4) / 3) else 0) := by
  have h := congrArg (PowerSeries.coeff m) (base3GenFun_eq_factor_zero_mul_expand w x y z)
  rw [PowerSeries.coeff_mk, base3Factor_zero_eq] at h
  set E := PowerSeries.expand 3 (NeZero.ne 3) (PowerSeries.mk (base3Seq w x y z))
  have hdist : (1 + PowerSeries.C (w + x + y) * PowerSeries.X +
      PowerSeries.C (w * x + w * y + x * y + z) * PowerSeries.X ^ 2 +
      PowerSeries.C (w * x * y + w * z + x * z) * PowerSeries.X ^ 3 +
      PowerSeries.C (w * x * z) * PowerSeries.X ^ 4) * E =
      PowerSeries.X ^ 0 * E + PowerSeries.C (w + x + y) * (PowerSeries.X ^ 1 * E) +
        PowerSeries.C (w * x + w * y + x * y + z) * (PowerSeries.X ^ 2 * E) +
        PowerSeries.C (w * x * y + w * z + x * z) * (PowerSeries.X ^ 3 * E) +
        PowerSeries.C (w * x * z) * (PowerSeries.X ^ 4 * E) := by
    rw [pow_zero, pow_one, one_mul]; ring
  rw [hdist, map_add, map_add, map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at h
  dsimp only [E] at h; simp_rw [coeff_X_pow_mul_expand_eq] at h; simpa using h

private lemma base3Seq_commRing_recurrence {R : Type*} [CommRing R] (w x y z : R) :
    base3Seq w x y z 0 = 1 ∧ base3Seq w x y z 1 = w + x + y ∧
    base3Seq w x y z 2 = w * x + w * y + x * y + z ∧
    (∀ n, 1 ≤ n → base3Seq w x y z (3 * n) =
      base3Seq w x y z n + (w * x * y + w * z + x * z) * base3Seq w x y z (n - 1)) ∧
    (∀ n, 1 ≤ n → base3Seq w x y z (3 * n + 1) =
      (w + x + y) * base3Seq w x y z n + w * x * z * base3Seq w x y z (n - 1)) ∧
    (∀ n, base3Seq w x y z (3 * n + 2) = (w * x + w * y + x * y + z) * base3Seq w x y z n) := by
  have h0 : base3Seq w x y z 0 = 1 := by
    rw [base3Seq_def, Finset.prod_range_one, PowerSeries.coeff_zero_eq_constantCoeff,
      constantCoeff_base3Factor]
  have h1 : base3Seq w x y z 1 = w + x + y := by
    have h := coeff_base3GenFun_expand_eq w x y z 1; norm_num [h0] at h; exact h
  have h2 : base3Seq w x y z 2 = w * x + w * y + x * y + z := by
    have h := coeff_base3GenFun_expand_eq w x y z 2; norm_num [h0] at h; exact h
  refine ⟨h0, h1, h2, fun n hn ↦ ?_, fun n hn ↦ ?_, fun n ↦ ?_⟩
  · have h := coeff_base3GenFun_expand_eq w x y z (3 * n)
    rw [ite_eq_left (dvd_mul_right 3 n), Nat.mul_div_right n (by decide),
      ite_eq_right (fun ⟨_, hh⟩ ↦ by omega), ite_eq_right (fun ⟨_, hh⟩ ↦ by omega),
      ite_eq_left ⟨by omega, ⟨n - 1, by omega⟩⟩, show (3 * n - 3) / 3 = n - 1 by omega,
      ite_eq_right (fun ⟨_, hh⟩ ↦ by omega)] at h; simpa using h
  · have h := coeff_base3GenFun_expand_eq w x y z (3 * n + 1)
    rw [ite_eq_right (by omega : ¬ 3 ∣ 3 * n + 1), ite_eq_left ⟨by omega, ⟨n, by omega⟩⟩,
      show (3 * n + 1 - 1) / 3 = n by omega, ite_eq_right (fun ⟨_, hh⟩ ↦ by omega),
      ite_eq_right (fun ⟨_, hh⟩ ↦ by omega), ite_eq_left ⟨by omega, ⟨n - 1, by omega⟩⟩,
      show (3 * n + 1 - 4) / 3 = n - 1 by omega] at h; simpa using h
  · have h := coeff_base3GenFun_expand_eq w x y z (3 * n + 2)
    rw [ite_eq_right (by omega : ¬ 3 ∣ 3 * n + 2), ite_eq_right (fun ⟨_, hh⟩ ↦ by omega),
      ite_eq_left ⟨by omega, ⟨n, by omega⟩⟩, show (3 * n + 2 - 2) / 3 = n by omega,
      ite_eq_right (fun ⟨_, hh⟩ ↦ by omega), ite_eq_right (fun ⟨_, hh⟩ ↦ by omega)] at h
    simpa using h

private noncomputable def base3NatPoly (n : ℕ) : MvPolynomial (Fin 4) ℕ :=
  base3Seq (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3) n
private lemma map_base3NatPoly (n : ℕ) :
    MvPolynomial.map (Nat.castRingHom ℤ) (base3NatPoly n) = base3Poly n := by
  rw [base3NatPoly, base3Poly_def, ← RingHom.coe_coe, map_base3Seq]; simp
private lemma eval₂_base3NatPoly {R : Type*} [CommSemiring R] (w x y z : R) (n : ℕ) :
    MvPolynomial.eval₂ (Nat.castRingHom R) ![w, x, y, z] (base3NatPoly n) =
      base3Seq w x y z n := by
  rw [base3NatPoly, ← MvPolynomial.coe_eval₂Hom, map_base3Seq]; simp
private lemma base3Seq_of_poly_eq {R : Type*} [CommSemiring R] (w x y z : R) (n : ℕ)
    (q : MvPolynomial (Fin 4) ℕ) (hq : base3Poly n = MvPolynomial.map (Nat.castRingHom ℤ) q) :
    base3Seq w x y z n = MvPolynomial.eval₂ (Nat.castRingHom R) ![w, x, y, z] q := by
  rw [← eval₂_base3NatPoly w x y z n,
    MvPolynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective
      ((map_base3NatPoly n).trans hq)]
private lemma base3Poly_rec : base3Poly 0 = 1 ∧
    base3Poly 1 = MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 ∧
    base3Poly 2 = MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 2 +
      MvPolynomial.X 1 * MvPolynomial.X 2 + MvPolynomial.X 3 ∧
    (∀ n, 1 ≤ n → base3Poly (3 * n) = base3Poly n +
      (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 +
        MvPolynomial.X 0 * MvPolynomial.X 3 + MvPolynomial.X 1 * MvPolynomial.X 3) *
        base3Poly (n - 1)) ∧
    (∀ n, 1 ≤ n → base3Poly (3 * n + 1) = (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2) *
      base3Poly n + MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 3 * base3Poly (n - 1)) ∧
    (∀ n, base3Poly (3 * n + 2) = (MvPolynomial.X 0 * MvPolynomial.X 1 +
      MvPolynomial.X 0 * MvPolynomial.X 2 + MvPolynomial.X 1 * MvPolynomial.X 2 +
      MvPolynomial.X 3) * base3Poly n) := by
  simpa [base3Poly_def] using base3Seq_commRing_recurrence
    (MvPolynomial.X (0 : Fin 4) : MvPolynomial (Fin 4) ℤ)
    (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3)

/-- Base case `S(0; Z) = 1` over any commutative semiring `R`. -/
@[simp] theorem base3Seq_zero {R : Type*} [CommSemiring R] (w x y z : R) :
    base3Seq w x y z 0 = 1 :=
  (base3Seq_of_poly_eq w x y z 0 1 (by simpa using base3Poly_rec.1)).trans (by simp)

/-- Base case `S(1; Z) = w + x + y` over any commutative semiring `R`. -/
theorem base3Seq_one {R : Type*} [CommSemiring R] (w x y z : R) :
    base3Seq w x y z 1 = w + x + y :=
  (base3Seq_of_poly_eq w x y z 1 (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2)
    (by simpa using base3Poly_rec.2.1)).trans (by simp)

/-- Base case `S(2; Z) = w * x + w * y + x * y + z` over any commutative semiring `R`. -/
theorem base3Seq_two {R : Type*} [CommSemiring R] (w x y z : R) :
    base3Seq w x y z 2 = w * x + w * y + x * y + z :=
  (base3Seq_of_poly_eq w x y z 2 (MvPolynomial.X 0 * MvPolynomial.X 1 +
    MvPolynomial.X 0 * MvPolynomial.X 2 + MvPolynomial.X 1 * MvPolynomial.X 2 + MvPolynomial.X 3)
    (by simpa using base3Poly_rec.2.2.1)).trans (by simp)

/-- Modulo-3 recurrence at `3 * n`: for `1 ≤ n` over any commutative semiring `R`,
`S(3n; Z) = S(n; Z) + (wxy + wz + xz) * S(n - 1; Z)`. -/
theorem base3Seq_three_mul {R : Type*} [CommSemiring R] (w x y z : R) {n : ℕ} (hn : 1 ≤ n) :
    base3Seq w x y z (3 * n) =
      base3Seq w x y z n + (w * x * y + w * z + x * z) * base3Seq w x y z (n - 1) :=
  (base3Seq_of_poly_eq w x y z (3 * n) (base3NatPoly n + (MvPolynomial.X 0 * MvPolynomial.X 1 *
    MvPolynomial.X 2 + MvPolynomial.X 0 * MvPolynomial.X 3 + MvPolynomial.X 1 * MvPolynomial.X 3) *
    base3NatPoly (n - 1))
    (by simpa [map_base3NatPoly] using base3Poly_rec.2.2.2.1 n hn)).trans
    (by simp [eval₂_base3NatPoly])

/-- Modulo-3 recurrence at `3 * n + 1`: for `1 ≤ n` over any commutative semiring `R`,
`S(3n + 1; Z) = (w + x + y) * S(n; Z) + wxz * S(n - 1; Z)`. -/
theorem base3Seq_three_mul_add_one {R : Type*} [CommSemiring R] (w x y z : R)
    {n : ℕ} (hn : 1 ≤ n) :
    base3Seq w x y z (3 * n + 1) =
      (w + x + y) * base3Seq w x y z n + w * x * z * base3Seq w x y z (n - 1) :=
  (base3Seq_of_poly_eq w x y z (3 * n + 1) ((MvPolynomial.X 0 + MvPolynomial.X 1 +
    MvPolynomial.X 2) * base3NatPoly n + MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 3 *
    base3NatPoly (n - 1))
    (by simpa [map_base3NatPoly] using base3Poly_rec.2.2.2.2.1 n hn)).trans
    (by simp [eval₂_base3NatPoly])

/-- Modulo-3 recurrence at `3 * n + 2`: for all `n : ℕ` over any commutative semiring `R`,
`S(3n + 2; Z) = (wx + wy + xy + z) * S(n; Z)`. -/
theorem base3Seq_three_mul_add_two {R : Type*} [CommSemiring R] (w x y z : R) (n : ℕ) :
    base3Seq w x y z (3 * n + 2) = (w * x + w * y + x * y + z) * base3Seq w x y z n :=
  (base3Seq_of_poly_eq w x y z (3 * n + 2) ((MvPolynomial.X 0 * MvPolynomial.X 1 +
    MvPolynomial.X 0 * MvPolynomial.X 2 + MvPolynomial.X 1 * MvPolynomial.X 2 + MvPolynomial.X 3) *
    base3NatPoly n)
    (by simpa [map_base3NatPoly] using base3Poly_rec.2.2.2.2.2 n)).trans
    (by simp [eval₂_base3NatPoly])

/-! ### Explicit small-index polynomials, partition counts, and powers-of-three formulas -/

/-- Explicit evaluation `S(3; Z) = wxy + wz + xz + w + x + y` over any commutative semiring `R`. -/
theorem base3Seq_three {R : Type*} [CommSemiring R] (w x y z : R) :
    base3Seq w x y z 3 = w * x * y + w * z + x * z + w + x + y := by
  rw [show (3 : ℕ) = 3 * 1 by decide, base3Seq_three_mul w x y z le_rfl,
    base3Seq_one, Nat.sub_self, base3Seq_zero]; ring
/-- Explicit evaluation of `base3Seq w x y z 4` over any commutative semiring `R`. -/
theorem base3Seq_four {R : Type*} [CommSemiring R] (w x y z : R) :
    base3Seq w x y z 4 =
      w ^ 2 + 2 * w * x + 2 * w * y + w * x * z + x ^ 2 + 2 * x * y + y ^ 2 := by
  rw [show (4 : ℕ) = 3 * 1 + 1 by decide, base3Seq_three_mul_add_one w x y z le_rfl,
    base3Seq_one, Nat.sub_self, base3Seq_zero]; ring
/-- Explicit evaluation of `base3Seq w x y z 5` over any commutative semiring `R`. -/
theorem base3Seq_five {R : Type*} [CommSemiring R] (w x y z : R) :
    base3Seq w x y z 5 =
      w ^ 2 * x + w ^ 2 * y + w * x ^ 2 + 3 * w * x * y + w * y ^ 2 + w * z +
        x ^ 2 * y + x * y ^ 2 + x * z + y * z := by
  rw [show (5 : ℕ) = 3 * 1 + 2 by decide, base3Seq_three_mul_add_two w x y z 1, base3Seq_one]; ring
/-- Explicit evaluation of `base3Seq w x y z 6` over any commutative semiring `R`. -/
theorem base3Seq_six {R : Type*} [CommSemiring R] (w x y z : R) :
    base3Seq w x y z 6 =
      w ^ 2 * x * y + w ^ 2 * z + w * x ^ 2 * y + w * x + w * x * y ^ 2 + 2 * w * x * z +
        w * y + w * y * z + x ^ 2 * z + x * y * z + x * y + z := by
  rw [show (6 : ℕ) = 3 * 2 by decide, base3Seq_three_mul w x y z (by decide),
    base3Seq_two, show (2 - 1 : ℕ) = 1 by decide, base3Seq_one]; ring

/-- Base polynomial `base3Poly 0 = 1`. -/
@[simp] theorem base3Poly_zero : base3Poly 0 = 1 := base3Seq_zero _ _ _ _
/-- Explicit polynomial `base3Poly 1 = X_0 + X_1 + X_2`. -/
theorem base3Poly_one :
    base3Poly 1 = MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 := base3Seq_one _ _ _ _
/-- Explicit polynomial `base3Poly 2 = X_0 X_1 + X_0 X_2 + X_1 X_2 + X_3`. -/
theorem base3Poly_two :
    base3Poly 2 = MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 2 +
      MvPolynomial.X 1 * MvPolynomial.X 2 + MvPolynomial.X 3 := base3Seq_two _ _ _ _
/-- Explicit polynomial expansion of `base3Poly 3`. -/
theorem base3Poly_three :
    base3Poly 3 = MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 +
      MvPolynomial.X 0 * MvPolynomial.X 3 + MvPolynomial.X 1 * MvPolynomial.X 3 +
      MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 := base3Seq_three _ _ _ _
/-- Explicit polynomial expansion of `base3Poly 4`. -/
theorem base3Poly_four :
    base3Poly 4 = MvPolynomial.X 0 ^ 2 + 2 * MvPolynomial.X 0 * MvPolynomial.X 1 +
      2 * MvPolynomial.X 0 * MvPolynomial.X 2 +
      MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 3 + MvPolynomial.X 1 ^ 2 +
      2 * MvPolynomial.X 1 * MvPolynomial.X 2 + MvPolynomial.X 2 ^ 2 := base3Seq_four _ _ _ _
/-- Explicit polynomial expansion of `base3Poly 5`. -/
theorem base3Poly_five :
    base3Poly 5 = MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
      MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 + MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 +
      3 * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 +
      MvPolynomial.X 0 * MvPolynomial.X 2 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 3 +
      MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 + MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 +
      MvPolynomial.X 1 * MvPolynomial.X 3 + MvPolynomial.X 2 * MvPolynomial.X 3 :=
  base3Seq_five _ _ _ _
/-- Explicit polynomial expansion of `base3Poly 6`. -/
theorem base3Poly_six :
    base3Poly 6 = MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 * MvPolynomial.X 2 +
      MvPolynomial.X 0 ^ 2 * MvPolynomial.X 3 +
      MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 +
      MvPolynomial.X 0 * MvPolynomial.X 1 +
      MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 +
      2 * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 3 +
      MvPolynomial.X 0 * MvPolynomial.X 2 + MvPolynomial.X 0 * MvPolynomial.X 2 * MvPolynomial.X 3 +
      MvPolynomial.X 1 ^ 2 * MvPolynomial.X 3 +
      MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3 +
      MvPolynomial.X 1 * MvPolynomial.X 2 + MvPolynomial.X 3 := base3Seq_six _ _ _ _

/-- Specializing `base3Seq` to `(1, 1, 1, 1)` in `ℕ` recovers `restrictedBase3Count n`. -/
theorem restrictedBase3Count_eq_base3Seq (n : ℕ) :
    restrictedBase3Count n = base3Seq (1 : ℕ) 1 1 1 n := by
  rw [base3Seq_eq_sum_restrictedBase3Partitions, restrictedBase3Count_def]; simp

private lemma base3Seq_one_values_lt_sixteen :
    base3Seq (1 : ℕ) 1 1 1 0 = 1 ∧ base3Seq (1 : ℕ) 1 1 1 1 = 3 ∧
      base3Seq (1 : ℕ) 1 1 1 2 = 4 ∧ base3Seq (1 : ℕ) 1 1 1 3 = 6 ∧
      base3Seq (1 : ℕ) 1 1 1 4 = 10 ∧ base3Seq (1 : ℕ) 1 1 1 5 = 12 ∧
      base3Seq (1 : ℕ) 1 1 1 6 = 13 ∧ base3Seq (1 : ℕ) 1 1 1 7 = 15 ∧
      base3Seq (1 : ℕ) 1 1 1 8 = 16 ∧ base3Seq (1 : ℕ) 1 1 1 9 = 18 ∧
      base3Seq (1 : ℕ) 1 1 1 10 = 22 ∧ base3Seq (1 : ℕ) 1 1 1 11 = 24 ∧
      base3Seq (1 : ℕ) 1 1 1 12 = 28 ∧ base3Seq (1 : ℕ) 1 1 1 13 = 36 ∧
      base3Seq (1 : ℕ) 1 1 1 14 = 40 ∧ base3Seq (1 : ℕ) 1 1 1 15 = 42 := by
  have s0 (n : ℕ) (hn : 1 ≤ n) := base3Seq_three_mul (1 : ℕ) 1 1 1 hn
  have s1 (n : ℕ) (hn : 1 ≤ n) := base3Seq_three_mul_add_one (1 : ℕ) 1 1 1 hn
  have s2 (n : ℕ) := base3Seq_three_mul_add_two (1 : ℕ) 1 1 1 n
  have h0 := base3Seq_zero (1 : ℕ) 1 1 1
  have h1 : base3Seq 1 1 1 1 1 = (3 : ℕ) := by rw [base3Seq_one]
  have h2 : base3Seq 1 1 1 1 2 = (4 : ℕ) := by rw [base3Seq_two]; norm_num
  have h3 : base3Seq 1 1 1 1 3 = (6 : ℕ) := by rw [base3Seq_three]; norm_num
  have h4 : base3Seq 1 1 1 1 4 = (10 : ℕ) := by rw [base3Seq_four]; norm_num
  have h5 : base3Seq 1 1 1 1 5 = (12 : ℕ) := by rw [base3Seq_five]; norm_num
  have h6 : base3Seq 1 1 1 1 6 = (13 : ℕ) := by rw [base3Seq_six]; norm_num
  have h7 : base3Seq 1 1 1 1 7 = (15 : ℕ) := by
    rw [show 7 = 3 * 2 + 1 by rfl, s1 2 (by decide), h2, h1]; norm_num
  have h8 : base3Seq 1 1 1 1 8 = (16 : ℕ) := by
    rw [show 8 = 3 * 2 + 2 by rfl, s2 2, h2]; norm_num
  have h9 : base3Seq 1 1 1 1 9 = (18 : ℕ) := by
    rw [show 9 = 3 * 3 by rfl, s0 3 (by decide), h3, h2]; norm_num
  have h10 : base3Seq 1 1 1 1 10 = (22 : ℕ) := by
    rw [show 10 = 3 * 3 + 1 by rfl, s1 3 (by decide), h3, h2]; norm_num
  have h11 : base3Seq 1 1 1 1 11 = (24 : ℕ) := by
    rw [show 11 = 3 * 3 + 2 by rfl, s2 3, h3]; norm_num
  have h12 : base3Seq 1 1 1 1 12 = (28 : ℕ) := by
    rw [show 12 = 3 * 4 by rfl, s0 4 (by decide), h4, h3]; norm_num
  have h13 : base3Seq 1 1 1 1 13 = (36 : ℕ) := by
    rw [show 13 = 3 * 4 + 1 by rfl, s1 4 (by decide), h4, h3]; norm_num
  have h14 : base3Seq 1 1 1 1 14 = (40 : ℕ) := by
    rw [show 14 = 3 * 4 + 2 by rfl, s2 4, h4]; norm_num
  have h15 : base3Seq 1 1 1 1 15 = (42 : ℕ) := by
    rw [show 15 = 3 * 5 by rfl, s0 5 (by decide), h5, h4]; norm_num
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

/-- Exact count `restrictedBase3Count 3 = 6`. -/
theorem restrictedBase3Count_three : restrictedBase3Count 3 = 6 := by
  rw [restrictedBase3Count_eq_base3Seq, base3Seq_one_values_lt_sixteen.2.2.2.1]
/-- Exact count `restrictedBase3Count 12 = 28`. -/
theorem restrictedBase3Count_twelve : restrictedBase3Count 12 = 28 := by
  rw [restrictedBase3Count_eq_base3Seq,
    base3Seq_one_values_lt_sixteen.2.2.2.2.2.2.2.2.2.2.2.2.1]

/-- Exact values of `restrictedBase3Count n` for `0 ≤ n ≤ 15`. -/
theorem restrictedBase3Count_values_lt_sixteen :
    (List.range 16).map restrictedBase3Count =
      [1, 3, 4, 6, 10, 12, 13, 15, 16, 18, 22, 24, 28, 36, 40, 42] := by
  have h := base3Seq_one_values_lt_sixteen
  simp only [List.range_succ, List.map_append, List.map_nil, List.map_cons,
    restrictedBase3Count_eq_base3Seq, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; rfl

private lemma fin4_finsupp_ext_iff (u v : Fin 4 →₀ ℕ) :
    u = v ↔ u 0 = v 0 ∧ u 1 = v 1 ∧ u 2 = v 2 ∧ u 3 = v 3 := by
  rw [Finsupp.ext_iff]
  refine ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ m ↦ ?_⟩
  rcases m with ⟨_ | _ | _ | _ | t, ht⟩ <;> [exact h0; exact h1; exact h2; exact h3; omega]

/-- The coefficient of `w^i x^j y^k z^ℓ` in `base3Poly n` counts the restricted colored base-3
partitions of `n` with `i` overlined parts, `j` tilded parts, `k` single unmarked parts, and `ℓ`
pairs of unmarked parts. -/
theorem coeff_base3Poly_eq (n i j k ℓ : ℕ) :
    (base3Poly n).coeff (fun₀ | 0 => i | 1 => j | 2 => k | 3 => ℓ) =
      #{Λ ∈ restrictedBase3Partitions n |
        overlineCount Λ = i ∧ tildeCount Λ = j ∧ singleUnmarkedCount Λ = k ∧
          pairUnmarkedCount Λ = ℓ} := by
  classical
  rw [base3Poly_def, base3Seq_eq_sum_restrictedBase3Partitions, MvPolynomial.coeff_sum,
    Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun Λ _ ↦ ?_
  have hmon : (MvPolynomial.X (R := ℤ) 0 ^ overlineCount Λ * MvPolynomial.X 1 ^ tildeCount Λ *
      MvPolynomial.X 2 ^ singleUnmarkedCount Λ * MvPolynomial.X 3 ^ pairUnmarkedCount Λ) =
      MvPolynomial.monomial (Finsupp.single (0 : Fin 4) (overlineCount Λ) +
        Finsupp.single 1 (tildeCount Λ) + Finsupp.single 2 (singleUnmarkedCount Λ) +
        Finsupp.single 3 (pairUnmarkedCount Λ)) (1 : ℤ) := by
    simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
  rw [hmon, MvPolynomial.coeff_monomial]
  simp only [fin4_finsupp_ext_iff, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_update,
    Function.update_apply, Finsupp.single_apply]; norm_num

private lemma mon4_eq (a b c d : ℕ) (r : ℤ) :
    MvPolynomial.C r * (MvPolynomial.X (0 : Fin 4) ^ a * MvPolynomial.X 1 ^ b *
      MvPolynomial.X 2 ^ c * MvPolynomial.X 3 ^ d) =
      MvPolynomial.monomial (fun₀ | 0 => a | 1 => b | 2 => c | 3 => d) r := by
  simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial,
    MvPolynomial.C_mul_monomial, mul_one]
  exact congrArg (fun s ↦ MvPolynomial.monomial s r) (by rw [fin4_finsupp_ext_iff]; simp)

private lemma coeff_mon4_mul (p q r s a b c d : ℕ) (P : MvPolynomial (Fin 4) ℤ) :
    (MvPolynomial.monomial (fun₀ | 0 => p | 1 => q | 2 => r | 3 => s) (1 : ℤ) * P).coeff
        (fun₀ | 0 => a | 1 => b | 2 => c | 3 => d) =
      if p ≤ a ∧ q ≤ b ∧ r ≤ c ∧ s ≤ d then
        P.coeff (fun₀ | 0 => a - p | 1 => b - q | 2 => c - r | 3 => d - s) else 0 := by
  rw [MvPolynomial.coeff_monomial_mul', one_mul]
  have hle : (fun₀ | 0 => p | 1 => q | 2 => r | 3 => s : Fin 4 →₀ ℕ) ≤
      (fun₀ | 0 => a | 1 => b | 2 => c | 3 => d) ↔ p ≤ a ∧ q ≤ b ∧ r ≤ c ∧ s ≤ d := by
    simp only [Finsupp.le_def]
    refine ⟨fun h ↦ ⟨by simpa using h 0, by simpa using h 1, by simpa using h 2,
      by simpa using h 3⟩, fun ⟨h0, h1, h2, h3⟩ m ↦ ?_⟩
    rcases m with ⟨_ | _ | _ | _ | t, ht⟩ <;>
      [simpa using h0; simpa using h1; simpa using h2; simpa using h3; omega]
  have hsub : (fun₀ | 0 => a | 1 => b | 2 => c | 3 => d : Fin 4 →₀ ℕ) -
      (fun₀ | 0 => p | 1 => q | 2 => r | 3 => s) =
      (fun₀ | 0 => a - p | 1 => b - q | 2 => c - r | 3 => d - s) := by
    ext m; rcases m with ⟨_ | _ | _ | _ | t, ht⟩ <;> simp; omega
  by_cases h : p ≤ a ∧ q ≤ b ∧ r ≤ c ∧ s ≤ d
  · rw [ite_eq_left (hle.mpr h), ite_eq_left h, hsub]
  · rw [ite_eq_right (fun hl ↦ h (hle.mp hl)), ite_eq_right h]
private lemma base3Poly_three_mon :
    base3Poly 3 = MvPolynomial.monomial (fun₀ | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 0) 1 +
      MvPolynomial.monomial (fun₀ | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 1) 1 +
      MvPolynomial.monomial (fun₀ | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1) 1 +
      MvPolynomial.monomial (fun₀ | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 0) 1 +
      MvPolynomial.monomial (fun₀ | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 0) 1 +
      MvPolynomial.monomial (fun₀ | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 0) 1 := by
  rw [← mon4_eq 1 1 1 0 1, ← mon4_eq 1 0 0 1 1, ← mon4_eq 0 1 0 1 1, ← mon4_eq 1 0 0 0 1,
    ← mon4_eq 0 1 0 0 1, ← mon4_eq 0 0 1 0 1, base3Poly_three]
  simp only [map_one, one_mul, pow_zero, pow_one, mul_one]
private lemma base3Poly_four_mon :
    base3Poly 4 = MvPolynomial.monomial (fun₀ | 0 => 2 | 1 => 0 | 2 => 0 | 3 => 0) 1 +
      MvPolynomial.monomial (fun₀ | 0 => 1 | 1 => 1 | 2 => 0 | 3 => 0) 2 +
      MvPolynomial.monomial (fun₀ | 0 => 1 | 1 => 0 | 2 => 1 | 3 => 0) 2 +
      MvPolynomial.monomial (fun₀ | 0 => 1 | 1 => 1 | 2 => 0 | 3 => 1) 1 +
      MvPolynomial.monomial (fun₀ | 0 => 0 | 1 => 2 | 2 => 0 | 3 => 0) 1 +
      MvPolynomial.monomial (fun₀ | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 0) 2 +
      MvPolynomial.monomial (fun₀ | 0 => 0 | 1 => 0 | 2 => 2 | 3 => 0) 1 := by
  rw [← mon4_eq 2 0 0 0 1, ← mon4_eq 1 1 0 0 2, ← mon4_eq 1 0 1 0 2, ← mon4_eq 1 1 0 1 1,
    ← mon4_eq 0 2 0 0 1, ← mon4_eq 0 1 1 0 2, ← mon4_eq 0 0 2 0 1, base3Poly_four]
  have h2 : MvPolynomial.C (2 : ℤ) = (2 : MvPolynomial (Fin 4) ℤ) := by simp
  simp only [map_one, one_mul, h2, pow_zero, pow_one, mul_one]; ring
private lemma coeff_base3Poly_twelve (a b c d : ℕ) :
    (base3Poly 12).coeff (fun₀ | 0 => a | 1 => b | 2 => c | 3 => d) =
      (base3Poly 4).coeff (fun₀ | 0 => a | 1 => b | 2 => c | 3 => d) +
        ((if 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ 0 ≤ d then
            (base3Poly 3).coeff (fun₀ | 0 => a - 1 | 1 => b - 1 | 2 => c - 1 | 3 => d - 0)
          else 0) +
        (if 1 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 1 ≤ d then
            (base3Poly 3).coeff (fun₀ | 0 => a - 1 | 1 => b - 0 | 2 => c - 0 | 3 => d - 1)
          else 0) +
        (if 0 ≤ a ∧ 1 ≤ b ∧ 0 ≤ c ∧ 1 ≤ d then
            (base3Poly 3).coeff (fun₀ | 0 => a - 0 | 1 => b - 1 | 2 => c - 0 | 3 => d - 1)
          else 0)) := by
  have h := base3Seq_three_mul (MvPolynomial.X (0 : Fin 4) : MvPolynomial (Fin 4) ℤ)
    (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3) (n := 4) (by decide)
  have hm1 : (MvPolynomial.X (0 : Fin 4) : MvPolynomial (Fin 4) ℤ) * MvPolynomial.X 1 *
      MvPolynomial.X 2 = MvPolynomial.monomial (fun₀ | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 0) 1 := by
    rw [← mon4_eq 1 1 1 0 1]; simp only [map_one, pow_zero, pow_one, one_mul, mul_one]
  have hm2 : (MvPolynomial.X (0 : Fin 4) : MvPolynomial (Fin 4) ℤ) * MvPolynomial.X 3 =
      MvPolynomial.monomial (fun₀ | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 1) 1 := by
    rw [← mon4_eq 1 0 0 1 1]; simp only [map_one, pow_zero, pow_one, one_mul, mul_one]
  have hm3 : (MvPolynomial.X (1 : Fin 4) : MvPolynomial (Fin 4) ℤ) * MvPolynomial.X 3 =
      MvPolynomial.monomial (fun₀ | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1) 1 := by
    rw [← mon4_eq 0 1 0 1 1]; simp only [map_one, pow_zero, pow_one, one_mul, mul_one]
  rw [show (3 * 4 : ℕ) = 12 by decide, show (4 - 1 : ℕ) = 3 by decide] at h
  simp only [← base3Poly_def] at h; rw [h, hm1, hm2, hm3, add_mul, add_mul]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_mon4_mul]
/-- The coefficient of `w^2 x y z` in `base3Poly 12` equals `2`. -/
theorem coeff_base3Poly_twelve_w_sq_x_y_z :
    (base3Poly 12).coeff (fun₀ | 0 => 2 | 1 => 1 | 2 => 1 | 3 => 1) = 2 := by
  rw [coeff_base3Poly_twelve]; simp only [base3Poly_four_mon, base3Poly_three_mon,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_monomial,
    fin4_finsupp_ext_iff, Finsupp.coe_update, Function.update_apply, Finsupp.single_apply]
  norm_num
/-- The coefficient of `w x z` in `base3Poly 12` equals `3`. -/
theorem coeff_base3Poly_twelve_w_x_z :
    (base3Poly 12).coeff (fun₀ | 0 => 1 | 1 => 1 | 2 => 0 | 3 => 1) = 3 := by
  rw [coeff_base3Poly_twelve]; simp only [base3Poly_four_mon, base3Poly_three_mon,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_monomial,
    fin4_finsupp_ext_iff, Finsupp.coe_update, Function.update_apply, Finsupp.single_apply]
  norm_num

/-- Multiplicative formula along `k * 3^n - 1`: for `1 ≤ k` and `n : ℕ` over any commutative
semiring `R`, `S(k * 3^n - 1; Z) = S(k - 1; Z) * S(2; Z)^n`. -/
theorem base3Seq_mul_three_pow_sub_one {R : Type*} [CommSemiring R] (w x y z : R)
    {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    base3Seq w x y z (k * 3 ^ n - 1) = base3Seq w x y z (k - 1) * (base3Seq w x y z 2) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpos : 1 ≤ k * 3 ^ n := Nat.mul_pos hk (Nat.pow_pos (by decide))
    have hidx : k * 3 ^ (n + 1) - 1 = 3 * (k * 3 ^ n - 1) + 2 := by
      rw [pow_succ', ← mul_assoc, mul_comm k 3, mul_assoc]; omega
    rw [hidx, base3Seq_three_mul_add_two, ← base3Seq_two, ih, pow_succ]; ring
/-- Power formula at `3^n - 1`: for all `n : ℕ` over any commutative semiring `R`,
`S(3^n - 1; Z) = (w * x + w * y + x * y + z)^n`. -/
theorem base3Seq_three_pow_sub_one {R : Type*} [CommSemiring R] (w x y z : R) (n : ℕ) :
    base3Seq w x y z (3 ^ n - 1) = (w * x + w * y + x * y + z) ^ n := by
  simpa [base3Seq_two] using base3Seq_mul_three_pow_sub_one w x y z (k := 1) le_rfl n
/-- The number of restricted colored base-3 partitions of `3^n - 1` is `4^n`. -/
theorem restrictedBase3Count_three_pow_sub_one (n : ℕ) :
    restrictedBase3Count (3 ^ n - 1) = 4 ^ n := by
  rw [restrictedBase3Count_eq_base3Seq, base3Seq_three_pow_sub_one]; norm_num
end Papers.arxiv_2509_03147
