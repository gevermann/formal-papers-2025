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

public import Papers.arxiv_2509_12829.Nathanson

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Non-Filling-In Method 2 for Alternating Sum- and Difference-Dominated Chains

This module formalizes under standard Lean axioms Subsection 2.2 (*Non-Filling in Method 2*) of
Herrmann, Hill, Phillips, Flores, Miller, and Senger, *Additional Constructions of Sequences of
Alternating Sum and Difference Dominated Sets* (`arXiv:2509.12829v1`), building on Nathanson's
parametric MSTD construction in `Papers.arxiv_2509_12829.Nathanson`.

## Mathematical overview

1. **Non-Filling-In Method 2**:
   for `4 ≤ m` with `4 ∣ m`, `d ∈ {m / 4, 3 * (m / 4)}`, and Nathanson's threshold `k ≥ 3`
   (`2 * d < m`) or `k ≥ 4` (`m < 2 * d`), adjoining symmetric and one-sided arithmetic-progression
   fringe points around `nathansonSet m d k` yields an infinite 1-indexed alternating MSTD/MDTS
   chain `A₁ ⊂ A₂ ⊂ A₃ ⊂ ⋯` satisfying `IsNonFillingIn`, unit cardinality growth
   `#(A_{i+1}) = #(A_i) + 1`, constant diameter growth
   `setDiameter (A_{i+1}) = setDiameter A_i + m`, and consecutive-MSTD increments `+2` in
   cardinality and `+2 * m` in diameter.
2. **Sumset and difference-set invariants**:
   for every `1 ≤ r`, `{m} - A_{2r-1}^* ⊂ A_{2r-1}^* - A_{2r-1}^*`,
   `{m} + A_{2r-1}^* ⊂ A_{2r-1}^* + A_{2r-1}^*`,
   `#(A_{2r-1} + A_{2r-1}) = #(A_{2r-1}^* + A_{2r-1}^*) + 1 = #(A_{2r-1} - A_{2r-1}) + 1`, and
   `#(A_{2r} + A_{2r}) ≤ #(A_{2r} - A_{2r}) - m + 3`.
3. **Conway specialization, growth table, and closing remarks**:
   specializing `(m, d, k) = (4, 1, 3)` (and `(4, 3, 4)` for the `m < 2 * d` branch) verifies
   `A₁ = {-1, 0, 2, 3, 4, 7, 11, 12, 14, 15}`, all seven rows of the Conway growth table, the
   exact odd-index rational density formula approaching `1 / 4`, a counterexample to the literal
   printed wording of item (3) in the summary theorem, sum-difference balance of `conwaySet ∪ {15}`,
   and strict fringe bounds on `nathansonSet m d k`.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2509_12829`:

* `methodTwoL`, `methodTwoL_def`, `mem_methodTwoL`, `methodTwoSeq`, `methodTwoSeq_zero`,
  `methodTwoSeq_one`, `methodTwoSeq_two_mul`, `methodTwoSeq_two_mul_add_one`,
  `methodTwoSeq_two_mul_add_one_eq_two_mul_union`, `methodTwoStar`, `methodTwoStar_def`,
  `mem_methodTwoStar`: extended progression block and Method 2 sequence definitions.
* `methodTwoSeq_subset_succ`, `self_mem_methodTwoSeq`, `methodTwoStar_odd_eq`,
  `methodTwoSeq_odd_eq_star_union`, `isSymmetricAt_methodTwoL`, `isSymmetricAt_methodTwoStar_odd`,
  `two_mul_notMem_add_self_methodTwoStar_odd`, `singleton_sub_methodTwoStar_subset`,
  `singleton_sub_methodTwoStar_ssubset`, `singleton_add_methodTwoStar_subset`,
  `singleton_add_methodTwoStar_ssubset`, `methodTwoSeq_odd_add_self_eq_insert`,
  `methodTwoSeq_odd_sub_self_eq_star`, `card_add_self_methodTwoSeq_odd_eq_star_add_one`,
  `card_add_self_methodTwoSeq_odd_eq_sub_add_one`, `methodTwo_isMSTD_odd`, `methodTwo_isMSTD_one`:
  symmetry, missing sum `2 * m`, absorption inclusions, and MSTD property of odd terms.
* `methodTwoSeq_nonempty`, `card_methodTwoSeq_succ`, `card_methodTwoSeq_mstd_step`,
  `setDiameter_methodTwoSeq_eq`, `setDiameter_methodTwoSeq_succ`,
  `setDiameter_methodTwoSeq_mstd_step`, `methodTwo_isNonFillingIn`,
  `card_add_self_methodTwoSeq_even_le_odd_add_m`, `card_sub_self_methodTwoSeq_even_ge_odd_add`,
  `card_add_self_methodTwoSeq_even_le`, `methodTwo_isMDTS_even`, `methodTwo_isAlternatingChain`,
  `methodTwo_theorem`: growth rates, non-filling-in property, MDTS property of even terms, and
  bundled Method 2 theorem.
* `conway_methodTwo_one_eq`, `conway_methodTwo_isAlternatingChain`,
  `conway_methodTwo_isNonFillingIn`, `methodTwo_four_three_four_isAlternatingChain`,
  `methodTwo_four_three_four_isNonFillingIn`, `conway_methodTwo_table`,
  `setDensity_conway_methodTwo_odd`, `methodTwo_item3_literal_counterexample`,
  `isSumDiffBalanced_conwaySet_union_fifteen`, `nathansonSet_fringe_bounds`: both-branch
  specializations, Conway table, odd-step density formula, erratum witness, and closing remark.

## Source correspondence

Corresponds to `AdditionalConstructionsOfAlternatingSequences.tex`,
Subsection 2.2 (lines 376–927):

* Method 2 construction and inductive proof (lines 376–867): `methodTwoL`, `methodTwoSeq`,
  `methodTwoStar`, `isSymmetricAt_methodTwoStar_odd`, `two_mul_notMem_add_self_methodTwoStar_odd`,
  `singleton_sub_methodTwoStar_ssubset`, `singleton_add_methodTwoStar_ssubset`,
  `card_add_self_methodTwoSeq_odd_eq_star_add_one`,
  `card_add_self_methodTwoSeq_odd_eq_sub_add_one`, `methodTwo_isMSTD_odd`, `methodTwo_isMSTD_one`,
  `card_add_self_methodTwoSeq_even_le_odd_add_m`, `card_sub_self_methodTwoSeq_even_ge_odd_add`,
  `card_add_self_methodTwoSeq_even_le`, `methodTwo_isMDTS_even`, `methodTwo_isAlternatingChain`,
  `methodTwo_isNonFillingIn`.
* Theorem `\label{NFIMethod3Theorem}` (lines 871–887): `methodTwo_theorem`,
  `methodTwo_item3_literal_counterexample`.
* Conway specialization, Table `\label{NFIM3Tabler}`, and growth rates (lines 893–922):
  `conway_methodTwo_one_eq`, `conway_methodTwo_isAlternatingChain`,
  `conway_methodTwo_isNonFillingIn`, `methodTwo_four_three_four_isAlternatingChain`,
  `methodTwo_four_three_four_isNonFillingIn`, `card_methodTwoSeq_succ`,
  `card_methodTwoSeq_mstd_step`, `setDiameter_methodTwoSeq_succ`,
  `setDiameter_methodTwoSeq_mstd_step`, `conway_methodTwo_table`, `setDensity_conway_methodTwo_odd`.
* Closing remark (lines 924–927): `isSumDiffBalanced_conwaySet_union_fifteen`,
  `nathansonSet_fringe_bounds`.

## Formalization Notes

* In `\label{NFIMethod3Theorem}` item (3) (`arXiv:2509.12829v1`, line 883), the summary list prints
  `|A_{2r+1} + A_{2r+1}| = |A_{2r-1} + A_{2r-1}| + 1`, whereas the proof immediately preceding the
  theorem proves `|A_{2r-1} + A_{2r-1}| = |A_{2r-1} - A_{2r-1}| + 1` (`\eqref{ZZzz}`, line 558) and
  `|A_{2r+1} + A_{2r+1}| = |A_{2r+1}^* + A_{2r+1}^*| + 1` (`\eqref{r_sum_cardinality_plus1}`, line
  678). On the Conway example `m = 4, d = 1, k = 3, r = 1` (`\label{NFIM3Tabler}`, lines 909 and
  911), `#(A₃ + A₃) = 40 ≠ 33 = #(A₁ + A₁) + 1` (`methodTwo_item3_literal_counterexample`).
* At line 749 (`\eqref{m+pNOTIN}`), the displayed summary writes `m + p ∉ A_{2r-1} + A_{2r-1}`
  immediately after lines 738–747 prove `m + p ∈ A_{2r-1} + A_{2r-1}` in both cases `d = m / 4`
  and `d = 3m / 4` and subsequently count `m + p` as an existing sum rather than a new sum.
-/

@[expose] public section

open Finset
open PaperLib
open scoped Pointwise

namespace Papers.arxiv_2509_12829

/-! ### Non-Filling-In Method 2: Definitions and Odd-Index MSTD Terms -/

private lemma mul_ne_of_lt_abs {c m u : ℤ} (h1 : -m < u) (h2 : u < m) (h0 : u ≠ 0) :
    c * m ≠ u := by
  intro heq
  rcases lt_trichotomy c 0 with _ | rfl | _ <;> first | exact h0 (by linarith) | nlinarith

private lemma mul_ne_two_mul_d {c m d : ℤ} (hd₁ : 1 ≤ d) (hd₂ : d ≤ m - 1) (hd_half : 2 * d ≠ m) :
    c * m ≠ 2 * d := by
  intro heq
  rcases lt_trichotomy c 1 with _ | rfl | _
  · rcases le_or_gt c (-1) with _ | _
    · nlinarith
    · rw [show c = 0 by omega] at heq; omega
  · exact hd_half (by linarith)
  · nlinarith

private lemma union_singleton_sub_self_eq {S : Finset ℤ} {a : ℤ} (hS : S.Nonempty)
    (hsub : ({a} : Finset ℤ) - S ⊆ S - S) : (S ∪ {a}) - (S ∪ {a}) = S - S := by
  refine Subset.antisymm (fun z hz ↦ ?_) (sub_subset_sub subset_union_left subset_union_left)
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_sub.mp hz
  rcases mem_union.mp hx with hxS | hxa <;> rcases mem_union.mp hy with hyS | hya
  · exact sub_mem_sub hxS hyS
  · rw [mem_singleton.mp hya, ← neg_mem_sub_self]
    exact (show -(x - a) = a - x by omega) ▸ hsub (sub_mem_sub (mem_singleton_self a) hxS)
  · rw [mem_singleton.mp hxa]; exact hsub (sub_mem_sub (mem_singleton_self a) hyS)
  · rw [mem_singleton.mp hxa, mem_singleton.mp hya, sub_self]; exact zero_mem_sub_self hS

/-- Extended arithmetic-progression middle block
`L_{2r-1} = {j * m - d | -(r - 1) ≤ j ≤ k + r}` in Non-Filling-In Method 2. -/
def methodTwoL (m d k : ℤ) (r : ℕ) : Finset ℤ :=
  (Icc (-(r : ℤ) + 1) (k + (r : ℤ))).image (fun j : ℤ ↦ j * m - d)

/-- Definitional unfolding of `methodTwoL`. -/
theorem methodTwoL_def (m d k : ℤ) (r : ℕ) :
    methodTwoL m d k r = (Icc (-(r : ℤ) + 1) (k + (r : ℤ))).image (fun j : ℤ ↦ j * m - d) := rfl

/-- Membership characterization for `methodTwoL m d k r`. -/
@[simp, grind =]
theorem mem_methodTwoL {m d k : ℤ} {r : ℕ} {x : ℤ} :
    x ∈ methodTwoL m d k r ↔
      ∃ j : ℤ, (-(r : ℤ) + 1 ≤ j ∧ j ≤ k + (r : ℤ)) ∧ j * m - d = x := by
  simp only [methodTwoL_def, mem_image, mem_Icc]

/-- The 1-indexed sequence `methodTwoSeq m d k : ℕ → Finset ℤ` generated by Non-Filling-In
Method 2 (`A₀ = ∅`, `A₁ = A ∪ {-d, (k + 1)m - d}`, `A_{2r} = A_{2r-1} ∪ {(k + r + 1)m - d}`,
`A_{2r+1} = A_{2r-1} ∪ {-rm - d, (k + r + 1)m - d}`). -/
def methodTwoSeq (m d k : ℤ) : ℕ → Finset ℤ
  | 0 => ∅
  | 1 => nathansonSet m d k ∪ {-d, (k + 1) * m - d}
  | n + 2 =>
    let r : ℤ := ((n / 2 + 1 : ℕ) : ℤ)
    if n % 2 = 0 then methodTwoSeq m d k (n + 1) ∪ {(k + r + 1) * m - d}
    else methodTwoSeq m d k n ∪ {-r * m - d, (k + r + 1) * m - d}

/-- `methodTwoSeq m d k 0` is the empty finset. -/
@[simp] theorem methodTwoSeq_zero (m d k : ℤ) : methodTwoSeq m d k 0 = ∅ := rfl

/-- Initial term `A₁ = nathansonSet m d k ∪ {-d, (k + 1) * m - d}` of `methodTwoSeq`. -/
@[simp] theorem methodTwoSeq_one (m d k : ℤ) :
    methodTwoSeq m d k 1 = nathansonSet m d k ∪ {-d, (k + 1) * m - d} := rfl

/-- Even-index recurrence `A_{2r} = A_{2r-1} ∪ {(k + r + 1) * m - d}` for `1 ≤ r`. -/
theorem methodTwoSeq_two_mul (m d k : ℤ) {r : ℕ} (hr : 1 ≤ r) :
    methodTwoSeq m d k (2 * r) =
      methodTwoSeq m d k (2 * r - 1) ∪ {(k + (r : ℤ) + 1) * m - d} := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  rw [show 2 * (s + 1) - 1 = 2 * s + 1 by omega, show 2 * (s + 1) = 2 * s + 2 by omega,
    methodTwoSeq]
  simp only [show (2 * s) % 2 = 0 by omega, ↓reduceIte, show (2 * s) / 2 + 1 = s + 1 by omega]

/-- Odd-index recurrence `A_{2r+1} = A_{2r-1} ∪ {-r * m - d, (k + r + 1) * m - d}` for `1 ≤ r`. -/
theorem methodTwoSeq_two_mul_add_one (m d k : ℤ) {r : ℕ} (hr : 1 ≤ r) :
    methodTwoSeq m d k (2 * r + 1) =
      methodTwoSeq m d k (2 * r - 1) ∪ {-(r : ℤ) * m - d, (k + (r : ℤ) + 1) * m - d} := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  rw [show 2 * (s + 1) + 1 = (2 * s + 1) + 2 by omega, show 2 * (s + 1) - 1 = 2 * s + 1 by omega,
    methodTwoSeq]
  simp only [show (2 * s + 1) % 2 = 1 by omega, one_ne_zero, ↓reduceIte,
    show (2 * s + 1) / 2 + 1 = s + 1 by omega]

/-- Step relation `A_{2r+1} = A_{2r} ∪ {-r * m - d}` for `1 ≤ r`. -/
theorem methodTwoSeq_two_mul_add_one_eq_two_mul_union (m d k : ℤ) {r : ℕ} (hr : 1 ≤ r) :
    methodTwoSeq m d k (2 * r + 1) = methodTwoSeq m d k (2 * r) ∪ {-(r : ℤ) * m - d} := by
  rw [methodTwoSeq_two_mul_add_one m d k hr, methodTwoSeq_two_mul m d k hr]
  ext x; simp only [mem_union, mem_insert, mem_singleton]; tauto

/-- The punctured term `A_i^* = A_i \ {m}` obtained by removing `m` from `methodTwoSeq m d k i`. -/
def methodTwoStar (m d k : ℤ) (i : ℕ) : Finset ℤ := (methodTwoSeq m d k i).erase m

/-- Definitional unfolding of `methodTwoStar`. -/
theorem methodTwoStar_def (m d k : ℤ) (i : ℕ) :
    methodTwoStar m d k i = (methodTwoSeq m d k i).erase m := rfl

/-- Membership characterization for `methodTwoStar m d k i`. -/
@[simp, grind =]
theorem mem_methodTwoStar {m d k : ℤ} {i : ℕ} {x : ℤ} :
    x ∈ methodTwoStar m d k i ↔ x ≠ m ∧ x ∈ methodTwoSeq m d k i := by
  rw [methodTwoStar_def, mem_erase]

private lemma nathanson_params_of_methodTwo {m d : ℤ}
    (hm : 4 ≤ m) (hm4 : 4 ∣ m) (hd : d = m / 4 ∨ d = 3 * (m / 4)) :
    1 ≤ d ∧ d ≤ m - 1 ∧ 2 * d ≠ m := by
  obtain ⟨q, rfl⟩ := hm4
  rcases (show 4 * q / 4 = q by omega) ▸ hd with rfl | rfl <;> omega

private lemma methodTwoL_one {m d k : ℤ} (hk : 0 ≤ k) :
    methodTwoL m d k 1 = nathansonL m d k ∪ {-d, (k + 1) * m - d} := by
  ext x; simp only [mem_methodTwoL, mem_union, mem_nathansonL, mem_insert, mem_singleton,
    Nat.cast_one]
  refine ⟨fun ⟨j, ⟨_, _⟩, h⟩ ↦ ?_, ?_⟩
  · by_cases h0 : j = 0; · exact Or.inr (Or.inl (by subst h0; linarith))
    by_cases h1 : j = k + 1; · exact Or.inr (Or.inr (by subst h1; linarith))
    exact Or.inl ⟨j, ⟨by omega, by omega⟩, h⟩
  · rintro (⟨j, ⟨_, _⟩, rfl⟩ | rfl | rfl)
    exacts [⟨j, ⟨by omega, by omega⟩, rfl⟩, ⟨0, ⟨by omega, by omega⟩, by ring⟩,
      ⟨k + 1, ⟨by omega, by omega⟩, rfl⟩]

private lemma methodTwoL_succ {m d k : ℤ} (hk : 0 ≤ k) {r : ℕ} (hr : 1 ≤ r) :
    methodTwoL m d k (r + 1) =
      methodTwoL m d k r ∪ {-(r : ℤ) * m - d, (k + (r : ℤ) + 1) * m - d} := by
  ext x; simp only [mem_methodTwoL, mem_union, mem_insert, mem_singleton, Nat.cast_add,
    Nat.cast_one]
  refine ⟨fun ⟨j, ⟨_, _⟩, h⟩ ↦ ?_, ?_⟩
  · by_cases h0 : j = -(r : ℤ); · exact Or.inr (Or.inl (by subst h0; linarith))
    by_cases h1 : j = k + (r : ℤ) + 1; · exact Or.inr (Or.inr (by subst h1; linarith))
    exact Or.inl ⟨j, ⟨by omega, by omega⟩, h⟩
  · rintro (⟨j, ⟨_, _⟩, rfl⟩ | rfl | rfl)
    exacts [⟨j, ⟨by omega, by omega⟩, rfl⟩, ⟨-(r : ℤ), ⟨by omega, by omega⟩, rfl⟩,
      ⟨k + (r : ℤ) + 1, ⟨by omega, by omega⟩, rfl⟩]

private lemma methodTwoSeq_odd_decomp {m d k : ℤ} (hk : 0 ≤ k) {r : ℕ} (hr : 1 ≤ r) :
    methodTwoSeq m d k (2 * r - 1) =
      (nathansonB m d ∪ methodTwoL m d k r ∪
        Finset.reflectAt (nathansonCenter m d k) (nathansonB m d)) ∪ {m} := by
  induction r, hr using Nat.le_induction with
  | base =>
    change methodTwoSeq m d k 1 = _
    rw [methodTwoSeq_one, nathansonSet_def, nathansonSymmSet_def, methodTwoL_one hk]
    ext x; simp only [mem_union, mem_insert, mem_singleton]; tauto
  | succ s hs ih =>
    rw [show 2 * (s + 1) - 1 = 2 * s + 1 by omega, methodTwoSeq_two_mul_add_one m d k hs, ih,
      methodTwoL_succ hk hs]
    ext x; simp only [mem_union, mem_insert, mem_singleton]; tauto

/-- Monotonicity step `methodTwoSeq m d k i ⊆ methodTwoSeq m d k (i + 1)` for `1 ≤ i`. -/
theorem methodTwoSeq_subset_succ (m d k : ℤ) {i : ℕ} (hi : 1 ≤ i) :
    methodTwoSeq m d k i ⊆ methodTwoSeq m d k (i + 1) := by
  by_cases heven : i % 2 = 0
  · obtain ⟨r, rfl⟩ : ∃ r, i = 2 * r := ⟨i / 2, by omega⟩
    rw [methodTwoSeq_two_mul_add_one_eq_two_mul_union m d k (r := r) (by omega)]
    exact subset_union_left
  · obtain ⟨r, hr, rfl⟩ : ∃ r, 1 ≤ r ∧ i = 2 * r - 1 := ⟨(i + 1) / 2, by omega, by omega⟩
    rw [show 2 * r - 1 + 1 = 2 * r by omega, methodTwoSeq_two_mul m d k hr]
    exact subset_union_left

/-- `m` belongs to `methodTwoSeq m d k i` for every `1 ≤ i`. -/
theorem self_mem_methodTwoSeq (m d k : ℤ) {i : ℕ} (hi : 1 ≤ i) :
    m ∈ methodTwoSeq m d k i := by
  induction i, hi using Nat.le_induction with
  | base => rw [methodTwoSeq_one]; exact mem_union_left _ (mem_nathansonSet.mpr (Or.inr rfl))
  | succ j hj ih => exact methodTwoSeq_subset_succ m d k hj ih

private lemma notMem_core_odd {m d k : ℤ}
    (hm : 4 ≤ m) (hd₁ : 1 ≤ d) (hd₂ : d ≤ m - 1) (hd_half : 2 * d ≠ m)
    (hk : (2 * d < m → 3 ≤ k) ∧ (m < 2 * d → 4 ≤ k)) (r : ℕ) :
    m ∉ nathansonB m d ∪ methodTwoL m d k r ∪
      Finset.reflectAt (nathansonCenter m d k) (nathansonB m d) := by
  intro hm_mem; rcases mem_union.mp hm_mem with hmBL | hmR
  · rcases mem_union.mp hmBL with hmB | hmL
    · have := (mem_nathansonB.mp hmB).2.1; omega
    · obtain ⟨j, _, hjm⟩ := mem_methodTwoL.mp hmL
      exact mul_ne_of_lt_abs (c := j - 1) (m := m) (u := d) (by omega) (by omega) (by omega)
        (by linarith)
  · have := two_mul_lt_reflectAt_nathansonB hm hd₂ hd_half hk hmR; omega

/-- Explicit three-block decomposition
`A_{2r-1}^* = B ∪ L_{2r-1} ∪ Finset.reflectAt a* B` for `1 ≤ r`. -/
theorem methodTwoStar_odd_eq {m d k : ℤ}
    (hm : 4 ≤ m) (hd₁ : 1 ≤ d) (hd₂ : d ≤ m - 1) (hd_half : 2 * d ≠ m)
    (hk : (2 * d < m → 3 ≤ k) ∧ (m < 2 * d → 4 ≤ k)) {r : ℕ} (hr : 1 ≤ r) :
    methodTwoStar m d k (2 * r - 1) =
      nathansonB m d ∪ methodTwoL m d k r ∪
        Finset.reflectAt (nathansonCenter m d k) (nathansonB m d) := by
  have hk3 := three_le_k_of_nathanson hd_half hk
  rw [methodTwoStar_def, methodTwoSeq_odd_decomp (by omega) hr]
  have hnot := notMem_core_odd hm hd₁ hd₂ hd_half hk r
  ext x; rw [mem_erase, mem_union, mem_singleton]
  exact ⟨fun ⟨hxm, hx⟩ ↦ hx.resolve_right hxm, fun hx ↦ ⟨fun hxm ↦ hnot (hxm ▸ hx), Or.inl hx⟩⟩

/-- Decomposition `A_{2r-1} = A_{2r-1}^* ∪ {m}` for `1 ≤ r`. -/
theorem methodTwoSeq_odd_eq_star_union {m d k : ℤ} {r : ℕ} (hr : 1 ≤ r) :
    methodTwoSeq m d k (2 * r - 1) = methodTwoStar m d k (2 * r - 1) ∪ {m} := by
  have hm_mem := self_mem_methodTwoSeq m d k (i := 2 * r - 1) (by omega)
  ext x; simp only [mem_methodTwoStar, mem_union, mem_singleton]
  by_cases hxm : x = m <;> simp [hxm, hm_mem]

/-- The extended middle progression `methodTwoL m d k r` is symmetric with respect to
`nathansonCenter m d k`. -/
theorem isSymmetricAt_methodTwoL (m d k : ℤ) (r : ℕ) :
    IsSymmetricAt (nathansonCenter m d k) (methodTwoL m d k r) := by
  rw [isSymmetricAt_iff_forall_mem]; intro x hx
  obtain ⟨j, ⟨_, _⟩, rfl⟩ := mem_methodTwoL.mp hx
  exact mem_methodTwoL.mpr ⟨k + 1 - j, ⟨by omega, by omega⟩, by rw [nathansonCenter_def]; ring⟩

/-- For every `1 ≤ r`, `methodTwoStar m d k (2 * r - 1)` is symmetric with respect to
`nathansonCenter m d k`. -/
theorem isSymmetricAt_methodTwoStar_odd {m d k : ℤ}
    (hm : 4 ≤ m) (hm4 : 4 ∣ m) (hd : d = m / 4 ∨ d = 3 * (m / 4))
    (hk : (2 * d < m → 3 ≤ k) ∧ (m < 2 * d → 4 ≤ k)) {r : ℕ} (hr : 1 ≤ r) :
    IsSymmetricAt (nathansonCenter m d k) (methodTwoStar m d k (2 * r - 1)) := by
  obtain ⟨hd₁, hd₂, hd_half⟩ := nathanson_params_of_methodTwo hm hm4 hd
  rw [methodTwoStar_odd_eq hm hd₁ hd₂ hd_half hk hr]
  have heq : nathansonB m d ∪ methodTwoL m d k r ∪
      Finset.reflectAt (nathansonCenter m d k) (nathansonB m d) =
      (nathansonB m d ∪ Finset.reflectAt (nathansonCenter m d k) (nathansonB m d)) ∪
        methodTwoL m d k r := by ext x; simp only [mem_union]; tauto
  exact heq ▸ (isSymmetricAt_union_reflectAt _ _).union (isSymmetricAt_methodTwoL m d k r)

/-- For every `1 ≤ r`, `2 * m` does not belong to `A_{2r-1}^* + A_{2r-1}^*`. -/
theorem two_mul_notMem_add_self_methodTwoStar_odd {m d k : ℤ}
    (hm : 4 ≤ m) (hm4 : 4 ∣ m) (hd : d = m / 4 ∨ d = 3 * (m / 4))
    (hk : (2 * d < m → 3 ≤ k) ∧ (m < 2 * d → 4 ≤ k)) {r : ℕ} (hr : 1 ≤ r) :
    2 * m ∉ methodTwoStar m d k (2 * r - 1) + methodTwoStar m d k (2 * r - 1) := by
  obtain ⟨hd₁, hd₂, hd_half⟩ := nathanson_params_of_methodTwo hm hm4 hd
  rw [methodTwoStar_odd_eq hm hd₁ hd₂ hd_half hk hr]
  intro hmem
  obtain ⟨x, hx, y, hy, hxy⟩ := mem_add.mp hmem
  have hBL_R : ∀ u b : ℤ, u ∈ nathansonB m d →
      b ∈ Finset.reflectAt (nathansonCenter m d k) (nathansonB m d) → u + b ≠ 2 * m :=
    fun u b hu hb ↦ by
      have := (mem_nathansonB.mp hu).1
      have := two_mul_lt_reflectAt_nathansonB hm hd₂ hd_half hk hb; omega
  have hB_L : ∀ u l : ℤ, u ∈ nathansonB m d → l ∈ methodTwoL m d k r → u + l ≠ 2 * m :=
    fun u l hu hl heq ↦ by
      rw [mem_nathansonB] at hu
      obtain ⟨j, _, rfl⟩ := mem_methodTwoL.mp hl
      exact mul_ne_of_lt_abs (c := 2 - j) (m := m) (u := u - d) (by omega) (by omega) (by omega)
        (by linarith)
  have hL_R : ∀ l w : ℤ, l ∈ methodTwoL m d k r →
      w ∈ Finset.reflectAt (nathansonCenter m d k) (nathansonB m d) → l + w ≠ 2 * m :=
    fun l w hl hw heq ↦ by
      obtain ⟨j, _, rfl⟩ := mem_methodTwoL.mp hl
      rw [Finset.mem_reflectAt, mem_nathansonB, nathansonCenter_def] at hw
      obtain ⟨hb0, hbm, hbd⟩ := hw
      obtain ⟨q, hmq⟩ := hm4
      have hq_pos : 1 ≤ q := by omega
      rcases (show m / 4 = q by omega) ▸ hd with hdq | hd3q
      · have hbf : (k + 1) * m - 2 * d - w = (4 * (j + k - 2) + 1) * q := by
          rw [show (k + 1) * m - 2 * d - w = (j + k - 1) * m - 3 * d by linarith, hmq, hdq]; ring
        rcases lt_trichotomy (j + k - 2) 0 with _ | heq0 | _ <;>
          first | nlinarith | exact hbd (by rw [heq0] at hbf; linarith)
      · have hbf : (k + 1) * m - 2 * d - w = (4 * (j + k - 4) + 3) * q := by
          rw [show (k + 1) * m - 2 * d - w = (j + k - 1) * m - 3 * d by linarith, hmq, hd3q]; ring
        rcases lt_trichotomy (j + k - 4) 0 with _ | heq0 | _ <;>
          first | nlinarith | exact hbd (by rw [heq0] at hbf; linarith)
  rcases mem_union.mp hx with hxBL | hxR <;> rcases mem_union.mp hy with hyBL | hyR
  · rcases mem_union.mp hxBL with hxB | hxL <;> rcases mem_union.mp hyBL with hyB | hyL
    · rw [mem_nathansonB] at hxB hyB; omega
    · exact hB_L x y hxB hyL hxy
    · exact hB_L y x hyB hxL (by omega)
    · obtain ⟨i, _, rfl⟩ := mem_methodTwoL.mp hxL
      obtain ⟨j, _, rfl⟩ := mem_methodTwoL.mp hyL
      exact mul_ne_two_mul_d (c := i + j - 2) hd₁ hd₂ hd_half (by linarith)
  · rcases mem_union.mp hxBL with hxB | hxL
    · exact hBL_R x y hxB hyR hxy
    · exact hL_R x y hxL hyR hxy
  · rcases mem_union.mp hyBL with hyB | hyL
    · exact hBL_R y x hyB hxR (by omega)
    · exact hL_R y x hyL hxR (by omega)
  · have := two_mul_lt_reflectAt_nathansonB hm hd₂ hd_half hk hxR
    have := two_mul_lt_reflectAt_nathansonB hm hd₂ hd_half hk hyR
    omega

/-- Pointwise inclusion `{m} - A_{2r-1}^* ⊆ A_{2r-1}^* - A_{2r-1}^*` for `1 ≤ r`. -/
theorem singleton_sub_methodTwoStar_subset {m d k : ℤ}
    (hm : 4 ≤ m) (hm4 : 4 ∣ m) (hd : d = m / 4 ∨ d = 3 * (m / 4))
    (hk : (2 * d < m → 3 ≤ k) ∧ (m < 2 * d → 4 ≤ k)) {r : ℕ} (hr : 1 ≤ r) :
    ({m} : Finset ℤ) - methodTwoStar m d k (2 * r - 1) ⊆
      methodTwoStar m d k (2 * r - 1) - methodTwoStar m d k (2 * r - 1) := by
  obtain ⟨hd₁, hd₂, hd_half⟩ := nathanson_params_of_methodTwo hm hm4 hd
  have hk3 := three_le_k_of_nathanson hd_half hk
  have hstar := methodTwoStar_odd_eq hm hd₁ hd₂ hd_half hk hr
  have hB : ∀ b, 0 ≤ b → b ≤ m - 1 → b ≠ d → b ∈ methodTwoStar m d k (2 * r - 1) :=
    fun b h1 h2 h3 ↦ hstar ▸ mem_union_left _ (mem_union_left _ (mem_nathansonB.mpr ⟨h1, h2, h3⟩))
  have hL : ∀ j, -(r : ℤ) + 1 ≤ j → j ≤ k + (r : ℤ) →
      j * m - d ∈ methodTwoStar m d k (2 * r - 1) := fun j h1 h2 ↦
    hstar ▸ mem_union_left _ (mem_union_right _ (mem_methodTwoL.mpr ⟨j, ⟨h1, h2⟩, rfl⟩))
  have hsymm_sub : nathansonSymmSet m d k ⊆ methodTwoStar m d k (2 * r - 1) := fun u hu ↦ by
    rcases mem_nathansonSymmSet.mp hu with huB | huL | huR
    · rw [mem_nathansonB] at huB; exact hB u huB.1 huB.2.1 huB.2.2
    · obtain ⟨j, ⟨hj1, hjk⟩, rfl⟩ := mem_nathansonL.mp huL; exact hL j (by omega) (by omega)
    · rw [hstar]; exact mem_union_right _ (Finset.mem_reflectAt.mpr huR)
  intro z hz
  obtain ⟨u, hu, x, hx, rfl⟩ := mem_sub.mp hz
  rw [mem_singleton.mp hu]
  rcases mem_union.mp (hstar ▸ hx) with hxBL | hxR
  · rcases mem_union.mp hxBL with hxB | hxL
    · exact sub_subset_sub hsymm_sub hsymm_sub (singleton_sub_nathansonSymmSet_subset hm hd₁ hd₂
        hd_half hk (sub_mem_sub (mem_singleton_self m) (mem_nathansonSymmSet.mpr (Or.inl hxB))))
    · obtain ⟨j, ⟨hj_lo, hj_hi⟩, rfl⟩ := mem_methodTwoL.mp hxL
      by_cases hj_min : j = -(r : ℤ) + 1
      · subst hj_min
        rw [show m - ((-(r : ℤ) + 1) * m - d) = (r : ℤ) * m + d by ring]
        obtain ⟨q, hmq⟩ := hm4
        rcases (show m / 4 = q by omega) ▸ hd with hdq | hd3q
        · exact mem_sub.mpr ⟨((r : ℤ) + 1) * m - d, hL ((r : ℤ) + 1) (by omega) (by omega),
            m - 2 * d, hB (m - 2 * d) (by omega) (by omega) (by omega), by ring⟩
        · have hk4 := hk.2 (by omega)
          exact mem_sub.mpr ⟨((r : ℤ) + 2) * m - d, hL ((r : ℤ) + 2) (by omega) (by omega),
            2 * m - 2 * d, hB (2 * m - 2 * d) (by omega) (by omega) (by omega), by ring⟩
      · rw [← neg_mem_sub_self]
        exact mem_sub.mpr ⟨(j - 1) * m - d, hL (j - 1) (by omega) (by omega),
          0, hB 0 le_rfl (by omega) (by omega), by ring⟩
  · rw [Finset.mem_reflectAt] at hxR
    exact sub_subset_sub hsymm_sub hsymm_sub
      (singleton_sub_nathansonSymmSet_subset hm hd₁ hd₂ hd_half hk
        (sub_mem_sub (mem_singleton_self m) (mem_nathansonSymmSet.mpr (Or.inr (Or.inr hxR)))))

/-- Strict inclusion `{m} - A_{2r-1}^* ⊂ A_{2r-1}^* - A_{2r-1}^*` for `1 ≤ r`. -/
theorem singleton_sub_methodTwoStar_ssubset {m d k : ℤ}
    (hm : 4 ≤ m) (hm4 : 4 ∣ m) (hd : d = m / 4 ∨ d = 3 * (m / 4))
    (hk : (2 * d < m → 3 ≤ k) ∧ (m < 2 * d → 4 ≤ k)) {r : ℕ} (hr : 1 ≤ r) :
    ({m} : Finset ℤ) - methodTwoStar m d k (2 * r - 1) ⊂
      methodTwoStar m d k (2 * r - 1) - methodTwoStar m d k (2 * r - 1) := by
  obtain ⟨hd₁, hd₂, hd_half⟩ := nathanson_params_of_methodTwo hm hm4 hd
  refine (ssubset_iff_of_subset (singleton_sub_methodTwoStar_subset hm hm4 hd hk hr)).mpr ?_
  have h0_mem : (0 : ℤ) ∈ methodTwoStar m d k (2 * r - 1) := by
    rw [methodTwoStar_odd_eq hm hd₁ hd₂ hd_half hk hr]
    exact mem_union_left _ (mem_union_left _ (mem_nathansonB.mpr ⟨le_rfl, by omega, by omega⟩))
  refine ⟨0, zero_mem_sub_self ⟨0, h0_mem⟩, fun h0 ↦ ?_⟩
  obtain ⟨u, hu, _, hx, hux⟩ := mem_sub.mp h0
  rw [mem_singleton.mp hu] at hux
  exact (mem_methodTwoStar.mp hx).1 (by omega)

/-- Pointwise inclusion `{m} + A_{2r-1}^* ⊆ A_{2r-1}^* + A_{2r-1}^*` for `1 ≤ r`. -/
theorem singleton_add_methodTwoStar_subset {m d k : ℤ}
    (hm : 4 ≤ m) (hm4 : 4 ∣ m) (hd : d = m / 4 ∨ d = 3 * (m / 4))
    (hk : (2 * d < m → 3 ≤ k) ∧ (m < 2 * d → 4 ≤ k)) {r : ℕ} (hr : 1 ≤ r) :
    ({m} : Finset ℤ) + methodTwoStar m d k (2 * r - 1) ⊆
      methodTwoStar m d k (2 * r - 1) + methodTwoStar m d k (2 * r - 1) := by
  obtain ⟨hd₁, hd₂, hd_half⟩ := nathanson_params_of_methodTwo hm hm4 hd
  have hk3 := three_le_k_of_nathanson hd_half hk
  have hstar := methodTwoStar_odd_eq hm hd₁ hd₂ hd_half hk hr
  have hB : ∀ b ∈ nathansonB m d, b ∈ methodTwoStar m d k (2 * r - 1) := fun b hb ↦
    hstar ▸ mem_union_left _ (mem_union_left _ hb)
  have hL : ∀ j : ℤ, -(r : ℤ) + 1 ≤ j → j ≤ k + (r : ℤ) →
      j * m - d ∈ methodTwoStar m d k (2 * r - 1) := fun j hj1 hj2 ↦
    hstar ▸ mem_union_left _ (mem_union_right _ (mem_methodTwoL.mpr ⟨j, ⟨hj1, hj2⟩, rfl⟩))
  have hR : ∀ b ∈ nathansonB m d,
      nathansonCenter m d k - b ∈ methodTwoStar m d k (2 * r - 1) := fun b hb ↦
    hstar ▸ mem_union_right _ (Finset.mem_reflectAt.mpr (by simpa using hb))
  have h0_star := hB 0 (mem_nathansonB.mpr ⟨le_rfl, by omega, by omega⟩)
  obtain ⟨q, hmq⟩ := hm4
  have hq_pos : 1 ≤ q := by omega
  have hd' : d = q ∨ d = 3 * q := (show m / 4 = q by omega) ▸ hd
  intro z hz
  obtain ⟨u, hu, x, hx, rfl⟩ := mem_add.mp hz
  rw [mem_singleton.mp hu]
  rcases mem_union.mp (hstar ▸ hx) with hxBL | hxR
  · rcases mem_union.mp hxBL with hxB | hxL
    · rw [mem_nathansonB] at hxB
      by_cases hxm1 : x = m - 1
      · exact hxm1 ▸ mem_add.mpr ⟨2 * m - d, hL 2 (by omega) (by omega),
          d - 1, hB (d - 1) (mem_nathansonB.mpr ⟨by omega, by omega, by omega⟩), by ring⟩
      · by_cases hxd1 : x + 1 = d
        · rcases hd' with hdq | hd3q
          · exact mem_add.mpr ⟨m - 2,
              hB (m - 2) (mem_nathansonB.mpr ⟨by omega, by omega, by omega⟩),
              d + 1, hB (d + 1) (mem_nathansonB.mpr ⟨by omega, by omega, by omega⟩), by omega⟩
          · exact mem_add.mpr ⟨2 * m - d, hL 2 (by omega) (by omega), 2 * d - m - 1,
              hB (2 * d - m - 1) (mem_nathansonB.mpr ⟨by omega, by omega, by omega⟩), by omega⟩
        · by_cases hm1d : m - 1 = d
          · by_cases hx0 : x = 0
            · exact mem_add.mpr ⟨2, hB 2 (mem_nathansonB.mpr ⟨by omega, by omega, by omega⟩),
                2, hB 2 (mem_nathansonB.mpr ⟨by omega, by omega, by omega⟩), by omega⟩
            · rcases (show x = 1 ∨ x = 2 by omega) with rfl | rfl
              · exact mem_add.mpr ⟨0, h0_star, 2 * m - d, hL 2 (by omega) (by omega), by omega⟩
              · exact mem_add.mpr ⟨1, hB 1 (mem_nathansonB.mpr ⟨by omega, by omega, by omega⟩),
                  2 * m - d, hL 2 (by omega) (by omega), by omega⟩
          · exact mem_add.mpr ⟨m - 1, hB (m - 1) (mem_nathansonB.mpr ⟨by omega, by omega, hm1d⟩),
              x + 1, hB (x + 1) (mem_nathansonB.mpr ⟨by omega, by omega, hxd1⟩), by omega⟩
    · obtain ⟨j, ⟨hj_lo, hj_hi⟩, rfl⟩ := mem_methodTwoL.mp hxL
      by_cases hj_max : j = k + (r : ℤ)
      · subst hj_max
        have hR2q := hR (2 * q) (by
          rcases hd' with _ | _ <;> exact mem_nathansonB.mpr ⟨by omega, by omega, by omega⟩)
        rcases hd' with hdq | hd3q
        · exact mem_add.mpr ⟨((r : ℤ) + 1) * m - d, hL ((r : ℤ) + 1) (by omega) (by omega),
            nathansonCenter m d k - 2 * q, hR2q, by rw [nathansonCenter_def, hmq, hdq]; ring⟩
        · have hk4 := hk.2 (by omega)
          exact mem_add.mpr ⟨((r : ℤ) + 2) * m - d, hL ((r : ℤ) + 2) (by omega) (by omega),
            nathansonCenter m d k - 2 * q, hR2q, by rw [nathansonCenter_def, hmq, hd3q]; ring⟩
      · exact mem_add.mpr ⟨0, h0_star, (j + 1) * m - d, hL (j + 1) (by omega) (by omega), by ring⟩
  · rw [Finset.mem_reflectAt] at hxR
    let b := nathansonCenter m d k - x
    have hbB := mem_nathansonB.mp hxR
    rw [show x = nathansonCenter m d k - b by dsimp [b]; ring]
    by_cases hb0 : b = 0
    · rw [hb0, sub_zero, nathansonCenter_def]
      exact mem_add.mpr ⟨(k + 1) * m - d, hL (k + 1) (by omega) (by omega),
        1 * m - d, hL 1 (by omega) (by omega), by ring⟩
    · by_cases hmb : m - b = d
      · exact mem_add.mpr ⟨0, h0_star, (k + 1) * m - d, hL (k + 1) (by omega) (by omega),
          by rw [nathansonCenter_def]; linarith⟩
      · have ha_star : nathansonCenter m d k ∈ methodTwoStar m d k (2 * r - 1) := by
          simpa using hR 0 (mem_nathansonB.mpr ⟨le_rfl, by omega, by omega⟩)
        exact mem_add.mpr ⟨m - b, hB (m - b) (mem_nathansonB.mpr ⟨by omega, by omega, hmb⟩),
          nathansonCenter m d k, ha_star, by ring⟩

/-- Strict inclusion `{m} + A_{2r-1}^* ⊂ A_{2r-1}^* + A_{2r-1}^*` for `1 ≤ r`. -/
theorem singleton_add_methodTwoStar_ssubset {m d k : ℤ}
    (hm : 4 ≤ m) (hm4 : 4 ∣ m) (hd : d = m / 4 ∨ d = 3 * (m / 4))
    (hk : (2 * d < m → 3 ≤ k) ∧ (m < 2 * d → 4 ≤ k)) {r : ℕ} (hr : 1 ≤ r) :
    ({m} : Finset ℤ) + methodTwoStar m d k (2 * r - 1) ⊂
      methodTwoStar m d k (2 * r - 1) + methodTwoStar m d k (2 * r - 1) := by
  obtain ⟨hd₁, hd₂, hd_half⟩ := nathanson_params_of_methodTwo hm hm4 hd
  refine (ssubset_iff_of_subset (singleton_add_methodTwoStar_subset hm hm4 hd hk hr)).mpr ?_
  have hstar := methodTwoStar_odd_eq hm hd₁ hd₂ hd_half hk hr
  have h0_mem : (0 : ℤ) ∈ methodTwoStar m d k (2 * r - 1) :=
    hstar ▸ mem_union_left _ (mem_union_left _ (mem_nathansonB.mpr ⟨le_rfl, by omega, by omega⟩))
  have hk3 := three_le_k_of_nathanson hd_half hk
  have hmd_mem : 1 * m - d ∈ methodTwoStar m d k (2 * r - 1) :=
    hstar ▸ mem_union_left _ (mem_union_right _ (mem_methodTwoL.mpr ⟨1, ⟨by omega, by omega⟩, rfl⟩))
  have hcard2 : 2 ≤ #(methodTwoStar m d k (2 * r - 1)) := by
    have hc := card_le_card
      (Finset.insert_subset_iff.mpr ⟨h0_mem, singleton_subset_iff.mpr hmd_mem⟩)
    rwa [card_pair (by omega : (0 : ℤ) ≠ 1 * m - d)] at hc
  by_contra hnot; push Not at hnot
  have heq := Subset.antisymm (singleton_add_methodTwoStar_subset hm hm4 hd hk hr) hnot
  have hcard_left : #(({m} : Finset ℤ) + methodTwoStar m d k (2 * r - 1)) =
      #(methodTwoStar m d k (2 * r - 1)) := by
    rw [add_comm, ← affineImage_one, card_affineImage one_ne_zero]
  have hcard_ge := Finset.card_add_ge_of_nonempty ⟨0, h0_mem⟩ ⟨0, h0_mem⟩
  rw [← heq, hcard_left] at hcard_ge; omega

/-- Exact sumset decomposition `A_{2r-1} + A_{2r-1} = insert (2 * m) (A_{2r-1}^* + A_{2r-1}^*)`
for `1 ≤ r`. -/
theorem methodTwoSeq_odd_add_self_eq_insert {m d k : ℤ}
    (hm : 4 ≤ m) (hm4 : 4 ∣ m) (hd : d = m / 4 ∨ d = 3 * (m / 4))
    (hk : (2 * d < m → 3 ≤ k) ∧ (m < 2 * d → 4 ≤ k)) {r : ℕ} (hr : 1 ≤ r) :
    methodTwoSeq m d k (2 * r - 1) + methodTwoSeq m d k (2 * r - 1) =
      insert (2 * m) (methodTwoStar m d k (2 * r - 1) + methodTwoStar m d k (2 * r - 1)) := by
  have hdecomp := methodTwoSeq_odd_eq_star_union (m := m) (d := d) (k := k) hr
  have hadd_sub := singleton_add_methodTwoStar_subset hm hm4 hd hk hr
  ext z; rw [hdecomp, mem_insert]; constructor
  · intro hz; obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hz
    rcases mem_union.mp hx with hxS | hxm <;> rcases mem_union.mp hy with hyS | hym
    · exact Or.inr (add_mem_add hxS hyS)
    · rw [mem_singleton.mp hym, add_comm]
      exact Or.inr (hadd_sub (add_mem_add (mem_singleton_self m) hxS))
    · rw [mem_singleton.mp hxm]
      exact Or.inr (hadd_sub (add_mem_add (mem_singleton_self m) hyS))
    · rw [mem_singleton.mp hxm, mem_singleton.mp hym]; exact Or.inl (by ring)
  · rintro (rfl | hzS)
    · have hm_mem : m ∈ methodTwoStar m d k (2 * r - 1) ∪ {m} :=
        mem_union_right _ (mem_singleton_self m)
      exact (show m + m = 2 * m by ring) ▸ add_mem_add hm_mem hm_mem
    · exact add_subset_add subset_union_left subset_union_left hzS

/-- Exact difference-set identity `A_{2r-1} - A_{2r-1} = A_{2r-1}^* - A_{2r-1}^*` for `1 ≤ r`. -/
theorem methodTwoSeq_odd_sub_self_eq_star {m d k : ℤ}
    (hm : 4 ≤ m) (hm4 : 4 ∣ m) (hd : d = m / 4 ∨ d = 3 * (m / 4))
    (hk : (2 * d < m → 3 ≤ k) ∧ (m < 2 * d → 4 ≤ k)) {r : ℕ} (hr : 1 ≤ r) :
    methodTwoSeq m d k (2 * r - 1) - methodTwoSeq m d k (2 * r - 1) =
      methodTwoStar m d k (2 * r - 1) - methodTwoStar m d k (2 * r - 1) := by
  obtain ⟨hd₁, hd₂, hd_half⟩ := nathanson_params_of_methodTwo hm hm4 hd
  have h0_mem : (0 : ℤ) ∈ methodTwoStar m d k (2 * r - 1) :=
    (methodTwoStar_odd_eq hm hd₁ hd₂ hd_half hk hr).symm ▸ mem_union_left _
      (mem_union_left _ (mem_nathansonB.mpr ⟨le_rfl, by omega, by omega⟩))
  rw [methodTwoSeq_odd_eq_star_union hr]
  exact union_singleton_sub_self_eq ⟨0, h0_mem⟩ (singleton_sub_methodTwoStar_subset hm hm4 hd hk hr)

/-- Odd-index sumset cardinality identity `#(A_{2r-1} + A_{2r-1}) = #(A_{2r-1}^* + A_{2r-1}^*) + 1`
for `1 ≤ r`. -/
theorem card_add_self_methodTwoSeq_odd_eq_star_add_one {m d k : ℤ}
    (hm : 4 ≤ m) (hm4 : 4 ∣ m) (hd : d = m / 4 ∨ d = 3 * (m / 4))
    (hk : (2 * d < m → 3 ≤ k) ∧ (m < 2 * d → 4 ≤ k)) {r : ℕ} (hr : 1 ≤ r) :
    #(methodTwoSeq m d k (2 * r - 1) + methodTwoSeq m d k (2 * r - 1)) =
      #(methodTwoStar m d k (2 * r - 1) + methodTwoStar m d k (2 * r - 1)) + 1 := by
  rw [methodTwoSeq_odd_add_self_eq_insert hm hm4 hd hk hr,
    card_insert_of_notMem (two_mul_notMem_add_self_methodTwoStar_odd hm hm4 hd hk hr)]

/-- Odd-index sum-difference cardinality identity
`#(A_{2r-1} + A_{2r-1}) = #(A_{2r-1} - A_{2r-1}) + 1` for `1 ≤ r`. -/
theorem card_add_self_methodTwoSeq_odd_eq_sub_add_one {m d k : ℤ}
    (hm : 4 ≤ m) (hm4 : 4 ∣ m) (hd : d = m / 4 ∨ d = 3 * (m / 4))
    (hk : (2 * d < m → 3 ≤ k) ∧ (m < 2 * d → 4 ≤ k)) {r : ℕ} (hr : 1 ≤ r) :
    #(methodTwoSeq m d k (2 * r - 1) + methodTwoSeq m d k (2 * r - 1)) =
      #(methodTwoSeq m d k (2 * r - 1) - methodTwoSeq m d k (2 * r - 1)) + 1 := by
  rw [card_add_self_methodTwoSeq_odd_eq_star_add_one hm hm4 hd hk hr,
    (isSymmetricAt_methodTwoStar_odd hm hm4 hd hk hr).card_add_self_eq_card_sub_self,
    methodTwoSeq_odd_sub_self_eq_star hm hm4 hd hk hr]

/-- Every odd-indexed term `methodTwoSeq m d k (2 * r - 1)` (`1 ≤ r`) is MSTD. -/
theorem methodTwo_isMSTD_odd {m d k : ℤ}
    (hm : 4 ≤ m) (hm4 : 4 ∣ m) (hd : d = m / 4 ∨ d = 3 * (m / 4))
    (hk : (2 * d < m → 3 ≤ k) ∧ (m < 2 * d → 4 ≤ k)) {r : ℕ} (hr : 1 ≤ r) :
    IsMSTD (methodTwoSeq m d k (2 * r - 1)) := by
  rw [isMSTD_iff, card_add_self_methodTwoSeq_odd_eq_sub_add_one hm hm4 hd hk hr]; omega

/-- The initial term `methodTwoSeq m d k 1` is MSTD. -/
theorem methodTwo_isMSTD_one {m d k : ℤ}
    (hm : 4 ≤ m) (hm4 : 4 ∣ m) (hd : d = m / 4 ∨ d = 3 * (m / 4))
    (hk : (2 * d < m → 3 ≤ k) ∧ (m < 2 * d → 4 ≤ k)) :
    IsMSTD (methodTwoSeq m d k 1) := by
  simpa using methodTwo_isMSTD_odd hm hm4 hd hk (r := 1) le_rfl

/-! ### Non-Filling-In Method 2: Even-Index MDTS Terms, Growth Rates, and Alternating Chain -/

/-- Every term `methodTwoSeq m d k i` (`1 ≤ i`) is nonempty. -/
theorem methodTwoSeq_nonempty (m d k : ℤ) {i : ℕ} (hi : 1 ≤ i) :
    (methodTwoSeq m d k i).Nonempty :=
  ⟨m, self_mem_methodTwoSeq m d k hi⟩

private lemma methodTwoSeq_odd_bounds {m d k : ℤ}
    (hm : 4 ≤ m) (hd₁ : 1 ≤ d) (hd₂ : d ≤ m - 1) (hd_half : 2 * d ≠ m)
    (hk : (2 * d < m → 3 ≤ k) ∧ (m < 2 * d → 4 ≤ k)) {r : ℕ} (hr : 1 ≤ r)
    {x : ℤ} (hx : x ∈ methodTwoSeq m d k (2 * r - 1)) :
    (-(r : ℤ) + 1) * m - d ≤ x ∧ x ≤ (k + (r : ℤ)) * m - d := by
  have hk3 := three_le_k_of_nathanson hd_half hk
  rw [methodTwoSeq_odd_decomp (by omega) hr] at hx
  rcases mem_union.mp hx with hxS | hxm
  · rcases mem_union.mp hxS with hxBL | hxR
    · rcases mem_union.mp hxBL with hxB | hxL
      · rw [mem_nathansonB] at hxB; exact ⟨by nlinarith, by nlinarith⟩
      · obtain ⟨j, ⟨_, _⟩, rfl⟩ := mem_methodTwoL.mp hxL; exact ⟨by nlinarith, by nlinarith⟩
    · rw [Finset.mem_reflectAt, mem_nathansonB, nathansonCenter_def] at hxR
      exact ⟨by nlinarith, by nlinarith⟩
  · rw [mem_singleton.mp hxm]; exact ⟨by nlinarith, by nlinarith⟩

private lemma min_max_methodTwoSeq_odd {m d k : ℤ}
    (hm : 4 ≤ m) (hm4 : 4 ∣ m) (hd : d = m / 4 ∨ d = 3 * (m / 4))
    (hk : (2 * d < m → 3 ≤ k) ∧ (m < 2 * d → 4 ≤ k)) {r : ℕ} (hr : 1 ≤ r)
    (hne : (methodTwoSeq m d k (2 * r - 1)).Nonempty) :
    (methodTwoSeq m d k (2 * r - 1)).min' hne = (-(r : ℤ) + 1) * m - d ∧
      (methodTwoSeq m d k (2 * r - 1)).max' hne = (k + (r : ℤ)) * m - d := by
  obtain ⟨hd₁, hd₂, hd_half⟩ := nathanson_params_of_methodTwo hm hm4 hd
  have hk3 := three_le_k_of_nathanson hd_half hk
  have hL_mem : ∀ j : ℤ, -(r : ℤ) + 1 ≤ j → j ≤ k + (r : ℤ) →
      j * m - d ∈ methodTwoSeq m d k (2 * r - 1) := fun j h1 h2 ↦ by
    rw [methodTwoSeq_odd_decomp (by omega) hr]
    exact mem_union_left _ (mem_union_left _ (mem_union_right _
      (mem_methodTwoL.mpr ⟨j, ⟨h1, h2⟩, rfl⟩)))
  refine ⟨le_antisymm (min'_le _ _ (hL_mem (-(r : ℤ) + 1) le_rfl (by omega)))
    (le_min' _ _ _ fun x hx ↦ (methodTwoSeq_odd_bounds hm hd₁ hd₂ hd_half hk hr hx).1),
    le_antisymm (max'_le _ _ _ fun x hx ↦ (methodTwoSeq_odd_bounds hm hd₁ hd₂ hd_half hk hr hx).2)
      (le_max' _ _ (hL_mem (k + (r : ℤ)) (by omega) le_rfl))⟩

private lemma min_max_methodTwoSeq_even {m d k : ℤ}
    (hm : 4 ≤ m) (hm4 : 4 ∣ m) (hd : d = m / 4 ∨ d = 3 * (m / 4))
    (hk : (2 * d < m → 3 ≤ k) ∧ (m < 2 * d → 4 ≤ k)) {r : ℕ} (hr : 1 ≤ r)
    (hne : (methodTwoSeq m d k (2 * r)).Nonempty) :
    (methodTwoSeq m d k (2 * r)).min' hne = (-(r : ℤ) + 1) * m - d ∧
      (methodTwoSeq m d k (2 * r)).max' hne = (k + (r : ℤ) + 1) * m - d := by
  have hne_odd := methodTwoSeq_nonempty m d k (i := 2 * r - 1) (by omega)
  obtain ⟨hmin_odd, hmax_odd⟩ := min_max_methodTwoSeq_odd hm hm4 hd hk hr hne_odd
  have heq := methodTwoSeq_two_mul m d k hr
  have hk3 := three_le_k_of_nathanson (nathanson_params_of_methodTwo hm hm4 hd).2.2 hk
  refine ⟨le_antisymm (min'_le _ _ (heq ▸ mem_union_left _ (hmin_odd ▸ min'_mem _ hne_odd)))
      (le_min' _ _ _ fun x hx ↦ ?_),
    le_antisymm (max'_le _ _ _ fun x hx ↦ ?_)
      (le_max' _ _ (heq ▸ mem_union_right _ (mem_singleton_self _)))⟩
  · rcases mem_union.mp (heq ▸ hx) with hxO | hxp
    · have := min'_le _ x hxO; omega
    · rw [mem_singleton.mp hxp]; nlinarith
  · rcases mem_union.mp (heq ▸ hx) with hxO | hxp
    · have := le_max' _ x hxO; nlinarith
    · rw [mem_singleton.mp hxp]

/-- Unit cardinality growth `#(A_{i+1}) = #(A_i) + 1` along `methodTwoSeq` for `1 ≤ i`. -/
theorem card_methodTwoSeq_succ {m d k : ℤ}
    (hm : 4 ≤ m) (hm4 : 4 ∣ m) (hd : d = m / 4 ∨ d = 3 * (m / 4))
    (hk : (2 * d < m → 3 ≤ k) ∧ (m < 2 * d → 4 ≤ k)) {i : ℕ} (hi : 1 ≤ i) :
    #(methodTwoSeq m d k (i + 1)) = #(methodTwoSeq m d k i) + 1 := by
  have hne := methodTwoSeq_nonempty m d k hi
  by_cases heven : i % 2 = 0
  · obtain ⟨r, rfl⟩ : ∃ r, i = 2 * r := ⟨i / 2, by omega⟩
    obtain ⟨hmin, _⟩ := min_max_methodTwoSeq_even hm hm4 hd hk (by omega) hne
    have hnot : -(r : ℤ) * m - d ∉ methodTwoSeq m d k (2 * r) := fun hmem ↦ by
      have := min'_le _ _ hmem; nlinarith
    rw [methodTwoSeq_two_mul_add_one_eq_two_mul_union m d k (by omega), union_comm, ← insert_eq,
      card_insert_of_notMem hnot]
  · obtain ⟨r, hr, rfl⟩ : ∃ r, 1 ≤ r ∧ i = 2 * r - 1 := ⟨(i + 1) / 2, by omega, by omega⟩
    obtain ⟨_, hmax⟩ := min_max_methodTwoSeq_odd hm hm4 hd hk hr hne
    have hnot : (k + (r : ℤ) + 1) * m - d ∉ methodTwoSeq m d k (2 * r - 1) := fun hmem ↦ by
      have := le_max' _ _ hmem; nlinarith
    rw [show 2 * r - 1 + 1 = 2 * r by omega, methodTwoSeq_two_mul m d k hr, union_comm,
      ← insert_eq, card_insert_of_notMem hnot]

/-- Closed-form diameter `setDiameter (A_i) _ = (k + i) * m` for `1 ≤ i`. -/
theorem setDiameter_methodTwoSeq_eq {m d k : ℤ}
    (hm : 4 ≤ m) (hm4 : 4 ∣ m) (hd : d = m / 4 ∨ d = 3 * (m / 4))
    (hk : (2 * d < m → 3 ≤ k) ∧ (m < 2 * d → 4 ≤ k)) {i : ℕ} (hi : 1 ≤ i)
    (hne : (methodTwoSeq m d k i).Nonempty := methodTwoSeq_nonempty m d k hi) :
    setDiameter (methodTwoSeq m d k i) hne = (k + (i : ℤ)) * m := by
  rw [setDiameter_def]
  by_cases heven : i % 2 = 0
  · obtain ⟨r, rfl⟩ : ∃ r, i = 2 * r := ⟨i / 2, by omega⟩
    obtain ⟨hmin, hmax⟩ := min_max_methodTwoSeq_even hm hm4 hd hk (by omega) hne
    rw [hmin, hmax]; push_cast; ring
  · obtain ⟨r, hr, rfl⟩ : ∃ r, 1 ≤ r ∧ i = 2 * r - 1 := ⟨(i + 1) / 2, by omega, by omega⟩
    obtain ⟨hmin, hmax⟩ := min_max_methodTwoSeq_odd hm hm4 hd hk hr hne
    rw [hmin, hmax, show ((2 * r - 1 : ℕ) : ℤ) = 2 * (r : ℤ) - 1 by omega]; ring

/-- Constant diameter growth `setDiameter (A_{i+1}) _ = setDiameter (A_i) _ + m` for `1 ≤ i`. -/
theorem setDiameter_methodTwoSeq_succ {m d k : ℤ}
    (hm : 4 ≤ m) (hm4 : 4 ∣ m) (hd : d = m / 4 ∨ d = 3 * (m / 4))
    (hk : (2 * d < m → 3 ≤ k) ∧ (m < 2 * d → 4 ≤ k)) {i : ℕ} (hi : 1 ≤ i)
    (hne₁ : (methodTwoSeq m d k (i + 1)).Nonempty := methodTwoSeq_nonempty m d k (by omega))
    (hne₀ : (methodTwoSeq m d k i).Nonempty := methodTwoSeq_nonempty m d k hi) :
    setDiameter (methodTwoSeq m d k (i + 1)) hne₁ =
      setDiameter (methodTwoSeq m d k i) hne₀ + m := by
  rw [setDiameter_methodTwoSeq_eq hm hm4 hd hk (by omega) hne₁,
    setDiameter_methodTwoSeq_eq hm hm4 hd hk hi hne₀]
  push_cast; ring

/-- `methodTwoSeq m d k` satisfies the non-filling-in property `IsNonFillingIn`. -/
theorem methodTwo_isNonFillingIn {m d k : ℤ}
    (hm : 4 ≤ m) (hm4 : 4 ∣ m) (hd : d = m / 4 ∨ d = 3 * (m / 4))
    (hk : (2 * d < m → 3 ≤ k) ∧ (m < 2 * d → 4 ≤ k)) :
    IsNonFillingIn (methodTwoSeq m d k) := by
  refine isNonFillingIn_of_step_outside_Icc (fun i hi ↦ methodTwoSeq_subset_succ m d k hi) ?_
  intro i hi hne x hx
  obtain ⟨hx_in, hx_not⟩ := mem_sdiff.mp hx
  by_cases heven : i % 2 = 0
  · obtain ⟨r, rfl⟩ : ∃ r, i = 2 * r := ⟨i / 2, by omega⟩
    obtain ⟨hmin, _⟩ := min_max_methodTwoSeq_even hm hm4 hd hk (by omega) hne
    rw [methodTwoSeq_two_mul_add_one_eq_two_mul_union m d k (by omega)] at hx_in
    rcases mem_union.mp hx_in with h1 | h2
    · exact False.elim (hx_not h1)
    · rw [mem_singleton.mp h2, hmin]; exact Or.inl (by nlinarith)
  · obtain ⟨r, hr, rfl⟩ : ∃ r, 1 ≤ r ∧ i = 2 * r - 1 := ⟨(i + 1) / 2, by omega, by omega⟩
    obtain ⟨_, hmax⟩ := min_max_methodTwoSeq_odd hm hm4 hd hk hr hne
    rw [show 2 * r - 1 + 1 = 2 * r by omega, methodTwoSeq_two_mul m d k hr] at hx_in
    rcases mem_union.mp hx_in with h1 | h2
    · exact False.elim (hx_not h1)
    · rw [mem_singleton.mp h2, hmax]; exact Or.inr (by nlinarith)

/-- Even-step sumset upper bound `(#(A_{2r} + A_{2r}) : ℤ) ≤ (#(A_{2r-1} + A_{2r-1}) : ℤ) + m`
for `1 ≤ r`. -/
theorem card_add_self_methodTwoSeq_even_le_odd_add_m {m d k : ℤ}
    (hm : 4 ≤ m) (hm4 : 4 ∣ m) (hd : d = m / 4 ∨ d = 3 * (m / 4))
    (hk : (2 * d < m → 3 ≤ k) ∧ (m < 2 * d → 4 ≤ k)) {r : ℕ} (hr : 1 ≤ r) :
    (#(methodTwoSeq m d k (2 * r) + methodTwoSeq m d k (2 * r)) : ℤ) ≤
      (#(methodTwoSeq m d k (2 * r - 1) + methodTwoSeq m d k (2 * r - 1)) : ℤ) + m := by
  obtain ⟨hd₁, hd₂, hd_half⟩ := nathanson_params_of_methodTwo hm hm4 hd
  have hk3 := three_le_k_of_nathanson hd_half hk
  have hS_decomp := methodTwoSeq_odd_decomp (m := m) (d := d) (k := k) (by omega) hr
  have heven := methodTwoSeq_two_mul m d k hr
  set S := methodTwoSeq m d k (2 * r - 1)
  let p := (k + (r : ℤ) + 1) * m - d
  let R := (Finset.reflectAt (nathansonCenter m d k) (nathansonB m d)).erase (k * m - d)
  let E := ({2 * p, 2 * p - m} : Finset ℤ) ∪ R.image (fun y ↦ p + y)
  have hL_S : ∀ j : ℤ, -(r : ℤ) + 1 ≤ j → j ≤ k + (r : ℤ) → j * m - d ∈ S := fun j h1 h2 ↦
    hS_decomp.symm ▸ mem_union_left _ (mem_union_left _
      (mem_union_right _ (mem_methodTwoL.mpr ⟨j, ⟨h1, h2⟩, rfl⟩)))
  have hR_S : ∀ b ∈ nathansonB m d, nathansonCenter m d k - b ∈ S := fun b hb ↦
    hS_decomp.symm ▸ mem_union_left _ (mem_union_right _
      (Finset.mem_reflectAt.mpr (by simpa using hb)))
  obtain ⟨q, hmq⟩ := hm4
  have hq_pos : 1 ≤ q := by omega
  have hd' : d = q ∨ d = 3 * q := (show m / 4 = q by omega) ▸ hd
  have hp_sub : ∀ x ∈ S, p + x ∈ (S + S) ∪ E := by
    intro x hx; rw [hS_decomp] at hx
    rcases mem_union.mp hx with hxStar | hxm
    · rcases mem_union.mp hxStar with hxBL | hxRefl
      · rcases mem_union.mp hxBL with hxB | hxL
        · rw [mem_nathansonB] at hxB; refine mem_union_left _ ?_
          rcases hd' with hdq | hd3q
          · by_cases hle : x ≤ 2 * q
            · exact mem_add.mpr ⟨((r : ℤ) + 1) * m - d, hL_S ((r : ℤ) + 1) (by omega) (by omega),
                nathansonCenter m d k - (2 * q - x),
                hR_S _ (mem_nathansonB.mpr ⟨by omega, by omega, by omega⟩),
                by dsimp [p]; rw [nathansonCenter_def, hmq, hdq]; ring⟩
            · exact mem_add.mpr ⟨((r : ℤ) + 2) * m - d, hL_S ((r : ℤ) + 2) (by omega) (by omega),
                nathansonCenter m d k - (6 * q - x),
                hR_S _ (mem_nathansonB.mpr ⟨by omega, by omega, by omega⟩),
                by dsimp [p]; rw [nathansonCenter_def, hmq, hdq]; ring⟩
          · have hk4 := hk.2 (by omega)
            by_cases hle : x ≤ 2 * q
            · exact mem_add.mpr ⟨((r : ℤ) + 2) * m - d, hL_S ((r : ℤ) + 2) (by omega) (by omega),
                nathansonCenter m d k - (2 * q - x),
                hR_S _ (mem_nathansonB.mpr ⟨by omega, by omega, by omega⟩),
                by dsimp [p]; rw [nathansonCenter_def, hmq, hd3q]; ring⟩
            · exact mem_add.mpr ⟨((r : ℤ) + 3) * m - d, hL_S ((r : ℤ) + 3) (by omega) (by omega),
                nathansonCenter m d k - (6 * q - x),
                hR_S _ (mem_nathansonB.mpr ⟨by omega, by omega, by omega⟩),
                by dsimp [p]; rw [nathansonCenter_def, hmq, hd3q]; ring⟩
        · obtain ⟨j, ⟨hj1, hj2⟩, rfl⟩ := mem_methodTwoL.mp hxL
          by_cases hj_max : j = k + (r : ℤ)
          · subst hj_max
            exact mem_union_right _ (mem_union_left _
              (mem_insert.mpr (Or.inr (mem_singleton.mpr (by dsimp [p]; ring)))))
          · exact mem_union_left _ (mem_add.mpr ⟨(j + 1) * m - d,
              hL_S (j + 1) (by omega) (by omega), (k + (r : ℤ)) * m - d,
              hL_S (k + (r : ℤ)) (by omega) le_rfl, by dsimp [p]; ring⟩)
      · by_cases hxk : x = k * m - d
        · subst hxk
          exact mem_union_left _ (mem_add.mpr ⟨(k + 1) * m - d, hL_S (k + 1) (by omega) (by omega),
            (k + (r : ℤ)) * m - d, hL_S (k + (r : ℤ)) (by omega) le_rfl, by dsimp [p]; ring⟩)
        · exact mem_union_right _ (mem_union_right _
            (mem_image.mpr ⟨x, mem_erase.mpr ⟨hxk, hxRefl⟩, rfl⟩))
    · rw [mem_singleton.mp hxm]; refine mem_union_left _ ?_
      have h2qB : 2 * q ∈ nathansonB m d := by
        rcases hd' with _ | _ <;> exact mem_nathansonB.mpr ⟨by omega, by omega, by omega⟩
      rcases hd' with hdq | hd3q
      · exact mem_add.mpr ⟨((r : ℤ) + 2) * m - d, hL_S ((r : ℤ) + 2) (by omega) (by omega),
          nathansonCenter m d k - 2 * q, hR_S _ h2qB,
          by dsimp [p]; rw [nathansonCenter_def, hmq, hdq]; ring⟩
      · have hk4 := hk.2 (by omega)
        exact mem_add.mpr ⟨((r : ℤ) + 3) * m - d, hL_S ((r : ℤ) + 3) (by omega) (by omega),
          nathansonCenter m d k - 2 * q, hR_S _ h2qB,
          by dsimp [p]; rw [nathansonCenter_def, hmq, hd3q]; ring⟩
  have hcov : methodTwoSeq m d k (2 * r) + methodTwoSeq m d k (2 * r) ⊆ (S + S) ∪ E := by
    rw [heven]; intro z hz
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hz
    rcases mem_union.mp hu with huS | hup <;> rcases mem_union.mp hv with hvS | hvp
    · exact mem_union_left _ (add_mem_add huS hvS)
    · rw [mem_singleton.mp hvp]; change u + p ∈ _; rw [add_comm u p]; exact hp_sub u huS
    · rw [mem_singleton.mp hup]; exact hp_sub v hvS
    · rw [mem_singleton.mp hup, mem_singleton.mp hvp]
      exact mem_union_right _ (mem_union_left _ (mem_insert.mpr (Or.inl (by dsimp [p]; ring))))
  have hk_mem_R : k * m - d ∈ Finset.reflectAt (nathansonCenter m d k) (nathansonB m d) := by
    rw [Finset.mem_reflectAt, nathansonCenter_def,
      show (k + 1) * m - 2 * d - (k * m - d) = m - d by ring]
    exact mem_nathansonB.mpr ⟨by omega, by omega, by omega⟩
  have hcard_R : (#R : ℤ) = m - 2 := by
    dsimp [R]; rw [card_erase_of_mem hk_mem_R, Finset.card_reflectAt]
    have := card_nathansonB_int hm hd₁ hd₂; omega
  have hcard_E : (#E : ℤ) ≤ m := by
    have h1 : #E ≤ #({2 * p, 2 * p - m} : Finset ℤ) + #(R.image (fun y ↦ p + y)) :=
      card_union_le _ _
    have h2 : #({2 * p, 2 * p - m} : Finset ℤ) ≤ 2 := (card_insert_le _ _).trans (by simp)
    have h3 : #(R.image (fun y ↦ p + y)) ≤ #R := card_image_le; omega
  have hcard_cov := (card_le_card hcov).trans (card_union_le (S + S) E); omega

/-- Even-step difference-set lower bound
`(#(A_{2r-1} - A_{2r-1}) : ℤ) + 2 * m - 2 ≤ (#(A_{2r} - A_{2r}) : ℤ)` for `1 ≤ r`. -/
theorem card_sub_self_methodTwoSeq_even_ge_odd_add {m d k : ℤ}
    (hm : 4 ≤ m) (hm4 : 4 ∣ m) (hd : d = m / 4 ∨ d = 3 * (m / 4))
    (hk : (2 * d < m → 3 ≤ k) ∧ (m < 2 * d → 4 ≤ k)) {r : ℕ} (hr : 1 ≤ r) :
    (#(methodTwoSeq m d k (2 * r - 1) - methodTwoSeq m d k (2 * r - 1)) : ℤ) + 2 * m - 2 ≤
      (#(methodTwoSeq m d k (2 * r) - methodTwoSeq m d k (2 * r)) : ℤ) := by
  obtain ⟨hd₁, hd₂, hd_half⟩ := nathanson_params_of_methodTwo hm hm4 hd
  have hk3 := three_le_k_of_nathanson hd_half hk
  have hS_decomp := methodTwoSeq_odd_decomp (m := m) (d := d) (k := k) (by omega) hr
  have hS_sub_star := methodTwoSeq_odd_sub_self_eq_star hm hm4 hd hk hr
  have heven := methodTwoSeq_two_mul m d k hr
  set S := methodTwoSeq m d k (2 * r - 1)
  let p := (k + (r : ℤ) + 1) * m - d
  let top := (k + 2 * (r : ℤ)) * m
  let B' := (nathansonB m d).erase (m - d)
  let Dpos := insert top (B'.image (fun b ↦ p - b))
  let Dneg := Dpos.image Neg.neg
  have hhigh_mul : ∀ z ∈ S - S,
      (k + (r : ℤ)) * m - d < z → z ≤ (k + 2 * (r : ℤ) - 1) * m ∧ m ∣ z := by
    rw [hS_sub_star, methodTwoStar_odd_eq hm hd₁ hd₂ hd_half hk hr]
    intro z hz hgt; obtain ⟨x, hx, y, hy, rfl⟩ := mem_sub.mp hz
    have hmax_x : x ≤ (k + (r : ℤ)) * m - d := by
      rcases mem_union.mp hx with hxBL | hxR
      · rcases mem_union.mp hxBL with hxB | hxL
        · rw [mem_nathansonB] at hxB; nlinarith
        · obtain ⟨i, ⟨_, _⟩, rfl⟩ := mem_methodTwoL.mp hxL; nlinarith
      · rw [Finset.mem_reflectAt, mem_nathansonB, nathansonCenter_def] at hxR; nlinarith
    have hyL : y ∈ methodTwoL m d k r := by
      rcases mem_union.mp hy with hyBL | hyR
      · rcases mem_union.mp hyBL with hyB | hyL
        · have := (mem_nathansonB.mp hyB).1; omega
        · exact hyL
      · have := two_mul_lt_reflectAt_nathansonB hm hd₂ hd_half hk hyR; omega
    obtain ⟨j, ⟨_, _⟩, rfl⟩ := mem_methodTwoL.mp hyL
    have hx_gt : nathansonCenter m d k < x := by rw [nathansonCenter_def]; nlinarith
    have hxL : x ∈ methodTwoL m d k r := by
      rcases mem_union.mp hx with hxBL | hxR
      · rcases mem_union.mp hxBL with hxB | hxL
        · rw [mem_nathansonB] at hxB; rw [nathansonCenter_def] at hx_gt; nlinarith
        · exact hxL
      · rw [Finset.mem_reflectAt, mem_nathansonB] at hxR; omega
    obtain ⟨i, ⟨_, _⟩, rfl⟩ := mem_methodTwoL.mp hxL
    exact ⟨by nlinarith, ⟨i - j, by ring⟩⟩
  have hDpos_props : ∀ z ∈ Dpos,
      0 < z ∧ z ∈ methodTwoSeq m d k (2 * r) - methodTwoSeq m d k (2 * r) ∧ z ∉ S - S := by
    have hp_in : p ∈ methodTwoSeq m d k (2 * r) :=
      heven.symm ▸ mem_union_right _ (mem_singleton_self p)
    have hS_sub : S ⊆ methodTwoSeq m d k (2 * r) := heven.symm ▸ subset_union_left
    intro z hz; rcases mem_insert.mp hz with rfl | hzB
    · refine ⟨by dsimp [top]; nlinarith, ?_, fun hmem ↦ ?_⟩
      · have hmin_in : (-(r : ℤ) + 1) * m - d ∈ S := hS_decomp.symm ▸ mem_union_left _
          (mem_union_left _ (mem_union_right _
            (mem_methodTwoL.mpr ⟨-(r : ℤ) + 1, ⟨le_rfl, by omega⟩, rfl⟩)))
        exact mem_sub.mpr ⟨p, hp_in, (-(r : ℤ) + 1) * m - d, hS_sub hmin_in,
          by dsimp [p, top]; ring⟩
      · have := (hhigh_mul top hmem (by dsimp [top]; nlinarith)).1; dsimp [top] at this; nlinarith
    · obtain ⟨b, hbB', rfl⟩ := mem_image.mp hzB
      obtain ⟨_, hbB⟩ := mem_erase.mp hbB'
      have hb_in : b ∈ S :=
        hS_decomp.symm ▸ mem_union_left _ (mem_union_left _ (mem_union_left _ hbB))
      rw [mem_nathansonB] at hbB
      refine ⟨by dsimp [p]; nlinarith, mem_sub.mpr ⟨p, hp_in, b, hS_sub hb_in, rfl⟩, fun hmem ↦ ?_⟩
      obtain ⟨_, c, hc⟩ := hhigh_mul (p - b) hmem (by dsimp [p]; nlinarith)
      exact mul_ne_of_lt_abs (c := k + (r : ℤ) - c) (m := m) (u := d + b - m)
        (by omega) (by omega) (by omega) (by dsimp [p] at hc; linarith)
  have htop_not : top ∉ B'.image (fun b ↦ p - b) := fun hmem ↦ by
    obtain ⟨b, hbB', hpb⟩ := mem_image.mp hmem
    obtain ⟨_, hbB⟩ := mem_erase.mp hbB'
    rw [mem_nathansonB] at hbB
    dsimp [p, top] at hpb; nlinarith
  have hcard_Dpos : (#Dpos : ℤ) = m - 1 := by
    dsimp [Dpos, B']
    rw [card_insert_of_notMem htop_not, card_image_of_injective _ (fun a b h ↦ by omega),
      card_erase_of_mem (mem_nathansonB.mpr ⟨by omega, by omega, by omega⟩)]
    have := card_nathansonB_int hm hd₁ hd₂; omega
  have hcard_Dneg : #Dneg = #Dpos := card_image_of_injective Dpos neg_injective
  have hdisj1 : Disjoint (S - S) Dpos := disjoint_right.mpr fun z hz ↦ (hDpos_props z hz).2.2
  have hdisj2 : Disjoint ((S - S) ∪ Dpos) Dneg := disjoint_right.mpr fun z hz hmem ↦ by
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
    rcases mem_union.mp hmem with hSS | hDp
    · exact (hDpos_props w hw).2.2 (neg_mem_sub_self.mp hSS)
    · have := (hDpos_props w hw).1; have := (hDpos_props (-w) hDp).1; omega
  have hsub_all : ((S - S) ∪ Dpos) ∪ Dneg ⊆
      methodTwoSeq m d k (2 * r) - methodTwoSeq m d k (2 * r) := fun z hz ↦ by
    rcases mem_union.mp hz with hz1 | hz2
    · rcases mem_union.mp hz1 with hzS | hzP
      · have hS_sub : S ⊆ methodTwoSeq m d k (2 * r) := heven.symm ▸ subset_union_left
        exact sub_subset_sub hS_sub hS_sub hzS
      · exact (hDpos_props z hzP).2.1
    · obtain ⟨w, hw, rfl⟩ := mem_image.mp hz2
      exact neg_mem_sub_self.mpr (hDpos_props w hw).2.1
  have hle := card_le_card hsub_all
  rw [card_union_of_disjoint hdisj2, card_union_of_disjoint hdisj1, hcard_Dneg] at hle; omega

/-- Even-index sum-difference inequality
`(#(A_{2r} + A_{2r}) : ℤ) ≤ (#(A_{2r} - A_{2r}) : ℤ) - m + 3` for `1 ≤ r`. -/
theorem card_add_self_methodTwoSeq_even_le {m d k : ℤ}
    (hm : 4 ≤ m) (hm4 : 4 ∣ m) (hd : d = m / 4 ∨ d = 3 * (m / 4))
    (hk : (2 * d < m → 3 ≤ k) ∧ (m < 2 * d → 4 ≤ k)) {r : ℕ} (hr : 1 ≤ r) :
    (#(methodTwoSeq m d k (2 * r) + methodTwoSeq m d k (2 * r)) : ℤ) ≤
      (#(methodTwoSeq m d k (2 * r) - methodTwoSeq m d k (2 * r)) : ℤ) - m + 3 := by
  have h1 := card_add_self_methodTwoSeq_even_le_odd_add_m hm hm4 hd hk hr
  have h2 := card_add_self_methodTwoSeq_odd_eq_sub_add_one hm hm4 hd hk hr
  have h3 := card_sub_self_methodTwoSeq_even_ge_odd_add hm hm4 hd hk hr; omega

/-- Every even-indexed term `methodTwoSeq m d k (2 * r)` (`1 ≤ r`) is MDTS. -/
theorem methodTwo_isMDTS_even {m d k : ℤ}
    (hm : 4 ≤ m) (hm4 : 4 ∣ m) (hd : d = m / 4 ∨ d = 3 * (m / 4))
    (hk : (2 * d < m → 3 ≤ k) ∧ (m < 2 * d → 4 ≤ k)) {r : ℕ} (hr : 1 ≤ r) :
    IsMDTS (methodTwoSeq m d k (2 * r)) := by
  rw [isMDTS_iff]
  have := card_add_self_methodTwoSeq_even_le hm hm4 hd hk hr; omega

/-- **Non-Filling-In Method 2 alternating chain theorem**: under `4 ≤ m`, `4 ∣ m`,
`d ∈ {m / 4, 3 * (m / 4)}`, and Nathanson's threshold on `k`, `methodTwoSeq m d k` forms a strict
1-indexed alternating MSTD/MDTS chain. -/
theorem methodTwo_isAlternatingChain {m d k : ℤ}
    (hm : 4 ≤ m) (hm4 : 4 ∣ m) (hd : d = m / 4 ∨ d = 3 * (m / 4))
    (hk : (2 * d < m → 3 ≤ k) ∧ (m < 2 * d → 4 ≤ k)) :
    IsAlternatingChain (methodTwoSeq m d k) := by
  rw [isAlternatingChain_iff]
  refine ⟨fun i hi ↦ Finset.ssubset_iff_subset_ne.mpr ⟨methodTwoSeq_subset_succ m d k hi,
    fun heq ↦ ?_⟩, fun r hr ↦ methodTwo_isMSTD_odd hm hm4 hd hk hr,
    fun r hr ↦ methodTwo_isMDTS_even hm hm4 hd hk hr⟩
  have hcard := card_methodTwoSeq_succ hm hm4 hd hk hi; rw [heq] at hcard; omega

/-- Consecutive-MSTD cardinality increment `#(A_{2r+1}) = #(A_{2r-1}) + 2` for `1 ≤ r`. -/
theorem card_methodTwoSeq_mstd_step {m d k : ℤ}
    (hm : 4 ≤ m) (hm4 : 4 ∣ m) (hd : d = m / 4 ∨ d = 3 * (m / 4))
    (hk : (2 * d < m → 3 ≤ k) ∧ (m < 2 * d → 4 ≤ k)) {r : ℕ} (hr : 1 ≤ r) :
    #(methodTwoSeq m d k (2 * r + 1)) = #(methodTwoSeq m d k (2 * r - 1)) + 2 := by
  have h1 := card_methodTwoSeq_succ hm hm4 hd hk (i := 2 * r) (by omega)
  have h2 := card_methodTwoSeq_succ hm hm4 hd hk (i := 2 * r - 1) (by omega)
  rw [show 2 * r - 1 + 1 = 2 * r by omega] at h2; omega

/-- Consecutive-MSTD diameter increment
`setDiameter (A_{2r+1}) _ = setDiameter (A_{2r-1}) _ + 2 * m` for `1 ≤ r`. -/
theorem setDiameter_methodTwoSeq_mstd_step {m d k : ℤ}
    (hm : 4 ≤ m) (hm4 : 4 ∣ m) (hd : d = m / 4 ∨ d = 3 * (m / 4))
    (hk : (2 * d < m → 3 ≤ k) ∧ (m < 2 * d → 4 ≤ k)) {r : ℕ} (hr : 1 ≤ r)
    (hne₁ : (methodTwoSeq m d k (2 * r + 1)).Nonempty := methodTwoSeq_nonempty m d k (by omega))
    (hne₀ : (methodTwoSeq m d k (2 * r - 1)).Nonempty := methodTwoSeq_nonempty m d k (by omega)) :
    setDiameter (methodTwoSeq m d k (2 * r + 1)) hne₁ =
      setDiameter (methodTwoSeq m d k (2 * r - 1)) hne₀ + 2 * m := by
  rw [setDiameter_methodTwoSeq_eq hm hm4 hd hk (by omega) hne₁,
    setDiameter_methodTwoSeq_eq hm hm4 hd hk (by omega) hne₀]
  rw [show ((2 * r - 1 : ℕ) : ℤ) = 2 * (r : ℤ) - 1 by omega]; push_cast; ring

/-- **Non-Filling-In Method 2 summary theorem**: for `4 ≤ m`, `4 ∣ m`, `d ∈ {m / 4, 3 * (m / 4)}`,
and Nathanson's threshold on `k`, `methodTwoSeq m d k` begins with an MSTD set at index `1`,
forms a strict alternating MSTD/MDTS chain satisfying `IsNonFillingIn`, and satisfies all odd- and
even-step sumset and difference-set inclusions, identities, and bounds for every `1 ≤ r`. -/
theorem methodTwo_theorem {m d k : ℤ}
    (hm : 4 ≤ m) (hm4 : 4 ∣ m) (hd : d = m / 4 ∨ d = 3 * (m / 4))
    (hk : (2 * d < m → 3 ≤ k) ∧ (m < 2 * d → 4 ≤ k)) :
    IsMSTD (methodTwoSeq m d k 1) ∧
      IsAlternatingChain (methodTwoSeq m d k) ∧
      IsNonFillingIn (methodTwoSeq m d k) ∧
      ∀ r : ℕ, 1 ≤ r →
        IsMDTS (methodTwoSeq m d k (2 * r)) ∧
          IsMSTD (methodTwoSeq m d k (2 * r + 1)) ∧
          ({m} : Finset ℤ) - methodTwoStar m d k (2 * r - 1) ⊂
            methodTwoStar m d k (2 * r - 1) - methodTwoStar m d k (2 * r - 1) ∧
          ({m} : Finset ℤ) + methodTwoStar m d k (2 * r - 1) ⊂
            methodTwoStar m d k (2 * r - 1) + methodTwoStar m d k (2 * r - 1) ∧
          #(methodTwoSeq m d k (2 * r + 1) + methodTwoSeq m d k (2 * r + 1)) =
            #(methodTwoStar m d k (2 * r + 1) + methodTwoStar m d k (2 * r + 1)) + 1 ∧
          #(methodTwoSeq m d k (2 * r + 1) + methodTwoSeq m d k (2 * r + 1)) =
            #(methodTwoSeq m d k (2 * r + 1) - methodTwoSeq m d k (2 * r + 1)) + 1 ∧
          (#(methodTwoSeq m d k (2 * r) + methodTwoSeq m d k (2 * r)) : ℤ) ≤
            (#(methodTwoSeq m d k (2 * r) - methodTwoSeq m d k (2 * r)) : ℤ) - m + 3 := by
  refine ⟨methodTwo_isMSTD_one hm hm4 hd hk, methodTwo_isAlternatingChain hm hm4 hd hk,
    methodTwo_isNonFillingIn hm hm4 hd hk, fun r hr ↦ ?_⟩
  have hodd := methodTwo_isMSTD_odd hm hm4 hd hk (r := r + 1) (by omega)
  have hstar := card_add_self_methodTwoSeq_odd_eq_star_add_one hm hm4 hd hk (r := r + 1) (by omega)
  have hsub := card_add_self_methodTwoSeq_odd_eq_sub_add_one hm hm4 hd hk (r := r + 1) (by omega)
  rw [show 2 * (r + 1) - 1 = 2 * r + 1 by omega] at hodd hstar hsub
  exact ⟨methodTwo_isMDTS_even hm hm4 hd hk hr, hodd,
    singleton_sub_methodTwoStar_ssubset hm hm4 hd hk hr,
    singleton_add_methodTwoStar_ssubset hm hm4 hd hk hr,
    hstar, hsub, card_add_self_methodTwoSeq_even_le hm hm4 hd hk hr⟩

/-! ### Conway Specialization, Growth Table, Density, and Closing Remarks -/

/-- Explicit initial term `methodTwoSeq 4 1 3 1 = {-1, 0, 2, 3, 4, 7, 11, 12, 14, 15}` for
Conway's specialization `(m, d, k) = (4, 1, 3)`. -/
theorem conway_methodTwo_one_eq :
    methodTwoSeq 4 1 3 1 = {-1, 0, 2, 3, 4, 7, 11, 12, 14, 15} := by
  decide

/-- Conway's specialization `(m, d, k) = (4, 1, 3)` (`d = m / 4` branch) generates an alternating
MSTD/MDTS chain under Method 2. -/
theorem conway_methodTwo_isAlternatingChain : IsAlternatingChain (methodTwoSeq 4 1 3) :=
  methodTwo_isAlternatingChain le_rfl (dvd_refl 4) (Or.inl rfl) ⟨fun _ ↦ le_rfl, fun h ↦ by omega⟩

/-- Conway's specialization `(m, d, k) = (4, 1, 3)` (`d = m / 4` branch) satisfies the
non-filling-in constraint under Method 2. -/
theorem conway_methodTwo_isNonFillingIn : IsNonFillingIn (methodTwoSeq 4 1 3) :=
  methodTwo_isNonFillingIn le_rfl (dvd_refl 4) (Or.inl rfl) ⟨fun _ ↦ le_rfl, fun h ↦ by omega⟩

/-- Specialization `(m, d, k) = (4, 3, 4)` (`d = 3 * (m / 4)`, `k ≥ 4` branch) generates an
alternating MSTD/MDTS chain under Method 2. -/
theorem methodTwo_four_three_four_isAlternatingChain : IsAlternatingChain (methodTwoSeq 4 3 4) :=
  methodTwo_isAlternatingChain le_rfl (dvd_refl 4) (Or.inr rfl) ⟨fun h ↦ by omega, fun _ ↦ le_rfl⟩

/-- Specialization `(m, d, k) = (4, 3, 4)` (`d = 3 * (m / 4)`, `k ≥ 4` branch) satisfies the
non-filling-in constraint under Method 2. -/
theorem methodTwo_four_three_four_isNonFillingIn : IsNonFillingIn (methodTwoSeq 4 3 4) :=
  methodTwo_isNonFillingIn le_rfl (dvd_refl 4) (Or.inr rfl) ⟨fun h ↦ by omega, fun _ ↦ le_rfl⟩

private lemma add_step {S U : Finset ℤ} (a : ℤ) (E : Finset ℤ) {m : ℕ} (n : ℕ)
    {P : ℤ → Prop} (hSU : S + S = U) (hm : #U = m) (hP : ∀ z, z ∈ U ↔ P z) (hn : #E = n)
    (hsub : ∀ x ∈ S, P (a + x) ∨ a + x ∈ E) (ha2 : P (2 * a) ∨ 2 * a ∈ E)
    (hnew : E ⊆ (insert a S).image (a + ·)) (hdisj : ∀ z ∈ E, ¬ P z) :
    insert a S + insert a S = U ∪ E ∧ #(U ∪ E) = m + n ∧
      ∀ z, z ∈ U ∪ E ↔ P z ∨ z ∈ E := by
  classical
  have heq : insert a S + insert a S = U ∪ E := by
    refine Subset.antisymm (fun z hz ↦ ?_) (union_subset
      (hSU ▸ add_subset_add (subset_insert a S) (subset_insert a S)) fun z hz ↦ ?_)
    · obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hz
      rcases mem_insert.mp hx with rfl | hxS <;> rcases mem_insert.mp hy with rfl | hyS
      · simpa [two_mul, mem_union, hP] using ha2
      · simpa [mem_union, hP] using hsub y hyS
      · rw [add_comm]; simpa [mem_union, hP] using hsub x hxS
      · exact mem_union_left _ (hSU ▸ add_mem_add hxS hyS)
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp (hnew hz); exact add_mem_add (mem_insert_self a S) hy
  exact ⟨heq, by rw [card_union_of_disjoint (disjoint_right.mpr fun z hz hU ↦
    hdisj z hz ((hP z).mp hU)), hm, hn], fun z ↦ by simp only [mem_union, hP]⟩

private lemma sub_step {S D : Finset ℤ} (a : ℤ) (E : Finset ℤ) {m : ℕ} (n : ℕ)
    {P : ℤ → Prop} (hSD : S - S = D) (hm : #D = m) (hP : ∀ z, z ∈ D ↔ P z) (hn : #E = n)
    (hsub₁ : ∀ x ∈ S, P (a - x) ∨ a - x ∈ E) (hsub₂ : ∀ x ∈ S, P (x - a) ∨ x - a ∈ E)
    (h0 : P 0 ∨ (0 : ℤ) ∈ E) (hnew : E ⊆ (insert a S).image (a - ·) ∪ (insert a S).image (· - a))
    (hdisj : ∀ z ∈ E, ¬ P z) :
    insert a S - insert a S = D ∪ E ∧ #(D ∪ E) = m + n ∧
      ∀ z, z ∈ D ∪ E ↔ P z ∨ z ∈ E := by
  classical
  have heq : insert a S - insert a S = D ∪ E := by
    refine Subset.antisymm (fun z hz ↦ ?_) (union_subset
      (hSD ▸ sub_subset_sub (subset_insert a S) (subset_insert a S)) fun z hz ↦ ?_)
    · obtain ⟨x, hx, y, hy, rfl⟩ := mem_sub.mp hz
      rcases mem_insert.mp hx with rfl | hxS <;> rcases mem_insert.mp hy with rfl | hyS
      · simpa [sub_self, mem_union, hP] using h0
      · simpa [mem_union, hP] using hsub₁ y hyS
      · simpa [mem_union, hP] using hsub₂ x hxS
      · exact mem_union_left _ (hSD ▸ sub_mem_sub hxS hyS)
    · rcases mem_union.mp (hnew hz) with hz₁ | hz₂
      · obtain ⟨y, hy, rfl⟩ := mem_image.mp hz₁; exact sub_mem_sub (mem_insert_self a S) hy
      · obtain ⟨x, hx, rfl⟩ := mem_image.mp hz₂; exact sub_mem_sub hx (mem_insert_self a S)
  exact ⟨heq, by rw [card_union_of_disjoint (disjoint_right.mpr fun z hz hD ↦
    hdisj z hz ((hP z).mp hD)), hm, hn], fun z ↦ by simp only [mem_union, hP]⟩

private lemma add_self_eq_Icc_erase₂ {S : Finset ℤ} {a b m e₁ e₂ : ℤ}
    (hbd : ∀ x ∈ S, ∀ y ∈ S, a ≤ x + y ∧ x + y ≤ b ∧ x + y ≠ e₁ ∧ x + y ≠ e₂)
    (hlo : ∀ z ∈ Icc a m, z ≠ e₁ → z ≠ e₂ → ∃ x ∈ S, z - x ∈ S)
    (hhi : ∀ z ∈ Icc (m + 1) b, z ≠ e₁ → z ≠ e₂ → ∃ x ∈ S, z - x ∈ S) :
    S + S = ((Icc a b).erase e₁).erase e₂ := by
  ext z; simp only [mem_add, mem_erase, mem_Icc]; constructor
  · rintro ⟨x, hx, y, hy, rfl⟩; have := hbd x hx y hy; tauto
  · rintro ⟨hz2, hz1, hza, hzb⟩
    by_cases hzm : z ≤ m
    · obtain ⟨x, hx, hzx⟩ := hlo z (mem_Icc.mpr ⟨hza, hzm⟩) hz1 hz2
      exact ⟨x, hx, z - x, hzx, by omega⟩
    · obtain ⟨x, hx, hzx⟩ := hhi z (mem_Icc.mpr ⟨by omega, hzb⟩) hz1 hz2
      exact ⟨x, hx, z - x, hzx, by omega⟩

private lemma sub_self_eq_Icc_erase_sym {S : Finset ℤ} {M e : ℤ} (hM : 0 ≤ M)
    (he₁ : 0 < e) (he₂ : e ≤ M)
    (hbd : ∀ x ∈ S, ∀ y ∈ S, -M ≤ x - y ∧ x - y ≤ M ∧ x - y ≠ -e ∧ x - y ≠ e)
    (hlo : ∀ z ∈ Icc (0 : ℤ) (M / 2), z ≠ e → ∃ x ∈ S, x - z ∈ S)
    (hhi : ∀ z ∈ Icc (M / 2 + 1) M, z ≠ e → ∃ x ∈ S, x - z ∈ S) :
    S - S = ((Icc (-M) M).erase (-e)).erase e ∧ (#(S - S) : ℤ) = 2 * M - 1 := by
  have heq : S - S = ((Icc (-M) M).erase (-e)).erase e := by
    ext z; simp only [mem_erase, mem_Icc]; constructor
    · intro hz; obtain ⟨x, hx, y, hy, rfl⟩ := mem_sub.mp hz; have := hbd x hx y hy; omega
    · rintro ⟨hze, hzne, _, hz_hi⟩
      have hpos : ∀ w : ℤ, 0 ≤ w → w ≤ M → w ≠ e → w ∈ S - S := fun w hw0 hwM hwe ↦ by
        by_cases hhalf : w ≤ M / 2
        · obtain ⟨x, hx, hxw⟩ := hlo w (mem_Icc.mpr ⟨hw0, hhalf⟩) hwe
          exact mem_sub.mpr ⟨x, hx, x - w, hxw, by omega⟩
        · obtain ⟨x, hx, hxw⟩ := hhi w (mem_Icc.mpr ⟨by omega, hwM⟩) hwe
          exact mem_sub.mpr ⟨x, hx, x - w, hxw, by omega⟩
      by_cases hz0 : 0 ≤ z
      · exact hpos z hz0 hz_hi hze
      · rw [← neg_mem_sub_self]; exact hpos (-z) (by omega) (by omega) (by omega)
  have hcI : (#(Icc (-M) M) : ℤ) = 2 * M + 1 := by rw [Int.card_Icc_of_le _ _ (by omega)]; ring
  rw [heq, card_erase_of_mem (mem_erase.mpr ⟨by omega, mem_Icc.mpr ⟨by omega, he₂⟩⟩),
    card_erase_of_mem (mem_Icc.mpr ⟨by omega, by omega⟩)]
  exact ⟨rfl, by omega⟩

private lemma card_conway_methodTwoSeq {i : ℕ} (hi : 1 ≤ i) :
    #(methodTwoSeq 4 1 3 i) = i + 9 := by
  induction i, hi using Nat.le_induction with
  | base => rw [conway_methodTwo_one_eq]; decide
  | succ j hj ih =>
    rw [card_methodTwoSeq_succ le_rfl (dvd_refl 4) (Or.inl (by norm_num))
      ⟨fun _ ↦ le_rfl, fun h ↦ by omega⟩ hj, ih]

/-- Exact sumset cardinalities, difference-set cardinalities, set cardinalities, and integer
diameters for the first seven terms `A₁, ..., A₇` of `methodTwoSeq 4 1 3`. -/
theorem conway_methodTwo_table :
    let seq := methodTwoSeq 4 1 3
    let hne (i : ℕ) (hi : 1 ≤ i) : (seq i).Nonempty := methodTwoSeq_nonempty 4 1 3 hi
    (#(seq 1 + seq 1), #(seq 1 - seq 1), #(seq 1), setDiameter (seq 1) (hne 1 (by omega))) =
        (32, 31, 10, 16) ∧
      (#(seq 2 + seq 2), #(seq 2 - seq 2), #(seq 2), setDiameter (seq 2) (hne 2 (by omega))) =
        (36, 37, 11, 20) ∧
      (#(seq 3 + seq 3), #(seq 3 - seq 3), #(seq 3), setDiameter (seq 3) (hne 3 (by omega))) =
        (40, 39, 12, 24) ∧
      (#(seq 4 + seq 4), #(seq 4 - seq 4), #(seq 4), setDiameter (seq 4) (hne 4 (by omega))) =
        (44, 45, 13, 28) ∧
      (#(seq 5 + seq 5), #(seq 5 - seq 5), #(seq 5), setDiameter (seq 5) (hne 5 (by omega))) =
        (48, 47, 14, 32) ∧
      (#(seq 6 + seq 6), #(seq 6 - seq 6), #(seq 6), setDiameter (seq 6) (hne 6 (by omega))) =
        (52, 53, 15, 36) ∧
      (#(seq 7 + seq 7), #(seq 7 - seq 7), #(seq 7), setDiameter (seq 7) (hne 7 (by omega))) =
        (56, 55, 16, 40) := by
  intro seq hne
  have hs1 : seq 1 = {-1, 0, 2, 3, 4, 7, 11, 12, 14, 15} := conway_methodTwo_one_eq
  have hev : ∀ r, 1 ≤ r → seq (2 * r) = insert (4 * (r : ℤ) + 15) (seq (2 * r - 1)) :=
    fun r hr ↦ by
      dsimp only [seq]; rw [methodTwoSeq_two_mul 4 1 3 hr, union_comm, ← insert_eq,
        show (3 + (r : ℤ) + 1) * 4 - 1 = 4 * (r : ℤ) + 15 by ring]
  have hod : ∀ r, 1 ≤ r → seq (2 * r + 1) = insert (-4 * (r : ℤ) - 1) (seq (2 * r)) :=
    fun r hr ↦ by
      dsimp only [seq]; rw [methodTwoSeq_two_mul_add_one_eq_two_mul_union 4 1 3 hr, union_comm,
        ← insert_eq, show -(r : ℤ) * 4 - 1 = -4 * (r : ℤ) - 1 by ring]
  have hs2 : seq 2 = insert 19 (seq 1) := (hev 1 le_rfl).trans (by norm_num)
  have hs3 : seq 3 = insert (-5) (seq 2) := (hod 1 le_rfl).trans (by norm_num)
  have hs4 : seq 4 = insert 23 (seq 3) := (hev 2 (by omega)).trans (by norm_num)
  have hs5 : seq 5 = insert (-9) (seq 4) := (hod 2 (by omega)).trans (by norm_num)
  have hs6 : seq 6 = insert 27 (seq 5) := (hev 3 (by omega)).trans (by norm_num)
  have hs7 : seq 7 = insert (-13) (seq 6) := (hod 3 (by omega)).trans (by norm_num)
  have hs2' : seq 2 = insert 19 {-1, 0, 2, 3, 4, 7, 11, 12, 14, 15} := hs1 ▸ hs2
  have hs3' : seq 3 = insert (-5) (insert 19 {-1, 0, 2, 3, 4, 7, 11, 12, 14, 15}) := hs2' ▸ hs3
  have hs4' := hs3' ▸ hs4
  have hs5' := hs4' ▸ hs5
  have hs6' := hs5' ▸ hs6
  have ha1 : seq 1 + seq 1 = ((Icc (-2 : ℤ) 30).erase 20).erase 20 := by
    rw [hs1]; exact add_self_eq_Icc_erase₂ (m := 14) (by decide) (by decide) (by decide)
  have hca1 : #(seq 1 + seq 1) = 32 := by
    rw [ha1, erase_idem, card_erase_of_mem (mem_Icc.mpr ⟨by omega, by omega⟩)]
    have : (#(Icc (-2 : ℤ) 30) : ℤ) = 33 := by rw [Int.card_Icc_of_le _ _ (by omega)]; norm_num
    omega
  have hsub1 := sub_self_eq_Icc_erase_sym (S := seq 1) (M := 16) (e := 6) (by omega) (by omega)
    (by omega) (by rw [hs1]; decide) (by rw [hs1]; decide) (by rw [hs1]; decide)
  have hd1 := hsub1.1; have hcd1 : #(seq 1 - seq 1) = 31 := by omega
  have hP₁ : ∀ z, z ∈ ((Icc (-2 : ℤ) 30).erase 20).erase 20 ↔ -2 ≤ z ∧ z ≤ 30 ∧ z ≠ 20 :=
    fun z ↦ by
      simp only [erase_idem, mem_erase, mem_Icc]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h3, h1⟩, fun ⟨h2, h3, h1⟩ ↦ ⟨h1, h2, h3⟩⟩
  have ⟨ha2, hca2, hP₂⟩ := add_step 19 {31, 33, 34, 38} 4 ha1 (ha1 ▸ hca1) hP₁ (by decide)
    (by rw [hs1]; decide) (by decide) (by rw [hs1]; decide) (by decide)
  have ⟨ha3, hca3, hP₃⟩ := add_step (-5) {-10, -6, -5, -3} 4 (hs2 ▸ ha2) hca2 hP₂ (by decide)
    (by rw [hs2']; decide) (by decide) (by rw [hs2']; decide) (by decide)
  have ⟨ha4, hca4, hP₄⟩ := add_step 23 {35, 37, 42, 46} 4 (hs3 ▸ ha3) hca3 hP₃ (by decide)
    (by rw [hs3']; decide) (by decide) (by rw [hs3']; decide) (by decide)
  have ⟨ha5, hca5, hP₅⟩ := add_step (-9) {-18, -14, -9, -7} 4 (hs4 ▸ ha4) hca4 hP₄ (by decide)
    (by rw [hs4']; decide) (by decide) (by rw [hs4']; decide) (by decide)
  have ⟨ha6, hca6, hP₆⟩ := add_step 27 {39, 41, 50, 54} 4 (hs5 ▸ ha5) hca5 hP₅ (by decide)
    (by rw [hs5']; decide) (by decide) (by rw [hs5']; decide) (by decide)
  have ⟨ha7, hca7, _⟩ := add_step (-13) {-26, -22, -13, -11} 4 (hs6 ▸ ha6) hca6 hP₆ (by decide)
    (by rw [hs6']; decide) (by decide) (by rw [hs6']; decide) (by decide)
  have hQ₁ : ∀ z, z ∈ ((Icc (-16 : ℤ) 16).erase (-6)).erase 6 ↔
      -16 ≤ z ∧ z ≤ 16 ∧ z ≠ -6 ∧ z ≠ 6 := fun z ↦ by
    simp only [mem_erase, mem_Icc]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h3, h4, h2, h1⟩, fun ⟨h3, h4, h2, h1⟩ ↦ ⟨h1, h2, h3, h4⟩⟩
  have ⟨hd2, hcd2, hQ₂⟩ := sub_step 19 {-20, -19, -17, 17, 19, 20} 6 hd1 (hd1 ▸ hcd1) hQ₁
    (by decide) (by rw [hs1]; decide) (by rw [hs1]; decide) (by decide) (by rw [hs1]; decide)
    (by decide)
  have ⟨hd3, hcd3, hQ₃⟩ := sub_step (-5) {-24, 24} 2 (hs2 ▸ hd2) hcd2 hQ₂ (by decide)
    (by rw [hs2']; decide) (by rw [hs2']; decide) (by decide) (by rw [hs2']; decide) (by decide)
  have ⟨hd4, hcd4, hQ₄⟩ := sub_step 23 {-28, -23, -21, 21, 23, 28} 6 (hs3 ▸ hd3) hcd3 hQ₃
    (by decide) (by rw [hs3']; decide) (by rw [hs3']; decide) (by decide) (by rw [hs3']; decide)
    (by decide)
  have ⟨hd5, hcd5, hQ₅⟩ := sub_step (-9) {-32, 32} 2 (hs4 ▸ hd4) hcd4 hQ₄ (by decide)
    (by rw [hs4']; decide) (by rw [hs4']; decide) (by decide) (by rw [hs4']; decide) (by decide)
  have ⟨hd6, hcd6, hQ₆⟩ := sub_step 27 {-36, -27, -25, 25, 27, 36} 6 (hs5 ▸ hd5) hcd5 hQ₅
    (by decide) (by rw [hs5']; decide) (by rw [hs5']; decide) (by decide) (by rw [hs5']; decide)
    (by decide)
  have ⟨hd7, hcd7, _⟩ := sub_step (-13) {-40, 40} 2 (hs6 ▸ hd6) hcd6 hQ₆ (by decide)
    (by rw [hs6']; decide) (by rw [hs6']; decide) (by decide) (by rw [hs6']; decide) (by decide)
  have hdiam : ∀ i (hi : 1 ≤ i), setDiameter (seq i) (hne i hi) = (3 + (i : ℤ)) * 4 := fun i hi ↦
    setDiameter_methodTwoSeq_eq le_rfl (dvd_refl 4) (Or.inl (by norm_num))
      ⟨fun _ ↦ le_rfl, fun h ↦ by omega⟩ hi (hne i hi)
  simp only [Prod.mk.injEq]
  refine ⟨⟨hca1, hcd1, card_conway_methodTwoSeq le_rfl, by rw [hdiam 1 le_rfl]; norm_num⟩,
    ⟨by rw [hs2, ha2]; exact hca2, by rw [hs2, hd2]; exact hcd2,
      card_conway_methodTwoSeq (by omega), by rw [hdiam 2 (by omega)]; norm_num⟩,
    ⟨by rw [hs3, ha3]; exact hca3, by rw [hs3, hd3]; exact hcd3,
      card_conway_methodTwoSeq (by omega), by rw [hdiam 3 (by omega)]; norm_num⟩,
    ⟨by rw [hs4, ha4]; exact hca4, by rw [hs4, hd4]; exact hcd4,
      card_conway_methodTwoSeq (by omega), by rw [hdiam 4 (by omega)]; norm_num⟩,
    ⟨by rw [hs5, ha5]; exact hca5, by rw [hs5, hd5]; exact hcd5,
      card_conway_methodTwoSeq (by omega), by rw [hdiam 5 (by omega)]; norm_num⟩,
    ⟨by rw [hs6, ha6]; exact hca6, by rw [hs6, hd6]; exact hcd6,
      card_conway_methodTwoSeq (by omega), by rw [hdiam 6 (by omega)]; norm_num⟩,
    ⟨by rw [hs7, ha7]; exact hca7, by rw [hs7, hd7]; exact hcd7,
      card_conway_methodTwoSeq (by omega), by rw [hdiam 7 (by omega)]; norm_num⟩⟩

/-- Exact odd-step rational density formula for Conway's Method 2 chain:
`setDensity (methodTwoSeq 4 1 3 (2 * r - 1)) _ - 1 / 4 = 3 / (2 * (2 * (r : ℚ) + 2))` for `1 ≤ r`,
quantifying the limiting MSTD density `1 / 4`. -/
theorem setDensity_conway_methodTwo_odd {r : ℕ} (hr : 1 ≤ r)
    (hne : (methodTwoSeq 4 1 3 (2 * r - 1)).Nonempty :=
      methodTwoSeq_nonempty 4 1 3 (by omega)) :
    setDensity (methodTwoSeq 4 1 3 (2 * r - 1)) hne - 1 / 4 =
      3 / (2 * (2 * (r : ℚ) + 2)) := by
  have hcard : #(methodTwoSeq 4 1 3 (2 * r - 1)) = 8 + 2 * r := by
    have := card_conway_methodTwoSeq (i := 2 * r - 1) (by omega); omega
  have hdiam : setDiameter (methodTwoSeq 4 1 3 (2 * r - 1)) hne = (2 * (r : ℤ) + 2) * 4 := by
    rw [setDiameter_methodTwoSeq_eq le_rfl (dvd_refl 4) (Or.inl (by norm_num))
      ⟨fun _ ↦ le_rfl, fun h ↦ by omega⟩ (by omega) hne,
      show ((2 * r - 1 : ℕ) : ℤ) = 2 * (r : ℤ) - 1 by omega]; ring
  rw [setDensity_def, hcard, hdiam]
  have hr_pos : (0 : ℚ) < 2 * (r : ℚ) + 2 := by positivity
  push_cast; field_simp [hr_pos.ne']; ring

/-- Counterexample showing that `#(A_{2r+1} + A_{2r+1}) = #(A_{2r-1} + A_{2r-1}) + 1` fails at
`(m, d, k) = (4, 1, 3)` and `r = 1`: all parameter hypotheses hold (`4 ≤ 4`, `4 ∣ 4`, `1 = 4 / 4`,
`conwaySet = nathansonSet 4 1 3`), yet `#(A₃ + A₃) = 40`, `#(A₁ + A₁) = 32`, and `40 ≠ 32 + 1`. -/
theorem methodTwo_item3_literal_counterexample :
    (4 : ℤ) ≤ 4 ∧ (4 : ℤ) ∣ 4 ∧ (1 : ℤ) = 4 / 4 ∧
      ((2 * (1 : ℤ) < 4 → (3 : ℤ) ≤ 3) ∧ (4 < 2 * (1 : ℤ) → (4 : ℤ) ≤ 3)) ∧
      conwaySet = nathansonSet 4 1 3 ∧
      #(methodTwoSeq 4 1 3 3 + methodTwoSeq 4 1 3 3) = 40 ∧
      #(methodTwoSeq 4 1 3 1 + methodTwoSeq 4 1 3 1) = 32 ∧
      #(methodTwoSeq 4 1 3 3 + methodTwoSeq 4 1 3 3) ≠
        #(methodTwoSeq 4 1 3 1 + methodTwoSeq 4 1 3 1) + 1 := by
  have htbl := conway_methodTwo_table; dsimp only at htbl
  have ha1 := (Prod.mk.inj htbl.1).1
  have ha3 := (Prod.mk.inj htbl.2.2.1).1
  exact ⟨le_rfl, dvd_refl 4, rfl, ⟨fun _ ↦ le_rfl, fun h ↦ by omega⟩,
    conwaySet_eq_nathansonSet, ha3, ha1, by omega⟩

/-- Adjoining `15 = (k + 1) * m - d` to `conwaySet = nathansonSet 4 1 3` yields a sum-difference
balanced set with `29` sums and `29` differences, showing why Method 2 must start at `A₁` rather
than adjoining only the upper fringe element to `A`. -/
theorem isSumDiffBalanced_conwaySet_union_fifteen :
    #((conwaySet ∪ {15}) + (conwaySet ∪ {15})) = 29 ∧
      #((conwaySet ∪ {15}) - (conwaySet ∪ {15})) = 29 ∧
      IsSumDiffBalanced (conwaySet ∪ {15}) ∧
      ¬ IsMDTS (conwaySet ∪ {15}) := by
  let C := conwaySet ∪ {15}
  have heq_add : C + C = ((Icc (0 : ℤ) 30).erase 1).erase 20 :=
    add_self_eq_Icc_erase₂ (m := 15) (by decide) (by decide) (by decide)
  have hca : #(C + C) = 29 := by
    rw [heq_add, card_erase_of_mem (mem_erase.mpr ⟨by omega, mem_Icc.mpr ⟨by omega, by omega⟩⟩),
      card_erase_of_mem (mem_Icc.mpr ⟨by omega, by omega⟩)]
    have hI : (#(Icc (0 : ℤ) 30) : ℤ) = 31 := by rw [Int.card_Icc_of_le _ _ (by omega)]; norm_num
    omega
  have hsub := sub_self_eq_Icc_erase_sym (S := C) (M := 15) (e := 6) (by omega) (by omega)
    (by omega) (by decide) (by decide) (by decide)
  have hcd : #(C - C) = 29 := by omega
  exact ⟨hca, hcd, isSumDiffBalanced_iff.mpr (hca.trans hcd.symm),
    fun hmdts ↦ by rw [isMDTS_iff, hca, hcd] at hmdts; omega⟩

/-- Strict fringe separation `-d < min(nathansonSet m d k)` and
`max(nathansonSet m d k) < (k + 1) * m - d` under Nathanson's parameter conditions, ensuring that
adjoining `-d` and `(k + 1) * m - d` lies strictly outside the convex hull of `nathansonSet`. -/
theorem nathansonSet_fringe_bounds {m d k : ℤ}
    (hm : 4 ≤ m) (hd₁ : 1 ≤ d) (hd₂ : d ≤ m - 1) (hd_half : 2 * d ≠ m)
    (hk : (2 * d < m → 3 ≤ k) ∧ (m < 2 * d → 4 ≤ k))
    (hne : (nathansonSet m d k).Nonempty := ⟨m, mem_nathansonSet.mpr (Or.inr rfl)⟩) :
    -d < (nathansonSet m d k).min' hne ∧
      (nathansonSet m d k).max' hne < (k + 1) * m - d := by
  have hk3 := three_le_k_of_nathanson hd_half hk
  have hbounds : ∀ x ∈ nathansonSet m d k, -d < x ∧ x < (k + 1) * m - d := by
    intro x hx
    rcases mem_nathansonSet.mp hx with hxS | rfl
    · rcases mem_nathansonSymmSet.mp hxS with hxB | hxL | hxR
      · rw [mem_nathansonB] at hxB; exact ⟨by omega, by nlinarith⟩
      · obtain ⟨j, ⟨_, _⟩, rfl⟩ := mem_nathansonL.mp hxL; exact ⟨by nlinarith, by nlinarith⟩
      · rw [mem_nathansonB, nathansonCenter_def] at hxR
        have hxgt := two_mul_lt_reflectAt_nathansonB hm hd₂ hd_half hk
          (Finset.mem_reflectAt.mpr (mem_nathansonB.mpr hxR))
        exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by nlinarith⟩
  exact ⟨(hbounds _ (min'_mem _ hne)).1, (hbounds _ (max'_mem _ hne)).2⟩

end Papers.arxiv_2509_12829
