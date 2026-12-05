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

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Non-Filling-In Method 3: Period-4 Alternating Sequence

This module formalizes under standard Lean axioms the third non-filling-in construction of an
infinite alternating chain of sum-dominated (MSTD) and difference-dominated (MDTS) integer finsets
from Herrmann, Hill, Phillips, Flores, Miller, and Senger, *Additional Constructions of Sequences
of Alternating Sum and Difference Dominated Sets* (`arXiv:2509.12829v1`).

1. **Period-4 sequence construction and symmetric core**:
   the base MSTD family `methodThreeBase k` (`A_{4k+1}`), its three-piece decomposition into two
   dilated-interval wings modulo `5` and an `11`-element central block, the 1-indexed sequence
   `methodThreeSeq` (`A_n`), the step transitions across all four residues modulo `4` including the
   period-transition identity `A_{4k+5} = A_{4k+4} ∪ {-5k - 29}`, and the punctured sets
   `methodThreeSymm n = (methodThreeSeq n).erase 5` (`B_n = A_n \ {5}`).
2. **Reflection symmetry and MSTD proofs for odd terms (`A_{4k+1}` and `A_{4k+3}`)**:
   reflection symmetry of `B_{4k+1}` and `B_{4k+3}` with respect to `8`, absence of `10` from
   `B_{4k+1} + B_{4k+1}` and `B_{4k+3} + B_{4k+3}`, `A_{4k+1} + A_{4k+1} = insert 10 (B_{4k+1} +
   B_{4k+1})`, `A_{4k+1} - A_{4k+1} = B_{4k+1} - B_{4k+1}` (and likewise for `4k + 3`), yielding
   `#(A + A) = #(A - A) + 1` and `IsMSTD` for all odd-indexed terms.
3. **Exact sumset and difference-set increments and MDTS proofs for even terms (`A_{4k+2}` and
   `A_{4k+4}`)**:
   exact `4`-element sets of new sums and `6`-element sets of new differences when adjoining
   `5k + 36` to `A_{4k+1}` and `5k + 37` to `A_{4k+3}`, establishing `#(A - A) = #(A + A) + 1` and
   `IsMDTS` for all even-indexed terms, together with the `4`-element new-sum sets at the odd
   steps `A_{4k+2} → A_{4k+3}` and `A_{4k+4} → A_{4k+5}`.
4. **Alternating chain, non-filling-in property, extremal bounds, cardinalities, and display
   analysis**:
   `IsAlternatingChain methodThreeSeq`, `IsNonFillingIn methodThreeSeq`, explicit `min'` and
   `max'` bounds across all four residues modulo `4`, `#(methodThreeSeq n) = n + 22`, closed-form
   cardinalities `#(A_n + A_n) = 4n + 94` and `#(A_n - A_n)` for all `n ≥ 1`, and analysis of
   the intermediate display discrepancy for `A_{4k+3}`.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2509_12829`:

* `methodThreeBase`, `methodThreeBase_def`, `mem_methodThreeBase_iff`,
  `methodThreeBase_eq_three_union`, `methodThreeSeq`, `methodThreeSeq_zero`,
  `methodThreeSeq_four_mul_add_one`, `methodThreeSeq_four_mul_add_two`,
  `methodThreeSeq_four_mul_add_three`, `methodThreeSeq_four_mul_add_three_of_two`,
  `methodThreeSeq_four_mul_add_three_explicit`, `methodThreeSeq_four_mul_add_four`,
  `methodThreeSeq_four_mul_add_five`, `methodThreeSymm`, `methodThreeSymm_def`,
  `methodThreeSymm_eq_sdiff`: Method 3 sets and structural decompositions.
* `isSymmetricAt_methodThreeSymm_four_mul_add_one`,
  `isSymmetricAt_methodThreeSymm_four_mul_add_three`,
  `ten_notMem_add_self_methodThreeSymm_four_mul_add_one`,
  `add_self_methodThreeSeq_four_mul_add_one_eq_insert`,
  `card_add_self_methodThreeSeq_four_mul_add_one_eq_symm_add_one`,
  `sub_self_methodThreeSeq_four_mul_add_one_eq_symm`,
  `card_sub_self_methodThreeSeq_four_mul_add_one_eq_symm`,
  `card_add_self_methodThreeSeq_four_mul_add_one`, `isMSTD_methodThreeSeq_four_mul_add_one`,
  `ten_notMem_add_self_methodThreeSymm_four_mul_add_three`,
  `add_self_methodThreeSeq_four_mul_add_three_eq_insert`,
  `card_add_self_methodThreeSeq_four_mul_add_three_eq_symm_add_one`,
  `sub_self_methodThreeSeq_four_mul_add_three_eq_symm`,
  `card_sub_self_methodThreeSeq_four_mul_add_three_eq_symm`,
  `card_add_self_methodThreeSeq_four_mul_add_three`, `isMSTD_methodThreeSeq_four_mul_add_three`:
  reflection symmetry and MSTD proofs for `A_{4k+1}` and `A_{4k+3}`.
* `sdiff_add_self_methodThreeSeq_four_mul_add_two`,
  `card_sdiff_add_self_methodThreeSeq_four_mul_add_two`,
  `sdiff_sub_self_methodThreeSeq_four_mul_add_two`,
  `card_sdiff_sub_self_methodThreeSeq_four_mul_add_two`,
  `card_add_self_methodThreeSeq_four_mul_add_two_eq_add_four`,
  `card_sub_self_methodThreeSeq_four_mul_add_two_eq_add_six`,
  `card_sub_self_methodThreeSeq_four_mul_add_two`, `isMDTS_methodThreeSeq_four_mul_add_two`,
  `sdiff_add_self_methodThreeSeq_four_mul_add_four`,
  `card_sdiff_add_self_methodThreeSeq_four_mul_add_four`,
  `sdiff_sub_self_methodThreeSeq_four_mul_add_four`,
  `card_sdiff_sub_self_methodThreeSeq_four_mul_add_four`,
  `card_add_self_methodThreeSeq_four_mul_add_four_eq_add_four`,
  `card_sub_self_methodThreeSeq_four_mul_add_four_eq_add_six`,
  `card_sub_self_methodThreeSeq_four_mul_add_four`, `isMDTS_methodThreeSeq_four_mul_add_four`:
  exact new sums/differences and MDTS proofs for `A_{4k+2}` and `A_{4k+4}`.
* `methodThree_isAlternatingChain`, `methodThreeSeq_nonempty`,
  `min_max_methodThreeSeq_four_mul_add_one`, `min_max_methodThreeSeq_four_mul_add_two`,
  `min_max_methodThreeSeq_four_mul_add_three`, `min_max_methodThreeSeq_four_mul_add_four`,
  `methodThree_isNonFillingIn`, `card_methodThreeSeq`, `card_methodThreeSeq_succ`,
  `card_methodThreeSeq_mstd_step`, `card_add_self_methodThreeSeq_one`,
  `card_sub_self_methodThreeSeq_one`, `card_add_self_methodThreeSeq`,
  `card_sub_self_methodThreeSeq_two_mul_sub_one`, `card_sub_self_methodThreeSeq_two_mul`,
  `methodThree_line978_display_discrepancy`:
  chain properties, extremal bounds, exact set and sumset/difference-set cardinalities, and
  analysis of the intermediate display formula for `A_{4k+3}`.

## Source correspondence

Corresponds to `AdditionalConstructionsOfAlternatingSequences.tex`,
Subsection 2.3 (`\label{NFI3Section}`, lines 929–1001, 1126–1208, 1233):

* Base construction and `A_{4k+1}` (lines 933–936): `methodThreeBase`,
  `methodThreeBase_eq_three_union`, `methodThreeSeq_four_mul_add_one`.
* Punctured symmetric subset `\label{Bn}` (line 941): `methodThreeSymm`.
* Equations `\label{3.1sums}`, `\label{A_4k+1}` (lines 943–970):
  `isSymmetricAt_methodThreeSymm_four_mul_add_one`,
  `ten_notMem_add_self_methodThreeSymm_four_mul_add_one`,
  `card_add_self_methodThreeSeq_four_mul_add_one_eq_symm_add_one`,
  `card_sub_self_methodThreeSeq_four_mul_add_one_eq_symm`,
  `card_add_self_methodThreeSeq_four_mul_add_one`.
* Display for `A_{4k+3}` and `\label{A_4k+3}` (lines 973–1000):
  `methodThreeSeq_four_mul_add_three`, `methodThreeSeq_four_mul_add_three_explicit`,
  `isSymmetricAt_methodThreeSymm_four_mul_add_three`,
  `ten_notMem_add_self_methodThreeSymm_four_mul_add_three`,
  `card_add_self_methodThreeSeq_four_mul_add_three`.
* Step `A_{4k+2}` (lines 1126–1164): `methodThreeSeq_four_mul_add_two`,
  `sdiff_add_self_methodThreeSeq_four_mul_add_two`,
  `card_sdiff_sub_self_methodThreeSeq_four_mul_add_two`,
  `card_sub_self_methodThreeSeq_four_mul_add_two`.
* Step `A_{4k+4}` (lines 1166–1202): `methodThreeSeq_four_mul_add_four`,
  `sdiff_add_self_methodThreeSeq_four_mul_add_four`,
  `card_sdiff_sub_self_methodThreeSeq_four_mul_add_four`,
  `card_sub_self_methodThreeSeq_four_mul_add_four`.
* Period closure `A_{4k+5}` and cardinalities (lines 1204–1233):
  `methodThreeSeq_four_mul_add_five`, `methodThree_isAlternatingChain`,
  `methodThree_isNonFillingIn`, `min_max_methodThreeSeq_four_mul_add_one`,
  `min_max_methodThreeSeq_four_mul_add_two`, `min_max_methodThreeSeq_four_mul_add_three`,
  `min_max_methodThreeSeq_four_mul_add_four`, `card_methodThreeSeq`, `card_add_self_methodThreeSeq`,
  `card_sub_self_methodThreeSeq_two_mul_sub_one`, `card_sub_self_methodThreeSeq_two_mul`.

## Formalization Notes

* **Subsection 2.3, intermediate display for `A_{4k+3}` (`arXiv:2509.12829v1`, lines 977–978)**:
  In the multi-line display defining `A_{4k+3}`, lines 977–978 write
  `{-5k - 28, -7, 0, 5, 8, 15, 5k + 36} ∪ (5 * [-k - 5, k + 6] + {1, 2}) \ {-9, 6, 7, 17}`
  (omitting `1, 2` from the set difference), whereas the concluding line 979 of the same display
  writes `A_{4k+1} ∪ {-5k - 28, 5k + 36}` (which removes `{-9, 1, 2, 6, 7, 17}`). Line 979 is the
  intended definition used throughout the rest of Subsection 2.3 and Table 2.7
  (`\label{NFM3.1Table}`, `#A_3 = 25`): as recorded in `methodThree_line978_display_discrepancy`,
  retaining `1` and `2` at `k = 0` gives a set of cardinality `27 ≠ 25` whose punctured set
  `B = A \ {5}` satisfies `10 = 2 + 8 ∈ B + B` (contrary to line 985) and which is sum-difference
  balanced (`#(A + A) = #(A - A) = 107`) rather than MSTD. The repaired explicit formula with
  `\ {-9, 1, 2, 6, 7, 17}` is proved in `methodThreeSeq_four_mul_add_three_explicit`.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace Papers.arxiv_2509_12829

/-! ### Construction of `A_{4k+1}`, `A_n`, and `B_n` -/

/-- The base MSTD finset `A_{4k+1}` of Non-Filling-In Method 3:
`({-7, 0, 5, 8, 15} ∪ (5 · [-k - 5, k + 6] + {1, 2})) \ {-9, 1, 2, 6, 7, 17}`. -/
def methodThreeBase (k : ℕ) : Finset ℤ :=
  ({-7, 0, 5, 8, 15} ∪ (dilateSet 5 (Icc (-(k : ℤ) - 5) ((k : ℤ) + 6)) + {1, 2})) \
    {-9, 1, 2, 6, 7, 17}

/-- Definitional unfolding of `methodThreeBase`. -/
theorem methodThreeBase_def (k : ℕ) :
    methodThreeBase k =
      ({-7, 0, 5, 8, 15} ∪ (dilateSet 5 (Icc (-(k : ℤ) - 5) ((k : ℤ) + 6)) + {1, 2})) \
        {-9, 1, 2, 6, 7, 17} := rfl

private lemma mem_dilateSet_five_Icc_add_one_two {a b x : ℤ} :
    x ∈ dilateSet 5 (Icc a b) + ({1, 2} : Finset ℤ) ↔
      5 * a + 1 ≤ x ∧ x ≤ 5 * b + 2 ∧ (x % 5 = 1 ∨ x % 5 = 2) := by
  simp only [mem_add, mem_dilateSet, mem_Icc, mem_insert, mem_singleton]
  constructor
  · rintro ⟨u, ⟨l, ⟨hla, hlb⟩, rfl⟩, d, rfl | rfl, rfl⟩ <;> omega
  · rintro ⟨hlo, hhi, hmod⟩
    refine ⟨5 * (x / 5), ⟨x / 5, ⟨by omega, by omega⟩, rfl⟩, x % 5, ?_, by omega⟩
    omega

/-- Exact modular-interval membership characterization of `methodThreeBase k`. -/
theorem mem_methodThreeBase_iff {k : ℕ} {x : ℤ} :
    x ∈ methodThreeBase k ↔
      (-5 * (k : ℤ) - 24 ≤ x ∧ x ≤ 5 * (k : ℤ) + 32 ∧ (x % 5 = 1 ∨ x % 5 = 2) ∧
        x ≠ -9 ∧ x ≠ 1 ∧ x ≠ 2 ∧ x ≠ 6 ∧ x ≠ 7 ∧ x ≠ 17) ∨
      x = -7 ∨ x = 0 ∨ x = 5 ∨ x = 8 ∨ x = 15 := by
  rw [methodThreeBase_def, mem_sdiff, mem_union, mem_dilateSet_five_Icc_add_one_two]
  simp only [mem_insert, mem_singleton]; omega

/-- Decomposition of `methodThreeBase k` into its negative wing, positive wing, and `11`-element
central core. -/
theorem methodThreeBase_eq_three_union (k : ℕ) :
    methodThreeBase k =
      (dilateSet 5 (Icc (-(k : ℤ) - 5) (-3)) + {1, 2}) ∪
        (dilateSet 5 (Icc 4 ((k : ℤ) + 6)) + {1, 2}) ∪
        {-8, -7, -4, -3, 0, 5, 8, 11, 12, 15, 16} := by
  ext x; rw [mem_methodThreeBase_iff]
  simp only [mem_union, mem_dilateSet_five_Icc_add_one_two, mem_insert, mem_singleton]; omega

/-- The 1-indexed Non-Filling-In Method 3 sequence `A_n` (`n ≥ 1`), with `methodThreeSeq 0 = ∅`
and period-4 step extensions modulo `4`. -/
def methodThreeSeq : ℕ → Finset ℤ
  | 0 => ∅
  | n + 1 =>
    let k := n / 4
    match n % 4 with
    | 0 => methodThreeBase k
    | 1 => methodThreeBase k ∪ {5 * (k : ℤ) + 36}
    | 2 => methodThreeBase k ∪ {-5 * (k : ℤ) - 28, 5 * (k : ℤ) + 36}
    | _ => methodThreeBase k ∪ {-5 * (k : ℤ) - 28, 5 * (k : ℤ) + 36, 5 * (k : ℤ) + 37}

/-- At index `0`, `methodThreeSeq 0 = ∅`. -/
@[simp, grind =]
theorem methodThreeSeq_zero : methodThreeSeq 0 = ∅ := rfl

private lemma methodThreeSeq_succ (n : ℕ) :
    methodThreeSeq (n + 1) =
      let k := n / 4
      match n % 4 with
      | 0 => methodThreeBase k
      | 1 => methodThreeBase k ∪ {5 * (k : ℤ) + 36}
      | 2 => methodThreeBase k ∪ {-5 * (k : ℤ) - 28, 5 * (k : ℤ) + 36}
      | _ => methodThreeBase k ∪ {-5 * (k : ℤ) - 28, 5 * (k : ℤ) + 36, 5 * (k : ℤ) + 37} :=
  rfl

/-- Characterization of `methodThreeSeq (4 * k + 1)` as `methodThreeBase k`. -/
@[simp, grind =]
theorem methodThreeSeq_four_mul_add_one (k : ℕ) :
    methodThreeSeq (4 * k + 1) = methodThreeBase k := by
  rw [methodThreeSeq_succ]; simp [show (4 * k) / 4 = k by omega, show (4 * k) % 4 = 0 by omega]

/-- Step definition `A_{4k+2} = A_{4k+1} ∪ {5k + 36}`. -/
theorem methodThreeSeq_four_mul_add_two (k : ℕ) :
    methodThreeSeq (4 * k + 2) = methodThreeSeq (4 * k + 1) ∪ {5 * (k : ℤ) + 36} := by
  have h2 : 4 * k + 2 = (4 * k + 1) + 1 := by omega
  rw [h2, methodThreeSeq_succ, methodThreeSeq_four_mul_add_one]
  simp [show (4 * k + 1) / 4 = k by omega, show (4 * k + 1) % 4 = 1 by omega]

/-- Definition `A_{4k+3} = A_{4k+1} ∪ {-5k - 28, 5k + 36}`. -/
theorem methodThreeSeq_four_mul_add_three (k : ℕ) :
    methodThreeSeq (4 * k + 3) =
      methodThreeSeq (4 * k + 1) ∪ {-5 * (k : ℤ) - 28, 5 * (k : ℤ) + 36} := by
  have h3 : 4 * k + 3 = (4 * k + 2) + 1 := by omega
  rw [h3, methodThreeSeq_succ, methodThreeSeq_four_mul_add_one]
  simp [show (4 * k + 2) / 4 = k by omega, show (4 * k + 2) % 4 = 2 by omega]

/-- One-element step `A_{4k+3} = A_{4k+2} ∪ {-5k - 28}`. -/
theorem methodThreeSeq_four_mul_add_three_of_two (k : ℕ) :
    methodThreeSeq (4 * k + 3) = methodThreeSeq (4 * k + 2) ∪ {-5 * (k : ℤ) - 28} := by
  rw [methodThreeSeq_four_mul_add_three, methodThreeSeq_four_mul_add_two]
  ext x; simp only [mem_union, mem_insert, mem_singleton]; tauto

/-- Explicit set-difference representation of `A_{4k+3}` excluding `{-9, 1, 2, 6, 7, 17}`. -/
theorem methodThreeSeq_four_mul_add_three_explicit (k : ℕ) :
    methodThreeSeq (4 * k + 3) =
      ({-5 * (k : ℤ) - 28, -7, 0, 5, 8, 15, 5 * (k : ℤ) + 36} ∪
        (dilateSet 5 (Icc (-(k : ℤ) - 5) ((k : ℤ) + 6)) + {1, 2})) \
        {-9, 1, 2, 6, 7, 17} := by
  ext x
  rw [methodThreeSeq_four_mul_add_three, methodThreeSeq_four_mul_add_one, mem_union,
    mem_methodThreeBase_iff, mem_sdiff, mem_union, mem_dilateSet_five_Icc_add_one_two]
  simp only [mem_insert, mem_singleton]; omega

/-- Step definition `A_{4k+4} = A_{4k+3} ∪ {5k + 37}`. -/
theorem methodThreeSeq_four_mul_add_four (k : ℕ) :
    methodThreeSeq (4 * k + 4) = methodThreeSeq (4 * k + 3) ∪ {5 * (k : ℤ) + 37} := by
  have h4 : methodThreeSeq (4 * k + 4) =
      methodThreeBase k ∪ {-5 * (k : ℤ) - 28, 5 * (k : ℤ) + 36, 5 * (k : ℤ) + 37} := by
    rw [show 4 * k + 4 = (4 * k + 3) + 1 by omega, methodThreeSeq_succ]
    simp [show (4 * k + 3) / 4 = k by omega, show (4 * k + 3) % 4 = 3 by omega]
  rw [h4, methodThreeSeq_four_mul_add_three, methodThreeSeq_four_mul_add_one]
  ext x; simp only [mem_union, mem_insert, mem_singleton]; tauto

/-- Period-transition identity `A_{4k+5} = A_{4k+4} ∪ {-5k - 29}` connecting period `k` to period
`k + 1`. -/
theorem methodThreeSeq_four_mul_add_five (k : ℕ) :
    methodThreeSeq (4 * k + 5) = methodThreeSeq (4 * k + 4) ∪ {-5 * (k : ℤ) - 29} := by
  rw [show 4 * k + 5 = 4 * (k + 1) + 1 by omega, methodThreeSeq_four_mul_add_one,
    methodThreeSeq_four_mul_add_four, methodThreeSeq_four_mul_add_three,
    methodThreeSeq_four_mul_add_one]
  ext x
  simp only [mem_union, mem_methodThreeBase_iff, mem_insert, mem_singleton, Nat.cast_add,
    Nat.cast_one]
  omega

/-- The punctured set `B_n = A_n \ {5}` obtained by removing `5` from `methodThreeSeq n`. -/
def methodThreeSymm (n : ℕ) : Finset ℤ := (methodThreeSeq n).erase 5

/-- Definitional unfolding of `methodThreeSymm`. -/
theorem methodThreeSymm_def (n : ℕ) : methodThreeSymm n = (methodThreeSeq n).erase 5 := rfl

/-- Set-difference characterization `methodThreeSymm n = methodThreeSeq n \ {5}`. -/
theorem methodThreeSymm_eq_sdiff (n : ℕ) : methodThreeSymm n = methodThreeSeq n \ {5} := by
  ext x; simp [methodThreeSymm_def, and_comm]

/-! ### Reflection Symmetry and Sum-Dominance of `A_{4k+1}` and `A_{4k+3}` -/

private lemma mem_methodThreeSymm_four_mul_add_one_iff {k : ℕ} {x : ℤ} :
    x ∈ methodThreeSymm (4 * k + 1) ↔
      (-5 * (k : ℤ) - 24 ≤ x ∧ x ≤ 5 * (k : ℤ) + 32 ∧ (x % 5 = 1 ∨ x % 5 = 2) ∧
        x ≠ -9 ∧ x ≠ 1 ∧ x ≠ 2 ∧ x ≠ 6 ∧ x ≠ 7 ∧ x ≠ 17) ∨
      x = -7 ∨ x = 0 ∨ x = 8 ∨ x = 15 := by
  rw [methodThreeSymm_def, mem_erase, methodThreeSeq_four_mul_add_one, mem_methodThreeBase_iff]
  omega

private lemma mem_methodThreeSymm_four_mul_add_three_iff {k : ℕ} {x : ℤ} :
    x ∈ methodThreeSymm (4 * k + 3) ↔
      x ∈ methodThreeSymm (4 * k + 1) ∨ x = -5 * (k : ℤ) - 28 ∨ x = 5 * (k : ℤ) + 36 := by
  rw [methodThreeSymm_def, methodThreeSymm_def, mem_erase, mem_erase,
    methodThreeSeq_four_mul_add_three, mem_union]
  simp only [mem_insert, mem_singleton]
  by_cases hx5 : x = 5
  · simp only [hx5, ne_eq, not_true_eq_false, false_and, false_or, false_iff, not_or]
    exact ⟨by omega, by omega⟩
  · simp [hx5]

/-- `B_{4k+1} = A_{4k+1} \ {5}` is symmetric with respect to `8`. -/
theorem isSymmetricAt_methodThreeSymm_four_mul_add_one (k : ℕ) :
    IsSymmetricAt 8 (methodThreeSymm (4 * k + 1)) := by
  rw [isSymmetricAt_iff_forall_mem]; intro x hx
  rw [mem_methodThreeSymm_four_mul_add_one_iff] at hx ⊢; omega

/-- `B_{4k+3} = A_{4k+3} \ {5}` is symmetric with respect to `8`. -/
theorem isSymmetricAt_methodThreeSymm_four_mul_add_three (k : ℕ) :
    IsSymmetricAt 8 (methodThreeSymm (4 * k + 3)) := by
  rw [isSymmetricAt_iff_forall_mem]; intro x hx
  rw [mem_methodThreeSymm_four_mul_add_three_iff, mem_methodThreeSymm_four_mul_add_one_iff] at hx ⊢
  omega

/-- `10` does not belong to `B_{4k+1} + B_{4k+1}`. -/
theorem ten_notMem_add_self_methodThreeSymm_four_mul_add_one (k : ℕ) :
    (10 : ℤ) ∉ methodThreeSymm (4 * k + 1) + methodThreeSymm (4 * k + 1) := by
  intro h10; obtain ⟨x, hx, y, hy, hxy⟩ := mem_add.mp h10
  rw [mem_methodThreeSymm_four_mul_add_one_iff] at hx hy; omega

/-- `10` does not belong to `B_{4k+3} + B_{4k+3}`. -/
theorem ten_notMem_add_self_methodThreeSymm_four_mul_add_three (k : ℕ) :
    (10 : ℤ) ∉ methodThreeSymm (4 * k + 3) + methodThreeSymm (4 * k + 3) := by
  intro h10; obtain ⟨x, hx, y, hy, hxy⟩ := mem_add.mp h10
  rw [mem_methodThreeSymm_four_mul_add_three_iff, mem_methodThreeSymm_four_mul_add_one_iff] at hx hy
  omega

private lemma add_five_mem_add_self_methodThreeSymm_four_mul_add_one {k : ℕ} {x : ℤ}
    (hx : x ∈ methodThreeSymm (4 * k + 1)) :
    x + 5 ∈ methodThreeSymm (4 * k + 1) + methodThreeSymm (4 * k + 1) := by
  let mb {w : ℤ} := (@mem_methodThreeSymm_four_mul_add_one_iff k w).mpr
  have mk_sum : ∀ u v : ℤ, u ∈ methodThreeSymm (4 * k + 1) →
      v ∈ methodThreeSymm (4 * k + 1) → u + v = x + 5 →
      x + 5 ∈ methodThreeSymm (4 * k + 1) + methodThreeSymm (4 * k + 1) :=
    fun u v hu hv huv ↦ mem_add.mpr ⟨u, hu, v, hv, huv⟩
  rw [mem_methodThreeSymm_four_mul_add_one_iff] at hx
  by_cases hx14 : x = -14
  · exact mk_sum (-24) 15 (mb (by omega)) (mb (by omega)) (by omega)
  by_cases hxn4 : x = -4
  · exact mk_sum (-7) 8 (mb (by omega)) (mb (by omega)) (by omega)
  by_cases hxn3 : x = -3
  · exact mk_sum (-14) 16 (mb (by omega)) (mb (by omega)) (by omega)
  by_cases hx12 : x = 12
  · exact mk_sum (-4) 21 (mb (by omega)) (mb (by omega)) (by omega)
  rcases hx with hmod | rfl | rfl | rfl | rfl
  · by_cases htop : x ≤ 5 * (k : ℤ) + 27
    · exact mk_sum (x + 5) 0 (mb (by omega)) (mb (by omega)) (by omega)
    · exact mk_sum (x - 10) 15 (mb (by omega)) (mb (by omega)) (by omega)
  · exact mk_sum 11 (-13) (mb (by omega)) (mb (by omega)) (by omega)
  · exact mk_sum 8 (-3) (mb (by omega)) (mb (by omega)) (by omega)
  · exact mk_sum 16 (-3) (mb (by omega)) (mb (by omega)) (by omega)
  · exact mk_sum 8 12 (mb (by omega)) (mb (by omega)) (by omega)

private lemma add_five_mem_add_self_methodThreeSymm_four_mul_add_three {k : ℕ} {x : ℤ}
    (hx : x ∈ methodThreeSymm (4 * k + 3)) :
    x + 5 ∈ methodThreeSymm (4 * k + 3) + methodThreeSymm (4 * k + 3) := by
  have hsub : methodThreeSymm (4 * k + 1) ⊆ methodThreeSymm (4 * k + 3) := by
    intro z hz
    exact mem_methodThreeSymm_four_mul_add_three_iff.mpr (Or.inl hz)
  rcases mem_methodThreeSymm_four_mul_add_three_iff.mp hx with hx1 | rfl | rfl
  · exact add_subset_add hsub hsub (add_five_mem_add_self_methodThreeSymm_four_mul_add_one hx1)
  · refine mem_add.mpr ⟨-5 * (k : ℤ) - 23, hsub ?_, 0, hsub ?_, by omega⟩ <;>
      exact mem_methodThreeSymm_four_mul_add_one_iff.mpr (by omega)
  · refine mem_add.mpr ⟨5 * (k : ℤ) + 26, hsub ?_, 15, hsub ?_, by omega⟩ <;>
      exact mem_methodThreeSymm_four_mul_add_one_iff.mpr (by omega)

/-- General helper for symmetric `B = A.erase 5` with `5 ∈ A` and `0 ∈ B`: if `x + 5 ∈ B + B` for
all `x ∈ B` and `IsSymmetricAt 8 B`, then `A + A = insert 10 (B + B)` and `A - A = B - B`. -/
private lemma insert_five_sum_diff_of_isSymmetricAt_eight {A B : Finset ℤ}
    (hB : B = A.erase 5) (h5 : (5 : ℤ) ∈ A) (h0 : (0 : ℤ) ∈ B)
    (hsym : IsSymmetricAt 8 B) (hadd5 : ∀ x ∈ B, x + 5 ∈ B + B) :
    A + A = insert 10 (B + B) ∧ A - A = B - B := by
  have hA : A = insert 5 B := by rw [hB, insert_erase h5]
  constructor
  · apply Subset.antisymm
    · intro z hz
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hz
      rw [hA, mem_insert] at hx hy
      rcases hx with rfl | hxB <;> rcases hy with rfl | hyB
      · exact mem_insert_self 10 (B + B)
      · exact mem_insert_of_mem (by rw [add_comm 5 y]; exact hadd5 y hyB)
      · exact mem_insert_of_mem (hadd5 x hxB)
      · exact mem_insert_of_mem (add_mem_add hxB hyB)
    · intro z hz
      rcases mem_insert.mp hz with rfl | hzB
      · exact mem_add.mpr ⟨5, h5, 5, h5, by omega⟩
      · exact add_subset_add (hB ▸ erase_subset 5 A) (hB ▸ erase_subset 5 A) hzB
  · apply Subset.antisymm
    · intro z hz
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_sub.mp hz
      rw [hA, mem_insert] at hx hy
      have hsub5 : ∀ w ∈ B, 5 - w ∈ B - B := by
        intro w hw
        have hw' : 8 - w ∈ B := hsym.mem_iff.mpr hw
        have hmem : (8 - w) + 5 ∈ (B - B) + ({8} : Finset ℤ) := by
          rw [← hsym.add_self_eq_sub_self_add_singleton]; exact hadd5 (8 - w) hw'
        obtain ⟨d, hd, u, hu, hdu⟩ := mem_add.mp hmem
        rw [mem_singleton] at hu; exact (by omega : d = 5 - w) ▸ hd
      rcases hx with rfl | hxB <;> rcases hy with rfl | hyB
      · simpa using zero_mem_sub_self ⟨0, h0⟩
      · exact hsub5 y hyB
      · rw [← neg_mem_sub_self]; simpa [neg_sub] using hsub5 x hxB
      · exact sub_mem_sub hxB hyB
    · exact sub_subset_sub (hB ▸ erase_subset 5 A) (hB ▸ erase_subset 5 A)

/-- Exact sumset decomposition `A_{4k+1} + A_{4k+1} = insert 10 (B_{4k+1} + B_{4k+1})`. -/
theorem add_self_methodThreeSeq_four_mul_add_one_eq_insert (k : ℕ) :
    methodThreeSeq (4 * k + 1) + methodThreeSeq (4 * k + 1) =
      insert 10 (methodThreeSymm (4 * k + 1) + methodThreeSymm (4 * k + 1)) := by
  refine (insert_five_sum_diff_of_isSymmetricAt_eight (methodThreeSymm_def _) ?_ ?_
    (isSymmetricAt_methodThreeSymm_four_mul_add_one k)
    fun _ hx ↦ add_five_mem_add_self_methodThreeSymm_four_mul_add_one hx).1
  · rw [methodThreeSeq_four_mul_add_one, mem_methodThreeBase_iff]; omega
  · rw [mem_methodThreeSymm_four_mul_add_one_iff]; omega

/-- Adjoining `5` to `B_{4k+1}` increases the sumset cardinality by exactly `1`. -/
theorem card_add_self_methodThreeSeq_four_mul_add_one_eq_symm_add_one (k : ℕ) :
    #(methodThreeSeq (4 * k + 1) + methodThreeSeq (4 * k + 1)) =
      #(methodThreeSymm (4 * k + 1) + methodThreeSymm (4 * k + 1)) + 1 := by
  rw [add_self_methodThreeSeq_four_mul_add_one_eq_insert,
    card_insert_of_notMem (ten_notMem_add_self_methodThreeSymm_four_mul_add_one k)]

/-- Exact difference-set equality `A_{4k+1} - A_{4k+1} = B_{4k+1} - B_{4k+1}`. -/
theorem sub_self_methodThreeSeq_four_mul_add_one_eq_symm (k : ℕ) :
    methodThreeSeq (4 * k + 1) - methodThreeSeq (4 * k + 1) =
      methodThreeSymm (4 * k + 1) - methodThreeSymm (4 * k + 1) := by
  refine (insert_five_sum_diff_of_isSymmetricAt_eight (methodThreeSymm_def _) ?_ ?_
    (isSymmetricAt_methodThreeSymm_four_mul_add_one k)
    fun _ hx ↦ add_five_mem_add_self_methodThreeSymm_four_mul_add_one hx).2
  · rw [methodThreeSeq_four_mul_add_one, mem_methodThreeBase_iff]; omega
  · rw [mem_methodThreeSymm_four_mul_add_one_iff]; omega

/-- Adjoining `5` to `B_{4k+1}` leaves the difference-set cardinality unchanged. -/
theorem card_sub_self_methodThreeSeq_four_mul_add_one_eq_symm (k : ℕ) :
    #(methodThreeSeq (4 * k + 1) - methodThreeSeq (4 * k + 1)) =
      #(methodThreeSymm (4 * k + 1) - methodThreeSymm (4 * k + 1)) := by
  rw [sub_self_methodThreeSeq_four_mul_add_one_eq_symm]

/-- `A_{4k+1}` has exactly one more sum than difference:
`#(A_{4k+1} + A_{4k+1}) = #(A_{4k+1} - A_{4k+1}) + 1`. -/
theorem card_add_self_methodThreeSeq_four_mul_add_one (k : ℕ) :
    #(methodThreeSeq (4 * k + 1) + methodThreeSeq (4 * k + 1)) =
      #(methodThreeSeq (4 * k + 1) - methodThreeSeq (4 * k + 1)) + 1 := by
  rw [card_add_self_methodThreeSeq_four_mul_add_one_eq_symm_add_one,
    card_sub_self_methodThreeSeq_four_mul_add_one_eq_symm,
    (isSymmetricAt_methodThreeSymm_four_mul_add_one k).card_add_self_eq_card_sub_self]

/-- Every set `A_{4k+1}` in Method 3 is MSTD. -/
theorem isMSTD_methodThreeSeq_four_mul_add_one (k : ℕ) :
    IsMSTD (methodThreeSeq (4 * k + 1)) := by
  rw [isMSTD_iff, card_add_self_methodThreeSeq_four_mul_add_one]; omega

/-- Exact sumset decomposition `A_{4k+3} + A_{4k+3} = insert 10 (B_{4k+3} + B_{4k+3})`. -/
theorem add_self_methodThreeSeq_four_mul_add_three_eq_insert (k : ℕ) :
    methodThreeSeq (4 * k + 3) + methodThreeSeq (4 * k + 3) =
      insert 10 (methodThreeSymm (4 * k + 3) + methodThreeSymm (4 * k + 3)) := by
  refine (insert_five_sum_diff_of_isSymmetricAt_eight (methodThreeSymm_def _) ?_ ?_
    (isSymmetricAt_methodThreeSymm_four_mul_add_three k)
    fun _ hx ↦ add_five_mem_add_self_methodThreeSymm_four_mul_add_three hx).1
  · rw [methodThreeSeq_four_mul_add_three, methodThreeSeq_four_mul_add_one, mem_union]
    rw [mem_methodThreeBase_iff]; omega
  · rw [mem_methodThreeSymm_four_mul_add_three_iff, mem_methodThreeSymm_four_mul_add_one_iff]; omega

/-- Adjoining `5` to `B_{4k+3}` increases the sumset cardinality by exactly `1`. -/
theorem card_add_self_methodThreeSeq_four_mul_add_three_eq_symm_add_one (k : ℕ) :
    #(methodThreeSeq (4 * k + 3) + methodThreeSeq (4 * k + 3)) =
      #(methodThreeSymm (4 * k + 3) + methodThreeSymm (4 * k + 3)) + 1 := by
  rw [add_self_methodThreeSeq_four_mul_add_three_eq_insert,
    card_insert_of_notMem (ten_notMem_add_self_methodThreeSymm_four_mul_add_three k)]

/-- Exact difference-set equality `A_{4k+3} - A_{4k+3} = B_{4k+3} - B_{4k+3}`. -/
theorem sub_self_methodThreeSeq_four_mul_add_three_eq_symm (k : ℕ) :
    methodThreeSeq (4 * k + 3) - methodThreeSeq (4 * k + 3) =
      methodThreeSymm (4 * k + 3) - methodThreeSymm (4 * k + 3) := by
  refine (insert_five_sum_diff_of_isSymmetricAt_eight (methodThreeSymm_def _) ?_ ?_
    (isSymmetricAt_methodThreeSymm_four_mul_add_three k)
    fun _ hx ↦ add_five_mem_add_self_methodThreeSymm_four_mul_add_three hx).2
  · rw [methodThreeSeq_four_mul_add_three, methodThreeSeq_four_mul_add_one, mem_union]
    rw [mem_methodThreeBase_iff]; omega
  · rw [mem_methodThreeSymm_four_mul_add_three_iff, mem_methodThreeSymm_four_mul_add_one_iff]; omega

/-- Adjoining `5` to `B_{4k+3}` leaves the difference-set cardinality unchanged. -/
theorem card_sub_self_methodThreeSeq_four_mul_add_three_eq_symm (k : ℕ) :
    #(methodThreeSeq (4 * k + 3) - methodThreeSeq (4 * k + 3)) =
      #(methodThreeSymm (4 * k + 3) - methodThreeSymm (4 * k + 3)) := by
  rw [sub_self_methodThreeSeq_four_mul_add_three_eq_symm]

/-- `A_{4k+3}` has exactly one more sum than difference:
`#(A_{4k+3} + A_{4k+3}) = #(A_{4k+3} - A_{4k+3}) + 1`. -/
theorem card_add_self_methodThreeSeq_four_mul_add_three (k : ℕ) :
    #(methodThreeSeq (4 * k + 3) + methodThreeSeq (4 * k + 3)) =
      #(methodThreeSeq (4 * k + 3) - methodThreeSeq (4 * k + 3)) + 1 := by
  rw [card_add_self_methodThreeSeq_four_mul_add_three_eq_symm_add_one,
    card_sub_self_methodThreeSeq_four_mul_add_three_eq_symm,
    (isSymmetricAt_methodThreeSymm_four_mul_add_three k).card_add_self_eq_card_sub_self]

/-- Every set `A_{4k+3}` in Method 3 is MSTD. -/
theorem isMSTD_methodThreeSeq_four_mul_add_three (k : ℕ) :
    IsMSTD (methodThreeSeq (4 * k + 3)) := by
  rw [isMSTD_iff, card_add_self_methodThreeSeq_four_mul_add_three]; omega

/-! ### Sumset/Difference-Set Increments and Difference-Dominance of `A_{4k+2}` and `A_{4k+4}` -/

private lemma card_four_int {a b c d : ℤ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    #({a, b, c, d} : Finset ℤ) = 4 := by
  rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;>
    simp only [mem_insert, mem_singleton] <;> omega

private lemma card_six_int {a b c d e f : ℤ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (hef : e < f) :
    #({a, b, c, d, e, f} : Finset ℤ) = 6 := by
  rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
    card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;>
    simp only [mem_insert, mem_singleton] <;> omega

private lemma card_add_of_sdiff_eq {S T D : Finset ℤ} (hsub : S ⊆ T) (hsd : T \ S = D) :
    #T = #S + #D := by
  rw [← union_sdiff_of_subset hsub, card_union_of_disjoint disjoint_sdiff_self_right, hsd]

private lemma sdiff_add_singleton_eq {A S : Finset ℤ} {c : ℤ}
    (hstep : ∀ x ∈ A, x + c ∈ A + A ∨ x + c ∈ S)
    (hcc : c + c ∈ S)
    (hmem : ∀ z ∈ S, z ∈ (A ∪ {c}) + (A ∪ {c}))
    (hnot : ∀ z ∈ S, z ∉ A + A) :
    ((A ∪ {c}) + (A ∪ {c})) \ (A + A) = S := by
  apply Subset.antisymm
  · intro z hz
    rcases mem_sdiff.mp hz with ⟨hz2, hz1⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hz2
    simp only [mem_union, mem_singleton] at hx hy
    rcases hx with hxA | hxc <;> rcases hy with hyA | hyc
    · exact False.elim (hz1 (add_mem_add hxA hyA))
    · rw [hyc] at hz1 ⊢; exact (hstep x hxA).resolve_left hz1
    · rw [hxc, add_comm c y] at hz1 ⊢; exact (hstep y hyA).resolve_left hz1
    · rw [hxc, hyc]; exact hcc
  · intro z hz; exact mem_sdiff.mpr ⟨hmem z hz, hnot z hz⟩

private lemma sdiff_sub_singleton_eq {A D : Finset ℤ} {c : ℤ}
    (h0 : (0 : ℤ) ∈ A)
    (hsymD : ∀ z, z ∈ D → -z ∈ D)
    (hpos : ∀ x ∈ A, c - x ∈ A - A ∨ c - x ∈ D)
    (hmem : ∀ z ∈ D, z ∈ (A ∪ {c}) - (A ∪ {c}))
    (hnot : ∀ z ∈ D, z ∉ A - A) :
    ((A ∪ {c}) - (A ∪ {c})) \ (A - A) = D := by
  apply Subset.antisymm
  · intro z hz
    rcases mem_sdiff.mp hz with ⟨hz2, hz1⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_sub.mp hz2
    simp only [mem_union, mem_singleton] at hx hy
    rcases hx with hxA | hxc <;> rcases hy with hyA | hyc
    · exact False.elim (hz1 (sub_mem_sub hxA hyA))
    · rw [hyc] at hz1 ⊢
      have hneg : c - x ∉ A - A := fun h ↦ hz1 (by simpa [neg_sub] using neg_mem_sub_self.mpr h)
      simpa [neg_sub] using hsymD (c - x) ((hpos x hxA).resolve_left hneg)
    · rw [hxc] at hz1 ⊢; exact (hpos y hyA).resolve_left hz1
    · rw [hxc, hyc] at hz1; exfalso; apply hz1; simpa using zero_mem_sub_self ⟨0, h0⟩
  · intro z hz; exact mem_sdiff.mpr ⟨hmem z hz, hnot z hz⟩

private lemma mem_add_union_mem {A : Finset ℤ} {c z : ℤ} (a : ℤ) (ha : a ∈ A) (hz : a + c = z) :
    z ∈ (A ∪ {c}) + (A ∪ {c}) :=
  mem_add.mpr ⟨a, mem_union_left _ ha, c, mem_union_right _ (mem_singleton_self _), hz⟩

private lemma mem_add_union_self {A : Finset ℤ} {c z : ℤ} (hz : c + c = z) :
    z ∈ (A ∪ {c}) + (A ∪ {c}) :=
  mem_add.mpr ⟨c, mem_union_right _ (mem_singleton_self _),
    c, mem_union_right _ (mem_singleton_self _), hz⟩

private lemma sdiff_add_singleton_four {A : Finset ℤ} {c s₁ s₂ s₃ s₄ : ℤ}
    (hstep : ∀ x ∈ A, x + c ∈ A + A ∨ x + c ∈ ({s₁, s₂, s₃, s₄} : Finset ℤ))
    (hcc : c + c ∈ ({s₁, s₂, s₃, s₄} : Finset ℤ))
    (hs₁ : s₁ ∈ (A ∪ {c}) + (A ∪ {c})) (hs₂ : s₂ ∈ (A ∪ {c}) + (A ∪ {c}))
    (hs₃ : s₃ ∈ (A ∪ {c}) + (A ∪ {c})) (hs₄ : s₄ ∈ (A ∪ {c}) + (A ∪ {c}))
    (hnot : ∀ u ∈ A, ∀ v ∈ A, u + v ≠ s₁ ∧ u + v ≠ s₂ ∧ u + v ≠ s₃ ∧ u + v ≠ s₄) :
    ((A ∪ {c}) + (A ∪ {c})) \ (A + A) = {s₁, s₂, s₃, s₄} := by
  refine sdiff_add_singleton_eq hstep hcc (fun z hz ↦ ?_) (fun z hz hz1 ↦ ?_)
  · simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  · obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hz1
    have h := hnot u hu v hv
    simp only [mem_insert, mem_singleton] at hz; omega

private lemma mem_sub_union_pos {A : Finset ℤ} {c z : ℤ} (a : ℤ) (ha : a ∈ A) (hz : c - a = z) :
    z ∈ (A ∪ {c}) - (A ∪ {c}) :=
  mem_sub.mpr ⟨c, mem_union_right _ (mem_singleton_self _), a, mem_union_left _ ha, hz⟩

private lemma mem_sub_union_neg {A : Finset ℤ} {c z : ℤ} (a : ℤ) (ha : a ∈ A) (hz : a - c = z) :
    z ∈ (A ∪ {c}) - (A ∪ {c}) :=
  mem_sub.mpr ⟨a, mem_union_left _ ha, c, mem_union_right _ (mem_singleton_self _), hz⟩

private lemma sdiff_sub_singleton_six {A : Finset ℤ} {c d₁ d₂ d₃ d₄ d₅ d₆ : ℤ}
    (h0 : (0 : ℤ) ∈ A)
    (hsymD : ∀ z, z ∈ ({d₁, d₂, d₃, d₄, d₅, d₆} : Finset ℤ) →
      -z ∈ ({d₁, d₂, d₃, d₄, d₅, d₆} : Finset ℤ))
    (hpos : ∀ x ∈ A, c - x ∈ A - A ∨ c - x ∈ ({d₁, d₂, d₃, d₄, d₅, d₆} : Finset ℤ))
    (hd₁ : d₁ ∈ (A ∪ {c}) - (A ∪ {c})) (hd₂ : d₂ ∈ (A ∪ {c}) - (A ∪ {c}))
    (hd₃ : d₃ ∈ (A ∪ {c}) - (A ∪ {c})) (hd₄ : d₄ ∈ (A ∪ {c}) - (A ∪ {c}))
    (hd₅ : d₅ ∈ (A ∪ {c}) - (A ∪ {c})) (hd₆ : d₆ ∈ (A ∪ {c}) - (A ∪ {c}))
    (hnot : ∀ u ∈ A, ∀ v ∈ A,
      u - v ≠ d₁ ∧ u - v ≠ d₂ ∧ u - v ≠ d₃ ∧ u - v ≠ d₄ ∧ u - v ≠ d₅ ∧ u - v ≠ d₆) :
    ((A ∪ {c}) - (A ∪ {c})) \ (A - A) = {d₁, d₂, d₃, d₄, d₅, d₆} := by
  refine sdiff_sub_singleton_eq h0 hsymD hpos (fun z hz ↦ ?_) (fun z hz hz1 ↦ ?_)
  · simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · obtain ⟨u, hu, v, hv, rfl⟩ := mem_sub.mp hz1
    have h := hnot u hu v hv
    simp only [mem_insert, mem_singleton] at hz; omega

private lemma mem_add_of_eq {A S : Finset ℤ} {z : ℤ} (u v : ℤ) (hu : u ∈ A) (hv : v ∈ A)
    (h : u + v = z) : z ∈ A + A ∨ z ∈ S :=
  Or.inl (mem_add.mpr ⟨u, hu, v, hv, h⟩)

private lemma mem_sub_of_eq {A D : Finset ℤ} {z : ℤ} (u v : ℤ) (hu : u ∈ A) (hv : v ∈ A)
    (h : u - v = z) : z ∈ A - A ∨ z ∈ D :=
  Or.inl (mem_sub.mpr ⟨u, hu, v, hv, h⟩)

private lemma mem_methodThreeBase_add_five_cases {k : ℕ} {x : ℤ} (hx : x ∈ methodThreeBase k) :
    (x ≤ 5 * (k : ℤ) + 27 ∧ x + 5 ∈ methodThreeBase k) ∨
      x = 5 * (k : ℤ) + 31 ∨ x = 5 * (k : ℤ) + 32 ∨
      x = -14 ∨ x = -7 ∨ x = -4 ∨ x = -3 ∨ x = 5 ∨ x = 8 ∨ x = 12 ∨ x = 15 := by
  rw [mem_methodThreeBase_iff] at hx ⊢; omega

private lemma mem_methodThreeBase_sub_five_cases {k : ℕ} {x : ℤ} (hx : x ∈ methodThreeBase k) :
    (-5 * (k : ℤ) - 19 ≤ x ∧ x - 5 ∈ methodThreeBase k) ∨
      x = -5 * (k : ℤ) - 24 ∨ x = -5 * (k : ℤ) - 23 ∨
      x = -7 ∨ x = -4 ∨ x = 0 ∨ x = 8 ∨ x = 11 ∨ x = 12 ∨ x = 15 ∨ x = 22 := by
  rw [mem_methodThreeBase_iff] at hx ⊢; omega

/-- Exact 4-element set of new sums added in passing from `A_{4k+1}` to `A_{4k+2}`. -/
theorem sdiff_add_self_methodThreeSeq_four_mul_add_two (k : ℕ) :
    (methodThreeSeq (4 * k + 2) + methodThreeSeq (4 * k + 2)) \
        (methodThreeSeq (4 * k + 1) + methodThreeSeq (4 * k + 1)) =
      {5 * (k : ℤ) + 51, 10 * (k : ℤ) + 67, 10 * (k : ℤ) + 68, 10 * (k : ℤ) + 72} := by
  rw [methodThreeSeq_four_mul_add_two, methodThreeSeq_four_mul_add_one]
  have m := @mem_methodThreeBase_iff k
  let mb {w : ℤ} := (@mem_methodThreeBase_iff k w).mpr
  refine sdiff_add_singleton_four ?_ (by simp only [mem_insert, mem_singleton]; omega)
    (mem_add_union_mem 15 (mb (by omega)) (by omega))
    (mem_add_union_mem (5 * k + 31) (mb (by omega)) (by omega))
    (mem_add_union_mem (5 * k + 32) (mb (by omega)) (by omega))
    (mem_add_union_self (by omega)) (fun u hu v hv ↦ by rw [m] at hu hv; omega)
  intro x hx
  rcases mem_methodThreeBase_add_five_cases hx with
    ⟨_, hx5⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mem_add_of_eq (x + 5) (5 * k + 31) hx5 (mb (by omega)) (by omega)
  · right; simp only [mem_insert, mem_singleton]; omega
  · right; simp only [mem_insert, mem_singleton]; omega
  · exact mem_add_of_eq (-4) (5 * k + 26) (mb (by omega)) (mb (by omega)) (by omega)
  · exact mem_add_of_eq (-3) (5 * k + 32) (mb (by omega)) (mb (by omega)) (by omega)
  · exact mem_add_of_eq 11 (5 * k + 21) (mb (by omega)) (mb (by omega)) (by omega)
  · exact mem_add_of_eq 12 (5 * k + 21) (mb (by omega)) (mb (by omega)) (by omega)
  · exact mem_add_of_eq 15 (5 * k + 26) (mb (by omega)) (mb (by omega)) (by omega)
  · exact mem_add_of_eq 12 (5 * k + 32) (mb (by omega)) (mb (by omega)) (by omega)
  · exact mem_add_of_eq 22 (5 * k + 26) (mb (by omega)) (mb (by omega)) (by omega)
  · right; simp only [mem_insert, mem_singleton]; omega

/-- Passing from `A_{4k+1}` to `A_{4k+2}` adds exactly `4` new sums. -/
theorem card_sdiff_add_self_methodThreeSeq_four_mul_add_two (k : ℕ) :
    #((methodThreeSeq (4 * k + 2) + methodThreeSeq (4 * k + 2)) \
      (methodThreeSeq (4 * k + 1) + methodThreeSeq (4 * k + 1))) = 4 := by
  rw [sdiff_add_self_methodThreeSeq_four_mul_add_two]
  exact card_four_int (by omega) (by omega) (by omega)

/-- Exact 6-element set of new differences `±{5k + 43, 10k + 59, 10k + 60}` added in passing from
`A_{4k+1}` to `A_{4k+2}`. -/
theorem sdiff_sub_self_methodThreeSeq_four_mul_add_two (k : ℕ) :
    (methodThreeSeq (4 * k + 2) - methodThreeSeq (4 * k + 2)) \
        (methodThreeSeq (4 * k + 1) - methodThreeSeq (4 * k + 1)) =
      {-10 * (k : ℤ) - 60, -10 * (k : ℤ) - 59, -5 * (k : ℤ) - 43,
        5 * (k : ℤ) + 43, 10 * (k : ℤ) + 59, 10 * (k : ℤ) + 60} := by
  rw [methodThreeSeq_four_mul_add_two, methodThreeSeq_four_mul_add_one]
  have m := @mem_methodThreeBase_iff k
  let mb {w : ℤ} := (@mem_methodThreeBase_iff k w).mpr
  refine sdiff_sub_singleton_six (mb (by omega))
    (fun z hz ↦ by simp only [mem_insert, mem_singleton] at hz ⊢; omega) ?_
    (mem_sub_union_neg (-5 * k - 24) (mb (by omega)) (by omega))
    (mem_sub_union_neg (-5 * k - 23) (mb (by omega)) (by omega))
    (mem_sub_union_neg (-7) (mb (by omega)) (by omega))
    (mem_sub_union_pos (-7) (mb (by omega)) (by omega))
    (mem_sub_union_pos (-5 * k - 23) (mb (by omega)) (by omega))
    (mem_sub_union_pos (-5 * k - 24) (mb (by omega)) (by omega))
    (fun u hu v hv ↦ by rw [m] at hu hv; omega)
  intro x hx
  rcases mem_methodThreeBase_sub_five_cases hx with
    ⟨_, hx5⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mem_sub_of_eq (5 * k + 31) (x - 5) (mb (by omega)) hx5 (by omega)
  · right; simp only [mem_insert, mem_singleton]; omega
  · right; simp only [mem_insert, mem_singleton]; omega
  · right; simp only [mem_insert, mem_singleton]; omega
  · exact mem_sub_of_eq (5 * k + 26) (-14) (mb (by omega)) (mb (by omega)) (by omega)
  · exact mem_sub_of_eq (5 * k + 32) (-4) (mb (by omega)) (mb (by omega)) (by omega)
  · exact mem_sub_of_eq (5 * k + 21) (-7) (mb (by omega)) (mb (by omega)) (by omega)
  · exact mem_sub_of_eq (5 * k + 21) (-4) (mb (by omega)) (mb (by omega)) (by omega)
  · exact mem_sub_of_eq (5 * k + 21) (-3) (mb (by omega)) (mb (by omega)) (by omega)
  · exact mem_sub_of_eq (5 * k + 21) 0 (mb (by omega)) (mb (by omega)) (by omega)
  · exact mem_sub_of_eq (5 * k + 26) 12 (mb (by omega)) (mb (by omega)) (by omega)

/-- Passing from `A_{4k+1}` to `A_{4k+2}` adds exactly `6` new differences. -/
theorem card_sdiff_sub_self_methodThreeSeq_four_mul_add_two (k : ℕ) :
    #((methodThreeSeq (4 * k + 2) - methodThreeSeq (4 * k + 2)) \
      (methodThreeSeq (4 * k + 1) - methodThreeSeq (4 * k + 1))) = 6 := by
  rw [sdiff_sub_self_methodThreeSeq_four_mul_add_two]
  exact card_six_int (by omega) (by omega) (by omega) (by omega) (by omega)

/-- `A_{4k+2}` has exactly `4` more sums than `A_{4k+1}`. -/
theorem card_add_self_methodThreeSeq_four_mul_add_two_eq_add_four (k : ℕ) :
    #(methodThreeSeq (4 * k + 2) + methodThreeSeq (4 * k + 2)) =
      #(methodThreeSeq (4 * k + 1) + methodThreeSeq (4 * k + 1)) + 4 := by
  have hsub : methodThreeSeq (4 * k + 1) ⊆ methodThreeSeq (4 * k + 2) := by
    rw [methodThreeSeq_four_mul_add_two]; exact subset_union_left
  rw [card_add_of_sdiff_eq (add_subset_add hsub hsub)
      (sdiff_add_self_methodThreeSeq_four_mul_add_two k),
    card_four_int (by omega) (by omega) (by omega)]

/-- `A_{4k+2}` has exactly `6` more differences than `A_{4k+1}`. -/
theorem card_sub_self_methodThreeSeq_four_mul_add_two_eq_add_six (k : ℕ) :
    #(methodThreeSeq (4 * k + 2) - methodThreeSeq (4 * k + 2)) =
      #(methodThreeSeq (4 * k + 1) - methodThreeSeq (4 * k + 1)) + 6 := by
  have hsub : methodThreeSeq (4 * k + 1) ⊆ methodThreeSeq (4 * k + 2) := by
    rw [methodThreeSeq_four_mul_add_two]; exact subset_union_left
  rw [card_add_of_sdiff_eq (sub_subset_sub hsub hsub)
      (sdiff_sub_self_methodThreeSeq_four_mul_add_two k),
    card_six_int (by omega) (by omega) (by omega) (by omega) (by omega)]

/-- `A_{4k+2}` has exactly one more difference than sum:
`#(A_{4k+2} - A_{4k+2}) = #(A_{4k+2} + A_{4k+2}) + 1`. -/
theorem card_sub_self_methodThreeSeq_four_mul_add_two (k : ℕ) :
    #(methodThreeSeq (4 * k + 2) - methodThreeSeq (4 * k + 2)) =
      #(methodThreeSeq (4 * k + 2) + methodThreeSeq (4 * k + 2)) + 1 := by
  rw [card_sub_self_methodThreeSeq_four_mul_add_two_eq_add_six,
    card_add_self_methodThreeSeq_four_mul_add_two_eq_add_four,
    card_add_self_methodThreeSeq_four_mul_add_one]

/-- Every set `A_{4k+2}` in Method 3 is MDTS. -/
theorem isMDTS_methodThreeSeq_four_mul_add_two (k : ℕ) :
    IsMDTS (methodThreeSeq (4 * k + 2)) := by
  rw [isMDTS_iff, card_sub_self_methodThreeSeq_four_mul_add_two]; omega

private lemma mem_methodThreeSeq_four_mul_add_three_iff {k : ℕ} {z : ℤ} :
    z ∈ methodThreeSeq (4 * k + 3) ↔
      ((-5 * (k : ℤ) - 24 ≤ z ∧ z ≤ 5 * (k : ℤ) + 32 ∧ (z % 5 = 1 ∨ z % 5 = 2) ∧
        z ≠ -9 ∧ z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 6 ∧ z ≠ 7 ∧ z ≠ 17) ∨
        z = -7 ∨ z = 0 ∨ z = 5 ∨ z = 8 ∨ z = 15) ∨
      z = -5 * (k : ℤ) - 28 ∨ z = 5 * (k : ℤ) + 36 := by
  rw [methodThreeSeq_four_mul_add_three, methodThreeSeq_four_mul_add_one, mem_union,
    mem_methodThreeBase_iff]
  simp only [mem_insert, mem_singleton]

/-- Exact 4-element set of new sums added in passing from `A_{4k+3}` to `A_{4k+4}`. -/
theorem sdiff_add_self_methodThreeSeq_four_mul_add_four (k : ℕ) :
    (methodThreeSeq (4 * k + 4) + methodThreeSeq (4 * k + 4)) \
        (methodThreeSeq (4 * k + 3) + methodThreeSeq (4 * k + 3)) =
      {5 * (k : ℤ) + 45, 10 * (k : ℤ) + 69, 10 * (k : ℤ) + 73, 10 * (k : ℤ) + 74} := by
  rw [methodThreeSeq_four_mul_add_four]
  have m := @mem_methodThreeSeq_four_mul_add_three_iff k
  let mb {w : ℤ} := (@mem_methodThreeSeq_four_mul_add_three_iff k w).mpr
  have hsub : methodThreeBase k ⊆ methodThreeSeq (4 * k + 3) := by
    rw [methodThreeSeq_four_mul_add_three, methodThreeSeq_four_mul_add_one]
    exact subset_union_left
  refine sdiff_add_singleton_four ?_ (by simp only [mem_insert, mem_singleton]; omega)
    (mem_add_union_mem 8 (mb (by omega)) (by omega))
    (mem_add_union_mem (5 * k + 32) (mb (by omega)) (by omega))
    (mem_add_union_mem (5 * k + 36) (mb (by omega)) (by omega))
    (mem_add_union_self (by omega)) (fun u hu v hv ↦ by rw [m] at hu hv; omega)
  intro x hx
  rw [methodThreeSeq_four_mul_add_three, methodThreeSeq_four_mul_add_one, mem_union, mem_insert,
    mem_singleton] at hx
  rcases hx with hxB | rfl | rfl
  · rcases mem_methodThreeBase_add_five_cases hxB with
      ⟨_, hx5⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact mem_add_of_eq (x + 5) (5 * k + 32) (hsub hx5) (mb (by omega)) (by omega)
    · exact mem_add_of_eq (5 * k + 32) (5 * k + 36) (mb (by omega)) (mb (by omega)) (by omega)
    · right; simp only [mem_insert, mem_singleton]; omega
    · exact mem_add_of_eq (-4) (5 * k + 27) (mb (by omega)) (mb (by omega)) (by omega)
    · exact mem_add_of_eq 8 (5 * k + 22) (mb (by omega)) (mb (by omega)) (by omega)
    · exact mem_add_of_eq 11 (5 * k + 22) (mb (by omega)) (mb (by omega)) (by omega)
    · exact mem_add_of_eq 12 (5 * k + 22) (mb (by omega)) (mb (by omega)) (by omega)
    · exact mem_add_of_eq 15 (5 * k + 27) (mb (by omega)) (mb (by omega)) (by omega)
    · right; simp only [mem_insert, mem_singleton]; omega
    · exact mem_add_of_eq 22 (5 * k + 27) (mb (by omega)) (mb (by omega)) (by omega)
    · exact mem_add_of_eq 16 (5 * k + 36) (mb (by omega)) (mb (by omega)) (by omega)
  · exact mem_add_of_eq (-7) 16 (mb (by omega)) (mb (by omega)) (by omega)
  · right; simp only [mem_insert, mem_singleton]; omega

/-- Passing from `A_{4k+3}` to `A_{4k+4}` adds exactly `4` new sums. -/
theorem card_sdiff_add_self_methodThreeSeq_four_mul_add_four (k : ℕ) :
    #((methodThreeSeq (4 * k + 4) + methodThreeSeq (4 * k + 4)) \
      (methodThreeSeq (4 * k + 3) + methodThreeSeq (4 * k + 3))) = 4 := by
  rw [sdiff_add_self_methodThreeSeq_four_mul_add_four]
  exact card_four_int (by omega) (by omega) (by omega)

/-- Exact 6-element set of new differences `±{5k + 37, 10k + 61, 10k + 65}` added in passing from
`A_{4k+3}` to `A_{4k+4}`. -/
theorem sdiff_sub_self_methodThreeSeq_four_mul_add_four (k : ℕ) :
    (methodThreeSeq (4 * k + 4) - methodThreeSeq (4 * k + 4)) \
        (methodThreeSeq (4 * k + 3) - methodThreeSeq (4 * k + 3)) =
      {-10 * (k : ℤ) - 65, -10 * (k : ℤ) - 61, -5 * (k : ℤ) - 37,
        5 * (k : ℤ) + 37, 10 * (k : ℤ) + 61, 10 * (k : ℤ) + 65} := by
  rw [methodThreeSeq_four_mul_add_four]
  have m := @mem_methodThreeSeq_four_mul_add_three_iff k
  let mb {w : ℤ} := (@mem_methodThreeSeq_four_mul_add_three_iff k w).mpr
  have hsub : methodThreeBase k ⊆ methodThreeSeq (4 * k + 3) := by
    rw [methodThreeSeq_four_mul_add_three, methodThreeSeq_four_mul_add_one]
    exact subset_union_left
  refine sdiff_sub_singleton_six (mb (by omega))
    (fun z hz ↦ by simp only [mem_insert, mem_singleton] at hz ⊢; omega) ?_
    (mem_sub_union_neg (-5 * k - 28) (mb (by omega)) (by omega))
    (mem_sub_union_neg (-5 * k - 24) (mb (by omega)) (by omega))
    (mem_sub_union_neg 0 (mb (by omega)) (by omega))
    (mem_sub_union_pos 0 (mb (by omega)) (by omega))
    (mem_sub_union_pos (-5 * k - 24) (mb (by omega)) (by omega))
    (mem_sub_union_pos (-5 * k - 28) (mb (by omega)) (by omega))
    (fun u hu v hv ↦ by rw [m] at hu hv; omega)
  intro x hx
  rw [methodThreeSeq_four_mul_add_three, methodThreeSeq_four_mul_add_one, mem_union, mem_insert,
    mem_singleton] at hx
  rcases hx with hxB | rfl | rfl
  · rcases mem_methodThreeBase_sub_five_cases hxB with
      ⟨_, hx5⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact mem_sub_of_eq (5 * k + 32) (x - 5) (mb (by omega)) (hsub hx5) (by omega)
    · right; simp only [mem_insert, mem_singleton]; omega
    · exact mem_sub_of_eq (5 * k + 36) (-5 * k - 24) (mb (by omega)) (mb (by omega)) (by omega)
    · exact mem_sub_of_eq (5 * k + 36) (-8) (mb (by omega)) (mb (by omega)) (by omega)
    · exact mem_sub_of_eq (5 * k + 27) (-14) (mb (by omega)) (mb (by omega)) (by omega)
    · right; simp only [mem_insert, mem_singleton]; omega
    · exact mem_sub_of_eq (5 * k + 22) (-7) (mb (by omega)) (mb (by omega)) (by omega)
    · exact mem_sub_of_eq (5 * k + 22) (-4) (mb (by omega)) (mb (by omega)) (by omega)
    · exact mem_sub_of_eq (5 * k + 22) (-3) (mb (by omega)) (mb (by omega)) (by omega)
    · exact mem_sub_of_eq (5 * k + 22) 0 (mb (by omega)) (mb (by omega)) (by omega)
    · exact mem_sub_of_eq (5 * k + 27) 12 (mb (by omega)) (mb (by omega)) (by omega)
  · right; simp only [mem_insert, mem_singleton]; omega
  · exact mem_sub_of_eq 16 15 (mb (by omega)) (mb (by omega)) (by omega)

/-- Passing from `A_{4k+3}` to `A_{4k+4}` adds exactly `6` new differences. -/
theorem card_sdiff_sub_self_methodThreeSeq_four_mul_add_four (k : ℕ) :
    #((methodThreeSeq (4 * k + 4) - methodThreeSeq (4 * k + 4)) \
      (methodThreeSeq (4 * k + 3) - methodThreeSeq (4 * k + 3))) = 6 := by
  rw [sdiff_sub_self_methodThreeSeq_four_mul_add_four]
  exact card_six_int (by omega) (by omega) (by omega) (by omega) (by omega)

/-- `A_{4k+4}` has exactly `4` more sums than `A_{4k+3}`. -/
theorem card_add_self_methodThreeSeq_four_mul_add_four_eq_add_four (k : ℕ) :
    #(methodThreeSeq (4 * k + 4) + methodThreeSeq (4 * k + 4)) =
      #(methodThreeSeq (4 * k + 3) + methodThreeSeq (4 * k + 3)) + 4 := by
  have hsub : methodThreeSeq (4 * k + 3) ⊆ methodThreeSeq (4 * k + 4) := by
    rw [methodThreeSeq_four_mul_add_four]; exact subset_union_left
  rw [card_add_of_sdiff_eq (add_subset_add hsub hsub)
      (sdiff_add_self_methodThreeSeq_four_mul_add_four k),
    card_four_int (by omega) (by omega) (by omega)]

/-- `A_{4k+4}` has exactly `6` more differences than `A_{4k+3}`. -/
theorem card_sub_self_methodThreeSeq_four_mul_add_four_eq_add_six (k : ℕ) :
    #(methodThreeSeq (4 * k + 4) - methodThreeSeq (4 * k + 4)) =
      #(methodThreeSeq (4 * k + 3) - methodThreeSeq (4 * k + 3)) + 6 := by
  have hsub : methodThreeSeq (4 * k + 3) ⊆ methodThreeSeq (4 * k + 4) := by
    rw [methodThreeSeq_four_mul_add_four]; exact subset_union_left
  rw [card_add_of_sdiff_eq (sub_subset_sub hsub hsub)
      (sdiff_sub_self_methodThreeSeq_four_mul_add_four k),
    card_six_int (by omega) (by omega) (by omega) (by omega) (by omega)]

/-- `A_{4k+4}` has exactly one more difference than sum:
`#(A_{4k+4} - A_{4k+4}) = #(A_{4k+4} + A_{4k+4}) + 1`. -/
theorem card_sub_self_methodThreeSeq_four_mul_add_four (k : ℕ) :
    #(methodThreeSeq (4 * k + 4) - methodThreeSeq (4 * k + 4)) =
      #(methodThreeSeq (4 * k + 4) + methodThreeSeq (4 * k + 4)) + 1 := by
  rw [card_sub_self_methodThreeSeq_four_mul_add_four_eq_add_six,
    card_add_self_methodThreeSeq_four_mul_add_four_eq_add_four,
    card_add_self_methodThreeSeq_four_mul_add_three]

/-- Every set `A_{4k+4}` in Method 3 is MDTS. -/
theorem isMDTS_methodThreeSeq_four_mul_add_four (k : ℕ) :
    IsMDTS (methodThreeSeq (4 * k + 4)) := by
  rw [isMDTS_iff, card_sub_self_methodThreeSeq_four_mul_add_four]; omega

private lemma mem_methodThreeSeq_four_mul_add_two_iff {k : ℕ} {z : ℤ} :
    z ∈ methodThreeSeq (4 * k + 2) ↔
      ((-5 * (k : ℤ) - 24 ≤ z ∧ z ≤ 5 * (k : ℤ) + 32 ∧ (z % 5 = 1 ∨ z % 5 = 2) ∧
        z ≠ -9 ∧ z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 6 ∧ z ≠ 7 ∧ z ≠ 17) ∨
        z = -7 ∨ z = 0 ∨ z = 5 ∨ z = 8 ∨ z = 15) ∨
      z = 5 * (k : ℤ) + 36 := by
  rw [methodThreeSeq_four_mul_add_two, methodThreeSeq_four_mul_add_one, mem_union,
    mem_methodThreeBase_iff, mem_singleton]

private lemma mem_methodThreeSeq_four_mul_add_four_iff {k : ℕ} {z : ℤ} :
    z ∈ methodThreeSeq (4 * k + 4) ↔
      (((-5 * (k : ℤ) - 24 ≤ z ∧ z ≤ 5 * (k : ℤ) + 32 ∧ (z % 5 = 1 ∨ z % 5 = 2) ∧
        z ≠ -9 ∧ z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 6 ∧ z ≠ 7 ∧ z ≠ 17) ∨
        z = -7 ∨ z = 0 ∨ z = 5 ∨ z = 8 ∨ z = 15) ∨
        z = -5 * (k : ℤ) - 28 ∨ z = 5 * (k : ℤ) + 36) ∨
      z = 5 * (k : ℤ) + 37 := by
  rw [methodThreeSeq_four_mul_add_four, mem_union, mem_methodThreeSeq_four_mul_add_three_iff,
    mem_singleton]

private lemma card_add_self_methodThreeSeq_four_mul_add_three_eq_add_four (k : ℕ) :
    #(methodThreeSeq (4 * k + 3) + methodThreeSeq (4 * k + 3)) =
      #(methodThreeSeq (4 * k + 2) + methodThreeSeq (4 * k + 2)) + 4 := by
  have hsub : methodThreeSeq (4 * k + 2) ⊆ methodThreeSeq (4 * k + 3) := by
    rw [methodThreeSeq_four_mul_add_three_of_two]; exact subset_union_left
  have hsubB : methodThreeBase k ⊆ methodThreeSeq (4 * k + 2) := by
    rw [methodThreeSeq_four_mul_add_two, methodThreeSeq_four_mul_add_one]
    exact subset_union_left
  have m := @mem_methodThreeSeq_four_mul_add_two_iff k
  let mb {w : ℤ} := (@mem_methodThreeSeq_four_mul_add_two_iff k w).mpr
  have hsd : (methodThreeSeq (4 * k + 3) + methodThreeSeq (4 * k + 3)) \
      (methodThreeSeq (4 * k + 2) + methodThreeSeq (4 * k + 2)) =
      {-10 * (k : ℤ) - 56, -10 * (k : ℤ) - 52, -10 * (k : ℤ) - 51, -5 * (k : ℤ) - 35} := by
    rw [methodThreeSeq_four_mul_add_three_of_two]
    refine sdiff_add_singleton_four ?_ (by simp only [mem_insert, mem_singleton]; omega)
      (mem_add_union_self (by omega))
      (mem_add_union_mem (-5 * k - 24) (mb (by omega)) (by omega))
      (mem_add_union_mem (-5 * k - 23) (mb (by omega)) (by omega))
      (mem_add_union_mem (-7) (mb (by omega)) (by omega))
      (fun u hu v hv ↦ by rw [m] at hu hv; omega)
    intro x hx
    rw [methodThreeSeq_four_mul_add_two, methodThreeSeq_four_mul_add_one, mem_union,
      mem_singleton] at hx
    rcases hx with hxB | rfl
    · rcases mem_methodThreeBase_sub_five_cases hxB with
        ⟨_, hx5⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact mem_add_of_eq (x - 5) (-5 * k - 23) (hsubB hx5) (mb (by omega)) (by omega)
      · right; simp only [mem_insert, mem_singleton]; omega
      · right; simp only [mem_insert, mem_singleton]; omega
      · right; simp only [mem_insert, mem_singleton]; omega
      · exact mem_add_of_eq (-5 * k - 18) (-14) (mb (by omega)) (mb (by omega)) (by omega)
      · exact mem_add_of_eq (-5 * k - 24) (-4) (mb (by omega)) (mb (by omega)) (by omega)
      · exact mem_add_of_eq (-5 * k - 13) (-7) (mb (by omega)) (mb (by omega)) (by omega)
      · exact mem_add_of_eq (-5 * k - 13) (-4) (mb (by omega)) (mb (by omega)) (by omega)
      · exact mem_add_of_eq (-5 * k - 13) (-3) (mb (by omega)) (mb (by omega)) (by omega)
      · exact mem_add_of_eq (-5 * k - 24) 11 (mb (by omega)) (mb (by omega)) (by omega)
      · exact mem_add_of_eq (-5 * k - 18) 12 (mb (by omega)) (mb (by omega)) (by omega)
    · exact mem_add_of_eq 0 8 (mb (by omega)) (mb (by omega)) (by omega)
  rw [card_add_of_sdiff_eq (add_subset_add hsub hsub) hsd,
    card_four_int (by omega) (by omega) (by omega)]

private lemma card_add_self_methodThreeSeq_four_mul_add_five_eq_add_four (k : ℕ) :
    #(methodThreeSeq (4 * k + 5) + methodThreeSeq (4 * k + 5)) =
      #(methodThreeSeq (4 * k + 4) + methodThreeSeq (4 * k + 4)) + 4 := by
  have hsub : methodThreeSeq (4 * k + 4) ⊆ methodThreeSeq (4 * k + 5) := by
    rw [methodThreeSeq_four_mul_add_five]; exact subset_union_left
  have hsubB : methodThreeBase k ⊆ methodThreeSeq (4 * k + 4) := by
    rw [methodThreeSeq_four_mul_add_four, methodThreeSeq_four_mul_add_three,
      methodThreeSeq_four_mul_add_one]
    exact subset_union_left.trans subset_union_left
  have m := @mem_methodThreeSeq_four_mul_add_four_iff k
  let mb {w : ℤ} := (@mem_methodThreeSeq_four_mul_add_four_iff k w).mpr
  have hsd : (methodThreeSeq (4 * k + 5) + methodThreeSeq (4 * k + 5)) \
      (methodThreeSeq (4 * k + 4) + methodThreeSeq (4 * k + 4)) =
      {-10 * (k : ℤ) - 58, -10 * (k : ℤ) - 57, -10 * (k : ℤ) - 53, -5 * (k : ℤ) - 29} := by
    rw [methodThreeSeq_four_mul_add_five]
    refine sdiff_add_singleton_four ?_ (by simp only [mem_insert, mem_singleton]; omega)
      (mem_add_union_self (by omega))
      (mem_add_union_mem (-5 * k - 28) (mb (by omega)) (by omega))
      (mem_add_union_mem (-5 * k - 24) (mb (by omega)) (by omega))
      (mem_add_union_mem 0 (mb (by omega)) (by omega))
      (fun u hu v hv ↦ by rw [m] at hu hv; omega)
    intro x hx
    rw [methodThreeSeq_four_mul_add_four, methodThreeSeq_four_mul_add_three,
      methodThreeSeq_four_mul_add_one] at hx
    simp only [mem_union, mem_insert, mem_singleton] at hx
    rcases hx with (hxB | rfl | rfl) | rfl
    · rcases mem_methodThreeBase_sub_five_cases hxB with
        ⟨_, hx5⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact mem_add_of_eq (x - 5) (-5 * k - 24) (hsubB hx5) (mb (by omega)) (by omega)
      · right; simp only [mem_insert, mem_singleton]; omega
      · exact mem_add_of_eq (-5 * k - 28) (-5 * k - 24) (mb (by omega)) (mb (by omega)) (by omega)
      · exact mem_add_of_eq (-5 * k - 28) (-8) (mb (by omega)) (mb (by omega)) (by omega)
      · exact mem_add_of_eq (-5 * k - 19) (-14) (mb (by omega)) (mb (by omega)) (by omega)
      · right; simp only [mem_insert, mem_singleton]; omega
      · exact mem_add_of_eq (-5 * k - 18) (-3) (mb (by omega)) (mb (by omega)) (by omega)
      · exact mem_add_of_eq (-5 * k - 14) (-4) (mb (by omega)) (mb (by omega)) (by omega)
      · exact mem_add_of_eq (-5 * k - 14) (-3) (mb (by omega)) (mb (by omega)) (by omega)
      · exact mem_add_of_eq (-5 * k - 19) 5 (mb (by omega)) (mb (by omega)) (by omega)
      · exact mem_add_of_eq (-5 * k - 19) 12 (mb (by omega)) (mb (by omega)) (by omega)
    · right; simp only [mem_insert, mem_singleton]; omega
    · exact mem_add_of_eq (-24) 31 (mb (by omega)) (mb (by omega)) (by omega)
    · exact mem_add_of_eq 0 8 (mb (by omega)) (mb (by omega)) (by omega)
  rw [card_add_of_sdiff_eq (add_subset_add hsub hsub) hsd,
    card_four_int (by omega) (by omega) (by omega)]

/-! ### Alternating Chain, Non-Filling-In, Extremal Bounds, and Cardinality Formulas -/

private lemma methodThreeSeq_step_singleton {i : ℕ} (hi : 1 ≤ i) :
    ∃ c : ℤ, c ∉ methodThreeSeq i ∧ methodThreeSeq (i + 1) = methodThreeSeq i ∪ {c} := by
  let k := (i - 1) / 4
  have hmod : (i - 1) % 4 = 0 ∨ (i - 1) % 4 = 1 ∨ (i - 1) % 4 = 2 ∨ (i - 1) % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · rw [show i = 4 * k + 1 by omega, show 4 * k + 1 + 1 = 4 * k + 2 by omega]
    refine ⟨5 * (k : ℤ) + 36, ?_, methodThreeSeq_four_mul_add_two k⟩
    rw [methodThreeSeq_four_mul_add_one, mem_methodThreeBase_iff]; omega
  · rw [show i = 4 * k + 2 by omega, show 4 * k + 2 + 1 = 4 * k + 3 by omega]
    refine ⟨-5 * (k : ℤ) - 28, ?_, methodThreeSeq_four_mul_add_three_of_two k⟩
    rw [mem_methodThreeSeq_four_mul_add_two_iff]; omega
  · rw [show i = 4 * k + 3 by omega, show 4 * k + 3 + 1 = 4 * k + 4 by omega]
    refine ⟨5 * (k : ℤ) + 37, ?_, methodThreeSeq_four_mul_add_four k⟩
    rw [mem_methodThreeSeq_four_mul_add_three_iff]; omega
  · rw [show i = 4 * k + 4 by omega, show 4 * k + 4 + 1 = 4 * k + 5 by omega]
    refine ⟨-5 * (k : ℤ) - 29, ?_, methodThreeSeq_four_mul_add_five k⟩
    rw [mem_methodThreeSeq_four_mul_add_four_iff]; omega

/-- `methodThreeSeq` is an infinite alternating MSTD/MDTS chain of strictly increasing integer
finsets. -/
theorem methodThree_isAlternatingChain : IsAlternatingChain methodThreeSeq := by
  rw [isAlternatingChain_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨c, hc, heq⟩ := methodThreeSeq_step_singleton hi
    rw [heq, ssubset_iff_subset_ne]
    refine ⟨subset_union_left, fun h ↦ hc ?_⟩
    rw [h]; exact mem_union_right _ (mem_singleton_self c)
  · intro r hr
    let k := (r - 1) / 2
    rcases (by omega : (r - 1) % 2 = 0 ∨ (r - 1) % 2 = 1) with h0 | h1
    · rw [show 2 * r - 1 = 4 * k + 1 by omega]; exact isMSTD_methodThreeSeq_four_mul_add_one k
    · rw [show 2 * r - 1 = 4 * k + 3 by omega]; exact isMSTD_methodThreeSeq_four_mul_add_three k
  · intro r hr
    let k := (r - 1) / 2
    rcases (by omega : (r - 1) % 2 = 0 ∨ (r - 1) % 2 = 1) with h0 | h1
    · rw [show 2 * r = 4 * k + 2 by omega]; exact isMDTS_methodThreeSeq_four_mul_add_two k
    · rw [show 2 * r = 4 * k + 4 by omega]; exact isMDTS_methodThreeSeq_four_mul_add_four k

/-- Every term `methodThreeSeq n` (`1 ≤ n`) is nonempty. -/
theorem methodThreeSeq_nonempty {n : ℕ} (hn : 1 ≤ n) : (methodThreeSeq n).Nonempty :=
  methodThree_isAlternatingChain.nonempty hn

private lemma min_max_eq_of_bounds {A : Finset ℤ} (h : A.Nonempty) {lo hi : ℤ}
    (hlo : lo ∈ A) (hhi : hi ∈ A) (hbnd : ∀ x ∈ A, lo ≤ x ∧ x ≤ hi) :
    A.min' h = lo ∧ A.max' h = hi :=
  ⟨le_antisymm (min'_le A lo hlo) (le_min' A h lo fun x hx ↦ (hbnd x hx).1),
   le_antisymm (max'_le A h hi fun x hx ↦ (hbnd x hx).2) (le_max' A hi hhi)⟩

/-- Exact minimum `-5k - 24` and maximum `5k + 32` of `A_{4k+1}`. -/
theorem min_max_methodThreeSeq_four_mul_add_one (k : ℕ)
    (h : (methodThreeSeq (4 * k + 1)).Nonempty := methodThreeSeq_nonempty (by omega)) :
    (methodThreeSeq (4 * k + 1)).min' h = -5 * (k : ℤ) - 24 ∧
      (methodThreeSeq (4 * k + 1)).max' h = 5 * (k : ℤ) + 32 := by
  refine min_max_eq_of_bounds h ?_ ?_ fun x hx ↦ ?_
  · rw [methodThreeSeq_four_mul_add_one, mem_methodThreeBase_iff]; omega
  · rw [methodThreeSeq_four_mul_add_one, mem_methodThreeBase_iff]; omega
  · rw [methodThreeSeq_four_mul_add_one, mem_methodThreeBase_iff] at hx; omega

/-- Exact minimum `-5k - 24` and maximum `5k + 36` of `A_{4k+2}`. -/
theorem min_max_methodThreeSeq_four_mul_add_two (k : ℕ)
    (h : (methodThreeSeq (4 * k + 2)).Nonempty := methodThreeSeq_nonempty (by omega)) :
    (methodThreeSeq (4 * k + 2)).min' h = -5 * (k : ℤ) - 24 ∧
      (methodThreeSeq (4 * k + 2)).max' h = 5 * (k : ℤ) + 36 := by
  refine min_max_eq_of_bounds h (mem_methodThreeSeq_four_mul_add_two_iff.mpr (by omega))
    (mem_methodThreeSeq_four_mul_add_two_iff.mpr (by omega)) fun x hx ↦ ?_
  rw [mem_methodThreeSeq_four_mul_add_two_iff] at hx; omega

/-- Exact minimum `-5k - 28` and maximum `5k + 36` of `A_{4k+3}`. -/
theorem min_max_methodThreeSeq_four_mul_add_three (k : ℕ)
    (h : (methodThreeSeq (4 * k + 3)).Nonempty := methodThreeSeq_nonempty (by omega)) :
    (methodThreeSeq (4 * k + 3)).min' h = -5 * (k : ℤ) - 28 ∧
      (methodThreeSeq (4 * k + 3)).max' h = 5 * (k : ℤ) + 36 := by
  refine min_max_eq_of_bounds h (mem_methodThreeSeq_four_mul_add_three_iff.mpr (by omega))
    (mem_methodThreeSeq_four_mul_add_three_iff.mpr (by omega)) fun x hx ↦ ?_
  rw [mem_methodThreeSeq_four_mul_add_three_iff] at hx; omega

/-- Exact minimum `-5k - 28` and maximum `5k + 37` of `A_{4k+4}`. -/
theorem min_max_methodThreeSeq_four_mul_add_four (k : ℕ)
    (h : (methodThreeSeq (4 * k + 4)).Nonempty := methodThreeSeq_nonempty (by omega)) :
    (methodThreeSeq (4 * k + 4)).min' h = -5 * (k : ℤ) - 28 ∧
      (methodThreeSeq (4 * k + 4)).max' h = 5 * (k : ℤ) + 37 := by
  refine min_max_eq_of_bounds h (mem_methodThreeSeq_four_mul_add_four_iff.mpr (by omega))
    (mem_methodThreeSeq_four_mul_add_four_iff.mpr (by omega)) fun x hx ↦ ?_
  rw [mem_methodThreeSeq_four_mul_add_four_iff] at hx; omega

private lemma min'_congr {A B : Finset ℤ} (hAB : A = B) (hA : A.Nonempty) (hB : B.Nonempty) :
    A.min' hA = B.min' hB := by subst hAB; rfl

private lemma max'_congr {A B : Finset ℤ} (hAB : A = B) (hA : A.Nonempty) (hB : B.Nonempty) :
    A.max' hA = B.max' hB := by subst hAB; rfl

/-- `methodThreeSeq` satisfies the non-filling-in constraint `IsNonFillingIn`. -/
theorem methodThree_isNonFillingIn : IsNonFillingIn methodThreeSeq := by
  refine isNonFillingIn_of_step_outside_Icc
    (fun i hi ↦ (methodThree_isAlternatingChain.ssubset_step hi).subset) ?_
  intro i hi hne x hx
  let k := (i - 1) / 4
  rcases (by omega : (i - 1) % 4 = 0 ∨ (i - 1) % 4 = 1 ∨ (i - 1) % 4 = 2 ∨ (i - 1) % 4 = 3) with
    h0 | h1 | h2 | h3
  · have hi_eq : i = 4 * k + 1 := by omega
    have hne' : (methodThreeSeq (4 * k + 1)).Nonempty := hi_eq ▸ hne
    rw [show i + 1 = 4 * k + 2 by omega, methodThreeSeq_four_mul_add_two, hi_eq] at hx
    simp only [mem_sdiff, mem_union, mem_singleton] at hx
    have hx_eq := hx.1.resolve_left hx.2
    rw [max'_congr (congrArg methodThreeSeq hi_eq) hne hne',
      (min_max_methodThreeSeq_four_mul_add_one k hne').2]; right; omega
  · have hi_eq : i = 4 * k + 2 := by omega
    have hne' : (methodThreeSeq (4 * k + 2)).Nonempty := hi_eq ▸ hne
    rw [show i + 1 = 4 * k + 3 by omega, methodThreeSeq_four_mul_add_three_of_two, hi_eq] at hx
    simp only [mem_sdiff, mem_union, mem_singleton] at hx
    have hx_eq := hx.1.resolve_left hx.2
    rw [min'_congr (congrArg methodThreeSeq hi_eq) hne hne',
      (min_max_methodThreeSeq_four_mul_add_two k hne').1]; left; omega
  · have hi_eq : i = 4 * k + 3 := by omega
    have hne' : (methodThreeSeq (4 * k + 3)).Nonempty := hi_eq ▸ hne
    rw [show i + 1 = 4 * k + 4 by omega, methodThreeSeq_four_mul_add_four, hi_eq] at hx
    simp only [mem_sdiff, mem_union, mem_singleton] at hx
    have hx_eq := hx.1.resolve_left hx.2
    rw [max'_congr (congrArg methodThreeSeq hi_eq) hne hne',
      (min_max_methodThreeSeq_four_mul_add_three k hne').2]; right; omega
  · have hi_eq : i = 4 * k + 4 := by omega
    have hne' : (methodThreeSeq (4 * k + 4)).Nonempty := hi_eq ▸ hne
    rw [show i + 1 = 4 * k + 5 by omega, methodThreeSeq_four_mul_add_five, hi_eq] at hx
    simp only [mem_sdiff, mem_union, mem_singleton] at hx
    have hx_eq := hx.1.resolve_left hx.2
    rw [min'_congr (congrArg methodThreeSeq hi_eq) hne hne',
      (min_max_methodThreeSeq_four_mul_add_four k hne').1]; left; omega

/-- Exact cardinality `#(methodThreeSeq n) = n + 22` for all `n ≥ 1`. -/
theorem card_methodThreeSeq {n : ℕ} (hn : 1 ≤ n) : #(methodThreeSeq n) = n + 22 := by
  induction n, hn using Nat.le_induction with
  | base =>
    have heq : methodThreeSeq 1 =
        {-24, -23, -19, -18, -14, -13, -8, -7, -4, -3, 0, 5, 8, 11, 12, 15, 16,
          21, 22, 26, 27, 31, 32} := by
      ext x
      rw [show (1 : ℕ) = 4 * 0 + 1 by rfl, methodThreeSeq_four_mul_add_one, mem_methodThreeBase_iff]
      simp only [Nat.cast_zero, mul_zero, zero_sub, zero_add, mem_insert, mem_singleton]; omega
    rw [heq]
    repeat rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; omega)]
    rfl
  | succ i hi ih =>
    obtain ⟨c, hc, hstep⟩ := methodThreeSeq_step_singleton hi
    have hins : methodThreeSeq i ∪ {c} = insert c (methodThreeSeq i) := by ext x; simp
    rw [hstep, hins, card_insert_of_notMem hc, ih]

/-- Each step in `methodThreeSeq` (`n ≥ 1`) adjoins exactly one element. -/
theorem card_methodThreeSeq_succ {n : ℕ} (hn : 1 ≤ n) :
    #(methodThreeSeq (n + 1)) = #(methodThreeSeq n) + 1 := by
  rw [card_methodThreeSeq (by omega), card_methodThreeSeq hn]

/-- Consecutive MSTD sets in `methodThreeSeq` grow in cardinality by `2`. -/
theorem card_methodThreeSeq_mstd_step (r : ℕ) :
    #(methodThreeSeq (2 * r + 3)) = #(methodThreeSeq (2 * r + 1)) + 2 := by
  rw [card_methodThreeSeq (by omega), card_methodThreeSeq (by omega)]

private lemma add_self_methodThreeSeq_one :
    methodThreeSeq 1 + methodThreeSeq 1 =
      Icc (-48 : ℤ) 64 \
        {-45, -44, -40, -39, -35, -34, -29, 6, 45, 50, 51, 55, 56, 60, 61} := by
  have m : ∀ x : ℤ, x ∈ methodThreeSeq 1 ↔
      (-24 ≤ x ∧ x ≤ 32 ∧ (x % 5 = 1 ∨ x % 5 = 2) ∧
        x ≠ -9 ∧ x ≠ 1 ∧ x ≠ 2 ∧ x ≠ 6 ∧ x ≠ 7 ∧ x ≠ 17) ∨
      x = -7 ∨ x = 0 ∨ x = 5 ∨ x = 8 ∨ x = 15 := by
    intro x
    rw [show (1 : ℕ) = 4 * 0 + 1 by rfl, methodThreeSeq_four_mul_add_one, mem_methodThreeBase_iff]
    simp
  apply Subset.antisymm
  · intro z hz
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hz
    rw [m] at hu hv; rw [mem_sdiff, mem_Icc]; simp only [mem_insert, mem_singleton]; omega
  · intro z hz
    rw [mem_sdiff, mem_Icc] at hz; simp only [mem_insert, mem_singleton] at hz
    have tr : ∀ u : ℤ, u ∈ methodThreeSeq 1 → z - u ∈ methodThreeSeq 1 →
        z ∈ methodThreeSeq 1 + methodThreeSeq 1 :=
      fun u hu hzu ↦ mem_add.mpr ⟨u, hu, z - u, hzu, by omega⟩
    rcases (by omega : z % 5 = 0 ∨ z % 5 = 1 ∨ z % 5 = 2 ∨ z % 5 = 3 ∨ z % 5 = 4) with
      hr0 | hr1 | hr2 | hr3 | hr4
    · if h1 : z - (-7) ∈ methodThreeSeq 1 then exact tr (-7) ((m _).mpr (by omega)) h1
      else if h2 : z - 5 ∈ methodThreeSeq 1 then exact tr 5 ((m _).mpr (by omega)) h2
      else if h3 : z - 8 ∈ methodThreeSeq 1 then exact tr 8 ((m _).mpr (by omega)) h3
      else rw [m] at h1 h2 h3; omega
    · if h1 : z - 0 ∈ methodThreeSeq 1 then exact tr 0 ((m _).mpr (by omega)) h1
      else if h2 : z - 15 ∈ methodThreeSeq 1 then exact tr 15 ((m _).mpr (by omega)) h2
      else rw [m] at h1 h2; omega
    · if h1 : z - (-24) ∈ methodThreeSeq 1 then exact tr (-24) ((m _).mpr (by omega)) h1
      else if h2 : z - (-23) ∈ methodThreeSeq 1 then exact tr (-23) ((m _).mpr (by omega)) h2
      else if h3 : z - (-19) ∈ methodThreeSeq 1 then exact tr (-19) ((m _).mpr (by omega)) h3
      else if h4 : z - 11 ∈ methodThreeSeq 1 then exact tr 11 ((m _).mpr (by omega)) h4
      else if h5 : z - 31 ∈ methodThreeSeq 1 then exact tr 31 ((m _).mpr (by omega)) h5
      else rw [m] at h1 h2 h3 h4 h5; omega
    · if h1 : z - (-24) ∈ methodThreeSeq 1 then exact tr (-24) ((m _).mpr (by omega)) h1
      else if h2 : z - (-14) ∈ methodThreeSeq 1 then exact tr (-14) ((m _).mpr (by omega)) h2
      else if h3 : z - 11 ∈ methodThreeSeq 1 then exact tr 11 ((m _).mpr (by omega)) h3
      else if h4 : z - 32 ∈ methodThreeSeq 1 then exact tr 32 ((m _).mpr (by omega)) h4
      else rw [m] at h1 h2 h3 h4; omega
    · if h1 : z - (-23) ∈ methodThreeSeq 1 then exact tr (-23) ((m _).mpr (by omega)) h1
      else if h2 : z - (-18) ∈ methodThreeSeq 1 then exact tr (-18) ((m _).mpr (by omega)) h2
      else if h3 : z - 8 ∈ methodThreeSeq 1 then exact tr 8 ((m _).mpr (by omega)) h3
      else if h4 : z - 22 ∈ methodThreeSeq 1 then exact tr 22 ((m _).mpr (by omega)) h4
      else if h5 : z - 32 ∈ methodThreeSeq 1 then exact tr 32 ((m _).mpr (by omega)) h5
      else rw [m] at h1 h2 h3 h4 h5; omega

/-- The initial set `A_1` of Method 3 has exactly `98` distinct pairwise sums. -/
theorem card_add_self_methodThreeSeq_one : #(methodThreeSeq 1 + methodThreeSeq 1) = 98 := by
  let M : Finset ℤ := {-45, -44, -40, -39, -35, -34, -29, 6, 45, 50, 51, 55, 56, 60, 61}
  have hsub : M ⊆ Icc (-48 : ℤ) 64 := fun x hx ↦ by
    simp only [M, mem_insert, mem_singleton] at hx; rw [mem_Icc]; omega
  have hcM : #M = 15 := by
    dsimp only [M]
    repeat rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; omega)]
    rfl
  have hcI : (#(Icc (-48 : ℤ) 64) : ℤ) = 113 := by
    rw [Int.card_Icc_of_le _ _ (by omega)]; norm_num
  have hsum_card := congrArg Finset.card (sdiff_union_of_subset hsub)
  rw [card_union_of_disjoint disjoint_sdiff_self_left, hcM] at hsum_card
  rw [add_self_methodThreeSeq_one]; change #(Icc (-48 : ℤ) 64 \ M) = 98; omega

/-- The initial set `A_1` of Method 3 has exactly `97` distinct pairwise differences. -/
theorem card_sub_self_methodThreeSeq_one : #(methodThreeSeq 1 - methodThreeSeq 1) = 97 := by
  have h := card_add_self_methodThreeSeq_four_mul_add_one 0
  simp only [mul_zero, zero_add] at h; rw [card_add_self_methodThreeSeq_one] at h; omega

/-- Closed-form sumset cardinality `#(A_n + A_n) = 4n + 94` for all `n ≥ 1`. -/
theorem card_add_self_methodThreeSeq {n : ℕ} (hn : 1 ≤ n) :
    #(methodThreeSeq n + methodThreeSeq n) = 4 * n + 94 := by
  induction n, hn using Nat.le_induction with
  | base => exact card_add_self_methodThreeSeq_one
  | succ i hi ih =>
    let k := (i - 1) / 4
    have hstep : #(methodThreeSeq (i + 1) + methodThreeSeq (i + 1)) =
        #(methodThreeSeq i + methodThreeSeq i) + 4 := by
      rcases (by omega : (i - 1) % 4 = 0 ∨ (i - 1) % 4 = 1 ∨ (i - 1) % 4 = 2 ∨
          (i - 1) % 4 = 3) with h0 | h1 | h2 | h3
      · rw [show i = 4 * k + 1 by omega, show 4 * k + 1 + 1 = 4 * k + 2 by omega]
        exact card_add_self_methodThreeSeq_four_mul_add_two_eq_add_four k
      · rw [show i = 4 * k + 2 by omega, show 4 * k + 2 + 1 = 4 * k + 3 by omega]
        exact card_add_self_methodThreeSeq_four_mul_add_three_eq_add_four k
      · rw [show i = 4 * k + 3 by omega, show 4 * k + 3 + 1 = 4 * k + 4 by omega]
        exact card_add_self_methodThreeSeq_four_mul_add_four_eq_add_four k
      · rw [show i = 4 * k + 4 by omega, show 4 * k + 4 + 1 = 4 * k + 5 by omega]
        exact card_add_self_methodThreeSeq_four_mul_add_five_eq_add_four k
    rw [hstep, ih]; omega

/-- Closed-form difference-set cardinality `#(A_{2r-1} - A_{2r-1}) = 8r + 89` for all odd terms
(`r ≥ 1`). -/
theorem card_sub_self_methodThreeSeq_two_mul_sub_one {r : ℕ} (hr : 1 ≤ r) :
    #(methodThreeSeq (2 * r - 1) - methodThreeSeq (2 * r - 1)) = 8 * r + 89 := by
  let k := (r - 1) / 2
  have hs := card_add_self_methodThreeSeq (n := 2 * r - 1) (by omega)
  rcases (by omega : (r - 1) % 2 = 0 ∨ (r - 1) % 2 = 1) with h0 | h1
  · have heq : 2 * r - 1 = 4 * k + 1 := by omega
    have hd := card_add_self_methodThreeSeq_four_mul_add_one k; rw [← heq, hs] at hd; omega
  · have heq : 2 * r - 1 = 4 * k + 3 := by omega
    have hd := card_add_self_methodThreeSeq_four_mul_add_three k; rw [← heq, hs] at hd; omega

/-- Closed-form difference-set cardinality `#(A_{2r} - A_{2r}) = 8r + 95` for all even terms
(`r ≥ 1`). -/
theorem card_sub_self_methodThreeSeq_two_mul {r : ℕ} (hr : 1 ≤ r) :
    #(methodThreeSeq (2 * r) - methodThreeSeq (2 * r)) = 8 * r + 95 := by
  let k := (r - 1) / 2
  have hs := card_add_self_methodThreeSeq (n := 2 * r) (by omega)
  rcases (by omega : (r - 1) % 2 = 0 ∨ (r - 1) % 2 = 1) with h0 | h1
  · have heq : 2 * r = 4 * k + 2 := by omega
    have hd := card_sub_self_methodThreeSeq_four_mul_add_two k; rw [← heq, hs] at hd; omega
  · have heq : 2 * r = 4 * k + 4 := by omega
    have hd := card_sub_self_methodThreeSeq_four_mul_add_four k; rw [← heq, hs] at hd; omega

/-- Counterexample witness for the intermediate display formula in `A_{4k+3}` when `1` and `2`
are not excluded (`\ {-9, 6, 7, 17}` at `k = 0`): the un-punctured display has cardinality
`27 ≠ 25`, its punctured set `B = A \ {5}` satisfies `10 ∈ B + B`, and `A` itself is
sum-difference balanced (`#(A + A) = #(A - A) = 107`) rather than MSTD. -/
theorem methodThree_line978_display_discrepancy :
    let A₃' : Finset ℤ :=
      ({-28, -7, 0, 5, 8, 15, 36} ∪ (dilateSet 5 (Icc (-5 : ℤ) 6) + {1, 2})) \ {-9, 6, 7, 17}
    let B₃' : Finset ℤ := A₃'.erase 5
    A₃' = methodThreeSeq 3 ∪ {1, 2} ∧ #A₃' = 27 ∧ #(methodThreeSeq 3) = 25 ∧
      (10 : ℤ) ∈ B₃' + B₃' ∧ #(A₃' + A₃') = 107 ∧ #(A₃' - A₃') = 107 ∧
      IsSumDiffBalanced A₃' ∧ ¬ IsMSTD A₃' := by
  intro A₃' B₃'
  have m3 : ∀ w : ℤ, w ∈ methodThreeSeq 3 ↔
      ((-24 ≤ w ∧ w ≤ 32 ∧ (w % 5 = 1 ∨ w % 5 = 2) ∧
        w ≠ -9 ∧ w ≠ 1 ∧ w ≠ 2 ∧ w ≠ 6 ∧ w ≠ 7 ∧ w ≠ 17) ∨
        w = -7 ∨ w = 0 ∨ w = 5 ∨ w = 8 ∨ w = 15) ∨
      w = -28 ∨ w = 36 := by
    intro w; rw [show (3 : ℕ) = 4 * 0 + 3 by rfl, mem_methodThreeSeq_four_mul_add_three_iff]; simp
  have hm3_bnd : ∀ w ∈ methodThreeSeq 3, -28 ≤ w ∧ w ≤ 36 := fun w hw ↦ by
    rw [m3] at hw; omega
  have hA3_eq : A₃' = methodThreeSeq 3 ∪ {1, 2} := by
    ext x
    rw [show (3 : ℕ) = 4 * 0 + 3 by rfl, methodThreeSeq_four_mul_add_three_explicit]
    simp only [A₃', Nat.cast_zero, mul_zero, neg_zero, zero_sub, zero_add, mem_sdiff, mem_union,
      mem_dilateSet_five_Icc_add_one_two, mem_insert, mem_singleton]; omega
  have h1_not : (1 : ℤ) ∉ methodThreeSeq 3 := by rw [m3]; omega
  have h2_not : (2 : ℤ) ∉ methodThreeSeq 3 := by rw [m3]; omega
  have hc3 : #(methodThreeSeq 3) = 25 := card_methodThreeSeq (by omega)
  have hc3' : #A₃' = 27 := by
    have hins : methodThreeSeq 3 ∪ {1, 2} = insert 1 (insert 2 (methodThreeSeq 3)) := by
      ext x; simp only [mem_union, mem_insert, mem_singleton]; tauto
    rw [hA3_eq, hins, card_insert_of_notMem (by simp [h1_not]),
      card_insert_of_notMem h2_not, hc3]
  have hsub3 : methodThreeSeq 3 ⊆ A₃' := by rw [hA3_eq]; exact subset_union_left
  have h10 : (10 : ℤ) ∈ B₃' + B₃' :=
    mem_add.mpr ⟨2, mem_erase.mpr ⟨by omega, by rw [hA3_eq]; simp⟩,
      8, mem_erase.mpr ⟨by omega, hsub3 ((m3 8).mpr (by omega))⟩, by omega⟩
  have hA1_sub : methodThreeSeq 1 ⊆ methodThreeSeq 3 :=
    methodThree_isAlternatingChain.subset_of_le le_rfl (by omega)
  have hmid_sum : ∀ z : ℤ, -28 ≤ z → z ≤ 44 → z ≠ 6 →
      z ∈ methodThreeSeq 3 + methodThreeSeq 3 := fun z hlo hhi hne6 ↦
    add_subset_add hA1_sub hA1_sub (by
      rw [add_self_methodThreeSeq_one, mem_sdiff, mem_Icc]
      simp only [mem_insert, mem_singleton]; omega)
  have h6_not : (6 : ℤ) ∉ methodThreeSeq 3 + methodThreeSeq 3 := by
    rintro h6; obtain ⟨u, hu, v, hv, huv⟩ := mem_add.mp h6
    rw [m3] at hu
    rcases hu with (hmod | rfl | rfl | rfl | rfl | rfl) | rfl | rfl <;> (rw [m3] at hv; omega)
  have hsum_eq : A₃' + A₃' = insert 6 (methodThreeSeq 3 + methodThreeSeq 3) := by
    have hins_sum : ∀ s : ℤ, -28 ≤ s → s ≤ 44 →
        s ∈ insert 6 (methodThreeSeq 3 + methodThreeSeq 3) := fun s hlo hhi ↦ by
      by_cases h6 : s = 6
      · rw [h6]; exact mem_insert_self 6 _
      · exact mem_insert_of_mem (hmid_sum s hlo hhi h6)
    apply Subset.antisymm
    · intro z hz; obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hz
      rw [hA3_eq, mem_union, mem_insert, mem_singleton] at hu hv
      rcases hu with hu3 | hu12 <;> rcases hv with hv3 | hv12
      · exact mem_insert_of_mem (add_mem_add hu3 hv3)
      · have := hm3_bnd u hu3; exact hins_sum (u + v) (by omega) (by omega)
      · have := hm3_bnd v hv3; exact hins_sum (u + v) (by omega) (by omega)
      · exact hins_sum (u + v) (by omega) (by omega)
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz3
      · exact mem_add.mpr ⟨1, by rw [hA3_eq]; simp, 5, hsub3 ((m3 5).mpr (by omega)), by omega⟩
      · exact add_subset_add hsub3 hsub3 hz3
  have hmid_diff : ∀ d : ℤ, -36 ≤ d → d ≤ 36 → d ≠ -2 → d ≠ 2 →
      d ∈ methodThreeSeq 3 - methodThreeSeq 3 := by
    intro d hlo hhi hdn2 hd2
    refine sub_subset_sub hA1_sub hA1_sub ?_
    have h1eq : (1 : ℕ) = 4 * 0 + 1 := rfl
    rw [h1eq, sub_self_methodThreeSeq_four_mul_add_one_eq_symm]
    have hsym :=
      (isSymmetricAt_methodThreeSymm_four_mul_add_one 0).add_self_eq_sub_self_add_singleton
    have hins := add_self_methodThreeSeq_four_mul_add_one_eq_insert 0
    have hd8 : d + 8 ∈ methodThreeSeq (4 * 0 + 1) + methodThreeSeq (4 * 0 + 1) := by
      rw [← h1eq, add_self_methodThreeSeq_one, mem_sdiff, mem_Icc]
      simp only [mem_insert, mem_singleton]; omega
    rw [hins, mem_insert] at hd8
    have hmemB := hd8.resolve_left (by omega)
    rw [hsym, mem_add] at hmemB
    obtain ⟨w, hw, t, ht, hwt⟩ := hmemB
    rw [mem_singleton] at ht; exact (by omega : w = d) ▸ hw
  have h2_not_diff : (2 : ℤ) ∉ methodThreeSeq 3 - methodThreeSeq 3 := by
    intro h2d; obtain ⟨u, hu, v, hv, huv⟩ := mem_sub.mp h2d
    rw [m3] at hu
    rcases hu with (hmod | rfl | rfl | rfl | rfl | rfl) | rfl | rfl <;> (rw [m3] at hv; omega)
  have hn2_not_diff : (-2 : ℤ) ∉ methodThreeSeq 3 - methodThreeSeq 3 :=
    fun h ↦ h2_not_diff (neg_mem_sub_self.mp h)
  have hdiff_eq : A₃' - A₃' = insert (-2) (insert 2 (methodThreeSeq 3 - methodThreeSeq 3)) := by
    have hins_diff : ∀ d : ℤ, -36 ≤ d → d ≤ 36 →
        d ∈ insert (-2) (insert 2 (methodThreeSeq 3 - methodThreeSeq 3)) := fun d hlo hhi ↦ by
      by_cases hn2 : d = -2
      · rw [hn2]; exact mem_insert_self (-2) _
      by_cases h2 : d = 2
      · rw [h2]; exact mem_insert_of_mem (mem_insert_self 2 _)
      exact mem_insert_of_mem (mem_insert_of_mem (hmid_diff d hlo hhi hn2 h2))
    apply Subset.antisymm
    · intro d hd; obtain ⟨u, hu, v, hv, rfl⟩ := mem_sub.mp hd
      rw [hA3_eq, mem_union, mem_insert, mem_singleton] at hu hv
      rcases hu with hu3 | hu12 <;> rcases hv with hv3 | hv12
      · exact mem_insert_of_mem (mem_insert_of_mem (sub_mem_sub hu3 hv3))
      · have := hm3_bnd u hu3; exact hins_diff (u - v) (by omega) (by omega)
      · have := hm3_bnd v hv3; exact hins_diff (u - v) (by omega) (by omega)
      · exact hins_diff (u - v) (by omega) (by omega)
    · intro d hd
      have h2A : (2 : ℤ) ∈ A₃' := by rw [hA3_eq]; simp
      have h0A : (0 : ℤ) ∈ A₃' := hsub3 ((m3 0).mpr (by omega))
      rcases mem_insert.mp hd with rfl | hd'
      · exact mem_sub.mpr ⟨0, h0A, 2, h2A, by omega⟩
      · rcases mem_insert.mp hd' with rfl | hd3
        · exact mem_sub.mpr ⟨2, h2A, 0, h0A, by omega⟩
        · exact sub_subset_sub hsub3 hsub3 hd3
  have hc_sum3' : #(A₃' + A₃') = 107 := by
    rw [hsum_eq, card_insert_of_notMem h6_not, card_add_self_methodThreeSeq (by omega)]
  have hc_diff3' : #(A₃' - A₃') = 107 := by
    rw [hdiff_eq, card_insert_of_notMem (by simp [hn2_not_diff]),
      card_insert_of_notMem h2_not_diff,
      card_sub_self_methodThreeSeq_two_mul_sub_one (r := 2) (by omega)]
  have hbal : IsSumDiffBalanced A₃' := isSumDiffBalanced_iff.mpr (hc_sum3'.trans hc_diff3'.symm)
  exact ⟨hA3_eq, hc3', hc3, h10, hc_sum3', hc_diff3', hbal, fun hm ↦ hm.not_isSumDiffBalanced hbal⟩

end Papers.arxiv_2509_12829
