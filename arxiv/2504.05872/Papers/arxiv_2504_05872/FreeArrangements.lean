module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Janasz, Izabela Leśniak, "On free
   line arrangements with double, triple and quadruple points", arXiv:2504.05872,
   https://arxiv.org/abs/2504.05872. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Floor
public import Papers.arxiv_2504_05872.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Free Line Arrangements with at Most Quadruple Points

Formalization of the combinatorial estimates, the degree upper bound `d ≤ 18`, and the complete
enumeration of admissible weak combinatorics for free real projective line arrangements having at
most quadruple intersection points, all proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `two_mul_n2_add_n3_le_of_isFree`, `n4_lower_bound_of_isFree`: integer-arithmetic bounds on
  `n₂ + n₃` and `n₄` for any nonempty free projective line arrangement with at most quadruple
  intersection points over an arbitrary field `K`.
* `proposition_estimDLine`, `proposition_estimDLine_complex`, `proposition_estimDLine_real`:
  floor/ceiling estimates `n₂ + n₃ ≤ ⌊(3d - 3)/2⌋` and `⌈(d² - 10d + 9)/12⌉ ≤ n₄`.
* `degree_le_nineteen_of_isComplexFree`: quadratic bound `(d - 3)(d - 19) ≤ 0` and `3 ≤ d ≤ 19`
  for non-pencil complex-free real arrangements with at most quadruple points.
* `theorem_thExists`, `theorem_thExists_of_isFreeLineArrangement`: every non-pencil free real line
  arrangement with at most quadruple intersection points has weak combinatorics in the
  `53`-element table `admissibleFreeRealWeakCombinatorics`.
* `theorem_A`, `theorem_A_of_isFreeLineArrangement`: every free real line arrangement with at most
  quadruple intersection points satisfies `d ≤ 18`.
* `exists_free_real_quadruple_witness`: non-vacuity witness via the real coordinate triangle with
  weak combinatorics `(3, 3, 0, 0)`.

## Source correspondence

Corresponds to `source.tex` (`arXiv:2504.05872`):
* Section 1 (`source.tex:97-99`): `theorem_A`, `theorem_A_of_isFreeLineArrangement`.
* Section 3 (`source.tex:157-200`):
  `two_mul_n2_add_n3_le_of_isFree`, `n4_lower_bound_of_isFree`, `proposition_estimDLine`,
  `proposition_estimDLine_complex`, `proposition_estimDLine_real`.
* Section 3 (`source.tex:203-248`): `degree_le_nineteen_of_isComplexFree`,
  `theorem_thExists`, `theorem_thExists_of_isFreeLineArrangement`.

## Formalization Notes

* In `source.tex:240` (proof of Theorem `ThExists`), the middle expression writes
  `n₂ + 3n₄ + 6(n₂ - 3)` as a typographical slip for `n₂ + 3n₃ + 6(n₂ - 3)`; the subsequent bound
  `7(n₂ + n₃) - 18` and conclusion `(d - 3)(d - 19) ≤ 0` are unaffected and proved verbatim here.
* In `source.tex:247` and the Appendix Python script (`source.tex:457`), the search loop bounds
  `n₂ < 26` and therefore skips the single `d = 19` arithmetic solution `(19, 27, 0, 24)`. We
  eliminate `(19, 27, 0, 24)` rigorously via Melchior equality (`n₂ = 3 + n₄`), simpliciality
  (`isSimplicialLineArrangement_iff_quadruple`), and the triple-point lower bound `4 ≤ n₃`
  (`four_le_n3_of_simplicial_quadruple`).
-/

public section

namespace Papers.arxiv_2504_05872

open scoped LinearAlgebra.Projectivization
open Projectivization (IsProjectiveLineArrangement pointMultiplicity singularPoints
  concurrencyCount baseChangeArrangement totalTjurinaNumber
  IsFreeLineArrangement IsSimplicialLineArrangement)

/-! ### 1. Discriminant and floor/ceiling bounds for free arrangements -/

section FreeCombinatorialBounds

variable {K : Type*} [Field K]

/-- Integer form of the naive combinatorial count for a nonempty projective line arrangement with
at most quadruple points: `d * (d - 1) = 2 * n₂ + 6 * n₃ + 12 * n₄` in `ℤ`. -/
private lemma naive_count_int
    {𝒜 : Finset (Projectivization.Subspace K (Fin 3 → K))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (hne : 𝒜.Nonempty)
    (h4 : HasAtMostQuadruplePoints 𝒜) :
    (𝒜.card : ℤ) * ((𝒜.card : ℤ) - 1) =
      2 * (concurrencyCount 𝒜 2 : ℤ) + 6 * (concurrencyCount 𝒜 3 : ℤ) +
        12 * (concurrencyCount 𝒜 4 : ℤ) := by
  have hd1 : 1 ≤ 𝒜.card := hne.card_pos
  have hnaive := naive_count_of_hasAtMostQuadruplePoints h𝒜 h4
  have h : ((𝒜.card * (𝒜.card - 1) : ℕ) : ℤ) =
      ((2 * concurrencyCount 𝒜 2 + 6 * concurrencyCount 𝒜 3 +
        12 * concurrencyCount 𝒜 4 : ℕ) : ℤ) := by exact_mod_cast hnaive
  push_cast [Nat.cast_sub hd1] at h
  exact h

/-- For a nonempty free projective line arrangement `𝒜` over any field `K` with at most quadruple
intersection points, the discriminant of the freeness quadratic for `τ(𝒜)` implies
`2 * (n₂ + n₃) ≤ 3 * d - 3`. -/
theorem two_mul_n2_add_n3_le_of_isFree
    {𝒜 : Finset (Projectivization.Subspace K (Fin 3 → K))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (hne : 𝒜.Nonempty)
    (hfree : IsFreeLineArrangement 𝒜) (h4 : HasAtMostQuadruplePoints 𝒜) :
    2 * (concurrencyCount 𝒜 2 + concurrencyCount 𝒜 3) ≤ 3 * 𝒜.card - 3 := by
  have hd1 : 1 ≤ 𝒜.card := hne.card_pos
  have hnaiveZ := naive_count_int h𝒜 hne h4
  have htau4 := totalTjurinaNumber_of_hasAtMostQuadruplePoints h4
  obtain ⟨r, hr2, -, htau⟩ :=
    Projectivization.exists_exponent_totalTjurinaNumber_eq_of_isFreeLineArrangement h𝒜 hne hfree
  have hr_le : r ≤ 𝒜.card - 1 := by omega
  have htauZ : ((𝒜.card : ℤ) - 1) * (((𝒜.card : ℤ) - 1) - (r : ℤ)) + (r : ℤ) ^ 2 =
      (concurrencyCount 𝒜 2 : ℤ) + 4 * (concurrencyCount 𝒜 3 : ℤ) +
        9 * (concurrencyCount 𝒜 4 : ℤ) := by
    have h : (((𝒜.card - 1) * (𝒜.card - 1 - r) + r ^ 2 : ℕ) : ℤ) =
        ((concurrencyCount 𝒜 2 + 4 * concurrencyCount 𝒜 3 +
          9 * concurrencyCount 𝒜 4 : ℕ) : ℤ) := by
      rw [← htau, htau4]
    push_cast [Nat.cast_sub hd1, Nat.cast_sub hr_le] at h
    exact h
  have hdisc : (0 : ℤ) ≤
      (𝒜.card : ℤ) ^ 2 + 2 * (𝒜.card : ℤ) - 3 -
        4 * (concurrencyCount 𝒜 2 : ℤ) - 8 * (concurrencyCount 𝒜 3 : ℤ) -
        12 * (concurrencyCount 𝒜 4 : ℤ) := by
    have hsq : (0 : ℤ) ≤ (2 * (r : ℤ) - ((𝒜.card : ℤ) - 1)) ^ 2 := sq_nonneg _
    nlinarith
  have hboundZ : 2 * ((concurrencyCount 𝒜 2 : ℤ) + (concurrencyCount 𝒜 3 : ℤ)) ≤
      3 * (𝒜.card : ℤ) - 3 := by
    linarith
  omega

/-- For a nonempty free projective line arrangement `𝒜` over any field `K` with at most quadruple
intersection points, the number of quadruple points satisfies
`d² - 10 * d + 9 ≤ 12 * n₄`. -/
theorem n4_lower_bound_of_isFree
    {𝒜 : Finset (Projectivization.Subspace K (Fin 3 → K))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (hne : 𝒜.Nonempty)
    (hfree : IsFreeLineArrangement 𝒜) (h4 : HasAtMostQuadruplePoints 𝒜) :
    (𝒜.card : ℤ) ^ 2 - 10 * (𝒜.card : ℤ) + 9 ≤ 12 * (concurrencyCount 𝒜 4 : ℤ) := by
  have hd1 : 1 ≤ 𝒜.card := hne.card_pos
  have hnaiveZ := naive_count_int h𝒜 hne h4
  have hsum := two_mul_n2_add_n3_le_of_isFree h𝒜 hne hfree h4
  have hsumZ : 2 * ((concurrencyCount 𝒜 2 : ℤ) + (concurrencyCount 𝒜 3 : ℤ)) ≤
      3 * (𝒜.card : ℤ) - 3 := by omega
  linarith

/-- For any nonempty free projective line arrangement `𝒜` over a field `K` with at most quadruple
intersection points, the concurrency counts satisfy
`n₂ + n₃ ≤ ⌊(3 * d - 3) / 2⌋` and `⌈(d² - 10 * d + 9) / 12⌉ ≤ n₄`. -/
theorem proposition_estimDLine
    {𝒜 : Finset (Projectivization.Subspace K (Fin 3 → K))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (hne : 𝒜.Nonempty)
    (hfree : IsFreeLineArrangement 𝒜) (h4 : HasAtMostQuadruplePoints 𝒜) :
    (concurrencyCount 𝒜 2 + concurrencyCount 𝒜 3 : ℤ) ≤
        ⌊(3 * (𝒜.card : ℚ) - 3) / 2⌋ ∧
      ⌈((𝒜.card : ℚ) ^ 2 - 10 * (𝒜.card : ℚ) + 9) / 12⌉ ≤
        (concurrencyCount 𝒜 4 : ℤ) := by
  have hd1 : 1 ≤ 𝒜.card := hne.card_pos
  have hsum := two_mul_n2_add_n3_le_of_isFree h𝒜 hne hfree h4
  have hn4 := n4_lower_bound_of_isFree h𝒜 hne hfree h4
  constructor
  · rw [Int.le_floor]
    have hsumQ : (2 : ℚ) * ((concurrencyCount 𝒜 2 : ℚ) + (concurrencyCount 𝒜 3 : ℚ)) ≤
        3 * (𝒜.card : ℚ) - 3 := by
      have hZ : 2 * ((concurrencyCount 𝒜 2 : ℤ) + (concurrencyCount 𝒜 3 : ℤ)) ≤
          3 * (𝒜.card : ℤ) - 3 := by omega
      exact_mod_cast hZ
    push_cast
    linarith
  · rw [Int.ceil_le]
    have hn4Q : (𝒜.card : ℚ) ^ 2 - 10 * (𝒜.card : ℚ) + 9 ≤
        12 * (concurrencyCount 𝒜 4 : ℚ) := by
      exact_mod_cast hn4
    push_cast
    linarith

/-- Specialization of `proposition_estimDLine` to complex projective line arrangements
in `ℙ²_ℂ`. -/
theorem proposition_estimDLine_complex
    {𝒜 : Finset (Projectivization.Subspace ℂ (Fin 3 → ℂ))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (hne : 𝒜.Nonempty)
    (hfree : IsFreeLineArrangement 𝒜) (h4 : HasAtMostQuadruplePoints 𝒜) :
    (concurrencyCount 𝒜 2 + concurrencyCount 𝒜 3 : ℤ) ≤
        ⌊(3 * (𝒜.card : ℚ) - 3) / 2⌋ ∧
      ⌈((𝒜.card : ℚ) ^ 2 - 10 * (𝒜.card : ℚ) + 9) / 12⌉ ≤
        (concurrencyCount 𝒜 4 : ℤ) :=
  proposition_estimDLine h𝒜 hne hfree h4

/-- Integer upper bound `2 * (n₂ + n₃) ≤ 3 * d - 3` for a nonempty real line arrangement whose
complexification is free and which has at most quadruple intersection points. -/
theorem two_mul_n2_add_n3_le_of_isComplexFree
    {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (hne : 𝒜.Nonempty)
    (hfree : IsComplexFree 𝒜) (h4 : HasAtMostQuadruplePoints 𝒜) :
    2 * (concurrencyCount 𝒜 2 + concurrencyCount 𝒜 3) ≤ 3 * 𝒜.card - 3 := by
  have h𝒜C :=
    Projectivization.isProjectiveLineArrangement_baseChangeArrangement (algebraMap ℝ ℂ) h𝒜
  have hcardC := Projectivization.card_baseChangeArrangement (algebraMap ℝ ℂ) h𝒜
  have hneC : (baseChangeArrangement (algebraMap ℝ ℂ) 𝒜).Nonempty := by
    rw [← Finset.card_pos, hcardC]; exact hne.card_pos
  have h4C : HasAtMostQuadruplePoints (baseChangeArrangement (algebraMap ℝ ℂ) 𝒜) :=
    (hasAtMostQuadruplePoints_baseChangeArrangement (algebraMap ℝ ℂ) h𝒜).mpr h4
  have h := two_mul_n2_add_n3_le_of_isFree h𝒜C hneC ((isComplexFree_iff 𝒜).mp hfree) h4C
  simpa only [hcardC, Projectivization.concurrencyCount_baseChangeArrangement (algebraMap ℝ ℂ) h𝒜]
    using h

/-- Real-arrangement version of `proposition_estimDLine` for nonempty arrangements in `ℙ²_ℝ` whose
complexification in `ℙ²_ℂ` is free. -/
theorem proposition_estimDLine_real
    {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (hne : 𝒜.Nonempty)
    (hfree : IsComplexFree 𝒜) (h4 : HasAtMostQuadruplePoints 𝒜) :
    (concurrencyCount 𝒜 2 + concurrencyCount 𝒜 3 : ℤ) ≤
        ⌊(3 * (𝒜.card : ℚ) - 3) / 2⌋ ∧
      ⌈((𝒜.card : ℚ) ^ 2 - 10 * (𝒜.card : ℚ) + 9) / 12⌉ ≤
        (concurrencyCount 𝒜 4 : ℤ) := by
  have h𝒜C :=
    Projectivization.isProjectiveLineArrangement_baseChangeArrangement (algebraMap ℝ ℂ) h𝒜
  have hcardC := Projectivization.card_baseChangeArrangement (algebraMap ℝ ℂ) h𝒜
  have hneC : (baseChangeArrangement (algebraMap ℝ ℂ) 𝒜).Nonempty := by
    rw [← Finset.card_pos, hcardC]; exact hne.card_pos
  have h4C : HasAtMostQuadruplePoints (baseChangeArrangement (algebraMap ℝ ℂ) 𝒜) :=
    (hasAtMostQuadruplePoints_baseChangeArrangement (algebraMap ℝ ℂ) h𝒜).mpr h4
  have h := proposition_estimDLine_complex h𝒜C hneC ((isComplexFree_iff 𝒜).mp hfree) h4C
  simpa only [hcardC, Projectivization.concurrencyCount_baseChangeArrangement (algebraMap ℝ ℂ) h𝒜]
    using h

end FreeCombinatorialBounds

/-! ### 2. Degree bound and admissible weak combinatorics over `ℝ` -/

section RealFreeClassification

/-- Combining Melchior's inequality `3 + n₄ ≤ n₂` with the freeness estimate
`2 * (n₂ + n₃) ≤ 3 * d - 3` forces `(d - 3) * (d - 19) ≤ 0` and `3 ≤ d ≤ 19` for every non-pencil
complex-free real projective line arrangement with at most quadruple points. -/
theorem degree_le_nineteen_of_isComplexFree
    {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (hnp : IsNonPencil 𝒜)
    (hfree : IsComplexFree 𝒜) (h4 : HasAtMostQuadruplePoints 𝒜) :
    ((𝒜.card : ℤ) - 3) * ((𝒜.card : ℤ) - 19) ≤ 0 ∧ 3 ≤ 𝒜.card ∧ 𝒜.card ≤ 19 := by
  have hd3 : 3 ≤ 𝒜.card := three_le_card_of_isNonPencil h𝒜 hnp
  have hne : 𝒜.Nonempty := Finset.card_pos.mp (by omega)
  have hmel := melchior_quadruple h𝒜 hnp h4
  have hnaiveZ := naive_count_int h𝒜 hne h4
  have hsum := two_mul_n2_add_n3_le_of_isComplexFree h𝒜 hne hfree h4
  have hmelZ : 3 + (concurrencyCount 𝒜 4 : ℤ) ≤ (concurrencyCount 𝒜 2 : ℤ) := by omega
  have hsumZ : 2 * ((concurrencyCount 𝒜 2 : ℤ) + (concurrencyCount 𝒜 3 : ℤ)) ≤
      3 * (𝒜.card : ℤ) - 3 := by omega
  have hquad : ((𝒜.card : ℤ) - 3) * ((𝒜.card : ℤ) - 19) ≤ 0 := by
    have hchain : (𝒜.card : ℤ) * ((𝒜.card : ℤ) - 1) ≤ 21 * ((𝒜.card : ℤ) - 1) - 36 := by
      linarith
    linarith
  have hd19 : 𝒜.card ≤ 19 := by
    have hle : (𝒜.card : ℤ) ≤ 19 := by nlinarith
    omega
  exact ⟨hquad, hd3, hd19⟩

/-- List counterpart of `admissibleFreeRealWeakCombinatorics` used for linear-depth decidability
checks. -/
private def admissibleFreeRealList : List (ℕ × ℕ × ℕ × ℕ) :=
  [ (3, 3, 0, 0),
    (4, 3, 1, 0),
    (5, 4, 0, 1), (5, 4, 2, 0),
    (6, 3, 4, 0), (6, 6, 1, 1),
    (7, 3, 6, 0), (7, 6, 1, 2), (7, 6, 3, 1), (7, 9, 0, 2),
    (8, 4, 6, 1), (8, 7, 1, 3), (8, 7, 3, 2), (8, 10, 0, 3),
    (9, 6, 4, 3), (9, 6, 6, 2), (9, 9, 1, 4), (9, 9, 3, 3), (9, 12, 0, 4),
    (10, 6, 7, 3), (10, 9, 0, 6), (10, 9, 2, 5), (10, 9, 4, 4), (10, 12, 1, 5),
    (11, 7, 8, 4), (11, 10, 1, 7), (11, 10, 3, 6), (11, 10, 5, 5), (11, 13, 0, 7), (11, 13, 2, 6),
    (12, 9, 7, 6), (12, 12, 0, 9), (12, 12, 2, 8), (12, 12, 4, 7), (12, 15, 1, 8),
    (13, 12, 4, 9), (13, 12, 6, 8), (13, 15, 1, 10), (13, 15, 3, 9), (13, 18, 0, 10),
    (14, 13, 6, 10), (14, 16, 1, 12), (14, 16, 3, 11), (14, 19, 0, 12),
    (15, 15, 6, 12), (15, 18, 1, 14), (15, 18, 3, 13), (15, 21, 0, 14),
    (16, 18, 4, 15), (16, 21, 1, 16),
    (17, 22, 0, 19), (17, 22, 2, 18),
    (18, 24, 1, 21) ]

/-- Every entry of `admissibleFreeRealList` belongs to `admissibleFreeRealWeakCombinatorics`. -/
private lemma mem_admissibleFreeReal_of_mem_list {w : ℕ × ℕ × ℕ × ℕ}
    (hw : w ∈ admissibleFreeRealList) :
    w ∈ admissibleFreeRealWeakCombinatorics := by
  rw [admissibleFreeRealWeakCombinatorics_def]
  simp only [admissibleFreeRealList, List.mem_cons, List.not_mem_nil, or_false] at hw
  simp only [Finset.mem_insert, Finset.mem_singleton]
  exact hw

/-- Unique candidate weak-combinatorics tuple `(d, n₂, n₃, n₄)` determined by
`d = d' + 3 ∈ [3, 18]` and `n₃ ∈ [0, 8]`. -/
private def candidateTuple (d' : Fin 16) (n₃' : Fin 9) : ℕ × ℕ × ℕ × ℕ :=
  let dd := d'.1 + 3
  let u₄ := (dd * (dd - 1) - 6 - 6 * n₃'.1) / 14
  let u₂ := (dd * (dd - 1) - 6 * n₃'.1 - 12 * u₄) / 2
  (dd, u₂, n₃'.1, u₄)

/-- Boolean verification of the arithmetic implication for a single pair
`(d', n₃') ∈ Fin 16 × Fin 9`. -/
private def checkCandidate (d' : Fin 16) (n₃' : Fin 9) : Bool :=
  let w := candidateTuple d' n₃'
  !(decide (w.1 * (w.1 - 1) = 2 * w.2.1 + 6 * w.2.2.1 + 12 * w.2.2.2) &&
    decide (2 * (w.2.1 + w.2.2.1) ≤ 3 * w.1 - 3) &&
    decide (3 + w.2.2.2 ≤ w.2.1)) ||
  decide (w ∈ admissibleFreeRealList)

/-- Finite arithmetic enumeration for `3 ≤ d ≤ 18`: the naive count, the freeness bound
`2 * (n₂ + n₃) ≤ 3 * d - 3`, and Melchior's inequality `3 + n₄ ≤ n₂` force
`8 * n₃ ≤ 64 - (d - 11)²` (hence `n₃ ≤ 8`), uniquely determine `n₄` and `n₂` from `(d, n₃)`, and
confine `(d, n₂, n₃, n₄)` to the `53`-element table `admissibleFreeRealWeakCombinatorics`. -/
private lemma mem_admissibleFreeReal_of_arith {d n₂ n₃ n₄ : ℕ}
    (hd3 : 3 ≤ d) (hd18 : d ≤ 18)
    (hnaive : d * (d - 1) = 2 * n₂ + 6 * n₃ + 12 * n₄)
    (hsum : 2 * (n₂ + n₃) ≤ 3 * d - 3)
    (hmel : 3 + n₄ ≤ n₂) :
    (d, n₂, n₃, n₄) ∈ admissibleFreeRealWeakCombinatorics := by
  have hd1 : 1 ≤ d := by omega
  have hnaiveZ : (d : ℤ) * ((d : ℤ) - 1) =
      2 * (n₂ : ℤ) + 6 * (n₃ : ℤ) + 12 * (n₄ : ℤ) := by
    have h : ((d * (d - 1) : ℕ) : ℤ) =
        ((2 * n₂ + 6 * n₃ + 12 * n₄ : ℕ) : ℤ) := by exact_mod_cast hnaive
    push_cast [Nat.cast_sub hd1] at h
    exact h
  have hsumZ : 2 * ((n₂ : ℤ) + (n₃ : ℤ)) ≤ 3 * (d : ℤ) - 3 := by omega
  have hmelZ : 3 + (n₄ : ℤ) ≤ (n₂ : ℤ) := by omega
  have hn3_le : n₃ ≤ 8 := by
    have hsq : (0 : ℤ) ≤ ((d : ℤ) - 11) ^ 2 := sq_nonneg _
    have h8 : 8 * (n₃ : ℤ) ≤ 64 := by nlinarith
    omega
  have h6le : 6 + 6 * n₃ ≤ d * (d - 1) := by omega
  have hn4_eq : n₄ = (d * (d - 1) - 6 - 6 * n₃) / 14 := by
    have hlo : 14 * n₄ ≤ d * (d - 1) - 6 - 6 * n₃ := by omega
    have hhi : d * (d - 1) - 6 - 6 * n₃ < 14 * (n₄ + 1) := by
      have hsq : (0 : ℤ) ≤ ((d : ℤ) - 11) ^ 2 := sq_nonneg _
      have h6lt : 6 * ((d : ℤ) * ((d : ℤ) - 1) - 6 - 6 * (n₃ : ℤ)) <
          84 * ((n₄ : ℤ) + 1) := by nlinarith
      have hcast : ((d * (d - 1) - 6 - 6 * n₃ : ℕ) : ℤ) =
          (d : ℤ) * ((d : ℤ) - 1) - 6 - 6 * (n₃ : ℤ) := by
        have hsub : ((d * (d - 1) - (6 + 6 * n₃) : ℕ) : ℤ) =
            ((d * (d - 1) : ℕ) : ℤ) - ((6 + 6 * n₃ : ℕ) : ℤ) := Nat.cast_sub h6le
        have heq : d * (d - 1) - 6 - 6 * n₃ = d * (d - 1) - (6 + 6 * n₃) := by omega
        rw [heq, hsub]
        push_cast [Nat.cast_sub hd1]
        ring
      omega
    omega
  have hn2_eq : n₂ = (d * (d - 1) - 6 * n₃ - 12 * n₄) / 2 := by omega
  have hcheck : ∀ (d' : Fin 16) (n₃' : Fin 9), checkCandidate d' n₃' = true := by decide
  have hcand : candidateTuple ⟨d - 3, by omega⟩ ⟨n₃, by omega⟩ = (d, n₂, n₃, n₄) := by
    have hdd : d - 3 + 3 = d := by omega
    simp only [candidateTuple, hdd, ← hn4_eq, ← hn2_eq]
  have hres := hcheck ⟨d - 3, by omega⟩ ⟨n₃, by omega⟩
  simp only [checkCandidate, hcand, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, decide_eq_true_eq] at hres
  have hmem : (d, n₂, n₃, n₄) ∈ admissibleFreeRealList := by
    rcases hres with ((h1 | h2) | h3) | hmem
    · exact (h1 hnaive).elim
    · exact (h2 hsum).elim
    · exact (h3 hmel).elim
    · exact hmem
  exact mem_admissibleFreeReal_of_mem_list hmem

/-- Every non-pencil complex-free real projective line arrangement with at most quadruple
intersection points has its weak combinatorics `(d, n₂, n₃, n₄)` in the `53`-element table
`admissibleFreeRealWeakCombinatorics`. -/
theorem theorem_thExists
    {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (hnp : IsNonPencil 𝒜)
    (hfree : IsComplexFree 𝒜) (h4 : HasAtMostQuadruplePoints 𝒜) :
    weakCombinatorics 𝒜 ∈ admissibleFreeRealWeakCombinatorics := by
  obtain ⟨-, hd3, hd19⟩ := degree_le_nineteen_of_isComplexFree h𝒜 hnp hfree h4
  have hne : 𝒜.Nonempty := Finset.card_pos.mp (by omega)
  have hmel := melchior_quadruple h𝒜 hnp h4
  have hnaive := naive_count_of_hasAtMostQuadruplePoints h𝒜 h4
  have hsum := two_mul_n2_add_n3_le_of_isComplexFree h𝒜 hne hfree h4
  by_cases hd18 : 𝒜.card ≤ 18
  · rw [weakCombinatorics_def]
    exact mem_admissibleFreeReal_of_arith hd3 hd18 hnaive hsum hmel
  · have hd_eq : 𝒜.card = 19 := by omega
    rw [hd_eq] at hnaive hsum
    have hn2 : concurrencyCount 𝒜 2 = 27 := by omega
    have hn3 : concurrencyCount 𝒜 3 = 0 := by omega
    have hn4 : concurrencyCount 𝒜 4 = 24 := by omega
    have hsimp : IsSimplicialLineArrangement 𝒜 :=
      (isSimplicialLineArrangement_iff_quadruple h𝒜 hnp h4).mpr (by omega)
    have h4le := four_le_n3_of_simplicial_quadruple h𝒜 hnp h4 (by omega) hsimp
    omega

/-- Specialization of `theorem_thExists` to projective line arrangements that are already free
over `ℝ`. -/
theorem theorem_thExists_of_isFreeLineArrangement
    {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (hnp : IsNonPencil 𝒜)
    (hfree : IsFreeLineArrangement 𝒜) (h4 : HasAtMostQuadruplePoints 𝒜) :
    weakCombinatorics 𝒜 ∈ admissibleFreeRealWeakCombinatorics :=
  theorem_thExists h𝒜 hnp (isComplexFree_of_isFreeLineArrangement h𝒜 hfree) h4

/-- Every complex-free real projective line arrangement with at most quadruple intersection points
has at most `18` lines. -/
theorem theorem_A
    {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (hfree : IsComplexFree 𝒜)
    (h4 : HasAtMostQuadruplePoints 𝒜) :
    𝒜.card ≤ 18 := by
  by_cases hnp : IsNonPencil 𝒜
  · have hw := degree_le_eighteen_of_mem_admissibleFreeReal (theorem_thExists h𝒜 hnp hfree h4)
    rwa [weakCombinatorics_def] at hw
  · classical
    rw [isNonPencil_iff, not_not] at hnp
    obtain ⟨p, hp⟩ := hnp
    have hmult : pointMultiplicity 𝒜 p = 𝒜.card := by
      rw [Projectivization.pointMultiplicity_def, Finset.filter_true_of_mem fun L hL ↦ hp L hL]
    have hle := (hasAtMostQuadruplePoints_iff 𝒜).mp h4 p
    omega

/-- Specialization of `theorem_A` to projective line arrangements that are already free
over `ℝ`. -/
theorem theorem_A_of_isFreeLineArrangement
    {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (hfree : IsFreeLineArrangement 𝒜)
    (h4 : HasAtMostQuadruplePoints 𝒜) :
    𝒜.card ≤ 18 :=
  theorem_A h𝒜 (isComplexFree_of_isFreeLineArrangement h𝒜 hfree) h4

end RealFreeClassification

/-! ### 3. Non-vacuity witness -/

section Witness

/-- Non-vacuity witness: base-changing the rational coordinate triangle to `ℝ` yields a nonempty,
non-pencil, real-free and complex-free projective line arrangement with at most quadruple
intersection points and weak combinatorics `(3, 3, 0, 0)`, jointly inhabiting the hypotheses of
`proposition_estimDLine`, `proposition_estimDLine_real`, `degree_le_nineteen_of_isComplexFree`,
`theorem_thExists`, and `theorem_A`. -/
theorem exists_free_real_quadruple_witness :
    ∃ 𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ)),
      IsProjectiveLineArrangement 𝒜 ∧ 𝒜.Nonempty ∧ IsNonPencil 𝒜 ∧
        IsFreeLineArrangement 𝒜 ∧ IsComplexFree 𝒜 ∧
        HasAtMostQuadruplePoints 𝒜 ∧ weakCombinatorics 𝒜 = (3, 3, 0, 0) := by
  classical
  obtain ⟨𝒜ℚ, h𝒜ℚ, hcardℚ, hfreeℚ, -, htauℚ, -, -⟩ :=
    Projectivization.exists_free_triangle_planeTjurina_witness
  let 𝒜 := baseChangeArrangement (algebraMap ℚ ℝ) 𝒜ℚ
  have h𝒜 : IsProjectiveLineArrangement 𝒜 :=
    Projectivization.isProjectiveLineArrangement_baseChangeArrangement (algebraMap ℚ ℝ) h𝒜ℚ
  have hcard : 𝒜.card = 3 := by
    rw [Projectivization.card_baseChangeArrangement (algebraMap ℚ ℝ) h𝒜ℚ, hcardℚ]
  have hne : 𝒜.Nonempty := Finset.card_pos.mp (by omega)
  have hfree : IsFreeLineArrangement 𝒜 :=
    Projectivization.isFreeLineArrangement_baseChangeArrangement (algebraMap ℚ ℝ) h𝒜ℚ hfreeℚ
  have hcf : IsComplexFree 𝒜 := isComplexFree_of_isFreeLineArrangement h𝒜 hfree
  have h4 : HasAtMostQuadruplePoints 𝒜 := by
    rw [hasAtMostQuadruplePoints_iff]
    intro p
    have hle := Projectivization.pointMultiplicity_le_card 𝒜 p
    omega
  have htau : totalTjurinaNumber 𝒜 = 3 := by
    rw [Projectivization.totalTjurinaNumber_baseChangeArrangement (algebraMap ℚ ℝ) h𝒜ℚ, htauℚ]
  have hnp : IsNonPencil 𝒜 := by
    rw [isNonPencil_iff]
    rintro ⟨p, hp⟩
    have hmult : pointMultiplicity 𝒜 p = 3 := by
      rw [Projectivization.pointMultiplicity_def,
        Finset.filter_true_of_mem fun L hL ↦ hp L hL, hcard]
    have hpSing : p ∈ singularPoints 𝒜 :=
      (Projectivization.mem_singularPoints_iff h𝒜 p).mpr (by omega)
    have hle : (pointMultiplicity 𝒜 p - 1) ^ 2 ≤ totalTjurinaNumber 𝒜 := by
      rw [Projectivization.totalTjurinaNumber_def]
      exact Finset.single_le_sum (f := fun q ↦ (pointMultiplicity 𝒜 q - 1) ^ 2)
        (fun _ _ ↦ Nat.zero_le _) hpSing
    rw [hmult] at hle
    omega
  have hnaive := naive_count_of_hasAtMostQuadruplePoints h𝒜 h4
  have htau4 := totalTjurinaNumber_of_hasAtMostQuadruplePoints h4
  rw [hcard] at hnaive
  rw [htau] at htau4
  have hw : weakCombinatorics 𝒜 = (3, 3, 0, 0) := by
    rw [weakCombinatorics_def, hcard]
    have hn2 : concurrencyCount 𝒜 2 = 3 := by omega
    have hn3 : concurrencyCount 𝒜 3 = 0 := by omega
    have hn4 : concurrencyCount 𝒜 4 = 0 := by omega
    simp only [hn2, hn3, hn4]
  exact ⟨𝒜, h𝒜, hne, hnp, hfree, hcf, h4, hw⟩

end Witness

end Papers.arxiv_2504_05872
