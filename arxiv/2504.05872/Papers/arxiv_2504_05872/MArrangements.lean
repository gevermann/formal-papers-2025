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
public import Papers.arxiv_2504_05872.FreeArrangements
public import Papers.arxiv_2504_05872.MNonRealizability

import Mathlib.Combinatorics.Configuration
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Classification and Realizations of Real `M`-Line Arrangements

Formalization of Section 4 (`Proposition cm2`, the `12` admissible weak combinatorics, the
simpliciality corollary, and the three explicit real simplicial realizations) together with
**Theorem B** of Marek Janasz and Izabela Leśniak, *"On free line arrangements with double, triple
and quadruple points"* (`arXiv:2504.05872`), all proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `n2_add_n3_eq_of_mLine_odd`, `n2_add_n3_eq_of_mLine_even`, `two_mul_n2_add_n3_le_of_isMLine`:
  exact concurrency-sum identities for `M`-line arrangements over any field `K`.
* `proposition_cm2_odd`, `proposition_cm2_even`, `proposition_cm2`, `proposition_cm2_complex`:
  weak-combinatorics bounds `n₂ + n₃ ≤ 3m`, `⌈(3m² - 12m + 1) / 9⌉ ≤ n₄` (odd `d = 2m + 1 ≥ 5`)
  and `n₂ + n₃ ≤ ⌊(6m - 3) / 2⌋`, `⌈(m² - 5m + 3) / 3⌉ ≤ n₄` (even `d = 2m ≥ 6`).
* `admissibleMLineOddWeakCombinatorics`, `admissibleMLineEvenWeakCombinatorics`,
  `proposition_admissible_mLine_odd`, `proposition_admissible_mLine_even`,
  `proposition_admissible_mLine`: enumeration of the `12` admissible weak combinatorics for
  non-pencil real `M`-line arrangements (`10` odd-degree and `2` even-degree).
* `theorem_B`, `corollary_mLine_simplicial`: every non-pencil real `M`-line arrangement is
  simplicial and has weak combinatorics in `{(5, 4, 0, 1), (9, 6, 4, 3), (13, 12, 4, 9)}`.
* `nearPencilFive`, `arrangementA9_1`, `arrangementA13_2`,
  `nearPencilFive_witness`, `arrangementA9_1_witness`, `arrangementA13_2_witness`,
  `exists_realization_of_mem_realizableMLineWeakCombinatorics`: explicit real simplicial `M`-line
  realizations of all three weak combinatorics `(5; 4, 0, 1)`, `(9; 6, 4, 3)`, and
  `(13; 12, 4, 9)`.

## Source correspondence

Corresponds to `source.tex` (`arXiv:2504.05872`):
* Section 1 (`source.tex:105-108`, Theorem B): `theorem_B`.
* Section 4 (`source.tex:281-313`): `proposition_cm2_odd`, `proposition_cm2_even`,
  `proposition_cm2`, `proposition_cm2_complex`.
* Section 4 (`source.tex:314-343`): `admissibleMLineOddWeakCombinatorics`,
  `admissibleMLineEvenWeakCombinatorics`, `proposition_admissible_mLine_odd`,
  `proposition_admissible_mLine_even`, `proposition_admissible_mLine`.
* Section 4 (`source.tex:375-378`): `nearPencilFive_witness`, `arrangementA9_1_witness`,
  `arrangementA13_2_witness`, `exists_realization_of_mem_realizableMLineWeakCombinatorics`,
  `corollary_mLine_simplicial`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_05872

open scoped LinearAlgebra.Projectivization
open Projectivization (IsProjectiveLineArrangement pointMultiplicity singularPoints
  concurrencyCount dualLine dualLineArrangement IsSimplicialLineArrangement)

/-! ### 1. Combinatorial bounds for `M`-line arrangements (Proposition `cm2`) -/

section MLineBounds

variable {K : Type*} [Field K]

/-- For an odd-degree `M`-line arrangement (`d = 2m + 1`, `m ≥ 2`), combining the naive count with
`τ = 3m² + 1` yields the exact identity `n₂ + n₃ = 3m - 2`. -/
theorem n2_add_n3_eq_of_mLine_odd
    {𝒜 : Finset (Projectivization.Subspace K (Fin 3 → K))} {m : ℕ}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (hM : IsMLineArrangement 𝒜)
    (hm : 2 ≤ m) (hcard : 𝒜.card = 2 * m + 1) :
    concurrencyCount 𝒜 2 + concurrencyCount 𝒜 3 = 3 * m - 2 := by
  obtain ⟨h4, htau⟩ := (isMLineArrangement_odd_iff hm hcard).mp hM
  have hnaive := naive_count_of_hasAtMostQuadruplePoints h𝒜 h4
  rw [hcard] at hnaive
  have hsq : (2 * m + 1) * (2 * m + 1 - 1) = 4 * m ^ 2 + 2 * m := by
    have h1 : 2 * m + 1 - 1 = 2 * m := by omega
    rw [h1]; ring
  rw [hsq] at hnaive
  omega

/-- For an even-degree `M`-line arrangement (`d = 2m`, `m ≥ 2`), combining the naive count with
`τ = 3m² - 3m + 3` yields the exact identity `n₂ + n₃ = 3m - 6`. -/
theorem n2_add_n3_eq_of_mLine_even
    {𝒜 : Finset (Projectivization.Subspace K (Fin 3 → K))} {m : ℕ}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (hM : IsMLineArrangement 𝒜)
    (hm : 2 ≤ m) (hcard : 𝒜.card = 2 * m) :
    concurrencyCount 𝒜 2 + concurrencyCount 𝒜 3 = 3 * m - 6 := by
  obtain ⟨h4, htau⟩ := (isMLineArrangement_even_iff hm hcard).mp hM
  have hnaive := naive_count_of_hasAtMostQuadruplePoints h𝒜 h4
  rw [hcard] at hnaive
  have hsq : 2 * m * (2 * m - 1) + 2 * m = 4 * m ^ 2 := by
    have h1 : 1 ≤ 2 * m := by omega
    zify [h1]; ring
  have h3m : 3 * m ≤ 3 * m ^ 2 := by nlinarith
  omega

/-- Every `M`-line arrangement over any field `K` satisfies `2 * (n₂ + n₃) ≤ 3 * d - 3`. -/
theorem two_mul_n2_add_n3_le_of_isMLine
    {𝒜 : Finset (Projectivization.Subspace K (Fin 3 → K))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (hM : IsMLineArrangement 𝒜) :
    2 * (concurrencyCount 𝒜 2 + concurrencyCount 𝒜 3) ≤ 3 * 𝒜.card - 3 := by
  rcases ((isMLineArrangement_iff 𝒜).mp hM).2 with ⟨m, hm, hcard, _⟩ | ⟨m, hm, hcard, _⟩
  · have hsum := n2_add_n3_eq_of_mLine_odd h𝒜 hM hm hcard
    omega
  · have hsum := n2_add_n3_eq_of_mLine_even h𝒜 hM hm hcard
    omega

/-- Part a) of Proposition `cm2`: for an `M`-line arrangement of odd degree `d = 2m + 1 ≥ 5`,
`n₂ + n₃ ≤ 3m` and `⌈(3m² - 12m + 1) / 9⌉ ≤ n₄`. -/
theorem proposition_cm2_odd
    {𝒜 : Finset (Projectivization.Subspace K (Fin 3 → K))} {m : ℕ}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (hM : IsMLineArrangement 𝒜)
    (hm : 2 ≤ m) (hcard : 𝒜.card = 2 * m + 1) :
    concurrencyCount 𝒜 2 + concurrencyCount 𝒜 3 ≤ 3 * m ∧
      ⌈(3 * (m : ℚ) ^ 2 - 12 * (m : ℚ) + 1) / 9⌉ ≤ (concurrencyCount 𝒜 4 : ℤ) := by
  obtain ⟨_, htau⟩ := (isMLineArrangement_odd_iff hm hcard).mp hM
  have hsum := n2_add_n3_eq_of_mLine_odd h𝒜 hM hm hcard
  refine ⟨by omega, ?_⟩
  rw [Int.ceil_le]
  have hn4Z : 3 * (m : ℤ) ^ 2 - 12 * (m : ℤ) + 1 ≤ 9 * (concurrencyCount 𝒜 4 : ℤ) := by
    have htauZ : (concurrencyCount 𝒜 2 : ℤ) + 4 * (concurrencyCount 𝒜 3 : ℤ) +
        9 * (concurrencyCount 𝒜 4 : ℤ) = 3 * (m : ℤ) ^ 2 + 1 := by exact_mod_cast htau
    have hsumZ : (concurrencyCount 𝒜 2 : ℤ) + (concurrencyCount 𝒜 3 : ℤ) ≤ 3 * (m : ℤ) := by
      omega
    linarith
  have hn4Q : 3 * (m : ℚ) ^ 2 - 12 * (m : ℚ) + 1 ≤ 9 * (concurrencyCount 𝒜 4 : ℚ) := by
    exact_mod_cast hn4Z
  push_cast
  linarith

/-- Part b) of Proposition `cm2`: for an `M`-line arrangement of even degree `d = 2m ≥ 6`,
`n₂ + n₃ ≤ ⌊(6m - 3) / 2⌋` and `⌈(m² - 5m + 3) / 3⌉ ≤ n₄`. -/
theorem proposition_cm2_even
    {𝒜 : Finset (Projectivization.Subspace K (Fin 3 → K))} {m : ℕ}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (hM : IsMLineArrangement 𝒜)
    (hm : 3 ≤ m) (hcard : 𝒜.card = 2 * m) :
    (concurrencyCount 𝒜 2 + concurrencyCount 𝒜 3 : ℤ) ≤ ⌊(6 * (m : ℚ) - 3) / 2⌋ ∧
      ⌈((m : ℚ) ^ 2 - 5 * (m : ℚ) + 3) / 3⌉ ≤ (concurrencyCount 𝒜 4 : ℤ) := by
  have hm2 : 2 ≤ m := by omega
  obtain ⟨_, htau⟩ := (isMLineArrangement_even_iff hm2 hcard).mp hM
  have hsum := n2_add_n3_eq_of_mLine_even h𝒜 hM hm2 hcard
  have hsumZ : 2 * ((concurrencyCount 𝒜 2 : ℤ) + (concurrencyCount 𝒜 3 : ℤ)) ≤
      6 * (m : ℤ) - 3 := by omega
  constructor
  · rw [Int.le_floor]
    have hsumQ : (2 : ℚ) * ((concurrencyCount 𝒜 2 : ℚ) + (concurrencyCount 𝒜 3 : ℚ)) ≤
        6 * (m : ℚ) - 3 := by exact_mod_cast hsumZ
    push_cast
    linarith
  · rw [Int.ceil_le]
    have h3m : 3 * m ≤ 3 * m ^ 2 := by nlinarith
    have htauZ : (concurrencyCount 𝒜 2 : ℤ) + 4 * (concurrencyCount 𝒜 3 : ℤ) +
        9 * (concurrencyCount 𝒜 4 : ℤ) = 3 * (m : ℤ) ^ 2 - 3 * (m : ℤ) + 3 := by
      have h : ((concurrencyCount 𝒜 2 + 4 * concurrencyCount 𝒜 3 +
          9 * concurrencyCount 𝒜 4 : ℕ) : ℤ) = ((3 * m ^ 2 - 3 * m + 3 : ℕ) : ℤ) := by
        exact_mod_cast htau
      push_cast [Nat.cast_sub h3m] at h
      exact h
    have hn4Z : (m : ℤ) ^ 2 - 5 * (m : ℤ) + 3 ≤ 3 * (concurrencyCount 𝒜 4 : ℤ) := by linarith
    have hn4Q : (m : ℚ) ^ 2 - 5 * (m : ℚ) + 3 ≤ 3 * (concurrencyCount 𝒜 4 : ℚ) := by
      exact_mod_cast hn4Z
    push_cast
    linarith

/-- **Proposition `cm2`** (`source.tex:281-297`) over an arbitrary
field `K`: weak-combinatorics estimates for odd-degree (`d = 2m + 1 ≥ 5`) and even-degree
(`d = 2m ≥ 6`) `M`-line arrangements. -/
theorem proposition_cm2
    {𝒜 : Finset (Projectivization.Subspace K (Fin 3 → K))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (hM : IsMLineArrangement 𝒜) :
    (∀ m : ℕ, 2 ≤ m → 𝒜.card = 2 * m + 1 →
      concurrencyCount 𝒜 2 + concurrencyCount 𝒜 3 ≤ 3 * m ∧
        ⌈(3 * (m : ℚ) ^ 2 - 12 * (m : ℚ) + 1) / 9⌉ ≤ (concurrencyCount 𝒜 4 : ℤ)) ∧
    (∀ m : ℕ, 3 ≤ m → 𝒜.card = 2 * m →
      (concurrencyCount 𝒜 2 + concurrencyCount 𝒜 3 : ℤ) ≤ ⌊(6 * (m : ℚ) - 3) / 2⌋ ∧
        ⌈((m : ℚ) ^ 2 - 5 * (m : ℚ) + 3) / 3⌉ ≤ (concurrencyCount 𝒜 4 : ℤ)) :=
  ⟨fun _ hm hcard ↦ proposition_cm2_odd h𝒜 hM hm hcard,
   fun _ hm hcard ↦ proposition_cm2_even h𝒜 hM hm hcard⟩

/-- Complex specialization of `proposition_cm2` on `ℙ²_ℂ`. -/
theorem proposition_cm2_complex
    {𝒜 : Finset (Projectivization.Subspace ℂ (Fin 3 → ℂ))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (hM : IsMLineArrangement 𝒜) :
    (∀ m : ℕ, 2 ≤ m → 𝒜.card = 2 * m + 1 →
      concurrencyCount 𝒜 2 + concurrencyCount 𝒜 3 ≤ 3 * m ∧
        ⌈(3 * (m : ℚ) ^ 2 - 12 * (m : ℚ) + 1) / 9⌉ ≤ (concurrencyCount 𝒜 4 : ℤ)) ∧
    (∀ m : ℕ, 3 ≤ m → 𝒜.card = 2 * m →
      (concurrencyCount 𝒜 2 + concurrencyCount 𝒜 3 : ℤ) ≤ ⌊(6 * (m : ℚ) - 3) / 2⌋ ∧
        ⌈((m : ℚ) ^ 2 - 5 * (m : ℚ) + 3) / 3⌉ ≤ (concurrencyCount 𝒜 4 : ℤ)) :=
  proposition_cm2 h𝒜 hM

end MLineBounds

/-! ### 2. Admissible `M`-line combinatorics, Theorem B, and simpliciality corollary -/

section Classification

/-- The `10` admissible odd-degree weak combinatorics for real `M`-line arrangements. -/
def admissibleMLineOddWeakCombinatorics : Finset (ℕ × ℕ × ℕ × ℕ) :=
  { (5, 4, 0, 1), (7, 6, 1, 2), (9, 6, 4, 3), (9, 9, 1, 4), (11, 10, 3, 6),
    (11, 13, 0, 7), (13, 12, 4, 9), (13, 15, 1, 10), (15, 18, 1, 14), (17, 22, 0, 19) }

/-- Definitional expansion of `admissibleMLineOddWeakCombinatorics`. -/
theorem admissibleMLineOddWeakCombinatorics_def :
    admissibleMLineOddWeakCombinatorics =
      { (5, 4, 0, 1), (7, 6, 1, 2), (9, 6, 4, 3), (9, 9, 1, 4), (11, 10, 3, 6),
        (11, 13, 0, 7), (13, 12, 4, 9), (13, 15, 1, 10), (15, 18, 1, 14),
        (17, 22, 0, 19) } := by rfl

/-- The `2` admissible even-degree weak combinatorics for real `M`-line arrangements. -/
def admissibleMLineEvenWeakCombinatorics : Finset (ℕ × ℕ × ℕ × ℕ) :=
  { (10, 9, 0, 6), (12, 12, 0, 9) }

/-- Definitional expansion of `admissibleMLineEvenWeakCombinatorics`. -/
theorem admissibleMLineEvenWeakCombinatorics_def :
    admissibleMLineEvenWeakCombinatorics = { (10, 9, 0, 6), (12, 12, 0, 9) } := by rfl

/-- `admissibleMLineWeakCombinatorics` is the union of the `10` odd-degree and `2` even-degree
admissible tuples. -/
theorem admissibleMLineWeakCombinatorics_eq_odd_union_even :
    admissibleMLineWeakCombinatorics =
      admissibleMLineOddWeakCombinatorics ∪ admissibleMLineEvenWeakCombinatorics := by
  rw [admissibleMLineWeakCombinatorics_def, admissibleMLineOddWeakCombinatorics_def,
    admissibleMLineEvenWeakCombinatorics_def]
  decide

/-- Finite enumeration of all odd-degree `M`-line tuples (`d = 2m + 1`, `2 ≤ m ≤ 8`) satisfying
the naive count, `τ = 3m² + 1`, and Melchior's inequality `3 + n₄ ≤ n₂`. -/
private lemma mem_admissibleMLineOdd_of_arith {m n₂ n₃ n₄ : ℕ}
    (hm2 : 2 ≤ m) (hm8 : m ≤ 8)
    (hnaive : (2 * m + 1) * (2 * m) = 2 * n₂ + 6 * n₃ + 12 * n₄)
    (htau : n₂ + 4 * n₃ + 9 * n₄ = 3 * m ^ 2 + 1)
    (hmel : 3 + n₄ ≤ n₂) :
    (2 * m + 1, n₂, n₃, n₄) ∈ admissibleMLineOddWeakCombinatorics := by
  have hsq : (2 * m + 1) * (2 * m) = 4 * m ^ 2 + 2 * m := by ring
  have hm_le : m ≤ m ^ 2 := by nlinarith
  have hsum : n₂ + n₃ = 3 * m - 2 := by omega
  have h3n4 : 3 * n₄ = m ^ 2 - m + 1 - n₃ := by omega
  have hn3_le : n₃ ≤ 22 := by omega
  have hcheck : ∀ (m' : Fin 7) (n₃' : Fin 23),
      let mm := m'.1 + 2
      let u₂ := 3 * mm - 2 - n₃'.1
      let u₄ := (mm ^ 2 - mm + 1 - n₃'.1) / 3
      !(decide ((2 * mm + 1) * (2 * mm) = 2 * u₂ + 6 * n₃'.1 + 12 * u₄) &&
        decide (u₂ + 4 * n₃'.1 + 9 * u₄ = 3 * mm ^ 2 + 1) &&
        decide (3 + u₄ ≤ u₂)) ||
      decide ((2 * mm + 1, u₂, n₃'.1, u₄) ∈ admissibleMLineOddWeakCombinatorics) := by decide
  have hres := hcheck ⟨m - 2, by omega⟩ ⟨n₃, by omega⟩
  have hm_eq : m - 2 + 2 = m := by omega
  have hn2_eq : 3 * m - 2 - n₃ = n₂ := by omega
  have hn4_eq : (m ^ 2 - m + 1 - n₃) / 3 = n₄ := by omega
  simp only [hm_eq, hn2_eq, hn4_eq, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, decide_eq_true_eq] at hres
  rcases hres with ((h1 | h2) | h3) | hmem
  · exact (h1 hnaive).elim
  · exact (h2 htau).elim
  · exact (h3 hmel).elim
  · exact hmem

/-- Finite enumeration of all even-degree `M`-line tuples (`d = 2m`, `2 ≤ m ≤ 9`) satisfying the
naive count, `τ = 3m² - 3m + 3`, and Melchior's inequality `3 + n₄ ≤ n₂`. -/
private lemma mem_admissibleMLineEven_of_arith {m n₂ n₃ n₄ : ℕ}
    (hm2 : 2 ≤ m) (hm9 : m ≤ 9)
    (hnaive : 2 * m * (2 * m - 1) = 2 * n₂ + 6 * n₃ + 12 * n₄)
    (htau : n₂ + 4 * n₃ + 9 * n₄ = 3 * m ^ 2 - 3 * m + 3)
    (hmel : 3 + n₄ ≤ n₂) :
    (2 * m, n₂, n₃, n₄) ∈ admissibleMLineEvenWeakCombinatorics := by
  have hsq : 2 * m * (2 * m - 1) = 4 * m ^ 2 - 2 * m := by
    have h1 : 1 ≤ 2 * m := by omega
    have h2 : 2 * m ≤ 4 * m ^ 2 := by nlinarith
    zify [h1, h2]; ring
  rw [hsq] at hnaive
  have h3m : 3 * m ≤ 3 * m ^ 2 := by nlinarith
  have hsum : n₂ + n₃ = 3 * m - 6 := by omega
  have hn3_le : n₃ ≤ 21 := by omega
  have hcheck : ∀ (m' : Fin 8) (n₃' : Fin 22),
      let mm := m'.1 + 2
      let u₂ := 3 * mm - 6 - n₃'.1
      let u₄ := (mm ^ 2 - 2 * mm + 3 - n₃'.1) / 3
      !(decide (4 * mm ^ 2 - 2 * mm = 2 * u₂ + 6 * n₃'.1 + 12 * u₄) &&
        decide (u₂ + 4 * n₃'.1 + 9 * u₄ = 3 * mm ^ 2 - 3 * mm + 3) &&
        decide (3 + u₄ ≤ u₂)) ||
      decide ((2 * mm, u₂, n₃'.1, u₄) ∈ admissibleMLineEvenWeakCombinatorics) := by decide
  have hres := hcheck ⟨m - 2, by omega⟩ ⟨n₃, by omega⟩
  have hm_eq : m - 2 + 2 = m := by omega
  have hn2_eq : 3 * m - 6 - n₃ = n₂ := by omega
  have h3n4 : 3 * n₄ = m ^ 2 - 2 * m + 3 - n₃ := by
    have hm2_le : 2 * m ≤ m ^ 2 := by nlinarith
    omega
  have hn4_eq : (m ^ 2 - 2 * m + 3 - n₃) / 3 = n₄ := by omega
  simp only [hm_eq, hn2_eq, hn4_eq, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, decide_eq_true_eq] at hres
  rcases hres with ((h1 | h2) | h3) | hmem
  · exact (h1 hnaive).elim
  · exact (h2 htau).elim
  · exact (h3 hmel).elim
  · exact hmem

/-- Every non-pencil real `M`-line arrangement of odd degree has weak combinatorics in the
`10`-element set `admissibleMLineOddWeakCombinatorics`. -/
theorem proposition_admissible_mLine_odd
    {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (hnp : IsNonPencil 𝒜)
    (hM : IsMLineArrangement 𝒜) (hodd : Odd 𝒜.card) :
    weakCombinatorics 𝒜 ∈ admissibleMLineOddWeakCombinatorics := by
  rcases ((isMLineArrangement_iff 𝒜).mp hM).2 with ⟨m, hm, hcard, _⟩ | ⟨m, _, hcard, _⟩
  · obtain ⟨h4, htau⟩ := (isMLineArrangement_odd_iff hm hcard).mp hM
    have hnaive := naive_count_of_hasAtMostQuadruplePoints h𝒜 h4
    have hmel := melchior_quadruple h𝒜 hnp h4
    have hsum := n2_add_n3_eq_of_mLine_odd h𝒜 hM hm hcard
    rw [hcard] at hnaive
    have hpred : 2 * m + 1 - 1 = 2 * m := by omega
    rw [hpred] at hnaive
    have hm8 : m ≤ 8 := by
      have hsq : (2 * m + 1) * (2 * m) = 4 * m ^ 2 + 2 * m := by ring
      rw [hsq] at hnaive
      have hmelZ : 3 + (concurrencyCount 𝒜 4 : ℤ) ≤ (concurrencyCount 𝒜 2 : ℤ) := by omega
      have hsumZ : (concurrencyCount 𝒜 2 : ℤ) + (concurrencyCount 𝒜 3 : ℤ) =
          3 * (m : ℤ) - 2 := by omega
      have htauZ : (concurrencyCount 𝒜 2 : ℤ) + 4 * (concurrencyCount 𝒜 3 : ℤ) +
          9 * (concurrencyCount 𝒜 4 : ℤ) = 3 * (m : ℤ) ^ 2 + 1 := by exact_mod_cast htau
      have hquad : (m : ℤ) ^ 2 - 10 * (m : ℤ) + 12 ≤ 0 := by linarith
      have hmZ : (m : ℤ) ≤ 8 := by nlinarith
      omega
    rw [weakCombinatorics_def, hcard]
    exact mem_admissibleMLineOdd_of_arith hm hm8 hnaive htau hmel
  · rcases hodd with ⟨k, hk⟩; omega

/-- Every non-pencil real `M`-line arrangement of even degree has weak combinatorics in the
`2`-element set `admissibleMLineEvenWeakCombinatorics = {(10, 9, 0, 6), (12, 12, 0, 9)}`. -/
theorem proposition_admissible_mLine_even
    {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (hnp : IsNonPencil 𝒜)
    (hM : IsMLineArrangement 𝒜) (heven : Even 𝒜.card) :
    weakCombinatorics 𝒜 ∈ admissibleMLineEvenWeakCombinatorics := by
  rcases ((isMLineArrangement_iff 𝒜).mp hM).2 with ⟨m, _, hcard, _⟩ | ⟨m, hm, hcard, _⟩
  · rcases heven with ⟨k, hk⟩; omega
  · obtain ⟨h4, htau⟩ := (isMLineArrangement_even_iff hm hcard).mp hM
    have hnaive := naive_count_of_hasAtMostQuadruplePoints h𝒜 h4
    have hmel := melchior_quadruple h𝒜 hnp h4
    have hsum := n2_add_n3_eq_of_mLine_even h𝒜 hM hm hcard
    rw [hcard] at hnaive
    have hm9 : m ≤ 9 := by
      have h3m : 3 * m ≤ 3 * m ^ 2 := by nlinarith
      have hmelZ : 3 + (concurrencyCount 𝒜 4 : ℤ) ≤ (concurrencyCount 𝒜 2 : ℤ) := by omega
      have hsumZ : (concurrencyCount 𝒜 2 : ℤ) + (concurrencyCount 𝒜 3 : ℤ) =
          3 * (m : ℤ) - 6 := by omega
      have htauZ : (concurrencyCount 𝒜 2 : ℤ) + 4 * (concurrencyCount 𝒜 3 : ℤ) +
          9 * (concurrencyCount 𝒜 4 : ℤ) = 3 * (m : ℤ) ^ 2 - 3 * (m : ℤ) + 3 := by
        have h : ((concurrencyCount 𝒜 2 + 4 * concurrencyCount 𝒜 3 +
            9 * concurrencyCount 𝒜 4 : ℕ) : ℤ) = ((3 * m ^ 2 - 3 * m + 3 : ℕ) : ℤ) := by
          exact_mod_cast htau
        push_cast [Nat.cast_sub h3m] at h
        exact h
      have hquad : (m : ℤ) ^ 2 - 11 * (m : ℤ) + 24 ≤ 0 := by linarith
      have hmZ : (m : ℤ) ≤ 9 := by nlinarith
      omega
    rw [weakCombinatorics_def, hcard]
    exact mem_admissibleMLineEven_of_arith hm hm9 hnaive htau hmel

/-- **Proposition** (`source.tex:314-319`): every non-pencil real
`M`-line arrangement has weak combinatorics in the `12`-element set
`admissibleMLineWeakCombinatorics`. -/
theorem proposition_admissible_mLine
    {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (hnp : IsNonPencil 𝒜)
    (hM : IsMLineArrangement 𝒜) :
    weakCombinatorics 𝒜 ∈ admissibleMLineWeakCombinatorics := by
  rw [admissibleMLineWeakCombinatorics_eq_odd_union_even, Finset.mem_union]
  rcases Nat.even_or_odd 𝒜.card with heven | hodd
  · exact Or.inr (proposition_admissible_mLine_even h𝒜 hnp hM heven)
  · exact Or.inl (proposition_admissible_mLine_odd h𝒜 hnp hM hodd)

/-- **Theorem B** (`source.tex:105-108`): every non-pencil real
`M`-line arrangement is simplicial and has weak combinatorics in
`{(5, 4, 0, 1), (9, 6, 4, 3), (13, 12, 4, 9)}`. -/
theorem theorem_B
    {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (hnp : IsNonPencil 𝒜)
    (hM : IsMLineArrangement 𝒜) :
    IsSimplicialLineArrangement 𝒜 ∧
      weakCombinatorics 𝒜 ∈ realizableMLineWeakCombinatorics := by
  have h4 : HasAtMostQuadruplePoints 𝒜 := ((isMLineArrangement_iff 𝒜).mp hM).1
  have hadm := proposition_admissible_mLine h𝒜 hnp hM
  have hnot := theorem_classy h𝒜 h4
  rw [admissibleMLineWeakCombinatorics_eq_union, Finset.mem_union] at hadm
  have hreal : weakCombinatorics 𝒜 ∈ realizableMLineWeakCombinatorics :=
    hadm.resolve_right hnot
  refine ⟨?_, hreal⟩
  rw [isSimplicialLineArrangement_iff_quadruple h𝒜 hnp h4]
  rw [realizableMLineWeakCombinatorics_def, weakCombinatorics_def] at hreal
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hreal
  rcases hreal with ⟨_, h2, _, h4'⟩ | ⟨_, h2, _, h4'⟩ | ⟨_, h2, _, h4'⟩ <;> omega

/-- **Corollary** (`source.tex:376-378`): every non-pencil real
`M`-line arrangement is simplicial. -/
theorem corollary_mLine_simplicial
    {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (hnp : IsNonPencil 𝒜)
    (hM : IsMLineArrangement 𝒜) :
    IsSimplicialLineArrangement 𝒜 :=
  (theorem_B h𝒜 hnp hM).1

end Classification

/-! ### 3. Explicit real simplicial realizations of `(5; 4, 0, 1)`, `(9; 6, 4, 3)`, `(13; 12, 4, 9)`
-/

section Realizations

private def intDot (a b : Fin 3 → ℤ) : ℤ :=
  a 0 * b 0 + a 1 * b 1 + a 2 * b 2

private def intCross (a b : Fin 3 → ℤ) : Fin 3 → ℤ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

private def castVec (a : Fin 3 → ℤ) : Fin 3 → ℝ :=
  fun i ↦ (a i : ℝ)

private lemma castVec_ne_zero {a : Fin 3 → ℤ} (ha : a ≠ 0) : castVec a ≠ 0 := by
  intro h
  apply ha
  funext i
  have hi : (a i : ℝ) = 0 := congrFun h i
  exact_mod_cast hi

private lemma castVec_dotProduct (a b : Fin 3 → ℤ) :
    castVec a ⬝ᵥ castVec b = (intDot a b : ℝ) := by
  simp only [dotProduct, Fin.sum_univ_three, castVec, intDot]
  push_cast
  ring

private lemma intDot_intCross_left (a b : Fin 3 → ℤ) : intDot (intCross a b) a = 0 := by
  simp only [intDot, intCross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma intDot_intCross_right (a b : Fin 3 → ℤ) : intDot (intCross a b) b = 0 := by
  simp only [intDot, intCross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma mk_castVec_ne_of_intCross_ne_zero {a b : Fin 3 → ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : intCross a b ≠ 0) :
    Projectivization.mk ℝ (castVec a) (castVec_ne_zero ha) ≠
      Projectivization.mk ℝ (castVec b) (castVec_ne_zero hb) := by
  intro h
  rw [Projectivization.mk_eq_mk_iff'] at h
  obtain ⟨r, hr⟩ := h
  apply castVec_ne_zero hc
  funext i
  have h0 : (a 0 : ℝ) = r * (b 0 : ℝ) := (congrFun hr 0).symm
  have h1 : (a 1 : ℝ) = r * (b 1 : ℝ) := (congrFun hr 1).symm
  have h2 : (a 2 : ℝ) = r * (b 2 : ℝ) := (congrFun hr 2).symm
  fin_cases i
  · change ((a 1 * b 2 - a 2 * b 1 : ℤ) : ℝ) = 0
    push_cast; rw [h1, h2]; ring
  · change ((a 2 * b 0 - a 0 * b 2 : ℤ) : ℝ) = 0
    push_cast; rw [h0, h2]; ring
  · change ((a 0 * b 1 - a 1 * b 0 : ℤ) : ℝ) = 0
    push_cast; rw [h0, h1]; ring

private def intPairMult {N : ℕ} (v : Fin N → Fin 3 → ℤ) (i j : Fin N) : ℕ :=
  ((List.finRange N).filter fun k ↦ decide (intDot (intCross (v i) (v j)) (v k) = 0)).length

private def intRowCount {N : ℕ} (v : Fin N → Fin 3 → ℤ) (r : ℕ) (i : Fin N) : ℕ :=
  ((List.finRange N).filter fun j ↦ decide (i < j) && (intPairMult v i j == r)).length

private lemma card_filter_univ_fin_eq_length {N : ℕ} (p : Fin N → Bool) :
    (Finset.univ.filter fun i : Fin N ↦ p i = true).card =
      ((List.finRange N).filter p).length := by
  have hnodup : ((List.finRange N).filter p).Nodup :=
    (List.nodup_finRange N).filter p
  have htoFinset : ((List.finRange N).filter p).toFinset =
      Finset.univ.filter fun i : Fin N ↦ p i = true := by
    ext i
    simp
  rw [← htoFinset, List.toFinset_card_of_nodup hnodup]

private lemma two_mul_card_pairs_lt {α : Type*} [LinearOrder α] (I : Finset α) :
    2 * (I.offDiag.filter fun ij ↦ ij.1 < ij.2).card = I.card * (I.card - 1) := by
  classical
  let A := I.offDiag.filter fun ij ↦ ij.1 < ij.2
  let B := I.offDiag.filter fun ij ↦ ij.2 < ij.1
  have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have hunion : A ∪ B = I.offDiag := by
    ext ⟨a, b⟩
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · rintro ⟨ha, hb, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨⟨ha, hb, hne⟩, hlt⟩
      · exact Or.inr ⟨⟨ha, hb, hne⟩, hgt⟩
  have hcardAB : A.card = B.card :=
    Finset.card_bij (fun ij _ ↦ (ij.2, ij.1))
      (fun ij hij ↦ by
        simp only [A, B, Finset.mem_filter, Finset.mem_offDiag] at hij ⊢
        exact ⟨⟨hij.1.2.1, hij.1.1, hij.1.2.2.symm⟩, hij.2⟩)
      (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun ij hij ↦ ⟨(ij.2, ij.1), by
        simp only [A, B, Finset.mem_filter, Finset.mem_offDiag] at hij ⊢
        exact ⟨⟨hij.1.2.1, hij.1.1, hij.1.2.2.symm⟩, hij.2⟩, rfl⟩)
  have hoff : I.offDiag.card = I.card * (I.card - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  have htot := Finset.card_union_of_disjoint hdisj
  rw [hunion, hoff, ← hcardAB] at htot
  change 2 * A.card = I.card * (I.card - 1)
  omega

/-- Real dual projective line arrangement generated by `N` integer normal vectors in `ℤ³`. -/
private noncomputable def intDualPoint {N : ℕ} (v : Fin N → Fin 3 → ℤ) (hv : ∀ i, v i ≠ 0)
    (i : Fin N) : ℙ ℝ (Fin 3 → ℝ) :=
  Projectivization.mk ℝ (castVec (v i)) (castVec_ne_zero (hv i))

private lemma dualLineArrangement_intDual_counts {N : ℕ} (v : Fin N → Fin 3 → ℤ)
    (hv : ∀ i, v i ≠ 0) (hc : ∀ i j : Fin N, i < j → intCross (v i) (v j) ≠ 0)
    [DecidableEq (ℙ ℝ (Fin 3 → ℝ))] :
    let 𝒜 := dualLineArrangement (Finset.univ.image (intDualPoint v hv))
    IsProjectiveLineArrangement 𝒜 ∧
      𝒜.card = N ∧
      (∀ p : ℙ ℝ (Fin 3 → ℝ), 2 ≤ pointMultiplicity 𝒜 p →
        ∃ i j : Fin N, i < j ∧ pointMultiplicity 𝒜 p = intPairMult v i j) ∧
      (∀ r : ℕ, 2 ≤ r →
        concurrencyCount 𝒜 r * (r * (r - 1)) =
          2 * ((List.finRange N).map (intRowCount v r)).sum) := by
  classical
  intro 𝒜
  let pt : Fin N → ℙ ℝ (Fin 3 → ℝ) := intDualPoint v hv
  have hpt_inj : Function.Injective pt := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact mk_castVec_ne_of_intCross_ne_zero (hv i) (hv j) (hc i j hlt) hij
    · exact mk_castVec_ne_of_intCross_ne_zero (hv j) (hv i) (hc j i hgt) hij.symm
  have hline_inj : Function.Injective (fun i : Fin N ↦ dualLine (pt i)) :=
    Projectivization.dualLine_injective.comp hpt_inj
  have h𝒜 : IsProjectiveLineArrangement 𝒜 :=
    Projectivization.isProjectiveLineArrangement_dualLineArrangement _
  have hcard : 𝒜.card = N := by
    rw [show 𝒜 = dualLineArrangement (Finset.univ.image pt) from rfl,
      Projectivization.card_dualLineArrangement, Finset.card_image_of_injective _ hpt_inj,
      Finset.card_univ, Fintype.card_fin]
  have hmult_eq : ∀ p : ℙ ℝ (Fin 3 → ℝ),
      pointMultiplicity 𝒜 p =
        (Finset.univ.filter fun k : Fin N ↦ p ∈ dualLine (pt k)).card := by
    intro p
    rw [show 𝒜 = dualLineArrangement (Finset.univ.image pt) from rfl,
      Projectivization.pointMultiplicity_dualLineArrangement,
      Projectivization.projPointCount_def]
    have heq : ((Finset.univ.image pt).filter fun q ↦ q ∈ dualLine p) =
        (Finset.univ.filter fun k : Fin N ↦ p ∈ dualLine (pt k)).image pt := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Projectivization.mem_dualLine_iff]
      constructor
      · rintro ⟨⟨k, rfl⟩, hq⟩
        exact ⟨k, Projectivization.orthogonal_comm.mp hq, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        exact ⟨⟨k, rfl⟩, Projectivization.orthogonal_comm.mp hk⟩
    rw [heq, Finset.card_image_of_injective _ hpt_inj]
  let interPt : ∀ i j : Fin N, i < j → ℙ ℝ (Fin 3 → ℝ) := fun i j hij ↦
    Projectivization.mk ℝ (castVec (intCross (v i) (v j))) (castVec_ne_zero (hc i j hij))
  have hinter_mem : ∀ {i j : Fin N} (hij : i < j) (k : Fin N),
      interPt i j hij ∈ dualLine (pt k) ↔ intDot (intCross (v i) (v j)) (v k) = 0 := by
    intro i j hij k
    dsimp only [interPt, pt]
    rw [Projectivization.mem_dualLine_iff, intDualPoint,
      Projectivization.orthogonal_mk, castVec_dotProduct]
    exact_mod_cast Iff.rfl
  have heq_inter : ∀ {i j : Fin N} (hij : i < j) (p : ℙ ℝ (Fin 3 → ℝ)),
      p = interPt i j hij ↔ p ∈ dualLine (pt i) ∧ p ∈ dualLine (pt j) := by
    intro i j hij p
    have hi : interPt i j hij ∈ dualLine (pt i) :=
      (hinter_mem hij i).mpr (intDot_intCross_left (v i) (v j))
    have hj : interPt i j hij ∈ dualLine (pt j) :=
      (hinter_mem hij j).mpr (intDot_intCross_right (v i) (v j))
    constructor
    · rintro rfl; exact ⟨hi, hj⟩
    · rintro ⟨hpi, hpj⟩
      exact (Configuration.ofField.eq_or_eq_of_orthogonal
        (Projectivization.mem_dualLine_iff.mp hpi)
        (Projectivization.mem_dualLine_iff.mp hi)
        (Projectivization.mem_dualLine_iff.mp hpj)
        (Projectivization.mem_dualLine_iff.mp hj)).resolve_right
        (hpt_inj.ne (ne_of_lt hij))
  have hmult_inter : ∀ {i j : Fin N} (hij : i < j),
      pointMultiplicity 𝒜 (interPt i j hij) = intPairMult v i j := by
    intro i j hij
    rw [hmult_eq, intPairMult, ← card_filter_univ_fin_eq_length]
    apply congrArg Finset.card
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hinter_mem hij k, decide_eq_true_eq]
  have hex_pair : ∀ p : ℙ ℝ (Fin 3 → ℝ), 2 ≤ pointMultiplicity 𝒜 p →
      ∃ (i j : Fin N) (hij : i < j), p = interPt i j hij := by
    intro p hp
    rw [hmult_eq, Nat.succ_le_iff, Finset.one_lt_card_iff] at hp
    rcases hp with ⟨a, b, ha, hb, hab⟩
    have hpa := (Finset.mem_filter.mp ha).2
    have hpb := (Finset.mem_filter.mp hb).2
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨a, b, hlt, (heq_inter hlt p).mpr ⟨hpa, hpb⟩⟩
    · exact ⟨b, a, hgt, (heq_inter hgt p).mpr ⟨hpb, hpa⟩⟩
  refine ⟨h𝒜, hcard, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, j, hij, rfl⟩ := hex_pair p hp
    exact ⟨i, j, hij, hmult_inter hij⟩
  · intro r hr
    let P : Finset (Fin N × Fin N) :=
      Finset.univ.filter fun ij ↦ ij.1 < ij.2 ∧ intPairMult v ij.1 ij.2 = r
    let S : Finset (ℙ ℝ (Fin 3 → ℝ)) :=
      (singularPoints 𝒜).filter fun p ↦ pointMultiplicity 𝒜 p = r
    let f : Fin N × Fin N → ℙ ℝ (Fin 3 → ℝ) :=
      fun ij ↦ if h : ij.1 < ij.2 then interPt ij.1 ij.2 h else pt ij.1
    have hmaps : ∀ ij ∈ P, f ij ∈ S := by
      intro ij hij
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hij
      simp only [S, Finset.mem_filter, Projectivization.mem_singularPoints_iff h𝒜, f, hij.1,
        ↓reduceDIte, hmult_inter hij.1]
      exact ⟨by omega, hij.2⟩
    have hfiber : ∀ p ∈ S, 2 * (P.filter fun ij ↦ f ij = p).card = r * (r - 1) := by
      intro p hp
      simp only [S, Finset.mem_filter] at hp
      let I : Finset (Fin N) := Finset.univ.filter fun k ↦ p ∈ dualLine (pt k)
      have hIcard : I.card = r := by rw [← hmult_eq p, hp.2]
      have hfeq : (P.filter fun ij ↦ f ij = p) = I.offDiag.filter fun ij ↦ ij.1 < ij.2 := by
        ext ⟨i, j⟩
        simp only [P, I, f, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_offDiag]
        constructor
        · rintro ⟨⟨hlt, _⟩, hfp⟩
          simp only [hlt, ↓reduceDIte] at hfp
          have hmem := (heq_inter hlt p).mp hfp.symm
          exact ⟨⟨hmem.1, hmem.2, ne_of_lt hlt⟩, hlt⟩
        · rintro ⟨⟨hi, hj, _⟩, hlt⟩
          have hpeq := (heq_inter hlt p).mpr ⟨hi, hj⟩
          refine ⟨⟨hlt, ?_⟩, ?_⟩
          · rw [← hmult_inter hlt, ← hpeq, hp.2]
          · simp only [hlt, ↓reduceDIte, hpeq]
      rw [hfeq, two_mul_card_pairs_lt I, hIcard]
    have hP_card : 2 * P.card = S.card * (r * (r - 1)) := by
      rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.mul_sum]
      have hcongr : ∑ p ∈ S, 2 * (P.filter fun ij ↦ f ij = p).card = ∑ _p ∈ S, r * (r - 1) :=
        Finset.sum_congr rfl hfiber
      rw [hcongr, Finset.sum_const, smul_eq_mul]
    have hP_sum : P.card = ((List.finRange N).map (intRowCount v r)).sum := by
      rw [← Fin.sum_univ_def]
      have hsplit : P.card = ∑ i : Fin N,
          (Finset.univ.filter fun j : Fin N ↦ i < j ∧ intPairMult v i j = r).card := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.card_filter]
      rw [hsplit]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [intRowCount, ← card_filter_univ_fin_eq_length]
      apply congrArg Finset.card
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
        decide_eq_true_eq, beq_iff_eq]
    rw [Projectivization.concurrencyCount_def]
    change S.card * (r * (r - 1)) = 2 * ((List.finRange N).map (intRowCount v r)).sum
    rw [← hP_card, hP_sum]

private def nearPencilFiveVecs : Fin 5 → Fin 3 → ℤ
  | 0 => ![1, 0, 0]
  | 1 => ![0, 1, 0]
  | 2 => ![1, 1, 0]
  | 3 => ![1, -1, 0]
  | 4 => ![0, 0, 1]

private def arrangementA9_1Vecs : Fin 9 → Fin 3 → ℤ
  | 0 => ![1, 0, 0]
  | 1 => ![0, 1, 0]
  | 2 => ![0, 0, 1]
  | 3 => ![1, -1, 0]
  | 4 => ![1, 1, 0]
  | 5 => ![1, 0, -1]
  | 6 => ![1, 0, 1]
  | 7 => ![0, 1, -1]
  | 8 => ![0, 1, 1]

private def arrangementA13_2Vecs : Fin 13 → Fin 3 → ℤ
  | 0 => ![1, 0, 0]
  | 1 => ![0, 1, 0]
  | 2 => ![0, 0, 1]
  | 3 => ![1, -1, 0]
  | 4 => ![1, 1, 0]
  | 5 => ![1, 0, -1]
  | 6 => ![1, 0, 1]
  | 7 => ![0, 1, -1]
  | 8 => ![0, 1, 1]
  | 9 => ![1, 1, 1]
  | 10 => ![1, 1, -1]
  | 11 => ![1, -1, 1]
  | 12 => ![-1, 1, 1]

private lemma nearPencilFiveVecs_nz : ∀ i : Fin 5, nearPencilFiveVecs i ≠ 0 := by decide
private lemma arrangementA9_1Vecs_nz : ∀ i : Fin 9, arrangementA9_1Vecs i ≠ 0 := by decide
private lemma arrangementA13_2Vecs_nz : ∀ i : Fin 13, arrangementA13_2Vecs i ≠ 0 := by decide

/-- Dual normal points in `ℙ²_ℝ` defining the `5`-line near-pencil `(5; 4, 0, 1)`. -/
noncomputable def nearPencilFivePoint (i : Fin 5) : ℙ ℝ (Fin 3 → ℝ) :=
  intDualPoint nearPencilFiveVecs nearPencilFiveVecs_nz i

/-- Dual normal points in `ℙ²_ℝ` defining the `9`-line simplicial arrangement `𝒜(9, 1)`. -/
noncomputable def arrangementA9_1Point (i : Fin 9) : ℙ ℝ (Fin 3 → ℝ) :=
  intDualPoint arrangementA9_1Vecs arrangementA9_1Vecs_nz i

/-- Dual normal points in `ℙ²_ℝ` defining the `13`-line simplicial arrangement `𝒜(13, 2)`. -/
noncomputable def arrangementA13_2Point (i : Fin 13) : ℙ ℝ (Fin 3 → ℝ) :=
  intDualPoint arrangementA13_2Vecs arrangementA13_2Vecs_nz i

private lemma intDualPoint_injective {N : ℕ} (v : Fin N → Fin 3 → ℤ)
    (hv : ∀ i, v i ≠ 0) (hc : ∀ i j : Fin N, i < j → intCross (v i) (v j) ≠ 0) :
    Function.Injective (intDualPoint v hv) := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact mk_castVec_ne_of_intCross_ne_zero (hv i) (hv j) (hc i j hlt) hij
  · exact mk_castVec_ne_of_intCross_ne_zero (hv j) (hv i) (hc j i hgt) hij.symm

/-- Injectivity of `nearPencilFivePoint`. -/
theorem nearPencilFivePoint_injective : Function.Injective nearPencilFivePoint :=
  intDualPoint_injective nearPencilFiveVecs nearPencilFiveVecs_nz (by decide)

/-- Injectivity of `arrangementA9_1Point`. -/
theorem arrangementA9_1Point_injective : Function.Injective arrangementA9_1Point :=
  intDualPoint_injective arrangementA9_1Vecs arrangementA9_1Vecs_nz (by decide)

/-- Injectivity of `arrangementA13_2Point`. -/
theorem arrangementA13_2Point_injective : Function.Injective arrangementA13_2Point :=
  intDualPoint_injective arrangementA13_2Vecs arrangementA13_2Vecs_nz (by decide)

/-- The real `5`-line near-pencil realizing weak combinatorics `(5; 4, 0, 1)`. -/
noncomputable def nearPencilFive : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ)) :=
  dualLineArrangement (Finset.univ.map ⟨nearPencilFivePoint, nearPencilFivePoint_injective⟩)

/-- Definitional expansion of `nearPencilFive`. -/
theorem nearPencilFive_def :
    nearPencilFive =
      dualLineArrangement
        (Finset.univ.map ⟨nearPencilFivePoint, nearPencilFivePoint_injective⟩) := by rfl

/-- The real simplicial `9`-line arrangement `𝒜(9, 1)` (the `B₃` reflection arrangement) realizing
weak combinatorics `(9; 6, 4, 3)`. -/
noncomputable def arrangementA9_1 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ)) :=
  dualLineArrangement (Finset.univ.map ⟨arrangementA9_1Point, arrangementA9_1Point_injective⟩)

/-- Definitional expansion of `arrangementA9_1`. -/
theorem arrangementA9_1_def :
    arrangementA9_1 =
      dualLineArrangement
        (Finset.univ.map ⟨arrangementA9_1Point, arrangementA9_1Point_injective⟩) := by rfl

/-- The real simplicial `13`-line arrangement `𝒜(13, 2)` (`B₃` together with `x ± y ± z = 0`)
realizing weak combinatorics `(13; 12, 4, 9)`. -/
noncomputable def arrangementA13_2 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ)) :=
  dualLineArrangement (Finset.univ.map ⟨arrangementA13_2Point, arrangementA13_2Point_injective⟩)

/-- Definitional expansion of `arrangementA13_2`. -/
theorem arrangementA13_2_def :
    arrangementA13_2 =
      dualLineArrangement
        (Finset.univ.map ⟨arrangementA13_2Point, arrangementA13_2Point_injective⟩) := by rfl

/-- Realization of `(5; 4, 0, 1)`: `nearPencilFive` is a non-pencil real simplicial `M`-line
arrangement with weak combinatorics `(5, 4, 0, 1)`. -/
theorem nearPencilFive_witness :
    IsProjectiveLineArrangement nearPencilFive ∧
      IsNonPencil nearPencilFive ∧
      IsMLineArrangement nearPencilFive ∧
      IsSimplicialLineArrangement nearPencilFive ∧
      weakCombinatorics nearPencilFive = (5, 4, 0, 1) := by
  classical
  have hc : ∀ i j : Fin 5, i < j → intCross (nearPencilFiveVecs i) (nearPencilFiveVecs j) ≠ 0 := by
    decide
  have hle4 : ∀ i j : Fin 5, i < j → intPairMult nearPencilFiveVecs i j ≤ 4 := by decide
  have hs2 : ((List.finRange 5).map (intRowCount nearPencilFiveVecs 2)).sum = 4 := by decide
  have hs3 : ((List.finRange 5).map (intRowCount nearPencilFiveVecs 3)).sum = 0 := by decide
  have hs4 : ((List.finRange 5).map (intRowCount nearPencilFiveVecs 4)).sum = 6 := by decide
  obtain ⟨h𝒜, hcard, hmult, hcnt⟩ :=
    dualLineArrangement_intDual_counts nearPencilFiveVecs nearPencilFiveVecs_nz hc
  have hEq : dualLineArrangement (Finset.univ.image (intDualPoint nearPencilFiveVecs
      nearPencilFiveVecs_nz)) = nearPencilFive := by
    rw [nearPencilFive_def]
    apply congrArg dualLineArrangement
    ext p
    simp [nearPencilFivePoint]
  rw [hEq] at h𝒜 hcard hmult hcnt
  have h4 : HasAtMostQuadruplePoints nearPencilFive := by
    rw [hasAtMostQuadruplePoints_iff]
    intro p
    by_cases hp : 2 ≤ pointMultiplicity nearPencilFive p
    · obtain ⟨i, j, hij, heq⟩ := hmult p hp
      rw [heq]; exact hle4 i j hij
    · omega
  have hnp : IsNonPencil nearPencilFive := isNonPencil_of_five_le_card h4 (by omega)
  have hn2 : concurrencyCount nearPencilFive 2 = 4 := by
    have h := hcnt 2 (by decide); rw [hs2] at h; omega
  have hn3 : concurrencyCount nearPencilFive 3 = 0 := by
    have h := hcnt 3 (by decide); rw [hs3] at h; omega
  have hn4 : concurrencyCount nearPencilFive 4 = 1 := by
    have h := hcnt 4 (by decide); rw [hs4] at h; omega
  have hM : IsMLineArrangement nearPencilFive :=
    (isMLineArrangement_odd_iff (m := 2) (by decide) hcard).mpr ⟨h4, by omega⟩
  have hsimp : IsSimplicialLineArrangement nearPencilFive :=
    (isSimplicialLineArrangement_iff_quadruple h𝒜 hnp h4).mpr (by omega)
  have hw : weakCombinatorics nearPencilFive = (5, 4, 0, 1) := by
    rw [weakCombinatorics_def, hcard, hn2, hn3, hn4]
  exact ⟨h𝒜, hnp, hM, hsimp, hw⟩

/-- Realization of `(9; 6, 4, 3)`: `arrangementA9_1` is a non-pencil real simplicial `M`-line
arrangement with weak combinatorics `(9, 6, 4, 3)`. -/
theorem arrangementA9_1_witness :
    IsProjectiveLineArrangement arrangementA9_1 ∧
      IsNonPencil arrangementA9_1 ∧
      IsMLineArrangement arrangementA9_1 ∧
      IsSimplicialLineArrangement arrangementA9_1 ∧
      weakCombinatorics arrangementA9_1 = (9, 6, 4, 3) := by
  classical
  have hc : ∀ i j : Fin 9, i < j →
      intCross (arrangementA9_1Vecs i) (arrangementA9_1Vecs j) ≠ 0 := by decide
  have hle4 : ∀ i j : Fin 9, i < j → intPairMult arrangementA9_1Vecs i j ≤ 4 := by decide
  have hs2 : ((List.finRange 9).map (intRowCount arrangementA9_1Vecs 2)).sum = 6 := by decide
  have hs3 : ((List.finRange 9).map (intRowCount arrangementA9_1Vecs 3)).sum = 12 := by decide
  have hs4 : ((List.finRange 9).map (intRowCount arrangementA9_1Vecs 4)).sum = 18 := by decide
  obtain ⟨h𝒜, hcard, hmult, hcnt⟩ :=
    dualLineArrangement_intDual_counts arrangementA9_1Vecs arrangementA9_1Vecs_nz hc
  have hEq : dualLineArrangement (Finset.univ.image (intDualPoint arrangementA9_1Vecs
      arrangementA9_1Vecs_nz)) = arrangementA9_1 := by
    rw [arrangementA9_1_def]
    apply congrArg dualLineArrangement
    ext p
    simp [arrangementA9_1Point]
  rw [hEq] at h𝒜 hcard hmult hcnt
  have h4 : HasAtMostQuadruplePoints arrangementA9_1 := by
    rw [hasAtMostQuadruplePoints_iff]
    intro p
    by_cases hp : 2 ≤ pointMultiplicity arrangementA9_1 p
    · obtain ⟨i, j, hij, heq⟩ := hmult p hp
      rw [heq]; exact hle4 i j hij
    · omega
  have hnp : IsNonPencil arrangementA9_1 := isNonPencil_of_five_le_card h4 (by omega)
  have hn2 : concurrencyCount arrangementA9_1 2 = 6 := by
    have h := hcnt 2 (by decide); rw [hs2] at h; omega
  have hn3 : concurrencyCount arrangementA9_1 3 = 4 := by
    have h := hcnt 3 (by decide); rw [hs3] at h; omega
  have hn4 : concurrencyCount arrangementA9_1 4 = 3 := by
    have h := hcnt 4 (by decide); rw [hs4] at h; omega
  have hM : IsMLineArrangement arrangementA9_1 :=
    (isMLineArrangement_odd_iff (m := 4) (by decide) hcard).mpr ⟨h4, by omega⟩
  have hsimp : IsSimplicialLineArrangement arrangementA9_1 :=
    (isSimplicialLineArrangement_iff_quadruple h𝒜 hnp h4).mpr (by omega)
  have hw : weakCombinatorics arrangementA9_1 = (9, 6, 4, 3) := by
    rw [weakCombinatorics_def, hcard, hn2, hn3, hn4]
  exact ⟨h𝒜, hnp, hM, hsimp, hw⟩

/-- Realization of `(13; 12, 4, 9)`: `arrangementA13_2` is a non-pencil real simplicial `M`-line
arrangement with weak combinatorics `(13, 12, 4, 9)`. -/
theorem arrangementA13_2_witness :
    IsProjectiveLineArrangement arrangementA13_2 ∧
      IsNonPencil arrangementA13_2 ∧
      IsMLineArrangement arrangementA13_2 ∧
      IsSimplicialLineArrangement arrangementA13_2 ∧
      weakCombinatorics arrangementA13_2 = (13, 12, 4, 9) := by
  classical
  have hc : ∀ i j : Fin 13, i < j →
      intCross (arrangementA13_2Vecs i) (arrangementA13_2Vecs j) ≠ 0 := by decide
  have hle4 : ∀ i j : Fin 13, i < j → intPairMult arrangementA13_2Vecs i j ≤ 4 := by decide
  have hs2 : ((List.finRange 13).map (intRowCount arrangementA13_2Vecs 2)).sum = 12 := by decide
  have hs3 : ((List.finRange 13).map (intRowCount arrangementA13_2Vecs 3)).sum = 12 := by decide
  have hs4 : ((List.finRange 13).map (intRowCount arrangementA13_2Vecs 4)).sum = 54 := by decide
  obtain ⟨h𝒜, hcard, hmult, hcnt⟩ :=
    dualLineArrangement_intDual_counts arrangementA13_2Vecs arrangementA13_2Vecs_nz hc
  have hEq : dualLineArrangement (Finset.univ.image (intDualPoint arrangementA13_2Vecs
      arrangementA13_2Vecs_nz)) = arrangementA13_2 := by
    rw [arrangementA13_2_def]
    apply congrArg dualLineArrangement
    ext p
    simp [arrangementA13_2Point]
  rw [hEq] at h𝒜 hcard hmult hcnt
  have h4 : HasAtMostQuadruplePoints arrangementA13_2 := by
    rw [hasAtMostQuadruplePoints_iff]
    intro p
    by_cases hp : 2 ≤ pointMultiplicity arrangementA13_2 p
    · obtain ⟨i, j, hij, heq⟩ := hmult p hp
      rw [heq]; exact hle4 i j hij
    · omega
  have hnp : IsNonPencil arrangementA13_2 := isNonPencil_of_five_le_card h4 (by omega)
  have hn2 : concurrencyCount arrangementA13_2 2 = 12 := by
    have h := hcnt 2 (by decide); rw [hs2] at h; omega
  have hn3 : concurrencyCount arrangementA13_2 3 = 4 := by
    have h := hcnt 3 (by decide); rw [hs3] at h; omega
  have hn4 : concurrencyCount arrangementA13_2 4 = 9 := by
    have h := hcnt 4 (by decide); rw [hs4] at h; omega
  have hM : IsMLineArrangement arrangementA13_2 :=
    (isMLineArrangement_odd_iff (m := 6) (by decide) hcard).mpr ⟨h4, by omega⟩
  have hsimp : IsSimplicialLineArrangement arrangementA13_2 :=
    (isSimplicialLineArrangement_iff_quadruple h𝒜 hnp h4).mpr (by omega)
  have hw : weakCombinatorics arrangementA13_2 = (13, 12, 4, 9) := by
    rw [weakCombinatorics_def, hcard, hn2, hn3, hn4]
  exact ⟨h𝒜, hnp, hM, hsimp, hw⟩

/-- Every weak-combinatorics tuple in `realizableMLineWeakCombinatorics` is realized by a
non-pencil real simplicial `M`-line arrangement. -/
theorem exists_realization_of_mem_realizableMLineWeakCombinatorics {w : ℕ × ℕ × ℕ × ℕ}
    (hw : w ∈ realizableMLineWeakCombinatorics) :
    ∃ 𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ)),
      IsProjectiveLineArrangement 𝒜 ∧
        IsNonPencil 𝒜 ∧
        IsMLineArrangement 𝒜 ∧
        IsSimplicialLineArrangement 𝒜 ∧
        weakCombinatorics 𝒜 = w := by
  rw [realizableMLineWeakCombinatorics_def] at hw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ⟨nearPencilFive, nearPencilFive_witness⟩
  · exact ⟨arrangementA9_1, arrangementA9_1_witness⟩
  · exact ⟨arrangementA13_2, arrangementA13_2_witness⟩

end Realizations

end Papers.arxiv_2504_05872
