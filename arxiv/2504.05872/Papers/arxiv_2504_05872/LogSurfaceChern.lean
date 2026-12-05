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

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2504_05872.Defs

import Mathlib.Combinatorics.Configuration
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Algebraic Log-Surface Chern Ratios for `M`-Line Arrangements

Formalization of the logarithmic Chern-number bounds for algebraic log-surfaces associated with
`M`-line arrangements, together with the explicit complex 21-line Klein arrangement sharpness
witness, proved entirely under standard Lean axioms.

## Main declarations

* `orbifoldEulerNumber_one_of_hasAtMostQuadruplePoints`,
  `blownUpC1Sq_one_of_hasAtMostQuadruplePoints`, `three_mul_n3_add_two_n4_le`:
  weight-`1` log-surface Chern numbers and the combinatorial inequality
  `3(n₃ + 2n₄) ≤ d(d - 1) / 2` for projective line arrangements with at most quadruple points.
* `linear_count_of_mLine_odd`, `orbifoldEulerNumber_one_of_mLine_odd`,
  `blownUpC1Sq_one_le_of_mLine_odd`, `chern_ratio_le_sharp_of_mLine_odd`:
  odd-degree (`d = 2m + 1`) identities and sharp ratio upper bound
  `(8m² - 17m + 6) / (3m(m - 2))`.
* `linear_count_of_mLine_even`, `orbifoldEulerNumber_one_of_mLine_even`,
  `blownUpC1Sq_one_le_of_mLine_even`, `chern_ratio_le_sharp_of_mLine_even`:
  even-degree (`d = 2m`) identities and sharp ratio upper bound
  `(8m² - 25m + 9) / (3m(m - 3))`.
* `theorem_chern_ratio_mLine_odd`, `theorem_chern_ratio_mLine_even`, `theorem_chern_ratio_mLine`,
  `theorem_chern_ratio_mLine_complex`:
  uniform Chern ratio bounds `c₁²(U_𝒜) / c₂(U_𝒜) ≤ 11 / 4` (odd `d ≥ 9`) and `≤ 14 / 5`
  (even `d ≥ 10`).
* `kleinOmega`, `kleinNormalVec`, `kleinDualPoint`, `kleinArrangementComplex`,
  `kleinArrangementComplex_witness`, `kleinArrangementComplex_sharpness`:
  the 21-line complex Klein arrangement (`n₂ = 0`, `n₃ = 28`, `n₄ = 21`) attaining
  `c₁² = 212`, `c₂ = 80`, and `c₁² / c₂ = 53 / 20`, showing sharpness of the odd-degree bound
  at `m = 10`.

## Source correspondence

Corresponds to `source.tex` (`arXiv:2504.05872`):
* Section 5 (`source.tex:380-428`): `orbifoldEulerNumber_one_of_mLine_odd`,
  `blownUpC1Sq_one_le_of_mLine_odd`, `chern_ratio_le_sharp_of_mLine_odd`,
  `orbifoldEulerNumber_one_of_mLine_even`, `blownUpC1Sq_one_le_of_mLine_even`,
  `chern_ratio_le_sharp_of_mLine_even`, `theorem_chern_ratio_mLine_odd`,
  `theorem_chern_ratio_mLine_even`, `theorem_chern_ratio_mLine`,
  `theorem_chern_ratio_mLine_complex`.
* Section 5 Remark (`source.tex:429-433`): `kleinArrangementComplex`,
  `kleinArrangementComplex_witness`, `kleinArrangementComplex_sharpness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_05872

open scoped LinearAlgebra.Projectivization
open Projectivization (IsProjectiveLineArrangement pointMultiplicity singularPoints
  concurrencyCount dualLine dualLineArrangement blownUpC1Sq orbifoldEulerNumber)

/-! ### 1. Log-surface Chern formulas for arrangements with at most quadruple points -/

section QuadrupleChern

variable {K : Type*} [Field K]

/-- Weight-`1` log-surface Euler number `c₂(U_𝒜)` for a projective line arrangement with at most
quadruple intersection points: `c₂(U_𝒜) = 3 - 2d + n₂ + 2n₃ + 3n₄`. -/
theorem orbifoldEulerNumber_one_of_hasAtMostQuadruplePoints
    {𝒜 : Finset (Projectivization.Subspace K (Fin 3 → K))}
    (h4 : HasAtMostQuadruplePoints 𝒜) :
    orbifoldEulerNumber 𝒜 1 =
      3 - 2 * (𝒜.card : ℚ) + (concurrencyCount 𝒜 2 : ℚ) +
        2 * (concurrencyCount 𝒜 3 : ℚ) + 3 * (concurrencyCount 𝒜 4 : ℚ) := by
  rw [Projectivization.orbifoldEulerNumber_one_eq]
  have hsum := sum_Icc_two_eq_of_hasAtMostQuadruplePoints h4
    (fun k c ↦ ((k : ℚ) - 1) * (c : ℚ)) (fun _ ↦ by simp)
  rw [hsum]
  norm_num
  ring

/-- Weight-`1` log-surface self-intersection `c₁²(U_𝒜)` for a projective line arrangement with at
most quadruple intersection points: `c₁²(U_𝒜) = 9 - 5d + 2n₂ + 5n₃ + 8n₄`. -/
theorem blownUpC1Sq_one_of_hasAtMostQuadruplePoints
    {𝒜 : Finset (Projectivization.Subspace K (Fin 3 → K))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (h4 : HasAtMostQuadruplePoints 𝒜) :
    blownUpC1Sq 𝒜 1 =
      9 - 5 * (𝒜.card : ℚ) + 2 * (concurrencyCount 𝒜 2 : ℚ) +
        5 * (concurrencyCount 𝒜 3 : ℚ) + 8 * (concurrencyCount 𝒜 4 : ℚ) := by
  rw [Projectivization.blownUpC1Sq_one_eq h𝒜]
  have hsum := sum_Icc_two_eq_of_hasAtMostQuadruplePoints h4
    (fun k c ↦ (3 * (k : ℚ) - 4) * (c : ℚ)) (fun _ ↦ by simp)
  rw [hsum]
  norm_num
  ring

/-- Combinatorial upper bound `3(n₃ + 2n₄) ≤ d(d - 1) / 2` for any projective line arrangement
with at most quadruple points, obtained by dropping `n₂ ≥ 0` from the naive count
`n₂ + 3n₃ + 6n₄ = d(d - 1) / 2`. -/
theorem three_mul_n3_add_two_n4_le
    {𝒜 : Finset (Projectivization.Subspace K (Fin 3 → K))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (h4 : HasAtMostQuadruplePoints 𝒜) :
    3 * ((concurrencyCount 𝒜 3 : ℚ) + 2 * (concurrencyCount 𝒜 4 : ℚ)) ≤
      (𝒜.card : ℚ) * ((𝒜.card : ℚ) - 1) / 2 := by
  have hnaive := naive_count_of_hasAtMostQuadruplePoints h𝒜 h4
  have hcast : ((𝒜.card * (𝒜.card - 1) : ℕ) : ℚ) = (𝒜.card : ℚ) * ((𝒜.card : ℚ) - 1) := by
    cases 𝒜.card with
    | zero => simp
    | succ n => push_cast; ring
  have hq : (𝒜.card : ℚ) * ((𝒜.card : ℚ) - 1) =
      2 * (concurrencyCount 𝒜 2 : ℚ) + 6 * (concurrencyCount 𝒜 3 : ℚ) +
        12 * (concurrencyCount 𝒜 4 : ℚ) := by
    rw [← hcast, hnaive]; push_cast; ring
  have hn2 : (0 : ℚ) ≤ (concurrencyCount 𝒜 2 : ℚ) := Nat.cast_nonneg _
  linarith

end QuadrupleChern

/-! ### 2. Odd-degree `M`-line Chern number formulas and sharp ratio bound -/

section OddDegree

variable {K : Type*} [Field K]

/-- Linear concurrency sum for an odd-degree `M`-line arrangement (`d = 2m + 1`, `m ≥ 2`):
`n₂ + 2n₃ + 3n₄ = m² + 2m - 1`. -/
theorem linear_count_of_mLine_odd
    {𝒜 : Finset (Projectivization.Subspace K (Fin 3 → K))} {m : ℕ}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (hM : IsMLineArrangement 𝒜)
    (hm : 2 ≤ m) (hcard : 𝒜.card = 2 * m + 1) :
    concurrencyCount 𝒜 2 + 2 * concurrencyCount 𝒜 3 + 3 * concurrencyCount 𝒜 4 =
      m ^ 2 + 2 * m - 1 := by
  obtain ⟨h4, htau⟩ := (isMLineArrangement_odd_iff hm hcard).mp hM
  have hnaive := naive_count_of_hasAtMostQuadruplePoints h𝒜 h4
  rw [hcard] at hnaive
  have hsq : (2 * m + 1) * (2 * m + 1 - 1) = 4 * m ^ 2 + 2 * m := by
    have : 2 * m + 1 - 1 = 2 * m := by omega
    rw [this]; ring
  rw [hsq] at hnaive
  have hm2 : 1 ≤ m ^ 2 + 2 * m := by nlinarith
  omega

/-- Exact second Chern number `c₂(U_𝒜)` of an odd-degree `M`-line arrangement (`d = 2m + 1`,
`m ≥ 2`): `c₂(U_𝒜) = m² - 2m`, depending only on the number of lines. -/
theorem orbifoldEulerNumber_one_of_mLine_odd
    {𝒜 : Finset (Projectivization.Subspace K (Fin 3 → K))} {m : ℕ}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (hM : IsMLineArrangement 𝒜)
    (hm : 2 ≤ m) (hcard : 𝒜.card = 2 * m + 1) :
    orbifoldEulerNumber 𝒜 1 = (m : ℚ) ^ 2 - 2 * (m : ℚ) := by
  obtain ⟨h4, _⟩ := (isMLineArrangement_odd_iff hm hcard).mp hM
  have hlin := linear_count_of_mLine_odd h𝒜 hM hm hcard
  have hlinQ : (concurrencyCount 𝒜 2 : ℚ) + 2 * (concurrencyCount 𝒜 3 : ℚ) +
      3 * (concurrencyCount 𝒜 4 : ℚ) = (m : ℚ) ^ 2 + 2 * (m : ℚ) - 1 := by
    have h1 : 1 ≤ m ^ 2 + 2 * m := by nlinarith
    have hcast := congrArg (Nat.cast (R := ℚ)) hlin
    rw [Nat.cast_sub h1] at hcast
    push_cast at hcast
    linarith
  rw [orbifoldEulerNumber_one_of_hasAtMostQuadruplePoints h4, hcard]
  push_cast
  linarith

/-- Upper bound on the self-intersection `c₁²(U_𝒜)` of an odd-degree `M`-line arrangement
(`d = 2m + 1`, `m ≥ 2`): `c₁²(U_𝒜) ≤ (8m² - 17m + 6) / 3`. -/
theorem blownUpC1Sq_one_le_of_mLine_odd
    {𝒜 : Finset (Projectivization.Subspace K (Fin 3 → K))} {m : ℕ}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (hM : IsMLineArrangement 𝒜)
    (hm : 2 ≤ m) (hcard : 𝒜.card = 2 * m + 1) :
    blownUpC1Sq 𝒜 1 ≤ (8 * (m : ℚ) ^ 2 - 17 * (m : ℚ) + 6) / 3 := by
  obtain ⟨h4, _⟩ := (isMLineArrangement_odd_iff hm hcard).mp hM
  have hlin := linear_count_of_mLine_odd h𝒜 hM hm hcard
  have hlinQ : (concurrencyCount 𝒜 2 : ℚ) + 2 * (concurrencyCount 𝒜 3 : ℚ) +
      3 * (concurrencyCount 𝒜 4 : ℚ) = (m : ℚ) ^ 2 + 2 * (m : ℚ) - 1 := by
    have h1 : 1 ≤ m ^ 2 + 2 * m := by nlinarith
    have hcast := congrArg (Nat.cast (R := ℚ)) hlin
    rw [Nat.cast_sub h1] at hcast
    push_cast at hcast
    linarith
  have hbound := three_mul_n3_add_two_n4_le h𝒜 h4
  rw [hcard] at hbound
  push_cast at hbound
  rw [blownUpC1Sq_one_of_hasAtMostQuadruplePoints h𝒜 h4, hcard]
  push_cast
  linarith

/-- Sharp degree-dependent Chern ratio upper bound for odd-degree `M`-line arrangements
(`d = 2m + 1`, `m ≥ 3`): `c₂(U_𝒜) > 0` and
`c₁²(U_𝒜) / c₂(U_𝒜) ≤ (8m² - 17m + 6) / (3m(m - 2))`. -/
theorem chern_ratio_le_sharp_of_mLine_odd
    {𝒜 : Finset (Projectivization.Subspace K (Fin 3 → K))} {m : ℕ}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (hM : IsMLineArrangement 𝒜)
    (hm : 3 ≤ m) (hcard : 𝒜.card = 2 * m + 1) :
    0 < orbifoldEulerNumber 𝒜 1 ∧
      blownUpC1Sq 𝒜 1 / orbifoldEulerNumber 𝒜 1 ≤
        (8 * (m : ℚ) ^ 2 - 17 * (m : ℚ) + 6) / (3 * (m : ℚ) * ((m : ℚ) - 2)) := by
  have hm2 : 2 ≤ m := by omega
  have hc2 := orbifoldEulerNumber_one_of_mLine_odd h𝒜 hM hm2 hcard
  have hc1 := blownUpC1Sq_one_le_of_mLine_odd h𝒜 hM hm2 hcard
  have hmQ : (3 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  have hc2_pos : 0 < orbifoldEulerNumber 𝒜 1 := by rw [hc2]; nlinarith
  refine ⟨hc2_pos, ?_⟩
  rw [hc2, div_le_div_iff₀ (by nlinarith) (by nlinarith)]
  have hc1' : 3 * blownUpC1Sq 𝒜 1 ≤ 8 * (m : ℚ) ^ 2 - 17 * (m : ℚ) + 6 := by linarith
  have hfac : (m : ℚ) * ((m : ℚ) - 2) = (m : ℚ) ^ 2 - 2 * (m : ℚ) := by ring
  nlinarith

end OddDegree

/-! ### 3. Even-degree `M`-line Chern number formulas and sharp ratio bound -/

section EvenDegree

variable {K : Type*} [Field K]

/-- Linear concurrency sum for an even-degree `M`-line arrangement (`d = 2m`, `m ≥ 2`):
`n₂ + 2n₃ + 3n₄ = m² + m - 3`. -/
theorem linear_count_of_mLine_even
    {𝒜 : Finset (Projectivization.Subspace K (Fin 3 → K))} {m : ℕ}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (hM : IsMLineArrangement 𝒜)
    (hm : 2 ≤ m) (hcard : 𝒜.card = 2 * m) :
    concurrencyCount 𝒜 2 + 2 * concurrencyCount 𝒜 3 + 3 * concurrencyCount 𝒜 4 =
      m ^ 2 + m - 3 := by
  obtain ⟨h4, htau⟩ := (isMLineArrangement_even_iff hm hcard).mp hM
  have hnaive := naive_count_of_hasAtMostQuadruplePoints h𝒜 h4
  rw [hcard] at hnaive
  have hsq : 2 * m * (2 * m - 1) + 2 * m = 4 * m ^ 2 := by
    have h1 : 1 ≤ 2 * m := by omega
    zify [h1]
    ring
  have h3m : 3 * m ≤ 3 * m ^ 2 := by nlinarith
  have h3le : 3 ≤ m ^ 2 + m := by nlinarith
  omega

/-- Exact second Chern number `c₂(U_𝒜)` of an even-degree `M`-line arrangement (`d = 2m`,
`m ≥ 2`): `c₂(U_𝒜) = m² - 3m`, depending only on the number of lines. -/
theorem orbifoldEulerNumber_one_of_mLine_even
    {𝒜 : Finset (Projectivization.Subspace K (Fin 3 → K))} {m : ℕ}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (hM : IsMLineArrangement 𝒜)
    (hm : 2 ≤ m) (hcard : 𝒜.card = 2 * m) :
    orbifoldEulerNumber 𝒜 1 = (m : ℚ) ^ 2 - 3 * (m : ℚ) := by
  obtain ⟨h4, _⟩ := (isMLineArrangement_even_iff hm hcard).mp hM
  have hlin := linear_count_of_mLine_even h𝒜 hM hm hcard
  have hlinQ : (concurrencyCount 𝒜 2 : ℚ) + 2 * (concurrencyCount 𝒜 3 : ℚ) +
      3 * (concurrencyCount 𝒜 4 : ℚ) = (m : ℚ) ^ 2 + (m : ℚ) - 3 := by
    have h3 : 3 ≤ m ^ 2 + m := by nlinarith
    have hcast := congrArg (Nat.cast (R := ℚ)) hlin
    rw [Nat.cast_sub h3] at hcast
    push_cast at hcast
    linarith
  rw [orbifoldEulerNumber_one_of_hasAtMostQuadruplePoints h4, hcard]
  push_cast
  linarith

/-- Upper bound on the self-intersection `c₁²(U_𝒜)` of an even-degree `M`-line arrangement
(`d = 2m`, `m ≥ 2`): `c₁²(U_𝒜) ≤ (8m² - 25m + 9) / 3`. -/
theorem blownUpC1Sq_one_le_of_mLine_even
    {𝒜 : Finset (Projectivization.Subspace K (Fin 3 → K))} {m : ℕ}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (hM : IsMLineArrangement 𝒜)
    (hm : 2 ≤ m) (hcard : 𝒜.card = 2 * m) :
    blownUpC1Sq 𝒜 1 ≤ (8 * (m : ℚ) ^ 2 - 25 * (m : ℚ) + 9) / 3 := by
  obtain ⟨h4, _⟩ := (isMLineArrangement_even_iff hm hcard).mp hM
  have hlin := linear_count_of_mLine_even h𝒜 hM hm hcard
  have hlinQ : (concurrencyCount 𝒜 2 : ℚ) + 2 * (concurrencyCount 𝒜 3 : ℚ) +
      3 * (concurrencyCount 𝒜 4 : ℚ) = (m : ℚ) ^ 2 + (m : ℚ) - 3 := by
    have h3 : 3 ≤ m ^ 2 + m := by nlinarith
    have hcast := congrArg (Nat.cast (R := ℚ)) hlin
    rw [Nat.cast_sub h3] at hcast
    push_cast at hcast
    linarith
  have hbound := three_mul_n3_add_two_n4_le h𝒜 h4
  rw [hcard] at hbound
  push_cast at hbound
  rw [blownUpC1Sq_one_of_hasAtMostQuadruplePoints h𝒜 h4, hcard]
  push_cast
  linarith

/-- Sharp degree-dependent Chern ratio upper bound for even-degree `M`-line arrangements
(`d = 2m`, `m ≥ 4`): `c₂(U_𝒜) > 0` and
`c₁²(U_𝒜) / c₂(U_𝒜) ≤ (8m² - 25m + 9) / (3m(m - 3))`. -/
theorem chern_ratio_le_sharp_of_mLine_even
    {𝒜 : Finset (Projectivization.Subspace K (Fin 3 → K))} {m : ℕ}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (hM : IsMLineArrangement 𝒜)
    (hm : 4 ≤ m) (hcard : 𝒜.card = 2 * m) :
    0 < orbifoldEulerNumber 𝒜 1 ∧
      blownUpC1Sq 𝒜 1 / orbifoldEulerNumber 𝒜 1 ≤
        (8 * (m : ℚ) ^ 2 - 25 * (m : ℚ) + 9) / (3 * (m : ℚ) * ((m : ℚ) - 3)) := by
  have hm2 : 2 ≤ m := by omega
  have hc2 := orbifoldEulerNumber_one_of_mLine_even h𝒜 hM hm2 hcard
  have hc1 := blownUpC1Sq_one_le_of_mLine_even h𝒜 hM hm2 hcard
  have hmQ : (4 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  have hc2_pos : 0 < orbifoldEulerNumber 𝒜 1 := by rw [hc2]; nlinarith
  refine ⟨hc2_pos, ?_⟩
  rw [hc2, div_le_div_iff₀ (by nlinarith) (by nlinarith)]
  have hc1' : 3 * blownUpC1Sq 𝒜 1 ≤ 8 * (m : ℚ) ^ 2 - 25 * (m : ℚ) + 9 := by linarith
  have hfac : (m : ℚ) * ((m : ℚ) - 3) = (m : ℚ) ^ 2 - 3 * (m : ℚ) := by ring
  nlinarith

end EvenDegree

/-! ### 4. Main Chern ratio theorem for `M`-line arrangements -/

section MainChernTheorem

variable {K : Type*} [Field K]

/-- Odd-degree part of the log-surface Chern ratio theorem: for any `M`-line arrangement of odd
cardinality `d ≥ 9`, `c₂(U_𝒜) > 0` and `c₁²(U_𝒜) / c₂(U_𝒜) ≤ 11 / 4`. -/
theorem theorem_chern_ratio_mLine_odd
    {𝒜 : Finset (Projectivization.Subspace K (Fin 3 → K))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (hM : IsMLineArrangement 𝒜)
    (hodd : Odd 𝒜.card) (h9 : 9 ≤ 𝒜.card) :
    0 < orbifoldEulerNumber 𝒜 1 ∧
      blownUpC1Sq 𝒜 1 / orbifoldEulerNumber 𝒜 1 ≤ 11 / 4 := by
  rcases hodd with ⟨m, hcard⟩
  have hm4 : 4 ≤ m := by omega
  have hm3 : 3 ≤ m := by omega
  obtain ⟨hc2_pos, hsharp⟩ := chern_ratio_le_sharp_of_mLine_odd h𝒜 hM hm3 hcard
  refine ⟨hc2_pos, le_trans hsharp ?_⟩
  have hmQ : (4 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm4
  rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]
  nlinarith

/-- Even-degree part of the log-surface Chern ratio theorem: for any `M`-line arrangement of even
cardinality `d ≥ 10`, `c₂(U_𝒜) > 0` and `c₁²(U_𝒜) / c₂(U_𝒜) ≤ 14 / 5`. -/
theorem theorem_chern_ratio_mLine_even
    {𝒜 : Finset (Projectivization.Subspace K (Fin 3 → K))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (hM : IsMLineArrangement 𝒜)
    (heven : Even 𝒜.card) (h10 : 10 ≤ 𝒜.card) :
    0 < orbifoldEulerNumber 𝒜 1 ∧
      blownUpC1Sq 𝒜 1 / orbifoldEulerNumber 𝒜 1 ≤ 14 / 5 := by
  rcases heven with ⟨m, hcard'⟩
  have hcard : 𝒜.card = 2 * m := by omega
  have hm5 : 5 ≤ m := by omega
  have hm4 : 4 ≤ m := by omega
  obtain ⟨hc2_pos, hsharp⟩ := chern_ratio_le_sharp_of_mLine_even h𝒜 hM hm4 hcard
  refine ⟨hc2_pos, le_trans hsharp ?_⟩
  have hmQ : (5 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm5
  rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]
  nlinarith

/-- **Log-surface Chern ratio theorem for `M`-line arrangements**: over any field `K`, for an
`M`-line arrangement `𝒜` of `d` lines, `c₁²(U_𝒜) / c₂(U_𝒜) ≤ 11 / 4` when `d ≥ 9` is odd and
`c₁²(U_𝒜) / c₂(U_𝒜) ≤ 14 / 5` when `d ≥ 10` is even (with `c₂(U_𝒜) > 0` in both cases). -/
theorem theorem_chern_ratio_mLine
    {𝒜 : Finset (Projectivization.Subspace K (Fin 3 → K))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (hM : IsMLineArrangement 𝒜) :
    (Odd 𝒜.card → 9 ≤ 𝒜.card →
        0 < orbifoldEulerNumber 𝒜 1 ∧ blownUpC1Sq 𝒜 1 / orbifoldEulerNumber 𝒜 1 ≤ 11 / 4) ∧
      (Even 𝒜.card → 10 ≤ 𝒜.card →
        0 < orbifoldEulerNumber 𝒜 1 ∧ blownUpC1Sq 𝒜 1 / orbifoldEulerNumber 𝒜 1 ≤ 14 / 5) :=
  ⟨fun hodd h9 ↦ theorem_chern_ratio_mLine_odd h𝒜 hM hodd h9,
   fun heven h10 ↦ theorem_chern_ratio_mLine_even h𝒜 hM heven h10⟩

/-- Complex specialization of `theorem_chern_ratio_mLine` on `ℙ²_ℂ`. -/
theorem theorem_chern_ratio_mLine_complex
    {𝒜 : Finset (Projectivization.Subspace ℂ (Fin 3 → ℂ))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (hM : IsMLineArrangement 𝒜) :
    (Odd 𝒜.card → 9 ≤ 𝒜.card →
        0 < orbifoldEulerNumber 𝒜 1 ∧ blownUpC1Sq 𝒜 1 / orbifoldEulerNumber 𝒜 1 ≤ 11 / 4) ∧
      (Even 𝒜.card → 10 ≤ 𝒜.card →
        0 < orbifoldEulerNumber 𝒜 1 ∧ blownUpC1Sq 𝒜 1 / orbifoldEulerNumber 𝒜 1 ≤ 14 / 5) :=
  theorem_chern_ratio_mLine h𝒜 hM

end MainChernTheorem

/-! ### 5. Complex 21-line Klein arrangement sharpness witness -/

section KleinWitness

/-- The algebraic integer `ω = (1 + i√7) / 2 ∈ ℂ`, satisfying `ω² = ω - 2`. -/
noncomputable def kleinOmega : ℂ :=
  (1 + Complex.I * ((Real.sqrt 7 : ℝ) : ℂ)) / 2

/-- Definitional expansion of `kleinOmega`. -/
theorem kleinOmega_def :
    kleinOmega = (1 + Complex.I * ((Real.sqrt 7 : ℝ) : ℂ)) / 2 := by rfl

/-- Imaginary part of `kleinOmega`: `Im(ω) = √7 / 2`. -/
theorem kleinOmega_im : kleinOmega.im = Real.sqrt 7 / 2 := by
  rw [kleinOmega_def]
  simp [Complex.div_ofNat_im, Complex.add_im, Complex.mul_im]

/-- `kleinOmega` has nonzero imaginary part, so `1` and `kleinOmega` are `ℤ`-linearly
independent. -/
theorem kleinOmega_im_ne_zero : kleinOmega.im ≠ 0 := by
  rw [kleinOmega_im]
  have hpos : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- Minimal quadratic relation `ω² = ω - 2` satisfied by `kleinOmega`. -/
theorem kleinOmega_sq : kleinOmega ^ 2 = kleinOmega - 2 := by
  rw [kleinOmega_def]
  have h7 : ((Real.sqrt 7 : ℝ) : ℂ) ^ 2 = 7 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)
  linear_combination
    (1 / 4 : ℂ) * ((Real.sqrt 7 : ℝ) : ℂ) ^ 2 * Complex.I_sq - (1 / 4 : ℂ) * h7

private abbrev ZΩ := ℤ × ℤ
private abbrev ZΩ3 := ZΩ × ZΩ × ZΩ

private def zZero : ZΩ := (0, 0)
private def zOne : ZΩ := (1, 0)
private def zNegOne : ZΩ := (-1, 0)
private def zOmega : ZΩ := (0, 1)
private def zNegOmega : ZΩ := (0, -1)
private def zVecZero : ZΩ3 := (zZero, zZero, zZero)

private def zIsZero (x : ZΩ) : Bool := x.1 == 0 && x.2 == 0
private def zVecIsZero (u : ZΩ3) : Bool := zIsZero u.1 && zIsZero u.2.1 && zIsZero u.2.2

private def zAdd (x y : ZΩ) : ZΩ := (x.1 + y.1, x.2 + y.2)
private def zSub (x y : ZΩ) : ZΩ := (x.1 - y.1, x.2 - y.2)
private def zMul (x y : ZΩ) : ZΩ :=
  (x.1 * y.1 - 2 * x.2 * y.2, x.1 * y.2 + x.2 * y.1 + x.2 * y.2)

private def zDot (u v : ZΩ3) : ZΩ :=
  zAdd (zAdd (zMul u.1 v.1) (zMul u.2.1 v.2.1)) (zMul u.2.2 v.2.2)

private def zCross (u v : ZΩ3) : ZΩ3 :=
  (zSub (zMul u.2.1 v.2.2) (zMul u.2.2 v.2.1),
   zSub (zMul u.2.2 v.1) (zMul u.1 v.2.2),
   zSub (zMul u.1 v.2.1) (zMul u.2.1 v.1))

private lemma zIsZero_eq_true (x : ZΩ) : zIsZero x = true ↔ x = zZero := by
  rcases x with ⟨a, b⟩
  simp [zIsZero, zZero]

private lemma zVecIsZero_eq_true (u : ZΩ3) : zVecIsZero u = true ↔ u = zVecZero := by
  rcases u with ⟨x, y, z⟩
  simp [zVecIsZero, zVecZero, zIsZero_eq_true, Prod.ext_iff, and_assoc]

private noncomputable def evalZΩ (x : ZΩ) : ℂ := (x.1 : ℂ) + (x.2 : ℂ) * kleinOmega

private noncomputable def evalVec (u : ZΩ3) : Fin 3 → ℂ :=
  ![evalZΩ u.1, evalZΩ u.2.1, evalZΩ u.2.2]

private lemma evalZΩ_add (x y : ZΩ) : evalZΩ (zAdd x y) = evalZΩ x + evalZΩ y := by
  simp only [evalZΩ, zAdd, Int.cast_add]; ring

private lemma evalZΩ_sub (x y : ZΩ) : evalZΩ (zSub x y) = evalZΩ x - evalZΩ y := by
  simp only [evalZΩ, zSub, Int.cast_sub]; ring

private lemma evalZΩ_mul (x y : ZΩ) : evalZΩ (zMul x y) = evalZΩ x * evalZΩ y := by
  simp only [evalZΩ, zMul, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  linear_combination -(x.2 : ℂ) * (y.2 : ℂ) * kleinOmega_sq

private lemma evalZΩ_eq_zero_iff (x : ZΩ) : evalZΩ x = 0 ↔ x = zZero := by
  constructor
  · intro h
    have him : (evalZΩ x).im = 0 := by rw [h]; simp
    simp only [evalZΩ, Complex.add_im, Complex.intCast_im, zero_add, Complex.mul_im,
      Complex.intCast_re, zero_mul, add_zero] at him
    have hx2R : (x.2 : ℝ) = 0 := (mul_eq_zero.mp him).resolve_right kleinOmega_im_ne_zero
    have hx2 : x.2 = 0 := Int.cast_eq_zero.mp hx2R
    rw [evalZΩ, hx2] at h
    simp only [Int.cast_zero, zero_mul, add_zero, Int.cast_eq_zero] at h
    exact Prod.ext h hx2
  · rintro rfl; simp [evalZΩ, zZero]

private lemma evalVec_eq_zero_iff (u : ZΩ3) : evalVec u = 0 ↔ u = zVecZero := by
  constructor
  · intro h
    have h0 : evalZΩ u.1 = 0 := congr_fun h 0
    have h1 : evalZΩ u.2.1 = 0 := congr_fun h 1
    have h2 : evalZΩ u.2.2 = 0 := congr_fun h 2
    rw [evalZΩ_eq_zero_iff] at h0 h1 h2
    exact Prod.ext h0 (Prod.ext h1 h2)
  · rintro rfl
    funext i
    fin_cases i <;> simp [evalVec, evalZΩ, zVecZero, zZero]

private lemma dotProduct_evalVec (u v : ZΩ3) :
    evalVec u ⬝ᵥ evalVec v = evalZΩ (zDot u v) := by
  simp [dotProduct, Fin.sum_univ_three, evalVec, zDot, evalZΩ_add, evalZΩ_mul]

private lemma dotProduct_evalVec_zCross_left (u v : ZΩ3) :
    evalVec (zCross u v) ⬝ᵥ evalVec u = 0 := by
  rw [dotProduct, Fin.sum_univ_three]
  change evalZΩ (zCross u v).1 * evalZΩ u.1 + evalZΩ (zCross u v).2.1 * evalZΩ u.2.1 +
    evalZΩ (zCross u v).2.2 * evalZΩ u.2.2 = 0
  simp only [zCross, evalZΩ_sub, evalZΩ_mul]
  ring

private lemma dotProduct_evalVec_zCross_right (u v : ZΩ3) :
    evalVec (zCross u v) ⬝ᵥ evalVec v = 0 := by
  rw [dotProduct, Fin.sum_univ_three]
  change evalZΩ (zCross u v).1 * evalZΩ v.1 + evalZΩ (zCross u v).2.1 * evalZΩ v.2.1 +
    evalZΩ (zCross u v).2.2 * evalZΩ v.2.2 = 0
  simp only [zCross, evalZΩ_sub, evalZΩ_mul]
  ring

private lemma mk_evalVec_ne_of_zCross_ne_zero {u v : ZΩ3}
    (hu : evalVec u ≠ 0) (hv : evalVec v ≠ 0) (hcr : zCross u v ≠ zVecZero) :
    Projectivization.mk ℂ (evalVec u) hu ≠ Projectivization.mk ℂ (evalVec v) hv := by
  intro heq
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ hu hv).mp heq
  have h0 : c * evalZΩ v.1 = evalZΩ u.1 := congr_fun hc 0
  have h1 : c * evalZΩ v.2.1 = evalZΩ u.2.1 := congr_fun hc 1
  have h2 : c * evalZΩ v.2.2 = evalZΩ u.2.2 := congr_fun hc 2
  apply hcr
  rw [← evalVec_eq_zero_iff]
  funext i
  fin_cases i
  · change evalZΩ (zCross u v).1 = 0
    simp only [zCross, evalZΩ_sub, evalZΩ_mul, ← h1, ← h2]; ring
  · change evalZΩ (zCross u v).2.1 = 0
    simp only [zCross, evalZΩ_sub, evalZΩ_mul, ← h0, ← h2]; ring
  · change evalZΩ (zCross u v).2.2 = 0
    simp only [zCross, evalZΩ_sub, evalZΩ_mul, ← h0, ← h1]; ring

private def kleinVecZ (i : Fin 21) : ZΩ3 :=
  match i.1 with
  | 0  => (zOne, zZero, zZero)
  | 1  => (zZero, zOne, zZero)
  | 2  => (zZero, zZero, zOne)
  | 3  => (zZero, zOne, zOne)
  | 4  => (zZero, zOne, zNegOne)
  | 5  => (zOne, zZero, zOne)
  | 6  => (zOne, zZero, zNegOne)
  | 7  => (zOne, zOne, zZero)
  | 8  => (zOne, zNegOne, zZero)
  | 9  => (zOmega, zOne, zOne)
  | 10 => (zOne, zOmega, zOne)
  | 11 => (zOne, zOne, zOmega)
  | 12 => (zOmega, zOne, zNegOne)
  | 13 => (zNegOne, zOmega, zOne)
  | 14 => (zOne, zNegOne, zOmega)
  | 15 => (zNegOmega, zOne, zOne)
  | 16 => (zOne, zNegOmega, zOne)
  | 17 => (zOne, zOne, zNegOmega)
  | 18 => (zNegOmega, zOne, zNegOne)
  | 19 => (zNegOne, zNegOmega, zOne)
  | _  => (zOne, zNegOne, zNegOmega)

private def kleinPairMult (i j : Fin 21) : ℕ :=
  let p := zCross (kleinVecZ i) (kleinVecZ j)
  (List.finRange 21).countP fun k ↦ zIsZero (zDot p (kleinVecZ k))

private def kleinRowOk (i : Fin 21) : Bool :=
  ((List.finRange 21).filter fun j ↦ decide (i < j)).all fun j ↦
    !zVecIsZero (zCross (kleinVecZ i) (kleinVecZ j)) &&
      (kleinPairMult i j == 3 || kleinPairMult i j == 4)

private def kleinRowCount (r : ℕ) (i : Fin 21) : ℕ :=
  ((List.finRange 21).filter fun j ↦ decide (i < j)).countP fun j ↦ kleinPairMult i j == r

private lemma kleinVecZ_ne_zero : ∀ i : Fin 21, kleinVecZ i ≠ zVecZero := by decide

private lemma kleinRowOk_all : (List.finRange 21).all kleinRowOk = true := by decide

private lemma kleinRowCount_three_sum :
    ((List.finRange 21).map (kleinRowCount 3)).sum = 84 := by decide

private lemma kleinRowCount_four_sum :
    ((List.finRange 21).map (kleinRowCount 4)).sum = 126 := by decide

private lemma kleinPair_props {i j : Fin 21} (hij : i < j) :
    zCross (kleinVecZ i) (kleinVecZ j) ≠ zVecZero ∧
      (kleinPairMult i j = 3 ∨ kleinPairMult i j = 4) := by
  have hrow : kleinRowOk i = true :=
    List.all_eq_true.mp kleinRowOk_all i (List.mem_finRange i)
  have hjmem : j ∈ (List.finRange 21).filter (fun j' ↦ decide (i < j')) :=
    List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hij⟩
  have hok := List.all_eq_true.mp hrow j hjmem
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at hok
  refine ⟨fun h0 ↦ ?_, hok.2⟩
  have hz : zVecIsZero (zCross (kleinVecZ i) (kleinVecZ j)) = true :=
    (zVecIsZero_eq_true _).mpr h0
  rw [hz] at hok
  exact Bool.false_ne_true hok.1.symm

/-- The `21` dual normal vectors in `ℂ³` defining the complex Klein arrangement: the `3`
coordinate normals, the `6` `B₃` normals, and the `12` cyclic permutations of `(±ω, 1, ±1)`. -/
noncomputable def kleinNormalVec (i : Fin 21) : Fin 3 → ℂ := evalVec (kleinVecZ i)

/-- Every normal vector of the complex Klein arrangement is nonzero. -/
theorem kleinNormalVec_ne_zero (i : Fin 21) : kleinNormalVec i ≠ 0 := by
  rw [kleinNormalVec, ne_eq, evalVec_eq_zero_iff]
  exact kleinVecZ_ne_zero i

/-- The `21` dual projective points in `ℙ²_ℂ` corresponding to the lines of the Klein
arrangement. -/
noncomputable def kleinDualPoint (i : Fin 21) : ℙ ℂ (Fin 3 → ℂ) :=
  Projectivization.mk ℂ (kleinNormalVec i) (kleinNormalVec_ne_zero i)

/-- Definitional expansion of `kleinDualPoint`. -/
theorem kleinDualPoint_def (i : Fin 21) :
    kleinDualPoint i = Projectivization.mk ℂ (kleinNormalVec i) (kleinNormalVec_ne_zero i) := by
  rfl

/-- The `21` dual projective points of the Klein arrangement are pairwise distinct. -/
theorem kleinDualPoint_injective : Function.Injective kleinDualPoint := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact mk_evalVec_ne_of_zCross_ne_zero (kleinNormalVec_ne_zero i) (kleinNormalVec_ne_zero j)
      (kleinPair_props hlt).1 hij
  · exact mk_evalVec_ne_of_zCross_ne_zero (kleinNormalVec_ne_zero j) (kleinNormalVec_ne_zero i)
      (kleinPair_props hgt).1 hij.symm

/-- The complex `21`-line Klein arrangement in `ℙ²_ℂ`. -/
noncomputable def kleinArrangementComplex : Finset (Projectivization.Subspace ℂ (Fin 3 → ℂ)) :=
  dualLineArrangement (Finset.univ.map ⟨kleinDualPoint, kleinDualPoint_injective⟩)

/-- Definitional expansion of `kleinArrangementComplex`. -/
theorem kleinArrangementComplex_def :
    kleinArrangementComplex =
      dualLineArrangement (Finset.univ.map ⟨kleinDualPoint, kleinDualPoint_injective⟩) := by rfl

private noncomputable def kleinInterPt (i j : Fin 21) (hij : i < j) : ℙ ℂ (Fin 3 → ℂ) :=
  Projectivization.mk ℂ (evalVec (zCross (kleinVecZ i) (kleinVecZ j)))
    (by rw [ne_eq, evalVec_eq_zero_iff]; exact (kleinPair_props hij).1)

private lemma kleinInterPt_mem_dualLine_iff {i j : Fin 21} (hij : i < j) (k : Fin 21) :
    kleinInterPt i j hij ∈ dualLine (kleinDualPoint k) ↔
      zDot (zCross (kleinVecZ i) (kleinVecZ j)) (kleinVecZ k) = zZero := by
  rw [Projectivization.mem_dualLine_iff, kleinInterPt, kleinDualPoint,
    Projectivization.orthogonal_mk, kleinNormalVec, dotProduct_evalVec, evalZΩ_eq_zero_iff]

private lemma kleinInterPt_mem_left {i j : Fin 21} (hij : i < j) :
    kleinInterPt i j hij ∈ dualLine (kleinDualPoint i) := by
  rw [Projectivization.mem_dualLine_iff, kleinInterPt, kleinDualPoint,
    Projectivization.orthogonal_mk, kleinNormalVec]
  exact dotProduct_evalVec_zCross_left _ _

private lemma kleinInterPt_mem_right {i j : Fin 21} (hij : i < j) :
    kleinInterPt i j hij ∈ dualLine (kleinDualPoint j) := by
  rw [Projectivization.mem_dualLine_iff, kleinInterPt, kleinDualPoint,
    Projectivization.orthogonal_mk, kleinNormalVec]
  exact dotProduct_evalVec_zCross_right _ _

private lemma eq_kleinInterPt_iff {i j : Fin 21} (hij : i < j) (p : ℙ ℂ (Fin 3 → ℂ)) :
    p = kleinInterPt i j hij ↔
      p ∈ dualLine (kleinDualPoint i) ∧ p ∈ dualLine (kleinDualPoint j) := by
  constructor
  · rintro rfl; exact ⟨kleinInterPt_mem_left hij, kleinInterPt_mem_right hij⟩
  · rintro ⟨hi, hj⟩
    exact (Configuration.ofField.eq_or_eq_of_orthogonal
      (Projectivization.mem_dualLine_iff.mp hi)
      (Projectivization.mem_dualLine_iff.mp (kleinInterPt_mem_left hij))
      (Projectivization.mem_dualLine_iff.mp hj)
      (Projectivization.mem_dualLine_iff.mp (kleinInterPt_mem_right hij))).resolve_right
      (kleinDualPoint_injective.ne (ne_of_lt hij))

private lemma pointMultiplicity_klein_eq_filter_card (p : ℙ ℂ (Fin 3 → ℂ))
    [DecidablePred fun k : Fin 21 ↦ p ∈ dualLine (kleinDualPoint k)] :
    pointMultiplicity kleinArrangementComplex p =
      (Finset.univ.filter fun k : Fin 21 ↦ p ∈ dualLine (kleinDualPoint k)).card := by
  classical
  rw [kleinArrangementComplex_def, Projectivization.pointMultiplicity_dualLineArrangement,
    Projectivization.projPointCount_def]
  have heq : ((Finset.univ.map ⟨kleinDualPoint, kleinDualPoint_injective⟩).filter
      fun q ↦ q ∈ dualLine p) =
      (Finset.univ.filter fun k : Fin 21 ↦ p ∈ dualLine (kleinDualPoint k)).image
        kleinDualPoint := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_image, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Projectivization.mem_dualLine_iff]
    constructor
    · rintro ⟨⟨k, rfl⟩, hq⟩
      exact ⟨k, Projectivization.orthogonal_comm.mp hq, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k, rfl⟩, Projectivization.orthogonal_comm.mp hk⟩
  rw [heq, Finset.card_image_of_injective _ kleinDualPoint_injective]

private lemma card_filter_univ_fin_eq_countP {n : ℕ} (p : Fin n → Bool) :
    (Finset.univ.filter fun k : Fin n ↦ p k = true).card = (List.finRange n).countP p := by
  rw [Finset.card_filter, Fin.sum_univ_def, List.countP_eq_length_filter]
  have hgen : ∀ l : List (Fin n),
      (l.map fun k ↦ if p k = true then 1 else 0).sum = (l.filter p).length := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      cases hpa : p a <;> simp [hpa, ih, Nat.add_comm]
  exact hgen (List.finRange n)

private lemma pointMultiplicity_kleinInterPt {i j : Fin 21} (hij : i < j) :
    pointMultiplicity kleinArrangementComplex (kleinInterPt i j hij) = kleinPairMult i j := by
  classical
  rw [pointMultiplicity_klein_eq_filter_card, kleinPairMult, ← card_filter_univ_fin_eq_countP]
  apply congrArg Finset.card
  ext k
  simp [kleinInterPt_mem_dualLine_iff hij, zIsZero_eq_true]

private lemma exists_kleinInterPt_of_two_le {p : ℙ ℂ (Fin 3 → ℂ)}
    (hp : 2 ≤ pointMultiplicity kleinArrangementComplex p) :
    ∃ (i j : Fin 21) (hij : i < j), p = kleinInterPt i j hij := by
  classical
  rw [pointMultiplicity_klein_eq_filter_card, Nat.succ_le_iff, Finset.one_lt_card_iff] at hp
  rcases hp with ⟨i, j, hi, hj, hne⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨i, j, hlt, (eq_kleinInterPt_iff hlt p).mpr ⟨hi, hj⟩⟩
  · exact ⟨j, i, hgt, (eq_kleinInterPt_iff hgt p).mpr ⟨hj, hi⟩⟩

private lemma two_mul_card_pairs_lt {n : ℕ} (s : Finset (Fin n)) :
    2 * (s.offDiag.filter fun ij ↦ ij.1 < ij.2).card = s.card * (s.card - 1) := by
  let A := s.offDiag.filter fun ij ↦ ij.1 < ij.2
  let B := s.offDiag.filter fun ij ↦ ij.2 < ij.1
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro ij hA hB
    simp only [A, B, Finset.mem_filter] at hA hB
    exact lt_asymm hA.2 hB.2
  have hunion : A ∪ B = s.offDiag := by
    ext ⟨i, j⟩
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · rintro ⟨hi, hj, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨⟨hi, hj, hne⟩, hlt⟩
      · exact Or.inr ⟨⟨hi, hj, hne⟩, hgt⟩
  have hcardAB : B.card = A.card := by
    have hB : B = A.image Prod.swap := by
      ext ⟨i, j⟩
      simp only [A, B, Finset.mem_filter, Finset.mem_image, Finset.mem_offDiag, Prod.exists,
        Prod.swap_prod_mk, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hi, hj, hne⟩, hji⟩
        exact ⟨j, i, ⟨⟨hj, hi, hne.symm⟩, hji⟩, rfl, rfl⟩
      · rintro ⟨a, b, ⟨⟨ha, hb, hab⟩, hlt⟩, rfl, rfl⟩
        exact ⟨⟨hb, ha, hab.symm⟩, hlt⟩
    rw [hB, Finset.card_image_of_injective _ Prod.swap_injective]
  have hoff : s.offDiag.card = s.card * (s.card - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [hunion, hoff, hcardAB] at hsum
  change 2 * A.card = s.card * (s.card - 1)
  omega

private lemma double_count_klein_concurrency (r : ℕ) (hr : 2 ≤ r) :
    concurrencyCount kleinArrangementComplex r * (r * (r - 1)) =
      2 * ((List.finRange 21).map (kleinRowCount r)).sum := by
  classical
  have h𝒜 : IsProjectiveLineArrangement kleinArrangementComplex := by
    rw [kleinArrangementComplex_def]
    exact Projectivization.isProjectiveLineArrangement_dualLineArrangement _
  let P : Finset (Fin 21 × Fin 21) :=
    Finset.univ.filter fun ij ↦ ij.1 < ij.2 ∧ kleinPairMult ij.1 ij.2 = r
  let S : Finset (ℙ ℂ (Fin 3 → ℂ)) :=
    (singularPoints kleinArrangementComplex).filter fun p ↦
      pointMultiplicity kleinArrangementComplex p = r
  let f : Fin 21 × Fin 21 → ℙ ℂ (Fin 3 → ℂ) :=
    fun ij ↦ if h : ij.1 < ij.2 then kleinInterPt ij.1 ij.2 h else kleinDualPoint 0
  have hmaps : ∀ ij ∈ P, f ij ∈ S := by
    intro ij hij
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hij
    simp only [S, Finset.mem_filter, Projectivization.mem_singularPoints_iff h𝒜, f, hij.1,
      ↓reduceDIte, pointMultiplicity_kleinInterPt hij.1]
    exact ⟨by omega, hij.2⟩
  have hfiber : ∀ p ∈ S, 2 * (P.filter fun ij ↦ f ij = p).card = r * (r - 1) := by
    intro p hp
    simp only [S, Finset.mem_filter] at hp
    let I : Finset (Fin 21) := Finset.univ.filter fun k ↦ p ∈ dualLine (kleinDualPoint k)
    have hIcard : I.card = r := by
      rw [← pointMultiplicity_klein_eq_filter_card p, hp.2]
    have hfeq : (P.filter fun ij ↦ f ij = p) = I.offDiag.filter fun ij ↦ ij.1 < ij.2 := by
      ext ⟨i, j⟩
      simp only [P, I, f, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_offDiag]
      constructor
      · rintro ⟨⟨hlt, _⟩, hfp⟩
        simp only [hlt, ↓reduceDIte] at hfp
        have hmem := (eq_kleinInterPt_iff hlt p).mp hfp.symm
        exact ⟨⟨hmem.1, hmem.2, ne_of_lt hlt⟩, hlt⟩
      · rintro ⟨⟨hi, hj, _⟩, hlt⟩
        have hpeq : p = kleinInterPt i j hlt := (eq_kleinInterPt_iff hlt p).mpr ⟨hi, hj⟩
        refine ⟨⟨hlt, ?_⟩, ?_⟩
        · rw [← pointMultiplicity_kleinInterPt hlt, ← hpeq, hp.2]
        · simp only [hlt, ↓reduceDIte, hpeq]
    rw [hfeq, two_mul_card_pairs_lt I, hIcard]
  have hP_card : 2 * P.card = S.card * (r * (r - 1)) := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.mul_sum]
    have hcongr : ∑ p ∈ S, 2 * (P.filter fun ij ↦ f ij = p).card = ∑ _p ∈ S, r * (r - 1) :=
      Finset.sum_congr rfl hfiber
    rw [hcongr, Finset.sum_const, smul_eq_mul]
  have hP_sum : P.card = ((List.finRange 21).map (kleinRowCount r)).sum := by
    rw [← Fin.sum_univ_def]
    have hsplit : P.card = ∑ i : Fin 21,
        (Finset.univ.filter fun j : Fin 21 ↦ i < j ∧ kleinPairMult i j = r).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.card_filter]
    rw [hsplit]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [kleinRowCount, List.countP_eq_length_filter, List.filter_filter]
    have hpred : (Finset.univ.filter fun j : Fin 21 ↦ i < j ∧ kleinPairMult i j = r) =
        Finset.univ.filter fun j : Fin 21 ↦
          ((kleinPairMult i j == r) && decide (i < j)) = true := by
      ext j
      simp [and_comm]
    rw [hpred, card_filter_univ_fin_eq_countP, List.countP_eq_length_filter]
  rw [Projectivization.concurrencyCount_def, ← hP_card, hP_sum]

/-- **Sharpness witness (complex 21-line Klein arrangement)**: `kleinArrangementComplex` is a
projective line arrangement of `21` lines in `ℙ²_ℂ` with at most quadruple points, exact
concurrency spectrum `n₂ = 0`, `n₃ = 28`, `n₄ = 21`, hence an `M`-line arrangement with
`c₁² = 212`, `c₂ = 80`, and `c₁² / c₂ = 53 / 20`. -/
theorem kleinArrangementComplex_witness :
    IsProjectiveLineArrangement kleinArrangementComplex ∧
      kleinArrangementComplex.card = 21 ∧
      HasAtMostQuadruplePoints kleinArrangementComplex ∧
      concurrencyCount kleinArrangementComplex 2 = 0 ∧
      concurrencyCount kleinArrangementComplex 3 = 28 ∧
      concurrencyCount kleinArrangementComplex 4 = 21 ∧
      IsMLineArrangement kleinArrangementComplex ∧
      blownUpC1Sq kleinArrangementComplex 1 = 212 ∧
      orbifoldEulerNumber kleinArrangementComplex 1 = 80 ∧
      blownUpC1Sq kleinArrangementComplex 1 /
        orbifoldEulerNumber kleinArrangementComplex 1 = 53 / 20 := by
  classical
  have h𝒜 : IsProjectiveLineArrangement kleinArrangementComplex := by
    rw [kleinArrangementComplex_def]
    exact Projectivization.isProjectiveLineArrangement_dualLineArrangement _
  have hcard : kleinArrangementComplex.card = 21 := by
    rw [kleinArrangementComplex_def, Projectivization.card_dualLineArrangement,
      Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hmult34 : ∀ p : ℙ ℂ (Fin 3 → ℂ),
      2 ≤ pointMultiplicity kleinArrangementComplex p →
        pointMultiplicity kleinArrangementComplex p = 3 ∨
          pointMultiplicity kleinArrangementComplex p = 4 := by
    intro p hp
    obtain ⟨i, j, hij, rfl⟩ := exists_kleinInterPt_of_two_le hp
    rw [pointMultiplicity_kleinInterPt hij]
    exact (kleinPair_props hij).2
  have h4 : HasAtMostQuadruplePoints kleinArrangementComplex := by
    rw [hasAtMostQuadruplePoints_iff]
    intro p
    by_cases h2 : 2 ≤ pointMultiplicity kleinArrangementComplex p
    · rcases hmult34 p h2 with h3 | h4' <;> omega
    · omega
  have hn2 : concurrencyCount kleinArrangementComplex 2 = 0 := by
    rw [Projectivization.concurrencyCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hp2
    rcases hmult34 p (by omega) with h3 | h4' <;> omega
  have hn3 : concurrencyCount kleinArrangementComplex 3 = 28 := by
    have hdc := double_count_klein_concurrency 3 (by decide)
    rw [kleinRowCount_three_sum] at hdc
    omega
  have hn4 : concurrencyCount kleinArrangementComplex 4 = 21 := by
    have hdc := double_count_klein_concurrency 4 (by decide)
    rw [kleinRowCount_four_sum] at hdc
    omega
  have hM : IsMLineArrangement kleinArrangementComplex := by
    rw [isMLineArrangement_odd_iff (m := 10) (by decide) (by rw [hcard])]
    exact ⟨h4, by rw [hn2, hn3, hn4]; decide⟩
  have hc2 : orbifoldEulerNumber kleinArrangementComplex 1 = 80 := by
    rw [orbifoldEulerNumber_one_of_mLine_odd h𝒜 hM (m := 10) (by decide) (by rw [hcard])]
    norm_num
  have hc1 : blownUpC1Sq kleinArrangementComplex 1 = 212 := by
    rw [blownUpC1Sq_one_of_hasAtMostQuadruplePoints h𝒜 h4, hcard, hn2, hn3, hn4]
    norm_num
  have hratio : blownUpC1Sq kleinArrangementComplex 1 /
      orbifoldEulerNumber kleinArrangementComplex 1 = 53 / 20 := by
    rw [hc1, hc2]; norm_num
  exact ⟨h𝒜, hcard, h4, hn2, hn3, hn4, hM, hc1, hc2, hratio⟩

/-- The complex `21`-line Klein arrangement attains equality in the odd-degree sharp Chern ratio
upper bound at `m = 10` (`d = 21`), with common value `53 / 20`. -/
theorem kleinArrangementComplex_sharpness :
    blownUpC1Sq kleinArrangementComplex 1 /
        orbifoldEulerNumber kleinArrangementComplex 1 =
      (8 * (10 : ℚ) ^ 2 - 17 * (10 : ℚ) + 6) / (3 * (10 : ℚ) * ((10 : ℚ) - 2)) := by
  have hratio := kleinArrangementComplex_witness.2.2.2.2.2.2.2.2.2
  rw [hratio]
  norm_num

end KleinWitness

end Papers.arxiv_2504_05872
