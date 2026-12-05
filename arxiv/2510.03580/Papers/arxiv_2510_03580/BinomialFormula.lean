module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Burnham-Schmidt, Nicolle González,
   "Pinnacles for complex reflection groups", arXiv:2510.03580,
   https://arxiv.org/abs/2510.03580, DOI: https://doi.org/10.1016/j.disc.2026.115222. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Choose.Sum

import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Binomial Enumeration Formulas and Recurrences for Wreath Pinnacle Sets

Algebraic binomial formulas `apsPositiveSum` and `apsAltSum`, closed-form equivalence, Pascal and
slice recurrences, polynomial degree analysis (`apsPolynomial`), exponential lower bound, and
Table 1 evaluations, proved under standard Lean axioms.

## Main declarations

- `apsPositiveSum`, `apsAltSum`, `apsAltSum_eq_apsPositiveSum_int`,
  `apsPositiveSum_eq_apsAltSum`.
- `apsPositiveSum_succ_eq_sum`, `apsAltSum_add_one_eq_sum`, `apsAltSum_recurrence`,
  `apsPositiveSum_recurrence`.
- `apsPolynomial`, `natDegree_apsPolynomial`, `leadingCoeff_apsPolynomial`,
  `eval_apsPolynomial_eq_apsPositiveSum`, `two_pow_le_apsPositiveSum`,
  `apsAltSum_diff_eq`, `apsPositiveSum_diff_eq`, `source_erratum_table1_eight_three`.

## Source correspondence

Corresponds to Sections 2.2 and 3 of `Arxiv.tex`
(`arXiv:2510.03580`, lines 738–906, 1039–1050; `\label{thm:pinn-formula}`,
`\label{cor:pinformula}`, `\label{cor:APS}`, `\label{thm:recursion2}`, `\label{cor:reduction}`,
Table 1). In Table 1 (`Arxiv.tex` line 790), `#\APS(8, 3)` is printed as `32`, whereas the exact
value at `(m, n, d) = (8, 3, 1)` is `23` (`source_erratum_table1_eight_three`).
-/

@[expose] public section

namespace Papers.arxiv_2510_03580

section DefinitionsAndBaseCases

/-- Positive binomial sum formula for the number of admissible pinnacle sets of cardinality at
most `d` in $\mathbb{Z}_m \wr S_n$:
$\sum_{k=0}^d (m - 1)^k \binom{n}{k} \binom{n - k - 1}{d - k}$. -/
def apsPositiveSum (m n d : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (d + 1), (m - 1) ^ k * n.choose k * (n - k - 1).choose (d - k)

theorem apsPositiveSum_def (m n d : ℕ) :
    apsPositiveSum m n d =
      ∑ k ∈ Finset.range (d + 1), (m - 1) ^ k * n.choose k * (n - k - 1).choose (d - k) :=
  rfl

/-- Alternating binomial sum formula for the number of admissible pinnacle sets of cardinality at
most `d` in $\mathbb{Z}_m \wr S_n$:
$\sum_{i=0}^d \binom{n}{i} m^i (-1)^{i + d}$. -/
def apsAltSum (m : ℤ) (n d : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (d + 1), (n.choose i : ℤ) * m ^ i * (-1 : ℤ) ^ (i + d)

theorem apsAltSum_def (m : ℤ) (n d : ℕ) :
    apsAltSum m n d =
      ∑ i ∈ Finset.range (d + 1), (n.choose i : ℤ) * m ^ i * (-1 : ℤ) ^ (i + d) :=
  rfl

/-- At `d = 0`, the positive sum `apsPositiveSum m n 0` equals `1`. -/
@[simp, grind =] theorem apsPositiveSum_zero_d (m n : ℕ) : apsPositiveSum m n 0 = 1 := by
  simp [apsPositiveSum_def]

/-- At `d = 0`, the alternating sum `apsAltSum m n 0` equals `1`. -/
@[simp, grind =] theorem apsAltSum_zero_d (m : ℤ) (n : ℕ) : apsAltSum m n 0 = 1 := by
  simp [apsAltSum_def]

/-- At `m = 1`, the positive sum collapses to the `k = 0` term `(n - 1).choose d`. -/
@[simp, grind =] theorem apsPositiveSum_one (n d : ℕ) :
    apsPositiveSum 1 n d = (n - 1).choose d := by
  rw [apsPositiveSum_def, Finset.sum_range_succ']
  simp

/-- At `m = 1` and `0 < n`, the alternating sum evaluates to `((n - 1).choose d : ℤ)` for every
`d : ℕ`. -/
theorem apsAltSum_one {n : ℕ} (hn : 0 < n) (d : ℕ) :
    apsAltSum 1 n d = ((n - 1).choose d : ℤ) := by
  rw [apsAltSum_def]
  have hsum :
      (∑ i ∈ Finset.range (d + 1), (n.choose i : ℤ) * (1 : ℤ) ^ i * (-1 : ℤ) ^ (i + d)) =
        (-1 : ℤ) ^ d * ∑ i ∈ Finset.range (d + 1), ((-1 : ℤ) ^ i * (n.choose i : ℤ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [one_pow, mul_one, pow_add]
    ring
  rw [hsum, (Nat.sub_add_cancel hn).symm, Int.alternating_sum_range_choose_eq_choose,
    ← mul_assoc, ← mul_pow]
  simp

end DefinitionsAndBaseCases

section Equivalence

/-- Polynomial/integer equivalence between the alternating sum and the positive-form sum:
for every `m : ℤ` and `d < n`, `apsAltSum m n d` equals
`∑ k ∈ Finset.range (d + 1), (m - 1) ^ k * (n.choose k : ℤ) * ((n - k - 1).choose (d - k) : ℤ)`.
-/
theorem apsAltSum_eq_apsPositiveSum_int (m : ℤ) {n d : ℕ} (hdn : d < n) :
    apsAltSum m n d =
      ∑ k ∈ Finset.range (d + 1),
        (m - 1) ^ k * (n.choose k : ℤ) * ((n - k - 1).choose (d - k) : ℤ) := by
  rw [apsAltSum_def]
  have hexp : ∀ i ∈ Finset.range (d + 1),
      (n.choose i : ℤ) * m ^ i * (-1 : ℤ) ^ (i + d) =
        ∑ k ∈ Finset.range (i + 1),
          (m - 1) ^ k * (n.choose k : ℤ) * (-1 : ℤ) ^ (d - k) *
            ((-1 : ℤ) ^ (i - k) * ((n - k).choose (i - k) : ℤ)) := by
    intro i hi
    have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hm_pow : m ^ i =
        ∑ k ∈ Finset.range (i + 1), (m - 1) ^ k * (1 : ℤ) ^ (i - k) * (i.choose k : ℤ) := by
      simpa only [sub_add_cancel] using add_pow (m - 1) (1 : ℤ) i
    rw [hm_pow, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hki : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hmul : (n.choose i : ℤ) * (i.choose k : ℤ) =
        (n.choose k : ℤ) * ((n - k).choose (i - k) : ℤ) := by
      exact_mod_cast Nat.choose_mul hki
    have hsign : (-1 : ℤ) ^ (i + d) = (-1 : ℤ) ^ (d - k) * (-1 : ℤ) ^ (i - k) := by
      have hpar : i + d = (d - k) + (i - k) + 2 * k := by omega
      rw [hpar, pow_add, pow_add, pow_mul]
      norm_num
    rw [one_pow, mul_one, hsign]
    calc
      (n.choose i : ℤ) * ((m - 1) ^ k * (i.choose k : ℤ)) *
          ((-1 : ℤ) ^ (d - k) * (-1 : ℤ) ^ (i - k))
        = (m - 1) ^ k * ((n.choose i : ℤ) * (i.choose k : ℤ)) *
            (-1 : ℤ) ^ (d - k) * (-1 : ℤ) ^ (i - k) := by ring
      _ = (m - 1) ^ k * ((n.choose k : ℤ) * ((n - k).choose (i - k) : ℤ)) *
            (-1 : ℤ) ^ (d - k) * (-1 : ℤ) ^ (i - k) := by rw [hmul]
      _ = (m - 1) ^ k * (n.choose k : ℤ) * (-1 : ℤ) ^ (d - k) *
            ((-1 : ℤ) ^ (i - k) * ((n - k).choose (i - k) : ℤ)) := by ring
  rw [Finset.sum_congr rfl hexp]
  let f : ℕ → ℕ → ℤ := fun k j ↦
    (m - 1) ^ k * (n.choose k : ℤ) * (-1 : ℤ) ^ (d - k) *
      ((-1 : ℤ) ^ j * ((n - k).choose j : ℤ))
  change (∑ i ∈ Finset.range (d + 1), ∑ k ∈ Finset.range (i + 1), f k (i - k)) = _
  rw [Finset.sum_range_diag_flip (d + 1) f]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hlen : d + 1 - k = (d - k) + 1 := by omega
  have hnk : n - k = (n - k - 1) + 1 := by omega
  dsimp only [f]
  rw [hlen, ← Finset.mul_sum]
  have halt : (∑ j ∈ Finset.range ((d - k) + 1), (-1 : ℤ) ^ j * ((n - k).choose j : ℤ)) =
      (-1 : ℤ) ^ (d - k) * ((n - k - 1).choose (d - k) : ℤ) := by
    rw [hnk]
    exact Int.alternating_sum_range_choose_eq_choose
  rw [halt]
  have hsign2 : (-1 : ℤ) ^ (d - k) * (-1 : ℤ) ^ (d - k) = 1 := by
    rw [← mul_pow]
    simp
  calc
    (m - 1) ^ k * (n.choose k : ℤ) * (-1 : ℤ) ^ (d - k) *
        ((-1 : ℤ) ^ (d - k) * ((n - k - 1).choose (d - k) : ℤ))
      = (m - 1) ^ k * (n.choose k : ℤ) *
          ((-1 : ℤ) ^ (d - k) * (-1 : ℤ) ^ (d - k)) * ((n - k - 1).choose (d - k) : ℤ) := by ring
    _ = (m - 1) ^ k * (n.choose k : ℤ) * ((n - k - 1).choose (d - k) : ℤ) := by
        rw [hsign2, mul_one]

/-- Equivalence between the positive and alternating binomial formulas for `1 ≤ m` and `d < n`. -/
theorem apsPositiveSum_eq_apsAltSum {m n d : ℕ} (hm : 1 ≤ m) (hdn : d < n) :
    (apsPositiveSum m n d : ℤ) = apsAltSum (m : ℤ) n d := by
  rw [apsAltSum_eq_apsPositiveSum_int (m : ℤ) hdn, apsPositiveSum_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  push_cast [Int.ofNat_sub hm]
  ring

end Equivalence

section Recurrences

/-- Recursive binomial identity for `apsPositiveSum`: for `1 ≤ m` and all `n, d : ℕ`,
`apsPositiveSum (m + 1) n d` equals
`∑ i ∈ Finset.range (d + 1), n.choose i * apsPositiveSum m (n - i) (d - i)`. -/
theorem apsPositiveSum_succ_eq_sum {m : ℕ} (hm : 1 ≤ m) (n d : ℕ) :
    apsPositiveSum (m + 1) n d =
      ∑ i ∈ Finset.range (d + 1), n.choose i * apsPositiveSum m (n - i) (d - i) := by
  rw [apsPositiveSum_def]
  have hm_eq : m + 1 - 1 = (m - 1) + 1 := by omega
  have hexp : ∀ s ∈ Finset.range (d + 1),
      (m + 1 - 1) ^ s * n.choose s * (n - s - 1).choose (d - s) =
        ∑ i ∈ Finset.range (s + 1),
          n.choose i * ((m - 1) ^ (s - i) * (n - i).choose (s - i) *
            ((n - i) - (s - i) - 1).choose ((d - i) - (s - i))) := by
    intro s _
    rw [hm_eq, add_comm (m - 1) 1, add_pow, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have his : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hmul : n.choose s * s.choose i = n.choose i * (n - i).choose (s - i) :=
      Nat.choose_mul his
    have hn_sub : n - s - 1 = (n - i) - (s - i) - 1 := by omega
    have hd_sub : d - s = (d - i) - (s - i) := by omega
    rw [one_pow, one_mul, hn_sub, hd_sub]
    calc
      (m - 1) ^ (s - i) * s.choose i * n.choose s *
          ((n - i) - (s - i) - 1).choose ((d - i) - (s - i))
        = (m - 1) ^ (s - i) * (n.choose s * s.choose i) *
            ((n - i) - (s - i) - 1).choose ((d - i) - (s - i)) := by ring
      _ = n.choose i * ((m - 1) ^ (s - i) * (n - i).choose (s - i) *
            ((n - i) - (s - i) - 1).choose ((d - i) - (s - i))) := by rw [hmul]; ring
  rw [Finset.sum_congr rfl hexp]
  let f : ℕ → ℕ → ℕ := fun i j ↦
    n.choose i * ((m - 1) ^ j * (n - i).choose j * ((n - i) - j - 1).choose ((d - i) - j))
  change (∑ s ∈ Finset.range (d + 1), ∑ i ∈ Finset.range (s + 1), f i (s - i)) = _
  rw [Finset.sum_range_diag_flip (d + 1) f]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hlen : d + 1 - i = (d - i) + 1 := by omega
  dsimp only [f]
  rw [hlen, ← Finset.mul_sum, apsPositiveSum_def]

/-- Recursive binomial identity for `apsAltSum`: for every `m : ℤ` and all `n, d : ℕ`,
`apsAltSum (m + 1) n d` equals
`∑ i ∈ Finset.range (d + 1), (n.choose i : ℤ) * apsAltSum m (n - i) (d - i)`. -/
theorem apsAltSum_add_one_eq_sum (m : ℤ) (n d : ℕ) :
    apsAltSum (m + 1) n d =
      ∑ i ∈ Finset.range (d + 1), (n.choose i : ℤ) * apsAltSum m (n - i) (d - i) := by
  rw [apsAltSum_def]
  have hexp : ∀ s ∈ Finset.range (d + 1),
      (n.choose s : ℤ) * (m + 1) ^ s * (-1 : ℤ) ^ (s + d) =
        ∑ i ∈ Finset.range (s + 1),
          (n.choose i : ℤ) * (((n - i).choose (s - i) : ℤ) * m ^ (s - i) *
            (-1 : ℤ) ^ ((s - i) + (d - i))) := by
    intro s hs
    have hsd : s ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hpow : (m + 1) ^ s =
        ∑ i ∈ Finset.range (s + 1), (1 : ℤ) ^ i * m ^ (s - i) * (s.choose i : ℤ) := by
      rw [add_comm m 1]
      exact add_pow (1 : ℤ) m s
    rw [hpow, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have his : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hmul : (n.choose s : ℤ) * (s.choose i : ℤ) =
        (n.choose i : ℤ) * ((n - i).choose (s - i) : ℤ) := by
      exact_mod_cast Nat.choose_mul his
    have hsign : (-1 : ℤ) ^ (s + d) = (-1 : ℤ) ^ ((s - i) + (d - i)) := by
      have hpar : s + d = (s - i) + (d - i) + 2 * i := by omega
      rw [hpar, pow_add, pow_mul]
      norm_num
    rw [one_pow, one_mul, hsign]
    calc
      (n.choose s : ℤ) * (m ^ (s - i) * (s.choose i : ℤ)) * (-1 : ℤ) ^ ((s - i) + (d - i))
        = ((n.choose s : ℤ) * (s.choose i : ℤ)) * m ^ (s - i) *
            (-1 : ℤ) ^ ((s - i) + (d - i)) := by ring
      _ = (n.choose i : ℤ) * (((n - i).choose (s - i) : ℤ) * m ^ (s - i) *
            (-1 : ℤ) ^ ((s - i) + (d - i))) := by rw [hmul]; ring
  rw [Finset.sum_congr rfl hexp]
  let f : ℕ → ℕ → ℤ := fun i j ↦
    (n.choose i : ℤ) * (((n - i).choose j : ℤ) * m ^ j * (-1 : ℤ) ^ (j + (d - i)))
  change (∑ s ∈ Finset.range (d + 1), ∑ i ∈ Finset.range (s + 1), f i (s - i)) = _
  rw [Finset.sum_range_diag_flip (d + 1) f]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hlen : d + 1 - i = (d - i) + 1 := by omega
  dsimp only [f]
  rw [hlen, ← Finset.mul_sum, apsAltSum_def]

/-- Pascal-type recurrence for `apsAltSum` (generalizing the OEIS A119258 triangle at `m = 2`):
for `1 ≤ n` and `1 ≤ d`,
`apsAltSum m n d = m * apsAltSum m (n - 1) (d - 1) + apsAltSum m (n - 1) d`. -/
theorem apsAltSum_recurrence (m : ℤ) {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    apsAltSum m n d = m * apsAltSum m (n - 1) (d - 1) + apsAltSum m (n - 1) d := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hd
  simp only [Nat.add_sub_cancel, apsAltSum_def]
  rw [Finset.sum_range_succ', Finset.sum_range_succ' _ (d' + 1)]
  have hchoose : ∀ i ∈ Finset.range (d' + 1),
      ((n' + 1).choose (i + 1) : ℤ) * m ^ (i + 1) * (-1 : ℤ) ^ (i + 1 + (d' + 1)) =
        m * ((n'.choose i : ℤ) * m ^ i * (-1 : ℤ) ^ (i + d')) +
          (n'.choose (i + 1) : ℤ) * m ^ (i + 1) * (-1 : ℤ) ^ (i + 1 + (d' + 1)) := by
    intro i _
    have hsign : (-1 : ℤ) ^ (i + 1 + (d' + 1)) = (-1 : ℤ) ^ (i + d') := by
      rw [show i + 1 + (d' + 1) = (i + d') + 2 by omega, pow_add]
      norm_num
    rw [Nat.choose_succ_succ', Nat.cast_add, add_mul, add_mul, pow_succ']
    nth_rw 1 [hsign]
    ring
  rw [Finset.sum_congr rfl hchoose, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, zero_add]
  ring

/-- Pascal-type recurrence for `apsPositiveSum`: for `1 ≤ m`, `1 ≤ d`, and `d < n - 1`,
`apsPositiveSum m n d = m * apsPositiveSum m (n - 1) (d - 1) + apsPositiveSum m (n - 1) d`. -/
theorem apsPositiveSum_recurrence {m n d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (hdn : d < n - 1) :
    apsPositiveSum m n d =
      m * apsPositiveSum m (n - 1) (d - 1) + apsPositiveSum m (n - 1) d := by
  apply Nat.cast_injective (R := ℤ)
  push_cast
  rw [apsPositiveSum_eq_apsAltSum hm (by omega),
    apsPositiveSum_eq_apsAltSum hm (by omega),
    apsPositiveSum_eq_apsAltSum hm hdn]
  exact apsAltSum_recurrence (m : ℤ) (by omega) hd

end Recurrences

section GrowthAndReduction

/-- The polynomial in `m` of degree `(n - 1) / 2` over `ℤ` whose evaluation at `m` equals
`apsAltSum m n ((n - 1) / 2)` (and hence `#\APS(m, n)` for `1 ≤ m`, `0 < n`). -/
noncomputable def apsPolynomial (n : ℕ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range ((n - 1) / 2 + 1),
    Polynomial.C ((n.choose i : ℤ) * (-1 : ℤ) ^ (i + (n - 1) / 2)) * Polynomial.X ^ i

theorem apsPolynomial_def (n : ℕ) :
    apsPolynomial n = ∑ i ∈ Finset.range ((n - 1) / 2 + 1),
      Polynomial.C ((n.choose i : ℤ) * (-1 : ℤ) ^ (i + (n - 1) / 2)) * Polynomial.X ^ i :=
  rfl

/-- Coefficients of `apsPolynomial n`. -/
@[simp, grind =] theorem coeff_apsPolynomial (n j : ℕ) :
    (apsPolynomial n).coeff j =
      if j ≤ (n - 1) / 2 then (n.choose j : ℤ) * (-1 : ℤ) ^ (j + (n - 1) / 2) else 0 := by
  rw [apsPolynomial_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hj : j ≤ (n - 1) / 2
  · simp only [hj, ↓reduceIte]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hij.symm]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hnot
  · simp only [hj, ↓reduceIte]
    rw [Finset.sum_eq_zero]
    intro i hi
    have hid : i ≤ (n - 1) / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hne : j ≠ i := fun h ↦ hj (h ▸ hid)
    simp [hne]

/-- The degree-`(n - 1) / 2` coefficient of `apsPolynomial n` is the positive integer
`(n.choose ((n - 1) / 2) : ℤ)`. -/
private lemma coeff_apsPolynomial_top (n : ℕ) :
    (apsPolynomial n).coeff ((n - 1) / 2) = (n.choose ((n - 1) / 2) : ℤ) := by
  simp only [coeff_apsPolynomial, le_rfl, ↓reduceIte]
  have hsign : (-1 : ℤ) ^ ((n - 1) / 2 + (n - 1) / 2) = 1 := by
    rw [← two_mul, pow_mul]
    norm_num
  rw [hsign, mul_one]

/-- `apsPolynomial n` is nonzero for every `n : ℕ`. -/
theorem apsPolynomial_ne_zero (n : ℕ) : apsPolynomial n ≠ 0 := by
  intro hzero
  have hcoeff : (apsPolynomial n).coeff ((n - 1) / 2) = 0 := by
    rw [hzero, Polynomial.coeff_zero]
  rw [coeff_apsPolynomial_top] at hcoeff
  have hpos : 0 < n.choose ((n - 1) / 2) := Nat.choose_pos (by omega)
  omega

/-- The `natDegree` of `apsPolynomial n` is `(n - 1) / 2` for every `n : ℕ`. -/
@[simp, grind =] theorem natDegree_apsPolynomial (n : ℕ) :
    (apsPolynomial n).natDegree = (n - 1) / 2 := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    simp only [coeff_apsPolynomial, not_le_of_gt hN, ↓reduceIte]
  · rw [coeff_apsPolynomial_top]
    exact_mod_cast Nat.choose_ne_zero (by omega)

/-- The `degree` of `apsPolynomial n` is `((n - 1) / 2 : WithBot ℕ)`. -/
@[simp, grind =] theorem degree_apsPolynomial (n : ℕ) :
    (apsPolynomial n).degree = ((n - 1) / 2 : ℕ) := by
  rw [Polynomial.degree_eq_natDegree (apsPolynomial_ne_zero n), natDegree_apsPolynomial]

/-- The leading coefficient of `apsPolynomial n` is `(n.choose ((n - 1) / 2) : ℤ)`. -/
@[simp, grind =] theorem leadingCoeff_apsPolynomial (n : ℕ) :
    (apsPolynomial n).leadingCoeff = (n.choose ((n - 1) / 2) : ℤ) := by
  rw [Polynomial.leadingCoeff, natDegree_apsPolynomial, coeff_apsPolynomial_top]

/-- Evaluation of `apsPolynomial n` at `m : ℤ` equals `apsAltSum m n ((n - 1) / 2)`. -/
@[simp, grind =] theorem eval_apsPolynomial (m : ℤ) (n : ℕ) :
    Polynomial.eval m (apsPolynomial n) = apsAltSum m n ((n - 1) / 2) := by
  rw [apsPolynomial_def, apsAltSum_def, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  ring

/-- For `1 ≤ m` and `0 < n`, evaluating `apsPolynomial n` at `(m : ℤ)` yields
`(apsPositiveSum m n ((n - 1) / 2) : ℤ)`. -/
theorem eval_apsPolynomial_nat {m n : ℕ} (hm : 1 ≤ m) (hn : 0 < n) :
    Polynomial.eval (m : ℤ) (apsPolynomial n) = (apsPositiveSum m n ((n - 1) / 2) : ℤ) := by
  rw [eval_apsPolynomial, apsPositiveSum_eq_apsAltSum hm (by omega)]

/-- For `m : ℤ` with `1 ≤ m` and `0 < n`, evaluating `apsPolynomial n` at `m` yields
`(apsPositiveSum m.toNat n ((n - 1) / 2) : ℤ)`. -/
theorem eval_apsPolynomial_eq_apsPositiveSum {m : ℤ} {n : ℕ} (hm : 1 ≤ m) (hn : 0 < n) :
    Polynomial.eval m (apsPolynomial n) = (apsPositiveSum m.toNat n ((n - 1) / 2) : ℤ) := by
  have hm_eq : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (by omega)
  have hm_nat : 1 ≤ m.toNat := by omega
  rw [← hm_eq]
  exact eval_apsPolynomial_nat hm_nat hn

/-- Exponential lower bound in `n`: for `2 ≤ m` and all `n : ℕ`,
`2 ^ ((n - 1) / 2) ≤ apsPositiveSum m n ((n - 1) / 2)`. -/
theorem two_pow_le_apsPositiveSum {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    2 ^ ((n - 1) / 2) ≤ apsPositiveSum m n ((n - 1) / 2) := by
  set d := (n - 1) / 2
  rw [← Nat.sum_range_choose d, apsPositiveSum_def]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hd_sub : d ≤ n - 1 := Nat.div_le_self (n - 1) 2
  have hpow : 1 ≤ (m - 1) ^ k := Nat.one_le_pow k (m - 1) (by omega)
  have hch1 : d.choose k ≤ n.choose k := Nat.choose_le_choose k (by omega)
  have hch2 : 1 ≤ (n - k - 1).choose (d - k) := Nat.choose_pos (by omega)
  calc
    d.choose k = 1 * d.choose k * 1 := by ring
    _ ≤ (m - 1) ^ k * n.choose k * (n - k - 1).choose (d - k) := by gcongr

/-- Difference identity for `apsAltSum (p * k)` and `apsAltSum p` at general parameters
`n, d : ℕ`. -/
theorem apsAltSum_mul_sub_eq (p k : ℤ) (n d : ℕ) :
    apsAltSum (p * k) n d - apsAltSum p n d =
      ∑ i ∈ Finset.range (d + 1),
        (n.choose i : ℤ) * p ^ i * (k ^ i - 1) * (-1 : ℤ) ^ (i + d) := by
  rw [apsAltSum_def, apsAltSum_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_pow]
  ring

/-- Alternating-sum difference identity for the odd-length complex reflection group reduction
formula (`\label{cor:reduction}`):
`apsAltSum ((p * k : ℕ) : ℤ) (2 * r + 1) r - apsAltSum (p : ℤ) (2 * r + 1) r` equals the
binomial alternating sum over `Finset.range (r + 1)`. -/
theorem apsAltSum_diff_eq (p k r : ℕ) :
    apsAltSum ((p * k : ℕ) : ℤ) (2 * r + 1) r - apsAltSum (p : ℤ) (2 * r + 1) r =
      ∑ i ∈ Finset.range (r + 1),
        ((2 * r + 1).choose i : ℤ) * (p : ℤ) ^ i * ((k : ℤ) ^ i - 1) * (-1 : ℤ) ^ (i + r) := by
  rw [Nat.cast_mul]
  exact apsAltSum_mul_sub_eq (p : ℤ) (k : ℤ) (2 * r + 1) r

/-- Positive-sum difference identity for the odd-length complex reflection group reduction formula
(`\label{cor:reduction}`): for `1 ≤ p` and `1 ≤ k`,
`(apsPositiveSum (p * k) (2 * r + 1) r : ℤ) - (apsPositiveSum p (2 * r + 1) r : ℤ)` equals the
binomial alternating sum over `Finset.range (r + 1)`. -/
theorem apsPositiveSum_diff_eq {p k : ℕ} (hp : 1 ≤ p) (hk : 1 ≤ k) (r : ℕ) :
    (apsPositiveSum (p * k) (2 * r + 1) r : ℤ) - (apsPositiveSum p (2 * r + 1) r : ℤ) =
      ∑ i ∈ Finset.range (r + 1),
        ((2 * r + 1).choose i : ℤ) * (p : ℤ) ^ i * ((k : ℤ) ^ i - 1) * (-1 : ℤ) ^ (i + r) := by
  have hpk : 1 ≤ p * k := Nat.mul_pos hp hk
  rw [apsPositiveSum_eq_apsAltSum hpk (by omega), apsPositiveSum_eq_apsAltSum hp (by omega)]
  exact apsAltSum_diff_eq p k r

end GrowthAndReduction

section Witnesses

/-- Concrete Table 1 check: `apsPositiveSum 2 5 2 = 31`. -/
theorem apsPositiveSum_two_five_two : apsPositiveSum 2 5 2 = 31 := by
  decide

/-- Concrete Table 1 check: `apsPositiveSum 2 6 2 = 49`. -/
theorem apsPositiveSum_two_six_two : apsPositiveSum 2 6 2 = 49 := by
  decide

/-- Concrete Table 1 check: `apsPositiveSum 3 5 2 = 76`. -/
theorem apsPositiveSum_three_five_two : apsPositiveSum 3 5 2 = 76 := by
  decide

/-- Concrete Table 1 check: `apsPositiveSum 8 3 1 = 23`. -/
theorem apsPositiveSum_eight_three_one : apsPositiveSum 8 3 1 = 23 := by
  decide

/-- Table 1 erratum witness (`Arxiv.tex` line 790): at `m = 8, n = 3`, `#\APS(8, 3)` is printed
as `32` in the source table whereas the exact value is `23` (`3 * 8 - 1 = 23`). -/
theorem source_erratum_table1_eight_three :
    apsPositiveSum 8 3 1 = 23 ∧ apsPositiveSum 8 3 1 ≠ 32 := by
  decide

/-- Concrete polynomial degree and evaluation witness at `n = 5`, `m = 2`:
`(apsPolynomial 5).natDegree = 2` and `Polynomial.eval 2 (apsPolynomial 5) = 31`. -/
theorem apsPolynomial_five_witness :
    (apsPolynomial 5).natDegree = 2 ∧ Polynomial.eval 2 (apsPolynomial 5) = 31 := by
  refine ⟨natDegree_apsPolynomial 5, ?_⟩
  change Polynomial.eval ((2 : ℕ) : ℤ) (apsPolynomial 5) = ((31 : ℕ) : ℤ)
  rw [eval_apsPolynomial_nat (by decide) (by decide), show (5 - 1) / 2 = 2 from rfl,
    apsPositiveSum_two_five_two]

end Witnesses

end Papers.arxiv_2510_03580
