module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoit Cloitre, "On a Family of Nested
   Recurrences and Their Arithmetical Solutions", arXiv:2506.00093 (2025-05-30),
   https://arxiv.org/abs/2506.00093. Original paper copyright (c) 2025 Benoit Cloitre, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Papers.arxiv_2506_00093.Solution

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Partial Sums for $m = 2$ and Combinatorial Lattice-Pair Bijection

This module formalizes Section 6.2 of Benoit Cloitre,
*On a Family of Nested Recurrences and Their Arithmetical Solutions* (`arXiv:2506.00093`):

- The partial sums $A_m(n) = \sum_{i=1}^n a(i)$ (`partialSum`).
- Specialization of $h(n)$ and $a_{\mathrm{sol}}(n)$ at $m = 2$:
  $h(n) = \lfloor \sqrt{n - 1} \rfloor$ and $a_{\mathrm{sol}}(n) = n - \lfloor \sqrt{n - 1} \rfloor$
  for $n \ge 1$.
- The square-root ceiling/floor identity $\lceil \sqrt{n} \rceil - 1 = \lfloor \sqrt{n - 1} \rfloor$
  for $n \ge 1$ (`natCeil_sqrt_sub_one_eq_natFloor_sqrt_sub_one`).
- The combinatorial partial-sum count
  $S(n) = |\{(x, y) \in \mathbb{Z}^+ \times \mathbb{Z}^+ \mid y \le x \le y^2, x \le n\}|$
  (`combPartialSumTwo`) and the theorem $A_2(n) = S(n)$ (`partialSum_aSol_two_eq`).

## Main declarations

- `Arxiv250600093.partialSum`, `Arxiv250600093.partialSum_def`,
  `Arxiv250600093.partialSum_zero`, `Arxiv250600093.partialSum_succ`
- `Arxiv250600093.hSeq_two_eq`, `Arxiv250600093.aSol_two_eq`
- `Arxiv250600093.natCeil_sqrt_sub_one_eq_natFloor_sqrt_sub_one`
- `Arxiv250600093.partialSumPairSet`, `Arxiv250600093.combPartialSumTwo`,
  `Arxiv250600093.partialSum_aSol_two_eq`

## Source correspondence

- `nested_V4.tex`, Section 6.2:
  - $A_m(n) = \sum_{i=1}^n a(i)$: `partialSum`, `partialSum_zero`, `partialSum_succ`.
  - $a(n) = n - \lfloor \sqrt{n - 1} \rfloor$ for $m = 2$: `hSeq_two_eq`, `aSol_two_eq`.
  - $\lceil \sqrt{n} \rceil - 1 = \lfloor \sqrt{n - 1} \rfloor$:
    `natCeil_sqrt_sub_one_eq_natFloor_sqrt_sub_one`.
  - $S(n) = |\{(x,y) \in \mathbb{Z}^+ \times \mathbb{Z}^+ \mid y \le x \le y^2, x \le n\}|$ and
    $A_2(n) = S(n)$: `partialSumPairSet`, `combPartialSumTwo`, `partialSum_aSol_two_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Arxiv250600093

section PartialSums

/-- Partial sum $A(n) = \sum_{i=1}^n a(i)$ of a 1-indexed sequence
$a : \mathbb{N} \to \mathbb{N}$. -/
def partialSum (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 n, a i

/-- Defining formula for `partialSum`. -/
theorem partialSum_def (a : ℕ → ℕ) (n : ℕ) :
    partialSum a n = ∑ i ∈ Finset.Icc 1 n, a i := rfl

/-- Evaluation `partialSum a 0 = 0`. -/
@[simp, grind =]
theorem partialSum_zero (a : ℕ → ℕ) : partialSum a 0 = 0 := by
  simp [partialSum_def]

/-- Step recurrence `partialSum a (n + 1) = partialSum a n + a (n + 1)`. -/
theorem partialSum_succ (a : ℕ → ℕ) (n : ℕ) :
    partialSum a (n + 1) = partialSum a n + a (n + 1) := by
  rw [partialSum_def, partialSum_def, Finset.sum_Icc_succ_top (by omega)]

end PartialSums

section SquareSpecialization

/-- For $m = 2$ and $n \ge 1$, $h(n) = \lfloor \sqrt{n - 1} \rfloor$. -/
theorem hSeq_two_eq {n : ℕ} (hn : 1 ≤ n) :
    hSeq 2 n = Nat.floor (Real.sqrt ((n : ℝ) - 1)) := by
  rw [hSeq_eq_natFloor (m := 2) (by decide) hn]
  congr 1
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hsqrt : Real.sqrt (((2 : ℝ) - 2) ^ 2 + 8 * (2 : ℝ) * ((n : ℝ) - 1)) =
      4 * Real.sqrt ((n : ℝ) - 1) := by
    have heq : ((2 : ℝ) - 2) ^ 2 + 8 * (2 : ℝ) * ((n : ℝ) - 1) =
        (4 : ℝ) ^ 2 * ((n : ℝ) - 1) := by ring
    rw [heq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  push_cast
  rw [hsqrt]
  ring

/-- For $m = 2$ and $n \ge 1$, $a_{\mathrm{sol}}(n) = n - \lfloor \sqrt{n - 1} \rfloor$. -/
theorem aSol_two_eq {n : ℕ} (hn : 1 ≤ n) :
    aSol 2 n = n - Nat.floor (Real.sqrt ((n : ℝ) - 1)) := by
  rw [aSol_def, hSeq_two_eq hn]

/-- For $n \ge 1$, $1 \le \lceil \sqrt{n} \rceil$. -/
theorem one_le_natCeil_sqrt {n : ℕ} (hn : 1 ≤ n) : 1 ≤ Nat.ceil (Real.sqrt (n : ℝ)) := by
  rw [Nat.one_le_ceil_iff]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact lt_of_lt_of_le (by norm_num) (Real.one_le_sqrt.mpr hn1)

/-- For $n \ge 1$, $\lceil \sqrt{n} \rceil - 1 = \lfloor \sqrt{n - 1} \rfloor$. -/
theorem natCeil_sqrt_sub_one_eq_natFloor_sqrt_sub_one {n : ℕ} (hn : 1 ≤ n) :
    Nat.ceil (Real.sqrt (n : ℝ)) - 1 = Nat.floor (Real.sqrt ((n : ℝ) - 1)) := by
  have hc_pos : 1 ≤ Nat.ceil (Real.sqrt (n : ℝ)) := one_le_natCeil_sqrt hn
  set k : ℕ := Nat.ceil (Real.sqrt (n : ℝ)) - 1
  have hceil : Nat.ceil (Real.sqrt (n : ℝ)) = k + 1 := by omega
  have hlt_sqrt : (k : ℝ) < Real.sqrt (n : ℝ) := by
    by_contra hge
    have hle : Real.sqrt (n : ℝ) ≤ (k : ℝ) := not_lt.mp hge
    have hc_le : Nat.ceil (Real.sqrt (n : ℝ)) ≤ k := Nat.ceil_le.mpr hle
    omega
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ (k : ℝ) + 1 := by
    have := Nat.le_ceil (Real.sqrt (n : ℝ))
    rw [hceil] at this
    simpa [Nat.cast_add, Nat.cast_one] using this
  have hsq_lt : k ^ 2 < n := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h1 : (k : ℝ) ^ 2 < (Real.sqrt (n : ℝ)) ^ 2 := by nlinarith
    have h2 : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    rw [h2] at h1
    exact_mod_cast h1
  have hle_sq : n ≤ (k + 1) ^ 2 := by
    have h1 : (Real.sqrt (n : ℝ)) ^ 2 ≤ ((k : ℝ) + 1) ^ 2 := by
      nlinarith [Real.sqrt_nonneg (n : ℝ)]
    have h2 : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    rw [h2] at h1
    exact_mod_cast h1
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hlo : (k : ℝ) ≤ Real.sqrt ((n : ℝ) - 1) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hnat : k ^ 2 ≤ n - 1 := by omega
    have hreal : ((k ^ 2 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn, Nat.cast_one]
    push_cast at hreal
    linarith
  have hhi : Real.sqrt ((n : ℝ) - 1) < (k : ℝ) + 1 := by
    refine (Real.sqrt_lt' (by positivity)).2 ?_
    have hnat : n - 1 < (k + 1) ^ 2 := by omega
    have hreal : ((n - 1 : ℕ) : ℝ) < (((k + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn, Nat.cast_one]
    push_cast at hreal
    linarith
  exact ((Nat.floor_eq_iff (Real.sqrt_nonneg _)).2 ⟨hlo, hhi⟩).symm

end SquareSpecialization

section CombinatorialPartialSums

/-- The finite set of integer pairs $(x, y) \in \{1, \dots, n\}^2$ satisfying $y \le x \le y^2$. -/
def partialSumPairSet (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p ↦ p.2 ≤ p.1 ∧ p.1 ≤ p.2 ^ 2)

/-- Defining formula for `partialSumPairSet`. -/
theorem partialSumPairSet_def (n : ℕ) :
    partialSumPairSet n =
      (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p ↦ p.2 ≤ p.1 ∧ p.1 ≤ p.2 ^ 2) := rfl

/-- The combinatorial partial-sum count
$S(n) = |\{(x, y) \in \mathbb{Z}^+ \times \mathbb{Z}^+ \mid y \le x \le y^2, x \le n\}|$. -/
def combPartialSumTwo (n : ℕ) : ℕ :=
  (partialSumPairSet n).card

/-- Defining formula for `combPartialSumTwo`. -/
theorem combPartialSumTwo_def (n : ℕ) :
    combPartialSumTwo n = (partialSumPairSet n).card := rfl

/-- Evaluation `combPartialSumTwo 0 = 0`. -/
@[simp, grind =]
theorem combPartialSumTwo_zero : combPartialSumTwo 0 = 0 := by
  simp [combPartialSumTwo_def, partialSumPairSet_def]

private lemma mem_partialSumPairSet_iff {n : ℕ} {p : ℕ × ℕ} :
    p ∈ partialSumPairSet n ↔ 1 ≤ p.1 ∧ p.1 ≤ n ∧ 1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ p.2 ^ 2 := by
  rw [partialSumPairSet_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, ⟨h3, _⟩⟩, h4, h5⟩
    exact ⟨h1, h2, h3, h4, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨⟨h1, h2⟩, ⟨h3, le_trans h4 h2⟩⟩, h4, h5⟩

/-- Step recurrence for `combPartialSumTwo`:
$S(n + 1) = S(n) + a_{\mathrm{sol},2}(n + 1)$. -/
theorem combPartialSumTwo_succ (n : ℕ) :
    combPartialSumTwo (n + 1) = combPartialSumTwo n + aSol 2 (n + 1) := by
  set m : ℕ := n + 1
  have hm1 : 1 ≤ m := by omega
  set slice : Finset (ℕ × ℕ) :=
    (Finset.Icc (Nat.ceil (Real.sqrt (m : ℝ))) m).image (fun y ↦ (m, y))
  have hsplit : partialSumPairSet m = partialSumPairSet n ∪ slice := by
    ext ⟨x, y⟩
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, slice,
      mem_partialSumPairSet_iff]
    constructor
    · rintro ⟨hx1, hxm, hy1, hyx, hxy2⟩
      rcases eq_or_lt_of_le hxm with rfl | hxlt
      · right
        refine ⟨y, ⟨?_, hyx⟩, rfl⟩
        rw [Nat.ceil_le]
        exact Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg y, by exact_mod_cast hxy2⟩
      · left
        exact ⟨hx1, by omega, hy1, hyx, hxy2⟩
    · rintro (⟨hx1, hxn, hy1, hyx, hxy2⟩ | ⟨y', ⟨hc, hym⟩, hpair⟩)
      · exact ⟨hx1, by omega, hy1, hyx, hxy2⟩
      · obtain ⟨hx_eq, hy_eq⟩ := Prod.mk.inj hpair
        subst hx_eq
        subst hy_eq
        have hy1 : 1 ≤ y' := le_trans (one_le_natCeil_sqrt hm1) hc
        have hsqrt : Real.sqrt (m : ℝ) ≤ (y' : ℝ) := Nat.ceil_le.mp hc
        have hsq_real : (m : ℝ) ≤ (y' : ℝ) ^ 2 := by
          have h1 : (Real.sqrt (m : ℝ)) ^ 2 ≤ (y' : ℝ) ^ 2 :=
            pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
          rwa [Real.sq_sqrt (Nat.cast_nonneg m)] at h1
        have hsq : m ≤ y' ^ 2 := by exact_mod_cast hsq_real
        exact ⟨hm1, le_rfl, hy1, hym, hsq⟩
  have hdisj : Disjoint (partialSumPairSet n) slice := by
    rw [Finset.disjoint_left]
    intro ⟨x, y⟩ hmem hslice
    rw [mem_partialSumPairSet_iff] at hmem
    simp only [slice, Finset.mem_image] at hslice
    rcases hslice with ⟨y', _, hpair⟩
    obtain ⟨rfl, _⟩ := Prod.mk.inj hpair
    omega
  have hcard_slice : slice.card = aSol 2 m := by
    rw [Finset.card_image_of_injective _ (fun y₁ y₂ h ↦ (Prod.mk.inj h).2), Nat.card_Icc]
    have hceil_le : Nat.ceil (Real.sqrt (m : ℝ)) ≤ m := by
      rw [Nat.ceil_le]
      refine Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg m, ?_⟩
      have hle_sq : m ≤ m ^ 2 := by nlinarith
      exact_mod_cast hle_sq
    have hc1 : 1 ≤ Nat.ceil (Real.sqrt (m : ℝ)) := one_le_natCeil_sqrt hm1
    rw [aSol_two_eq hm1, ← natCeil_sqrt_sub_one_eq_natFloor_sqrt_sub_one hm1]
    omega
  rw [combPartialSumTwo_def, combPartialSumTwo_def, hsplit, Finset.card_union_of_disjoint hdisj,
    hcard_slice]

/-- Main partial-sum theorem for $m = 2$: $A_2(n) = S(n)$ for all $n \in \mathbb{N}$. -/
theorem partialSum_aSol_two_eq (n : ℕ) : partialSum (aSol 2) n = combPartialSumTwo n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [partialSum_succ, combPartialSumTwo_succ, ih]

end CombinatorialPartialSums

end Arxiv250600093
