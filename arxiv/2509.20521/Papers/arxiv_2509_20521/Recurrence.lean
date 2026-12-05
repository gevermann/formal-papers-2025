module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Hopkins, Augustine Munagi, "Scaled
   Arndt Compositions", arXiv:2509.20521 (v1, 2025-09-24), https://arxiv.org/abs/2509.20521v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_20521.Bijection
public import Papers.arxiv_2509_20521.RestrictedGenerating
public import Mathlib.Data.Nat.Fib.Basic

/-!
# Generating Functions, Recurrences, and Enumerative Tables for Scaled Arndt Compositions

This module connects the scaled Arndt bijection (`Bijection`) with the restricted-composition
generating-function and recurrence framework (`RestrictedGenerating`) to formalize the main
recurrences, rational generating functions, classical Fibonacci and $(s + 1)$-bonacci families,
and all concrete tables from Brian Hopkins and Augustine Munagi, *Scaled Arndt Compositions*
(`arXiv:2509.20521v1`), under standard Lean axioms.

For all positive integers $s$ and $t$, the bijection from `Bijection` identifies the scaled Arndt
count $a_{s,t}(n)$ with the number of compositions of $n$ into parts belonging to the periodic
set `periodicPartSet (s + t) s (residueTerm s t)` of congruence classes modulo $s + t$ generated
by $m_r = r + \lceil (r t + 1) / s \rceil$ for $0 \le r < s$. Because every $m_r$ satisfies
$1 \le m_r < s + t$ and `residueTerm s t` is strictly increasing, the formal power series
$$A_{s,t}(X) = \sum_{n \ge 0} a_{s,t}(n) X^n$$
satisfies
$$\left(1 - X^{s + t} - \sum_{r = 0}^{s - 1} X^{m_r}\right) A_{s,t}(X) = 1 - X^{s + t},$$
yielding the repaired linear recurrence for $s + t < n$, the initial-value recurrence for
$1 \le n \le s + t$, and fast kernel evaluation via `periodicCompositionRec`.

## Main declarations

* `Papers.arxiv_2509_20521.mem_periodicPartSet_residueTerm_iff`,
  `Papers.arxiv_2509_20521.congruenceCompositions_eq_restrictedCompositions`,
  `Papers.arxiv_2509_20521.scaledArndtCount_eq_restrictedCompositionCount`,
  `Papers.arxiv_2509_20521.scaledArndtCount_eq_periodicCompositionRec`: identification of
  $A_{s,t}(n)$ counts with periodic restricted compositions and their computable recursion for all
  $0 < s$ and $0 < t$.
* `Papers.arxiv_2509_20521.scaledArndtSeries`,
  `Papers.arxiv_2509_20521.scaledArndtSeries_denom_mul`,
  `Papers.arxiv_2509_20521.scaledArndtSeries_eq_mul_inv`: formal generating function $A_{s,t}(X)$
  and its rational formula $(1 - X^{s + t}) / (1 - X^{s + t} - \sum_{r=0}^{s-1} X^{m_r})$.
* `Papers.arxiv_2509_20521.scaledArndtCount_recurrence`,
  `Papers.arxiv_2509_20521.scaledArndtCount_recurrence_Ico`,
  `Papers.arxiv_2509_20521.scaledArndtCount_recurrence_div_gcd`,
  `Papers.arxiv_2509_20521.scaledArndtCount_le_add`: repaired linear recurrence (including the
  $r = 0$ summand $a_{s,t}(n - 1)$), reduced-order recurrence via $\gcd(s, t)$, and initial-value
  recurrence for $1 \le n \le s + t$.
* `Papers.arxiv_2509_20521.scaledArndtCount_gt_unrepaired_rhs`,
  `Papers.arxiv_2509_20521.corollary2_unrepaired_counterexample_2_3_6`,
  `Papers.arxiv_2509_20521.recurrence_boundary_ne_at_add_2_3_5`: proof that omitting $r = 0$
  makes the right-hand side strictly smaller than $a_{s,t}(n)$ for all $0 < s$, $0 < t$, and
  $s + t < n$, plus sharp boundary behavior at $n = s + t$.
* `Papers.arxiv_2509_20521.scaledArndtCount_one_one`,
  `Papers.arxiv_2509_20521.scaledArndtCount_one_left_recurrence`,
  `Papers.arxiv_2509_20521.scaledArndtCount_one_right_recurrence`: Arndt's Fibonacci theorem
  $a_{1,1}(n) = F_n$ ($n \ge 1$) and the one-parameter $(1, t)$ and $(s, 1)$ families.
* `Papers.arxiv_2509_20521.table2_residues` and
  `Papers.arxiv_2509_20521.table3_counts`: complete verification of the modulus-5 series, the 19
  coprime cells of the residue table, and all 7 unindexed counting sequences.

## Source correspondence

* Section 1 & Section 2 Fibonacci identity (`HMx.tex`, lines 32--39):
  `scaledArndtCount_one_one`, `scaledArndtSeries_one_one`.
* Table 2 (`\label{bigex}`, `HMx.tex`, lines 76--91): `table2_row1` through `table2_row5`,
  `table2_residues`.
* Corollary 2 (`\label{rec}`, `HMx.tex`, lines 95--110): `scaledArndtSeries_denom_mul`,
  `scaledArndtSeries_eq_mul_inv`, `scaledArndtCount_recurrence`,
  `scaledArndtCount_recurrence_Ico`, `scaledArndtCount_recurrence_div_gcd`,
  `scaledArndtCount_le_add`, `scaledArndtCount_one_le_and_le_two_pow`.
* Modulus-5 generating functions and initial expansions (`HMx.tex`, lines 112--122):
  `scaledArndtSeries_one_four`, `scaledArndtCount_one_four_values`,
  `scaledArndtSeries_two_three`, `scaledArndtCount_two_three_values`,
  `scaledArndtSeries_three_two`, `scaledArndtCount_three_two_values`,
  `scaledArndtSeries_four_one`, `scaledArndtCount_four_one_values`.
* OEIS families (`HMx.tex`, line 125): `scaledArndtCount_one_left_le`,
  `scaledArndtCount_one_left_recurrence`, `mem_periodicPartSet_one_right_iff`,
  `scaledArndtCount_one_right_recurrence`, `scaledArndtCount_three_four_values`.
* Table 3 (`\label{missing}`, `HMx.tex`, lines 127--142):
  `scaledArndtCount_2_3_table3`, `scaledArndtCount_3_2_table3`,
  `scaledArndtCount_2_5_table3`, `scaledArndtCount_4_3_table3`,
  `scaledArndtCount_5_2_table3`, `scaledArndtCount_3_5_table3`,
  `scaledArndtCount_5_3_table3`, `table3_counts`.

## Formalization Notes

* In `arXiv:2509.20521v1`, Corollary 2 (`\label{rec}`, `HMx.tex`, lines 95--98) displays the sum
  starting at `r = 1` (`Finset.Ico 1 s`) instead of `r = 0` (`Finset.range s`), omitting the
  $m_0 = 1$ summand $a_{s,t}(n - 1)$ that appears in its own proof (`HMx.tex`, lines 104--106) and
  all subsequent examples (`HMx.tex`, lines 113--141); it also omits the side condition
  `s + t < n` needed to clear the `1 - x^{s + t}` numerator. We prove in
  `scaledArndtCount_gt_unrepaired_rhs` that the printed `r = 1` sum is strictly smaller than
  $a_{s,t}(n)$ for every $0 < s$, $0 < t$, and $s + t < n$ (including coprime pairs such as
  `(s, t, n) = (2, 3, 6)` in `corollary2_unrepaired_counterexample_2_3_6`), and prove in
  `scaledArndtCount_add_ne_recurrence_rhs` and `recurrence_boundary_ne_at_add_2_3_5` that at the
  boundary $n = s + t$ even the `r = 0` recurrence sum exceeds $a_{s,t}(s + t)$ by $1$.
-/

public section

namespace Papers.arxiv_2509_20521

open scoped Finset

/-! ### 1. Bridging Scaled Arndt Counts and Periodic Restricted Compositions -/

/-- Membership in `periodicPartSet (s + t) s (residueTerm s t)` is equivalent to
`IsAllowedResiduePart s t`. -/
theorem mem_periodicPartSet_residueTerm_iff {s t p : ℕ} :
    p ∈ periodicPartSet (s + t) s (residueTerm s t) ↔ IsAllowedResiduePart s t p := by
  rw [mem_periodicPartSet, isAllowedResiduePart_def]

private theorem residueTerm_pos_forall {s : ℕ} (hs : 0 < s) (t : ℕ) :
    ∀ r < s, 1 ≤ residueTerm s t r :=
  fun r _ ↦ one_le_residueTerm hs t r

private theorem residueTerm_lt_add_forall {s t : ℕ} (hs : 0 < s) (ht : 0 < t) :
    ∀ r < s, residueTerm s t r < s + t :=
  fun _ hr ↦ residueTerm_lt_add hs ht hr

private theorem residueTerm_injOn {s : ℕ} (hs : 0 < s) (t : ℕ) :
    Set.InjOn (residueTerm s t) (Set.Iio s) :=
  (residueTerm_strictMono hs t).injective.injOn

/-- Whenever `0 < s`, `1` belongs to `periodicPartSet (s + t) s (residueTerm s t)`. -/
theorem one_mem_periodicPartSet_residueTerm {s : ℕ} (hs : 0 < s) (t : ℕ) :
    1 ∈ periodicPartSet (s + t) s (residueTerm s t) :=
  one_mem_periodicPartSet hs (residueTerm_zero hs t)

/-- The `Finset` of congruence-restricted compositions `congruenceCompositions s t n` coincides
with `restrictedCompositions (periodicPartSet (s + t) s (residueTerm s t)) n`. -/
theorem congruenceCompositions_eq_restrictedCompositions (s t n : ℕ) :
    congruenceCompositions s t n =
      restrictedCompositions (periodicPartSet (s + t) s (residueTerm s t)) n := by
  ext c
  rw [mem_congruenceCompositions, mem_restrictedCompositions,
    isCongruenceRestricted_def, hasPartsIn_def]
  simp only [mem_periodicPartSet_residueTerm_iff]

/-- The count `congruenceCompositionCount s t n` coincides with the restricted composition count
for `periodicPartSet (s + t) s (residueTerm s t)`. -/
theorem congruenceCompositionCount_eq_restrictedCompositionCount (s t n : ℕ) :
    congruenceCompositionCount s t n =
      restrictedCompositionCount (periodicPartSet (s + t) s (residueTerm s t)) n := by
  rw [congruenceCompositionCount_def, restrictedCompositionCount_def,
    congruenceCompositions_eq_restrictedCompositions]

/-- For all positive `s` and `t`, the scaled Arndt count `scaledArndtCount s t n` equals the
restricted composition count
`restrictedCompositionCount (periodicPartSet (s + t) s (residueTerm s t)) n`. -/
theorem scaledArndtCount_eq_restrictedCompositionCount {s t : ℕ} (hs : 0 < s) (ht : 0 < t)
    (n : ℕ) :
    scaledArndtCount s t n =
      restrictedCompositionCount (periodicPartSet (s + t) s (residueTerm s t)) n := by
  rw [scaledArndtCount_eq_congruenceCompositionCount hs ht n,
    congruenceCompositionCount_eq_restrictedCompositionCount]

/-- For all positive `s` and `t` and every `n`, `scaledArndtCount s t n` equals the computable
recurrence `periodicCompositionRec (s + t) s (residueTerm s t) n`. -/
theorem scaledArndtCount_eq_periodicCompositionRec {s t : ℕ} (hs : 0 < s) (ht : 0 < t) (n : ℕ) :
    scaledArndtCount s t n =
      periodicCompositionRec (s + t) s (residueTerm s t) n := by
  rw [scaledArndtCount_eq_restrictedCompositionCount hs ht n]
  exact restrictedCompositionCount_periodic_eq_rec
    (residueTerm_pos_forall hs t)
    (residueTerm_lt_add_forall hs ht)
    (residueTerm_injOn hs t) n

/-- Pure natural-number arithmetic form of `scaledArndtCount_eq_periodicCompositionRec`,
replacing the rational ceiling in `residueTerm` by `r + (r * t / s + 1)`. -/
theorem scaledArndtCount_eq_periodicCompositionRec_nat {s t : ℕ} (hs : 0 < s) (ht : 0 < t)
    (n : ℕ) :
    scaledArndtCount s t n =
      periodicCompositionRec (s + t) s (fun r ↦ r + (r * t / s + 1)) n := by
  rw [scaledArndtCount_eq_periodicCompositionRec hs ht n]
  have hm : residueTerm s t = fun r ↦ r + (r * t / s + 1) :=
    funext fun r ↦ residueTerm_eq_add_div_succ hs r t
  rw [hm]

/-- Elementary bounds $1 \le a_{s,t}(n) \le 2^{n - 1}$ for all `s, t, n` with `0 < n`. -/
theorem scaledArndtCount_one_le_and_le_two_pow (s t : ℕ) {n : ℕ} (hn : 0 < n) :
    1 ≤ scaledArndtCount s t n ∧ scaledArndtCount s t n ≤ 2 ^ (n - 1) :=
  scaledArndtCount_bounds hn s t

/-! ### 2. Generating Function and Repaired Recurrence -/

/-- Formal power series $\sum_{n \ge 0} a_{s,t}(n) X^n$ over a semiring `R` enumerating scaled
Arndt compositions with parameters `(s, t)`. -/
noncomputable def scaledArndtSeries (R : Type*) [Semiring R] (s t : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (scaledArndtCount s t n : R)

/-- Unfolding characterization of `scaledArndtSeries`. -/
theorem scaledArndtSeries_def (R : Type*) [Semiring R] (s t : ℕ) :
    scaledArndtSeries R s t = PowerSeries.mk fun n ↦ (scaledArndtCount s t n : R) := by
  rfl

/-- Coefficient of $X^n$ in `scaledArndtSeries R s t` is `(scaledArndtCount s t n : R)`. -/
@[simp]
theorem coeff_scaledArndtSeries (R : Type*) [Semiring R] (s t n : ℕ) :
    PowerSeries.coeff n (scaledArndtSeries R s t) = (scaledArndtCount s t n : R) := by
  exact PowerSeries.coeff_mk n _

/-- Constant coefficient of `scaledArndtSeries R s t` is `1`. -/
@[simp]
theorem constantCoeff_scaledArndtSeries (R : Type*) [Semiring R] (s t : ℕ) :
    PowerSeries.constantCoeff (scaledArndtSeries R s t) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_scaledArndtSeries,
    scaledArndtCount_zero, Nat.cast_one]

/-- Scaling invariance of `scaledArndtSeries` under multiplying `(s, t)` by a positive `k`. -/
theorem scaledArndtSeries_mul_left (R : Type*) [Semiring R] {k : ℕ} (hk : 0 < k) (s t : ℕ) :
    scaledArndtSeries R (k * s) (k * t) = scaledArndtSeries R s t := by
  ext n
  simp only [coeff_scaledArndtSeries, scaledArndtCount_mul_left hk]

/-- Scaling invariance of `scaledArndtSeries` under dividing `(s, t)` by `s.gcd t`. -/
theorem scaledArndtSeries_div_gcd (R : Type*) [Semiring R] (s t : ℕ) :
    scaledArndtSeries R (s / s.gcd t) (t / s.gcd t) = scaledArndtSeries R s t := by
  ext n
  simp only [coeff_scaledArndtSeries, scaledArndtCount_div_gcd]

/-- Identification of `scaledArndtSeries R s t` with the restricted-composition generating
function for `periodicPartSet (s + t) s (residueTerm s t)` when `0 < s` and `0 < t`. -/
theorem scaledArndtSeries_eq_restrictedCompositionSeries (R : Type*) [Semiring R] {s t : ℕ}
    (hs : 0 < s) (ht : 0 < t) :
    scaledArndtSeries R s t =
      restrictedCompositionSeries R (periodicPartSet (s + t) s (residueTerm s t)) := by
  ext n
  rw [coeff_scaledArndtSeries, coeff_restrictedCompositionSeries,
    scaledArndtCount_eq_restrictedCompositionCount hs ht n]

/-- Geometric-series identity for the part-indicator power series of
`periodicPartSet (s + t) s (residueTerm s t)`. -/
theorem one_sub_X_pow_mul_partIndicatorSeries_scaledArndt (R : Type*) [CommRing R] {s t : ℕ}
    (hs : 0 < s) (ht : 0 < t) :
    (1 - PowerSeries.X ^ (s + t)) *
        partIndicatorSeries R (periodicPartSet (s + t) s (residueTerm s t)) =
      ∑ r ∈ Finset.range s, PowerSeries.X ^ residueTerm s t r :=
  one_sub_X_pow_mul_partIndicatorSeries_periodic R
    (residueTerm_pos_forall hs t)
    (residueTerm_lt_add_forall hs ht)
    (residueTerm_injOn hs t)

/-- Rational generating-function identity for scaled Arndt compositions:
`(1 - X ^ (s + t) - ∑ r ∈ Finset.range s, X ^ residueTerm s t r) * scaledArndtSeries R s t`
equals `1 - X ^ (s + t)` over any commutative ring `R`, for all `0 < s` and `0 < t`. -/
theorem scaledArndtSeries_denom_mul (R : Type*) [CommRing R] {s t : ℕ} (hs : 0 < s) (ht : 0 < t) :
    (1 - PowerSeries.X ^ (s + t) - ∑ r ∈ Finset.range s, PowerSeries.X ^ residueTerm s t r) *
        scaledArndtSeries R s t =
      1 - PowerSeries.X ^ (s + t) := by
  rw [scaledArndtSeries_eq_restrictedCompositionSeries R hs ht]
  exact periodic_denom_mul_restrictedCompositionSeries R
    (residueTerm_pos_forall hs t)
    (residueTerm_lt_add_forall hs ht)
    (residueTerm_injOn hs t)

/-- The denominator power series `1 - X ^ (s + t) - ∑ r ∈ Finset.range s, X ^ residueTerm s t r`
is a unit in `PowerSeries R` whenever `0 < s`. -/
theorem isUnit_scaledArndt_denom (R : Type*) [CommRing R] {s : ℕ} (hs : 0 < s) (t : ℕ) :
    IsUnit
      (1 - PowerSeries.X ^ (s + t) - ∑ r ∈ Finset.range s, PowerSeries.X ^ residueTerm s t r :
        PowerSeries R) :=
  isUnit_periodic_denom R (Nat.add_pos_left hs t) (residueTerm_pos_forall hs t)

/-- Rational inverse formula expressing `scaledArndtSeries R s t` as
`(1 - X ^ (s + t)) * Ring.inverse (1 - X ^ (s + t) - ∑ r ∈ range s, X ^ residueTerm s t r)`. -/
theorem scaledArndtSeries_eq_mul_inv (R : Type*) [CommRing R] {s t : ℕ}
    (hs : 0 < s) (ht : 0 < t) :
    scaledArndtSeries R s t =
      (1 - PowerSeries.X ^ (s + t)) *
        Ring.inverse
          (1 - PowerSeries.X ^ (s + t) -
            ∑ r ∈ Finset.range s, PowerSeries.X ^ residueTerm s t r) := by
  rw [scaledArndtSeries_eq_restrictedCompositionSeries R hs ht]
  exact restrictedCompositionSeries_periodic_eq_mul_inv R (Nat.add_pos_left hs t)
    (residueTerm_pos_forall hs t)
    (residueTerm_lt_add_forall hs ht)
    (residueTerm_injOn hs t)

/-- Reduced rational generating-function identity for arbitrary positive `(s, t)` using
`s' = s / s.gcd t` and `t' = t / s.gcd t`, avoiding common factors in `1 - X ^ (s + t)`. -/
theorem scaledArndtSeries_denom_mul_div_gcd (R : Type*) [CommRing R] {s t : ℕ}
    (hs : 0 < s) (ht : 0 < t) :
    (1 - PowerSeries.X ^ (s / s.gcd t + t / s.gcd t) -
        ∑ r ∈ Finset.range (s / s.gcd t),
          PowerSeries.X ^ residueTerm (s / s.gcd t) (t / s.gcd t) r) *
        scaledArndtSeries R s t =
      1 - PowerSeries.X ^ (s / s.gcd t + t / s.gcd t) := by
  have hs' : 0 < s / s.gcd t :=
    Nat.div_pos (Nat.le_of_dvd hs (Nat.gcd_dvd_left s t)) (Nat.gcd_pos_of_pos_left t hs)
  have ht' : 0 < t / s.gcd t :=
    Nat.div_pos (Nat.le_of_dvd ht (Nat.gcd_dvd_right s t)) (Nat.gcd_pos_of_pos_left t hs)
  rw [← scaledArndtSeries_div_gcd R s t]
  exact scaledArndtSeries_denom_mul R hs' ht'

/-- Linear recurrence for scaled Arndt compositions: for all `0 < s`, `0 < t`, and `s + t < n`,
`scaledArndtCount s t n` equals the sum over `r ∈ Finset.range s` of
`scaledArndtCount s t (n - residueTerm s t r)` plus `scaledArndtCount s t (n - (s + t))`. -/
theorem scaledArndtCount_recurrence {s t n : ℕ} (hs : 0 < s) (ht : 0 < t) (hn : s + t < n) :
    scaledArndtCount s t n =
      (∑ r ∈ Finset.range s, scaledArndtCount s t (n - residueTerm s t r)) +
        scaledArndtCount s t (n - (s + t)) := by
  simp only [scaledArndtCount_eq_restrictedCompositionCount hs ht]
  exact restrictedCompositionCount_periodic_recurrence
    (residueTerm_pos_forall hs t)
    (residueTerm_lt_add_forall hs ht)
    (residueTerm_injOn hs t) hn

/-- Split form of the scaled Arndt linear recurrence isolating the `r = 0` (`m₀ = 1`) term
`scaledArndtCount s t (n - 1)` from the `1 ≤ r < s` sum over `Finset.Ico 1 s`. -/
theorem scaledArndtCount_recurrence_Ico {s t n : ℕ} (hs : 0 < s) (ht : 0 < t) (hn : s + t < n) :
    scaledArndtCount s t n =
      scaledArndtCount s t (n - 1) +
        (∑ r ∈ Finset.Ico 1 s, scaledArndtCount s t (n - residueTerm s t r)) +
        scaledArndtCount s t (n - (s + t)) := by
  have hsplit : Finset.range s = insert 0 (Finset.Ico 1 s) := by
    ext r
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [scaledArndtCount_recurrence hs ht hn, hsplit, Finset.sum_insert (by simp),
    residueTerm_zero hs t]

/-- Explicit ceiling-expression form of the repaired Corollary 2 linear recurrence for all `0 < s`,
`0 < t`, and `s + t < n`. -/
theorem scaledArndtCount_recurrence_ceil {s t n : ℕ} (hs : 0 < s) (ht : 0 < t) (hn : s + t < n) :
    scaledArndtCount s t n =
      (∑ r ∈ Finset.range s,
        scaledArndtCount s t (n - r - ⌈((r * t + 1 : ℚ) / s)⌉₊)) +
        scaledArndtCount s t (n - s - t) := by
  rw [scaledArndtCount_recurrence hs ht hn, Nat.sub_add_eq n s t]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [residueTerm_def, Nat.sub_add_eq]

/-- Reduced-order linear recurrence for arbitrary positive parameters `(s, t)` via `gcd` reduction:
letting `s' = s / s.gcd t` and `t' = t / s.gcd t`, `scaledArndtCount s t n` satisfies the
recurrence of order `s' + t'` for all `s' + t' < n`. -/
theorem scaledArndtCount_recurrence_div_gcd {s t n : ℕ} (hs : 0 < s) (ht : 0 < t)
    (hn : s / s.gcd t + t / s.gcd t < n) :
    scaledArndtCount s t n =
      (∑ r ∈ Finset.range (s / s.gcd t),
        scaledArndtCount s t (n - residueTerm (s / s.gcd t) (t / s.gcd t) r)) +
        scaledArndtCount s t (n - (s / s.gcd t + t / s.gcd t)) := by
  have hs' : 0 < s / s.gcd t :=
    Nat.div_pos (Nat.le_of_dvd hs (Nat.gcd_dvd_left s t)) (Nat.gcd_pos_of_pos_left t hs)
  have ht' : 0 < t / s.gcd t :=
    Nat.div_pos (Nat.le_of_dvd ht (Nat.gcd_dvd_right s t)) (Nat.gcd_pos_of_pos_left t hs)
  simp_rw [← scaledArndtCount_div_gcd s t]
  exact scaledArndtCount_recurrence hs' ht' hn

/-- Initial-value recurrence for `1 ≤ n ≤ s + t`: `scaledArndtCount s t n` sums
`scaledArndtCount s t (n - residueTerm s t r)` over `r < s` with `residueTerm s t r ≤ n`. -/
theorem scaledArndtCount_le_add {s t n : ℕ} (hs : 0 < s) (ht : 0 < t) (hn1 : 1 ≤ n)
    (hn2 : n ≤ s + t) :
    scaledArndtCount s t n =
      ∑ r ∈ (Finset.range s).filter (fun r ↦ residueTerm s t r ≤ n),
        scaledArndtCount s t (n - residueTerm s t r) := by
  simp only [scaledArndtCount_eq_restrictedCompositionCount hs ht]
  exact restrictedCompositionCount_periodic_le
    (residueTerm_pos_forall hs t)
    (residueTerm_lt_add_forall hs ht)
    (residueTerm_injOn hs t) hn1 hn2

private def scaledArndtRecAux (s t : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | fuel + 1, n + 1 =>
    let rowSum :=
      (((List.range s).filter (fun r ↦ decide (r + (r * t / s + 1) ≤ n + 1))).map
        (fun r ↦ scaledArndtRecAux s t fuel (n + 1 - (r + (r * t / s + 1))))).sum
    if n + 1 ≤ s + t then rowSum
    else rowSum + scaledArndtRecAux s t fuel (n + 1 - (s + t))

private def scaledArndtRec (s t n : ℕ) : ℕ :=
  scaledArndtRecAux s t n n

private lemma list_range_filter_map_sum (s : ℕ) (p : ℕ → Prop) [DecidablePred p] (f : ℕ → ℕ) :
    (((List.range s).filter (fun r ↦ decide (p r))).map f).sum =
      ∑ r ∈ Finset.range s, if p r then f r else 0 := by
  induction s with
  | zero => rfl
  | succ k ih =>
      rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, ih,
        Finset.sum_range_succ]
      by_cases hk : p k <;> simp [hk]

private lemma scaledArndtCount_eq_scaledArndtRecAux {s t : ℕ} (hs : 0 < s) (ht : 0 < t) :
    ∀ fuel n, n ≤ fuel → scaledArndtCount s t n = scaledArndtRecAux s t fuel n
  | 0, n, hn => by
      obtain rfl : n = 0 := by omega
      exact scaledArndtCount_zero s t
  | fuel + 1, 0, _ => scaledArndtCount_zero s t
  | fuel + 1, n + 1, hn => by
      simp only [scaledArndtRecAux, list_range_filter_map_sum]
      by_cases hle : n + 1 ≤ s + t
      · rw [ite_eq_left hle, scaledArndtCount_le_add hs ht (Nat.succ_pos n) hle, Finset.sum_filter]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [residueTerm_eq_add_div_succ hs r t]
        by_cases hmr : r + (r * t / s + 1) ≤ n + 1
        · rw [ite_eq_left hmr, ite_eq_left hmr]
          have h1 : 1 ≤ r + (r * t / s + 1) := by lia
          exact scaledArndtCount_eq_scaledArndtRecAux hs ht fuel
            (n + 1 - (r + (r * t / s + 1))) (by omega)
        · rw [ite_eq_right hmr, ite_eq_right hmr]
      · rw [ite_eq_right hle, scaledArndtCount_recurrence hs ht (by omega : s + t < n + 1),
          ← scaledArndtCount_eq_scaledArndtRecAux hs ht fuel (n + 1 - (s + t)) (by omega)]
        congr 1
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hr' : r < s := Finset.mem_range.mp hr
        have hlt := residueTerm_lt_add hs ht hr'
        rw [residueTerm_eq_add_div_succ hs r t] at hlt ⊢
        have h1 : 1 ≤ r + (r * t / s + 1) := by lia
        have hmr : r + (r * t / s + 1) ≤ n + 1 := by omega
        rw [ite_eq_left hmr]
        exact scaledArndtCount_eq_scaledArndtRecAux hs ht fuel
          (n + 1 - (r + (r * t / s + 1))) (by omega)

private theorem scaledArndtCount_eq_scaledArndtRec {s t : ℕ} (hs : 0 < s) (ht : 0 < t)
    (n : ℕ) :
    scaledArndtCount s t n = scaledArndtRec s t n :=
  scaledArndtCount_eq_scaledArndtRecAux hs ht n n le_rfl

/-- At `n = 1`, there is a unique scaled Arndt composition `(1)` for all positive `s` and `t`. -/
@[simp]
theorem scaledArndtCount_one {s t : ℕ} (hs : 0 < s) (ht : 0 < t) :
    scaledArndtCount s t 1 = 1 := by
  rw [scaledArndtCount_le_add hs ht le_rfl (by omega)]
  have hfilt : (Finset.range s).filter (fun r ↦ residueTerm s t r ≤ 1) = {0} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hle⟩
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · rfl
      · have h2 := two_le_residueTerm_of_pos hs t hrpos
        omega
    · rintro rfl
      exact ⟨hs, by rw [residueTerm_zero hs t]⟩
  rw [hfilt, Finset.sum_singleton, residueTerm_zero hs t, Nat.sub_self, scaledArndtCount_zero]

/-- Exact formula at `n = s + t`: every `r < s` satisfies `residueTerm s t r < s + t`, so
`scaledArndtCount s t (s + t)` equals the full `Finset.range s` sum without the `n - (s + t)`
term. -/
theorem scaledArndtCount_add_eq_sum_range {s t : ℕ} (hs : 0 < s) (ht : 0 < t) :
    scaledArndtCount s t (s + t) =
      ∑ r ∈ Finset.range s, scaledArndtCount s t (s + t - residueTerm s t r) := by
  rw [scaledArndtCount_le_add hs ht (by omega) le_rfl]
  have hfilt : (Finset.range s).filter (fun r ↦ residueTerm s t r ≤ s + t) = Finset.range s := by
    rw [Finset.filter_eq_self]
    intro r hr
    exact (residueTerm_lt_add hs ht (Finset.mem_range.mp hr)).le
  rw [hfilt]

/-- Exact value at `n = 2` for all positive `s` and `t`: `a_{s,t}(2) = 2` when `t < s` (so
`residueTerm s t 1 = 2`), and `a_{s,t}(2) = 1` when `s ≤ t`. -/
theorem scaledArndtCount_two_eq {s t : ℕ} (hs : 0 < s) (ht : 0 < t) :
    scaledArndtCount s t 2 = if t < s then 2 else 1 := by
  rw [scaledArndtCount_le_add hs ht (by decide) (by omega)]
  by_cases hts : t < s
  · have hs2 : 1 < s := by omega
    have hm1 : residueTerm s t 1 = 2 := by
      rw [residueTerm_eq_add_div_succ hs, one_mul, Nat.div_eq_of_lt hts]
    have hfilt : (Finset.range s).filter (fun r ↦ residueTerm s t r ≤ 2) = {0, 1} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hle⟩
        rcases Nat.lt_trichotomy r 1 with hr0 | rfl | hr1
        · exact Or.inl (by omega)
        · exact Or.inr rfl
        · have h2 := two_le_residueTerm_of_pos hs t (by decide : 0 < 1)
          have hlt := residueTerm_strictMono hs t hr1
          omega
      · rintro (rfl | rfl)
        · exact ⟨hs, by rw [residueTerm_zero hs t]; decide⟩
        · exact ⟨hs2, by rw [hm1]⟩
    rw [ite_eq_left hts, hfilt, Finset.sum_pair (by decide), residueTerm_zero hs t, hm1,
      Nat.sub_self, scaledArndtCount_zero, scaledArndtCount_one hs ht]
  · have hfilt : (Finset.range s).filter (fun r ↦ residueTerm s t r ≤ 2) = {0} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hle⟩
        rcases Nat.lt_trichotomy r 1 with hr0 | rfl | hr1
        · omega
        · rw [residueTerm_eq_add_div_succ hs, one_mul] at hle
          have h1 : 1 ≤ t / s := Nat.div_pos (Nat.le_of_not_lt hts) hs
          omega
        · have h2 := two_le_residueTerm_of_pos hs t (by decide : 0 < 1)
          have hlt := residueTerm_strictMono hs t hr1
          omega
      · rintro rfl
        exact ⟨hs, by rw [residueTerm_zero hs t]; decide⟩
    rw [ite_eq_right hts, hfilt, Finset.sum_singleton, residueTerm_zero hs t,
      scaledArndtCount_one hs ht]

/-! ### 3. Unrepaired Recurrence and Boundary Counterexamples -/

/-- For every `0 < s`, `0 < t`, and `s + t < n`, omitting the `r = 0` (`m₀ = 1`) summand gives
a sum strictly smaller than `scaledArndtCount s t n`. -/
theorem scaledArndtCount_gt_unrepaired_rhs {s t n : ℕ} (hs : 0 < s) (ht : 0 < t)
    (hn : s + t < n) :
    (∑ r ∈ Finset.Ico 1 s, scaledArndtCount s t (n - residueTerm s t r)) +
        scaledArndtCount s t (n - (s + t)) <
      scaledArndtCount s t n := by
  have hrec := scaledArndtCount_recurrence_Ico hs ht hn
  have hpos : 0 < scaledArndtCount s t (n - 1) :=
    (scaledArndtCount_bounds (by omega : 0 < n - 1) s t).1
  omega

/-- For every `0 < s`, `0 < t`, and `s + t < n`, `scaledArndtCount s t n` differs from the
`r = 1 .. s - 1` recurrence expression. -/
theorem scaledArndtCount_ne_unrepaired_rhs {s t n : ℕ} (hs : 0 < s) (ht : 0 < t)
    (hn : s + t < n) :
    scaledArndtCount s t n ≠
      (∑ r ∈ Finset.Ico 1 s, scaledArndtCount s t (n - residueTerm s t r)) +
        scaledArndtCount s t (n - (s + t)) :=
  Nat.ne_of_gt (scaledArndtCount_gt_unrepaired_rhs hs ht hn)

/-- At the boundary `n = s + t`, adding the `n - (s + t)` term to the `Finset.range s` sum
overshoots `scaledArndtCount s t (s + t)` by exactly `1` for every `0 < s` and `0 < t`. -/
theorem scaledArndtCount_add_ne_recurrence_rhs {s t : ℕ} (hs : 0 < s) (ht : 0 < t) :
    (∑ r ∈ Finset.range s, scaledArndtCount s t (s + t - residueTerm s t r)) +
        scaledArndtCount s t (s + t - (s + t)) =
      scaledArndtCount s t (s + t) + 1 := by
  rw [← scaledArndtCount_add_eq_sum_range hs ht, Nat.sub_self, scaledArndtCount_zero]

/-- Concrete coprime counterexample at `(s, t, n) = (2, 3, 6)` showing that omitting `r = 0`
yields `a_{2,3}(3) + a_{2,3}(1) = 3` instead of `a_{2,3}(6) = 7`. -/
theorem corollary2_unrepaired_counterexample_2_3_6 :
    0 < 2 ∧ 0 < 3 ∧ Nat.Coprime 2 3 ∧ 2 + 3 < 6 ∧
      scaledArndtCount 2 3 6 = 7 ∧
      (∑ r ∈ Finset.Ico 1 2, scaledArndtCount 2 3 (6 - residueTerm 2 3 r)) +
        scaledArndtCount 2 3 (6 - (2 + 3)) = 3 ∧
      scaledArndtCount 2 3 6 ≠
        (∑ r ∈ Finset.Ico 1 2, scaledArndtCount 2 3 (6 - residueTerm 2 3 r)) +
          scaledArndtCount 2 3 (6 - (2 + 3)) := by
  have hIco : Finset.Ico 1 2 = {1} := by decide
  have ha6 : scaledArndtCount 2 3 6 = 7 := by
    rw [scaledArndtCount_eq_scaledArndtRec (by decide) (by decide) 6]
    rfl
  have hrhs :
      (∑ r ∈ Finset.Ico 1 2, scaledArndtCount 2 3 (6 - residueTerm 2 3 r)) +
          scaledArndtCount 2 3 (6 - (2 + 3)) = 3 := by
    rw [hIco, Finset.sum_singleton, residueTerm_two_three.2,
      scaledArndtCount_eq_scaledArndtRec (by decide) (by decide) 3,
      scaledArndtCount_eq_scaledArndtRec (by decide) (by decide) 1]
    rfl
  refine ⟨by decide, by decide, by decide, by decide, ha6, hrhs, ?_⟩
  rw [ha6, hrhs]
  decide

/-- Concrete coprime counterexample at `(s, t, n) = (3, 2, 6)`: omitting `r = 0` yields `9`
rather than `19`. -/
theorem corollary2_unrepaired_counterexample_3_2_6 :
    0 < 3 ∧ 0 < 2 ∧ Nat.Coprime 3 2 ∧ 3 + 2 < 6 ∧
      scaledArndtCount 3 2 6 = 19 ∧
      (∑ r ∈ Finset.Ico 1 3, scaledArndtCount 3 2 (6 - residueTerm 3 2 r)) +
        scaledArndtCount 3 2 (6 - (3 + 2)) = 9 ∧
      scaledArndtCount 3 2 6 ≠
        (∑ r ∈ Finset.Ico 1 3, scaledArndtCount 3 2 (6 - residueTerm 3 2 r)) +
          scaledArndtCount 3 2 (6 - (3 + 2)) := by
  have hIco : Finset.Ico 1 3 = {1, 2} := by decide
  have hm1 : residueTerm 3 2 1 = 2 := by rw [residueTerm_eq_add_div_succ (by decide)]
  have hm2 : residueTerm 3 2 2 = 4 := by
    rw [residueTerm_eq_add_div_succ (by decide)]
  have ha6 : scaledArndtCount 3 2 6 = 19 := by
    rw [scaledArndtCount_eq_scaledArndtRec (by decide) (by decide) 6]
    rfl
  have hrhs :
      (∑ r ∈ Finset.Ico 1 3, scaledArndtCount 3 2 (6 - residueTerm 3 2 r)) +
          scaledArndtCount 3 2 (6 - (3 + 2)) = 9 := by
    rw [hIco, Finset.sum_pair (by decide), hm1, hm2,
      scaledArndtCount_eq_scaledArndtRec (by decide) (by decide) 4,
      scaledArndtCount_eq_scaledArndtRec (by decide) (by decide) 2,
      scaledArndtCount_eq_scaledArndtRec (by decide) (by decide) 1]
    rfl
  refine ⟨by decide, by decide, by decide, by decide, ha6, hrhs, ?_⟩
  rw [ha6, hrhs]
  decide

/-- Boundary witness at `(s, t, n) = (2, 3, 5)` showing that `s + t < n` is sharp even when
`r = 0` is included: `a_{2,3}(5) = 4`, while the recurrence right-hand side evaluates to `5`. -/
theorem recurrence_boundary_ne_at_add_2_3_5 :
    scaledArndtCount 2 3 (2 + 3) = 4 ∧
      (∑ r ∈ Finset.range 2, scaledArndtCount 2 3 (5 - residueTerm 2 3 r)) +
        scaledArndtCount 2 3 (5 - 5) = 5 := by
  have ha5 : scaledArndtCount 2 3 (2 + 3) = 4 := by
    rw [scaledArndtCount_eq_scaledArndtRec (by decide) (by decide) 5]
    rfl
  have hrhs :
      (∑ r ∈ Finset.range 2, scaledArndtCount 2 3 (5 - residueTerm 2 3 r)) +
          scaledArndtCount 2 3 (5 - 5) = 5 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, residueTerm_two_three.1,
      residueTerm_two_three.2,
      scaledArndtCount_eq_scaledArndtRec (by decide) (by decide) 4,
      scaledArndtCount_eq_scaledArndtRec (by decide) (by decide) 2,
      scaledArndtCount_eq_scaledArndtRec (by decide) (by decide) 0]
    rfl
  exact ⟨ha5, hrhs⟩

/-! ### 4. Classical Specializations, OEIS Families, and Paper Tables -/

/-! #### Arndt's Fibonacci Identity (`s = t = 1`) -/

private theorem scaledArndtCount_one_one_succ (k : ℕ) :
    scaledArndtCount 1 1 (k + 1) = Nat.fib (k + 1) := by
  induction k using Nat.twoStepInduction with
  | zero =>
      rw [zero_add, scaledArndtCount_one (by decide) (by decide), Nat.fib_one]
  | one =>
      rw [scaledArndtCount_two_eq (by decide) (by decide), ite_eq_right (by decide), Nat.fib_two]
  | more k ih0 ih1 =>
      have hrec := scaledArndtCount_recurrence (by decide : 0 < 1) (by decide : 0 < 1)
        (by omega : 1 + 1 < k + 3)
      rw [Finset.range_one, Finset.sum_singleton, residueTerm_zero (by decide) 1] at hrec
      have hsub1 : k + 3 - 1 = k + 1 + 1 := by omega
      have hsub2 : k + 3 - (1 + 1) = k + 1 := by omega
      change scaledArndtCount 1 1 (k + 3) = Nat.fib (k + 3)
      rw [hrec, hsub1, hsub2, ih1, ih0, add_comm]
      exact Nat.fib_add_two.symm

/-- Arndt's theorem: for every positive `n`, `scaledArndtCount 1 1 n = Nat.fib n`. -/
theorem scaledArndtCount_one_one {n : ℕ} (hn : 1 ≤ n) :
    scaledArndtCount 1 1 n = Nat.fib n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact scaledArndtCount_one_one_succ k

/-- At `n = 0`, `scaledArndtCount 1 1 0 = 1` whereas `Nat.fib 0 = 0`, so `1 ≤ n` is sharp. -/
theorem scaledArndtCount_one_one_zero_ne :
    scaledArndtCount 1 1 0 = 1 ∧ Nat.fib 0 = 0 ∧ scaledArndtCount 1 1 0 ≠ Nat.fib 0 := by
  rw [scaledArndtCount_zero, Nat.fib_zero]
  decide

/-- Scaling corollary: for all positive `k` and `n`, `scaledArndtCount k k n = Nat.fib n`. -/
theorem scaledArndtCount_self_eq_fib {k n : ℕ} (hk : 0 < k) (hn : 1 ≤ n) :
    scaledArndtCount k k n = Nat.fib n := by
  have heq : scaledArndtCount k k n = scaledArndtCount 1 1 n := by
    simpa only [mul_one] using scaledArndtCount_mul_left hk 1 1 n
  rw [heq]
  exact scaledArndtCount_one_one hn

/-- Rational generating function `(1 - X - X ^ 2) * scaledArndtSeries R 1 1 = 1 - X ^ 2`. -/
theorem scaledArndtSeries_one_one (R : Type*) [CommRing R] :
    (1 - PowerSeries.X - PowerSeries.X ^ 2) * scaledArndtSeries R 1 1 =
      1 - PowerSeries.X ^ 2 := by
  have h := scaledArndtSeries_denom_mul R (by decide : 0 < 1) (by decide : 0 < 1)
  have hsum : (∑ r ∈ Finset.range 1, (PowerSeries.X : PowerSeries R) ^ residueTerm 1 1 r) =
      PowerSeries.X := by
    rw [Finset.range_one, Finset.sum_singleton, residueTerm_zero (by decide) 1, pow_one]
  rw [hsum] at h
  convert h using 2
  ring

/-- Decomposition of the Arndt generating function as `1 + ∑_{n ≥ 0} Nat.fib n * X ^ n`. -/
theorem scaledArndtSeries_one_one_eq_one_add_fib (R : Type*) [Semiring R] :
    scaledArndtSeries R 1 1 = 1 + PowerSeries.mk fun n ↦ (Nat.fib n : R) := by
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [coeff_scaledArndtSeries, map_add, PowerSeries.coeff_one, ite_eq_right (by omega),
      zero_add, PowerSeries.coeff_mk, scaledArndtCount_one_one hn]

/-! #### One-Parameter Families `(1, t)` and `(s, 1)` -/

/-- For `s = 1`, `0 < t`, and `n ≤ t + 1`, the unique scaled Arndt composition is `(1^n)`, so
`scaledArndtCount 1 t n = 1`. -/
theorem scaledArndtCount_one_left_le {t n : ℕ} (ht : 0 < t) (hn : n ≤ t + 1) :
    scaledArndtCount 1 t n = 1 := by
  induction n with
  | zero => exact scaledArndtCount_zero 1 t
  | succ k ih =>
      rw [scaledArndtCount_le_add (by decide : 0 < 1) ht (Nat.succ_pos k) (by omega)]
      have hfilt :
          (Finset.range 1).filter (fun r ↦ residueTerm 1 t r ≤ k + 1) = {0} := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨hr, _⟩; omega
        · rintro rfl; exact ⟨by decide, by rw [residueTerm_zero (by decide) t]; omega⟩
      have hsub : k.succ - 1 = k := rfl
      rw [hfilt, Finset.sum_singleton, residueTerm_zero (by decide) t, hsub]
      exact ih (by omega)

/-- Recurrence for the `(1, t)` Narayana-type family when `t + 1 < n`:
`a_{1,t}(n) = a_{1,t}(n - 1) + a_{1,t}(n - (t + 1))`. -/
theorem scaledArndtCount_one_left_recurrence {t n : ℕ} (ht : 0 < t) (hn : t + 1 < n) :
    scaledArndtCount 1 t n =
      scaledArndtCount 1 t (n - 1) + scaledArndtCount 1 t (n - (t + 1)) := by
  have h := scaledArndtCount_recurrence (by decide : 0 < 1) ht (by omega : 1 + t < n)
  rw [Finset.range_one, Finset.sum_singleton, residueTerm_zero (by decide) t,
    add_comm 1 t] at h
  exact h

/-- Rational generating function `(1 - X - X ^ (t + 1)) * scaledArndtSeries R 1 t = 1 - X ^ (t + 1)`
for every positive `t`. -/
theorem scaledArndtSeries_one_left (R : Type*) [CommRing R] {t : ℕ} (ht : 0 < t) :
    (1 - PowerSeries.X - PowerSeries.X ^ (t + 1)) * scaledArndtSeries R 1 t =
      1 - PowerSeries.X ^ (t + 1) := by
  have h := scaledArndtSeries_denom_mul R (by decide : 0 < 1) ht
  have hsum : (∑ r ∈ Finset.range 1, (PowerSeries.X : PowerSeries R) ^ residueTerm 1 t r) =
      PowerSeries.X := by
    rw [Finset.range_one, Finset.sum_singleton, residueTerm_zero (by decide) t, pow_one]
  rw [hsum, add_comm 1 t] at h
  convert h using 2
  ring

/-- For `t = 1`, `IsAllowedResiduePart s 1 p` holds if and only if `¬ (s + 1) ∣ p`. -/
theorem isAllowedResiduePart_one_right_iff (s p : ℕ) :
    IsAllowedResiduePart s 1 p ↔ ¬ (s + 1) ∣ p := by
  rw [isAllowedResiduePart_def]
  constructor
  · rintro ⟨r, hr, hmod⟩ hdvd
    rw [residueTerm_one_right hr, Nat.ModEq, Nat.dvd_iff_mod_eq_zero.mp hdvd,
      Nat.mod_eq_of_lt (by omega : r + 1 < s + 1)] at hmod
    omega
  · intro hndvd
    have hmod_ne : p % (s + 1) ≠ 0 := mt Nat.dvd_iff_mod_eq_zero.mpr hndvd
    have hmod_lt : p % (s + 1) < s + 1 := Nat.mod_lt p (by omega)
    refine ⟨p % (s + 1) - 1, by omega, ?_⟩
    rw [residueTerm_one_right (by omega : p % (s + 1) - 1 < s), Nat.ModEq,
      Nat.sub_add_cancel (by omega : 1 ≤ p % (s + 1)),
      Nat.mod_eq_of_lt hmod_lt]

/-- For `t = 1`, the allowed part set `periodicPartSet (s + 1) s (residueTerm s 1)` consists
precisely of natural numbers not divisible by `s + 1`. -/
theorem mem_periodicPartSet_one_right_iff (s p : ℕ) :
    p ∈ periodicPartSet (s + 1) s (residueTerm s 1) ↔ ¬ (s + 1) ∣ p := by
  rw [mem_periodicPartSet_residueTerm_iff, isAllowedResiduePart_one_right_iff]

/-- Equality of `congruenceCompositions s 1 n` and
`restrictedCompositions {p | ¬ (s + 1) ∣ p} n`. -/
theorem congruenceCompositions_one_right_eq (s n : ℕ) :
    congruenceCompositions s 1 n = restrictedCompositions {p | ¬ (s + 1) ∣ p} n := by
  rw [congruenceCompositions_eq_restrictedCompositions]
  congr 1
  ext p
  exact mem_periodicPartSet_one_right_iff s p

/-- For every `0 < s`, `scaledArndtCount s 1 n` counts compositions of `n` into parts not
divisible by `s + 1`. -/
theorem scaledArndtCount_one_right_eq_not_dvd {s : ℕ} (hs : 0 < s) (n : ℕ) :
    scaledArndtCount s 1 n = restrictedCompositionCount {p | ¬ (s + 1) ∣ p} n := by
  rw [scaledArndtCount_eq_congruenceCompositionCount hs Nat.one_pos n,
    congruenceCompositionCount_def, congruenceCompositions_one_right_eq,
    restrictedCompositionCount_def]

/-- For `1 ≤ n ≤ s`, every block of any composition of `n` is at most `s`, hence indivisible by
`s + 1`, so `scaledArndtCount s 1 n = 2 ^ (n - 1)`. -/
theorem scaledArndtCount_one_right_le {s n : ℕ} (hs : 0 < s) (hn : n ≤ s) :
    scaledArndtCount s 1 n = 2 ^ (n - 1) := by
  rw [scaledArndtCount_one_right_eq_not_dvd hs n]
  have huniv : restrictedCompositions {p | ¬ (s + 1) ∣ p} n = Finset.univ := by
    ext c
    simp only [mem_restrictedCompositions, hasPartsIn_def, Finset.mem_univ, iff_true]
    intro p hp hdvd
    have hp1 : 1 ≤ p := c.one_le_blocks hp
    have hpn : p ≤ n := c.blocks_le hp
    have hle : s + 1 ≤ p := Nat.le_of_dvd hp1 hdvd
    omega
  rw [restrictedCompositionCount_def, huniv, Finset.card_univ, composition_card]

/-- Recurrence for the `(s, 1)` family when `s + 1 < n`:
`a_{s,1}(n) = ∑ j ∈ Finset.Icc 1 (s + 1), a_{s,1}(n - j)`. -/
theorem scaledArndtCount_one_right_recurrence {s n : ℕ} (hs : 0 < s) (hn : s + 1 < n) :
    scaledArndtCount s 1 n =
      ∑ j ∈ Finset.Icc 1 (s + 1), scaledArndtCount s 1 (n - j) := by
  rw [scaledArndtCount_recurrence hs Nat.one_pos hn]
  have hIco1 : Finset.Ico 1 (s + 1) = Finset.Icc 1 s := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  have hIco2 : Finset.Ico 1 (s + 2) = Finset.Icc 1 (s + 1) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  have hsum : (∑ r ∈ Finset.range s, scaledArndtCount s 1 (n - residueTerm s 1 r)) =
      ∑ j ∈ Finset.Icc 1 s, scaledArndtCount s 1 (n - j) := by
    calc
      ∑ r ∈ Finset.range s, scaledArndtCount s 1 (n - residueTerm s 1 r)
        = ∑ r ∈ Finset.range s, scaledArndtCount s 1 (n - (r + 1)) := by
            refine Finset.sum_congr rfl fun r hr ↦ ?_
            rw [residueTerm_one_right (Finset.mem_range.mp hr)]
      _ = ∑ j ∈ Finset.Ico 1 (s + 1), scaledArndtCount s 1 (n - j) := by
            rw [Finset.sum_Ico_eq_sum_range]
            simp only [add_tsub_cancel_right]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [add_comm]
      _ = ∑ j ∈ Finset.Icc 1 s, scaledArndtCount s 1 (n - j) := by
            rw [hIco1]
  rw [hsum, ← hIco1, ← hIco2]
  exact (Finset.sum_Ico_succ_top (by omega : 1 ≤ s + 1)
    (fun j ↦ scaledArndtCount s 1 (n - j))).symm

/-- Rational generating function for the `(s, 1)` family over any commutative ring `R`. -/
theorem scaledArndtSeries_one_right (R : Type*) [CommRing R] {s : ℕ} (hs : 0 < s) :
    (1 - PowerSeries.X ^ (s + 1) -
        ∑ j ∈ Finset.Icc 1 s, PowerSeries.X ^ j) * scaledArndtSeries R s 1 =
      1 - PowerSeries.X ^ (s + 1) := by
  have h := scaledArndtSeries_denom_mul R hs Nat.one_pos
  have hIco : Finset.Ico 1 (s + 1) = Finset.Icc 1 s := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  have hsum : (∑ r ∈ Finset.range s, (PowerSeries.X : PowerSeries R) ^ residueTerm s 1 r) =
      ∑ j ∈ Finset.Icc 1 s, PowerSeries.X ^ j := by
    calc
      ∑ r ∈ Finset.range s, (PowerSeries.X : PowerSeries R) ^ residueTerm s 1 r
        = ∑ r ∈ Finset.range s, (PowerSeries.X : PowerSeries R) ^ (r + 1) := by
            refine Finset.sum_congr rfl fun r hr ↦ ?_
            rw [residueTerm_one_right (Finset.mem_range.mp hr)]
      _ = ∑ j ∈ Finset.Ico 1 (s + 1), (PowerSeries.X : PowerSeries R) ^ j := by
            rw [Finset.sum_Ico_eq_sum_range]
            simp only [add_tsub_cancel_right]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [add_comm]
      _ = ∑ j ∈ Finset.Icc 1 s, (PowerSeries.X : PowerSeries R) ^ j := by
            rw [hIco]
  rwa [hsum] at h

/-! #### Modulus-5 Generating Functions and Initial Expansions -/

private lemma residueTerm_eq_of_eq {s r v : ℕ} (hs : 0 < s) (t : ℕ)
    (hv : r + (r * t / s + 1) = v) : residueTerm s t r = v := by
  rw [residueTerm_eq_add_div_succ hs, hv]

private lemma scaledArndtCount_ofFn_eq {s t k : ℕ} (hs : 0 < s) (ht : 0 < t) :
    List.ofFn (fun n : Fin k ↦ scaledArndtCount s t n.1) =
      List.ofFn (fun n : Fin k ↦ scaledArndtRec s t n.1) := by
  congr 1; funext n
  exact scaledArndtCount_eq_scaledArndtRec hs ht n.1

private lemma scaledArndtCount_succ_ofFn_eq {s t k : ℕ} (hs : 0 < s) (ht : 0 < t) :
    List.ofFn (fun i : Fin k ↦ scaledArndtCount s t (i.1 + 1)) =
      List.ofFn (fun i : Fin k ↦ scaledArndtRec s t (i.1 + 1)) := by
  congr 1; funext i
  exact scaledArndtCount_eq_scaledArndtRec hs ht (i.1 + 1)

/-- Rational generating function `(1 - X - X ^ 5) * scaledArndtSeries R 1 4 = 1 - X ^ 5`. -/
theorem scaledArndtSeries_one_four (R : Type*) [CommRing R] :
    (1 - PowerSeries.X - PowerSeries.X ^ 5) * scaledArndtSeries R 1 4 =
      1 - PowerSeries.X ^ 5 :=
  scaledArndtSeries_one_left R (by decide : 0 < 4)

/-- Initial values `n = 0, ..., 9` of `scaledArndtCount 1 4`:
`[1, 1, 1, 1, 1, 1, 2, 3, 4, 5]`. -/
theorem scaledArndtCount_one_four_values :
    List.ofFn (fun n : Fin 10 ↦ scaledArndtCount 1 4 n.1) =
      [1, 1, 1, 1, 1, 1, 2, 3, 4, 5] := by
  rw [scaledArndtCount_ofFn_eq (by decide) (by decide)]
  rfl

/-- Rational generating function `(1 - X - X ^ 3 - X ^ 5) * scaledArndtSeries R 2 3 = 1 - X ^ 5`. -/
theorem scaledArndtSeries_two_three (R : Type*) [CommRing R] :
    (1 - PowerSeries.X - PowerSeries.X ^ 3 - PowerSeries.X ^ 5) * scaledArndtSeries R 2 3 =
      1 - PowerSeries.X ^ 5 := by
  have h := scaledArndtSeries_denom_mul R (by decide : 0 < 2) (by decide : 0 < 3)
  have hsum : (∑ r ∈ Finset.range 2, (PowerSeries.X : PowerSeries R) ^ residueTerm 2 3 r) =
      PowerSeries.X + PowerSeries.X ^ 3 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, residueTerm_two_three.1,
      residueTerm_two_three.2, pow_one]
  rw [hsum] at h
  convert h using 2
  ring

/-- Initial values `n = 0, ..., 9` of `scaledArndtCount 2 3`:
`[1, 1, 1, 2, 3, 4, 7, 11, 17, 27]`. -/
theorem scaledArndtCount_two_three_values :
    List.ofFn (fun n : Fin 10 ↦ scaledArndtCount 2 3 n.1) =
      [1, 1, 1, 2, 3, 4, 7, 11, 17, 27] := by
  rw [scaledArndtCount_ofFn_eq (by decide) (by decide)]
  rfl

/-- Rational generating function
`(1 - X - X ^ 2 - X ^ 4 - X ^ 5) * scaledArndtSeries R 3 2 = 1 - X ^ 5`. -/
theorem scaledArndtSeries_three_two (R : Type*) [CommRing R] :
    (1 - PowerSeries.X - PowerSeries.X ^ 2 - PowerSeries.X ^ 4 - PowerSeries.X ^ 5) *
        scaledArndtSeries R 3 2 =
      1 - PowerSeries.X ^ 5 := by
  have h := scaledArndtSeries_denom_mul R (by decide : 0 < 3) (by decide : 0 < 2)
  have hm0 : residueTerm 3 2 0 = 1 := residueTerm_zero (by decide) 2
  have hm1 : residueTerm 3 2 1 = 2 := residueTerm_eq_of_eq (by decide) 2 (by decide)
  have hm2 : residueTerm 3 2 2 = 4 := residueTerm_eq_of_eq (by decide) 2 (by decide)
  have hsum : (∑ r ∈ Finset.range 3, (PowerSeries.X : PowerSeries R) ^ residueTerm 3 2 r) =
      PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 4 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      hm0, hm1, hm2, pow_one]
  rw [hsum] at h
  convert h using 2
  ring

/-- Initial values `n = 0, ..., 9` of `scaledArndtCount 3 2`:
`[1, 1, 2, 3, 6, 10, 19, 34, 62, 112]`. -/
theorem scaledArndtCount_three_two_values :
    List.ofFn (fun n : Fin 10 ↦ scaledArndtCount 3 2 n.1) =
      [1, 1, 2, 3, 6, 10, 19, 34, 62, 112] := by
  rw [scaledArndtCount_ofFn_eq (by decide) (by decide)]
  rfl

/-- Rational generating function
`(1 - X - X ^ 2 - X ^ 3 - X ^ 4 - X ^ 5) * scaledArndtSeries R 4 1 = 1 - X ^ 5`. -/
theorem scaledArndtSeries_four_one (R : Type*) [CommRing R] :
    (1 - PowerSeries.X - PowerSeries.X ^ 2 - PowerSeries.X ^ 3 - PowerSeries.X ^ 4 -
        PowerSeries.X ^ 5) * scaledArndtSeries R 4 1 =
      1 - PowerSeries.X ^ 5 := by
  have h := scaledArndtSeries_one_right R (by decide : 0 < 4)
  have hsum : (∑ j ∈ Finset.Icc 1 4, (PowerSeries.X : PowerSeries R) ^ j) =
      PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 3 + PowerSeries.X ^ 4 := by
    have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
    rw [hIcc]
    simp [Finset.sum_insert, add_assoc]
  rw [hsum] at h
  convert h using 2
  ring

/-- Initial values `n = 0, ..., 9` of `scaledArndtCount 4 1`:
`[1, 1, 2, 4, 8, 15, 30, 59, 116, 228]`. -/
theorem scaledArndtCount_four_one_values :
    List.ofFn (fun n : Fin 10 ↦ scaledArndtCount 4 1 n.1) =
      [1, 1, 2, 4, 8, 15, 30, 59, 116, 228] := by
  rw [scaledArndtCount_ofFn_eq (by decide) (by decide)]
  rfl

/-! #### Residue Classes and Moduli for Coprime Parameters `1 ≤ s, t ≤ 5` -/

private lemma residueTerm_ofFn_eq {s t : ℕ} (hs : 0 < s) :
    List.ofFn (fun r : Fin s ↦ residueTerm s t r.1) =
      List.ofFn (fun r : Fin s ↦ r.1 + (r.1 * t / s + 1)) := by
  congr 1; funext r
  exact residueTerm_eq_add_div_succ hs r.1 t

/-- Coprime residue classes and moduli in the `s = 1` row (`t = 1..5`). -/
theorem table2_row1 :
    (Nat.Coprime 1 1 ∧ List.ofFn (fun r : Fin 1 ↦ residueTerm 1 1 r.1) = [1] ∧ 1 + 1 = 2) ∧
      (Nat.Coprime 1 2 ∧ List.ofFn (fun r : Fin 1 ↦ residueTerm 1 2 r.1) = [1] ∧ 1 + 2 = 3) ∧
      (Nat.Coprime 1 3 ∧ List.ofFn (fun r : Fin 1 ↦ residueTerm 1 3 r.1) = [1] ∧ 1 + 3 = 4) ∧
      (Nat.Coprime 1 4 ∧ List.ofFn (fun r : Fin 1 ↦ residueTerm 1 4 r.1) = [1] ∧ 1 + 4 = 5) ∧
      (Nat.Coprime 1 5 ∧ List.ofFn (fun r : Fin 1 ↦ residueTerm 1 5 r.1) = [1] ∧ 1 + 5 = 6) := by
  simp only [residueTerm_ofFn_eq (by decide : 0 < 1)]
  decide

/-- Coprime residue classes and moduli in the `s = 2` row (`t = 1, 3, 5`). -/
theorem table2_row2 :
    (Nat.Coprime 2 1 ∧ List.ofFn (fun r : Fin 2 ↦ residueTerm 2 1 r.1) = [1, 2] ∧ 2 + 1 = 3) ∧
      (Nat.Coprime 2 3 ∧ List.ofFn (fun r : Fin 2 ↦ residueTerm 2 3 r.1) = [1, 3] ∧ 2 + 3 = 5) ∧
      (Nat.Coprime 2 5 ∧ List.ofFn (fun r : Fin 2 ↦ residueTerm 2 5 r.1) = [1, 4] ∧ 2 + 5 = 7) := by
  simp only [residueTerm_ofFn_eq (by decide : 0 < 2)]
  decide

/-- Coprime residue classes and moduli in the `s = 3` row (`t = 1, 2, 4, 5`). -/
theorem table2_row3 :
    (Nat.Coprime 3 1 ∧ List.ofFn (fun r : Fin 3 ↦ residueTerm 3 1 r.1) = [1, 2, 3] ∧
        3 + 1 = 4) ∧
      (Nat.Coprime 3 2 ∧ List.ofFn (fun r : Fin 3 ↦ residueTerm 3 2 r.1) = [1, 2, 4] ∧
        3 + 2 = 5) ∧
      (Nat.Coprime 3 4 ∧ List.ofFn (fun r : Fin 3 ↦ residueTerm 3 4 r.1) = [1, 3, 5] ∧
        3 + 4 = 7) ∧
      (Nat.Coprime 3 5 ∧ List.ofFn (fun r : Fin 3 ↦ residueTerm 3 5 r.1) = [1, 3, 6] ∧
        3 + 5 = 8) := by
  simp only [residueTerm_ofFn_eq (by decide : 0 < 3)]
  decide

/-- Coprime residue classes and moduli in the `s = 4` row (`t = 1, 3, 5`). -/
theorem table2_row4 :
    (Nat.Coprime 4 1 ∧ List.ofFn (fun r : Fin 4 ↦ residueTerm 4 1 r.1) = [1, 2, 3, 4] ∧
        4 + 1 = 5) ∧
      (Nat.Coprime 4 3 ∧ List.ofFn (fun r : Fin 4 ↦ residueTerm 4 3 r.1) = [1, 2, 4, 6] ∧
        4 + 3 = 7) ∧
      (Nat.Coprime 4 5 ∧ List.ofFn (fun r : Fin 4 ↦ residueTerm 4 5 r.1) = [1, 3, 5, 7] ∧
        4 + 5 = 9) := by
  simp only [residueTerm_ofFn_eq (by decide : 0 < 4)]
  decide

/-- Coprime residue classes and moduli in the `s = 5` row (`t = 1, 2, 3, 4`). -/
theorem table2_row5 :
    (Nat.Coprime 5 1 ∧
        List.ofFn (fun r : Fin 5 ↦ residueTerm 5 1 r.1) = [1, 2, 3, 4, 5] ∧ 5 + 1 = 6) ∧
      (Nat.Coprime 5 2 ∧
        List.ofFn (fun r : Fin 5 ↦ residueTerm 5 2 r.1) = [1, 2, 3, 5, 6] ∧ 5 + 2 = 7) ∧
      (Nat.Coprime 5 3 ∧
        List.ofFn (fun r : Fin 5 ↦ residueTerm 5 3 r.1) = [1, 2, 4, 5, 7] ∧ 5 + 3 = 8) ∧
      (Nat.Coprime 5 4 ∧
        List.ofFn (fun r : Fin 5 ↦ residueTerm 5 4 r.1) = [1, 2, 4, 6, 8] ∧ 5 + 4 = 9) := by
  simp only [residueTerm_ofFn_eq (by decide : 0 < 5)]
  decide

/-- Combined verification of all 19 coprime residue-class lists and moduli for `1 ≤ s, t ≤ 5`. -/
theorem table2_residues :
    (List.ofFn (fun r : Fin 1 ↦ residueTerm 1 1 r.1) = [1] ∧ 1 + 1 = 2) ∧
      (List.ofFn (fun r : Fin 1 ↦ residueTerm 1 2 r.1) = [1] ∧ 1 + 2 = 3) ∧
      (List.ofFn (fun r : Fin 1 ↦ residueTerm 1 3 r.1) = [1] ∧ 1 + 3 = 4) ∧
      (List.ofFn (fun r : Fin 1 ↦ residueTerm 1 4 r.1) = [1] ∧ 1 + 4 = 5) ∧
      (List.ofFn (fun r : Fin 1 ↦ residueTerm 1 5 r.1) = [1] ∧ 1 + 5 = 6) ∧
      (List.ofFn (fun r : Fin 2 ↦ residueTerm 2 1 r.1) = [1, 2] ∧ 2 + 1 = 3) ∧
      (List.ofFn (fun r : Fin 2 ↦ residueTerm 2 3 r.1) = [1, 3] ∧ 2 + 3 = 5) ∧
      (List.ofFn (fun r : Fin 2 ↦ residueTerm 2 5 r.1) = [1, 4] ∧ 2 + 5 = 7) ∧
      (List.ofFn (fun r : Fin 3 ↦ residueTerm 3 1 r.1) = [1, 2, 3] ∧ 3 + 1 = 4) ∧
      (List.ofFn (fun r : Fin 3 ↦ residueTerm 3 2 r.1) = [1, 2, 4] ∧ 3 + 2 = 5) ∧
      (List.ofFn (fun r : Fin 3 ↦ residueTerm 3 4 r.1) = [1, 3, 5] ∧ 3 + 4 = 7) ∧
      (List.ofFn (fun r : Fin 3 ↦ residueTerm 3 5 r.1) = [1, 3, 6] ∧ 3 + 5 = 8) ∧
      (List.ofFn (fun r : Fin 4 ↦ residueTerm 4 1 r.1) = [1, 2, 3, 4] ∧ 4 + 1 = 5) ∧
      (List.ofFn (fun r : Fin 4 ↦ residueTerm 4 3 r.1) = [1, 2, 4, 6] ∧ 4 + 3 = 7) ∧
      (List.ofFn (fun r : Fin 4 ↦ residueTerm 4 5 r.1) = [1, 3, 5, 7] ∧ 4 + 5 = 9) ∧
      (List.ofFn (fun r : Fin 5 ↦ residueTerm 5 1 r.1) = [1, 2, 3, 4, 5] ∧ 5 + 1 = 6) ∧
      (List.ofFn (fun r : Fin 5 ↦ residueTerm 5 2 r.1) = [1, 2, 3, 5, 6] ∧ 5 + 2 = 7) ∧
      (List.ofFn (fun r : Fin 5 ↦ residueTerm 5 3 r.1) = [1, 2, 4, 5, 7] ∧ 5 + 3 = 8) ∧
      (List.ofFn (fun r : Fin 5 ↦ residueTerm 5 4 r.1) = [1, 2, 4, 6, 8] ∧ 5 + 4 = 9) := by
  obtain ⟨h11, h12, h13, h14, h15⟩ := table2_row1
  obtain ⟨h21, h23, h25⟩ := table2_row2
  obtain ⟨h31, h32, h34, h35⟩ := table2_row3
  obtain ⟨h41, h43, h45⟩ := table2_row4
  obtain ⟨h51, h52, h53, h54⟩ := table2_row5
  exact ⟨h11.2, h12.2, h13.2, h14.2, h15.2, h21.2, h23.2, h25.2,
    h31.2, h32.2, h34.2, h35.2, h41.2, h43.2, h45.2, h51.2, h52.2, h53.2, h54.2⟩

/-! #### Additional Documented Sequences (`(1, t)`, `(s, 1)`, and `(3, 4)`) -/

/-- First ten positive values (`n = 1, ..., 10`) for the `(1, t)` families with
`t ∈ {2, 3, 4, 5}`. -/
theorem scaledArndtCount_one_left_values :
    List.ofFn (fun i : Fin 10 ↦ scaledArndtCount 1 2 (i.1 + 1)) =
        [1, 1, 1, 2, 3, 4, 6, 9, 13, 19] ∧
      List.ofFn (fun i : Fin 10 ↦ scaledArndtCount 1 3 (i.1 + 1)) =
        [1, 1, 1, 1, 2, 3, 4, 5, 7, 10] ∧
      List.ofFn (fun i : Fin 10 ↦ scaledArndtCount 1 4 (i.1 + 1)) =
        [1, 1, 1, 1, 1, 2, 3, 4, 5, 6] ∧
      List.ofFn (fun i : Fin 10 ↦ scaledArndtCount 1 5 (i.1 + 1)) =
        [1, 1, 1, 1, 1, 1, 2, 3, 4, 5] := by
  simp only [scaledArndtCount_succ_ofFn_eq (by decide : 0 < 1) (by decide : 0 < 2),
    scaledArndtCount_succ_ofFn_eq (by decide : 0 < 1) (by decide : 0 < 3),
    scaledArndtCount_succ_ofFn_eq (by decide : 0 < 1) (by decide : 0 < 4),
    scaledArndtCount_succ_ofFn_eq (by decide : 0 < 1) (by decide : 0 < 5)]
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- First ten positive values (`n = 1, ..., 10`) for the `(s, 1)` families with
`s ∈ {2, 3, 4, 5}`. -/
theorem scaledArndtCount_one_right_values :
    List.ofFn (fun i : Fin 10 ↦ scaledArndtCount 2 1 (i.1 + 1)) =
        [1, 2, 3, 6, 11, 20, 37, 68, 125, 230] ∧
      List.ofFn (fun i : Fin 10 ↦ scaledArndtCount 3 1 (i.1 + 1)) =
        [1, 2, 4, 7, 14, 27, 52, 100, 193, 372] ∧
      List.ofFn (fun i : Fin 10 ↦ scaledArndtCount 4 1 (i.1 + 1)) =
        [1, 2, 4, 8, 15, 30, 59, 116, 228, 448] ∧
      List.ofFn (fun i : Fin 10 ↦ scaledArndtCount 5 1 (i.1 + 1)) =
        [1, 2, 4, 8, 16, 31, 62, 123, 244, 484] := by
  simp only [scaledArndtCount_succ_ofFn_eq (by decide : 0 < 2) (by decide : 0 < 1),
    scaledArndtCount_succ_ofFn_eq (by decide : 0 < 3) (by decide : 0 < 1),
    scaledArndtCount_succ_ofFn_eq (by decide : 0 < 4) (by decide : 0 < 1),
    scaledArndtCount_succ_ofFn_eq (by decide : 0 < 5) (by decide : 0 < 1)]
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- Rational generating function
`(1 - X - X ^ 3 - X ^ 5 - X ^ 7) * scaledArndtSeries R 3 4 = 1 - X ^ 7`. -/
theorem scaledArndtSeries_three_four (R : Type*) [CommRing R] :
    (1 - PowerSeries.X - PowerSeries.X ^ 3 - PowerSeries.X ^ 5 - PowerSeries.X ^ 7) *
        scaledArndtSeries R 3 4 =
      1 - PowerSeries.X ^ 7 := by
  have h := scaledArndtSeries_denom_mul R (by decide : 0 < 3) (by decide : 0 < 4)
  have hm0 : residueTerm 3 4 0 = 1 := residueTerm_zero (by decide) 4
  have hm1 : residueTerm 3 4 1 = 3 := residueTerm_eq_of_eq (by decide) 4 (by decide)
  have hm2 : residueTerm 3 4 2 = 5 := residueTerm_eq_of_eq (by decide) 4 (by decide)
  have hsum : (∑ r ∈ Finset.range 3, (PowerSeries.X : PowerSeries R) ^ residueTerm 3 4 r) =
      PowerSeries.X + PowerSeries.X ^ 3 + PowerSeries.X ^ 5 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      hm0, hm1, hm2, pow_one]
  rw [hsum] at h
  convert h using 2
  ring

/-- First ten positive values (`n = 1, ..., 10`) of `scaledArndtCount 3 4`:
`[1, 1, 2, 3, 5, 8, 12, 20, 32, 51]`. -/
theorem scaledArndtCount_three_four_values :
    List.ofFn (fun i : Fin 10 ↦ scaledArndtCount 3 4 (i.1 + 1)) =
      [1, 1, 2, 3, 5, 8, 12, 20, 32, 51] := by
  rw [scaledArndtCount_succ_ofFn_eq (by decide) (by decide)]
  rfl

/-! #### Counting Sequences Up to `s + t = 8` -/

/-- First ten positive values (`n = 1, ..., 10`) of `scaledArndtCount 2 3`:
`[1, 1, 2, 3, 4, 7, 11, 17, 27, 42]`. -/
theorem scaledArndtCount_2_3_table3 :
    List.ofFn (fun i : Fin 10 ↦ scaledArndtCount 2 3 (i.1 + 1)) =
      [1, 1, 2, 3, 4, 7, 11, 17, 27, 42] := by
  rw [scaledArndtCount_succ_ofFn_eq (by decide) (by decide)]
  rfl

/-- First ten positive values (`n = 1, ..., 10`) of `scaledArndtCount 3 2`:
`[1, 2, 3, 6, 10, 19, 34, 62, 112, 203]`. -/
theorem scaledArndtCount_3_2_table3 :
    List.ofFn (fun i : Fin 10 ↦ scaledArndtCount 3 2 (i.1 + 1)) =
      [1, 2, 3, 6, 10, 19, 34, 62, 112, 203] := by
  rw [scaledArndtCount_succ_ofFn_eq (by decide) (by decide)]
  rfl

/-- First ten positive values (`n = 1, ..., 10`) of `scaledArndtCount 2 5`:
`[1, 1, 1, 2, 3, 4, 5, 8, 12, 17]`. -/
theorem scaledArndtCount_2_5_table3 :
    List.ofFn (fun i : Fin 10 ↦ scaledArndtCount 2 5 (i.1 + 1)) =
      [1, 1, 1, 2, 3, 4, 5, 8, 12, 17] := by
  rw [scaledArndtCount_succ_ofFn_eq (by decide) (by decide)]
  rfl

/-- First ten positive values (`n = 1, ..., 10`) of `scaledArndtCount 4 3`:
`[1, 2, 3, 6, 10, 19, 33, 61, 109, 198]`. -/
theorem scaledArndtCount_4_3_table3 :
    List.ofFn (fun i : Fin 10 ↦ scaledArndtCount 4 3 (i.1 + 1)) =
      [1, 2, 3, 6, 10, 19, 33, 61, 109, 198] := by
  rw [scaledArndtCount_succ_ofFn_eq (by decide) (by decide)]
  rfl

/-- First ten positive values (`n = 1, ..., 10`) of `scaledArndtCount 5 2`:
`[1, 2, 4, 7, 14, 27, 51, 99, 190, 365]`. -/
theorem scaledArndtCount_5_2_table3 :
    List.ofFn (fun i : Fin 10 ↦ scaledArndtCount 5 2 (i.1 + 1)) =
      [1, 2, 4, 7, 14, 27, 51, 99, 190, 365] := by
  rw [scaledArndtCount_succ_ofFn_eq (by decide) (by decide)]
  rfl

/-- First ten positive values (`n = 1, ..., 10`) of `scaledArndtCount 3 5`:
`[1, 1, 2, 3, 4, 7, 11, 16, 26, 41]`. -/
theorem scaledArndtCount_3_5_table3 :
    List.ofFn (fun i : Fin 10 ↦ scaledArndtCount 3 5 (i.1 + 1)) =
      [1, 1, 2, 3, 4, 7, 11, 16, 26, 41] := by
  rw [scaledArndtCount_succ_ofFn_eq (by decide) (by decide)]
  rfl

/-- First ten positive values (`n = 1, ..., 10`) of `scaledArndtCount 5 3`:
`[1, 2, 3, 6, 11, 20, 37, 67, 124, 227]`. -/
theorem scaledArndtCount_5_3_table3 :
    List.ofFn (fun i : Fin 10 ↦ scaledArndtCount 5 3 (i.1 + 1)) =
      [1, 2, 3, 6, 11, 20, 37, 67, 124, 227] := by
  rw [scaledArndtCount_succ_ofFn_eq (by decide) (by decide)]
  rfl

/-- Combined verification of all seven counting sequences (`n = 1, ..., 10`) for coprime
parameters up to `s + t = 8`. -/
theorem table3_counts :
    List.ofFn (fun i : Fin 10 ↦ scaledArndtCount 2 3 (i.1 + 1)) =
        [1, 1, 2, 3, 4, 7, 11, 17, 27, 42] ∧
      List.ofFn (fun i : Fin 10 ↦ scaledArndtCount 3 2 (i.1 + 1)) =
        [1, 2, 3, 6, 10, 19, 34, 62, 112, 203] ∧
      List.ofFn (fun i : Fin 10 ↦ scaledArndtCount 2 5 (i.1 + 1)) =
        [1, 1, 1, 2, 3, 4, 5, 8, 12, 17] ∧
      List.ofFn (fun i : Fin 10 ↦ scaledArndtCount 4 3 (i.1 + 1)) =
        [1, 2, 3, 6, 10, 19, 33, 61, 109, 198] ∧
      List.ofFn (fun i : Fin 10 ↦ scaledArndtCount 5 2 (i.1 + 1)) =
        [1, 2, 4, 7, 14, 27, 51, 99, 190, 365] ∧
      List.ofFn (fun i : Fin 10 ↦ scaledArndtCount 3 5 (i.1 + 1)) =
        [1, 1, 2, 3, 4, 7, 11, 16, 26, 41] ∧
      List.ofFn (fun i : Fin 10 ↦ scaledArndtCount 5 3 (i.1 + 1)) =
        [1, 2, 3, 6, 11, 20, 37, 67, 124, 227] :=
  ⟨scaledArndtCount_2_3_table3, scaledArndtCount_3_2_table3, scaledArndtCount_2_5_table3,
    scaledArndtCount_4_3_table3, scaledArndtCount_5_2_table3, scaledArndtCount_3_5_table3,
    scaledArndtCount_5_3_table3⟩

end Papers.arxiv_2509_20521
