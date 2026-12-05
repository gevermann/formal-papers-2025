module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Cooper, Hays Whitlatch, "Counting
   Cholesky factorizations of the zero matrix over $\mathbb{F}_2$", arXiv:2512.12496,
   https://arxiv.org/abs/2512.12496. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import Mathlib.Data.Int.Interval
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import Papers.arxiv_2512_12496.CholeskyRoots
public import Papers.arxiv_2512_12496.SchurPentagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ekhad-Zeilberger Closed-Form Counts for Upper-Triangular Square Roots of Zero

This module formalizes the Kirillov-Melnikov / Ekhad-Zeilberger rank-by-rank closed form for the
$q$-recurrence of upper-triangular square roots of zero over $\mathbb{F}_q$ and connects it, via
`Papers/arxiv_2512_12496/SchurPentagonal.lean` and `Papers/arxiv_2512_12496/CholeskyRoots.lean`,
to the two-sided $\mathbb{Z}$-sum formulas for $|\mathcal{B}_{2n}|$, $|\mathcal{B}_{2n+1}|$,
$|\mathcal{A}_n|$, and $|\mathcal{C}_n|$ at $q = 2$ under standard Lean axioms.

## Main declarations

- `intChoose`: totalized integer-indexed binomial coefficient $\binom{n}{k}$ equal to $0$ for
  $k < 0$ or $k > n$.
- `catalanDiff`: ballot/Catalan difference $\binom{n}{s} - \binom{n}{s-1}$ (with
  `catalanDiff n 0 = 1`).
- `upperSqZeroPolyRec`, `upperSqZeroTotalRec`: general-$q$ rank recurrence and total count over an
  arbitrary commutative ring $R$.
- `upperSqZeroRankFormula`, `upperSqZeroPolyRec_eq_rankFormula`: closed-form Gaussian $q$-binomial
  expansion by rank.
- `upperSqZeroTotalRec_even_field`, `upperSqZeroTotalRec_odd_field`, `theorem2_even`,
  `theorem2_odd`, `corollary1_unified`: exact two-sided $\mathbb{Z}$-sums and unified
  floor/ceiling formula at $q = 2$.
- `card_upperSqZeroFinset_even`, `card_upperSqZeroFinset_odd`,
  `card_upperInvolution_eq_upperSqZero_eq_choleskyZero_eq_unified`: exact matrix-set cardinality
  versions of Theorem 2 and Corollary 1 for $\mathcal{A}_n$, $\mathcal{B}_n$, and $\mathcal{C}_n$.

## Source correspondence

- `main.tex` (arXiv:2512.12496):
  - Section 2, Theorem 2: `theorem2_even`, `theorem2_odd`,
    `card_upperSqZeroFinset_even`, `card_upperSqZeroFinset_odd`, quoting Ekhad-Zeilberger (1996),
    Theorem 1.
  - Section 2, Corollary 1: `corollary1_unified`,
    `card_upperInvolution_eq_upperSqZero_eq_choleskyZero_eq_unified`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_12496

section BinomialHelpers

/-- Totalized binomial coefficient $\binom{n}{k}$ for an integer lower index $k : \mathbb{Z}$,
evaluating to $0$ when $k < 0$ or $k > n$. -/
def intChoose (n : ℕ) (k : ℤ) : ℕ :=
  if 0 ≤ k then n.choose k.toNat else 0

/-- Definitional unfolding lemma for `intChoose`. -/
theorem intChoose_def (n : ℕ) (k : ℤ) :
    intChoose n k = if 0 ≤ k then n.choose k.toNat else 0 := rfl

/-- `intChoose n k` vanishes whenever $k < 0$. -/
@[simp, grind =]
theorem intChoose_of_neg (n : ℕ) {k : ℤ} (hk : k < 0) : intChoose n k = 0 := by
  simp [intChoose, not_le.mpr hk]

/-- `intChoose n k` agrees with `n.choose k.toNat` whenever $0 \le k$. -/
@[grind =]
theorem intChoose_nonneg (n : ℕ) {k : ℤ} (hk : 0 ≤ k) :
    intChoose n k = n.choose k.toNat := by
  simp [intChoose, hk]

/-- `intChoose n (m : ℤ)` agrees with `n.choose m` for natural numbers $m$. -/
@[simp, grind =]
theorem intChoose_natCast (n m : ℕ) : intChoose n (m : ℤ) = n.choose m := by
  simp [intChoose]

/-- `intChoose n k` vanishes whenever $(n : \mathbb{Z}) < k$. -/
@[simp, grind =]
theorem intChoose_of_gt {n : ℕ} {k : ℤ} (hk : (n : ℤ) < k) : intChoose n k = 0 := by
  by_cases h0 : 0 ≤ k
  · rw [intChoose_nonneg n h0, Nat.choose_eq_zero_of_lt]
    omega
  · exact intChoose_of_neg n (not_le.mp h0)

/-- Symmetry of `intChoose`: $\binom{n}{k} = \binom{n}{n - k}$ for all $k : \mathbb{Z}$. -/
theorem intChoose_symm (n : ℕ) (k : ℤ) : intChoose n ((n : ℤ) - k) = intChoose n k := by
  rcases lt_or_ge k 0 with hk | hk
  · rw [intChoose_of_neg n hk, intChoose_of_gt (by omega)]
  · rcases lt_or_ge (n : ℤ) k with hgt | hle
    · rw [intChoose_of_gt hgt, intChoose_of_neg n (by omega)]
    · rw [intChoose_nonneg n (by omega), intChoose_nonneg n hk]
      have hsub : ((n : ℤ) - k).toNat = n - k.toNat := by omega
      rw [hsub, Nat.choose_symm (by omega)]

/-- Catalan/ballot binomial difference $\binom{n}{s} - \binom{n}{s-1}$ as an integer, with
`catalanDiff n 0 = 1`. -/
def catalanDiff (n : ℕ) : ℕ → ℤ
  | 0 => 1
  | s + 1 => (n.choose (s + 1) : ℤ) - (n.choose s : ℤ)

/-- `catalanDiff n 0 = 1`. -/
@[simp, grind =]
theorem catalanDiff_zero_right (n : ℕ) : catalanDiff n 0 = 1 := rfl

/-- `catalanDiff n (s + 1) = (n.choose (s + 1) : ℤ) - (n.choose s : ℤ)`. -/
@[simp, grind =]
theorem catalanDiff_succ_right (n s : ℕ) :
    catalanDiff n (s + 1) = (n.choose (s + 1) : ℤ) - (n.choose s : ℤ) := rfl

/-- Pascal recurrence for `catalanDiff`:
`catalanDiff (n + 1) (s + 1) = catalanDiff n (s + 1) + catalanDiff n s`. -/
theorem catalanDiff_succ_succ (n s : ℕ) :
    catalanDiff (n + 1) (s + 1) = catalanDiff n (s + 1) + catalanDiff n s := by
  cases s with
  | zero =>
    simp [catalanDiff, Nat.choose_one_right]
  | succ s =>
    simp only [catalanDiff_succ_right, Nat.choose_succ_succ]
    push_cast
    ring

/-- Central symmetry vanishing of `catalanDiff`: `catalanDiff (2 * s + 1) (s + 1) = 0`. -/
@[grind =]
theorem catalanDiff_two_mul_add_one_succ (s : ℕ) :
    catalanDiff (2 * s + 1) (s + 1) = 0 := by
  have hsym : (2 * s + 1).choose (s + 1) = (2 * s + 1).choose s := by
    rw [← Nat.choose_symm (by omega : s + 1 ≤ 2 * s + 1)]
    congr 1
    omega
  rw [catalanDiff_succ_right, hsym, sub_self]

/-- Express `catalanDiff n s` uniformly via `intChoose` for all $n, s \in \mathbb{N}$. -/
theorem catalanDiff_eq_intChoose (n s : ℕ) :
    catalanDiff n s = (intChoose n s : ℤ) - (intChoose n ((s : ℤ) - 1) : ℤ) := by
  cases s with
  | zero =>
    simp [catalanDiff_zero_right, intChoose]
  | succ s =>
    have hsub : ((s + 1 : ℕ) : ℤ) - 1 = (s : ℤ) := by omega
    rw [catalanDiff_succ_right, intChoose_natCast, hsub, intChoose_natCast]

end BinomialHelpers

section RecurrenceAndRankFormula

variable {R : Type*} [CommRing R]

/-- General-$q$ rank recurrence for upper-triangular square roots of zero over a commutative ring
$R$: `upperSqZeroPolyRec q n r` satisfies $F(0,0) = 1$, $F(0, r+1) = 0$, $F(n+1, 0) = 1$, and
$F(n+1, r+1) = q^{r+1} F(n, r+1) + (q^{n-r} - q^r) F(n, r)$. -/
def upperSqZeroPolyRec (q : R) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, r + 1 =>
    q ^ (r + 1) * upperSqZeroPolyRec q n (r + 1) +
      (q ^ (n - r) - q ^ r) * upperSqZeroPolyRec q n r

/-- Base case `(0, 0)` of `upperSqZeroPolyRec`. -/
@[simp, grind =]
theorem upperSqZeroPolyRec_zero_zero (q : R) : upperSqZeroPolyRec q 0 0 = 1 := rfl

/-- Base case `(0, r + 1)` of `upperSqZeroPolyRec`. -/
@[simp, grind =]
theorem upperSqZeroPolyRec_zero_succ (q : R) (r : ℕ) :
    upperSqZeroPolyRec q 0 (r + 1) = 0 := rfl

/-- Base case `(n + 1, 0)` of `upperSqZeroPolyRec`. -/
@[simp, grind =]
theorem upperSqZeroPolyRec_succ_zero (q : R) (n : ℕ) :
    upperSqZeroPolyRec q (n + 1) 0 = 1 := rfl

/-- Step recurrence for `upperSqZeroPolyRec`. -/
theorem upperSqZeroPolyRec_succ_succ (q : R) (n r : ℕ) :
    upperSqZeroPolyRec q (n + 1) (r + 1) =
      q ^ (r + 1) * upperSqZeroPolyRec q n (r + 1) +
        (q ^ (n - r) - q ^ r) * upperSqZeroPolyRec q n r := rfl

/-- Rank bound: `upperSqZeroPolyRec q n r = 0` whenever $2 r > n$. -/
theorem upperSqZeroPolyRec_eq_zero_of_two_mul_gt (q : R) {n r : ℕ} (h : n < 2 * r) :
    upperSqZeroPolyRec q n r = 0 := by
  induction n generalizing r with
  | zero =>
    cases r with
    | zero => omega
    | succ r => exact upperSqZeroPolyRec_zero_succ q r
  | succ n ih =>
    cases r with
    | zero => omega
    | succ r =>
      rw [upperSqZeroPolyRec_succ_succ, ih (by omega : n < 2 * (r + 1)), mul_zero, zero_add]
      rcases lt_or_ge n (2 * r) with hlt | hle
      · rw [ih hlt, mul_zero]
      · have heq : n - r = r := by omega
        rw [heq, sub_self, zero_mul]

/-- Total count across all ranks: $\sum_{r=0}^n \mathrm{upperSqZeroPolyRec}\ q\ n\ r$. -/
def upperSqZeroTotalRec (q : R) (n : ℕ) : R :=
  ∑ r ∈ Finset.range (n + 1), upperSqZeroPolyRec q n r

/-- Definitional unfolding lemma for `upperSqZeroTotalRec`. -/
theorem upperSqZeroTotalRec_def (q : R) (n : ℕ) :
    upperSqZeroTotalRec q n = ∑ r ∈ Finset.range (n + 1), upperSqZeroPolyRec q n r := rfl

/-- Closed-form Kirillov-Melnikov / Ekhad-Zeilberger expression for rank $r$ in dimension $n$:
$\sum_{s=0}^r \mathbf{1}_{r+s \le n} (-1)^{r-s} (\binom{n}{s} - \binom{n}{s-1})
q^{s(n-s) + \binom{r-s}{2}} \binom{n-r-s}{r-s}_q$. -/
def upperSqZeroRankFormula (q : R) (n r : ℕ) : R :=
  ∑ s ∈ Finset.range (r + 1),
    if r + s ≤ n then
      (-1 : R) ^ (r - s) * (catalanDiff n s : R) *
        q ^ (s * (n - s) + (r - s).choose 2) * qBinom q (n - r - s) (r - s)
    else 0

private def rankTerm (q : R) (n r s : ℕ) : R :=
  if s ≤ r ∧ r + s ≤ n then
    (-1 : R) ^ (r - s) * q ^ (s * (n - s) + (r - s).choose 2) * qBinom q (n - r - s) (r - s)
  else 0

private lemma rankTerm_of_pos {q : R} {n r s : ℕ} (hsr : s ≤ r) (hrsn : r + s ≤ n) :
    rankTerm q n r s =
      (-1 : R) ^ (r - s) * q ^ (s * (n - s) + (r - s).choose 2) *
        qBinom q (n - r - s) (r - s) := by
  simp [rankTerm, hsr, hrsn]

private lemma rankTerm_of_not {q : R} {n r s : ℕ} (h : ¬ (s ≤ r ∧ r + s ≤ n)) :
    rankTerm q n r s = 0 := by
  simp [rankTerm, h]

private lemma upperSqZeroRankFormula_eq_sum_range (q : R) (n r : ℕ) :
    upperSqZeroRankFormula q n r =
      ∑ s ∈ Finset.range (n + 1), (catalanDiff n s : R) * rankTerm q n r s := by
  unfold upperSqZeroRankFormula
  have h1 :
      ∑ s ∈ Finset.range (r + 1),
        (if r + s ≤ n then
          (-1 : R) ^ (r - s) * (catalanDiff n s : R) *
            q ^ (s * (n - s) + (r - s).choose 2) * qBinom q (n - r - s) (r - s)
        else 0) =
      ∑ s ∈ Finset.range (r + 1), (catalanDiff n s : R) * rankTerm q n r s := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsr : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    split_ifs with hcond
    · rw [rankTerm_of_pos hsr hcond]
      ring
    · rw [rankTerm_of_not (fun h ↦ hcond h.2), mul_zero]
  rw [h1]
  have hsub1 : Finset.range (r + 1) ⊆ Finset.range (max r n + 1) :=
    Finset.range_subset.mpr fun _ hx ↦
      Finset.mem_range.mpr (Nat.lt_of_lt_of_le hx (Nat.succ_le_succ (le_max_left r n)))
  have hsub2 : Finset.range (n + 1) ⊆ Finset.range (max r n + 1) :=
    Finset.range_subset.mpr fun _ hx ↦
      Finset.mem_range.mpr (Nat.lt_of_lt_of_le hx (Nat.succ_le_succ (le_max_right r n)))
  have e1 :
      ∑ s ∈ Finset.range (r + 1), (catalanDiff n s : R) * rankTerm q n r s =
      ∑ s ∈ Finset.range (max r n + 1), (catalanDiff n s : R) * rankTerm q n r s := by
    refine Finset.sum_subset hsub1 fun s _ hs ↦ ?_
    simp only [Finset.mem_range, not_lt] at hs
    rw [rankTerm_of_not (fun h ↦ by omega), mul_zero]
  have e2 :
      ∑ s ∈ Finset.range (n + 1), (catalanDiff n s : R) * rankTerm q n r s =
      ∑ s ∈ Finset.range (max r n + 1), (catalanDiff n s : R) * rankTerm q n r s := by
    refine Finset.sum_subset hsub2 fun s _ hs ↦ ?_
    simp only [Finset.mem_range, not_lt] at hs
    rw [rankTerm_of_not (fun h ↦ by omega), mul_zero]
  exact e1.trans e2.symm

private lemma qBinom_step_coeff_identity (q : R) (a b : ℕ) :
    - q ^ b * qBinom q (a + 1) (b + 1) + q ^ (a + b + 1) * qBinom q a b =
      - q ^ (2 * b + 1) * qBinom q a (b + 1) + (q ^ (a + 1) - q ^ b) * qBinom q (a + 1) b := by
  have hL :
      - q ^ b * qBinom q (a + 1) (b + 1) + q ^ (a + b + 1) * qBinom q a b =
        - q ^ (2 * b + 1) * qBinom q a (b + 1) + (q ^ (a + b + 1) - q ^ b) * qBinom q a b := by
    rw [qBinom_succ_succ]
    have hp : q ^ b * q ^ (b + 1) = q ^ (2 * b + 1) := by
      rw [← pow_add, (by omega : b + (b + 1) = 2 * b + 1)]
    calc
      - q ^ b * (q ^ (b + 1) * qBinom q a (b + 1) + qBinom q a b) +
          q ^ (a + b + 1) * qBinom q a b
          = - (q ^ b * q ^ (b + 1)) * qBinom q a (b + 1) +
              (q ^ (a + b + 1) - q ^ b) * qBinom q a b := by ring
      _ = - q ^ (2 * b + 1) * qBinom q a (b + 1) +
            (q ^ (a + b + 1) - q ^ b) * qBinom q a b := by rw [hp]
  rw [hL]
  congr 1
  cases b with
  | zero => simp
  | succ b =>
    rcases lt_or_ge a b with hab | hba
    · rw [qBinom_eq_zero_of_lt q (by omega : a + 1 < b + 1),
        qBinom_eq_zero_of_lt q (by omega : a < b + 1), mul_zero, mul_zero]
    · have hexp1 : q ^ (a + 1) - q ^ (b + 1) = q ^ (b + 1) * (q ^ (a - b) - 1) := by
        rw [mul_sub, mul_one, ← pow_add, (by omega : b + 1 + (a - b) = a + 1)]
      have hmul := qBinom_mul_pow_sub_one_ring q a b
      have hpas := qBinom_succ_succ q a b
      have hexp2 : q ^ (b + 1) * (q ^ (b + 1) * (q ^ (a - b) - 1)) =
          q ^ (a + (b + 1) + 1) - q ^ (2 * (b + 1)) := by
        rw [mul_sub, mul_one, ← pow_add, (by omega : b + 1 + (a - b) = a + 1),
          mul_sub, ← pow_add, ← pow_add, (by omega : b + 1 + (a + 1) = a + (b + 1) + 1),
          (by omega : b + 1 + (b + 1) = 2 * (b + 1))]
      have hexp3 : q ^ (2 * (b + 1)) - q ^ (b + 1) = q ^ (b + 1) * (q ^ (b + 1) - 1) := by
        rw [mul_sub, mul_one, ← pow_add, (by omega : b + 1 + (b + 1) = 2 * (b + 1))]
      calc
        (q ^ (a + (b + 1) + 1) - q ^ (b + 1)) * qBinom q a (b + 1)
            = ((q ^ (a + (b + 1) + 1) - q ^ (2 * (b + 1))) +
                (q ^ (2 * (b + 1)) - q ^ (b + 1))) * qBinom q a (b + 1) := by ring
        _ = (q ^ (b + 1) * (q ^ (b + 1) * (q ^ (a - b) - 1)) +
              q ^ (b + 1) * (q ^ (b + 1) - 1)) * qBinom q a (b + 1) := by
            rw [hexp2, hexp3]
        _ = q ^ (b + 1) * (q ^ (b + 1) * (q ^ (a - b) - 1) * qBinom q a (b + 1) +
              qBinom q a (b + 1) * (q ^ (b + 1) - 1)) := by ring
        _ = q ^ (b + 1) * (q ^ (b + 1) * (q ^ (a - b) - 1) * qBinom q a (b + 1) +
              qBinom q a b * (q ^ (a - b) - 1)) := by rw [hmul]
        _ = (q ^ (b + 1) * (q ^ (a - b) - 1)) *
              (q ^ (b + 1) * qBinom q a (b + 1) + qBinom q a b) := by ring
        _ = (q ^ (a + 1) - q ^ (b + 1)) * qBinom q (a + 1) (b + 1) := by
            rw [← hexp1, ← hpas]

private lemma rankTerm_step_eq (q : R) {n r s : ℕ} (hsn : s ≤ n) :
    (catalanDiff n s : R) * (rankTerm q (n + 1) (r + 1) s + rankTerm q (n + 1) (r + 1) (s + 1)) =
      (catalanDiff n s : R) *
        (q ^ (r + 1) * rankTerm q n (r + 1) s + (q ^ (n - r) - q ^ r) * rankTerm q n r s) := by
  rcases lt_or_ge (r + 1) s with hgt | hsle
  · rw [rankTerm_of_not (fun h ↦ by omega), rankTerm_of_not (fun h ↦ by omega),
      rankTerm_of_not (fun h ↦ by omega), rankTerm_of_not (fun h ↦ by omega),
      add_zero, mul_zero, mul_zero, zero_add, mul_zero, mul_zero]
  · rcases eq_or_lt_of_le hsle with hsr1 | hsr
    · subst hsr1
      rw [rankTerm_of_not (fun h ↦ by omega : ¬ (r + 2 ≤ r + 1 ∧ _)),
        rankTerm_of_not (fun h ↦ by omega : ¬ (r + 1 ≤ r ∧ _)), add_zero, mul_zero, add_zero]
      rcases lt_or_ge n (2 * r + 1) with hlt | hle
      · rw [rankTerm_of_not (fun h ↦ by omega), rankTerm_of_not (fun h ↦ by omega),
          mul_zero, mul_zero, mul_zero]
      · rcases eq_or_lt_of_le hle with rfl | hlt2
        · rw [catalanDiff_two_mul_add_one_succ, Int.cast_zero, zero_mul, zero_mul]
        · rw [rankTerm_of_pos le_rfl (by omega), rankTerm_of_pos le_rfl (by omega)]
          simp only [Nat.sub_self, pow_zero, one_mul, qBinom_zero_right, mul_one]
          have hexp : (r + 1) * (n + 1 - (r + 1)) + Nat.choose 0 2 =
              (r + 1) + ((r + 1) * (n - (r + 1)) + Nat.choose 0 2) := by
            have hd : n + 1 - (r + 1) = (n - (r + 1)) + 1 := by omega
            rw [hd, mul_add, mul_one]
            omega
          rw [← mul_assoc (catalanDiff n (r + 1) : R), mul_assoc (catalanDiff n (r + 1) : R),
            ← pow_add, hexp]
    · have hsr' : s ≤ r := Nat.lt_succ_iff.mp hsr
      congr 1
      rcases lt_or_ge n (r + s) with hlt | hle
      · rw [rankTerm_of_not (fun h ↦ by omega), rankTerm_of_not (fun h ↦ by omega),
          rankTerm_of_not (fun h ↦ by omega), rankTerm_of_not (fun h ↦ by omega),
          add_zero, mul_zero, mul_zero, zero_add]
      · rcases eq_or_lt_of_le hle with hEq | hlt2
        · rw [rankTerm_of_pos (by omega) (by omega),
            rankTerm_of_not (fun h ↦ by omega),
            rankTerm_of_not (fun h ↦ by omega),
            rankTerm_of_pos hsr' (by omega), add_zero, mul_zero, zero_add]
          have hzeroL : n + 1 - (r + 1) - s = 0 := by omega
          rw [hzeroL, qBinom_eq_zero_of_lt q (by omega : 0 < r + 1 - s), mul_zero]
          rcases eq_or_lt_of_le hsr' with rfl | hlt_sr
          · have hnr : n - s = s := by omega
            rw [hnr, sub_self, zero_mul]
          · have hzeroR : n - r - s = 0 := by omega
            rw [hzeroR, qBinom_eq_zero_of_lt q (by omega : 0 < r - s), mul_zero, mul_zero]
        · obtain ⟨a, ha⟩ : ∃ a : ℕ, n = r + s + a + 1 := ⟨n - (r + s + 1), by omega⟩
          let b : ℕ := r - s
          have hr_eq : r = s + b := by omega
          rw [hr_eq] at ha ⊢
          rw [rankTerm_of_pos (by omega) (by omega), rankTerm_of_pos (by omega) (by omega),
            rankTerm_of_pos (by omega) (by omega), rankTerm_of_pos (by omega) (by omega)]
          have hd1 : s + b + 1 - s = b + 1 := by omega
          have hd2 : s + b + 1 - (s + 1) = b := by omega
          have hd3 : s + b - s = b := by omega
          have hn1 : n + 1 - (s + b + 1) - s = a + 1 := by omega
          have hn2 : n + 1 - (s + b + 1) - (s + 1) = a := by omega
          have hn3 : n - (s + b + 1) - s = a := by omega
          have hn4 : n - (s + b) - s = a + 1 := by omega
          have hnr : n - (s + b) = s + a + 1 := by omega
          rw [hd1, hd2, hd3, hn1, hn2, hn3, hn4, hnr]
          have hch : (b + 1).choose 2 = b.choose 2 + b := by
            rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]
          have hs1 : s * (n + 1 - s) + (b + 1).choose 2 =
              (s * (n - s) + s + b.choose 2) + b := by
            have hns : n + 1 - s = n - s + 1 := by omega
            rw [hns, mul_add, mul_one, hch]
            omega
          have hs2 : (s + 1) * (n + 1 - (s + 1)) + b.choose 2 =
              (s * (n - s) + s + b.choose 2) + (a + b + 1) := by
            have hns : n + 1 - (s + 1) = n - s := by omega
            rw [hns, add_mul, one_mul]
            omega
          have hs3 : s * (n - s) + (b + 1).choose 2 =
              (s * (n - s) + b.choose 2) + b := by
            rw [hch]
            omega
          have hp1 : (-1 : R) ^ (b + 1) = - (-1 : R) ^ b := by rw [pow_succ, mul_neg_one]
          rw [hs1, hs2, hs3, hp1]
          let C : R := (-1 : R) ^ b * q ^ (s * (n - s) + s + b.choose 2)
          have hC1 :
              - (-1 : R) ^ b * q ^ (s * (n - s) + s + b.choose 2 + b) *
                qBinom q (a + 1) (b + 1) =
                C * (- q ^ b * qBinom q (a + 1) (b + 1)) := by
            dsimp [C]
            rw [pow_add]
            ring
          have hC2 :
              (-1 : R) ^ b * q ^ (s * (n - s) + s + b.choose 2 + (a + b + 1)) *
                qBinom q a b =
                C * (q ^ (a + b + 1) * qBinom q a b) := by
            dsimp [C]
            rw [pow_add]
            ring
          have hC3 :
              q ^ (s + b + 1) * (- (-1 : R) ^ b * q ^ (s * (n - s) + b.choose 2 + b) *
                qBinom q a (b + 1)) =
                C * (- q ^ (2 * b + 1) * qBinom q a (b + 1)) := by
            have hq_exp : q ^ (s + b + 1) * q ^ (s * (n - s) + b.choose 2 + b) =
                q ^ (s * (n - s) + s + b.choose 2) * q ^ (2 * b + 1) := by
              rw [← pow_add, ← pow_add]
              congr 1
              omega
            dsimp [C]
            calc
              q ^ (s + b + 1) *
                  (- (-1 : R) ^ b * q ^ (s * (n - s) + b.choose 2 + b) *
                    qBinom q a (b + 1))
                  = - (-1 : R) ^ b *
                      (q ^ (s + b + 1) * q ^ (s * (n - s) + b.choose 2 + b)) *
                      qBinom q a (b + 1) := by ring
              _ = - (-1 : R) ^ b *
                    (q ^ (s * (n - s) + s + b.choose 2) * q ^ (2 * b + 1)) *
                    qBinom q a (b + 1) := by rw [hq_exp]
              _ = (-1 : R) ^ b * q ^ (s * (n - s) + s + b.choose 2) *
                    (- q ^ (2 * b + 1) * qBinom q a (b + 1)) := by ring
          have hC4 :
              (q ^ (s + a + 1) - q ^ (s + b)) *
                  ((-1 : R) ^ b * q ^ (s * (n - s) + b.choose 2) * qBinom q (a + 1) b) =
                C * ((q ^ (a + 1) - q ^ b) * qBinom q (a + 1) b) := by
            have hqa : q ^ (s + a + 1) * q ^ (s * (n - s) + b.choose 2) =
                q ^ (s * (n - s) + s + b.choose 2) * q ^ (a + 1) := by
              rw [← pow_add, ← pow_add]
              congr 1
              omega
            have hqb : q ^ (s + b) * q ^ (s * (n - s) + b.choose 2) =
                q ^ (s * (n - s) + s + b.choose 2) * q ^ b := by
              rw [← pow_add, ← pow_add]
              congr 1
              omega
            dsimp [C]
            calc
              (q ^ (s + a + 1) - q ^ (s + b)) *
                  ((-1 : R) ^ b * q ^ (s * (n - s) + b.choose 2) * qBinom q (a + 1) b)
                  = (-1 : R) ^ b *
                      (q ^ (s + a + 1) * q ^ (s * (n - s) + b.choose 2) -
                        q ^ (s + b) * q ^ (s * (n - s) + b.choose 2)) *
                      qBinom q (a + 1) b := by ring
              _ = (-1 : R) ^ b *
                    (q ^ (s * (n - s) + s + b.choose 2) * q ^ (a + 1) -
                      q ^ (s * (n - s) + s + b.choose 2) * q ^ b) *
                    qBinom q (a + 1) b := by rw [hqa, hqb]
              _ = (-1 : R) ^ b * q ^ (s * (n - s) + s + b.choose 2) *
                    ((q ^ (a + 1) - q ^ b) * qBinom q (a + 1) b) := by ring
          rw [hC1, hC2, hC3, hC4, ← mul_add, ← mul_add, qBinom_step_coeff_identity]

private lemma upperSqZeroRankFormula_succ_succ (q : R) (n r : ℕ) :
    upperSqZeroRankFormula q (n + 1) (r + 1) =
      q ^ (r + 1) * upperSqZeroRankFormula q n (r + 1) +
        (q ^ (n - r) - q ^ r) * upperSqZeroRankFormula q n r := by
  rw [upperSqZeroRankFormula_eq_sum_range, upperSqZeroRankFormula_eq_sum_range,
    upperSqZeroRankFormula_eq_sum_range]
  rw [Finset.sum_range_succ']
  simp only [catalanDiff_zero_right, Int.cast_one, one_mul]
  have hsplit :
      ∑ k ∈ Finset.range (n + 1),
        (catalanDiff (n + 1) (k + 1) : R) * rankTerm q (n + 1) (r + 1) (k + 1) =
      ∑ k ∈ Finset.range (n + 1),
        (catalanDiff n (k + 1) : R) * rankTerm q (n + 1) (r + 1) (k + 1) +
      ∑ k ∈ Finset.range (n + 1),
        (catalanDiff n k : R) * rankTerm q (n + 1) (r + 1) (k + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [catalanDiff_succ_succ, Int.cast_add, add_mul]
  rw [hsplit]
  have hzero_top : rankTerm q (n + 1) (r + 1) (n + 1) = 0 :=
    rankTerm_of_not (fun h ↦ by omega)
  have hshift :
      ∑ k ∈ Finset.range (n + 1),
        (catalanDiff n (k + 1) : R) * rankTerm q (n + 1) (r + 1) (k + 1) +
      rankTerm q (n + 1) (r + 1) 0 =
      ∑ k ∈ Finset.range (n + 1),
        (catalanDiff n k : R) * rankTerm q (n + 1) (r + 1) k := by
    have hext :
        ∑ k ∈ Finset.range (n + 2),
          (catalanDiff n k : R) * rankTerm q (n + 1) (r + 1) k =
        ∑ k ∈ Finset.range (n + 1),
          (catalanDiff n k : R) * rankTerm q (n + 1) (r + 1) k := by
      rw [Finset.sum_range_succ, hzero_top, mul_zero, add_zero]
    rw [← hext]
    conv_rhs => rw [Finset.sum_range_succ', catalanDiff_zero_right, Int.cast_one, one_mul]
  calc
    (∑ k ∈ Finset.range (n + 1),
        (catalanDiff n (k + 1) : R) * rankTerm q (n + 1) (r + 1) (k + 1) +
      ∑ k ∈ Finset.range (n + 1),
        (catalanDiff n k : R) * rankTerm q (n + 1) (r + 1) (k + 1)) +
      rankTerm q (n + 1) (r + 1) 0
        = (∑ k ∈ Finset.range (n + 1),
            (catalanDiff n (k + 1) : R) * rankTerm q (n + 1) (r + 1) (k + 1) +
            rankTerm q (n + 1) (r + 1) 0) +
          ∑ k ∈ Finset.range (n + 1),
            (catalanDiff n k : R) * rankTerm q (n + 1) (r + 1) (k + 1) := by ring
    _ = ∑ k ∈ Finset.range (n + 1),
          (catalanDiff n k : R) * rankTerm q (n + 1) (r + 1) k +
        ∑ k ∈ Finset.range (n + 1),
          (catalanDiff n k : R) * rankTerm q (n + 1) (r + 1) (k + 1) := by rw [hshift]
    _ = ∑ k ∈ Finset.range (n + 1),
          (catalanDiff n k : R) *
            (rankTerm q (n + 1) (r + 1) k + rankTerm q (n + 1) (r + 1) (k + 1)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ k ∈ Finset.range (n + 1),
          (catalanDiff n k : R) *
            (q ^ (r + 1) * rankTerm q n (r + 1) k +
              (q ^ (n - r) - q ^ r) * rankTerm q n r k) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          exact rankTerm_step_eq q (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    _ = q ^ (r + 1) * ∑ k ∈ Finset.range (n + 1), (catalanDiff n k : R) * rankTerm q n (r + 1) k +
          (q ^ (n - r) - q ^ r) *
            ∑ k ∈ Finset.range (n + 1), (catalanDiff n k : R) * rankTerm q n r k := by
          simp only [Finset.mul_sum]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Kirillov-Melnikov / Ekhad-Zeilberger rank-by-rank closed form for `upperSqZeroPolyRec`. -/
theorem upperSqZeroPolyRec_eq_rankFormula (q : R) (n r : ℕ) :
    upperSqZeroPolyRec q n r = upperSqZeroRankFormula q n r := by
  induction n generalizing r with
  | zero =>
    cases r with
    | zero => simp [upperSqZeroRankFormula]
    | succ r => simp [upperSqZeroRankFormula]
  | succ n ih =>
    cases r with
    | zero => simp [upperSqZeroRankFormula]
    | succ r =>
      rw [upperSqZeroPolyRec_succ_succ, ih (r + 1), ih r, upperSqZeroRankFormula_succ_succ]

end RecurrenceAndRankFormula

section TotalCountAndTheorem2

/-- General-$q$ evaluation of the total recurrence `upperSqZeroTotalRec q n` in terms of
`catalanDiff` and `schurPentagonalSum`. -/
theorem upperSqZeroTotalRec_eq_sum_catalanDiff_schur {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    upperSqZeroTotalRec q n =
      ∑ s ∈ Finset.range (n / 2 + 1),
        (catalanDiff n s : R) * q ^ (s * (n - s)) * schurPentagonalSum q (n - 2 * s) := by
  rw [upperSqZeroTotalRec_def]
  have hrank :
      ∑ r ∈ Finset.range (n + 1), upperSqZeroPolyRec q n r =
        ∑ r ∈ Finset.range (n + 1), upperSqZeroRankFormula q n r :=
    Finset.sum_congr rfl fun r _ ↦ upperSqZeroPolyRec_eq_rankFormula q n r
  rw [hrank]
  unfold upperSqZeroRankFormula
  have hpad :
      ∑ r ∈ Finset.range (n + 1),
        ∑ s ∈ Finset.range (r + 1),
          (if r + s ≤ n then
            (-1 : R) ^ (r - s) * (catalanDiff n s : R) *
              q ^ (s * (n - s) + (r - s).choose 2) * qBinom q (n - r - s) (r - s)
          else 0) =
      ∑ r ∈ Finset.range (n + 1),
        ∑ s ∈ Finset.range (n / 2 + 1),
          (if s ≤ r ∧ r + s ≤ n then
            (-1 : R) ^ (r - s) * (catalanDiff n s : R) *
              q ^ (s * (n - s) + (r - s).choose 2) * qBinom q (n - r - s) (r - s)
          else 0) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have h1 :
        ∑ s ∈ Finset.range (r + 1),
          (if r + s ≤ n then
            (-1 : R) ^ (r - s) * (catalanDiff n s : R) *
              q ^ (s * (n - s) + (r - s).choose 2) * qBinom q (n - r - s) (r - s)
          else 0) =
        ∑ s ∈ Finset.range (max r (n / 2) + 1),
          (if s ≤ r ∧ r + s ≤ n then
            (-1 : R) ^ (r - s) * (catalanDiff n s : R) *
              q ^ (s * (n - s) + (r - s).choose 2) * qBinom q (n - r - s) (r - s)
          else 0) := by
      have heq :
          ∑ s ∈ Finset.range (r + 1),
            (if r + s ≤ n then
              (-1 : R) ^ (r - s) * (catalanDiff n s : R) *
                q ^ (s * (n - s) + (r - s).choose 2) * qBinom q (n - r - s) (r - s)
            else 0) =
          ∑ s ∈ Finset.range (r + 1),
            (if s ≤ r ∧ r + s ≤ n then
              (-1 : R) ^ (r - s) * (catalanDiff n s : R) *
                q ^ (s * (n - s) + (r - s).choose 2) * qBinom q (n - r - s) (r - s)
            else 0) := by
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hsr : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        split_ifs <;> simp_all
      rw [heq]
      refine Finset.sum_subset (Finset.range_subset.mpr fun _ hx ↦
        Finset.mem_range.mpr (Nat.lt_of_lt_of_le hx (Nat.succ_le_succ (le_max_left _ _))))
        fun s _ hs ↦ ?_
      simp only [Finset.mem_range, not_lt] at hs
      exact ite_eq_right (fun h ↦ by omega)
    have h2 :
        ∑ s ∈ Finset.range (n / 2 + 1),
          (if s ≤ r ∧ r + s ≤ n then
            (-1 : R) ^ (r - s) * (catalanDiff n s : R) *
              q ^ (s * (n - s) + (r - s).choose 2) * qBinom q (n - r - s) (r - s)
          else 0) =
        ∑ s ∈ Finset.range (max r (n / 2) + 1),
          (if s ≤ r ∧ r + s ≤ n then
            (-1 : R) ^ (r - s) * (catalanDiff n s : R) *
              q ^ (s * (n - s) + (r - s).choose 2) * qBinom q (n - r - s) (r - s)
          else 0) := by
      refine Finset.sum_subset (Finset.range_subset.mpr fun _ hx ↦
        Finset.mem_range.mpr (Nat.lt_of_lt_of_le hx (Nat.succ_le_succ (le_max_right _ _))))
        fun s _ hs ↦ ?_
      simp only [Finset.mem_range, not_lt] at hs
      exact ite_eq_right (fun h ↦ by omega)
    exact h1.trans h2.symm
  rw [hpad, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsn : 2 * s ≤ n := by
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    omega
  rw [schurPentagonalSum_def, Finset.mul_sum]
  have hshift :
      ∑ r ∈ Finset.range (n + 1),
        (if s ≤ r ∧ r + s ≤ n then
          (-1 : R) ^ (r - s) * (catalanDiff n s : R) *
            q ^ (s * (n - s) + (r - s).choose 2) * qBinom q (n - r - s) (r - s)
        else 0) =
      ∑ t ∈ Finset.range ((n - 2 * s) / 2 + 1),
        (-1 : R) ^ t * (catalanDiff n s : R) *
          q ^ (s * (n - s) + t.choose 2) * qBinom q (n - 2 * s - t) t := by
    have he1 :
        ∑ r ∈ Finset.range (n + 1),
          (if s ≤ r ∧ r + s ≤ n then
            (-1 : R) ^ (r - s) * (catalanDiff n s : R) *
              q ^ (s * (n - s) + (r - s).choose 2) * qBinom q (n - r - s) (r - s)
          else 0) =
        ∑ r ∈ Finset.Icc s (n - s),
          (-1 : R) ^ (r - s) * (catalanDiff n s : R) *
            q ^ (s * (n - s) + (r - s).choose 2) * qBinom q (n - r - s) (r - s) := by
      have hsub : Finset.Icc s (n - s) ⊆ Finset.range (n + 1) := fun r hr ↦ by
        rw [Finset.mem_Icc] at hr
        rw [Finset.mem_range]
        omega
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Finset.mem_Icc] at hr
        exact ite_eq_left ⟨hr.1, by omega⟩
      · intro r _ hr
        rw [Finset.mem_Icc] at hr
        exact ite_eq_right (fun h ↦ hr ⟨h.1, by omega⟩)
    rw [he1]
    have hIcc : Finset.Icc s (n - s) = (Finset.range (n - 2 * s + 1)).image (fun t ↦ s + t) := by
      ext r
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hr; exact ⟨r - s, by omega, by omega⟩
      · rintro ⟨t, ht, rfl⟩; omega
    rw [hIcc, Finset.sum_image (fun _ _ _ _ h ↦ Nat.add_left_cancel h)]
    have hcongr :
        ∑ t ∈ Finset.range (n - 2 * s + 1),
          (-1 : R) ^ (s + t - s) * (catalanDiff n s : R) *
            q ^ (s * (n - s) + (s + t - s).choose 2) * qBinom q (n - (s + t) - s) (s + t - s) =
        ∑ t ∈ Finset.range (n - 2 * s + 1),
          (-1 : R) ^ t * (catalanDiff n s : R) *
            q ^ (s * (n - s) + t.choose 2) * qBinom q (n - 2 * s - t) t := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have h1 : s + t - s = t := by omega
      have h2 : n - (s + t) - s = n - 2 * s - t := by omega
      rw [h1, h2]
    rw [hcongr]
    symm
    refine Finset.sum_subset (Finset.range_subset.mpr fun _ hx ↦
      Finset.mem_range.mpr (by omega)) fun t ht hnot ↦ ?_
    simp only [Finset.mem_range, not_lt] at ht hnot
    rw [qBinom_eq_zero_of_lt q (by omega : n - 2 * s - t < t), mul_zero]
  rw [hshift]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [pow_add]
  ring

private lemma zpow_eq_pow_toNat {F : Type*} [Field F] (q : F) {z : ℤ} (hz : 0 ≤ z) :
    q ^ z = q ^ z.toNat := by
  have heq : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz
  conv_lhs => rw [← heq, zpow_natCast]

private lemma sum_Icc_neg_pos {A : Type*} [AddCommMonoid A] (a b : ℕ) (f : ℤ → A) :
    ∑ j ∈ Finset.Icc (-(a : ℤ)) (b : ℤ), f j =
      (∑ k ∈ Finset.range (b + 1), f (k : ℤ)) +
        ∑ k ∈ Finset.range a, f (-((k + 1 : ℕ) : ℤ)) := by
  have hunion :
      Finset.Icc (-(a : ℤ)) (b : ℤ) =
        (Finset.range (b + 1)).image (fun k : ℕ ↦ (k : ℤ)) ∪
        (Finset.range a).image (fun k : ℕ ↦ -((k + 1 : ℕ) : ℤ)) := by
    ext z
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    constructor
    · intro ⟨hz1, hz2⟩
      rcases le_or_gt 0 z with hpos | hneg
      · left; exact ⟨z.toNat, by omega, by omega⟩
      · right; exact ⟨(-z).toNat - 1, by omega, by omega⟩
    · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) <;> omega
  have hdisj :
      Disjoint
        ((Finset.range (b + 1)).image (fun k : ℕ ↦ (k : ℤ)))
        ((Finset.range a).image (fun k : ℕ ↦ -((k + 1 : ℕ) : ℤ))) := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    rw [Finset.mem_image] at h1 h2
    rcases h1 with ⟨k1, _, rfl⟩
    rcases h2 with ⟨k2, _, h⟩
    omega
  rw [hunion, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ by omega),
    Finset.sum_image (fun _ _ _ _ h ↦ by omega)]

private lemma sum_range_split_mod3_even {A : Type*} [AddCommMonoid A] (n : ℕ)
    (f : ℕ → A) (hf1 : ∀ k, f (3 * k + 1) = 0) :
    ∑ m ∈ Finset.range (n + 1), f m =
      (∑ k ∈ Finset.range (n + 1), if 3 * k ≤ n then f (3 * k) else 0) +
      (∑ k ∈ Finset.range n, if 3 * k + 2 ≤ n then f (3 * k + 2) else 0) := by
  have h1 :
      ∑ m ∈ Finset.range (n + 1), f m =
        (∑ m ∈ (Finset.range (n + 1)).filter (fun m ↦ m % 3 = 0), f m) +
        (∑ m ∈ (Finset.range (n + 1)).filter (fun m ↦ m % 3 = 2), f m) := by
    have hsp := (Finset.sum_filter_add_sum_filter_not
      (Finset.range (n + 1)) (fun m ↦ m % 3 = 0) f).symm
    rw [hsp]; congr 1
    have hsp2 := (Finset.sum_filter_add_sum_filter_not
      ((Finset.range (n + 1)).filter (fun m ↦ m % 3 ≠ 0)) (fun m ↦ m % 3 = 2) f).symm
    rw [hsp2]
    have hzero :
        ∑ m ∈ ((Finset.range (n + 1)).filter (fun m ↦ m % 3 ≠ 0)).filter
          (fun m ↦ m % 3 ≠ 2), f m = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      simp only [Finset.mem_filter] at hm
      have hdiv := Nat.div_add_mod m 3
      rw [(by omega : m = 3 * (m / 3) + 1)]
      exact hf1 (m / 3)
    rw [hzero, add_zero]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext m; simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, by omega⟩, h2⟩⟩
  rw [h1]; congr 1
  · rw [← Finset.sum_filter (p := fun k ↦ 3 * k ≤ n) (s := Finset.range (n + 1))]
    have himg :
        (Finset.range (n + 1)).filter (fun m ↦ m % 3 = 0) =
          ((Finset.range (n + 1)).filter (fun k ↦ 3 * k ≤ n)).image (fun k ↦ 3 * k) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · intro ⟨hm, hmod⟩; have := Nat.div_add_mod m 3; exact ⟨m / 3, ⟨by omega, by omega⟩, by omega⟩
      · rintro ⟨k, ⟨_, hk2⟩, rfl⟩; exact ⟨by omega, by omega⟩
    rw [himg, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
  · rw [← Finset.sum_filter (p := fun k ↦ 3 * k + 2 ≤ n) (s := Finset.range n)]
    have himg :
        (Finset.range (n + 1)).filter (fun m ↦ m % 3 = 2) =
          ((Finset.range n).filter (fun k ↦ 3 * k + 2 ≤ n)).image (fun k ↦ 3 * k + 2) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · intro ⟨hm, hmod⟩; have := Nat.div_add_mod m 3; exact ⟨m / 3, ⟨by omega, by omega⟩, by omega⟩
      · rintro ⟨k, ⟨_, hk2⟩, rfl⟩; exact ⟨by omega, by omega⟩
    rw [himg, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]

private lemma sum_range_split_mod3_odd {A : Type*} [AddCommMonoid A] (n : ℕ)
    (f : ℕ → A) (hf2 : ∀ k, f (3 * k + 2) = 0) :
    ∑ m ∈ Finset.range (n + 1), f m =
      (∑ k ∈ Finset.range (n + 1), if 3 * k ≤ n then f (3 * k) else 0) +
      (∑ k ∈ Finset.range (n + 1), if 3 * k + 1 ≤ n then f (3 * k + 1) else 0) := by
  have h1 :
      ∑ m ∈ Finset.range (n + 1), f m =
        (∑ m ∈ (Finset.range (n + 1)).filter (fun m ↦ m % 3 = 0), f m) +
        (∑ m ∈ (Finset.range (n + 1)).filter (fun m ↦ m % 3 = 1), f m) := by
    have hsp := (Finset.sum_filter_add_sum_filter_not
      (Finset.range (n + 1)) (fun m ↦ m % 3 = 0) f).symm
    rw [hsp]; congr 1
    have hsp2 := (Finset.sum_filter_add_sum_filter_not
      ((Finset.range (n + 1)).filter (fun m ↦ m % 3 ≠ 0)) (fun m ↦ m % 3 = 1) f).symm
    rw [hsp2]
    have hzero :
        ∑ m ∈ ((Finset.range (n + 1)).filter (fun m ↦ m % 3 ≠ 0)).filter
          (fun m ↦ m % 3 ≠ 1), f m = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      simp only [Finset.mem_filter] at hm
      have hdiv := Nat.div_add_mod m 3
      rw [(by omega : m = 3 * (m / 3) + 2)]
      exact hf2 (m / 3)
    rw [hzero, add_zero]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext m; simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, by omega⟩, h2⟩⟩
  rw [h1]; congr 1
  · rw [← Finset.sum_filter (p := fun k ↦ 3 * k ≤ n) (s := Finset.range (n + 1))]
    have himg :
        (Finset.range (n + 1)).filter (fun m ↦ m % 3 = 0) =
          ((Finset.range (n + 1)).filter (fun k ↦ 3 * k ≤ n)).image (fun k ↦ 3 * k) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · intro ⟨hm, hmod⟩; have := Nat.div_add_mod m 3; exact ⟨m / 3, ⟨by omega, by omega⟩, by omega⟩
      · rintro ⟨k, ⟨_, hk2⟩, rfl⟩; exact ⟨by omega, by omega⟩
    rw [himg, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
  · rw [← Finset.sum_filter (p := fun k ↦ 3 * k + 1 ≤ n) (s := Finset.range (n + 1))]
    have himg :
        (Finset.range (n + 1)).filter (fun m ↦ m % 3 = 1) =
          ((Finset.range (n + 1)).filter (fun k ↦ 3 * k + 1 ≤ n)).image (fun k ↦ 3 * k + 1) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · intro ⟨hm, hmod⟩; have := Nat.div_add_mod m 3; exact ⟨m / 3, ⟨by omega, by omega⟩, by omega⟩
      · rintro ⟨k, ⟨_, hk2⟩, rfl⟩; exact ⟨by omega, by omega⟩
    rw [himg, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]

/-- Even-dimension two-sided $\mathbb{Z}$-sum formula over an arbitrary field $F$:
$\mathrm{upperSqZeroTotalRec}\ q\ (2n) =
  \sum_{j = -n}^n \left(\binom{2n}{n - 3j} - \binom{2n}{n - 3j - 1}\right) q^{n^2 - 3j^2 - j}$. -/
theorem upperSqZeroTotalRec_even_field {F : Type*} [Field F] (q : F) (n : ℕ) :
    upperSqZeroTotalRec q (2 * n) =
      ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        ((intChoose (2 * n) ((n : ℤ) - 3 * j) : ℤ) -
          (intChoose (2 * n) ((n : ℤ) - 3 * j - 1) : ℤ) : F) *
          q ^ ((n : ℤ) ^ 2 - 3 * j ^ 2 - j) := by
  rw [upperSqZeroTotalRec_eq_sum_catalanDiff_schur, (by omega : 2 * n / 2 + 1 = n + 1),
    sum_Icc_neg_pos]
  have hLHS :
      ∑ s ∈ Finset.range (n + 1),
        (catalanDiff (2 * n) s : F) * q ^ (s * (2 * n - s)) *
          schurPentagonalSum q (2 * n - 2 * s) =
      ∑ m ∈ Finset.range (n + 1),
        (catalanDiff (2 * n) (n - m) : F) * q ^ ((n - m) * (n + m)) *
          schurPentagonalSum q (2 * m) := by
    have hbij : Finset.range (n + 1) = (Finset.range (n + 1)).image (fun m ↦ n - m) := by
      ext s; simp only [Finset.mem_range, Finset.mem_image]
      constructor
      · intro hs; exact ⟨n - s, by omega, by omega⟩
      · rintro ⟨m, hm, rfl⟩; omega
    conv_lhs => rw [hbij]
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [(by omega : 2 * n - (n - m) = n + m), (by omega : 2 * n - 2 * (n - m) = 2 * m)]
    · intro a ha b hb hab
      simp only [Finset.coe_range, Set.mem_Iio] at ha hb
      dsimp only at hab
      omega
  rw [hLHS]
  let fL : ℕ → F := fun m ↦
    (catalanDiff (2 * n) (n - m) : F) * q ^ ((n - m) * (n + m)) * schurPentagonalSum q (2 * m)
  have hf1 : ∀ k, fL (3 * k + 1) = 0 := fun k ↦ by
    dsimp only [fL]
    rw [(by omega : 2 * (3 * k + 1) = 3 * (2 * k) + 2),
      schurPentagonalSum_three_mul_add_two, mul_zero]
  change ∑ m ∈ Finset.range (n + 1), fL m = _
  rw [sum_range_split_mod3_even n fL hf1]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk3
    · dsimp only [fL]
      rw [(by omega : 2 * (3 * k) = 3 * (2 * k)), schurPentagonalSum_three_mul]
      have hsign : (-1 : F) ^ (2 * k) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
      have hcatZ : catalanDiff (2 * n) (n - 3 * k) =
          (intChoose (2 * n) ((n : ℤ) - 3 * (k : ℤ)) : ℤ) -
            (intChoose (2 * n) ((n : ℤ) - 3 * (k : ℤ) - 1) : ℤ) := by
        rw [catalanDiff_eq_intChoose,
          (by omega : ((n - 3 * k : ℕ) : ℤ) = (n : ℤ) - 3 * (k : ℤ))]
      have hcat : (catalanDiff (2 * n) (n - 3 * k) : F) =
          ((intChoose (2 * n) ((n : ℤ) - 3 * (k : ℤ)) : ℤ) -
            (intChoose (2 * n) ((n : ℤ) - 3 * (k : ℤ) - 1) : ℤ) : F) := by
        rw [hcatZ]; push_cast; rfl
      have hexp_nonneg : 0 ≤ (n : ℤ) ^ 2 - 3 * (k : ℤ) ^ 2 - (k : ℤ) := by
        have hle : (3 * (k : ℤ) ≤ n) := by omega
        have h0k : (0 : ℤ) ≤ k := by omega
        nlinarith [mul_nonneg h0k (sub_nonneg.mpr hle)]
      rw [hsign, one_mul, hcat, mul_assoc, ← pow_add, zpow_eq_pow_toNat q hexp_nonneg]
      congr 2
      have hdiv : 2 * k * (3 * (2 * k) - 1) / 2 = k * (6 * k - 1) := by
        cases k with
        | zero => simp
        | succ k =>
          rw [(by omega : 3 * (2 * (k + 1)) - 1 = 6 * (k + 1) - 1),
            (by ring : 2 * (k + 1) * (6 * (k + 1) - 1) = 2 * ((k + 1) * (6 * (k + 1) - 1))),
            Nat.mul_div_right _ (by omega)]
      rw [hdiv, ← Nat.cast_inj (R := ℤ), Int.toNat_of_nonneg hexp_nonneg]
      cases k with
      | zero => simp; ring
      | succ k =>
        push_cast
        rw [(by omega : ((n - 3 * (k + 1) : ℕ) : ℤ) = (n : ℤ) - 3 * ((k : ℤ) + 1)),
          (by omega : ((6 * (k + 1) - 1 : ℕ) : ℤ) = 6 * (k : ℤ) + 5)]
        ring
    · have hlt : (n : ℤ) - 3 * (k : ℤ) < 0 := by omega
      have hlt2 : (n : ℤ) - 3 * (k : ℤ) - 1 < 0 := by omega
      rw [intChoose_of_neg _ hlt, intChoose_of_neg _ hlt2]
      simp
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk3
    · dsimp only [fL]
      rw [(by omega : 2 * (3 * k + 2) = 3 * (2 * k + 1) + 1), schurPentagonalSum_three_mul_add_one]
      have hsign : (-1 : F) ^ (2 * k + 1) = -1 := by
        rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
      have hcatZ : catalanDiff (2 * n) (n - (3 * k + 2)) =
          - ((intChoose (2 * n) ((n : ℤ) - 3 * (-((k + 1 : ℕ) : ℤ))) : ℤ) -
              (intChoose (2 * n) ((n : ℤ) - 3 * (-((k + 1 : ℕ) : ℤ)) - 1) : ℤ)) := by
        rw [catalanDiff_eq_intChoose]
        have hs1 : intChoose (2 * n) ((n - (3 * k + 2) : ℕ) : ℤ) =
            intChoose (2 * n) ((n : ℤ) - 3 * (-((k + 1 : ℕ) : ℤ)) - 1) := by
          rw [← intChoose_symm (2 * n) ((n : ℤ) - 3 * (-((k + 1 : ℕ) : ℤ)) - 1)]
          congr 1; omega
        have hs2 : intChoose (2 * n) (((n - (3 * k + 2) : ℕ) : ℤ) - 1) =
            intChoose (2 * n) ((n : ℤ) - 3 * (-((k + 1 : ℕ) : ℤ))) := by
          rw [← intChoose_symm (2 * n) ((n : ℤ) - 3 * (-((k + 1 : ℕ) : ℤ)))]
          congr 1; omega
        rw [hs1, hs2]
        ring
      have hsym : (catalanDiff (2 * n) (n - (3 * k + 2)) : F) =
          - ((intChoose (2 * n) ((n : ℤ) - 3 * (-((k + 1 : ℕ) : ℤ))) : ℤ) -
              (intChoose (2 * n) ((n : ℤ) - 3 * (-((k + 1 : ℕ) : ℤ)) - 1) : ℤ) : F) := by
        rw [hcatZ]; push_cast; rfl
      have hexp_nonneg :
          0 ≤ (n : ℤ) ^ 2 - 3 * (-((k + 1 : ℕ) : ℤ)) ^ 2 - (-((k + 1 : ℕ) : ℤ)) := by
        have hle : 3 * (k : ℤ) + 2 ≤ n := by omega
        push_cast
        nlinarith [show (0 : ℤ) ≤ k by omega]
      rw [hsym, hsign, zpow_eq_pow_toNat q hexp_nonneg]
      have hmul_eq :
          - ((intChoose (2 * n) ((n : ℤ) - 3 * (-((k + 1 : ℕ) : ℤ))) : ℤ) -
              (intChoose (2 * n) ((n : ℤ) - 3 * (-((k + 1 : ℕ) : ℤ)) - 1) : ℤ) : F) *
            q ^ ((n - (3 * k + 2)) * (n + (3 * k + 2))) *
            ((-1 : F) * q ^ ((2 * k + 1) * (3 * (2 * k + 1) + 1) / 2)) =
          ((intChoose (2 * n) ((n : ℤ) - 3 * (-((k + 1 : ℕ) : ℤ))) : ℤ) -
            (intChoose (2 * n) ((n : ℤ) - 3 * (-((k + 1 : ℕ) : ℤ)) - 1) : ℤ) : F) *
            q ^ ((n - (3 * k + 2)) * (n + (3 * k + 2)) +
              (2 * k + 1) * (3 * (2 * k + 1) + 1) / 2) := by
        rw [pow_add]; ring
      rw [hmul_eq]
      congr 2
      have hdiv : (2 * k + 1) * (3 * (2 * k + 1) + 1) / 2 = (2 * k + 1) * (3 * k + 2) := by
        rw [(by ring : (2 * k + 1) * (3 * (2 * k + 1) + 1) = 2 * ((2 * k + 1) * (3 * k + 2))),
          Nat.mul_div_right _ (by omega)]
      rw [hdiv, ← Nat.cast_inj (R := ℤ), Int.toNat_of_nonneg hexp_nonneg]
      push_cast
      rw [(by omega : ((n - (3 * k + 2) : ℕ) : ℤ) = (n : ℤ) - (3 * (k : ℤ) + 2))]
      ring
    · have hgt1 : (2 * n : ℤ) < (n : ℤ) - 3 * (-((k + 1 : ℕ) : ℤ)) := by omega
      have hgt2 : (2 * n : ℤ) < (n : ℤ) - 3 * (-((k + 1 : ℕ) : ℤ)) - 1 := by omega
      rw [intChoose_of_gt hgt1, intChoose_of_gt hgt2]
      simp

/-- Odd-dimension two-sided $\mathbb{Z}$-sum formula over an arbitrary field $F$:
$\mathrm{upperSqZeroTotalRec}\ q\ (2n + 1) =
  \sum_{j = -n - 1}^{n} \left(\binom{2n + 1}{n - 3j} - \binom{2n + 1}{n - 3j - 1}\right)
  q^{n^2 + n - 3j^2 - 2j}$. -/
theorem upperSqZeroTotalRec_odd_field {F : Type*} [Field F] (q : F) (n : ℕ) :
    upperSqZeroTotalRec q (2 * n + 1) =
      ∑ j ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) (n : ℤ),
        ((intChoose (2 * n + 1) ((n : ℤ) - 3 * j) : ℤ) -
          (intChoose (2 * n + 1) ((n : ℤ) - 3 * j - 1) : ℤ) : F) *
          q ^ ((n : ℤ) ^ 2 + (n : ℤ) - 3 * j ^ 2 - 2 * j) := by
  rw [upperSqZeroTotalRec_eq_sum_catalanDiff_schur, (by omega : (2 * n + 1) / 2 + 1 = n + 1),
    sum_Icc_neg_pos]
  have hLHS :
      ∑ s ∈ Finset.range (n + 1),
        (catalanDiff (2 * n + 1) s : F) * q ^ (s * (2 * n + 1 - s)) *
          schurPentagonalSum q (2 * n + 1 - 2 * s) =
      ∑ m ∈ Finset.range (n + 1),
        (catalanDiff (2 * n + 1) (n - m) : F) * q ^ ((n - m) * (n + m + 1)) *
          schurPentagonalSum q (2 * m + 1) := by
    have hbij : Finset.range (n + 1) = (Finset.range (n + 1)).image (fun m ↦ n - m) := by
      ext s; simp only [Finset.mem_range, Finset.mem_image]
      constructor
      · intro hs; exact ⟨n - s, by omega, by omega⟩
      · rintro ⟨m, hm, rfl⟩; omega
    conv_lhs => rw [hbij]
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [(by omega : 2 * n + 1 - (n - m) = n + m + 1),
        (by omega : 2 * n + 1 - 2 * (n - m) = 2 * m + 1)]
    · intro a ha b hb hab
      simp only [Finset.coe_range, Set.mem_Iio] at ha hb
      dsimp only at hab
      omega
  rw [hLHS]
  let fL : ℕ → F := fun m ↦
    (catalanDiff (2 * n + 1) (n - m) : F) * q ^ ((n - m) * (n + m + 1)) *
      schurPentagonalSum q (2 * m + 1)
  have hf2 : ∀ k, fL (3 * k + 2) = 0 := fun k ↦ by
    dsimp only [fL]
    rw [(by omega : 2 * (3 * k + 2) + 1 = 3 * (2 * k + 1) + 2),
      schurPentagonalSum_three_mul_add_two, mul_zero]
  change ∑ m ∈ Finset.range (n + 1), fL m = _
  rw [sum_range_split_mod3_odd n fL hf2]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk3
    · dsimp only [fL]
      rw [(by omega : 2 * (3 * k) + 1 = 3 * (2 * k) + 1), schurPentagonalSum_three_mul_add_one]
      have hsign : (-1 : F) ^ (2 * k) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
      have hcatZ : catalanDiff (2 * n + 1) (n - 3 * k) =
          (intChoose (2 * n + 1) ((n : ℤ) - 3 * (k : ℤ)) : ℤ) -
            (intChoose (2 * n + 1) ((n : ℤ) - 3 * (k : ℤ) - 1) : ℤ) := by
        rw [catalanDiff_eq_intChoose,
          (by omega : ((n - 3 * k : ℕ) : ℤ) = (n : ℤ) - 3 * (k : ℤ))]
      have hcat : (catalanDiff (2 * n + 1) (n - 3 * k) : F) =
          ((intChoose (2 * n + 1) ((n : ℤ) - 3 * (k : ℤ)) : ℤ) -
            (intChoose (2 * n + 1) ((n : ℤ) - 3 * (k : ℤ) - 1) : ℤ) : F) := by
        rw [hcatZ]; push_cast; rfl
      have hexp_nonneg : 0 ≤ (n : ℤ) ^ 2 + (n : ℤ) - 3 * (k : ℤ) ^ 2 - 2 * (k : ℤ) := by
        nlinarith [show (3 * (k : ℤ) ≤ n) by omega, show (0 : ℤ) ≤ k by omega]
      rw [hsign, one_mul, hcat, mul_assoc, ← pow_add, zpow_eq_pow_toNat q hexp_nonneg]
      congr 2
      have hdiv : 2 * k * (3 * (2 * k) + 1) / 2 = k * (6 * k + 1) := by
        rw [(by ring : 2 * k * (3 * (2 * k) + 1) = 2 * (k * (6 * k + 1))),
          Nat.mul_div_right _ (by omega)]
      rw [hdiv, ← Nat.cast_inj (R := ℤ), Int.toNat_of_nonneg hexp_nonneg]
      push_cast
      rw [(by omega : ((n - 3 * k : ℕ) : ℤ) = (n : ℤ) - 3 * (k : ℤ))]
      ring
    · have hlt : (n : ℤ) - 3 * (k : ℤ) < 0 := by omega
      have hlt2 : (n : ℤ) - 3 * (k : ℤ) - 1 < 0 := by omega
      rw [intChoose_of_neg _ hlt, intChoose_of_neg _ hlt2]
      simp
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk3
    · dsimp only [fL]
      rw [(by omega : 2 * (3 * k + 1) + 1 = 3 * (2 * k + 1)), schurPentagonalSum_three_mul]
      have hsign : (-1 : F) ^ (2 * k + 1) = -1 := by
        rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
      have hcatZ : catalanDiff (2 * n + 1) (n - (3 * k + 1)) =
          - ((intChoose (2 * n + 1) ((n : ℤ) - 3 * (-((k + 1 : ℕ) : ℤ))) : ℤ) -
              (intChoose (2 * n + 1) ((n : ℤ) - 3 * (-((k + 1 : ℕ) : ℤ)) - 1) : ℤ)) := by
        rw [catalanDiff_eq_intChoose]
        have hs1 : intChoose (2 * n + 1) ((n - (3 * k + 1) : ℕ) : ℤ) =
            intChoose (2 * n + 1) ((n : ℤ) - 3 * (-((k + 1 : ℕ) : ℤ)) - 1) := by
          rw [← intChoose_symm (2 * n + 1) ((n : ℤ) - 3 * (-((k + 1 : ℕ) : ℤ)) - 1)]
          congr 1; omega
        have hs2 : intChoose (2 * n + 1) (((n - (3 * k + 1) : ℕ) : ℤ) - 1) =
            intChoose (2 * n + 1) ((n : ℤ) - 3 * (-((k + 1 : ℕ) : ℤ))) := by
          rw [← intChoose_symm (2 * n + 1) ((n : ℤ) - 3 * (-((k + 1 : ℕ) : ℤ)))]
          congr 1; omega
        rw [hs1, hs2]
        ring
      have hsym : (catalanDiff (2 * n + 1) (n - (3 * k + 1)) : F) =
          - ((intChoose (2 * n + 1) ((n : ℤ) - 3 * (-((k + 1 : ℕ) : ℤ))) : ℤ) -
              (intChoose (2 * n + 1) ((n : ℤ) - 3 * (-((k + 1 : ℕ) : ℤ)) - 1) : ℤ) : F) := by
        rw [hcatZ]; push_cast; rfl
      have hexp_nonneg :
          0 ≤ (n : ℤ) ^ 2 + (n : ℤ) - 3 * (-((k + 1 : ℕ) : ℤ)) ^ 2 -
            2 * (-((k + 1 : ℕ) : ℤ)) := by
        have hle : 3 * (k : ℤ) + 1 ≤ n := by omega
        push_cast
        nlinarith [show (0 : ℤ) ≤ k by omega]
      rw [hsym, hsign, zpow_eq_pow_toNat q hexp_nonneg]
      have hmul_eq :
          - ((intChoose (2 * n + 1) ((n : ℤ) - 3 * (-((k + 1 : ℕ) : ℤ))) : ℤ) -
              (intChoose (2 * n + 1) ((n : ℤ) - 3 * (-((k + 1 : ℕ) : ℤ)) - 1) : ℤ) : F) *
            q ^ ((n - (3 * k + 1)) * (n + (3 * k + 1) + 1)) *
            ((-1 : F) * q ^ ((2 * k + 1) * (3 * (2 * k + 1) - 1) / 2)) =
          ((intChoose (2 * n + 1) ((n : ℤ) - 3 * (-((k + 1 : ℕ) : ℤ))) : ℤ) -
            (intChoose (2 * n + 1) ((n : ℤ) - 3 * (-((k + 1 : ℕ) : ℤ)) - 1) : ℤ) : F) *
            q ^ ((n - (3 * k + 1)) * (n + (3 * k + 1) + 1) +
              (2 * k + 1) * (3 * (2 * k + 1) - 1) / 2) := by
        rw [pow_add]; ring
      rw [hmul_eq]
      congr 2
      have hdiv : (2 * k + 1) * (3 * (2 * k + 1) - 1) / 2 = (2 * k + 1) * (3 * k + 1) := by
        have h3 : 3 * (2 * k + 1) - 1 = 2 * (3 * k + 1) := by omega
        rw [h3, (by ring : (2 * k + 1) * (2 * (3 * k + 1)) = 2 * ((2 * k + 1) * (3 * k + 1))),
          Nat.mul_div_right _ (by omega)]
      rw [hdiv, ← Nat.cast_inj (R := ℤ), Int.toNat_of_nonneg hexp_nonneg]
      push_cast
      rw [(by omega : ((n - (3 * k + 1) : ℕ) : ℤ) = (n : ℤ) - (3 * (k : ℤ) + 1))]
      ring
    · have hgt1 : (2 * n + 1 : ℤ) < (n : ℤ) - 3 * (-((k + 1 : ℕ) : ℤ)) := by omega
      have hgt2 : (2 * n + 1 : ℤ) < (n : ℤ) - 3 * (-((k + 1 : ℕ) : ℤ)) - 1 := by omega
      rw [intChoose_of_gt hgt1, intChoose_of_gt hgt2]
      simp

private lemma even_tsum_eq_finset_sum (n : ℕ) :
    (∑' j : ℤ,
      ((intChoose (2 * n) ((n : ℤ) - 3 * j) : ℤ) -
        (intChoose (2 * n) ((n : ℤ) - 3 * j - 1) : ℤ) : ℝ) *
        (2 : ℝ) ^ ((n : ℤ) ^ 2 - 3 * j ^ 2 - j)) =
    ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      ((intChoose (2 * n) ((n : ℤ) - 3 * j) : ℤ) -
        (intChoose (2 * n) ((n : ℤ) - 3 * j - 1) : ℤ) : ℝ) *
        (2 : ℝ) ^ ((n : ℤ) ^ 2 - 3 * j ^ 2 - j) := by
  refine tsum_eq_sum fun j hj ↦ ?_
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj
  rcases hj with hlt | hgt
  · have ha : (2 * n : ℤ) < (n : ℤ) - 3 * j := by omega
    have hb : (2 * n : ℤ) < (n : ℤ) - 3 * j - 1 := by omega
    simp [intChoose_of_gt ha, intChoose_of_gt hb]
  · have ha : (n : ℤ) - 3 * j < 0 := by omega
    have hb : (n : ℤ) - 3 * j - 1 < 0 := by omega
    simp [intChoose_of_neg _ ha, intChoose_of_neg _ hb]

private lemma odd_tsum_eq_finset_sum (n : ℕ) :
    (∑' j : ℤ,
      ((intChoose (2 * n + 1) ((n : ℤ) - 3 * j) : ℤ) -
        (intChoose (2 * n + 1) ((n : ℤ) - 3 * j - 1) : ℤ) : ℝ) *
        (2 : ℝ) ^ ((n : ℤ) ^ 2 + (n : ℤ) - 3 * j ^ 2 - 2 * j)) =
    ∑ j ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) (n : ℤ),
      ((intChoose (2 * n + 1) ((n : ℤ) - 3 * j) : ℤ) -
        (intChoose (2 * n + 1) ((n : ℤ) - 3 * j - 1) : ℤ) : ℝ) *
        (2 : ℝ) ^ ((n : ℤ) ^ 2 + (n : ℤ) - 3 * j ^ 2 - 2 * j) := by
  refine tsum_eq_sum fun j hj ↦ ?_
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj
  rcases hj with hlt | hgt
  · have ha : (2 * n + 1 : ℤ) < (n : ℤ) - 3 * j := by omega
    have hb : (2 * n + 1 : ℤ) < (n : ℤ) - 3 * j - 1 := by omega
    simp [intChoose_of_gt ha, intChoose_of_gt hb]
  · have ha : (n : ℤ) - 3 * j < 0 := by omega
    have hb : (n : ℤ) - 3 * j - 1 < 0 := by omega
    simp [intChoose_of_neg _ ha, intChoose_of_neg _ hb]

/-- Even-dimension Ekhad–Zeilberger (1996) formula at $q = 2$: for every $n \in \mathbb{N}$,
`upperSqZeroTotalRec (2 : ℝ) (2 * n) =`
$\sum_{j \in \mathbb{Z}} (\binom{2n}{n - 3j} - \binom{2n}{n - 3j - 1}) 2^{n^2 - 3j^2 - j}$. -/
theorem theorem2_even (n : ℕ) :
    upperSqZeroTotalRec (2 : ℝ) (2 * n) =
      ∑' j : ℤ,
        ((intChoose (2 * n) ((n : ℤ) - 3 * j) : ℤ) -
          (intChoose (2 * n) ((n : ℤ) - 3 * j - 1) : ℤ) : ℝ) *
          (2 : ℝ) ^ ((n : ℤ) ^ 2 - 3 * j ^ 2 - j) := by
  rw [upperSqZeroTotalRec_even_field, even_tsum_eq_finset_sum]

/-- Odd-dimension Ekhad–Zeilberger (1996) formula at $q = 2$: for every $n \in \mathbb{N}$,
`upperSqZeroTotalRec (2 : ℝ) (2 * n + 1) =`
$\sum_{j \in \mathbb{Z}} \bigl(\binom{2n + 1}{n - 3j} - \binom{2n + 1}{n - 3j - 1}\bigr)
2^{n^2 + n - 3j^2 - 2j}$. -/
theorem theorem2_odd (n : ℕ) :
    upperSqZeroTotalRec (2 : ℝ) (2 * n + 1) =
      ∑' j : ℤ,
        ((intChoose (2 * n + 1) ((n : ℤ) - 3 * j) : ℤ) -
          (intChoose (2 * n + 1) ((n : ℤ) - 3 * j - 1) : ℤ) : ℝ) *
          (2 : ℝ) ^ ((n : ℤ) ^ 2 + (n : ℤ) - 3 * j ^ 2 - 2 * j) := by
  rw [upperSqZeroTotalRec_odd_field, odd_tsum_eq_finset_sum]

/-- Unified floor/ceiling formula at $q = 2$: for every $n \in \mathbb{N}$,
`upperSqZeroTotalRec (2 : ℝ) n =`
$\sum_{j \in \mathbb{Z}} (\binom{n}{\lfloor n/2 \rfloor - 3j} -
\binom{n}{\lfloor n/2 \rfloor - 3j - 1})
2^{\lfloor n/2 \rfloor \lceil n/2 \rceil - 3j^2 -
(\lceil n/2 \rceil - \lfloor n/2 \rfloor + 1) j}$. -/
theorem corollary1_unified (n : ℕ) :
    upperSqZeroTotalRec (2 : ℝ) n =
      ∑' j : ℤ,
        ((intChoose n ((n / 2 : ℕ) - 3 * j) : ℤ) -
          (intChoose n ((n / 2 : ℕ) - 3 * j - 1) : ℤ) : ℝ) *
          (2 : ℝ) ^ (((n / 2 : ℕ) : ℤ) * (((n + 1) / 2 : ℕ) : ℤ) - 3 * j ^ 2 -
            ((((n + 1) / 2 : ℕ) : ℤ) - ((n / 2 : ℕ) : ℤ) + 1) * j) := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have h1 : (2 * m) / 2 = m := by omega
    have h2 : (2 * m + 1) / 2 = m := by omega
    rw [h1, h2, theorem2_even m]
    congr 1; ext j
    have hexp : (m : ℤ) * (m : ℤ) - 3 * j ^ 2 - ((m : ℤ) - (m : ℤ) + 1) * j =
        (m : ℤ) ^ 2 - 3 * j ^ 2 - j := by ring
    rw [hexp]
  · have h1 : (2 * m + 1) / 2 = m := by omega
    have h2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    rw [h1, h2, theorem2_odd m]
    congr 1; ext j
    have hexp : (m : ℤ) * ((m + 1 : ℕ) : ℤ) - 3 * j ^ 2 -
        (((m + 1 : ℕ) : ℤ) - (m : ℤ) + 1) * j =
        (m : ℤ) ^ 2 + (m : ℤ) - 3 * j ^ 2 - 2 * j := by
      push_cast; ring
    rw [hexp]

/-- Bridge between the concrete $\mathbb{F}_2$ rank count `zeroRootRankCount n r` and the
general-$q$ recurrence `upperSqZeroPolyRec (2 : ℝ) n r` evaluated at $q = 2$. -/
theorem zeroRootRankCount_eq_upperSqZeroPolyRec (n r : ℕ) :
    (zeroRootRankCount n r : ℝ) = upperSqZeroPolyRec (2 : ℝ) n r := by
  induction n generalizing r with
  | zero =>
    cases r with
    | zero => simp
    | succ r => simp
  | succ n ih =>
    cases r with
    | zero => simp
    | succ r =>
      rw [zeroRootRankCount_succ_succ, upperSqZeroPolyRec_succ_succ, Nat.cast_add,
        Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ih (r + 1), ih r]
      rcases le_or_gt (2 * r) n with hle | hgt
      · have hpow : 2 ^ r ≤ 2 ^ (n - r) := Nat.pow_le_pow_right (by omega) (by omega)
        rw [Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
      · have h0 : zeroRootRankCount n r = 0 := by
          rw [← card_upperSqZeroRankFinset_eq_zeroRootRankCount,
            upperSqZeroRankFinset_eq_empty_of_lt hgt, Finset.card_empty]
        have h0' : upperSqZeroPolyRec (2 : ℝ) n r = 0 := by
          rw [← ih r, h0, Nat.cast_zero]
        rw [h0', mul_zero, mul_zero]

/-- For all $n, r \in \mathbb{N}$, $|\mathcal{B}_n(r)| = \mathrm{upperSqZeroPolyRec}(2, n, r)$ as
real numbers. -/
theorem card_upperSqZeroRankFinset_eq_upperSqZeroPolyRec (n r : ℕ) :
    ((upperSqZeroRankFinset n r).card : ℝ) = upperSqZeroPolyRec (2 : ℝ) n r := by
  rw [card_upperSqZeroRankFinset_eq_zeroRootRankCount, zeroRootRankCount_eq_upperSqZeroPolyRec]

/-- For all $n \in \mathbb{N}$, $|\mathcal{B}_n| = \mathrm{upperSqZeroTotalRec}(2, n)$ as real
numbers. -/
theorem card_upperSqZeroFinset_eq_upperSqZeroTotalRec (n : ℕ) :
    ((upperSqZeroFinset n).card : ℝ) = upperSqZeroTotalRec (2 : ℝ) n := by
  rw [card_upperSqZeroFinset_eq_sum, upperSqZeroTotalRec_def, Nat.cast_sum]
  exact Finset.sum_congr rfl fun r _ ↦ card_upperSqZeroRankFinset_eq_upperSqZeroPolyRec n r

/-- Even-dimension Ekhad–Zeilberger (1996) cardinality formula for $\mathcal{B}_{2n}$ at $q = 2$:
for every $n \in \mathbb{N}$,
$|\mathcal{B}_{2n}| = \sum_{j \in \mathbb{Z}} \bigl(\binom{2n}{n - 3j} -
\binom{2n}{n - 3j - 1}\bigr) 2^{n^2 - 3j^2 - j}$. -/
theorem card_upperSqZeroFinset_even (n : ℕ) :
    ((upperSqZeroFinset (2 * n)).card : ℝ) =
      ∑' j : ℤ,
        ((intChoose (2 * n) ((n : ℤ) - 3 * j) : ℤ) -
          (intChoose (2 * n) ((n : ℤ) - 3 * j - 1) : ℤ) : ℝ) *
          (2 : ℝ) ^ ((n : ℤ) ^ 2 - 3 * j ^ 2 - j) := by
  rw [card_upperSqZeroFinset_eq_upperSqZeroTotalRec, theorem2_even]

/-- Odd-dimension Ekhad–Zeilberger (1996) cardinality formula for $\mathcal{B}_{2n+1}$ at
$q = 2$: for every $n \in \mathbb{N}$,
$|\mathcal{B}_{2n+1}| = \sum_{j \in \mathbb{Z}} \bigl(\binom{2n+1}{n - 3j} -
\binom{2n+1}{n - 3j - 1}\bigr) 2^{n^2 + n - 3j^2 - 2j}$. -/
theorem card_upperSqZeroFinset_odd (n : ℕ) :
    ((upperSqZeroFinset (2 * n + 1)).card : ℝ) =
      ∑' j : ℤ,
        ((intChoose (2 * n + 1) ((n : ℤ) - 3 * j) : ℤ) -
          (intChoose (2 * n + 1) ((n : ℤ) - 3 * j - 1) : ℤ) : ℝ) *
          (2 : ℝ) ^ ((n : ℤ) ^ 2 + (n : ℤ) - 3 * j ^ 2 - 2 * j) := by
  rw [card_upperSqZeroFinset_eq_upperSqZeroTotalRec, theorem2_odd]

/-- Unified cardinality formula for $\mathcal{A}_n$, $\mathcal{B}_n$, and $\mathcal{C}_n$: for
every $n \in \mathbb{N}$,
$|\mathcal{A}_n| = |\mathcal{B}_n| = |\mathcal{C}_n| =
\sum_{j \in \mathbb{Z}} (\binom{n}{\lfloor n/2 \rfloor - 3j} -
\binom{n}{\lfloor n/2 \rfloor - 3j - 1})
2^{\lfloor n/2 \rfloor \lceil n/2 \rceil - 3j^2 -
(\lceil n/2 \rceil - \lfloor n/2 \rfloor + 1) j}$. -/
theorem card_upperInvolution_eq_upperSqZero_eq_choleskyZero_eq_unified (n : ℕ) :
    ((upperInvolutionFinset n).card : ℝ) = ((upperSqZeroFinset n).card : ℝ) ∧
      ((upperSqZeroFinset n).card : ℝ) = ((choleskyZeroFinset n).card : ℝ) ∧
      ((choleskyZeroFinset n).card : ℝ) =
        ∑' j : ℤ,
          ((intChoose n ((n / 2 : ℕ) - 3 * j) : ℤ) -
            (intChoose n ((n / 2 : ℕ) - 3 * j - 1) : ℤ) : ℝ) *
            (2 : ℝ) ^ (((n / 2 : ℕ) : ℤ) * (((n + 1) / 2 : ℕ) : ℤ) - 3 * j ^ 2 -
              ((((n + 1) / 2 : ℕ) : ℤ) - ((n / 2 : ℕ) : ℤ) + 1) * j) := by
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast card_upperInvolutionFinset_eq_card_upperSqZeroFinset n
  · exact_mod_cast card_upperSqZeroFinset_eq_card_choleskyZeroFinset n
  · rw [← card_upperSqZeroFinset_eq_card_choleskyZeroFinset,
      card_upperSqZeroFinset_eq_upperSqZeroTotalRec, corollary1_unified]

end TotalCountAndTheorem2

end Papers.arxiv_2512_12496
