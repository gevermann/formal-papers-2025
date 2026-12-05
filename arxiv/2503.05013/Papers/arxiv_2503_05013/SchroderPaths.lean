module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jovan Mikić, "On a New Congruence in the
   Catalan Triangle", arXiv:2503.05013, https://arxiv.org/abs/2503.05013. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.BallotPath.SchroderOrder
public import Papers.arxiv_2503_05013.Auxiliary

/-!
# Generalized Order-Two and Order-$l$ Schröder Paths

This module formalizes the combinatorial interpretation of the coefficients $T(n, j)$ via
generalized Schröder paths of order two, together with the enumeration formulas for order-two and
order-$l$ Schröder paths from Jovan Mikić's *"On a New Congruence in the Catalan Triangle"*
(`arXiv:2503.05013`). All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_05013.schroder_order_two_recurrence`,
  `Papers.arxiv_2503_05013.theorem5_mul`, `Papers.arxiv_2503_05013.theorem5_nat`,
  `Papers.arxiv_2503_05013.theorem5_rat`: last-step decomposition recurrence and exact
  closed-form enumeration formulas for order-two Schröder paths from $(0, 0)$ to $(n, m)$ with
  $j$ East steps.
- `Papers.arxiv_2503_05013.theorem4_nat`, `Papers.arxiv_2503_05013.theorem4_rat`:
  combinatorial interpretation of $T(n, j)$ as the number of order-two Schröder paths from
  $(0, 0)$ to $(n, 2n)$ with $j$ East steps.
- `Papers.arxiv_2503_05013.remark3_refined_mul`, `Papers.arxiv_2503_05013.remark3_refined`,
  `Papers.arxiv_2503_05013.remark3_total_mul`, `Papers.arxiv_2503_05013.remark3_total`:
  generalization to order-$l$ Schröder paths with fixed East-step count $j$ and total path counts.
- `Papers.arxiv_2503_05013.schroderOrderPaths_two_four_zero_two`,
  `Papers.arxiv_2503_05013.schroderOrderPaths_two_four_one_two`,
  `Papers.arxiv_2503_05013.schroderOrderPaths_two_four_two_two`,
  `Papers.arxiv_2503_05013.schroderOrderTotalPaths_two_four_two`,
  `Papers.arxiv_2503_05013.exists_schroderOrderPaths_two_four_one_two`,
  `Papers.arxiv_2503_05013.tCoeffNat_two_zero`,
  `Papers.arxiv_2503_05013.tCoeffNat_two_two`,
  `Papers.arxiv_2503_05013.catalanTriangle_ballot_four_two`,
  `Papers.arxiv_2503_05013.catalanTriangle_ballot_six_four`,
  `Papers.arxiv_2503_05013.fussCatalan_ballot_two`,
  `Papers.arxiv_2503_05013.fussCatalan_ballot_three`: concrete order-two Schröder,
  Catalan-triangle, and order-three Fuss–Catalan lattice-path witnesses.

## Source correspondence

- `main.tex` (`arXiv:2503.05013`, Sections 1 and 7):
  - `\label{t:5}`, Eq. (5), and Eqs. (70)–(76): `schroder_order_two_recurrence`, `theorem5_mul`,
    `theorem5_nat`, `theorem5_rat`.
  - `\label{t:4}` and `\label{r:2}`: `theorem4_nat`, `theorem4_rat`.
  - `\label{r:3}`, Eq. (79), and Eq. (80): `remark3_refined_mul`, `remark3_refined`,
    `remark3_total_mul`, `remark3_total`.
  - Section `\label{s:1}` Catalan-triangle and order-three Fuss–Catalan lattice-path counts:
    `catalanTriangle_ballot_four_two`, `catalanTriangle_ballot_six_four`,
    `fussCatalan_ballot_two`, `fussCatalan_ballot_three`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_05013

open PaperLib

/-! ### Order-Two Schröder Path Recurrence and Enumeration -/

/-- Last-step decomposition recurrence for order-$2$ Schröder paths from $(0, 0)$ to $(n, m)$
with $j$ East steps, valid for $1 \le n$ and $2n \le m$. -/
theorem schroder_order_two_recurrence {n m j : ℕ} (hn : 1 ≤ n) (hm : 2 * n ≤ m) :
    (Combinatorics.schroderOrderPaths n m j 2).card =
      (if j = 0 then 0 else (Combinatorics.schroderOrderPaths (n - 1) m (j - 1) 2).card) +
        (Combinatorics.schroderOrderPaths (n - 1) (m - 1) j 2).card +
        (Combinatorics.schroderOrderPaths n (m - 1) j 2).card :=
  Combinatorics.card_schroderOrderPaths_recurrence hn (by decide) hm

/-- Multiplicative enumeration formula for order-$2$ Schröder paths: for $1 \le n$, $j \le n$,
and $2n \le m$,
$n \cdot \mathrm{Schr}(n, m, j, 2) = (m - 2n + 1)\binom{n}{j}\binom{m + j}{n - 1}$. -/
theorem theorem5_mul {n m j : ℕ} (hn : 1 ≤ n) (hj : j ≤ n) (hm : 2 * n ≤ m) :
    n * (Combinatorics.schroderOrderPaths n m j 2).card =
      (m - 2 * n + 1) * n.choose j * (m + j).choose (n - 1) :=
  Combinatorics.mul_card_schroderOrderPaths hn (by decide) hm hj

/-- Natural-number division formula for the count of order-$2$ Schröder paths from $(0, 0)$ to
$(n, m)$ with $j$ East steps, for $1 \le n$, $j \le n$, and $2n \le m$. -/
theorem theorem5_nat {n m j : ℕ} (hn : 1 ≤ n) (hj : j ≤ n) (hm : 2 * n ≤ m) :
    (Combinatorics.schroderOrderPaths n m j 2).card =
      (m - 2 * n + 1) * n.choose j * (m + j).choose (n - 1) / n :=
  Combinatorics.card_schroderOrderPaths_eq_div hn (by decide) hm hj

/-- Rational closed-form enumeration formula for order-$2$ Schröder paths from $(0, 0)$ to
$(n, m)$ with $j$ East steps, for $1 \le n$, $j \le n$, and $2n \le m$. -/
theorem theorem5_rat {n m j : ℕ} (hn : 1 ≤ n) (hj : j ≤ n) (hm : 2 * n ≤ m) :
    ((Combinatorics.schroderOrderPaths n m j 2).card : ℚ) =
      ((m : ℚ) - 2 * (n : ℚ) + 1) / (n : ℚ) * (n.choose j : ℚ) *
        ((m + j).choose (n - 1) : ℚ) := by
  rw [Combinatorics.cast_card_schroderOrderPaths_eq_rat hn (by decide) hm hj]
  simp only [Nat.cast_ofNat]

/-! ### Combinatorial Interpretation of $T(n, j)$ -/

/-- Combinatorial interpretation of `tCoeffNat n j` as the number of order-$2$ Schröder paths
from $(0, 0)$ to $(n, 2n)$ with $j$ East steps, for $1 \le n$ and $j \le n$. -/
theorem theorem4_nat {n j : ℕ} (hn : 1 ≤ n) (hj : j ≤ n) :
    tCoeffNat n j = (Combinatorics.schroderOrderPaths n (2 * n) j 2).card := by
  have h1 := mul_tCoeffNat_eq hn hj
  have h2 := theorem5_mul hn hj (le_refl (2 * n))
  rw [Nat.sub_self, zero_add, one_mul] at h2
  exact Nat.eq_of_mul_eq_mul_left hn (h1.trans h2.symm)

/-- Combinatorial interpretation of `tCoeff n j` as the number of order-$2$ Schröder paths from
$(0, 0)$ to $(n, 2n)$ with $j$ East steps, for $1 \le n$ and $j \le n$. -/
theorem theorem4_rat {n j : ℕ} (hn : 1 ≤ n) (hj : j ≤ n) :
    tCoeff n j = ((Combinatorics.schroderOrderPaths n (2 * n) j 2).card : ℚ) := by
  rw [← cast_tCoeffNat_eq_tCoeff hj, theorem4_nat hn hj]

/-! ### Generalization to Order-$l$ Schröder Paths -/

/-- Multiplicative enumeration formula for order-$l$ Schröder paths: for $1 \le n$, $1 \le l$,
$j \le n$, and $ln \le m$,
$n \cdot \mathrm{Schr}(n, m, j, l) = (m - ln + 1)\binom{n}{j}\binom{m + j}{n - 1}$. -/
theorem remark3_refined_mul {n m j l : ℕ} (hn : 1 ≤ n) (hl : 1 ≤ l) (hj : j ≤ n)
    (hm : l * n ≤ m) :
    n * (Combinatorics.schroderOrderPaths n m j l).card =
      (m - l * n + 1) * n.choose j * (m + j).choose (n - 1) :=
  Combinatorics.mul_card_schroderOrderPaths hn hl hm hj

/-- Rational enumeration formula for order-$l$ Schröder paths from $(0, 0)$ to $(n, m)$ with
$j$ East steps, for $1 \le n$, $1 \le l$, $j \le n$, and $ln \le m$. -/
theorem remark3_refined {n m j l : ℕ} (hn : 1 ≤ n) (hl : 1 ≤ l) (hj : j ≤ n)
    (hm : l * n ≤ m) :
    ((Combinatorics.schroderOrderPaths n m j l).card : ℚ) =
      ((m : ℚ) - (l : ℚ) * (n : ℚ) + 1) / (n : ℚ) * (n.choose j : ℚ) *
        ((m + j).choose (n - 1) : ℚ) :=
  Combinatorics.cast_card_schroderOrderPaths_eq_rat hn hl hm hj

/-- Multiplicative enumeration formula for the total number of order-$l$ Schröder paths from
$(0, 0)$ to $(n, m)$, for $1 \le n$, $1 \le l$, and $ln \le m$. -/
theorem remark3_total_mul {n m l : ℕ} (hn : 1 ≤ n) (hl : 1 ≤ l) (hm : l * n ≤ m) :
    n * (Combinatorics.schroderOrderTotalPaths n m l).card =
      (m - l * n + 1) * ∑ j ∈ Finset.range (n + 1), n.choose j * (m + j).choose (n - 1) :=
  Combinatorics.mul_card_schroderOrderTotalPaths hn hl hm

/-- Rational enumeration formula for the total number of order-$l$ Schröder paths from $(0, 0)$
to $(n, m)$, for $1 \le n$, $1 \le l$, and $ln \le m$. -/
theorem remark3_total {n m l : ℕ} (hn : 1 ≤ n) (hl : 1 ≤ l) (hm : l * n ≤ m) :
    ((Combinatorics.schroderOrderTotalPaths n m l).card : ℚ) =
      ((m : ℚ) - (l : ℚ) * (n : ℚ) + 1) / (n : ℚ) *
        ∑ j ∈ Finset.range (n + 1), (n.choose j : ℚ) * ((m + j).choose (n - 1) : ℚ) :=
  Combinatorics.cast_card_schroderOrderTotalPaths_eq_rat hn hl hm

/-! ### Concrete Evaluation and Lattice-Path Witnesses -/

/-- Concrete order-$2$ Schröder path count at `(2, 4, 0, 2)`: `2` paths (matching `T(2, 0) = 2`). -/
theorem schroderOrderPaths_two_four_zero_two :
    (Combinatorics.schroderOrderPaths 2 4 0 2).card = 2 := by
  rw [theorem5_nat (by omega) (by omega) (by omega)]
  decide

/-- Concrete order-$2$ Schröder path count at `(2, 4, 1, 2)`: `5` paths (matching `T(2, 1) = 5`). -/
theorem schroderOrderPaths_two_four_one_two :
    (Combinatorics.schroderOrderPaths 2 4 1 2).card = 5 :=
  Combinatorics.card_schroderOrderPaths_two_four_one_two

/-- Concrete order-$2$ Schröder path count at `(2, 4, 2, 2)`: `3` paths (matching `T(2, 2) = 3`). -/
theorem schroderOrderPaths_two_four_two_two :
    (Combinatorics.schroderOrderPaths 2 4 2 2).card = 3 := by
  rw [theorem5_nat (by omega) (by omega) (by omega)]
  decide

/-- Concrete total order-$2$ Schröder path count from `(0, 0)` to `(2, 4)`: `10` paths. -/
theorem schroderOrderTotalPaths_two_four_two :
    (Combinatorics.schroderOrderTotalPaths 2 4 2).card = 10 :=
  Combinatorics.card_schroderOrderTotalPaths_two_four_two

/-- Explicit path witness in `Combinatorics.schroderOrderPaths 2 4 1 2`. -/
theorem exists_schroderOrderPaths_two_four_one_two :
    ∃ p, p ∈ Combinatorics.schroderOrderPaths 2 4 1 2 := by
  refine ⟨[.north, .north, .northEast, .north, .east], ?_⟩
  rw [Combinatorics.mem_schroderOrderPaths, Combinatorics.isSuperSlopeDelannoy_def]
  decide

/-- Concrete evaluation witness: `tCoeffNat 2 0 = 2`. -/
theorem tCoeffNat_two_zero : tCoeffNat 2 0 = 2 := by
  rw [theorem4_nat (by decide) (by decide), schroderOrderPaths_two_four_zero_two]

/-- Concrete evaluation witness: `tCoeffNat 2 2 = 3`. -/
theorem tCoeffNat_two_two : tCoeffNat 2 2 = 3 := by
  rw [theorem4_nat (by decide) (by decide), schroderOrderPaths_two_four_two_two]

/-- Concrete Catalan-triangle ballot witness: `9` subdiagonal paths from `(0, 0)` to `(4, 2)`. -/
theorem catalanTriangle_ballot_four_two :
    Fintype.card {P : CylindricPartition.LatticePath (0, 0) ((4 : ℤ), (2 : ℤ)) //
      Combinatorics.IsSlopeSubdiagonal 1 P} = 9 := by
  have h := Combinatorics.card_isSlopeSubdiagonal_one (n := 4) (k := 2) (by decide)
  rw [Combinatorics.catalanTriangle_four_two] at h
  exact h

/-- Concrete Catalan-triangle ballot witness: `90` subdiagonal paths from `(0, 0)` to `(6, 4)`. -/
theorem catalanTriangle_ballot_six_four :
    Fintype.card {P : CylindricPartition.LatticePath (0, 0) ((6 : ℤ), (4 : ℤ)) //
      Combinatorics.IsSlopeSubdiagonal 1 P} = 90 := by
  have h := Combinatorics.card_isSlopeSubdiagonal_one (n := 6) (k := 4) (by decide)
  rw [Nat.catalanTriangle_eq_div (by decide)] at h
  have hval : (6 - 4 + 1) * (6 + 4).choose 6 / (6 + 1) = 90 := by decide
  rw [hval] at h
  exact h

/-- Concrete order-$3$ Fuss–Catalan ballot witness: `3` paths from `(0, 0)` to `(4, 2)` staying
on or below `y = x / 2`. -/
theorem fussCatalan_ballot_two :
    Fintype.card {P : CylindricPartition.LatticePath (0, 0) ((4 : ℤ), (2 : ℤ)) //
      Combinatorics.IsSlopeSubdiagonal 2 P} = 3 := by
  have h := Combinatorics.card_isSlopeSubdiagonal_two_eq_raneyCatalan 2
  rw [Nat.raneyCatalan_three_eq_choose_div] at h
  have hval : (3 * 2).choose 2 / (2 * 2 + 1) = 3 := by decide
  rw [hval] at h
  exact h

/-- Concrete order-$3$ Fuss–Catalan ballot witness: `12` paths from `(0, 0)` to `(6, 3)` staying
on or below `y = x / 2`. -/
theorem fussCatalan_ballot_three :
    Fintype.card {P : CylindricPartition.LatticePath (0, 0) ((6 : ℤ), (3 : ℤ)) //
      Combinatorics.IsSlopeSubdiagonal 2 P} = 12 := by
  have h := Combinatorics.card_isSlopeSubdiagonal_two_eq_raneyCatalan 3
  rw [Combinatorics.raneyCatalan_three_three] at h
  exact h

end Papers.arxiv_2503_05013
