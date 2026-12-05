module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Funani Sinethemba, Ndiweni Odilo, Nkonkobe
   Sithembele, "Higher Order r-Dowling polynomials", arXiv:2510.20684,
   https://arxiv.org/abs/2510.20684. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import Mathlib.RingTheory.PowerSeries.Derivative

import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Hsu--Shiue Generalized Stirling Numbers and Formal Exponential Generating Functions

Foundational algebraic definitions, recurrence relations, formal exponential generating functions,
binomial divided-difference formulas, and classical specializations for the unified generalized
Stirling numbers $S(n, k; \alpha, \beta, r)$ used throughout *Higher Order $r$-Dowling
polynomials* (`arXiv:2510.20684`).

## Main declarations

- `Papers.arxiv_2510_20684.genStirling`: Hsu--Shiue unified generalized Stirling numbers
  $S(n, k; \alpha, \beta, r)$ over any commutative ring, defined by the triangular recurrence.
- `Papers.arxiv_2510_20684.genStirling_recurrence`,
  `Papers.arxiv_2510_20684.mul_genStirling_eq_sum`: recurrence relations of
  Bényi--Nkonkobe--Shattuck.
- `Papers.arxiv_2510_20684.pow_mul_factorial_mul_genStirling`: binomial / divided-difference
  identity $\beta^k k!\, S(n, k; \alpha, \beta, r) = \sum_{j=0}^k (-1)^{k-j} \binom{k}{j}
  (j\beta + r)_{n, \alpha}$.
- `Papers.arxiv_2510_20684.degExpSubOneDiv`: formal power series $(e_\alpha^\beta(X) - 1)/\beta$
  over any commutative $\mathbb{Q}$-algebra without requiring $\beta$ to be invertible.
- `Papers.arxiv_2510_20684.genStirlingEGF`, `Papers.arxiv_2510_20684.genStirlingEGF_eq`:
  formal exponential generating function identity (eq. (4)).

## Source correspondence

Source file: `Dowling.tex` (`arXiv:2510.20684`):
- Section 1 (Introduction, eqs. (4)--(5), Table 1): `genStirling`, `genStirlingEGF_eq`,
  `genStirling_zero_one_zero`, `genStirling_zero_zero_one`, `genStirling_translatedWhitney_rec`,
  `genStirling_rStirling_rec`, `genStirling_rWhitney_rec`, `genStirling_howardWeighted_rec`,
  `genStirling_carlitzDegenerate_rec`, `genStirling_whitney_rec`,
  `genStirling_table1_erratum_counterexample`.
- Unfair Distributions: `genStirling_recurrence`,
  `mul_genStirling_eq_sum`.

## Formalization Notes

- Table 1 (`Dowling.tex:141,144,146`) prints $(\alpha, 1, -r)$ for Howard degenerate weighted
  Stirling numbers, $(0, -1, r)$ for Broder $r$-Stirling numbers, and $(0, \beta, -r)$ for
  Mező $r$-Whitney numbers, whereas Howard's definition and Sections 1 and 3
  (`Dowling.tex:197,450`) require $(\alpha, 1, r)$, $(0, 1, r)$, and $(0, \beta, r)$
  (`genStirling_table1_erratum_counterexample`).
-/

public section

namespace Papers.arxiv_2510_20684

open Finset PowerSeries

/-! ### Hsu--Shiue unified generalized Stirling numbers -/

section GenStirlingRing

variable {A : Type*} [CommRing A]

/-- Hsu--Shiue unified generalized Stirling numbers $S(n, k; \alpha, \beta, r)$ in a commutative
ring $A$, defined recursively by $S(0,0) = 1$, $S(0, k+1) = 0$,
$S(n+1, 0) = (r - n\alpha) S(n, 0)$, and
$S(n+1, k+1) = S(n, k) + ((k+1)\beta - n\alpha + r) S(n, k+1)$. -/
def genStirling (α β r : A) : ℕ → ℕ → A
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => (r - (n : A) * α) * genStirling α β r n 0
  | n + 1, k + 1 =>
    genStirling α β r n k + (((k + 1 : ℕ) : A) * β - (n : A) * α + r) * genStirling α β r n (k + 1)

/-- Unfolding identity for `genStirling`. -/
theorem genStirling_def (α β r : A) (n k : ℕ) :
    genStirling α β r n k =
      match n, k with
      | 0, 0 => 1
      | 0, _ + 1 => 0
      | m + 1, 0 => (r - (m : A) * α) * genStirling α β r m 0
      | m + 1, j + 1 =>
        genStirling α β r m j +
          (((j + 1 : ℕ) : A) * β - (m : A) * α + r) * genStirling α β r m (j + 1) := by
  cases n <;> cases k <;> rfl

theorem genStirling_zero_zero (α β r : A) :
    genStirling α β r 0 0 = 1 := by
  rw [genStirling_def]

@[simp, grind =] theorem genStirling_zero_succ (α β r : A) (k : ℕ) :
    genStirling α β r 0 (k + 1) = 0 := by
  rw [genStirling_def]

@[simp, grind =] theorem genStirling_succ_zero (α β r : A) (n : ℕ) :
    genStirling α β r (n + 1) 0 = (r - (n : A) * α) * genStirling α β r n 0 := by
  rw [genStirling_def]

@[simp, grind =] theorem genStirling_succ_succ (α β r : A) (n k : ℕ) :
    genStirling α β r (n + 1) (k + 1) =
      genStirling α β r n k +
        (((k + 1 : ℕ) : A) * β - (n : A) * α + r) * genStirling α β r n (k + 1) := by
  rw [genStirling_def]

/-- Upper-triangular vanishing: $S(n, k; \alpha, \beta, r) = 0$ whenever $n < k$. -/
theorem genStirling_eq_zero_of_lt (α β r : A) {n k : ℕ} (h : n < k) :
    genStirling α β r n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact absurd h (Nat.not_lt_zero 0)
    | succ k => simp
  | succ n ih =>
    cases k with
    | zero => exact absurd h (Nat.not_lt_zero _)
    | succ k =>
      have h1 : n < k := Nat.succ_lt_succ_iff.mp h
      have h2 : n < k + 1 := Nat.lt_succ_of_lt h1
      rw [genStirling_succ_succ, ih h1, ih h2, mul_zero, add_zero]

/-- Diagonal evaluation $S(n, n; \alpha, \beta, r) = 1$. -/
@[simp, grind =] theorem genStirling_self (α β r : A) (n : ℕ) :
    genStirling α β r n n = 1 := by
  induction n with
  | zero => exact genStirling_zero_zero α β r
  | succ n ih =>
    rw [genStirling_succ_succ, ih, genStirling_eq_zero_of_lt α β r (Nat.lt_succ_self n),
      mul_zero, add_zero]

/-- Ring homomorphisms preserve Hsu--Shiue generalized Stirling numbers. -/
theorem RingHom.map_genStirling {B : Type*} [CommRing B] (f : A →+* B) (α β r : A) (n k : ℕ) :
    f (genStirling α β r n k) = genStirling (f α) (f β) (f r) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero =>
      simp only [genStirling_succ_zero, map_mul, map_sub, map_natCast, ih 0]
    | succ k =>
      simp only [genStirling_succ_succ, map_add, map_mul, map_sub, map_natCast, ih k, ih (k + 1)]

/-- Zero-column evaluation $S(n, 0; \alpha, \beta, r) = (r)_{n, \alpha}$. -/
@[simp, grind =] theorem genStirling_zero_right (α β r : A) (n : ℕ) :
    genStirling α β r n 0 = degenerateDescFactorial α r n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [genStirling_succ_zero, ih, degenerateDescFactorial_succ, mul_comm]

/-- Unified recurrence:
$S(n+1, k; \alpha, \beta, r) = S(n, k-1; \alpha, \beta, r) + (k\beta - n\alpha + r)
S(n, k; \alpha, \beta, r)$ for $k \ge 1$ (and with $0$ for the first term when $k = 0$). -/
theorem genStirling_recurrence (α β r : A) (n k : ℕ) :
    genStirling α β r (n + 1) k =
      (if k = 0 then 0 else genStirling α β r n (k - 1)) +
        ((k : A) * β - (n : A) * α + r) * genStirling α β r n k := by
  cases k with
  | zero =>
    simp only [↓reduceIte, zero_add, genStirling_succ_zero]
    ring
  | succ k =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      genStirling_succ_succ]

/-- Binomial / divided-difference identity:
$\beta^k k!\, S(n, k; \alpha, \beta, r) = \sum_{j=0}^k (-1)^{k-j} \binom{k}{j}
(j\beta + r)_{n, \alpha}$ over any commutative ring $A$. -/
theorem pow_mul_factorial_mul_genStirling (α β r : A) (n k : ℕ) :
    β ^ k * (k.factorial : A) * genStirling α β r n k =
      ∑ j ∈ Finset.range (k + 1),
        (-1 : A) ^ (k - j) * (k.choose j : A) *
          degenerateDescFactorial α ((j : A) * β + r) n := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      rw [genStirling_zero_succ, mul_zero]
      have h0 : (0 : A) = (1 + (-1 : A)) ^ (k + 1) := by ring
      rw [h0, add_pow]
      symm
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [one_pow, one_mul, degenerateDescFactorial_zero, mul_one]
  | succ n ih =>
    cases k with
    | zero => simp [degenerateDescFactorial_succ, mul_comm]
    | succ k =>
      rw [genStirling_succ_succ, mul_add]
      have hterm1 :
          β ^ (k + 1) * ((k + 1).factorial : A) * genStirling α β r n k =
            β * ((k + 1 : ℕ) : A) *
              (β ^ k * (k.factorial : A) * genStirling α β r n k) := by
        rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]; ring
      rw [hterm1, ih k]
      have hlhs :
          β * ((k + 1 : ℕ) : A) *
              (∑ j ∈ Finset.range (k + 1),
                (-1 : A) ^ (k - j) * (k.choose j : A) *
                  degenerateDescFactorial α ((j : A) * β + r) n) +
            β ^ (k + 1) * ((k + 1).factorial : A) *
              ((((k + 1 : ℕ) : A) * β - (n : A) * α + r) *
                genStirling α β r n (k + 1)) =
            β * ((k + 1 : ℕ) : A) *
              (∑ j ∈ Finset.range (k + 1),
                (-1 : A) ^ (k - j) * (k.choose j : A) *
                  degenerateDescFactorial α ((j : A) * β + r) n) +
            (((k + 1 : ℕ) : A) * β - (n : A) * α + r) *
              ∑ j ∈ Finset.range (k + 2),
                (-1 : A) ^ (k + 1 - j) * ((k + 1).choose j : A) *
                  degenerateDescFactorial α ((j : A) * β + r) n := by
        rw [← ih (k + 1)]; ring
      rw [hlhs]
      have hshift :
          β * ((k + 1 : ℕ) : A) *
              (∑ j ∈ Finset.range (k + 1),
                (-1 : A) ^ (k - j) * (k.choose j : A) *
                  degenerateDescFactorial α ((j : A) * β + r) n) =
            ∑ j ∈ Finset.range (k + 2),
              (-1 : A) ^ (k + 1 - j) * ((k + 1).choose j : A) *
                ((((k + 1 : ℕ) : A) - (j : A)) * (-β)) *
                  degenerateDescFactorial α ((j : A) * β + r) n := by
        conv_rhs =>
          rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, Nat.sub_self]
          simp only [sub_self, zero_mul, mul_zero, add_zero]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have h1 : k + 1 - j = (k - j) + 1 := by omega
        have hch : (((k + 1).choose j : ℕ) : A) * (((k : A) + 1) - (j : A)) =
            ((k + 1 : ℕ) : A) * (k.choose j : A) := by
          have hnat : (k + 1).choose j * (k + 1 - j) = (k + 1) * k.choose j := by
            have h1fac : (k + 1 - j).factorial = (k + 1 - j) * (k - j).factorial := by
              rw [show k + 1 - j = (k - j) + 1 by omega, Nat.factorial_succ]
            have hc1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_succ_of_le hjk)
            have hc2 := Nat.choose_mul_factorial_mul_factorial hjk
            rw [h1fac, Nat.factorial_succ k] at hc1
            have hpos : 0 < j.factorial * (k - j).factorial :=
              Nat.mul_pos (Nat.factorial_pos j) (Nat.factorial_pos (k - j))
            exact Nat.eq_of_mul_eq_mul_right hpos (by nlinarith [hc1, hc2])
          have hsub : ((k + 1 - j : ℕ) : A) = ((k : A) + 1) - (j : A) := by
            rw [Nat.cast_sub (Nat.le_succ_of_le hjk)]; push_cast; rfl
          rw [← hsub, ← Nat.cast_mul, hnat, Nat.cast_mul]
        rw [h1, pow_succ]
        push_cast at hch ⊢
        linear_combination
          (-β) * (-1 : A) ^ (k - j) * degenerateDescFactorial α ((j : A) * β + r) n * hch
      rw [hshift, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [degenerateDescFactorial_succ]
      ring

end GenStirlingRing

/-! ### Specializations from Table 1 (`Dowling.tex:138-148`) -/

section SpecialCases

variable {A : Type*} [CommRing A]

/-- Classical Stirling numbers of the second kind: $S(n, k; 0, 1, 0) = S(n, k)$. -/
theorem genStirling_zero_one_zero (n k : ℕ) :
    genStirling (0 : A) 1 0 n k = (Nat.stirlingSecond n k : A) := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [genStirling_succ_succ, ih k, ih (k + 1), Nat.stirlingSecond_succ_succ]
      push_cast; ring

/-- Binomial coefficients: $S(n, k; 0, 0, 1) = \binom{n}{k}$. -/
theorem genStirling_zero_zero_one (n k : ℕ) :
    genStirling (0 : A) 0 1 n k = (n.choose k : A) := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [genStirling_succ_succ, ih k, ih (k + 1), Nat.choose_succ_succ]
      push_cast; ring

/-- Translated $r$-Whitney recurrence:
$S(n+1, k+1; -\alpha, 0, 0) = S(n, k; -\alpha, 0, 0) + n\alpha\, S(n, k+1; -\alpha, 0, 0)$. -/
theorem genStirling_translatedWhitney_rec (α : A) (n k : ℕ) :
    genStirling (-α) 0 0 (n + 1) (k + 1) =
      genStirling (-α) 0 0 n k + (n : A) * α * genStirling (-α) 0 0 n (k + 1) := by
  rw [genStirling_succ_succ]; ring

/-- Broder $r$-Stirling recurrence for $S(n, k; 0, 1, r)$:
$S(n+1, k+1; 0, 1, r) = S(n, k; 0, 1, r) + (k + 1 + r)\, S(n, k+1; 0, 1, r)$. -/
theorem genStirling_rStirling_rec (r : A) (n k : ℕ) :
    genStirling 0 1 r (n + 1) (k + 1) =
      genStirling 0 1 r n k + (((k + 1 : ℕ) : A) + r) * genStirling 0 1 r n (k + 1) := by
  rw [genStirling_succ_succ]; ring

/-- $r$-Whitney numbers of the second kind $W_{m, r}(n, k) = S(n, k; 0, m, r)$ satisfy
$W_{m, r}(n+1, k+1) = W_{m, r}(n, k) + ((k+1)m + r)\, W_{m, r}(n, k+1)$. -/
theorem genStirling_rWhitney_rec (m r : A) (n k : ℕ) :
    genStirling 0 m r (n + 1) (k + 1) =
      genStirling 0 m r n k + (((k + 1 : ℕ) : A) * m + r) * genStirling 0 m r n (k + 1) := by
  rw [genStirling_succ_succ]; ring

/-- Howard degenerate weighted Stirling recurrence for $S(n, k; \alpha, 1, r)$:
$S(n+1, k+1; \alpha, 1, r) = S(n, k; \alpha, 1, r) +
(k + 1 - n\alpha + r)\, S(n, k+1; \alpha, 1, r)$. -/
theorem genStirling_howardWeighted_rec (α r : A) (n k : ℕ) :
    genStirling α 1 r (n + 1) (k + 1) =
      genStirling α 1 r n k +
        (((k + 1 : ℕ) : A) - (n : A) * α + r) * genStirling α 1 r n (k + 1) := by
  rw [genStirling_succ_succ]; ring

/-- Carlitz degenerate Stirling recurrence for $S(n, k; \alpha, 1, 0)$:
$S(n+1, k+1; \alpha, 1, 0) = S(n, k; \alpha, 1, 0) +
(k + 1 - n\alpha)\, S(n, k+1; \alpha, 1, 0)$. -/
theorem genStirling_carlitzDegenerate_rec (α : A) (n k : ℕ) :
    genStirling α 1 0 (n + 1) (k + 1) =
      genStirling α 1 0 n k + (((k + 1 : ℕ) : A) - (n : A) * α) * genStirling α 1 0 n (k + 1) := by
  rw [genStirling_succ_succ]; ring

/-- Benoumhani Whitney numbers of Dowling lattices $W_\beta(n, k) = S(n, k; 0, \beta, 1)$:
$S(n+1, k+1; 0, \beta, 1) = S(n, k; 0, \beta, 1) +
((k + 1)\beta + 1)\, S(n, k+1; 0, \beta, 1)$. -/
theorem genStirling_whitney_rec (β : A) (n k : ℕ) :
    genStirling 0 β 1 (n + 1) (k + 1) =
      genStirling 0 β 1 n k + (((k + 1 : ℕ) : A) * β + 1) * genStirling 0 β 1 n (k + 1) := by
  rw [genStirling_succ_succ]; ring

/-- Counterexamples for the signed parameter tuples printed in Table 1 (`Dowling.tex:141,144,146`):
1. $S(1, 0; 1, 1, -1) = -1 \ne 1 = S(1, 0; 1, 1, 1)$ (printed $(\alpha, 1, -r)$ vs Howard
   degenerate weighted Stirling $(\alpha, 1, r)$ at $(n, k, \alpha, r) = (1, 0, 1, 1)$).
2. $S(2, 1; 0, -1, 1) = 1 \ne 3 = S(2, 1; 0, 1, 1)$ (printed $(0, -1, r)$ vs Broder $r$-Stirling
   $(0, 1, r)$ at $(n, k, r) = (2, 1, 1)$).
3. $S(1, 0; 0, 1, -1) = -1 < 0$ whereas $S(1, 0; 0, 1, 1) = 1$ (printed $(0, \beta, -r)$ vs
   Mező $r$-Whitney $(0, \beta, r)$ at $(n, k, \beta, r) = (1, 0, 1, 1)$). -/
theorem genStirling_table1_erratum_counterexample :
    (genStirling (1 : ℤ) 1 (-1) 1 0 = -1 ∧ genStirling (1 : ℤ) 1 1 1 0 = 1 ∧
      genStirling (1 : ℤ) 1 (-1) 1 0 ≠ genStirling (1 : ℤ) 1 1 1 0) ∧
    (genStirling (0 : ℤ) (-1) 1 2 1 = 1 ∧ genStirling (0 : ℤ) 1 1 2 1 = 3 ∧
      genStirling (0 : ℤ) (-1) 1 2 1 ≠ genStirling (0 : ℤ) 1 1 2 1) ∧
    (genStirling (0 : ℤ) 1 (-1) 1 0 = -1 ∧ genStirling (0 : ℤ) 1 1 1 0 = 1 ∧
      genStirling (0 : ℤ) 1 (-1) 1 0 ≠ genStirling (0 : ℤ) 1 1 1 0) := by
  simp [genStirling_succ_succ, genStirling_succ_zero]

end SpecialCases

/-! ### Formal Exponential Generating Functions -/

section PowerSeriesEGF

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The formal power series $(e_\alpha^\beta(X) - 1)/\beta = \sum_{n=1}^\infty
\frac{(\beta - \alpha)_{n-1, \alpha}}{n!} X^n \in R\llbracket X \rrbracket$, defined without
dividing by $\beta$ or $\alpha$. -/
def degExpSubOneDiv (α β : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    match n with
    | 0 => 0
    | m + 1 => ((m + 1).factorial : ℚ)⁻¹ • degenerateDescFactorial α (β - α) m

/-- Unfolding identity for `degExpSubOneDiv`. -/
theorem degExpSubOneDiv_def (α β : R) :
    degExpSubOneDiv α β =
      PowerSeries.mk fun n ↦
        match n with
        | 0 => 0
        | m + 1 => ((m + 1).factorial : ℚ)⁻¹ • degenerateDescFactorial α (β - α) m := by
  rfl

@[simp, grind =] theorem coeff_degExpSubOneDiv_zero (α β : R) :
    coeff 0 (degExpSubOneDiv α β) = 0 := by
  simp [degExpSubOneDiv_def]

@[simp, grind =] theorem coeff_degExpSubOneDiv_succ (α β : R) (m : ℕ) :
    coeff (m + 1) (degExpSubOneDiv α β) =
      ((m + 1).factorial : ℚ)⁻¹ • degenerateDescFactorial α (β - α) m := by
  simp [degExpSubOneDiv_def]

@[simp] theorem constantCoeff_degExpSubOneDiv (α β : R) :
    constantCoeff (degExpSubOneDiv α β) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_degExpSubOneDiv_zero]

/-- `C β * degExpSubOneDiv α β = PowerSeries.degExp α β - 1` for all `α, β : R`. -/
theorem C_mul_degExpSubOneDiv (α β : R) :
    C β * degExpSubOneDiv α β = PowerSeries.degExp α β - 1 := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp only [coeff_C_mul, coeff_degExpSubOneDiv_succ, map_sub, coeff_degExp,
      coeff_one, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, sub_zero]
    rw [Algebra.smul_def, Algebra.smul_def]
    have hfac : β * degenerateDescFactorial α (β - α) n = degenerateDescFactorial α β (n + 1) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [degenerateDescFactorial_succ α (β - α) n,
          degenerateDescFactorial_succ α β (n + 1), ← mul_assoc, ih]
        congr 1
        push_cast; ring
    linear_combination algebraMap ℚ R ((n + 1).factorial : ℚ)⁻¹ * hfac

/-- Specialization at $\alpha = 0, \beta = 1$: `degExpSubOneDiv 0 1 = exp R - 1`. -/
@[simp] theorem degExpSubOneDiv_zero_one :
    degExpSubOneDiv (0 : R) 1 = PowerSeries.exp R - 1 := by
  simpa using C_mul_degExpSubOneDiv (0 : R) 1

/-- Ring homomorphisms commute with `degExpSubOneDiv`. -/
@[simp] theorem map_degExpSubOneDiv {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (α β : R) :
    map f (degExpSubOneDiv α β) = degExpSubOneDiv (f α) (f β) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp [Algebra.smul_def, RingHom.map_rat_algebraMap, RingHom.map_degenerateDescFactorial]

private lemma cast_succ_mul_inv_factorial (n : ℕ) :
    ((n + 1 : ℕ) : R) * algebraMap ℚ R ((n + 1).factorial : ℚ)⁻¹ =
      algebraMap ℚ R (n.factorial : ℚ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ R), ← map_mul]
  congr 1
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [Nat.factorial_succ]
  push_cast
  field_simp

private lemma inv_factorial_mul_inv_factorial_eq_rat {n j : ℕ} (hj : j ≤ n) :
    (j.factorial : ℚ)⁻¹ * ((n - j).factorial : ℚ)⁻¹ =
      (n.factorial : ℚ)⁻¹ * (n.choose j : ℚ) := by
  have hch : (n.choose j : ℚ) * (j.factorial : ℚ) * ((n - j).factorial : ℚ) =
      (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  have hj0 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hnj0 : ((n - j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hj0, hnj0, hn0]; linarith

/-- Formal ODE `(1 + C α * X) * d⁄dX (degExp α r) = C r * degExp α r`. -/
theorem one_add_C_mul_X_mul_derivative_degExp (α r : R) :
    (1 + C α * X) * d⁄dX (PowerSeries.degExp α r) = C r * PowerSeries.degExp α r := by
  ext n
  rw [add_mul, one_mul, mul_assoc]
  cases n with
  | zero =>
    simp only [map_add, coeff_C_mul, coeff_zero_X_mul, mul_zero, add_zero, coeff_derivative,
      zero_add, Nat.cast_one, mul_one, coeff_degExp, Nat.factorial_one, Algebra.smul_def,
      Nat.factorial_zero, Nat.cast_zero, inv_one, map_one, one_mul, degenerateDescFactorial_one,
      degenerateDescFactorial_zero]
  | succ n =>
    simp only [map_add, coeff_C_mul, coeff_succ_X_mul, coeff_derivative, coeff_degExp,
      Algebra.smul_def]
    have h1 := cast_succ_mul_inv_factorial (R := R) (n + 1)
    rw [degenerateDescFactorial_succ α r (n + 1)]
    push_cast at h1 ⊢
    linear_combination
      (r - ((n : R) + 1) * α) * degenerateDescFactorial α r (n + 1) * h1

/-- Formal derivative identity `d⁄dX (degExpSubOneDiv α β) = degExp α (β - α)`. -/
theorem derivative_degExpSubOneDiv (α β : R) :
    d⁄dX (degExpSubOneDiv α β) = PowerSeries.degExp α (β - α) := by
  ext n
  rw [coeff_derivative, coeff_degExpSubOneDiv_succ, coeff_degExp, Algebra.smul_def,
    Algebra.smul_def]
  have h := cast_succ_mul_inv_factorial (R := R) n
  push_cast at h ⊢
  linear_combination degenerateDescFactorial α (β - α) n * h

/-- Formal ODE `(1 + C α * X) * d⁄dX (degExpSubOneDiv α β) = degExp α β`. -/
theorem one_add_C_mul_X_mul_derivative_degExpSubOneDiv (α β : R) :
    (1 + C α * X) * d⁄dX (degExpSubOneDiv α β) = PowerSeries.degExp α β := by
  rw [derivative_degExpSubOneDiv]
  have h1 : (1 + C α * X) * PowerSeries.degExp α (β - α) = C β * degExpSubOneDiv α β + 1 := by
    ext n
    rw [add_mul, one_mul, mul_assoc]
    cases n with
    | zero =>
      simp only [map_add, coeff_C_mul, coeff_zero_X_mul, mul_zero, add_zero, coeff_degExp,
        Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, degenerateDescFactorial_zero,
        coeff_degExpSubOneDiv_zero, coeff_one, ↓reduceIte, zero_add]
    | succ n =>
      simp only [map_add, coeff_C_mul, coeff_succ_X_mul, coeff_degExp,
        coeff_degExpSubOneDiv_succ, coeff_one, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte, add_zero, Algebra.smul_def]
      have hfac := cast_succ_mul_inv_factorial (R := R) n
      rw [degenerateDescFactorial_succ α (β - α) n]
      push_cast at hfac ⊢
      linear_combination -(α * degenerateDescFactorial α (β - α) n) * hfac
  rw [h1, C_mul_degExpSubOneDiv, sub_add_cancel]

/-- Reciprocal identity `(1 + C α * X) * degExp α (-α) = 1` in $R\llbracket X \rrbracket$. -/
theorem one_add_C_mul_X_mul_degExp_neg (α : R) :
    (1 + C α * X) * PowerSeries.degExp α (-α) = 1 := by
  ext n
  rw [add_mul, one_mul, mul_assoc]
  cases n with
  | zero => simp
  | succ n =>
    simp only [map_add, coeff_C_mul, coeff_succ_X_mul, coeff_degExp, coeff_one,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Algebra.smul_def]
    have hfac := cast_succ_mul_inv_factorial (R := R) n
    rw [degenerateDescFactorial_succ α (-α) n]
    push_cast at hfac ⊢
    linear_combination -(α * degenerateDescFactorial α (-α) n) * hfac

/-- Formal exponential generating function of $S(n, k; \alpha, \beta, r)$:
$\sum_{n=0}^{\infty} S(n, k; \alpha, \beta, r) \frac{X^n}{n!} \in R\llbracket X \rrbracket$. -/
def genStirlingEGF (α β r : R) (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • genStirling α β r n k

/-- Unfolding identity for `genStirlingEGF`. -/
theorem genStirlingEGF_def (α β r : R) (k : ℕ) :
    genStirlingEGF α β r k =
      PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • genStirling α β r n k := by
  rfl

@[simp, grind =] theorem coeff_genStirlingEGF (α β r : R) (k n : ℕ) :
    coeff n (genStirlingEGF α β r k) = (n.factorial : ℚ)⁻¹ • genStirling α β r n k := by
  simp [genStirlingEGF_def]

/-- Equation (4) (`Dowling.tex:126`):
$\sum_{n=0}^\infty S(n, k; \alpha, \beta, r) \frac{X^n}{n!} =
\frac{1}{k!} e_\alpha^r(X) \left(\frac{e_\alpha^\beta(X)-1}{\beta}\right)^k$
in $R\llbracket X \rrbracket$ over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem genStirlingEGF_eq (α β r : R) (k : ℕ) :
    genStirlingEGF α β r k =
      (k.factorial : ℚ)⁻¹ • (PowerSeries.degExp α r * degExpSubOneDiv α β ^ k) := by
  let F : ℕ → R⟦X⟧ := fun j ↦
    (j.factorial : ℚ)⁻¹ • (PowerSeries.degExp α r * degExpSubOneDiv α β ^ j)
  have hF0 : F 0 = PowerSeries.degExp α r := by simp [F]
  have hF_deriv0 : (1 + C α * X) * d⁄dX (F 0) = C r * F 0 := by
    rw [hF0]; exact one_add_C_mul_X_mul_derivative_degExp α r
  have hF_deriv_succ : ∀ j : ℕ,
      (1 + C α * X) * d⁄dX (F (j + 1)) =
        C (r + ((j + 1 : ℕ) : R) * β) * F (j + 1) + F j := fun j ↦ by
    have hsmul : ∀ (q : ℚ) (g : R⟦X⟧), q • g = C (algebraMap ℚ R q) * g := fun q g ↦ by
      ext m; simp [Algebra.smul_def]
    dsimp only [F]
    rw [hsmul, hsmul, Derivation.leibniz, derivative_C, smul_zero, add_zero, smul_eq_mul,
      Derivation.leibniz, derivative_pow, Nat.add_sub_cancel]
    simp only [smul_eq_mul]
    have hc := cast_succ_mul_inv_factorial (R := R) j
    have he := one_add_C_mul_X_mul_derivative_degExp α r
    have hd := one_add_C_mul_X_mul_derivative_degExpSubOneDiv α β
    have hd' : (1 + C α * X) * d⁄dX (degExpSubOneDiv α β) = C β * degExpSubOneDiv α β + 1 := by
      rw [hd, C_mul_degExpSubOneDiv, sub_add_cancel]
    calc (1 + C α * X) * (C (algebraMap ℚ R ((j + 1).factorial : ℚ)⁻¹) *
            (PowerSeries.degExp α r *
                (((j + 1 : ℕ) : R⟦X⟧) * degExpSubOneDiv α β ^ j * d⁄dX (degExpSubOneDiv α β)) +
              degExpSubOneDiv α β ^ (j + 1) * d⁄dX (PowerSeries.degExp α r)))
        = C (algebraMap ℚ R ((j + 1).factorial : ℚ)⁻¹) *
            (PowerSeries.degExp α r * ((j + 1 : ℕ) : R⟦X⟧) * degExpSubOneDiv α β ^ j *
                ((1 + C α * X) * d⁄dX (degExpSubOneDiv α β)) +
              degExpSubOneDiv α β ^ (j + 1) * ((1 + C α * X) * d⁄dX (PowerSeries.degExp α r))) := by
            ring
      _ = C (algebraMap ℚ R ((j + 1).factorial : ℚ)⁻¹) *
            (PowerSeries.degExp α r * ((j + 1 : ℕ) : R⟦X⟧) * degExpSubOneDiv α β ^ j *
                (C β * degExpSubOneDiv α β + 1) +
              degExpSubOneDiv α β ^ (j + 1) * (C r * PowerSeries.degExp α r)) := by
            rw [hd', he]
      _ = (C r + C ((j + 1 : ℕ) : R) * C β) *
            (C (algebraMap ℚ R ((j + 1).factorial : ℚ)⁻¹) *
              (PowerSeries.degExp α r * (degExpSubOneDiv α β ^ j * degExpSubOneDiv α β))) +
          C ((algebraMap ℚ R ((j + 1).factorial : ℚ)⁻¹) * ((j + 1 : ℕ) : R)) *
            (PowerSeries.degExp α r * degExpSubOneDiv α β ^ j) := by
            simp only [map_natCast, map_mul]
            ring
      _ = C (r + ((j + 1 : ℕ) : R) * β) *
            (C (algebraMap ℚ R ((j + 1).factorial : ℚ)⁻¹) *
              (PowerSeries.degExp α r * degExpSubOneDiv α β ^ (j + 1))) +
          C (algebraMap ℚ R (j.factorial : ℚ)⁻¹) *
            (PowerSeries.degExp α r * degExpSubOneDiv α β ^ j) := by
            rw [mul_comm (algebraMap ℚ R ((j + 1).factorial : ℚ)⁻¹), hc, ← pow_succ, map_add,
              map_mul]
  have hcoeff : ∀ n j : ℕ, (n.factorial : R) * coeff n (F j) = genStirling α β r n j := by
    intro n
    induction n with
    | zero =>
      intro j
      cases j with
      | zero => simp [hF0]
      | succ j =>
        simp only [Nat.factorial_zero, Nat.cast_one, F, coeff_smul,
          coeff_zero_eq_constantCoeff, map_mul, map_pow, constantCoeff_degExpSubOneDiv,
          zero_pow (Nat.succ_ne_zero j), mul_zero, smul_zero, genStirling_zero_succ]
    | succ n ihn =>
      intro j
      have hfac_cancel : ((n + 1 : ℕ) : R) * (n.factorial : R) = ((n + 1).factorial : R) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hlhs_coeff : ∀ g : R⟦X⟧,
          coeff n ((1 + C α * X) * d⁄dX g) =
            ((n + 1 : ℕ) : R) * coeff (n + 1) g + (n : R) * α * coeff n g := fun g ↦ by
        rw [add_mul, one_mul, mul_assoc]
        cases n with
        | zero =>
          simp only [map_add, coeff_C_mul, coeff_zero_X_mul, mul_zero, add_zero, coeff_derivative,
            zero_add, Nat.cast_one, Nat.cast_zero, zero_mul]
          ring
        | succ m =>
          simp only [map_add, coeff_C_mul, coeff_succ_X_mul, coeff_derivative]
          push_cast; ring
      cases j with
      | zero =>
        have hcn := congrArg (coeff n) hF_deriv0
        rw [hlhs_coeff, coeff_C_mul] at hcn
        rw [← hfac_cancel, mul_assoc, genStirling_succ_zero, ← ihn 0]
        linear_combination (n.factorial : R) * hcn
      | succ j =>
        have hcn := congrArg (coeff n) (hF_deriv_succ j)
        rw [hlhs_coeff, map_add, coeff_C_mul] at hcn
        rw [← hfac_cancel, mul_assoc, genStirling_succ_succ, ← ihn j, ← ihn (j + 1)]
        linear_combination (n.factorial : R) * hcn
  ext n
  rw [coeff_genStirlingEGF, Algebra.smul_def, ← hcoeff n k]
  have hcancel : algebraMap ℚ R (n.factorial : ℚ)⁻¹ * (n.factorial : R) = 1 := by
    rw [← map_natCast (algebraMap ℚ R) n.factorial, ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one]
  calc algebraMap ℚ R (n.factorial : ℚ)⁻¹ * ((n.factorial : R) * coeff n (F k))
      = (algebraMap ℚ R (n.factorial : ℚ)⁻¹ * (n.factorial : R)) * coeff n (F k) := by ring
    _ = coeff n (F k) := by rw [hcancel, one_mul]

private lemma mul_genStirling_eq_sum_algebra (α m r : R) (n k : ℕ) :
    ((k + 1 : ℕ) : R) * genStirling α m r n (k + 1) =
      ∑ j ∈ Finset.Ico k n,
        (n.choose j : R) * degenerateDescFactorial α (m - α) (n - j - 1) *
          genStirling α m r j k := by
  have hsmul : ∀ (q : ℚ) (g : R⟦X⟧), q • g = C (algebraMap ℚ R q) * g := fun q g ↦ by
    ext d; simp [Algebra.smul_def]
  have hEGF : C ((k + 1 : ℕ) : R) * genStirlingEGF α m r (k + 1) =
      genStirlingEGF α m r k * degExpSubOneDiv α m := by
    rw [genStirlingEGF_eq, genStirlingEGF_eq, hsmul, hsmul, ← mul_assoc, ← map_mul,
      cast_succ_mul_inv_factorial, pow_succ]
    ring
  have hcn := congrArg (coeff n) hEGF
  rw [coeff_C_mul, coeff_genStirlingEGF, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ] at hcn
  dsimp only at hcn
  rw [Nat.sub_self, coeff_degExpSubOneDiv_zero, mul_zero, add_zero] at hcn
  have hcancel : (n.factorial : R) * algebraMap ℚ R (n.factorial : ℚ)⁻¹ = 1 := by
    rw [← map_natCast (algebraMap ℚ R) n.factorial, ← map_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one]
  have hlhs : ((k + 1 : ℕ) : R) * genStirling α m r n (k + 1) =
      (n.factorial : R) *
        (((k + 1 : ℕ) : R) * ((n.factorial : ℚ)⁻¹ • genStirling α m r n (k + 1))) := by
    rw [Algebra.smul_def]
    linear_combination -((k + 1 : ℕ) : R) * genStirling α m r n (k + 1) * hcancel
  have hrange :
      ∑ j ∈ Finset.range n,
          (n.factorial : R) * (coeff j (genStirlingEGF α m r k) *
            coeff (n - j) (degExpSubOneDiv α m)) =
        ∑ j ∈ Finset.range n,
          (n.choose j : R) * degenerateDescFactorial α (m - α) (n - j - 1) *
            genStirling α m r j k := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j < n := Finset.mem_range.mp hj
    have hsub : n - j = (n - j - 1) + 1 := by omega
    rw [coeff_genStirlingEGF, hsub, coeff_degExpSubOneDiv_succ, Algebra.smul_def, Algebra.smul_def]
    have hfac : (n.factorial : R) * (algebraMap ℚ R (j.factorial : ℚ)⁻¹ *
        algebraMap ℚ R ((n - j - 1 + 1).factorial : ℚ)⁻¹) = (n.choose j : R) := by
      rw [← hsub, ← map_mul, inv_factorial_mul_inv_factorial_eq_rat (le_of_lt hjn), map_mul,
        map_natCast, ← mul_assoc, hcancel, one_mul]
    rw [← hsub] at hfac ⊢
    linear_combination
      genStirling α m r j k * degenerateDescFactorial α (m - α) (n - j - 1) * hfac
  rw [hlhs, hcn, Finset.mul_sum, hrange]
  rcases le_or_gt k n with hkn | hnk
  · rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le k) hkn,
      Finset.sum_eq_zero (fun j hj ↦ by
        rw [genStirling_eq_zero_of_lt α m r (Finset.mem_Ico.mp hj).2, mul_zero]),
      zero_add]
  · rw [Finset.Ico_eq_empty_of_le (le_of_lt hnk), Finset.sum_empty]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [genStirling_eq_zero_of_lt α m r (lt_trans (Finset.mem_range.mp hj) hnk), mul_zero]

end PowerSeriesEGF

/-- Bényi--Nkonkobe--Shattuck identity (`\label{UnfairD2}`, `Dowling.tex:319`):
$k S(n, k; \alpha, m, r) = \sum_{j = k - 1}^{n - 1} \binom{n}{j} (m - \alpha)_{n - j - 1, \alpha}
S(j, k - 1; \alpha, m, r)$ for $k \ge 1$ over any commutative ring $A$. -/
theorem mul_genStirling_eq_sum {A : Type*} [CommRing A] (α m r : A) (n k : ℕ) (hk : 1 ≤ k) :
    (k : A) * genStirling α m r n k =
      ∑ j ∈ Finset.Ico (k - 1) n,
        (n.choose j : A) * degenerateDescFactorial α (m - α) (n - j - 1) *
          genStirling α m r j (k - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  let ι : MvPolynomial (Fin 3) ℤ →+* MvPolynomial (Fin 3) ℚ := MvPolynomial.map (Int.castRingHom ℚ)
  have hinj : Function.Injective ι := MvPolynomial.map_injective _ Int.cast_injective
  let x₀ : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 0
  let x₁ : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 1
  let x₂ : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 2
  have hQ := mul_genStirling_eq_sum_algebra (ι x₀) (ι x₁) (ι x₂) n k
  have hZ :
      ((k + 1 : ℕ) : MvPolynomial (Fin 3) ℤ) * genStirling x₀ x₁ x₂ n (k + 1) =
        ∑ j ∈ Finset.Ico k n,
          (n.choose j : MvPolynomial (Fin 3) ℤ) *
            degenerateDescFactorial x₀ (x₁ - x₀) (n - j - 1) *
            genStirling x₀ x₁ x₂ j k := by
    apply hinj
    simpa only [map_mul, map_sum, map_sub, map_natCast, RingHom.map_genStirling,
      RingHom.map_degenerateDescFactorial] using hQ
  let φ : MvPolynomial (Fin 3) ℤ →+* A := MvPolynomial.eval₂Hom (Int.castRingHom A) ![α, m, r]
  have hφ := congrArg φ hZ
  have h0 : φ x₀ = α := MvPolynomial.eval₂Hom_X' _ _ 0
  have h1 : φ x₁ = m := MvPolynomial.eval₂Hom_X' _ _ 1
  have h2 : φ x₂ = r := MvPolynomial.eval₂Hom_X' _ _ 2
  simpa only [map_mul, map_sum, map_sub, map_natCast, RingHom.map_genStirling,
    RingHom.map_degenerateDescFactorial, h0, h1, h2] using hφ

end Papers.arxiv_2510_20684
