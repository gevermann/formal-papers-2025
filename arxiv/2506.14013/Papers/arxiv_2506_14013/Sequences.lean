module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Andrej Dujella and László Szalay, "Four squares from three numbers", arXiv:2506.14013
   (2025-06-16), https://arxiv.org/abs/2506.14013. Original paper copyright (c) 2025 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5 of CC BY 4.0; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Algebra.LinearRecurrence.Lucas
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Sided Linear Recurrence Sequences $A_n$, $R_n$, and $P_n$ (`arXiv:2506.14013`)

This module formalizes the three two-sided integer recursive sequences $(A_n)_{n \in \mathbb{Z}}$,
$(R_n)_{n \in \mathbb{Z}}$, and $(P_n)_{n \in \mathbb{Z}}$ used in Section 2 of Andrej Dujella
and László Szalay, *Four squares from three numbers* (`arXiv:2506.14013`):

- $A_0 = 1$, $A_1 = 6$, $A_{n+1} = 4 A_n - A_{n-1}$ (`fourSqA`);
- $R_0 = 2$, $R_1 = 8$, $R_n = 4 R_{n-1} - R_{n-2} + 1$ (`fourSqR`);
- $P_0 = 0$, $P_1 = 1$, $P_n = 4 P_{n-1} - P_{n-2}$ (`fourSqP`).

We prove uniqueness for all three two-sided recurrences, bridge `fourSqP` on $\mathbb{N}$ to
`LinearRecurrence.lucasU 4 1`, establish the Binet formula
$P_n = \frac{1}{2\sqrt{3}}\bigl((2 + \sqrt{3})^n - (2 - \sqrt{3})^n\bigr)$ over $\mathbb{R}$
for all $n \in \mathbb{Z}$, express $A_n = x + 2y$ and $R_n = \frac{1}{2}(5x - 3y - 1)$ in terms
of $x = P_{n+1}$ and $y = P_n$, prove the Pell identity $x^2 - 4xy + y^2 = 1$ for all
$n \in \mathbb{Z}$, and record positivity and growth bounds for $P_n$ on $\mathbb{N}$.

## Main declarations

- `Papers.arxiv_2506_14013.fourSqP`, `fourSqP_zero`, `fourSqP_one`, `fourSqP_neg`,
  `fourSqP_succ`, `fourSqP_rec`, `eq_fourSqP_of_rec`: two-sided Pell-type sequence $P_n$.
- `Papers.arxiv_2506_14013.fourSqP_binet`, `fourSqP_hom`: Binet closed form over $\mathbb{R}$
  and quadratic identity $P_{n+1}^2 - 4 P_{n+1} P_n + P_n^2 = 1$ for all $n \in \mathbb{Z}$.
- `Papers.arxiv_2506_14013.fourSqP_natCast_nonneg`, `fourSqP_natCast_succ_pos`,
  `three_mul_fourSqP_lt_succ`, `strictMono_fourSqP_nat`: nonnegativity and growth on
  $\mathbb{N}$.
- `Papers.arxiv_2506_14013.fourSqA`, `fourSqA_zero`, `fourSqA_one`, `fourSqA_succ`,
  `eq_fourSqA_of_rec`, `fourSqA_eq_fourSqP`: two-sided sequence $A_n$ and representation
  $A_n = P_{n+1} + 2 P_n$.
- `Papers.arxiv_2506_14013.fourSqR`, `fourSqR_zero`, `fourSqR_one`, `fourSqR_rec`,
  `eq_fourSqR_of_rec`, `two_mul_fourSqR_eq_fourSqP`, `coe_fourSqR_eq_rat`: two-sided sequence
  $R_n$ and representation $R_n = \frac{1}{2}(5 P_{n+1} - 3 P_n - 1)$.

## Source correspondence

* `four-squares.tex`, Section 2:
  * Lines 132–136 ($A_n$ recurrence and values): `fourSqA`, `fourSqA_succ`,
    `eq_fourSqA_of_rec`, `fourSqA_values_pos`, `neg_fourSqA_values_neg`.
  * Lines 142–146 ($R_n$ recurrence and values): `fourSqR`, `fourSqR_rec`,
    `eq_fourSqR_of_rec`, `fourSqR_values_neg`.
  * Lines 148–161 (`\label{binet}`, $A_n = x + 2y$, $R_n = \frac{1}{2}(5x-3y-1)$):
    `fourSqP`, `fourSqP_binet`, `fourSqA_eq_fourSqP`,
    `two_mul_fourSqR_eq_fourSqP`, `coe_fourSqR_eq_rat`, `fourSqP_hom`.

## Formalization Notes

See `README.md#formalization-notes` for sign-index notes on lines 136 and 145 (`-A_{-n}` and
`R_{-n}` vs `-A_n` and `R_n` for $n \le -1$).
-/

@[expose] public section

namespace Papers.arxiv_2506_14013

/-! ### General two-sided second-order recurrence uniqueness -/

private theorem eq_of_twoSidedRec {c : ℤ} {f g : ℤ → ℤ}
    (hf : ∀ n : ℤ, f (n + 1) = 4 * f n - f (n - 1) + c)
    (hg : ∀ n : ℤ, g (n + 1) = 4 * g n - g (n - 1) + c)
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (n : ℤ) : f n = g n := by
  have hpos : ∀ k : ℕ, f k = g k := by
    intro k
    induction k using Nat.twoStepInduction with
    | zero => simpa using h0
    | one => simpa using h1
    | more k ih0 ih1 =>
      have hk1 : ((k + 2 : ℕ) : ℤ) = (k + 1 : ℕ) + 1 := by push_cast; ring
      have hk0 : ((k + 1 : ℕ) : ℤ) - 1 = k := by push_cast; ring
      rw [hk1, hf, hg, hk0, ih1, ih0]
  have hneg : ∀ k : ℕ, f (-k) = g (-k) := by
    intro k
    induction k using Nat.twoStepInduction with
    | zero => simpa using h0
    | one =>
      have hf0 := hf 0
      have hg0 := hg 0
      rw [zero_add, zero_sub] at hf0 hg0
      have hf1 : f 1 = g 1 := by simpa using h1
      have hf0' : f 0 = g 0 := by simpa using h0
      rw [show (-(1 : ℕ) : ℤ) = -1 by norm_num]
      linarith
    | more k ih0 ih1 =>
      have hk1 : -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) := by push_cast; ring
      have hk2 : -((k + 1 : ℕ) : ℤ) - 1 = -((k + 2 : ℕ) : ℤ) := by push_cast; ring
      have hf1 := hf (-((k + 1 : ℕ) : ℤ))
      have hg1 := hg (-((k + 1 : ℕ) : ℤ))
      rw [hk1, hk2] at hf1 hg1
      linarith
  cases n with
  | ofNat k => exact hpos k
  | negSucc k =>
    have hk : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := by omega
    rw [hk]
    exact hneg (k + 1)

/-! ### The Pell-type sequence $P_n$ -/

/-- Two-sided binary recursive sequence $P_n$ defined by $P_0 = 0$, $P_1 = 1$, and
$P_n = 4 P_{n-1} - P_{n-2}$ for all $n \in \mathbb{Z}$, realized on $\mathbb{N}$ via
`LinearRecurrence.lucasU 4 1` and extended to negative indices by $P_{-n} = -P_n$. -/
def fourSqP : ℤ → ℤ
  | .ofNat n => LinearRecurrence.lucasU (4 : ℤ) 1 n
  | .negSucc n => -LinearRecurrence.lucasU (4 : ℤ) 1 (n + 1)

/-- Explicit definition of `fourSqP`. -/
theorem fourSqP_def (n : ℤ) :
    fourSqP n = match n with
      | .ofNat k => LinearRecurrence.lucasU (4 : ℤ) 1 k
      | .negSucc k => -LinearRecurrence.lucasU (4 : ℤ) 1 (k + 1) := by
  cases n <;> rfl

/-- Initial value $P_0 = 0$. -/
@[simp, grind =]
theorem fourSqP_zero : fourSqP 0 = 0 := by rfl

/-- Initial value $P_1 = 1$. -/
@[simp, grind =]
theorem fourSqP_one : fourSqP 1 = 1 := by rfl

/-- Evaluation of `fourSqP` on nonnegative integers via `LinearRecurrence.lucasU 4 1`. -/
@[simp]
theorem fourSqP_natCast (n : ℕ) :
    fourSqP (n : ℤ) = LinearRecurrence.lucasU (4 : ℤ) 1 n := by rfl

/-- Antisymmetry $P_{-n} = -P_n$ for all $n \in \mathbb{Z}$. -/
@[simp]
theorem fourSqP_neg (n : ℤ) : fourSqP (-n) = -fourSqP n := by
  cases n with
  | ofNat k =>
    cases k with
    | zero => simp
    | succ m =>
      change fourSqP (-((m + 1 : ℕ) : ℤ)) = -fourSqP ((m + 1 : ℕ) : ℤ)
      rw [show -((m + 1 : ℕ) : ℤ) = Int.negSucc m by omega, fourSqP_def, fourSqP_natCast]
  | negSucc k =>
    rw [show -(Int.negSucc k) = ((k + 1 : ℕ) : ℤ) by omega, fourSqP_natCast, fourSqP_def]
    ring

/-- Forward recurrence $P_{n+1} = 4 P_n - P_{n-1}$ for all $n \in \mathbb{Z}$. -/
theorem fourSqP_succ (n : ℤ) : fourSqP (n + 1) = 4 * fourSqP n - fourSqP (n - 1) := by
  have hnat (k : ℕ) :
      fourSqP ((k + 2 : ℕ) : ℤ) = 4 * fourSqP ((k + 1 : ℕ) : ℤ) - fourSqP (k : ℤ) := by
    simp only [fourSqP_natCast, LinearRecurrence.lucasU_add_two, one_mul]
  cases n with
  | ofNat k =>
    cases k with
    | zero =>
      change fourSqP 1 = 4 * fourSqP 0 - fourSqP (-1)
      rw [show (-1 : ℤ) = -(1 : ℤ) by rfl, fourSqP_neg]
      norm_num
    | succ m =>
      change fourSqP (((m + 1 : ℕ) : ℤ) + 1) =
        4 * fourSqP ((m + 1 : ℕ) : ℤ) - fourSqP (((m + 1 : ℕ) : ℤ) - 1)
      rw [show ((m + 1 : ℕ) : ℤ) + 1 = ((m + 2 : ℕ) : ℤ) by push_cast; ring,
        show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; ring]
      exact hnat m
  | negSucc k =>
    cases k with
    | zero =>
      have h0 : fourSqP (Int.negSucc 0 + 1) =
          4 * fourSqP (Int.negSucc 0) - fourSqP (Int.negSucc 0 - 1) := by
        decide
      exact h0
    | succ m =>
      change fourSqP (Int.negSucc (m + 1) + 1) =
        4 * fourSqP (Int.negSucc (m + 1)) - fourSqP (Int.negSucc (m + 1) - 1)
      rw [show Int.negSucc (m + 1) = -((m + 2 : ℕ) : ℤ) by omega,
        show -((m + 2 : ℕ) : ℤ) + 1 = -((m + 1 : ℕ) : ℤ) by omega,
        show -((m + 2 : ℕ) : ℤ) - 1 = -((m + 3 : ℕ) : ℤ) by omega,
        fourSqP_neg, fourSqP_neg, fourSqP_neg]
      have hm := hnat (m + 1)
      linarith

/-- Standard recurrence $P_n = 4 P_{n-1} - P_{n-2}$ for all $n \in \mathbb{Z}$. -/
theorem fourSqP_rec (n : ℤ) : fourSqP n = 4 * fourSqP (n - 1) - fourSqP (n - 2) := by
  have h := fourSqP_succ (n - 1)
  rwa [show (n - 1) + 1 = n by ring, show (n - 1) - 1 = n - 2 by ring] at h

/-- Uniqueness of any two-sided sequence satisfying $f(0) = 0$, $f(1) = 1$, and
$f(n) = 4 f(n - 1) - f(n - 2)$. -/
theorem eq_fourSqP_of_rec {f : ℤ → ℤ}
    (hf0 : f 0 = 0) (hf1 : f 1 = 1)
    (hfrec : ∀ n : ℤ, f n = 4 * f (n - 1) - f (n - 2)) (n : ℤ) : f n = fourSqP n := by
  refine eq_of_twoSidedRec (c := 0) (fun m ↦ ?_) (fun m ↦ ?_)
    (by simpa using hf0) (by simpa using hf1) n
  · have h := hfrec (m + 1)
    rw [show (m + 1) - 1 = m by ring, show (m + 1) - 2 = m - 1 by ring] at h
    linarith
  · rw [fourSqP_succ]
    ring

/-- Explicit values of `fourSqP` at $n = 2, 3, 4, 5, 6$. -/
theorem fourSqP_small_values :
    fourSqP 2 = 4 ∧ fourSqP 3 = 15 ∧ fourSqP 4 = 56 ∧ fourSqP 5 = 209 ∧ fourSqP 6 = 780 := by
  decide

/-! ### Binet formula and Pell relation for $P_n$ -/

private lemma two_add_sqrt_three_pos : (0 : ℝ) < 2 + Real.sqrt 3 := by positivity

private lemma two_add_sqrt_three_mul_sub :
    (2 + Real.sqrt 3) * (2 - Real.sqrt 3) = 1 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma two_sub_sqrt_three_eq_inv :
    (2 - Real.sqrt 3 : ℝ) = (2 + Real.sqrt 3)⁻¹ :=
  (inv_eq_of_mul_eq_one_right two_add_sqrt_three_mul_sub).symm

private lemma cast_lucasU_four_one (k : ℕ) :
    ((LinearRecurrence.lucasU (4 : ℤ) 1 k : ℤ) : ℝ) = LinearRecurrence.lucasU (4 : ℝ) 1 k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih0 ih1 =>
    rw [LinearRecurrence.lucasU_add_two, LinearRecurrence.lucasU_add_two]
    push_cast
    rw [ih0, ih1]

/-- Binet formula for $P_n$ over $\mathbb{R}$ for all $n \in \mathbb{Z}$:
$P_n = \frac{1}{2\sqrt{3}}\bigl((2 + \sqrt{3})^n - (2 - \sqrt{3})^n\bigr)$. -/
theorem fourSqP_binet (n : ℤ) :
    (fourSqP n : ℝ) =
      1 / (2 * Real.sqrt 3) * ((2 + Real.sqrt 3) ^ n - (2 - Real.sqrt 3) ^ n) := by
  let α : ℝ := 2 + Real.sqrt 3
  let β : ℝ := 2 - Real.sqrt 3
  have hαβ : α * β = 1 := two_add_sqrt_three_mul_sub
  have hsqrt : Real.sqrt 3 ≠ 0 := by positivity
  have hnat : ∀ k : ℕ,
      (fourSqP (k : ℤ) : ℝ) = 1 / (2 * Real.sqrt 3) * (α ^ k - β ^ k) := by
    intro k
    rw [fourSqP_natCast, cast_lucasU_four_one]
    have hbin := LinearRecurrence.sub_mul_lucasU_eq_sub_pow α β k
    have hsum : α + β = 4 := by dsimp [α, β]; ring
    have hdiff : α - β = 2 * Real.sqrt 3 := by dsimp [α, β]; ring
    rw [hsum, hαβ, hdiff] at hbin
    field_simp [hsqrt]
    linarith
  cases n with
  | ofNat k =>
    simpa [α, β] using hnat k
  | negSucc k =>
    have hk : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := by omega
    rw [hk, fourSqP_neg, Int.cast_neg, hnat (k + 1)]
    have hzα : α ^ (-((k + 1 : ℕ) : ℤ)) = β ^ (k + 1) := by
      rw [zpow_neg, zpow_natCast, ← inv_pow, ← two_sub_sqrt_three_eq_inv]
    have hzβ : β ^ (-((k + 1 : ℕ) : ℤ)) = α ^ (k + 1) := by
      rw [zpow_neg, zpow_natCast, ← inv_pow]
      congr 1
      dsimp only [α, β]
      rw [two_sub_sqrt_three_eq_inv, inv_inv]
    change _ = 1 / (2 * Real.sqrt 3) * (α ^ (-((k + 1 : ℕ) : ℤ)) - β ^ (-((k + 1 : ℕ) : ℤ)))
    rw [hzα, hzβ]
    ring

/-- Homogeneous Pell identity $P_{n+1}^2 - 4 P_{n+1} P_n + P_n^2 = 1$ for all $n \in \mathbb{Z}$. -/
theorem fourSqP_hom (n : ℤ) :
    fourSqP (n + 1) ^ 2 - 4 * fourSqP (n + 1) * fourSqP n + fourSqP n ^ 2 = 1 := by
  have hnat (k : ℕ) :
      fourSqP ((k + 1 : ℕ) : ℤ) ^ 2 -
        4 * fourSqP ((k + 1 : ℕ) : ℤ) * fourSqP (k : ℤ) + fourSqP (k : ℤ) ^ 2 = 1 := by
    have hcs := LinearRecurrence.lucasU_sq_sub_mul (4 : ℤ) 1 k
    rw [LinearRecurrence.lucasU_add_two (4 : ℤ) 1 k, one_pow, one_mul] at hcs
    simp only [fourSqP_natCast]
    linarith
  cases n with
  | ofNat k =>
    simpa [Nat.cast_add, Nat.cast_one] using hnat k
  | negSucc k =>
    change fourSqP (Int.negSucc k + 1) ^ 2 -
        4 * fourSqP (Int.negSucc k + 1) * fourSqP (Int.negSucc k) +
        fourSqP (Int.negSucc k) ^ 2 = 1
    rw [show Int.negSucc k = -((k + 1 : ℕ) : ℤ) by omega,
      show -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) by omega,
      fourSqP_neg, fourSqP_neg]
    have hk := hnat k
    linarith

/-! ### Nonnegativity and strict growth of $P_n$ on $\mathbb{N}$ -/

private lemma fourSqP_growth_pair (n : ℕ) :
    0 ≤ fourSqP n ∧ 3 * fourSqP n < fourSqP (n + 1) := by
  induction n with
  | zero =>
    refine ⟨by simp, ?_⟩
    simp
  | succ k ih =>
    rcases ih with ⟨hk_nn, hk_lt⟩
    have hstep := fourSqP_succ ((k + 1 : ℕ) : ℤ)
    rw [show ((k + 1 : ℕ) : ℤ) + 1 = (((k + 1) + 1 : ℕ) : ℤ) by push_cast; ring,
      show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by push_cast; ring] at hstep
    have h1 : 3 * fourSqP (k : ℤ) < fourSqP ((k + 1 : ℕ) : ℤ) := by
      simpa [Nat.cast_add, Nat.cast_one] using hk_lt
    refine ⟨by omega, ?_⟩
    have hres : 3 * fourSqP ((k + 1 : ℕ) : ℤ) < fourSqP (((k + 1) + 1 : ℕ) : ℤ) := by omega
    simpa [Nat.cast_add, Nat.cast_one] using hres

/-- Nonnegativity $0 \le P_n$ for all $n \in \mathbb{N}$. -/
theorem fourSqP_natCast_nonneg (n : ℕ) : 0 ≤ fourSqP n :=
  (fourSqP_growth_pair n).1

/-- For every $n \in \mathbb{N}$, $3 P_n < P_{n+1}$. -/
theorem three_mul_fourSqP_lt_succ (n : ℕ) : 3 * fourSqP n < fourSqP (n + 1) :=
  (fourSqP_growth_pair n).2

/-- Strict positivity $0 < P_{n+1}$ for all $n \in \mathbb{N}$. -/
theorem fourSqP_natCast_succ_pos (n : ℕ) : 0 < fourSqP (n + 1) := by
  have h := three_mul_fourSqP_lt_succ n
  have hnn := fourSqP_natCast_nonneg n
  omega

/-- Strict monotonicity of $n \mapsto P_n$ on $\mathbb{N}$. -/
theorem strictMono_fourSqP_nat : StrictMono (fun n : ℕ ↦ fourSqP n) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have h := three_mul_fourSqP_lt_succ n
  have hnn := fourSqP_natCast_nonneg n
  have hlt : fourSqP (n : ℤ) < fourSqP ((n + 1 : ℕ) : ℤ) := by
    simpa [Nat.cast_add, Nat.cast_one] using show fourSqP (n : ℤ) < fourSqP ((n : ℤ) + 1) by
      omega
  exact hlt

/-! ### The two-sided sequence $A_n$ -/

/-- Two-sided binary recursive sequence $A_n$ satisfying $A_0 = 1$, $A_1 = 6$, and
$A_{n+1} = 4 A_n - A_{n-1}$ for all $n \in \mathbb{Z}$, realized directly as
$A_n = P_{n+1} + 2 P_n$. -/
def fourSqA (n : ℤ) : ℤ :=
  fourSqP (n + 1) + 2 * fourSqP n

/-- Explicit definition of `fourSqA` in terms of `fourSqP`. -/
theorem fourSqA_eq_fourSqP (n : ℤ) :
    fourSqA n = fourSqP (n + 1) + 2 * fourSqP n := rfl

/-- Initial value $A_0 = 1$. -/
@[simp, grind =]
theorem fourSqA_zero : fourSqA 0 = 1 := by
  rw [fourSqA_eq_fourSqP]
  decide

/-- Initial value $A_1 = 6$. -/
@[simp, grind =]
theorem fourSqA_one : fourSqA 1 = 6 := by
  rw [fourSqA_eq_fourSqP]
  decide

/-- Forward recurrence $A_{n+1} = 4 A_n - A_{n-1}$ for all $n \in \mathbb{Z}$. -/
theorem fourSqA_succ (n : ℤ) : fourSqA (n + 1) = 4 * fourSqA n - fourSqA (n - 1) := by
  simp only [fourSqA_eq_fourSqP]
  have hp1 := fourSqP_succ (n + 1)
  have hp0 := fourSqP_succ n
  rw [show (n + 1) + 1 = n + 2 by ring, show (n + 1) - 1 = n by ring] at hp1
  rw [show (n + 1) + 1 = n + 2 by ring, show (n - 1) + 1 = n by ring]
  linarith

/-- Standard recurrence $A_n = 4 A_{n-1} - A_{n-2}$ for all $n \in \mathbb{Z}$. -/
theorem fourSqA_rec (n : ℤ) : fourSqA n = 4 * fourSqA (n - 1) - fourSqA (n - 2) := by
  have h := fourSqA_succ (n - 1)
  rwa [show (n - 1) + 1 = n by ring, show (n - 1) - 1 = n - 2 by ring] at h

/-- Uniqueness of any two-sided sequence satisfying $f(0) = 1$, $f(1) = 6$, and
$f(n + 1) = 4 f(n) - f(n - 1)$. -/
theorem eq_fourSqA_of_rec {f : ℤ → ℤ}
    (hf0 : f 0 = 1) (hf1 : f 1 = 6)
    (hfrec : ∀ n : ℤ, f (n + 1) = 4 * f n - f (n - 1)) (n : ℤ) : f n = fourSqA n := by
  refine eq_of_twoSidedRec (c := 0) (fun m ↦ ?_) (fun m ↦ ?_)
    (hf0.trans fourSqA_zero.symm) (hf1.trans fourSqA_one.symm) n
  · rw [hfrec m]; ring
  · rw [fourSqA_succ m]; ring

/-- Explicit values of $A_n$ for $n = 1, 2, 3, 4$. -/
theorem fourSqA_values_pos :
    fourSqA 1 = 6 ∧ fourSqA 2 = 23 ∧ fourSqA 3 = 86 ∧ fourSqA 4 = 321 := by
  simp only [fourSqA_eq_fourSqP]
  decide

/-- Explicit values of $-A_n$ for negative indices $n = -1, -2, -3, -4, -5$ (equivalently
$-A_{-k}$ for $k = 1, 2, 3, 4, 5$). -/
theorem neg_fourSqA_values_neg :
    -fourSqA (-1) = 2 ∧ -fourSqA (-2) = 9 ∧ -fourSqA (-3) = 34 ∧
      -fourSqA (-4) = 127 ∧ -fourSqA (-5) = 474 := by
  simp only [fourSqA_eq_fourSqP]
  decide

/-! ### The two-sided affine-recursive sequence $R_n$ -/

/-- Two-sided recursive sequence $R_n$ satisfying $R_0 = 2$, $R_1 = 8$, and
$R_n = 4 R_{n-1} - R_{n-2} + 1$ for all $n \in \mathbb{Z}$, realized directly as
$R_n = (5 P_{n+1} - 3 P_n - 1) / 2$. -/
def fourSqR (n : ℤ) : ℤ :=
  (5 * fourSqP (n + 1) - 3 * fourSqP n - 1) / 2

/-- Defining formula for `fourSqR`. -/
theorem fourSqR_def (n : ℤ) :
    fourSqR n = (5 * fourSqP (n + 1) - 3 * fourSqP n - 1) / 2 := rfl

private lemma two_dvd_fourSqR_num (m : ℤ) :
    2 ∣ (5 * fourSqP (m + 1) - 3 * fourSqP m - 1) := by
  have hhom := fourSqP_hom m
  have hmod : (fourSqP (m + 1) ^ 2 - 4 * fourSqP (m + 1) * fourSqP m + fourSqP m ^ 2) % 2 =
      1 % 2 := by rw [hhom]
  have hparity : (5 * fourSqP (m + 1) - 3 * fourSqP m - 1) % 2 = 0 := by
    have hp1 : fourSqP (m + 1) % 2 = 0 ∨ fourSqP (m + 1) % 2 = 1 := by omega
    have hp0 : fourSqP m % 2 = 0 ∨ fourSqP m % 2 = 1 := by omega
    rcases hp1 with h1 | h1 <;> rcases hp0 with h0 | h0 <;>
      simp [Int.sub_emod, Int.add_emod, Int.mul_emod, pow_two, h1, h0] at hmod ⊢
  exact Int.dvd_of_emod_eq_zero hparity

/-- Integer representation $2 R_n = 5 P_{n+1} - 3 P_n - 1$ for all $n \in \mathbb{Z}$. -/
theorem two_mul_fourSqR_eq_fourSqP (n : ℤ) :
    2 * fourSqR n = 5 * fourSqP (n + 1) - 3 * fourSqP n - 1 := by
  rw [fourSqR_def]
  exact Int.mul_ediv_cancel' (two_dvd_fourSqR_num n)

/-- Rational representation $R_n = \frac{1}{2}(5 P_{n+1} - 3 P_n - 1)$ for all
$n \in \mathbb{Z}$. -/
theorem coe_fourSqR_eq_rat (n : ℤ) :
    (fourSqR n : ℚ) = (5 * (fourSqP (n + 1) : ℚ) - 3 * (fourSqP n : ℚ) - 1) / 2 := by
  have h : (2 : ℚ) * (fourSqR n : ℚ) =
      5 * (fourSqP (n + 1) : ℚ) - 3 * (fourSqP n : ℚ) - 1 := by
    exact_mod_cast two_mul_fourSqR_eq_fourSqP n
  linarith

/-- Initial value $R_0 = 2$. -/
@[simp, grind =]
theorem fourSqR_zero : fourSqR 0 = 2 := by
  rw [fourSqR_def]
  decide

/-- Initial value $R_1 = 8$. -/
@[simp, grind =]
theorem fourSqR_one : fourSqR 1 = 8 := by
  rw [fourSqR_def]
  decide

/-- Forward recurrence $R_{n+1} = 4 R_n - R_{n-1} + 1$ for all $n \in \mathbb{Z}$. -/
theorem fourSqR_succ (n : ℤ) : fourSqR (n + 1) = 4 * fourSqR n - fourSqR (n - 1) + 1 := by
  have h2 := two_mul_fourSqR_eq_fourSqP (n + 1)
  have h1 := two_mul_fourSqR_eq_fourSqP n
  have h0 := two_mul_fourSqR_eq_fourSqP (n - 1)
  rw [show (n + 1) + 1 = n + 2 by ring] at h2
  rw [show (n - 1) + 1 = n by ring] at h0
  have hp1 := fourSqP_succ (n + 1)
  have hp0 := fourSqP_succ n
  rw [show (n + 1) + 1 = n + 2 by ring, show (n + 1) - 1 = n by ring] at hp1
  linarith

/-- Standard recurrence $R_n = 4 R_{n-1} - R_{n-2} + 1$ for all $n \in \mathbb{Z}$. -/
theorem fourSqR_rec (n : ℤ) : fourSqR n = 4 * fourSqR (n - 1) - fourSqR (n - 2) + 1 := by
  have h := fourSqR_succ (n - 1)
  rwa [show (n - 1) + 1 = n by ring, show (n - 1) - 1 = n - 2 by ring] at h

/-- Uniqueness of any two-sided sequence satisfying $f(0) = 2$, $f(1) = 8$, and
$f(n) = 4 f(n - 1) - f(n - 2) + 1$. -/
theorem eq_fourSqR_of_rec {f : ℤ → ℤ}
    (hf0 : f 0 = 2) (hf1 : f 1 = 8)
    (hfrec : ∀ n : ℤ, f n = 4 * f (n - 1) - f (n - 2) + 1) (n : ℤ) : f n = fourSqR n := by
  refine eq_of_twoSidedRec (c := 1) (fun m ↦ ?_) (fun m ↦ ?_)
    (hf0.trans fourSqR_zero.symm) (hf1.trans fourSqR_one.symm) n
  · have h := hfrec (m + 1)
    rwa [show (m + 1) - 1 = m by ring, show (m + 1) - 2 = m - 1 by ring] at h
  · exact fourSqR_succ m

/-- Explicit values of $R_n$ for negative indices $n = -1, -2, -3, -4$ (equivalently
$R_{-k}$ for $k = 1, 2, 3, 4$). -/
theorem fourSqR_values_neg :
    fourSqR (-1) = 1 ∧ fourSqR (-2) = 3 ∧ fourSqR (-3) = 12 ∧ fourSqR (-4) = 46 := by
  simp only [fourSqR_def]
  decide

end Papers.arxiv_2506_14013
