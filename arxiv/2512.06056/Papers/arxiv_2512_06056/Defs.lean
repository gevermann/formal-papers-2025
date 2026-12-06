module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samer Seraj, "Diophantine Analysis of a
   Digital Anomaly", arXiv:2512.06056 (v1), https://arxiv.org/abs/2512.06056v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Definitions and Elementary Properties of Digital Anomalies

This module defines digital anomalies $(x, y, B, k)$ in base $B \ge 2$ and establishes their
immediate arithmetic consequences ($x > y$, $y \nmid x$, $y \ge 2$), the motivating example
$(5, 2, 10, 1)$, and the $k = 2$ conjecture with its two verified solutions $(18, 4, 6, 2)$ and
$(1323, 36, 42, 2)$.

## Main declarations

- `Papers.arxiv_2512_06056.IsDigitalAnomaly`: predicate asserting that positive integers
  $(x, y, B, k)$ with $B \ge 2$ satisfy $x / y = y + x / B^k$ and $B^{k - 1} \le x < B^k$.
- `Papers.arxiv_2512_06056.isDigitalAnomaly_iff_nat`: characterization of
  `IsDigitalAnomaly x y B k` via the integer equation $x B^k = y^2 B^k + x y$.
- `Papers.arxiv_2512_06056.IsDigitalAnomaly.y_lt_x`,
  `Papers.arxiv_2512_06056.IsDigitalAnomaly.not_dvd`,
  `Papers.arxiv_2512_06056.IsDigitalAnomaly.two_le_y`: immediate inequalities and
  non-divisibility properties of any digital anomaly.
- `Papers.arxiv_2512_06056.example_five_two_ten`: verification of the motivating example
  $(5, 2, 10, 1)$ ($5 / 2 = 2.5$ in base $10$).
- `Papers.arxiv_2512_06056.ConjectureKTwo`: statement that $(18, 4, 6, 2)$ and
  $(1323, 36, 42, 2)$ are the only digital anomalies with $k = 2$, together with proofs that both
  quadruples are digital anomalies.

## Source correspondence

- `2.5.tex`: `IsDigitalAnomaly`, `isDigitalAnomaly_def`,
  `isDigitalAnomaly_iff_nat`.
- `2.5.tex` (Section 1, motivating example): `example_five_two_ten`.
- `2.5.tex` (Section 1, immediate consequences): `IsDigitalAnomaly.y_lt_x`,
  `IsDigitalAnomaly.not_dvd`, `IsDigitalAnomaly.two_le_y`.
- `2.5.tex` (Section 4, $k = 2$ conjecture): `ConjectureKTwo`, `example_kTwo_six`,
  `example_kTwo_fortyTwo`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_06056

/-- A quadruple of positive integers `(x, y, B, k)` forms a *digital anomaly* in base `B ≥ 2` if
`x / y = y + x / B ^ k` and `x` has `k` digits in base `B`, i.e., `B ^ (k - 1) ≤ x < B ^ k`. -/
def IsDigitalAnomaly (x y B k : ℕ) : Prop :=
  0 < x ∧ 0 < y ∧ 2 ≤ B ∧ 0 < k ∧
    (x : ℝ) / (y : ℝ) = (y : ℝ) + (x : ℝ) / ((B : ℝ) ^ k) ∧
    B ^ (k - 1) ≤ x ∧ x < B ^ k

/-- Definitional expansion of `IsDigitalAnomaly`. -/
theorem isDigitalAnomaly_def (x y B k : ℕ) :
    IsDigitalAnomaly x y B k ↔
      0 < x ∧ 0 < y ∧ 2 ≤ B ∧ 0 < k ∧
        (x : ℝ) / (y : ℝ) = (y : ℝ) + (x : ℝ) / ((B : ℝ) ^ k) ∧
        B ^ (k - 1) ≤ x ∧ x < B ^ k :=
  Iff.rfl

/-- Characterization of `IsDigitalAnomaly x y B k` replacing the rational equation
`x / y = y + x / B ^ k` by the equivalent natural-number equation
`x * B ^ k = y ^ 2 * B ^ k + x * y`. -/
theorem isDigitalAnomaly_iff_nat (x y B k : ℕ) :
    IsDigitalAnomaly x y B k ↔
      0 < x ∧ 0 < y ∧ 2 ≤ B ∧ 0 < k ∧
        x * B ^ k = y ^ 2 * B ^ k + x * y ∧
        B ^ (k - 1) ≤ x ∧ x < B ^ k := by
  rw [isDigitalAnomaly_def]
  refine and_congr_right fun _ ↦ and_congr_right fun hy ↦
    and_congr_right fun hB ↦ and_congr_right fun _ ↦ ?_
  refine and_congr_left fun _ ↦ ?_
  have hyR : (y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
  have hBR : ((B : ℝ) ^ k) ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr (by omega))
  constructor
  · intro heq
    have hmul : ((x * B ^ k : ℕ) : ℝ) = ((y ^ 2 * B ^ k + x * y : ℕ) : ℝ) := by
      push_cast
      have h1 := congrArg (fun z : ℝ ↦ z * (y : ℝ) * ((B : ℝ) ^ k)) heq
      calc (x : ℝ) * (B : ℝ) ^ k
        _ = ((x : ℝ) / (y : ℝ)) * (y : ℝ) * ((B : ℝ) ^ k) := by
            rw [div_mul_cancel₀ _ hyR]
        _ = ((y : ℝ) + (x : ℝ) / ((B : ℝ) ^ k)) * (y : ℝ) * ((B : ℝ) ^ k) := h1
        _ = (y : ℝ) ^ 2 * (B : ℝ) ^ k + (x : ℝ) * (y : ℝ) := by
            have h2 : ((x : ℝ) / ((B : ℝ) ^ k)) * ((B : ℝ) ^ k) = (x : ℝ) :=
              div_mul_cancel₀ _ hBR
            calc ((y : ℝ) + (x : ℝ) / ((B : ℝ) ^ k)) * (y : ℝ) * ((B : ℝ) ^ k)
              _ = (y : ℝ) ^ 2 * (B : ℝ) ^ k +
                    (((x : ℝ) / ((B : ℝ) ^ k)) * ((B : ℝ) ^ k)) * (y : ℝ) := by ring
              _ = (y : ℝ) ^ 2 * (B : ℝ) ^ k + (x : ℝ) * (y : ℝ) := by rw [h2]
    exact Nat.cast_injective hmul
  · intro hnat
    have hreal : (x : ℝ) * (B : ℝ) ^ k = (y : ℝ) ^ 2 * (B : ℝ) ^ k + (x : ℝ) * (y : ℝ) := by
      exact_mod_cast hnat
    rw [div_eq_iff hyR]
    have hmul :
        ((y : ℝ) + (x : ℝ) / ((B : ℝ) ^ k)) * (y : ℝ) * ((B : ℝ) ^ k) =
          (x : ℝ) * ((B : ℝ) ^ k) := by
      have h2 : ((x : ℝ) / ((B : ℝ) ^ k)) * ((B : ℝ) ^ k) = (x : ℝ) :=
        div_mul_cancel₀ _ hBR
      calc ((y : ℝ) + (x : ℝ) / ((B : ℝ) ^ k)) * (y : ℝ) * ((B : ℝ) ^ k)
        _ = (y : ℝ) ^ 2 * (B : ℝ) ^ k +
              (((x : ℝ) / ((B : ℝ) ^ k)) * ((B : ℝ) ^ k)) * (y : ℝ) := by ring
        _ = (y : ℝ) ^ 2 * (B : ℝ) ^ k + (x : ℝ) * (y : ℝ) := by rw [h2]
        _ = (x : ℝ) * (B : ℝ) ^ k := hreal.symm
    exact mul_right_cancel₀ hBR hmul.symm

namespace IsDigitalAnomaly

variable {x y B k : ℕ} (h : IsDigitalAnomaly x y B k)
include h

/-- The numerator `x` of a digital anomaly is positive. -/
theorem pos_x : 0 < x := h.1

/-- The denominator `y` of a digital anomaly is positive. -/
theorem pos_y : 0 < y := h.2.1

/-- The base `B` of a digital anomaly satisfies `2 ≤ B`. -/
theorem two_le_base : 2 ≤ B := h.2.2.1

/-- The digit count `k` of a digital anomaly is positive. -/
theorem pos_k : 0 < k := h.2.2.2.1

/-- The defining fractional equation `(x : ℝ) / y = y + (x : ℝ) / B ^ k` of a digital anomaly. -/
theorem eq_real : (x : ℝ) / (y : ℝ) = (y : ℝ) + (x : ℝ) / ((B : ℝ) ^ k) := h.2.2.2.2.1

/-- The defining natural-number equation `x * B ^ k = y ^ 2 * B ^ k + x * y` of a digital anomaly.
-/
theorem eq_nat : x * B ^ k = y ^ 2 * B ^ k + x * y :=
  ((isDigitalAnomaly_iff_nat x y B k).mp h).2.2.2.2.1

/-- Lower digit bound `B ^ (k - 1) ≤ x` for a digital anomaly. -/
theorem lower_bound : B ^ (k - 1) ≤ x := h.2.2.2.2.2.1

/-- Strict upper digit bound `x < B ^ k` for a digital anomaly. -/
theorem upper_bound : x < B ^ k := h.2.2.2.2.2.2

/-- In every digital anomaly `(x, y, B, k)`, the numerator strictly exceeds the denominator
(`y < x`). -/
theorem y_lt_x : y < x := by
  have hnat := h.eq_nat
  have hB := h.2.2.1
  have hBk : 0 < B ^ k := Nat.pow_pos (by omega)
  have hy : 0 < y := h.2.1
  have hx : 0 < x := h.1
  by_contra hle
  push Not at hle
  have h1 : x * B ^ k ≤ y * B ^ k := Nat.mul_le_mul_right _ hle
  have h2 : y * B ^ k ≤ y ^ 2 * B ^ k := by
    have hy2 : y ≤ y ^ 2 := by nlinarith
    exact Nat.mul_le_mul_right _ hy2
  have h3 : 0 < x * y := Nat.mul_pos hx hy
  omega

/-- In every digital anomaly `(x, y, B, k)`, the denominator does not divide the numerator
(`¬ y ∣ x`). -/
theorem not_dvd : ¬ y ∣ x := by
  rintro ⟨q, rfl⟩
  have hnat := h.eq_nat
  have hB := h.2.2.1
  have hy : 0 < y := h.2.1
  have hBk : 0 < B ^ k := Nat.pow_pos (by omega)
  have hcancel : q * B ^ k = y * B ^ k + q * y := by
    apply Nat.eq_of_mul_eq_mul_left hy
    calc y * (q * B ^ k) = (y * q) * B ^ k := by ring
      _ = y ^ 2 * B ^ k + (y * q) * y := hnat
      _ = y * (y * B ^ k + q * y) := by ring
  have hq_pos : 0 < q := Nat.pos_of_mul_pos_left h.1
  have h1 : y * B ^ k < q * B ^ k := by
    have h2 : 0 < q * y := Nat.mul_pos hq_pos hy
    rw [hcancel]
    omega
  have hyq : y < q := Nat.lt_of_mul_lt_mul_right h1
  have h2 : q * B ^ k < (y + 1) * B ^ k := by
    rw [hcancel, add_mul, one_mul, mul_comm q y]
    exact Nat.add_lt_add_left h.upper_bound _
  have hqy : q < y + 1 := Nat.lt_of_mul_lt_mul_right h2
  omega

/-- In every digital anomaly `(x, y, B, k)`, the denominator satisfies `2 ≤ y`. -/
theorem two_le_y : 2 ≤ y := by
  have hy : 0 < y := h.pos_y
  have hndvd : ¬ y ∣ x := h.not_dvd
  by_contra hlt
  have hy1 : y = 1 := by omega
  subst hy1
  exact hndvd (one_dvd x)

end IsDigitalAnomaly

/-- The motivating example `5 / 2 = 2 + 5 / 10 ^ 1` in base `10`: `(5, 2, 10, 1)` is a digital
anomaly. -/
theorem example_five_two_ten : IsDigitalAnomaly 5 2 10 1 := by
  rw [isDigitalAnomaly_iff_nat]
  decide

/-- The first `k = 2` digital anomaly `(18, 4, 6, 2)`, satisfying `18 / 4 = 4 + 18 / 6 ^ 2`. -/
theorem example_kTwo_six : IsDigitalAnomaly 18 4 6 2 := by
  rw [isDigitalAnomaly_iff_nat]
  decide

/-- The second `k = 2` digital anomaly `(1323, 36, 42, 2)`, satisfying
`1323 / 36 = 36 + 1323 / 42 ^ 2`. -/
theorem example_kTwo_fortyTwo : IsDigitalAnomaly 1323 36 42 2 := by
  rw [isDigitalAnomaly_iff_nat]
  decide

/-- Conjecture 4.6 of Seraj (`arXiv:2512.06056v1`): the only digital anomalies `(x, y, B, k)`
with `k = 2` are `(18, 4, 6, 2)` and `(1323, 36, 42, 2)`. -/
def ConjectureKTwo : Prop :=
  ∀ x y B : ℕ, IsDigitalAnomaly x y B 2 →
    (x = 18 ∧ y = 4 ∧ B = 6) ∨ (x = 1323 ∧ y = 36 ∧ B = 42)

/-- Unfolding lemma for `ConjectureKTwo`. -/
theorem conjectureKTwo_iff :
    ConjectureKTwo ↔
      ∀ x y B : ℕ, IsDigitalAnomaly x y B 2 →
        (x = 18 ∧ y = 4 ∧ B = 6) ∨ (x = 1323 ∧ y = 36 ∧ B = 42) :=
  Iff.rfl

end Papers.arxiv_2512_06056
