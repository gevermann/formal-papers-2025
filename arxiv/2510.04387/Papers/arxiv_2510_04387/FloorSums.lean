module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Marc Chamberland and Karl Dilcher, "Sums of the floor
function related to class numbers of imaginary quadratic fields",
arXiv:2510.04387 (2025-10-05), https://arxiv.org/abs/2510.04387v1. Original
paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2510_04387/README.md. -/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Floor.BigOperators
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic

/-!
# Floor Sums Related to Class Numbers: Basic Identities

Lean 4 formalization of Sections 1 and 2 of Marc Chamberland and Karl Dilcher,
*Sums of the floor function related to class numbers of imaginary quadratic fields*
(`floor11.tex`, `arXiv:2510.04387`).

## Main declarations

- `Papers.arxiv_2510_04387.hermite_floor_sum`,
  `Papers.arxiv_2510_04387.hermite_floor_sum_Ico`: Hermite's identity for the floor function
  over `Finset.range n` and split over `Finset.Ico 1 n`.
- `Papers.arxiv_2510_04387.floor_real_sqrt_natCast`: identification
  `⌊Real.sqrt (j : ℝ)⌋ = (Nat.sqrt j : ℤ)`.
- `Papers.arxiv_2510_04387.sum_natSqrt_Ico`, `Papers.arxiv_2510_04387.sum_floor_sqrt_Ico`:
  closed form for `∑ j ∈ Finset.Ico 1 n, ⌊√j⌋`.
- `Papers.arxiv_2510_04387.floorSqrtSum`, `Papers.arxiv_2510_04387.floorSqrtSum_def`,
  `Papers.arxiv_2510_04387.floorSqrtSum_eq_sum_floor_real_sqrt`,
  `Papers.arxiv_2510_04387.floorSqrtSum_eq_sum_floor_real_sqrt_rat`: the sum
  `F(n) = ∑_{j=1}^{⌊n/4⌋} ⌊√(jn)⌋`.
- `Papers.arxiv_2510_04387.bouniakowskiDefect`,
  `Papers.arxiv_2510_04387.bouniakowskiDefect_def`,
  `Papers.arxiv_2510_04387.bouniakowskiDefect_eq_sum_floor_real_sqrt`: the arithmetic defect
  function `f(n) = F(n) - (n² - 1) / 12`.
- `Papers.arxiv_2510_04387.sqDivCount`, `Papers.arxiv_2510_04387.sqDivCount_def`,
  `Papers.arxiv_2510_04387.odd_of_not_four_dvd_eq_mul_sq`,
  `Papers.arxiv_2510_04387.sqDivCount_eq_of_not_four_dvd`,
  `Papers.arxiv_2510_04387.sqDivCount_eq_of_not_four_dvd_rat`,
  `Papers.arxiv_2510_04387.sqDivCount_eq_of_four_mul`,
  `Papers.arxiv_2510_04387.sqDivCount_eq_of_four_mul_rat`: the count `A(n)` of
  `1 ≤ k ≤ 2⌊n/4⌋ - 1` with `n ∣ k²` and its exact evaluations when `4 ∤ n` or `4 ∣ n`.
- `Papers.arxiv_2510_04387.floorSqrtSum_eq_of_not_four_dvd`,
  `Papers.arxiv_2510_04387.floorSqrtSum_four_mul_eq`,
  `Papers.arxiv_2510_04387.bouniakowskiDefect_eq_of_not_four_dvd`,
  `Papers.arxiv_2510_04387.bouniakowskiDefect_eq_of_four_dvd`: identities expressing `F(n)` and
  `f(n)` in terms of quadratic-residue remainder sums.
- `Papers.arxiv_2510_04387.bouniakowskiDefect_four`,
  `Papers.arxiv_2510_04387.bouniakowskiDefect_five`,
  `Papers.arxiv_2510_04387.bouniakowskiDefect_seven`,
  `Papers.arxiv_2510_04387.sqDivCount_four`, `Papers.arxiv_2510_04387.sqDivCount_nine`,
  `Papers.arxiv_2510_04387.sqDivCount_sixteen`: concrete numerical spot checks.

## Source correspondence

`floor11.tex`:

- Section 1:
  - `(1.1)`: `Papers.arxiv_2510_04387.hermite_floor_sum`,
    `Papers.arxiv_2510_04387.hermite_floor_sum_Ico`.
  - `(1.2)`: `Papers.arxiv_2510_04387.sum_natSqrt_Ico`,
    `Papers.arxiv_2510_04387.sum_floor_sqrt_Ico`.
  - `(1.4)`: `Papers.arxiv_2510_04387.bouniakowskiDefect`,
    `Papers.arxiv_2510_04387.bouniakowskiDefect_def`,
    `Papers.arxiv_2510_04387.bouniakowskiDefect_eq_sum_floor_real_sqrt`.
  - Concrete values (Table 1, Section 1): `Papers.arxiv_2510_04387.bouniakowskiDefect_four`,
    `Papers.arxiv_2510_04387.bouniakowskiDefect_five`,
    `Papers.arxiv_2510_04387.bouniakowskiDefect_seven`.
- Section 2:
  - `(2.1)`: `Papers.arxiv_2510_04387.floorSqrtSum`, `Papers.arxiv_2510_04387.floorSqrtSum_def`,
    `Papers.arxiv_2510_04387.floorSqrtSum_eq_sum_floor_real_sqrt`,
    `Papers.arxiv_2510_04387.floorSqrtSum_eq_sum_floor_real_sqrt_rat`.
  - `(2.4)` (compiled `(2.6)`) & Lemma 2.3:
    `Papers.arxiv_2510_04387.sqDivCount`, `Papers.arxiv_2510_04387.sqDivCount_def`,
    `Papers.arxiv_2510_04387.odd_of_not_four_dvd_eq_mul_sq`,
    `Papers.arxiv_2510_04387.sqDivCount_eq_of_not_four_dvd`,
    `Papers.arxiv_2510_04387.sqDivCount_eq_of_not_four_dvd_rat`,
    `Papers.arxiv_2510_04387.sqDivCount_eq_of_four_mul`,
    `Papers.arxiv_2510_04387.sqDivCount_eq_of_four_mul_rat`.
  - Proposition 2.1 (`\label{prop:2.1}`, `(2.2)`–`(2.3)` / compiled `(2.3)`–`(2.4)`):
    `Papers.arxiv_2510_04387.floorSqrtSum_eq_of_not_four_dvd`,
    `Papers.arxiv_2510_04387.floorSqrtSum_four_mul_eq`,
    `Papers.arxiv_2510_04387.bouniakowskiDefect_eq_of_not_four_dvd`.
  - Corollary 2.2 (`\label{cor:2.2}`, `(2.3a)` / compiled `(2.5)`):
    `Papers.arxiv_2510_04387.bouniakowskiDefect_eq_of_four_dvd`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_04387

open scoped Finset

/-- Hermite's identity for the floor function: for every positive natural number `n` and real `x`,
`∑ k ∈ Finset.range n, ⌊x + k / n⌋ = ⌊n * x⌋`. -/
theorem hermite_floor_sum {n : ℕ} (hn : 0 < n) (x : ℝ) :
    ∑ k ∈ Finset.range n, ⌊x + (k : ℝ) / n⌋ = ⌊(n : ℝ) * x⌋ := by
  have hcast : ∀ k : ℕ, ⌊x + (k : ℝ) / n⌋ = (⌊(n : ℝ) * x⌋ + (k : ℤ)) / (n : ℤ) := by
    intro k
    rw [← Int.floor_add_natCast, ← Int.floor_div_natCast]
    congr 1
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp
  calc
    ∑ k ∈ Finset.range n, ⌊x + (k : ℝ) / n⌋
      = ∑ k ∈ Finset.range n, (⌊(n : ℝ) * x⌋ + (k : ℤ)) / (n : ℤ) :=
        Finset.sum_congr rfl fun k _ ↦ hcast k
    _ = ⌊(n : ℝ) * x⌋ := Int.sum_range_add_ediv _ hn

/-- Hermite's identity split at `k = 0`: `⌊x⌋ + ∑ k ∈ Finset.Ico 1 n, ⌊x + k / n⌋ = ⌊n * x⌋`. -/
theorem hermite_floor_sum_Ico {n : ℕ} (hn : 0 < n) (x : ℝ) :
    ⌊x⌋ + ∑ k ∈ Finset.Ico 1 n, ⌊x + (k : ℝ) / n⌋ = ⌊(n : ℝ) * x⌋ := by
  rw [← hermite_floor_sum hn x, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hn]
  simp only [Nat.cast_zero, zero_div, add_zero]

/-- For every natural number `j`, the integer floor of `Real.sqrt j` equals `Nat.sqrt j`. -/
theorem floor_real_sqrt_natCast (j : ℕ) : ⌊Real.sqrt (j : ℝ)⌋ = (Nat.sqrt j : ℤ) := by
  rw [Int.floor_eq_iff, Int.cast_natCast]
  refine ⟨Real.le_sqrt_of_sq_le ?_, ?_⟩
  · exact_mod_cast Nat.sqrt_le' j
  · rw [Real.sqrt_lt (Nat.cast_nonneg j) (by positivity)]
    exact_mod_cast Nat.lt_succ_sqrt' j

private lemma sum_natSqrt_Ico_sq (a : ℕ) :
    ∑ j ∈ Finset.Ico 1 (a ^ 2), (Nat.sqrt j : ℚ) =
      (a : ℚ) ^ 3 - (a : ℚ) * ((a : ℚ) + 1 / 2) * ((a : ℚ) + 1) / 3 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rcases eq_or_ne a 0 with rfl | ha
    · simp
      ring
    have h1 : 1 ≤ a ^ 2 := Nat.one_le_pow 2 a (Nat.pos_of_ne_zero ha)
    have h2 : a ^ 2 ≤ (a + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ a) 2
    rw [← Finset.sum_Ico_consecutive (fun j ↦ (Nat.sqrt j : ℚ)) h1 h2, ih]
    have hblock : ∑ j ∈ Finset.Ico (a ^ 2) ((a + 1) ^ 2), (Nat.sqrt j : ℚ) =
        ((2 * a + 1 : ℕ) : ℚ) * (a : ℚ) := by
      have hcongr : ∑ j ∈ Finset.Ico (a ^ 2) ((a + 1) ^ 2), (Nat.sqrt j : ℚ) =
          ∑ _j ∈ Finset.Ico (a ^ 2) ((a + 1) ^ 2), (a : ℚ) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_Ico] at hj
        rw [← Nat.eq_sqrt'.mpr hj]
      rw [hcongr, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      have hdiff : (a + 1) ^ 2 - a ^ 2 = 2 * a + 1 := Nat.sub_eq_of_eq_add (by ring)
      rw [hdiff]
    rw [hblock]
    push_cast
    ring

/-- Closed-form evaluation of `∑ j ∈ Finset.Ico 1 n, (Nat.sqrt j : ℚ)` in terms of
`a = Nat.sqrt n`. -/
theorem sum_natSqrt_Ico (n : ℕ) :
    ∑ j ∈ Finset.Ico 1 n, (Nat.sqrt j : ℚ) =
      (n : ℚ) * (Nat.sqrt n : ℚ) -
        (Nat.sqrt n : ℚ) * ((Nat.sqrt n : ℚ) + 1 / 2) * ((Nat.sqrt n : ℚ) + 1) / 3 := by
  rcases Nat.eq_zero_or_pos (Nat.sqrt n) with ha0 | ha_pos
  · have hn0 : n = 0 := Nat.sqrt_eq_zero.mp ha0
    subst hn0
    simp
  have h1 : 1 ≤ (Nat.sqrt n) ^ 2 := Nat.one_le_pow 2 _ ha_pos
  have h2 : (Nat.sqrt n) ^ 2 ≤ n := Nat.sqrt_le' n
  rw [← Finset.sum_Ico_consecutive (fun j ↦ (Nat.sqrt j : ℚ)) h1 h2, sum_natSqrt_Ico_sq]
  have htail : ∑ j ∈ Finset.Ico ((Nat.sqrt n) ^ 2) n, (Nat.sqrt j : ℚ) =
      ((n - (Nat.sqrt n) ^ 2 : ℕ) : ℚ) * (Nat.sqrt n : ℚ) := by
    have hcongr : ∑ j ∈ Finset.Ico ((Nat.sqrt n) ^ 2) n, (Nat.sqrt j : ℚ) =
        ∑ _j ∈ Finset.Ico ((Nat.sqrt n) ^ 2) n, (Nat.sqrt n : ℚ) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      have hlt : j < (Nat.sqrt n + 1) ^ 2 := hj.2.trans (Nat.lt_succ_sqrt' n)
      rw [← Nat.eq_sqrt'.mpr ⟨hj.1, hlt⟩]
    rw [hcongr, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  rw [htail, Nat.cast_sub h2]
  push_cast
  ring

/-- Closed-form evaluation of `∑ j ∈ Finset.Ico 1 n, (⌊Real.sqrt j⌋ : ℚ)` in terms of
`a = ⌊Real.sqrt n⌋`. -/
theorem sum_floor_sqrt_Ico (n : ℕ) :
    ∑ j ∈ Finset.Ico 1 n, (⌊Real.sqrt (j : ℝ)⌋ : ℚ) =
      (n : ℚ) * (⌊Real.sqrt (n : ℝ)⌋ : ℚ) -
        (⌊Real.sqrt (n : ℝ)⌋ : ℚ) * ((⌊Real.sqrt (n : ℝ)⌋ : ℚ) + 1 / 2) *
          ((⌊Real.sqrt (n : ℝ)⌋ : ℚ) + 1) / 3 := by
  have hsum : ∑ j ∈ Finset.Ico 1 n, (⌊Real.sqrt (j : ℝ)⌋ : ℚ) =
      ∑ j ∈ Finset.Ico 1 n, (Nat.sqrt j : ℚ) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [floor_real_sqrt_natCast j, Int.cast_natCast]
  rw [hsum, floor_real_sqrt_natCast n, Int.cast_natCast, sum_natSqrt_Ico]

/-- Sum of integer square roots `∑_{j=1}^{⌊n/4⌋} ⌊√(jn)⌋`. -/
def floorSqrtSum (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 (n / 4), Nat.sqrt (j * n)

/-- Definitional unfolding lemma for `floorSqrtSum`. -/
theorem floorSqrtSum_def (n : ℕ) :
    floorSqrtSum n = ∑ j ∈ Finset.Icc 1 (n / 4), Nat.sqrt (j * n) :=
  rfl

/-- `floorSqrtSum n` written in `ℤ` as a sum of floors of `Real.sqrt`. -/
theorem floorSqrtSum_eq_sum_floor_real_sqrt (n : ℕ) :
    (floorSqrtSum n : ℤ) =
      ∑ j ∈ Finset.Icc 1 (n / 4), ⌊Real.sqrt ((j * n : ℕ) : ℝ)⌋ := by
  rw [floorSqrtSum_def, Nat.cast_sum]
  exact Finset.sum_congr rfl fun j _ ↦ (floor_real_sqrt_natCast (j * n)).symm

/-- `floorSqrtSum n` written in `ℚ` as a sum of floors of `Real.sqrt`. -/
theorem floorSqrtSum_eq_sum_floor_real_sqrt_rat (n : ℕ) :
    (floorSqrtSum n : ℚ) =
      ∑ j ∈ Finset.Icc 1 (n / 4), (⌊Real.sqrt ((j * n : ℕ) : ℝ)⌋ : ℚ) := by
  have h := congrArg (Int.cast (R := ℚ)) (floorSqrtSum_eq_sum_floor_real_sqrt n)
  simpa using h

/-- The arithmetic defect `f(n) = F(n) - (n² - 1) / 12` measuring the discrepancy from
Bouniakowski's identity. -/
def bouniakowskiDefect (n : ℕ) : ℚ :=
  (floorSqrtSum n : ℚ) - ((n : ℚ) ^ 2 - 1) / 12

/-- Definitional unfolding lemma for `bouniakowskiDefect`. -/
theorem bouniakowskiDefect_def (n : ℕ) :
    bouniakowskiDefect n = (floorSqrtSum n : ℚ) - ((n : ℚ) ^ 2 - 1) / 12 :=
  rfl

/-- `bouniakowskiDefect n` expressed directly via floors of `Real.sqrt`. -/
theorem bouniakowskiDefect_eq_sum_floor_real_sqrt (n : ℕ) :
    bouniakowskiDefect n =
      (∑ j ∈ Finset.Icc 1 (n / 4), (⌊Real.sqrt ((j * n : ℕ) : ℝ)⌋ : ℚ)) -
        ((n : ℚ) ^ 2 - 1) / 12 := by
  rw [bouniakowskiDefect_def, floorSqrtSum_eq_sum_floor_real_sqrt_rat]

/-- Count of integers `1 ≤ k ≤ 2⌊n/4⌋ - 1` such that `n ∣ k²`. -/
def sqDivCount (n : ℕ) : ℕ :=
  #{k ∈ Finset.Icc 1 (2 * (n / 4) - 1) | n ∣ k ^ 2}

/-- Definitional unfolding lemma for `sqDivCount`. -/
theorem sqDivCount_def (n : ℕ) :
    sqDivCount n = #{k ∈ Finset.Icc 1 (2 * (n / 4) - 1) | n ∣ k ^ 2} :=
  rfl

private lemma sq_mul_dvd_sq_iff {P Q k : ℕ} (hP : Squarefree P) :
    P * Q ^ 2 ∣ k ^ 2 ↔ P * Q ∣ k := by
  constructor
  · intro hk
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    rcases eq_or_ne Q 0 with rfl | hQ0
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        zero_dvd_iff, sq_eq_zero_iff] at hk
      exact absurd hk hk0
    have hP0 : P ≠ 0 := hP.ne_zero
    have hPQ0 : P * Q ≠ 0 := mul_ne_zero hP0 hQ0
    have hPQ2 : P * Q ^ 2 ≠ 0 := mul_ne_zero hP0 (pow_ne_zero 2 hQ0)
    rw [← Nat.factorization_le_iff_dvd hPQ0 hk0]
    intro p
    have hle := (Nat.factorization_le_iff_dvd hPQ2 (pow_ne_zero 2 hk0)).mpr hk p
    simp only [Nat.factorization_mul hP0 (pow_ne_zero 2 hQ0), Nat.factorization_pow,
      Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hle
    rw [Nat.factorization_mul hP0 hQ0, Finsupp.coe_add, Pi.add_apply]
    have hP1 : P.factorization p ≤ 1 := hP.natFactorization_le_one p
    omega
  · rintro ⟨t, rfl⟩
    exact ⟨P * t ^ 2, by ring⟩

/-- If `4 ∤ n` and `n = P * Q²`, then `Q` is odd. -/
theorem odd_of_not_four_dvd_eq_mul_sq {n P Q : ℕ}
    (h4 : ¬ 4 ∣ n) (hn_eq : n = P * Q ^ 2) : Odd Q := by
  rw [Nat.odd_iff]
  by_contra hmod
  have h2 : 2 ∣ Q := Nat.dvd_of_mod_eq_zero (by omega)
  rcases h2 with ⟨q, rfl⟩
  apply h4
  rw [hn_eq]
  exact ⟨P * q ^ 2, by ring⟩

/-- Evaluation of `sqDivCount n` when `4 ∤ n` and `n = P * Q²` with `P` squarefree:
`sqDivCount n = (Q - 1) / 2`. -/
theorem sqDivCount_eq_of_not_four_dvd {n P Q : ℕ}
    (hn : 0 < n) (h4 : ¬ 4 ∣ n) (hP : Squarefree P) (hn_eq : n = P * Q ^ 2) :
    sqDivCount n = (Q - 1) / 2 := by
  have hodd : Odd Q := odd_of_not_four_dvd_eq_mul_sq h4 hn_eq
  have hP0 : 0 < P := Nat.pos_of_ne_zero hP.ne_zero
  have hQ0 : 0 < Q := by
    by_contra hle
    have hQeq : Q = 0 := by omega
    simp [hQeq] at hn_eq
    omega
  rw [sqDivCount_def]
  rcases lt_or_ge n 4 with hn4 | hn4
  · have hdiv0 : n / 4 = 0 := Nat.div_eq_of_lt hn4
    have hQ2 : Q ^ 2 ≤ 3 := by
      have h1 : Q ^ 2 ≤ P * Q ^ 2 := Nat.le_mul_of_pos_left (Q ^ 2) hP0
      omega
    have hQ1 : Q = 1 := by nlinarith
    rw [hdiv0, hQ1]
    simp
  · have hn5 : 5 ≤ n := by
      have : n % 4 ≠ 0 := fun hm ↦ h4 (Nat.dvd_of_mod_eq_zero hm)
      omega
    have hrem_bd : n % 4 + 2 ≤ P * Q := by
      have hmod : n % 4 < 4 := Nat.mod_lt n (by decide)
      have hQmod : Q % 2 = 1 := Nat.odd_iff.mp hodd
      rcases lt_or_ge Q 5 with hQlt5 | hQge5
      · have hQ13 : Q = 1 ∨ Q = 3 := by omega
        rcases hQ13 with rfl | rfl
        · simp only [one_pow, mul_one] at hn_eq ⊢
          omega
        · rcases eq_or_ne P 1 with rfl | hPne1
          · rw [one_mul] at hn_eq
            have hn9 : n = 9 := by norm_num at hn_eq; exact hn_eq
            subst hn9
            decide
          · have hP2 : 2 ≤ P := by omega
            nlinarith
      · nlinarith
    have hPQ_pos : 0 < P * Q := Nat.mul_pos hP0 hQ0
    have hQeven : 2 * ((Q - 1) / 2) = Q - 1 := by
      have hQmod : Q % 2 = 1 := Nat.odd_iff.mp hodd
      omega
    have hset : {k ∈ Finset.Icc 1 (2 * (n / 4) - 1) | n ∣ k ^ 2} =
        Finset.image (fun t ↦ (t + 1) * (P * Q)) (Finset.range ((Q - 1) / 2)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨⟨hk1, hk2⟩, hdvd⟩
        rw [hn_eq, sq_mul_dvd_sq_iff hP] at hdvd
        rcases hdvd with ⟨m, rfl⟩
        have hm0 : 0 < m := by
          rcases Nat.eq_zero_or_pos m with rfl | hmpos
          · simp at hk1
          · exact hmpos
        refine ⟨m - 1, ?_, by rw [Nat.sub_add_cancel hm0, mul_comm]⟩
        by_contra hge
        have hm_ge : (Q - 1) / 2 + 1 ≤ m := by omega
        have h2m : Q + 1 ≤ 2 * m := by omega
        have hbig : n < 2 * (P * Q * m) := by
          calc
            n = P * Q * Q := by rw [hn_eq]; ring
            _ < P * Q * (Q + 1) := by nlinarith
            _ ≤ P * Q * (2 * m) := Nat.mul_le_mul_left _ h2m
            _ = 2 * (P * Q * m) := by ring
        omega
      · rintro ⟨t, ht, rfl⟩
        have ht2 : 2 * (t + 1) ≤ Q - 1 := by omega
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · exact Nat.mul_pos (Nat.succ_pos t) hPQ_pos
        · have hle1 : 2 * ((t + 1) * (P * Q)) + P * Q ≤ n := by
            calc
              2 * ((t + 1) * (P * Q)) + P * Q = (2 * (t + 1) + 1) * (P * Q) := by ring
              _ ≤ Q * (P * Q) := Nat.mul_le_mul_right _ (by omega)
              _ = n := by rw [hn_eq]; ring
          have hdivmod : 4 * (n / 4) + n % 4 = n := Nat.div_add_mod n 4
          omega
        · rw [hn_eq, sq_mul_dvd_sq_iff hP]
          exact ⟨t + 1, by ring⟩
    rw [hset, Finset.card_image_of_injective]
    · exact Finset.card_range _
    · intro a b hab
      have h1 : a + 1 = b + 1 := Nat.eq_of_mul_eq_mul_right hPQ_pos hab
      omega

/-- Rational version of `sqDivCount_eq_of_not_four_dvd`:
`(sqDivCount n : ℚ) = ((Q : ℚ) - 1) / 2`. -/
theorem sqDivCount_eq_of_not_four_dvd_rat {n P Q : ℕ}
    (hn : 0 < n) (h4 : ¬ 4 ∣ n) (hP : Squarefree P) (hn_eq : n = P * Q ^ 2) :
    (sqDivCount n : ℚ) = ((Q : ℚ) - 1) / 2 := by
  have hodd : Odd Q := odd_of_not_four_dvd_eq_mul_sq h4 hn_eq
  have hQ0 : 0 < Q := by
    by_contra hle
    have hQeq : Q = 0 := by omega
    simp [hQeq] at hn_eq
    omega
  rw [sqDivCount_eq_of_not_four_dvd hn h4 hP hn_eq]
  have hQmod : Q % 2 = 1 := Nat.odd_iff.mp hodd
  have h2div : 2 * ((Q - 1) / 2) = Q - 1 := by omega
  have hq : (2 : ℚ) * (((Q - 1) / 2 : ℕ) : ℚ) = ((Q - 1 : ℕ) : ℚ) := by
    exact_mod_cast h2div
  rw [Nat.cast_sub hQ0] at hq
  push_cast at hq
  linarith

/-- Evaluation of `sqDivCount n` when `0 < n` and `n = 4 * P * Q²` with `P` squarefree:
`sqDivCount n = Q - 1`. -/
theorem sqDivCount_eq_of_four_mul {n P Q : ℕ}
    (hn : 0 < n) (hP : Squarefree P) (hn_eq : n = 4 * P * Q ^ 2) :
    sqDivCount n = Q - 1 := by
  have hP_pos : 0 < P := Nat.pos_of_ne_zero hP.ne_zero
  have hQ_pos : 0 < Q := by
    by_contra hle
    have hQ0 : Q = 0 := by omega
    simp [hQ0] at hn_eq
    omega
  have h2PQ : 0 < 2 * P * Q := Nat.mul_pos (Nat.mul_pos (by decide) hP_pos) hQ_pos
  have hdiv4 : n / 4 = P * Q ^ 2 := by
    rw [hn_eq, mul_assoc, Nat.mul_div_right _ (by decide)]
  have hdiv_pos : 0 < n / 4 := by
    rw [hdiv4]
    exact Nat.mul_pos hP_pos (pow_pos hQ_pos 2)
  have hset : {k ∈ Finset.Icc 1 (2 * (n / 4) - 1) | n ∣ k ^ 2} =
      Finset.image (fun t ↦ (t + 1) * (2 * P * Q)) (Finset.range (Q - 1)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    have hnp : n = P * (2 * Q) ^ 2 := by rw [hn_eq]; ring
    constructor
    · rintro ⟨⟨hk1, hk2⟩, hdvd⟩
      rw [hnp, sq_mul_dvd_sq_iff hP] at hdvd
      rcases hdvd with ⟨m, rfl⟩
      have hm0 : 0 < m := by
        rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · simp at hk1
        · exact hmpos
      have hm_lt : m < Q := by
        have hlt : (P * (2 * Q)) * m < (P * (2 * Q)) * Q := by
          have h2lt : P * (2 * Q) * m < 2 * (n / 4) := by omega
          calc
            (P * (2 * Q)) * m = P * (2 * Q) * m := rfl
            _ < 2 * (n / 4) := h2lt
            _ = (P * (2 * Q)) * Q := by rw [hdiv4]; ring
        exact Nat.lt_of_mul_lt_mul_left hlt
      refine ⟨m - 1, by omega, ?_⟩
      rw [Nat.sub_add_cancel hm0]
      ring
    · rintro ⟨t, ht, rfl⟩
      have htQ : t + 1 < Q := by omega
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · exact Nat.mul_pos (Nat.succ_pos t) h2PQ
      · have hlt : (t + 1) * (2 * P * Q) < Q * (2 * P * Q) :=
          Nat.mul_lt_mul_of_pos_right htQ h2PQ
        have h2PQ2 : Q * (2 * P * Q) = 2 * (n / 4) := by
          rw [hdiv4]
          ring
        omega
      · rw [hnp, sq_mul_dvd_sq_iff hP]
        exact ⟨t + 1, by ring⟩
  rw [sqDivCount_def, hset, Finset.card_image_of_injective]
  · exact Finset.card_range _
  · intro a b hab
    have h1 : a + 1 = b + 1 := Nat.eq_of_mul_eq_mul_right h2PQ hab
    omega

/-- Rational version of `sqDivCount_eq_of_four_mul`: `(sqDivCount n : ℚ) = Q - 1`. -/
theorem sqDivCount_eq_of_four_mul_rat {n P Q : ℕ}
    (hn : 0 < n) (hP : Squarefree P) (hn_eq : n = 4 * P * Q ^ 2) :
    (sqDivCount n : ℚ) = (Q : ℚ) - 1 := by
  have hQ_pos : 0 < Q := by
    by_contra hle
    have hQ0 : Q = 0 := by omega
    simp [hQ0] at hn_eq
    omega
  rw [sqDivCount_eq_of_four_mul hn hP hn_eq, Nat.cast_sub hQ_pos, Nat.cast_one]

private lemma Icc_one_succ (m : ℕ) :
    Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
  ext x
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

private lemma sum_Icc_two_mul_sq (ν : ℕ) :
    ∑ k ∈ Finset.Icc 1 (2 * ν), (k : ℚ) ^ 2 =
      (ν : ℚ) * (8 * (ν : ℚ) ^ 2 + 6 * (ν : ℚ) + 1) / 3 := by
  induction ν with
  | zero => simp
  | succ ν ih =>
    have hsplit : Finset.Icc 1 (2 * (ν + 1)) =
        insert (2 * ν + 2) (insert (2 * ν + 1) (Finset.Icc 1 (2 * ν))) := by
      have ha : 2 * (ν + 1) = (2 * ν + 1) + 1 := by omega
      rw [ha, Icc_one_succ (2 * ν + 1), Icc_one_succ (2 * ν)]
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih]
    push_cast
    ring

private lemma pred_sq_div_add_ite {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k) :
    (k ^ 2 - 1) / n + (if n ∣ k ^ 2 then 1 else 0) = k ^ 2 / n := by
  have hk2 : 1 ≤ k ^ 2 := Nat.one_le_pow 2 k hk
  by_cases hdvd : n ∣ k ^ 2
  · simp only [hdvd, ↓reduceIte]
    rcases hdvd with ⟨m, hm⟩
    have hm_pos : 0 < m := by
      by_contra hm0
      have hmeq : m = 0 := by omega
      rw [hmeq, mul_zero] at hm
      omega
    have hk_div : k ^ 2 / n = m := by rw [hm, Nat.mul_div_right _ hn]
    have hsub : k ^ 2 - 1 = n * (m - 1) + (n - 1) := by
      have : n * m = n * (m - 1) + n := by
        calc
          n * m = n * (m - 1 + 1) := by rw [Nat.sub_add_cancel hm_pos]
          _ = n * (m - 1) + n := by ring
      omega
    have hlt_n : n - 1 < n := by omega
    have hpred_div : (k ^ 2 - 1) / n = m - 1 := by
      rw [hsub, Nat.mul_add_div hn, Nat.div_eq_of_lt hlt_n, add_zero]
    rw [hk_div, hpred_div]
    omega
  · simp only [hdvd, ↓reduceIte, add_zero]
    have hrem_pos : 0 < k ^ 2 % n := Nat.pos_of_ne_zero fun h0 ↦ hdvd (Nat.dvd_of_mod_eq_zero h0)
    have hrem_lt : k ^ 2 % n < n := Nat.mod_lt _ hn
    have hdivmod : n * (k ^ 2 / n) + k ^ 2 % n = k ^ 2 := Nat.div_add_mod (k ^ 2) n
    have hsub : k ^ 2 - 1 = n * (k ^ 2 / n) + (k ^ 2 % n - 1) := by omega
    have hlt_rem : k ^ 2 % n - 1 < n := by omega
    rw [hsub, Nat.mul_add_div hn, Nat.div_eq_of_lt hlt_rem, add_zero]

private lemma floorSqrtSum_common {n : ℕ} (hn : 0 < n) :
    (floorSqrtSum n : ℚ) =
      2 * ((n / 4 : ℕ) : ℚ) ^ 2 -
        ((n / 4 : ℕ) : ℚ) / (3 * n) *
          (8 * ((n / 4 : ℕ) : ℚ) ^ 2 + 6 * ((n / 4 : ℕ) : ℚ) + 1) +
        (#{k ∈ Finset.Icc 1 (2 * (n / 4)) | n ∣ k ^ 2} : ℚ) +
        (∑ k ∈ Finset.Icc 1 (2 * (n / 4)), ((k ^ 2 % n : ℕ) : ℚ)) / n := by
  set ν := n / 4
  rcases eq_or_ne ν 0 with hν0 | hν0
  · have hν0' : n / 4 = 0 := hν0
    simp [floorSqrtSum_def, ν, hν0']
  have hn_ge : 4 * ν ≤ n := Nat.mul_div_le n 4
  have hn_lt : n < 4 * ν + 4 := by
    have := Nat.div_add_mod n 4
    have := Nat.mod_lt n (by decide : 0 < 4)
    omega
  have hsqrt_le : ∀ j ∈ Finset.Icc 1 ν, Nat.sqrt (j * n) ≤ 2 * ν := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hjn : j * n < (2 * ν + 1) ^ 2 := by
      calc
        j * n ≤ ν * n := Nat.mul_le_mul_right n hj.2
        _ ≤ ν * (4 * ν + 3) := Nat.mul_le_mul_left ν (by omega)
        _ < (2 * ν + 1) ^ 2 := by nlinarith
    have hlt := Nat.sqrt_lt'.mpr hjn
    omega
  have hid : ∀ j ∈ Finset.Icc 1 ν,
      Nat.sqrt (j * n) = ∑ k ∈ Finset.Icc 1 (2 * ν), if k ≤ Nat.sqrt (j * n) then 1 else 0 := by
    intro j hj
    have hm : Nat.sqrt (j * n) ≤ 2 * ν := hsqrt_le j hj
    rw [Finset.sum_boole]
    have hf : {x ∈ Finset.Icc 1 (2 * ν) | x ≤ Nat.sqrt (j * n)} =
        Finset.Icc 1 (Nat.sqrt (j * n)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hf, Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_id]
  have hdouble : floorSqrtSum n =
      ∑ k ∈ Finset.Icc 1 (2 * ν), #{j ∈ Finset.Icc 1 ν | k ^ 2 ≤ j * n} := by
    rw [floorSqrtSum_def]
    calc
      ∑ j ∈ Finset.Icc 1 ν, Nat.sqrt (j * n)
        = ∑ j ∈ Finset.Icc 1 ν, ∑ k ∈ Finset.Icc 1 (2 * ν),
            if k ≤ Nat.sqrt (j * n) then 1 else 0 := Finset.sum_congr rfl hid
      _ = ∑ k ∈ Finset.Icc 1 (2 * ν), ∑ j ∈ Finset.Icc 1 ν,
            if k ≤ Nat.sqrt (j * n) then 1 else 0 := Finset.sum_comm
      _ = ∑ k ∈ Finset.Icc 1 (2 * ν), #{j ∈ Finset.Icc 1 ν | k ^ 2 ≤ j * n} := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_boole]
        simp only [Nat.cast_id, Nat.le_sqrt']
  have hcard_k : ∀ k ∈ Finset.Icc 1 (2 * ν),
      #{j ∈ Finset.Icc 1 ν | k ^ 2 ≤ j * n} + (k ^ 2 - 1) / n = ν := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk2 : 1 ≤ k ^ 2 := Nat.one_le_pow 2 k hk.1
    have hlt_ν : (k ^ 2 - 1) / n < ν := by
      refine Nat.div_lt_of_lt_mul ?_
      calc
        k ^ 2 - 1 < k ^ 2 := Nat.sub_lt hk2 Nat.one_pos
        _ ≤ (2 * ν) ^ 2 := Nat.pow_le_pow_left hk.2 2
        _ = 4 * ν * ν := by ring
        _ ≤ n * ν := Nat.mul_le_mul_right ν hn_ge
    have hcomp : {j ∈ Finset.Icc 1 ν | ¬ k ^ 2 ≤ j * n} = Finset.Icc 1 ((k ^ 2 - 1) / n) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc, not_le]
      constructor
      · rintro ⟨⟨hj1, _⟩, hj2⟩
        refine ⟨hj1, (Nat.le_div_iff_mul_le hn).mpr ?_⟩
        omega
      · rintro ⟨hj1, hj2⟩
        refine ⟨⟨hj1, le_trans hj2 hlt_ν.le⟩, ?_⟩
        have hmul : j * n ≤ k ^ 2 - 1 := (Nat.le_div_iff_mul_le hn).mp hj2
        omega
    have hpart :=
      Finset.card_filter_add_card_filter_not (fun j ↦ k ^ 2 ≤ j * n) (s := Finset.Icc 1 ν)
    rw [hcomp, Nat.card_Icc, Nat.card_Icc] at hpart
    simpa using hpart
  have hsum_q : (floorSqrtSum n : ℚ) =
      ∑ k ∈ Finset.Icc 1 (2 * ν), ((ν : ℚ) - (((k ^ 2 - 1) / n : ℕ) : ℚ)) := by
    rw [hdouble, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hq : (#{j ∈ Finset.Icc 1 ν | k ^ 2 ≤ j * n} : ℚ) + (((k ^ 2 - 1) / n : ℕ) : ℚ) = ν := by
      exact_mod_cast hcard_k k hk
    linarith
  have hterm_q : ∀ k ∈ Finset.Icc 1 (2 * ν),
      (ν : ℚ) - (((k ^ 2 - 1) / n : ℕ) : ℚ) =
        (ν : ℚ) - (k : ℚ) ^ 2 / n + (if n ∣ k ^ 2 then (1 : ℚ) else 0) +
          ((k ^ 2 % n : ℕ) : ℚ) / n := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hnat : ((k ^ 2 - 1) / n : ℕ) + (if n ∣ k ^ 2 then 1 else 0) = k ^ 2 / n :=
      pred_sq_div_add_ite hn hk.1
    have hq1 : (((k ^ 2 - 1) / n : ℕ) : ℚ) + (if n ∣ k ^ 2 then (1 : ℚ) else 0) =
        ((k ^ 2 / n : ℕ) : ℚ) := by
      have hcast := congrArg (Nat.cast (R := ℚ)) hnat
      push_cast at hcast
      split_ifs at hcast ⊢ <;> simpa using hcast
    have hdivmod : ((k ^ 2 / n : ℕ) : ℚ) * n + ((k ^ 2 % n : ℕ) : ℚ) = (k : ℚ) ^ 2 := by
      exact_mod_cast Nat.div_add_mod' (k ^ 2) n
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hq2 : ((k ^ 2 / n : ℕ) : ℚ) = (k : ℚ) ^ 2 / n - ((k ^ 2 % n : ℕ) : ℚ) / n := by
      field_simp
      linarith
    linarith
  rw [hsum_q, Finset.sum_congr rfl hterm_q]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
    nsmul_eq_mul]
  have hcard_2nu : ((2 * ν + 1 - 1 : ℕ) : ℚ) = 2 * (ν : ℚ) := by
    have : 2 * ν + 1 - 1 = 2 * ν := by omega
    rw [this]
    push_cast
    ring
  have hsum_sq : (∑ k ∈ Finset.Icc 1 (2 * ν), (k : ℚ) ^ 2 / n) =
      (ν : ℚ) / (3 * n) * (8 * (ν : ℚ) ^ 2 + 6 * (ν : ℚ) + 1) := by
    rw [← Finset.sum_div, sum_Icc_two_mul_sq]
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp
  have hsum_rem : (∑ k ∈ Finset.Icc 1 (2 * ν), ((k ^ 2 % n : ℕ) : ℚ) / n) =
      (∑ k ∈ Finset.Icc 1 (2 * ν), ((k ^ 2 % n : ℕ) : ℚ)) / n := by
    rw [← Finset.sum_div]
  have hsum_dvd : (∑ k ∈ Finset.Icc 1 (2 * ν), (if n ∣ k ^ 2 then (1 : ℚ) else 0)) =
      (#{k ∈ Finset.Icc 1 (2 * ν) | n ∣ k ^ 2} : ℚ) := by
    rw [Finset.sum_boole]
  rw [hcard_2nu, hsum_sq, hsum_rem, hsum_dvd]
  ring

private lemma not_dvd_two_mul_div_sq {n : ℕ} (h4 : ¬ 4 ∣ n) (hnu : 0 < n / 4) :
    ¬ n ∣ (2 * (n / 4)) ^ 2 := by
  set ν := n / 4
  have hrem_pos : 0 < n % 4 := Nat.pos_of_ne_zero fun h0 ↦ h4 (Nat.dvd_of_mod_eq_zero h0)
  have hrem_lt : n % 4 < 4 := Nat.mod_lt n (by decide)
  have hdivmod : 4 * ν + n % 4 = n := Nat.div_add_mod n 4
  set ν' := ν - 1
  have hνeq : ν = ν' + 1 := by omega
  have hr : n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  have hlo : (ν - 1) * n < (2 * ν) ^ 2 := by
    rw [show ν - 1 = ν' from rfl, hνeq]
    rcases hr with hr | hr | hr <;> nlinarith
  have hhi : (2 * ν) ^ 2 < ν * n := by nlinarith
  rintro ⟨m, hm⟩
  rw [hm] at hlo hhi
  have hm1 : ν - 1 < m := by nlinarith
  have hm2 : m < ν := by nlinarith
  omega

/-- Closed-form identity for `floorSqrtSum n` when `4 ∤ n` and `n = P * Q²` with `P` squarefree. -/
theorem floorSqrtSum_eq_of_not_four_dvd {n P Q : ℕ}
    (hn : 0 < n) (h4 : ¬ 4 ∣ n) (hP : Squarefree P) (hn_eq : n = P * Q ^ 2) :
    (floorSqrtSum n : ℚ) =
      2 * ((n / 4 : ℕ) : ℚ) ^ 2 -
        ((n / 4 : ℕ) : ℚ) / (3 * n) *
          (8 * ((n / 4 : ℕ) : ℚ) ^ 2 + 6 * ((n / 4 : ℕ) : ℚ) + 1) +
        ((Q : ℚ) - 1) / 2 +
        (∑ k ∈ Finset.Icc 1 (2 * (n / 4)), ((k ^ 2 % n : ℕ) : ℚ)) / n := by
  rw [floorSqrtSum_common hn]
  have hcard : #{k ∈ Finset.Icc 1 (2 * (n / 4)) | n ∣ k ^ 2} = sqDivCount n := by
    rcases eq_or_ne (n / 4) 0 with h0 | hpos
    · simp [sqDivCount_def, h0]
    · have hnu : 0 < n / 4 := Nat.pos_of_ne_zero hpos
      have hsplit : Finset.Icc 1 (2 * (n / 4)) =
          insert (2 * (n / 4)) (Finset.Icc 1 (2 * (n / 4) - 1)) := by
        have h2 : 2 * (n / 4) = (2 * (n / 4) - 1) + 1 := by omega
        conv_lhs => rw [h2]
        rw [Icc_one_succ, ← h2]
      have hdvd_not := not_dvd_two_mul_div_sq h4 hnu
      rw [sqDivCount_def, hsplit, Finset.filter_insert]
      simp [hdvd_not]
  rw [hcard, sqDivCount_eq_of_not_four_dvd_rat hn h4 hP hn_eq]

/-- Closed-form identity for `floorSqrtSum (4 * ν)` when `ν = Pbar * Qbar²` with `Pbar`
squarefree. -/
theorem floorSqrtSum_four_mul_eq {ν Pbar Qbar : ℕ}
    (hν : 0 < ν) (hP : Squarefree Pbar) (hν_eq : ν = Pbar * Qbar ^ 2) :
    (floorSqrtSum (4 * ν) : ℚ) =
      4 / 3 * (ν : ℚ) ^ 2 - (ν : ℚ) / 2 - 1 / 12 + (Qbar : ℚ) +
        (∑ k ∈ Finset.Icc 1 (2 * ν), ((k ^ 2 % (4 * ν) : ℕ) : ℚ)) / (4 * ν) := by
  have hn : 0 < 4 * ν := Nat.mul_pos (by decide) hν
  have hn_eq : 4 * ν = 4 * Pbar * Qbar ^ 2 := by rw [hν_eq, mul_assoc]
  have hdiv4 : (4 * ν) / 4 = ν := Nat.mul_div_right ν (by decide)
  have hcard : #{k ∈ Finset.Icc 1 (2 * ((4 * ν) / 4)) | 4 * ν ∣ k ^ 2} =
      sqDivCount (4 * ν) + 1 := by
    have hsplit : Finset.Icc 1 (2 * ν) = insert (2 * ν) (Finset.Icc 1 (2 * ν - 1)) := by
      have h2 : 2 * ν = (2 * ν - 1) + 1 := by omega
      conv_lhs => rw [h2]
      rw [Icc_one_succ, ← h2]
    have hdvd_top : 4 * ν ∣ (2 * ν) ^ 2 := ⟨ν, by ring⟩
    have hnotmem : 2 * ν ∉ {k ∈ Finset.Icc 1 (2 * ν - 1) | 4 * ν ∣ k ^ 2} := by
      simp only [Finset.mem_filter, Finset.mem_Icc, not_and]
      intro h1 _
      omega
    rw [hdiv4, sqDivCount_def, hdiv4, hsplit, Finset.filter_insert]
    simp [hdvd_top, Finset.card_insert_of_notMem hnotmem]
  rw [floorSqrtSum_common hn, hcard, Nat.cast_add, Nat.cast_one,
    sqDivCount_eq_of_four_mul_rat hn hP hn_eq, hdiv4]
  have hν0 : (ν : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hν.ne'
  push_cast
  field_simp
  ring

/-- Formula for `bouniakowskiDefect n` when `4 ∤ n` and `n = P * Q²` with `P` squarefree. -/
theorem bouniakowskiDefect_eq_of_not_four_dvd {n P Q : ℕ}
    (hn : 0 < n) (h4 : ¬ 4 ∣ n) (hP : Squarefree P) (hn_eq : n = P * Q ^ 2) :
    bouniakowskiDefect n =
      2 * ((n / 4 : ℕ) : ℚ) ^ 2 -
        ((n / 4 : ℕ) : ℚ) / (3 * n) *
          (8 * ((n / 4 : ℕ) : ℚ) ^ 2 + 6 * ((n / 4 : ℕ) : ℚ) + 1) +
        ((Q : ℚ) - 1) / 2 - ((n : ℚ) ^ 2 - 1) / 12 +
        (∑ k ∈ Finset.Icc 1 (2 * (n / 4)), ((k ^ 2 % n : ℕ) : ℚ)) / n := by
  rw [bouniakowskiDefect_def, floorSqrtSum_eq_of_not_four_dvd hn h4 hP hn_eq]
  ring

/-- Simplified formula for `bouniakowskiDefect n` when `4 ∣ n` and `n / 4 = Pbar * Qbar²` with
`Pbar` squarefree. -/
theorem bouniakowskiDefect_eq_of_four_dvd {n Pbar Qbar : ℕ}
    (hn : 0 < n) (h4 : 4 ∣ n) (hP : Squarefree Pbar) (hdiv : n / 4 = Pbar * Qbar ^ 2) :
    bouniakowskiDefect n =
      -(n : ℚ) / 8 + (Qbar : ℚ) +
        (∑ k ∈ Finset.Icc 1 (n / 2), ((k ^ 2 % n : ℕ) : ℚ)) / n := by
  have hν : 0 < n / 4 := Nat.div_pos (Nat.le_of_dvd hn h4) (by decide)
  have hne : 4 * (n / 4) = n := Nat.mul_div_cancel' h4
  have hhalf : 2 * (n / 4) = n / 2 := by omega
  have hcast : 4 * ((n / 4 : ℕ) : ℚ) = (n : ℚ) := by exact_mod_cast hne
  have h4eq := floorSqrtSum_four_mul_eq hν hP hdiv
  rw [hne, hhalf] at h4eq
  rw [hcast] at h4eq
  rw [bouniakowskiDefect_def, h4eq]
  have hnu_q : ((n / 4 : ℕ) : ℚ) = (n : ℚ) / 4 := by linarith
  rw [hnu_q]
  ring

/-- Concrete spot check: `bouniakowskiDefect 4 = 3 / 4`. -/
theorem bouniakowskiDefect_four : bouniakowskiDefect 4 = 3 / 4 := by
  rw [bouniakowskiDefect_def, floorSqrtSum_def]
  have h1 : (4 : ℕ) / 4 = 1 := by decide
  have h2 : Nat.sqrt (1 * 4) = 2 := by symm; rw [Nat.eq_sqrt']; norm_num
  rw [h1, Finset.Icc_self, Finset.sum_singleton, h2]
  norm_num

/-- Concrete spot check: `bouniakowskiDefect 5 = 0`. -/
theorem bouniakowskiDefect_five : bouniakowskiDefect 5 = 0 := by
  rw [bouniakowskiDefect_def, floorSqrtSum_def]
  have h1 : (5 : ℕ) / 4 = 1 := by decide
  have h2 : Nat.sqrt (1 * 5) = 2 := by symm; rw [Nat.eq_sqrt']; norm_num
  rw [h1, Finset.Icc_self, Finset.sum_singleton, h2]
  norm_num

/-- Concrete spot check: `bouniakowskiDefect 7 = -2`. -/
theorem bouniakowskiDefect_seven : bouniakowskiDefect 7 = -2 := by
  rw [bouniakowskiDefect_def, floorSqrtSum_def]
  have h1 : (7 : ℕ) / 4 = 1 := by decide
  have h2 : Nat.sqrt (1 * 7) = 2 := by symm; rw [Nat.eq_sqrt']; norm_num
  rw [h1, Finset.Icc_self, Finset.sum_singleton, h2]
  norm_num

/-- Concrete spot check: `sqDivCount 4 = 0`. -/
theorem sqDivCount_four : sqDivCount 4 = 0 := by
  rw [sqDivCount_def]
  decide

/-- Concrete spot check: `sqDivCount 9 = 1`. -/
theorem sqDivCount_nine : sqDivCount 9 = 1 := by
  rw [sqDivCount_def]
  decide

/-- Concrete spot check: `sqDivCount 16 = 1`. -/
theorem sqDivCount_sixteen : sqDivCount 16 = 1 := by
  rw [sqDivCount_def]
  decide

end Papers.arxiv_2510_04387
