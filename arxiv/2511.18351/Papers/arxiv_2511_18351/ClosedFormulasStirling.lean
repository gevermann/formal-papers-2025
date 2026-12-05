module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Voalaza Mahavily Romuald Aubert, Benjamin
   Randrianirina, "Explicit Formulas and Combinatorial Interpretation of Triangular Arrays",
   arXiv:2511.18351, https://arxiv.org/abs/2511.18351. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Stirling
public import Papers.arxiv_2511_18351.Defs
public import Papers.arxiv_2511_18351.LatticePaths

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring

/-!
# Closed Stirling Formulas for Affine GKP Triangular Arrays

Formalization of Section 4.2 (`a₁ = 0`, Stirling-first formulas, and the general matrix-product
Stirling expansion) and the Stirling-sum closed formulas of Section 4.3 (`b_{n,k} = b₁ k + b₀`) of
Aubert and Randrianirina, *Explicit Formulas and Combinatorial Interpretation of Triangular Arrays*
(`arXiv:2511.18351`). All results are proved over arbitrary commutative rings under standard Lean
axioms, using the canonical `PaperLib` degenerate falling factorial `degenerateDescFactorial` and
`Mathlib` Stirling numbers `Nat.stirlingFirst` and `Nat.stirlingSecond`.

## Main declarations

- **The case `a₁ = 0` and applications**: `a1zero_poly`, `a1zero`, `rWhitneyFirst_closed_stirling`,
  `b_one_a2_zero_inverse_closed`.
- **General matrix-product and double-sum Stirling expansions**: `tonerw2`, `tonerw2_double_sum`.
- **Six-parameter arrays with `b₂ = 0`**: `tnk2_of_a1_eq_zero`, `t_closed_stirling_sum`.
- **Non-vacuity checks**: `gkp_b_affine_witnesses_int`.

## Source correspondence

Source file:
`Explicit_Formulas_for_Triangular_Arrays_via_Weighted_Paths.tex`
(compiled lines 866--992):

- `Theorem \ref{a1zero}` (lines 885--894): `a1zero_poly`, `a1zero`.
- Section 4.2 `Application` (lines 895--920): `rWhitneyFirst_closed_stirling`,
  `b_one_a2_zero_inverse_closed`.
- `Corollary \ref{tonerw2}` (lines 921--955): `tonerw2`, `tonerw2_double_sum`.
- Section 4.3 `a₁ = 0` formula `\eqref{tnk2}` (lines 974--978, repaired with `(a₀ + a₂) ^ (j - k)`):
  `tnk2_of_a1_eq_zero`.
- Section 4.3 Spivey-type general double-sum theorem (lines 981--991): `t_closed_stirling_sum`.
-/

public section

namespace Papers.arxiv_2511_18351

open Finset Polynomial

/-! ### 1. The Case `a₁ = 0` and General Stirling Matrix Expansion -/

section CaseA1ZeroAndStirling

variable {R : Type*} [CommRing R]

private theorem prod_Icc_one_eq_prod_range {α : Type*} [CommMonoid α] (f : ℕ → α) (n : ℕ) :
    ∏ i ∈ Finset.Icc 1 n, f i = ∏ i ∈ Finset.range n, f (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_pos n), Finset.prod_range_succ, ih]

private theorem prod_range_add_natCast_mul_eq_sum_stirlingFirst (u v : R) (n : ℕ) :
    ∏ i ∈ Finset.range n, (u + (i : R) * v) =
      ∑ j ∈ Finset.range (n + 1), (Nat.stirlingFirst n j : R) * u ^ j * v ^ (n - j) := by
  have hdeg :
      ∏ i ∈ Finset.range n, (u + (i : R) * v) = degenerateDescFactorial (-v) u n := by
    rw [degenerateDescFactorial_def]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    ring
  rw [hdeg, degenerateDescFactorial_eq_sum_degenerateStirlingFirst]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [degenerateStirlingFirst_def, Nat.signedStirlingFirst_def, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_natCast, neg_eq_neg_one_mul v, mul_pow]
  have hsq : (-1 : R) ^ (n - j) * (-1 : R) ^ (n - j) = 1 := by
    rw [← mul_pow]
    norm_num
  calc ((-1 : R) ^ (n - j) * (Nat.stirlingFirst n j : R)) *
          ((-1 : R) ^ (n - j) * v ^ (n - j)) * u ^ j
      = ((-1 : R) ^ (n - j) * (-1 : R) ^ (n - j)) *
          ((Nat.stirlingFirst n j : R) * u ^ j * v ^ (n - j)) := by ring
    _ = (Nat.stirlingFirst n j : R) * u ^ j * v ^ (n - j) := by rw [hsq, one_mul]

/-- Row generating polynomial for unit-step GKP arrays with `a₁ = 0`. -/
theorem a1zero_poly {a₂ a₀ : R} {F : ℕ → ℕ → R}
    (hF : IsTriangularRec (gkpCoeff a₂ 0 a₀) (fun _ _ ↦ 1) F) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), C (F n k) * X ^ k =
      ∏ i ∈ Finset.Icc 1 n, (X + C (a₀ + a₂ * (i : R))) := by
  induction n with
  | zero =>
    simp [hF.1.1]
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_pos n), ← ih, Finset.sum_mul]
    simp_rw [mul_add, Finset.sum_add_distrib]
    have hmulX :
        ∑ k ∈ Finset.range (n + 1), C (F n k) * X ^ k * X =
          ∑ k ∈ Finset.range (n + 1), C (F n k) * X ^ (k + 1) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_assoc, ← pow_succ]
    have hmulC :
        ∑ k ∈ Finset.range (n + 1), C (F n k) * X ^ k * C (a₀ + a₂ * ((n + 1 : ℕ) : R)) =
          ∑ k ∈ Finset.range (n + 1),
            C ((a₀ + a₂ * ((n + 1 : ℕ) : R)) * F n k) * X ^ k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_right_comm, ← C_mul, mul_comm (F n k)]
    rw [hmulX, hmulC]
    have hshift :
        ∑ k ∈ Finset.range (n + 1), C (F n k) * X ^ (k + 1) =
          ∑ k ∈ Finset.range (n + 2),
            (if k = 0 then (0 : R[X]) else C (F n (k - 1)) * X ^ k) := by
      rw [Finset.sum_range_succ' _ (n + 1)]
      simp
    have hext :
        ∑ k ∈ Finset.range (n + 1), C ((a₀ + a₂ * ((n + 1 : ℕ) : R)) * F n k) * X ^ k =
          ∑ k ∈ Finset.range (n + 2),
            C ((a₀ + a₂ * ((n + 1 : ℕ) : R)) * F n k) * X ^ k := by
      rw [Finset.sum_range_succ _ (n + 1), hF.1.2 n (n + 1) n.lt_succ_self]
      simp
    rw [hshift, hext, ← Finset.sum_add_distrib]
    symm
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    cases k with
    | zero =>
      rw [hF.2.1 n, gkpCoeff_apply]
      simp only [Nat.cast_zero, mul_zero, add_zero, ↓reduceIte, zero_add]
      ring_nf
    | succ k =>
      rw [hF.2.2 n k, gkpCoeff_apply]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_one_sub_one, zero_mul, add_zero, one_mul,
        map_add, map_mul]
      ring

private theorem finsetSum_coeff {ι : Type*} (s : Finset ι) (f : ι → R[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  simp

/-- Explicit Stirling-first closed formula for unit-step GKP arrays with `a₁ = 0`. -/
theorem a1zero {a₂ a₀ : R} {F : ℕ → ℕ → R}
    (hF : IsTriangularRec (gkpCoeff a₂ 0 a₀) (fun _ _ ↦ 1) F) (n k : ℕ) :
    F n k =
      ∑ j ∈ Finset.Icc k n,
        (Nat.stirlingFirst n j : R) * (j.choose k : R) * a₂ ^ (n - j) * (a₀ + a₂) ^ (j - k) := by
  have hprod :
      ∏ i ∈ Finset.Icc 1 n, (X + C (a₀ + a₂ * (i : R))) =
        ∏ i ∈ Finset.range n, (X + C (a₀ + a₂) + (i : R[X]) * C a₂) := by
    rw [prod_Icc_one_eq_prod_range]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← C_eq_natCast, ← C_mul, add_assoc, ← C_add]
    congr 2
    push_cast
    ring
  have hexp :
      ∑ m ∈ Finset.range (n + 1), C (F n m) * X ^ m =
        ∑ j ∈ Finset.range (n + 1),
          (Nat.stirlingFirst n j : R[X]) * (X + C (a₀ + a₂)) ^ j * (C a₂) ^ (n - j) := by
    rw [a1zero_poly hF n, hprod, prod_range_add_natCast_mul_eq_sum_stirlingFirst]
  have hcoeff := congrArg (fun P : R[X] ↦ P.coeff k) hexp
  have hlhs :
      (∑ m ∈ Finset.range (n + 1), C (F n m) * (X : R[X]) ^ m).coeff k = F n k := by
    rw [finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_range]
    split_ifs with hkn
    · rfl
    · exact (hF.1.2 n k (by omega)).symm
  have hrhs_term : ∀ j : ℕ,
      ((Nat.stirlingFirst n j : R[X]) * (X + C (a₀ + a₂)) ^ j * (C a₂) ^ (n - j)).coeff k =
        if k ≤ j then
          (Nat.stirlingFirst n j : R) * (j.choose k : R) * a₂ ^ (n - j) * (a₀ + a₂) ^ (j - k)
        else 0 := by
    intro j
    rw [← C_eq_natCast, ← C_pow, mul_right_comm, ← C_mul, coeff_C_mul, add_pow,
      finsetSum_coeff]
    have hterm_eq : ∀ x : ℕ,
        (X ^ x * C (a₀ + a₂) ^ (j - x) * (j.choose x : R[X])).coeff k =
          if k = x then (j.choose k : R) * (a₀ + a₂) ^ (j - k) else 0 := by
      intro x
      rw [← C_eq_natCast, mul_assoc, mul_comm (X ^ x), ← C_pow, ← C_mul, coeff_C_mul, coeff_X_pow]
      split_ifs with hkx
      · subst hkx; ring
      · simp
    simp only [hterm_eq, Finset.sum_ite_eq, Finset.mem_range]
    by_cases hkj : k ≤ j
    · have hlt : k < j + 1 := Nat.lt_succ_of_le hkj
      simp only [hkj, hlt, ↓reduceIte]
      ring
    · have hnlt : ¬ k < j + 1 := by omega
      simp only [hkj, hnlt, ↓reduceIte, mul_zero]
  rw [hlhs, finsetSum_coeff] at hcoeff
  simp_rw [hrhs_term] at hcoeff
  rw [hcoeff]
  rcases le_or_gt k n with hkn | hnk
  · have hsub : Finset.Icc k n ⊆ Finset.range (n + 1) := by
      intro j hj
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2)
    symm
    calc ∑ j ∈ Finset.Icc k n,
          (Nat.stirlingFirst n j : R) * (j.choose k : R) * a₂ ^ (n - j) * (a₀ + a₂) ^ (j - k)
        = ∑ j ∈ Finset.Icc k n, if k ≤ j then
            (Nat.stirlingFirst n j : R) * (j.choose k : R) * a₂ ^ (n - j) * (a₀ + a₂) ^ (j - k)
            else 0 := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp [(Finset.mem_Icc.mp hj).1]
      _ = ∑ j ∈ Finset.range (n + 1), if k ≤ j then
            (Nat.stirlingFirst n j : R) * (j.choose k : R) * a₂ ^ (n - j) * (a₀ + a₂) ^ (j - k)
            else 0 := by
          refine Finset.sum_subset hsub fun j hj hnot ↦ ?_
          have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hjk : ¬ k ≤ j := fun hle ↦ hnot (Finset.mem_Icc.mpr ⟨hle, hjn⟩)
          simp [hjk]
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjk : ¬ k ≤ j := by omega
    simp [hjk]

/-- Signed `r`-Whitney numbers of the first kind via unsigned Stirling numbers of the first kind. -/
theorem rWhitneyFirst_closed_stirling (m r : R) (n k : ℕ) :
    rWhitneyFirst m r n k =
      ∑ j ∈ Finset.Icc k n,
        (-1 : R) ^ (n - k) * m ^ (n - j) * (Nat.stirlingFirst n j : R) * (j.choose k : R) *
          r ^ (j - k) := by
  rw [rWhitneyFirst_def, a1zero (gkpUnitArray_isTriangularRec (-m) 0 (m - r)) n k]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rcases Finset.mem_Icc.mp hj with ⟨hkj, hjn⟩
  have hadd : (m - r) + (-m) = -r := by ring
  rw [hadd, neg_eq_neg_one_mul m, mul_pow, neg_eq_neg_one_mul r, mul_pow]
  have hpow : (-1 : R) ^ (n - j) * (-1 : R) ^ (j - k) = (-1 : R) ^ (n - k) := by
    rw [← pow_add, show (n - j) + (j - k) = n - k by omega]
  calc (Nat.stirlingFirst n j : R) * (j.choose k : R) * ((-1 : R) ^ (n - j) * m ^ (n - j)) *
        ((-1 : R) ^ (j - k) * r ^ (j - k))
      = ((-1 : R) ^ (n - j) * (-1 : R) ^ (j - k)) * m ^ (n - j) *
          (Nat.stirlingFirst n j : R) * (j.choose k : R) * r ^ (j - k) := by ring
    _ = (-1 : R) ^ (n - k) * m ^ (n - j) * (Nat.stirlingFirst n j : R) * (j.choose k : R) *
          r ^ (j - k) := by rw [hpow]

/-- Closed Stirling-first formula for the inverse array of `gkpUnitArray 0 a₁ a₀`. -/
theorem b_one_a2_zero_inverse_closed {a₁ a₀ : R} {H : ℕ → ℕ → R}
    (hH : IsTriangularRec (gkpCoeff (-a₁) 0 (a₁ - a₀)) (fun _ _ ↦ 1) H) (n k : ℕ) :
    H n k =
      ∑ j ∈ Finset.Icc k n,
        (Nat.stirlingFirst n j : R) * (j.choose k : R) * (-1 : R) ^ (n - k) * a₁ ^ (n - j) *
          a₀ ^ (j - k) := by
  rw [a1zero hH n k]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rcases Finset.mem_Icc.mp hj with ⟨hkj, hjn⟩
  have hadd : (a₁ - a₀) + (-a₁) = -a₀ := by ring
  rw [hadd, neg_eq_neg_one_mul a₁, mul_pow, neg_eq_neg_one_mul a₀, mul_pow]
  have hpow : (-1 : R) ^ (n - j) * (-1 : R) ^ (j - k) = (-1 : R) ^ (n - k) := by
    rw [← pow_add, show (n - j) + (j - k) = n - k by omega]
  calc (Nat.stirlingFirst n j : R) * (j.choose k : R) * ((-1 : R) ^ (n - j) * a₁ ^ (n - j)) *
        ((-1 : R) ^ (j - k) * a₀ ^ (j - k))
      = (Nat.stirlingFirst n j : R) * (j.choose k : R) *
          ((-1 : R) ^ (n - j) * (-1 : R) ^ (j - k)) * a₁ ^ (n - j) * a₀ ^ (j - k) := by ring
    _ = (Nat.stirlingFirst n j : R) * (j.choose k : R) * (-1 : R) ^ (n - k) *
          a₁ ^ (n - j) * a₀ ^ (j - k) := by rw [hpow]

private theorem gkpUnitArray_zero_left_eq_stirlingSecond (a₁ : R) (n k : ℕ) :
    gkpUnitArray 0 a₁ 0 n k = a₁ ^ (n - k) * (Nat.stirlingSecond n k : R) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [gkpUnitArray_apply]
    | succ k => simp [gkpUnitArray_apply]
  | succ n ih =>
    cases k with
    | zero =>
      simp [gkpUnitArray_apply, triangularArray_succ_zero, gkpCoeff_apply]
    | succ k =>
      rw [gkpUnitArray_apply, triangularArray_succ_succ, gkpCoeff_apply, zero_mul, zero_add,
        add_zero, one_mul, ← gkpUnitArray_apply, ← gkpUnitArray_apply, ih (k + 1), ih k]
      rcases lt_trichotomy n k with hlt | rfl | hgt
      · have h1 : n < k + 1 := by omega
        have h2 : n + 1 < k + 1 := by omega
        simp [Nat.stirlingSecond_eq_zero_of_lt hlt, Nat.stirlingSecond_eq_zero_of_lt h1,
          Nat.stirlingSecond_eq_zero_of_lt h2]
      · simp [Nat.stirlingSecond_eq_zero_of_lt n.lt_succ_self, Nat.stirlingSecond_self]
      · have hsub : n - k = (n - (k + 1)) + 1 := by omega
        have hsub' : n + 1 - (k + 1) = n - k := by omega
        rw [hsub', Nat.stirlingSecond_succ_succ]
        push_cast
        rw [hsub, pow_succ]
        ring

private theorem gkpUnitArray_matrix_factor (a₂ a₁ a₀ : R) (n k : ℕ) :
    gkpUnitArray a₂ a₁ a₀ n k =
      ∑ j ∈ Finset.Icc k n, gkpUnitArray a₂ 0 a₀ n j * gkpUnitArray 0 a₁ 0 j k := by
  let U : ℕ → ℕ → R := gkpUnitArray a₂ 0 a₀
  let V : ℕ → ℕ → R := gkpUnitArray 0 a₁ 0
  let M : ℕ → ℕ → R := fun m r ↦ ∑ j ∈ Finset.range (m + 1), U m j * V j r
  have hU_lt : ∀ m j, m < j → U m j = 0 := fun m j hmj ↦ by
    dsimp only [U]
    rw [gkpUnitArray_apply]
    exact triangularArray_eq_zero_of_lt _ _ hmj
  have hV_lt : ∀ j r, j < r → V j r = 0 := fun j r hjr ↦ by
    dsimp only [V]
    rw [gkpUnitArray_apply]
    exact triangularArray_eq_zero_of_lt _ _ hjr
  have hV_succ_zero : ∀ j, V (j + 1) 0 = 0 := fun j ↦ by
    simp [V, gkpUnitArray_apply, triangularArray_succ_zero, gkpCoeff_apply]
  have hM : IsTriangularRec (gkpCoeff a₂ a₁ a₀) (fun _ _ ↦ 1) M := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · simp [M, U, V, gkpUnitArray_apply]
    · intro m r hmr
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjr : j < r := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hmr
      rw [hV_lt j r hjr, mul_zero]
    · intro m
      dsimp only [M]
      rw [Finset.sum_range_succ' _ (m + 1)]
      have htop : ∑ j ∈ Finset.range (m + 1), U (m + 1) (j + 1) * V (j + 1) 0 = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [hV_succ_zero j, mul_zero]
      rw [htop, zero_add]
      have hm0 : ∑ j ∈ Finset.range (m + 1), U m j * V j 0 = U m 0 * V 0 0 := by
        rw [Finset.sum_range_succ' _ m]
        have htop' : ∑ j ∈ Finset.range m, U m (j + 1) * V (j + 1) 0 = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by rw [hV_succ_zero j, mul_zero]
        rw [htop', zero_add]
      rw [hm0]
      have hUrec := (gkpUnitArray_isTriangularRec a₂ 0 a₀).2.1 m
      change U (m + 1) 0 = gkpCoeff a₂ 0 a₀ (m + 1) 0 * U m 0 at hUrec
      rw [hUrec, gkpCoeff_apply, gkpCoeff_apply]
      ring
    · intro m r
      dsimp only [M]
      rw [Finset.sum_range_succ' _ (m + 1), hV_lt 0 (r + 1) (Nat.zero_lt_succ r), mul_zero,
        add_zero]
      have hUrec : ∀ j : ℕ,
          U (m + 1) (j + 1) = (a₂ * ((m + 1 : ℕ) : R) + a₀) * U m (j + 1) + U m j := by
        intro j
        have h := (gkpUnitArray_isTriangularRec a₂ 0 a₀).2.2 m j
        change U (m + 1) (j + 1) = gkpCoeff a₂ 0 a₀ (m + 1) (j + 1) * U m (j + 1) + 1 * U m j at h
        rw [h, gkpCoeff_apply]
        ring
      have hVrec : ∀ j : ℕ,
          V (j + 1) (r + 1) = a₁ * ((r + 1 : ℕ) : R) * V j (r + 1) + V j r := by
        intro j
        have h := (gkpUnitArray_isTriangularRec 0 a₁ 0).2.2 j r
        change V (j + 1) (r + 1) = gkpCoeff 0 a₁ 0 (j + 1) (r + 1) * V j (r + 1) + 1 * V j r at h
        rw [h, gkpCoeff_apply]
        ring
      have hsplit1 :
          ∑ j ∈ Finset.range (m + 1), U (m + 1) (j + 1) * V (j + 1) (r + 1) =
            (a₂ * ((m + 1 : ℕ) : R) + a₀) *
                ∑ j ∈ Finset.range (m + 1), U m (j + 1) * V (j + 1) (r + 1) +
              ∑ j ∈ Finset.range (m + 1), U m j * V (j + 1) (r + 1) := by
        simp_rw [hUrec, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      have hsum1 :
          ∑ j ∈ Finset.range (m + 1), U m (j + 1) * V (j + 1) (r + 1) =
            ∑ j ∈ Finset.range (m + 1), U m j * V j (r + 1) := by
        calc ∑ j ∈ Finset.range (m + 1), U m (j + 1) * V (j + 1) (r + 1)
            = ∑ j ∈ Finset.range (m + 1), U m (j + 1) * V (j + 1) (r + 1) +
                U m 0 * V 0 (r + 1) := by
              rw [hV_lt 0 (r + 1) (Nat.zero_lt_succ r), mul_zero, add_zero]
          _ = ∑ j ∈ Finset.range (m + 2), U m j * V j (r + 1) := by
              rw [← Finset.sum_range_succ' (fun j ↦ U m j * V j (r + 1)) (m + 1)]
          _ = ∑ j ∈ Finset.range (m + 1), U m j * V j (r + 1) := by
              rw [Finset.sum_range_succ, hU_lt m (m + 1) m.lt_succ_self, zero_mul, add_zero]
      have hsum2 :
          ∑ j ∈ Finset.range (m + 1), U m j * V (j + 1) (r + 1) =
            a₁ * ((r + 1 : ℕ) : R) * ∑ j ∈ Finset.range (m + 1), U m j * V j (r + 1) +
              ∑ j ∈ Finset.range (m + 1), U m j * V j r := by
        simp_rw [hVrec, mul_add, Finset.sum_add_distrib, ← mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hsplit1, hsum1, hsum2, gkpCoeff_apply]
      ring
  have heq := eq_triangularArray_of_rec hM n k
  rw [← gkpUnitArray_apply a₂ a₁ a₀ n k] at heq
  rw [← heq]
  change ∑ j ∈ Finset.range (n + 1), U n j * V j k = ∑ j ∈ Finset.Icc k n, U n j * V j k
  rcases le_or_gt k n with hkn | hnk
  · have hsub : Finset.Icc k n ⊆ Finset.range (n + 1) := fun j hj ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2)
    symm
    refine Finset.sum_subset hsub fun j hj hnot ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjk : j < k := by
      by_contra hkj
      exact hnot (Finset.mem_Icc.mpr ⟨by omega, hjn⟩)
    rw [hV_lt j k hjk, mul_zero]
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [hV_lt j k (lt_of_le_of_lt hjn hnk), mul_zero]

/-- Explicit matrix-product formula via unsigned Stirling numbers of both kinds. -/
theorem tonerw2 {a₂ a₁ a₀ : R} {F : ℕ → ℕ → R}
    (hF : IsTriangularRec (gkpCoeff a₂ a₁ a₀) (fun _ _ ↦ 1) F) (n k : ℕ) :
    F n k =
      ∑ j ∈ Finset.Icc k n,
        (∑ i ∈ Finset.Icc j n,
          (Nat.stirlingFirst n i : R) * (i.choose j : R) * a₂ ^ (n - i) *
            (a₂ + a₀) ^ (i - j)) *
          a₁ ^ (j - k) * (Nat.stirlingSecond j k : R) := by
  have hFeq : F n k = gkpUnitArray a₂ a₁ a₀ n k := by
    rw [eq_triangularArray_of_rec hF n k, gkpUnitArray_apply]
  rw [hFeq, gkpUnitArray_matrix_factor]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [a1zero (gkpUnitArray_isTriangularRec a₂ 0 a₀) n j, gkpUnitArray_zero_left_eq_stirlingSecond]
  have hsum :
      ∑ i ∈ Finset.Icc j n,
          (Nat.stirlingFirst n i : R) * (i.choose j : R) * a₂ ^ (n - i) * (a₀ + a₂) ^ (i - j) =
        ∑ i ∈ Finset.Icc j n,
          (Nat.stirlingFirst n i : R) * (i.choose j : R) * a₂ ^ (n - i) * (a₂ + a₀) ^ (i - j) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [add_comm a₀ a₂]
  rw [hsum]
  ring

/-- Double-sum Stirling formula for arbitrary unit-step GKP arrays over any commutative ring. -/
theorem tonerw2_double_sum {a₂ a₁ a₀ : R} {F : ℕ → ℕ → R}
    (hF : IsTriangularRec (gkpCoeff a₂ a₁ a₀) (fun _ _ ↦ 1) F) (n k : ℕ) :
    F n k =
      ∑ i ∈ Finset.Icc k n, ∑ j ∈ Finset.Icc k i,
        (i.choose j : R) * (Nat.stirlingFirst n i : R) * (Nat.stirlingSecond j k : R) *
          a₂ ^ (n - i) * (a₂ + a₀) ^ (i - j) * a₁ ^ (j - k) := by
  rw [tonerw2 hF n k]
  let f : ℕ → ℕ → R := fun i j ↦
    (i.choose j : R) * (Nat.stirlingFirst n i : R) * (Nat.stirlingSecond j k : R) *
      a₂ ^ (n - i) * (a₂ + a₀) ^ (i - j) * a₁ ^ (j - k)
  have h1 :
      ∑ j ∈ Finset.Icc k n,
          (∑ i ∈ Finset.Icc j n,
            (Nat.stirlingFirst n i : R) * (i.choose j : R) * a₂ ^ (n - i) *
              (a₂ + a₀) ^ (i - j)) *
            a₁ ^ (j - k) * (Nat.stirlingSecond j k : R) =
        ∑ j ∈ Finset.Icc k n, ∑ i ∈ Finset.Icc k n, if j ≤ i then f i j else 0 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rcases Finset.mem_Icc.mp hj with ⟨hkj, hjn⟩
    rw [mul_assoc, Finset.sum_mul]
    have hcongr :
        ∑ i ∈ Finset.Icc j n,
            (Nat.stirlingFirst n i : R) * (i.choose j : R) * a₂ ^ (n - i) * (a₂ + a₀) ^ (i - j) *
              (a₁ ^ (j - k) * (Nat.stirlingSecond j k : R)) =
          ∑ i ∈ Finset.Icc j n, if j ≤ i then f i j else 0 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hji := (Finset.mem_Icc.mp hi).1
      simp only [hji, ↓reduceIte, f]
      ring
    rw [hcongr]
    have hsub : Finset.Icc j n ⊆ Finset.Icc k n := Finset.Icc_subset_Icc hkj le_rfl
    refine Finset.sum_subset hsub fun i hi hnot ↦ ?_
    have hin := (Finset.mem_Icc.mp hi).2
    have hji : ¬ j ≤ i := fun hle ↦ hnot (Finset.mem_Icc.mpr ⟨hle, hin⟩)
    simp [hji]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rcases Finset.mem_Icc.mp hi with ⟨hki, hin⟩
  have hsub : Finset.Icc k i ⊆ Finset.Icc k n := Finset.Icc_subset_Icc le_rfl hin
  symm
  calc ∑ j ∈ Finset.Icc k i, f i j
      = ∑ j ∈ Finset.Icc k i, if j ≤ i then f i j else 0 := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp [(Finset.mem_Icc.mp hj).2]
    _ = ∑ j ∈ Finset.Icc k n, if j ≤ i then f i j else 0 := by
        refine Finset.sum_subset hsub fun j hj hnot ↦ ?_
        have hkj := (Finset.mem_Icc.mp hj).1
        have hji : ¬ j ≤ i := fun hle ↦ hnot (Finset.mem_Icc.mpr ⟨hkj, hle⟩)
        simp [hji]

end CaseA1ZeroAndStirling

/-! ### 2. Six-Parameter Arrays with `b_{n,k} = b₁ k + b₀` -/

section CaseB2Zero

private theorem isTriangularRec_b_affine {R : Type*} [CommRing R] {a : ℕ → ℕ → R}
    {b₁ b₀ : R} {T : ℕ → ℕ → R} (hT : IsTriangularRec a (gkpCoeff 0 b₁ b₀) T) :
    IsTriangularRec a (fun _ k ↦ b₀ + b₁ * (k : R)) T := by
  have hb : (fun (_ : ℕ) (k : ℕ) ↦ b₀ + b₁ * (k : R)) = gkpCoeff 0 b₁ b₀ := by
    funext _ k
    simp [gkpCoeff_apply, add_comm]
  rwa [hb]

/-- Closed Stirling-first formula for `b_{n,k} = b₁ k + b₀` when `a₁ = 0`. -/
theorem tnk2_of_a1_eq_zero {R : Type*} [CommRing R] {a₂ a₀ b₁ b₀ : R} {T : ℕ → ℕ → R}
    (hT : IsTriangularRec (gkpCoeff a₂ 0 a₀) (gkpCoeff 0 b₁ b₀) T) (n k : ℕ) :
    T n k =
      degenerateDescFactorial (-b₁) (b₀ + b₁) k *
        ∑ j ∈ Finset.Icc k n,
          a₂ ^ (n - j) * (Nat.stirlingFirst n j : R) * (j.choose k : R) * (a₀ + a₂) ^ (j - k) := by
  rw [cor1 (isTriangularRec_b_affine hT) (gkpUnitArray_isTriangularRec a₂ 0 a₀) n k,
    a1zero (gkpUnitArray_isTriangularRec a₂ 0 a₀) n k]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- General double-sum Stirling formula for six-parameter GKP arrays with `b₂ = 0`. -/
theorem t_closed_stirling_sum {R : Type*} [CommRing R] {a₂ a₁ a₀ b₁ b₀ : R} {T : ℕ → ℕ → R}
    (hT : IsTriangularRec (gkpCoeff a₂ a₁ a₀) (gkpCoeff 0 b₁ b₀) T) (n k : ℕ) :
    T n k =
      degenerateDescFactorial (-b₁) (b₀ + b₁) k *
        ∑ i ∈ Finset.Icc k n, ∑ j ∈ Finset.Icc k i,
          (i.choose j : R) * (Nat.stirlingFirst n i : R) * (Nat.stirlingSecond j k : R) *
            a₂ ^ (n - i) * (a₂ + a₀) ^ (i - j) * a₁ ^ (j - k) := by
  rw [cor1 (isTriangularRec_b_affine hT) (gkpUnitArray_isTriangularRec a₂ a₁ a₀) n k,
    tonerw2_double_sum (gkpUnitArray_isTriangularRec a₂ a₁ a₀) n k]

end CaseB2Zero

/-! ### 3. Non-Vacuity Witnesses -/

section ConcreteChecks

/-- Concrete integer witnesses for `a1zero`, `tonerw2_double_sum`, `tnk2_of_a1_eq_zero`, and
`t_closed_stirling_sum`. -/
theorem gkp_b_affine_witnesses_int :
    IsTriangularRec (gkpCoeff (2 : ℤ) 0 3) (gkpCoeff (0 : ℤ) 5 1)
        (gkpArray (2 : ℤ) 0 3 0 5 1) ∧
      gkpArray (2 : ℤ) 0 3 0 5 1 3 2 = 1386 ∧
      (gkpUnitArray (2 : ℤ) 0 3 3 2 =
        ∑ j ∈ Finset.Icc 2 3,
          (Nat.stirlingFirst 3 j : ℤ) * (j.choose 2 : ℤ) *
            (2 : ℤ) ^ (3 - j) * ((3 : ℤ) + 2) ^ (j - 2)) ∧
      (gkpArray (2 : ℤ) 0 3 0 5 1 3 2 =
        degenerateDescFactorial (-(5 : ℤ)) ((1 : ℤ) + 5) 2 *
          ∑ j ∈ Finset.Icc 2 3,
            (2 : ℤ) ^ (3 - j) * (Nat.stirlingFirst 3 j : ℤ) * (j.choose 2 : ℤ) *
              ((3 : ℤ) + 2) ^ (j - 2)) ∧
      IsTriangularRec (gkpCoeff (2 : ℤ) 3 1) (gkpCoeff (0 : ℤ) 5 1)
        (gkpArray (2 : ℤ) 3 1 0 5 1) ∧
      gkpArray (2 : ℤ) 3 1 0 5 1 3 2 = 1584 ∧
      (gkpUnitArray (2 : ℤ) 3 1 3 2 =
        ∑ i ∈ Finset.Icc 2 3, ∑ j ∈ Finset.Icc 2 i,
          (i.choose j : ℤ) * (Nat.stirlingFirst 3 i : ℤ) * (Nat.stirlingSecond j 2 : ℤ) *
            (2 : ℤ) ^ (3 - i) * ((2 : ℤ) + 1) ^ (i - j) * (3 : ℤ) ^ (j - 2)) ∧
      (gkpArray (2 : ℤ) 3 1 0 5 1 3 2 =
        degenerateDescFactorial (-(5 : ℤ)) ((1 : ℤ) + 5) 2 *
          ∑ i ∈ Finset.Icc 2 3, ∑ j ∈ Finset.Icc 2 i,
            (i.choose j : ℤ) * (Nat.stirlingFirst 3 i : ℤ) * (Nat.stirlingSecond j 2 : ℤ) *
              (2 : ℤ) ^ (3 - i) * ((2 : ℤ) + 1) ^ (i - j) * (3 : ℤ) ^ (j - 2)) := by
  refine ⟨gkpArray_isTriangularRec (2 : ℤ) 0 3 0 5 1, ?_, ?_, ?_,
    gkpArray_isTriangularRec (2 : ℤ) 3 1 0 5 1, ?_, ?_, ?_⟩
  · simp [gkpArray_apply, gkpCoeff_apply]
  · exact a1zero (gkpUnitArray_isTriangularRec (2 : ℤ) 0 3) 3 2
  · exact tnk2_of_a1_eq_zero (gkpArray_isTriangularRec (2 : ℤ) 0 3 0 5 1) 3 2
  · simp [gkpArray_apply, gkpCoeff_apply]
  · exact tonerw2_double_sum (gkpUnitArray_isTriangularRec (2 : ℤ) 3 1) 3 2
  · exact t_closed_stirling_sum (gkpArray_isTriangularRec (2 : ℤ) 3 1 0 5 1) 3 2

end ConcreteChecks

end Papers.arxiv_2511_18351
