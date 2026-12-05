module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasem Hamoud, Artem Kornosov, "Degree
   Sequence of Albertson and σ-Indices on Trees of Order n ≥ 3", arXiv:2506.08213,
   https://arxiv.org/abs/2506.08213. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_08213.TotalSigmaAlgebra

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Case-2 Polynomial Non-Negativity Lemmas for the Split-Graph Total Sigma Bound

Auxiliary polynomial bounds in $q = \lfloor (n + 1) / 4 \rfloor$, $r = n - 4q \in \{-1, 0, 1, 2\}$,
and the clique-complement deficiency $u = k(n - k) - c$ used in the proof of Theorem 2.6
(`\label{paa}`, `\cite{m1}`) of Hamoud and Kornosov (`arXiv:2506.08213`).
-/

namespace Papers.arxiv_2506_08213

public section

section PolynomialHelpers

private lemma horner6_nonneg (a6 a5 a4 a3 a2 a1 a0 qz : ℤ) (hq5 : 5 ≤ qz)
    (h6 : 0 ≤ a6) (h5 : 0 ≤ 5 * a6 + a5)
    (h4 : 0 ≤ 5 * (5 * a6 + a5) + a4)
    (h3 : 0 ≤ 5 * (5 * (5 * a6 + a5) + a4) + a3)
    (h2 : 0 ≤ 5 * (5 * (5 * (5 * a6 + a5) + a4) + a3) + a2)
    (h1 : 0 ≤ 5 * (5 * (5 * (5 * (5 * a6 + a5) + a4) + a3) + a2) + a1)
    (h0 : 0 ≤ 5 * (5 * (5 * (5 * (5 * (5 * a6 + a5) + a4) + a3) + a2) + a1) + a0) :
    0 ≤ (((((a6 * qz + a5) * qz + a4) * qz + a3) * qz + a2) * qz + a1) * qz + a0 := by
  have s5 : 5 * a6 + a5 ≤ a6 * qz + a5 := by nlinarith
  have s4 : 5 * (5 * a6 + a5) + a4 ≤ (a6 * qz + a5) * qz + a4 := by nlinarith
  have s3 : 5 * (5 * (5 * a6 + a5) + a4) + a3 ≤ ((a6 * qz + a5) * qz + a4) * qz + a3 := by
    nlinarith
  have s2 : 5 * (5 * (5 * (5 * a6 + a5) + a4) + a3) + a2 ≤
      (((a6 * qz + a5) * qz + a4) * qz + a3) * qz + a2 := by nlinarith
  have s1 : 5 * (5 * (5 * (5 * (5 * a6 + a5) + a4) + a3) + a2) + a1 ≤
      ((((a6 * qz + a5) * qz + a4) * qz + a3) * qz + a2) * qz + a1 := by nlinarith
  nlinarith

theorem poly_case2_Q0k (qz r dz : ℤ) (hq4 : 4 ≤ qz) (hr_lo : -1 ≤ r) (hr_hi : r ≤ 2)
    (hdz_lo : (if r = 2 then 1 else 0) ≤ dz) (hdz_hi : dz ≤ qz) :
    let nz := 4 * qz + r
    let kz := 2 * qz + dz
    let A2 := nz * (2 * kz - nz + 1) - 4 * kz
    let A1 := kz * (nz * (nz + kz - 2) - 4 * kz * (kz - 1))
    let A0 := kz ^ 2 * (nz - kz) * (kz - 1) ^ 2
    A2 * kz ^ 2 + A1 * kz + A0 ≤ kz * (qz * (nz - qz) * (nz - 1 - qz) ^ 2) := by
  intro nz kz A2 A1 A0
  suffices hdiff : 0 ≤ kz * (qz * (nz - qz) * (nz - 1 - qz) ^ 2) -
      (A2 * kz ^ 2 + A1 * kz + A0) by linarith
  have hr_cases : r = -1 ∨ r = 0 ∨ r = 1 ∨ r = 2 := by omega
  dsimp [A2, A1, A0, nz, kz]
  rcases eq_or_lt_of_le hq4 with rfl | hq5
  · rcases hr_cases with h | h | h | h <;> rw [h] at hdz_lo ⊢ <;>
      (have hdz_vals : dz = 0 ∨ dz = 1 ∨ dz = 2 ∨ dz = 3 ∨ dz = 4 := by omega) <;>
      rcases hdz_vals with rfl | rfl | rfl | rfl | rfl <;> omega
  · rcases hr_cases with h | h | h | h
    · rw [h] at hdz_lo ⊢
      simp only [show (-1 : ℤ) ≠ 2 by decide, ↓reduceIte] at hdz_lo
      by_cases hdz_end : dz = qz ∨ dz = qz - 1
      · rcases hdz_end with hdz_e | hdz_e <;> rw [hdz_e]
        · have hid1 : (2 * qz + (qz)) * (qz * (4 * qz + -1 - qz) * (4 * qz + -1 - 1 - qz) ^ 2)
            - (((4 * qz + -1) * (2 * (2 * qz + (qz)) - (4 * qz + -1) + 1) - 4 * (2 * qz +
            (qz))) * (2 * qz + (qz)) ^ 2 + (2 * qz + (qz)) * ((4 * qz + -1) * (4 * qz + -1 + (2
            * qz + (qz)) - 2) - 4 * (2 * qz + (qz)) * (2 * qz + (qz) - 1)) * (2 * qz + (qz)) +
            (2 * qz + (qz)) ^ 2 * (4 * qz + -1 - (2 * qz + (qz))) * (2 * qz + (qz) - 1) ^ 2) =
            ((((((0 * qz + 0) * qz + 0) * qz + 126) * qz - 12) * qz + 0) * qz + 0) := by ring
          rw [hid1]; exact horner6_nonneg 0 0 0 126 (-12) 0 0 qz hq5
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)
        · have hid1 : (2 * qz + (qz - 1)) * (qz * (4 * qz + -1 - qz) * (4 * qz + -1 - 1 - qz) ^
            2) - (((4 * qz + -1) * (2 * (2 * qz + (qz - 1)) - (4 * qz + -1) + 1) - 4 * (2 * qz
            + (qz - 1))) * (2 * qz + (qz - 1)) ^ 2 + (2 * qz + (qz - 1)) * ((4 * qz + -1) * (4
            * qz + -1 + (2 * qz + (qz - 1)) - 2) - 4 * (2 * qz + (qz - 1)) * (2 * qz + (qz - 1)
            - 1)) * (2 * qz + (qz - 1)) + (2 * qz + (qz - 1)) ^ 2 * (4 * qz + -1 - (2 * qz +
            (qz - 1))) * (2 * qz + (qz - 1) - 1) ^ 2) = ((((((0 * qz + 0) * qz + 0) * qz + 9) *
            qz - 6) * qz + 1) * qz + 0) := by ring
          rw [hid1]; exact horner6_nonneg 0 0 0 9 (-6) 1 0 qz hq5
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)
      have hdz_hi2 : dz ≤ qz - 2 := by omega
      set t : ℤ := 1 * dz
      set u : ℤ := 1 * qz - 2 - 1 * dz
      have ht0 : 0 ≤ t := by omega
      have hu0 : 0 ≤ u := by omega
      have hL_pos : 0 < (1 * qz - 2) ^ 5 := pow_pos (by omega) 5
      have hid : (1 * qz - 2) ^ 5 * ((2 * qz + dz) * (qz * (4 * qz + -1 - qz) * (4 * qz + -1 -
          1 - qz) ^ 2) - (((4 * qz + -1) * (2 * (2 * qz + dz) - (4 * qz + -1) + 1) - 4 * (2 *
          qz + dz)) * (2 * qz + dz) ^ 2 + (2 * qz + dz) * ((4 * qz + -1) * (4 * qz + -1 + (2 *
          qz + dz) - 2) - 4 * (2 * qz + dz) * (2 * qz + dz - 1)) * (2 * qz + dz) + (2 * qz +
          dz) ^ 2 * (4 * qz + -1 - (2 * qz + dz)) * (2 * qz + dz - 1) ^ 2)) =
          ((((((0 * qz + 22) * qz - 74) * qz + 64) * qz - 8) * qz + 0) * qz + 0) * u ^ 5 +
          ((((((0 * qz + 89) * qz - 325) * qz + 362) * qz - 140) * qz + 8) * qz + 0) * t * u ^ 4 +
          ((((((0 * qz + 120) * qz - 448) * qz + 564) * qz - 336) * qz + 80) * qz + 0) * t ^ 2
            * u ^ 3 +
          ((((((0 * qz + 54) * qz - 162) * qz + 138) * qz - 84) * qz + 56) * qz - 16) * t ^ 3 *
            u ^ 2 +
          ((((((0 * qz + 0) * qz + 45) * qz - 168) * qz + 200) * qz - 96) * qz + 16) * t ^ 4 * u +
          ((((((0 * qz + 0) * qz + 0) * qz + 0) * qz + 0) * qz + 0) * qz + 0) * t ^ 5 := by
        dsimp [t, u]; ring
      have hb0 : 0 ≤ ((((((0 * qz + 22) * qz - 74) * qz + 64) * qz - 8) * qz + 0) * qz + 0) :=
        horner6_nonneg 0 22 (-74) 64 (-8) 0 0 qz hq5
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      have hb1 : 0 ≤ ((((((0 * qz + 89) * qz - 325) * qz + 362) * qz - 140) * qz + 8) * qz + 0) :=
        horner6_nonneg 0 89 (-325) 362 (-140) 8 0 qz hq5
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      have hb2 : 0 ≤ ((((((0 * qz + 120) * qz - 448) * qz + 564) * qz - 336) * qz + 80) * qz +
          0) :=
        horner6_nonneg 0 120 (-448) 564 (-336) 80 0 qz hq5
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      have hb3 : 0 ≤ ((((((0 * qz + 54) * qz - 162) * qz + 138) * qz - 84) * qz + 56) * qz -
          16) :=
        horner6_nonneg 0 54 (-162) 138 (-84) 56 (-16) qz hq5
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      have hb4 : 0 ≤ ((((((0 * qz + 0) * qz + 45) * qz - 168) * qz + 200) * qz - 96) * qz + 16) :=
        horner6_nonneg 0 0 45 (-168) 200 (-96) 16 qz hq5
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      have hb5 : 0 ≤ ((((((0 * qz + 0) * qz + 0) * qz + 0) * qz + 0) * qz + 0) * qz + 0) :=
        horner6_nonneg 0 0 0 0 0 0 0 qz hq5
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      have hpos : 0 ≤ (1 * qz - 2) ^ 5 * ((2 * qz + dz) * (qz * (4 * qz + -1 - qz) * (4 * qz +
          -1 - 1 - qz) ^ 2) - (((4 * qz + -1) * (2 * (2 * qz + dz) - (4 * qz + -1) + 1) - 4 *
          (2 * qz + dz)) * (2 * qz + dz) ^ 2 + (2 * qz + dz) * ((4 * qz + -1) * (4 * qz + -1 +
          (2 * qz + dz) - 2) - 4 * (2 * qz + dz) * (2 * qz + dz - 1)) * (2 * qz + dz) + (2 * qz
          + dz) ^ 2 * (4 * qz + -1 - (2 * qz + dz)) * (2 * qz + dz - 1) ^ 2)) := by
        rw [hid]; positivity
      exact nonneg_of_mul_nonneg_right hpos hL_pos
    · rw [h] at hdz_lo ⊢
      simp only [show (0 : ℤ) ≠ 2 by decide, ↓reduceIte] at hdz_lo
      by_cases hdz_end : dz = qz ∨ dz = qz - 1
      · rcases hdz_end with hdz_e | hdz_e <;> rw [hdz_e]
        · have hid1 : (2 * qz + (qz)) * (qz * (4 * qz + 0 - qz) * (4 * qz + 0 - 1 - qz) ^ 2) -
            (((4 * qz + 0) * (2 * (2 * qz + (qz)) - (4 * qz + 0) + 1) - 4 * (2 * qz + (qz))) *
            (2 * qz + (qz)) ^ 2 + (2 * qz + (qz)) * ((4 * qz + 0) * (4 * qz + 0 + (2 * qz +
            (qz)) - 2) - 4 * (2 * qz + (qz)) * (2 * qz + (qz) - 1)) * (2 * qz + (qz)) + (2 * qz
            + (qz)) ^ 2 * (4 * qz + 0 - (2 * qz + (qz))) * (2 * qz + (qz) - 1) ^ 2) = ((((((0 *
            qz + 0) * qz + 0) * qz + 36) * qz + 0) * qz + 0) * qz + 0) := by ring
          rw [hid1]; exact horner6_nonneg 0 0 0 36 0 0 0 qz hq5
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)
        · have hid1 : (2 * qz + (qz - 1)) * (qz * (4 * qz + 0 - qz) * (4 * qz + 0 - 1 - qz) ^
            2) - (((4 * qz + 0) * (2 * (2 * qz + (qz - 1)) - (4 * qz + 0) + 1) - 4 * (2 * qz +
            (qz - 1))) * (2 * qz + (qz - 1)) ^ 2 + (2 * qz + (qz - 1)) * ((4 * qz + 0) * (4 *
            qz + 0 + (2 * qz + (qz - 1)) - 2) - 4 * (2 * qz + (qz - 1)) * (2 * qz + (qz - 1) -
            1)) * (2 * qz + (qz - 1)) + (2 * qz + (qz - 1)) ^ 2 * (4 * qz + 0 - (2 * qz + (qz -
            1))) * (2 * qz + (qz - 1) - 1) ^ 2) = ((((((0 * qz + 0) * qz + 0) * qz + 0) * qz +
            0) * qz + 0) * qz + 0) := by ring
          rw [hid1]; exact horner6_nonneg 0 0 0 0 0 0 0 qz hq5
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)
      have hdz_hi2 : dz ≤ qz - 2 := by omega
      set t : ℤ := 1 * dz
      set u : ℤ := 1 * qz - 2 - 1 * dz
      have ht0 : 0 ≤ t := by omega
      have hu0 : 0 ≤ u := by omega
      have hL_pos : 0 < (1 * qz - 2) ^ 5 := pow_pos (by omega) 5
      have hid : (1 * qz - 2) ^ 5 * ((2 * qz + dz) * (qz * (4 * qz + 0 - qz) * (4 * qz + 0 - 1
          - qz) ^ 2) - (((4 * qz + 0) * (2 * (2 * qz + dz) - (4 * qz + 0) + 1) - 4 * (2 * qz +
          dz)) * (2 * qz + dz) ^ 2 + (2 * qz + dz) * ((4 * qz + 0) * (4 * qz + 0 + (2 * qz +
          dz) - 2) - 4 * (2 * qz + dz) * (2 * qz + dz - 1)) * (2 * qz + dz) + (2 * qz + dz) ^ 2
          * (4 * qz + 0 - (2 * qz + dz)) * (2 * qz + dz - 1) ^ 2)) =
          ((((((0 * qz + 22) * qz - 36) * qz + 14) * qz + 0) * qz + 0) * qz + 0) * u ^ 5 +
          ((((((0 * qz + 89) * qz - 140) * qz + 89) * qz - 30) * qz + 0) * qz + 0) * t * u ^ 4 +
          ((((((0 * qz + 120) * qz - 112) * qz + 62) * qz - 48) * qz + 24) * qz + 0) * t ^ 2 *
            u ^ 3 +
          ((((((0 * qz + 54) * qz + 108) * qz - 183) * qz + 110) * qz - 12) * qz - 8) * t ^ 3 *
            u ^ 2 +
          ((((((0 * qz + 0) * qz + 126) * qz - 138) * qz + 100) * qz - 64) * qz + 16) * t ^ 4 *
            u +
          ((((((0 * qz + 0) * qz + 0) * qz + 72) * qz - 108) * qz + 52) * qz - 8) * t ^ 5 := by
        dsimp [t, u]; ring
      have hb0 : 0 ≤ ((((((0 * qz + 22) * qz - 36) * qz + 14) * qz + 0) * qz + 0) * qz + 0) :=
        horner6_nonneg 0 22 (-36) 14 0 0 0 qz hq5
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      have hb1 : 0 ≤ ((((((0 * qz + 89) * qz - 140) * qz + 89) * qz - 30) * qz + 0) * qz + 0) :=
        horner6_nonneg 0 89 (-140) 89 (-30) 0 0 qz hq5
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      have hb2 : 0 ≤ ((((((0 * qz + 120) * qz - 112) * qz + 62) * qz - 48) * qz + 24) * qz + 0) :=
        horner6_nonneg 0 120 (-112) 62 (-48) 24 0 qz hq5
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      have hb3 : 0 ≤ ((((((0 * qz + 54) * qz + 108) * qz - 183) * qz + 110) * qz - 12) * qz -
          8) :=
        horner6_nonneg 0 54 108 (-183) 110 (-12) (-8) qz hq5
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      have hb4 : 0 ≤ ((((((0 * qz + 0) * qz + 126) * qz - 138) * qz + 100) * qz - 64) * qz +
          16) :=
        horner6_nonneg 0 0 126 (-138) 100 (-64) 16 qz hq5
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      have hb5 : 0 ≤ ((((((0 * qz + 0) * qz + 0) * qz + 72) * qz - 108) * qz + 52) * qz - 8) :=
        horner6_nonneg 0 0 0 72 (-108) 52 (-8) qz hq5
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      have hpos : 0 ≤ (1 * qz - 2) ^ 5 * ((2 * qz + dz) * (qz * (4 * qz + 0 - qz) * (4 * qz + 0
          - 1 - qz) ^ 2) - (((4 * qz + 0) * (2 * (2 * qz + dz) - (4 * qz + 0) + 1) - 4 * (2 *
          qz + dz)) * (2 * qz + dz) ^ 2 + (2 * qz + dz) * ((4 * qz + 0) * (4 * qz + 0 + (2 * qz
          + dz) - 2) - 4 * (2 * qz + dz) * (2 * qz + dz - 1)) * (2 * qz + dz) + (2 * qz + dz) ^
          2 * (4 * qz + 0 - (2 * qz + dz)) * (2 * qz + dz - 1) ^ 2)) := by
        rw [hid]; positivity
      exact nonneg_of_mul_nonneg_right hpos hL_pos
    · rw [h] at hdz_lo ⊢
      simp only [show (1 : ℤ) ≠ 2 by decide, ↓reduceIte] at hdz_lo
      by_cases hdz_end : dz = qz ∨ dz = qz - 1
      · rcases hdz_end with hdz_e | hdz_e <;> rw [hdz_e]
        · have hid1 : (2 * qz + (qz)) * (qz * (4 * qz + 1 - qz) * (4 * qz + 1 - 1 - qz) ^ 2) -
            (((4 * qz + 1) * (2 * (2 * qz + (qz)) - (4 * qz + 1) + 1) - 4 * (2 * qz + (qz))) *
            (2 * qz + (qz)) ^ 2 + (2 * qz + (qz)) * ((4 * qz + 1) * (4 * qz + 1 + (2 * qz +
            (qz)) - 2) - 4 * (2 * qz + (qz)) * (2 * qz + (qz) - 1)) * (2 * qz + (qz)) + (2 * qz
            + (qz)) ^ 2 * (4 * qz + 1 - (2 * qz + (qz))) * (2 * qz + (qz) - 1) ^ 2) = ((((((0 *
            qz + 0) * qz + 0) * qz + 0) * qz + 0) * qz + 0) * qz + 0) := by ring
          rw [hid1]; exact horner6_nonneg 0 0 0 0 0 0 0 qz hq5
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)
        · have hid1 : (2 * qz + (qz - 1)) * (qz * (4 * qz + 1 - qz) * (4 * qz + 1 - 1 - qz) ^
            2) - (((4 * qz + 1) * (2 * (2 * qz + (qz - 1)) - (4 * qz + 1) + 1) - 4 * (2 * qz +
            (qz - 1))) * (2 * qz + (qz - 1)) ^ 2 + (2 * qz + (qz - 1)) * ((4 * qz + 1) * (4 *
            qz + 1 + (2 * qz + (qz - 1)) - 2) - 4 * (2 * qz + (qz - 1)) * (2 * qz + (qz - 1) -
            1)) * (2 * qz + (qz - 1)) + (2 * qz + (qz - 1)) ^ 2 * (4 * qz + 1 - (2 * qz + (qz -
            1))) * (2 * qz + (qz - 1) - 1) ^ 2) = ((((((0 * qz + 0) * qz + 0) * qz + 45) * qz -
            24) * qz + 3) * qz + 0) := by ring
          rw [hid1]; exact horner6_nonneg 0 0 0 45 (-24) 3 0 qz hq5
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)
      have hdz_hi2 : dz ≤ qz - 2 := by omega
      set t : ℤ := 1 * dz
      set u : ℤ := 1 * qz - 2 - 1 * dz
      have ht0 : 0 ≤ t := by omega
      have hu0 : 0 ≤ u := by omega
      have hL_pos : 0 < (1 * qz - 2) ^ 5 := pow_pos (by omega) 5
      have hid : (1 * qz - 2) ^ 5 * ((2 * qz + dz) * (qz * (4 * qz + 1 - qz) * (4 * qz + 1 - 1
          - qz) ^ 2) - (((4 * qz + 1) * (2 * (2 * qz + dz) - (4 * qz + 1) + 1) - 4 * (2 * qz +
          dz)) * (2 * qz + dz) ^ 2 + (2 * qz + dz) * ((4 * qz + 1) * (4 * qz + 1 + (2 * qz +
          dz) - 2) - 4 * (2 * qz + dz) * (2 * qz + dz - 1)) * (2 * qz + dz) + (2 * qz + dz) ^ 2
          * (4 * qz + 1 - (2 * qz + dz)) * (2 * qz + dz - 1) ^ 2)) =
          ((((((0 * qz + 22) * qz + 2) * qz + 0) * qz + 0) * qz + 0) * qz + 0) * u ^ 5 +
          ((((((0 * qz + 89) * qz + 45) * qz + 14) * qz + 0) * qz + 0) * qz + 0) * t * u ^ 4 +
          ((((((0 * qz + 120) * qz + 224) * qz - 8) * qz + 0) * qz + 0) * qz + 0) * t ^ 2 * u ^
            3 +
          ((((((0 * qz + 54) * qz + 378) * qz - 36) * qz - 16) * qz - 32) * qz + 0) * t ^ 3 * u
            ^ 2 +
          ((((((0 * qz + 0) * qz + 207) * qz + 144) * qz - 200) * qz + 0) * qz + 16) * t ^ 4 * u +
          ((((((0 * qz + 0) * qz + 0) * qz + 198) * qz - 264) * qz + 112) * qz - 16) * t ^ 5 := by
        dsimp [t, u]; ring
      have hb0 : 0 ≤ ((((((0 * qz + 22) * qz + 2) * qz + 0) * qz + 0) * qz + 0) * qz + 0) :=
        horner6_nonneg 0 22 2 0 0 0 0 qz hq5
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      have hb1 : 0 ≤ ((((((0 * qz + 89) * qz + 45) * qz + 14) * qz + 0) * qz + 0) * qz + 0) :=
        horner6_nonneg 0 89 45 14 0 0 0 qz hq5
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      have hb2 : 0 ≤ ((((((0 * qz + 120) * qz + 224) * qz - 8) * qz + 0) * qz + 0) * qz + 0) :=
        horner6_nonneg 0 120 224 (-8) 0 0 0 qz hq5
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      have hb3 : 0 ≤ ((((((0 * qz + 54) * qz + 378) * qz - 36) * qz - 16) * qz - 32) * qz + 0) :=
        horner6_nonneg 0 54 378 (-36) (-16) (-32) 0 qz hq5
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      have hb4 : 0 ≤ ((((((0 * qz + 0) * qz + 207) * qz + 144) * qz - 200) * qz + 0) * qz + 16) :=
        horner6_nonneg 0 0 207 144 (-200) 0 16 qz hq5
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      have hb5 : 0 ≤ ((((((0 * qz + 0) * qz + 0) * qz + 198) * qz - 264) * qz + 112) * qz - 16) :=
        horner6_nonneg 0 0 0 198 (-264) 112 (-16) qz hq5
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      have hpos : 0 ≤ (1 * qz - 2) ^ 5 * ((2 * qz + dz) * (qz * (4 * qz + 1 - qz) * (4 * qz + 1
          - 1 - qz) ^ 2) - (((4 * qz + 1) * (2 * (2 * qz + dz) - (4 * qz + 1) + 1) - 4 * (2 *
          qz + dz)) * (2 * qz + dz) ^ 2 + (2 * qz + dz) * ((4 * qz + 1) * (4 * qz + 1 + (2 * qz
          + dz) - 2) - 4 * (2 * qz + dz) * (2 * qz + dz - 1)) * (2 * qz + dz) + (2 * qz + dz) ^
          2 * (4 * qz + 1 - (2 * qz + dz)) * (2 * qz + dz - 1) ^ 2)) := by
        rw [hid]; positivity
      exact nonneg_of_mul_nonneg_right hpos hL_pos
    · rw [h] at hdz_lo ⊢
      simp only [↓reduceIte] at hdz_lo
      by_cases hdz_end : dz = qz ∨ dz = qz - 1
      · rcases hdz_end with hdz_e | hdz_e <;> rw [hdz_e]
        · have hid1 : (2 * qz + (qz)) * (qz * (4 * qz + 2 - qz) * (4 * qz + 2 - 1 - qz) ^ 2) -
            (((4 * qz + 2) * (2 * (2 * qz + (qz)) - (4 * qz + 2) + 1) - 4 * (2 * qz + (qz))) *
            (2 * qz + (qz)) ^ 2 + (2 * qz + (qz)) * ((4 * qz + 2) * (4 * qz + 2 + (2 * qz +
            (qz)) - 2) - 4 * (2 * qz + (qz)) * (2 * qz + (qz) - 1)) * (2 * qz + (qz)) + (2 * qz
            + (qz)) ^ 2 * (4 * qz + 2 - (2 * qz + (qz))) * (2 * qz + (qz) - 1) ^ 2) = ((((((0 *
            qz + 0) * qz + 0) * qz + 18) * qz + 6) * qz + 0) * qz + 0) := by ring
          rw [hid1]; exact horner6_nonneg 0 0 0 18 6 0 0 qz hq5
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)
        · have hid1 : (2 * qz + (qz - 1)) * (qz * (4 * qz + 2 - qz) * (4 * qz + 2 - 1 - qz) ^
            2) - (((4 * qz + 2) * (2 * (2 * qz + (qz - 1)) - (4 * qz + 2) + 1) - 4 * (2 * qz +
            (qz - 1))) * (2 * qz + (qz - 1)) ^ 2 + (2 * qz + (qz - 1)) * ((4 * qz + 2) * (4 *
            qz + 2 + (2 * qz + (qz - 1)) - 2) - 4 * (2 * qz + (qz - 1)) * (2 * qz + (qz - 1) -
            1)) * (2 * qz + (qz - 1)) + (2 * qz + (qz - 1)) ^ 2 * (4 * qz + 2 - (2 * qz + (qz -
            1))) * (2 * qz + (qz - 1) - 1) ^ 2) = ((((((0 * qz + 0) * qz + 0) * qz + 144) * qz
            - 60) * qz + 4) * qz + 0) := by ring
          rw [hid1]; exact horner6_nonneg 0 0 0 144 (-60) 4 0 qz hq5
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)
      have hdz_hi2 : dz ≤ qz - 2 := by omega
      set t : ℤ := 1 * dz - 1
      set u : ℤ := 1 * qz - 2 - 1 * dz
      have ht0 : 0 ≤ t := by omega
      have hu0 : 0 ≤ u := by omega
      have hL_pos : 0 < (1 * qz - 3) ^ 5 := pow_pos (by omega) 5
      have hid : (1 * qz - 3) ^ 5 * ((2 * qz + dz) * (qz * (4 * qz + 2 - qz) * (4 * qz + 2 - 1
          - qz) ^ 2) - (((4 * qz + 2) * (2 * (2 * qz + dz) - (4 * qz + 2) + 1) - 4 * (2 * qz +
          dz)) * (2 * qz + dz) ^ 2 + (2 * qz + dz) * ((4 * qz + 2) * (4 * qz + 2 + (2 * qz +
          dz) - 2) - 4 * (2 * qz + dz) * (2 * qz + dz - 1)) * (2 * qz + dz) + (2 * qz + dz) ^ 2
          * (4 * qz + 2 - (2 * qz + dz)) * (2 * qz + dz - 1) ^ 2)) =
          ((((((0 * qz + 22) * qz + 19) * qz - 6) * qz - 9) * qz - 2) * qz + 0) * u ^ 5 +
          ((((((0 * qz + 89) * qz + 114) * qz + 81) * qz + 20) * qz - 14) * qz - 6) * t * u ^ 4 +
          ((((((0 * qz + 120) * qz + 362) * qz + 258) * qz + 69) * qz + 84) * qz + 39) * t ^ 2
            * u ^ 3 +
          ((((((0 * qz + 54) * qz + 540) * qz + 273) * qz + 240) * qz + 19) * qz - 90) * t ^ 3
            * u ^ 2 +
          ((((((0 * qz + 0) * qz + 288) * qz + 390) * qz + 20) * qz - 314) * qz + 84) * t ^ 4 *
            u +
          ((((((0 * qz + 0) * qz + 0) * qz + 378) * qz - 450) * qz + 168) * qz - 24) * t ^ 5 := by
        dsimp [t, u]; ring
      have hb0 : 0 ≤ ((((((0 * qz + 22) * qz + 19) * qz - 6) * qz - 9) * qz - 2) * qz + 0) :=
        horner6_nonneg 0 22 19 (-6) (-9) (-2) 0 qz hq5
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      have hb1 : 0 ≤ ((((((0 * qz + 89) * qz + 114) * qz + 81) * qz + 20) * qz - 14) * qz - 6) :=
        horner6_nonneg 0 89 114 81 20 (-14) (-6) qz hq5
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      have hb2 : 0 ≤ ((((((0 * qz + 120) * qz + 362) * qz + 258) * qz + 69) * qz + 84) * qz +
          39) :=
        horner6_nonneg 0 120 362 258 69 84 39 qz hq5
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      have hb3 : 0 ≤ ((((((0 * qz + 54) * qz + 540) * qz + 273) * qz + 240) * qz + 19) * qz -
          90) :=
        horner6_nonneg 0 54 540 273 240 19 (-90) qz hq5
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      have hb4 : 0 ≤ ((((((0 * qz + 0) * qz + 288) * qz + 390) * qz + 20) * qz - 314) * qz +
          84) :=
        horner6_nonneg 0 0 288 390 20 (-314) 84 qz hq5
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      have hb5 : 0 ≤ ((((((0 * qz + 0) * qz + 0) * qz + 378) * qz - 450) * qz + 168) * qz - 24) :=
        horner6_nonneg 0 0 0 378 (-450) 168 (-24) qz hq5
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      have hpos : 0 ≤ (1 * qz - 3) ^ 5 * ((2 * qz + dz) * (qz * (4 * qz + 2 - qz) * (4 * qz + 2
          - 1 - qz) ^ 2) - (((4 * qz + 2) * (2 * (2 * qz + dz) - (4 * qz + 2) + 1) - 4 * (2 *
          qz + dz)) * (2 * qz + dz) ^ 2 + (2 * qz + dz) * ((4 * qz + 2) * (4 * qz + 2 + (2 * qz
          + dz) - 2) - 4 * (2 * qz + dz) * (2 * qz + dz - 1)) * (2 * qz + dz) + (2 * qz + dz) ^
          2 * (4 * qz + 2 - (2 * qz + dz)) * (2 * qz + dz - 1) ^ 2)) := by
        rw [hid]; positivity
      exact nonneg_of_mul_nonneg_right hpos hL_pos

theorem poly_case2_Q12k (qz r dz : ℤ) (hq4 : 4 ≤ qz) (hr_lo : -1 ≤ r) (hr_hi : r ≤ 2)
    (hdz_lo : (if r = 2 then 1 else 0) ≤ dz) (hdz_hi : dz ≤ qz) :
    let nz := 4 * qz + r
    let kz := 2 * qz + dz
    let kM1_2k := kz * (kz * (kz - 1) ^ 2 + (nz + kz - 2) * (2 * kz)) +
      (2 * kz) ^ 2 + (kz - (nz - kz)) * (2 * kz ^ 2)
    nz * kM1_2k - kz * (kz * (kz - 1) + 4 * kz) ^ 2 ≤
      kz * (qz * (nz - qz) * (nz - 1 - qz) ^ 2) := by
  intro nz kz kM1_2k
  suffices hdiff : 0 ≤ kz * (qz * (nz - qz) * (nz - 1 - qz) ^ 2) -
      (nz * kM1_2k - kz * (kz * (kz - 1) + 4 * kz) ^ 2) by linarith
  have hr_cases : r = -1 ∨ r = 0 ∨ r = 1 ∨ r = 2 := by omega
  dsimp [kM1_2k, nz, kz]
  rcases eq_or_lt_of_le hq4 with rfl | hq5
  · rcases hr_cases with h | h | h | h <;> rw [h] at hdz_lo ⊢ <;>
      (have hdz_vals : dz = 0 ∨ dz = 1 ∨ dz = 2 ∨ dz = 3 ∨ dz = 4 := by omega) <;>
      rcases hdz_vals with rfl | rfl | rfl | rfl | rfl <;> omega
  · rcases hr_cases with h | h | h | h
    · rw [h] at hdz_lo ⊢
      simp only [show (-1 : ℤ) ≠ 2 by decide, ↓reduceIte] at hdz_lo
      by_cases hdz_end : dz = qz ∨ dz = qz - 1 ∨ dz = qz - 2
      · rcases hdz_end with hdz_e | hdz_e | hdz_e <;> rw [hdz_e]
        · have hid1 : (2 * qz + (qz)) * (qz * (4 * qz + -1 - qz) * (4 * qz + -1 - 1 - qz) ^ 2)
            - ((4 * qz + -1) * ((2 * qz + (qz)) * ((2 * qz + (qz)) * (2 * qz + (qz) - 1) ^ 2 +
            (4 * qz + -1 + (2 * qz + (qz)) - 2) * (2 * (2 * qz + (qz)))) + (2 * (2 * qz +
            (qz))) ^ 2 + (2 * qz + (qz) - (4 * qz + -1 - (2 * qz + (qz)))) * (2 * (2 * qz +
            (qz)) ^ 2)) - (2 * qz + (qz)) * ((2 * qz + (qz)) * (2 * qz + (qz) - 1) + 4 * (2 *
            qz + (qz))) ^ 2) = ((((((0 * qz + 0) * qz + 0) * qz + 387) * qz - 3) * qz + 0) * qz
            + 0) := by ring
          rw [hid1]; exact horner6_nonneg 0 0 0 387 (-3) 0 0 qz hq5
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)
        · have hid1 : (2 * qz + (qz - 1)) * (qz * (4 * qz + -1 - qz) * (4 * qz + -1 - 1 - qz) ^
            2) - ((4 * qz + -1) * ((2 * qz + (qz - 1)) * ((2 * qz + (qz - 1)) * (2 * qz + (qz -
            1) - 1) ^ 2 + (4 * qz + -1 + (2 * qz + (qz - 1)) - 2) * (2 * (2 * qz + (qz - 1))))
            + (2 * (2 * qz + (qz - 1))) ^ 2 + (2 * qz + (qz - 1) - (4 * qz + -1 - (2 * qz + (qz
            - 1)))) * (2 * (2 * qz + (qz - 1)) ^ 2)) - (2 * qz + (qz - 1)) * ((2 * qz + (qz -
            1)) * (2 * qz + (qz - 1) - 1) + 4 * (2 * qz + (qz - 1))) ^ 2) = ((((((0 * qz + 0) *
            qz + 0) * qz + 162) * qz - 162) * qz + 54) * qz - 6) := by ring
          rw [hid1]; exact horner6_nonneg 0 0 0 162 (-162) 54 (-6) qz hq5
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)
        · have hid1 : (2 * qz + (qz - 2)) * (qz * (4 * qz + -1 - qz) * (4 * qz + -1 - 1 - qz) ^
            2) - ((4 * qz + -1) * ((2 * qz + (qz - 2)) * ((2 * qz + (qz - 2)) * (2 * qz + (qz -
            2) - 1) ^ 2 + (4 * qz + -1 + (2 * qz + (qz - 2)) - 2) * (2 * (2 * qz + (qz - 2))))
            + (2 * (2 * qz + (qz - 2))) ^ 2 + (2 * qz + (qz - 2) - (4 * qz + -1 - (2 * qz + (qz
            - 2)))) * (2 * (2 * qz + (qz - 2)) ^ 2)) - (2 * qz + (qz - 2)) * ((2 * qz + (qz -
            2)) * (2 * qz + (qz - 2) - 1) + 4 * (2 * qz + (qz - 2))) ^ 2) = ((((((0 * qz + 0) *
            qz + 0) * qz + 45) * qz - 105) * qz + 80) * qz - 20) := by ring
          rw [hid1]; exact horner6_nonneg 0 0 0 45 (-105) 80 (-20) qz hq5
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)
      have hdz_hi3 : dz ≤ qz - 3 := by omega
      set t : ℤ := 1 * dz
      set u : ℤ := 1 * qz - 3 - 1 * dz
      have ht0 : 0 ≤ t := by omega
      have hu0 : 0 ≤ u := by omega
      have hL_pos : 0 < (1 * qz - 3) ^ 5 := pow_pos (by omega) 5
      have hid : (1 * qz - 3) ^ 5 * ((2 * qz + dz) * (qz * (4 * qz + -1 - qz) * (4 * qz + -1 -
          1 - qz) ^ 2) - ((4 * qz + -1) * ((2 * qz + dz) * ((2 * qz + dz) * (2 * qz + dz - 1) ^
          2 + (4 * qz + -1 + (2 * qz + dz) - 2) * (2 * (2 * qz + dz))) + (2 * (2 * qz + dz)) ^
          2 + (2 * qz + dz - (4 * qz + -1 - (2 * qz + dz))) * (2 * (2 * qz + dz) ^ 2)) - (2 *
          qz + dz) * ((2 * qz + dz) * (2 * qz + dz - 1) + 4 * (2 * qz + dz)) ^ 2)) =
          ((((((0 * qz + 22) * qz - 106) * qz + 136) * qz - 4) * qz + 0) * qz + 0) * u ^ 5 +
          ((((((0 * qz + 89) * qz - 480) * qz + 883) * qz - 512) * qz + 0) * qz + 0) * t * u ^ 4 +
          ((((((0 * qz + 120) * qz - 692) * qz + 1670) * qz - 1803) * qz + 660) * qz + 9) * t ^
            2 * u ^ 3 +
          ((((((0 * qz + 54) * qz - 288) * qz + 941) * qz - 1630) * qz + 1251) * qz - 324) * t
            ^ 3 * u ^ 2 +
          ((((((0 * qz + 0) * qz + 45) * qz - 36) * qz - 149) * qz + 252) * qz - 108) * t ^ 4 *
            u +
          ((((((0 * qz + 0) * qz + 0) * qz + 36) * qz - 84) * qz + 66) * qz - 18) * t ^ 5 := by
        dsimp [t, u]; ring
      have hb0 : 0 ≤ ((((((0 * qz + 22) * qz - 106) * qz + 136) * qz - 4) * qz + 0) * qz + 0) :=
        horner6_nonneg 0 22 (-106) 136 (-4) 0 0 qz hq5
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      have hq5_nonneg : 0 ≤ qz - 5 := by omega
      have hb1 : 0 ≤ ((((((0 * qz + 89) * qz - 480) * qz + 883) * qz - 512) * qz + 0) * qz +
          0) := by
        rw [show ((((((0 * qz + 89) * qz - 480) * qz + 883) * qz - 512) * qz + 0) * qz + 0) =
            89 * (qz - 5) ^ 5 + 1745 * (qz - 5) ^ 4 + 13533 * (qz - 5) ^ 3 +
              51983 * (qz - 5) ^ 2 + 99230 * (qz - 5) + 75700 by ring]
        positivity
      have hb2 : 0 ≤ ((((((0 * qz + 120) * qz - 692) * qz + 1670) * qz - 1803) * qz + 660) * qz
          + 9) := by
        rw [show ((((((0 * qz + 120) * qz - 692) * qz + 1670) * qz - 1803) * qz + 660) * qz + 9) =
            120 * (qz - 5) ^ 5 + 2308 * (qz - 5) ^ 4 + 17830 * (qz - 5) ^ 3 +
              69447 * (qz - 5) ^ 2 + 136880 * (qz - 5) + 109484 by ring]
        positivity
      have hb3 : 0 ≤ ((((((0 * qz + 54) * qz - 288) * qz + 941) * qz - 1630) * qz + 1251) * qz
          - 324) := by
        rw [show ((((((0 * qz + 54) * qz - 288) * qz + 941) * qz - 1630) * qz + 1251) * qz -
            324) = 54 * (qz - 5) ^ 5 + 1062 * (qz - 5) ^ 4 + 8681 * (qz - 5) ^ 3 +
              36785 * (qz - 5) ^ 2 + 80276 * (qz - 5) + 71556 by ring]
        positivity
      have hb4 : 0 ≤ ((((((0 * qz + 0) * qz + 45) * qz - 36) * qz - 149) * qz + 252) * qz -
          108) :=
        horner6_nonneg 0 0 45 (-36) (-149) 252 (-108) qz hq5
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      have hb5 : 0 ≤ ((((((0 * qz + 0) * qz + 0) * qz + 36) * qz - 84) * qz + 66) * qz - 18) :=
        horner6_nonneg 0 0 0 36 (-84) 66 (-18) qz hq5
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      have hpos : 0 ≤ (1 * qz - 3) ^ 5 * ((2 * qz + dz) * (qz * (4 * qz + -1 - qz) * (4 * qz +
          -1 - 1 - qz) ^ 2) - ((4 * qz + -1) * ((2 * qz + dz) * ((2 * qz + dz) * (2 * qz + dz -
          1) ^ 2 + (4 * qz + -1 + (2 * qz + dz) - 2) * (2 * (2 * qz + dz))) + (2 * (2 * qz +
          dz)) ^ 2 + (2 * qz + dz - (4 * qz + -1 - (2 * qz + dz))) * (2 * (2 * qz + dz) ^ 2)) -
          (2 * qz + dz) * ((2 * qz + dz) * (2 * qz + dz - 1) + 4 * (2 * qz + dz)) ^ 2)) := by
        rw [hid]; positivity
      exact nonneg_of_mul_nonneg_right hpos hL_pos
    · rw [h] at hdz_lo ⊢
      simp only [show (0 : ℤ) ≠ 2 by decide, ↓reduceIte] at hdz_lo
      by_cases hdz_end : dz = qz ∨ dz = qz - 1 ∨ dz = qz - 2
      · rcases hdz_end with hdz_e | hdz_e | hdz_e <;> rw [hdz_e]
        · have hid1 : (2 * qz + (qz)) * (qz * (4 * qz + 0 - qz) * (4 * qz + 0 - 1 - qz) ^ 2) -
            ((4 * qz + 0) * ((2 * qz + (qz)) * ((2 * qz + (qz)) * (2 * qz + (qz) - 1) ^ 2 + (4
            * qz + 0 + (2 * qz + (qz)) - 2) * (2 * (2 * qz + (qz)))) + (2 * (2 * qz + (qz))) ^
            2 + (2 * qz + (qz) - (4 * qz + 0 - (2 * qz + (qz)))) * (2 * (2 * qz + (qz)) ^ 2)) -
            (2 * qz + (qz)) * ((2 * qz + (qz)) * (2 * qz + (qz) - 1) + 4 * (2 * qz + (qz))) ^
            2) = ((((((0 * qz + 0) * qz + 0) * qz + 216) * qz + 0) * qz + 0) * qz + 0) := by ring
          rw [hid1]; exact horner6_nonneg 0 0 0 216 0 0 0 qz hq5
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)
        · have hid1 : (2 * qz + (qz - 1)) * (qz * (4 * qz + 0 - qz) * (4 * qz + 0 - 1 - qz) ^
            2) - ((4 * qz + 0) * ((2 * qz + (qz - 1)) * ((2 * qz + (qz - 1)) * (2 * qz + (qz -
            1) - 1) ^ 2 + (4 * qz + 0 + (2 * qz + (qz - 1)) - 2) * (2 * (2 * qz + (qz - 1)))) +
            (2 * (2 * qz + (qz - 1))) ^ 2 + (2 * qz + (qz - 1) - (4 * qz + 0 - (2 * qz + (qz -
            1)))) * (2 * (2 * qz + (qz - 1)) ^ 2)) - (2 * qz + (qz - 1)) * ((2 * qz + (qz - 1))
            * (2 * qz + (qz - 1) - 1) + 4 * (2 * qz + (qz - 1))) ^ 2) = ((((((0 * qz + 0) * qz
            + 0) * qz + 72) * qz - 84) * qz + 32) * qz - 4) := by ring
          rw [hid1]; exact horner6_nonneg 0 0 0 72 (-84) 32 (-4) qz hq5
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)
        · have hid1 : (2 * qz + (qz - 2)) * (qz * (4 * qz + 0 - qz) * (4 * qz + 0 - 1 - qz) ^
            2) - ((4 * qz + 0) * ((2 * qz + (qz - 2)) * ((2 * qz + (qz - 2)) * (2 * qz + (qz -
            2) - 1) ^ 2 + (4 * qz + 0 + (2 * qz + (qz - 2)) - 2) * (2 * (2 * qz + (qz - 2)))) +
            (2 * (2 * qz + (qz - 2))) ^ 2 + (2 * qz + (qz - 2) - (4 * qz + 0 - (2 * qz + (qz -
            2)))) * (2 * (2 * qz + (qz - 2)) ^ 2)) - (2 * qz + (qz - 2)) * ((2 * qz + (qz - 2))
            * (2 * qz + (qz - 2) - 1) + 4 * (2 * qz + (qz - 2))) ^ 2) = ((((((0 * qz + 0) * qz
            + 0) * qz + 36) * qz - 60) * qz + 36) * qz - 8) := by ring
          rw [hid1]; exact horner6_nonneg 0 0 0 36 (-60) 36 (-8) qz hq5
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)
      have hdz_hi3 : dz ≤ qz - 3 := by omega
      set t : ℤ := 1 * dz
      set u : ℤ := 1 * qz - 3 - 1 * dz
      have ht0 : 0 ≤ t := by omega
      have hu0 : 0 ≤ u := by omega
      have hL_pos : 0 < (1 * qz - 3) ^ 5 := pow_pos (by omega) 5
      have hid : (1 * qz - 3) ^ 5 * ((2 * qz + dz) * (qz * (4 * qz + 0 - qz) * (4 * qz + 0 - 1
          - qz) ^ 2) - ((4 * qz + 0) * ((2 * qz + dz) * ((2 * qz + dz) * (2 * qz + dz - 1) ^ 2
          + (4 * qz + 0 + (2 * qz + dz) - 2) * (2 * (2 * qz + dz))) + (2 * (2 * qz + dz)) ^ 2 +
          (2 * qz + dz - (4 * qz + 0 - (2 * qz + dz))) * (2 * (2 * qz + dz) ^ 2)) - (2 * qz +
          dz) * ((2 * qz + dz) * (2 * qz + dz - 1) + 4 * (2 * qz + dz)) ^ 2)) =
          ((((((0 * qz + 22) * qz - 68) * qz + 62) * qz + 0) * qz + 0) * qz + 0) * u ^ 5 +
          ((((((0 * qz + 89) * qz - 295) * qz + 459) * qz - 285) * qz + 0) * qz + 0) * t * u ^ 4 +
          ((((((0 * qz + 120) * qz - 356) * qz + 834) * qz - 1008) * qz + 450) * qz + 0) * t ^
            2 * u ^ 3 +
          ((((((0 * qz + 54) * qz - 18) * qz + 305) * qz - 747) * qz + 729) * qz - 243) * t ^ 3
            * u ^ 2 +
          ((((((0 * qz + 0) * qz + 126) * qz - 114) * qz + 66) * qz - 54) * qz + 0) * t ^ 4 * u +
          ((((((0 * qz + 0) * qz + 0) * qz + 108) * qz - 180) * qz + 72) * qz + 0) * t ^ 5 := by
        dsimp [t, u]; ring
      have hb0 : 0 ≤ ((((((0 * qz + 22) * qz - 68) * qz + 62) * qz + 0) * qz + 0) * qz + 0) :=
        horner6_nonneg 0 22 (-68) 62 0 0 0 qz hq5
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      have hb1 : 0 ≤ ((((((0 * qz + 89) * qz - 295) * qz + 459) * qz - 285) * qz + 0) * qz + 0) :=
        horner6_nonneg 0 89 (-295) 459 (-285) 0 0 qz hq5
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      have hb2 : 0 ≤ ((((((0 * qz + 120) * qz - 356) * qz + 834) * qz - 1008) * qz + 450) * qz
          + 0) :=
        horner6_nonneg 0 120 (-356) 834 (-1008) 450 0 qz hq5
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      have hb3 : 0 ≤ ((((((0 * qz + 54) * qz - 18) * qz + 305) * qz - 747) * qz + 729) * qz -
          243) :=
        horner6_nonneg 0 54 (-18) 305 (-747) 729 (-243) qz hq5
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      have hb4 : 0 ≤ ((((((0 * qz + 0) * qz + 126) * qz - 114) * qz + 66) * qz - 54) * qz + 0) :=
        horner6_nonneg 0 0 126 (-114) 66 (-54) 0 qz hq5
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      have hb5 : 0 ≤ ((((((0 * qz + 0) * qz + 0) * qz + 108) * qz - 180) * qz + 72) * qz + 0) :=
        horner6_nonneg 0 0 0 108 (-180) 72 0 qz hq5
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      have hpos : 0 ≤ (1 * qz - 3) ^ 5 * ((2 * qz + dz) * (qz * (4 * qz + 0 - qz) * (4 * qz + 0
          - 1 - qz) ^ 2) - ((4 * qz + 0) * ((2 * qz + dz) * ((2 * qz + dz) * (2 * qz + dz - 1)
          ^ 2 + (4 * qz + 0 + (2 * qz + dz) - 2) * (2 * (2 * qz + dz))) + (2 * (2 * qz + dz)) ^
          2 + (2 * qz + dz - (4 * qz + 0 - (2 * qz + dz))) * (2 * (2 * qz + dz) ^ 2)) - (2 * qz
          + dz) * ((2 * qz + dz) * (2 * qz + dz - 1) + 4 * (2 * qz + dz)) ^ 2)) := by
        rw [hid]; positivity
      exact nonneg_of_mul_nonneg_right hpos hL_pos
    · rw [h] at hdz_lo ⊢
      simp only [show (1 : ℤ) ≠ 2 by decide, ↓reduceIte] at hdz_lo
      by_cases hdz_end : dz = qz ∨ dz = qz - 1 ∨ dz = qz - 2
      · rcases hdz_end with hdz_e | hdz_e | hdz_e <;> rw [hdz_e]
        · have hid1 : (2 * qz + (qz)) * (qz * (4 * qz + 1 - qz) * (4 * qz + 1 - 1 - qz) ^ 2) -
            ((4 * qz + 1) * ((2 * qz + (qz)) * ((2 * qz + (qz)) * (2 * qz + (qz) - 1) ^ 2 + (4
            * qz + 1 + (2 * qz + (qz)) - 2) * (2 * (2 * qz + (qz)))) + (2 * (2 * qz + (qz))) ^
            2 + (2 * qz + (qz) - (4 * qz + 1 - (2 * qz + (qz)))) * (2 * (2 * qz + (qz)) ^ 2)) -
            (2 * qz + (qz)) * ((2 * qz + (qz)) * (2 * qz + (qz) - 1) + 4 * (2 * qz + (qz))) ^
            2) = ((((((0 * qz + 0) * qz + 0) * qz + 99) * qz - 9) * qz + 0) * qz + 0) := by ring
          rw [hid1]; exact horner6_nonneg 0 0 0 99 (-9) 0 0 qz hq5
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)
        · have hid1 : (2 * qz + (qz - 1)) * (qz * (4 * qz + 1 - qz) * (4 * qz + 1 - 1 - qz) ^
            2) - ((4 * qz + 1) * ((2 * qz + (qz - 1)) * ((2 * qz + (qz - 1)) * (2 * qz + (qz -
            1) - 1) ^ 2 + (4 * qz + 1 + (2 * qz + (qz - 1)) - 2) * (2 * (2 * qz + (qz - 1)))) +
            (2 * (2 * qz + (qz - 1))) ^ 2 + (2 * qz + (qz - 1) - (4 * qz + 1 - (2 * qz + (qz -
            1)))) * (2 * (2 * qz + (qz - 1)) ^ 2)) - (2 * qz + (qz - 1)) * ((2 * qz + (qz - 1))
            * (2 * qz + (qz - 1) - 1) + 4 * (2 * qz + (qz - 1))) ^ 2) = ((((((0 * qz + 0) * qz
            + 0) * qz + 36) * qz - 36) * qz + 14) * qz - 2) := by ring
          rw [hid1]; exact horner6_nonneg 0 0 0 36 (-36) 14 (-2) qz hq5
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)
        · have hid1 : (2 * qz + (qz - 2)) * (qz * (4 * qz + 1 - qz) * (4 * qz + 1 - 1 - qz) ^
            2) - ((4 * qz + 1) * ((2 * qz + (qz - 2)) * ((2 * qz + (qz - 2)) * (2 * qz + (qz -
            2) - 1) ^ 2 + (4 * qz + 1 + (2 * qz + (qz - 2)) - 2) * (2 * (2 * qz + (qz - 2)))) +
            (2 * (2 * qz + (qz - 2))) ^ 2 + (2 * qz + (qz - 2) - (4 * qz + 1 - (2 * qz + (qz -
            2)))) * (2 * (2 * qz + (qz - 2)) ^ 2)) - (2 * qz + (qz - 2)) * ((2 * qz + (qz - 2))
            * (2 * qz + (qz - 2) - 1) + 4 * (2 * qz + (qz - 2))) ^ 2) = ((((((0 * qz + 0) * qz
            + 0) * qz + 81) * qz - 63) * qz + 0) * qz + 4) := by ring
          rw [hid1]; exact horner6_nonneg 0 0 0 81 (-63) 0 4 qz hq5
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)
      have hdz_hi3 : dz ≤ qz - 3 := by omega
      set t : ℤ := 1 * dz
      set u : ℤ := 1 * qz - 3 - 1 * dz
      have ht0 : 0 ≤ t := by omega
      have hu0 : 0 ≤ u := by omega
      have hL_pos : 0 < (1 * qz - 3) ^ 5 := pow_pos (by omega) 5
      have hid : (1 * qz - 3) ^ 5 * ((2 * qz + dz) * (qz * (4 * qz + 1 - qz) * (4 * qz + 1 - 1
          - qz) ^ 2) - ((4 * qz + 1) * ((2 * qz + dz) * ((2 * qz + dz) * (2 * qz + dz - 1) ^ 2
          + (4 * qz + 1 + (2 * qz + dz) - 2) * (2 * (2 * qz + dz))) + (2 * (2 * qz + dz)) ^ 2 +
          (2 * qz + dz - (4 * qz + 1 - (2 * qz + dz))) * (2 * (2 * qz + dz) ^ 2)) - (2 * qz +
          dz) * ((2 * qz + dz) * (2 * qz + dz - 1) + 4 * (2 * qz + dz)) ^ 2)) =
          ((((((0 * qz + 22) * qz - 30) * qz + 24) * qz - 4) * qz + 0) * qz + 0) * u ^ 5 +
          ((((((0 * qz + 89) * qz - 110) * qz + 233) * qz - 156) * qz + 12) * qz + 0) * t * u ^
            4 +
          ((((((0 * qz + 120) * qz - 20) * qz + 430) * qz - 525) * qz + 288) * qz - 9) * t ^ 2
            * u ^ 3 +
          ((((((0 * qz + 54) * qz + 252) * qz + 137) * qz - 292) * qz + 279) * qz - 162) * t ^
            3 * u ^ 2 +
          ((((((0 * qz + 0) * qz + 207) * qz + 60) * qz + 9) * qz - 312) * qz + 108) * t ^ 4 * u +
          ((((((0 * qz + 0) * qz + 0) * qz + 234) * qz - 342) * qz + 90) * qz + 18) * t ^ 5 := by
        dsimp [t, u]; ring
      have hb0 : 0 ≤ ((((((0 * qz + 22) * qz - 30) * qz + 24) * qz - 4) * qz + 0) * qz + 0) :=
        horner6_nonneg 0 22 (-30) 24 (-4) 0 0 qz hq5
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      have hb1 : 0 ≤ ((((((0 * qz + 89) * qz - 110) * qz + 233) * qz - 156) * qz + 12) * qz +
          0) :=
        horner6_nonneg 0 89 (-110) 233 (-156) 12 0 qz hq5
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      have hb2 : 0 ≤ ((((((0 * qz + 120) * qz - 20) * qz + 430) * qz - 525) * qz + 288) * qz -
          9) :=
        horner6_nonneg 0 120 (-20) 430 (-525) 288 (-9) qz hq5
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      have hb3 : 0 ≤ ((((((0 * qz + 54) * qz + 252) * qz + 137) * qz - 292) * qz + 279) * qz -
          162) :=
        horner6_nonneg 0 54 252 137 (-292) 279 (-162) qz hq5
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      have hb4 : 0 ≤ ((((((0 * qz + 0) * qz + 207) * qz + 60) * qz + 9) * qz - 312) * qz + 108) :=
        horner6_nonneg 0 0 207 60 9 (-312) 108 qz hq5
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      have hb5 : 0 ≤ ((((((0 * qz + 0) * qz + 0) * qz + 234) * qz - 342) * qz + 90) * qz + 18) :=
        horner6_nonneg 0 0 0 234 (-342) 90 18 qz hq5
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      have hpos : 0 ≤ (1 * qz - 3) ^ 5 * ((2 * qz + dz) * (qz * (4 * qz + 1 - qz) * (4 * qz + 1
          - 1 - qz) ^ 2) - ((4 * qz + 1) * ((2 * qz + dz) * ((2 * qz + dz) * (2 * qz + dz - 1)
          ^ 2 + (4 * qz + 1 + (2 * qz + dz) - 2) * (2 * (2 * qz + dz))) + (2 * (2 * qz + dz)) ^
          2 + (2 * qz + dz - (4 * qz + 1 - (2 * qz + dz))) * (2 * (2 * qz + dz) ^ 2)) - (2 * qz
          + dz) * ((2 * qz + dz) * (2 * qz + dz - 1) + 4 * (2 * qz + dz)) ^ 2)) := by
        rw [hid]; positivity
      exact nonneg_of_mul_nonneg_right hpos hL_pos
    · rw [h] at hdz_lo ⊢
      simp only [↓reduceIte] at hdz_lo
      by_cases hdz_end : dz = qz ∨ dz = qz - 1 ∨ dz = qz - 2
      · rcases hdz_end with hdz_e | hdz_e | hdz_e <;> rw [hdz_e]
        · have hid1 : (2 * qz + (qz)) * (qz * (4 * qz + 2 - qz) * (4 * qz + 2 - 1 - qz) ^ 2) -
            ((4 * qz + 2) * ((2 * qz + (qz)) * ((2 * qz + (qz)) * (2 * qz + (qz) - 1) ^ 2 + (4
            * qz + 2 + (2 * qz + (qz)) - 2) * (2 * (2 * qz + (qz)))) + (2 * (2 * qz + (qz))) ^
            2 + (2 * qz + (qz) - (4 * qz + 2 - (2 * qz + (qz)))) * (2 * (2 * qz + (qz)) ^ 2)) -
            (2 * qz + (qz)) * ((2 * qz + (qz)) * (2 * qz + (qz) - 1) + 4 * (2 * qz + (qz))) ^
            2) = ((((((0 * qz + 0) * qz + 0) * qz + 36) * qz - 12) * qz + 0) * qz + 0) := by ring
          rw [hid1]; exact horner6_nonneg 0 0 0 36 (-12) 0 0 qz hq5
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)
        · have hid1 : (2 * qz + (qz - 1)) * (qz * (4 * qz + 2 - qz) * (4 * qz + 2 - 1 - qz) ^
            2) - ((4 * qz + 2) * ((2 * qz + (qz - 1)) * ((2 * qz + (qz - 1)) * (2 * qz + (qz -
            1) - 1) ^ 2 + (4 * qz + 2 + (2 * qz + (qz - 1)) - 2) * (2 * (2 * qz + (qz - 1)))) +
            (2 * (2 * qz + (qz - 1))) ^ 2 + (2 * qz + (qz - 1) - (4 * qz + 2 - (2 * qz + (qz -
            1)))) * (2 * (2 * qz + (qz - 1)) ^ 2)) - (2 * qz + (qz - 1)) * ((2 * qz + (qz - 1))
            * (2 * qz + (qz - 1) - 1) + 4 * (2 * qz + (qz - 1))) ^ 2) = ((((((0 * qz + 0) * qz
            + 0) * qz + 54) * qz + 0) * qz - 6) * qz + 0) := by ring
          rw [hid1]; exact horner6_nonneg 0 0 0 54 0 (-6) 0 qz hq5
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)
        · have hid1 : (2 * qz + (qz - 2)) * (qz * (4 * qz + 2 - qz) * (4 * qz + 2 - 1 - qz) ^
            2) - ((4 * qz + 2) * ((2 * qz + (qz - 2)) * ((2 * qz + (qz - 2)) * (2 * qz + (qz -
            2) - 1) ^ 2 + (4 * qz + 2 + (2 * qz + (qz - 2)) - 2) * (2 * (2 * qz + (qz - 2)))) +
            (2 * (2 * qz + (qz - 2))) ^ 2 + (2 * qz + (qz - 2) - (4 * qz + 2 - (2 * qz + (qz -
            2)))) * (2 * (2 * qz + (qz - 2)) ^ 2)) - (2 * qz + (qz - 2)) * ((2 * qz + (qz - 2))
            * (2 * qz + (qz - 2) - 1) + 4 * (2 * qz + (qz - 2))) ^ 2) = ((((((0 * qz + 0) * qz
            + 0) * qz + 180) * qz - 96) * qz - 40) * qz + 16) := by ring
          rw [hid1]; exact horner6_nonneg 0 0 0 180 (-96) (-40) 16 qz hq5
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)
      have hdz_hi3 : dz ≤ qz - 3 := by omega
      set t : ℤ := 1 * dz - 1
      set u : ℤ := 1 * qz - 3 - 1 * dz
      have ht0 : 0 ≤ t := by omega
      have hu0 : 0 ≤ u := by omega
      have hL_pos : 0 < (1 * qz - 4) ^ 5 := pow_pos (by omega) 5
      have hid : (1 * qz - 4) ^ 5 * ((2 * qz + dz) * (qz * (4 * qz + 2 - qz) * (4 * qz + 2 - 1
          - qz) ^ 2) - ((4 * qz + 2) * ((2 * qz + dz) * ((2 * qz + dz) * (2 * qz + dz - 1) ^ 2
          + (4 * qz + 2 + (2 * qz + dz) - 2) * (2 * (2 * qz + dz))) + (2 * (2 * qz + dz)) ^ 2 +
          (2 * qz + dz - (4 * qz + 2 - (2 * qz + dz))) * (2 * (2 * qz + dz) ^ 2)) - (2 * qz +
          dz) * ((2 * qz + dz) * (2 * qz + dz - 1) + 4 * (2 * qz + dz)) ^ 2)) =
          ((((((0 * qz + 22) * qz - 13) * qz - 22) * qz + 15) * qz + 18) * qz + 4) * u ^ 5 +
          ((((((0 * qz + 89) * qz - 41) * qz + 165) * qz + 5) * qz - 170) * qz - 60) * t * u ^ 4 +
          ((((((0 * qz + 120) * qz + 118) * qz + 518) * qz - 399) * qz + 236) * qz + 280) * t ^
            2 * u ^ 3 +
          ((((((0 * qz + 54) * qz + 414) * qz + 275) * qz + 7) * qz + 644) * qz - 488) * t ^ 3
            * u ^ 2 +
          ((((((0 * qz + 0) * qz + 288) * qz + 198) * qz + 484) * qz - 958) * qz + 228) * t ^ 4
            * u +
          ((((((0 * qz + 0) * qz + 0) * qz + 414) * qz - 552) * qz + 102) * qz + 36) * t ^ 5 := by
        dsimp [t, u]; ring
      have hb0 : 0 ≤ ((((((0 * qz + 22) * qz - 13) * qz - 22) * qz + 15) * qz + 18) * qz + 4) :=
        horner6_nonneg 0 22 (-13) (-22) 15 18 4 qz hq5
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      have hb1 : 0 ≤ ((((((0 * qz + 89) * qz - 41) * qz + 165) * qz + 5) * qz - 170) * qz - 60) :=
        horner6_nonneg 0 89 (-41) 165 5 (-170) (-60) qz hq5
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      have hb2 : 0 ≤ ((((((0 * qz + 120) * qz + 118) * qz + 518) * qz - 399) * qz + 236) * qz +
          280) :=
        horner6_nonneg 0 120 118 518 (-399) 236 280 qz hq5
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      have hb3 : 0 ≤ ((((((0 * qz + 54) * qz + 414) * qz + 275) * qz + 7) * qz + 644) * qz -
          488) :=
        horner6_nonneg 0 54 414 275 7 644 (-488) qz hq5
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      have hb4 : 0 ≤ ((((((0 * qz + 0) * qz + 288) * qz + 198) * qz + 484) * qz - 958) * qz +
          228) :=
        horner6_nonneg 0 0 288 198 484 (-958) 228 qz hq5
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      have hb5 : 0 ≤ ((((((0 * qz + 0) * qz + 0) * qz + 414) * qz - 552) * qz + 102) * qz + 36) :=
        horner6_nonneg 0 0 0 414 (-552) 102 36 qz hq5
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      have hpos : 0 ≤ (1 * qz - 4) ^ 5 * ((2 * qz + dz) * (qz * (4 * qz + 2 - qz) * (4 * qz + 2
          - 1 - qz) ^ 2) - ((4 * qz + 2) * ((2 * qz + dz) * ((2 * qz + dz) * (2 * qz + dz - 1)
          ^ 2 + (4 * qz + 2 + (2 * qz + dz) - 2) * (2 * (2 * qz + dz))) + (2 * (2 * qz + dz)) ^
          2 + (2 * qz + dz - (4 * qz + 2 - (2 * qz + dz))) * (2 * (2 * qz + dz) ^ 2)) - (2 * qz
          + dz) * ((2 * qz + dz) * (2 * qz + dz - 1) + 4 * (2 * qz + dz)) ^ 2)) := by
        rw [hid]; positivity
      exact nonneg_of_mul_nonneg_right hpos hL_pos

private lemma horner6_nonneg4 (a6 a5 a4 a3 a2 a1 a0 qz : ℤ) (hq4 : 4 ≤ qz)
    (h6 : 0 ≤ a6 := by norm_num) (h5 : 0 ≤ 4 * a6 + a5 := by norm_num)
    (h4 : 0 ≤ 4 * (4 * a6 + a5) + a4 := by norm_num)
    (h3 : 0 ≤ 4 * (4 * (4 * a6 + a5) + a4) + a3 := by norm_num)
    (h2 : 0 ≤ 4 * (4 * (4 * (4 * a6 + a5) + a4) + a3) + a2 := by norm_num)
    (h1 : 0 ≤ 4 * (4 * (4 * (4 * (4 * a6 + a5) + a4) + a3) + a2) + a1 := by norm_num)
    (h0 : 0 ≤ 4 * (4 * (4 * (4 * (4 * (4 * a6 + a5) + a4) + a3) + a2) + a1) + a0 := by
      norm_num) :
    0 ≤ (((((a6 * qz + a5) * qz + a4) * qz + a3) * qz + a2) * qz + a1) * qz + a0 := by
  have s5 : 4 * a6 + a5 ≤ a6 * qz + a5 := by nlinarith
  have s4 : 4 * (4 * a6 + a5) + a4 ≤ (a6 * qz + a5) * qz + a4 := by nlinarith
  have s3 : 4 * (4 * (4 * a6 + a5) + a4) + a3 ≤ ((a6 * qz + a5) * qz + a4) * qz + a3 := by
    nlinarith
  have s2 : 4 * (4 * (4 * (4 * a6 + a5) + a4) + a3) + a2 ≤
      (((a6 * qz + a5) * qz + a4) * qz + a3) * qz + a2 := by nlinarith
  have s1 : 4 * (4 * (4 * (4 * (4 * a6 + a5) + a4) + a3) + a2) + a1 ≤
      ((((a6 * qz + a5) * qz + a4) * qz + a3) * qz + a2) * qz + a1 := by nlinarith
  nlinarith

private lemma poly_case2_v3_bernstein (diff L t u : ℤ) {b0 b1 b2 b3 b4 b5 : ℤ}
    (hL : 0 < L) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2)
    (hb3 : 0 ≤ b3) (hb4 : 0 ≤ b4) (hb5 : 0 ≤ b5)
    (hid : L ^ 5 * diff = b0 * u ^ 5 + b1 * t * u ^ 4 + b2 * t ^ 2 * u ^ 3 +
      b3 * t ^ 3 * u ^ 2 + b4 * t ^ 4 * u + b5 * t ^ 5) : 0 ≤ diff := by
  have hpos : 0 ≤ L ^ 5 * diff := by rw [hid]; positivity
  exact nonneg_of_mul_nonneg_right hpos (pow_pos hL 5)

theorem poly_case2_v3 (qz r dz : ℤ) (hq4 : 4 ≤ qz) (hr_lo : -1 ≤ r) (hr_hi : r ≤ 2)
    (hdz_lo : (if r = 2 then 1 else 0) ≤ dz)
    (hlin : 4 * (4 * (2 * qz + dz) - (4 * qz + r)) <
      (4 * qz + r) * (3 * (2 * qz + dz) - 2) - 4 * (2 * qz + dz) * (2 * qz + dz - 1)) :
    let nz := 4 * qz + r
    let kz := 2 * qz + dz
    let A0 := kz ^ 2 * (nz - kz) * (kz - 1) ^ 2
    let L3 := nz * (3 * kz - 2) - 4 * kz * (kz - 1)
    4 * (4 * kz - nz) * A0 + kz ^ 2 * L3 ^ 2 ≤
      4 * (4 * kz - nz) * kz * (qz * (nz - qz) * (nz - 1 - qz) ^ 2) := by
  intro nz kz A0 L3
  suffices hdiff : 0 ≤ 4 * (4 * kz - nz) * kz * (qz * (nz - qz) * (nz - 1 - qz) ^ 2) -
      (4 * (4 * kz - nz) * A0 + kz ^ 2 * L3 ^ 2) by linarith
  have hr_cases : r = -1 ∨ r = 0 ∨ r = 1 ∨ r = 2 := by omega
  dsimp [A0, L3, nz, kz]
  rcases hr_cases with h | h | h | h
  · rw [h] at hdz_lo hlin ⊢
    simp only [show (-1 : ℤ) ≠ 2 by decide, ↓reduceIte] at hdz_lo
    have hdz_hi : dz ≤ qz - 3 := by
      by_contra hgt
      have h2 : qz - 2 ≤ dz := by omega
      nlinarith
    exact poly_case2_v3_bernstein _ (qz - 3) dz (qz - 3 - dz) (by omega) (by omega) (by omega)
      (horner6_nonneg4 96 (-200) (-56) 128 (-32) 0 0 qz hq4)
      (horner6_nonneg4 496 (-1372) 928 (-68) (-176) 48 0 qz hq4)
      (horner6_nonneg4 816 (-1936) 552 1312 (-504) 48 0 qz hq4)
      (horner6_nonneg4 432 648 (-6576) 12472 (-9272) 2448 (-216) qz hq4)
      (horner6_nonneg4 0 1656 (-6501) 11516 (-11366) 5484 (-837) qz hq4)
      (horner6_nonneg4 0 0 1143 (-4128) 5106 (-2472) 351 qz hq4)
      (by ring)
  · rw [h] at hdz_lo hlin ⊢
    simp only [show (0 : ℤ) ≠ 2 by decide, ↓reduceIte] at hdz_lo
    have hdz_hi : dz ≤ qz - 1 := by
      by_contra hgt
      have h2 : qz ≤ dz := by omega
      nlinarith
    exact poly_case2_v3_bernstein _ (qz - 1) dz (qz - 1 - dz) (by omega) (by omega) (by omega)
      (horner6_nonneg4 96 (-64) (-32) 0 0 0 0 qz hq4)
      (horner6_nonneg4 496 (-432) (-112) 48 0 0 0 qz hq4)
      (horner6_nonneg4 816 (-576) (-576) 384 (-48) 0 0 qz hq4)
      (horner6_nonneg4 432 288 (-1584) 1104 (-256) 16 0 qz hq4)
      (horner6_nonneg4 0 576 (-1248) 928 (-288) 32 0 qz hq4)
      (horner6_nonneg4 0 0 0 0 0 0 0 qz hq4)
      (by ring)
  · rw [h] at hdz_lo hlin ⊢
    simp only [show (1 : ℤ) ≠ 2 by decide, ↓reduceIte] at hdz_lo
    have hdz_hi : dz ≤ qz - 1 := by
      by_contra hgt
      have h2 : qz ≤ dz := by omega
      nlinarith
    exact poly_case2_v3_bernstein _ (qz - 1) dz (qz - 1 - dz) (by omega) (by omega) (by omega)
      (horner6_nonneg4 96 72 (-24) 0 0 0 0 qz hq4)
      (horner6_nonneg4 496 476 (-256) 4 0 0 0 qz hq4)
      (horner6_nonneg4 816 1488 (-792) (-48) (-24) 0 0 qz hq4)
      (horner6_nonneg4 432 2232 (-816) (-384) (-48) 24 0 qz hq4)
      (horner6_nonneg4 0 1224 315 (-908) 26 68 (-5) qz hq4)
      (horner6_nonneg4 0 0 711 (-696) 90 48 (-9) qz hq4)
      (by ring)
  · rw [h] at hdz_lo hlin ⊢
    simp only [↓reduceIte] at hdz_lo
    have hdz_hi : dz ≤ qz - 1 := by
      by_contra hgt
      have h2 : qz ≤ dz := by omega
      nlinarith
    exact poly_case2_v3_bernstein _ (qz - 2) (dz - 1) (qz - 1 - dz)
      (by omega) (by omega) (by omega)
      (horner6_nonneg4 96 224 120 (-64) (-88) (-32) (-4) qz hq4)
      (horner6_nonneg4 496 1032 440 (-56) 8 48 12 qz hq4)
      (horner6_nonneg4 816 2400 768 0 320 192 24 qz hq4)
      (horner6_nonneg4 432 3312 528 184 48 (-320) (-104) qz hq4)
      (horner6_nonneg4 0 1872 1212 (-336) (-1192) (-224) 108 qz hq4)
      (horner6_nonneg4 0 0 1692 (-1488) (-376) 336 (-36) qz hq4)
      (by ring)

private lemma cubic_q4_le {x y : ℤ} (a b c d qz : ℤ) (hq4 : 4 ≤ qz)
    (hx : y - x = a * (qz - 4) ^ 3 + b * (qz - 4) ^ 2 + c * (qz - 4) + d)
    (ha : 0 ≤ a := by norm_num) (hb : 0 ≤ b := by norm_num)
    (hc : 0 ≤ c := by norm_num) (hd : 0 < d := by norm_num) : x ≤ y := by
  have hq4' : 0 ≤ qz - 4 := by omega
  have hpos : 0 < a * (qz - 4) ^ 3 + b * (qz - 4) ^ 2 + c * (qz - 4) + d := by positivity
  linarith

theorem poly_case2_v0_ge (qz r dz : ℤ) (hq4 : 4 ≤ qz) (hr_lo : -1 ≤ r) (hr_hi : r ≤ 2)
    (hdz_lo : (if r = 2 then 1 else 0) ≤ dz)
    (hA2 : (4 * qz + r) * (2 * (2 * qz + dz) - (4 * qz + r) + 1) - 4 * (2 * qz + dz) < 0) :
    let nz := 4 * qz + r
    let kz := 2 * qz + dz
    let A2 := nz * (2 * kz - nz + 1) - 4 * kz
    let A1 := kz * (nz * (nz + kz - 2) - 4 * kz * (kz - 1))
    2 * (-A2) * kz ≤ A1 := by
  intro nz kz A2 A1
  dsimp only [A1, A2, nz, kz]
  have hr_cases : r = -1 ∨ r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr_cases with rfl | rfl | rfl | rfl
  · simp only [show (-1 : ℤ) ≠ 2 by decide, ↓reduceIte] at hdz_lo
    have hdz0 : dz = 0 := by
      by_contra hne
      have hdz1 : 1 ≤ dz := by omega
      nlinarith
    subst hdz0
    exact cubic_q4_le 16 172 606 696 qz hq4 (by ring)
  · simp only [show (0 : ℤ) ≠ 2 by decide, ↓reduceIte] at hdz_lo
    have hdz0 : dz = 0 := by
      by_contra hne
      have hdz1 : 1 ≤ dz := by omega
      nlinarith
    subst hdz0
    exact cubic_q4_le 16 176 640 768 qz hq4 (by ring)
  · simp only [show (1 : ℤ) ≠ 2 by decide, ↓reduceIte] at hdz_lo
    have hdz_cases : dz = 0 ∨ dz = 1 := by
      by_contra hgt
      have hdz2 : 2 ≤ dz := by omega
      nlinarith
    rcases hdz_cases with rfl | rfl
    · exact cubic_q4_le 16 180 670 824 qz hq4 (by ring)
    · exact cubic_q4_le 16 196 790 1044 qz hq4 (by ring)
  · simp only [↓reduceIte] at hdz_lo
    have hdz1 : dz = 1 := by
      by_contra hne
      have hdz2 : 2 ≤ dz := by omega
      nlinarith
    subst hdz1
    exact cubic_q4_le 16 200 828 1134 qz hq4 (by ring)

end PolynomialHelpers

end

end Papers.arxiv_2506_08213
