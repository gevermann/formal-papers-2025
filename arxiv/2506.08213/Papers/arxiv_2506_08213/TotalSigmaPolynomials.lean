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
# Polynomial Non-Negativity Lemmas for the Split-Graph Total Sigma Bound

Auxiliary polynomial bounds in $q = \lfloor (n + 1) / 4 \rfloor$, $r = n - 4q \in \{-1, 0, 1, 2\}$,
and the clique-complement deficiency $u = k(n - k) - c$ used in the proof of Theorem 2.6
(`\label{paa}`, `\cite{m1}`) of Hamoud and Kornosov (`arXiv:2506.08213`).
-/

namespace Papers.arxiv_2506_08213

public section

section PolynomialHelpers

theorem poly_kq_small_u (qz r uz : ℤ) (hq4 : 4 ≤ qz) (hr_lo : -1 ≤ r) (hr_hi : r ≤ 2)
    (hu20 : 20 * uz ≤ 53 * qz) :
    let nz := 4 * qz + r
    0 ≤ 20 * (nz * (2 * nz - 1) - 4 * qz * (2 * nz - qz - 1)) +
      40 * nz * (qz - 1) - 20 * (nz - 4) * uz := by
  intro nz
  have hn4 : 0 ≤ nz - 4 := by dsimp [nz]; omega
  have hlin_ge : 20 * (nz * (2 * nz - 1) - 4 * qz * (2 * nz - qz - 1)) +
      40 * nz * (qz - 1) - 53 * qz * (nz - 4) ≤
      20 * (nz * (2 * nz - 1) - 4 * qz * (2 * nz - qz - 1)) +
      40 * nz * (qz - 1) - 20 * (nz - 4) * uz := by
    nlinarith
  have hpoly : 20 * (nz * (2 * nz - 1) - 4 * qz * (2 * nz - qz - 1)) +
      40 * nz * (qz - 1) - 53 * qz * (nz - 4) =
      28 * qz ^ 2 + (147 * r + 52) * qz + (40 * r ^ 2 - 60 * r) := by
    dsimp [nz]; ring
  have hr_cases : r = -1 ∨ r = 0 ∨ r = 1 ∨ r = 2 := by omega
  have hbound : 0 ≤ 20 * (nz * (2 * nz - 1) - 4 * qz * (2 * nz - qz - 1)) +
      40 * nz * (qz - 1) - 53 * qz * (nz - 4) := by
    rw [hpoly]
    rcases hr_cases with h | h | h | h <;> rw [h] <;> nlinarith
  linarith

theorem poly_kq_very_small_u (qz r uz : ℤ) (hq4 : 4 ≤ qz) (hr_lo : -1 ≤ r) (hr_hi : r ≤ 2)
    (huz0 : 0 ≤ uz) :
    let nz := 4 * qz + r
    0 ≤ 20 * (nz * (2 * nz - 1) - 4 * qz * (2 * nz - qz - 1)) + 80 * uz := by
  intro nz
  have hpoly : 20 * (nz * (2 * nz - 1) - 4 * qz * (2 * nz - qz - 1)) + 80 * uz =
      80 * qz ^ 2 + 160 * r * qz + (40 * r ^ 2 - 20 * r) + 80 * uz := by
    dsimp [nz]; ring
  have hr_cases : r = -1 ∨ r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rw [hpoly]
  rcases hr_cases with h | h | h | h <;> rw [h] <;> nlinarith

theorem poly_kq_large_u (qz r uz : ℤ) (hq4 : 4 ≤ qz) (hr_lo : -1 ≤ r) (hr_hi : r ≤ 2)
    (hu_large : 53 * qz + 1 ≤ 20 * uz) :
    let nz := 4 * qz + r
    0 ≤ 20 * ((3 * nz - 4 * qz) * uz ^ 2 +
      (nz - qz) * ((nz - qz) * (nz - 4 * qz) - 2 * (nz - 2 * qz)) * uz) := by
  intro nz
  have huz0 : 0 ≤ uz := by omega
  have h3n4q : 0 ≤ 3 * nz - 4 * qz := by dsimp [nz]; omega
  have hid : 20 * ((3 * nz - 4 * qz) * uz ^ 2 +
      (nz - qz) * ((nz - qz) * (nz - 4 * qz) - 2 * (nz - 2 * qz)) * uz) =
      uz * ((3 * nz - 4 * qz) * (20 * uz - (53 * qz + 1)) +
        ((3 * nz - 4 * qz) * (53 * qz + 1) +
          20 * (nz - qz) * ((nz - qz) * (nz - 4 * qz) - 2 * (nz - 2 * qz)))) := by
    ring
  have hpoly : (3 * nz - 4 * qz) * (53 * qz + 1) +
      20 * (nz - qz) * ((nz - qz) * (nz - 4 * qz) - 2 * (nz - 2 * qz)) =
      (180 * r + 184) * qz ^ 2 + (120 * r ^ 2 - 41 * r + 8) * qz +
        (20 * r ^ 3 - 40 * r ^ 2 + 3 * r) := by
    dsimp [nz]; ring
  have hr_cases : r = -1 ∨ r = 0 ∨ r = 1 ∨ r = 2 := by omega
  have hbase : 0 ≤ (3 * nz - 4 * qz) * (53 * qz + 1) +
      20 * (nz - qz) * ((nz - qz) * (nz - 4 * qz) - 2 * (nz - 2 * qz)) := by
    rw [hpoly]
    rcases hr_cases with h | h | h | h <;> rw [h] <;> nlinarith
  have h1 : 0 ≤ (3 * nz - 4 * qz) * (20 * uz - (53 * qz + 1)) :=
    mul_nonneg h3n4q (by linarith)
  rw [hid]
  exact mul_nonneg huz0 (by linarith)

theorem poly_kq1_large_u (qz r uz : ℤ) (hq4 : 4 ≤ qz) (hr_lo : -1 ≤ r) (hr_hi : r ≤ 2)
    (hu_large : (if r = -1 then 8 * qz else 6 * qz) ≤ uz) :
    let nz := 4 * qz + r
    let kz := qz + 1
    0 ≤ (3 * nz - 4 * kz) * uz ^ 2 +
      (nz - kz) * ((nz - kz) * (nz - 4 * kz) - 2 * (nz - 2 * kz)) * uz := by
  intro nz kz
  have huz0 : 0 ≤ uz := by split_ifs at hu_large <;> omega
  have hfac : (3 * nz - 4 * kz) * uz ^ 2 +
      (nz - kz) * ((nz - kz) * (nz - 4 * kz) - 2 * (nz - 2 * kz)) * uz =
      uz * ((3 * nz - 4 * kz) * uz +
        (nz - kz) * ((nz - kz) * (nz - 4 * kz) - 2 * (nz - 2 * kz))) := by
    ring
  rw [hfac]
  refine mul_nonneg huz0 ?_
  have hr_cases : r = -1 ∨ r = 0 ∨ r = 1 ∨ r = 2 := by omega
  dsimp [nz, kz]
  rcases hr_cases with h | h | h | h
  · rw [h] at hu_large ⊢
    simp only [↓reduceIte] at hu_large
    set du : ℤ := uz - 8 * qz
    have hdu0 : 0 ≤ du := by omega
    have huz_eq : uz = 8 * qz + du := by dsimp [du]; ring
    rw [huz_eq]
    have hid : (3 * (4 * qz + -1) - 4 * (qz + 1)) * (8 * qz + du) +
        (4 * qz + -1 - (qz + 1)) *
          ((4 * qz + -1 - (qz + 1)) * (4 * qz + -1 - 4 * (qz + 1)) -
            2 * (4 * qz + -1 - 2 * (qz + 1))) =
        (8 * qz - 7) * du + (7 * qz ^ 2 + 30 * qz - 32) := by ring
    rw [hid]
    nlinarith [sq_nonneg qz, mul_nonneg (by omega : (0 : ℤ) ≤ 8 * qz - 7) hdu0]
  · rw [h] at hu_large ⊢
    simp only [show (0 : ℤ) ≠ -1 by decide, ↓reduceIte] at hu_large
    set du : ℤ := uz - 6 * qz
    have hdu0 : 0 ≤ du := by omega
    have huz_eq : uz = 6 * qz + du := by dsimp [du]; ring
    rw [huz_eq]
    have hid : (3 * (4 * qz + 0) - 4 * (qz + 1)) * (6 * qz + du) +
        (4 * qz + 0 - (qz + 1)) *
          ((4 * qz + 0 - (qz + 1)) * (4 * qz + 0 - 4 * (qz + 1)) -
            2 * (4 * qz + 0 - 2 * (qz + 1))) =
        (8 * qz - 4) * du + (16 * qz - 8) := by ring
    rw [hid]
    nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ 8 * qz - 4) hdu0]
  · rw [h] at hu_large ⊢
    simp only [show (1 : ℤ) ≠ -1 by decide, ↓reduceIte] at hu_large
    set du : ℤ := uz - 6 * qz
    have hdu0 : 0 ≤ du := by omega
    have huz_eq : uz = 6 * qz + du := by dsimp [du]; ring
    rw [huz_eq]
    have hid : (3 * (4 * qz + 1) - 4 * (qz + 1)) * (6 * qz + du) +
        (4 * qz + 1 - (qz + 1)) *
          ((4 * qz + 1 - (qz + 1)) * (4 * qz + 1 - 4 * (qz + 1)) -
            2 * (4 * qz + 1 - 2 * (qz + 1))) =
        (8 * qz - 1) * du + 9 * qz ^ 2 := by ring
    rw [hid]
    nlinarith [sq_nonneg qz, mul_nonneg (by omega : (0 : ℤ) ≤ 8 * qz - 1) hdu0]
  · rw [h] at hu_large ⊢
    simp only [show (2 : ℤ) ≠ -1 by decide, ↓reduceIte] at hu_large
    set du : ℤ := uz - 6 * qz
    have hdu0 : 0 ≤ du := by omega
    have huz_eq : uz = 6 * qz + du := by dsimp [du]; ring
    rw [huz_eq]
    have hid : (3 * (4 * qz + 2) - 4 * (qz + 1)) * (6 * qz + du) +
        (4 * qz + 2 - (qz + 1)) *
          ((4 * qz + 2 - (qz + 1)) * (4 * qz + 2 - 4 * (qz + 1)) -
            2 * (4 * qz + 2 - 2 * (qz + 1))) =
        (8 * qz + 2) * du + (18 * qz ^ 2 - 4 * qz - 2) := by ring
    rw [hid]
    nlinarith [sq_nonneg qz, mul_nonneg (by omega : (0 : ℤ) ≤ 8 * qz + 2) hdu0]

theorem poly_kq1_end_u (qz r uz : ℤ) (hq4 : 4 ≤ qz) (hr_lo : -1 ≤ r) (hr_hi : r ≤ 2)
    (huz0 : 0 ≤ uz) (hu_end : uz ≤ 2 * qz) :
    let nz := 4 * qz + r
    let kz := qz + 1
    let cz := kz * (nz - kz) - uz
    0 ≤ qz * (nz - qz) * (nz - 1 - qz) ^ 2 -
      (nz * (kz * (nz - 1) ^ 2 + (nz - kz) * kz ^ 2 - (2 * nz - 1) * uz) -
        (kz * (kz - 1) + 2 * cz) ^ 2) := by
  intro nz kz cz
  have hr_cases : r = -1 ∨ r = 0 ∨ r = 1 ∨ r = 2 := by omega
  dsimp [cz, nz, kz]
  rcases hr_cases with h | h | h | h
  · rw [h]
    have hid : qz * (4 * qz + -1 - qz) * (4 * qz + -1 - 1 - qz) ^ 2 -
        ((4 * qz + -1) * ((qz + 1) * (4 * qz + -1 - 1) ^ 2 +
          (4 * qz + -1 - (qz + 1)) * (qz + 1) ^ 2 - (2 * (4 * qz + -1) - 1) * uz) -
          ((qz + 1) * (qz + 1 - 1) + 2 * ((qz + 1) * (4 * qz + -1 - (qz + 1)) - uz)) ^ 2) =
        (4 * qz ^ 2 - 32 * qz + 19) * uz + (33 * qz ^ 2 - 49 * qz + 18) + 4 * uz ^ 2 := by
      ring
    rw [hid]
    have hq_cases : qz = 4 ∨ qz = 5 ∨ qz = 6 ∨ qz = 7 ∨ 8 ≤ qz := by omega
    rcases hq_cases with hq | hq | hq | hq | hq8
    all_goals first
      | (rw [hq] at hu_end ⊢; nlinarith [sq_nonneg uz])
      | (have h1 : 0 ≤ (4 * qz ^ 2 - 32 * qz + 19) * uz := mul_nonneg (by nlinarith) huz0
         have h2 : 0 ≤ 33 * qz ^ 2 - 49 * qz + 18 := by nlinarith
         have h3 : 0 ≤ 4 * uz ^ 2 := by positivity
         linarith)
  · rw [h]
    have hid : qz * (4 * qz + 0 - qz) * (4 * qz + 0 - 1 - qz) ^ 2 -
        ((4 * qz + 0) * ((qz + 1) * (4 * qz + 0 - 1) ^ 2 +
          (4 * qz + 0 - (qz + 1)) * (qz + 1) ^ 2 - (2 * (4 * qz + 0) - 1) * uz) -
          ((qz + 1) * (qz + 1 - 1) + 2 * ((qz + 1) * (4 * qz + 0 - (qz + 1)) - uz)) ^ 2) =
        (4 * qz ^ 2 - 24 * qz + 8) * uz + (24 * qz ^ 2 - 20 * qz + 4) + 4 * uz ^ 2 := by
      ring
    rw [hid]
    have hq_cases : qz = 4 ∨ qz = 5 ∨ 6 ≤ qz := by omega
    rcases hq_cases with hq | hq | hq6
    · rw [hq] at hu_end ⊢; nlinarith [sq_nonneg uz]
    · rw [hq] at hu_end ⊢; nlinarith [sq_nonneg uz]
    · have h1 : 0 ≤ (4 * qz ^ 2 - 24 * qz + 8) * uz := mul_nonneg (by nlinarith) huz0
      have h2 : 0 ≤ 24 * qz ^ 2 - 20 * qz + 4 := by nlinarith
      have h3 : 0 ≤ 4 * uz ^ 2 := by positivity
      linarith
  · rw [h]
    have hid : qz * (4 * qz + 1 - qz) * (4 * qz + 1 - 1 - qz) ^ 2 -
        ((4 * qz + 1) * ((qz + 1) * (4 * qz + 1 - 1) ^ 2 +
          (4 * qz + 1 - (qz + 1)) * (qz + 1) ^ 2 - (2 * (4 * qz + 1) - 1) * uz) -
          ((qz + 1) * (qz + 1 - 1) + 2 * ((qz + 1) * (4 * qz + 1 - (qz + 1)) - uz)) ^ 2) =
        (4 * qz ^ 2 - 16 * qz + 1) * uz + (15 * qz ^ 2 - 3 * qz) + 4 * uz ^ 2 := by
      ring
    rw [hid]
    have h1 : 0 ≤ (4 * qz ^ 2 - 16 * qz + 1) * uz := mul_nonneg (by nlinarith) huz0
    have h2 : 0 ≤ 15 * qz ^ 2 - 3 * qz := by nlinarith
    have h3 : 0 ≤ 4 * uz ^ 2 := by positivity
    linarith
  · rw [h]
    have hid : qz * (4 * qz + 2 - qz) * (4 * qz + 2 - 1 - qz) ^ 2 -
        ((4 * qz + 2) * ((qz + 1) * (4 * qz + 2 - 1) ^ 2 +
          (4 * qz + 2 - (qz + 1)) * (qz + 1) ^ 2 - (2 * (4 * qz + 2) - 1) * uz) -
          ((qz + 1) * (qz + 1 - 1) + 2 * ((qz + 1) * (4 * qz + 2 - (qz + 1)) - uz)) ^ 2) =
        (4 * qz ^ 2 - 8 * qz - 2) * uz + (6 * qz ^ 2 + 2 * qz) + 4 * uz ^ 2 := by
      ring
    rw [hid]
    have h1 : 0 ≤ (4 * qz ^ 2 - 8 * qz - 2) * uz := mul_nonneg (by nlinarith) huz0
    have h2 : 0 ≤ 6 * qz ^ 2 + 2 * qz := by nlinarith
    have h3 : 0 ≤ 4 * uz ^ 2 := by positivity
    linarith

theorem poly_kq1_cheb_r012 (qz r uz : ℤ) (hq4 : 4 ≤ qz) (hr_lo : 0 ≤ r) (hr_hi : r ≤ 2)
    (hu_lo : 2 * qz + 1 ≤ uz) (hu_hi : uz ≤ 6 * qz - 1) :
    let nz := 4 * qz + r
    let kz := qz + 1
    let cz := kz * (nz - kz) - uz
    0 ≤ 3 * (qz * (nz - qz) * (nz - 1 - qz) ^ 2 -
        (nz * (kz * (nz - 1) ^ 2 + (nz - kz) * kz ^ 2 - (2 * nz + kz - 2) * uz) -
          (kz * (kz - 1) + 2 * cz) ^ 2)) - nz * uz ^ 2 := by
  intro nz kz cz
  have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  have h1 : 0 ≤ uz - (2 * qz + 1) := by omega
  have h2 : 0 ≤ 6 * qz - 1 - uz := by omega
  have hspan : 0 < 4 * qz - 2 := by omega
  dsimp [cz, nz, kz]
  rcases hr_cases with h | h | h
  · rw [h]
    have hid : (4 * qz - 2) * (3 * (qz * (4 * qz + 0 - qz) * (4 * qz + 0 - 1 - qz) ^ 2 -
          ((4 * qz + 0) * ((qz + 1) * (4 * qz + 0 - 1) ^ 2 +
            (4 * qz + 0 - (qz + 1)) * (qz + 1) ^ 2 - (2 * (4 * qz + 0) + (qz + 1) - 2) * uz) -
            ((qz + 1) * (qz + 1 - 1) + 2 * ((qz + 1) * (4 * qz + 0 - (qz + 1)) - uz)) ^ 2)) -
          (4 * qz + 0) * uz ^ 2) =
        (4 * qz - 12) * (4 * qz - 2) * (uz - (2 * qz + 1)) * (6 * qz - 1 - uz) +
        (((32 * qz - 16) * qz - 40) * qz + 48) * (6 * qz - 1 - uz) +
        ((96 * qz + 8) * qz) * (uz - (2 * qz + 1)) := by ring
    have hpos : 0 ≤ (4 * qz - 2) * (3 * (qz * (4 * qz + 0 - qz) * (4 * qz + 0 - 1 - qz) ^ 2 -
          ((4 * qz + 0) * ((qz + 1) * (4 * qz + 0 - 1) ^ 2 +
            (4 * qz + 0 - (qz + 1)) * (qz + 1) ^ 2 - (2 * (4 * qz + 0) + (qz + 1) - 2) * uz) -
            ((qz + 1) * (qz + 1 - 1) + 2 * ((qz + 1) * (4 * qz + 0 - (qz + 1)) - uz)) ^ 2)) -
          (4 * qz + 0) * uz ^ 2) := by
      rw [hid]
      have ht1 : 0 ≤ (4 * qz - 12) * (4 * qz - 2) * (uz - (2 * qz + 1)) * (6 * qz - 1 - uz) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by omega) (by omega)) h1) h2
      have ht2 : 0 ≤ (((32 * qz - 16) * qz - 40) * qz + 48) * (6 * qz - 1 - uz) := by
        have hc : 0 ≤ ((32 * qz - 16) * qz - 40) * qz + 48 := by nlinarith [sq_nonneg qz]
        exact mul_nonneg hc h2
      have ht3 : 0 ≤ ((96 * qz + 8) * qz) * (uz - (2 * qz + 1)) := by
        have hc : 0 ≤ (96 * qz + 8) * qz := by nlinarith
        exact mul_nonneg hc h1
      linarith
    exact nonneg_of_mul_nonneg_right hpos hspan
  · rw [h]
    have hid : (4 * qz - 2) * (3 * (qz * (4 * qz + 1 - qz) * (4 * qz + 1 - 1 - qz) ^ 2 -
          ((4 * qz + 1) * ((qz + 1) * (4 * qz + 1 - 1) ^ 2 +
            (4 * qz + 1 - (qz + 1)) * (qz + 1) ^ 2 - (2 * (4 * qz + 1) + (qz + 1) - 2) * uz) -
            ((qz + 1) * (qz + 1 - 1) + 2 * ((qz + 1) * (4 * qz + 1 - (qz + 1)) - uz)) ^ 2)) -
          (4 * qz + 1) * uz ^ 2) =
        (4 * qz - 11) * (4 * qz - 2) * (uz - (2 * qz + 1)) * (6 * qz - 1 - uz) +
        (((32 * qz + 7) * qz - 8) * qz + 14) * (6 * qz - 1 - uz) +
        ((195 * qz - 82) * qz + 8) * (uz - (2 * qz + 1)) := by ring
    have hpos : 0 ≤ (4 * qz - 2) * (3 * (qz * (4 * qz + 1 - qz) * (4 * qz + 1 - 1 - qz) ^ 2 -
          ((4 * qz + 1) * ((qz + 1) * (4 * qz + 1 - 1) ^ 2 +
            (4 * qz + 1 - (qz + 1)) * (qz + 1) ^ 2 - (2 * (4 * qz + 1) + (qz + 1) - 2) * uz) -
            ((qz + 1) * (qz + 1 - 1) + 2 * ((qz + 1) * (4 * qz + 1 - (qz + 1)) - uz)) ^ 2)) -
          (4 * qz + 1) * uz ^ 2) := by
      rw [hid]
      have ht1 : 0 ≤ (4 * qz - 11) * (4 * qz - 2) * (uz - (2 * qz + 1)) * (6 * qz - 1 - uz) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by omega) (by omega)) h1) h2
      have ht2 : 0 ≤ (((32 * qz + 7) * qz - 8) * qz + 14) * (6 * qz - 1 - uz) := by
        have hc : 0 ≤ ((32 * qz + 7) * qz - 8) * qz + 14 := by nlinarith [sq_nonneg qz]
        exact mul_nonneg hc h2
      have ht3 : 0 ≤ ((195 * qz - 82) * qz + 8) * (uz - (2 * qz + 1)) := by
        have hc : 0 ≤ (195 * qz - 82) * qz + 8 := by nlinarith
        exact mul_nonneg hc h1
      linarith
    exact nonneg_of_mul_nonneg_right hpos hspan
  · rw [h]
    have hid : (4 * qz - 2) * (3 * (qz * (4 * qz + 2 - qz) * (4 * qz + 2 - 1 - qz) ^ 2 -
          ((4 * qz + 2) * ((qz + 1) * (4 * qz + 2 - 1) ^ 2 +
            (4 * qz + 2 - (qz + 1)) * (qz + 1) ^ 2 - (2 * (4 * qz + 2) + (qz + 1) - 2) * uz) -
            ((qz + 1) * (qz + 1 - 1) + 2 * ((qz + 1) * (4 * qz + 2 - (qz + 1)) - uz)) ^ 2)) -
          (4 * qz + 2) * uz ^ 2) =
        (4 * qz - 10) * (4 * qz - 2) * (uz - (2 * qz + 1)) * (6 * qz - 1 - uz) +
        (((32 * qz + 30) * qz + 12) * qz + 4) * (6 * qz - 1 - uz) +
        ((294 * qz - 136) * qz + 16) * (uz - (2 * qz + 1)) := by ring
    have hpos : 0 ≤ (4 * qz - 2) * (3 * (qz * (4 * qz + 2 - qz) * (4 * qz + 2 - 1 - qz) ^ 2 -
          ((4 * qz + 2) * ((qz + 1) * (4 * qz + 2 - 1) ^ 2 +
            (4 * qz + 2 - (qz + 1)) * (qz + 1) ^ 2 - (2 * (4 * qz + 2) + (qz + 1) - 2) * uz) -
            ((qz + 1) * (qz + 1 - 1) + 2 * ((qz + 1) * (4 * qz + 2 - (qz + 1)) - uz)) ^ 2)) -
          (4 * qz + 2) * uz ^ 2) := by
      rw [hid]
      have ht1 : 0 ≤ (4 * qz - 10) * (4 * qz - 2) * (uz - (2 * qz + 1)) * (6 * qz - 1 - uz) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by omega) (by omega)) h1) h2
      have ht2 : 0 ≤ (((32 * qz + 30) * qz + 12) * qz + 4) * (6 * qz - 1 - uz) := by
        have hc : 0 ≤ ((32 * qz + 30) * qz + 12) * qz + 4 := by nlinarith [sq_nonneg qz]
        exact mul_nonneg hc h2
      have ht3 : 0 ≤ ((294 * qz - 136) * qz + 16) * (uz - (2 * qz + 1)) := by
        have hc : 0 ≤ (294 * qz - 136) * qz + 16 := by nlinarith
        exact mul_nonneg hc h1
      linarith
    exact nonneg_of_mul_nonneg_right hpos hspan

theorem poly_kq1_cheb_rm1 (qz uz : ℤ) (hq4 : 4 ≤ qz)
    (hu_lo : 2 * qz + 1 ≤ uz) (hu_hi : uz ≤ 8 * qz - 1) :
    let nz := 4 * qz + -1
    let kz := qz + 1
    let cz := kz * (nz - kz) - uz
    0 ≤ 4 * (qz * (nz - qz) * (nz - 1 - qz) ^ 2 -
        (nz * (kz * (nz - 1) ^ 2 + (nz - kz) * kz ^ 2 - (2 * nz + kz - 2) * uz) -
          (kz * (kz - 1) + 2 * cz) ^ 2)) - nz * uz ^ 2 := by
  intro nz kz cz
  dsimp [cz, nz, kz]
  have hq_cases : qz = 4 ∨ 5 ≤ qz := by omega
  rcases hq_cases with hq | hq5
  · rw [hq] at hu_lo hu_hi ⊢
    have hid4 : 4 * (4 * (4 * 4 + -1 - 4) * (4 * 4 + -1 - 1 - 4) ^ 2 -
          ((4 * 4 + -1) * ((4 + 1) * (4 * 4 + -1 - 1) ^ 2 +
            (4 * 4 + -1 - (4 + 1)) * (4 + 1) ^ 2 - (2 * (4 * 4 + -1) + (4 + 1) - 2) * uz) -
            ((4 + 1) * (4 + 1 - 1) + 2 * ((4 + 1) * (4 * 4 + -1 - (4 + 1)) - uz)) ^ 2)) -
          (4 * 4 + -1) * uz ^ 2 =
        1400 + 60 * uz + uz ^ 2 := by ring
    rw [hid4]
    nlinarith [sq_nonneg uz]
  · have h1 : 0 ≤ uz - (2 * qz + 1) := by omega
    have h2 : 0 ≤ 8 * qz - 1 - uz := by omega
    have hspan : 0 < 6 * qz - 2 := by omega
    have hid : (6 * qz - 2) * (4 * (qz * (4 * qz + -1 - qz) * (4 * qz + -1 - 1 - qz) ^ 2 -
          ((4 * qz + -1) * ((qz + 1) * (4 * qz + -1 - 1) ^ 2 +
            (4 * qz + -1 - (qz + 1)) * (qz + 1) ^ 2 - (2 * (4 * qz + -1) + (qz + 1) - 2) * uz) -
            ((qz + 1) * (qz + 1 - 1) + 2 * ((qz + 1) * (4 * qz + -1 - (qz + 1)) - uz)) ^ 2)) -
          (4 * qz + -1) * uz ^ 2) =
        (4 * qz - 17) * (6 * qz - 2) * (uz - (2 * qz + 1)) * (8 * qz - 1 - uz) +
        (((48 * qz - 48) * qz - 112) * qz + 165) * (8 * qz - 1 - uz) +
        ((196 * qz + 268) * qz + 13) * (uz - (2 * qz + 1)) := by ring
    have hpos : 0 ≤ (6 * qz - 2) * (4 * (qz * (4 * qz + -1 - qz) * (4 * qz + -1 - 1 - qz) ^ 2 -
          ((4 * qz + -1) * ((qz + 1) * (4 * qz + -1 - 1) ^ 2 +
            (4 * qz + -1 - (qz + 1)) * (qz + 1) ^ 2 - (2 * (4 * qz + -1) + (qz + 1) - 2) * uz) -
            ((qz + 1) * (qz + 1 - 1) + 2 * ((qz + 1) * (4 * qz + -1 - (qz + 1)) - uz)) ^ 2)) -
          (4 * qz + -1) * uz ^ 2) := by
      rw [hid]
      have ht1 : 0 ≤ (4 * qz - 17) * (6 * qz - 2) * (uz - (2 * qz + 1)) * (8 * qz - 1 - uz) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by omega) (by omega)) h1) h2
      have ht2 : 0 ≤ (((48 * qz - 48) * qz - 112) * qz + 165) * (8 * qz - 1 - uz) := by
        have hc : 0 ≤ ((48 * qz - 48) * qz - 112) * qz + 165 := by nlinarith [sq_nonneg qz]
        exact mul_nonneg hc h2
      have ht3 : 0 ≤ ((196 * qz + 268) * qz + 13) * (uz - (2 * qz + 1)) := by
        have hc : 0 ≤ (196 * qz + 268) * qz + 13 := by nlinarith
        exact mul_nonneg hc h1
      linarith
    exact nonneg_of_mul_nonneg_right hpos hspan

private lemma horner4_nonneg (a4 a3 a2 a1 a0 qz : ℤ) (hq4 : 4 ≤ qz)
    (h4 : 0 ≤ a4) (h3 : 0 ≤ 4 * a4 + a3)
    (h2 : 0 ≤ 4 * (4 * a4 + a3) + a2)
    (h1 : 0 ≤ 4 * (4 * (4 * a4 + a3) + a2) + a1)
    (h0 : 0 ≤ 4 * (4 * (4 * (4 * a4 + a3) + a2) + a1) + a0) :
    0 ≤ (((a4 * qz + a3) * qz + a2) * qz + a1) * qz + a0 := by
  have s3 : 4 * a4 + a3 ≤ a4 * qz + a3 := by nlinarith
  have s2 : 4 * (4 * a4 + a3) + a2 ≤ (a4 * qz + a3) * qz + a2 := by nlinarith
  have s1 : 4 * (4 * (4 * a4 + a3) + a2) + a1 ≤ ((a4 * qz + a3) * qz + a2) * qz + a1 := by
    nlinarith
  nlinarith

theorem poly_kq1_Abm_r012 (qz r uz : ℤ) (hq4 : 4 ≤ qz) (hr_lo : 0 ≤ r) (hr_hi : r ≤ 2)
    (hu_lo : 2 * qz + 1 ≤ uz) (hu_hi : uz ≤ 6 * qz - 1) :
    let nz := 4 * qz + r
    let kz := qz + 1
    let bz := nz - kz
    let cz := kz * bz - uz
    0 ≤ 3 * (bz * (qz * (nz - qz) * (nz - 1 - qz) ^ 2)) -
      (nz * (3 * (bz * (kz * (kz - 1) ^ 2 + (nz + kz - 2) * cz) + cz ^ 2) -
          (bz - kz) * (3 * bz - (uz + 1)) * uz) -
        3 * (bz * (kz * (kz - 1) + 2 * cz) ^ 2)) := by
  intro nz kz bz cz
  have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  have h1 : 0 ≤ uz - (2 * qz + 1) := by omega
  have h2 : 0 ≤ 6 * qz - 1 - uz := by omega
  have hspan : 0 < 4 * qz - 2 := by omega
  dsimp [cz, bz, nz, kz]
  rcases hr_cases with h | h | h
  · rw [h]
    have hid : (4 * qz - 2) * (3 * ((4 * qz + 0 - (qz + 1)) *
          (qz * (4 * qz + 0 - qz) * (4 * qz + 0 - 1 - qz) ^ 2)) -
        ((4 * qz + 0) * (3 * ((4 * qz + 0 - (qz + 1)) *
              ((qz + 1) * (qz + 1 - 1) ^ 2 + (4 * qz + 0 + (qz + 1) - 2) *
                ((qz + 1) * (4 * qz + 0 - (qz + 1)) - uz)) +
              ((qz + 1) * (4 * qz + 0 - (qz + 1)) - uz) ^ 2) -
            (4 * qz + 0 - (qz + 1) - (qz + 1)) * (3 * (4 * qz + 0 - (qz + 1)) - (uz + 1)) * uz) -
          3 * ((4 * qz + 0 - (qz + 1)) *
            ((qz + 1) * (qz + 1 - 1) + 2 * ((qz + 1) * (4 * qz + 0 - (qz + 1)) - uz)) ^ 2))) =
        (8 * qz ^ 2 - 32 * qz + 12) * (4 * qz - 2) * (uz - (2 * qz + 1)) * (6 * qz - 1 - uz) +
        ((((112 * qz - 112) * qz - 124) * qz + 184) * qz - 48) * (6 * qz - 1 - uz) +
        ((((144 * qz - 96) * qz + 84) * qz - 24) * qz + 0) * (uz - (2 * qz + 1)) := by
      ring
    have hpos : 0 ≤ (4 * qz - 2) * (3 * ((4 * qz + 0 - (qz + 1)) *
          (qz * (4 * qz + 0 - qz) * (4 * qz + 0 - 1 - qz) ^ 2)) -
        ((4 * qz + 0) * (3 * ((4 * qz + 0 - (qz + 1)) *
              ((qz + 1) * (qz + 1 - 1) ^ 2 + (4 * qz + 0 + (qz + 1) - 2) *
                ((qz + 1) * (4 * qz + 0 - (qz + 1)) - uz)) +
              ((qz + 1) * (4 * qz + 0 - (qz + 1)) - uz) ^ 2) -
            (4 * qz + 0 - (qz + 1) - (qz + 1)) * (3 * (4 * qz + 0 - (qz + 1)) - (uz + 1)) * uz) -
          3 * ((4 * qz + 0 - (qz + 1)) *
            ((qz + 1) * (qz + 1 - 1) + 2 * ((qz + 1) * (4 * qz + 0 - (qz + 1)) - uz)) ^ 2))) := by
      rw [hid]
      have ht1 : 0 ≤ (8 * qz ^ 2 - 32 * qz + 12) * (4 * qz - 2) *
          (uz - (2 * qz + 1)) * (6 * qz - 1 - uz) := by
        have hc : 0 ≤ 8 * qz ^ 2 - 32 * qz + 12 := by nlinarith
        exact mul_nonneg (mul_nonneg (mul_nonneg hc (by omega)) h1) h2
      have ht2 : 0 ≤ ((((112 * qz - 112) * qz - 124) * qz + 184) * qz - 48) *
          (6 * qz - 1 - uz) :=
        mul_nonneg (horner4_nonneg 112 (-112) (-124) 184 (-48) qz hq4
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) h2
      have ht3 : 0 ≤ ((((144 * qz - 96) * qz + 84) * qz - 24) * qz + 0) *
          (uz - (2 * qz + 1)) :=
        mul_nonneg (horner4_nonneg 144 (-96) 84 (-24) 0 qz hq4
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) h1
      linarith
    exact nonneg_of_mul_nonneg_right hpos hspan
  · rw [h]
    have hid : (4 * qz - 2) * (3 * ((4 * qz + 1 - (qz + 1)) *
          (qz * (4 * qz + 1 - qz) * (4 * qz + 1 - 1 - qz) ^ 2)) -
        ((4 * qz + 1) * (3 * ((4 * qz + 1 - (qz + 1)) *
              ((qz + 1) * (qz + 1 - 1) ^ 2 + (4 * qz + 1 + (qz + 1) - 2) *
                ((qz + 1) * (4 * qz + 1 - (qz + 1)) - uz)) +
              ((qz + 1) * (4 * qz + 1 - (qz + 1)) - uz) ^ 2) -
            (4 * qz + 1 - (qz + 1) - (qz + 1)) * (3 * (4 * qz + 1 - (qz + 1)) - (uz + 1)) * uz) -
          3 * ((4 * qz + 1 - (qz + 1)) *
            ((qz + 1) * (qz + 1 - 1) + 2 * ((qz + 1) * (4 * qz + 1 - (qz + 1)) - uz)) ^ 2))) =
        (8 * qz ^ 2 - 26 * qz + 2) * (4 * qz - 2) * (uz - (2 * qz + 1)) * (6 * qz - 1 - uz) +
        ((((112 * qz - 7) * qz - 60) * qz + 31) * qz - 1) * (6 * qz - 1 - uz) +
        ((((144 * qz + 237) * qz - 210) * qz + 45) * qz - 3) * (uz - (2 * qz + 1)) := by
      ring
    have hpos : 0 ≤ (4 * qz - 2) * (3 * ((4 * qz + 1 - (qz + 1)) *
          (qz * (4 * qz + 1 - qz) * (4 * qz + 1 - 1 - qz) ^ 2)) -
        ((4 * qz + 1) * (3 * ((4 * qz + 1 - (qz + 1)) *
              ((qz + 1) * (qz + 1 - 1) ^ 2 + (4 * qz + 1 + (qz + 1) - 2) *
                ((qz + 1) * (4 * qz + 1 - (qz + 1)) - uz)) +
              ((qz + 1) * (4 * qz + 1 - (qz + 1)) - uz) ^ 2) -
            (4 * qz + 1 - (qz + 1) - (qz + 1)) * (3 * (4 * qz + 1 - (qz + 1)) - (uz + 1)) * uz) -
          3 * ((4 * qz + 1 - (qz + 1)) *
            ((qz + 1) * (qz + 1 - 1) + 2 * ((qz + 1) * (4 * qz + 1 - (qz + 1)) - uz)) ^ 2))) := by
      rw [hid]
      have ht1 : 0 ≤ (8 * qz ^ 2 - 26 * qz + 2) * (4 * qz - 2) *
          (uz - (2 * qz + 1)) * (6 * qz - 1 - uz) := by
        have hc : 0 ≤ 8 * qz ^ 2 - 26 * qz + 2 := by nlinarith
        exact mul_nonneg (mul_nonneg (mul_nonneg hc (by omega)) h1) h2
      have ht2 : 0 ≤ ((((112 * qz - 7) * qz - 60) * qz + 31) * qz - 1) *
          (6 * qz - 1 - uz) :=
        mul_nonneg (horner4_nonneg 112 (-7) (-60) 31 (-1) qz hq4
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) h2
      have ht3 : 0 ≤ ((((144 * qz + 237) * qz - 210) * qz + 45) * qz - 3) *
          (uz - (2 * qz + 1)) :=
        mul_nonneg (horner4_nonneg 144 237 (-210) 45 (-3) qz hq4
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) h1
      linarith
    exact nonneg_of_mul_nonneg_right hpos hspan
  · rw [h]
    have hid : (4 * qz - 2) * (3 * ((4 * qz + 2 - (qz + 1)) *
          (qz * (4 * qz + 2 - qz) * (4 * qz + 2 - 1 - qz) ^ 2)) -
        ((4 * qz + 2) * (3 * ((4 * qz + 2 - (qz + 1)) *
              ((qz + 1) * (qz + 1 - 1) ^ 2 + (4 * qz + 2 + (qz + 1) - 2) *
                ((qz + 1) * (4 * qz + 2 - (qz + 1)) - uz)) +
              ((qz + 1) * (4 * qz + 2 - (qz + 1)) - uz) ^ 2) -
            (4 * qz + 2 - (qz + 1) - (qz + 1)) * (3 * (4 * qz + 2 - (qz + 1)) - (uz + 1)) * uz) -
          3 * ((4 * qz + 2 - (qz + 1)) *
            ((qz + 1) * (qz + 1 - 1) + 2 * ((qz + 1) * (4 * qz + 2 - (qz + 1)) - uz)) ^ 2))) =
        (8 * qz ^ 2 - 20 * qz - 6) * (4 * qz - 2) * (uz - (2 * qz + 1)) * (6 * qz - 1 - uz) +
        ((((112 * qz + 98) * qz + 14) * qz - 2) * qz + 0) * (6 * qz - 1 - uz) +
        ((((144 * qz + 570) * qz - 198) * qz - 42) * qz + 12) * (uz - (2 * qz + 1)) := by
      ring
    have hpos : 0 ≤ (4 * qz - 2) * (3 * ((4 * qz + 2 - (qz + 1)) *
          (qz * (4 * qz + 2 - qz) * (4 * qz + 2 - 1 - qz) ^ 2)) -
        ((4 * qz + 2) * (3 * ((4 * qz + 2 - (qz + 1)) *
              ((qz + 1) * (qz + 1 - 1) ^ 2 + (4 * qz + 2 + (qz + 1) - 2) *
                ((qz + 1) * (4 * qz + 2 - (qz + 1)) - uz)) +
              ((qz + 1) * (4 * qz + 2 - (qz + 1)) - uz) ^ 2) -
            (4 * qz + 2 - (qz + 1) - (qz + 1)) * (3 * (4 * qz + 2 - (qz + 1)) - (uz + 1)) * uz) -
          3 * ((4 * qz + 2 - (qz + 1)) *
            ((qz + 1) * (qz + 1 - 1) + 2 * ((qz + 1) * (4 * qz + 2 - (qz + 1)) - uz)) ^ 2))) := by
      rw [hid]
      have ht1 : 0 ≤ (8 * qz ^ 2 - 20 * qz - 6) * (4 * qz - 2) *
          (uz - (2 * qz + 1)) * (6 * qz - 1 - uz) := by
        have hc : 0 ≤ 8 * qz ^ 2 - 20 * qz - 6 := by nlinarith
        exact mul_nonneg (mul_nonneg (mul_nonneg hc (by omega)) h1) h2
      have ht2 : 0 ≤ ((((112 * qz + 98) * qz + 14) * qz - 2) * qz + 0) *
          (6 * qz - 1 - uz) :=
        mul_nonneg (horner4_nonneg 112 98 14 (-2) 0 qz hq4
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) h2
      have ht3 : 0 ≤ ((((144 * qz + 570) * qz - 198) * qz - 42) * qz + 12) *
          (uz - (2 * qz + 1)) :=
        mul_nonneg (horner4_nonneg 144 570 (-198) (-42) 12 qz hq4
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) h1
      linarith
    exact nonneg_of_mul_nonneg_right hpos hspan

theorem poly_kq1_Abm_rm1 (qz uz : ℤ) (hq4 : 4 ≤ qz)
    (hu_lo : 2 * qz + 1 ≤ uz) (hu_hi : uz ≤ 8 * qz - 1) :
    let nz := 4 * qz + -1
    let kz := qz + 1
    let bz := nz - kz
    let cz := kz * bz - uz
    0 ≤ 4 * (bz * (qz * (nz - qz) * (nz - 1 - qz) ^ 2)) -
      (nz * (4 * (bz * (kz * (kz - 1) ^ 2 + (nz + kz - 2) * cz) + cz ^ 2) -
          (bz - kz) * (4 * bz - (uz + 1)) * uz) -
        4 * (bz * (kz * (kz - 1) + 2 * cz) ^ 2)) := by
  intro nz kz bz cz
  dsimp [cz, bz, nz, kz]
  have hq_cases : qz = 4 ∨ qz = 5 ∨ 6 ≤ qz := by omega
  rcases hq_cases with hq | hq | hq6
  · rw [hq] at hu_lo hu_hi ⊢
    have hid4 : 4 * ((4 * 4 + -1 - (4 + 1)) *
          (4 * (4 * 4 + -1 - 4) * (4 * 4 + -1 - 1 - 4) ^ 2)) -
        ((4 * 4 + -1) * (4 * ((4 * 4 + -1 - (4 + 1)) *
              ((4 + 1) * (4 + 1 - 1) ^ 2 + (4 * 4 + -1 + (4 + 1) - 2) *
                ((4 + 1) * (4 * 4 + -1 - (4 + 1)) - uz)) +
              ((4 + 1) * (4 * 4 + -1 - (4 + 1)) - uz) ^ 2) -
            (4 * 4 + -1 - (4 + 1) - (4 + 1)) * (4 * (4 * 4 + -1 - (4 + 1)) - (uz + 1)) * uz) -
          4 * ((4 * 4 + -1 - (4 + 1)) *
            ((4 + 1) * (4 + 1 - 1) + 2 * ((4 + 1) * (4 * 4 + -1 - (4 + 1)) - uz)) ^ 2)) =
        14000 + 525 * uz + 25 * uz ^ 2 := by ring
    rw [hid4]
    nlinarith [sq_nonneg uz]
  · rw [hq] at hu_lo hu_hi ⊢
    have hid5 : 4 * ((4 * 5 + -1 - (5 + 1)) *
          (5 * (4 * 5 + -1 - 5) * (4 * 5 + -1 - 1 - 5) ^ 2)) -
        ((4 * 5 + -1) * (4 * ((4 * 5 + -1 - (5 + 1)) *
              ((5 + 1) * (5 + 1 - 1) ^ 2 + (4 * 5 + -1 + (5 + 1) - 2) *
                ((5 + 1) * (4 * 5 + -1 - (5 + 1)) - uz)) +
              ((5 + 1) * (4 * 5 + -1 - (5 + 1)) - uz) ^ 2) -
            (4 * 5 + -1 - (5 + 1) - (5 + 1)) * (4 * (4 * 5 + -1 - (5 + 1)) - (uz + 1)) * uz) -
          4 * ((4 * 5 + -1 - (5 + 1)) *
            ((5 + 1) * (5 + 1 - 1) + 2 * ((5 + 1) * (4 * 5 + -1 - (5 + 1)) - uz)) ^ 2)) =
        31096 + 2675 * uz - uz ^ 2 := by ring
    rw [hid5]
    nlinarith [sq_nonneg uz]
  · have h1 : 0 ≤ uz - (2 * qz + 1) := by omega
    have h2 : 0 ≤ 8 * qz - 1 - uz := by omega
    have hspan : 0 < 6 * qz - 2 := by omega
    have hid : (6 * qz - 2) * (4 * ((4 * qz + -1 - (qz + 1)) *
          (qz * (4 * qz + -1 - qz) * (4 * qz + -1 - 1 - qz) ^ 2)) -
        ((4 * qz + -1) * (4 * ((4 * qz + -1 - (qz + 1)) *
              ((qz + 1) * (qz + 1 - 1) ^ 2 + (4 * qz + -1 + (qz + 1) - 2) *
                ((qz + 1) * (4 * qz + -1 - (qz + 1)) - uz)) +
              ((qz + 1) * (4 * qz + -1 - (qz + 1)) - uz) ^ 2) -
            (4 * qz + -1 - (qz + 1) - (qz + 1)) * (4 * (4 * qz + -1 - (qz + 1)) - (uz + 1)) * uz) -
          4 * ((4 * qz + -1 - (qz + 1)) *
            ((qz + 1) * (qz + 1 - 1) + 2 * ((qz + 1) * (4 * qz + -1 - (qz + 1)) - uz)) ^ 2))) =
        (8 * qz ^ 2 - 46 * qz + 31) * (6 * qz - 2) * (uz - (2 * qz + 1)) * (8 * qz - 1 - uz) +
        ((((160 * qz - 292) * qz - 256) * qz + 726) * qz - 330) * (8 * qz - 1 - uz) +
        ((((256 * qz - 372) * qz + 936) * qz - 596) * qz - 20) * (uz - (2 * qz + 1)) := by
      ring
    have hpos : 0 ≤ (6 * qz - 2) * (4 * ((4 * qz + -1 - (qz + 1)) *
          (qz * (4 * qz + -1 - qz) * (4 * qz + -1 - 1 - qz) ^ 2)) -
        ((4 * qz + -1) * (4 * ((4 * qz + -1 - (qz + 1)) *
              ((qz + 1) * (qz + 1 - 1) ^ 2 + (4 * qz + -1 + (qz + 1) - 2) *
                ((qz + 1) * (4 * qz + -1 - (qz + 1)) - uz)) +
              ((qz + 1) * (4 * qz + -1 - (qz + 1)) - uz) ^ 2) -
            (4 * qz + -1 - (qz + 1) - (qz + 1)) * (4 * (4 * qz + -1 - (qz + 1)) - (uz + 1)) * uz) -
          4 * ((4 * qz + -1 - (qz + 1)) *
            ((qz + 1) * (qz + 1 - 1) + 2 * ((qz + 1) * (4 * qz + -1 - (qz + 1)) - uz)) ^ 2))) := by
      rw [hid]
      have ht1 : 0 ≤ (8 * qz ^ 2 - 46 * qz + 31) * (6 * qz - 2) *
          (uz - (2 * qz + 1)) * (8 * qz - 1 - uz) := by
        have hc : 0 ≤ 8 * qz ^ 2 - 46 * qz + 31 := by nlinarith
        exact mul_nonneg (mul_nonneg (mul_nonneg hc (by omega)) h1) h2
      have ht2 : 0 ≤ ((((160 * qz - 292) * qz - 256) * qz + 726) * qz - 330) *
          (8 * qz - 1 - uz) :=
        mul_nonneg (horner4_nonneg 160 (-292) (-256) 726 (-330) qz hq4
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) h2
      have ht3 : 0 ≤ ((((256 * qz - 372) * qz + 936) * qz - 596) * qz - 20) *
          (uz - (2 * qz + 1)) :=
        mul_nonneg (horner4_nonneg 256 (-372) 936 (-596) (-20) qz hq4
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) h1
      linarith
    exact nonneg_of_mul_nonneg_right hpos hspan

end PolynomialHelpers

end

end Papers.arxiv_2506_08213
