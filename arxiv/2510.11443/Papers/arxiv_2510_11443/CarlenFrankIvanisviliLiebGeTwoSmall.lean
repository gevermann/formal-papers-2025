module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hajime Sato, Nagi Suzuki, Shingo Takeuchi,
   "Properties of generalized Jacobi elliptic functions with three parameters",
   arXiv:2510.11443, https://arxiv.org/abs/2510.11443. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_11443.CarlenFrankIvanisviliLiebGeTwoEst

/-!
# Small-$t$ Nonpositivity of `cfilHtilde` ($p \ge 2$)

This module establishes the nonpositivity of `cfilHtilde r t` on $0 < t \le 4/5$
for $r \in (0, 1)$, handling both $r \in (0, 1/2]$ and $r \in [1/2, 1)$.

## Main declarations

* `Papers.arxiv_2510_11443.cfilHtilde_nonpos_small`: nonpositivity of `cfilHtilde r t` for
  $r \in (0, 1)$ and $0 < t \le 4/5$.

## Source correspondence

* `arxiv_2024jacobi3para.tex` (`\label{sec:edmunds}`, lines 1463–1470, `arXiv:2510.11443`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_11443

open Filter Real Set
open scoped Topology

private lemma cosh_sub_one_bounds {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 4 / 5) :
    t ^ 2 / 2 + t ^ 4 / 24 ≤ Real.cosh t - 1 ∧
      Real.cosh t - 1 ≤ t ^ 2 / 2 + 43 / 1000 * t ^ 4 := by
  have h1 := Real.sum_le_exp_of_nonneg ht0.le 6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1; norm_num at h1
  have h2 := exp_neg_alternating_nonneg 6 ht0.le
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h2; norm_num at h2
  have h3 := Real.exp_bound' ht0.le (by linarith only [ht1]) (n := 6) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h3; norm_num at h3
  have h4 := exp_neg_le_poly6 ht0.le
  have ht2 : t ^ 2 ≤ 16 / 25 := by nlinarith only [ht0, ht1]
  have ht6 : t ^ 6 ≤ (16 / 25) * t ^ 4 := by
    calc t ^ 6 = t ^ 2 * t ^ 4 := by ring
      _ ≤ (16 / 25) * t ^ 4 := by gcongr
  rw [Real.cosh_eq]
  exact ⟨by linarith only [h1, h2], by linarith only [h3, h4, ht6, pow_nonneg ht0.le 4]⟩

private def poly1AMain (s t : ℝ) : ℝ :=
  ((-1 / 4 : ℝ) + (3 / 16 : ℝ) * t - (111 / 8000 : ℝ) * t ^ 2 +
    ((4177 / 36000 : ℝ) * t ^ 4 + (27075253 / 432000000 : ℝ) * t ^ 6 +
      (16301287 / 1512000000 : ℝ) * t ^ 8 + (1933039 / 2520000000 : ℝ) * t ^ 10 +
      (28219 / 1260000000 : ℝ) * t ^ 12)) +
  s * ((-2 / 3 : ℝ) + (5 / 8 : ℝ) * t +
    ((3587 / 24000 : ℝ) * t ^ 4 + (2184617 / 54000000 : ℝ) * t ^ 6 +
      (104179 / 15750000 : ℝ) * t ^ 8 + (1194323 / 945000000 : ℝ) * t ^ 10 +
      (5339 / 105000000 : ℝ) * t ^ 12)) +
  s ^ 2 * ((-1 / 3 : ℝ) + (7 / 12 : ℝ) * t - (63 / 200 : ℝ) * t ^ 2 +
    ((61 / 4500 : ℝ) * t ^ 3 + (1097 / 9000 : ℝ) * t ^ 4 +
      (297809 / 4320000 : ℝ) * t ^ 6 + (16547 / 720000 : ℝ) * t ^ 8 +
      (659 / 90000 : ℝ) * t ^ 9 + (119 / 48000 : ℝ) * t ^ 10 +
      (907 / 5400000 : ℝ) * t ^ 11 + (47 / 1800000 : ℝ) * t ^ 12))

private def poly1ATail (s t : ℝ) : ℝ :=
  (1 / 6 : ℝ) * s ^ 3 * t + (259 / 1800 : ℝ) * s ^ 3 * t ^ 3 +
  (1831 / 135000 : ℝ) * s ^ 3 * t ^ 6 + (7 / 200 : ℝ) * s ^ 4 * t ^ 3 +
  (4 / 225 : ℝ) * s ^ 4 * t ^ 4 + (2541 / 40000 : ℝ) * s ^ 4 * t ^ 6 +
  (4009 / 180000 : ℝ) * s ^ 4 * t ^ 8 + (2333 / 540000 : ℝ) * s ^ 4 * t ^ 10 +
  (203 / 675000 : ℝ) * s ^ 4 * t ^ 11 + (211 / 450000 : ℝ) * s ^ 4 * t ^ 12 +
  (1 / 50 : ℝ) * s ^ 5 * t ^ 3 + (11 / 480 : ℝ) * s ^ 5 * t ^ 5 +
  (1033 / 150000 : ℝ) * s ^ 5 * t ^ 7 + (1591 / 450000 : ℝ) * s ^ 5 * t ^ 9 +
  (2149 / 3375000 : ℝ) * s ^ 5 * t ^ 11 + (1 / 400 : ℝ) * s ^ 6 * t ^ 6 +
  (1 / 200 : ℝ) * s ^ 6 * t ^ 8 + (1 / 600 : ℝ) * s ^ 6 * t ^ 10 +
  (1 / 4500 : ℝ) * s ^ 6 * t ^ 12

private def poly1ANeg (s t : ℝ) : ℝ :=
  (3811 / 144000 : ℝ) * t ^ 3 + (1127 / 384000 : ℝ) * t ^ 5 +
  (1016897 / 108000000 : ℝ) * t ^ 7 + (571843 / 216000000 : ℝ) * t ^ 9 +
  (1979 / 22500000 : ℝ) * t ^ 11 + (443 / 3000 : ℝ) * s * t ^ 2 +
  (359 / 9000 : ℝ) * s * t ^ 3 + (27889 / 192000 : ℝ) * s * t ^ 5 +
  (6863159 / 108000000 : ℝ) * s * t ^ 7 + (753803 / 108000000 : ℝ) * s * t ^ 9 +
  (43651 / 270000000 : ℝ) * s * t ^ 11 + (15169 / 144000 : ℝ) * s ^ 2 * t ^ 5 +
  (8593 / 720000 : ℝ) * s ^ 2 * t ^ 7 + (37 / 150 : ℝ) * s ^ 3 * t ^ 2 +
  (149 / 9000 : ℝ) * s ^ 3 * t ^ 4 + (1787 / 72000 : ℝ) * s ^ 3 * t ^ 5 +
  (2363 / 540000 : ℝ) * s ^ 3 * t ^ 7 + (923 / 135000 : ℝ) * s ^ 3 * t ^ 8 +
  (1243 / 540000 : ℝ) * s ^ 3 * t ^ 9 + (2 / 375 : ℝ) * s ^ 3 * t ^ 10 +
  (79 / 150000 : ℝ) * s ^ 3 * t ^ 11 + (43 / 225000 : ℝ) * s ^ 3 * t ^ 12 +
  (13 / 300 : ℝ) * s ^ 4 * t ^ 2 + (4537 / 72000 : ℝ) * s ^ 4 * t ^ 5 +
  (701 / 16875 : ℝ) * s ^ 4 * t ^ 7 + (4483 / 540000 : ℝ) * s ^ 4 * t ^ 9 +
  (3 / 100 : ℝ) * s ^ 5 * t ^ 4 + (877 / 75000 : ℝ) * s ^ 5 * t ^ 6 +
  (101 / 18750 : ℝ) * s ^ 5 * t ^ 8 + (227 / 112500 : ℝ) * s ^ 5 * t ^ 10 +
  (293 / 562500 : ℝ) * s ^ 5 * t ^ 12 + (1 / 200 : ℝ) * s ^ 6 * t ^ 7 +
  (1 / 300 : ℝ) * s ^ 6 * t ^ 9 + (1 / 1500 : ℝ) * s ^ 6 * t ^ 11

private lemma poly_1A_eq (s t : ℝ) :
    let r := 1 / 2 - s
    let ylo := t ^ 2 / 2 + t ^ 4 / 24
    let yhi := t ^ 2 / 2 + 43 / 1000 * t ^ 4
    let e2lo := 1 - 2 * t + 2 * t ^ 2 - (4 / 3 : ℝ) * t ^ 3 + (2 / 3 : ℝ) * t ^ 4 -
      (4 / 15 : ℝ) * t ^ 5 + (4 / 45 : ℝ) * t ^ 6 - (8 / 315 : ℝ) * t ^ 7
    let e2hi := 1 - 2 * t + 2 * t ^ 2 - (4 / 3 : ℝ) * t ^ 3 + (2 / 3 : ℝ) * t ^ 4 -
      (4 / 15 : ℝ) * t ^ 5 + (4 / 45 : ℝ) * t ^ 6
    let rub := t + r * t ^ 2 / 2 + r ^ 2 * t ^ 3 / 6 + r ^ 3 * t ^ 4 / 24 + r ^ 4 * t ^ 5 / 100
    (-2 - 2 * ylo) * (1 - e2hi) + (1 - r) * yhi ^ 2 * (1 - e2lo) +
      rub * (2 - r + (2 + r * (1 + 2 * yhi - (1 - r) * (t ^ 4 / 4))) * e2hi) =
    t ^ 3 * (poly1AMain s t + poly1ATail s t - poly1ANeg s t) := by
  dsimp only [poly1AMain, poly1ATail, poly1ANeg]
  ring

private lemma poly1ATail_le {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2)
    (ht0 : 0 < t) (ht1 : t ≤ 4 / 5) : poly1ATail s t ≤ 301 / 10000 := by
  have hq3 : (1 / 6 : ℝ) * s ^ 3 * t + (259 / 1800 : ℝ) * s ^ 3 * t ^ 3 +
      (1831 / 135000 : ℝ) * s ^ 3 * t ^ 6 ≤ 264 / 10000 := by
    calc _ ≤ (1 / 6 : ℝ) * (1 / 2) ^ 3 * (4 / 5) + (259 / 1800 : ℝ) * (1 / 2) ^ 3 * (4 / 5) ^ 3 +
          (1831 / 135000 : ℝ) * (1 / 2) ^ 3 * (4 / 5) ^ 6 := by gcongr
      _ ≤ 264 / 10000 := by norm_num
  have hq4a : (7 / 200 : ℝ) * s ^ 4 * t ^ 3 + (4 / 225 : ℝ) * s ^ 4 * t ^ 4 +
      (2541 / 40000 : ℝ) * s ^ 4 * t ^ 6 + (4009 / 180000 : ℝ) * s ^ 4 * t ^ 8 ≤
      285 / 100000 := by
    calc _ ≤ (7 / 200 : ℝ) * (1 / 2) ^ 4 * (4 / 5) ^ 3 + (4 / 225 : ℝ) * (1 / 2) ^ 4 * (4 / 5) ^ 4 +
          (2541 / 40000 : ℝ) * (1 / 2) ^ 4 * (4 / 5) ^ 6 +
          (4009 / 180000 : ℝ) * (1 / 2) ^ 4 * (4 / 5) ^ 8 := by gcongr
      _ ≤ 285 / 100000 := by norm_num
  have hq4b : (2333 / 540000 : ℝ) * s ^ 4 * t ^ 10 +
      (203 / 675000 : ℝ) * s ^ 4 * t ^ 11 + (211 / 450000 : ℝ) * s ^ 4 * t ^ 12 ≤
      4 / 100000 := by
    calc _ ≤ (2333 / 540000 : ℝ) * (1 / 2) ^ 4 * (4 / 5) ^ 10 +
          (203 / 675000 : ℝ) * (1 / 2) ^ 4 * (4 / 5) ^ 11 +
          (211 / 450000 : ℝ) * (1 / 2) ^ 4 * (4 / 5) ^ 12 := by gcongr
      _ ≤ 4 / 100000 := by norm_num
  have hq5 : (1 / 50 : ℝ) * s ^ 5 * t ^ 3 + (11 / 480 : ℝ) * s ^ 5 * t ^ 5 +
      (1033 / 150000 : ℝ) * s ^ 5 * t ^ 7 + (1591 / 450000 : ℝ) * s ^ 5 * t ^ 9 +
      (2149 / 3375000 : ℝ) * s ^ 5 * t ^ 11 ≤ 7 / 10000 := by
    calc _ ≤ (1 / 50 : ℝ) * (1 / 2) ^ 5 * (4 / 5) ^ 3 +
          (11 / 480 : ℝ) * (1 / 2) ^ 5 * (4 / 5) ^ 5 +
          (1033 / 150000 : ℝ) * (1 / 2) ^ 5 * (4 / 5) ^ 7 +
          (1591 / 450000 : ℝ) * (1 / 2) ^ 5 * (4 / 5) ^ 9 +
          (2149 / 3375000 : ℝ) * (1 / 2) ^ 5 * (4 / 5) ^ 11 := by gcongr
      _ ≤ 7 / 10000 := by norm_num
  have hq6 : (1 / 400 : ℝ) * s ^ 6 * t ^ 6 + (1 / 200 : ℝ) * s ^ 6 * t ^ 8 +
      (1 / 600 : ℝ) * s ^ 6 * t ^ 10 + (1 / 4500 : ℝ) * s ^ 6 * t ^ 12 ≤ 1 / 10000 := by
    calc _ ≤ (1 / 400 : ℝ) * (1 / 2) ^ 6 * (4 / 5) ^ 6 +
          (1 / 200 : ℝ) * (1 / 2) ^ 6 * (4 / 5) ^ 8 +
          (1 / 600 : ℝ) * (1 / 2) ^ 6 * (4 / 5) ^ 10 +
          (1 / 4500 : ℝ) * (1 / 2) ^ 6 * (4 / 5) ^ 12 := by gcongr
      _ ≤ 1 / 10000 := by norm_num
  have hall := add_le_add (add_le_add (add_le_add (add_le_add hq3 hq4a) hq4b) hq5) hq6
  dsimp only [poly1ATail]
  simp only [← add_assoc] at hall
  exact hall.trans (by norm_num)

private lemma poly1AMain_add_tail_nonpos {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2)
    (ht0 : 0 < t) (ht1 : t ≤ 4 / 5) : poly1AMain s t + poly1ATail s t ≤ 0 := by
  have hq0 : (-1 / 4 : ℝ) + (3 / 16 : ℝ) * t - (111 / 8000 : ℝ) * t ^ 2 ≤ -10888 / 100000 := by
    have h := quad_inc_nonpos (x := t) (X := 4 / 5) (c0 := -1 / 4 + 10888 / 100000)
      (c1 := 3 / 16) (c2 := -111 / 8000) ht1 (by norm_num) (by norm_num) (by norm_num)
    linarith only [h]
  have hq0_pos : (4177 / 36000 : ℝ) * t ^ 4 + (27075253 / 432000000 : ℝ) * t ^ 6 +
      (16301287 / 1512000000 : ℝ) * t ^ 8 + (1933039 / 2520000000 : ℝ) * t ^ 10 +
      (28219 / 1260000000 : ℝ) * t ^ 12 ≤ 66 / 1000 := by
    calc _ ≤ (4177 / 36000 : ℝ) * (4 / 5) ^ 4 + (27075253 / 432000000 : ℝ) * (4 / 5) ^ 6 +
          (16301287 / 1512000000 : ℝ) * (4 / 5) ^ 8 + (1933039 / 2520000000 : ℝ) * (4 / 5) ^ 10 +
          (28219 / 1260000000 : ℝ) * (4 / 5) ^ 12 := by gcongr
      _ ≤ 66 / 1000 := by norm_num
  have hq1 : (-2 / 3 : ℝ) + (5 / 8 : ℝ) * t + ((3587 / 24000 : ℝ) * t ^ 4 +
      (2184617 / 54000000 : ℝ) * t ^ 6 + (104179 / 15750000 : ℝ) * t ^ 8 +
      (1194323 / 945000000 : ℝ) * t ^ 10 + (5339 / 105000000 : ℝ) * t ^ 12) ≤ 0 := by
    have ht_bnd : (3587 / 24000 : ℝ) * t ^ 4 + (2184617 / 54000000 : ℝ) * t ^ 6 +
        (104179 / 15750000 : ℝ) * t ^ 8 + (1194323 / 945000000 : ℝ) * t ^ 10 +
        (5339 / 105000000 : ℝ) * t ^ 12 ≤ 1 / 10 := by
      calc _ ≤ (3587 / 24000 : ℝ) * (4 / 5) ^ 4 + (2184617 / 54000000 : ℝ) * (4 / 5) ^ 6 +
            (104179 / 15750000 : ℝ) * (4 / 5) ^ 8 + (1194323 / 945000000 : ℝ) * (4 / 5) ^ 10 +
            (5339 / 105000000 : ℝ) * (4 / 5) ^ 12 := by gcongr
        _ ≤ 1 / 10 := by norm_num
    linarith only [ht1, ht_bnd]
  have hq2 : (-1 / 3 : ℝ) + (7 / 12 : ℝ) * t - (63 / 200 : ℝ) * t ^ 2 +
      ((61 / 4500 : ℝ) * t ^ 3 + (1097 / 9000 : ℝ) * t ^ 4 +
      (297809 / 4320000 : ℝ) * t ^ 6 + (16547 / 720000 : ℝ) * t ^ 8 +
      (659 / 90000 : ℝ) * t ^ 9 + (119 / 48000 : ℝ) * t ^ 10 +
      (907 / 5400000 : ℝ) * t ^ 11 + (47 / 1800000 : ℝ) * t ^ 12) ≤ 12 / 1000 := by
    have hq := quad_inc_nonpos (x := t) (X := 4 / 5) (c0 := -1 / 3 + 6826 / 100000)
      (c1 := 7 / 12) (c2 := -63 / 200) ht1 (by norm_num) (by norm_num) (by norm_num)
    have hpos1 : (61 / 4500 : ℝ) * t ^ 3 + (1097 / 9000 : ℝ) * t ^ 4 +
        (297809 / 4320000 : ℝ) * t ^ 6 + (16547 / 720000 : ℝ) * t ^ 8 ≤ 788 / 10000 := by
      calc _ ≤ (61 / 4500 : ℝ) * (4 / 5) ^ 3 + (1097 / 9000 : ℝ) * (4 / 5) ^ 4 +
            (297809 / 4320000 : ℝ) * (4 / 5) ^ 6 + (16547 / 720000 : ℝ) * (4 / 5) ^ 8 := by gcongr
        _ ≤ 788 / 10000 := by norm_num
    have hpos2 : (659 / 90000 : ℝ) * t ^ 9 + (119 / 48000 : ℝ) * t ^ 10 +
        (907 / 5400000 : ℝ) * t ^ 11 + (47 / 1800000 : ℝ) * t ^ 12 ≤ 13 / 10000 := by
      calc _ ≤ (659 / 90000 : ℝ) * (4 / 5) ^ 9 + (119 / 48000 : ℝ) * (4 / 5) ^ 10 +
            (907 / 5400000 : ℝ) * (4 / 5) ^ 11 + (47 / 1800000 : ℝ) * (4 / 5) ^ 12 := by gcongr
        _ ≤ 13 / 10000 := by norm_num
    have hpos := add_le_add hpos1 hpos2
    simp only [← add_assoc] at hpos
    linarith only [hq, hpos]
  have hs1_neg := mul_nonpos_of_nonneg_of_nonpos hs0 hq1
  have hs2 : s ^ 2 ≤ 1 / 4 := by nlinarith only [hs0, hs1]
  have hs2_bnd : s ^ 2 * ((-1 / 3 : ℝ) + (7 / 12 : ℝ) * t - (63 / 200 : ℝ) * t ^ 2 +
      ((61 / 4500 : ℝ) * t ^ 3 + (1097 / 9000 : ℝ) * t ^ 4 +
      (297809 / 4320000 : ℝ) * t ^ 6 + (16547 / 720000 : ℝ) * t ^ 8 +
      (659 / 90000 : ℝ) * t ^ 9 + (119 / 48000 : ℝ) * t ^ 10 +
      (907 / 5400000 : ℝ) * t ^ 11 + (47 / 1800000 : ℝ) * t ^ 12)) ≤ 3 / 1000 :=
    (mul_le_mul_of_nonneg_left hq2 (sq_nonneg s)).trans
      ((mul_le_mul_of_nonneg_right hs2 (by norm_num)).trans (by norm_num))
  have hmain_le : poly1AMain s t ≤ -4288 / 100000 + 0 + 3 / 1000 := by
    dsimp only [poly1AMain]
    exact add_le_add (add_le_add (add_le_add hq0 hq0_pos |>.trans (by norm_num)) hs1_neg) hs2_bnd
  exact (add_le_add hmain_le (poly1ATail_le hs0 hs1 ht0 ht1)).trans (by norm_num)

private lemma cfilHtilde_nonpos_1A {r t : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 2)
    (ht0 : 0 < t) (ht1 : t ≤ 4 / 5) : cfilHtilde r t ≤ 0 := by
  set y := Real.cosh t - 1
  set E2 := Real.exp (-2 * t)
  set R := (Real.exp (r * t) - 1) / r
  have hy_b := cosh_sub_one_bounds ht0 ht1
  have hy_nn : 0 ≤ y := le_trans (by positivity) hy_b.1
  have hcoshr := cosh_rpow_ge_small (t := t) hr0.le (by linarith only [hr1])
  have h1mx_nn : 0 ≤ 1 - Real.exp (-(2 - r) * t) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith only [hr1, ht0]))
  have hert_eq : Real.exp (r * t) = 1 + r * R := by dsimp only [R]; field_simp [hr0.ne']; ring
  have he2rt : Real.exp (-(2 - r) * t) = E2 * (1 + r * R) := by
    rw [show -(2 - r) * t = -2 * t + r * t by ring, Real.exp_add, hert_eq]
  have hred : cfilHtilde r t ≤ r * ((-2 - 2 * y + (1 - r) * y ^ 2) * (1 - E2) +
      R * (2 - r + (2 + r * (1 + 2 * y - (1 - r) * y ^ 2)) * E2)) := by
    rw [cfilHtilde_def]
    have hmul : (r + 2 * (1 + r * y - r * (1 - r) / 2 * y ^ 2)) *
        (1 - Real.exp (-(2 - r) * t)) ≤
        (r + 2 * (Real.cosh t) ^ r) * (1 - Real.exp (-(2 - r) * t)) :=
      mul_le_mul_of_nonneg_right (by linarith only [hcoshr]) h1mx_nn
    have hid : (2 - r) * (Real.exp (r * t) - Real.exp (-2 * t)) -
        (r + 2 * (1 + r * y - r * (1 - r) / 2 * y ^ 2)) * (1 - Real.exp (-(2 - r) * t)) =
        r * ((-2 - 2 * y + (1 - r) * y ^ 2) * (1 - E2) +
          R * (2 - r + (2 + r * (1 + 2 * y - (1 - r) * y ^ 2)) * E2)) := by
      rw [hert_eq, he2rt]; ring
    linarith only [hmul, hid]
  have h2t : 0 ≤ 2 * t := by positivity
  have he2lo : 1 - 2 * t + 2 * t ^ 2 - (4 / 3 : ℝ) * t ^ 3 + (2 / 3 : ℝ) * t ^ 4 -
      (4 / 15 : ℝ) * t ^ 5 + (4 / 45 : ℝ) * t ^ 6 - (8 / 315 : ℝ) * t ^ 7 ≤ E2 := by
    have h := exp_neg_ge_poly7 h2t; rw [show -(2 * t) = -2 * t by ring] at h
    linarith only [h]
  have he2hi : E2 ≤ 1 - 2 * t + 2 * t ^ 2 - (4 / 3 : ℝ) * t ^ 3 + (2 / 3 : ℝ) * t ^ 4 -
      (4 / 15 : ℝ) * t ^ 5 + (4 / 45 : ℝ) * t ^ 6 := by
    have h := exp_neg_le_poly6 h2t; rw [show -(2 * t) = -2 * t by ring] at h
    linarith only [h]
  have hR_ub : R ≤ t + r * t ^ 2 / 2 + r ^ 2 * t ^ 3 / 6 + r ^ 3 * t ^ 4 / 24 +
      r ^ 4 * t ^ 5 / 100 := by
    have hrt : 0 ≤ r * t := by positivity
    have hrt1 : r * t ≤ 1 := by nlinarith only [hr0, hr1, ht0, ht1]
    have hb := Real.exp_bound' hrt hrt1 (n := 5) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb; norm_num at hb
    have hnum : Real.exp (r * t) - 1 ≤ r * (t + r * t ^ 2 / 2 + r ^ 2 * t ^ 3 / 6 +
        r ^ 3 * t ^ 4 / 24 + r ^ 4 * t ^ 5 / 100) := by linarith only [hb]
    dsimp only [R]; rw [div_le_iff₀ hr0]; linarith only [hnum]
  have hR_nn : 0 ≤ R := div_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity))) hr0.le
  have hy_ub4 : y ≤ 4 / 10 := by
    have ht2 : t ^ 2 ≤ 16 / 25 := by nlinarith only [ht0, ht1]
    have ht4 : t ^ 4 ≤ 256 / 625 := by nlinarith only [ht2, sq_nonneg t]
    linarith only [hy_b.2, ht2, ht4]
  have h1mr : 0 ≤ 1 - r := by linarith only [hr1]
  have hcoef1_nn : 0 ≤ 1 - E2 := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith only [ht0]))
  have h1mE2_ub : 1 - E2 ≤ 1 - (1 - 2 * t + 2 * t ^ 2 - (4 / 3 : ℝ) * t ^ 3 + (2 / 3 : ℝ) * t ^ 4 -
      (4 / 15 : ℝ) * t ^ 5 + (4 / 45 : ℝ) * t ^ 6 - (8 / 315 : ℝ) * t ^ 7) := by
    linarith only [he2lo]
  have h1mE2_lb : 1 - (1 - 2 * t + 2 * t ^ 2 - (4 / 3 : ℝ) * t ^ 3 + (2 / 3 : ℝ) * t ^ 4 -
      (4 / 15 : ℝ) * t ^ 5 + (4 / 45 : ℝ) * t ^ 6) ≤ 1 - E2 := by linarith only [he2hi]
  have hp_neg : (-2 - 2 * y + (1 - r) * y ^ 2) * (1 - E2) ≤
      (-2 - 2 * (t ^ 2 / 2 + t ^ 4 / 24)) *
        (1 - (1 - 2 * t + 2 * t ^ 2 - (4 / 3 : ℝ) * t ^ 3 + (2 / 3 : ℝ) * t ^ 4 -
          (4 / 15 : ℝ) * t ^ 5 + (4 / 45 : ℝ) * t ^ 6)) +
      (1 - r) * (t ^ 2 / 2 + 43 / 1000 * t ^ 4) ^ 2 *
        (1 - (1 - 2 * t + 2 * t ^ 2 - (4 / 3 : ℝ) * t ^ 3 + (2 / 3 : ℝ) * t ^ 4 -
          (4 / 15 : ℝ) * t ^ 5 + (4 / 45 : ℝ) * t ^ 6 - (8 / 315 : ℝ) * t ^ 7)) := by
    have ha : (-2 - 2 * y) * (1 - E2) ≤ (-2 - 2 * (t ^ 2 / 2 + t ^ 4 / 24)) *
        (1 - (1 - 2 * t + 2 * t ^ 2 - (4 / 3 : ℝ) * t ^ 3 + (2 / 3 : ℝ) * t ^ 4 -
          (4 / 15 : ℝ) * t ^ 5 + (4 / 45 : ℝ) * t ^ 6)) := by
      have hsub : 0 ≤ 1 - (1 - 2 * t + 2 * t ^ 2 - (4 / 3 : ℝ) * t ^ 3 + (2 / 3 : ℝ) * t ^ 4 -
          (4 / 15 : ℝ) * t ^ 5 + (4 / 45 : ℝ) * t ^ 6) := by
        have h1mt : 0 ≤ 1 - t := by linarith only [ht1]
        have h2mt : 0 ≤ 2 - t := by linarith only [ht1]
        have h3mt : 0 ≤ 3 - t := by linarith only [ht1]
        have heq : 1 - (1 - 2 * t + 2 * t ^ 2 - (4 / 3 : ℝ) * t ^ 3 + (2 / 3 : ℝ) * t ^ 4 -
            (4 / 15 : ℝ) * t ^ 5 + (4 / 45 : ℝ) * t ^ 6) =
            2 * t * (1 - t) + 2 / 3 * t ^ 3 * (2 - t) + 4 / 45 * t ^ 5 * (3 - t) := by ring
        rw [heq]; positivity
      have hpos : (2 + 2 * (t ^ 2 / 2 + t ^ 4 / 24)) *
          (1 - (1 - 2 * t + 2 * t ^ 2 - (4 / 3 : ℝ) * t ^ 3 + (2 / 3 : ℝ) * t ^ 4 -
            (4 / 15 : ℝ) * t ^ 5 + (4 / 45 : ℝ) * t ^ 6)) ≤ (2 + 2 * y) * (1 - E2) :=
        mul_le_mul (by linarith only [hy_b.1]) h1mE2_lb hsub (by positivity)
      linarith only [hpos]
    have hb : (1 - r) * y ^ 2 * (1 - E2) ≤ (1 - r) * (t ^ 2 / 2 + 43 / 1000 * t ^ 4) ^ 2 *
        (1 - (1 - 2 * t + 2 * t ^ 2 - (4 / 3 : ℝ) * t ^ 3 + (2 / 3 : ℝ) * t ^ 4 -
          (4 / 15 : ℝ) * t ^ 5 + (4 / 45 : ℝ) * t ^ 6 - (8 / 315 : ℝ) * t ^ 7)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy_nn hy_b.2 2) h1mr)
        h1mE2_ub hcoef1_nn (by positivity)
    nlinarith only [ha, hb]
  have hy2_ge : t ^ 4 / 4 ≤ y ^ 2 := by
    have : t ^ 2 / 2 ≤ y := by linarith only [hy_b.1, pow_nonneg ht0.le 4]
    nlinarith only [this, sq_nonneg t]
  have h12y_nn : 0 ≤ 1 + 2 * y - (1 - r) * y ^ 2 := by
    have : (1 - r) * y ^ 2 ≤ 1 := by
      calc (1 - r) * y ^ 2 ≤ 1 * (4 / 10) ^ 2 := by gcongr; linarith only [hr0]
        _ ≤ 1 := by norm_num
    linarith only [this, hy_nn]
  have hR_prod : R * (2 - r + (2 + r * (1 + 2 * y - (1 - r) * y ^ 2)) * E2) ≤
      (t + r * t ^ 2 / 2 + r ^ 2 * t ^ 3 / 6 + r ^ 3 * t ^ 4 / 24 + r ^ 4 * t ^ 5 / 100) *
        (2 - r + (2 + r * (1 + 2 * (t ^ 2 / 2 + 43 / 1000 * t ^ 4) - (1 - r) * (t ^ 4 / 4))) *
          (1 - 2 * t + 2 * t ^ 2 - (4 / 3 : ℝ) * t ^ 3 + (2 / 3 : ℝ) * t ^ 4 -
            (4 / 15 : ℝ) * t ^ 5 + (4 / 45 : ℝ) * t ^ 6)) := by
    have hE2_nn : 0 ≤ E2 := (Real.exp_pos _).le
    have hfac1 : 2 + r * (1 + 2 * y - (1 - r) * y ^ 2) ≤
        2 + r * (1 + 2 * (t ^ 2 / 2 + 43 / 1000 * t ^ 4) - (1 - r) * (t ^ 4 / 4)) := by
      have h1 : 1 + 2 * y - (1 - r) * y ^ 2 ≤
          1 + 2 * (t ^ 2 / 2 + 43 / 1000 * t ^ 4) - (1 - r) * (t ^ 4 / 4) := by
        have h2 := mul_le_mul_of_nonneg_left hy2_ge h1mr
        linarith only [hy_b.2, h2]
      have h3 := mul_le_mul_of_nonneg_left h1 hr0.le
      linarith only [h3]
    have hfac1_nn : 0 ≤ 2 + r * (1 + 2 * y - (1 - r) * y ^ 2) := by nlinarith only [hr0, h12y_nn]
    have hfac2 : 2 - r + (2 + r * (1 + 2 * y - (1 - r) * y ^ 2)) * E2 ≤
        2 - r + (2 + r * (1 + 2 * (t ^ 2 / 2 + 43 / 1000 * t ^ 4) - (1 - r) * (t ^ 4 / 4))) *
          (1 - 2 * t + 2 * t ^ 2 - (4 / 3 : ℝ) * t ^ 3 + (2 / 3 : ℝ) * t ^ 4 -
            (4 / 15 : ℝ) * t ^ 5 + (4 / 45 : ℝ) * t ^ 6) := by
      have hm := mul_le_mul hfac1 he2hi hE2_nn (hfac1_nn.trans hfac1)
      linarith only [hm]
    exact mul_le_mul hR_ub hfac2 (by nlinarith only [hr1, hfac1_nn, hE2_nn]) (by positivity)
  set s := 1 / 2 - r
  have hs0 : 0 ≤ s := sub_nonneg.mpr hr1
  have hs1 : s ≤ 1 / 2 := by dsimp only [s]; linarith only [hr0]
  have hid := poly_1A_eq s t
  rw [show (1 / 2 - s : ℝ) = r by ring] at hid
  have hpoly_nonpos := poly1AMain_add_tail_nonpos hs0 hs1 ht0 ht1
  have hneg_nn : 0 ≤ poly1ANeg s t := by dsimp only [poly1ANeg]; positivity
  have hdiff : poly1AMain s t + poly1ATail s t - poly1ANeg s t ≤ 0 :=
    sub_nonpos.mpr (hpoly_nonpos.trans hneg_nn)
  have h1 := mul_le_mul_of_nonneg_left hdiff (pow_nonneg ht0.le 3)
  rw [mul_zero] at h1
  have hsum : (-2 - 2 * y + (1 - r) * y ^ 2) * (1 - E2) +
      R * (2 - r + (2 + r * (1 + 2 * y - (1 - r) * y ^ 2)) * E2) ≤ 0 :=
    ((add_le_add hp_neg hR_prod).trans_eq hid).trans h1
  exact hred.trans (mul_nonpos_of_nonneg_of_nonpos hr0.le hsum)

private def poly1BTail (u t : ℝ) : ℝ :=
  (9 / 250 : ℝ) * t ^ 2 + (389 / 7875 : ℝ) * t ^ 4 + (75091 / 9000000 : ℝ) * t ^ 6 +
  (1333 / 2000000 : ℝ) * t ^ 8 + (1849 / 120000000 : ℝ) * t ^ 10 +
  (7 / 240 : ℝ) * u * t ^ 4 + (541 / 36000 : ℝ) * u * t ^ 6 +
  (7661 / 4500000 : ℝ) * u * t ^ 8 + (1849 / 30000000 : ℝ) * u * t ^ 10 +
  (1 / 18 : ℝ) * u ^ 2 * t ^ 3 + (29 / 6000 : ℝ) * u ^ 2 * t ^ 5 +
  (52109 / 9000000 : ℝ) * u ^ 2 * t ^ 6 + (281 / 108000 : ℝ) * u ^ 2 * t ^ 8 +
  (6149 / 24000000 : ℝ) * u ^ 2 * t ^ 10 + (1849 / 240000000 : ℝ) * u ^ 2 * t ^ 12 +
  (1 / 12 : ℝ) * u ^ 3 * t ^ 2 + (1 / 36 : ℝ) * u ^ 3 * t ^ 3 +
  (1099 / 36000 : ℝ) * u ^ 3 * t ^ 5 + (137173 / 54000000 : ℝ) * u ^ 3 * t ^ 7 +
  (391 / 4320000 : ℝ) * u ^ 3 * t ^ 10 + (1849 / 360000000 : ℝ) * u ^ 3 * t ^ 12 +
  (1 / 12 : ℝ) * u ^ 4 * t ^ 2 + (1 / 72 : ℝ) * u ^ 4 * t ^ 4 +
  (1 / 144 : ℝ) * u ^ 4 * t ^ 5 + (131 / 36000 : ℝ) * u ^ 4 * t ^ 7 +
  (64423 / 216000000 : ℝ) * u ^ 4 * t ^ 9 + (8359 / 216000000 : ℝ) * u ^ 4 * t ^ 10 +
  (43 / 2880000 : ℝ) * u ^ 4 * t ^ 12 + (1849 / 2880000000 : ℝ) * u ^ 4 * t ^ 14 +
  (1 / 96 : ℝ) * u ^ 5 * t ^ 5 + (7 / 1000 : ℝ) * u ^ 5 * t ^ 7 +
  (101297 / 72000000 : ℝ) * u ^ 5 * t ^ 9 + (16297 / 144000000 : ℝ) * u ^ 5 * t ^ 11 +
  (1849 / 576000000 : ℝ) * u ^ 5 * t ^ 13

private def poly1BNeg (u t : ℝ) : ℝ :=
  (2369 / 108000 : ℝ) * t ^ 3 + (239 / 18000 : ℝ) * t ^ 5 +
  (36391 / 18000000 : ℝ) * t ^ 7 + (1849 / 24000000 : ℝ) * t ^ 9 +
  (1 / 12 : ℝ) * u * t ^ 2 + (1 / 120 : ℝ) * u * t ^ 3 +
  (1199 / 36000 : ℝ) * u * t ^ 5 + (44047 / 6000000 : ℝ) * u * t ^ 7 +
  (14147 / 24000000 : ℝ) * u * t ^ 9 + (1849 / 120000000 : ℝ) * u * t ^ 11 +
  (1 / 12 : ℝ) * u ^ 2 * t ^ 2 + (233 / 6000 : ℝ) * u ^ 2 * t ^ 4 +
  (206077 / 54000000 : ℝ) * u ^ 2 * t ^ 7 + (62191 / 108000000 : ℝ) * u ^ 2 * t ^ 9 +
  (1849 / 80000000 : ℝ) * u ^ 2 * t ^ 11 + (1 / 24 : ℝ) * u ^ 3 * t ^ 4 +
  (857 / 72000 : ℝ) * u ^ 3 * t ^ 6 + (1211 / 4500000 : ℝ) * u ^ 3 * t ^ 8 +
  (781 / 1687500 : ℝ) * u ^ 3 * t ^ 9 + (1161 / 16000000 : ℝ) * u ^ 3 * t ^ 11 +
  (1849 / 720000000 : ℝ) * u ^ 3 * t ^ 13 + (1 / 24 : ℝ) * u ^ 4 * t ^ 3 +
  (491 / 72000 : ℝ) * u ^ 4 * t ^ 6 + (63391 / 54000000 : ℝ) * u ^ 4 * t ^ 8 +
  (301 / 144000000 : ℝ) * u ^ 4 * t ^ 11 + (1849 / 2880000000 : ℝ) * u ^ 4 * t ^ 13 +
  (1 / 96 : ℝ) * u ^ 5 * t ^ 6 + (127 / 36000 : ℝ) * u ^ 5 * t ^ 8 +
  (11099 / 24000000 : ℝ) * u ^ 5 * t ^ 10 + (1333 / 48000000 : ℝ) * u ^ 5 * t ^ 12 +
  (1849 / 2880000000 : ℝ) * u ^ 5 * t ^ 14

private lemma poly_1B_eq (u t : ℝ) :
    let ylo := t ^ 2 / 2 + t ^ 4 / 24
    let yhi := t ^ 2 / 2 + 43 / 1000 * t ^ 4
    let elo := 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24
    let ehi := elo + t ^ 5 / 120 + 7 / 4320 * t ^ 6
    let emlo := 1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120
    let e2lo := 1 - 2 * t + 2 * t ^ 2 - (4 / 3 : ℝ) * t ^ 3 + (2 / 3 : ℝ) * t ^ 4 -
      (4 / 15 : ℝ) * t ^ 5 + (4 / 45 : ℝ) * t ^ 6 - (8 / 315 : ℝ) * t ^ 7
    let slo := t - u * t ^ 2 / 2 + u ^ 2 * t ^ 3 / 6 - u ^ 3 * t ^ 4 / 24
    let crmin := 1 + (1 - u) * ylo - u * (1 - u) / 2 * yhi ^ 2
    (ehi - e2lo) + (1 + 2 * yhi * (1 + (1 - u) / 2 * yhi)) * (1 - emlo) -
      slo * ((1 + u) * elo + (1 - u + 2 * crmin) * emlo) =
    t ^ 3 * ((1 - u ^ 2) / 6 * (-2 + (1 + u) * t) + poly1BTail u t - poly1BNeg u t) := by
  dsimp only [poly1BTail, poly1BNeg]
  ring

private lemma poly1BTail_le {u t : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2)
    (ht0 : 0 < t) (ht1 : t ≤ 4 / 5) : poly1BTail u t ≤ 1 / 10 := by
  have hb0 : (9 / 250 : ℝ) * t ^ 2 + (389 / 7875 : ℝ) * t ^ 4 +
      (75091 / 9000000 : ℝ) * t ^ 6 + (1333 / 2000000 : ℝ) * t ^ 8 +
      (1849 / 120000000 : ℝ) * t ^ 10 ≤ 46 / 1000 := by
    calc _ ≤ (9 / 250 : ℝ) * (4 / 5) ^ 2 + (389 / 7875 : ℝ) * (4 / 5) ^ 4 +
          (75091 / 9000000 : ℝ) * (4 / 5) ^ 6 + (1333 / 2000000 : ℝ) * (4 / 5) ^ 8 +
          (1849 / 120000000 : ℝ) * (4 / 5) ^ 10 := by gcongr
      _ ≤ 46 / 1000 := by norm_num
  have hb1 : (7 / 240 : ℝ) * u * t ^ 4 + (541 / 36000 : ℝ) * u * t ^ 6 +
      (7661 / 4500000 : ℝ) * u * t ^ 8 + (1849 / 30000000 : ℝ) * u * t ^ 10 ≤ 9 / 1000 := by
    calc _ ≤ (7 / 240 : ℝ) * (1 / 2) * (4 / 5) ^ 4 + (541 / 36000 : ℝ) * (1 / 2) * (4 / 5) ^ 6 +
          (7661 / 4500000 : ℝ) * (1 / 2) * (4 / 5) ^ 8 +
          (1849 / 30000000 : ℝ) * (1 / 2) * (4 / 5) ^ 10 := by gcongr
      _ ≤ 9 / 1000 := by norm_num
  have hb2 : (1 / 18 : ℝ) * u ^ 2 * t ^ 3 + (29 / 6000 : ℝ) * u ^ 2 * t ^ 5 +
      (52109 / 9000000 : ℝ) * u ^ 2 * t ^ 6 + (281 / 108000 : ℝ) * u ^ 2 * t ^ 8 +
      (6149 / 24000000 : ℝ) * u ^ 2 * t ^ 10 + (1849 / 240000000 : ℝ) * u ^ 2 * t ^ 12 ≤
      9 / 1000 := by
    calc _ ≤ (1 / 18 : ℝ) * (1 / 2) ^ 2 * (4 / 5) ^ 3 +
          (29 / 6000 : ℝ) * (1 / 2) ^ 2 * (4 / 5) ^ 5 +
          (52109 / 9000000 : ℝ) * (1 / 2) ^ 2 * (4 / 5) ^ 6 +
          (281 / 108000 : ℝ) * (1 / 2) ^ 2 * (4 / 5) ^ 8 +
          (6149 / 24000000 : ℝ) * (1 / 2) ^ 2 * (4 / 5) ^ 10 +
          (1849 / 240000000 : ℝ) * (1 / 2) ^ 2 * (4 / 5) ^ 12 := by gcongr
      _ ≤ 9 / 1000 := by norm_num
  have hb3 : (1 / 12 : ℝ) * u ^ 3 * t ^ 2 + (1 / 36 : ℝ) * u ^ 3 * t ^ 3 +
      (1099 / 36000 : ℝ) * u ^ 3 * t ^ 5 + (137173 / 54000000 : ℝ) * u ^ 3 * t ^ 7 +
      (391 / 4320000 : ℝ) * u ^ 3 * t ^ 10 + (1849 / 360000000 : ℝ) * u ^ 3 * t ^ 12 ≤
      10 / 1000 := by
    calc _ ≤ (1 / 12 : ℝ) * (1 / 2) ^ 3 * (4 / 5) ^ 2 +
          (1 / 36 : ℝ) * (1 / 2) ^ 3 * (4 / 5) ^ 3 +
          (1099 / 36000 : ℝ) * (1 / 2) ^ 3 * (4 / 5) ^ 5 +
          (137173 / 54000000 : ℝ) * (1 / 2) ^ 3 * (4 / 5) ^ 7 +
          (391 / 4320000 : ℝ) * (1 / 2) ^ 3 * (4 / 5) ^ 10 +
          (1849 / 360000000 : ℝ) * (1 / 2) ^ 3 * (4 / 5) ^ 12 := by gcongr
      _ ≤ 10 / 1000 := by norm_num
  have hb4a : (1 / 12 : ℝ) * u ^ 4 * t ^ 2 + (1 / 72 : ℝ) * u ^ 4 * t ^ 4 +
      (1 / 144 : ℝ) * u ^ 4 * t ^ 5 + (131 / 36000 : ℝ) * u ^ 4 * t ^ 7 ≤
      388 / 100000 := by
    calc _ ≤ (1 / 12 : ℝ) * (1 / 2) ^ 4 * (4 / 5) ^ 2 +
          (1 / 72 : ℝ) * (1 / 2) ^ 4 * (4 / 5) ^ 4 +
          (1 / 144 : ℝ) * (1 / 2) ^ 4 * (4 / 5) ^ 5 +
          (131 / 36000 : ℝ) * (1 / 2) ^ 4 * (4 / 5) ^ 7 := by gcongr
      _ ≤ 388 / 100000 := by norm_num
  have hb4b : (64423 / 216000000 : ℝ) * u ^ 4 * t ^ 9 +
      (8359 / 216000000 : ℝ) * u ^ 4 * t ^ 10 + (43 / 2880000 : ℝ) * u ^ 4 * t ^ 12 +
      (1849 / 2880000000 : ℝ) * u ^ 4 * t ^ 14 ≤ 1 / 100000 := by
    calc _ ≤ (64423 / 216000000 : ℝ) * (1 / 2) ^ 4 * (4 / 5) ^ 9 +
          (8359 / 216000000 : ℝ) * (1 / 2) ^ 4 * (4 / 5) ^ 10 +
          (43 / 2880000 : ℝ) * (1 / 2) ^ 4 * (4 / 5) ^ 12 +
          (1849 / 2880000000 : ℝ) * (1 / 2) ^ 4 * (4 / 5) ^ 14 := by gcongr
      _ ≤ 1 / 100000 := by norm_num
  have hb5 : (1 / 96 : ℝ) * u ^ 5 * t ^ 5 + (7 / 1000 : ℝ) * u ^ 5 * t ^ 7 +
      (101297 / 72000000 : ℝ) * u ^ 5 * t ^ 9 + (16297 / 144000000 : ℝ) * u ^ 5 * t ^ 11 +
      (1849 / 576000000 : ℝ) * u ^ 5 * t ^ 13 ≤ 1 / 1000 := by
    calc _ ≤ (1 / 96 : ℝ) * (1 / 2) ^ 5 * (4 / 5) ^ 5 +
          (7 / 1000 : ℝ) * (1 / 2) ^ 5 * (4 / 5) ^ 7 +
          (101297 / 72000000 : ℝ) * (1 / 2) ^ 5 * (4 / 5) ^ 9 +
          (16297 / 144000000 : ℝ) * (1 / 2) ^ 5 * (4 / 5) ^ 11 +
          (1849 / 576000000 : ℝ) * (1 / 2) ^ 5 * (4 / 5) ^ 13 := by gcongr
      _ ≤ 1 / 1000 := by norm_num
  have hall := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hb0 hb1) hb2)
    hb3) hb4a) hb4b) hb5
  dsimp only [poly1BTail]
  simp only [← add_assoc] at hall
  exact hall.trans (by norm_num)

private lemma cfilHtilde_nonpos_1B {r t : ℝ} (hr0 : 1 / 2 ≤ r) (hr1 : r < 1)
    (ht0 : 0 < t) (ht1 : t ≤ 4 / 5) : cfilHtilde r t ≤ 0 := by
  set u := 1 - r
  have hu0 : 0 < u := sub_pos.mpr hr1
  have hu1 : u ≤ 1 / 2 := by linarith only [hr0]
  set y := Real.cosh t - 1
  set E := Real.exp t
  set Em := Real.exp (-t)
  set S := 1 - Real.exp (-u * t)
  have hy_b := cosh_sub_one_bounds ht0 ht1
  have hy_nn : 0 ≤ y := le_trans (by positivity) hy_b.1
  have hy_ub : y ≤ 4 / 10 := by
    have ht2 : t ^ 2 ≤ 16 / 25 := by nlinarith only [ht0, ht1]
    have ht4 : t ^ 4 ≤ 256 / 625 := by nlinarith only [ht2, sq_nonneg t]
    linarith only [hy_b.2, ht2, ht4]
  have hcoshr := cosh_rpow_ge_small (t := t) (by linarith only [hr0]) hr1.le
  have h1mx_nn : 0 ≤ 1 - Real.exp (-(2 - r) * t) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith only [hr1, ht0]))
  have hS_nn : 0 ≤ S := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith only [hu0, ht0]))
  have hcancel : (E - Em ^ 2) - (3 + 2 * y) * (1 - Em) = 0 := by
    have hEEm : E * Em = 1 := by
      dsimp only [E, Em]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h2y : 2 + 2 * y = E + Em := by dsimp only [y, E, Em]; rw [Real.cosh_eq]; ring
    linear_combination hEEm + (Em - 1) * h2y
  have hert : Real.exp (r * t) = E * (1 - S) := by
    rw [show r * t = t + -u * t by ring, Real.exp_add]; dsimp only [E, S]; ring
  have hem2t : Real.exp (-2 * t) = Em ^ 2 := by
    rw [show -2 * t = -t + -t by ring, Real.exp_add, sq]
  have hem2rt : Real.exp (-(2 - r) * t) = Em * (1 - S) := by
    rw [show -(2 - r) * t = -t + -u * t by ring, Real.exp_add]; dsimp only [Em, S]; ring
  set cr := 1 + r * y - r * u / 2 * y ^ 2
  have hred : cfilHtilde r t ≤ u * ((E - Em ^ 2) + (1 + 2 * y * (1 + (1 - u) / 2 * y)) * (1 - Em)) -
      S * ((1 + u) * E + (1 - u + 2 * cr) * Em) := by
    rw [cfilHtilde_def]
    have hmul : (r + 2 * cr) * (1 - Real.exp (-(2 - r) * t)) ≤
        (r + 2 * (Real.cosh t) ^ r) * (1 - Real.exp (-(2 - r) * t)) :=
      mul_le_mul_of_nonneg_right (by linarith only [hcoshr]) h1mx_nn
    have hid : (2 - r) * (Real.exp (r * t) - Real.exp (-2 * t)) -
        (r + 2 * cr) * (1 - Real.exp (-(2 - r) * t)) =
        u * ((E - Em ^ 2) + (1 + 2 * y * (1 + (1 - u) / 2 * y)) * (1 - Em)) -
          S * ((1 + u) * E + (1 - u + 2 * cr) * Em) := by
      dsimp only [cr]
      rw [hert, hem2t, hem2rt, show (2 - r : ℝ) = 1 + u by ring, show r = 1 - u by ring]
      linear_combination hcancel
    linarith only [hmul, hid]
  have hE_lo : 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 ≤ E := by
    have h := Real.sum_le_exp_of_nonneg ht0.le 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h; norm_num at h
    linarith only [h]
  have hE_hi : E ≤ 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 +
      7 / 4320 * t ^ 6 := by
    have h := Real.exp_bound' ht0.le (by linarith only [ht1]) (n := 6) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h; norm_num at h
    linarith only [h]
  have hEm_lo : 1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120 ≤ Em := by
    have h := exp_neg_alternating_nonneg 6 ht0.le
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h; norm_num at h
    linarith only [h]
  have hE2_lo : 1 - 2 * t + 2 * t ^ 2 - (4 / 3 : ℝ) * t ^ 3 + (2 / 3 : ℝ) * t ^ 4 -
      (4 / 15 : ℝ) * t ^ 5 + (4 / 45 : ℝ) * t ^ 6 - (8 / 315 : ℝ) * t ^ 7 ≤ Em ^ 2 := by
    rw [← hem2t]
    have h := exp_neg_ge_poly7 (show 0 ≤ 2 * t by positivity)
    rw [show -(2 * t) = -2 * t by ring] at h; linarith only [h]
  have hS_lo : u * (t - u * t ^ 2 / 2 + u ^ 2 * t ^ 3 / 6 - u ^ 3 * t ^ 4 / 24) ≤ S := by
    have h := exp_neg_alternating_nonneg 5 (show 0 ≤ u * t by positivity)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h; norm_num at h
    rw [show -(u * t) = -u * t by ring] at h
    have heq : 1 - (1 - u * t + (u * t) ^ 2 / 2 - (u * t) ^ 3 / 6 + (u * t) ^ 4 / 24) =
        u * (t - u * t ^ 2 / 2 + u ^ 2 * t ^ 3 / 6 - u ^ 3 * t ^ 4 / 24) := by ring
    dsimp only [S]; linarith only [h, heq]
  have h1mu : 0 ≤ 1 - u := by linarith only [hu1]
  set ylo := t ^ 2 / 2 + t ^ 4 / 24
  set yhi := t ^ 2 / 2 + 43 / 1000 * t ^ 4
  set crmin := 1 + (1 - u) * ylo - u * (1 - u) / 2 * yhi ^ 2
  have hyhi_nn : 0 ≤ yhi := by dsimp only [yhi]; positivity
  have hcr_lb : crmin ≤ cr := by
    have h1 : r * ylo ≤ r * y := mul_le_mul_of_nonneg_left hy_b.1 (by linarith only [hr0])
    have h2 : r * u / 2 * y ^ 2 ≤ r * u / 2 * yhi ^ 2 := by
      gcongr; exact hy_b.2
    dsimp only [cr, crmin]; linarith only [h1, h2]
  have hcrmin_nn : 0 ≤ crmin := by
    have hyhi_ub : yhi ≤ 4 / 10 := by
      have ht2 : t ^ 2 ≤ 16 / 25 := by nlinarith only [ht0, ht1]
      have ht4 : t ^ 4 ≤ 256 / 625 := by nlinarith only [ht2, sq_nonneg t]
      dsimp only [yhi]; linarith only [ht2, ht4]
    have hsub : u * (1 - u) / 2 * yhi ^ 2 ≤ 1 / 4 := by
      calc u * (1 - u) / 2 * yhi ^ 2 ≤ (1 / 2) * 1 / 2 * (4 / 10) ^ 2 := by
            gcongr; linarith only [hu0]
        _ ≤ 1 / 4 := by norm_num
    dsimp only [crmin, ylo]; nlinarith only [hsub, h1mu, sq_nonneg t, pow_nonneg ht0.le 4]
  have hEm_lo_nn : 0 ≤ 1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120 := by
    have ht1' : t ≤ 1 := by linarith only [ht1]
    have ht3_le : t ^ 3 ≤ t ^ 2 := by nlinarith only [ht0, ht1', sq_nonneg t]
    have ht5_le : t ^ 5 ≤ t ^ 4 := by nlinarith only [ht0, ht1', pow_nonneg ht0.le 4]
    linarith only [ht1', ht3_le, ht5_le, sq_nonneg t, pow_nonneg ht0.le 4]
  have hslo_nn : 0 ≤ t - u * t ^ 2 / 2 + u ^ 2 * t ^ 3 / 6 - u ^ 3 * t ^ 4 / 24 := by
    have h1 : u * t ^ 2 / 2 ≤ t / 2 := by nlinarith only [ht0, ht1, hu0, hu1]
    have hu3_le : u ^ 3 ≤ 1 := pow_le_one₀ hu0.le (by linarith only [hu1])
    have ht3_le : t ^ 3 ≤ 1 := pow_le_one₀ ht0.le (by linarith only [ht1])
    have h2 : u ^ 3 * t ^ 4 / 24 ≤ t / 24 := by
      calc u ^ 3 * t ^ 4 / 24 = u ^ 3 * (t * t ^ 3) / 24 := by ring
        _ ≤ 1 * (t * 1) / 24 := by gcongr
        _ = t / 24 := by ring
    linarith only [ht0, h1, h2, show 0 ≤ u ^ 2 * t ^ 3 / 6 by positivity]
  have hp1 : (E - Em ^ 2) + (1 + 2 * y * (1 + (1 - u) / 2 * y)) * (1 - Em) ≤
      (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 + 7 / 4320 * t ^ 6 -
        (1 - 2 * t + 2 * t ^ 2 - (4 / 3 : ℝ) * t ^ 3 + (2 / 3 : ℝ) * t ^ 4 -
          (4 / 15 : ℝ) * t ^ 5 + (4 / 45 : ℝ) * t ^ 6 - (8 / 315 : ℝ) * t ^ 7)) +
      (1 + 2 * yhi * (1 + (1 - u) / 2 * yhi)) *
        (1 - (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120)) := by
    have h1mEm_nn : 0 ≤ 1 - Em := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith only [ht0]))
    have ha : 1 + 2 * y * (1 + (1 - u) / 2 * y) ≤ 1 + 2 * yhi * (1 + (1 - u) / 2 * yhi) := by
      have hm1 : (1 - u) / 2 * y ≤ (1 - u) / 2 * yhi :=
        mul_le_mul_of_nonneg_left hy_b.2 (by positivity)
      have hm2 : 1 + (1 - u) / 2 * y ≤ 1 + (1 - u) / 2 * yhi := by linarith only [hm1]
      have hm := mul_le_mul hy_b.2 hm2 (by positivity) hyhi_nn
      linarith only [hm]
    have hb : (1 + 2 * y * (1 + (1 - u) / 2 * y)) * (1 - Em) ≤
        (1 + 2 * yhi * (1 + (1 - u) / 2 * yhi)) *
          (1 - (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120)) :=
      mul_le_mul ha (by linarith only [hEm_lo]) h1mEm_nn (by positivity)
    linarith only [hE_hi, hE2_lo, hb]
  have hp2 : u * (t - u * t ^ 2 / 2 + u ^ 2 * t ^ 3 / 6 - u ^ 3 * t ^ 4 / 24) *
      ((1 + u) * (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24) +
        (1 - u + 2 * crmin) * (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120)) ≤
      S * ((1 + u) * E + (1 - u + 2 * cr) * Em) := by
    have ha : (1 + u) * (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24) +
        (1 - u + 2 * crmin) * (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120) ≤
        (1 + u) * E + (1 - u + 2 * cr) * Em :=
      add_le_add (mul_le_mul_of_nonneg_left hE_lo (by linarith only [hu0]))
        (mul_le_mul (by linarith only [hcr_lb]) hEm_lo hEm_lo_nn
          (by linarith only [h1mu, hcrmin_nn, hcr_lb]))
    exact mul_le_mul hS_lo ha (by positivity) hS_nn
  have hpoly : (1 - u ^ 2) / 6 * (-2 + (1 + u) * t) + poly1BTail u t ≤ 0 := by
    have hbase : (1 - u ^ 2) / 6 * (-2 + (1 + u) * t) ≤ -1 / 10 := by
      have h1 : 3 / 4 ≤ 1 - u ^ 2 := by nlinarith only [hu0, hu1]
      have h2 : -2 + (1 + u) * t ≤ -4 / 5 := by nlinarith only [hu0, hu1, ht0, ht1]
      nlinarith only [h1, h2]
    exact (add_le_add hbase (poly1BTail_le hu0.le hu1 ht0 ht1)).trans (by norm_num)
  have hneg_nn : 0 ≤ poly1BNeg u t := by dsimp only [poly1BNeg]; positivity
  have hdiff : (1 - u ^ 2) / 6 * (-2 + (1 + u) * t) + poly1BTail u t - poly1BNeg u t ≤ 0 :=
    sub_nonpos.mpr (hpoly.trans hneg_nn)
  have h1 := mul_le_mul_of_nonneg_left hdiff (pow_nonneg ht0.le 3)
  rw [mul_zero] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hu0.le
  rw [mul_zero] at h2
  have hbound : u * ((1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 +
      7 / 4320 * t ^ 6 - (1 - 2 * t + 2 * t ^ 2 - (4 / 3 : ℝ) * t ^ 3 + (2 / 3 : ℝ) * t ^ 4 -
        (4 / 15 : ℝ) * t ^ 5 + (4 / 45 : ℝ) * t ^ 6 - (8 / 315 : ℝ) * t ^ 7)) +
      (1 + 2 * yhi * (1 + (1 - u) / 2 * yhi)) *
        (1 - (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120))) -
      u * (t - u * t ^ 2 / 2 + u ^ 2 * t ^ 3 / 6 - u ^ 3 * t ^ 4 / 24) *
        ((1 + u) * (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24) +
          (1 - u + 2 * crmin) *
            (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120)) ≤ 0 := by
    have hmul : u * ((1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 +
        7 / 4320 * t ^ 6 - (1 - 2 * t + 2 * t ^ 2 - (4 / 3 : ℝ) * t ^ 3 + (2 / 3 : ℝ) * t ^ 4 -
          (4 / 15 : ℝ) * t ^ 5 + (4 / 45 : ℝ) * t ^ 6 - (8 / 315 : ℝ) * t ^ 7)) +
        (1 + 2 * yhi * (1 + (1 - u) / 2 * yhi)) *
          (1 - (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120))) -
        u * (t - u * t ^ 2 / 2 + u ^ 2 * t ^ 3 / 6 - u ^ 3 * t ^ 4 / 24) *
          ((1 + u) * (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24) +
            (1 - u + 2 * crmin) * (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120)) =
        u * ((1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 +
          7 / 4320 * t ^ 6 - (1 - 2 * t + 2 * t ^ 2 - (4 / 3 : ℝ) * t ^ 3 + (2 / 3 : ℝ) * t ^ 4 -
            (4 / 15 : ℝ) * t ^ 5 + (4 / 45 : ℝ) * t ^ 6 - (8 / 315 : ℝ) * t ^ 7)) +
          (1 + 2 * yhi * (1 + (1 - u) / 2 * yhi)) *
            (1 - (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120)) -
          (t - u * t ^ 2 / 2 + u ^ 2 * t ^ 3 / 6 - u ^ 3 * t ^ 4 / 24) *
            ((1 + u) * (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24) +
              (1 - u + 2 * crmin) *
                (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120))) := by
      rw [mul_assoc u, ← mul_sub]
    exact (hmul.trans (congrArg (u * ·) (poly_1B_eq u t))).le.trans h2
  have hp1' := mul_le_mul_of_nonneg_left hp1 hu0.le
  exact (hred.trans (sub_le_sub hp1' hp2)).trans hbound

lemma cfilHtilde_nonpos_small {r t : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (ht0 : 0 < t) (ht1 : t ≤ 4 / 5) : cfilHtilde r t ≤ 0 := by
  rcases le_or_gt r (1 / 2) with hr | hr
  · exact cfilHtilde_nonpos_1A hr0 hr ht0 ht1
  · exact cfilHtilde_nonpos_1B hr.le hr1 ht0 ht1

end Papers.arxiv_2510_11443
