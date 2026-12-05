module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Wang, Yingrui Zhang, "Hankel
   determinants for convolution powers of Motzkin numbers", arXiv:2502.21050,
   https://arxiv.org/abs/2502.21050. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_21050.Theorem6Defs

/-!
# Theorem 6 ($r = 7$), Segment A ($F_1^{(p)} \to \dots \to F_8^{(p)}$)

This module proves the seven-step Sulanke–Xin backward chain connecting `sec2_F7_F1 p` to
`sec2_F7_F8 p`, yielding the Hankel shift identity
$H_{m+7}(F_1^{(p)}) = -H_m(F_8^{(p)})$ and the seven initial Hankel determinants
$H_0, \dots, H_6$ of $F_1^{(p)}$.
-/

namespace Papers.arxiv_2502_21050

open PowerSeries

public section

private def F7_cA1 (p : ℚ) : ℚ :=
  -7 / 30 * ((2 * p - 1) * F7_A1 p)

private def F7_cA2 (p : ℚ) : ℚ :=
  5 * F7_A2 p / F7_A1 p ^ 2

private def F7_cA3 (p : ℚ) : ℚ :=
  6 * F7_A1 p * F7_A3 p / F7_A2 p ^ 2

private def F7_cA4 (p : ℚ) : ℚ :=
  -(F7_A2 p * F7_A4 p) / (49 * (2 * p - 1) ^ 2 * F7_A3 p ^ 2)

private def F7_cA5 (p : ℚ) : ℚ :=
  6 * F7_A3 p * F7_A5 p / F7_A4 p ^ 2

private def F7_cA6 (p : ℚ) : ℚ :=
  5 * F7_A4 p / F7_A5 p ^ 2

private def F7_cA7 (p : ℚ) : ℚ :=
  7 / 30 * ((2 * p - 1) * F7_A5 p)

private def F7_bA1 (p : ℚ) : ℚ :=
  ((30870 * p ^ 3 - 72275 * p ^ 2 + 55055 * p - 13650)) / (F7_A1 p)

private def F7_bA2 (p : ℚ) : ℚ :=
  ((-1821723234408 * p ^ 9 + 11501262238284 * p ^ 8 - 31467971683554 * p ^ 7 + 48698893518485 *
    p ^ 6 - 46568662303023 * p ^ 5 + 28110878498913 * p ^ 4 - 10402287198275 * p ^ 3 +
    2119278095718 * p ^ 2 - 164047941540 * p - 5620012200)) / (F7_A1 p * F7_A2 p)

private def F7_bA3 (p : ℚ) : ℚ :=
  ((771347253137328 * p ^ 12 - 5454954106904736 * p ^ 11 + 16841895222215448 * p ^ 10 -
    29724609606554352 * p ^ 9 + 32923751834236039 * p ^ 8 - 23572257955838830 * p ^ 7 +
    10755556337633772 * p ^ 6 - 2907123852298330 * p ^ 5 + 366056505899917 * p ^ 4 +
    3765622034328 * p ^ 3 - 3166497986904 * p ^ 2 - 258271433280 * p - 2489324400) / 7) / ((2 *
    p - 1) * F7_A2 p * F7_A3 p)

private def F7_bA4 (p : ℚ) : ℚ :=
  ((-771347253137328 * p ^ 12 + 3801212930743200 * p ^ 11 - 7746318753327000 * p ^ 10 +
    8368262426051808 * p ^ 9 - 5037013038637951 * p ^ 8 + 1531406754147466 * p ^ 7 -
    81656228952606 * p ^ 6 - 86087514672656 * p ^ 5 + 23396485111265 * p ^ 4 - 1858095595818 * p
    ^ 3 + 7777925820 * p ^ 2 - 3005515800 * p + 5184000) / 7) / ((2 * p - 1) * F7_A3 p * F7_A4
    p)

private def F7_bA5 (p : ℚ) : ℚ :=
  ((1821723234408 * p ^ 9 - 4894246871388 * p ^ 8 + 5039910215970 * p ^ 7 - 2566317284713 * p ^
    6 + 669148738251 * p ^ 5 - 76810018845 * p ^ 4 + 601133911 * p ^ 3 + 368120046 * p ^ 2 +
    2741760 * p - 21600)) / (F7_A4 p * F7_A5 p)

private def F7_bA6 (p : ℚ) : ℚ :=
  ((-30870 * p ^ 3 + 20335 * p ^ 2 - 3115 * p)) / (F7_A5 p)

private noncomputable def F7_segA_step7 (p : ℚ) : ℚ⟦X⟧ :=
  tauPrev 0 (F7_cA7 p) (1 + PowerSeries.C (-7 : ℚ) * PowerSeries.X) (sec2_F7_F8 p)

private noncomputable def F7_segA_step6 (p : ℚ) : ℚ⟦X⟧ :=
  tauPrev 0 (F7_cA6 p) (1 + PowerSeries.C (F7_bA6 p) * PowerSeries.X) (F7_segA_step7 p)

private noncomputable def F7_segA_step5 (p : ℚ) : ℚ⟦X⟧ :=
  tauPrev 0 (F7_cA5 p) (1 + PowerSeries.C (F7_bA5 p) * PowerSeries.X) (F7_segA_step6 p)

private noncomputable def F7_segA_step4 (p : ℚ) : ℚ⟦X⟧ :=
  tauPrev 0 (F7_cA4 p) (1 + PowerSeries.C (F7_bA4 p) * PowerSeries.X) (F7_segA_step5 p)

private noncomputable def F7_segA_step3 (p : ℚ) : ℚ⟦X⟧ :=
  tauPrev 0 (F7_cA3 p) (1 + PowerSeries.C (F7_bA3 p) * PowerSeries.X) (F7_segA_step4 p)

private noncomputable def F7_segA_step2 (p : ℚ) : ℚ⟦X⟧ :=
  tauPrev 0 (F7_cA2 p) (1 + PowerSeries.C (F7_bA2 p) * PowerSeries.X) (F7_segA_step3 p)

private noncomputable def F7_segA_step1 (p : ℚ) : ℚ⟦X⟧ :=
  tauPrev 0 (F7_cA1 p) (1 + PowerSeries.C (F7_bA1 p) * PowerSeries.X) (F7_segA_step2 p)

private def F7_segA_P7 (_p : ℚ) : List ℚ :=
  [
    1
  ]

private def F7_segA_Q7 (p : ℚ) : List ℚ :=
  [
    0,
    0,
    (5243784 * p ^ 5 - 8019340 * p ^ 4 + 4483010 * p ^ 3 - 1079225 * p ^ 2 + 94381 * p - 420) /
      30,
    (86436 * p ^ 4 - 100156 * p ^ 3 + 37191 * p ^ 2 - 4361 * p) / 6,
    (1372 * p ^ 3 - 1176 * p ^ 2 + 203 * p + 21),
    (98 * p ^ 2 - 35 * p - 7),
    (14 * p - 7),
    1
  ]

private def F7_segA_P6 (p : ℚ) : List ℚ :=
  [
    ((374556 * p ^ 4 - 385532 * p ^ 3 + 127449 * p ^ 2 - 13363 * p + 60)) / (F7_A5 p),
    ((-30870 * p ^ 3 + 20335 * p ^ 2 - 3115 * p)) / (F7_A5 p)
  ]

private def F7_segA_Q6 (p : ℚ) : List ℚ :=
  [
    0,
    0,
    0,
    0,
    ((415065672 * p ^ 7 - 967074780 * p ^ 6 + 771676598 * p ^ 5 - 228779285 * p ^ 4 - 3091802 *
      p ^ 3 + 12943595 * p ^ 2 - 1610658 * p + 7560) / 6) / (F7_A5 p),
    ((-5647152 * p ^ 6 + 13311144 * p ^ 5 - 11092620 * p ^ 4 + 4071410 * p ^ 3 - 623868 * p ^ 2
      + 26026 * p - 420)) / (F7_A5 p),
    ((2218524 * p ^ 5 - 4946060 * p ^ 4 + 3682105 * p ^ 3 - 1112545 * p ^ 2 + 116186 * p - 420))
      / (F7_A5 p),
    ((-57624 * p ^ 4 + 115248 * p ^ 3 - 58506 * p ^ 2 + 8442 * p + 60)) / (F7_A5 p),
    ((-30870 * p ^ 3 + 20335 * p ^ 2 - 3115 * p)) / (F7_A5 p)
  ]

private def F7_segA_P5 (p : ℚ) : List ℚ :=
  [
    ((29647548 * p ^ 6 - 54252996 * p ^ 5 + 27993259 * p ^ 4 - 2344748 * p ^ 3 - 1393217 * p ^ 2
      + 227934 * p - 1080)) / (F7_A4 p),
    ((2420208 * p ^ 5 - 4494672 * p ^ 4 + 2506644 * p ^ 3 - 491568 * p ^ 2 + 21588 * p - 360)) /
      (F7_A4 p),
    ((-432180 * p ^ 4 + 565950 * p ^ 3 - 105840 * p ^ 2 - 19110 * p - 1620)) / (F7_A4 p)
  ]

private def F7_segA_Q5 (p : ℚ) : List ℚ :=
  [
    0,
    0,
    0,
    0,
    0,
    0,
    ((59295096 * p ^ 7 - 207532836 * p ^ 6 + 259197554 * p ^ 5 - 129161795 * p ^ 4 + 9332344 * p
      ^ 3 + 11396861 * p ^ 2 - 2479344 * p - 23940)) / (F7_A4 p),
    ((21176820 * p ^ 6 - 63530460 * p ^ 5 + 67393669 * p ^ 4 - 28903238 * p ^ 3 + 3600961 * p ^
      2 + 262248 * p + 12780)) / (F7_A4 p),
    ((-3630312 * p ^ 5 + 6453888 * p ^ 4 - 2936766 * p ^ 3 - 18228 * p ^ 2 + 132678 * p +
      10980)) / (F7_A4 p),
    ((-432180 * p ^ 4 + 565950 * p ^ 3 - 105840 * p ^ 2 - 19110 * p - 1620)) / (F7_A4 p)
  ]

private def F7_segA_P4 (p : ℚ) : List ℚ :=
  [
    ((8470728 * p ^ 7 - 29647548 * p ^ 6 + 37028222 * p ^ 5 - 18451685 * p ^ 4 + 1333192 * p ^ 3
      + 1628123 * p ^ 2 - 354192 * p - 3420)) / ((2 * p - 1) * F7_A3 p),
    ((-21176820 * p ^ 6 + 63530460 * p ^ 5 - 67393669 * p ^ 4 + 28903238 * p ^ 3 - 3600961 * p ^
      2 - 262248 * p - 12780) / 7) / ((2 * p - 1) * F7_A3 p),
    ((-3630312 * p ^ 5 + 11697672 * p ^ 4 - 13424334 * p ^ 3 + 6408318 * p ^ 2 - 1050084 * p -
      12240) / 7) / ((2 * p - 1) * F7_A3 p),
    ((432180 * p ^ 4 - 1162770 * p ^ 3 + 1001070 * p ^ 2 - 261660 * p - 7200) / 7) / ((2 * p -
      1) * F7_A3 p)
  ]

private def F7_segA_Q4 (p : ℚ) : List ℚ :=
  [
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    ((-29647548 * p ^ 6 + 123632292 * p ^ 5 - 201441499 * p ^ 4 + 160049288 * p ^ 3 - 61715353 *
      p ^ 2 + 9000600 * p + 123300) / 7) / ((2 * p - 1) * F7_A3 p),
    ((2420208 * p ^ 5 - 7606368 * p ^ 4 + 8730036 * p ^ 3 - 4262412 * p ^ 2 + 680736 * p +
      38160) / 7) / ((2 * p - 1) * F7_A3 p),
    ((432180 * p ^ 4 - 1162770 * p ^ 3 + 1001070 * p ^ 2 - 261660 * p - 7200) / 7) / ((2 * p -
      1) * F7_A3 p)
  ]

private def F7_segA_P3 (p : ℚ) : List ℚ :=
  [
    ((59295096 * p ^ 7 - 276912132 * p ^ 6 + 526515290 * p ^ 5 - 521540075 * p ^ 4 + 283479994 *
      p ^ 3 - 79716553 * p ^ 2 + 8754000 * p + 123300)) / ((2 * p - 1) * F7_A2 p),
    ((4840416 * p ^ 6 - 17632944 * p ^ 5 + 25066440 * p ^ 4 - 17254860 * p ^ 3 + 5623884 * p ^ 2
      - 604416 * p - 38160)) / ((2 * p - 1) * F7_A2 p),
    ((1901592 * p ^ 5 - 5268480 * p ^ 4 + 5214090 * p ^ 3 - 2093700 * p ^ 2 + 210678 * p +
      36180)) / ((2 * p - 1) * F7_A2 p),
    ((345744 * p ^ 4 - 691488 * p ^ 3 + 351036 * p ^ 2 + 40068 * p - 45720) / 7) / ((2 * p - 1)
      * F7_A2 p),
    ((-26460 * p ^ 3 + 61950 * p ^ 2 - 47190 * p + 11700)) / ((2 * p - 1) * F7_A2 p)
  ]

private def F7_segA_Q3 (p : ℚ) : List ℚ :=
  [
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    ((-2247336 * p ^ 4 + 6676152 * p ^ 3 - 7309134 * p ^ 2 + 3498978 * p - 619020) / 7) / ((2 *
      p - 1) * F7_A2 p),
    ((-26460 * p ^ 3 + 61950 * p ^ 2 - 47190 * p + 11700)) / ((2 * p - 1) * F7_A2 p)
  ]

private def F7_segA_P2 (p : ℚ) : List ℚ :=
  [
    ((749112 * p ^ 5 - 2599940 * p ^ 4 + 3549070 * p ^ 3 - 2384515 * p ^ 2 + 789503 * p -
      103170)) / ((2 * p - 1) * F7_A1 p),
    ((-61740 * p ^ 4 + 175420 * p ^ 3 - 182385 * p ^ 2 + 82355 * p - 13650)) / ((2 * p - 1) *
      F7_A1 p),
    ((5880 * p ^ 3 - 12600 * p ^ 2 + 8430 * p - 1800)) / ((2 * p - 1) * F7_A1 p),
    ((-420 * p ^ 2 + 690 * p - 240)) / ((2 * p - 1) * F7_A1 p),
    ((60 * p - 30)) / ((2 * p - 1) * F7_A1 p),
    ((-30) / 7) / ((2 * p - 1) * F7_A1 p)
  ]

private def F7_segA_Q2 (p : ℚ) : List ℚ :=
  [
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    ((-30) / 7) / ((2 * p - 1) * F7_A1 p)
  ]

private lemma F7_segA_eq7 (p : ℚ) :
    F7_segA_step7 p * linF7 (F7_segA_P7 p) (F7_segA_Q7 p) =
      PowerSeries.C (F7_cA7 p) * linF7 [] [1] := by
  have hraw := tauPrev_mul_denom 0 (F7_cA7 p) (uL := 1 + PowerSeries.C (-7 : ℚ) * PowerSeries.X)
    (G := sec2_F7_F8 p) (D_next := 1) (N_next := sec2_F7_F8 p) (by simp) (mul_one _)
  change F7_segA_step7 p * ((1 + PowerSeries.C (-7 : ℚ) * PowerSeries.X) * 1 -
    PowerSeries.X ^ (0 + 2) * sec2_F7_F8 p) =
    PowerSeries.C (F7_cA7 p) * PowerSeries.X ^ 0 * 1 at hraw
  have hmul : motzkinPowSeries ℚ 7 * ((1 + PowerSeries.C (-7 : ℚ) * PowerSeries.X) * 1 -
      PowerSeries.X ^ (0 + 2) * sec2_F7_F8 p) = linF7 (F7_segA_P7 p) (F7_segA_Q7 p) := by
    rw [mul_one, zero_add, sec2_F7_F8_def, mul_F7_base_d0, linF7_def, linF7_def]
    congr 1; congr 1
    rw [F7_P8_list_def]
    dsimp only [F7_segA_Q7]
    simp only [listSub_cons, listSub_nil_right, listShift_succ, listShift_zero]
    repeat' first | exact rfl | refine polyOfList_cons_eq ?_ ?_
    all_goals ring
  calc F7_segA_step7 p * linF7 (F7_segA_P7 p) (F7_segA_Q7 p)
      = motzkinPowSeries ℚ 7 * (F7_segA_step7 p *
          ((1 + PowerSeries.C (-7 : ℚ) * PowerSeries.X) * 1 -
            PowerSeries.X ^ (0 + 2) * sec2_F7_F8 p)) := by rw [← hmul]; ring
    _ = motzkinPowSeries ℚ 7 * (PowerSeries.C (F7_cA7 p) * PowerSeries.X ^ 0 * 1) := by rw [hraw]
    _ = PowerSeries.C (F7_cA7 p) * linF7 [] [1] := by
        rw [linF7_def, polyOfList_nil, polyOfList_cons, polyOfList_nil]
        simp only [map_one]; ring

private lemma F7_segA_D6 (p : ℚ) (hA5 : F7_A5 p ≠ 0) :
    (1 + PowerSeries.C (F7_bA6 p) * PowerSeries.X) * linF7 (F7_segA_P7 p) (F7_segA_Q7 p) -
      PowerSeries.X ^ 2 * (PowerSeries.C (F7_cA7 p) * linF7 ([]) ([1])) =
    linF7 (F7_segA_P6 p) (F7_segA_Q6 p) := by
  refine linF7_step _ _ _ _ _ _ _ _ ?_ ?_
  · dsimp only [F7_bA6, F7_cA7, F7_segA_P7, F7_segA_P6]
    simp only [listStep_eq, listMulLin_eq, listSub_cons, listSub_nil_left, listAdd_cons,
      listAdd_nil_left, listScale_cons, listScale_nil, listShift_succ, listShift_zero,
      listNeg_nil]
    repeat' first | exact rfl | refine polyOfList_cons_eq ?_ ?_
    all_goals (field_simp [hA5]; simp only [F7_A5_def]; ring)
  · dsimp only [F7_bA6, F7_cA7, F7_segA_Q7, F7_segA_Q6]
    simp only [listStep_eq, listMulLin_eq, listSub_cons, listSub_nil_right, listAdd_cons,
      listAdd_nil_left, listScale_cons, listScale_nil, listShift_succ, listShift_zero]
    repeat' first | exact rfl | refine polyOfList_cons_eq ?_ ?_
    all_goals first | ring1 | (field_simp [hA5]; simp only [F7_A5_def]; ring)

private lemma F7_segA_D5 (p : ℚ) (hA4 : F7_A4 p ≠ 0) (hA5 : F7_A5 p ≠ 0) :
    (1 + PowerSeries.C (F7_bA5 p) * PowerSeries.X) * linF7 (F7_segA_P6 p) (F7_segA_Q6 p) -
      PowerSeries.X ^ 2 * (PowerSeries.C (F7_cA6 p) * linF7 (F7_segA_P7 p) (F7_segA_Q7 p)) =
    linF7 (F7_segA_P5 p) (F7_segA_Q5 p) := by
  refine linF7_step _ _ _ _ _ _ _ _ ?_ ?_
  · dsimp only [F7_bA5, F7_cA6, F7_segA_P6, F7_segA_P7, F7_segA_P5]
    simp only [listStep_eq, listMulLin_eq, listSub_cons, listSub_nil_left, listAdd_cons,
      listAdd_nil_left, listScale_cons, listScale_nil, listShift_succ, listShift_zero,
      listNeg_nil]
    repeat' first | exact rfl | refine polyOfList_cons_eq ?_ ?_
    all_goals (field_simp [hA4, hA5]; simp only [F7_A4_def, F7_A5_def]; ring)
  · dsimp only [F7_bA5, F7_cA6, F7_segA_Q6, F7_segA_Q7, F7_segA_Q5]
    simp only [listStep_eq, listMulLin_eq, listSub_cons, listSub_nil_left, listAdd_cons,
      listAdd_nil_left, listScale_cons, listScale_nil, listShift_succ, listShift_zero,
      listNeg_nil]
    repeat' first | exact rfl | refine polyOfList_cons_eq ?_ ?_
    all_goals
      field_simp [hA4, hA5]
      try simp only [F7_A4_def, F7_A5_def]
      ring

private lemma F7_segA_D4 (p : ℚ) (hp2 : 2 * p - 1 ≠ 0) (hA3 : F7_A3 p ≠ 0) (hA4 : F7_A4 p ≠ 0)
  (hA5 : F7_A5 p ≠ 0) :
    (1 + PowerSeries.C (F7_bA4 p) * PowerSeries.X) * linF7 (F7_segA_P5 p) (F7_segA_Q5 p) -
      PowerSeries.X ^ 2 * (PowerSeries.C (F7_cA5 p) * linF7 (F7_segA_P6 p) (F7_segA_Q6 p)) =
    linF7 (F7_segA_P4 p) (F7_segA_Q4 p) := by
  refine linF7_step _ _ _ _ _ _ _ _ ?_ ?_
  · have hp2' : p * 2 - 1 ≠ 0 := fun h => hp2 (by linarith)
    dsimp only [F7_bA4, F7_cA5, F7_segA_P5, F7_segA_P6, F7_segA_P4]
    simp only [listStep_eq, listMulLin_eq, listSub_cons, listSub_nil_left, listAdd_cons,
      listAdd_nil_left, listScale_cons, listScale_nil, listShift_succ, listShift_zero,
      listNeg_nil]
    repeat' first | exact rfl | refine polyOfList_cons_eq ?_ ?_
    all_goals (field_simp [hp2, hA3, hA4, hA5, hp2']; simp only [F7_A3_def, F7_A4_def]; ring)
  · have hp2' : p * 2 - 1 ≠ 0 := fun h => hp2 (by linarith)
    dsimp only [F7_bA4, F7_cA5, F7_segA_Q5, F7_segA_Q6, F7_segA_Q4]
    simp only [listStep_eq, listMulLin_eq, listSub_cons, listSub_nil_left, listAdd_cons,
      listAdd_nil_left, listScale_cons, listScale_nil, listShift_succ, listShift_zero,
      listNeg_nil]
    repeat' first | exact rfl | refine polyOfList_cons_eq ?_ ?_
    all_goals
      field_simp [hp2, hA3, hA4, hA5, hp2']
      try simp only [F7_A3_def, F7_A4_def, F7_A5_def]
      ring

private lemma F7_segA_D3 (p : ℚ) (hp2 : 2 * p - 1 ≠ 0) (hA2 : F7_A2 p ≠ 0) (hA3 : F7_A3 p ≠ 0)
  (hA4 : F7_A4 p ≠ 0) :
    (1 + PowerSeries.C (F7_bA3 p) * PowerSeries.X) * linF7 (F7_segA_P4 p) (F7_segA_Q4 p) -
      PowerSeries.X ^ 2 * (PowerSeries.C (F7_cA4 p) * linF7 (F7_segA_P5 p) (F7_segA_Q5 p)) =
    linF7 (F7_segA_P3 p) (F7_segA_Q3 p) := by
  refine linF7_step _ _ _ _ _ _ _ _ ?_ ?_
  · have hp2' : p * 2 - 1 ≠ 0 := fun h => hp2 (by linarith)
    dsimp only [F7_bA3, F7_cA4, F7_segA_P4, F7_segA_P5, F7_segA_P3]
    simp only [listStep_eq, listMulLin_eq, listSub_cons, listSub_nil_left, listAdd_cons,
      listAdd_nil_left, listScale_cons, listScale_nil, listShift_succ, listShift_zero,
      listNeg_nil]
    repeat' first | exact rfl | refine polyOfList_cons_eq ?_ ?_
    all_goals (field_simp [hp2, hA2, hA3, hA4, hp2']; simp only [F7_A2_def, F7_A3_def]; ring)
  · have hp2' : p * 2 - 1 ≠ 0 := fun h => hp2 (by linarith)
    dsimp only [F7_bA3, F7_cA4, F7_segA_Q4, F7_segA_Q5, F7_segA_Q3]
    simp only [listStep_eq, listMulLin_eq, listSub_cons, listSub_nil_left, listAdd_cons,
      listAdd_nil_left, listScale_cons, listScale_nil, listShift_succ, listShift_zero,
      listNeg_nil]
    repeat' first | exact rfl | refine polyOfList_cons_eq ?_ ?_
    all_goals
      field_simp [hp2, hA2, hA3, hA4, hp2']
      try simp only [F7_A2_def, F7_A3_def, F7_A4_def]
      ring

private lemma F7_segA_D2 (p : ℚ) (hp2 : 2 * p - 1 ≠ 0) (hA1 : F7_A1 p ≠ 0) (hA2 : F7_A2 p ≠ 0)
  (hA3 : F7_A3 p ≠ 0) :
    (1 + PowerSeries.C (F7_bA2 p) * PowerSeries.X) * linF7 (F7_segA_P3 p) (F7_segA_Q3 p) -
      PowerSeries.X ^ 2 * (PowerSeries.C (F7_cA3 p) * linF7 (F7_segA_P4 p) (F7_segA_Q4 p)) =
    linF7 (F7_segA_P2 p) (F7_segA_Q2 p) := by
  refine linF7_step _ _ _ _ _ _ _ _ ?_ ?_
  · have hp2' : p * 2 - 1 ≠ 0 := fun h => hp2 (by linarith)
    dsimp only [F7_bA2, F7_cA3, F7_segA_P3, F7_segA_P4, F7_segA_P2]
    simp only [listStep_eq, listMulLin_eq, listSub_cons, listSub_nil_left, listAdd_cons,
      listAdd_nil_left, listScale_cons, listScale_nil, listShift_succ, listShift_zero,
      listNeg_nil]
    repeat' first | exact rfl | refine polyOfList_cons_eq ?_ ?_
    all_goals (field_simp [hp2, hA1, hA2, hA3, hp2']; simp only [F7_A1_def, F7_A2_def]; ring)
  · have hp2' : p * 2 - 1 ≠ 0 := fun h => hp2 (by linarith)
    dsimp only [F7_bA2, F7_cA3, F7_segA_Q3, F7_segA_Q4, F7_segA_Q2]
    simp only [listStep_eq, listMulLin_eq, listSub_cons, listSub_nil_left, listAdd_cons,
      listAdd_nil_left, listScale_cons, listScale_nil, listShift_succ, listShift_zero,
      listNeg_nil]
    repeat' first | exact rfl | refine polyOfList_cons_eq ?_ ?_
    all_goals
      field_simp [hp2, hA1, hA2, hA3, hp2']
      try simp only [F7_A1_def, F7_A2_def, F7_A3_def]
      ring

private lemma F7_segA_D1 (p : ℚ) (hp2 : 2 * p - 1 ≠ 0) (hA1 : F7_A1 p ≠ 0) (hA2 : F7_A2 p ≠ 0) :
    (1 + PowerSeries.C (F7_bA1 p) * PowerSeries.X) * linF7 (F7_segA_P2 p) (F7_segA_Q2 p) -
      PowerSeries.X ^ 2 * (PowerSeries.C (F7_cA2 p) * linF7 (F7_segA_P3 p) (F7_segA_Q3 p)) =
    linF7 ([1]) ([]) := by
  refine linF7_step _ _ _ _ _ _ _ _ ?_ ?_
  · have hp2' : p * 2 - 1 ≠ 0 := fun h => hp2 (by linarith)
    dsimp only [F7_bA1, F7_cA2, F7_segA_P2, F7_segA_P3]
    simp only [listStep_eq, listMulLin_eq, listSub_cons, listSub_nil_left, listAdd_cons,
      listAdd_nil_left, listScale_cons, listScale_nil, listShift_succ, listShift_zero,
      listNeg_nil]
    repeat' first | exact rfl | refine polyOfList_cons_eq ?_ ?_ |
      refine polyOfList_cons_zero_eq_nil ?_ ?_
    all_goals (field_simp [hp2, hA1, hA2, hp2']; simp only [F7_A1_def]; ring)
  · have hp2' : p * 2 - 1 ≠ 0 := fun h => hp2 (by linarith)
    dsimp only [F7_bA1, F7_cA2, F7_segA_Q2, F7_segA_Q3]
    simp only [listStep_eq, listMulLin_eq, listSub_cons, listSub_nil_left, listAdd_cons,
      listAdd_nil_left, listScale_cons, listScale_nil, listShift_succ, listShift_zero,
      listNeg_nil]
    repeat' first | exact rfl | refine polyOfList_cons_zero_eq_nil ?_ ?_
    all_goals
      field_simp [hp2, hA1, hA2, hp2']
      try simp only [F7_A1_def, F7_A2_def]
      ring

private lemma F7_segA_match (p : ℚ) (hp2 : 2 * p - 1 ≠ 0) (hA1 : F7_A1 p ≠ 0) :
    PowerSeries.C (F7_cA1 p) * linF7 (F7_segA_P2 p) (F7_segA_Q2 p) = sec2_F7_F1 p := by
  rw [linF7_scale, sec2_F7_F1_eq_linF7, linF7_def, linF7_def]
  congr 1
  · have hp2' : p * 2 - 1 ≠ 0 := fun h => hp2 (by linarith)
    rw [F7_P1_list_def]
    dsimp only [F7_cA1, F7_segA_P2]
    simp only [listScale_cons, listScale_nil]
    repeat' first | exact rfl | refine polyOfList_cons_eq ?_ ?_
    all_goals first | (solve | field_simp [hp2, hA1, hp2']) | (field_simp [hp2, hA1, hp2']; ring)
  · congr 1
    have hp2' : p * 2 - 1 ≠ 0 := fun h => hp2 (by linarith)
    dsimp only [F7_cA1, F7_segA_Q2]
    simp only [listScale_cons, listScale_nil, listShift_succ, listShift_zero]
    repeat' first | exact rfl | refine polyOfList_cons_eq ?_ ?_
    all_goals first | ring1 | field_simp [hp2, hA1, hp2']

private theorem F7_segA_step1_eq {p : ℚ} (k : ℕ) (hp : p = (k : ℚ) + 1) :
    F7_segA_step1 p = sec2_F7_F1 p := by
  obtain ⟨_, hp2, hA1, hA2, hA3, hA4, hA5, _, _, _, _, _, _, _, _⟩ := F7_polys_ne_zero k hp
  have h7 := F7_segA_eq7 p
  have h6 : F7_segA_step6 p * linF7 (F7_segA_P6 p) (F7_segA_Q6 p) =
      PowerSeries.C (F7_cA6 p) * linF7 (F7_segA_P7 p) (F7_segA_Q7 p) := by
    have hr := tauPrev_mul_denom 0 (F7_cA6 p)
      (uL := 1 + PowerSeries.C (F7_bA6 p) * PowerSeries.X) (G := F7_segA_step7 p)
      (D_next := linF7 (F7_segA_P7 p) (F7_segA_Q7 p))
      (N_next := PowerSeries.C (F7_cA7 p) * linF7 [] [1]) (by simp) h7
    rw [zero_add, pow_zero, mul_one, F7_segA_D6 p hA5] at hr; exact hr
  have h5 : F7_segA_step5 p * linF7 (F7_segA_P5 p) (F7_segA_Q5 p) =
      PowerSeries.C (F7_cA5 p) * linF7 (F7_segA_P6 p) (F7_segA_Q6 p) := by
    have hr := tauPrev_mul_denom 0 (F7_cA5 p)
      (uL := 1 + PowerSeries.C (F7_bA5 p) * PowerSeries.X) (G := F7_segA_step6 p)
      (D_next := linF7 (F7_segA_P6 p) (F7_segA_Q6 p))
      (N_next := PowerSeries.C (F7_cA6 p) * linF7 (F7_segA_P7 p) (F7_segA_Q7 p)) (by simp) h6
    rw [zero_add, pow_zero, mul_one, F7_segA_D5 p hA4 hA5] at hr; exact hr
  have h4 : F7_segA_step4 p * linF7 (F7_segA_P4 p) (F7_segA_Q4 p) =
      PowerSeries.C (F7_cA4 p) * linF7 (F7_segA_P5 p) (F7_segA_Q5 p) := by
    have hr := tauPrev_mul_denom 0 (F7_cA4 p)
      (uL := 1 + PowerSeries.C (F7_bA4 p) * PowerSeries.X) (G := F7_segA_step5 p)
      (D_next := linF7 (F7_segA_P5 p) (F7_segA_Q5 p))
      (N_next := PowerSeries.C (F7_cA5 p) * linF7 (F7_segA_P6 p) (F7_segA_Q6 p)) (by simp) h5
    rw [zero_add, pow_zero, mul_one, F7_segA_D4 p hp2 hA3 hA4 hA5] at hr; exact hr
  have h3 : F7_segA_step3 p * linF7 (F7_segA_P3 p) (F7_segA_Q3 p) =
      PowerSeries.C (F7_cA3 p) * linF7 (F7_segA_P4 p) (F7_segA_Q4 p) := by
    have hr := tauPrev_mul_denom 0 (F7_cA3 p)
      (uL := 1 + PowerSeries.C (F7_bA3 p) * PowerSeries.X) (G := F7_segA_step4 p)
      (D_next := linF7 (F7_segA_P4 p) (F7_segA_Q4 p))
      (N_next := PowerSeries.C (F7_cA4 p) * linF7 (F7_segA_P5 p) (F7_segA_Q5 p)) (by simp) h4
    rw [zero_add, pow_zero, mul_one, F7_segA_D3 p hp2 hA2 hA3 hA4] at hr; exact hr
  have h2 : F7_segA_step2 p * linF7 (F7_segA_P2 p) (F7_segA_Q2 p) =
      PowerSeries.C (F7_cA2 p) * linF7 (F7_segA_P3 p) (F7_segA_Q3 p) := by
    have hr := tauPrev_mul_denom 0 (F7_cA2 p)
      (uL := 1 + PowerSeries.C (F7_bA2 p) * PowerSeries.X) (G := F7_segA_step3 p)
      (D_next := linF7 (F7_segA_P3 p) (F7_segA_Q3 p))
      (N_next := PowerSeries.C (F7_cA3 p) * linF7 (F7_segA_P4 p) (F7_segA_Q4 p)) (by simp) h3
    rw [zero_add, pow_zero, mul_one, F7_segA_D2 p hp2 hA1 hA2 hA3] at hr; exact hr
  have h1 : F7_segA_step1 p * linF7 [1] [] =
      PowerSeries.C (F7_cA1 p) * linF7 (F7_segA_P2 p) (F7_segA_Q2 p) := by
    have hr := tauPrev_mul_denom 0 (F7_cA1 p)
      (uL := 1 + PowerSeries.C (F7_bA1 p) * PowerSeries.X) (G := F7_segA_step2 p)
      (D_next := linF7 (F7_segA_P2 p) (F7_segA_Q2 p))
      (N_next := PowerSeries.C (F7_cA2 p) * linF7 (F7_segA_P3 p) (F7_segA_Q3 p)) (by simp) h2
    rw [zero_add, pow_zero, mul_one, F7_segA_D1 p hp2 hA1 hA2] at hr; exact hr
  rw [linF7_one_nil, mul_one, F7_segA_match p hp2 hA1] at h1
  exact h1

/-- Segment A Hankel determinant shift: for $p = k + 1$,
$H_{m+7}(F_1^{(p)}) = -H_m(F_8^{(p)})$. -/
theorem sec2_F7_segA_hankel {p : ℚ} (k : ℕ) (hp : p = (k : ℚ) + 1) (m : ℕ) :
    hankelDet (m + 7) (sec2_F7_F1 p) = -hankelDet m (sec2_F7_F8 p) := by
  obtain ⟨_, hp2, hA1, hA2, hA3, hA4, hA5, _, _, _, _, _, _, _, _⟩ := F7_polys_ne_zero k hp
  rw [← F7_segA_step1_eq k hp]
  have h1 := hankelDet_tauPrev_d0 (m + 6) (F7_cA1 p) (F7_bA1 p) (F7_segA_step2 p)
  have h2 := hankelDet_tauPrev_d0 (m + 5) (F7_cA2 p) (F7_bA2 p) (F7_segA_step3 p)
  have h3 := hankelDet_tauPrev_d0 (m + 4) (F7_cA3 p) (F7_bA3 p) (F7_segA_step4 p)
  have h4 := hankelDet_tauPrev_d0 (m + 3) (F7_cA4 p) (F7_bA4 p) (F7_segA_step5 p)
  have h5 := hankelDet_tauPrev_d0 (m + 2) (F7_cA5 p) (F7_bA5 p) (F7_segA_step6 p)
  have h6 := hankelDet_tauPrev_d0 (m + 1) (F7_cA6 p) (F7_bA6 p) (F7_segA_step7 p)
  have h7 := hankelDet_tauPrev_d0 m (F7_cA7 p) (-7) (sec2_F7_F8 p)
  change hankelDet (m + 6 + 1) (F7_segA_step1 p) = _
  dsimp only [F7_segA_step1, F7_segA_step2, F7_segA_step3, F7_segA_step4, F7_segA_step5,
    F7_segA_step6, F7_segA_step7] at h1 h2 h3 h4 h5 h6 h7 ⊢
  rw [h1, h2, h3, h4, h5, h6, h7]
  have hprod :
      F7_cA1 p * F7_cA2 p * F7_cA3 p * F7_cA4 p * F7_cA5 p * F7_cA6 p * F7_cA7 p = 1 := by
    dsimp [F7_cA1, F7_cA2, F7_cA3, F7_cA4, F7_cA5, F7_cA6, F7_cA7]
    field_simp [hp2, hA1, hA2, hA3, hA4, hA5]; ring
  have hconst :
      F7_cA1 p ^ 7 * F7_cA2 p ^ 6 * F7_cA3 p ^ 5 * F7_cA4 p ^ 4 * F7_cA5 p ^ 3 *
        F7_cA6 p ^ 2 * F7_cA7 p = -1 := by
    dsimp [F7_cA1, F7_cA2, F7_cA3, F7_cA4, F7_cA5, F7_cA6, F7_cA7]
    field_simp [hp2, hA1, hA2, hA3, hA4, hA5]; ring
  have hpow :
      F7_cA1 p ^ (m + 7) * (F7_cA2 p ^ (m + 6) * (F7_cA3 p ^ (m + 5) *
        (F7_cA4 p ^ (m + 4) * (F7_cA5 p ^ (m + 3) * (F7_cA6 p ^ (m + 2) *
          F7_cA7 p ^ (m + 1)))))) =
      (F7_cA1 p * F7_cA2 p * F7_cA3 p * F7_cA4 p * F7_cA5 p * F7_cA6 p * F7_cA7 p) ^ m *
        (F7_cA1 p ^ 7 * F7_cA2 p ^ 6 * F7_cA3 p ^ 5 * F7_cA4 p ^ 4 * F7_cA5 p ^ 3 *
          F7_cA6 p ^ 2 * F7_cA7 p) := by
    simp only [pow_add, pow_one, mul_pow]; ring
  calc F7_cA1 p ^ (m + 6 + 1) * (F7_cA2 p ^ (m + 5 + 1) * (F7_cA3 p ^ (m + 4 + 1) *
          (F7_cA4 p ^ (m + 3 + 1) * (F7_cA5 p ^ (m + 2 + 1) * (F7_cA6 p ^ (m + 1 + 1) *
            (F7_cA7 p ^ (m + 1) * hankelDet m (sec2_F7_F8 p)))))))
      = F7_cA1 p ^ (m + 7) * (F7_cA2 p ^ (m + 6) * (F7_cA3 p ^ (m + 5) *
          (F7_cA4 p ^ (m + 4) * (F7_cA5 p ^ (m + 3) * (F7_cA6 p ^ (m + 2) *
            F7_cA7 p ^ (m + 1)))))) * hankelDet m (sec2_F7_F8 p) := by ring
    _ = -hankelDet m (sec2_F7_F8 p) := by
        rw [hpow, hprod, one_pow, one_mul, hconst]; ring

/-- Initial Hankel determinants $H_0, \dots, H_6$ of $F_1^{(p)}$ for $p = k + 1$. -/
theorem sec2_F7_segA_initial {p : ℚ} (k : ℕ) (hp : p = (k : ℚ) + 1) :
    hankelDet 0 (sec2_F7_F1 p) = 1 ∧
    hankelDet 1 (sec2_F7_F1 p) = -7 / 30 * (2 * p - 1) * F7_A1 p ∧
    hankelDet 2 (sec2_F7_F1 p) = 49 / 180 * (2 * p - 1) ^ 2 * F7_A2 p ∧
    hankelDet 3 (sec2_F7_F1 p) = -343 / 180 * (2 * p - 1) ^ 3 * F7_A3 p ∧
    hankelDet 4 (sec2_F7_F1 p) = -49 / 180 * (2 * p - 1) ^ 2 * F7_A4 p ∧
    hankelDet 5 (sec2_F7_F1 p) = -7 / 30 * (2 * p - 1) * F7_A5 p ∧
    hankelDet 6 (sec2_F7_F1 p) = -1 := by
  obtain ⟨_, hp2, hA1, hA2, hA3, hA4, hA5, _, _, _, _, _, _, _, _⟩ := F7_polys_ne_zero k hp
  have heq := F7_segA_step1_eq k hp
  have hs1 : ∀ m, hankelDet (m + 1) (sec2_F7_F1 p) =
      F7_cA1 p ^ (m + 1) * hankelDet m (F7_segA_step2 p) := by
    intro m; rw [← heq]; exact hankelDet_tauPrev_d0 m (F7_cA1 p) (F7_bA1 p) (F7_segA_step2 p)
  have hs2 : ∀ m, hankelDet (m + 1) (F7_segA_step2 p) =
      F7_cA2 p ^ (m + 1) * hankelDet m (F7_segA_step3 p) :=
    fun m => hankelDet_tauPrev_d0 m (F7_cA2 p) (F7_bA2 p) (F7_segA_step3 p)
  have hs3 : ∀ m, hankelDet (m + 1) (F7_segA_step3 p) =
      F7_cA3 p ^ (m + 1) * hankelDet m (F7_segA_step4 p) :=
    fun m => hankelDet_tauPrev_d0 m (F7_cA3 p) (F7_bA3 p) (F7_segA_step4 p)
  have hs4 : ∀ m, hankelDet (m + 1) (F7_segA_step4 p) =
      F7_cA4 p ^ (m + 1) * hankelDet m (F7_segA_step5 p) :=
    fun m => hankelDet_tauPrev_d0 m (F7_cA4 p) (F7_bA4 p) (F7_segA_step5 p)
  have hs5 : ∀ m, hankelDet (m + 1) (F7_segA_step5 p) =
      F7_cA5 p ^ (m + 1) * hankelDet m (F7_segA_step6 p) :=
    fun m => hankelDet_tauPrev_d0 m (F7_cA5 p) (F7_bA5 p) (F7_segA_step6 p)
  have hs6 : ∀ m, hankelDet (m + 1) (F7_segA_step6 p) =
      F7_cA6 p ^ (m + 1) * hankelDet m (F7_segA_step7 p) :=
    fun m => hankelDet_tauPrev_d0 m (F7_cA6 p) (F7_bA6 p) (F7_segA_step7 p)
  refine ⟨hankelDet_zero _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs1 0, hankelDet_zero]; dsimp [F7_cA1]; ring
  · rw [hs1 1, hs2 0, hankelDet_zero]; dsimp [F7_cA1, F7_cA2]
    field_simp [hp2, hA1]; ring
  · rw [hs1 2, hs2 1, hs3 0, hankelDet_zero]; dsimp [F7_cA1, F7_cA2, F7_cA3]
    field_simp [hp2, hA1, hA2]; ring
  · rw [hs1 3, hs2 2, hs3 1, hs4 0, hankelDet_zero]; dsimp [F7_cA1, F7_cA2, F7_cA3, F7_cA4]
    field_simp [hp2, hA1, hA2, hA3]; ring
  · rw [hs1 4, hs2 3, hs3 2, hs4 1, hs5 0, hankelDet_zero]
    dsimp [F7_cA1, F7_cA2, F7_cA3, F7_cA4, F7_cA5]
    field_simp [hp2, hA1, hA2, hA3, hA4]; ring
  · rw [hs1 5, hs2 4, hs3 3, hs4 2, hs5 1, hs6 0, hankelDet_zero]
    dsimp [F7_cA1, F7_cA2, F7_cA3, F7_cA4, F7_cA5, F7_cA6]
    field_simp [hp2, hA1, hA2, hA3, hA4, hA5]; ring

end

end Papers.arxiv_2502_21050
