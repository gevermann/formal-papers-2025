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
# Theorem 6 ($r = 7$), Segment C ($F_{14}^{(p)} \to \dots \to F_1^{(p+1)}$)

This module proves the six-step Sulanke–Xin backward chain connecting the third checkpoint
`sec2_F7_F14 p` to `sec2_F7_F1 (p + 1)`, yielding the Hankel shift identity
$H_{m+6}(F_{14}^{(p)}) = \frac{1}{537824 p^5} H_m(F_1^{(p+1)})$ and the six initial Hankel
determinants $H_0, \dots, H_5$ of $F_{14}^{(p)}$.
-/

namespace Papers.arxiv_2502_21050

open PowerSeries

public section

private def F7_cC1 (p : ℚ) : ℚ :=
  -F7_C4 p / (3360 * p)

private def F7_cC2 (p : ℚ) : ℚ :=
  80 * F7_C3 p / F7_C4 p ^ 2

private def F7_cC3 (p : ℚ) : ℚ :=
  -3 * F7_C4 p * F7_C2 p / F7_C3 p ^ 2

private def F7_cC4 (p : ℚ) : ℚ :=
  12 * F7_C3 p * F7_C1 p / F7_C2 p ^ 2

private def F7_cC5 (p : ℚ) : ℚ :=
  5 * F7_C2 p / F7_C1 p ^ 2

private def F7_cC6 (p : ℚ) : ℚ :=
  7 / 30 * (p * F7_C1 p)

private def F7_bC1 (p : ℚ) : ℚ :=
  ((-25480 * p ^ 2 - 11760 * p - 1190)) / (F7_C4 p)

private def F7_bC2 (p : ℚ) : ℚ :=
  ((278924131584 * p ^ 9 + 962952359040 * p ^ 8 + 758977228800 * p ^ 7 - 751165335200 * p ^ 6 -
    1429195749408 * p ^ 5 - 859481840280 * p ^ 4 - 261041659200 * p ^ 3 - 43179287550 * p ^ 2 -
    3708953451 * p - 129609385)) / (F7_C4 p * F7_C3 p)

private def F7_bC3 (p : ℚ) : ℚ :=
  ((-123005542028544 * p ^ 11 - 726318438644736 * p ^ 10 - 2096440260340608 * p ^ 9 -
    3553753544201280 * p ^ 8 - 3729569354290752 * p ^ 7 - 2513430453506448 * p ^ 6 -
    1113726962275704 * p ^ 5 - 326955231647100 * p ^ 4 - 62817990948279 * p ^ 3 - 7577714561991
    * p ^ 2 - 519820918113 * p - 15446590845)) / (F7_C3 p * F7_C2 p)

private def F7_bC4 (p : ℚ) : ℚ :=
  ((-14573785875264 * p ^ 9 - 61014653784000 * p ^ 8 - 106613570859600 * p ^ 7 - 103563299354480
    * p ^ 6 - 62126582651532 * p ^ 5 - 23981038801860 * p ^ 4 - 5974473684375 * p ^ 3 -
    928385134845 * p ^ 2 - 81790414629 * p - 3116993815)) / (F7_C2 p * F7_C1 p)

private def F7_bC5 (p : ℚ) : ℚ :=
  ((61740 * p ^ 3 + 71540 * p ^ 2 + 26565 * p + 3115)) / (F7_C1 p)

private noncomputable def F7_segC_step6 (p : ℚ) : ℚ⟦X⟧ :=
  tauPrev 0 (F7_cC6 p) (1 + PowerSeries.C (-7 : ℚ) * PowerSeries.X) (sec2_F7_F1 (p + 1))

private noncomputable def F7_segC_step5 (p : ℚ) : ℚ⟦X⟧ :=
  tauPrev 0 (F7_cC5 p) (1 + PowerSeries.C (F7_bC5 p) * PowerSeries.X) (F7_segC_step6 p)

private noncomputable def F7_segC_step4 (p : ℚ) : ℚ⟦X⟧ :=
  tauPrev 0 (F7_cC4 p) (1 + PowerSeries.C (F7_bC4 p) * PowerSeries.X) (F7_segC_step5 p)

private noncomputable def F7_segC_step3 (p : ℚ) : ℚ⟦X⟧ :=
  tauPrev 0 (F7_cC3 p) (1 + PowerSeries.C (F7_bC3 p) * PowerSeries.X) (F7_segC_step4 p)

private noncomputable def F7_segC_step2 (p : ℚ) : ℚ⟦X⟧ :=
  tauPrev 0 (F7_cC2 p) (1 + PowerSeries.C (F7_bC2 p) * PowerSeries.X) (F7_segC_step3 p)

private noncomputable def F7_segC_step1 (p : ℚ) : ℚ⟦X⟧ :=
  tauPrev 0 (F7_cC1 p) (1 + PowerSeries.C (F7_bC1 p) * PowerSeries.X) (F7_segC_step2 p)

private def F7_segC_P6 (_p : ℚ) : List ℚ :=
  [
    1
  ]

private def F7_segC_Q6 (p : ℚ) : List ℚ :=
  [
    0,
    0,
    (5243784 * p ^ 5 + 8019340 * p ^ 4 + 4483010 * p ^ 3 + 1079225 * p ^ 2 + 94381 * p) / 30,
    (-86436 * p ^ 4 - 100156 * p ^ 3 - 37191 * p ^ 2 - 4361 * p) / 6,
    (1372 * p ^ 3 + 1176 * p ^ 2 + 203 * p),
    (-98 * p ^ 2 - 35 * p),
    14 * p
  ]

private def F7_segC_P5 (p : ℚ) : List ℚ :=
  [
    ((749112 * p ^ 4 + 1145620 * p ^ 3 + 640430 * p ^ 2 + 154175 * p + 13483)) / (F7_C1 p),
    ((61740 * p ^ 3 + 71540 * p ^ 2 + 26565 * p + 3115)) / (F7_C1 p)
  ]

private def F7_segC_Q5 (p : ℚ) : List ℚ :=
  [
    0,
    0,
    0,
    0,
    ((830131344 * p ^ 7 + 2349215232 * p ^ 6 + 2510427976 * p ^ 5 + 1323623280 * p ^ 4 +
      366943801 * p ^ 3 + 51221268 * p ^ 2 + 2837779 * p) / 6) / (F7_C1 p),
    ((11294304 * p ^ 6 + 32269440 * p ^ 5 + 30252600 * p ^ 4 + 12512640 * p ^ 3 + 2338476 * p ^
      2 + 160440 * p)) / (F7_C1 p),
    ((4437048 * p ^ 5 + 6866860 * p ^ 4 + 3858750 * p ^ 3 + 923405 * p ^ 2 + 79737 * p)) /
      (F7_C1 p),
    ((864360 * p ^ 4 + 1001560 * p ^ 3 + 371910 * p ^ 2 + 43610 * p)) / (F7_C1 p)
  ]

private def F7_segC_P4 (p : ℚ) : List ℚ :=
  [
    ((118590192 * p ^ 6 + 335602176 * p ^ 5 + 358632568 * p ^ 4 + 189089040 * p ^ 3 + 52420543 *
      p ^ 2 + 7317324 * p + 405397)) / (F7_C2 p),
    ((-9680832 * p ^ 5 - 27659520 * p ^ 4 - 25930800 * p ^ 3 - 10725120 * p ^ 2 - 2004408 * p -
      137520)) / (F7_C2 p),
    ((-1728720 * p ^ 4 - 3992520 * p ^ 3 - 2748900 * p ^ 2 - 695310 * p - 57930)) / (F7_C2 p)
  ]

private def F7_segC_Q4 (p : ℚ) : List ℚ :=
  [
    0,
    0,
    0,
    0,
    0,
    0,
    ((237180384 * p ^ 7 + 237180384 * p ^ 6 - 287466928 * p ^ 5 - 391266960 * p ^ 4 - 149492434
      * p ^ 3 - 23199834 * p ^ 2 - 1271032 * p)) / (F7_C2 p),
    ((33882912 * p ^ 6 + 64538880 * p ^ 5 + 46099200 * p ^ 4 + 14200200 * p ^ 3 + 1951278 * p ^
      2 + 102270 * p)) / (F7_C2 p),
    ((-24202080 * p ^ 5 - 55895280 * p ^ 4 - 38484600 * p ^ 3 - 9734340 * p ^ 2 - 811020 * p)) /
      (F7_C2 p)
  ]

private def F7_segC_P3 (p : ℚ) : List ℚ :=
  [
    ((16941456 * p ^ 6 + 16941456 * p ^ 5 - 20533352 * p ^ 4 - 27947640 * p ^ 3 - 10678031 * p ^
      2 - 1657131 * p - 90788)) / (F7_C3 p),
    ((-2420208 * p ^ 5 - 4609920 * p ^ 4 - 3292800 * p ^ 3 - 1014300 * p ^ 2 - 139377 * p -
      7305)) / (F7_C3 p),
    ((-345744 * p ^ 4 + 535080 * p ^ 3 + 749700 * p ^ 2 + 219030 * p + 17784)) / (F7_C3 p),
    ((76440 * p ^ 2 + 35280 * p + 3570)) / (F7_C3 p)
  ]

private def F7_segC_Q3 (p : ℚ) : List ℚ :=
  [
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    ((-4840416 * p ^ 5 + 4362960 * p ^ 3 + 1481760 * p ^ 2 + 124026 * p)) / (F7_C3 p),
    ((1070160 * p ^ 3 + 493920 * p ^ 2 + 49980 * p)) / (F7_C3 p)
  ]

private def F7_segC_P2 (p : ℚ) : List ℚ :=
  [
    ((115248 * p ^ 4 - 103880 * p ^ 2 - 35280 * p - 2953)) / (F7_C4 p),
    ((25480 * p ^ 2 + 11760 * p + 1190)) / (F7_C4 p),
    ((11760 * p ^ 2 + 11760 * p + 1980)) / (F7_C4 p),
    ((-1680 * p - 600)) / (F7_C4 p),
    ((-240)) / (F7_C4 p)
  ]

private def F7_segC_Q2 (p : ℚ) : List ℚ :=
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
    ((-3360 * p)) / (F7_C4 p)
  ]

private lemma F7_segC_eq6 (p : ℚ) :
    F7_segC_step6 p * linF7 (F7_segC_P6 p) (F7_segC_Q6 p) =
      PowerSeries.C (F7_cC6 p) * linF7 [] [1] := by
  have hraw := tauPrev_mul_denom 0 (F7_cC6 p) (uL := 1 + PowerSeries.C (-7 : ℚ) * PowerSeries.X)
    (G := sec2_F7_F1 (p + 1)) (D_next := 1) (N_next := sec2_F7_F1 (p + 1)) (by simp) (mul_one _)
  change F7_segC_step6 p * ((1 + PowerSeries.C (-7 : ℚ) * PowerSeries.X) * 1 -
    PowerSeries.X ^ (0 + 2) * sec2_F7_F1 (p + 1)) =
    PowerSeries.C (F7_cC6 p) * PowerSeries.X ^ 0 * 1 at hraw
  have hmul : motzkinPowSeries ℚ 7 * ((1 + PowerSeries.C (-7 : ℚ) * PowerSeries.X) * 1 -
      PowerSeries.X ^ (0 + 2) * sec2_F7_F1 (p + 1)) = linF7 (F7_segC_P6 p) (F7_segC_Q6 p) := by
    rw [mul_one, zero_add, sec2_F7_F1_def, mul_F7_base_d0, linF7_def, linF7_def]
    congr 1; congr 1
    rw [F7_P1_list_def]
    dsimp only [F7_segC_Q6]
    simp only [listSub_cons, listSub_nil_left, listShift_succ, listShift_zero, listNeg_nil]
    repeat' first | exact rfl | refine polyOfList_cons_eq ?_ ?_ |
      refine polyOfList_cons_zero_eq_nil ?_ ?_
    all_goals ring
  calc F7_segC_step6 p * linF7 (F7_segC_P6 p) (F7_segC_Q6 p)
      = motzkinPowSeries ℚ 7 * (F7_segC_step6 p *
          ((1 + PowerSeries.C (-7 : ℚ) * PowerSeries.X) * 1 -
            PowerSeries.X ^ (0 + 2) * sec2_F7_F1 (p + 1))) := by rw [← hmul]; ring
    _ = motzkinPowSeries ℚ 7 * (PowerSeries.C (F7_cC6 p) * PowerSeries.X ^ 0 * 1) := by rw [hraw]
    _ = PowerSeries.C (F7_cC6 p) * linF7 [] [1] := by
        rw [linF7_def, polyOfList_nil, polyOfList_cons, polyOfList_nil]
        simp only [map_one]; ring

private theorem F7_segC_denoms (p : ℚ) (hC1 : F7_C1 p ≠ 0) (hC2 : F7_C2 p ≠ 0) (hC3 : F7_C3 p ≠ 0)
    (hC4 : F7_C4 p ≠ 0) :
    ((1 + PowerSeries.C (F7_bC5 p) * PowerSeries.X) * linF7 (F7_segC_P6 p) (F7_segC_Q6 p) -
      PowerSeries.X ^ 2 * (PowerSeries.C (F7_cC6 p) * linF7 ([]) ([1])) =
      linF7 (F7_segC_P5 p) (F7_segC_Q5 p)) ∧
    ((1 + PowerSeries.C (F7_bC4 p) * PowerSeries.X) * linF7 (F7_segC_P5 p) (F7_segC_Q5 p) -
      PowerSeries.X ^ 2 * (PowerSeries.C (F7_cC5 p) * linF7 (F7_segC_P6 p) (F7_segC_Q6 p)) =
      linF7 (F7_segC_P4 p) (F7_segC_Q4 p)) ∧
    ((1 + PowerSeries.C (F7_bC3 p) * PowerSeries.X) * linF7 (F7_segC_P4 p) (F7_segC_Q4 p) -
      PowerSeries.X ^ 2 * (PowerSeries.C (F7_cC4 p) * linF7 (F7_segC_P5 p) (F7_segC_Q5 p)) =
      linF7 (F7_segC_P3 p) (F7_segC_Q3 p)) ∧
    ((1 + PowerSeries.C (F7_bC2 p) * PowerSeries.X) * linF7 (F7_segC_P3 p) (F7_segC_Q3 p) -
      PowerSeries.X ^ 2 * (PowerSeries.C (F7_cC3 p) * linF7 (F7_segC_P4 p) (F7_segC_Q4 p)) =
      linF7 (F7_segC_P2 p) (F7_segC_Q2 p)) ∧
    ((1 + PowerSeries.C (F7_bC1 p) * PowerSeries.X) * linF7 (F7_segC_P2 p) (F7_segC_Q2 p) -
      PowerSeries.X ^ 2 * (PowerSeries.C (F7_cC2 p) * linF7 (F7_segC_P3 p) (F7_segC_Q3 p)) =
      linF7 ([1]) ([])) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine linF7_step _ _ _ _ _ _ _ _ ?_ ?_
    · dsimp only [F7_bC5, F7_cC6, F7_segC_P6, F7_segC_P5]
      simp only [listStep_eq, listMulLin_eq, listSub_cons, listSub_nil_left, listAdd_cons,
        listAdd_nil_left, listScale_cons, listScale_nil, listShift_succ, listShift_zero,
        listNeg_nil]
      repeat' first | exact rfl | refine polyOfList_cons_eq ?_ ?_
      all_goals (field_simp [hC1]; simp only [F7_C1_def]; ring)
    · dsimp only [F7_bC5, F7_cC6, F7_segC_Q6, F7_segC_Q5]
      simp only [listStep_eq, listMulLin_eq, listSub_cons, listSub_nil_right, listAdd_cons,
        listAdd_nil_left, listScale_cons, listScale_nil, listShift_succ, listShift_zero]
      repeat' first | exact rfl | refine polyOfList_cons_eq ?_ ?_
      all_goals
        field_simp [hC1]
        try simp only [F7_C1_def]
        ring
  · refine linF7_step _ _ _ _ _ _ _ _ ?_ ?_
    · dsimp only [F7_bC4, F7_cC5, F7_segC_P5, F7_segC_P6, F7_segC_P4]
      simp only [listStep_eq, listMulLin_eq, listSub_cons, listSub_nil_left, listAdd_cons,
        listAdd_nil_left, listScale_cons, listScale_nil, listShift_succ, listShift_zero,
        listNeg_nil]
      repeat' first | exact rfl | refine polyOfList_cons_eq ?_ ?_
      all_goals (field_simp [hC1, hC2]; simp only [F7_C1_def, F7_C2_def]; ring)
    · dsimp only [F7_bC4, F7_cC5, F7_segC_Q5, F7_segC_Q6, F7_segC_Q4]
      simp only [listStep_eq, listMulLin_eq, listSub_cons, listSub_nil_left, listAdd_cons,
        listAdd_nil_left, listScale_cons, listScale_nil, listShift_succ, listShift_zero,
        listNeg_nil]
      repeat' first | exact rfl | refine polyOfList_cons_eq ?_ ?_
      all_goals
        field_simp [hC1, hC2]
        try simp only [F7_C1_def, F7_C2_def]
        ring
  · refine linF7_step _ _ _ _ _ _ _ _ ?_ ?_
    · dsimp only [F7_bC3, F7_cC4, F7_segC_P4, F7_segC_P5, F7_segC_P3]
      simp only [listStep_eq, listMulLin_eq, listSub_cons, listSub_nil_left, listAdd_cons,
        listAdd_nil_left, listScale_cons, listScale_nil, listShift_succ, listShift_zero,
        listNeg_nil]
      repeat' first | exact rfl | refine polyOfList_cons_eq ?_ ?_
      all_goals (field_simp [hC1, hC2, hC3]; simp only [F7_C2_def, F7_C3_def]; ring)
    · dsimp only [F7_bC3, F7_cC4, F7_segC_Q4, F7_segC_Q5, F7_segC_Q3]
      simp only [listStep_eq, listMulLin_eq, listSub_cons, listSub_nil_left, listAdd_cons,
        listAdd_nil_left, listScale_cons, listScale_nil, listShift_succ, listShift_zero,
        listNeg_nil]
      repeat' first | exact rfl | refine polyOfList_cons_eq ?_ ?_
      all_goals
        field_simp [hC1, hC2, hC3]
        try simp only [F7_C1_def, F7_C2_def, F7_C3_def]
        ring
  · refine linF7_step _ _ _ _ _ _ _ _ ?_ ?_
    · dsimp only [F7_bC2, F7_cC3, F7_segC_P3, F7_segC_P4, F7_segC_P2]
      simp only [listStep_eq, listMulLin_eq, listSub_cons, listSub_nil_left, listAdd_cons,
        listAdd_nil_left, listScale_cons, listScale_nil, listShift_succ, listShift_zero,
        listNeg_nil]
      repeat' first | exact rfl | refine polyOfList_cons_eq ?_ ?_
      all_goals (field_simp [hC2, hC3, hC4]; simp only [F7_C3_def, F7_C4_def]; ring)
    · dsimp only [F7_bC2, F7_cC3, F7_segC_Q3, F7_segC_Q4, F7_segC_Q2]
      simp only [listStep_eq, listMulLin_eq, listSub_cons, listSub_nil_left, listAdd_cons,
        listAdd_nil_left, listScale_cons, listScale_nil, listShift_succ, listShift_zero,
        listNeg_nil]
      repeat' first | exact rfl | refine polyOfList_cons_eq ?_ ?_
      all_goals
        field_simp [hC2, hC3, hC4]
        try simp only [F7_C2_def, F7_C3_def, F7_C4_def]
        ring
  · refine linF7_step _ _ _ _ _ _ _ _ ?_ ?_
    · dsimp only [F7_bC1, F7_cC2, F7_segC_P2, F7_segC_P3]
      simp only [listStep_eq, listMulLin_eq, listSub_cons, listSub_nil_left, listAdd_cons,
        listAdd_nil_left, listScale_cons, listScale_nil, listShift_succ, listShift_zero,
        listNeg_nil]
      repeat' first | exact rfl | refine polyOfList_cons_eq ?_ ?_ |
        refine polyOfList_cons_zero_eq_nil ?_ ?_
      all_goals (field_simp [hC3, hC4]; simp only [F7_C4_def]; ring)
    · dsimp only [F7_bC1, F7_cC2, F7_segC_Q2, F7_segC_Q3]
      simp only [listStep_eq, listMulLin_eq, listSub_cons, listSub_nil_left, listAdd_cons,
        listAdd_nil_left, listScale_cons, listScale_nil, listShift_succ, listShift_zero,
        listNeg_nil]
      repeat' first | exact rfl | refine polyOfList_cons_zero_eq_nil ?_ ?_
      all_goals
        field_simp [hC3, hC4]
        try simp only [F7_C3_def, F7_C4_def]
        ring

private lemma F7_segC_match (p : ℚ) (hp : p ≠ 0) (hC4 : F7_C4 p ≠ 0) :
    PowerSeries.C (F7_cC1 p) * linF7 (F7_segC_P2 p) (F7_segC_Q2 p) = sec2_F7_F14 p := by
  rw [linF7_scale, sec2_F7_F14_eq_linF7, linF7_def, linF7_def]
  congr 1
  · rw [F7_P14_list_def]
    dsimp only [F7_cC1, F7_segC_P2]
    simp only [listScale_cons, listScale_nil]
    repeat' first | exact rfl | refine polyOfList_cons_eq ?_ ?_
    all_goals (field_simp [hp, hC4]; ring)
  · congr 1
    dsimp only [F7_cC1, F7_segC_Q2]
    simp only [listScale_cons, listScale_nil, listShift_succ, listShift_zero]
    repeat' first | exact rfl | refine polyOfList_cons_eq ?_ ?_
    all_goals first | ring1 | field_simp [hp, hC4]

private theorem F7_segC_step1_eq {p : ℚ} (k : ℕ) (hp : p = (k : ℚ) + 1) :
    F7_segC_step1 p = sec2_F7_F14 p := by
  obtain ⟨hp0, _, _, _, _, _, _, _, _, _, _, hC4, hC3, hC2, hC1⟩ := F7_polys_ne_zero k hp
  obtain ⟨hD5, hD4, hD3, hD2, hD1⟩ := F7_segC_denoms p hC1 hC2 hC3 hC4
  have h6 := F7_segC_eq6 p
  have h5 : F7_segC_step5 p * linF7 (F7_segC_P5 p) (F7_segC_Q5 p) =
      PowerSeries.C (F7_cC5 p) * linF7 (F7_segC_P6 p) (F7_segC_Q6 p) := by
    have hr := tauPrev_mul_denom 0 (F7_cC5 p)
      (uL := 1 + PowerSeries.C (F7_bC5 p) * PowerSeries.X) (G := F7_segC_step6 p)
      (D_next := linF7 (F7_segC_P6 p) (F7_segC_Q6 p))
      (N_next := PowerSeries.C (F7_cC6 p) * linF7 [] [1]) (by simp) h6
    rw [zero_add, pow_zero, mul_one, hD5] at hr; exact hr
  have h4 : F7_segC_step4 p * linF7 (F7_segC_P4 p) (F7_segC_Q4 p) =
      PowerSeries.C (F7_cC4 p) * linF7 (F7_segC_P5 p) (F7_segC_Q5 p) := by
    have hr := tauPrev_mul_denom 0 (F7_cC4 p)
      (uL := 1 + PowerSeries.C (F7_bC4 p) * PowerSeries.X) (G := F7_segC_step5 p)
      (D_next := linF7 (F7_segC_P5 p) (F7_segC_Q5 p))
      (N_next := PowerSeries.C (F7_cC5 p) * linF7 (F7_segC_P6 p) (F7_segC_Q6 p)) (by simp) h5
    rw [zero_add, pow_zero, mul_one, hD4] at hr; exact hr
  have h3 : F7_segC_step3 p * linF7 (F7_segC_P3 p) (F7_segC_Q3 p) =
      PowerSeries.C (F7_cC3 p) * linF7 (F7_segC_P4 p) (F7_segC_Q4 p) := by
    have hr := tauPrev_mul_denom 0 (F7_cC3 p)
      (uL := 1 + PowerSeries.C (F7_bC3 p) * PowerSeries.X) (G := F7_segC_step4 p)
      (D_next := linF7 (F7_segC_P4 p) (F7_segC_Q4 p))
      (N_next := PowerSeries.C (F7_cC4 p) * linF7 (F7_segC_P5 p) (F7_segC_Q5 p)) (by simp) h4
    rw [zero_add, pow_zero, mul_one, hD3] at hr; exact hr
  have h2 : F7_segC_step2 p * linF7 (F7_segC_P2 p) (F7_segC_Q2 p) =
      PowerSeries.C (F7_cC2 p) * linF7 (F7_segC_P3 p) (F7_segC_Q3 p) := by
    have hr := tauPrev_mul_denom 0 (F7_cC2 p)
      (uL := 1 + PowerSeries.C (F7_bC2 p) * PowerSeries.X) (G := F7_segC_step3 p)
      (D_next := linF7 (F7_segC_P3 p) (F7_segC_Q3 p))
      (N_next := PowerSeries.C (F7_cC3 p) * linF7 (F7_segC_P4 p) (F7_segC_Q4 p)) (by simp) h3
    rw [zero_add, pow_zero, mul_one, hD2] at hr; exact hr
  have h1 : F7_segC_step1 p * linF7 [1] [] =
      PowerSeries.C (F7_cC1 p) * linF7 (F7_segC_P2 p) (F7_segC_Q2 p) := by
    have hr := tauPrev_mul_denom 0 (F7_cC1 p)
      (uL := 1 + PowerSeries.C (F7_bC1 p) * PowerSeries.X) (G := F7_segC_step2 p)
      (D_next := linF7 (F7_segC_P2 p) (F7_segC_Q2 p))
      (N_next := PowerSeries.C (F7_cC2 p) * linF7 (F7_segC_P3 p) (F7_segC_Q3 p)) (by simp) h2
    rw [zero_add, pow_zero, mul_one, hD1] at hr; exact hr
  rw [linF7_one_nil, mul_one, F7_segC_match p hp0 hC4] at h1
  exact h1

/-- Segment C Hankel determinant shift: for $p = k + 1$,
$H_{m+6}(F_{14}^{(p)}) = \frac{1}{537824 p^5} H_m(F_1^{(p+1)})$. -/
theorem sec2_F7_segC_hankel {p : ℚ} (k : ℕ) (hp : p = (k : ℚ) + 1) (m : ℕ) :
    hankelDet (m + 6) (sec2_F7_F14 p) =
      (1 / (537824 * p ^ 5)) * hankelDet m (sec2_F7_F1 (p + 1)) := by
  obtain ⟨hp0, _, _, _, _, _, _, _, _, _, _, hC4, hC3, hC2, hC1⟩ := F7_polys_ne_zero k hp
  rw [← F7_segC_step1_eq k hp]
  have h1 := hankelDet_tauPrev_d0 (m + 5) (F7_cC1 p) (F7_bC1 p) (F7_segC_step2 p)
  have h2 := hankelDet_tauPrev_d0 (m + 4) (F7_cC2 p) (F7_bC2 p) (F7_segC_step3 p)
  have h3 := hankelDet_tauPrev_d0 (m + 3) (F7_cC3 p) (F7_bC3 p) (F7_segC_step4 p)
  have h4 := hankelDet_tauPrev_d0 (m + 2) (F7_cC4 p) (F7_bC4 p) (F7_segC_step5 p)
  have h5 := hankelDet_tauPrev_d0 (m + 1) (F7_cC5 p) (F7_bC5 p) (F7_segC_step6 p)
  have h6 := hankelDet_tauPrev_d0 m (F7_cC6 p) (-7) (sec2_F7_F1 (p + 1))
  change hankelDet (m + 5 + 1) (F7_segC_step1 p) = _
  dsimp only [F7_segC_step1, F7_segC_step2, F7_segC_step3, F7_segC_step4, F7_segC_step5,
    F7_segC_step6] at h1 h2 h3 h4 h5 h6 ⊢
  rw [h1, h2, h3, h4, h5, h6]
  have hprod : F7_cC1 p * F7_cC2 p * F7_cC3 p * F7_cC4 p * F7_cC5 p * F7_cC6 p = 1 := by
    dsimp [F7_cC1, F7_cC2, F7_cC3, F7_cC4, F7_cC5, F7_cC6]
    field_simp [hp0, hC4, hC3, hC2, hC1]; ring
  have hconst :
      F7_cC1 p ^ 6 * F7_cC2 p ^ 5 * F7_cC3 p ^ 4 * F7_cC4 p ^ 3 * F7_cC5 p ^ 2 * F7_cC6 p =
        1 / (537824 * p ^ 5) := by
    dsimp [F7_cC1, F7_cC2, F7_cC3, F7_cC4, F7_cC5, F7_cC6]
    field_simp [hp0, hC4, hC3, hC2, hC1]; ring
  have hpow :
      F7_cC1 p ^ (m + 6) * (F7_cC2 p ^ (m + 5) * (F7_cC3 p ^ (m + 4) *
        (F7_cC4 p ^ (m + 3) * (F7_cC5 p ^ (m + 2) * F7_cC6 p ^ (m + 1))))) =
      (F7_cC1 p * F7_cC2 p * F7_cC3 p * F7_cC4 p * F7_cC5 p * F7_cC6 p) ^ m *
        (F7_cC1 p ^ 6 * F7_cC2 p ^ 5 * F7_cC3 p ^ 4 * F7_cC4 p ^ 3 * F7_cC5 p ^ 2 * F7_cC6 p) := by
    simp only [pow_add, pow_one, mul_pow]; ring
  calc F7_cC1 p ^ (m + 5 + 1) * (F7_cC2 p ^ (m + 4 + 1) * (F7_cC3 p ^ (m + 3 + 1) *
          (F7_cC4 p ^ (m + 2 + 1) * (F7_cC5 p ^ (m + 1 + 1) *
            (F7_cC6 p ^ (m + 1) * hankelDet m (sec2_F7_F1 (p + 1)))))))
      = F7_cC1 p ^ (m + 6) * (F7_cC2 p ^ (m + 5) * (F7_cC3 p ^ (m + 4) *
          (F7_cC4 p ^ (m + 3) * (F7_cC5 p ^ (m + 2) * F7_cC6 p ^ (m + 1))))) *
          hankelDet m (sec2_F7_F1 (p + 1)) := by ring
    _ = (1 / (537824 * p ^ 5)) * hankelDet m (sec2_F7_F1 (p + 1)) := by
        rw [hpow, hprod, one_pow, one_mul, hconst]

/-- Initial Hankel determinants $H_0, \dots, H_5$ of $F_{14}^{(p)}$ for $p = k + 1$. -/
theorem sec2_F7_segC_initial {p : ℚ} (k : ℕ) (hp : p = (k : ℚ) + 1) :
    hankelDet 0 (sec2_F7_F14 p) = 1 ∧
    hankelDet 1 (sec2_F7_F14 p) = -F7_C4 p / (3360 * p) ∧
    hankelDet 2 (sec2_F7_F14 p) = F7_C3 p / (141120 * p ^ 2) ∧
    hankelDet 3 (sec2_F7_F14 p) = F7_C2 p / (1975680 * p ^ 3) ∧
    hankelDet 4 (sec2_F7_F14 p) = F7_C1 p / (2304960 * p ^ 4) ∧
    hankelDet 5 (sec2_F7_F14 p) = 1 / (537824 * p ^ 5) := by
  obtain ⟨hp0, _, _, _, _, _, _, _, _, _, _, hC4, hC3, hC2, hC1⟩ := F7_polys_ne_zero k hp
  have heq := F7_segC_step1_eq k hp
  have hs1 : ∀ m, hankelDet (m + 1) (sec2_F7_F14 p) =
      F7_cC1 p ^ (m + 1) * hankelDet m (F7_segC_step2 p) := by
    intro m; rw [← heq]; exact hankelDet_tauPrev_d0 m (F7_cC1 p) (F7_bC1 p) (F7_segC_step2 p)
  have hs2 : ∀ m, hankelDet (m + 1) (F7_segC_step2 p) =
      F7_cC2 p ^ (m + 1) * hankelDet m (F7_segC_step3 p) :=
    fun m => hankelDet_tauPrev_d0 m (F7_cC2 p) (F7_bC2 p) (F7_segC_step3 p)
  have hs3 : ∀ m, hankelDet (m + 1) (F7_segC_step3 p) =
      F7_cC3 p ^ (m + 1) * hankelDet m (F7_segC_step4 p) :=
    fun m => hankelDet_tauPrev_d0 m (F7_cC3 p) (F7_bC3 p) (F7_segC_step4 p)
  have hs4 : ∀ m, hankelDet (m + 1) (F7_segC_step4 p) =
      F7_cC4 p ^ (m + 1) * hankelDet m (F7_segC_step5 p) :=
    fun m => hankelDet_tauPrev_d0 m (F7_cC4 p) (F7_bC4 p) (F7_segC_step5 p)
  have hs5 : ∀ m, hankelDet (m + 1) (F7_segC_step5 p) =
      F7_cC5 p ^ (m + 1) * hankelDet m (F7_segC_step6 p) :=
    fun m => hankelDet_tauPrev_d0 m (F7_cC5 p) (F7_bC5 p) (F7_segC_step6 p)
  refine ⟨hankelDet_zero _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs1 0, hankelDet_zero]; dsimp [F7_cC1]; ring
  · rw [hs1 1, hs2 0, hankelDet_zero]; dsimp [F7_cC1, F7_cC2]
    field_simp [hp0, hC4]; ring
  · rw [hs1 2, hs2 1, hs3 0, hankelDet_zero]; dsimp [F7_cC1, F7_cC2, F7_cC3]
    field_simp [hp0, hC4, hC3]; ring
  · rw [hs1 3, hs2 2, hs3 1, hs4 0, hankelDet_zero]; dsimp [F7_cC1, F7_cC2, F7_cC3, F7_cC4]
    field_simp [hp0, hC4, hC3, hC2]; ring
  · rw [hs1 4, hs2 3, hs3 2, hs4 1, hs5 0, hankelDet_zero]
    dsimp [F7_cC1, F7_cC2, F7_cC3, F7_cC4, F7_cC5]
    field_simp [hp0, hC4, hC3, hC2, hC1]; ring

end

end Papers.arxiv_2502_21050
