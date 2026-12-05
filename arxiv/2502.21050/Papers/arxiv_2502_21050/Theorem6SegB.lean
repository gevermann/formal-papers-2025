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
# Theorem 6 ($r = 7$), Segment B ($F_8^{(p)} \to \dots \to F_{14}^{(p)}$)

This module proves the six-step Sulanke–Xin backward chain (ending with a $d = 2$ step)
connecting `sec2_F7_F8 p` to `sec2_F7_F14 p`, yielding the Hankel shift identity
$H_{m+8}(F_8^{(p)}) = 537824 p^5 H_m(F_{14}^{(p)})$ and the eight initial Hankel determinants
$H_0, \dots, H_7$ of $F_8^{(p)}$ (including $H_6 = H_7 = 0$ and the repaired sign
$H_5 = -537824 p^5$).
-/

namespace Papers.arxiv_2502_21050

open PowerSeries

public section

private def F7_cB1 (p : ℚ) : ℚ :=
  -7 / 30 * (p * F7_B1 p)

private def F7_cB2 (p : ℚ) : ℚ :=
  5 * F7_B2 p / F7_B1 p ^ 2

private def F7_cB3 (p : ℚ) : ℚ :=
  12 * F7_B1 p * F7_B3 p / F7_B2 p ^ 2

private def F7_cB4 (p : ℚ) : ℚ :=
  -3 * F7_B2 p * F7_B4 p / F7_B3 p ^ 2

private def F7_cB5 (p : ℚ) : ℚ :=
  80 * F7_B3 p / F7_B4 p ^ 2

private def F7_cB6 (p : ℚ) : ℚ :=
  F7_B4 p / (3360 * p)

private def F7_bB1 (p : ℚ) : ℚ :=
  ((-61740 * p ^ 3 + 71540 * p ^ 2 - 26565 * p + 3115)) / (F7_B1 p)

private def F7_bB2 (p : ℚ) : ℚ :=
  ((14573785875264 * p ^ 9 - 61014653784000 * p ^ 8 + 106613570859600 * p ^ 7 - 103563299354480
    * p ^ 6 + 62126582651532 * p ^ 5 - 23981038801860 * p ^ 4 + 5974473684375 * p ^ 3 -
    928385134845 * p ^ 2 + 81790414629 * p - 3116993815)) / (F7_B1 p * F7_B2 p)

private def F7_bB3 (p : ℚ) : ℚ :=
  ((123005542028544 * p ^ 11 - 726318438644736 * p ^ 10 + 2096440260340608 * p ^ 9 -
    3553753544201280 * p ^ 8 + 3729569354290752 * p ^ 7 - 2513430453506448 * p ^ 6 +
    1113726962275704 * p ^ 5 - 326955231647100 * p ^ 4 + 62817990948279 * p ^ 3 - 7577714561991
    * p ^ 2 + 519820918113 * p - 15446590845)) / (F7_B2 p * F7_B3 p)

private def F7_bB4 (p : ℚ) : ℚ :=
  ((-278924131584 * p ^ 9 + 962952359040 * p ^ 8 - 758977228800 * p ^ 7 - 751165335200 * p ^ 6 +
    1429195749408 * p ^ 5 - 859481840280 * p ^ 4 + 261041659200 * p ^ 3 - 43179287550 * p ^ 2 +
    3708953451 * p - 129609385)) / (F7_B3 p * F7_B4 p)

private def F7_bB5 (p : ℚ) : ℚ :=
  ((-25480 * p ^ 2 + 11760 * p - 1190)) / (F7_B4 p)

private noncomputable def F7_uLB6 : ℚ⟦X⟧ :=
  1 + PowerSeries.C (-7 : ℚ) * PowerSeries.X + PowerSeries.C (14 : ℚ) * PowerSeries.X ^ 2 +
    PowerSeries.C (0 : ℚ) * PowerSeries.X ^ 3

private noncomputable def F7_segB_step6 (p : ℚ) : ℚ⟦X⟧ :=
  tauPrev 2 (F7_cB6 p) F7_uLB6 (sec2_F7_F14 p)

private noncomputable def F7_segB_step5 (p : ℚ) : ℚ⟦X⟧ :=
  tauPrev 0 (F7_cB5 p) (1 + PowerSeries.C (F7_bB5 p) * PowerSeries.X) (F7_segB_step6 p)

private noncomputable def F7_segB_step4 (p : ℚ) : ℚ⟦X⟧ :=
  tauPrev 0 (F7_cB4 p) (1 + PowerSeries.C (F7_bB4 p) * PowerSeries.X) (F7_segB_step5 p)

private noncomputable def F7_segB_step3 (p : ℚ) : ℚ⟦X⟧ :=
  tauPrev 0 (F7_cB3 p) (1 + PowerSeries.C (F7_bB3 p) * PowerSeries.X) (F7_segB_step4 p)

private noncomputable def F7_segB_step2 (p : ℚ) : ℚ⟦X⟧ :=
  tauPrev 0 (F7_cB2 p) (1 + PowerSeries.C (F7_bB2 p) * PowerSeries.X) (F7_segB_step3 p)

private noncomputable def F7_segB_step1 (p : ℚ) : ℚ⟦X⟧ :=
  tauPrev 0 (F7_cB1 p) (1 + PowerSeries.C (F7_bB1 p) * PowerSeries.X) (F7_segB_step2 p)

private def F7_segB_P6 (p : ℚ) : List ℚ :=
  [
    (p) / (p)
  ]

private def F7_segB_Q6 (p : ℚ) : List ℚ :=
  [
    0,
    0,
    0,
    0,
    ((115248 * p ^ 4 - 103880 * p ^ 2 + 35280 * p - 2953) / 3360) / (p),
    ((364 * p ^ 2 - 168 * p + 17) / 48) / (p),
    ((196 * p ^ 2 - 196 * p + 33) / 56) / (p),
    ((14 * p - 5) / 28) / (p),
    ((-1) / 14) / (p)
  ]

private def F7_segB_P5 (p : ℚ) : List ℚ :=
  [
    ((115248 * p ^ 5 - 103880 * p ^ 3 + 35280 * p ^ 2 - 2953 * p)) / (p * F7_B4 p),
    ((-25480 * p ^ 3 + 11760 * p ^ 2 - 1190 * p)) / (p * F7_B4 p)
  ]

private def F7_segB_Q5 (p : ℚ) : List ℚ :=
  [
    0,
    0,
    0,
    0,
    0,
    0,
    ((16941456 * p ^ 6 - 16941456 * p ^ 5 - 20533352 * p ^ 4 + 27947640 * p ^ 3 - 10678031 * p ^
      2 + 1657131 * p - 90788) / 42) / (p * F7_B4 p),
    ((806736 * p ^ 5 - 1536640 * p ^ 4 + 1097600 * p ^ 3 - 338100 * p ^ 2 + 46459 * p - 2435) /
      14) / (p * F7_B4 p),
    ((-57624 * p ^ 4 - 89180 * p ^ 3 + 124950 * p ^ 2 - 36505 * p + 2964) / 7) / (p * F7_B4 p),
    ((1820 * p ^ 2 - 840 * p + 85)) / (p * F7_B4 p)
  ]

private def F7_segB_P4 (p : ℚ) : List ℚ :=
  [
    ((16941456 * p ^ 7 - 16941456 * p ^ 6 - 20533352 * p ^ 5 + 27947640 * p ^ 4 - 10678031 * p ^
      3 + 1657131 * p ^ 2 - 90788 * p)) / (p * F7_B3 p),
    ((-2420208 * p ^ 6 + 4609920 * p ^ 5 - 3292800 * p ^ 4 + 1014300 * p ^ 3 - 139377 * p ^ 2 +
      7305 * p)) / (p * F7_B3 p),
    ((-1728720 * p ^ 5 + 3992520 * p ^ 4 - 2748900 * p ^ 3 + 695310 * p ^ 2 - 57930 * p)) / (p *
      F7_B3 p)
  ]

private def F7_segB_Q4 (p : ℚ) : List ℚ :=
  [
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    ((-118590192 * p ^ 6 + 335602176 * p ^ 5 - 358632568 * p ^ 4 + 189089040 * p ^ 3 - 52420543
      * p ^ 2 + 7317324 * p - 405397) / 14) / (p * F7_B3 p),
    ((-4840416 * p ^ 5 + 13829760 * p ^ 4 - 12965400 * p ^ 3 + 5362560 * p ^ 2 - 1002204 * p +
      68760) / 7) / (p * F7_B3 p),
    ((864360 * p ^ 4 - 1996260 * p ^ 3 + 1374450 * p ^ 2 - 347655 * p + 28965) / 7) / (p * F7_B3
      p)
  ]

private def F7_segB_P3 (p : ℚ) : List ℚ :=
  [
    ((118590192 * p ^ 7 - 335602176 * p ^ 6 + 358632568 * p ^ 5 - 189089040 * p ^ 4 + 52420543 *
      p ^ 3 - 7317324 * p ^ 2 + 405397 * p)) / (p * F7_B2 p),
    ((-9680832 * p ^ 6 + 27659520 * p ^ 5 - 25930800 * p ^ 4 + 10725120 * p ^ 3 - 2004408 * p ^
      2 + 137520 * p)) / (p * F7_B2 p),
    ((3803184 * p ^ 5 - 5885880 * p ^ 4 + 3307500 * p ^ 3 - 791490 * p ^ 2 + 68346 * p)) / (p *
      F7_B2 p),
    ((-740880 * p ^ 4 + 858480 * p ^ 3 - 318780 * p ^ 2 + 37380 * p)) / (p * F7_B2 p)
  ]

private def F7_segB_Q3 (p : ℚ) : List ℚ :=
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
    ((-4494672 * p ^ 4 + 6873720 * p ^ 3 - 3842580 * p ^ 2 + 925050 * p - 80898) / 7) / (p *
      F7_B2 p),
    ((52920 * p ^ 3 - 61320 * p ^ 2 + 22770 * p - 2670)) / (p * F7_B2 p)
  ]

private def F7_segB_P2 (p : ℚ) : List ℚ :=
  [
    ((749112 * p ^ 5 - 1145620 * p ^ 4 + 640430 * p ^ 3 - 154175 * p ^ 2 + 13483 * p)) / (p *
      F7_B1 p),
    ((61740 * p ^ 4 - 71540 * p ^ 3 + 26565 * p ^ 2 - 3115 * p)) / (p * F7_B1 p),
    ((5880 * p ^ 3 - 5040 * p ^ 2 + 870 * p)) / (p * F7_B1 p),
    ((420 * p ^ 2 - 150 * p)) / (p * F7_B1 p),
    (60 * p) / (p * F7_B1 p)
  ]

private def F7_segB_Q2 (p : ℚ) : List ℚ :=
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
    ((-30) / 7) / (p * F7_B1 p)
  ]

private lemma F7_uLB6_eq_poly : F7_uLB6 = polyOfList [1, -7, 14] := by
  dsimp [F7_uLB6]
  simp only [polyOfList_cons, polyOfList_nil, map_zero, map_one, zero_mul, add_zero, mul_zero]
  ring

private lemma F7_segB_eq6 (p : ℚ) (hp : p ≠ 0) :
    F7_segB_step6 p * linF7 (F7_segB_P6 p) (F7_segB_Q6 p) =
      PowerSeries.C (F7_cB6 p) * linF7 [] [0, 0, 1] := by
  have hu : PowerSeries.constantCoeff F7_uLB6 = 1 := by dsimp [F7_uLB6]; simp
  have hraw := tauPrev_mul_denom 2 (F7_cB6 p) (uL := F7_uLB6)
    (G := sec2_F7_F14 p) (D_next := 1) (N_next := sec2_F7_F14 p) hu (mul_one _)
  change F7_segB_step6 p * (F7_uLB6 * 1 - PowerSeries.X ^ (2 + 2) * sec2_F7_F14 p) =
    PowerSeries.C (F7_cB6 p) * PowerSeries.X ^ 2 * 1 at hraw
  have hmul : motzkinPowSeries ℚ 7 * (F7_uLB6 * 1 - PowerSeries.X ^ (2 + 2) * sec2_F7_F14 p) =
      linF7 (F7_segB_P6 p) (F7_segB_Q6 p) := by
    rw [mul_one, F7_uLB6_eq_poly, sec2_F7_F14_def, mul_F7_base_d2, linF7_def, linF7_def]
    congr 1
    · dsimp [F7_segB_P6]; refine polyOfList_cons_eq (by field_simp [hp]) rfl
    · congr 1
      rw [F7_P14_list_def]
      dsimp only [F7_segB_Q6]
      simp only [listSub_cons, listSub_nil_left, listShift_succ, listShift_zero, listNeg_cons,
        listNeg_nil]
      repeat' first | exact rfl | refine polyOfList_cons_eq ?_ ?_
      all_goals first | ring1 | (field_simp [hp]; ring)
  calc F7_segB_step6 p * linF7 (F7_segB_P6 p) (F7_segB_Q6 p)
      = motzkinPowSeries ℚ 7 * (F7_segB_step6 p *
          (F7_uLB6 * 1 - PowerSeries.X ^ (2 + 2) * sec2_F7_F14 p)) := by rw [← hmul]; ring
    _ = motzkinPowSeries ℚ 7 * (PowerSeries.C (F7_cB6 p) * PowerSeries.X ^ 2 * 1) := by rw [hraw]
    _ = PowerSeries.C (F7_cB6 p) * linF7 [] [0, 0, 1] := by
        rw [linF7_def, polyOfList_nil, polyOfList_cons, polyOfList_cons, polyOfList_cons,
          polyOfList_nil]
        simp only [map_zero, map_one]; ring

private theorem F7_segB_denoms (p : ℚ) (hp : p ≠ 0) (hB1 : F7_B1 p ≠ 0) (hB2 : F7_B2 p ≠ 0)
    (hB3 : F7_B3 p ≠ 0) (hB4 : F7_B4 p ≠ 0) :
    ((1 + PowerSeries.C (F7_bB5 p) * PowerSeries.X) * linF7 (F7_segB_P6 p) (F7_segB_Q6 p) -
      PowerSeries.X ^ 2 * (PowerSeries.C (F7_cB6 p) * linF7 ([]) ([0, 0, 1])) =
      linF7 (F7_segB_P5 p) (F7_segB_Q5 p)) ∧
    ((1 + PowerSeries.C (F7_bB4 p) * PowerSeries.X) * linF7 (F7_segB_P5 p) (F7_segB_Q5 p) -
      PowerSeries.X ^ 2 * (PowerSeries.C (F7_cB5 p) * linF7 (F7_segB_P6 p) (F7_segB_Q6 p)) =
      linF7 (F7_segB_P4 p) (F7_segB_Q4 p)) ∧
    ((1 + PowerSeries.C (F7_bB3 p) * PowerSeries.X) * linF7 (F7_segB_P4 p) (F7_segB_Q4 p) -
      PowerSeries.X ^ 2 * (PowerSeries.C (F7_cB4 p) * linF7 (F7_segB_P5 p) (F7_segB_Q5 p)) =
      linF7 (F7_segB_P3 p) (F7_segB_Q3 p)) ∧
    ((1 + PowerSeries.C (F7_bB2 p) * PowerSeries.X) * linF7 (F7_segB_P3 p) (F7_segB_Q3 p) -
      PowerSeries.X ^ 2 * (PowerSeries.C (F7_cB3 p) * linF7 (F7_segB_P4 p) (F7_segB_Q4 p)) =
      linF7 (F7_segB_P2 p) (F7_segB_Q2 p)) ∧
    ((1 + PowerSeries.C (F7_bB1 p) * PowerSeries.X) * linF7 (F7_segB_P2 p) (F7_segB_Q2 p) -
      PowerSeries.X ^ 2 * (PowerSeries.C (F7_cB2 p) * linF7 (F7_segB_P3 p) (F7_segB_Q3 p)) =
      linF7 ([1]) ([])) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine linF7_step _ _ _ _ _ _ _ _ ?_ ?_
    · dsimp only [F7_bB5, F7_cB6, F7_segB_P6, F7_segB_P5]
      simp only [listStep_eq, listMulLin_eq, listSub_cons, listSub_nil_left, listAdd_cons,
        listAdd_nil_left, listScale_cons, listScale_nil, listShift_succ, listShift_zero,
        listNeg_nil]
      repeat' first | exact rfl | refine polyOfList_cons_eq ?_ ?_
      all_goals (field_simp [hp, hB4]; simp only [F7_B4_def]; ring)
    · dsimp only [F7_bB5, F7_cB6, F7_segB_Q6, F7_segB_Q5]
      simp only [listStep_eq, listMulLin_eq, listSub_cons, listSub_nil_right, listAdd_cons,
        listAdd_nil_left, listScale_cons, listScale_nil, listShift_succ, listShift_zero]
      repeat' first | exact rfl | refine polyOfList_cons_eq ?_ ?_
      all_goals
        field_simp [hp, hB4]
        try simp only [F7_B4_def]
        ring
  · refine linF7_step _ _ _ _ _ _ _ _ ?_ ?_
    · dsimp only [F7_bB4, F7_cB5, F7_segB_P5, F7_segB_P6, F7_segB_P4]
      simp only [listStep_eq, listMulLin_eq, listSub_cons, listSub_nil_left, listAdd_cons,
        listAdd_nil_left, listScale_cons, listScale_nil, listShift_succ, listShift_zero,
        listNeg_nil]
      repeat' first | exact rfl | refine polyOfList_cons_eq ?_ ?_
      all_goals (field_simp [hp, hB3, hB4]; simp only [F7_B3_def, F7_B4_def]; ring)
    · dsimp only [F7_bB4, F7_cB5, F7_segB_Q5, F7_segB_Q6, F7_segB_Q4]
      simp only [listStep_eq, listMulLin_eq, listSub_cons, listSub_nil_left, listAdd_cons,
        listAdd_nil_left, listScale_cons, listScale_nil, listShift_succ, listShift_zero,
        listNeg_nil]
      repeat' first | exact rfl | refine polyOfList_cons_eq ?_ ?_
      all_goals
        field_simp [hp, hB3, hB4]
        try simp only [F7_B3_def, F7_B4_def]
        ring
  · refine linF7_step _ _ _ _ _ _ _ _ ?_ ?_
    · dsimp only [F7_bB3, F7_cB4, F7_segB_P4, F7_segB_P5, F7_segB_P3]
      simp only [listStep_eq, listMulLin_eq, listSub_cons, listSub_nil_left, listAdd_cons,
        listAdd_nil_left, listScale_cons, listScale_nil, listShift_succ, listShift_zero,
        listNeg_nil]
      repeat' first | exact rfl | refine polyOfList_cons_eq ?_ ?_
      all_goals (field_simp [hp, hB2, hB3, hB4]; simp only [F7_B2_def, F7_B3_def]; ring)
    · dsimp only [F7_bB3, F7_cB4, F7_segB_Q4, F7_segB_Q5, F7_segB_Q3]
      simp only [listStep_eq, listMulLin_eq, listSub_cons, listSub_nil_left, listAdd_cons,
        listAdd_nil_left, listScale_cons, listScale_nil, listShift_succ, listShift_zero,
        listNeg_nil]
      repeat' first | exact rfl | refine polyOfList_cons_eq ?_ ?_
      all_goals
        field_simp [hp, hB2, hB3, hB4]
        try simp only [F7_B2_def, F7_B3_def, F7_B4_def]
        ring
  · refine linF7_step _ _ _ _ _ _ _ _ ?_ ?_
    · dsimp only [F7_bB2, F7_cB3, F7_segB_P3, F7_segB_P4, F7_segB_P2]
      simp only [listStep_eq, listMulLin_eq, listSub_cons, listSub_nil_left, listAdd_cons,
        listAdd_nil_left, listScale_cons, listScale_nil, listShift_succ, listShift_zero,
        listNeg_nil]
      repeat' first | exact rfl | refine polyOfList_cons_eq ?_ ?_
      all_goals (field_simp [hp, hB1, hB2, hB3]; simp only [F7_B1_def, F7_B2_def]; ring)
    · dsimp only [F7_bB2, F7_cB3, F7_segB_Q3, F7_segB_Q4, F7_segB_Q2]
      simp only [listStep_eq, listMulLin_eq, listSub_cons, listSub_nil_left, listAdd_cons,
        listAdd_nil_left, listScale_cons, listScale_nil, listShift_succ, listShift_zero,
        listNeg_nil]
      repeat' first | exact rfl | refine polyOfList_cons_eq ?_ ?_
      all_goals
        field_simp [hp, hB1, hB2, hB3]
        try simp only [F7_B1_def, F7_B2_def, F7_B3_def]
        ring
  · refine linF7_step _ _ _ _ _ _ _ _ ?_ ?_
    · dsimp only [F7_bB1, F7_cB2, F7_segB_P2, F7_segB_P3]
      simp only [listStep_eq, listMulLin_eq, listSub_cons, listSub_nil_left, listAdd_cons,
        listAdd_nil_left, listScale_cons, listScale_nil, listShift_succ, listShift_zero,
        listNeg_nil]
      repeat' first | exact rfl | refine polyOfList_cons_eq ?_ ?_ |
        refine polyOfList_cons_zero_eq_nil ?_ ?_
      all_goals (field_simp [hp, hB1, hB2]; simp only [F7_B1_def]; ring)
    · dsimp only [F7_bB1, F7_cB2, F7_segB_Q2, F7_segB_Q3]
      simp only [listStep_eq, listMulLin_eq, listSub_cons, listSub_nil_left, listAdd_cons,
        listAdd_nil_left, listScale_cons, listScale_nil, listShift_succ, listShift_zero,
        listNeg_nil]
      repeat' first | exact rfl | refine polyOfList_cons_zero_eq_nil ?_ ?_
      all_goals
        field_simp [hp, hB1, hB2]
        try simp only [F7_B1_def, F7_B2_def]
        ring

private lemma F7_segB_match (p : ℚ) (hp : p ≠ 0) (hB1 : F7_B1 p ≠ 0) :
    PowerSeries.C (F7_cB1 p) * linF7 (F7_segB_P2 p) (F7_segB_Q2 p) = sec2_F7_F8 p := by
  rw [linF7_scale, sec2_F7_F8_eq_linF7, linF7_def, linF7_def]
  congr 1
  · rw [F7_P8_list_def]
    dsimp only [F7_cB1, F7_segB_P2]
    simp only [listScale_cons, listScale_nil]
    repeat' first | exact rfl | refine polyOfList_cons_eq ?_ ?_
    all_goals (field_simp [hp, hB1]; ring)
  · congr 1
    dsimp only [F7_cB1, F7_segB_Q2]
    simp only [listScale_cons, listScale_nil, listShift_succ, listShift_zero]
    repeat' first | exact rfl | refine polyOfList_cons_eq ?_ ?_
    all_goals first | ring1 | field_simp [hp, hB1]

private theorem F7_segB_step1_eq {p : ℚ} (k : ℕ) (hp : p = (k : ℚ) + 1) :
    F7_segB_step1 p = sec2_F7_F8 p := by
  obtain ⟨hp0, _, _, _, _, _, _, hB1, hB2, hB3, hB4, _, _, _, _⟩ := F7_polys_ne_zero k hp
  obtain ⟨hD5, hD4, hD3, hD2, hD1⟩ := F7_segB_denoms p hp0 hB1 hB2 hB3 hB4
  have h6 := F7_segB_eq6 p hp0
  have h5 : F7_segB_step5 p * linF7 (F7_segB_P5 p) (F7_segB_Q5 p) =
      PowerSeries.C (F7_cB5 p) * linF7 (F7_segB_P6 p) (F7_segB_Q6 p) := by
    have hr := tauPrev_mul_denom 0 (F7_cB5 p)
      (uL := 1 + PowerSeries.C (F7_bB5 p) * PowerSeries.X) (G := F7_segB_step6 p)
      (D_next := linF7 (F7_segB_P6 p) (F7_segB_Q6 p))
      (N_next := PowerSeries.C (F7_cB6 p) * linF7 [] [0, 0, 1]) (by simp) h6
    rw [zero_add, pow_zero, mul_one, hD5] at hr; exact hr
  have h4 : F7_segB_step4 p * linF7 (F7_segB_P4 p) (F7_segB_Q4 p) =
      PowerSeries.C (F7_cB4 p) * linF7 (F7_segB_P5 p) (F7_segB_Q5 p) := by
    have hr := tauPrev_mul_denom 0 (F7_cB4 p)
      (uL := 1 + PowerSeries.C (F7_bB4 p) * PowerSeries.X) (G := F7_segB_step5 p)
      (D_next := linF7 (F7_segB_P5 p) (F7_segB_Q5 p))
      (N_next := PowerSeries.C (F7_cB5 p) * linF7 (F7_segB_P6 p) (F7_segB_Q6 p)) (by simp) h5
    rw [zero_add, pow_zero, mul_one, hD4] at hr; exact hr
  have h3 : F7_segB_step3 p * linF7 (F7_segB_P3 p) (F7_segB_Q3 p) =
      PowerSeries.C (F7_cB3 p) * linF7 (F7_segB_P4 p) (F7_segB_Q4 p) := by
    have hr := tauPrev_mul_denom 0 (F7_cB3 p)
      (uL := 1 + PowerSeries.C (F7_bB3 p) * PowerSeries.X) (G := F7_segB_step4 p)
      (D_next := linF7 (F7_segB_P4 p) (F7_segB_Q4 p))
      (N_next := PowerSeries.C (F7_cB4 p) * linF7 (F7_segB_P5 p) (F7_segB_Q5 p)) (by simp) h4
    rw [zero_add, pow_zero, mul_one, hD3] at hr; exact hr
  have h2 : F7_segB_step2 p * linF7 (F7_segB_P2 p) (F7_segB_Q2 p) =
      PowerSeries.C (F7_cB2 p) * linF7 (F7_segB_P3 p) (F7_segB_Q3 p) := by
    have hr := tauPrev_mul_denom 0 (F7_cB2 p)
      (uL := 1 + PowerSeries.C (F7_bB2 p) * PowerSeries.X) (G := F7_segB_step3 p)
      (D_next := linF7 (F7_segB_P3 p) (F7_segB_Q3 p))
      (N_next := PowerSeries.C (F7_cB3 p) * linF7 (F7_segB_P4 p) (F7_segB_Q4 p)) (by simp) h3
    rw [zero_add, pow_zero, mul_one, hD2] at hr; exact hr
  have h1 : F7_segB_step1 p * linF7 [1] [] =
      PowerSeries.C (F7_cB1 p) * linF7 (F7_segB_P2 p) (F7_segB_Q2 p) := by
    have hr := tauPrev_mul_denom 0 (F7_cB1 p)
      (uL := 1 + PowerSeries.C (F7_bB1 p) * PowerSeries.X) (G := F7_segB_step2 p)
      (D_next := linF7 (F7_segB_P2 p) (F7_segB_Q2 p))
      (N_next := PowerSeries.C (F7_cB2 p) * linF7 (F7_segB_P3 p) (F7_segB_Q3 p)) (by simp) h2
    rw [zero_add, pow_zero, mul_one, hD1] at hr; exact hr
  rw [linF7_one_nil, mul_one, F7_segB_match p hp0 hB1] at h1
  exact h1

/-- Segment B Hankel determinant shift: for $p = k + 1$,
$H_{m+8}(F_8^{(p)}) = 537824 p^5 H_m(F_{14}^{(p)})$. -/
theorem sec2_F7_segB_hankel {p : ℚ} (k : ℕ) (hp : p = (k : ℚ) + 1) (m : ℕ) :
    hankelDet (m + 8) (sec2_F7_F8 p) = 537824 * p ^ 5 * hankelDet m (sec2_F7_F14 p) := by
  obtain ⟨hp0, _, _, _, _, _, _, hB1, hB2, hB3, hB4, _, _, _, _⟩ := F7_polys_ne_zero k hp
  rw [← F7_segB_step1_eq k hp]
  have h1 := hankelDet_tauPrev_d0 (m + 7) (F7_cB1 p) (F7_bB1 p) (F7_segB_step2 p)
  have h2 := hankelDet_tauPrev_d0 (m + 6) (F7_cB2 p) (F7_bB2 p) (F7_segB_step3 p)
  have h3 := hankelDet_tauPrev_d0 (m + 5) (F7_cB3 p) (F7_bB3 p) (F7_segB_step4 p)
  have h4 := hankelDet_tauPrev_d0 (m + 4) (F7_cB4 p) (F7_bB4 p) (F7_segB_step5 p)
  have h5 := hankelDet_tauPrev_d0 (m + 3) (F7_cB5 p) (F7_bB5 p) (F7_segB_step6 p)
  have h6 := hankelDet_tauPrev_d2 m (F7_cB6 p) (-7) 14 0 (sec2_F7_F14 p)
  change hankelDet (m + 7 + 1) (F7_segB_step1 p) = _
  dsimp only [F7_segB_step1, F7_segB_step2, F7_segB_step3, F7_segB_step4, F7_segB_step5,
    F7_segB_step6, F7_uLB6] at h1 h2 h3 h4 h5 h6 ⊢
  rw [h1, h2, h3, h4, h5, h6]
  have hprod : F7_cB1 p * F7_cB2 p * F7_cB3 p * F7_cB4 p * F7_cB5 p * F7_cB6 p = 1 := by
    dsimp [F7_cB1, F7_cB2, F7_cB3, F7_cB4, F7_cB5, F7_cB6]
    field_simp [hp0, hB1, hB2, hB3, hB4]; ring
  have hconst :
      -(F7_cB1 p ^ 8 * F7_cB2 p ^ 7 * F7_cB3 p ^ 6 * F7_cB4 p ^ 5 * F7_cB5 p ^ 4 *
        F7_cB6 p ^ 3) = 537824 * p ^ 5 := by
    dsimp [F7_cB1, F7_cB2, F7_cB3, F7_cB4, F7_cB5, F7_cB6]
    field_simp [hp0, hB1, hB2, hB3, hB4]; ring
  have hpow :
      F7_cB1 p ^ (m + 8) * (F7_cB2 p ^ (m + 7) * (F7_cB3 p ^ (m + 6) *
        (F7_cB4 p ^ (m + 5) * (F7_cB5 p ^ (m + 4) * (-F7_cB6 p ^ (m + 3)))))) =
      (F7_cB1 p * F7_cB2 p * F7_cB3 p * F7_cB4 p * F7_cB5 p * F7_cB6 p) ^ m *
        (-(F7_cB1 p ^ 8 * F7_cB2 p ^ 7 * F7_cB3 p ^ 6 * F7_cB4 p ^ 5 * F7_cB5 p ^ 4 *
          F7_cB6 p ^ 3)) := by
    simp only [pow_add, mul_pow]; ring
  calc F7_cB1 p ^ (m + 7 + 1) * (F7_cB2 p ^ (m + 6 + 1) * (F7_cB3 p ^ (m + 5 + 1) *
          (F7_cB4 p ^ (m + 4 + 1) * (F7_cB5 p ^ (m + 3 + 1) *
            (-F7_cB6 p ^ (m + 3) * hankelDet m (sec2_F7_F14 p))))))
      = F7_cB1 p ^ (m + 8) * (F7_cB2 p ^ (m + 7) * (F7_cB3 p ^ (m + 6) *
          (F7_cB4 p ^ (m + 5) * (F7_cB5 p ^ (m + 4) * (-F7_cB6 p ^ (m + 3)))))) *
          hankelDet m (sec2_F7_F14 p) := by ring
    _ = 537824 * p ^ 5 * hankelDet m (sec2_F7_F14 p) := by
        rw [hpow, hprod, one_pow, one_mul, hconst]

/-- Initial Hankel determinants $H_0, \dots, H_7$ of $F_8^{(p)}$ for $p = k + 1$. -/
theorem sec2_F7_segB_initial {p : ℚ} (k : ℕ) (hp : p = (k : ℚ) + 1) :
    hankelDet 0 (sec2_F7_F8 p) = 1 ∧
    hankelDet 1 (sec2_F7_F8 p) = -7 / 30 * p * F7_B1 p ∧
    hankelDet 2 (sec2_F7_F8 p) = 49 / 180 * p ^ 2 * F7_B2 p ∧
    hankelDet 3 (sec2_F7_F8 p) = -343 / 90 * p ^ 3 * F7_B3 p ∧
    hankelDet 4 (sec2_F7_F8 p) = -2401 / 15 * p ^ 4 * F7_B4 p ∧
    hankelDet 5 (sec2_F7_F8 p) = -537824 * p ^ 5 ∧
    hankelDet 6 (sec2_F7_F8 p) = 0 ∧
    hankelDet 7 (sec2_F7_F8 p) = 0 := by
  obtain ⟨hp0, _, _, _, _, _, _, hB1, hB2, hB3, hB4, _, _, _, _⟩ := F7_polys_ne_zero k hp
  have heq := F7_segB_step1_eq k hp
  have hs1 : ∀ m, hankelDet (m + 1) (sec2_F7_F8 p) =
      F7_cB1 p ^ (m + 1) * hankelDet m (F7_segB_step2 p) := by
    intro m; rw [← heq]; exact hankelDet_tauPrev_d0 m (F7_cB1 p) (F7_bB1 p) (F7_segB_step2 p)
  have hs2 : ∀ m, hankelDet (m + 1) (F7_segB_step2 p) =
      F7_cB2 p ^ (m + 1) * hankelDet m (F7_segB_step3 p) :=
    fun m => hankelDet_tauPrev_d0 m (F7_cB2 p) (F7_bB2 p) (F7_segB_step3 p)
  have hs3 : ∀ m, hankelDet (m + 1) (F7_segB_step3 p) =
      F7_cB3 p ^ (m + 1) * hankelDet m (F7_segB_step4 p) :=
    fun m => hankelDet_tauPrev_d0 m (F7_cB3 p) (F7_bB3 p) (F7_segB_step4 p)
  have hs4 : ∀ m, hankelDet (m + 1) (F7_segB_step4 p) =
      F7_cB4 p ^ (m + 1) * hankelDet m (F7_segB_step5 p) :=
    fun m => hankelDet_tauPrev_d0 m (F7_cB4 p) (F7_bB4 p) (F7_segB_step5 p)
  have hs5 : ∀ m, hankelDet (m + 1) (F7_segB_step5 p) =
      F7_cB5 p ^ (m + 1) * hankelDet m (F7_segB_step6 p) :=
    fun m => hankelDet_tauPrev_d0 m (F7_cB5 p) (F7_bB5 p) (F7_segB_step6 p)
  refine ⟨hankelDet_zero _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs1 0, hankelDet_zero]; dsimp [F7_cB1]; ring
  · rw [hs1 1, hs2 0, hankelDet_zero]; dsimp [F7_cB1, F7_cB2]
    field_simp [hp0, hB1]; ring
  · rw [hs1 2, hs2 1, hs3 0, hankelDet_zero]; dsimp [F7_cB1, F7_cB2, F7_cB3]
    field_simp [hp0, hB1, hB2]; ring
  · rw [hs1 3, hs2 2, hs3 1, hs4 0, hankelDet_zero]; dsimp [F7_cB1, F7_cB2, F7_cB3, F7_cB4]
    field_simp [hp0, hB1, hB2, hB3]; ring
  · rw [hs1 4, hs2 3, hs3 2, hs4 1, hs5 0, hankelDet_zero]
    dsimp [F7_cB1, F7_cB2, F7_cB3, F7_cB4, F7_cB5]
    field_simp [hp0, hB1, hB2, hB3, hB4]; ring
  · rw [hs1 5, hs2 4, hs3 3, hs4 2, hs5 1]
    dsimp only [F7_segB_step6]
    rw [hankelDet_tauPrev_d2_eq_zero (n := 1) (by decide) (by decide)]
    ring
  · rw [hs1 6, hs2 5, hs3 4, hs4 3, hs5 2]
    dsimp only [F7_segB_step6]
    rw [hankelDet_tauPrev_d2_eq_zero (n := 2) (by decide) (by decide)]
    ring

end

end Papers.arxiv_2502_21050
