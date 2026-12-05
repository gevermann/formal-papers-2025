module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Gonçalves, João Paulo Ferreira,
   "On a Sharp Fourier Extension Inequality on the Circle with Lacunary Spectrum",
   arXiv:2510.20934, https://arxiv.org/abs/2510.20934v1, DOI: https://doi.org/10.1112/mtk.70139.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20934.QuadratureTail

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Papers.arxiv_2510_20934.QuadCertCheck
import Papers.arxiv_2510_20934.QuadCertNodesA
import Papers.arxiv_2510_20934.QuadCertNodesB
import Papers.arxiv_2510_20934.QuadCertNodesC
import Papers.arxiv_2510_20934.QuadCertNodesD
import Papers.arxiv_2510_20934.QuadCertNodesE
import Papers.arxiv_2510_20934.QuadCertNodesF
import Papers.arxiv_2510_20934.QuadCertNodesG
import Papers.arxiv_2510_20934.QuadCertNodesH
import Papers.arxiv_2510_20934.QuadCertNodesI
import Papers.arxiv_2510_20934.QuadCertNodesJ
import Papers.arxiv_2510_20934.QuadCertNodesK

/-!
# Certified Quadrature Bounds for Small-Order Sextic Bessel Integrals

Assembles the certified `LightNode` segments `QuadCertNodesA..K` to establish the `R = 576`
lower bound on `besselSexticDiag 0 0 0`, the `R = 576` tight `sexticF` inequalities, and all
`R = 102` 1D, 2D, and 3D `sexticF` and `besselSexticDiag` bounds up to order `64` under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_20934.besselSexticDiag_zero_gt`,
  `Papers.arxiv_2510_20934.besselSexticDiag_zero_lt`,
  `Papers.arxiv_2510_20934.besselSexticDiag_one_lt`.
- `Papers.arxiv_2510_20934.sexticF_4_4_1_gt_132`,
  `Papers.arxiv_2510_20934.sexticF_1_1_4_gt_173`,
  `Papers.arxiv_2510_20934.sexticF_1_1_0_gt_794`,
  `Papers.arxiv_2510_20934.sexticF_3_3_0_gt_108`,
  `Papers.arxiv_2510_20934.sexticF_1_1_1_gt_32`,
  `Papers.arxiv_2510_20934.sexticF_2_2_1_gt_10`,
  `Papers.arxiv_2510_20934.sexticF_4_2_0_gt_18`,
  `Papers.arxiv_2510_20934.sexticF_4_3_1_gt_18`.
- `Papers.arxiv_2510_20934.sexticF_self_zero_gt_108_of_le_47`,
  `Papers.arxiv_2510_20934.sexticF_self_gt_32_of_le_64`,
  `Papers.arxiv_2510_20934.sexticF_2d_le_35_gt_10`,
  `Papers.arxiv_2510_20934.sexticF_2d_le_35_lac_gt_132`,
  `Papers.arxiv_2510_20934.sexticF_3d_le_35_gt_18`,
  `Papers.arxiv_2510_20934.sexticF_3d_le_35_lac_gt_21`.

## Source correspondence

Certifies the finite small-order inequalities in `\label{BoundsforF}` and Section 3 of
`SFE.tex` (`arXiv:2510.20934v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_20934

/-! ### 1. Combined 101-node and 575-node lists -/

private def lightNodes101 : List LightNode :=
  nodesA ++ (nodesB ++ (nodesC ++ (nodesD ++ (nodesE ++ nodesF))))

private lemma length_lightNodes101 : lightNodes101.length = 101 := by
  dsimp only [lightNodes101]
  rw [List.length_append, List.length_append, List.length_append, List.length_append,
    List.length_append, length_nodesA, length_nodesB, length_nodesC, length_nodesD,
    length_nodesE, length_nodesF]

private lemma valid_lightNodes101 : AllLightNodesValid 1 lightNodes101 := by
  have hEF : AllLightNodesValid 72 (nodesE ++ nodesF) := by
    refine AllLightNodesValid.append valid_nodesE ?_; rw [length_nodesE]; exact valid_nodesF
  have hDEF : AllLightNodesValid 56 (nodesD ++ (nodesE ++ nodesF)) := by
    refine AllLightNodesValid.append valid_nodesD ?_; rw [length_nodesD]; exact hEF
  have hCDEF : AllLightNodesValid 40 (nodesC ++ (nodesD ++ (nodesE ++ nodesF))) := by
    refine AllLightNodesValid.append valid_nodesC ?_; rw [length_nodesC]; exact hDEF
  have hBCDEF :
      AllLightNodesValid 23 (nodesB ++ (nodesC ++ (nodesD ++ (nodesE ++ nodesF)))) := by
    refine AllLightNodesValid.append valid_nodesB ?_; rw [length_nodesB]; exact hCDEF
  dsimp only [lightNodes101]
  refine AllLightNodesValid.append valid_nodesA ?_; rw [length_nodesA]; exact hBCDEF

private def tailGH : List LightNode := nodesG ++ nodesH
private def tailIJ : List LightNode := nodesI ++ nodesJ

private lemma length_tailGH : tailGH.length = 190 := by
  dsimp only [tailGH]; rw [List.length_append, length_nodesG, length_nodesH]

private lemma length_tailIJ : tailIJ.length = 190 := by
  dsimp only [tailIJ]; rw [List.length_append, length_nodesI, length_nodesJ]

private def lightNodes575 : List LightNode :=
  lightNodes101 ++ (tailGH ++ (tailIJ ++ nodesK))

private lemma length_lightNodes575 : lightNodes575.length = 575 := by
  dsimp only [lightNodes575]
  rw [List.length_append, List.length_append, List.length_append, length_lightNodes101,
    length_tailGH, length_tailIJ, length_nodesK]

private lemma valid_lightNodes575 : AllLightNodesValid 1 lightNodes575 := by
  have hGH : AllLightNodesValid 102 tailGH := by
    dsimp only [tailGH]
    refine AllLightNodesValid.append valid_nodesG ?_; rw [length_nodesG]; exact valid_nodesH
  have hIJ : AllLightNodesValid 292 tailIJ := by
    dsimp only [tailIJ]
    refine AllLightNodesValid.append valid_nodesI ?_; rw [length_nodesI]; exact valid_nodesJ
  have hIJK : AllLightNodesValid 292 (tailIJ ++ nodesK) := by
    refine AllLightNodesValid.append hIJ ?_; rw [length_tailIJ]; exact valid_nodesK
  have hGHIJK : AllLightNodesValid 102 (tailGH ++ (tailIJ ++ nodesK)) := by
    refine AllLightNodesValid.append hGH ?_; rw [length_tailGH]; exact hIJK
  dsimp only [lightNodes575]
  refine AllLightNodesValid.append valid_lightNodes101 ?_
  rw [length_lightNodes101]; exact hGHIJK

/-! ### 2. `R = 576` certified bounds -/

/-- Certified lower bound `0.33682 < besselSexticDiag 0 0 0`. -/
theorem besselSexticDiag_zero_gt : (33682 / 100000 : ℝ) < Real.besselSexticDiag 0 0 0 := by
  have h1 : sumLowerZeroNodes lightNodes101 (10 ^ 12) = 1512646275821 := by decide +kernel
  have h2 : sumLowerZeroNodes tailGH 1512646275821 = 1514656985975 := by decide +kernel
  have h3 : sumLowerZeroNodes tailIJ 1514656985975 = 1515079207249 := by decide +kernel
  have h4 : sumLowerZeroNodes nodesK 1515079207249 = 1515183743275 := by decide +kernel
  have hs : 1515183743275 ≤ sumLowerZeroNodes lightNodes575 (10 ^ 12) := by
    dsimp only [lightNodes575]
    rw [sumLowerZeroNodes_append, sumLowerZeroNodes_append, sumLowerZeroNodes_append,
      h1, h2, h3, h4]
  exact besselSexticDiag_zero_gt_of_cert valid_lightNodes575 length_lightNodes575 hs
    (by norm_num)

private lemma besselSexticDiag_le_of_chunks576 {k m n : ℕ} (hk : k ≤ 4) (hm : m ≤ 4)
    (hn : n ≤ 4) {s1 s2 s3 s4 : ℕ} {tHi : ℝ}
    (h1 : sumUpperNodes k m n lightNodes101 (r0Term1e12 k m n) = s1)
    (h2 : sumUpperNodes k m n tailGH s1 = s2)
    (h3 : sumUpperNodes k m n tailIJ s2 = s3)
    (h4 : sumUpperNodes k m n nodesK s3 = s4)
    (ht : tailHi576 k m n ≤ tHi) :
    Real.besselSexticDiag (k : ℤ) (m : ℤ) (n : ℤ) ≤
      (2 / 9 : ℝ) * ((s4 : ℝ) / 10 ^ 12) + tHi := by
  have hsum := sum_range_sexticNodeTerm_le k m n valid_lightNodes575
  rw [length_lightNodes575] at hsum
  have hch : sumUpperNodes k m n lightNodes575 (r0Term1e12 k m n) = s4 := by
    dsimp only [lightNodes575]
    rw [sumUpperNodes_append, sumUpperNodes_append, sumUpperNodes_append, h1, h2, h3, h4]
  rw [hch] at hsum
  linarith [besselSexticDiag_le_sum576_add hk hm hn]

/-- Certified upper bound `besselSexticDiag 0 0 0 < 0.337`. -/
theorem besselSexticDiag_zero_lt : Real.besselSexticDiag 0 0 0 < 337 / 1000 := by
  have h1 : sumUpperNodes 0 0 0 lightNodes101 (r0Term1e12 0 0 0) = 1512646293361 :=
    by decide +kernel
  have h2 : sumUpperNodes 0 0 0 tailGH 1512646293361 = 1514657005873 := by decide +kernel
  have h3 : sumUpperNodes 0 0 0 tailIJ 1514657005873 = 1515079228367 := by decide +kernel
  have h4 : sumUpperNodes 0 0 0 nodesK 1515079228367 = 1515183764847 := by decide +kernel
  have ht_eq : tailHi576 0 0 0 =
      (1 + 1 / (2 * (1800 : ℝ) ^ 2)) * (8 / (3 * (3.1415 : ℝ) ^ 4)) *
        (((3 / 4 + 1 / 2 / 600) * (3 / 4 + 1 / 2 / 600) * (3 / 4 + 1 / 2 / 600)) +
         ((3 / 4 + 1 / 2 / 600) * (3 / 4 + 1 / 2 / 600) * (3 / 4 + 1 / 2 / 600)) +
         ((0 + 1 / 2 / 600) * (0 + 1 / 2 / 600) * (0 + 1 / 2 / 600))) * (1 / 191) := rfl
  have ht : tailHi576 0 0 0 ≤ 121353 / 10 ^ 9 := ht_eq.trans_le (by norm_num)
  have hub := besselSexticDiag_le_of_chunks576
    (by omega) (by omega) (by omega) h1 h2 h3 h4 ht
  simpa using lt_of_le_of_lt hub (by norm_num)

/-- Certified upper bound `besselSexticDiag 1 1 1 < 0.105`. -/
theorem besselSexticDiag_one_lt : Real.besselSexticDiag 1 1 1 < 105 / 1000 := by
  have h1 : sumUpperNodes 1 1 1 lightNodes101 (r0Term1e12 1 1 1) = 468119811970 := by decide +kernel
  have h2 : sumUpperNodes 1 1 1 tailGH 468119811970 = 470524220514 := by decide +kernel
  have h3 : sumUpperNodes 1 1 1 tailIJ 470524220514 = 471037861691 := by decide +kernel
  have h4 : sumUpperNodes 1 1 1 nodesK 471037861691 = 471169690959 := by decide +kernel
  have ht_eq : tailHi576 1 1 1 =
      (1 + 1 / (2 * (1800 : ℝ) ^ 2)) * (8 / (3 * (3.1415 : ℝ) ^ 4)) *
        (((1 / 4 + 1 / 600) * (1 / 4 + 1 / 600) * (1 / 4 + 1 / 600)) +
         ((1 / 4 + 1 / 600) * (1 / 4 + 1 / 600) * (1 / 4 + 1 / 600)) +
         ((1 + 1 / 600) * (1 + 1 / 600) * (1 + 1 / 600))) * (1 / 191) := rfl
  have ht : tailHi576 1 1 1 ≤ 148635 / 10 ^ 9 := ht_eq.trans_le (by norm_num)
  have hub := besselSexticDiag_le_of_chunks576
    (by omega) (by omega) (by omega) h1 h2 h3 h4 ht
  simpa using lt_of_le_of_lt hub (by norm_num)

/-- Certified tight ratio bound `132 / 10 < sexticF 4 4 1`. -/
theorem sexticF_4_4_1_gt_132 : (132 / 10 : ℝ) < sexticF 4 4 1 := by
  rw [lt_sexticF_iff_diag_lt (by norm_num)]
  have h1 : sumUpperNodes 4 4 1 lightNodes101 (r0Term1e12 4 4 1) = 113762676375 := by decide +kernel
  have h2 : sumUpperNodes 4 4 1 tailGH 113762676375 = 114433710273 := by decide +kernel
  have h3 : sumUpperNodes 4 4 1 tailIJ 114433710273 = 114574369474 := by decide +kernel
  have h4 : sumUpperNodes 4 4 1 nodesK 114574369474 = 114609217743 := by decide +kernel
  have ht_eq : tailHi576 4 4 1 =
      (1 + 1 / (2 * (1800 : ℝ) ^ 2)) * (8 / (3 * (3.1415 : ℝ) ^ 4)) *
        (((3 / 4 + 17 / 600) * (3 / 4 + 17 / 600) * (1 / 4 + 1 / 600)) +
         ((3 / 4 + 17 / 600) * (3 / 4 + 17 / 600) * (1 / 4 + 1 / 600)) +
         ((0 + 17 / 600) * (0 + 17 / 600) * (1 + 1 / 600))) * (1 / 191) := rfl
  have ht : tailHi576 4 4 1 ≤ 43825 / 10 ^ 9 := ht_eq.trans_le (by norm_num)
  have hub : Real.besselSexticDiag (4 : ℤ) (4 : ℤ) (1 : ℤ) ≤
      (2 / 9 : ℝ) * ((114609217743 : ℝ) / 10 ^ 12) + 43825 / 10 ^ 9 :=
    besselSexticDiag_le_of_chunks576 (k := 4) (m := 4) (n := 1)
      (by omega) (by omega) (by omega) h1 h2 h3 h4 ht
  have hI0 := besselSexticDiag_zero_gt
  norm_num at hub ⊢
  linarith

/-- Certified tight ratio bound `173 / 10 < sexticF 1 1 4`. -/
theorem sexticF_1_1_4_gt_173 : (173 / 10 : ℝ) < sexticF 1 1 4 := by
  rw [lt_sexticF_iff_diag_lt (by norm_num)]
  have h1 : sumUpperNodes 1 1 4 lightNodes101 (r0Term1e12 1 1 4) = 87205753027 := by decide +kernel
  have h2 : sumUpperNodes 1 1 4 tailGH 87205753027 = 87434867048 := by decide +kernel
  have h3 : sumUpperNodes 1 1 4 tailIJ 87434867048 = 87481968789 := by decide +kernel
  have h4 : sumUpperNodes 1 1 4 nodesK 87481968789 = 87493608658 := by decide +kernel
  have ht_eq : tailHi576 1 1 4 =
      (1 + 1 / (2 * (1800 : ℝ) ^ 2)) * (8 / (3 * (3.1415 : ℝ) ^ 4)) *
        (((1 / 4 + 1 / 600) * (1 / 4 + 1 / 600) * (3 / 4 + 17 / 600)) +
         ((1 / 4 + 1 / 600) * (1 / 4 + 1 / 600) * (3 / 4 + 17 / 600)) +
         ((1 + 1 / 600) * (1 + 1 / 600) * (0 + 17 / 600))) * (1 / 191) := rfl
  have ht : tailHi576 1 1 4 ≤ 18209 / 10 ^ 9 := ht_eq.trans_le (by norm_num)
  have hub : Real.besselSexticDiag (1 : ℤ) (1 : ℤ) (4 : ℤ) ≤
      (2 / 9 : ℝ) * ((87493608658 : ℝ) / 10 ^ 12) + 18209 / 10 ^ 9 :=
    besselSexticDiag_le_of_chunks576 (k := 1) (m := 1) (n := 4)
      (by omega) (by omega) (by omega) h1 h2 h3 h4 ht
  have hI0 := besselSexticDiag_zero_gt
  norm_num at hub ⊢
  linarith

/-- Certified tight ratio bound `794 / 100 < sexticF 1 1 0`. -/
theorem sexticF_1_1_0_gt_794 : (794 / 100 : ℝ) < sexticF 1 1 0 := by
  rw [lt_sexticF_iff_diag_lt (by norm_num)]
  have h1 : sumUpperNodes 1 1 0 lightNodes101 (r0Term1e12 1 1 0) = 190346073336 := by decide +kernel
  have h2 : sumUpperNodes 1 1 0 tailGH 190346073336 = 190569486503 := by decide +kernel
  have h3 : sumUpperNodes 1 1 0 tailIJ 190569486503 = 190616404465 := by decide +kernel
  have h4 : sumUpperNodes 1 1 0 nodesK 190616404465 = 190628019811 := by decide +kernel
  have ht_eq : tailHi576 1 1 0 =
      (1 + 1 / (2 * (1800 : ℝ) ^ 2)) * (8 / (3 * (3.1415 : ℝ) ^ 4)) *
        (((1 / 4 + 1 / 600) * (1 / 4 + 1 / 600) * (3 / 4 + 1 / 2 / 600)) +
         ((1 / 4 + 1 / 600) * (1 / 4 + 1 / 600) * (3 / 4 + 1 / 2 / 600)) +
         ((1 + 1 / 600) * (1 + 1 / 600) * (0 + 1 / 2 / 600))) * (1 / 191) := rfl
  have ht : tailHi576 1 1 0 ≤ 13754 / 10 ^ 9 := ht_eq.trans_le (by norm_num)
  have hub : Real.besselSexticDiag (1 : ℤ) (1 : ℤ) (0 : ℤ) ≤
      (2 / 9 : ℝ) * ((190628019811 : ℝ) / 10 ^ 12) + 13754 / 10 ^ 9 :=
    besselSexticDiag_le_of_chunks576 (k := 1) (m := 1) (n := 0)
      (by omega) (by omega) (by omega) h1 h2 h3 h4 ht
  have hI0 := besselSexticDiag_zero_gt
  norm_num at hub ⊢
  linarith

/-- Certified tight ratio bound `108 / 10 < sexticF 3 3 0`. -/
theorem sexticF_3_3_0_gt_108 : (108 / 10 : ℝ) < sexticF 3 3 0 := by
  rw [lt_sexticF_iff_diag_lt (by norm_num)]
  have h1 : sumUpperNodes 3 3 0 lightNodes101 (r0Term1e12 3 3 0) = 138997497203 := by decide +kernel
  have h2 : sumUpperNodes 3 3 0 tailGH 138997497203 = 139223461927 := by decide +kernel
  have h3 : sumUpperNodes 3 3 0 tailIJ 139223461927 = 139270523925 := by decide +kernel
  have h4 : sumUpperNodes 3 3 0 nodesK 139270523925 = 139282149629 := by decide +kernel
  have ht_eq : tailHi576 3 3 0 =
      (1 + 1 / (2 * (1800 : ℝ) ^ 2)) * (8 / (3 * (3.1415 : ℝ) ^ 4)) *
        (((1 / 4 + 10 / 600) * (1 / 4 + 10 / 600) * (3 / 4 + 1 / 2 / 600)) +
         ((1 / 4 + 10 / 600) * (1 / 4 + 10 / 600) * (3 / 4 + 1 / 2 / 600)) +
         ((1 + 10 / 600) * (1 + 10 / 600) * (0 + 1 / 2 / 600))) * (1 / 191) := rfl
  have ht : tailHi576 3 3 0 ≤ 15431 / 10 ^ 9 := ht_eq.trans_le (by norm_num)
  have hub : Real.besselSexticDiag (3 : ℤ) (3 : ℤ) (0 : ℤ) ≤
      (2 / 9 : ℝ) * ((139282149629 : ℝ) / 10 ^ 12) + 15431 / 10 ^ 9 :=
    besselSexticDiag_le_of_chunks576 (k := 3) (m := 3) (n := 0)
      (by omega) (by omega) (by omega) h1 h2 h3 h4 ht
  have hI0 := besselSexticDiag_zero_gt
  norm_num at hub ⊢
  linarith

/-- Certified tight ratio bound `32 / 10 < sexticF 1 1 1`. -/
theorem sexticF_1_1_1_gt_32 : (32 / 10 : ℝ) < sexticF 1 1 1 := by
  rw [lt_sexticF_iff_diag_lt (by norm_num)]
  have h1 : sumUpperNodes 1 1 1 lightNodes101 (r0Term1e12 1 1 1) = 468119811970 := by decide +kernel
  have h2 : sumUpperNodes 1 1 1 tailGH 468119811970 = 470524220514 := by decide +kernel
  have h3 : sumUpperNodes 1 1 1 tailIJ 470524220514 = 471037861691 := by decide +kernel
  have h4 : sumUpperNodes 1 1 1 nodesK 471037861691 = 471169690959 := by decide +kernel
  have ht_eq : tailHi576 1 1 1 =
      (1 + 1 / (2 * (1800 : ℝ) ^ 2)) * (8 / (3 * (3.1415 : ℝ) ^ 4)) *
        (((1 / 4 + 1 / 600) * (1 / 4 + 1 / 600) * (1 / 4 + 1 / 600)) +
         ((1 / 4 + 1 / 600) * (1 / 4 + 1 / 600) * (1 / 4 + 1 / 600)) +
         ((1 + 1 / 600) * (1 + 1 / 600) * (1 + 1 / 600))) * (1 / 191) := rfl
  have ht : tailHi576 1 1 1 ≤ 148635 / 10 ^ 9 := ht_eq.trans_le (by norm_num)
  have hub : Real.besselSexticDiag (1 : ℤ) (1 : ℤ) (1 : ℤ) ≤
      (2 / 9 : ℝ) * ((471169690959 : ℝ) / 10 ^ 12) + 148635 / 10 ^ 9 :=
    besselSexticDiag_le_of_chunks576 (k := 1) (m := 1) (n := 1)
      (by omega) (by omega) (by omega) h1 h2 h3 h4 ht
  have hI0 := besselSexticDiag_zero_gt
  norm_num at hub ⊢
  linarith

/-- Certified tight ratio bound `10 < sexticF 2 2 1`. -/
theorem sexticF_2_2_1_gt_10 : (10 : ℝ) < sexticF 2 2 1 := by
  rw [lt_sexticF_iff_diag_lt (by norm_num)]
  have h1 : sumUpperNodes 2 2 1 lightNodes101 (r0Term1e12 2 2 1) = 149527343422 := by decide +kernel
  have h2 : sumUpperNodes 2 2 1 tailGH 149527343422 = 150197764207 := by decide +kernel
  have h3 : sumUpperNodes 2 2 1 tailIJ 150197764207 = 150338488766 := by decide +kernel
  have h4 : sumUpperNodes 2 2 1 nodesK 150338488766 = 150373334982 := by decide +kernel
  have ht_eq : tailHi576 2 2 1 =
      (1 + 1 / (2 * (1800 : ℝ) ^ 2)) * (8 / (3 * (3.1415 : ℝ) ^ 4)) *
        (((3 / 4 + 5 / 600) * (3 / 4 + 5 / 600) * (1 / 4 + 1 / 600)) +
         ((3 / 4 + 5 / 600) * (3 / 4 + 5 / 600) * (1 / 4 + 1 / 600)) +
         ((0 + 5 / 600) * (0 + 5 / 600) * (1 + 1 / 600))) * (1 / 191) := rfl
  have ht : tailHi576 2 2 1 ≤ 41502 / 10 ^ 9 := ht_eq.trans_le (by norm_num)
  have hub : Real.besselSexticDiag (2 : ℤ) (2 : ℤ) (1 : ℤ) ≤
      (2 / 9 : ℝ) * ((150373334982 : ℝ) / 10 ^ 12) + 41502 / 10 ^ 9 :=
    besselSexticDiag_le_of_chunks576 (k := 2) (m := 2) (n := 1)
      (by omega) (by omega) (by omega) h1 h2 h3 h4 ht
  have hI0 := besselSexticDiag_zero_gt
  norm_num at hub ⊢
  linarith

/-- Certified tight ratio bound `18 < sexticF 4 2 0`. -/
theorem sexticF_4_2_0_gt_18 : (18 : ℝ) < sexticF 4 2 0 := by
  rw [lt_sexticF_iff_diag_lt (by norm_num)]
  have h1 : sumUpperNodes 4 2 0 lightNodes101 (r0Term1e12 4 2 0) = 80174167181 := by decide +kernel
  have h2 : sumUpperNodes 4 2 0 tailGH 80174167181 = 82185250099 := by decide +kernel
  have h3 : sumUpperNodes 4 2 0 tailIJ 82185250099 = 82607270605 := by decide +kernel
  have h4 : sumUpperNodes 4 2 0 nodesK 82607270605 = 82711807767 := by decide +kernel
  have ht_eq : tailHi576 4 2 0 =
      (1 + 1 / (2 * (1800 : ℝ) ^ 2)) * (8 / (3 * (3.1415 : ℝ) ^ 4)) *
        (((3 / 4 + 17 / 600) * (3 / 4 + 5 / 600) * (3 / 4 + 1 / 2 / 600)) +
         ((3 / 4 + 17 / 600) * (3 / 4 + 5 / 600) * (3 / 4 + 1 / 2 / 600)) +
         ((0 + 17 / 600) * (0 + 5 / 600) * (0 + 1 / 2 / 600))) * (1 / 191) := rfl
  have ht : tailHi576 4 2 0 ≤ 127054 / 10 ^ 9 := ht_eq.trans_le (by norm_num)
  have hub : Real.besselSexticDiag (4 : ℤ) (2 : ℤ) (0 : ℤ) ≤
      (2 / 9 : ℝ) * ((82711807767 : ℝ) / 10 ^ 12) + 127054 / 10 ^ 9 :=
    besselSexticDiag_le_of_chunks576 (k := 4) (m := 2) (n := 0)
      (by omega) (by omega) (by omega) h1 h2 h3 h4 ht
  have hI0 := besselSexticDiag_zero_gt
  norm_num at hub ⊢
  linarith

/-- Certified tight ratio bound `18 < sexticF 4 3 1`. -/
theorem sexticF_4_3_1_gt_18 : (18 : ℝ) < sexticF 4 3 1 := by
  rw [lt_sexticF_iff_diag_lt (by norm_num)]
  have h1 : sumUpperNodes 4 3 1 lightNodes101 (r0Term1e12 4 3 1) = 73520837470 := by decide +kernel
  have h2 : sumUpperNodes 4 3 1 tailGH 73520837470 = 73749049422 := by decide +kernel
  have h3 : sumUpperNodes 4 3 1 tailIJ 73749049422 = 73796149180 := by decide +kernel
  have h4 : sumUpperNodes 4 3 1 nodesK 73796149180 = 73807785585 := by decide +kernel
  have ht_eq : tailHi576 4 3 1 =
      (1 + 1 / (2 * (1800 : ℝ) ^ 2)) * (8 / (3 * (3.1415 : ℝ) ^ 4)) *
        (((3 / 4 + 17 / 600) * (1 / 4 + 10 / 600) * (1 / 4 + 1 / 600)) +
         ((3 / 4 + 17 / 600) * (1 / 4 + 10 / 600) * (1 / 4 + 1 / 600)) +
         ((0 + 17 / 600) * (1 + 10 / 600) * (1 + 1 / 600))) * (1 / 191) := rfl
  have ht : tailHi576 4 3 1 ≤ 19112 / 10 ^ 9 := ht_eq.trans_le (by norm_num)
  have hub : Real.besselSexticDiag (4 : ℤ) (3 : ℤ) (1 : ℤ) ≤
      (2 / 9 : ℝ) * ((73807785585 : ℝ) / 10 ^ 12) + 19112 / 10 ^ 9 :=
    besselSexticDiag_le_of_chunks576 (k := 4) (m := 3) (n := 1)
      (by omega) (by omega) (by omega) h1 h2 h3 h4 ht
  have hI0 := besselSexticDiag_zero_gt
  norm_num at hub ⊢
  linarith

/-! ### 3. `R = 102` scalar and 1D range bounds -/

/-- Certified ratio bound `5 < sexticF 2 0 0`. -/
theorem sexticF_2_0_0_gt_5 : (5 : ℝ) < sexticF 2 0 0 := by
  rw [lt_sexticF_iff_diag_lt (by norm_num)]
  have hub : Real.besselSexticDiag (2 : ℤ) (0 : ℤ) (0 : ℤ) ≤ (39229 : ℝ) / 10 ^ 6 :=
    besselSexticDiag_le_1e6_of_sum102 (k := 2) (m := 0) (n := 0) (u := 39229)
      (by omega) (by omega) (by omega) valid_lightNodes101 length_lightNodes101 (by decide +kernel)
  have hI0 := besselSexticDiag_zero_gt
  norm_num at hub ⊢
  linarith

/-- Certified ratio bound `5 < sexticF 3 0 0`. -/
theorem sexticF_3_0_0_gt_5 : (5 : ℝ) < sexticF 3 0 0 := by
  rw [lt_sexticF_iff_diag_lt (by norm_num)]
  have hub : Real.besselSexticDiag (3 : ℤ) (0 : ℤ) (0 : ℤ) ≤ (27731 : ℝ) / 10 ^ 6 :=
    besselSexticDiag_le_1e6_of_sum102 (k := 3) (m := 0) (n := 0) (u := 27731)
      (by omega) (by omega) (by omega) valid_lightNodes101 length_lightNodes101 (by decide +kernel)
  have hI0 := besselSexticDiag_zero_gt
  norm_num at hub ⊢
  linarith

/-- Certified ratio bound `794 / 100 < sexticF 2 2 0`. -/
theorem sexticF_2_2_0_gt_794 : (794 / 100 : ℝ) < sexticF 2 2 0 := by
  rw [lt_sexticF_iff_diag_lt (by norm_num)]
  have hub : Real.besselSexticDiag (2 : ℤ) (2 : ℤ) (0 : ℤ) ≤ (41704 : ℝ) / 10 ^ 6 :=
    besselSexticDiag_le_1e6_of_sum102 (k := 2) (m := 2) (n := 0) (u := 41704)
      (by omega) (by omega) (by omega) valid_lightNodes101 length_lightNodes101 (by decide +kernel)
  have hI0 := besselSexticDiag_zero_gt
  norm_num at hub ⊢
  linarith

/-- Certified ratio bound `173 / 10 < sexticF 2 2 8`. -/
theorem sexticF_2_2_8_gt_173 : (173 / 10 : ℝ) < sexticF 2 2 8 := by
  rw [lt_sexticF_iff_diag_lt (by norm_num)]
  have hub : Real.besselSexticDiag (2 : ℤ) (2 : ℤ) (8 : ℤ) ≤ (12084 : ℝ) / 10 ^ 6 :=
    besselSexticDiag_le_1e6_of_sum102 (k := 2) (m := 2) (n := 8) (u := 12084)
      (by omega) (by omega) (by omega) valid_lightNodes101 length_lightNodes101 (by decide +kernel)
  have hI0 := besselSexticDiag_zero_gt
  norm_num at hub ⊢
  linarith

private def checkSelfZero4To18 : Bool :=
  (List.range 15).all fun i ↦
    let n := i + 4
    checkSum102Le1e6 n n 0 (sumUpperNodes n n 0 lightNodes101 (r0Term1e12 n n 0)) 31180

private def checkSelfZero19To47 : Bool :=
  (List.range 29).all fun i ↦
    let n := i + 19
    checkSum102Le1e6 n n 0 (sumUpperNodes n n 0 lightNodes101 (r0Term1e12 n n 0)) 18500

/-- Certified upper bound `besselSexticDiag n n 0 ≤ 185 / 10000` for `19 ≤ n ≤ 47`. -/
theorem besselSexticDiag_self_zero_le_of_19_le_47 {n : ℕ} (hn19 : 19 ≤ n)
    (hn47 : n ≤ 47) : Real.besselSexticDiag (n : ℤ) (n : ℤ) 0 ≤ 185 / 10000 := by
  have hchk : checkSelfZero19To47 = true := by decide +kernel
  unfold checkSelfZero19To47 at hchk
  simp only [List.all_eq_true, List.mem_range] at hchk
  have hi := hchk (n - 19) (by omega)
  rw [show n - 19 + 19 = n by omega] at hi
  have hub := besselSexticDiag_le_1e6_of_sum102 (k := n) (m := n) (n := 0) (u := 18500)
    (by omega) (by omega) (by omega) valid_lightNodes101 length_lightNodes101 hi
  simpa using hub.trans_eq (by norm_num)

/-- Certified ratio bound `10.8 < sexticF n n 0` for `4 ≤ n ≤ 47`. -/
theorem sexticF_self_zero_gt_108_of_le_47 {n : ℕ} (hn4 : 4 ≤ n) (hn47 : n ≤ 47) :
    (108 / 10 : ℝ) < sexticF n n 0 := by
  rw [lt_sexticF_iff_diag_lt (by norm_num)]
  have hI0 := besselSexticDiag_zero_gt
  by_cases hn18 : n ≤ 18
  · have hchk : checkSelfZero4To18 = true := by decide +kernel
    unfold checkSelfZero4To18 at hchk
    simp only [List.all_eq_true, List.mem_range] at hchk
    have hi := hchk (n - 4) (by omega)
    rw [show n - 4 + 4 = n by omega] at hi
    have hub := besselSexticDiag_le_1e6_of_sum102 (k := n) (m := n) (n := 0) (u := 31180)
      (by omega) (by omega) (by omega) valid_lightNodes101 length_lightNodes101 hi
    norm_num at hub ⊢; linarith
  · have hub := besselSexticDiag_self_zero_le_of_19_le_47 (by omega) hn47
    norm_num at hub ⊢; linarith

private def checkSelf2To18 : Bool :=
  (List.range 17).all fun i ↦
    let n := i + 2
    checkSum102Le1e6 n n n (sumUpperNodes n n n lightNodes101 (r0Term1e12 n n n)) 105200

private def checkSelf19To64 : Bool :=
  (List.range 46).all fun i ↦
    let n := i + 19
    checkSum102Le1e6 n n n (sumUpperNodes n n n lightNodes101 (r0Term1e12 n n n)) 18400

/-- Certified upper bound `besselSexticDiag n n n ≤ 184 / 10000` for `19 ≤ n ≤ 64`. -/
theorem besselSexticDiag_self_le_of_19_le_64 {n : ℕ} (hn19 : 19 ≤ n) (hn64 : n ≤ 64) :
    Real.besselSexticDiag (n : ℤ) (n : ℤ) (n : ℤ) ≤ 184 / 10000 := by
  have hchk : checkSelf19To64 = true := by decide +kernel
  unfold checkSelf19To64 at hchk
  simp only [List.all_eq_true, List.mem_range] at hchk
  have hi := hchk (n - 19) (by omega)
  rw [show n - 19 + 19 = n by omega] at hi
  have hub := besselSexticDiag_le_1e6_of_sum102 (k := n) (m := n) (n := n) (u := 18400)
    (by omega) (by omega) (by omega) valid_lightNodes101 length_lightNodes101 hi
  linarith [show ((18400 : ℕ) : ℝ) / 10 ^ 6 = 184 / 10000 by norm_num]

/-- Certified ratio bound `3.2 < sexticF n n n` for `2 ≤ n ≤ 64`. -/
theorem sexticF_self_gt_32_of_le_64 {n : ℕ} (hn2 : 2 ≤ n) (hn64 : n ≤ 64) :
    (32 / 10 : ℝ) < sexticF n n n := by
  rw [lt_sexticF_iff_diag_lt (by norm_num)]
  have hI0 := besselSexticDiag_zero_gt
  by_cases hn18 : n ≤ 18
  · have hchk : checkSelf2To18 = true := by decide +kernel
    unfold checkSelf2To18 at hchk
    simp only [List.all_eq_true, List.mem_range] at hchk
    have hi := hchk (n - 2) (by omega)
    rw [show n - 2 + 2 = n by omega] at hi
    have hub := besselSexticDiag_le_1e6_of_sum102 (k := n) (m := n) (n := n) (u := 105200)
      (by omega) (by omega) (by omega) valid_lightNodes101 length_lightNodes101 hi
    norm_num at hub ⊢; linarith
  · have hub := besselSexticDiag_self_le_of_19_le_64 (by omega) hn64
    norm_num at hub ⊢; linarith

/-! ### 4. `36 × 36` 2D table and 3D checks up to order `35` -/

private def ubPairMat0 : List (List ℕ) := [
  [
    339114, 70108, 39229, 27731, 21139, 17864, 14911, 13564, 11779, 11152, 9906, 9598, 8675,
    8499, 7818, 7669, 7197, 7014, 6727, 6491, 6348, 6080, 6017, 5768, 5709, 5535, 5427, 5345,
    5192, 5160, 5018, 4967, 4890, 4789, 4765, 4659
  ],
  [
    45270, 106997, 45270, 28585, 22350, 17579, 15687, 13098, 12428, 10662, 10471, 9148, 9142,
    8138, 8158, 7437, 7384, 6933, 6761, 6546, 6265, 6215, 5892, 5898, 5629, 5587, 5442, 5304,
    5275, 5088, 5087, 4948, 4883, 4843, 4713, 4714
  ],
  [
    41704, 36199, 71444, 36199, 24014, 19224, 15667, 14034, 12084, 11372, 10057, 9721, 8758,
    8577, 7866, 7722, 7227, 7052, 6747, 6518, 6364, 6097, 6031, 5779, 5722, 5542, 5438, 5351,
    5199, 5166, 5022, 4974, 4893, 4794, 4769, 4662
  ],
  [
    33859, 27283, 31339, 55753, 31338, 21064, 17450, 14134, 13098, 11116, 10801, 9387, 9331,
    8278, 8277, 7525, 7466, 6992, 6818, 6588, 6306, 6247, 5921, 5925, 5650, 5608, 5457, 5321,
    5289, 5100, 5099, 4957, 4893, 4851, 4721, 4722
  ],
  [
    20953, 28251, 21693, 27857, 46892, 27859, 19272, 15937, 13226, 12145, 10575, 10127, 9031,
    8824, 8023, 7888, 7322, 7169, 6812, 6600, 6414, 6152, 6076, 5812, 5763, 5562, 5472, 5368,
    5222, 5187, 5035, 4994, 4902, 4809, 4780, 4669
  ],
  [
    21614, 19520, 23968, 18547, 25581, 40788, 25578, 17723, 15028, 12311, 11610, 9956, 9762,
    8594, 8540, 7717, 7641, 7116, 6941, 6674, 6394, 6311, 5983, 5977, 5693, 5652, 5489, 5356,
    5314, 5126, 5123, 4975, 4915, 4865, 4738, 4736
  ],
  [
    19212, 17356, 18839, 20549, 16815, 23578, 36605, 23583, 16720, 14088, 11758, 10979, 9593,
    9302, 8329, 8195, 7504, 7379, 6930, 6745, 6504, 6247, 6154, 5871, 5833, 5600, 5530, 5400,
    5261, 5221, 5056, 5029, 4917, 4834, 4800, 4682
  ],
  [
    15276, 17442, 15408, 17809, 18264, 15423, 22210, 33226, 22202, 15729, 13506, 11157, 10598,
    9188, 9008, 8055, 7940, 7323, 7149, 6810, 6542, 6410, 6088, 6057, 5764, 5721, 5536, 5415,
    5351, 5170, 5158, 5004, 4949, 4886, 4765, 4757
  ],
  [
    14894, 14700, 15586, 14250, 16931, 16332, 14577, 20875, 30718, 20885, 15041, 12876, 10744,
    10173, 8888, 8702, 7817, 7709, 7127, 6968, 6645, 6394, 6270, 5964, 5934, 5659, 5612, 5448,
    5318, 5270, 5091, 5077, 4942, 4871, 4828, 4702
  ],
  [
    14709, 12758, 14574, 13771, 13796, 15863, 15031, 13769, 19916, 28555, 19905, 14373, 12426,
    10352, 9845, 8635, 8430, 7653, 7475, 7013, 6772, 6549, 6247, 6167, 5868, 5820, 5602, 5501,
    5398, 5235, 5205, 5044, 4999, 4911, 4806, 4784
  ],
  [
    11704, 13818, 11741, 14033, 12516, 13356, 14989, 13874, 13215, 18982, 26820, 18993, 13822,
    12003, 9997, 9562, 8368, 8218, 7447, 7298, 6857, 6613, 6430, 6106, 6067, 5753, 5721, 5517,
    5399, 5333, 5144, 5137, 4979, 4920, 4864, 4734
  ],
  [
    12399, 11468, 12708, 11226, 13430, 11520, 13110, 14104, 13030, 12707, 18223, 25338, 18215,
    13365, 11614, 9738, 9271, 8197, 7987, 7320, 7117, 6746, 6481, 6319, 6017, 5955, 5691, 5620,
    5459, 5325, 5265, 5097, 5065, 4942, 4863, 4817
  ]
]

private def ubPairMat1 : List (List ℕ) := [
  [
    11523, 11080, 11449, 11552, 11065, 12645, 10862, 12817, 13323, 12317, 12264, 17557, 24024,
    17559, 12901, 11313, 9442, 9052, 7990, 7798, 7179, 6942, 6648, 6326, 6235, 5898, 5860, 5615,
    5512, 5408, 5227, 5207, 5034, 4984, 4906, 4784
  ],
  [
    10351, 11088, 10373, 11200, 10693, 10960, 11881, 10416, 12521, 12652, 11703, 11930, 16923,
    22944, 16925, 12555, 10997, 9231, 8830, 7830, 7634, 7045, 6819, 6531, 6230, 6134, 5818,
    5776, 5542, 5444, 5342, 5170, 5148, 4984, 4934, 4859
  ],
  [
    10160, 10232, 10320, 10103, 10719, 10128, 10788, 11202, 10061, 12260, 11992, 11239, 11567,
    16411, 21929, 16402, 12196, 10733, 9023, 8617, 7697, 7447, 6953, 6663, 6447, 6118, 6036,
    5751, 5667, 5498, 5349, 5286, 5114, 5068, 4954, 4859
  ],
  [
    10200, 9362, 10164, 9604, 9976, 10189, 9734, 10619, 10545, 9869, 11929, 11470, 10788, 11300,
    15906, 21065, 15912, 11880, 10504, 8816, 8458, 7541, 7317, 6839, 6545, 6364, 6013, 5966,
    5666, 5595, 5439, 5274, 5241, 5049, 5019, 4911
  ],
  [
    8877, 9901, 8881, 9986, 9014, 9926, 9591, 9554, 10326, 10044, 9675, 11650, 10960, 10433,
    11037, 15458, 20293, 15452, 11618, 10261, 8665, 8274, 7431, 7176, 6741, 6444, 6266, 5944,
    5871, 5612, 5517, 5380, 5222, 5173, 5012, 4959
  ],
  [
    9161, 8889, 9266, 8788, 9545, 8714, 9734, 9117, 9395, 10037, 9583, 9547, 11344, 10512,
    10120, 10782, 15067, 19562, 15064, 11335, 10069, 8493, 8118, 7319, 7033, 6665, 6320, 6197,
    5854, 5789, 5559, 5426, 5340, 5148, 5118, 4972
  ],
  [
    8958, 8510, 8928, 8671, 8793, 9059, 8561, 9495, 8721, 9299, 9721, 9213, 9450, 11039, 10138,
    9825, 10587, 14680, 18940, 14684, 11105, 9883, 8347, 7988, 7207, 6930, 6577, 6235, 6124,
    5783, 5725, 5501, 5368, 5292, 5098, 5074
  ],
  [
    8108, 8775, 8116, 8819, 8206, 8779, 8562, 8504, 9174, 8412, 9203, 9377, 8916, 9330, 10757,
    9762, 9582, 10369, 14336, 18343, 14333, 10879, 9693, 8215, 7834, 7114, 6803, 6495, 6139,
    6038, 5719, 5635, 5452, 5291, 5235, 5049
  ],
  [
    8319, 8050, 8383, 7991, 8555, 7941, 8695, 8147, 8509, 8813, 8225, 9085, 9077, 8665, 9249,
    10478, 9450, 9366, 10185, 14029, 17804, 14028, 10672, 9539, 8095, 7712, 7034, 6699, 6433,
    6060, 5975, 5668, 5567, 5417, 5233, 5194
  ],
  [
    8086, 7821, 8068, 7922, 7988, 8163, 7836, 8476, 7847, 8468, 8453, 8079, 8945, 8775, 8447,
    9157, 10192, 9163, 9150, 10009, 13723, 17301, 13726, 10467, 9381, 7968, 7586, 6944, 6589,
    6360, 5972, 5899, 5607, 5486, 5369, 5166
  ],
  [
    7560, 7925, 7563, 7961, 7609, 7958, 7809, 7809, 8209, 7660, 8401, 8134, 7985, 8812, 8492,
    8297, 9058, 9949, 8900, 8976, 9853, 13446, 16858, 13444, 10303, 9232, 7871, 7477, 6867,
    6510, 6289, 5916, 5833, 5562, 5433, 5324
  ],
  [
    7534, 7541, 7578, 7498, 7701, 7449, 7827, 7532, 7770, 7925, 7526, 8305, 7818, 7940, 8627,
    8250, 8145, 8965, 9699, 8654, 8816, 9686, 13197, 16419, 13189, 10129, 9087, 7777, 7354,
    6802, 6412, 6221, 5855, 5753, 5525, 5360
  ]
]

private def ubPairMat2 : List (List ℕ) := [
  [
    7556, 7171, 7544, 7239, 7491, 7404, 7381, 7641, 7327, 7734, 7626, 7482, 8143, 7579, 7893,
    8452, 8028, 8020, 8881, 9450, 8454, 8650, 9556, 12948, 16027, 12951, 9963, 8969, 7673, 7260,
    6731, 6328, 6167, 5787, 5697, 5480
  ],
  [
    6961, 7433, 6960, 7463, 6984, 7474, 7106, 7386, 7383, 7236, 7629, 7387, 7449, 7966, 7380,
    7853, 8278, 7821, 7932, 8777, 9237, 8255, 8513, 9427, 12715, 15671, 12714, 9826, 8842, 7590,
    7171, 6660, 6265, 6101, 5740, 5641
  ],
  [
    7078, 6982, 7113, 6943, 7213, 6890, 7330, 6906, 7343, 7132, 7177, 7479, 7184, 7413, 7769,
    7203, 7819, 8071, 7650, 7826, 8681, 9012, 8070, 8379, 9288, 12502, 15311, 12499, 9675, 8718,
    7506, 7064, 6601, 6180, 6037, 5687
  ],
  [
    7056, 6736, 7044, 6791, 6997, 6921, 6901, 7119, 6814, 7260, 6931, 7149, 7318, 7033, 7393,
    7566, 7088, 7779, 7890, 7503, 7749, 8594, 8809, 7917, 8259, 9176, 12304, 14992, 12304, 9545,
    8615, 7433, 6982, 6549, 6117, 5987
  ],
  [
    6538, 6962, 6539, 6982, 6560, 6987, 6650, 6920, 6861, 6778, 7109, 6768, 7105, 7130, 6910,
    7346, 7351, 6991, 7716, 7697, 7362, 7663, 8494, 8601, 7763, 8134, 9054, 12106, 14673, 12108,
    9406, 8501, 7354, 6885, 6489, 6041
  ],
  [
    6708, 6540, 6734, 6514, 6805, 6476, 6891, 6483, 6910, 6638, 6780, 6942, 6659, 7070, 6943,
    6848, 7281, 7168, 6926, 7655, 7530, 7242, 7608, 8392, 8428, 7625, 8031, 8954, 11921, 14399,
    11922, 9295, 8403, 7285, 6816, 6432
  ],
  [
    6582, 6434, 6573, 6476, 6538, 6573, 6465, 6723, 6390, 6848, 6442, 6796, 6735, 6609, 6987,
    6778, 6794, 7198, 6995, 6868, 7590, 7351, 7146, 7537, 8295, 8254, 7490, 7938, 8842, 11753,
    14124, 11744, 9187, 8295, 7226, 6736
  ],
  [
    6250, 6534, 6252, 6546, 6269, 6549, 6337, 6500, 6494, 6386, 6702, 6328, 6767, 6545, 6581,
    6879, 6636, 6745, 7111, 6820, 6841, 7494, 7196, 7050, 7471, 8202, 8075, 7379, 7831, 8745,
    11586, 13858, 11584, 9067, 8204, 7160
  ],
  [
    6335, 6243, 6353, 6224, 6406, 6196, 6472, 6197, 6495, 6300, 6409, 6532, 6278, 6708, 6391,
    6569, 6771, 6514, 6724, 7007, 6685, 6821, 7404, 7059, 6968, 7425, 8106, 7925, 7275, 7742,
    8662, 11428, 13625, 11430, 8967, 8123
  ],
  [
    6257, 6108, 6251, 6138, 6228, 6207, 6178, 6318, 6119, 6423, 6137, 6412, 6336, 6255, 6600,
    6252, 6549, 6628, 6412, 6679, 6888, 6547, 6796, 7292, 6916, 6888, 7356, 8006, 7760, 7169,
    7644, 8562, 11273, 13377, 11274, 8857
  ],
  [
    5991, 6193, 5992, 6206, 6000, 6215, 6042, 6190, 6148, 6115, 6304, 6056, 6387, 6179, 6260,
    6485, 6159, 6539, 6495, 6343, 6652, 6771, 6452, 6777, 7198, 6793, 6828, 7310, 7912, 7628,
    7075, 7570, 8482, 11130, 13167, 11130
  ],
  [
    6003, 5996, 6018, 5980, 6060, 5956, 6117, 5947, 6150, 6005, 6107, 6165, 6005, 6329, 6035,
    6271, 6339, 6096, 6507, 6353, 6294, 6600, 6658, 6356, 6759, 7090, 6673, 6775, 7247, 7823,
    7489, 6982, 7496, 8390, 10997, 12953
  ]
]

private def ubPair36 : List (List ℕ) := ubPairMat0 ++ (ubPairMat1 ++ ubPairMat2)

private def toIndexedRows : ℕ → List (List ℕ) → List (ℕ × List ℕ)
  | _, [] => []
  | a, r :: rs => (a, r) :: toIndexedRows (a + 1) rs

private lemma mem_toIndexedRows_getD (a₀ : ℕ) :
    ∀ (mat : List (List ℕ)) {i : ℕ}, i < mat.length →
      (a₀ + i, mat.getD i []) ∈ toIndexedRows a₀ mat
  | [], _, hi => by simp at hi
  | r :: rs, 0, _ => by simp [toIndexedRows]
  | r :: rs, i + 1, hi => by
    simp only [toIndexedRows, List.getD_cons_succ, List.mem_cons]
    right
    rw [show a₀ + (i + 1) = (a₀ + 1) + i by omega]
    exact mem_toIndexedRows_getD (a₀ + 1) rs (Nat.lt_of_succ_lt_succ hi)

private lemma getD_eq_of_length_eq_36 : ∀ (row : List ℕ) {b d : ℕ},
    row.length = 36 → b < 36 → row.getD b d = row.getD b 0 := by
  intro row b d hlen hb
  have hb' : b < row.length := hlen ▸ hb
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb']
  rfl

private lemma getD_append3_0 {α : Type*} (L₀ L₁ L₂ : List α) (d : α) (hl₀ : L₀.length = 12)
    {a : ℕ} (ha : a < 12) : (L₀ ++ L₁ ++ L₂).getD a d = L₀.getD a d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append, hl₀, ha]

private lemma getD_append3_1 {α : Type*} (L₀ L₁ L₂ : List α) (d : α) (hl₀ : L₀.length = 12)
    (hl₁ : L₁.length = 12) {a : ℕ} (ha12 : ¬ a < 12) (ha24 : a < 24) :
    (L₀ ++ L₁ ++ L₂).getD a d = L₁.getD (a - 12) d := by
  have hi : a - 12 < 12 := by omega
  simp [List.getD_eq_getElem?_getD, List.getElem?_append, hl₀, hl₁, ha12, hi]

private lemma getD_append3_2 {α : Type*} (L₀ L₁ L₂ : List α) (d : α) (hl₀ : L₀.length = 12)
    (hl₁ : L₁.length = 12) {a : ℕ} (ha24 : ¬ a < 24) (ha36 : a < 36) :
    (L₀ ++ L₁ ++ L₂).getD a d = L₂.getD (a - 24) d := by
  have ha12 : ¬ a < 12 := by omega
  have hn1 : ¬ a - 12 < 12 := by omega
  have hsub : a - 12 - 12 = a - 24 := by omega
  simp [List.getD_eq_getElem?_getD, List.getElem?_append, hl₀, hl₁, ha12, hn1, hsub]

private lemma ubPair36_sound : ∀ (a : ℕ), a < 36 → ∀ (b : ℕ), b < 36 →
    Real.besselSexticDiag (a : ℤ) (a : ℤ) (b : ℤ) ≤
      (lookupPair ubPair36 a b : ℝ) / 10 ^ 6 := by
  have hc0 : checkPairRowsBatch lightNodes101 (toIndexedRows 0 ubPairMat0) = true :=
    by decide +kernel
  have hc1 : checkPairRowsBatch lightNodes101 (toIndexedRows 12 ubPairMat1) = true :=
    by decide +kernel
  have hc2 : checkPairRowsBatch lightNodes101 (toIndexedRows 24 ubPairMat2) = true :=
    by decide +kernel
  have hs0 := checkPairRowsBatch_sound valid_lightNodes101 length_lightNodes101 _ hc0
  have hs1 := checkPairRowsBatch_sound valid_lightNodes101 length_lightNodes101 _ hc1
  have hs2 := checkPairRowsBatch_sound valid_lightNodes101 length_lightNodes101 _ hc2
  have hlen_rows : (List.range 36).all (fun a ↦ decide ((ubPair36.getD a []).length = 36)) =
      true := by decide +kernel
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hlen_rows
  have hl0 : ubPairMat0.length = 12 := by decide +kernel
  have hl1 : ubPairMat1.length = 12 := by decide +kernel
  have hl2 : ubPairMat2.length = 12 := by decide +kernel
  intro a ha b hb
  have hget : lookupPair ubPair36 a b = (ubPair36.getD a []).getD b 0 :=
    getD_eq_of_length_eq_36 (ubPair36.getD a []) (hlen_rows a ha) hb
  rw [hget]
  by_cases ha12 : a < 12
  · rw [show ubPair36.getD a [] = ubPairMat0.getD a [] from
      getD_append3_0 ubPairMat0 ubPairMat1 ubPairMat2 [] hl0 ha12]
    exact hs0 (a, ubPairMat0.getD a [])
      (by simpa using mem_toIndexedRows_getD 0 ubPairMat0 (hl0 ▸ ha12)) b hb
  · by_cases ha24 : a < 24
    · have hi : a - 12 < 12 := Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp ha12) ha24
      have hi' : a - 12 < ubPairMat1.length := by rw [hl1]; exact hi
      have hadd : 12 + (a - 12) = a := Nat.add_sub_of_le (Nat.not_lt.mp ha12)
      rw [show ubPair36.getD a [] = ubPairMat1.getD (a - 12) [] from
        getD_append3_1 ubPairMat0 ubPairMat1 ubPairMat2 [] hl0 hl1 ha12 ha24]
      have hm := mem_toIndexedRows_getD 12 ubPairMat1 hi'
      rw [hadd] at hm
      exact hs1 (a, ubPairMat1.getD (a - 12) []) hm b hb
    · have hi : a - 24 < 12 := Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp ha24) ha
      have hi' : a - 24 < ubPairMat2.length := by rw [hl2]; exact hi
      have hadd : 24 + (a - 24) = a := Nat.add_sub_of_le (Nat.not_lt.mp ha24)
      rw [show ubPair36.getD a [] = ubPairMat2.getD (a - 24) [] from
        getD_append3_2 ubPairMat0 ubPairMat1 ubPairMat2 [] hl0 hl1 ha24 ha]
      have hm := mem_toIndexedRows_getD 24 ubPairMat2 hi'
      rw [hadd] at hm
      exact hs2 (a, ubPairMat2.getD (a - 24) []) hm b hb

/-- Certified upper bound `besselSexticDiag m m k ≤ 184 / 10000` for `19 ≤ m ≤ 35` and
`1 ≤ k < m`. -/
theorem besselSexticDiag_pair_le_of_19_le_35 {m k : ℕ} (hm19 : 19 ≤ m) (hm35 : m ≤ 35)
    (hk1 : 1 ≤ k) (hkm : k < m) :
    Real.besselSexticDiag (m : ℤ) (m : ℤ) (k : ℤ) ≤ 184 / 10000 := by
  have hm_idx : m - 19 < 17 := by omega
  have hk_idx : k - 1 < m - 19 + 19 - 1 := by omega
  have hm_eq : m - 19 + 19 = m := by omega
  have hk_eq : k - 1 + 1 = k := by omega
  have hm_lt : m < 36 := by omega
  have hk_lt : k < 36 := by omega
  have hchk : ((List.range 17).all fun i ↦
      let m' := i + 19
      (List.range (m' - 1)).all fun j ↦
        decide (lookupPair ubPair36 m' (j + 1) ≤ 18400)) = true := by decide +kernel
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hchk
  have hle := hchk (m - 19) hm_idx (k - 1) hk_idx
  rw [hm_eq, hk_eq] at hle
  have hub := ubPair36_sound m hm_lt k hk_lt
  have hleR : (lookupPair ubPair36 m k : ℝ) ≤ 18400 := by exact_mod_cast hle
  linarith

private def direct3DTriples : List ((ℕ × ℕ × ℕ) × ℕ) := [
  ((2, 1, 0), 16596), ((3, 1, 0), 11709), ((3, 2, 1), 15529), ((4, 1, 0), 9228),
  ((4, 2, 1), 10603), ((4, 3, 0), 17852), ((4, 3, 2), 14848), ((5, 1, 0), 8037),
  ((5, 3, 0), 12470), ((5, 3, 1), 15770), ((5, 3, 2), 10372), ((5, 4, 0), 13145),
  ((5, 4, 1), 17827), ((5, 4, 2), 15244), ((5, 4, 3), 14536), ((6, 5, 0), 15566),
  ((6, 5, 2), 16464), ((6, 5, 3), 13189), ((6, 5, 4), 13963), ((7, 6, 5), 13696)
]

private lemma checkAll2DUpTo35_ubPair36 : checkAll2DUpTo35 ubPair36 = true :=
  by decide +kernel

/-- Certified general 2D ratio bound `10 < sexticF n n m` for `1 ≤ n, m ≤ 35` (`n ≠ m`
and `(n, m) ∉ {(1, 2), (2, 1), (2, 3)}`). -/
theorem sexticF_2d_le_35_gt_10 {n m : ℕ} (hn1 : 1 ≤ n) (hn35 : n ≤ 35) (hm1 : 1 ≤ m)
    (hm35 : m ≤ 35) (hne : n ≠ m) (h12 : (n, m) ≠ (1, 2)) (h21 : (n, m) ≠ (2, 1))
    (h23 : (n, m) ≠ (2, 3)) : (10 : ℝ) < sexticF n n m :=
  (sexticF_2d_upTo35_of_check besselSexticDiag_zero_gt ubPair36_sound
    checkAll2DUpTo35_ubPair36).1 n m hn1 hn35 hm1 hm35 hne h12 h21 h23

/-- Certified lacunary 2D ratio bound `13.2 < sexticF n n m` for `1 ≤ n, m ≤ 35` with
`(n, m) ≠ (4, 1)`. -/
theorem sexticF_2d_le_35_lac_gt_132 {n m : ℕ} (hn1 : 1 ≤ n) (hn35 : n ≤ 35)
    (hm1 : 1 ≤ m) (hm35 : m ≤ 35) (hlac : 3 * m < n ∨ 3 * n < m)
    (h41 : (n, m) ≠ (4, 1)) : (132 / 10 : ℝ) < sexticF n n m :=
  (sexticF_2d_upTo35_of_check besselSexticDiag_zero_gt ubPair36_sound
    checkAll2DUpTo35_ubPair36).2 n m hn1 hn35 hm1 hm35 hlac h41

private lemma checkTriples102Batch_direct3DTriples :
    checkTriples102Batch lightNodes101 direct3DTriples = true :=
  by decide +kernel

private lemma checkAll3DUpTo35_ubPair36 :
    checkAll3DUpTo35 ubPair36 direct3DTriples = true :=
  by decide +kernel

/-- Certified general 3D ratio bound `18 < sexticF n m k` for `0 ≤ k < m < n ≤ 35`
(`(n, m, k) ≠ (3, 2, 0)`). -/
theorem sexticF_3d_le_35_gt_18 {n m k : ℕ} (hk : k < m) (hm : m < n) (hn : n ≤ 35)
    (hne : (n, m, k) ≠ (3, 2, 0)) : (18 : ℝ) < sexticF n m k :=
  (sexticF_3d_upTo35_of_check besselSexticDiag_zero_gt ubPair36_sound
    (checkTriples102Batch_sound valid_lightNodes101 length_lightNodes101 direct3DTriples
      checkTriples102Batch_direct3DTriples)
    sexticF_4_2_0_gt_18 sexticF_4_3_1_gt_18 checkAll3DUpTo35_ubPair36).1 n m k hk hm hn hne

/-- Certified lacunary 3D ratio bound `21 < sexticF n m k` for `0 ≤ k < m` and
`3 * m < n ≤ 35` with `k = 0 ∨ 3 * k < m`. -/
theorem sexticF_3d_le_35_lac_gt_21 {n m k : ℕ} (hk : k < m) (hm3 : 3 * m < n)
    (hn : n ≤ 35) (hkm : k = 0 ∨ 3 * k < m) : (21 : ℝ) < sexticF n m k :=
  (sexticF_3d_upTo35_of_check besselSexticDiag_zero_gt ubPair36_sound
    (checkTriples102Batch_sound valid_lightNodes101 length_lightNodes101 direct3DTriples
      checkTriples102Batch_direct3DTriples)
    sexticF_4_2_0_gt_18 sexticF_4_3_1_gt_18 checkAll3DUpTo35_ubPair36).2 n m k hk hm3 hn hkm

end Papers.arxiv_2510_20934
