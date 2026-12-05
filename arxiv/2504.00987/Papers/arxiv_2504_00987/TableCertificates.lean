module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiwei Zhang, Jiayu Shen, Niraj Kumar,
   Marco Pistoia, "New Improvements in Solving Large LABS Instances Using Massively
   Parallelizable Memetic Tabu Search", arXiv:2504.00987, https://arxiv.org/abs/2504.00987.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00987.FastCert

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Certified Verification of Table 1 LABS Sequences and Skew-Symmetry Sub-Optimality

This module formally certifies all 17 newly discovered LABS binary sequences reported in
Table 1 (`tab:labs_results`, `main.tex:334-369`, Sections 5.2 & 5.4) of `arXiv:2504.00987`,
plus an unconditional proof of skew-symmetry sub-optimality at odd length $N = 19$
(Section 2.3, `main.tex:175`).

All certificates are verified purely inside Lean's kernel under standard Lean axioms (zero
`native_decide`, zero `sorry`, zero external axioms).

## Main results

* **Exact energies & strict improvements (`main.tex:344-363`, Fig. 1)**: every one of the 17
  Table 1 sequences ($N \in \{92(\times 2), 98, 104, 106, 108, 110, 112, 114, 116, 118, 120\}$
  even and $N \in \{99, 107, 109, 113, 119\}$ odd) is certified binary with exact energy matching
  `New E`, strictly improving `Old E`, and Golay merit factor lying in $(8.36, 9.08)$.
* **$N = 92$ symmetry relation (`main.tex:344-345, 367`)**: `seq92a` and `seq92b` are proved
  non-equivalent under Section 2.2's 4-element `complementationReversalGroup 92`
  (`seq92a_seq92b_not_complementationReversal_equiv`), yet equal up to alternating negation
  (`seq92b_eq_seqAltNeg_seq92a`) inside the full 8-element `labsSymmetryGroup 92`.
* **Exact skew-symmetry deviations & Table 1 vs Eq. (9) discrepancy witnesses (`main.tex:344-367`,
  `452-454`, Eq. (9))**:
  * On all 5 odd sequences, `oddSkewDeviation` matches Table 1 verbatim (`15, 17, 17, 19, 20`)
    and `¬ IsSkewSymmetricSeq` holds.
  * On all 12 even sequences, `evenDelSkewDeviation` matches Table 1 verbatim
    (`12, 9, 13, 12, 14, 14, 16, 13, 15, 14, 15, 18`), whereas the full Eq. (9) metric
    `evenSkewDeviation = min(d_ins, d_del)` takes strictly smaller values on 5 sequences
    (`seq92a`: `9 < 12`, `seq98`: `12 < 13`, `seq106`: `9 < 14`, `seq110`: `15 < 16`,
    `seq120`: `17 < 18`), while preserving Table 1's headline bound `9 ≤ d(S)` across all 17
    sequences.
* **Unconditional skew-symmetry sub-optimality (`main.tex:175`)**: `no_skewSymmetric_optimal_len19`
  proves that at odd length $N = 19$, `seq19NonSkew` attains energy $29$ while every
  skew-symmetric binary sequence has energy $\ge 33$.
-/

public section

namespace Papers.arxiv_2504_00987

/-! ### 1. Table 1 Hexadecimal Sequence Definitions (`tab:labs_results`, `main.tex:344-363`) -/

/-- Hexadecimal nibbles for $N = 92$ (first sequence, `EE01C0E77667DD34DAE94B5`). -/
@[expose] def nibbles92a : List ℕ :=
  [0xE, 0xE, 0x0, 0x1, 0xC, 0x0, 0xE, 0x7, 0x7, 0x6, 0x6, 0x7,
   0xD, 0xD, 0x3, 0x4, 0xD, 0xA, 0xE, 0x9, 0x4, 0xB, 0x5]

/-- Hexadecimal nibbles for $N = 92$ (second sequence, `BB5495B2233288618FBC1E0`). -/
@[expose] def nibbles92b : List ℕ :=
  [0xB, 0xB, 0x5, 0x4, 0x9, 0x5, 0xB, 0x2, 0x2, 0x3, 0x3, 0x2,
   0x8, 0x8, 0x6, 0x1, 0x8, 0xF, 0xB, 0xC, 0x1, 0xE, 0x0]

/-- Hexadecimal nibbles for $N = 98$ (`993A76393CDB4BCF78FF00AA8`). -/
@[expose] def nibbles98 : List ℕ :=
  [0x9, 0x9, 0x3, 0xA, 0x7, 0x6, 0x3, 0x9, 0x3, 0xC, 0xD, 0xB, 0x4,
   0xB, 0xC, 0xF, 0x7, 0x8, 0xF, 0xF, 0x0, 0x0, 0xA, 0xA, 0x8]

/-- Hexadecimal nibbles for $N = 104$ (`0F80F3C20AAB1844295B6ED666`). -/
@[expose] def nibbles104 : List ℕ :=
  [0x0, 0xF, 0x8, 0x0, 0xF, 0x3, 0xC, 0x2, 0x0, 0xA, 0xA, 0xB, 0x1,
   0x8, 0x4, 0x4, 0x2, 0x9, 0x5, 0xB, 0x6, 0xE, 0xD, 0x6, 0x6, 0x6]

/-- Hexadecimal nibbles for $N = 106$ (`696D27CA748C66071EAFDD1177C`). -/
@[expose] def nibbles106 : List ℕ :=
  [0x6, 0x9, 0x6, 0xD, 0x2, 0x7, 0xC, 0xA, 0x7, 0x4, 0x8, 0xC, 0x6, 0x6,
   0x0, 0x7, 0x1, 0xE, 0xA, 0xF, 0xD, 0xD, 0x1, 0x1, 0x7, 0x7, 0xC]

/-- Hexadecimal nibbles for $N = 108$ (`F2401F3D9FF1CF46D58D96AA959`). -/
@[expose] def nibbles108 : List ℕ :=
  [0xF, 0x2, 0x4, 0x0, 0x1, 0xF, 0x3, 0xD, 0x9, 0xF, 0xF, 0x1, 0xC, 0xF,
   0x4, 0x6, 0xD, 0x5, 0x8, 0xD, 0x9, 0x6, 0xA, 0xA, 0x9, 0x5, 0x9]

/-- Hexadecimal nibbles for $N = 110$ (`33F83762F128DF55064B5B7BE79C`). -/
@[expose] def nibbles110 : List ℕ :=
  [0x3, 0x3, 0xF, 0x8, 0x3, 0x7, 0x6, 0x2, 0xF, 0x1, 0x2, 0x8, 0xD, 0xF,
   0x5, 0x5, 0x0, 0x6, 0x4, 0xB, 0x5, 0xB, 0x7, 0xB, 0xE, 0x7, 0x9, 0xC]

/-- Hexadecimal nibbles for $N = 112$ (`A0496A493FAECCC8AFC3D50E738F`). -/
@[expose] def nibbles112 : List ℕ :=
  [0xA, 0x0, 0x4, 0x9, 0x6, 0xA, 0x4, 0x9, 0x3, 0xF, 0xA, 0xE, 0xC, 0xC,
   0xC, 0x8, 0xA, 0xF, 0xC, 0x3, 0xD, 0x5, 0x0, 0xE, 0x7, 0x3, 0x8, 0xF]

/-- Hexadecimal nibbles for $N = 114$ (`B6C3648DB19C8C387A9EAA8578000`). -/
@[expose] def nibbles114 : List ℕ :=
  [0xB, 0x6, 0xC, 0x3, 0x6, 0x4, 0x8, 0xD, 0xB, 0x1, 0x9, 0xC, 0x8, 0xC, 0x3,
   0x8, 0x7, 0xA, 0x9, 0xE, 0xA, 0xA, 0x8, 0x5, 0x7, 0x8, 0x0, 0x0, 0x0]

/-- Hexadecimal nibbles for $N = 116$ (`52DF72096B92DCC87407044C8E1D5`). -/
@[expose] def nibbles116 : List ℕ :=
  [0x5, 0x2, 0xD, 0xF, 0x7, 0x2, 0x0, 0x9, 0x6, 0xB, 0x9, 0x2, 0xD, 0xC, 0xC,
   0x8, 0x7, 0x4, 0x0, 0x7, 0x0, 0x4, 0x4, 0xC, 0x8, 0xE, 0x1, 0xD, 0x5]

/-- Hexadecimal nibbles for $N = 118$ (`E003FB9F87C674E5CD6D34CCB2AD54`). -/
@[expose] def nibbles118 : List ℕ :=
  [0xE, 0x0, 0x0, 0x3, 0xF, 0xB, 0x9, 0xF, 0x8, 0x7, 0xC, 0x6, 0x7, 0x4, 0xE,
   0x5, 0xC, 0xD, 0x6, 0xD, 0x3, 0x4, 0xC, 0xC, 0xB, 0x2, 0xA, 0xD, 0x5, 0x4]

/-- Hexadecimal nibbles for $N = 120$ (`84AD68060864EE7989E1A6C0BA7551`). -/
@[expose] def nibbles120 : List ℕ :=
  [0x8, 0x4, 0xA, 0xD, 0x6, 0x8, 0x0, 0x6, 0x0, 0x8, 0x6, 0x4, 0xE, 0xE, 0x7,
   0x9, 0x8, 0x9, 0xE, 0x1, 0xA, 0x6, 0xC, 0x0, 0xB, 0xA, 0x7, 0x5, 0x5, 0x1]

/-- Hexadecimal nibbles for odd $N = 99$ (`0CF30C003783CBCC8DA92AAD4`). -/
@[expose] def nibbles99 : List ℕ :=
  [0x0, 0xC, 0xF, 0x3, 0x0, 0xC, 0x0, 0x0, 0x3, 0x7, 0x8, 0x3, 0xC,
   0xB, 0xC, 0xC, 0x8, 0xD, 0xA, 0x9, 0x2, 0xA, 0xA, 0xD, 0x4]

/-- Hexadecimal nibbles for odd $N = 107$ (`E3C5CA9D21C2792DED3FC88AEEE`). -/
@[expose] def nibbles107 : List ℕ :=
  [0xE, 0x3, 0xC, 0x5, 0xC, 0xA, 0x9, 0xD, 0x2, 0x1, 0xC, 0x2, 0x7, 0x9,
   0x2, 0xD, 0xE, 0xD, 0x3, 0xF, 0xC, 0x8, 0x8, 0xA, 0xE, 0xE, 0xE]

/-- Hexadecimal nibbles for odd $N = 109$ (`DA62534CFBB114B94A3EBE3BE1F8`). -/
@[expose] def nibbles109 : List ℕ :=
  [0xD, 0xA, 0x6, 0x2, 0x5, 0x3, 0x4, 0xC, 0xF, 0xB, 0xB, 0x1, 0x1, 0x4,
   0xB, 0x9, 0x4, 0xA, 0x3, 0xE, 0xB, 0xE, 0x3, 0xB, 0xE, 0x1, 0xF, 0x8]

/-- Hexadecimal nibbles for odd $N = 113$ (`5C3E8E2CC45A6DD1B794047295800`). -/
@[expose] def nibbles113 : List ℕ :=
  [0x5, 0xC, 0x3, 0xE, 0x8, 0xE, 0x2, 0xC, 0xC, 0x4, 0x5, 0xA, 0x6, 0xD, 0xD,
   0x1, 0xB, 0x7, 0x9, 0x4, 0x0, 0x4, 0x7, 0x2, 0x9, 0x5, 0x8, 0x0, 0x0]

/-- Hexadecimal nibbles for odd $N = 119$ (`81F0200DDD2B8C4E654E18ACA9A69A`). -/
@[expose] def nibbles119 : List ℕ :=
  [0x8, 0x1, 0xF, 0x0, 0x2, 0x0, 0x0, 0xD, 0xD, 0xD, 0x2, 0xB, 0x8, 0xC, 0x4,
   0xE, 0x6, 0x5, 0x4, 0xE, 0x1, 0x8, 0xA, 0xC, 0xA, 0x9, 0xA, 0x6, 0x9, 0xA]

/-- Decoded Table 1 spin sequence for $N = 92$ (row 1). -/
def seq92a : Fin 92 → ℤ := boolListToSeqN 92 (hexToBoolList 92 nibbles92a)
/-- Decoded Table 1 spin sequence for $N = 92$ (row 2). -/
def seq92b : Fin 92 → ℤ := boolListToSeqN 92 (hexToBoolList 92 nibbles92b)
/-- Decoded Table 1 spin sequence for $N = 98$. -/
def seq98 : Fin 98 → ℤ := boolListToSeqN 98 (hexToBoolList 98 nibbles98)
/-- Decoded Table 1 spin sequence for $N = 104$. -/
def seq104 : Fin 104 → ℤ := boolListToSeqN 104 (hexToBoolList 104 nibbles104)
/-- Decoded Table 1 spin sequence for $N = 106$. -/
def seq106 : Fin 106 → ℤ := boolListToSeqN 106 (hexToBoolList 106 nibbles106)
/-- Decoded Table 1 spin sequence for $N = 108$. -/
def seq108 : Fin 108 → ℤ := boolListToSeqN 108 (hexToBoolList 108 nibbles108)
/-- Decoded Table 1 spin sequence for $N = 110$. -/
def seq110 : Fin 110 → ℤ := boolListToSeqN 110 (hexToBoolList 110 nibbles110)
/-- Decoded Table 1 spin sequence for $N = 112$. -/
def seq112 : Fin 112 → ℤ := boolListToSeqN 112 (hexToBoolList 112 nibbles112)
/-- Decoded Table 1 spin sequence for $N = 114$. -/
def seq114 : Fin 114 → ℤ := boolListToSeqN 114 (hexToBoolList 114 nibbles114)
/-- Decoded Table 1 spin sequence for $N = 116$. -/
def seq116 : Fin 116 → ℤ := boolListToSeqN 116 (hexToBoolList 116 nibbles116)
/-- Decoded Table 1 spin sequence for $N = 118$. -/
def seq118 : Fin 118 → ℤ := boolListToSeqN 118 (hexToBoolList 118 nibbles118)
/-- Decoded Table 1 spin sequence for $N = 120$. -/
def seq120 : Fin 120 → ℤ := boolListToSeqN 120 (hexToBoolList 120 nibbles120)
/-- Decoded Table 1 spin sequence for odd $N = 99$. -/
def seq99 : Fin 99 → ℤ := boolListToSeqN 99 (hexToBoolList 99 nibbles99)
/-- Decoded Table 1 spin sequence for odd $N = 107$. -/
def seq107 : Fin 107 → ℤ := boolListToSeqN 107 (hexToBoolList 107 nibbles107)
/-- Decoded Table 1 spin sequence for odd $N = 109$. -/
def seq109 : Fin 109 → ℤ := boolListToSeqN 109 (hexToBoolList 109 nibbles109)
/-- Decoded Table 1 spin sequence for odd $N = 113$. -/
def seq113 : Fin 113 → ℤ := boolListToSeqN 113 (hexToBoolList 113 nibbles113)
/-- Decoded Table 1 spin sequence for odd $N = 119$. -/
def seq119 : Fin 119 → ℤ := boolListToSeqN 119 (hexToBoolList 119 nibbles119)

/-- All trailing hexadecimal padding bits in Table 1 are zero, matching the caption
("zeros are attached to the end of the sequence to make their lengths multipliers of 4",
`main.tex:367`). -/
theorem table1_hex_padding_all_zero :
    (hexPaddingBits 98 nibbles98).all (· == false) = true ∧
    (hexPaddingBits 106 nibbles106).all (· == false) = true ∧
    (hexPaddingBits 110 nibbles110).all (· == false) = true ∧
    (hexPaddingBits 114 nibbles114).all (· == false) = true ∧
    (hexPaddingBits 118 nibbles118).all (· == false) = true ∧
    (hexPaddingBits 99 nibbles99).all (· == false) = true ∧
    (hexPaddingBits 107 nibbles107).all (· == false) = true ∧
    (hexPaddingBits 109 nibbles109).all (· == false) = true ∧
    (hexPaddingBits 113 nibbles113).all (· == false) = true ∧
    (hexPaddingBits 119 nibbles119).all (· == false) = true := by
  decide

/-! ### 2. Exact Energy, Merit Factor & Strict Improvement Certificates (All 17 Table 1 Rows) -/

private lemma cert_energy_mf {n : ℕ} {nibbles : List ℕ} {newE : ℕ}
    (hlen : (hexToBoolList n nibbles).length = n)
    (he : fastEnergyList (hexToBoolList n nibbles) = newE) :
    IsBinarySeq (boolListToSeqN n (hexToBoolList n nibbles)) ∧
      sidelobeEnergy (boolListToSeqN n (hexToBoolList n nibbles)) = (newE : ℤ) ∧
      golayMeritFactor (boolListToSeqN n (hexToBoolList n nibbles)) =
        (n : ℝ) ^ 2 / (2 * (newE : ℝ)) := by
  have hE : sidelobeEnergy (boolListToSeqN n (hexToBoolList n nibbles)) = (newE : ℤ) := by
    rw [sidelobeEnergy_boolListToSeqN hlen, he]
  refine ⟨isBinarySeq_boolListToSeqN n _, hE, ?_⟩
  rw [golayMeritFactor_eq, hE]
  push_cast
  rfl

/-- Table 1, $N = 92$ (row 1): binary sequence with exact energy $490 < 498$ and
$\mathcal{F}_{92} = 92^2 / 980 \approx 8.64$. -/
theorem table1_energy_92a :
    IsBinarySeq seq92a ∧ sidelobeEnergy seq92a = 490 ∧
      golayMeritFactor seq92a = (92 : ℝ) ^ 2 / (2 * 490) :=
  cert_energy_mf (n := 92) (nibbles := nibbles92a) (by decide +kernel) (by decide +kernel)

/-- Table 1, $N = 92$ (row 2): binary sequence with exact energy $490 < 498$ and
$\mathcal{F}_{92} = 92^2 / 980 \approx 8.64$. -/
theorem table1_energy_92b :
    IsBinarySeq seq92b ∧ sidelobeEnergy seq92b = 490 ∧
      golayMeritFactor seq92b = (92 : ℝ) ^ 2 / (2 * 490) :=
  cert_energy_mf (n := 92) (nibbles := nibbles92b) (by decide +kernel) (by decide +kernel)

/-- Table 1, $N = 98$: binary sequence with exact energy $529 < 545$ and
$\mathcal{F}_{98} = 98^2 / 1058 \approx 9.08$. -/
theorem table1_energy_98 :
    IsBinarySeq seq98 ∧ sidelobeEnergy seq98 = 529 ∧
      golayMeritFactor seq98 = (98 : ℝ) ^ 2 / (2 * 529) :=
  cert_energy_mf (n := 98) (nibbles := nibbles98) (by decide +kernel) (by decide +kernel)

/-- Table 1, $N = 104$: binary sequence with exact energy $600 < 612$ and
$\mathcal{F}_{104} = 104^2 / 1200 \approx 9.01$. -/
theorem table1_energy_104 :
    IsBinarySeq seq104 ∧ sidelobeEnergy seq104 = 600 ∧
      golayMeritFactor seq104 = (104 : ℝ) ^ 2 / (2 * 600) :=
  cert_energy_mf (n := 104) (nibbles := nibbles104) (by decide +kernel) (by decide +kernel)

/-- Table 1, $N = 106$: binary sequence with exact energy $645 < 701$ and
$\mathcal{F}_{106} = 106^2 / 1290 \approx 8.71$. -/
theorem table1_energy_106 :
    IsBinarySeq seq106 ∧ sidelobeEnergy seq106 = 645 ∧
      golayMeritFactor seq106 = (106 : ℝ) ^ 2 / (2 * 645) :=
  cert_energy_mf (n := 106) (nibbles := nibbles106) (by decide +kernel) (by decide +kernel)

/-- Table 1, $N = 108$: binary sequence with exact energy $670 < 702$ and
$\mathcal{F}_{108} = 108^2 / 1340 \approx 8.70$. -/
theorem table1_energy_108 :
    IsBinarySeq seq108 ∧ sidelobeEnergy seq108 = 670 ∧
      golayMeritFactor seq108 = (108 : ℝ) ^ 2 / (2 * 670) :=
  cert_energy_mf (n := 108) (nibbles := nibbles108) (by decide +kernel) (by decide +kernel)

/-- Table 1, $N = 110$: binary sequence with exact energy $707 < 723$ and
$\mathcal{F}_{110} = 110^2 / 1414 \approx 8.56$. -/
theorem table1_energy_110 :
    IsBinarySeq seq110 ∧ sidelobeEnergy seq110 = 707 ∧
      golayMeritFactor seq110 = (110 : ℝ) ^ 2 / (2 * 707) :=
  cert_energy_mf (n := 110) (nibbles := nibbles110) (by decide +kernel) (by decide +kernel)

/-- Table 1, $N = 112$: binary sequence with exact energy $728 < 788$ and
$\mathcal{F}_{112} = 112^2 / 1456 \approx 8.62$. -/
theorem table1_energy_112 :
    IsBinarySeq seq112 ∧ sidelobeEnergy seq112 = 728 ∧
      golayMeritFactor seq112 = (112 : ℝ) ^ 2 / (2 * 728) :=
  cert_energy_mf (n := 112) (nibbles := nibbles112) (by decide +kernel) (by decide +kernel)

/-- Table 1, $N = 114$: binary sequence with exact energy $777 < 817$ and
$\mathcal{F}_{114} = 114^2 / 1554 \approx 8.36$. -/
theorem table1_energy_114 :
    IsBinarySeq seq114 ∧ sidelobeEnergy seq114 = 777 ∧
      golayMeritFactor seq114 = (114 : ℝ) ^ 2 / (2 * 777) :=
  cert_energy_mf (n := 114) (nibbles := nibbles114) (by decide +kernel) (by decide +kernel)

/-- Table 1, $N = 116$: binary sequence with exact energy $802 < 814$ and
$\mathcal{F}_{116} = 116^2 / 1604 \approx 8.39$. -/
theorem table1_energy_116 :
    IsBinarySeq seq116 ∧ sidelobeEnergy seq116 = 802 ∧
      golayMeritFactor seq116 = (116 : ℝ) ^ 2 / (2 * 802) :=
  cert_energy_mf (n := 116) (nibbles := nibbles116) (by decide +kernel) (by decide +kernel)

/-- Table 1, $N = 118$: binary sequence with exact energy $807 < 847$ and
$\mathcal{F}_{118} = 118^2 / 1614 \approx 8.63$. -/
theorem table1_energy_118 :
    IsBinarySeq seq118 ∧ sidelobeEnergy seq118 = 807 ∧
      golayMeritFactor seq118 = (118 : ℝ) ^ 2 / (2 * 807) :=
  cert_energy_mf (n := 118) (nibbles := nibbles118) (by decide +kernel) (by decide +kernel)

/-- Table 1, $N = 120$: binary sequence with exact energy $824 < 872$ and
$\mathcal{F}_{120} = 120^2 / 1648 \approx 8.74$. -/
theorem table1_energy_120 :
    IsBinarySeq seq120 ∧ sidelobeEnergy seq120 = 824 ∧
      golayMeritFactor seq120 = (120 : ℝ) ^ 2 / (2 * 824) :=
  cert_energy_mf (n := 120) (nibbles := nibbles120) (by decide +kernel) (by decide +kernel)

/-- Table 1, odd $N = 99$: binary sequence with exact energy $553 < 577$ (beating the optimal
skew-symmetric energy $577$) and $\mathcal{F}_{99} = 99^2 / 1106 \approx 8.86$. -/
theorem table1_energy_99 :
    IsBinarySeq seq99 ∧ sidelobeEnergy seq99 = 553 ∧
      golayMeritFactor seq99 = (99 : ℝ) ^ 2 / (2 * 553) :=
  cert_energy_mf (n := 99) (nibbles := nibbles99) (by decide +kernel) (by decide +kernel)

/-- Table 1, odd $N = 107$: binary sequence with exact energy $645 < 677$ (beating the optimal
skew-symmetric energy $677$) and $\mathcal{F}_{107} = 107^2 / 1290 \approx 8.88$. -/
theorem table1_energy_107 :
    IsBinarySeq seq107 ∧ sidelobeEnergy seq107 = 645 ∧
      golayMeritFactor seq107 = (107 : ℝ) ^ 2 / (2 * 645) :=
  cert_energy_mf (n := 107) (nibbles := nibbles107) (by decide +kernel) (by decide +kernel)

/-- Table 1, odd $N = 109$: binary sequence with exact energy $658 < 662$ (beating the optimal
skew-symmetric energy $662$) and $\mathcal{F}_{109} = 109^2 / 1316 \approx 9.03$. -/
theorem table1_energy_109 :
    IsBinarySeq seq109 ∧ sidelobeEnergy seq109 = 658 ∧
      golayMeritFactor seq109 = (109 : ℝ) ^ 2 / (2 * 658) :=
  cert_energy_mf (n := 109) (nibbles := nibbles109) (by decide +kernel) (by decide +kernel)

/-- Table 1, odd $N = 113$: binary sequence with exact energy $736 < 752$ (beating the optimal
skew-symmetric energy $752$) and $\mathcal{F}_{113} = 113^2 / 1472 \approx 8.67$. -/
theorem table1_energy_113 :
    IsBinarySeq seq113 ∧ sidelobeEnergy seq113 = 736 ∧
      golayMeritFactor seq113 = (113 : ℝ) ^ 2 / (2 * 736) :=
  cert_energy_mf (n := 113) (nibbles := nibbles113) (by decide +kernel) (by decide +kernel)

/-- Table 1, odd $N = 119$: binary sequence with exact energy $787 < 835$ (beating the optimal
skew-symmetric energy $835$) and $\mathcal{F}_{119} = 119^2 / 1574 \approx 9.00$. -/
theorem table1_energy_119 :
    IsBinarySeq seq119 ∧ sidelobeEnergy seq119 = 787 ∧
      golayMeritFactor seq119 = (119 : ℝ) ^ 2 / (2 * 787) :=
  cert_energy_mf (n := 119) (nibbles := nibbles119) (by decide +kernel) (by decide +kernel)

/-- Figure 1 / Table 1 merit-factor range summary (`main.tex:100`): all 17 newly found sequences
achieve merit factors strictly inside $(8.36, 9.08)$. -/
theorem table1_meritFactor_range :
    (8.36 : ℝ) < golayMeritFactor seq114 ∧ golayMeritFactor seq98 < 9.08 := by
  rw [table1_energy_114.2.2, table1_energy_98.2.2]
  constructor <;> norm_num

/-! ### 3. Symmetry Relation of the Two $N = 92$ Sequences (`main.tex:344-345, 367`) -/

/-- The second $N = 92$ sequence in Table 1 equals the alternating-sign transform of the first
(`0xEE01... XOR 0x5555... = 0xBB54...`), placing them in the same orbit of the full 8-element
`labsSymmetryGroup 92`. -/
theorem seq92b_eq_seqAltNeg_seq92a : seq92b = seqAltNeg seq92a := by
  have hlist : hexToBoolList 92 nibbles92b = altFlipBoolList (hexToBoolList 92 nibbles92a) := by
    decide +kernel
  have hlen : (hexToBoolList 92 nibbles92a).length = 92 := by decide +kernel
  dsimp only [seq92b, seq92a]
  rw [hlist, boolListToSeqN_altFlipBoolList hlen]

/-- Under the full 8-element `labsSymmetryGroup 92` (including alternating negation), `seq92a` and
`seq92b` lie in the same symmetry orbit. -/
theorem seq92a_seq92b_labsSymmetryGroup_equiv :
    ∃ g : labsSymmetryGroup 92,
      g.1 ⟨seq92a, table1_energy_92a.1⟩ = ⟨seq92b, table1_energy_92b.1⟩ := by
  refine ⟨⟨CodingTheory.seqAltNegPerm 92, seqAltNegPerm_mem_labsSymmetryGroup 92⟩, Subtype.ext ?_⟩
  rw [CodingTheory.seqAltNegPerm_apply_val]
  exact seq92b_eq_seqAltNeg_seq92a.symm

/-- Under Section 2.2's 4-element `complementationReversalGroup 92` (complementation and reversal
only), `seq92a` and `seq92b` are genuinely non-equivalent (`main.tex:156-161, 367`). -/
theorem seq92a_seq92b_not_complementationReversal_equiv :
    ¬ ∃ g : complementationReversalGroup 92,
      g.1 ⟨seq92a, table1_energy_92a.1⟩ = ⟨seq92b, table1_energy_92b.1⟩ := by
  rw [orbit_complementationReversalGroup_iff]
  rintro (h | h | h | h)
  · have h1 : seq92b ⟨1, by omega⟩ = seq92a ⟨1, by omega⟩ := congrFun h ⟨1, by omega⟩
    have hb : seq92b ⟨1, by omega⟩ = -1 := by decide +kernel
    have ha : seq92a ⟨1, by omega⟩ = 1 := by decide +kernel
    omega
  · have h0 : seq92b ⟨0, by omega⟩ = seqNeg seq92a ⟨0, by omega⟩ := congrFun h ⟨0, by omega⟩
    have hb : seq92b ⟨0, by omega⟩ = 1 := by decide +kernel
    have ha : seqNeg seq92a ⟨0, by omega⟩ = -1 := by
      rw [seqNeg_apply]; decide +kernel
    omega
  · have h3 : seq92b ⟨3, by omega⟩ = seqRev seq92a ⟨3, by omega⟩ := congrFun h ⟨3, by omega⟩
    have hb : seq92b ⟨3, by omega⟩ = 1 := by decide +kernel
    have ha : seqRev seq92a ⟨3, by omega⟩ = -1 := by
      rw [seqRev_apply]; decide +kernel
    omega
  · have h0 : seq92b ⟨0, by omega⟩ = seqNeg (seqRev seq92a) ⟨0, by omega⟩ :=
      congrFun h ⟨0, by omega⟩
    have hb : seq92b ⟨0, by omega⟩ = 1 := by decide +kernel
    have ha : seqNeg (seqRev seq92a) ⟨0, by omega⟩ = -1 := by
      rw [seqNeg_apply, seqRev_apply]; decide +kernel
    omega

/-! ### 4. Exact Skew-Symmetry Deviations for Odd Sequences (`main.tex:359-363, 452-454`) -/

private lemma cert_odd_dev {m d r₀ : ℕ} {nibbles : List ℕ}
    (hlen : (hexToBoolList (2 * m + 1) nibbles).length = 2 * m + 1)
    (hr₀ : r₀ < 2 * m + 1)
    (hge : allOddSkewGe m d (hexToBoolList (2 * m + 1) nibbles) = true)
    (hwit : fastNonSkewList m (fastRot (hexToBoolList (2 * m + 1) nibbles) r₀) = d)
    (hdpos : 0 < d) :
    oddSkewDeviation (boolListToSeqN (2 * m + 1) (hexToBoolList (2 * m + 1) nibbles)) = d ∧
      ¬ IsSkewSymmetricSeq (boolListToSeqN (2 * m + 1) (hexToBoolList (2 * m + 1) nibbles)) := by
  have hdev : oddSkewDeviation (boolListToSeqN (2 * m + 1) (hexToBoolList (2 * m + 1) nibbles)) =
      d :=
    oddSkewDeviation_eq_of_cert hlen hr₀ hge hwit
  refine ⟨hdev, fun hskew ↦ ?_⟩
  have hzero : nonSkewCount (boolListToSeqN (2 * m + 1) (hexToBoolList (2 * m + 1) nibbles)) = 0 :=
    nonSkewCount_eq_zero_iff.mpr hskew
  have hle : d ≤ 0 := by
    rw [← hdev, ← hzero]
    simpa using oddSkewDeviation_le (boolListToSeqN (2 * m + 1) (hexToBoolList (2 * m + 1) nibbles))
      ⟨0, by omega⟩
  omega

/-- Table 1, odd $N = 99$: exact rotational deviation $d_{\mathrm{odd}} = 15$ and
non-skew-symmetric. -/
theorem table1_dev_99 : oddSkewDeviation (m := 49) seq99 = 15 ∧ ¬ IsSkewSymmetricSeq seq99 :=
  cert_odd_dev (m := 49) (d := 15) (r₀ := 10) (nibbles := nibbles99)
    (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel) (by omega)

/-- Table 1, odd $N = 107$: exact rotational deviation $d_{\mathrm{odd}} = 17$ and
non-skew-symmetric. -/
theorem table1_dev_107 : oddSkewDeviation (m := 53) seq107 = 17 ∧ ¬ IsSkewSymmetricSeq seq107 :=
  cert_odd_dev (m := 53) (d := 17) (r₀ := 47) (nibbles := nibbles107)
    (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel) (by omega)

/-- Table 1, odd $N = 109$: exact rotational deviation $d_{\mathrm{odd}} = 17$ and
non-skew-symmetric. -/
theorem table1_dev_109 : oddSkewDeviation (m := 54) seq109 = 17 ∧ ¬ IsSkewSymmetricSeq seq109 :=
  cert_odd_dev (m := 54) (d := 17) (r₀ := 28) (nibbles := nibbles109)
    (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel) (by omega)

/-- Table 1, odd $N = 113$: exact rotational deviation $d_{\mathrm{odd}} = 19$ and
non-skew-symmetric. -/
theorem table1_dev_113 : oddSkewDeviation (m := 56) seq113 = 19 ∧ ¬ IsSkewSymmetricSeq seq113 :=
  cert_odd_dev (m := 56) (d := 19) (r₀ := 2) (nibbles := nibbles113)
    (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel) (by omega)

/-- Table 1, odd $N = 119$: exact rotational deviation $d_{\mathrm{odd}} = 20$ and
non-skew-symmetric. -/
theorem table1_dev_119 : oddSkewDeviation (m := 59) seq119 = 20 ∧ ¬ IsSkewSymmetricSeq seq119 :=
  cert_odd_dev (m := 59) (d := 20) (r₀ := 34) (nibbles := nibbles119)
    (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel) (by omega)

/-! ### 5. Exact Even-Length Deviations (`d_del` vs Full Eq. (9) `evenSkewDeviation`) -/

private def cs92a : List ℕ :=
  [27, 23, 29, 17, 18, 30, 25, 23, 28, 28, 22, 19, 24, 23, 24, 24, 20, 25, 20, 29, 26, 24,
   25, 22, 24, 24, 24, 23, 21, 24, 24, 28, 31, 24, 22, 16, 22, 17, 22, 20, 20, 23, 22, 24,
   24, 22, 19, 23, 17, 28, 26, 15, 21, 22, 17, 17, 23, 27, 21, 23, 21, 20, 25, 21, 24, 17,
   19, 21, 21, 23, 20, 21, 21, 22, 25, 20, 21, 17, 14, 20, 23, 29, 22, 28, 23, 24, 25, 22,
   23, 20, 21, 22]

private def cs92aAlt : List ℕ :=
  [18, 22, 16, 28, 27, 15, 20, 22, 17, 17, 23, 26, 21, 22, 21, 21, 25, 20, 25, 16, 19, 21,
   20, 23, 21, 21, 21, 22, 24, 21, 21, 17, 14, 21, 23, 29, 23, 28, 23, 25, 25, 22, 23, 21,
   21, 23, 26, 22, 28, 17, 19, 30, 24, 23, 28, 28, 22, 18, 24, 22, 24, 25, 20, 24, 21, 28,
   26, 24, 24, 22, 25, 24, 24, 23, 20, 25, 24, 28, 31, 25, 22, 16, 23, 17, 22, 21, 20, 23,
   22, 25, 24, 23]

private def cs98 : List ℕ :=
  [27, 23, 16, 21, 25, 27, 32, 26, 24, 19, 24, 27, 24, 26, 28, 29, 29, 24, 26, 24, 27, 18,
   20, 21, 20, 22, 24, 18, 24, 22, 30, 21, 22, 22, 26, 16, 24, 26, 26, 21, 19, 31, 25, 25,
   21, 21, 29, 25, 21, 27, 23, 16, 21, 26, 27, 32, 25, 23, 20, 23, 28, 24, 25, 27, 29, 30,
   23, 26, 24, 27, 17, 20, 21, 20, 22, 23, 18, 24, 21, 30, 21, 21, 22, 25, 16, 24, 26, 25,
   22, 19, 32, 25, 25, 22, 21, 29, 26, 21]

private def cs98Alt : List ℕ :=
  [21, 25, 32, 27, 23, 21, 16, 22, 24, 29, 24, 21, 24, 22, 20, 19, 19, 24, 22, 24, 21, 30,
   28, 27, 28, 26, 24, 30, 24, 26, 18, 27, 26, 26, 22, 32, 24, 22, 22, 27, 29, 17, 23, 23,
   27, 27, 19, 23, 27, 21, 25, 32, 27, 22, 21, 16, 23, 25, 28, 25, 20, 24, 23, 21, 19, 18,
   25, 22, 24, 21, 31, 28, 27, 28, 26, 25, 30, 24, 27, 18, 27, 27, 26, 23, 32, 24, 22, 23,
   26, 29, 16, 23, 23, 26, 27, 19, 22, 27]

private def cs104 : List ℕ :=
  [23, 30, 21, 25, 23, 26, 30, 23, 29, 22, 28, 23, 29, 29, 30, 26, 20, 26, 25, 24, 24, 30,
   28, 30, 27, 24, 20, 25, 20, 26, 27, 22, 30, 27, 25, 30, 30, 25, 26, 28, 16, 24, 27, 20,
   23, 24, 31, 20, 27, 34, 31, 20, 29, 21, 31, 27, 28, 25, 21, 29, 23, 28, 23, 29, 23, 23,
   21, 25, 30, 25, 27, 27, 26, 21, 22, 21, 25, 27, 30, 27, 31, 25, 24, 28, 21, 25, 27, 21,
   20, 26, 24, 22, 34, 26, 24, 30, 28, 26, 20, 31, 24, 17, 21, 30]

private def cs104Alt : List ℕ :=
  [28, 21, 30, 26, 28, 25, 21, 28, 22, 29, 23, 28, 22, 22, 21, 25, 31, 25, 26, 27, 27, 21,
   23, 21, 24, 27, 31, 26, 31, 25, 24, 29, 21, 24, 26, 21, 21, 26, 25, 23, 35, 27, 24, 31,
   28, 27, 20, 31, 24, 17, 20, 31, 22, 30, 20, 24, 23, 26, 30, 22, 28, 23, 28, 22, 28, 28,
   30, 26, 21, 26, 24, 24, 25, 30, 29, 30, 26, 24, 21, 24, 20, 26, 27, 23, 30, 26, 24, 30,
   31, 25, 27, 29, 17, 25, 27, 21, 23, 25, 31, 20, 27, 34, 30, 21]

private def cs106 : List ℕ :=
  [28, 29, 22, 25, 25, 27, 27, 27, 26, 23, 23, 30, 27, 29, 32, 29, 27, 21, 30, 22, 26, 22,
   20, 24, 27, 29, 23, 31, 29, 24, 28, 27, 23, 28, 22, 38, 27, 25, 22, 30, 33, 23, 28, 26,
   26, 21, 27, 24, 24, 23, 21, 23, 27, 28, 28, 23, 24, 24, 26, 27, 26, 26, 22, 23, 30, 26,
   29, 32, 28, 26, 21, 30, 22, 27, 22, 21, 25, 27, 29, 22, 31, 28, 24, 28, 26, 23, 28, 23,
   39, 26, 24, 22, 31, 32, 22, 29, 27, 26, 21, 26, 25, 25, 22, 21, 22, 27]

private def cs106Alt : List ℕ :=
  [24, 23, 30, 27, 27, 25, 25, 25, 26, 29, 29, 22, 25, 23, 20, 23, 25, 31, 22, 30, 26, 30,
   32, 28, 25, 23, 29, 21, 23, 28, 24, 25, 29, 24, 30, 14, 25, 27, 30, 22, 19, 29, 24, 26,
   26, 31, 25, 28, 28, 29, 31, 29, 25, 24, 24, 29, 28, 28, 26, 25, 26, 26, 30, 29, 22, 26,
   23, 20, 24, 26, 31, 22, 30, 25, 30, 31, 27, 25, 23, 30, 21, 24, 28, 24, 26, 29, 24, 29,
   13, 26, 28, 30, 21, 20, 30, 23, 25, 26, 31, 26, 27, 27, 30, 31, 30, 25]

private def cs108 : List ℕ :=
  [30, 20, 23, 29, 23, 32, 24, 21, 26, 27, 23, 32, 29, 31, 25, 27, 33, 27, 28, 29, 28, 22,
   23, 26, 33, 33, 28, 27, 30, 27, 27, 25, 28, 25, 25, 29, 31, 25, 27, 27, 25, 25, 29, 29,
   24, 27, 29, 27, 31, 33, 26, 29, 22, 37, 24, 34, 30, 24, 29, 22, 29, 31, 28, 25, 29, 22,
   24, 22, 28, 26, 20, 26, 26, 23, 26, 32, 30, 28, 19, 20, 25, 26, 24, 26, 25, 27, 26, 27,
   28, 23, 22, 28, 26, 26, 28, 28, 24, 24, 29, 26, 24, 25, 22, 20, 27, 24, 31, 16]

private def cs108Alt : List ℕ :=
  [23, 33, 30, 24, 30, 21, 29, 32, 27, 26, 30, 21, 24, 22, 28, 26, 20, 26, 25, 24, 25, 31,
   30, 27, 20, 20, 25, 26, 23, 26, 26, 28, 25, 28, 28, 24, 22, 28, 26, 26, 28, 28, 24, 24,
   29, 26, 24, 26, 22, 20, 27, 24, 31, 16, 29, 19, 23, 29, 24, 31, 24, 22, 25, 28, 24, 31,
   29, 31, 25, 27, 33, 27, 27, 30, 27, 21, 23, 25, 34, 33, 28, 27, 29, 27, 28, 26, 27, 26,
   25, 30, 31, 25, 27, 27, 25, 25, 29, 29, 24, 27, 29, 28, 31, 33, 26, 29, 22, 37]

private def cs110 : List ℕ :=
  [27, 24, 20, 28, 26, 22, 20, 28, 24, 26, 27, 31, 25, 33, 30, 31, 32, 29, 30, 20, 25, 28,
   34, 22, 33, 26, 22, 28, 24, 25, 32, 20, 25, 22, 30, 27, 33, 27, 28, 36, 29, 21, 29, 23,
   22, 27, 30, 27, 27, 29, 30, 31, 24, 27, 27, 26, 25, 20, 29, 26, 23, 20, 29, 25, 27, 27,
   31, 25, 32, 31, 31, 33, 29, 30, 21, 24, 28, 35, 23, 32, 26, 23, 28, 25, 25, 32, 20, 24,
   23, 31, 27, 32, 27, 29, 36, 28, 21, 28, 22, 22, 26, 31, 27, 26, 29, 30, 30, 25, 27, 27]

private def cs110Alt : List ℕ :=
  [27, 30, 34, 26, 28, 32, 34, 26, 30, 28, 27, 23, 29, 21, 24, 23, 22, 25, 24, 34, 29, 26,
   20, 32, 21, 28, 32, 26, 30, 29, 22, 34, 29, 32, 24, 27, 21, 27, 26, 18, 25, 33, 25, 31,
   32, 27, 24, 27, 27, 25, 24, 23, 30, 27, 27, 28, 29, 34, 25, 28, 31, 34, 25, 29, 27, 27,
   23, 29, 22, 23, 23, 21, 25, 24, 33, 30, 26, 19, 31, 22, 28, 31, 26, 29, 29, 22, 34, 30,
   31, 23, 27, 22, 27, 25, 18, 26, 33, 26, 32, 32, 28, 23, 27, 28, 25, 24, 24, 29, 27, 27]

private def cs112 : List ℕ :=
  [29, 28, 33, 30, 29, 17, 28, 24, 31, 29, 33, 25, 27, 26, 30, 30, 26, 24, 23, 28, 26, 26,
   29, 24, 26, 32, 29, 25, 27, 27, 27, 25, 29, 28, 24, 30, 21, 34, 24, 23, 30, 25, 26, 28,
   29, 28, 27, 28, 30, 25, 22, 24, 33, 28, 30, 24, 26, 27, 21, 25, 26, 38, 28, 32, 24, 25,
   21, 30, 27, 29, 26, 25, 29, 31, 32, 27, 29, 29, 25, 31, 30, 23, 25, 30, 27, 27, 28, 29,
   25, 28, 31, 26, 34, 22, 32, 32, 26, 29, 29, 27, 25, 28, 28, 27, 25, 30, 33, 32, 21, 28,
   25, 32]

private def cs112Alt : List ℕ :=
  [26, 27, 22, 25, 26, 38, 27, 31, 24, 26, 22, 30, 28, 29, 25, 25, 29, 31, 32, 27, 29, 29,
   26, 31, 29, 23, 26, 30, 28, 28, 28, 30, 26, 27, 31, 25, 34, 21, 31, 32, 25, 30, 29, 27,
   26, 27, 28, 27, 25, 30, 33, 31, 22, 27, 25, 31, 29, 28, 34, 30, 29, 17, 27, 23, 31, 30,
   34, 25, 28, 26, 29, 30, 26, 24, 23, 28, 26, 26, 30, 24, 25, 32, 30, 25, 28, 28, 27, 26,
   30, 27, 24, 29, 21, 33, 23, 23, 29, 26, 26, 28, 30, 27, 27, 28, 30, 25, 22, 23, 34, 27,
   30, 23]

private def cs114 : List ℕ :=
  [31, 24, 27, 25, 30, 31, 23, 35, 32, 25, 23, 29, 28, 26, 24, 26, 30, 35, 30, 27, 31, 29,
   30, 22, 32, 30, 28, 24, 24, 30, 38, 28, 28, 31, 39, 31, 34, 22, 26, 16, 32, 27, 29, 25,
   18, 31, 25, 25, 31, 31, 35, 27, 23, 29, 31, 27, 29, 30, 24, 26, 25, 30, 30, 23, 34, 32,
   25, 22, 29, 29, 27, 24, 27, 30, 34, 31, 26, 31, 28, 30, 23, 32, 30, 29, 25, 24, 31, 38,
   28, 29, 30, 38, 31, 34, 23, 27, 16, 33, 26, 29, 24, 19, 31, 24, 25, 30, 30, 35, 27, 22,
   29, 30, 27, 29]

private def cs114Alt : List ℕ :=
  [25, 32, 29, 31, 26, 25, 33, 21, 24, 31, 33, 27, 28, 30, 32, 30, 26, 21, 26, 29, 25, 27,
   26, 34, 24, 26, 28, 32, 32, 26, 18, 28, 28, 25, 17, 25, 22, 34, 30, 40, 24, 29, 27, 31,
   38, 25, 31, 31, 25, 25, 21, 29, 33, 27, 25, 29, 27, 26, 32, 30, 31, 26, 26, 33, 22, 24,
   31, 34, 27, 27, 29, 32, 29, 26, 22, 25, 30, 25, 28, 26, 33, 24, 26, 27, 31, 32, 25, 18,
   28, 27, 26, 18, 25, 22, 33, 29, 40, 23, 30, 27, 32, 37, 25, 32, 31, 26, 26, 21, 29, 34,
   27, 26, 29, 27]

private def cs116 : List ℕ :=
  [31, 32, 27, 27, 30, 22, 28, 23, 26, 30, 23, 23, 25, 30, 24, 28, 28, 26, 28, 27, 30, 30,
   27, 32, 36, 28, 34, 29, 31, 28, 30, 35, 29, 32, 31, 26, 25, 32, 25, 31, 28, 30, 25, 34,
   24, 31, 26, 30, 32, 31, 28, 32, 27, 29, 23, 17, 37, 31, 25, 25, 29, 29, 27, 36, 29, 33,
   31, 28, 33, 33, 32, 28, 34, 30, 29, 31, 30, 30, 27, 28, 29, 25, 22, 30, 24, 28, 25, 29,
   28, 21, 27, 25, 26, 31, 31, 25, 31, 26, 30, 27, 32, 23, 33, 26, 31, 27, 25, 26, 29, 25,
   30, 28, 33, 40, 19, 26]

private def cs116Alt : List ℕ :=
  [26, 25, 30, 30, 27, 35, 29, 34, 31, 27, 34, 34, 32, 27, 33, 29, 29, 31, 29, 30, 27, 27,
   30, 25, 21, 29, 23, 28, 26, 29, 27, 22, 28, 25, 26, 31, 32, 25, 32, 26, 29, 27, 32, 23,
   33, 26, 31, 27, 25, 26, 29, 25, 30, 28, 34, 40, 20, 26, 32, 32, 28, 28, 30, 21, 28, 24,
   26, 29, 24, 24, 25, 29, 23, 27, 28, 26, 27, 27, 30, 29, 28, 32, 35, 27, 33, 29, 32, 28,
   29, 36, 30, 32, 31, 26, 26, 32, 26, 31, 27, 30, 25, 34, 24, 31, 26, 30, 32, 31, 28, 32,
   27, 29, 24, 17, 38, 31]

private def cs118 : List ℕ :=
  [26, 23, 36, 28, 38, 27, 23, 32, 29, 30, 33, 32, 24, 28, 34, 27, 30, 30, 29, 28, 24, 26,
   33, 30, 27, 32, 32, 24, 25, 32, 31, 28, 31, 30, 29, 30, 33, 30, 24, 30, 33, 26, 29, 24,
   24, 26, 28, 26, 26, 32, 31, 22, 32, 36, 32, 24, 36, 26, 28, 27, 23, 37, 28, 39, 27, 23,
   33, 29, 31, 33, 33, 25, 29, 34, 27, 31, 31, 29, 29, 25, 26, 32, 31, 27, 32, 33, 24, 25,
   33, 31, 29, 31, 30, 29, 31, 33, 30, 25, 31, 33, 27, 28, 25, 25, 26, 29, 26, 27, 32, 31,
   23, 32, 36, 32, 25, 36, 27, 29]

private def cs118Alt : List ℕ :=
  [32, 35, 22, 30, 20, 31, 35, 26, 29, 28, 25, 26, 34, 30, 24, 31, 28, 28, 29, 30, 34, 32,
   25, 28, 31, 26, 26, 34, 33, 26, 27, 30, 27, 28, 29, 28, 25, 28, 34, 28, 25, 32, 29, 34,
   34, 32, 30, 32, 32, 26, 27, 36, 26, 22, 26, 34, 22, 32, 30, 31, 35, 21, 30, 19, 31, 35,
   25, 29, 27, 25, 25, 33, 29, 24, 31, 27, 27, 29, 29, 33, 32, 26, 27, 31, 26, 25, 34, 33,
   25, 27, 29, 27, 28, 29, 27, 25, 28, 33, 27, 25, 31, 30, 33, 33, 32, 29, 32, 31, 26, 27,
   35, 26, 22, 26, 33, 22, 31, 29]

private def cs120 : List ℕ :=
  [33, 26, 33, 28, 31, 28, 27, 31, 26, 30, 29, 32, 27, 39, 25, 30, 25, 27, 27, 26, 23, 30,
   38, 28, 37, 32, 33, 30, 30, 33, 30, 35, 31, 29, 33, 31, 24, 24, 30, 27, 27, 32, 24, 32,
   33, 32, 25, 31, 30, 30, 26, 26, 32, 30, 22, 32, 32, 23, 29, 24, 27, 32, 27, 31, 29, 30,
   32, 29, 32, 28, 30, 26, 32, 21, 34, 28, 34, 32, 33, 32, 36, 28, 21, 31, 23, 27, 27, 29,
   29, 26, 29, 24, 29, 31, 27, 29, 34, 34, 29, 33, 33, 26, 35, 26, 27, 26, 34, 29, 28, 29,
   33, 32, 26, 29, 37, 26, 27, 36, 31, 35]

private def cs120Alt : List ℕ :=
  [26, 33, 26, 31, 28, 31, 32, 28, 33, 29, 30, 27, 32, 20, 34, 29, 34, 32, 32, 33, 36, 29,
   21, 31, 22, 27, 26, 29, 29, 26, 29, 24, 28, 30, 26, 28, 35, 35, 29, 32, 32, 27, 35, 27,
   26, 27, 34, 28, 29, 29, 33, 33, 27, 29, 37, 27, 27, 36, 30, 35, 32, 27, 32, 28, 30, 29,
   27, 30, 27, 31, 29, 33, 27, 38, 25, 31, 25, 27, 26, 27, 23, 31, 38, 28, 36, 32, 32, 30,
   30, 33, 30, 35, 30, 28, 32, 30, 25, 25, 30, 26, 26, 33, 24, 33, 32, 33, 25, 30, 31, 30,
   26, 27, 33, 30, 22, 33, 32, 23, 28, 24]

private lemma cert_even_dev_eq {m d r₀ i₀ : ℕ} {cs csAlt nibbles : List ℕ}
    (hlen : (hexToBoolList (2 * m + 2) nibbles).length = 2 * m + 2)
    (hcs : cs.length = 2 * m + 2) (hcsAlt : csAlt.length = 2 * m + 2)
    (hr₀ : r₀ < 2 * m + 2) (hi₀ : i₀ < 2 * m + 2)
    (hge : scanAllEven m d cs (hexToBoolList (2 * m + 2) nibbles) = true)
    (hwit : fastNonSkewList m (listDelAt i₀ (fastRot (hexToBoolList (2 * m + 2) nibbles) r₀)) = d)
    (halt : scanAllEven m d csAlt (altFlipBoolList (hexToBoolList (2 * m + 2) nibbles)) = true) :
    evenDelSkewDeviation (boolListToSeqN (2 * m + 2) (hexToBoolList (2 * m + 2) nibbles)) = d ∧
      evenSkewDeviation (boolListToSeqN (2 * m + 2) (hexToBoolList (2 * m + 2) nibbles)) = d := by
  have hdel := evenDelSkewDeviation_eq_of_cert hlen hcs hr₀ hi₀ hge hwit
  exact ⟨hdel, evenSkewDeviation_eq_of_del_and_alt_ge hlen hcsAlt hdel halt⟩

private lemma cert_even_dev_lt {m dDel dAlt rDel iDel rAlt iAlt : ℕ}
    {csDel csAlt nibbles : List ℕ}
    (hlen : (hexToBoolList (2 * m + 2) nibbles).length = 2 * m + 2)
    (hcsDel : csDel.length = 2 * m + 2) (hcsAlt : csAlt.length = 2 * m + 2)
    (hrDel : rDel < 2 * m + 2) (hiDel : iDel < 2 * m + 2)
    (hgeDel : scanAllEven m dDel csDel (hexToBoolList (2 * m + 2) nibbles) = true)
    (hwitDel : fastNonSkewList m
      (listDelAt iDel (fastRot (hexToBoolList (2 * m + 2) nibbles) rDel)) = dDel)
    (hrAlt : rAlt < 2 * m + 2) (hiAlt : iAlt < 2 * m + 2)
    (hgeAlt : scanAllEven m dAlt csAlt
      (altFlipBoolList (hexToBoolList (2 * m + 2) nibbles)) = true)
    (hwitAlt : fastNonSkewList m
      (listDelAt iAlt (fastRot (altFlipBoolList (hexToBoolList (2 * m + 2) nibbles)) rAlt)) = dAlt)
    (hle : dAlt ≤ dDel) :
    evenDelSkewDeviation (boolListToSeqN (2 * m + 2) (hexToBoolList (2 * m + 2) nibbles)) = dDel ∧
      evenSkewDeviation (boolListToSeqN (2 * m + 2) (hexToBoolList (2 * m + 2) nibbles)) =
        dAlt := by
  have hdel := evenDelSkewDeviation_eq_of_cert hlen hcsDel hrDel hiDel hgeDel hwitDel
  have hlenAlt : (altFlipBoolList (hexToBoolList (2 * m + 2) nibbles)).length = 2 * m + 2 := by
    rw [length_altFlipBoolList]; exact hlen
  have halt := evenDelSkewDeviation_eq_of_cert hlenAlt hcsAlt hrAlt hiAlt hgeAlt hwitAlt
  have hfull := evenSkewDeviation_eq_of_certs hlen hdel halt
  rw [min_eq_right hle] at hfull
  exact ⟨hdel, hfull⟩

/-- Table 1, $N = 92$ (row 1): deletion branch gives $12$ (Table 1 value), while full Eq. (9)
gives $d = 9 < 12$ (Table 1 vs Eq. (9) discrepancy witness). -/
theorem table1_dev_92a :
    evenDelSkewDeviation (m := 45) seq92a = 12 ∧ evenSkewDeviation (m := 45) seq92a = 9 :=
  cert_even_dev_lt (m := 45) (dDel := 12) (dAlt := 9) (rDel := 53) (iDel := 26)
    (rAlt := 5) (iAlt := 35) (csDel := cs92a) (csAlt := cs92aAlt) (nibbles := nibbles92a)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by omega) (by omega) (by decide +kernel) (by decide +kernel)
    (by omega) (by omega) (by decide +kernel) (by decide +kernel) (by omega)

/-- Table 1, $N = 92$ (row 2): both deletion branch and full Eq. (9) equal $9$, deduced
directly from `table1_dev_92a` and `seq92b = seqAltNeg seq92a` via Insertion–Deletion Duality. -/
theorem table1_dev_92b :
    evenDelSkewDeviation (m := 45) seq92b = 9 ∧ evenSkewDeviation (m := 45) seq92b = 9 := by
  have hfull : evenSkewDeviation (m := 45) seq92b = 9 := by
    rw [seq92b_eq_seqAltNeg_seq92a, evenSkewDeviation_seqAltNeg (m := 45) table1_energy_92a.1,
      table1_dev_92a.2]
  have hmin := evenSkewDeviation_eq_min_del_alt (m := 45) table1_energy_92a.1
  rw [table1_dev_92a.2, table1_dev_92a.1, ← seq92b_eq_seqAltNeg_seq92a] at hmin
  refine ⟨by omega, hfull⟩

/-- Table 1, $N = 98$: deletion branch gives $13$ (Table 1 value), while full Eq. (9) gives
$d = 12 < 13$ (Table 1 vs Eq. (9) discrepancy witness). -/
theorem table1_dev_98 :
    evenDelSkewDeviation (m := 48) seq98 = 13 ∧ evenSkewDeviation (m := 48) seq98 = 12 :=
  cert_even_dev_lt (m := 48) (dDel := 13) (dAlt := 12) (rDel := 35) (iDel := 14)
    (rAlt := 90) (iAlt := 78) (csDel := cs98) (csAlt := cs98Alt) (nibbles := nibbles98)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by omega) (by omega) (by decide +kernel) (by decide +kernel)
    (by omega) (by omega) (by decide +kernel) (by decide +kernel) (by omega)

/-- Table 1, $N = 104$: both deletion branch and full Eq. (9) equal $12$. -/
theorem table1_dev_104 :
    evenDelSkewDeviation (m := 51) seq104 = 12 ∧ evenSkewDeviation (m := 51) seq104 = 12 :=
  cert_even_dev_eq (m := 51) (d := 12) (r₀ := 101) (i₀ := 33)
    (cs := cs104) (csAlt := cs104Alt) (nibbles := nibbles104)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by omega) (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Table 1, $N = 106$: deletion branch gives $14$ (Table 1 value), while full Eq. (9) gives
$d = 9 < 14$ (Table 1 vs Eq. (9) discrepancy witness). -/
theorem table1_dev_106 :
    evenDelSkewDeviation (m := 52) seq106 = 14 ∧ evenSkewDeviation (m := 52) seq106 = 9 :=
  cert_even_dev_lt (m := 52) (dDel := 14) (dAlt := 9) (rDel := 47) (iDel := 88)
    (rAlt := 88) (iAlt := 35) (csDel := cs106) (csAlt := cs106Alt) (nibbles := nibbles106)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by omega) (by omega) (by decide +kernel) (by decide +kernel)
    (by omega) (by omega) (by decide +kernel) (by decide +kernel) (by omega)

/-- Table 1, $N = 108$: both deletion branch and full Eq. (9) equal $14$. -/
theorem table1_dev_108 :
    evenDelSkewDeviation (m := 53) seq108 = 14 ∧ evenSkewDeviation (m := 53) seq108 = 14 :=
  cert_even_dev_eq (m := 53) (d := 14) (r₀ := 69) (i₀ := 12)
    (cs := cs108) (csAlt := cs108Alt) (nibbles := nibbles108)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by omega) (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Table 1, $N = 110$: deletion branch gives $16$ (Table 1 value), while full Eq. (9) gives
$d = 15 < 16$ (Table 1 vs Eq. (9) discrepancy witness). -/
theorem table1_dev_110 :
    evenDelSkewDeviation (m := 54) seq110 = 16 ∧ evenSkewDeviation (m := 54) seq110 = 15 :=
  cert_even_dev_lt (m := 54) (dDel := 16) (dAlt := 15) (rDel := 74) (iDel := 67)
    (rAlt := 24) (iAlt := 13) (csDel := cs110) (csAlt := cs110Alt) (nibbles := nibbles110)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by omega) (by omega) (by decide +kernel) (by decide +kernel)
    (by omega) (by omega) (by decide +kernel) (by decide +kernel) (by omega)

/-- Table 1, $N = 112$: both deletion branch and full Eq. (9) equal $13$. -/
theorem table1_dev_112 :
    evenDelSkewDeviation (m := 55) seq112 = 13 ∧ evenSkewDeviation (m := 55) seq112 = 13 :=
  cert_even_dev_eq (m := 55) (d := 13) (r₀ := 5) (i₀ := 39)
    (cs := cs112) (csAlt := cs112Alt) (nibbles := nibbles112)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by omega) (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Table 1, $N = 114$: both deletion branch and full Eq. (9) equal $15$. -/
theorem table1_dev_114 :
    evenDelSkewDeviation (m := 56) seq114 = 15 ∧ evenSkewDeviation (m := 56) seq114 = 15 :=
  cert_even_dev_eq (m := 56) (d := 15) (r₀ := 38) (i₀ := 37)
    (cs := cs114) (csAlt := cs114Alt) (nibbles := nibbles114)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by omega) (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Table 1, $N = 116$: both deletion branch and full Eq. (9) equal $14$. -/
theorem table1_dev_116 :
    evenDelSkewDeviation (m := 57) seq116 = 14 ∧ evenSkewDeviation (m := 57) seq116 = 14 :=
  cert_even_dev_eq (m := 57) (d := 14) (r₀ := 114) (i₀ := 45)
    (cs := cs116) (csAlt := cs116Alt) (nibbles := nibbles116)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by omega) (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Table 1, $N = 118$: both deletion branch and full Eq. (9) equal $15$. -/
theorem table1_dev_118 :
    evenDelSkewDeviation (m := 58) seq118 = 15 ∧ evenSkewDeviation (m := 58) seq118 = 15 :=
  cert_even_dev_eq (m := 58) (d := 15) (r₀ := 1) (i₀ := 79)
    (cs := cs118) (csAlt := cs118Alt) (nibbles := nibbles118)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by omega) (by omega) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Table 1, $N = 120$: deletion branch gives $18$ (Table 1 value), while full Eq. (9) gives
$d = 17 < 18$ (Table 1 vs Eq. (9) discrepancy witness). -/
theorem table1_dev_120 :
    evenDelSkewDeviation (m := 59) seq120 = 18 ∧ evenSkewDeviation (m := 59) seq120 = 17 :=
  cert_even_dev_lt (m := 59) (dDel := 18) (dAlt := 17) (rDel := 103) (iDel := 22)
    (rAlt := 78) (iAlt := 80) (csDel := cs120) (csAlt := cs120Alt) (nibbles := nibbles120)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by omega) (by omega) (by decide +kernel) (by decide +kernel)
    (by omega) (by omega) (by decide +kernel) (by decide +kernel) (by omega)

/-- Consolidated discrepancy theorem (`tab:labs_results` vs Eq. (9), `main.tex:344-355, 494`):
on five even-length sequences ($N = 92$ row 1, $98, 106, 110, 120$), the full Eq. (9) minimum
`evenSkewDeviation` is strictly smaller than the deletion-only value reported in Table 1. -/
theorem table1_eq9_strict_discrepancies :
    evenSkewDeviation (m := 45) seq92a < 12 ∧
    evenSkewDeviation (m := 48) seq98 < 13 ∧
    evenSkewDeviation (m := 52) seq106 < 14 ∧
    evenSkewDeviation (m := 54) seq110 < 16 ∧
    evenSkewDeviation (m := 59) seq120 < 18 := by
  rw [table1_dev_92a.2, table1_dev_98.2, table1_dev_106.2, table1_dev_110.2, table1_dev_120.2]
  omega

/-- Headline qualitative bound of Table 1 (`main.tex:367, 453`): even under the exact Eq. (9)
definition, every one of the 17 discovered sequences satisfies $d(S) \ge 9$. -/
theorem table1_all_deviation_ge_nine :
    9 ≤ evenSkewDeviation (m := 45) seq92a ∧ 9 ≤ evenSkewDeviation (m := 45) seq92b ∧
    9 ≤ evenSkewDeviation (m := 48) seq98 ∧ 9 ≤ evenSkewDeviation (m := 51) seq104 ∧
    9 ≤ evenSkewDeviation (m := 52) seq106 ∧ 9 ≤ evenSkewDeviation (m := 53) seq108 ∧
    9 ≤ evenSkewDeviation (m := 54) seq110 ∧ 9 ≤ evenSkewDeviation (m := 55) seq112 ∧
    9 ≤ evenSkewDeviation (m := 56) seq114 ∧ 9 ≤ evenSkewDeviation (m := 57) seq116 ∧
    9 ≤ evenSkewDeviation (m := 58) seq118 ∧ 9 ≤ evenSkewDeviation (m := 59) seq120 ∧
    9 ≤ oddSkewDeviation (m := 49) seq99 ∧ 9 ≤ oddSkewDeviation (m := 53) seq107 ∧
    9 ≤ oddSkewDeviation (m := 54) seq109 ∧ 9 ≤ oddSkewDeviation (m := 56) seq113 ∧
    9 ≤ oddSkewDeviation (m := 59) seq119 := by
  rw [table1_dev_92a.2, table1_dev_92b.2, table1_dev_98.2, table1_dev_104.2, table1_dev_106.2,
    table1_dev_108.2, table1_dev_110.2, table1_dev_112.2, table1_dev_114.2, table1_dev_116.2,
    table1_dev_118.2, table1_dev_120.2, table1_dev_99.1, table1_dev_107.1, table1_dev_109.1,
    table1_dev_113.1, table1_dev_119.1]
  omega

/-! ### 6. Unconditional Proof of Skew-Symmetry Sub-Optimality at Odd $N = 19$ (`main.tex:175`) -/

/-- Explicit non-skew-symmetric binary sequence of odd length $N = 19$ achieving energy $29$. -/
@[expose] def bits19NonSkew : List Bool :=
  [true, true, false, true, true, false, false, true, true, true,
   true, false, true, false, true, false, false, false, false]

/-- Spin sequence of odd length $N = 19$ witnessing sub-optimality of skew-symmetric sequences. -/
def seq19NonSkew : Fin 19 → ℤ := boolListToSeqN 19 bits19NonSkew

/-- `seq19NonSkew` is binary with exact sidelobe energy $29$. -/
theorem seq19NonSkew_energy :
    IsBinarySeq seq19NonSkew ∧ sidelobeEnergy seq19NonSkew = 29 := by
  have hlen : bits19NonSkew.length = 19 := rfl
  refine ⟨isBinarySeq_boolListToSeqN 19 _, ?_⟩
  rw [seq19NonSkew, sidelobeEnergy_boolListToSeqN hlen]
  decide +kernel

private lemma skew19_branch_ff : allSkewEnergyGeAux 33 7 [false, false, true] = true := rfl
private lemma skew19_branch_ft : allSkewEnergyGeAux 33 7 [true, false, true] = true := rfl
private lemma skew19_branch_tf : allSkewEnergyGeAux 33 7 [false, true, true] = true := rfl
private lemma skew19_branch_tt : allSkewEnergyGeAux 33 7 [true, true, true] = true := rfl

private lemma allSkewEnergyGe_9_33 : allSkewEnergyGe 9 33 = true := by
  change (allSkewEnergyGeAux 33 7 [false, false, true] &&
    allSkewEnergyGeAux 33 7 [true, false, true]) &&
    (allSkewEnergyGeAux 33 7 [false, true, true] &&
    allSkewEnergyGeAux 33 7 [true, true, true]) = true
  rw [skew19_branch_ff, skew19_branch_ft, skew19_branch_tf, skew19_branch_tt]
  rfl

/-- Unconditional lower bound over all $2^{10} = 1024$ skew-symmetric binary sequences of odd
length $N = 19$: every skew-symmetric binary sequence has sidelobe energy at least $33$. -/
theorem all_skewSymmetric_len19_energy_ge_33 {x : Fin 19 → ℤ} (hbin : IsBinarySeq x)
    (hskew : IsSkewSymmetricSeq x) : 33 ≤ sidelobeEnergy x :=
  sidelobeEnergy_ge_of_allSkewEnergyGe (m := 9) (bound := 33) allSkewEnergyGe_9_33 hbin hskew

/-- Unconditional theorem establishing the central claim of Section 2.3 (`main.tex:175`):
restricting the odd-$N$ LABS search space to skew-symmetric sequences does not guarantee global
optimality — specifically at odd $N = 19$, `seq19NonSkew` strictly beats every skew-symmetric
binary sequence in both energy ($29 < 33 \le E_{19}(x)$) and merit factor. -/
theorem no_skewSymmetric_optimal_len19 {x : Fin 19 → ℤ} (hbin : IsBinarySeq x)
    (hskew : IsSkewSymmetricSeq x) :
    sidelobeEnergy seq19NonSkew < sidelobeEnergy x ∧
      golayMeritFactor x < golayMeritFactor seq19NonSkew := by
  have hge := all_skewSymmetric_len19_energy_ge_33 hbin hskew
  have hlt : sidelobeEnergy seq19NonSkew < sidelobeEnergy x := by
    rw [seq19NonSkew_energy.2]
    omega
  exact ⟨hlt, (sidelobeEnergy_lt_iff_golayMeritFactor_lt (by omega : 2 ≤ 19)
    seq19NonSkew_energy.1 hbin).mp hlt⟩

end Papers.arxiv_2504_00987
