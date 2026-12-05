module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anup Kushwaha, Indibar Debnath, Om Prakash,
   Patrick Solé, "Classification of LCD and self-dual codes over a finite non-unital local
   ring", arXiv:2501.03016 (v1), https://arxiv.org/abs/2501.03016. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_03016.MDSLCDTableHelpers

/-!
# Table 5: Monomial Inequivalent MDS and AMDS LCD Codes over $E_2$

This module formalizes Table 5 of `arXiv:2501.03016`, explicitly constructing the
28 monomial inequivalent MDS and AMDS left $E_2$-LCD codes of lengths $n \le 6$ (`e2_n1_m1`–
`e2_n6_m9`), verifying that each code is left $E_2$-LCD with the exact minimum Hamming distance
and MDS/AMDS classification stated in Table 5 (`table5_valid`), and proving pairwise monomial
inequivalence across all distinct codes of the same length (`table5_pairwise_inequiv`).

## Source correspondence

- Subsection 3.1, Table 5
  (`Classification_of_LCD_and_self-dual_codes.tex`,
  lines 532–687): Monomial inequivalent MDS and AMDS LCD codes over $E_2$ for $n = 1, \dots, 6$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_03016

open scoped Matrix

open TauCeti

namespace EpCode

section Table5

private lemma det_ne_zero_of_mul_eq_one {F : Type*} [Field F] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) F) (h : A * B = 1) : A.det ≠ 0 := by
  intro h0
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hd
  exact zero_ne_one hd

/-- Table 5 entry ($n=1, k=1, d=1$, MDS). -/
def e2_n1_m1 : Matrix (Fin 1) (Fin 1) (ZMod 2) := 1

/-- Table 5 entry ($n=2, k=1, d=1$, AMDS). -/
def e2_n2_m1 : Matrix (Fin 1) (Fin 2) (ZMod 2) :=
  Matrix.of ![![1, 0]]
/-- Table 5 entry ($n=2, k=2, d=1$, MDS). -/
def e2_n2_m2 : Matrix (Fin 2) (Fin 2) (ZMod 2) := 1

/-- Table 5 entry ($n=3, k=1, d=3$, MDS). -/
def e2_n3_m1 : Matrix (Fin 1) (Fin 3) (ZMod 2) :=
  Matrix.of ![![1, 1, 1]]
/-- Table 5 entry ($n=3, k=2, d=2$, MDS). -/
def e2_n3_m2 : Matrix (Fin 2) (Fin 3) (ZMod 2) :=
  Matrix.of ![![1, 1, 0], ![1, 0, 1]]
/-- Table 5 entry ($n=3, k=2, d=1$, AMDS). -/
def e2_n3_m3 : Matrix (Fin 2) (Fin 3) (ZMod 2) :=
  Matrix.of ![![0, 1, 0], ![0, 0, 1]]
/-- Table 5 entry ($n=3, k=3, d=1$, MDS). -/
def e2_n3_m4 : Matrix (Fin 3) (Fin 3) (ZMod 2) := 1

/-- Table 5 entry ($n=4, k=1, d=3$, AMDS). -/
def e2_n4_m1 : Matrix (Fin 1) (Fin 4) (ZMod 2) :=
  Matrix.of ![![1, 1, 1, 0]]
/-- Table 5 entry ($n=4, k=2, d=2$, AMDS). -/
def e2_n4_m2 : Matrix (Fin 2) (Fin 4) (ZMod 2) :=
  Matrix.of ![![1, 0, 1, 1], ![0, 1, 1, 1]]
/-- Table 5 entry ($n=4, k=2, d=2$, AMDS). -/
def e2_n4_m3 : Matrix (Fin 2) (Fin 4) (ZMod 2) :=
  Matrix.of ![![1, 0, 0, 1], ![0, 1, 0, 1]]
/-- Table 5 entry ($n=4, k=3, d=1$, AMDS). -/
def e2_n4_m4 : Matrix (Fin 3) (Fin 4) (ZMod 2) :=
  Matrix.of ![![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
/-- Table 5 entry ($n=4, k=3, d=1$, AMDS). -/
def e2_n4_m5 : Matrix (Fin 3) (Fin 4) (ZMod 2) :=
  Matrix.of ![![1, 1, 0, 0], ![1, 0, 1, 0], ![0, 0, 0, 1]]
/-- Table 5 entry ($n=4, k=4, d=1$, MDS). -/
def e2_n4_m6 : Matrix (Fin 4) (Fin 4) (ZMod 2) := 1

/-- Table 5 entry ($n=5, k=1, d=5$, MDS). -/
def e2_n5_m1 : Matrix (Fin 1) (Fin 5) (ZMod 2) :=
  Matrix.of ![![1, 1, 1, 1, 1]]
/-- Table 5 entry ($n=5, k=3, d=2$, AMDS). -/
def e2_n5_m2 : Matrix (Fin 3) (Fin 5) (ZMod 2) :=
  Matrix.of ![![0, 1, 1, 0, 0], ![0, 1, 0, 1, 0], ![1, 1, 0, 0, 1]]
/-- Table 5 entry ($n=5, k=4, d=1$, AMDS). -/
def e2_n5_m3 : Matrix (Fin 4) (Fin 5) (ZMod 2) :=
  Matrix.of ![![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]]
/-- Table 5 entry ($n=5, k=4, d=2$, MDS). -/
def e2_n5_m4 : Matrix (Fin 4) (Fin 5) (ZMod 2) :=
  Matrix.of ![![1, 1, 0, 0, 0], ![1, 0, 1, 0, 0], ![1, 0, 0, 1, 0], ![1, 0, 0, 0, 1]]
/-- Table 5 entry ($n=5, k=4, d=1$, AMDS). -/
def e2_n5_m5 : Matrix (Fin 4) (Fin 5) (ZMod 2) :=
  Matrix.of ![![1, 1, 0, 0, 0], ![1, 0, 1, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]]
/-- Table 5 entry ($n=5, k=5, d=1$, MDS). -/
def e2_n5_m6 : Matrix (Fin 5) (Fin 5) (ZMod 2) := 1

/-- Table 5 entry ($n=6, k=1, d=5$, AMDS). -/
def e2_n6_m1 : Matrix (Fin 1) (Fin 6) (ZMod 2) :=
  Matrix.of ![![1, 0, 1, 1, 1, 1]]
/-- Table 5 entry ($n=6, k=4, d=2$, AMDS). -/
def e2_n6_m2 : Matrix (Fin 4) (Fin 6) (ZMod 2) :=
  Matrix.of ![![0, 1, 1, 0, 0, 0], ![0, 1, 0, 1, 0, 0],
    ![0, 1, 0, 0, 1, 0], ![1, 1, 0, 0, 0, 1]]
/-- Table 5 entry ($n=6, k=4, d=2$, AMDS). -/
def e2_n6_m3 : Matrix (Fin 4) (Fin 6) (ZMod 2) :=
  Matrix.of ![![1, 1, 1, 0, 0, 0], ![1, 0, 0, 1, 0, 0],
    ![0, 1, 0, 0, 1, 0], ![0, 1, 0, 0, 0, 1]]
/-- Table 5 entry ($n=6, k=4, d=2$, AMDS). -/
def e2_n6_m4 : Matrix (Fin 4) (Fin 6) (ZMod 2) :=
  Matrix.of ![![1, 0, 1, 0, 0, 0], ![1, 0, 0, 1, 0, 0],
    ![0, 1, 0, 0, 1, 0], ![0, 1, 0, 0, 0, 1]]
/-- Table 5 entry ($n=6, k=4, d=2$, AMDS). -/
def e2_n6_m5 : Matrix (Fin 4) (Fin 6) (ZMod 2) :=
  Matrix.of ![![0, 1, 1, 0, 0, 0], ![0, 1, 0, 1, 0, 0],
    ![0, 1, 0, 0, 1, 0], ![0, 1, 0, 0, 0, 1]]
/-- Table 5 entry ($n=6, k=5, d=1$, AMDS). -/
def e2_n6_m6 : Matrix (Fin 5) (Fin 6) (ZMod 2) :=
  Matrix.of ![![0, 1, 0, 0, 0, 0], ![1, 0, 1, 0, 0, 0],
    ![1, 0, 0, 1, 0, 0], ![1, 0, 0, 0, 1, 0], ![1, 0, 0, 0, 0, 1]]
/-- Table 5 entry ($n=6, k=5, d=1$, AMDS). -/
def e2_n6_m7 : Matrix (Fin 5) (Fin 6) (ZMod 2) :=
  Matrix.of ![![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1]]
/-- Table 5 entry ($n=6, k=5, d=1$, AMDS). -/
def e2_n6_m8 : Matrix (Fin 5) (Fin 6) (ZMod 2) :=
  Matrix.of ![![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0], ![1, 0, 0, 0, 1, 0], ![1, 0, 0, 0, 0, 1]]
/-- Table 5 entry ($n=6, k=6, d=1$, MDS). -/
def e2_n6_m9 : Matrix (Fin 6) (Fin 6) (ZMod 2) := 1

/-- Verification of every row of Table 5 of the paper: each of the 28 listed
$E_2$-codes ($1 \le n \le 6$) is left $E_2$-LCD with the tabulated minimum distance and MDS/AMDS
classification. -/
theorem table5_valid :
    (IsLeftLCD (epSpanMatrix (liftMatrix 2 e2_n1_m1)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2_n1_m1) : Set (Fin 1 → Ep 2)) = 1 ∧
      IsEpMDS (epSpanMatrix (liftMatrix 2 e2_n1_m1))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 2 e2_n2_m1)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2_n2_m1) : Set (Fin 2 → Ep 2)) = 1 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2_n2_m1))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 2 e2_n2_m2)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2_n2_m2) : Set (Fin 2 → Ep 2)) = 1 ∧
      IsEpMDS (epSpanMatrix (liftMatrix 2 e2_n2_m2))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 2 e2_n3_m1)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2_n3_m1) : Set (Fin 3 → Ep 2)) = 3 ∧
      IsEpMDS (epSpanMatrix (liftMatrix 2 e2_n3_m1))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 2 e2_n3_m2)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2_n3_m2) : Set (Fin 3 → Ep 2)) = 2 ∧
      IsEpMDS (epSpanMatrix (liftMatrix 2 e2_n3_m2))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 2 e2_n3_m3)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2_n3_m3) : Set (Fin 3 → Ep 2)) = 1 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2_n3_m3))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 2 e2_n3_m4)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2_n3_m4) : Set (Fin 3 → Ep 2)) = 1 ∧
      IsEpMDS (epSpanMatrix (liftMatrix 2 e2_n3_m4))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 2 e2_n4_m1)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2_n4_m1) : Set (Fin 4 → Ep 2)) = 3 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2_n4_m1))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 2 e2_n4_m2)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2_n4_m2) : Set (Fin 4 → Ep 2)) = 2 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2_n4_m2))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 2 e2_n4_m3)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2_n4_m3) : Set (Fin 4 → Ep 2)) = 2 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2_n4_m3))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 2 e2_n4_m4)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2_n4_m4) : Set (Fin 4 → Ep 2)) = 1 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2_n4_m4))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 2 e2_n4_m5)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2_n4_m5) : Set (Fin 4 → Ep 2)) = 1 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2_n4_m5))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 2 e2_n4_m6)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2_n4_m6) : Set (Fin 4 → Ep 2)) = 1 ∧
      IsEpMDS (epSpanMatrix (liftMatrix 2 e2_n4_m6))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 2 e2_n5_m1)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2_n5_m1) : Set (Fin 5 → Ep 2)) = 5 ∧
      IsEpMDS (epSpanMatrix (liftMatrix 2 e2_n5_m1))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 2 e2_n5_m2)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2_n5_m2) : Set (Fin 5 → Ep 2)) = 2 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2_n5_m2))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 2 e2_n5_m3)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2_n5_m3) : Set (Fin 5 → Ep 2)) = 1 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2_n5_m3))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 2 e2_n5_m4)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2_n5_m4) : Set (Fin 5 → Ep 2)) = 2 ∧
      IsEpMDS (epSpanMatrix (liftMatrix 2 e2_n5_m4))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 2 e2_n5_m5)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2_n5_m5) : Set (Fin 5 → Ep 2)) = 1 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2_n5_m5))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 2 e2_n5_m6)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2_n5_m6) : Set (Fin 5 → Ep 2)) = 1 ∧
      IsEpMDS (epSpanMatrix (liftMatrix 2 e2_n5_m6))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 2 e2_n6_m1)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2_n6_m1) : Set (Fin 6 → Ep 2)) = 5 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2_n6_m1))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 2 e2_n6_m2)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2_n6_m2) : Set (Fin 6 → Ep 2)) = 2 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2_n6_m2))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 2 e2_n6_m3)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2_n6_m3) : Set (Fin 6 → Ep 2)) = 2 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2_n6_m3))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 2 e2_n6_m4)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2_n6_m4) : Set (Fin 6 → Ep 2)) = 2 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2_n6_m4))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 2 e2_n6_m5)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2_n6_m5) : Set (Fin 6 → Ep 2)) = 2 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2_n6_m5))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 2 e2_n6_m6)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2_n6_m6) : Set (Fin 6 → Ep 2)) = 1 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2_n6_m6))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 2 e2_n6_m7)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2_n6_m7) : Set (Fin 6 → Ep 2)) = 1 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2_n6_m7))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 2 e2_n6_m8)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2_n6_m8) : Set (Fin 6 → Ep 2)) = 1 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2_n6_m8))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 2 e2_n6_m9)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2_n6_m9) : Set (Fin 6 → Ep 2)) = 1 ∧
      IsEpMDS (epSpanMatrix (liftMatrix 2 e2_n6_m9))) := by
  have v11 := verify_free_epLCD_top (p := 2) (n := 1)
  have v21 : IsLeftLCD (epSpanMatrix (liftMatrix 2 e2_n2_m1)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2_n2_m1) : Set (Fin 2 → Ep 2)) = 1 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2_n2_m1)) := by
    have h := verify_free_epLCD_mds_or_amds (d := 1) e2_n2_m1 (by decide) (by decide)
      ⟨![1], by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.2 rfl⟩
  have v22 := verify_free_epLCD_top (p := 2) (n := 2)
  have v31 : IsLeftLCD (epSpanMatrix (liftMatrix 2 e2_n3_m1)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2_n3_m1) : Set (Fin 3 → Ep 2)) = 3 ∧
      IsEpMDS (epSpanMatrix (liftMatrix 2 e2_n3_m1)) := by
    have h := verify_free_epLCD_mds_or_amds (d := 3) e2_n3_m1 (by decide) (by decide)
      ⟨![1], by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.1 rfl⟩
  have v32 : IsLeftLCD (epSpanMatrix (liftMatrix 2 e2_n3_m2)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2_n3_m2) : Set (Fin 3 → Ep 2)) = 2 ∧
      IsEpMDS (epSpanMatrix (liftMatrix 2 e2_n3_m2)) := by
    have h := verify_free_epLCD_mds_or_amds (d := 2) e2_n3_m2 (by decide) (by decide)
      ⟨![1, 0], by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.1 rfl⟩
  have v33 : IsLeftLCD (epSpanMatrix (liftMatrix 2 e2_n3_m3)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2_n3_m3) : Set (Fin 3 → Ep 2)) = 1 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2_n3_m3)) := by
    have h := verify_free_epLCD_mds_or_amds (d := 1) e2_n3_m3 (by decide) (by decide)
      ⟨![1, 0], by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.2 rfl⟩
  have v34 := verify_free_epLCD_top (p := 2) (n := 3)
  have v41 : IsLeftLCD (epSpanMatrix (liftMatrix 2 e2_n4_m1)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2_n4_m1) : Set (Fin 4 → Ep 2)) = 3 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2_n4_m1)) := by
    have h := verify_free_epLCD_mds_or_amds (d := 3) e2_n4_m1 (by decide) (by decide)
      ⟨![1], by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.2 rfl⟩
  have v42 : IsLeftLCD (epSpanMatrix (liftMatrix 2 e2_n4_m2)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2_n4_m2) : Set (Fin 4 → Ep 2)) = 2 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2_n4_m2)) := by
    have h := verify_free_epLCD_mds_or_amds (d := 2) e2_n4_m2 (by decide) (by decide)
      ⟨![1, 1], by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.2 rfl⟩
  have v43 : IsLeftLCD (epSpanMatrix (liftMatrix 2 e2_n4_m3)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2_n4_m3) : Set (Fin 4 → Ep 2)) = 2 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2_n4_m3)) := by
    have h := verify_free_epLCD_mds_or_amds (d := 2) e2_n4_m3 (by decide) (by decide)
      ⟨![1, 0], by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.2 rfl⟩
  have v44 : IsLeftLCD (epSpanMatrix (liftMatrix 2 e2_n4_m4)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2_n4_m4) : Set (Fin 4 → Ep 2)) = 1 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2_n4_m4)) := by
    have h := verify_free_epLCD_mds_or_amds (d := 1) e2_n4_m4 (by decide) (by decide)
      ⟨![1, 0, 0], by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.2 rfl⟩
  have v45 : IsLeftLCD (epSpanMatrix (liftMatrix 2 e2_n4_m5)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2_n4_m5) : Set (Fin 4 → Ep 2)) = 1 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2_n4_m5)) := by
    have h := verify_free_epLCD_mds_or_amds (d := 1) e2_n4_m5 (by decide) (by decide)
      ⟨![0, 0, 1], by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.2 rfl⟩
  have v46 := verify_free_epLCD_top (p := 2) (n := 4)
  have v51 : IsLeftLCD (epSpanMatrix (liftMatrix 2 e2_n5_m1)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2_n5_m1) : Set (Fin 5 → Ep 2)) = 5 ∧
      IsEpMDS (epSpanMatrix (liftMatrix 2 e2_n5_m1)) := by
    have h := verify_free_epLCD_mds_or_amds (d := 5) e2_n5_m1 (by decide) (by decide)
      ⟨![1], by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.1 rfl⟩
  have v52 : IsLeftLCD (epSpanMatrix (liftMatrix 2 e2_n5_m2)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2_n5_m2) : Set (Fin 5 → Ep 2)) = 2 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2_n5_m2)) := by
    have h := verify_free_epLCD_mds_or_amds (d := 2) e2_n5_m2 (by decide) (by decide)
      ⟨![1, 0, 0], by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.2 rfl⟩
  have v53 : IsLeftLCD (epSpanMatrix (liftMatrix 2 e2_n5_m3)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2_n5_m3) : Set (Fin 5 → Ep 2)) = 1 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2_n5_m3)) := by
    have h := verify_free_epLCD_hyperplane_amds e2_n5_m3 ![1, 0, 0, 0, 0] rfl (by decide)
      (by decide) (by decide) ⟨1, by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  have v54 : IsLeftLCD (epSpanMatrix (liftMatrix 2 e2_n5_m4)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2_n5_m4) : Set (Fin 5 → Ep 2)) = 2 ∧
      IsEpMDS (epSpanMatrix (liftMatrix 2 e2_n5_m4)) := by
    have h := verify_free_epLCD_mds_or_amds (d := 2) e2_n5_m4 (by decide) (by decide)
      ⟨![1, 0, 0, 0], by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.1 rfl⟩
  have v55 : IsLeftLCD (epSpanMatrix (liftMatrix 2 e2_n5_m5)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2_n5_m5) : Set (Fin 5 → Ep 2)) = 1 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2_n5_m5)) := by
    have h := verify_free_epLCD_hyperplane_amds e2_n5_m5 ![1, 1, 1, 0, 0] rfl (by decide)
      (by decide) (by decide) ⟨3, by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  have v56 := verify_free_epLCD_top (p := 2) (n := 5)
  have v61 : IsLeftLCD (epSpanMatrix (liftMatrix 2 e2_n6_m1)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2_n6_m1) : Set (Fin 6 → Ep 2)) = 5 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2_n6_m1)) := by
    have h := verify_free_epLCD_mds_or_amds (d := 5) e2_n6_m1 (by decide) (by decide)
      ⟨![1], by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.2 rfl⟩
  have v62 : IsLeftLCD (epSpanMatrix (liftMatrix 2 e2_n6_m2)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2_n6_m2) : Set (Fin 6 → Ep 2)) = 2 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2_n6_m2)) := by
    have h := verify_free_epLCD_mds_or_amds (d := 2) e2_n6_m2 (by decide) (by decide)
      ⟨![1, 0, 0, 0], by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.2 rfl⟩
  have v63 : IsLeftLCD (epSpanMatrix (liftMatrix 2 e2_n6_m3)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2_n6_m3) : Set (Fin 6 → Ep 2)) = 2 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2_n6_m3)) := by
    have h := verify_free_epLCD_mds_or_amds (d := 2) e2_n6_m3 (by decide) (by decide)
      ⟨![0, 0, 1, 0], by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.2 rfl⟩
  have v64 : IsLeftLCD (epSpanMatrix (liftMatrix 2 e2_n6_m4)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2_n6_m4) : Set (Fin 6 → Ep 2)) = 2 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2_n6_m4)) := by
    have h := verify_free_epLCD_mds_or_amds (d := 2) e2_n6_m4 (by decide) (by decide)
      ⟨![1, 0, 0, 0], by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.2 rfl⟩
  have v65 : IsLeftLCD (epSpanMatrix (liftMatrix 2 e2_n6_m5)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2_n6_m5) : Set (Fin 6 → Ep 2)) = 2 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2_n6_m5)) := by
    have h := verify_free_epLCD_mds_or_amds (d := 2) e2_n6_m5 (by decide) (by decide)
      ⟨![1, 0, 0, 0], by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.2 rfl⟩
  have v66 : IsLeftLCD (epSpanMatrix (liftMatrix 2 e2_n6_m6)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2_n6_m6) : Set (Fin 6 → Ep 2)) = 1 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2_n6_m6)) := by
    have hM : (e2_n6_m6 * e2_n6_m6ᵀ) *
        Matrix.of ![![1, 0, 0, 0, 0], ![0, 0, 1, 1, 1], ![0, 1, 0, 1, 1],
          ![0, 1, 1, 0, 1], ![0, 1, 1, 1, 0]] = 1 := by decide
    have hdet : (e2_n6_m6 * e2_n6_m6ᵀ).det ≠ 0 :=
      det_ne_zero_of_mul_eq_one (e2_n6_m6 * e2_n6_m6ᵀ) _ hM
    have h := verify_free_epLCD_hyperplane_amds e2_n6_m6 ![1, 0, 1, 1, 1, 1] rfl hdet
      (by decide) (by decide) ⟨1, by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  have v67 : IsLeftLCD (epSpanMatrix (liftMatrix 2 e2_n6_m7)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2_n6_m7) : Set (Fin 6 → Ep 2)) = 1 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2_n6_m7)) := by
    have hM : (e2_n6_m7 * e2_n6_m7ᵀ) * 1 = 1 := by decide
    have hdet : (e2_n6_m7 * e2_n6_m7ᵀ).det ≠ 0 :=
      det_ne_zero_of_mul_eq_one (e2_n6_m7 * e2_n6_m7ᵀ) 1 hM
    have h := verify_free_epLCD_hyperplane_amds e2_n6_m7 ![1, 0, 0, 0, 0, 0] rfl hdet
      (by decide) (by decide) ⟨1, by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  have v68 : IsLeftLCD (epSpanMatrix (liftMatrix 2 e2_n6_m8)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2_n6_m8) : Set (Fin 6 → Ep 2)) = 1 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2_n6_m8)) := by
    have hM : (e2_n6_m8 * e2_n6_m8ᵀ) * (e2_n6_m8 * e2_n6_m8ᵀ) = 1 := by decide
    have hdet : (e2_n6_m8 * e2_n6_m8ᵀ).det ≠ 0 :=
      det_ne_zero_of_mul_eq_one (e2_n6_m8 * e2_n6_m8ᵀ) _ hM
    have h := verify_free_epLCD_hyperplane_amds e2_n6_m8 ![1, 0, 0, 0, 1, 1] rfl hdet
      (by decide) (by decide) ⟨1, by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  have v69 := verify_free_epLCD_top (p := 2) (n := 6)
  exact ⟨v11, v21, v22, v31, v32, v33, v34, v41, v42, v43, v44, v45, v46,
    v51, v52, v53, v54, v55, v56, v61, v62, v63, v64, v65, v66, v67, v68, v69⟩

/-- Pairwise monomial inequivalence of all distinct codes of the same length in Table 5
(`\\label{Tab5}`) of the paper ($n \in \{2, 3, 4, 5, 6\}$, covering all $73$ unordered pairs). -/
theorem table5_pairwise_inequiv :
    (let c2 : Fin 2 → EpCode 2 (Fin 2) :=
      ![epSpanMatrix (liftMatrix 2 e2_n2_m1), epSpanMatrix (liftMatrix 2 e2_n2_m2)]
     ∀ i j : Fin 2, i ≠ j → ¬ IsEpMonomialEquivalent (c2 i) (c2 j)) ∧
    (let c3 : Fin 4 → EpCode 2 (Fin 3) :=
      ![epSpanMatrix (liftMatrix 2 e2_n3_m1), epSpanMatrix (liftMatrix 2 e2_n3_m2),
        epSpanMatrix (liftMatrix 2 e2_n3_m3), epSpanMatrix (liftMatrix 2 e2_n3_m4)]
     ∀ i j : Fin 4, i ≠ j → ¬ IsEpMonomialEquivalent (c3 i) (c3 j)) ∧
    (let c4 : Fin 6 → EpCode 2 (Fin 4) :=
      ![epSpanMatrix (liftMatrix 2 e2_n4_m1), epSpanMatrix (liftMatrix 2 e2_n4_m2),
        epSpanMatrix (liftMatrix 2 e2_n4_m3), epSpanMatrix (liftMatrix 2 e2_n4_m4),
        epSpanMatrix (liftMatrix 2 e2_n4_m5), epSpanMatrix (liftMatrix 2 e2_n4_m6)]
     ∀ i j : Fin 6, i ≠ j → ¬ IsEpMonomialEquivalent (c4 i) (c4 j)) ∧
    (let c5 : Fin 6 → EpCode 2 (Fin 5) :=
      ![epSpanMatrix (liftMatrix 2 e2_n5_m1), epSpanMatrix (liftMatrix 2 e2_n5_m2),
        epSpanMatrix (liftMatrix 2 e2_n5_m3), epSpanMatrix (liftMatrix 2 e2_n5_m4),
        epSpanMatrix (liftMatrix 2 e2_n5_m5), epSpanMatrix (liftMatrix 2 e2_n5_m6)]
     ∀ i j : Fin 6, i ≠ j → ¬ IsEpMonomialEquivalent (c5 i) (c5 j)) ∧
    (let c6 : Fin 9 → EpCode 2 (Fin 6) :=
      ![epSpanMatrix (liftMatrix 2 e2_n6_m1), epSpanMatrix (liftMatrix 2 e2_n6_m2),
        epSpanMatrix (liftMatrix 2 e2_n6_m3), epSpanMatrix (liftMatrix 2 e2_n6_m4),
        epSpanMatrix (liftMatrix 2 e2_n6_m5), epSpanMatrix (liftMatrix 2 e2_n6_m6),
        epSpanMatrix (liftMatrix 2 e2_n6_m7), epSpanMatrix (liftMatrix 2 e2_n6_m8),
        epSpanMatrix (liftMatrix 2 e2_n6_m9)]
     ∀ i j : Fin 9, i ≠ j → ¬ IsEpMonomialEquivalent (c6 i) (c6 j)) := by
  rcases table5_valid with
    ⟨_v11, v21, v22, v31, v32, v33, v34, v41, v42, v43, v44, v45, v46,
      v51, v52, v53, v54, v55, v56, v61, v62, v63, v64, v65, v66, v67, v68, v69⟩
  have hdet66 : (e2_n6_m6 * e2_n6_m6ᵀ).det ≠ 0 := by
    have hM : (e2_n6_m6 * e2_n6_m6ᵀ) *
        Matrix.of ![![1, 0, 0, 0, 0], ![0, 0, 1, 1, 1], ![0, 1, 0, 1, 1],
          ![0, 1, 1, 0, 1], ![0, 1, 1, 1, 0]] = 1 := by decide
    exact det_ne_zero_of_mul_eq_one (e2_n6_m6 * e2_n6_m6ᵀ) _ hM
  have hdet67 : (e2_n6_m7 * e2_n6_m7ᵀ).det ≠ 0 := by
    have hM : (e2_n6_m7 * e2_n6_m7ᵀ) * 1 = 1 := by decide
    exact det_ne_zero_of_mul_eq_one (e2_n6_m7 * e2_n6_m7ᵀ) 1 hM
  have hdet68 : (e2_n6_m8 * e2_n6_m8ᵀ).det ≠ 0 := by
    have hM : (e2_n6_m8 * e2_n6_m8ᵀ) * (e2_n6_m8 * e2_n6_m8ᵀ) = 1 := by decide
    exact det_ne_zero_of_mul_eq_one (e2_n6_m8 * e2_n6_m8ᵀ) _ hM
  have h4_23 := not_isEpMonomialEquivalent_of_weightCount_ne e2_n4_m2 e2_n4_m3 (w := 2)
    (by decide) (by decide) (by decide)
  have h4_45 := not_isEpMonomialEquivalent_of_weightCount_ne e2_n4_m4 e2_n4_m5 (w := 1)
    (by decide) (by decide) (by decide)
  have h5_35 := not_isEpMonomialEquivalent_of_hyperplane_zeros_ne
    e2_n5_m3 e2_n5_m5 ![1, 0, 0, 0, 0] ![1, 1, 1, 0, 0] rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide)
  have h6_23 := not_isEpMonomialEquivalent_of_weightCount_ne e2_n6_m2 e2_n6_m3 (w := 2)
    (by decide) (by decide) (by decide)
  have h6_24 := not_isEpMonomialEquivalent_of_weightCount_ne e2_n6_m2 e2_n6_m4 (w := 3)
    (by decide) (by decide) (by decide)
  have h6_25 := not_isEpMonomialEquivalent_of_weightCount_ne e2_n6_m2 e2_n6_m5 (w := 2)
    (by decide) (by decide) (by decide)
  have h6_34 := not_isEpMonomialEquivalent_of_weightCount_ne e2_n6_m3 e2_n6_m4 (w := 2)
    (by decide) (by decide) (by decide)
  have h6_35 := not_isEpMonomialEquivalent_of_weightCount_ne e2_n6_m3 e2_n6_m5 (w := 2)
    (by decide) (by decide) (by decide)
  have h6_45 := not_isEpMonomialEquivalent_of_weightCount_ne e2_n6_m4 e2_n6_m5 (w := 2)
    (by decide) (by decide) (by decide)
  have h6_67 := not_isEpMonomialEquivalent_of_hyperplane_zeros_ne
    e2_n6_m6 e2_n6_m7 ![1, 0, 1, 1, 1, 1] ![1, 0, 0, 0, 0, 0] rfl
    hdet66 hdet67 (by decide) (by decide) (by decide) (by decide)
    ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide)
  have h6_68 := not_isEpMonomialEquivalent_of_hyperplane_zeros_ne
    e2_n6_m6 e2_n6_m8 ![1, 0, 1, 1, 1, 1] ![1, 0, 0, 0, 1, 1] rfl
    hdet66 hdet68 (by decide) (by decide) (by decide) (by decide)
    ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide)
  have h6_78 := not_isEpMonomialEquivalent_of_hyperplane_zeros_ne
    e2_n6_m7 e2_n6_m8 ![1, 0, 0, 0, 0, 0] ![1, 0, 0, 0, 1, 1] rfl
    hdet67 hdet68 (by decide) (by decide) (by decide) (by decide)
    ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine pairwise_not_isEpMonomialEquivalent_of_tags _ ![1, 1] ![false, true]
      (fun i ↦ by
        fin_cases i
        · exact v21.2.1
        · exact v22.2.1)
      (fun i ↦ by
        fin_cases i
        · simpa using v21.2.2
        · simpa using v22.2.2)
      [] (by decide) (fun pq hpq ↦ by simp at hpq)
  · refine pairwise_not_isEpMonomialEquivalent_of_tags _ ![3, 2, 1, 1] ![true, true, false, true]
      (fun i ↦ by
        fin_cases i
        · exact v31.2.1
        · exact v32.2.1
        · exact v33.2.1
        · exact v34.2.1)
      (fun i ↦ by
        fin_cases i
        · simpa using v31.2.2
        · simpa using v32.2.2
        · simpa using v33.2.2
        · simpa using v34.2.2)
      [] (by decide) (fun pq hpq ↦ by simp at hpq)
  · refine pairwise_not_isEpMonomialEquivalent_of_tags _
      ![3, 2, 2, 1, 1, 1] ![false, false, false, false, false, true]
      (fun i ↦ by
        fin_cases i
        · exact v41.2.1
        · exact v42.2.1
        · exact v43.2.1
        · exact v44.2.1
        · exact v45.2.1
        · exact v46.2.1)
      (fun i ↦ by
        fin_cases i
        · simpa using v41.2.2
        · simpa using v42.2.2
        · simpa using v43.2.2
        · simpa using v44.2.2
        · simpa using v45.2.2
        · simpa using v46.2.2)
      [(1, 2), (3, 4)] (by decide)
      (fun pq hpq ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq
        rcases hpq with rfl | rfl
        · exact h4_23
        · exact h4_45)
  · refine pairwise_not_isEpMonomialEquivalent_of_tags _
      ![5, 2, 1, 2, 1, 1] ![true, false, false, true, false, true]
      (fun i ↦ by
        fin_cases i
        · exact v51.2.1
        · exact v52.2.1
        · exact v53.2.1
        · exact v54.2.1
        · exact v55.2.1
        · exact v56.2.1)
      (fun i ↦ by
        fin_cases i
        · simpa using v51.2.2
        · simpa using v52.2.2
        · simpa using v53.2.2
        · simpa using v54.2.2
        · simpa using v55.2.2
        · simpa using v56.2.2)
      [(2, 4)] (by decide)
      (fun pq hpq ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq
        rcases hpq with rfl
        exact h5_35)
  · refine pairwise_not_isEpMonomialEquivalent_of_tags _
      ![5, 2, 2, 2, 2, 1, 1, 1, 1]
      ![false, false, false, false, false, false, false, false, true]
      (fun i ↦ by
        fin_cases i
        · exact v61.2.1
        · exact v62.2.1
        · exact v63.2.1
        · exact v64.2.1
        · exact v65.2.1
        · exact v66.2.1
        · exact v67.2.1
        · exact v68.2.1
        · exact v69.2.1)
      (fun i ↦ by
        fin_cases i
        · simpa using v61.2.2
        · simpa using v62.2.2
        · simpa using v63.2.2
        · simpa using v64.2.2
        · simpa using v65.2.2
        · simpa using v66.2.2
        · simpa using v67.2.2
        · simpa using v68.2.2
        · simpa using v69.2.2)
      [(1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (5, 6), (5, 7), (6, 7)] (by decide)
      (fun pq hpq ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq
        rcases hpq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact h6_23
        · exact h6_24
        · exact h6_25
        · exact h6_34
        · exact h6_35
        · exact h6_45
        · exact h6_67
        · exact h6_68
        · exact h6_78)

end Table5

end EpCode

end Papers.arxiv_2501_03016
