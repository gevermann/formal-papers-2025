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
# Table 6: Monomial Inequivalent MDS and AMDS LCD Codes over $E_3$

This module formalizes Table 6 of `arXiv:2501.03016` (excluding the flawed $n = 3$
duplicate row `2r r 0` listed with distance `1`, which is isolated in `Errata.lean`), constructing
the 38 valid MDS and AMDS left $E_3$-LCD codes of lengths $n \le 6$, verifying that each is left
$E_3$-LCD with its tabulated minimum distance and MDS/AMDS classification (`table6_valid`), and
proving pairwise monomial inequivalence across all distinct valid codes of the same length
(`table6_pairwise_inequiv`).

## Source correspondence

- Subsection 3.1, Table 6
  (`Classification_of_LCD_and_self-dual_codes.tex`,
  lines 689–890): Monomial inequivalent MDS and AMDS LCD codes over $E_3$ for $n = 1, \dots, 6$.

## Formalization Notes

- In Table 6 (`\label{Tab6}`, lines 713–715), the second $n = 3$ entry
  $\begin{pmatrix} 2r & r & 0 \end{pmatrix}$ is listed with minimum distance $1$, whereas its
  actual minimum distance is $2$ (AMDS, since $k = 1, d = 2, n = 3$) and it is monomial equivalent
  over $E_3$ to the first $n = 3$ entry $\begin{pmatrix} r & r & 0 \end{pmatrix}$. See
  `Errata.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2501_03016

open scoped Matrix

open TauCeti

namespace EpCode

section Table6

private lemma det_ne_zero_of_mul_eq_one {F : Type*} [Field F] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) F) (h : A * B = 1) : A.det ≠ 0 := by
  intro h0
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hd
  exact zero_ne_one hd

/-- Table 6 entry ($n=1, k=1, d=1$, MDS). -/
def e3_n1_m1 : Matrix (Fin 1) (Fin 1) (ZMod 3) := 1

/-- Table 6 entry ($n=2, k=1, d=2$, MDS). -/
def e3_n2_m1 : Matrix (Fin 1) (Fin 2) (ZMod 3) :=
  Matrix.of ![![1, 1]]
/-- Table 6 entry ($n=2, k=1, d=1$, AMDS). -/
def e3_n2_m2 : Matrix (Fin 1) (Fin 2) (ZMod 3) :=
  Matrix.of ![![1, 0]]
/-- Table 6 entry ($n=2, k=2, d=1$, MDS). -/
def e3_n2_m3 : Matrix (Fin 2) (Fin 2) (ZMod 3) := 1

/-- Table 6 entry ($n=3, k=1, d=2$, AMDS). -/
def e3_n3_m1 : Matrix (Fin 1) (Fin 3) (ZMod 3) :=
  Matrix.of ![![1, 1, 0]]
/-- Defining equation for `e3_n3_m1`. -/
theorem e3_n3_m1_eq : e3_n3_m1 = Matrix.of ![![1, 1, 0]] := by rfl
/-- Table 6 entry ($n=3, k=2, d=1$, AMDS). -/
def e3_n3_m3 : Matrix (Fin 2) (Fin 3) (ZMod 3) :=
  Matrix.of ![![0, 1, 0], ![0, 0, 1]]
/-- Defining equation for `e3_n3_m3`. -/
theorem e3_n3_m3_eq : e3_n3_m3 = Matrix.of ![![0, 1, 0], ![0, 0, 1]] := by rfl
/-- Table 6 entry ($n=3, k=3, d=1$, MDS). -/
def e3_n3_m4 : Matrix (Fin 3) (Fin 3) (ZMod 3) := 1

/-- Table 6 entry ($n=4, k=1, d=4$, MDS). -/
def e3_n4_m1 : Matrix (Fin 1) (Fin 4) (ZMod 3) :=
  Matrix.of ![![1, 2, 2, 1]]
/-- Table 6 entry ($n=4, k=2, d=2$, AMDS). -/
def e3_n4_m2 : Matrix (Fin 2) (Fin 4) (ZMod 3) :=
  Matrix.of ![![1, 0, 1, 0], ![0, 1, 2, 1]]
/-- Table 6 entry ($n=4, k=2, d=2$, AMDS). -/
def e3_n4_m3 : Matrix (Fin 2) (Fin 4) (ZMod 3) :=
  Matrix.of ![![1, 0, 1, 0], ![0, 1, 0, 1]]
/-- Table 6 entry ($n=4, k=3, d=1$, AMDS). -/
def e3_n4_m4 : Matrix (Fin 3) (Fin 4) (ZMod 3) :=
  Matrix.of ![![0, 1, 0, 0], ![1, 0, 1, 0], ![0, 0, 0, 1]]
/-- Table 6 entry ($n=4, k=3, d=2$, MDS). -/
def e3_n4_m5 : Matrix (Fin 3) (Fin 4) (ZMod 3) :=
  Matrix.of ![![1, 1, 0, 0], ![1, 0, 1, 0], ![2, 0, 0, 1]]
/-- Table 6 entry ($n=4, k=3, d=1$, AMDS). -/
def e3_n4_m6 : Matrix (Fin 3) (Fin 4) (ZMod 3) :=
  Matrix.of ![![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
/-- Table 6 entry ($n=4, k=4, d=1$, MDS). -/
def e3_n4_m7 : Matrix (Fin 4) (Fin 4) (ZMod 3) := 1

/-- Table 6 entry ($n=5, k=1, d=5$, MDS). -/
def e3_n5_m1 : Matrix (Fin 1) (Fin 5) (ZMod 3) :=
  Matrix.of ![![1, 1, 1, 1, 1]]
/-- Table 6 entry ($n=5, k=1, d=4$, AMDS). -/
def e3_n5_m2 : Matrix (Fin 1) (Fin 5) (ZMod 3) :=
  Matrix.of ![![1, 1, 2, 0, 1]]
/-- Table 6 entry ($n=5, k=2, d=3$, AMDS). -/
def e3_n5_m3 : Matrix (Fin 2) (Fin 5) (ZMod 3) :=
  Matrix.of ![![1, 0, 2, 0, 1], ![0, 1, 2, 2, 0]]
/-- Table 6 entry ($n=5, k=3, d=2$, AMDS). -/
def e3_n5_m4 : Matrix (Fin 3) (Fin 5) (ZMod 3) :=
  Matrix.of ![![1, 0, 1, 0, 0], ![1, 0, 0, 1, 0], ![2, 0, 0, 0, 1]]
/-- Table 6 entry ($n=5, k=3, d=2$, AMDS). -/
def e3_n5_m5 : Matrix (Fin 3) (Fin 5) (ZMod 3) :=
  Matrix.of ![![1, 1, 1, 0, 0], ![0, 1, 0, 1, 0], ![2, 0, 0, 0, 1]]
/-- Table 6 entry ($n=5, k=3, d=2$, AMDS). -/
def e3_n5_m6 : Matrix (Fin 3) (Fin 5) (ZMod 3) :=
  Matrix.of ![![0, 1, 1, 0, 0], ![1, 1, 0, 1, 0], ![0, 2, 0, 0, 1]]
/-- Table 6 entry ($n=5, k=4, d=2$, MDS). -/
def e3_n5_m7 : Matrix (Fin 4) (Fin 5) (ZMod 3) :=
  Matrix.of ![![2, 1, 0, 0, 0], ![2, 0, 1, 0, 0], ![2, 0, 0, 1, 0], ![2, 0, 0, 0, 1]]
/-- Table 6 entry ($n=5, k=4, d=1$, AMDS). -/
def e3_n5_m8 : Matrix (Fin 4) (Fin 5) (ZMod 3) :=
  Matrix.of ![![2, 1, 0, 0, 0], ![1, 0, 1, 0, 0], ![0, 0, 0, 1, 0], ![2, 0, 0, 0, 1]]
/-- Table 6 entry ($n=5, k=4, d=1$, AMDS). -/
def e3_n5_m9 : Matrix (Fin 4) (Fin 5) (ZMod 3) :=
  Matrix.of ![![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]]
/-- Table 6 entry ($n=5, k=4, d=1$, AMDS). -/
def e3_n5_m10 : Matrix (Fin 4) (Fin 5) (ZMod 3) :=
  Matrix.of ![![2, 1, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]]
/-- Table 6 entry ($n=5, k=5, d=1$, MDS). -/
def e3_n5_m11 : Matrix (Fin 5) (Fin 5) (ZMod 3) := 1

/-- Table 6 entry ($n=6, k=1, d=5$, AMDS). -/
def e3_n6_m1 : Matrix (Fin 1) (Fin 6) (ZMod 3) :=
  Matrix.of ![![1, 1, 2, 0, 2, 1]]
/-- Table 6 entry ($n=6, k=2, d=4$, AMDS). -/
def e3_n6_m2 : Matrix (Fin 2) (Fin 6) (ZMod 3) :=
  Matrix.of ![![1, 0, 1, 1, 1, 1], ![0, 1, 2, 2, 1, 1]]
/-- Table 6 entry ($n=6, k=3, d=3$, AMDS). -/
def e3_n6_m3 : Matrix (Fin 3) (Fin 6) (ZMod 3) :=
  Matrix.of ![![1, 0, 0, 2, 0, 1], ![0, 1, 0, 2, 2, 0], ![0, 0, 1, 0, 2, 1]]
/-- Table 6 entry ($n=6, k=3, d=3$, AMDS). -/
def e3_n6_m4 : Matrix (Fin 3) (Fin 6) (ZMod 3) :=
  Matrix.of ![![1, 0, 0, 2, 0, 1], ![0, 1, 0, 2, 2, 0], ![0, 0, 1, 2, 2, 1]]
/-- Table 6 entry ($n=6, k=4, d=2$, AMDS). -/
def e3_n6_m5 : Matrix (Fin 4) (Fin 6) (ZMod 3) :=
  Matrix.of ![![2, 0, 1, 0, 0, 0], ![0, 2, 0, 1, 0, 0],
    ![0, 1, 0, 0, 1, 0], ![0, 2, 0, 0, 0, 1]]
/-- Table 6 entry ($n=6, k=4, d=2$, AMDS). -/
def e3_n6_m6 : Matrix (Fin 4) (Fin 6) (ZMod 3) :=
  Matrix.of ![![2, 1, 1, 0, 0, 0], ![2, 1, 0, 1, 0, 0],
    ![2, 2, 0, 0, 1, 0], ![2, 2, 0, 0, 0, 1]]
/-- Table 6 entry ($n=6, k=4, d=2$, AMDS). -/
def e3_n6_m7 : Matrix (Fin 4) (Fin 6) (ZMod 3) :=
  Matrix.of ![![2, 0, 1, 0, 0, 0], ![2, 0, 0, 1, 0, 0],
    ![2, 0, 0, 0, 1, 0], ![2, 0, 0, 0, 0, 1]]
/-- Table 6 entry ($n=6, k=4, d=2$, AMDS). -/
def e3_n6_m8 : Matrix (Fin 4) (Fin 6) (ZMod 3) :=
  Matrix.of ![![2, 1, 1, 0, 0, 0], ![0, 1, 0, 1, 0, 0],
    ![0, 2, 0, 0, 1, 0], ![1, 2, 0, 0, 0, 1]]
/-- Table 6 entry ($n=6, k=5, d=1$, AMDS). -/
def e3_n6_m9 : Matrix (Fin 5) (Fin 6) (ZMod 3) :=
  Matrix.of ![![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0],
    ![1, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1]]
/-- Table 6 entry ($n=6, k=5, d=1$, AMDS). -/
def e3_n6_m10 : Matrix (Fin 5) (Fin 6) (ZMod 3) :=
  Matrix.of ![![0, 1, 0, 0, 0, 0], ![1, 0, 1, 0, 0, 0],
    ![2, 0, 0, 1, 0, 0], ![2, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1]]
/-- Table 6 entry ($n=6, k=5, d=1$, AMDS). -/
def e3_n6_m11 : Matrix (Fin 5) (Fin 6) (ZMod 3) :=
  Matrix.of ![![2, 1, 0, 0, 0, 0], ![1, 0, 1, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0], ![1, 0, 0, 0, 1, 0], ![2, 0, 0, 0, 0, 1]]
/-- Table 6 entry ($n=6, k=5, d=1$, AMDS). -/
def e3_n6_m12 : Matrix (Fin 5) (Fin 6) (ZMod 3) :=
  Matrix.of ![![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1]]
/-- Table 6 entry ($n=6, k=6, d=1$, MDS). -/
def e3_n6_m13 : Matrix (Fin 6) (Fin 6) (ZMod 3) := 1

/-- Verification of every valid row of Table 6 of the paper ($n = 1, \dots, 6$
over $E_3$, excluding the erroneous duplicate $n = 3$ entry `(2r, r, 0)` isolated in `Errata.lean`):
each code is left $E_3$-LCD with its tabulated minimum distance and MDS/AMDS classification. -/
theorem table6_valid :
    (IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n1_m1)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n1_m1) : Set (Fin 1 → Ep 3)) = 1 ∧
      IsEpMDS (epSpanMatrix (liftMatrix 3 e3_n1_m1))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n2_m1)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n2_m1) : Set (Fin 2 → Ep 3)) = 2 ∧
      IsEpMDS (epSpanMatrix (liftMatrix 3 e3_n2_m1))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n2_m2)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n2_m2) : Set (Fin 2 → Ep 3)) = 1 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 3 e3_n2_m2))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n2_m3)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n2_m3) : Set (Fin 2 → Ep 3)) = 1 ∧
      IsEpMDS (epSpanMatrix (liftMatrix 3 e3_n2_m3))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n3_m1)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n3_m1) : Set (Fin 3 → Ep 3)) = 2 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 3 e3_n3_m1))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n3_m3)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n3_m3) : Set (Fin 3 → Ep 3)) = 1 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 3 e3_n3_m3))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n3_m4)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n3_m4) : Set (Fin 3 → Ep 3)) = 1 ∧
      IsEpMDS (epSpanMatrix (liftMatrix 3 e3_n3_m4))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n4_m1)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n4_m1) : Set (Fin 4 → Ep 3)) = 4 ∧
      IsEpMDS (epSpanMatrix (liftMatrix 3 e3_n4_m1))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n4_m2)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n4_m2) : Set (Fin 4 → Ep 3)) = 2 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 3 e3_n4_m2))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n4_m3)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n4_m3) : Set (Fin 4 → Ep 3)) = 2 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 3 e3_n4_m3))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n4_m4)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n4_m4) : Set (Fin 4 → Ep 3)) = 1 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 3 e3_n4_m4))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n4_m5)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n4_m5) : Set (Fin 4 → Ep 3)) = 2 ∧
      IsEpMDS (epSpanMatrix (liftMatrix 3 e3_n4_m5))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n4_m6)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n4_m6) : Set (Fin 4 → Ep 3)) = 1 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 3 e3_n4_m6))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n4_m7)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n4_m7) : Set (Fin 4 → Ep 3)) = 1 ∧
      IsEpMDS (epSpanMatrix (liftMatrix 3 e3_n4_m7))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n5_m1)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n5_m1) : Set (Fin 5 → Ep 3)) = 5 ∧
      IsEpMDS (epSpanMatrix (liftMatrix 3 e3_n5_m1))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n5_m2)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n5_m2) : Set (Fin 5 → Ep 3)) = 4 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 3 e3_n5_m2))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n5_m3)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n5_m3) : Set (Fin 5 → Ep 3)) = 3 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 3 e3_n5_m3))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n5_m4)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n5_m4) : Set (Fin 5 → Ep 3)) = 2 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 3 e3_n5_m4))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n5_m5)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n5_m5) : Set (Fin 5 → Ep 3)) = 2 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 3 e3_n5_m5))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n5_m6)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n5_m6) : Set (Fin 5 → Ep 3)) = 2 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 3 e3_n5_m6))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n5_m7)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n5_m7) : Set (Fin 5 → Ep 3)) = 2 ∧
      IsEpMDS (epSpanMatrix (liftMatrix 3 e3_n5_m7))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n5_m8)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n5_m8) : Set (Fin 5 → Ep 3)) = 1 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 3 e3_n5_m8))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n5_m9)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n5_m9) : Set (Fin 5 → Ep 3)) = 1 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 3 e3_n5_m9))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n5_m10)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n5_m10) : Set (Fin 5 → Ep 3)) = 1 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 3 e3_n5_m10))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n5_m11)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n5_m11) : Set (Fin 5 → Ep 3)) = 1 ∧
      IsEpMDS (epSpanMatrix (liftMatrix 3 e3_n5_m11))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n6_m1)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n6_m1) : Set (Fin 6 → Ep 3)) = 5 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 3 e3_n6_m1))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n6_m2)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n6_m2) : Set (Fin 6 → Ep 3)) = 4 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 3 e3_n6_m2))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n6_m3)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n6_m3) : Set (Fin 6 → Ep 3)) = 3 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 3 e3_n6_m3))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n6_m4)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n6_m4) : Set (Fin 6 → Ep 3)) = 3 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 3 e3_n6_m4))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n6_m5)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n6_m5) : Set (Fin 6 → Ep 3)) = 2 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 3 e3_n6_m5))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n6_m6)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n6_m6) : Set (Fin 6 → Ep 3)) = 2 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 3 e3_n6_m6))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n6_m7)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n6_m7) : Set (Fin 6 → Ep 3)) = 2 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 3 e3_n6_m7))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n6_m8)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n6_m8) : Set (Fin 6 → Ep 3)) = 2 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 3 e3_n6_m8))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n6_m9)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n6_m9) : Set (Fin 6 → Ep 3)) = 1 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 3 e3_n6_m9))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n6_m10)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n6_m10) : Set (Fin 6 → Ep 3)) = 1 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 3 e3_n6_m10))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n6_m11)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n6_m11) : Set (Fin 6 → Ep 3)) = 1 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 3 e3_n6_m11))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n6_m12)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n6_m12) : Set (Fin 6 → Ep 3)) = 1 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 3 e3_n6_m12))) ∧
    (IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n6_m13)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n6_m13) : Set (Fin 6 → Ep 3)) = 1 ∧
      IsEpMDS (epSpanMatrix (liftMatrix 3 e3_n6_m13))) := by
  have v11 := verify_free_epLCD_top (p := 3) (n := 1)
  have v21 : IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n2_m1)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n2_m1) : Set (Fin 2 → Ep 3)) = 2 ∧
      IsEpMDS (epSpanMatrix (liftMatrix 3 e3_n2_m1)) := by
    have h := verify_free_epLCD_mds_or_amds (d := 2) e3_n2_m1 (by decide) (by decide)
      ⟨![1], by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.1 rfl⟩
  have v22 : IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n2_m2)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n2_m2) : Set (Fin 2 → Ep 3)) = 1 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 3 e3_n2_m2)) := by
    have h := verify_free_epLCD_mds_or_amds (d := 1) e3_n2_m2 (by decide) (by decide)
      ⟨![1], by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.2 rfl⟩
  have v23 := verify_free_epLCD_top (p := 3) (n := 2)
  have v31 : IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n3_m1)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n3_m1) : Set (Fin 3 → Ep 3)) = 2 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 3 e3_n3_m1)) := by
    have h := verify_free_epLCD_mds_or_amds (d := 2) e3_n3_m1 (by decide) (by decide)
      ⟨![1], by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.2 rfl⟩
  have v33 : IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n3_m3)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n3_m3) : Set (Fin 3 → Ep 3)) = 1 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 3 e3_n3_m3)) := by
    have h := verify_free_epLCD_mds_or_amds (d := 1) e3_n3_m3 (by decide) (by decide)
      ⟨![1, 0], by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.2 rfl⟩
  have v34 := verify_free_epLCD_top (p := 3) (n := 3)
  have v41 : IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n4_m1)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n4_m1) : Set (Fin 4 → Ep 3)) = 4 ∧
      IsEpMDS (epSpanMatrix (liftMatrix 3 e3_n4_m1)) := by
    have h := verify_free_epLCD_mds_or_amds (d := 4) e3_n4_m1 (by decide) (by decide)
      ⟨![1], by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.1 rfl⟩
  have v42 : IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n4_m2)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n4_m2) : Set (Fin 4 → Ep 3)) = 2 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 3 e3_n4_m2)) := by
    have h := verify_free_epLCD_mds_or_amds (d := 2) e3_n4_m2 (by decide) (by decide)
      ⟨![1, 0], by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.2 rfl⟩
  have v43 : IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n4_m3)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n4_m3) : Set (Fin 4 → Ep 3)) = 2 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 3 e3_n4_m3)) := by
    have h := verify_free_epLCD_mds_or_amds (d := 2) e3_n4_m3 (by decide) (by decide)
      ⟨![1, 0], by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.2 rfl⟩
  have v44 : IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n4_m4)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n4_m4) : Set (Fin 4 → Ep 3)) = 1 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 3 e3_n4_m4)) := by
    have h := verify_free_epLCD_mds_or_amds (d := 1) e3_n4_m4 (by decide) (by decide)
      ⟨![1, 0, 0], by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.2 rfl⟩
  have v45 : IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n4_m5)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n4_m5) : Set (Fin 4 → Ep 3)) = 2 ∧
      IsEpMDS (epSpanMatrix (liftMatrix 3 e3_n4_m5)) := by
    have h := verify_free_epLCD_mds_or_amds (d := 2) e3_n4_m5 (by decide) (by decide)
      ⟨![1, 0, 0], by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.1 rfl⟩
  have v46 : IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n4_m6)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n4_m6) : Set (Fin 4 → Ep 3)) = 1 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 3 e3_n4_m6)) := by
    have h := verify_free_epLCD_mds_or_amds (d := 1) e3_n4_m6 (by decide) (by decide)
      ⟨![1, 0, 0], by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.2 rfl⟩
  have v47 := verify_free_epLCD_top (p := 3) (n := 4)
  have v51 : IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n5_m1)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n5_m1) : Set (Fin 5 → Ep 3)) = 5 ∧
      IsEpMDS (epSpanMatrix (liftMatrix 3 e3_n5_m1)) := by
    have h := verify_free_epLCD_mds_or_amds (d := 5) e3_n5_m1 (by decide) (by decide)
      ⟨![1], by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.1 rfl⟩
  have v52 : IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n5_m2)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n5_m2) : Set (Fin 5 → Ep 3)) = 4 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 3 e3_n5_m2)) := by
    have h := verify_free_epLCD_mds_or_amds (d := 4) e3_n5_m2 (by decide) (by decide)
      ⟨![1], by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.2 rfl⟩
  have v53 : IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n5_m3)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n5_m3) : Set (Fin 5 → Ep 3)) = 3 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 3 e3_n5_m3)) := by
    have h := verify_free_epLCD_mds_or_amds (d := 3) e3_n5_m3 (by decide) (by decide)
      ⟨![1, 0], by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.2 rfl⟩
  have v54 : IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n5_m4)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n5_m4) : Set (Fin 5 → Ep 3)) = 2 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 3 e3_n5_m4)) := by
    have h := verify_free_epLCD_mds_or_amds (d := 2) e3_n5_m4 (by decide) (by decide)
      ⟨![1, 0, 0], by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.2 rfl⟩
  have v55 : IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n5_m5)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n5_m5) : Set (Fin 5 → Ep 3)) = 2 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 3 e3_n5_m5)) := by
    have h := verify_free_epLCD_mds_or_amds (d := 2) e3_n5_m5 (by decide) (by decide)
      ⟨![0, 1, 0], by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.2 rfl⟩
  have v56 : IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n5_m6)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n5_m6) : Set (Fin 5 → Ep 3)) = 2 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 3 e3_n5_m6)) := by
    have h := verify_free_epLCD_mds_or_amds (d := 2) e3_n5_m6 (by decide) (by decide)
      ⟨![1, 0, 0], by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.2 rfl⟩
  have v57 : IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n5_m7)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n5_m7) : Set (Fin 5 → Ep 3)) = 2 ∧
      IsEpMDS (epSpanMatrix (liftMatrix 3 e3_n5_m7)) := by
    have h := verify_free_epLCD_mds_or_amds (d := 2) e3_n5_m7 (by decide) (by decide)
      ⟨![1, 0, 0, 0], by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.1 rfl⟩
  have v58 : IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n5_m8)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n5_m8) : Set (Fin 5 → Ep 3)) = 1 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 3 e3_n5_m8)) := by
    have h := verify_free_epLCD_hyperplane_amds e3_n5_m8 ![1, 1, 2, 0, 1] rfl (by decide)
      (by decide) (by decide) ⟨3, by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  have v59 : IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n5_m9)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n5_m9) : Set (Fin 5 → Ep 3)) = 1 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 3 e3_n5_m9)) := by
    have h := verify_free_epLCD_hyperplane_amds e3_n5_m9 ![1, 0, 0, 0, 0] rfl (by decide)
      (by decide) (by decide) ⟨1, by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  have v510 : IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n5_m10)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n5_m10) : Set (Fin 5 → Ep 3)) = 1 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 3 e3_n5_m10)) := by
    have h := verify_free_epLCD_hyperplane_amds e3_n5_m10 ![1, 1, 0, 0, 0] rfl (by decide)
      (by decide) (by decide) ⟨2, by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  have v511 := verify_free_epLCD_top (p := 3) (n := 5)
  have v61 : IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n6_m1)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n6_m1) : Set (Fin 6 → Ep 3)) = 5 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 3 e3_n6_m1)) := by
    have h := verify_free_epLCD_mds_or_amds (d := 5) e3_n6_m1 (by decide) (by decide)
      ⟨![1], by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.2 rfl⟩
  have v62 : IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n6_m2)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n6_m2) : Set (Fin 6 → Ep 3)) = 4 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 3 e3_n6_m2)) := by
    have h := verify_free_epLCD_mds_or_amds (d := 4) e3_n6_m2 (by decide) (by decide)
      ⟨![1, 1], by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.2 rfl⟩
  have v63 : IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n6_m3)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n6_m3) : Set (Fin 6 → Ep 3)) = 3 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 3 e3_n6_m3)) := by
    have h := verify_free_epLCD_mds_or_amds (d := 3) e3_n6_m3 (by decide) (by decide)
      ⟨![1, 0, 0], by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.2 rfl⟩
  have v64 : IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n6_m4)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n6_m4) : Set (Fin 6 → Ep 3)) = 3 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 3 e3_n6_m4)) := by
    have h := verify_free_epLCD_mds_or_amds (d := 3) e3_n6_m4 (by decide) (by decide)
      ⟨![1, 0, 0], by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.2 rfl⟩
  have v65 : IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n6_m5)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n6_m5) : Set (Fin 6 → Ep 3)) = 2 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 3 e3_n6_m5)) := by
    have h := verify_free_epLCD_mds_or_amds (d := 2) e3_n6_m5 (by decide) (by decide)
      ⟨![1, 0, 0, 0], by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.2 rfl⟩
  have v66 : IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n6_m6)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n6_m6) : Set (Fin 6 → Ep 3)) = 2 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 3 e3_n6_m6)) := by
    have h := verify_free_epLCD_mds_or_amds (d := 2) e3_n6_m6 (by decide) (by decide)
      ⟨![1, 2, 0, 0], by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.2 rfl⟩
  have v67 : IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n6_m7)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n6_m7) : Set (Fin 6 → Ep 3)) = 2 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 3 e3_n6_m7)) := by
    have h := verify_free_epLCD_mds_or_amds (d := 2) e3_n6_m7 (by decide) (by decide)
      ⟨![1, 0, 0, 0], by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.2 rfl⟩
  have v68 : IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n6_m8)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n6_m8) : Set (Fin 6 → Ep 3)) = 2 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 3 e3_n6_m8)) := by
    have h := verify_free_epLCD_mds_or_amds (d := 2) e3_n6_m8 (by decide) (by decide)
      ⟨![0, 1, 0, 0], by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.2 rfl⟩
  have v69 : IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n6_m9)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n6_m9) : Set (Fin 6 → Ep 3)) = 1 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 3 e3_n6_m9)) := by
    have hM : (e3_n6_m9 * e3_n6_m9ᵀ) * (e3_n6_m9 * e3_n6_m9ᵀ) = 1 := by decide
    have hdet : (e3_n6_m9 * e3_n6_m9ᵀ).det ≠ 0 :=
      det_ne_zero_of_mul_eq_one (e3_n6_m9 * e3_n6_m9ᵀ) _ hM
    have h := verify_free_epLCD_hyperplane_amds e3_n6_m9 ![1, 0, 0, 2, 0, 0] rfl hdet
      (by decide) (by decide) ⟨1, by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  have v610 : IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n6_m10)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n6_m10) : Set (Fin 6 → Ep 3)) = 1 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 3 e3_n6_m10)) := by
    have hM : (e3_n6_m10 * e3_n6_m10ᵀ) *
        Matrix.of ![![1, 0, 0, 0, 0], ![0, 0, 1, 1, 0], ![0, 1, 0, 2, 0],
          ![0, 1, 2, 0, 0], ![0, 0, 0, 0, 1]] = 1 := by decide
    have hdet : (e3_n6_m10 * e3_n6_m10ᵀ).det ≠ 0 :=
      det_ne_zero_of_mul_eq_one (e3_n6_m10 * e3_n6_m10ᵀ) _ hM
    have h := verify_free_epLCD_hyperplane_amds e3_n6_m10 ![1, 0, 2, 1, 1, 0] rfl hdet
      (by decide) (by decide) ⟨1, by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  have v611 : IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n6_m11)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n6_m11) : Set (Fin 6 → Ep 3)) = 1 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 3 e3_n6_m11)) := by
    have hM : (e3_n6_m11 * e3_n6_m11ᵀ) * (e3_n6_m11 * e3_n6_m11ᵀ) = 1 := by decide
    have hdet : (e3_n6_m11 * e3_n6_m11ᵀ).det ≠ 0 :=
      det_ne_zero_of_mul_eq_one (e3_n6_m11 * e3_n6_m11ᵀ) _ hM
    have h := verify_free_epLCD_hyperplane_amds e3_n6_m11 ![1, 1, 2, 0, 2, 1] rfl hdet
      (by decide) (by decide) ⟨3, by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  have v612 : IsLeftLCD (epSpanMatrix (liftMatrix 3 e3_n6_m12)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3_n6_m12) : Set (Fin 6 → Ep 3)) = 1 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 3 e3_n6_m12)) := by
    have hM : (e3_n6_m12 * e3_n6_m12ᵀ) * 1 = 1 := by decide
    have hdet : (e3_n6_m12 * e3_n6_m12ᵀ).det ≠ 0 :=
      det_ne_zero_of_mul_eq_one (e3_n6_m12 * e3_n6_m12ᵀ) 1 hM
    have h := verify_free_epLCD_hyperplane_amds e3_n6_m12 ![1, 0, 0, 0, 0, 0] rfl hdet
      (by decide) (by decide) ⟨1, by decide⟩
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  have v613 := verify_free_epLCD_top (p := 3) (n := 6)
  exact ⟨v11, v21, v22, v23, v31, v33, v34, v41, v42, v43, v44, v45, v46, v47,
    v51, v52, v53, v54, v55, v56, v57, v58, v59, v510, v511,
    v61, v62, v63, v64, v65, v66, v67, v68, v69, v610, v611, v612, v613⟩

/-- Pairwise monomial inequivalence of all distinct valid codes of the same length in Table 6 of
the paper ($n \in \{2, 3, 4, 5, 6\}$, covering all $160$ unordered pairs). -/
theorem table6_pairwise_inequiv :
    (let c2 : Fin 3 → EpCode 3 (Fin 2) :=
      ![epSpanMatrix (liftMatrix 3 e3_n2_m1), epSpanMatrix (liftMatrix 3 e3_n2_m2),
        epSpanMatrix (liftMatrix 3 e3_n2_m3)]
     ∀ i j : Fin 3, i ≠ j → ¬ IsEpMonomialEquivalent (c2 i) (c2 j)) ∧
    (let c3 : Fin 3 → EpCode 3 (Fin 3) :=
      ![epSpanMatrix (liftMatrix 3 e3_n3_m1), epSpanMatrix (liftMatrix 3 e3_n3_m3),
        epSpanMatrix (liftMatrix 3 e3_n3_m4)]
     ∀ i j : Fin 3, i ≠ j → ¬ IsEpMonomialEquivalent (c3 i) (c3 j)) ∧
    (let c4 : Fin 7 → EpCode 3 (Fin 4) :=
      ![epSpanMatrix (liftMatrix 3 e3_n4_m1), epSpanMatrix (liftMatrix 3 e3_n4_m2),
        epSpanMatrix (liftMatrix 3 e3_n4_m3), epSpanMatrix (liftMatrix 3 e3_n4_m4),
        epSpanMatrix (liftMatrix 3 e3_n4_m5), epSpanMatrix (liftMatrix 3 e3_n4_m6),
        epSpanMatrix (liftMatrix 3 e3_n4_m7)]
     ∀ i j : Fin 7, i ≠ j → ¬ IsEpMonomialEquivalent (c4 i) (c4 j)) ∧
    (let c5 : Fin 11 → EpCode 3 (Fin 5) :=
      ![epSpanMatrix (liftMatrix 3 e3_n5_m1), epSpanMatrix (liftMatrix 3 e3_n5_m2),
        epSpanMatrix (liftMatrix 3 e3_n5_m3), epSpanMatrix (liftMatrix 3 e3_n5_m4),
        epSpanMatrix (liftMatrix 3 e3_n5_m5), epSpanMatrix (liftMatrix 3 e3_n5_m6),
        epSpanMatrix (liftMatrix 3 e3_n5_m7), epSpanMatrix (liftMatrix 3 e3_n5_m8),
        epSpanMatrix (liftMatrix 3 e3_n5_m9), epSpanMatrix (liftMatrix 3 e3_n5_m10),
        epSpanMatrix (liftMatrix 3 e3_n5_m11)]
     ∀ i j : Fin 11, i ≠ j → ¬ IsEpMonomialEquivalent (c5 i) (c5 j)) ∧
    (let c6 : Fin 13 → EpCode 3 (Fin 6) :=
      ![epSpanMatrix (liftMatrix 3 e3_n6_m1), epSpanMatrix (liftMatrix 3 e3_n6_m2),
        epSpanMatrix (liftMatrix 3 e3_n6_m3), epSpanMatrix (liftMatrix 3 e3_n6_m4),
        epSpanMatrix (liftMatrix 3 e3_n6_m5), epSpanMatrix (liftMatrix 3 e3_n6_m6),
        epSpanMatrix (liftMatrix 3 e3_n6_m7), epSpanMatrix (liftMatrix 3 e3_n6_m8),
        epSpanMatrix (liftMatrix 3 e3_n6_m9), epSpanMatrix (liftMatrix 3 e3_n6_m10),
        epSpanMatrix (liftMatrix 3 e3_n6_m11), epSpanMatrix (liftMatrix 3 e3_n6_m12),
        epSpanMatrix (liftMatrix 3 e3_n6_m13)]
     ∀ i j : Fin 13, i ≠ j → ¬ IsEpMonomialEquivalent (c6 i) (c6 j)) := by
  rcases table6_valid with
    ⟨_v11, v21, v22, v23, v31, v33, v34, v41, v42, v43, v44, v45, v46, v47,
      v51, v52, v53, v54, v55, v56, v57, v58, v59, v510, v511,
      v61, v62, v63, v64, v65, v66, v67, v68, v69, v610, v611, v612, v613⟩
  have hdet69 : (e3_n6_m9 * e3_n6_m9ᵀ).det ≠ 0 := by
    have hM : (e3_n6_m9 * e3_n6_m9ᵀ) * (e3_n6_m9 * e3_n6_m9ᵀ) = 1 := by decide
    exact det_ne_zero_of_mul_eq_one (e3_n6_m9 * e3_n6_m9ᵀ) _ hM
  have hdet610 : (e3_n6_m10 * e3_n6_m10ᵀ).det ≠ 0 := by
    have hM : (e3_n6_m10 * e3_n6_m10ᵀ) *
        Matrix.of ![![1, 0, 0, 0, 0], ![0, 0, 1, 1, 0], ![0, 1, 0, 2, 0],
          ![0, 1, 2, 0, 0], ![0, 0, 0, 0, 1]] = 1 := by decide
    exact det_ne_zero_of_mul_eq_one (e3_n6_m10 * e3_n6_m10ᵀ) _ hM
  have hdet611 : (e3_n6_m11 * e3_n6_m11ᵀ).det ≠ 0 := by
    have hM : (e3_n6_m11 * e3_n6_m11ᵀ) * (e3_n6_m11 * e3_n6_m11ᵀ) = 1 := by decide
    exact det_ne_zero_of_mul_eq_one (e3_n6_m11 * e3_n6_m11ᵀ) _ hM
  have hdet612 : (e3_n6_m12 * e3_n6_m12ᵀ).det ≠ 0 := by
    have hM : (e3_n6_m12 * e3_n6_m12ᵀ) * 1 = 1 := by decide
    exact det_ne_zero_of_mul_eq_one (e3_n6_m12 * e3_n6_m12ᵀ) 1 hM
  have h4_23 := not_isEpMonomialEquivalent_of_weightCount_ne e3_n4_m2 e3_n4_m3 (w := 2)
    (by decide) (by decide) (by decide)
  have h4_46 := not_isEpMonomialEquivalent_of_weightCount_ne e3_n4_m4 e3_n4_m6 (w := 1)
    (by decide) (by decide) (by decide)
  have h5_45 := not_isEpMonomialEquivalent_of_weightCount_ne e3_n5_m4 e3_n5_m5 (w := 2)
    (by decide) (by decide) (by decide)
  have h5_46 := not_isEpMonomialEquivalent_of_weightCount_ne e3_n5_m4 e3_n5_m6 (w := 2)
    (by decide) (by decide) (by decide)
  have h5_56 := not_isEpMonomialEquivalent_of_weightCount_ne e3_n5_m5 e3_n5_m6 (w := 2)
    (by decide) (by decide) (by decide)
  have h5_89 := not_isEpMonomialEquivalent_of_hyperplane_zeros_ne
    e3_n5_m8 e3_n5_m9 ![1, 1, 2, 0, 1] ![1, 0, 0, 0, 0] rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ⟨3, by decide⟩ ⟨1, by decide⟩ (by decide)
  have h5_810 := not_isEpMonomialEquivalent_of_hyperplane_zeros_ne
    e3_n5_m8 e3_n5_m10 ![1, 1, 2, 0, 1] ![1, 1, 0, 0, 0] rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ⟨3, by decide⟩ ⟨2, by decide⟩ (by decide)
  have h5_910 := not_isEpMonomialEquivalent_of_hyperplane_zeros_ne
    e3_n5_m9 e3_n5_m10 ![1, 0, 0, 0, 0] ![1, 1, 0, 0, 0] rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
  have h6_34 := not_isEpMonomialEquivalent_of_weightCount_ne e3_n6_m3 e3_n6_m4 (w := 3)
    (by decide) (by decide) (by decide)
  have h6_56 := not_isEpMonomialEquivalent_of_weightCount_ne e3_n6_m5 e3_n6_m6 (w := 2)
    (by decide) (by decide) (by decide)
  have h6_57 := not_isEpMonomialEquivalent_of_weightCount_ne e3_n6_m5 e3_n6_m7 (w := 2)
    (by decide) (by decide) (by decide)
  have h6_58 := not_isEpMonomialEquivalent_of_weightCount_ne e3_n6_m5 e3_n6_m8 (w := 2)
    (by decide) (by decide) (by decide)
  have h6_67 := not_isEpMonomialEquivalent_of_weightCount_ne e3_n6_m6 e3_n6_m7 (w := 2)
    (by decide) (by decide) (by decide)
  have h6_68 := not_isEpMonomialEquivalent_of_weightCount_ne e3_n6_m6 e3_n6_m8 (w := 2)
    (by decide) (by decide) (by decide)
  have h6_78 := not_isEpMonomialEquivalent_of_weightCount_ne e3_n6_m7 e3_n6_m8 (w := 2)
    (by decide) (by decide) (by decide)
  have h6_910 := not_isEpMonomialEquivalent_of_hyperplane_zeros_ne
    e3_n6_m9 e3_n6_m10 ![1, 0, 0, 2, 0, 0] ![1, 0, 2, 1, 1, 0] rfl
    hdet69 hdet610 (by decide) (by decide) (by decide) (by decide)
    ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide)
  have h6_911 := not_isEpMonomialEquivalent_of_hyperplane_zeros_ne
    e3_n6_m9 e3_n6_m11 ![1, 0, 0, 2, 0, 0] ![1, 1, 2, 0, 2, 1] rfl
    hdet69 hdet611 (by decide) (by decide) (by decide) (by decide)
    ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide)
  have h6_912 := not_isEpMonomialEquivalent_of_hyperplane_zeros_ne
    e3_n6_m9 e3_n6_m12 ![1, 0, 0, 2, 0, 0] ![1, 0, 0, 0, 0, 0] rfl
    hdet69 hdet612 (by decide) (by decide) (by decide) (by decide)
    ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide)
  have h6_1011 := not_isEpMonomialEquivalent_of_hyperplane_zeros_ne
    e3_n6_m10 e3_n6_m11 ![1, 0, 2, 1, 1, 0] ![1, 1, 2, 0, 2, 1] rfl
    hdet610 hdet611 (by decide) (by decide) (by decide) (by decide)
    ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide)
  have h6_1012 := not_isEpMonomialEquivalent_of_hyperplane_zeros_ne
    e3_n6_m10 e3_n6_m12 ![1, 0, 2, 1, 1, 0] ![1, 0, 0, 0, 0, 0] rfl
    hdet610 hdet612 (by decide) (by decide) (by decide) (by decide)
    ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide)
  have h6_1112 := not_isEpMonomialEquivalent_of_hyperplane_zeros_ne
    e3_n6_m11 e3_n6_m12 ![1, 1, 2, 0, 2, 1] ![1, 0, 0, 0, 0, 0] rfl
    hdet611 hdet612 (by decide) (by decide) (by decide) (by decide)
    ⟨3, by decide⟩ ⟨1, by decide⟩ (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine pairwise_not_isEpMonomialEquivalent_of_tags _ ![2, 1, 1] ![true, false, true]
      (fun i ↦ by
        fin_cases i
        · exact v21.2.1
        · exact v22.2.1
        · exact v23.2.1)
      (fun i ↦ by
        fin_cases i
        · simpa using v21.2.2
        · simpa using v22.2.2
        · simpa using v23.2.2)
      [] (by decide) (fun pq hpq ↦ by simp at hpq)
  · refine pairwise_not_isEpMonomialEquivalent_of_tags _ ![2, 1, 1] ![false, false, true]
      (fun i ↦ by
        fin_cases i
        · exact v31.2.1
        · exact v33.2.1
        · exact v34.2.1)
      (fun i ↦ by
        fin_cases i
        · simpa using v31.2.2
        · simpa using v33.2.2
        · simpa using v34.2.2)
      [] (by decide) (fun pq hpq ↦ by simp at hpq)
  · refine pairwise_not_isEpMonomialEquivalent_of_tags _
      ![4, 2, 2, 1, 2, 1, 1] ![true, false, false, false, true, false, true]
      (fun i ↦ by
        fin_cases i
        · exact v41.2.1
        · exact v42.2.1
        · exact v43.2.1
        · exact v44.2.1
        · exact v45.2.1
        · exact v46.2.1
        · exact v47.2.1)
      (fun i ↦ by
        fin_cases i
        · simpa using v41.2.2
        · simpa using v42.2.2
        · simpa using v43.2.2
        · simpa using v44.2.2
        · simpa using v45.2.2
        · simpa using v46.2.2
        · simpa using v47.2.2)
      [(1, 2), (3, 5)] (by decide)
      (fun pq hpq ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq
        rcases hpq with rfl | rfl
        · exact h4_23
        · exact h4_46)
  · refine pairwise_not_isEpMonomialEquivalent_of_tags _
      ![5, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1]
      ![true, false, false, false, false, false, true, false, false, false, true]
      (fun i ↦ by
        fin_cases i
        · exact v51.2.1
        · exact v52.2.1
        · exact v53.2.1
        · exact v54.2.1
        · exact v55.2.1
        · exact v56.2.1
        · exact v57.2.1
        · exact v58.2.1
        · exact v59.2.1
        · exact v510.2.1
        · exact v511.2.1)
      (fun i ↦ by
        fin_cases i
        · simpa using v51.2.2
        · simpa using v52.2.2
        · simpa using v53.2.2
        · simpa using v54.2.2
        · simpa using v55.2.2
        · simpa using v56.2.2
        · simpa using v57.2.2
        · simpa using v58.2.2
        · simpa using v59.2.2
        · simpa using v510.2.2
        · simpa using v511.2.2)
      [(3, 4), (3, 5), (4, 5), (7, 8), (7, 9), (8, 9)] (by decide)
      (fun pq hpq ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq
        rcases hpq with rfl | rfl | rfl | rfl | rfl | rfl
        · exact h5_45
        · exact h5_46
        · exact h5_56
        · exact h5_89
        · exact h5_810
        · exact h5_910)
  · refine pairwise_not_isEpMonomialEquivalent_of_tags _
      ![5, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]
      ![false, false, false, false, false, false, false, false, false, false, false, false, true]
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
        · exact v69.2.1
        · exact v610.2.1
        · exact v611.2.1
        · exact v612.2.1
        · exact v613.2.1)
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
        · simpa using v69.2.2
        · simpa using v610.2.2
        · simpa using v611.2.2
        · simpa using v612.2.2
        · simpa using v613.2.2)
      [(2, 3), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7),
        (8, 9), (8, 10), (8, 11), (9, 10), (9, 11), (10, 11)] (by decide)
      (fun pq hpq ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq
        rcases hpq with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl
        · exact h6_34
        · exact h6_56
        · exact h6_57
        · exact h6_58
        · exact h6_67
        · exact h6_68
        · exact h6_78
        · exact h6_910
        · exact h6_911
        · exact h6_912
        · exact h6_1011
        · exact h6_1012
        · exact h6_1112)

end Table6

end EpCode

end Papers.arxiv_2501_03016
