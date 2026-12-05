module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio Fernández Rúa, Elías
   Fernández-Combarro Álvarez, "A semifield of order 128 and fractional dimension $\frac{7}{3}$
   relative to one of its subsemifields", arXiv:2504.03033 (v1),
   https://arxiv.org/abs/2504.03033v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Papers.arxiv_2504_03033.StandardBasis
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Standard Basis Matrices for the Semifield of Order 128

This module defines the seven explicit `7 × 7` matrices `A_1, ..., A_7` over `𝔽₂` presented in
Section 2 of Rúa and Combarro (`arXiv:2504.03033v1`), proves that they satisfy all axioms of a
standard basis (every nonzero `𝔽₂`-linear combination is invertible), and establishes the block
diagonal structure of `A_1, A_2, A_3` in terms of powers of the companion matrix of
`X^3 + X + 1`.

## Main declarations

- `Papers.arxiv_2504_03033.matA`: the 7-tuple of `7 × 7` matrices over `ZMod 2` from Section 2.
- `Papers.arxiv_2504_03033.isStandardBasis_matA`: verification that `matA` is a standard basis.
- `Papers.arxiv_2504_03033.companionX3X1`: the `3 × 3` companion matrix of `X^3 + X + 1`.
- `Papers.arxiv_2504_03033.matA_upperLeft_eq_companion_pow`: the upper-left `3 × 3` blocks of
  `A_1, A_2, A_3` are `C^0, C^1, C^2`, and their lower-left `4 × 3` blocks vanish.

## Source correspondence

- Section 2 (`main.tex`, lines 58–66): explicit standard basis matrices `A_1, ..., A_7` and
  block-diagonal companion matrix structure of `A_1, A_2, A_3`.

## Formalization Notes

None in this module.
-/

namespace Papers.arxiv_2504_03033

open scoped Polynomial

public section

section ExplicitMatrices

private def rowOfList (l : List (ZMod 2)) (j : Fin 7) : ZMod 2 :=
  l.getD j.1 0

private def matOfRows (rows : List (List (ZMod 2))) : Matrix (Fin 7) (Fin 7) (ZMod 2) :=
  Matrix.of fun i j ↦ rowOfList (rows.getD i.1 []) j

/-- Matrix `A_1` from Section 2 (`main.tex` line 60), the `7 × 7` identity matrix over `𝔽₂`. -/
def matA1 : Matrix (Fin 7) (Fin 7) (ZMod 2) :=
  matOfRows
    [ [1, 0, 0, 0, 0, 0, 0],
      [0, 1, 0, 0, 0, 0, 0],
      [0, 0, 1, 0, 0, 0, 0],
      [0, 0, 0, 1, 0, 0, 0],
      [0, 0, 0, 0, 1, 0, 0],
      [0, 0, 0, 0, 0, 1, 0],
      [0, 0, 0, 0, 0, 0, 1] ]

/-- Matrix `A_2` from Section 2 (`main.tex` line 61). -/
def matA2 : Matrix (Fin 7) (Fin 7) (ZMod 2) :=
  matOfRows
    [ [0, 0, 1, 0, 0, 0, 0],
      [1, 0, 1, 0, 0, 0, 0],
      [0, 1, 0, 0, 0, 0, 0],
      [0, 0, 0, 1, 1, 1, 1],
      [0, 0, 0, 1, 0, 1, 0],
      [0, 0, 0, 0, 0, 1, 1],
      [0, 0, 0, 0, 0, 1, 0] ]

/-- Matrix `A_3` from Section 2 (`main.tex` line 61). -/
def matA3 : Matrix (Fin 7) (Fin 7) (ZMod 2) :=
  matOfRows
    [ [0, 1, 0, 0, 0, 0, 0],
      [0, 1, 1, 0, 0, 0, 0],
      [1, 0, 1, 0, 0, 0, 0],
      [0, 0, 0, 0, 1, 0, 0],
      [0, 0, 0, 1, 1, 0, 0],
      [0, 0, 0, 1, 1, 1, 1],
      [0, 0, 0, 1, 0, 1, 0] ]

/-- Matrix `A_4` from Section 2 (`main.tex` line 62). -/
def matA4 : Matrix (Fin 7) (Fin 7) (ZMod 2) :=
  matOfRows
    [ [0, 0, 0, 1, 1, 0, 0],
      [0, 0, 0, 1, 1, 1, 0],
      [0, 0, 0, 0, 1, 0, 1],
      [1, 0, 0, 0, 0, 0, 1],
      [0, 0, 1, 0, 0, 1, 0],
      [0, 1, 1, 1, 0, 1, 1],
      [0, 0, 0, 1, 1, 0, 1] ]

/-- Matrix `A_5` from Section 2 (`main.tex` line 62). -/
def matA5 : Matrix (Fin 7) (Fin 7) (ZMod 2) :=
  matOfRows
    [ [0, 0, 0, 0, 1, 0, 0],
      [0, 0, 0, 0, 1, 1, 1],
      [0, 0, 0, 1, 0, 1, 0],
      [0, 0, 1, 0, 0, 1, 1],
      [1, 0, 1, 0, 0, 0, 1],
      [0, 0, 0, 0, 1, 1, 0],
      [0, 1, 1, 1, 0, 1, 1] ]

/-- Matrix `A_6` from Section 2 (`main.tex` line 63). -/
def matA6 : Matrix (Fin 7) (Fin 7) (ZMod 2) :=
  matOfRows
    [ [0, 0, 0, 1, 0, 1, 1],
      [0, 0, 0, 1, 1, 0, 0],
      [0, 0, 0, 0, 1, 0, 0],
      [0, 0, 0, 1, 0, 1, 0],
      [0, 1, 1, 1, 1, 1, 1],
      [1, 0, 1, 0, 1, 1, 0],
      [0, 0, 1, 1, 0, 1, 1] ]

/-- Matrix `A_7` from Section 2 (`main.tex` line 64). -/
def matA7 : Matrix (Fin 7) (Fin 7) (ZMod 2) :=
  matOfRows
    [ [0, 0, 0, 1, 1, 0, 1],
      [0, 0, 0, 0, 1, 0, 0],
      [0, 0, 0, 1, 0, 0, 0],
      [0, 1, 1, 0, 1, 0, 1],
      [0, 1, 1, 1, 0, 1, 0],
      [0, 0, 1, 1, 1, 0, 1],
      [1, 0, 0, 0, 1, 1, 0] ]

/-- The 7-tuple `(A_1, ..., A_7)` of `7 × 7` matrices over `𝔽₂` from Section 2 (`main.tex`
lines 60–64), indexed by `Fin 7`. -/
def matA : Fin 7 → Matrix (Fin 7) (Fin 7) (ZMod 2)
  | ⟨0, _⟩ => matA1
  | ⟨1, _⟩ => matA2
  | ⟨2, _⟩ => matA3
  | ⟨3, _⟩ => matA4
  | ⟨4, _⟩ => matA5
  | ⟨5, _⟩ => matA6
  | ⟨6, _⟩ => matA7

theorem matA_zero : matA 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem matA_first_col (i k : Fin 7) :
    matA i k 0 = if k = i then 1 else 0 := by
  fin_cases i <;> fin_cases k <;> decide

end ExplicitMatrices

section Invertibility

/-- Pure-`Nat` bitmask representation of the 7 basis matrices `matA 0, ..., matA 6` (row `r` is a
7-bit `Nat` where bit `c` is `(matA i) r c`). -/
private def matABits (i r : Nat) : Nat :=
  match i, r with
  | 0, 0 => 0b0000001
  | 0, 1 => 0b0000010
  | 0, 2 => 0b0000100
  | 0, 3 => 0b0001000
  | 0, 4 => 0b0010000
  | 0, 5 => 0b0100000
  | 0, 6 => 0b1000000
  | 1, 0 => 0b0000100
  | 1, 1 => 0b0000101
  | 1, 2 => 0b0000010
  | 1, 3 => 0b1111000
  | 1, 4 => 0b0101000
  | 1, 5 => 0b1100000
  | 1, 6 => 0b0100000
  | 2, 0 => 0b0000010
  | 2, 1 => 0b0000110
  | 2, 2 => 0b0000101
  | 2, 3 => 0b0010000
  | 2, 4 => 0b0011000
  | 2, 5 => 0b1111000
  | 2, 6 => 0b0101000
  | 3, 0 => 0b0011000
  | 3, 1 => 0b0111000
  | 3, 2 => 0b1010000
  | 3, 3 => 0b1000001
  | 3, 4 => 0b0100100
  | 3, 5 => 0b1101110
  | 3, 6 => 0b1011000
  | 4, 0 => 0b0010000
  | 4, 1 => 0b1110000
  | 4, 2 => 0b0101000
  | 4, 3 => 0b1100100
  | 4, 4 => 0b1000101
  | 4, 5 => 0b0110000
  | 4, 6 => 0b1101110
  | 5, 0 => 0b1101000
  | 5, 1 => 0b0011000
  | 5, 2 => 0b0010000
  | 5, 3 => 0b0101000
  | 5, 4 => 0b1111110
  | 5, 5 => 0b0110101
  | 5, 6 => 0b1101100
  | 6, 0 => 0b1011000
  | 6, 1 => 0b0010000
  | 6, 2 => 0b0001000
  | 6, 3 => 0b1010110
  | 6, 4 => 0b0101110
  | 6, 5 => 0b1011100
  | 6, 6 => 0b0110001
  | _, _ => 0

private def bitToZMod2 (n j : Nat) : ZMod 2 :=
  if n.testBit j then 1 else 0

private lemma bitToZMod2_zero (j : Nat) : bitToZMod2 0 j = 0 := by
  simp [bitToZMod2]

private lemma bitToZMod2_xor (a b j : Nat) :
    bitToZMod2 (a ^^^ b) j = bitToZMod2 a j + bitToZMod2 b j := by
  simp only [bitToZMod2, Nat.testBit_xor]
  cases a.testBit j <;> cases b.testBit j <;> decide

private def rowsToMat (rows : Fin 7 → Nat) : Matrix (Fin 7) (Fin 7) (ZMod 2) :=
  Matrix.of fun i j ↦ bitToZMod2 (rows i) j.1

private lemma rowsToMat_matABits (i : Fin 7) :
    rowsToMat (fun r : Fin 7 ↦ matABits i.1 r.1) = matA i := by
  ext r c
  fin_cases i <;> fin_cases r <;> fin_cases c <;> decide

/-- Pure-`Nat` bitwise linear combination of `matABits` for a 7-bit mask `mask`. -/
private def combRows (mask : Nat) (r : Fin 7) : Nat :=
  (List.range 7).foldl (fun acc i ↦
    if mask.testBit i then acc ^^^ matABits i r.1 else acc) 0

/-- Pure-`Nat` Gauss–Jordan inverse on 7-bit row masks. -/
private def gjInvRows (m : Fin 7 → Nat) : Fin 7 → Nat :=
  let init : Array (Nat × Nat) := Array.ofFn fun i : Fin 7 ↦ (m i, 1 <<< i.1)
  let after := (List.range 7).foldl (fun (st : Array (Nat × Nat)) col ↦
    let pivIdx? := (List.range 7).find? fun r ↦
      col ≤ r && (st.getD r (0, 0)).1.testBit col
    match pivIdx? with
    | none => st
    | some p =>
      let st1 := if p == col then st else
        let rp := st.getD p (0, 0)
        let rc := st.getD col (0, 0)
        (st.set! col rp).set! p rc
      let pivRow := st1.getD col (0, 0)
      Array.ofFn fun r : Fin 7 ↦
        let cur := st1.getD r.1 (0, 0)
        if r.1 != col && cur.1.testBit col then
          (cur.1 ^^^ pivRow.1, cur.2 ^^^ pivRow.2)
        else
          cur) init
  fun i : Fin 7 ↦ (after.getD i.1 (0, 0)).2

/-- Pure-`Nat` product of two 7-bit row-mask matrices over `𝔽₂`. -/
private def mulRows (A B : Fin 7 → Nat) (r : Fin 7) : Nat :=
  (List.range 7).foldl (fun acc j ↦
    if hj : j < 7 then
      if (A r).testBit j then acc ^^^ B ⟨j, hj⟩ else acc
    else acc) 0

private def checkMaskRange (lo hi : Nat) : Bool :=
  (List.range (hi - lo)).all fun d ↦
    let k := lo + d
    if k == 0 then true
    else
      let M := combRows k
      let Minv := gjInvRows M
      let P := mulRows M Minv
      (List.range 7).all fun r ↦
        if hr : r < 7 then P ⟨r, hr⟩ == (1 <<< r) else true

private lemma checkMaskRange_0_32 : checkMaskRange 0 32 = true := by decide
private lemma checkMaskRange_32_64 : checkMaskRange 32 64 = true := by decide
private lemma checkMaskRange_64_96 : checkMaskRange 64 96 = true := by decide
private lemma checkMaskRange_96_128 : checkMaskRange 96 128 = true := by decide

private lemma checkMaskRange_all : checkMaskRange 0 128 = true := by
  have h1 := checkMaskRange_0_32
  have h2 := checkMaskRange_32_64
  have h3 := checkMaskRange_64_96
  have h4 := checkMaskRange_96_128
  unfold checkMaskRange at *
  simp only [List.all_eq_true, List.mem_range, Nat.sub_zero, zero_add] at *
  intro d hd
  by_cases h32 : d < 32
  · exact h1 d h32
  · by_cases h64 : d < 64
    · simpa [Nat.add_sub_cancel' (by omega : 32 ≤ d)] using h2 (d - 32) (by omega)
    · by_cases h96 : d < 96
      · simpa [Nat.add_sub_cancel' (by omega : 64 ≤ d)] using h3 (d - 64) (by omega)
      · simpa [Nat.add_sub_cancel' (by omega : 96 ≤ d)] using h4 (d - 96) (by omega)

private lemma rowsToMat_mulRows (A B : Fin 7 → Nat) :
    rowsToMat (mulRows A B) = rowsToMat A * rowsToMat B := by
  ext r c
  have hrange : List.range 7 = [0, 1, 2, 3, 4, 5, 6] := rfl
  simp only [rowsToMat, Matrix.of_apply, Matrix.mul_apply, mulRows, Fin.sum_univ_seven, hrange,
    List.foldl_cons, List.foldl_nil]
  have hstep : ∀ (acc j : Nat) (hj : j < 7),
      bitToZMod2 (if (A r).testBit j then acc ^^^ B ⟨j, hj⟩ else acc) c.1 =
      bitToZMod2 acc c.1 + bitToZMod2 (A r) j * bitToZMod2 (B ⟨j, hj⟩) c.1 := by
    intro acc j hj
    cases hA : (A r).testBit j
    · simp [bitToZMod2, hA]
    · simp only [↓reduceIte, bitToZMod2_xor]
      have h1 : bitToZMod2 (A r) j = 1 := by simp [bitToZMod2, hA]
      rw [h1, one_mul]
  simp only [show (0 : ℕ) < 7 by decide, show (1 : ℕ) < 7 by decide,
    show (2 : ℕ) < 7 by decide, show (3 : ℕ) < 7 by decide, show (4 : ℕ) < 7 by decide,
    show (5 : ℕ) < 7 by decide, show (6 : ℕ) < 7 by decide, ↓reduceDIte, hstep,
    bitToZMod2_zero, zero_add, add_assoc]
  rfl

private lemma rowsToMat_id :
    rowsToMat (fun r : Fin 7 ↦ 1 <<< r.1) = 1 := by
  ext r c
  fin_cases r <;> fin_cases c <;> decide

private def maskOfLam (lam : Fin 7 → ZMod 2) : Nat :=
  (lam 0).val + 2 * ((lam 1).val + 2 * ((lam 2).val + 2 * ((lam 3).val +
    2 * ((lam 4).val + 2 * ((lam 5).val + 2 * (lam 6).val)))))

private lemma maskOfLam_lt (lam : Fin 7 → ZMod 2) : maskOfLam lam < 128 := by
  have h0 := (lam 0).val_lt; have h1 := (lam 1).val_lt; have h2 := (lam 2).val_lt
  have h3 := (lam 3).val_lt; have h4 := (lam 4).val_lt; have h5 := (lam 5).val_lt
  have h6 := (lam 6).val_lt
  dsimp only [maskOfLam]
  omega

private lemma maskOfLam_ne_zero {lam : Fin 7 → ZMod 2} (hlam : lam ≠ 0) :
    maskOfLam lam ≠ 0 := by
  intro h0
  apply hlam
  ext i
  have h0' : (lam 0).val = 0 ∧ (lam 1).val = 0 ∧ (lam 2).val = 0 ∧ (lam 3).val = 0 ∧
      (lam 4).val = 0 ∧ (lam 5).val = 0 ∧ (lam 6).val = 0 := by
    dsimp only [maskOfLam] at h0
    omega
  fin_cases i <;>
    · rw [← ZMod.natCast_zmod_val (lam _)]
      simp [h0']

private lemma testBit_two_mul_add_zero (a b : Nat) (ha : a < 2) :
    (a + 2 * b).testBit 0 = (a == 1) := by
  interval_cases a <;> simp [Nat.testBit]

private lemma testBit_two_mul_add_succ (a b k : Nat) (ha : a < 2) :
    (a + 2 * b).testBit (k + 1) = b.testBit k := by
  interval_cases a
  · simp only [zero_add, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_succ']
    rw [← Nat.div_div_eq_div_mul, Nat.mul_div_right _ (by decide)]
  · simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_succ']
    rw [← Nat.div_div_eq_div_mul]
    have hdiv : (1 + 2 * b) / 2 = b := by omega
    rw [hdiv]

private lemma maskOfLam_testBit (lam : Fin 7 → ZMod 2) (j : Fin 7) :
    (maskOfLam lam).testBit j.1 = ((lam j).val == 1) := by
  have h0 := (lam 0).val_lt; have h1 := (lam 1).val_lt; have h2 := (lam 2).val_lt
  have h3 := (lam 3).val_lt; have h4 := (lam 4).val_lt; have h5 := (lam 5).val_lt
  dsimp only [maskOfLam]
  fin_cases j
  · exact testBit_two_mul_add_zero _ _ h0
  · rw [testBit_two_mul_add_succ _ _ 0 h0]; exact testBit_two_mul_add_zero _ _ h1
  · rw [testBit_two_mul_add_succ _ _ 1 h0, testBit_two_mul_add_succ _ _ 0 h1]
    exact testBit_two_mul_add_zero _ _ h2
  · rw [testBit_two_mul_add_succ _ _ 2 h0, testBit_two_mul_add_succ _ _ 1 h1,
      testBit_two_mul_add_succ _ _ 0 h2]
    exact testBit_two_mul_add_zero _ _ h3
  · rw [testBit_two_mul_add_succ _ _ 3 h0, testBit_two_mul_add_succ _ _ 2 h1,
      testBit_two_mul_add_succ _ _ 1 h2, testBit_two_mul_add_succ _ _ 0 h3]
    exact testBit_two_mul_add_zero _ _ h4
  · rw [testBit_two_mul_add_succ _ _ 4 h0, testBit_two_mul_add_succ _ _ 3 h1,
      testBit_two_mul_add_succ _ _ 2 h2, testBit_two_mul_add_succ _ _ 1 h3,
      testBit_two_mul_add_succ _ _ 0 h4]
    exact testBit_two_mul_add_zero _ _ h5
  · rw [testBit_two_mul_add_succ _ _ 5 h0, testBit_two_mul_add_succ _ _ 4 h1,
      testBit_two_mul_add_succ _ _ 3 h2, testBit_two_mul_add_succ _ _ 2 h3,
      testBit_two_mul_add_succ _ _ 1 h4, testBit_two_mul_add_succ _ _ 0 h5]
    have h6 := (lam 6).val_lt
    simpa using testBit_two_mul_add_zero (lam 6).val 0 h6

private lemma sum_smul_eq_rowsToMat_combRows (lam : Fin 7 → ZMod 2) :
    (∑ i : Fin 7, lam i • matA i) = rowsToMat (combRows (maskOfLam lam)) := by
  simp only [← rowsToMat_matABits]
  ext r c
  have hrange : List.range 7 = [0, 1, 2, 3, 4, 5, 6] := rfl
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, rowsToMat, Matrix.of_apply,
    combRows, Fin.sum_univ_seven, hrange, List.foldl_cons, List.foldl_nil]
  have hb0 : (maskOfLam lam).testBit 0 = ((lam 0).val == 1) := maskOfLam_testBit lam 0
  have hb1 : (maskOfLam lam).testBit 1 = ((lam 1).val == 1) := maskOfLam_testBit lam 1
  have hb2 : (maskOfLam lam).testBit 2 = ((lam 2).val == 1) := maskOfLam_testBit lam 2
  have hb3 : (maskOfLam lam).testBit 3 = ((lam 3).val == 1) := maskOfLam_testBit lam 3
  have hb4 : (maskOfLam lam).testBit 4 = ((lam 4).val == 1) := maskOfLam_testBit lam 4
  have hb5 : (maskOfLam lam).testBit 5 = ((lam 5).val == 1) := maskOfLam_testBit lam 5
  have hb6 : (maskOfLam lam).testBit 6 = ((lam 6).val == 1) := maskOfLam_testBit lam 6
  rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6]
  have bitToZMod2_ite_xor : ∀ (b : Bool) (x y k : Nat),
      bitToZMod2 (if b = true then x ^^^ y else x) k =
      bitToZMod2 x k + bitToZMod2 (if b = true then y else 0) k := by
    intro b x y k
    cases b <;> simp [bitToZMod2_xor, bitToZMod2_zero]
  simp only [bitToZMod2_ite_xor, bitToZMod2_zero, zero_add]
  have hterm : ∀ j : Fin 7,
      bitToZMod2 (if ((lam j).val == 1) = true then matABits j.1 r.1 else 0) c.1 =
      lam j * bitToZMod2 (matABits j.1 r.1) c.1 := by
    intro j
    simp only [beq_iff_eq]
    have hv := (lam j).val_lt
    split_ifs with h
    · have hlam1 : lam j = 1 := by
        rw [← ZMod.natCast_zmod_val (lam j), h]
        rfl
      rw [hlam1, one_mul]
    · have h0 : (lam j).val = 0 := by omega
      have hlam0 : lam j = 0 := by
        rw [← ZMod.natCast_zmod_val (lam j), h0]
        rfl
      simp [hlam0, bitToZMod2_zero]
  exact congrArg₂ (· + ·)
    (congrArg₂ (· + ·)
      (congrArg₂ (· + ·)
        (congrArg₂ (· + ·)
          (congrArg₂ (· + ·)
            (congrArg₂ (· + ·) (hterm 0).symm (hterm 1).symm)
            (hterm 2).symm)
          (hterm 3).symm)
        (hterm 4).symm)
      (hterm 5).symm)
    (hterm 6).symm

/-- Every nontrivial `𝔽₂`-linear combination of `matA 0, ..., matA 6` is invertible. -/
theorem isUnit_linearComb_matA (lam : Fin 7 → ZMod 2) (hlam : lam ≠ 0) :
    IsUnit (∑ i : Fin 7, lam i • matA i) := by
  rw [sum_smul_eq_rowsToMat_combRows]
  set m := maskOfLam lam
  have hm0 : m ≠ 0 := maskOfLam_ne_zero hlam
  have hrows : mulRows (combRows m) (gjInvRows (combRows m)) = fun r : Fin 7 ↦ 1 <<< r.1 := by
    ext r
    have hall := checkMaskRange_all
    unfold checkMaskRange at hall
    simp only [List.all_eq_true, List.mem_range, Nat.sub_zero, zero_add] at hall
    have hitem := hall m (maskOfLam_lt lam)
    simp only [beq_iff_eq, hm0, ↓reduceIte, List.all_eq_true, List.mem_range] at hitem
    have hr := hitem r.1 r.2
    simp only [r.2, ↓reduceDIte, beq_iff_eq] at hr
    exact hr
  have hmul : rowsToMat (combRows m) * rowsToMat (gjInvRows (combRows m)) = 1 := by
    rw [← rowsToMat_mulRows, hrows, rowsToMat_id]
  have hdet := Matrix.isUnit_det_of_right_inverse hmul
  exact (Matrix.isUnit_iff_isUnit_det (A := rowsToMat (combRows m))).mpr hdet

/-- **Verification of the standard basis (`main.tex` line 66)**: the seven matrices `matA` from
Section 2 form a standard basis over `𝔽₂`. -/
theorem isStandardBasis_matA : IsStandardBasis matA where
  first_eq_one := matA_zero
  isUnit_linearComb := isUnit_linearComb_matA
  first_col := matA_first_col

end Invertibility

section CompanionBlockStructure

/-- The `3 × 3` companion matrix `C(X^3 + X + 1)` over `𝔽₂` (`main.tex` line 66). -/
def companionX3X1 : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 2 => 1
    | 1, 0 => 1
    | 1, 2 => 1
    | 2, 1 => 1
    | _, _ => 0

/-- Irreducibility of `X^3 + X + 1` over `𝔽₂` (`main.tex` line 66). -/
theorem irreducible_X3_add_X_add_one :
    Irreducible (Polynomial.X ^ 3 + Polynomial.X + 1 : (ZMod 2)[X]) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdeg : (Polynomial.X ^ 3 + Polynomial.X + 1 : (ZMod 2)[X]).natDegree = 3 := by
    compute_degree!
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (p := (Polynomial.X ^ 3 + Polynomial.X + 1 : (ZMod 2)[X])) ?_ ?_
  · rw [hdeg]
    decide
  · intro x hx
    rw [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_add,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at hx
    fin_cases x <;> cases hx

/-- The upper-left `3 × 3` submatrix of a `7 × 7` matrix. -/
def upperLeft3 (M : Matrix (Fin 7) (Fin 7) (ZMod 2)) : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of fun i j ↦ M ⟨i.1, by omega⟩ ⟨j.1, by omega⟩

/-- The lower-left `4 × 3` submatrix of a `7 × 7` matrix. -/
def lowerLeft4x3 (M : Matrix (Fin 7) (Fin 7) (ZMod 2)) : Matrix (Fin 4) (Fin 3) (ZMod 2) :=
  Matrix.of fun i j ↦ M ⟨i.1 + 3, by omega⟩ ⟨j.1, by omega⟩

/-- **Block-diagonal companion structure (`main.tex` line 66)**: for `k ∈ {0, 1, 2}` (corresponding
to `A_1, A_2, A_3`), the upper-left `3 × 3` block of `matA k` is `companionX3X1 ^ k` and the
lower-left `4 × 3` block is zero. -/
theorem matA_upperLeft_eq_companion_pow (k : Fin 3) :
    upperLeft3 (matA ⟨k.1, by omega⟩) = companionX3X1 ^ k.1 := by
  fin_cases k <;>
    · ext i j
      fin_cases i <;> fin_cases j <;> decide

theorem matA_lowerLeft_eq_zero (k : Fin 3) :
    lowerLeft4x3 (matA ⟨k.1, by omega⟩) = 0 := by
  fin_cases k <;>
    · ext i j
      fin_cases i <;> fin_cases j <;> decide

/-- For `i, j ∈ {0, 1, 2}` and `3 ≤ k`, `(matA i) k j = 0` (`main.tex` line 66). -/
theorem matA_block_lowerLeft (i k j : Fin 7) (hi : i.1 < 3) (hj : j.1 < 3) (hk : 3 ≤ k.1) :
    matA i k j = 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    · dsimp only at hi hj hk
      first | omega | decide

/-- Explicit entries `(matA i) k j` for `i, k, j ∈ {0, 1, 2}` (`main.tex` lines 60–61). -/
theorem matA_upperLeft_table :
    matA 0 0 0 = 1 ∧ matA 0 0 1 = 0 ∧ matA 0 0 2 = 0 ∧
    matA 1 0 0 = 0 ∧ matA 1 0 1 = 0 ∧ matA 1 0 2 = 1 ∧
    matA 2 0 0 = 0 ∧ matA 2 0 1 = 1 ∧ matA 2 0 2 = 0 ∧
    matA 0 1 0 = 0 ∧ matA 0 1 1 = 1 ∧ matA 0 1 2 = 0 ∧
    matA 1 1 0 = 1 ∧ matA 1 1 1 = 0 ∧ matA 1 1 2 = 1 ∧
    matA 2 1 0 = 0 ∧ matA 2 1 1 = 1 ∧ matA 2 1 2 = 1 ∧
    matA 0 2 0 = 0 ∧ matA 0 2 1 = 0 ∧ matA 0 2 2 = 1 ∧
    matA 1 2 0 = 0 ∧ matA 1 2 1 = 1 ∧ matA 1 2 2 = 0 ∧
    matA 2 2 0 = 1 ∧ matA 2 2 1 = 0 ∧ matA 2 2 2 = 1 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide⟩

/-- Non-associativity witness entry at `k = 3`: `((a_2 * a_3) * a_4)_3 ≠ (a_2 * (a_3 * a_4))_3`. -/
theorem matA_not_assoc_entry3 :
    (∑ m : Fin 7, matA 1 m 2 * matA m 3 3) ≠
      ∑ m : Fin 7, matA 1 3 m * matA 2 m 3 := by
  decide

/-- Non-commutativity witness entry at `k = 3`: `matA 1 3 3 ≠ matA 3 3 1` (`main.tex` line 68). -/
theorem matA_not_comm_entry3 : matA 1 3 3 ≠ matA 3 3 1 := by
  decide

end CompanionBlockStructure

end

end Papers.arxiv_2504_03033
