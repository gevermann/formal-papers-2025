module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dengming Xu, Mengmeng LI, "Multilevel
   constructions of constant dimension codes based on one-factorization of complete graphs",
   arXiv:2510.27071 (v1), https://arxiv.org/abs/2510.27071v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27071.OptimalFDRMC

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Explicit 10-Dimensional `[[2, 4, 5, 5, 6, 6], 10, 4]_2` Code

This module establishes `exists_isFDRMC_245566_ten`, proving that over $\mathbb{F}_2$ the
Ferrers diagram $\mathcal{F}_4 = [2, 4, 5, 5, 6, 6]$ (Section 3.2.2, $n = 5, t = 2, q = 2$)
admits a 10-dimensional `[\mathcal{F}_4, 10, 4]_2` FDRMC. Consequently,
$|\mathscr{C}| = q^{12} + 3 q^{10}$ (Section 3.2.2, line 771) holds with the four identifying
vectors $\{v_1, v_2, v_3, v_4\}$ of Section 3.1 (line 442).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2510_27071

/-- Rectangular $6 \times 6$ Ferrers diagram $\mathcal{F}_4 = [2, 4, 5, 5, 6, 6]$ ($n = 5, t = 2$,
Section 3.2.2). -/
@[expose] def diag245566 : RectFerrersDiagram 6 6 where
  colHeight := ![2, 4, 5, 5, 6, 6]
  colHeight_le j := by fin_cases j <;> decide
  colHeight_mono i j h := by fin_cases i <;> fin_cases j <;> revert h <;> decide

section F2TenDimCode

private def det4' {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) : R :=
  A 0 0 * (A 1 1 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) - A 1 2 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) +
    A 1 3 * (A 2 1 * A 3 2 - A 2 2 * A 3 1)) -
  A 0 1 * (A 1 0 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) - A 1 2 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) +
    A 1 3 * (A 2 0 * A 3 2 - A 2 2 * A 3 0)) +
  A 0 2 * (A 1 0 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) - A 1 1 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) +
    A 1 3 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) -
  A 0 3 * (A 1 0 * (A 2 1 * A 3 2 - A 2 2 * A 3 1) - A 1 1 * (A 2 0 * A 3 2 - A 2 2 * A 3 0) +
    A 1 2 * (A 2 0 * A 3 1 - A 2 1 * A 3 0))

private lemma det4'_eq_det {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    det4' A = A.det := by
  rw [Matrix.det_succ_row_zero]; simp only [Fin.sum_univ_four]
  have expand3 (B : Matrix (Fin 3) (Fin 3) R) :
      B.det = B 0 0 * (B 1 1 * B 2 2 - B 1 2 * B 2 1) -
        B 0 1 * (B 1 0 * B 2 2 - B 1 2 * B 2 0) + B 0 2 * (B 1 0 * B 2 1 - B 1 1 * B 2 0) := by
    rw [Matrix.det_succ_row_zero]; simp [Fin.sum_univ_three, Matrix.det_fin_two]
    have hs : ((2 : Fin 3).succAbove 1) = 1 := rfl
    simp [hs]; ring
  simp only [expand3, Matrix.submatrix_apply]
  have h10 : ((1 : Fin 4).succAbove 0) = 0 := rfl
  have h11 : ((1 : Fin 4).succAbove 1) = 2 := rfl
  have h12 : ((1 : Fin 4).succAbove 2) = 3 := rfl
  have h20 : ((2 : Fin 4).succAbove 0) = 0 := rfl
  have h21 : ((2 : Fin 4).succAbove 1) = 1 := rfl
  have h22 : ((2 : Fin 4).succAbove 2) = 3 := rfl
  have h30 : ((3 : Fin 4).succAbove 0) = 0 := rfl
  have h31 : ((3 : Fin 4).succAbove 1) = 1 := rfl
  have h32 : ((3 : Fin 4).succAbove 2) = 2 := rfl
  dsimp [det4', Fin.val_zero, Fin.val_one]
  simp only [h10, h11, h12, h20, h21, h22, h30, h31, h32, pow_zero, one_mul, pow_one,
    neg_one_mul]
  norm_num; ring

private def det4Bool (A : Fin 4 → Fin 4 → Bool) : Bool :=
  xor (xor
    (A 0 0 && xor (xor (A 1 1 && xor (A 2 2 && A 3 3) (A 2 3 && A 3 2))
      (A 1 2 && xor (A 2 1 && A 3 3) (A 2 3 && A 3 1)))
      (A 1 3 && xor (A 2 1 && A 3 2) (A 2 2 && A 3 1)))
    (A 0 1 && xor (xor (A 1 0 && xor (A 2 2 && A 3 3) (A 2 3 && A 3 2))
      (A 1 2 && xor (A 2 0 && A 3 3) (A 2 3 && A 3 0)))
      (A 1 3 && xor (A 2 0 && A 3 2) (A 2 2 && A 3 0))))
    (xor
    (A 0 2 && xor (xor (A 1 0 && xor (A 2 1 && A 3 3) (A 2 3 && A 3 1))
      (A 1 1 && xor (A 2 0 && A 3 3) (A 2 3 && A 3 0)))
      (A 1 3 && xor (A 2 0 && A 3 1) (A 2 1 && A 3 0)))
    (A 0 3 && xor (xor (A 1 0 && xor (A 2 1 && A 3 2) (A 2 2 && A 3 1))
      (A 1 1 && xor (A 2 0 && A 3 2) (A 2 2 && A 3 0)))
      (A 1 2 && xor (A 2 0 && A 3 1) (A 2 1 && A 3 0))))

private def boolToZMod2 (b : Bool) : ZMod 2 := if b then 1 else 0
private lemma boolToZMod2_xor (a b : Bool) :
    boolToZMod2 (xor a b) = boolToZMod2 a + boolToZMod2 b := by
  cases a <;> cases b <;> decide
private lemma boolToZMod2_and (a b : Bool) :
    boolToZMod2 (a && b) = boolToZMod2 a * boolToZMod2 b := by
  cases a <;> cases b <;> decide
private lemma zmod2_sub_eq_add (x y : ZMod 2) : x - y = x + y := by
  fin_cases x <;> fin_cases y <;> decide

private lemma det4'_boolToZMod2 (A : Fin 4 → Fin 4 → Bool) :
    det4' (Matrix.of fun i j ↦ boolToZMod2 (A i j)) = boolToZMod2 (det4Bool A) := by
  dsimp only [det4', det4Bool, Matrix.of_apply]
  simp only [boolToZMod2_xor, boolToZMod2_and, zmod2_sub_eq_add]; ring

private def basisRows245566 : Fin 10 → Fin 6 → Nat
  | 0 => ![19, 52, 48, 52, 60, 0]
  | 1 => ![15, 28, 10, 0, 28, 48]
  | 2 => ![57, 49, 0, 22, 0, 32]
  | 3 => ![55, 4, 48, 6, 32, 0]
  | 4 => ![55, 54, 54, 40, 40, 48]
  | 5 => ![45, 57, 16, 56, 56, 32]
  | 6 => ![45, 19, 46, 6, 28, 0]
  | 7 => ![16, 4, 58, 2, 28, 32]
  | 8 => ![32, 41, 36, 54, 16, 0]
  | 9 => ![8, 60, 12, 36, 40, 32]

private def basisEntryBool (k : Fin 10) (i j : Fin 6) : Bool :=
  Nat.testBit (basisRows245566 k i) j.val

private lemma basisEntryBool_mem_diag :
    ∀ (k : Fin 10) (i j : Fin 6), diag245566.colHeight j ≤ i.val →
      basisEntryBool k i j = false := by decide

private def combEntryBool (s : Nat) (i j : Fin 6) : Bool :=
  xor (xor
    (xor (s.testBit 0 && basisEntryBool 0 i j) (s.testBit 1 && basisEntryBool 1 i j))
    (xor (s.testBit 2 && basisEntryBool 2 i j) (s.testBit 3 && basisEntryBool 3 i j)))
  (xor (xor
    (xor (s.testBit 4 && basisEntryBool 4 i j) (s.testBit 5 && basisEntryBool 5 i j))
    (xor (s.testBit 6 && basisEntryBool 6 i j) (s.testBit 7 && basisEntryBool 7 i j)))
    (xor (s.testBit 8 && basisEntryBool 8 i j) (s.testBit 9 && basisEntryBool 9 i j)))

private def minors38 (idx : Fin 38) : (Fin 4 → Fin 6) × (Fin 4 → Fin 6) :=
  match idx.val with
  | 0 => (![1,2,3,4], ![2,3,4,5])
  | 1 => (![0,1,2,3], ![1,2,3,4])
  | 2 => (![0,1,3,4], ![1,2,3,5])
  | 3 => (![0,1,2,5], ![1,3,4,5])
  | 4 => (![0,1,2,3], ![0,1,4,5])
  | 5 => (![0,3,4,5], ![2,3,4,5])
  | 6 => (![0,1,3,4], ![0,1,3,5])
  | 7 => (![0,1,2,4], ![0,2,4,5])
  | 8 => (![0,1,3,4], ![1,2,4,5])
  | 9 => (![0,2,3,5], ![1,3,4,5])
  | 10 => (![1,2,4,5], ![2,3,4,5])
  | 11 => (![0,1,2,4], ![1,2,3,5])
  | 12 => (![0,1,2,3], ![0,1,2,3])
  | 13 => (![0,2,3,4], ![1,2,4,5])
  | 14 => (![0,1,2,3], ![0,3,4,5])
  | 15 => (![0,1,2,5], ![0,2,4,5])
  | 16 => (![0,1,3,5], ![2,3,4,5])
  | 17 => (![1,2,3,4], ![0,1,2,4])
  | 18 => (![0,1,2,3], ![1,2,4,5])
  | 19 => (![0,1,3,4], ![1,3,4,5])
  | 20 => (![0,2,3,4], ![0,2,4,5])
  | 21 => (![0,2,4,5], ![0,1,3,4])
  | 22 => (![0,1,2,4], ![0,1,4,5])
  | 23 => (![0,1,3,5], ![1,2,3,4])
  | 24 => (![0,2,3,5], ![1,2,4,5])
  | 25 => (![0,1,2,3], ![2,3,4,5])
  | 26 => (![0,1,4,5], ![0,3,4,5])
  | 27 => (![1,2,3,4], ![1,2,3,4])
  | 28 => (![0,1,2,3], ![0,1,3,5])
  | 29 => (![0,1,2,3], ![0,2,3,5])
  | 30 => (![0,1,2,4], ![0,1,3,4])
  | 31 => (![0,1,2,4], ![1,2,4,5])
  | 32 => (![0,1,3,4], ![0,2,3,4])
  | 33 => (![0,1,3,5], ![0,2,3,5])
  | 34 => (![0,1,3,5], ![1,2,3,5])
  | 35 => (![0,1,3,5], ![1,3,4,5])
  | 36 => (![0,2,3,4], ![0,1,2,3])
  | _ => (![0,2,3,5], ![2,3,4,5])

private def witChunk (idx : Fin 32) : Nat :=
  match idx.val with
  | 0 => 98225695885794631094228368685692605922537415187800085184
  | 1 => 131843647245494437608391107391866341811097297690657042759
  | 2 => 374327218370976052977479966969213029991534114648064
  | 3 => 418372785175697246592997886131480161673587021423386562634
  | 4 => 25079376660781436339669952797493608784675138182582273
  | 5 => 206887272892087277699950600051923114893818682051723813120
  | 6 => 2452040767563087336503945578684613461496837427283617386497
  | 7 => 49811265676212667787527094896266166631133283801378817
  | 8 => 392342803890102680136055445238601894753953076865422860359
  | 9 => 2749802476490082393511258537201146973988462325513352130561
  | 10 => 98129475917474940302958712517793083763530988244210582022
  | 11 => 31428144054817984754750640916820078466730809669451906
  | 12 => 98295221895072498091849386180391035590322301923368648896
  | 13 => 300728680536339184026768278917480079171958717196019965953
  | 14 => 1163355303354960536053198136792315521524830927061123
  | 15 => 98080170609729788358649692794453747928853932598934896642
  | 16 => 107275068036625424565743867126965427059011541813069639690
  | 17 => 783366349556556987371189516901933781404360061759559
  | 18 => 2648224522576667737444693251703069401900335968131700502662
  | 19 => 98081275509513478402543805546802578809431850002021617803
  | 20 => 1915625305028172738479993421317913449339668169624916738
  | 21 => 24705409309203956419243970205563316732694323913822213
  | 22 => 3629021282346336713039527725125172677008129167372958834754
  | 23 => 1964683234664511202984416508944821220797040244947222577347
  | 24 => 3136856043097113796657137992410280325853957437795336328
  | 25 => 619129701024846867905405022463838492760707296827680509953
  | 26 => 392420634799609390501447495260746847102629664774334451720
  | 27 => 294313604523035554169581323036040299348718206745808211968
  | 28 => 25477444605093521522990215617122638139072627490161028
  | 29 => 98128008753856455565009793423559302271282133743198023875
  | 30 => 1868113748089598646204716488885810271663767234832486105092
  | _ => 787726655258951842079525897379788893428368053482733719555

private def witMinorIdx (s : Nat) : Fin 38 :=
  ⟨((witChunk ⟨s / 32 % 32, Nat.mod_lt _ (by decide)⟩ >>> (6 * (s % 32))) &&& 63) % 38,
    Nat.mod_lt _ (by decide)⟩

private def checkMask (s : Nat) : Bool :=
  let rc := minors38 (witMinorIdx s)
  det4Bool (fun a b ↦ combEntryBool s (rc.1 a) (rc.2 b))

private lemma checkChunk0 : ∀ r : Fin 31, checkMask (r.val + 1) = true := by decide
private lemma checkChunk1 : ∀ r : Fin 32, checkMask (32 + r.val) = true := by decide
private lemma checkChunk2 : ∀ r : Fin 32, checkMask (64 + r.val) = true := by decide
private lemma checkChunk3 : ∀ r : Fin 32, checkMask (96 + r.val) = true := by decide
private lemma checkChunk4 : ∀ r : Fin 32, checkMask (128 + r.val) = true := by decide
private lemma checkChunk5 : ∀ r : Fin 32, checkMask (160 + r.val) = true := by decide
private lemma checkChunk6 : ∀ r : Fin 32, checkMask (192 + r.val) = true := by decide
private lemma checkChunk7 : ∀ r : Fin 32, checkMask (224 + r.val) = true := by decide
private lemma checkChunk8 : ∀ r : Fin 32, checkMask (256 + r.val) = true := by decide
private lemma checkChunk9 : ∀ r : Fin 32, checkMask (288 + r.val) = true := by decide
private lemma checkChunk10 : ∀ r : Fin 32, checkMask (320 + r.val) = true := by decide
private lemma checkChunk11 : ∀ r : Fin 32, checkMask (352 + r.val) = true := by decide
private lemma checkChunk12 : ∀ r : Fin 32, checkMask (384 + r.val) = true := by decide
private lemma checkChunk13 : ∀ r : Fin 32, checkMask (416 + r.val) = true := by decide
private lemma checkChunk14 : ∀ r : Fin 32, checkMask (448 + r.val) = true := by decide
private lemma checkChunk15 : ∀ r : Fin 32, checkMask (480 + r.val) = true := by decide
private lemma checkChunk16 : ∀ r : Fin 32, checkMask (512 + r.val) = true := by decide
private lemma checkChunk17 : ∀ r : Fin 32, checkMask (544 + r.val) = true := by decide
private lemma checkChunk18 : ∀ r : Fin 32, checkMask (576 + r.val) = true := by decide
private lemma checkChunk19 : ∀ r : Fin 32, checkMask (608 + r.val) = true := by decide
private lemma checkChunk20 : ∀ r : Fin 32, checkMask (640 + r.val) = true := by decide
private lemma checkChunk21 : ∀ r : Fin 32, checkMask (672 + r.val) = true := by decide
private lemma checkChunk22 : ∀ r : Fin 32, checkMask (704 + r.val) = true := by decide
private lemma checkChunk23 : ∀ r : Fin 32, checkMask (736 + r.val) = true := by decide
private lemma checkChunk24 : ∀ r : Fin 32, checkMask (768 + r.val) = true := by decide
private lemma checkChunk25 : ∀ r : Fin 32, checkMask (800 + r.val) = true := by decide
private lemma checkChunk26 : ∀ r : Fin 32, checkMask (832 + r.val) = true := by decide
private lemma checkChunk27 : ∀ r : Fin 32, checkMask (864 + r.val) = true := by decide
private lemma checkChunk28 : ∀ r : Fin 32, checkMask (896 + r.val) = true := by decide
private lemma checkChunk29 : ∀ r : Fin 32, checkMask (928 + r.val) = true := by decide
private lemma checkChunk30 : ∀ r : Fin 32, checkMask (960 + r.val) = true := by decide
private lemma checkChunk31 : ∀ r : Fin 32, checkMask (992 + r.val) = true := by decide

private lemma checkMask_all (s : Nat) (hs1 : 1 ≤ s) (hs2 : s < 1024) :
    checkMask s = true := by
  have hq : s / 32 < 32 := by omega
  have hr : s % 32 < 32 := Nat.mod_lt _ (by omega)
  rcases Nat.eq_or_lt_of_le (Nat.zero_le (s / 32)) with h0 | _
  · have hq0 : s / 32 = 0 := h0.symm
    have hr1 : s - 1 < 31 := by omega
    have hs_eq : (⟨s - 1, hr1⟩ : Fin 31).val + 1 = s := by dsimp; omega
    simpa [hs_eq] using checkChunk0 ⟨s - 1, hr1⟩
  · interval_cases hd : s / 32
    · simpa [show 32 + s % 32 = s by omega] using checkChunk1 ⟨s % 32, hr⟩
    · simpa [show 64 + s % 32 = s by omega] using checkChunk2 ⟨s % 32, hr⟩
    · simpa [show 96 + s % 32 = s by omega] using checkChunk3 ⟨s % 32, hr⟩
    · simpa [show 128 + s % 32 = s by omega] using checkChunk4 ⟨s % 32, hr⟩
    · simpa [show 160 + s % 32 = s by omega] using checkChunk5 ⟨s % 32, hr⟩
    · simpa [show 192 + s % 32 = s by omega] using checkChunk6 ⟨s % 32, hr⟩
    · simpa [show 224 + s % 32 = s by omega] using checkChunk7 ⟨s % 32, hr⟩
    · simpa [show 256 + s % 32 = s by omega] using checkChunk8 ⟨s % 32, hr⟩
    · simpa [show 288 + s % 32 = s by omega] using checkChunk9 ⟨s % 32, hr⟩
    · simpa [show 320 + s % 32 = s by omega] using checkChunk10 ⟨s % 32, hr⟩
    · simpa [show 352 + s % 32 = s by omega] using checkChunk11 ⟨s % 32, hr⟩
    · simpa [show 384 + s % 32 = s by omega] using checkChunk12 ⟨s % 32, hr⟩
    · simpa [show 416 + s % 32 = s by omega] using checkChunk13 ⟨s % 32, hr⟩
    · simpa [show 448 + s % 32 = s by omega] using checkChunk14 ⟨s % 32, hr⟩
    · simpa [show 480 + s % 32 = s by omega] using checkChunk15 ⟨s % 32, hr⟩
    · simpa [show 512 + s % 32 = s by omega] using checkChunk16 ⟨s % 32, hr⟩
    · simpa [show 544 + s % 32 = s by omega] using checkChunk17 ⟨s % 32, hr⟩
    · simpa [show 576 + s % 32 = s by omega] using checkChunk18 ⟨s % 32, hr⟩
    · simpa [show 608 + s % 32 = s by omega] using checkChunk19 ⟨s % 32, hr⟩
    · simpa [show 640 + s % 32 = s by omega] using checkChunk20 ⟨s % 32, hr⟩
    · simpa [show 672 + s % 32 = s by omega] using checkChunk21 ⟨s % 32, hr⟩
    · simpa [show 704 + s % 32 = s by omega] using checkChunk22 ⟨s % 32, hr⟩
    · simpa [show 736 + s % 32 = s by omega] using checkChunk23 ⟨s % 32, hr⟩
    · simpa [show 768 + s % 32 = s by omega] using checkChunk24 ⟨s % 32, hr⟩
    · simpa [show 800 + s % 32 = s by omega] using checkChunk25 ⟨s % 32, hr⟩
    · simpa [show 832 + s % 32 = s by omega] using checkChunk26 ⟨s % 32, hr⟩
    · simpa [show 864 + s % 32 = s by omega] using checkChunk27 ⟨s % 32, hr⟩
    · simpa [show 896 + s % 32 = s by omega] using checkChunk28 ⟨s % 32, hr⟩
    · simpa [show 928 + s % 32 = s by omega] using checkChunk29 ⟨s % 32, hr⟩
    · simpa [show 960 + s % 32 = s by omega] using checkChunk30 ⟨s % 32, hr⟩
    · simpa [show 992 + s % 32 = s by omega] using checkChunk31 ⟨s % 32, hr⟩

private lemma zmod2_ringEquiv (F : Type*) [Field F] [Fintype F] (hcard : Fintype.card F = 2) :
    Nonempty (ZMod 2 ≃+* F) := by
  obtain ⟨q, hq⟩ := CharP.exists F; have _ : CharP F q := hq
  obtain ⟨n, hq_prime, hq_card⟩ := FiniteField.card F q
  have hp_dvd : 2 ∣ q ^ (n : ℕ) := hcard ▸ hq_card ▸ dvd_rfl
  obtain rfl : q = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq_prime).mp
    (Nat.Prime.dvd_of_dvd_pow Nat.prime_two hp_dvd)).symm
  let f : ZMod 2 →+* F := ZMod.castHom (dvd_refl 2) F
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, by rw [ZMod.card, hcard]⟩
  exact ⟨RingEquiv.ofBijective f hbij⟩

private lemma rank_ge_four_of_det4_ne_zero {F : Type*} [Field F]
    (M : Matrix (Fin 6) (Fin 6) F) (r c : Fin 4 → Fin 6)
    (hdet : (M.submatrix r c).det ≠ 0) : 4 ≤ M.rank := by
  have hS : (M.submatrix r c).rank = 4 := by
    rw [Matrix.rank_eq_finrank_span_cols,
      finrank_span_eq_card (Matrix.linearIndependent_cols_of_det_ne_zero hdet), Fintype.card_fin]
  exact hS ▸ Matrix.rank_submatrix_le M r c

private lemma zmod2_mul_bool (x : ZMod 2) (b : Bool) :
    x * boolToZMod2 b = boolToZMod2 (decide (x = 1) && b) := by
  fin_cases x <;> cases b <;> decide

private def vecToNat : ∀ (k : Nat), (Fin k → Bool) → Nat
  | 0, _ => 0
  | k + 1, f => 2 * vecToNat k (fun i ↦ f i.succ) + if f 0 then 1 else 0

private lemma vecToNat_lt : ∀ (k : Nat) (f : Fin k → Bool), vecToNat k f < 2 ^ k
  | 0, _ => by simp [vecToNat]
  | k + 1, f => by
    have ih := vecToNat_lt k (fun i ↦ f i.succ)
    dsimp [vecToNat]; cases f 0 <;> simp <;> omega

private lemma vecToNat_eq_zero_iff : ∀ (k : Nat) (f : Fin k → Bool),
    vecToNat k f = 0 ↔ ∀ i : Fin k, f i = false
  | 0, _ => ⟨fun _ i ↦ i.elim0, fun _ ↦ rfl⟩
  | k + 1, f => by
    have ih := vecToNat_eq_zero_iff k (fun i ↦ f i.succ)
    dsimp [vecToNat]; constructor
    · intro h
      have h0 : f 0 = false := by cases hf : f 0 <;> simp [hf] at h ⊢
      have hrest : vecToNat k (fun i ↦ f i.succ) = 0 := by
        have h' := h; simp only [h0, Bool.false_eq_true, ↓reduceIte, add_zero] at h'
        omega
      exact Fin.cases h0 (fun j ↦ (ih.mp hrest) j)
    · intro h; have h0 := h 0; have h' := ih.mpr fun j ↦ h j.succ
      simp [h0, h']

private lemma testBit_vecToNat : ∀ (k : Nat) (f : Fin k → Bool) (i : Fin k),
    Nat.testBit (vecToNat k f) i.val = f i
  | 0, _, i => i.elim0
  | k + 1, f, i => by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · dsimp [vecToNat]; cases f 0 <;> simp
    · dsimp [vecToNat]; have ih := testBit_vecToNat k (fun r ↦ f r.succ) j
      rw [Nat.testBit_succ, ← ih]; congr 1
      cases f 0
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; omega
      · simp only [↓reduceIte]; omega

end F2TenDimCode

/-- Explicit 10-dimensional `[[2, 4, 5, 5, 6, 6], 10, 4]_2` FDRMC over any finite field $F$ with
$|F| = 2$ (Section 3.2.2, line 771). -/
theorem exists_isFDRMC_245566_ten (F : Type*) [Field F] [Finite F]
    (hcard : let _ : Fintype F := Fintype.ofFinite F; Fintype.card F = 2) :
    ∃ C : Submodule F (Matrix (Fin 6) (Fin 6) F), IsFDRMC F diag245566 10 4 C := by
  let _ : Fintype F := Fintype.ofFinite F
  obtain ⟨e⟩ := zmod2_ringEquiv F hcard
  let Bmat : Fin 10 → Matrix (Fin 6) (Fin 6) (ZMod 2) := fun k ↦
    Matrix.of fun i j ↦ boolToZMod2 (basisEntryBool k i j)
  let φ : (Fin 10 → ZMod 2) →ₗ[ZMod 2] Matrix (Fin 6) (Fin 6) (ZMod 2) :=
    { toFun := fun x ↦ ∑ k : Fin 10, x k • Bmat k
      map_add' := fun x y ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by simp [Finset.smul_sum, smul_smul] }
  let Φ : (Fin 10 → F) →ₗ[F] Matrix (Fin 6) (Fin 6) F :=
    { toFun := fun x ↦ (φ (fun k ↦ e.symm (x k))).map e
      map_add' := fun x y ↦ by
        ext i j; have hfun : (fun k ↦ e.symm ((x + y) k)) =
            (fun k ↦ e.symm (x k)) + (fun k ↦ e.symm (y k)) := by ext k; simp [map_add]
        change e (φ (fun k ↦ e.symm ((x + y) k)) i j) = _
        rw [hfun, map_add, Matrix.add_apply, map_add]; rfl
      map_smul' := fun r x ↦ by
        ext i j; have hfun : (fun k ↦ e.symm ((r • x) k)) =
            e.symm r • (fun k ↦ e.symm (x k)) := by ext k; simp [map_mul]
        change e (φ (fun k ↦ e.symm ((r • x) k)) i j) = _
        rw [hfun, map_smul, Matrix.smul_apply, smul_eq_mul, map_mul, RingEquiv.apply_symm_apply]
        rfl }
  have hφ_comb (x : Fin 10 → ZMod 2) (i j : Fin 6) :
      φ x i j = boolToZMod2 (combEntryBool (vecToNat 10 fun k ↦ decide (x k = 1)) i j) := by
    change (∑ k : Fin 10, x k • Bmat k) i j = _
    let f : Fin 10 → Bool := fun k ↦ decide (x k = 1)
    let s := vecToNat 10 f
    have hbit (k : Fin 10) :
        x k * Bmat k i j = boolToZMod2 (s.testBit k.val && basisEntryBool k i j) := by
      have ht := testBit_vecToNat 10 f k
      change s.testBit k.val = decide (x k = 1) at ht
      rw [ht]; change x k * boolToZMod2 (basisEntryBool k i j) = _; rw [zmod2_mul_bool]
    have hsum10 : (∑ k : Fin 10, x k • Bmat k) i j =
        ∑ k : Fin 10, boolToZMod2 (s.testBit k.val && basisEntryBool k i j) := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun k _ ↦ hbit k
    have he1 : (Fin.succ 0 : Fin 10) = 1 := rfl
    have he2 : ((Fin.succ 0).succ : Fin 10) = 2 := rfl
    have he3 : ((Fin.succ 0).succ.succ : Fin 10) = 3 := rfl
    have he4 : ((Fin.succ 0).succ.succ.succ : Fin 10) = 4 := rfl
    have he5 : ((Fin.succ 0).succ.succ.succ.succ : Fin 10) = 5 := rfl
    have he6 : ((Fin.succ 0).succ.succ.succ.succ.succ : Fin 10) = 6 := rfl
    have he7 : ((Fin.succ 0).succ.succ.succ.succ.succ.succ : Fin 10) = 7 := rfl
    have he8 : ((Fin.succ 0).succ.succ.succ.succ.succ.succ.succ : Fin 10) = 8 := rfl
    have he9 : ((Fin.succ 0).succ.succ.succ.succ.succ.succ.succ.succ : Fin 10) = 9 := rfl
    rw [hsum10]; dsimp only [combEntryBool, s, f]
    simp only [boolToZMod2_xor, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
      Fin.val_zero, Fin.val_succ, Nat.zero_add,
      he1, he2, he3, he4, he5, he6, he7, he8, he9]
    ring
  have hrank : ∀ x : Fin 10 → F, x ≠ 0 → 4 ≤ (Φ x).rank := by
    intro x hx
    let q : Fin 10 → ZMod 2 := fun k ↦ e.symm (x k)
    have hq : q ≠ 0 := fun h0 ↦ hx (funext fun k ↦
      e.symm.injective ((congr_fun h0 k).trans (map_zero e.symm).symm))
    set f : Fin 10 → Bool := fun k ↦ decide (q k = 1)
    set s := vecToNat 10 f
    have hs_lt : s < 1024 := vecToNat_lt 10 f
    have hs_ge1 : 1 ≤ s := by
      by_contra h0; have hs0 : s = 0 := by omega
      have hall := (vecToNat_eq_zero_iff 10 f).mp hs0
      refine hq (funext fun k ↦ ?_)
      have hk := hall k; dsimp [f] at hk
      by_cases h1 : q k = 1
      · simp [h1] at hk
      · generalize q k = y at h1
        fin_cases y
        · rfl
        · exact absurd rfl h1
    have hchk := checkMask_all s hs_ge1 hs_lt
    dsimp [checkMask] at hchk; set rc := minors38 (witMinorIdx s)
    have hdet_q : ((φ q).submatrix rc.1 rc.2).det ≠ 0 := by
      rw [← det4'_eq_det]
      have hsub : (φ q).submatrix rc.1 rc.2 =
          Matrix.of fun a b ↦ boolToZMod2 (combEntryBool s (rc.1 a) (rc.2 b)) := by
        ext a b; exact hφ_comb q (rc.1 a) (rc.2 b)
      rw [hsub, det4'_boolToZMod2, hchk]; decide
    have hmap : Φ x = (φ q).map e := rfl
    rw [hmap]; refine rank_ge_four_of_det4_ne_zero ((φ q).map e) rc.1 rc.2 ?_
    have heq : ((φ q).map e).submatrix rc.1 rc.2 =
        e.toRingHom.mapMatrix ((φ q).submatrix rc.1 rc.2) := by ext a b; rfl
    rw [heq, ← RingHom.map_det e.toRingHom]
    exact fun h0 ↦ hdet_q (e.injective (h0.trans (map_zero e).symm))
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]; intro x hx; by_contra hne
    have hr := hrank x hne; rw [hx, Matrix.rank_zero] at hr; omega
  refine ⟨LinearMap.range Φ, ?_⟩; rw [isFDRMC_iff]; refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩ i j hij
    have hmem : φ (fun k ↦ e.symm (x k)) i j = 0 := by
      change (∑ k : Fin 10, e.symm (x k) • Bmat k) i j = 0
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Bmat, Matrix.of_apply]
      exact Finset.sum_eq_zero fun k _ ↦ by
        rw [basisEntryBool_mem_diag k i j hij]; simp [boolToZMod2]
    change e (φ (fun k ↦ e.symm (x k)) i j) = 0; rw [hmem, map_zero]
  · rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi_fintype, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, Module.finrank_self, mul_one]
  · rintro _ ⟨x, rfl⟩ hne; exact hrank x fun h0 ↦ hne (by simp [h0])

end Papers.arxiv_2510_27071
