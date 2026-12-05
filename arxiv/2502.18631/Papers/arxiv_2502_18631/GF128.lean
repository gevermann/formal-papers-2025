module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Brož, Vladimír Sedláček, "XTS mode
   revisited: high hopes for key scopes?", arXiv:2502.18631, https://arxiv.org/abs/2502.18631.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.BitVec
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The XTS Finite Field `𝔽_{2^{128}} = 𝔽_2[x] / (x^{128} + x^7 + x^2 + x + 1)`

Formalizes the finite field `𝔽_{2^{128}}` used for XTS tweak arithmetic in Sections 2.2 and 3.1
(`main.tex:89-90`, `main.tex:120-132`) of Brož and Sedláček (`arXiv:2502.18631`).
Irreducibility of `xtsPoly`, isomorphism with `GaloisField 2 128`, and primitivity of `xtsAlpha`
are proved in `Papers.arxiv_2502_18631.GF128Order`.

## Main definitions

- `xtsPoly`: the defining polynomial `x^{128} + x^7 + x^2 + x + 1` over `ZMod 2`.
- `XTSField`: the quotient ring `AdjoinRoot xtsPoly` representing `𝔽_{2^{128}}`.
- `xtsAlpha`: the element `[x] = AdjoinRoot.root xtsPoly` in `XTSField`.
- `mulAlphaBitVec`, `mulAlphaBitString`: shift-and-XOR multiplication by `α` (`main.tex:125-129`).
- `bitVecToXTSField`, `bitStringEquivXTSField`: additive isomorphisms identifying 128-bit
  strings (under XOR) with `XTSField`.
- `byteSwap128`, `mulAlphaBytes`: IEEE 1619 byte-reversed shift-and-XOR multiplication by `α`
  used in Example 1 (`main.tex:155-156`).

## Main results

- `bitVecToXTSField_mulAlphaBitVec`, `bitStringEquivXTSField_mulAlphaBitString`: the
  shift-and-XOR rule (`main.tex:125-129`) agrees exactly with multiplication by `xtsAlpha`.
- `bitVecToXTSField_bijective`, `card_xtsField`: `XTSField` has cardinality `2^{128}`.
- `byteSwap128_byteSwap128`, `byteSwap128_xor`, `byteSwap128_mulAlphaBytes`: properties of the
  IEEE 1619 byte-swapped convention.
-/

public section

namespace Papers.arxiv_2502_18631

open Polynomial Cslib

/-! ### Defining polynomial and quotient ring -/

/-- The IEEE 1619 / XTS defining polynomial `x^{128} + x^7 + x^2 + x + 1` over `𝔽_2`
(`main.tex:121`). -/
@[expose] noncomputable def xtsPoly : (ZMod 2)[X] :=
  X ^ 128 + X ^ 7 + X ^ 2 + X + 1

/-- The XTS finite field `𝔽_{2^{128}} := 𝔽_2[x] / (x^{128} + x^7 + x^2 + x + 1)`
(`main.tex:121`). -/
abbrev XTSField : Type := AdjoinRoot xtsPoly

/-- The primitive tweak generator `α := [x] ∈ 𝔽_{2^{128}}` (`main.tex:121`). -/
@[expose] noncomputable def xtsAlpha : XTSField := AdjoinRoot.root xtsPoly

private lemma natDegree_tail_lt :
    ((X ^ 7 + X ^ 2 + X + 1 : (ZMod 2)[X])).natDegree < 128 := by
  have h1 : (X ^ 7 + X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree ≤ 7 := by
    compute_degree!
  omega

/-- `xtsPoly` has degree `128`. -/
theorem natDegree_xtsPoly : xtsPoly.natDegree = 128 := by
  unfold xtsPoly
  have hlt : (X ^ 7 + X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree <
      (X ^ 128 : (ZMod 2)[X]).natDegree := by
    rw [natDegree_X_pow]
    exact natDegree_tail_lt
  have hrew : (X ^ 128 + X ^ 7 + X ^ 2 + X + 1 : (ZMod 2)[X]) =
      X ^ 128 + (X ^ 7 + X ^ 2 + X + 1) := by ring
  rw [hrew, natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]

/-- `xtsPoly` is monic. -/
theorem monic_xtsPoly : xtsPoly.Monic := by
  unfold xtsPoly
  have hlt : (X ^ 7 + X ^ 2 + X + 1 : (ZMod 2)[X]).degree <
      (X ^ 128 : (ZMod 2)[X]).degree := by
    rw [degree_X_pow]
    exact (degree_le_natDegree.trans_lt (by exact_mod_cast natDegree_tail_lt))
  have hrew : (X ^ 128 + X ^ 7 + X ^ 2 + X + 1 : (ZMod 2)[X]) =
      X ^ 128 + (X ^ 7 + X ^ 2 + X + 1) := by ring
  rw [hrew]
  exact (monic_X_pow 128).add_of_left hlt

/-- `xtsPoly` is nonzero. -/
theorem xtsPoly_ne_zero : xtsPoly ≠ 0 := monic_xtsPoly.ne_zero

/-- `2 = 0` in `XTSField`. -/
theorem two_eq_zero_xtsField : (2 : XTSField) = 0 := by
  have h2z : (2 : ZMod 2) = 0 := by decide
  have h := map_ofNat (AdjoinRoot.of xtsPoly) 2
  rw [h2z, map_zero] at h
  exact h.symm

/-- Every element of `XTSField` has additive order dividing `2`. -/
theorem add_self_xtsField (y : XTSField) : y + y = 0 := by
  calc y + y = 2 * y := (two_mul y).symm
    _ = 0 := by rw [two_eq_zero_xtsField, zero_mul]

/-- Characteristic-2 relation `α^{128} = α^7 + α^2 + α + 1` in `XTSField` (`main.tex:130`). -/
theorem xtsAlpha_pow_128 :
    xtsAlpha ^ 128 = xtsAlpha ^ 7 + xtsAlpha ^ 2 + xtsAlpha + 1 := by
  have hroot : AdjoinRoot.mk xtsPoly (X ^ 128 + X ^ 7 + X ^ 2 + X + 1) = 0 :=
    AdjoinRoot.mk_self
  simp only [map_add, map_pow, map_one, AdjoinRoot.mk_X] at hroot
  change xtsAlpha ^ 128 + xtsAlpha ^ 7 + xtsAlpha ^ 2 + xtsAlpha + 1 = 0 at hroot
  have hsum : xtsAlpha ^ 128 + (xtsAlpha ^ 7 + xtsAlpha ^ 2 + xtsAlpha + 1) = 0 := by
    linear_combination hroot
  calc xtsAlpha ^ 128
      = xtsAlpha ^ 128 + ((xtsAlpha ^ 7 + xtsAlpha ^ 2 + xtsAlpha + 1) +
          (xtsAlpha ^ 7 + xtsAlpha ^ 2 + xtsAlpha + 1)) := by
          rw [add_self_xtsField, add_zero]
    _ = (xtsAlpha ^ 128 + (xtsAlpha ^ 7 + xtsAlpha ^ 2 + xtsAlpha + 1)) +
          (xtsAlpha ^ 7 + xtsAlpha ^ 2 + xtsAlpha + 1) := by ring
    _ = xtsAlpha ^ 7 + xtsAlpha ^ 2 + xtsAlpha + 1 := by rw [hsum, zero_add]

/-! ### Bit-string arithmetic and shift-and-XOR multiplication -/

/-- The XTS feedback constant `0x87 = 0...010000111` representing `x^7 + x^2 + x + 1`
(`main.tex:128`). -/
@[expose] def xtsFeedbackConst : BitVec 128 := 0x87#128

/-- Explicit shift-and-XOR multiplication by `α` on 128-bit words (`main.tex:125-129`):
left shift by 1 bit, XORing with `0x87` when the most significant bit `a_{127}` is `1`. -/
@[expose] def mulAlphaBitVec (s : BitVec 128) : BitVec 128 :=
  if s.msb then (s <<< 1) ^^^ xtsFeedbackConst else s <<< 1

/-- Explicit shift-and-XOR multiplication by `α` on `Cslib.BitString 128` (`main.tex:125-129`). -/
@[expose] def mulAlphaBitString (s : BitString 128) : BitString 128 :=
  BitString.equivBitVec.symm (mulAlphaBitVec (BitString.equivBitVec s))

/-- Exact `BitVec 128` shift-and-XOR action of `mulAlphaBitString` (`main.tex:125-129`). -/
theorem equivBitVec_mulAlphaBitString (s : BitString 128) :
    BitString.equivBitVec (mulAlphaBitString s) =
      if (BitString.equivBitVec s).msb then
        ((BitString.equivBitVec s) <<< 1) ^^^ xtsFeedbackConst
      else
        (BitString.equivBitVec s) <<< 1 := by
  simp only [mulAlphaBitString, Equiv.apply_symm_apply, mulAlphaBitVec]

/-- Applying `mulAlphaBitString` to `equivBitVec.symm v` agrees with `mulAlphaBitVec v`. -/
theorem mulAlphaBitString_equivBitVec_symm (v : BitVec 128) :
    mulAlphaBitString (BitString.equivBitVec.symm v) =
      BitString.equivBitVec.symm (mulAlphaBitVec v) := by
  simp only [mulAlphaBitString, Equiv.apply_symm_apply]

/-- `mulAlphaBitVec` preserves zero. -/
@[simp] theorem mulAlphaBitVec_zero : mulAlphaBitVec 0#128 = 0#128 := by decide

/-- `mulAlphaBitVec` is linear over bitwise XOR. -/
theorem mulAlphaBitVec_xor (a b : BitVec 128) :
    mulAlphaBitVec (a ^^^ b) = mulAlphaBitVec a ^^^ mulAlphaBitVec b := by
  unfold mulAlphaBitVec
  rw [BitVec.msb_xor, BitVec.shiftLeft_xor_distrib]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  cases a.msb <;> cases b.msb <;>
    simp [BitVec.getLsbD_xor, Bool.xor_comm, Bool.xor_left_comm]

/-- Polynomial over `𝔽_2` associated with a 128-bit vector `a_{127}...a_0` (`main.tex:89`). -/
noncomputable def bitVecToPoly (s : BitVec 128) : (ZMod 2)[X] :=
  ∑ i : Fin 128, if s.getLsbD i.val then X ^ i.val else 0

/-- Map a 128-bit vector `a_{127}...a_0` to `[a_{127} x^{127} + ... + a_0] ∈ XTSField`
(`main.tex:89`). -/
noncomputable def bitVecToXTSField (s : BitVec 128) : XTSField :=
  AdjoinRoot.mk xtsPoly (bitVecToPoly s)

private lemma poly_add_self_zmod2 (p : (ZMod 2)[X]) : p + p = 0 := by
  have h2 : (2 : (ZMod 2)[X]) = 0 := by
    have : (2 : ZMod 2) = 0 := by decide
    simpa [this] using (map_ofNat (Polynomial.C : ZMod 2 →+* (ZMod 2)[X]) 2).symm
  calc p + p = 2 * p := (two_mul p).symm
    _ = 0 := by rw [h2, zero_mul]

/-- `bitVecToPoly` sends bitwise XOR to polynomial addition over `ZMod 2`. -/
theorem bitVecToPoly_xor (a b : BitVec 128) :
    bitVecToPoly (a ^^^ b) = bitVecToPoly a + bitVecToPoly b := by
  unfold bitVecToPoly
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [BitVec.getLsbD_xor]
  cases ha : a.getLsbD i.val <;> cases hb : b.getLsbD i.val
  · simp
  · simp
  · simp
  · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact (poly_add_self_zmod2 (X ^ i.val)).symm

/-- `bitVecToPoly 0#128 = 0`. -/
@[simp] theorem bitVecToPoly_zero : bitVecToPoly 0#128 = 0 := by
  simp [bitVecToPoly]

/-- `bitVecToPoly 1#128 = 1`. -/
@[simp] theorem bitVecToPoly_one : bitVecToPoly 1#128 = 1 := by
  unfold bitVecToPoly
  rw [Finset.sum_eq_single (0 : Fin 128)]
  · simp
  · intro i _ hi
    have h0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
    have hf : (1#128).getLsbD i.val = false := by
      rw [BitVec.getLsbD_ofNat]
      have ht : (1 : ℕ).testBit i.val = false := by
        cases h : i.val with
        | zero => exact absurd h h0
        | succ k => simp [Nat.testBit_succ]
      simp [ht]
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `bitVecToPoly 2#128 = X`. -/
@[simp] theorem bitVecToPoly_two : bitVecToPoly 2#128 = X := by
  unfold bitVecToPoly
  rw [Finset.sum_eq_single (1 : Fin 128)]
  · simp
  · intro i _ hi
    have h1 : i.val ≠ 1 := fun h => hi (Fin.ext h)
    have hf : (2#128).getLsbD i.val = false := by
      rw [BitVec.getLsbD_ofNat]
      have ht : (2 : ℕ).testBit i.val = false := by
        by_cases h0 : i.val = 0
        · rw [h0]; decide
        · have hge : 2 ≤ i.val := by omega
          exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num)
            (Nat.pow_le_pow_right (by omega) hge))
      simp [ht]
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `bitVecToPoly xtsFeedbackConst = X ^ 7 + X ^ 2 + X + 1`. -/
theorem bitVecToPoly_xtsFeedbackConst :
    bitVecToPoly xtsFeedbackConst = X ^ 7 + X ^ 2 + X + 1 := by
  unfold bitVecToPoly
  have hsub : ∑ i ∈ ({0, 1, 2, 7} : Finset (Fin 128)),
      (if xtsFeedbackConst.getLsbD i.val then (X : (ZMod 2)[X]) ^ i.val else 0) =
      ∑ i : Fin 128,
        if xtsFeedbackConst.getLsbD i.val then (X : (ZMod 2)[X]) ^ i.val else 0 := by
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    have hf : xtsFeedbackConst.getLsbD i.val = false := by
      rw [xtsFeedbackConst, BitVec.getLsbD_ofNat]
      have ht : (0x87 : ℕ).testBit i.val = false := by
        rcases lt_or_ge i.val 8 with hlt | hge
        · interval_cases hv : i.val
          · exact absurd (Fin.ext hv) hi.1
          · exact absurd (Fin.ext hv) hi.2.1
          · exact absurd (Fin.ext hv) hi.2.2.1
          · decide
          · decide
          · decide
          · decide
          · exact absurd (Fin.ext hv) hi.2.2.2
        · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num)
            (Nat.pow_le_pow_right (by omega) hge))
      simp [ht]
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
  rw [← hsub]
  have h0 : xtsFeedbackConst.getLsbD 0 = true := by decide
  have h1 : xtsFeedbackConst.getLsbD 1 = true := by decide
  have h2 : xtsFeedbackConst.getLsbD 2 = true := by decide
  have h7 : xtsFeedbackConst.getLsbD 7 = true := by decide
  have hv2 : (2 : Fin 128).val = 2 := by decide
  have hv7 : (7 : Fin 128).val = 7 := by decide
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    (by decide : (0 : Fin 128) ≠ 1), (by decide : (0 : Fin 128) ≠ 2),
    (by decide : (0 : Fin 128) ≠ 7), (by decide : (1 : Fin 128) ≠ 2),
    (by decide : (1 : Fin 128) ≠ 7), (by decide : (2 : Fin 128) ≠ 7),
    or_self, not_false_eq_true, Fin.val_zero, Fin.val_one, hv2, hv7,
    h0, h1, h2, h7, ↓reduceIte, pow_zero, pow_one]
  ring

/-- `bitVecToXTSField` sends XOR to addition in `XTSField`. -/
theorem bitVecToXTSField_xor (a b : BitVec 128) :
    bitVecToXTSField (a ^^^ b) = bitVecToXTSField a + bitVecToXTSField b := by
  simp only [bitVecToXTSField, bitVecToPoly_xor, map_add]

/-- `bitVecToXTSField 0#128 = 0`. -/
@[simp] theorem bitVecToXTSField_zero : bitVecToXTSField 0#128 = 0 := by
  simp [bitVecToXTSField]

/-- `bitVecToXTSField 1#128 = 1`. -/
@[simp] theorem bitVecToXTSField_one : bitVecToXTSField 1#128 = 1 := by
  simp [bitVecToXTSField]

/-- `bitVecToXTSField 2#128 = xtsAlpha`. -/
@[simp] theorem bitVecToXTSField_two : bitVecToXTSField 2#128 = xtsAlpha := by
  simp [bitVecToXTSField, xtsAlpha, AdjoinRoot.mk_X]

/-- `bitVecToXTSField` evaluated as an explicit sum of powers of `xtsAlpha`. -/
theorem bitVecToXTSField_eq_sum (s : BitVec 128) :
    bitVecToXTSField s = ∑ i : Fin 128, if s.getLsbD i.val then xtsAlpha ^ i.val else 0 := by
  simp only [bitVecToXTSField, bitVecToPoly, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp [xtsAlpha, AdjoinRoot.mk_X]

/-- **Shift-and-XOR multiplication theorem (`main.tex:125-129`)**:
the bit-shift-and-XOR map `mulAlphaBitVec` agrees with multiplication by `α = [x]` in
`𝔽_{2^{128}} = 𝔽_2[x] / (x^{128} + x^7 + x^2 + x + 1)`. -/
theorem bitVecToXTSField_mulAlphaBitVec (s : BitVec 128) :
    bitVecToXTSField (mulAlphaBitVec s) = bitVecToXTSField s * xtsAlpha := by
  have hshift : bitVecToXTSField (s <<< 1) =
      ∑ i : Fin 127, if s.getLsbD i.val then xtsAlpha ^ (i.val + 1) else 0 := by
    rw [bitVecToXTSField_eq_sum, Fin.sum_univ_succ]
    have h0 : (s <<< 1).getLsbD 0 = false := by simp
    simp only [Fin.val_zero, h0, Bool.false_eq_true, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (s <<< 1).getLsbD (i.val + 1) = s.getLsbD i.val := by
      rw [BitVec.getLsbD_shiftLeft]
      simp [show i.val + 1 < 128 by omega]
    simp only [Fin.val_succ, hi]
  have hmul : bitVecToXTSField s * xtsAlpha =
      (∑ i : Fin 127, if s.getLsbD i.val then xtsAlpha ^ (i.val + 1) else 0) +
      (if s.msb then xtsAlpha ^ 128 else 0) := by
    rw [bitVecToXTSField_eq_sum, Fin.sum_univ_castSucc, add_mul, Finset.sum_mul]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fin.val_castSucc]
      split_ifs <;> simp [pow_succ]
    · have hmsb : s.getLsbD 127 = s.msb := by
        simp [BitVec.msb, BitVec.getMsbD]
      simp only [Fin.val_last, hmsb]
      split_ifs <;> simp [pow_succ]
  have hfb : bitVecToXTSField xtsFeedbackConst = xtsAlpha ^ 128 := by
    rw [bitVecToXTSField, bitVecToPoly_xtsFeedbackConst, xtsAlpha_pow_128]
    simp [xtsAlpha, AdjoinRoot.mk_X]
  unfold mulAlphaBitVec
  split_ifs with h
  · rw [bitVecToXTSField_xor, hshift, hfb, hmul]
    simp [h]
  · rw [hshift, hmul]
    simp [h]

/-- `bitVecToXTSField` is bijective, yielding an equivalence `BitVec 128 ≃ XTSField`. -/
theorem bitVecToXTSField_bijective : Function.Bijective bitVecToXTSField := by
  let pb := AdjoinRoot.powerBasis' monic_xtsPoly
  have hdim : pb.dim = 128 := by
    change xtsPoly.natDegree = 128
    exact natDegree_xtsPoly
  have hrepr : ∀ s : BitVec 128,
      bitVecToXTSField s = pb.basis.repr.symm
        (Finsupp.equivFunOnFinite.symm fun i : Fin pb.dim =>
          if s.getLsbD i.val then (1 : ZMod 2) else 0) := by
    intro s
    rw [bitVecToXTSField_eq_sum, Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply]
    rw [Finsupp.sum_fintype _ _ (by intro; simp)]
    refine Finset.sum_equiv (finCongr hdim.symm) (by simp) fun i _ => ?_
    have hfi : (Finsupp.equivFunOnFinite.symm fun j : Fin pb.dim =>
        if s.getLsbD j.val then (1 : ZMod 2) else 0) (finCongr hdim.symm i) =
        if s.getLsbD i.val then (1 : ZMod 2) else 0 := rfl
    have hbi : pb.basis (finCongr hdim.symm i) = xtsAlpha ^ i.val := by
      simp [pb, PowerBasis.basis_eq_pow, xtsAlpha]
    rw [hfi, hbi]
    split_ifs <;> simp
  let e1 : BitVec 128 ≃ (Fin pb.dim → ZMod 2) :=
    { toFun := fun s i => if s.getLsbD i.val then 1 else 0
      invFun := fun f =>
        BitString.equivBitVec (fun i : Fin 128 => decide (f (Fin.cast hdim.symm i) = 1))
      left_inv := fun s => BitVec.eq_of_getLsbD_eq fun i hi => by
        have hget := BitString.getLsbD_equivBitVec
          (fun j : Fin 128 => decide ((if s.getLsbD (Fin.cast hdim.symm j).val then
            (1 : ZMod 2) else 0) = 1)) ⟨i, hi⟩
        rw [hget]
        simp only [Fin.val_cast]
        have hb : ∀ b : Bool, decide ((if b = true then (1 : ZMod 2) else 0) = 1) = b := by decide
        exact hb (s.getLsbD i)
      right_inv := fun f => funext fun i => by
        have hi : i.val < 128 := by omega
        have hget := BitString.getLsbD_equivBitVec
          (fun j : Fin 128 => decide (f (Fin.cast hdim.symm j) = 1)) ⟨i.val, hi⟩
        dsimp only
        rw [hget]
        have hcast : Fin.cast hdim.symm ⟨i.val, hi⟩ = i := Fin.ext rfl
        rw [hcast]
        have hz : ∀ z : ZMod 2, (if decide (z = 1) = true then (1 : ZMod 2) else 0) = z := by
          decide
        exact hz (f i) }
  have hcomp : bitVecToXTSField =
      pb.basis.repr.symm.toEquiv ∘ Finsupp.equivFunOnFinite.symm ∘ e1 := by
    funext s
    exact hrepr s
  rw [hcomp]
  exact ((pb.basis.repr.symm.toEquiv.bijective).comp
    Finsupp.equivFunOnFinite.symm.bijective).comp e1.bijective

/-- Additive equivalence `BitString 128 ≃+ XTSField` identifying bitwise XOR on `BitString 128`
with addition in `𝔽_{2^{128}}` (`main.tex:89`). -/
noncomputable def bitStringEquivXTSField : BitString 128 ≃+ XTSField :=
  AddEquiv.ofBijective
    ({ toFun := fun s => bitVecToXTSField (BitString.equivBitVec s)
       map_zero' := by simp
       map_add' := fun a b => by
         have hxor : BitString.equivBitVec (a + b) =
             BitString.equivBitVec a ^^^ BitString.equivBitVec b := by
           refine BitVec.eq_of_getElem_eq fun i hi => ?_
           simp only [BitString.getElem_equivBitVec, BitVec.getElem_xor, Pi.add_apply]
           rfl
         rw [hxor, bitVecToXTSField_xor] } : BitString 128 →+ XTSField)
    (bitVecToXTSField_bijective.comp BitString.equivBitVec.bijective)

/-- Explicit formula for `bitStringEquivXTSField` in terms of `bitVecToXTSField`. -/
theorem bitStringEquivXTSField_apply (s : BitString 128) :
    bitStringEquivXTSField s = bitVecToXTSField (BitString.equivBitVec s) := by
  simp [bitStringEquivXTSField]

/-- **Shift-and-XOR multiplication theorem on `Cslib.BitString 128` (`main.tex:125-129`)**. -/
theorem bitStringEquivXTSField_mulAlphaBitString (s : BitString 128) :
    bitStringEquivXTSField (mulAlphaBitString s) = bitStringEquivXTSField s * xtsAlpha := by
  simp only [bitStringEquivXTSField_apply, mulAlphaBitString, Equiv.apply_symm_apply]
  exact bitVecToXTSField_mulAlphaBitVec (BitString.equivBitVec s)

/-- `XTSField` has cardinality `2^{128}`. -/
theorem card_xtsField : Nat.card XTSField = 2 ^ 128 := by
  rw [← Nat.card_congr bitStringEquivXTSField.toEquiv, Nat.card_eq_fintype_card,
    BitString.card]

/-- `xtsAlpha` is nonzero in `XTSField`. -/
theorem xtsAlpha_ne_zero : xtsAlpha ≠ 0 := by
  rw [← bitVecToXTSField_two, ← bitVecToXTSField_zero]
  exact fun h => (by decide : (2#128 : BitVec 128) ≠ 0#128) (bitVecToXTSField_bijective.1 h)

/-! ### IEEE 1619 byte-swapped representation for Example 1 -/

/-- Reverse the 16 bytes of a 128-bit word (converting between big-endian hex display of a
16-byte stream and IEEE 1619 little-endian polynomial bit order). -/
@[expose] def byteSwap128 (x : BitVec 128) : BitVec 128 :=
  BitVec.ofNat 128 (List.foldl (fun acc i => (acc <<< 8) ||| ((x.toNat >>> (8 * i)) &&& 0xff))
    0 (List.range 16))

private lemma getLsbD_byteSwap128 (x : BitVec 128) (k : ℕ) (hk : k < 128) :
    (byteSwap128 x).getLsbD k = x.getLsbD (8 * (15 - k / 8) + k % 8) := by
  have hfold : ∀ (n : ℕ) (acc k : ℕ), n ≤ 16 →
      (List.foldl (fun a i => (a <<< 8) ||| ((x.toNat >>> (8 * i)) &&& 0xff)) acc
        (List.range n)).testBit k =
      if k < 8 * n then x.toNat.testBit (8 * (n - 1 - k / 8) + k % 8)
      else acc.testBit (k - 8 * n) := by
    intro n
    induction n with
    | zero => intro acc k _; simp
    | succ n ih =>
      intro acc k hn
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight]
      by_cases hk8 : k < 8
      · have hdiv : k / 8 = 0 := Nat.div_eq_of_lt hk8
        have hmod : k % 8 = k := Nat.mod_eq_of_lt hk8
        have h255 : (0xff : ℕ).testBit k = true := by
          interval_cases k <;> decide
        have hlt8 : ¬ (8 ≤ k) := by omega
        simp [hlt8, h255, show k < 8 * (n + 1) by omega, hdiv, hmod]
      · have hge8 : 8 ≤ k := by omega
        have h255 : (0xff : ℕ).testBit k = false := by
          exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num)
            (Nat.pow_le_pow_right (by omega) hge8))
        simp only [hge8, decide_true, Bool.true_and, h255, Bool.and_false, Bool.or_false]
        rw [ih acc (k - 8) (by omega)]
        by_cases hkn : k < 8 * (n + 1)
        · have hk8n : k - 8 < 8 * n := by omega
          have hdiv : (k - 8) / 8 = k / 8 - 1 := by omega
          have hmod : (k - 8) % 8 = k % 8 := by omega
          have hidx : n - 1 - (k / 8 - 1) = n + 1 - 1 - k / 8 := by omega
          simp [hkn, hk8n, hdiv, hmod, hidx]
        · have hk8n : ¬ (k - 8 < 8 * n) := by omega
          have hsub : k - 8 - 8 * n = k - 8 * (n + 1) := by omega
          simp [hkn, hk8n, hsub]
  unfold byteSwap128
  rw [BitVec.getLsbD_ofNat, hfold 16 0 k le_rfl]
  simp only [show k < 8 * 16 by omega, ↓reduceIte, decide_true, Bool.true_and]
  rfl

/-- Byte-swapping a 128-bit word twice is the identity. -/
theorem byteSwap128_byteSwap128 (x : BitVec 128) : byteSwap128 (byteSwap128 x) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [getLsbD_byteSwap128 _ k hk, getLsbD_byteSwap128 _ _ (by omega)]
  congr 1
  omega

/-- Byte-swapping commutes with bitwise XOR. -/
theorem byteSwap128_xor (a b : BitVec 128) :
    byteSwap128 (a ^^^ b) = byteSwap128 a ^^^ byteSwap128 b := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [getLsbD_byteSwap128 _ k hk, BitVec.getLsbD_xor, BitVec.getLsbD_xor,
    getLsbD_byteSwap128 a k hk, getLsbD_byteSwap128 b k hk]

/-- Multiplication by `α` on a 16-byte stream displayed in big-endian byte order (IEEE 1619
little-endian polynomial convention, `main.tex:156`). -/
@[expose] def mulAlphaBytes (b : BitVec 128) : BitVec 128 :=
  byteSwap128 (mulAlphaBitVec (byteSwap128 b))

/-- Byte-swapping `mulAlphaBytes b` recovers `mulAlphaBitVec (byteSwap128 b)`. -/
theorem byteSwap128_mulAlphaBytes (b : BitVec 128) :
    byteSwap128 (mulAlphaBytes b) = mulAlphaBitVec (byteSwap128 b) := by
  simp only [mulAlphaBytes, byteSwap128_byteSwap128]

end Papers.arxiv_2502_18631
