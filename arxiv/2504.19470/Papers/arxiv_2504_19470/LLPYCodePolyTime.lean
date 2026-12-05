module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avantika Agarwal, Srijita Kundu,
   "Non-Standard Oracles for Bounded-Error Complexity Classes", arXiv:2504.19470,
   https://arxiv.org/abs/2504.19470. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19470.LLPYCode

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-Time Certificates for Explicit `𝔽_{2^t}` Arithmetic (Section 5)

This module proves `ComputableInPolyTime` certificates for the explicit finite-field arithmetic,
irreducible polynomial search, primitive-root search, binary exponentiation, and trace-dual basis
conversion defined in `LLPYCode.lean` for **Lemma 5.2** and **Theorem 5.3** of Agarwal and Kundu
(`arXiv:2504.19470`).

## Main results

* `Papers.arxiv_2504_19470.LLPY.computableInPolyTime_gf2FieldMul`: polynomial-time field
  multiplication in `𝔽_2[X] / (p)`.
* `Papers.arxiv_2504_19470.LLPY.computableInPolyTime_gf2FieldPow`: polynomial-time binary
  exponentiation (and hence field inversion `a ↦ a ^ (q - 2)`).
* `Papers.arxiv_2504_19470.LLPY.computableInPolyTime_llpyIrredBits`,
  `computableInPolyTime_llpyGenBits`: polynomial-time construction of the irreducible polynomial
  and primitive element for `llpyField n`.
* `Papers.arxiv_2504_19470.LLPY.computableInPolyTime_gf2PowerToDualBits`: polynomial-time
  conversion from power-basis bits to trace-dual-basis bits.
* `Papers.arxiv_2504_19470.LLPY.computableInPolyTime_findFirst_range`: polynomial-time
  bounded first-index search used across the `𝔽_2` RREF and list-decoder certificates.
-/

public section

namespace Papers.arxiv_2504_19470

namespace LLPY

open Turing.MultiTapeTM

theorem computableInPolyTime_gf2Add :
    ComputableInPolyTime (fun q : List Bool × List Bool => gf2Add q.1 q.2)
      (encPair encBits encBits) encBits := by
  let encQ := encPair encBits encBits
  have h1 := ComputableInPolyTime.fst encBits encBits
  have h2 := ComputableInPolyTime.snd encBits encBits
  have hstep : ComputableInPolyTime
      (fun r : (List Bool × List Bool) × ℕ => xor (r.1.1.getD r.2 false) (r.1.2.getD r.2 false))
      (encPair encQ encUnary) encBool := by
    have hr1 := ComputableInPolyTime.fst encQ encUnary
    have hr2 := ComputableInPolyTime.snd encQ encUnary
    have hb1 := ComputableInPolyTime.bitsGetDWithInput (h1.comp hr1) hr2 false
    have hb2 := ComputableInPolyTime.bitsGetDWithInput (h2.comp hr1) hr2 false
    exact ComputableInPolyTime.bool_xor.comp (hb1.prod hb2)
  have hmap := ComputableInPolyTime.mapWith hstep ComputableInPolyTime.id'
    (by fun_prop : ComputableInPolyTime (fun q : List Bool × List Bool => List.range q.1.length)
      encQ (encList encUnary))
  exact (Turing.MultiTapeTM.bits_encList_polyTime encBool).2.comp hmap

theorem computableInPolyTime_gf2ModStep :
    ComputableInPolyTime (fun q : (List Bool × List Bool) × Bool => gf2ModStep q.1.1 q.1.2 q.2)
      (encPair (encPair encBits encBits) encBool) encBits := by
  let encP := encPair encBits encBits
  let encQ := encPair encP encBool
  have hq1 := ComputableInPolyTime.fst encP encBool
  have hq2 := ComputableInPolyTime.snd encP encBool
  have hr := (ComputableInPolyTime.fst encBits encBits).comp hq1
  have hrem := (ComputableInPolyTime.snd encBits encBits).comp hq1
  have hd : ComputableInPolyTime (fun q : (List Bool × List Bool) × Bool => q.1.1.length)
      encQ encUnary := ComputableInPolyTime.length_bits.comp hr
  have hd1 : ComputableInPolyTime (fun q : (List Bool × List Bool) × Bool => q.1.1.length - 1)
      encQ encUnary := by fun_prop
  have htop := ComputableInPolyTime.bitsGetDWithInput hrem hd1 false
  have htk : ComputableInPolyTime
      (fun q : (List Bool × List Bool) × Bool => q.1.2.take (q.1.1.length - 1))
      encQ encBits := by fun_prop
  have hsh : ComputableInPolyTime
      (fun q : (List Bool × List Bool) × Bool => q.2 :: q.1.2.take (q.1.1.length - 1))
      encQ encBits :=
    (Turing.MultiTapeTM.bits_encList_polyTime encBool).2.comp
      ((ComputableInPolyTime.cons encBool).comp
        (hq2.prod ((Turing.MultiTapeTM.bits_encList_polyTime encBool).1.comp htk)))
  have hadd := computableInPolyTime_gf2Add.comp (hsh.prod hr)
  exact htop.ite' hadd hsh

theorem computableInPolyTime_gf2Mod :
    ComputableInPolyTime (fun q : List Bool × List Bool => gf2Mod q.1 q.2)
      (encPair encBits encBits) encBits := by
  let encQ := encPair encBits encBits
  have h1 := ComputableInPolyTime.fst encBits encBits
  have h2 := ComputableInPolyTime.snd encBits encBits
  have hrev : ComputableInPolyTime (fun q : List Bool × List Bool => q.2.reverse)
      encQ (encList encBool) :=
    (ComputableInPolyTime.listReverse encBool).comp
      ((Turing.MultiTapeTM.bits_encList_polyTime encBool).1.comp h2)
  have hinit : ComputableInPolyTime
      (fun q : List Bool × List Bool => List.replicate q.1.length false) encQ encBits := by
    have hlen := ComputableInPolyTime.length_bits.comp h1
    fun_prop
  have hstep : ComputableInPolyTime
      (fun s : (List Bool × List Bool) × Bool => gf2ModStep s.1.1 s.1.2 s.2)
      (encPair (encPair encBits encBits) encBool) encBits := computableInPolyTime_gf2ModStep
  have hlen_step : ∀ (r acc : List Bool) (b : Bool),
      (gf2ModStep r acc b).length ≤ max acc.length r.length + 1 := fun r acc b => by
    simp only [gf2ModStep_eq]
    split_ifs
    · rw [length_gf2Add]; simp
    · simp
  have hfold := ComputableInPolyTime.foldlWith_of_bounded_growth
    (encA := encBool) (encL := encList encBool) (encB := encBits)
    (par := fun q : List Bool × List Bool => q.1)
    (list := fun q => q.2.reverse)
    (init := fun q => List.replicate q.1.length false)
    (step := gf2ModStep)
    h1 hrev hinit hstep (growth := fun q => q.1.length + 1)
    (by
      have hlen := ComputableInPolyTime.length_bits.comp h1
      exact (by fun_prop : ComputableInPolyTime (fun q : List Bool × List Bool => q.1.length + 1)
        encQ encUnary).polyBounded)
    (fun q acc b => by
      simp only [encBits_apply]
      have h1' := hlen_step q.1 acc b
      omega)
  exact hfold.of_enc_eq fun _ => rfl

theorem computableInPolyTime_gf2MulRaw :
    ComputableInPolyTime (fun q : List Bool × List Bool => gf2MulRaw q.1 q.2)
      (encPair encBits encBits) encBits := by
  let encQ := encPair encBits encBits
  have h1 := ComputableInPolyTime.fst encBits encBits
  have h2 := ComputableInPolyTime.snd encBits encBits
  have hcoeff : ComputableInPolyTime
      (fun r : (List Bool × List Bool) × ℕ =>
        (List.range (r.2 + 1)).foldl
          (fun acc j => xor acc (r.1.1.getD j false && r.1.2.getD (r.2 - j) false)) false)
      (encPair encQ encUnary) encBool := by
    let encR := encPair encQ encUnary
    have hr1 := ComputableInPolyTime.fst encQ encUnary
    have hr2 := ComputableInPolyTime.snd encQ encUnary
    have hstep : ComputableInPolyTime
        (fun s : (((List Bool × List Bool) × ℕ) × Bool) × ℕ =>
          xor s.1.2 (s.1.1.1.1.getD s.2 false && s.1.1.1.2.getD (s.1.1.2 - s.2) false))
        (encPair (encPair encR encBool) encUnary) encBool := by
      let encS := encPair (encPair encR encBool) encUnary
      have hs1 := ComputableInPolyTime.fst (encPair encR encBool) encUnary
      have hs2 := ComputableInPolyTime.snd (encPair encR encBool) encUnary
      have hpar := (ComputableInPolyTime.fst encR encBool).comp hs1
      have hacc := (ComputableInPolyTime.snd encR encBool).comp hs1
      have ha := (h1.comp hr1).comp hpar
      have hb := (h2.comp hr1).comp hpar
      have hk := hr2.comp hpar
      have hsub : ComputableInPolyTime
          (fun s : (((List Bool × List Bool) × ℕ) × Bool) × ℕ => s.1.1.2 - s.2)
          encS encUnary := ComputableInPolyTime.unary_sub.comp (hk.prod hs2)
      have hga := ComputableInPolyTime.bitsGetDWithInput ha hs2 false
      have hgb := ComputableInPolyTime.bitsGetDWithInput hb hsub false
      exact ComputableInPolyTime.bool_xor.comp
        (hacc.prod (ComputableInPolyTime.bool_and.comp (hga.prod hgb)))
    exact ComputableInPolyTime.foldlWith_of_bounded_growth
      (encA := encUnary) (encL := encList encUnary) (encB := encBool)
      (par := id)
      (list := fun r : (List Bool × List Bool) × ℕ => List.range (r.2 + 1))
      (init := fun _ => false)
      (step := fun (r : (List Bool × List Bool) × ℕ) (acc : Bool) (j : ℕ) =>
        xor acc (r.1.1.getD j false && r.1.2.getD (r.2 - j) false))
      ComputableInPolyTime.id'
      (by fun_prop : ComputableInPolyTime (fun r : (List Bool × List Bool) × ℕ =>
        List.range (r.2 + 1)) encR (encList encUnary))
      (ComputableInPolyTime.const false) hstep
      (growth := fun _ => 0) (ComputableInPolyTime.const 0).polyBounded
      (fun _ _ _ => by simp [encBool_apply])
  have hlen : ComputableInPolyTime
      (fun q : List Bool × List Bool => List.range (q.1.length + q.2.length))
      encQ (encList encUnary) := by
    have hl1 := ComputableInPolyTime.length_bits.comp h1
    have hl2 := ComputableInPolyTime.length_bits.comp h2
    fun_prop
  exact (Turing.MultiTapeTM.bits_encList_polyTime encBool).2.comp
    (ComputableInPolyTime.mapWith hcoeff ComputableInPolyTime.id' hlen)

theorem computableInPolyTime_gf2FieldMul :
    ComputableInPolyTime (fun q : List Bool × List Bool × List Bool => gf2FieldMul q.1 q.2.1 q.2.2)
      (encPair encBits (encPair encBits encBits)) encBits := by
  have hp := ComputableInPolyTime.fst encBits (encPair encBits encBits)
  have hab := ComputableInPolyTime.snd encBits (encPair encBits encBits)
  exact computableInPolyTime_gf2Mod.comp (hp.prod (computableInPolyTime_gf2MulRaw.comp hab))

theorem computableInPolyTime_gf2One :
    ComputableInPolyTime gf2One encUnary encBits := by
  have hrep : ComputableInPolyTime (fun t => List.replicate (t - 1) false) encUnary encBits := by
    fun_prop
  exact ((Turing.MultiTapeTM.bits_encList_polyTime encBool).2.comp
    ((ComputableInPolyTime.cons encBool).comp
      ((ComputableInPolyTime.const true).prod
        ((Turing.MultiTapeTM.bits_encList_polyTime encBool).1.comp hrep)))).of_enc_eq fun t =>
    congrArg encBits (gf2One_eq t).symm

theorem computableInPolyTime_gf2FieldPow :
    ComputableInPolyTime
      (fun q : (List Bool × List Bool) × ℕ => gf2FieldPow q.1.1 q.1.2 q.2)
      (encPair (encPair encBits encBits) encNat) encBits := by
  let encP := encPair encBits encBits
  let encQ := encPair encP encNat
  have hq1 := ComputableInPolyTime.fst encP encNat
  have hq2 := ComputableInPolyTime.snd encP encNat
  have hp := (ComputableInPolyTime.fst encBits encBits).comp hq1
  have ha := (ComputableInPolyTime.snd encBits encBits).comp hq1
  have hbits : ComputableInPolyTime (fun q : (List Bool × List Bool) × ℕ => q.2.bits.reverse)
      encQ (encList encBool) :=
    (ComputableInPolyTime.listReverse encBool).comp
      ((Turing.MultiTapeTM.bits_encList_polyTime encBool).1.comp
        ((ComputableInPolyTime.of_eq (f := Nat.bits) (encIn := encNat) (encOut := encBits)
          fun _ => rfl).comp hq2))
  have hinit : ComputableInPolyTime
      (fun q : (List Bool × List Bool) × ℕ => gf2One q.1.1.length) encQ encBits :=
    computableInPolyTime_gf2One.comp (ComputableInPolyTime.length_bits.comp hp)
  let encS := encPair (encPair encP encBits) encBool
  have hs1 := ComputableInPolyTime.fst (encPair encP encBits) encBool
  have hs2 := ComputableInPolyTime.snd (encPair encP encBits) encBool
  have hpar := (ComputableInPolyTime.fst encP encBits).comp hs1
  have hacc := (ComputableInPolyTime.snd encP encBits).comp hs1
  have hp' := (ComputableInPolyTime.fst encBits encBits).comp hpar
  have ha' := (ComputableInPolyTime.snd encBits encBits).comp hpar
  have hsq := computableInPolyTime_gf2FieldMul.comp (hp'.prod (hacc.prod hacc))
  have hmul := computableInPolyTime_gf2FieldMul.comp (hp'.prod (hsq.prod ha'))
  have hstep : ComputableInPolyTime
      (fun s : ((List Bool × List Bool) × List Bool) × Bool =>
        let sq := gf2FieldMul s.1.1.1 s.1.2 s.1.2
        if s.2 then gf2FieldMul s.1.1.1 sq s.1.1.2 else sq)
      encS encBits := hs2.ite' hmul hsq
  have hfold := ComputableInPolyTime.foldlWith_of_bounded_growth
    (encA := encBool) (encL := encList encBool) (encB := encBits)
    (par := fun q : (List Bool × List Bool) × ℕ => q.1)
    (list := fun q => q.2.bits.reverse)
    (init := fun q => gf2One q.1.1.length)
    (step := fun p acc bit =>
      let sq := gf2FieldMul p.1 acc acc
      if bit then gf2FieldMul p.1 sq p.2 else sq)
    hq1 hbits hinit hstep (growth := fun q => q.1.1.length + 1)
    (by
      have hlen := ComputableInPolyTime.length_bits.comp hp
      exact (by fun_prop : ComputableInPolyTime
        (fun q : (List Bool × List Bool) × ℕ => q.1.1.length + 1) encQ encUnary).polyBounded)
    (fun q acc b => by
      have hlen : ∀ u v, (gf2FieldMul q.1.1 u v).length ≤ q.1.1.length + 1 := fun u v => by
        rw [gf2FieldMul_eq]
        cases h0 : q.1.1.length with
        | zero =>
          simp only [gf2Mod_eq]
          suffices ∀ (xs init : List Bool), init.length ≤ 1 →
              (xs.foldl (gf2ModStep q.1.1) init).length ≤ 1 from
            this (gf2MulRaw u v).reverse _ (by simp [h0])
          intro xs
          induction xs with
          | nil => intro init hi; exact hi
          | cons x xs ih =>
            intro init _
            apply ih
            simp only [gf2ModStep_eq]
            split_ifs
            · rw [length_gf2Add]; simp [h0]
            · simp [h0]
        | succ d => rw [length_gf2Mod (by omega), h0]; omega
      split_ifs
      · simp only [encBits_apply]
        have := hlen (gf2FieldMul q.1.1 acc acc) q.1.2; omega
      · simp only [encBits_apply]
        have := hlen acc acc; omega)
  exact hfold.of_enc_eq fun q => congrArg encBits (by rw [gf2FieldPow_eq])

theorem computableInPolyTime_bitsOfNat :
    ComputableInPolyTime (fun q : ℕ × ℕ => bitsOfNat q.1 q.2)
      (encPair encUnary encUnary) encBits := by
  let encQ := encPair encUnary encUnary
  have h1 := ComputableInPolyTime.fst encUnary encUnary
  have h2 := ComputableInPolyTime.snd encUnary encUnary
  have hbit : ComputableInPolyTime
      (fun r : ℕ × ℕ => r.1.testBit r.2) (encPair encUnary encUnary) encBool :=
    ComputableInPolyTime.binary_testBit
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.fst encUnary encUnary))
      (ComputableInPolyTime.snd encUnary encUnary)
  have hmap := ComputableInPolyTime.mapWith hbit h2
    (by fun_prop : ComputableInPolyTime (fun q : ℕ × ℕ => List.range q.1) encQ (encList encUnary))
  exact (Turing.MultiTapeTM.bits_encList_polyTime encBool).2.comp hmap

private lemma list_all_eq_foldl {α : Type*} (l : List α) (f : α → Bool) :
    l.all f = l.foldl (fun acc x => acc && f x) true := by
  suffices ∀ (init : Bool), (init && l.all f) = l.foldl (fun acc x => acc && f x) init from
    by simpa using this true
  induction l with
  | nil => intro init; simp
  | cons a l ih =>
    intro init
    simp only [List.all_cons, List.foldl_cons, ← ih, Bool.and_assoc]

theorem computableInPolyTime_listAll_range {γ : Type} {encIn : γ ↪ List Bool}
    {m : γ → ℕ} {f : γ × ℕ → Bool}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hf : ComputableInPolyTime f (encPair encIn encUnary) encBool) :
    ComputableInPolyTime (fun x => (List.range (m x)).all fun j => f (x, j)) encIn encBool := by
  have hstep : ComputableInPolyTime
      (fun s : (γ × Bool) × ℕ => s.1.2 && f (s.1.1, s.2))
      (encPair (encPair encIn encBool) encUnary) encBool := by
    have hs1 := ComputableInPolyTime.fst (encPair encIn encBool) encUnary
    have hs2 := ComputableInPolyTime.snd (encPair encIn encBool) encUnary
    have hpar := (ComputableInPolyTime.fst encIn encBool).comp hs1
    have hacc := (ComputableInPolyTime.snd encIn encBool).comp hs1
    exact ComputableInPolyTime.bool_and.comp (hacc.prod (hf.comp (hpar.prod hs2)))
  have hfold := ComputableInPolyTime.foldlWith_of_bounded_growth
    (encA := encUnary) (encL := encList encUnary) (encB := encBool)
    (par := id) (list := fun x => List.range (m x)) (init := fun _ => true)
    (step := fun x acc j => acc && f (x, j))
    ComputableInPolyTime.id'
    (by fun_prop : ComputableInPolyTime (fun x => List.range (m x)) encIn (encList encUnary))
    (ComputableInPolyTime.const true) hstep
    (growth := fun _ => 0) (ComputableInPolyTime.const 0).polyBounded
    (fun _ _ _ => by simp [encBool_apply])
  exact hfold.of_enc_eq fun x => congrArg encBool (list_all_eq_foldl (List.range (m x)) fun j =>
    f (x, j))

theorem computableInPolyTime_findFirst_range {γ : Type} {encIn : γ ↪ List Bool}
    {m : γ → ℕ} {f : γ × ℕ → Bool}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hf : ComputableInPolyTime f (encPair encIn encUnary) encBool) :
    ComputableInPolyTime (fun x => (List.range (m x)).find? fun j => f (x, j))
      encIn (encOption encUnary) :=
  ComputableInPolyTime.findWith hf ComputableInPolyTime.id'
    (by fun_prop : ComputableInPolyTime (fun x => List.range (m x)) encIn (encList encUnary))

theorem computableInPolyTime_llpyIrredBits :
    ComputableInPolyTime llpyIrredBits encUnary encBits := by
  have ht := computableInPolyTime_llpyT
  have hq := computableInPolyTime_llpyQ
  let encNI := encPair encUnary encUnary
  have hn := ComputableInPolyTime.fst encUnary encUnary
  have hidx := ComputableInPolyTime.snd encUnary encUnary
  have hpBits : ComputableInPolyTime (fun q : ℕ × ℕ => bitsOfNat (llpyT q.1) q.2)
      encNI encBits := computableInPolyTime_bitsOfNat.comp ((ht.comp hn).prod hidx)
  have hpFull : ComputableInPolyTime (fun q : ℕ × ℕ => bitsOfNat (llpyT q.1) q.2 ++ [true])
      encNI encBits := ComputableInPolyTime.bitsAppend hpBits (ComputableInPolyTime.const [true])
  have hinner : ComputableInPolyTime
      (fun r : (ℕ × ℕ) × ℕ =>
        (List.range (min (llpyQ r.1.1) (2 ^ (r.2 + 1)))).all fun k =>
          !(gf2Mod (bitsOfNat (r.2 + 1) k) (bitsOfNat (llpyT r.1.1) r.1.2 ++ [true]) ==
            List.replicate (r.2 + 1) false))
      (encPair encNI encUnary) encBool := by
    let encR := encPair encNI encUnary
    have hr1 := ComputableInPolyTime.fst encNI encUnary
    have hr2 := ComputableInPolyTime.snd encNI encUnary
    have hd : ComputableInPolyTime (fun r : (ℕ × ℕ) × ℕ => r.2 + 1) encR encUnary := by fun_prop
    have h2d : ComputableInPolyTime (fun r : (ℕ × ℕ) × ℕ => min (llpyQ r.1.1) (2 ^ (r.2 + 1)))
        encR encUnary :=
      ComputableInPolyTime.binary_min_unary'
        (hq.comp (hn.comp hr1)) (ComputableInPolyTime.binary_two_pow.comp hd)
    have hpred : ComputableInPolyTime
        (fun s : ((ℕ × ℕ) × ℕ) × ℕ =>
          !(gf2Mod (bitsOfNat (s.1.2 + 1) s.2)
              (bitsOfNat (llpyT s.1.1.1) s.1.1.2 ++ [true]) ==
            List.replicate (s.1.2 + 1) false))
        (encPair encR encUnary) encBool := by
      let encS := encPair encR encUnary
      have hs1 := ComputableInPolyTime.fst encR encUnary
      have hs2 := ComputableInPolyTime.snd encR encUnary
      have hds := hd.comp hs1
      have hrb := computableInPolyTime_bitsOfNat.comp (hds.prod hs2)
      have hmod := computableInPolyTime_gf2Mod.comp (hrb.prod (hpFull.comp (hr1.comp hs1)))
      have hrep : ComputableInPolyTime
          (fun s : ((ℕ × ℕ) × ℕ) × ℕ => List.replicate (s.1.2 + 1) false)
          encS encBits := by fun_prop
      exact (ComputableInPolyTime.bool_not.comp (hmod.beq hrep)).of_enc_eq fun _ => rfl
    exact (computableInPolyTime_listAll_range h2d hpred).of_enc_eq fun _ => rfl
  have houter : ComputableInPolyTime
      (fun q : ℕ × ℕ => gf2IsIrred (bitsOfNat (llpyT q.1) q.2)) encNI encBool := by
    have hall := computableInPolyTime_listAll_range
      (by
        have ht1 := ht.comp hn
        fun_prop : ComputableInPolyTime (fun q : ℕ × ℕ => llpyT q.1 / 2) encNI encUnary)
      hinner
    exact hall.of_enc_eq fun ⟨n, idx⟩ => by
      congr 1
      have ht8 := eight_le_llpyT n
      simp only [gf2IsIrred_eq, length_bitsOfNat, show 1 ≤ llpyT n by omega, decide_true,
        Bool.true_and]
      rw [Bool.eq_iff_iff]
      simp only [List.all_eq_true, List.mem_range]
      refine forall_congr' fun d0 => imp_congr_right fun hd0 => ?_
      have hle : 2 ^ (d0 + 1) ≤ llpyQ n :=
        Nat.pow_le_pow_right (by omega) (by omega : d0 + 1 ≤ llpyT n)
      rw [Nat.min_eq_right hle]
  have hfind := computableInPolyTime_findFirst_range hq houter
  have helim := ComputableInPolyTime.optionElimWithInput
    (body := fun n idx => bitsOfNat (llpyT n) idx) hfind
    (by simp only [gf2Zero_eq]; fun_prop :
      ComputableInPolyTime (fun n => gf2Zero (llpyT n)) encUnary encBits)
    hpBits
  exact helim.of_enc_eq fun n => by
    simp only [llpyIrredBits_eq]
    cases (List.range (llpyQ n)).find? _ <;> rfl

private def gf2PrimStep (q : (List Bool × List Bool) × ℕ) (st : Bool × List Bool) (_ : ℕ) :
    Bool × List Bool :=
  (st.1 && !(st.2 == gf2One q.1.1.length), gf2FieldMul q.1.1 st.2 q.1.2)

private lemma gf2FieldMul_length_le (p u v : List Bool) :
    (gf2FieldMul p u v).length ≤ p.length + 1 := by
  rw [gf2FieldMul_eq]
  cases h0 : p.length with
  | zero =>
    simp only [gf2Mod_eq]
    suffices ∀ (xs init : List Bool), init.length ≤ 1 →
        (xs.foldl (gf2ModStep p) init).length ≤ 1 from
      this (gf2MulRaw u v).reverse _ (by simp [h0])
    intro xs
    induction xs with
    | nil => intro init hi; exact hi
    | cons x xs ih =>
      intro init _
      apply ih
      simp only [gf2ModStep_eq]
      split_ifs
      · rw [length_gf2Add]; simp [h0]
      · simp [h0]
  | succ d => rw [length_gf2Mod (by omega), h0]; omega

theorem computableInPolyTime_gf2IsPrimitive :
    ComputableInPolyTime
      (fun q : (List Bool × List Bool) × ℕ => gf2IsPrimitive q.1.1 q.1.2 q.2)
      (encPair (encPair encBits encBits) encUnary) encBool := by
  let encP := encPair encBits encBits
  let encQ := encPair encP encUnary
  have hq1 := ComputableInPolyTime.fst encP encUnary
  have hq2 := ComputableInPolyTime.snd encP encUnary
  have hp := (ComputableInPolyTime.fst encBits encBits).comp hq1
  have ha := (ComputableInPolyTime.snd encBits encBits).comp hq1
  have ht : ComputableInPolyTime (fun q : (List Bool × List Bool) × ℕ => q.1.1.length)
      encQ encUnary := ComputableInPolyTime.length_bits.comp hp
  have hz : ComputableInPolyTime (fun q : (List Bool × List Bool) × ℕ => gf2Zero q.1.1.length)
      encQ encBits :=
    (by simp only [gf2Zero_eq]; fun_prop :
      ComputableInPolyTime (fun t => gf2Zero t) encUnary encBits).comp ht
  have hone : ComputableInPolyTime (fun q : (List Bool × List Bool) × ℕ => gf2One q.1.1.length)
      encQ encBits := computableInPolyTime_gf2One.comp ht
  let encSt := encPair encBool encBits
  let encS := encPair (encPair encQ encSt) encUnary
  have hs1 := ComputableInPolyTime.fst (encPair encQ encSt) encUnary
  have hpar := (ComputableInPolyTime.fst encQ encSt).comp hs1
  have hst := (ComputableInPolyTime.snd encQ encSt).comp hs1
  have hok := (ComputableInPolyTime.fst encBool encBits).comp hst
  have hcur := (ComputableInPolyTime.snd encBool encBits).comp hst
  have hstep : ComputableInPolyTime
      (fun s : (((List Bool × List Bool) × ℕ) × (Bool × List Bool)) × ℕ =>
        gf2PrimStep s.1.1 s.1.2 s.2)
      encS encSt := by
    have hpS := hp.comp hpar
    have haS := ha.comp hpar
    have honeS := hone.comp hpar
    have hneq := ComputableInPolyTime.bool_not.comp (hcur.beq honeS)
    have hok' := ComputableInPolyTime.bool_and.comp (hok.prod hneq)
    have hmul := computableInPolyTime_gf2FieldMul.comp (hpS.prod (hcur.prod haS))
    exact (hok'.prod hmul).of_enc_eq fun s => by
      simp only [Function.comp_def, gf2PrimStep, encSt]
  have hrange_list : ComputableInPolyTime
      (fun q : (List Bool × List Bool) × ℕ => List.range (q.2 - 2)) encQ (encList encUnary) :=
    ComputableInPolyTime.range.comp
      ((ComputableInPolyTime.unary_sub.comp
        (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 2))).comp hq2)
  have hgrowth : ComputableInPolyTime
      (fun q : (List Bool × List Bool) × ℕ => 2 * q.1.1.length + 10) encQ encUnary :=
    (by fun_prop : ComputableInPolyTime (fun m : ℕ => 2 * m + 10) encUnary encUnary).comp ht
  have hfold : ComputableInPolyTime
      (fun q : (List Bool × List Bool) × ℕ =>
        (List.range (q.2 - 2)).foldl (gf2PrimStep q) (true, q.1.2))
      encQ encSt :=
    ComputableInPolyTime.foldlWith_of_bounded_growth
      (encIn := encQ) (encP := encQ) (encA := encUnary) (encL := encList encUnary) (encB := encSt)
      (par := id) (list := fun q => List.range (q.2 - 2))
      (init := fun q => (true, q.1.2))
      (step := gf2PrimStep)
      ComputableInPolyTime.id'
      hrange_list
      ((ComputableInPolyTime.const true).prod ha) hstep
      (growth := fun q => 2 * q.1.1.length + 10)
      hgrowth.polyBounded
      (fun q st _ _ => by
        simp only [gf2PrimStep, encSt, id_eq, length_encPair, encBool_apply, encBits_apply,
          List.length_singleton]
        have hlen := gf2FieldMul_length_le q.1.1 st.2 q.1.2
        omega)
  have h1 := ComputableInPolyTime.bool_not.comp (ha.beq hz)
  have h2 := (ComputableInPolyTime.fst encBool encBits).comp hfold
  exact (ComputableInPolyTime.bool_and.comp (h1.prod h2)).of_enc_eq fun q => by
    congr 1

theorem computableInPolyTime_llpyGenBits :
    ComputableInPolyTime llpyGenBits encUnary encBits := by
  have ht := computableInPolyTime_llpyT
  have hq := computableInPolyTime_llpyQ
  have hp := computableInPolyTime_llpyIrredBits
  let encNI := encPair encUnary encUnary
  have hn := ComputableInPolyTime.fst encUnary encUnary
  have hidx := ComputableInPolyTime.snd encUnary encUnary
  have hpBits : ComputableInPolyTime (fun q : ℕ × ℕ => bitsOfNat (llpyT q.1) q.2)
      encNI encBits :=
    computableInPolyTime_bitsOfNat.comp ((ht.comp hn).prod hidx)
  have hpred : ComputableInPolyTime
      (fun q : ℕ × ℕ => gf2IsPrimitive (llpyIrredBits q.1) (bitsOfNat (llpyT q.1) q.2) (llpyQ q.1))
      encNI encBool :=
    (computableInPolyTime_gf2IsPrimitive.comp
      (((hp.comp hn).prod hpBits).prod (hq.comp hn))).of_enc_eq fun _ => congrArg encBool rfl
  have hfind := computableInPolyTime_findFirst_range hq hpred
  have helim := ComputableInPolyTime.optionElimWithInput
    (body := fun n idx => bitsOfNat (llpyT n) idx) hfind
    (computableInPolyTime_gf2One.comp ht) hpBits
  exact helim.of_enc_eq fun n => congrArg encBits (by
    simp only [llpyGenBits_eq, Function.comp_def]
    cases (List.range (llpyQ n)).find? _ <;> rfl)

theorem computableInPolyTime_gf2Monomial :
    ComputableInPolyTime (fun q : ℕ × ℕ => gf2Monomial q.1 q.2)
      (encPair encUnary encUnary) encBits := by
  let encQ := encPair encUnary encUnary
  have h1 := ComputableInPolyTime.fst encUnary encUnary
  have h2 := ComputableInPolyTime.snd encUnary encUnary
  have hstep : ComputableInPolyTime (fun r : ℕ × ℕ => decide (r.2 = r.1))
      (encPair encUnary encUnary) encBool := by fun_prop
  have hmap := ComputableInPolyTime.mapWith hstep h2
    (by fun_prop : ComputableInPolyTime (fun q : ℕ × ℕ => List.range q.1) encQ (encList encUnary))
  exact (Turing.MultiTapeTM.bits_encList_polyTime encBool).2.comp hmap

private def gf2TraceStep (q : List Bool × List Bool) (acc : Bool) (r : ℕ) : Bool :=
  xor acc ((gf2FieldMul q.1 q.2 (gf2Monomial q.1.length r)).getD r false)

theorem computableInPolyTime_gf2TraceBit :
    ComputableInPolyTime (fun q : List Bool × List Bool => gf2TraceBit q.1 q.2)
      (encPair encBits encBits) encBool := by
  let encQ := encPair encBits encBits
  have hp := ComputableInPolyTime.fst encBits encBits
  have hz := ComputableInPolyTime.snd encBits encBits
  have ht : ComputableInPolyTime (fun q : List Bool × List Bool => q.1.length) encQ encUnary :=
    ComputableInPolyTime.length_bits.comp hp
  let encS := encPair (encPair encQ encBool) encUnary
  have hs1 := ComputableInPolyTime.fst (encPair encQ encBool) encUnary
  have hs2 := ComputableInPolyTime.snd (encPair encQ encBool) encUnary
  have hpar := (ComputableInPolyTime.fst encQ encBool).comp hs1
  have hacc := (ComputableInPolyTime.snd encQ encBool).comp hs1
  have hstep : ComputableInPolyTime
      (fun s : ((List Bool × List Bool) × Bool) × ℕ => gf2TraceStep s.1.1 s.1.2 s.2)
      encS encBool := by
    have hpS := hp.comp hpar
    have hzS := hz.comp hpar
    have htS := ht.comp hpar
    have hmon := computableInPolyTime_gf2Monomial.comp (htS.prod hs2)
    have hmul := computableInPolyTime_gf2FieldMul.comp (hpS.prod (hzS.prod hmon))
    have hget := ComputableInPolyTime.bitsGetDWithInput hmul hs2 false
    exact (ComputableInPolyTime.bool_xor.comp (hacc.prod hget)).of_enc_eq fun s => by
      simp only [Function.comp_def, gf2TraceStep]
  have hrange_list : ComputableInPolyTime
      (fun q : List Bool × List Bool => List.range q.1.length) encQ (encList encUnary) :=
    ComputableInPolyTime.range.comp ht
  have hfold : ComputableInPolyTime
      (fun q : List Bool × List Bool => (List.range q.1.length).foldl (gf2TraceStep q) false)
      encQ encBool :=
    ComputableInPolyTime.foldlWith_of_bounded_growth
      (encIn := encQ) (encP := encQ) (encA := encUnary) (encL := encList encUnary) (encB := encBool)
      (par := id) (list := fun q => List.range q.1.length) (init := fun _ => false)
      (step := gf2TraceStep)
      ComputableInPolyTime.id'
      hrange_list
      (ComputableInPolyTime.const false) hstep
      (growth := fun _ => 0) (ComputableInPolyTime.const 0).polyBounded
      (fun _ _ _ _ => by simp [encBool_apply])
  exact hfold.of_enc_eq fun _ => by congr 1

theorem computableInPolyTime_gf2PowerToDualBits :
    ComputableInPolyTime (fun q : List Bool × List Bool => gf2PowerToDualBits q.1 q.2)
      (encPair encBits encBits) encBits := by
  let encQ := encPair encBits encBits
  have hp := ComputableInPolyTime.fst encBits encBits
  have hy := ComputableInPolyTime.snd encBits encBits
  have ht : ComputableInPolyTime (fun q : List Bool × List Bool => q.1.length) encQ encUnary :=
    ComputableInPolyTime.length_bits.comp hp
  let encR := encPair encQ encUnary
  have hr1 := ComputableInPolyTime.fst encQ encUnary
  have hr2 := ComputableInPolyTime.snd encQ encUnary
  have hmon := computableInPolyTime_gf2Monomial.comp ((ht.comp hr1).prod hr2)
  have hmul := computableInPolyTime_gf2FieldMul.comp
    ((hp.comp hr1).prod ((hy.comp hr1).prod hmon))
  have htr := (computableInPolyTime_gf2TraceBit.comp ((hp.comp hr1).prod hmul)).of_enc_eq
    fun _ => congrArg encBool rfl
  have hrange_list : ComputableInPolyTime
      (fun q : List Bool × List Bool => List.range q.1.length) encQ (encList encUnary) :=
    ComputableInPolyTime.range.comp ht
  have hmap := ComputableInPolyTime.mapWith htr ComputableInPolyTime.id' hrange_list
  exact ((Turing.MultiTapeTM.bits_encList_polyTime encBool).2.comp hmap).of_enc_eq fun q =>
    congrArg encBits (by rw [gf2PowerToDualBits_eq]; rfl)

end LLPY

end Papers.arxiv_2504_19470
