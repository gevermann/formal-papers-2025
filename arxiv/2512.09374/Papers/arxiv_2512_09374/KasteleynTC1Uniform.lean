module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09374.KasteleynTC1
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Tactic.Linarith

/-!
# Logspace Uniformity of `kasteleynOriBlock`

Constructs `kasteleynOriUniformBlock : UniformBlockSpec encNat kasWidth`, establishing that the
`O(log Ecap)`-depth deterministic BFS Kasteleyn-orientation circuit `kasteleynOriBlock` is
logspace-uniform.

## Main definitions

* `Papers.arxiv_2512_09374.kasteleynOriUniformBlock`: logspace-uniform `UniformBlockSpec`.

## Main results

* `Papers.arxiv_2512_09374.kasteleynOriUniformBlock_block`: exact block equality.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpace
  Cslib.Complexity

section KasUniform

theorem kasL_inO_encNat : kasL ≼ (fun Ecap => (encNat Ecap).length) := by
  refine ⟨5, fun Ecap => ?_⟩
  have h1 := nat_log2_le_of_le_pow_size (2 * Ecap + 1)
  have h2 : (encNat (2 * Ecap + 1)).length ≤ (encNat Ecap).length + 2 := by
    rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
    have hlt : 2 * Ecap + 1 < 2 ^ (Ecap.size + 2) := by
      have := Nat.lt_size_self Ecap
      have hpow : 1 ≤ 2 ^ Ecap.size := Nat.one_le_two_pow
      rw [pow_add]; nlinarith
    exact Nat.size_le.mpr hlt
  dsimp only [kasL_eq, kasD_eq]; omega

private theorem kas_hE_inSpace :
    ComputableInSpace (fun Ecap : ℕ => Ecap) encNat encNat (fun Ecap => (encNat Ecap).length) :=
  ComputableInSpace.budget_id ⟨1, fun _ => by simp⟩

theorem kas_hD_inSpace :
    ComputableInSpace kasD encNat encNat (fun Ecap => (encNat Ecap).length) :=
  budget_natMul (budget_const (encB := encNat) 2) kas_hE_inSpace

theorem kas_hL_inSpace :
    ComputableInSpace kasL encNat encNat (fun Ecap => (encNat Ecap).length) :=
  budget_natSucc (budget_natLog2 (budget_natSucc kas_hD_inSpace))

theorem kas_h2L_inSpace :
    ComputableInSpace (fun Ecap => 2 ^ kasL Ecap) encNat encNat
      (fun Ecap => (encNat Ecap).length) :=
  budget_twoPow kas_hL_inSpace kasL_inO_encNat

theorem kas_hWimm_inSpace :
    ComputableInSpace kasWimm encNat encNat (fun Ecap => (encNat Ecap).length) :=
  budget_natSucc (budget_natMul kas_h2L_inSpace (budget_natPow (budget_natSucc kas_hD_inSpace) 3))

theorem kas_hWtot_inSpace :
    ComputableInSpace kasWidth encNat encNat (fun Ecap => (encNat Ecap).length) :=
  budget_natAdd kas_hWimm_inSpace (budget_natMul (budget_natSucc kas_hD_inSpace) kas_hWimm_inSpace)

theorem kas_hOffPres_inSpace :
    ComputableInSpace kasOffPres encNat encNat (fun Ecap => (encNat Ecap).length) :=
  budget_natMul kas_hD_inSpace kas_hD_inSpace

theorem kas_hOffEven_inSpace :
    ComputableInSpace kasOffEven encNat encNat (fun Ecap => (encNat Ecap).length) :=
  budget_natAdd kas_hOffPres_inSpace kas_hE_inSpace

theorem kas_hOffPE_inSpace :
    ComputableInSpace kasOffPE encNat encNat (fun Ecap => (encNat Ecap).length) :=
  budget_natAdd kas_hOffEven_inSpace kas_hD_inSpace

theorem kas_hCarryEnd_inSpace :
    ComputableInSpace kasCarryEnd encNat encNat (fun Ecap => (encNat Ecap).length) :=
  budget_natAdd kas_hOffPE_inSpace (budget_natMul kas_hD_inSpace kas_hE_inSpace)

-- Projections for `ℕ × ℕ × ℕ` (`WW`) and `ℕ × ℕ` (`Th`/`Neg`).
private theorem kas_wwE : ComputableInSpace (fun x : ℕ × ℕ × ℕ => x.1)
    (encPair encNat (encPair encNat encNat)) encNat
    (fun x => (encPair encNat (encPair encNat encNat) x).length) :=
  ComputableInSpace.fst encNat (encPair encNat encNat)

theorem kas_wwDst : ComputableInSpace (fun x : ℕ × ℕ × ℕ => x.2.1)
    (encPair encNat (encPair encNat encNat)) encNat
    (fun x => (encPair encNat (encPair encNat encNat) x).length) :=
  budget_comp_linear (ComputableInSpace.fst encNat encNat)
    (ComputableInSpace.snd encNat (encPair encNat encNat))

theorem kas_wwSrc : ComputableInSpace (fun x : ℕ × ℕ × ℕ => x.2.2)
    (encPair encNat (encPair encNat encNat)) encNat
    (fun x => (encPair encNat (encPair encNat encNat) x).length) :=
  budget_comp_linear (ComputableInSpace.snd encNat encNat)
    (ComputableInSpace.snd encNat (encPair encNat encNat))

private theorem kas_thE : ComputableInSpace (fun x : ℕ × ℕ => x.1)
    (encPair encNat encNat) encNat (fun x => (encPair encNat encNat x).length) :=
  ComputableInSpace.fst encNat encNat

private theorem kas_thDst : ComputableInSpace (fun x : ℕ × ℕ => x.2)
    (encPair encNat encNat) encNat (fun x => (encPair encNat encNat x).length) :=
  ComputableInSpace.snd encNat encNat

private theorem budget_revDartIdx {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} {d : α → ℕ}
    (hd : ComputableInSpace d encIn encNat Bs) :
    ComputableInSpace (fun x => revDartIdx (d x)) encIn encNat Bs :=
  budget_natAdd
    (budget_natMul (budget_const (encB := encNat) 2)
      (budget_natDiv hd (budget_const (encB := encNat) 2)))
    (budget_natSub (budget_const (encB := encNat) 1)
      (budget_natMod hd (budget_const (encB := encNat) 2)))

/-! #### Shared Parallel Boolean IMM Uniform Block (`kasImmUniform`) -/

/-- Uniform `TC^1` block specification for inner Kasteleyn iterated matrix product. -/
@[expose] def kasImmInnerUniform :
    UniformBlockSpec (encPair encNat encNat) (fun q => kasWimm q.1) :=
  UniformBlockSpec.boolImm (encB := encPair encNat encNat)
    (fun q : ℕ × ℕ => kasD q.1) (fun q => kasL q.1)
    (budget_comp_linear kas_hD_inSpace (ComputableInSpace.fst encNat encNat))
    (budget_comp_linear kas_hL_inSpace (ComputableInSpace.fst encNat encNat))
    (by
      obtain ⟨c, hc⟩ := kasL_inO_encNat
      exact ⟨c, fun q => (hc q.1).trans (by simp only [length_encPair]; nlinarith)⟩)

/-- Uniform `TC^1` block specification for Kasteleyn iterated matrix product. -/
@[expose] def kasImmUniform : UniformBlockSpec encNat kasWidth :=
  (UniformBlockSpec.parRep (encB := encNat) (fun Ecap : ℕ => kasD Ecap + 1)
    kasWimm (fun Ecap => kasL Ecap * 2) (fun Ecap => kasD Ecap + 2)
    kasImmInnerUniform (fun _ _ => rfl)
    (fun _ _ => by
      dsimp only [kasImmInnerUniform, UniformBlockSpec.boolImm_block, boolImmBlock_eq,
        LayeredBlock.iter_fanInBound, boolStepBlock_fanInBound]; omega)
    (budget_natSucc kas_hD_inSpace) kas_hWimm_inSpace
    (budget_natMul kas_hL_inSpace (budget_const (encB := encNat) 2))
    (budget_natAdd kas_hD_inSpace (budget_const (encB := encNat) 2))).shift
    kasWimm kas_hWimm_inSpace

/-! #### Individual Stage Uniform Blocks -/

/-- Kasteleyn stage `S1` uniform `TC^1` block specification. -/
@[expose] def kasS1Uniform : UniformBlockSpec encNat kasWidth :=
  UniformBlockSpec.routeLayer (encB := encNat) kasWidth kasS1Src kasS1Const kas_hWtot_inSpace
    (by
      have hE := kas_thE; have hdst := kas_thDst
      have hD := budget_comp_linear kas_hD_inSpace hE
      have h2L := budget_comp_linear kas_h2L_inSpace hE
      have hW := budget_comp_linear kas_hWimm_inSpace hE
      have hoP := budget_comp_linear kas_hOffPres_inSpace hE
      have hoE := budget_comp_linear kas_hOffEven_inSpace hE
      have hnone : ComputableInSpace (fun _ : ℕ × ℕ => (none : Option ℕ))
          (encPair encNat encNat) (encOption encNat) (fun p => (encPair encNat encNat p).length) :=
        budget_const (encB := encOption encNat) (none : Option ℕ)
      have hw := budget_natSub hdst hW
      have hd' := budget_natMod hw hD; have hr1 := budget_natDiv hw hD
      have hd := budget_natMod hr1 hD; have hq := budget_natDiv hr1 hD
      have hbr := budget_ite
        (budget_boolAnd (budget_natLt hq hD) (budget_boolNot (budget_natEq hd hd')))
        (budget_optionSome (budget_natAdd (budget_natMul hd hD) hd')) hnone
      have hfull := budget_ite (budget_natIsZero hE) hnone
        (budget_ite (budget_boolAnd (budget_natLe hoP hdst) (budget_natLt hdst hoE))
          (budget_optionSome hdst)
          (budget_ite (budget_boolAnd (budget_natLe hW hdst)
              (budget_natLt hdst (budget_natAdd hW (budget_natMul (budget_natMul h2L hD) hD))))
            hbr hnone))
      refine hfull.of_enc_eq fun x => congrArg (encOption encNat) ?_
      dsimp only [kasS1Src_eq]
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not])
    (by
      have hE := kas_thE; have hdst := kas_thDst
      have hD := budget_comp_linear kas_hD_inSpace hE
      have h2L := budget_comp_linear kas_h2L_inSpace hE
      have hW := budget_comp_linear kas_hWimm_inSpace hE
      have hw := budget_natSub hdst hW
      have hfull := budget_ite (budget_natIsZero hE) (budget_const (encB := encBool) false)
        (budget_ite (budget_boolAnd (budget_natLe hW hdst)
            (budget_natLt hdst (budget_natAdd hW (budget_natMul (budget_natMul h2L hD) hD))))
          (budget_natEq (budget_natMod (budget_natDiv hw hD) hD) (budget_natMod hw hD))
          (budget_const (encB := encBool) false))
      refine hfull.of_enc_eq fun x => congrArg encBool ?_
      dsimp only [kasS1Const_eq]
      simp only [Bool.and_eq_true, decide_eq_true_eq])

/-- Kasteleyn stage `S3a` uniform `TC^1` block specification. -/
@[expose] def kasS3aUniform : UniformBlockSpec encNat kasWidth :=
  UniformBlockSpec.oneLayer (encB := encNat) kasWidth kasS3aWW (fun _ _ => 1) kasS3aNeg
    (fun Ecap => kasD Ecap + 1) kasS3a_fanIn kas_hWtot_inSpace (budget_natSucc kas_hD_inSpace)
    (by
      have hE := kas_wwE; have hdst := kas_wwDst; have hsrc := kas_wwSrc
      have hD := budget_comp_linear kas_hD_inSpace hE
      have hW := budget_comp_linear kas_hWimm_inSpace hE
      have hoP := budget_comp_linear kas_hOffPres_inSpace hE
      have hoE := budget_comp_linear kas_hOffEven_inSpace hE
      have hD2 := budget_natMul hD hD
      have hrel := budget_natSub hdst (budget_natAdd hW hD2)
      have hd := budget_natDiv hrel hD; have hf := budget_natMod hrel hD
      have hbase := budget_natAdd hW (budget_natMul hd hD)
      have hc1 := budget_boolOr
        (budget_boolAnd (budget_natLe hoP hdst) (budget_natLt hdst hoE))
        (budget_boolAnd (budget_natLe hW hdst) (budget_natLt hdst (budget_natAdd hW hD2)))
      have hc2 := budget_boolAnd (budget_natLe (budget_natAdd hW hD2) hdst)
        (budget_natLt hdst (budget_natAdd hW (budget_natMul (budget_const (encB := encNat) 2) hD2)))
      have hfull := budget_ite (budget_natIsZero hE) (budget_const (encB := encNat) 0)
        (budget_ite hc1
          (budget_ite (budget_natEq hsrc hdst) (budget_const (encB := encNat) 1)
            (budget_const (encB := encNat) 0))
          (budget_ite hc2
            (budget_ite (budget_boolAnd (budget_natLe hbase hsrc)
                (budget_natLt hsrc (budget_natAdd hbase hf)))
              (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0))
            (budget_const (encB := encNat) 0)))
      refine hfull.of_enc_eq fun x => congrArg encNat ?_
      dsimp only [kasS3aWW_eq]; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq])
    (budget_const (encB := encNat) 1)
    (by
      have hE := kas_thE; have hdst := kas_thDst
      have hD := budget_comp_linear kas_hD_inSpace hE
      have hW := budget_comp_linear kas_hWimm_inSpace hE
      have hD2 := budget_natMul hD hD
      have hfull := budget_ite (budget_natIsZero hE) (budget_const (encB := encBool) false)
        (budget_boolAnd (budget_natLe (budget_natAdd hW hD2) hdst)
          (budget_natLt hdst (budget_natAdd hW (budget_natMul (budget_const (encB :=
            encNat) 2) hD2))))
      refine hfull.of_enc_eq fun x => congrArg encBool ?_
      dsimp only [kasS3aNeg_eq]; by_cases h0 : x.1 = 0 <;> simp [h0])

/-- Kasteleyn stage `S3b` uniform `TC^1` block specification. -/
@[expose] def kasS3bUniform : UniformBlockSpec encNat kasWidth :=
  UniformBlockSpec.oneLayer (encB := encNat) kasWidth kasS3bWW kasS3bTh (fun _ _ => false)
    (fun _ => 3) kasS3b_fanIn kas_hWtot_inSpace (budget_const (encB := encNat) 3)
    (by
      have hE := kas_wwE; have hdst := kas_wwDst; have hsrc := kas_wwSrc
      have hD := budget_comp_linear kas_hD_inSpace hE
      have hW := budget_comp_linear kas_hWimm_inSpace hE
      have hoP := budget_comp_linear kas_hOffPres_inSpace hE
      have hoE := budget_comp_linear kas_hOffEven_inSpace hE
      have hD2 := budget_natMul hD hD
      have hd := budget_natDiv hdst hD; have hf := budget_natMod hdst hD
      have hsum := budget_natAdd
        (budget_natAdd
          (budget_ite (budget_natEq hsrc (budget_natAdd hoP
              (budget_natDiv hd (budget_const (encB := encNat) 2))))
            (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0))
          (budget_ite (budget_natEq hsrc
            (budget_natAdd (budget_natAdd hW (budget_natMul hd hD)) hf))
            (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0)))
        (budget_ite (budget_natEq hsrc (budget_natAdd (budget_natAdd (budget_natAdd hW hD2)
            (budget_natMul hd hD)) hf))
          (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0))
      have hfull := budget_ite (budget_natIsZero hE) (budget_const (encB := encNat) 0)
        (budget_ite (budget_natLt hdst hD2) hsum
          (budget_ite (budget_boolAnd (budget_natLe hoP hdst) (budget_natLt hdst hoE))
            (budget_ite (budget_natEq hsrc hdst) (budget_const (encB := encNat) 1)
              (budget_const (encB := encNat) 0))
            (budget_const (encB := encNat) 0)))
      refine hfull.of_enc_eq fun x => congrArg encNat ?_
      dsimp only [kasS3bWW_eq]; simp only [Bool.and_eq_true, decide_eq_true_eq])
    (by
      have hE := kas_thE; have hdst := kas_thDst
      have hD := budget_comp_linear kas_hD_inSpace hE
      have hfull := budget_ite (budget_natIsZero hE) (budget_const (encB := encNat) 1)
        (budget_ite (budget_natLt hdst (budget_natMul hD hD))
          (budget_const (encB := encNat) 3) (budget_const (encB := encNat) 1))
      refine hfull.of_enc_eq fun x => congrArg encNat ?_
      dsimp only [kasS3bTh_eq]; simp only [decide_eq_true_eq])
    (budget_const (encB := encBool) false)

/-- Kasteleyn stage `S4a` uniform `TC^1` block specification. -/
@[expose] def kasS4aUniform : UniformBlockSpec encNat kasWidth :=
  UniformBlockSpec.oneLayer (encB := encNat) kasWidth kasS4aWW kasS4aTh kasS4aNeg
    (fun Ecap => kasD Ecap + 2) kasS4a_fanIn kas_hWtot_inSpace
    (budget_natAdd kas_hD_inSpace (budget_const (encB := encNat) 2))
    (by
      have hE := kas_wwE; have hdst := kas_wwDst; have hsrc := kas_wwSrc
      have hD := budget_comp_linear kas_hD_inSpace hE; have hD1 := budget_natSucc hD
      have hW := budget_comp_linear kas_hWimm_inSpace hE
      have hoE := budget_comp_linear kas_hOffEven_inSpace hE
      have hD2 := budget_natMul hD hD; have hD3 := budget_natMul hD2 hD
      have hoC := budget_natAdd hW hD
      have hoB := budget_natAdd hoC
        (budget_natMul (budget_natMul hD hD1) (budget_const (encB := encNat) 2))
      have hf1 := budget_natSub hdst hW
      have hf2 := budget_natDiv (budget_natDiv (budget_natSub hdst hoC)
        (budget_const (encB := encNat) 2)) hD1
      have hrelB := budget_natSub hdst hoB
      have hgB := budget_natMod hrelB hD; have hfB := budget_natMod (budget_natDiv hrelB hD) hD
      have hdB := budget_natDiv (budget_natDiv hrelB hD) hD
      have hbrB := budget_natAdd
        (budget_ite (budget_natEq hsrc (budget_natAdd (budget_natMul hdB hD) hfB))
          (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0))
        (budget_ite (budget_natEq hsrc
          (budget_natAdd (budget_natMul (budget_revDartIdx hdB) hD) hgB))
          (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0))
      have hfull := budget_ite (budget_natIsZero hE) (budget_const (encB := encNat) 0)
        (budget_ite (budget_natLt hdst hoE)
          (budget_ite (budget_natEq hsrc hdst) (budget_const (encB := encNat) 1)
            (budget_const (encB := encNat) 0))
          (budget_ite (budget_boolAnd (budget_natLe hW hdst) (budget_natLt hdst hoC))
            (budget_ite (budget_boolAnd (budget_natLt hsrc hD2)
              (budget_natEq (budget_natMod hsrc hD) hf1))
              (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0))
            (budget_ite (budget_boolAnd (budget_natLe hoC hdst) (budget_natLt hdst hoB))
              (budget_ite (budget_boolAnd (budget_natLt hsrc hD2)
                  (budget_boolAnd (budget_natEq (budget_natMod hsrc hD) hf2)
                    (budget_natEq (budget_natMod (budget_natDiv hsrc hD)
                      (budget_const (encB := encNat) 2)) (budget_const (encB := encNat) 1))))
                (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0))
              (budget_ite (budget_boolAnd (budget_natLe hoB hdst)
                  (budget_natLt hdst (budget_natAdd hoB hD3)))
                hbrB (budget_const (encB := encNat) 0)))))
      refine hfull.of_enc_eq fun x => congrArg encNat ?_
      simp only [kasS4aWW_eq, kasS4aOffCnt_eq, kasS4aOffBr_eq, Bool.and_eq_true, decide_eq_true_eq]
      congr)
    (by
      have hE := kas_thE; have hdst := kas_thDst
      have hD := budget_comp_linear kas_hD_inSpace hE; have hD1 := budget_natSucc hD
      have hW := budget_comp_linear kas_hWimm_inSpace hE
      have hD3 := budget_natMul (budget_natMul hD hD) hD
      have hoC := budget_natAdd hW hD
      have hoB := budget_natAdd hoC
        (budget_natMul (budget_natMul hD hD1) (budget_const (encB := encNat) 2))
      have hrel := budget_natSub hdst hoC
      have hside := budget_natMod hrel (budget_const (encB := encNat) 2)
      have hc := budget_natMod (budget_natDiv hrel (budget_const (encB := encNat) 2)) hD1
      have hfull := budget_ite (budget_natIsZero hE) (budget_const (encB := encNat) 1)
        (budget_ite (budget_boolAnd (budget_natLe hoC hdst) (budget_natLt hdst hoB))
          (budget_ite (budget_natIsZero hside) hc (budget_natSucc hc))
          (budget_ite (budget_boolAnd (budget_natLe hoB hdst)
              (budget_natLt hdst (budget_natAdd hoB hD3)))
            (budget_const (encB := encNat) 2) (budget_const (encB := encNat) 1)))
      refine hfull.of_enc_eq fun x => congrArg encNat ?_
      simp only [kasS4aTh_eq, kasS4aOffCnt_eq, kasS4aOffBr_eq, Bool.and_eq_true, decide_eq_true_eq]
      congr)
    (by
      have hE := kas_thE; have hdst := kas_thDst
      have hD := budget_comp_linear kas_hD_inSpace hE; have hD1 := budget_natSucc hD
      have hW := budget_comp_linear kas_hWimm_inSpace hE
      have hoC := budget_natAdd hW hD
      have hoB := budget_natAdd hoC
        (budget_natMul (budget_natMul hD hD1) (budget_const (encB := encNat) 2))
      have hfull := budget_ite (budget_natIsZero hE) (budget_const (encB := encBool) false)
        (budget_ite (budget_boolAnd (budget_natLe hoC hdst) (budget_natLt hdst hoB))
          (budget_natEq (budget_natMod (budget_natSub hdst hoC) (budget_const (encB := encNat) 2))
            (budget_const (encB := encNat) 1))
          (budget_const (encB := encBool) false))
      refine hfull.of_enc_eq fun x => congrArg encBool ?_
      simp only [kasS4aNeg_eq, kasS4aOffCnt_eq, kasS4aOffBr_eq, Bool.and_eq_true,
        decide_eq_true_eq]; congr)

/-- Kasteleyn stage `S4b` uniform `TC^1` block specification. -/
@[expose] def kasS4bUniform : UniformBlockSpec encNat kasWidth :=
  UniformBlockSpec.oneLayer (encB := encNat) kasWidth kasS4bWW kasS4bTh (fun _ _ => false)
    (fun Ecap => kasD Ecap + 3) kasS4b_fanIn kas_hWtot_inSpace
    (budget_natAdd kas_hD_inSpace (budget_const (encB := encNat) 3))
    (by
      have hE := kas_wwE; have hdst := kas_wwDst; have hsrc := kas_wwSrc
      have hD := budget_comp_linear kas_hD_inSpace hE; have hD1 := budget_natSucc hD
      have hW := budget_comp_linear kas_hWimm_inSpace hE
      have hoE := budget_comp_linear kas_hOffEven_inSpace hE
      have hD2 := budget_natMul hD hD; have hD3 := budget_natMul hD2 hD
      have hoC := budget_natAdd hW hD
      have hoB := budget_natAdd hoC
        (budget_natMul (budget_natMul hD hD1) (budget_const (encB := encNat) 2))
      have hoA := budget_natAdd hW (budget_natMul hD hD1)
      have hrel1 := budget_natSub hdst hW
      have hf1 := budget_natDiv hrel1 hD1; have hc1 := budget_natMod hrel1 hD1
      have hsum3 := budget_natAdd
        (budget_natAdd
          (budget_ite (budget_natEq hsrc (budget_natAdd hW hf1))
            (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0))
          (budget_ite (budget_natEq hsrc (budget_natAdd hoC
              (budget_natMul hrel1 (budget_const (encB := encNat) 2))))
            (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0)))
        (budget_ite (budget_natEq hsrc (budget_natSucc (budget_natAdd hoC
            (budget_natMul hrel1 (budget_const (encB := encNat) 2)))))
          (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0))
      have hrel2 := budget_natSub hdst hoA
      have hbr2 := budget_ite
        (budget_boolAnd (budget_boolNot (budget_natEq (budget_natDiv hrel2 hD)
            (budget_natMod hrel2 hD)))
          (budget_boolAnd (budget_natLe hoB hsrc)
            (budget_boolAnd (budget_natLt hsrc (budget_natAdd hoB hD3))
              (budget_natEq (budget_natMod (budget_natSub hsrc hoB) hD2) hrel2))))
        (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0)
      have hfull := budget_ite (budget_natIsZero hE) (budget_const (encB := encNat) 0)
        (budget_ite (budget_natLt hdst hoE)
          (budget_ite (budget_natEq hsrc hdst) (budget_const (encB := encNat) 1)
            (budget_const (encB := encNat) 0))
          (budget_ite (budget_boolAnd (budget_natLe hW hdst) (budget_natLt hdst hoA))
            (budget_ite (budget_natIsZero (budget_natMod hc1 (budget_const (encB := encNat) 2)))
              hsum3 (budget_const (encB := encNat) 0))
            (budget_ite (budget_boolAnd (budget_natLe hoA hdst)
                (budget_natLt hdst (budget_natAdd hoA hD2)))
              hbr2 (budget_const (encB := encNat) 0))))
      refine hfull.of_enc_eq fun x => congrArg encNat ?_
      simp only [kasS4bWW_eq, kasS4bOffAdj_eq, kasS4aOffCnt_eq, kasS4aOffBr_eq,
        Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]; congr)
    (by
      have hE := kas_thE; have hdst := kas_thDst
      have hD := budget_comp_linear kas_hD_inSpace hE; have hD1 := budget_natSucc hD
      have hW := budget_comp_linear kas_hWimm_inSpace hE
      have hoA := budget_natAdd hW (budget_natMul hD hD1)
      have hfull := budget_ite (budget_natIsZero hE) (budget_const (encB := encNat) 1)
        (budget_ite (budget_boolAnd (budget_natLe hW hdst) (budget_natLt hdst hoA))
          (budget_ite (budget_natIsZero (budget_natMod (budget_natMod (budget_natSub hdst hW) hD1)
              (budget_const (encB := encNat) 2)))
            (budget_const (encB := encNat) 3) (budget_const (encB := encNat) 1))
          (budget_const (encB := encNat) 1))
      refine hfull.of_enc_eq fun x => congrArg encNat ?_
      simp only [kasS4bTh_eq, kasS4bOffAdj_eq, Bool.and_eq_true, decide_eq_true_eq]; congr)
    (budget_const (encB := encBool) false)

/-- Kasteleyn stage `S4c` uniform `TC^1` block specification. -/
@[expose] def kasS4cUniform : UniformBlockSpec encNat kasWidth :=
  UniformBlockSpec.oneLayer (encB := encNat) kasWidth kasS4cWW kasS4cTh (fun _ _ => false)
    (fun Ecap => kasD Ecap + 1) kasS4c_fanIn kas_hWtot_inSpace (budget_natSucc kas_hD_inSpace)
    (by
      have hE := kas_wwE; have hdst := kas_wwDst; have hsrc := kas_wwSrc
      have hD := budget_comp_linear kas_hD_inSpace hE; have hD1 := budget_natSucc hD
      have h2L := budget_comp_linear kas_h2L_inSpace hE
      have hW := budget_comp_linear kas_hWimm_inSpace hE
      have hoE := budget_comp_linear kas_hOffEven_inSpace hE
      have hoPE := budget_comp_linear kas_hOffPE_inSpace hE
      have hoA := budget_natAdd hW (budget_natMul hD hD1)
      have hf := budget_natSub hdst hoE
      have hbrC := budget_ite
        (budget_boolAnd (budget_natLe (budget_natAdd hW (budget_natMul hf hD1)) hsrc)
          (budget_natLt hsrc (budget_natAdd hW (budget_natMul (budget_natSucc hf) hD1))))
        (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0)
      have ht := budget_natDiv (budget_natSub hdst hW) hW
      have hw := budget_natMod (budget_natSub hdst hW) hW
      have hg := budget_natMod hw hD; have hf' := budget_natMod (budget_natDiv hw hD) hD
      have hq := budget_natDiv (budget_natDiv hw hD) hD
      have hbrW := budget_ite
        (budget_boolAnd (budget_natLe ht hD)
          (budget_natLt hw (budget_natMul (budget_natMul h2L hD) hD)))
        (budget_ite (budget_boolAnd (budget_natLt hq ht) (budget_boolNot (budget_natEq hf' hg)))
          (budget_ite (budget_natEq hsrc
            (budget_natAdd (budget_natAdd hoA (budget_natMul hf' hD)) hg))
            (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0))
          (budget_const (encB := encNat) 0))
        (budget_const (encB := encNat) 0)
      have hfull := budget_ite (budget_natIsZero hE) (budget_const (encB := encNat) 0)
        (budget_ite (budget_natLt hdst hoE)
          (budget_ite (budget_natEq hsrc hdst) (budget_const (encB := encNat) 1)
            (budget_const (encB := encNat) 0))
          (budget_ite (budget_boolAnd (budget_natLe hoE hdst) (budget_natLt hdst hoPE)) hbrC
            (budget_ite (budget_natLe hW hdst) hbrW (budget_const (encB := encNat) 0))))
      refine hfull.of_enc_eq fun x => congrArg encNat ?_
      simp only [kasS4cWW_eq, kasS4bOffAdj_eq,
        Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]; congr)
    (by
      have hE := kas_thE; have hdst := kas_thDst
      have hD := budget_comp_linear kas_hD_inSpace hE
      have h2L := budget_comp_linear kas_h2L_inSpace hE
      have hW := budget_comp_linear kas_hWimm_inSpace hE
      have ht := budget_natDiv (budget_natSub hdst hW) hW
      have hw := budget_natMod (budget_natSub hdst hW) hW
      have hfull := budget_ite (budget_natIsZero hE) (budget_const (encB := encNat) 1)
        (budget_ite (budget_natLe hW hdst)
          (budget_ite (budget_boolAnd (budget_natLe ht hD)
              (budget_natLt hw (budget_natMul (budget_natMul h2L hD) hD)))
            (budget_ite (budget_natEq (budget_natMod (budget_natDiv hw hD) hD)
              (budget_natMod hw hD))
              (budget_const (encB := encNat) 0) (budget_const (encB := encNat) 1))
            (budget_const (encB := encNat) 1))
          (budget_const (encB := encNat) 1))
      refine hfull.of_enc_eq fun x => congrArg encNat ?_
      dsimp only [kasS4cTh_eq]; simp only [Bool.and_eq_true, decide_eq_true_eq])
    (budget_const (encB := encBool) false)

/-- Kasteleyn stage `S6a` uniform `TC^1` block specification. -/
@[expose] def kasS6aUniform : UniformBlockSpec encNat kasWidth :=
  UniformBlockSpec.oneLayer (encB := encNat) kasWidth kasS6aWW (fun _ _ => 1) kasS6aNeg
    (fun Ecap => kasD Ecap + 1) kasS6a_fanIn kas_hWtot_inSpace (budget_natSucc kas_hD_inSpace)
    (by
      have hE := kas_wwE; have hdst := kas_wwDst; have hsrc := kas_wwSrc
      have hD := budget_comp_linear kas_hD_inSpace hE
      have hW := budget_comp_linear kas_hWimm_inSpace hE
      have hoPE := budget_comp_linear kas_hOffPE_inSpace hE
      have hD2 := budget_natMul hD hD
      have hrel := budget_natSub hdst (budget_natAdd hW hD2)
      have hf := budget_natDiv hrel hD; have hr := budget_natMod hrel hD
      have hbase := budget_natAdd (budget_natAdd hW (budget_natMul hD hW)) (budget_natMul hf hD)
      have hfull := budget_ite (budget_natIsZero hE) (budget_const (encB := encNat) 0)
        (budget_ite (budget_natLt hdst hoPE)
          (budget_ite (budget_natEq hsrc hdst) (budget_const (encB := encNat) 1)
            (budget_const (encB := encNat) 0))
          (budget_ite (budget_boolAnd (budget_natLe (budget_natAdd hW hD2) hdst)
              (budget_natLt hdst (budget_natAdd hW (budget_natMul (budget_const (encB :=
                encNat) 2) hD2))))
            (budget_ite (budget_boolAnd (budget_natLe hbase hsrc)
                (budget_natLt hsrc (budget_natAdd hbase hr)))
              (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0))
            (budget_ite (budget_boolAnd (budget_natLe hW hdst)
                (budget_boolAnd (budget_natLe (budget_natDiv (budget_natSub hdst hW) hW) hD)
                  (budget_natLt (budget_natMod (budget_natSub hdst hW) hW) hD2)))
              (budget_ite (budget_natEq hsrc hdst) (budget_const (encB := encNat) 1)
                (budget_const (encB := encNat) 0))
              (budget_const (encB := encNat) 0))))
      refine hfull.of_enc_eq fun x => congrArg encNat ?_
      dsimp only [kasS6aWW_eq]; simp only [Bool.and_eq_true, decide_eq_true_eq])
    (budget_const (encB := encNat) 1)
    (by
      have hE := kas_thE; have hdst := kas_thDst
      have hD := budget_comp_linear kas_hD_inSpace hE
      have hW := budget_comp_linear kas_hWimm_inSpace hE
      have hD2 := budget_natMul hD hD
      have hfull := budget_ite (budget_natIsZero hE) (budget_const (encB := encBool) false)
        (budget_boolAnd (budget_natLe (budget_natAdd hW hD2) hdst)
          (budget_natLt hdst (budget_natAdd hW (budget_natMul (budget_const (encB :=
            encNat) 2) hD2))))
      refine hfull.of_enc_eq fun x => congrArg encBool ?_
      dsimp only [kasS6aNeg_eq]; by_cases h0 : x.1 = 0 <;> simp [h0])

/-- Kasteleyn stage `S6b` uniform `TC^1` block specification. -/
@[expose] def kasS6bUniform : UniformBlockSpec encNat kasWidth :=
  UniformBlockSpec.oneLayer (encB := encNat) kasWidth kasS6bWW kasS6bTh (fun _ _ => false)
    (fun _ => 2) kasS6b_fanIn kas_hWtot_inSpace (budget_const (encB := encNat) 2)
    (by
      have hE := kas_wwE; have hdst := kas_wwDst; have hsrc := kas_wwSrc
      have hD := budget_comp_linear kas_hD_inSpace hE
      have hW := budget_comp_linear kas_hWimm_inSpace hE
      have hoPE := budget_comp_linear kas_hOffPE_inSpace hE
      have hD2 := budget_natMul hD hD
      have hrel := budget_natSub hdst (budget_natAdd hW hD2)
      have hf := budget_natDiv hrel hD; have hr := budget_natMod hrel hD
      have hsum := budget_natAdd
        (budget_ite (budget_natEq hsrc (budget_natAdd (budget_natAdd
            (budget_natAdd hW (budget_natMul hD hW)) (budget_natMul hf hD)) hr))
          (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0))
        (budget_ite (budget_natEq hsrc hdst) (budget_const (encB := encNat) 1)
          (budget_const (encB := encNat) 0))
      have hfull := budget_ite (budget_natIsZero hE) (budget_const (encB := encNat) 0)
        (budget_ite (budget_natLt hdst hoPE)
          (budget_ite (budget_natEq hsrc hdst) (budget_const (encB := encNat) 1)
            (budget_const (encB := encNat) 0))
          (budget_ite (budget_boolAnd (budget_natLe (budget_natAdd hW hD2) hdst)
              (budget_natLt hdst (budget_natAdd hW (budget_natMul (budget_const (encB :=
                encNat) 2) hD2))))
            hsum
            (budget_ite (budget_boolAnd (budget_natLe hW hdst)
                (budget_boolAnd (budget_natLe (budget_natDiv (budget_natSub hdst hW) hW) hD)
                  (budget_natLt (budget_natMod (budget_natSub hdst hW) hW) hD2)))
              (budget_ite (budget_natEq hsrc hdst) (budget_const (encB := encNat) 1)
                (budget_const (encB := encNat) 0))
              (budget_const (encB := encNat) 0))))
      refine hfull.of_enc_eq fun x => congrArg encNat ?_
      dsimp only [kasS6bWW_eq]; simp only [Bool.and_eq_true, decide_eq_true_eq])
    (by
      have hE := kas_thE; have hdst := kas_thDst
      have hD := budget_comp_linear kas_hD_inSpace hE
      have hW := budget_comp_linear kas_hWimm_inSpace hE
      have hD2 := budget_natMul hD hD
      have hfull := budget_ite (budget_natIsZero hE) (budget_const (encB := encNat) 1)
        (budget_ite (budget_boolAnd (budget_natLe (budget_natAdd hW hD2) hdst)
            (budget_natLt hdst (budget_natAdd hW (budget_natMul (budget_const (encB :=
              encNat) 2) hD2))))
          (budget_const (encB := encNat) 2) (budget_const (encB := encNat) 1))
      refine hfull.of_enc_eq fun x => congrArg encNat ?_
      dsimp only [kasS6bTh_eq]; simp only [Bool.and_eq_true, decide_eq_true_eq])
    (budget_const (encB := encBool) false)

/-- Kasteleyn stage `S6c` uniform `TC^1` block specification. -/
@[expose] def kasS6cUniform : UniformBlockSpec encNat kasWidth :=
  UniformBlockSpec.oneLayer (encB := encNat) kasWidth kasS6cWW kasS6cTh (fun _ _ => false)
    (fun _ => 2) kasS6c_fanIn kas_hWtot_inSpace (budget_const (encB := encNat) 2)
    (by
      have hE := kas_wwE; have hdst := kas_wwDst; have hsrc := kas_wwSrc
      have hD := budget_comp_linear kas_hD_inSpace hE
      have hW := budget_comp_linear kas_hWimm_inSpace hE
      have hoPE := budget_comp_linear kas_hOffPE_inSpace hE
      have hD2 := budget_natMul hD hD
      have ht := budget_natDiv (budget_natSub hdst hW) hW
      have hw := budget_natMod (budget_natSub hdst hW) hW
      have hf := budget_natDiv hw hD; have hr := budget_natMod hw hD
      have hsum := budget_natAdd
        (budget_ite (budget_natEq hsrc (budget_natAdd (budget_natAdd (budget_natAdd hW hD2)
            (budget_natMul hf hD)) hr))
          (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0))
        (budget_ite (budget_natEq hsrc (budget_natAdd (budget_natAdd (budget_natAdd hW
            (budget_natMul ht hW)) (budget_natMul hr hD)) hf))
          (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0))
      have hfull := budget_ite (budget_natIsZero hE) (budget_const (encB := encNat) 0)
        (budget_ite (budget_natLt hdst hoPE)
          (budget_ite (budget_natEq hsrc hdst) (budget_const (encB := encNat) 1)
            (budget_const (encB := encNat) 0))
          (budget_ite (budget_boolAnd (budget_natLe hW hdst)
              (budget_boolAnd (budget_natLt ht hD) (budget_natLt hw hD2)))
            hsum (budget_const (encB := encNat) 0)))
      refine hfull.of_enc_eq fun x => congrArg encNat ?_
      dsimp only [kasS6cWW_eq]; simp only [Bool.and_eq_true, decide_eq_true_eq])
    (by
      have hE := kas_thE; have hdst := kas_thDst
      have hD := budget_comp_linear kas_hD_inSpace hE
      have hW := budget_comp_linear kas_hWimm_inSpace hE
      have hD2 := budget_natMul hD hD
      have hfull := budget_ite (budget_natIsZero hE) (budget_const (encB := encNat) 1)
        (budget_ite (budget_boolAnd (budget_natLe hW hdst)
            (budget_boolAnd (budget_natLt (budget_natDiv (budget_natSub hdst hW) hW) hD)
              (budget_natLt (budget_natMod (budget_natSub hdst hW) hW) hD2)))
          (budget_const (encB := encNat) 2) (budget_const (encB := encNat) 1))
      refine hfull.of_enc_eq fun x => congrArg encNat ?_
      dsimp only [kasS6cTh_eq]; simp only [Bool.and_eq_true, decide_eq_true_eq])
    (budget_const (encB := encBool) false)

/-- Kasteleyn stage `S6d` uniform `TC^1` block specification. -/
@[expose] def kasS6dUniform : UniformBlockSpec encNat kasWidth :=
  UniformBlockSpec.oneLayer (encB := encNat) kasWidth kasS6dWW (fun _ _ => 1) kasS6dNeg
    (fun Ecap => kasD Ecap + 1) kasS6d_fanIn kas_hWtot_inSpace (budget_natSucc kas_hD_inSpace)
    (by
      have hE := kas_wwE; have hdst := kas_wwDst; have hsrc := kas_wwSrc
      have hD := budget_comp_linear kas_hD_inSpace hE
      have hW := budget_comp_linear kas_hWimm_inSpace hE
      have hoPE := budget_comp_linear kas_hOffPE_inSpace hE
      have hD2 := budget_natMul hD hD
      have hrel := budget_natMod (budget_natSub hdst hW) hD2
      have ht := budget_natDiv hrel hD; have hf := budget_natMod hrel hD
      have hbase := budget_natAdd (budget_natAdd hW (budget_natMul ht hW)) (budget_natMul hf hD)
      have hfull := budget_ite (budget_natIsZero hE) (budget_const (encB := encNat) 0)
        (budget_ite (budget_natLt hdst hoPE)
          (budget_ite (budget_natEq hsrc hdst) (budget_const (encB := encNat) 1)
            (budget_const (encB := encNat) 0))
          (budget_ite (budget_boolAnd (budget_natLe hW hdst)
              (budget_natLt hdst (budget_natAdd hW (budget_natMul (budget_const (encB :=
                encNat) 2) hD2))))
            (budget_ite (budget_boolAnd (budget_natLe hbase hsrc)
                (budget_natLt hsrc (budget_natAdd hbase hD)))
              (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0))
            (budget_const (encB := encNat) 0)))
      refine hfull.of_enc_eq fun x => congrArg encNat ?_
      dsimp only [kasS6dWW_eq]; simp only [Bool.and_eq_true, decide_eq_true_eq])
    (budget_const (encB := encNat) 1)
    (by
      have hE := kas_thE; have hdst := kas_thDst
      have hD := budget_comp_linear kas_hD_inSpace hE
      have hW := budget_comp_linear kas_hWimm_inSpace hE
      have hD2 := budget_natMul hD hD
      have hfull := budget_ite (budget_natIsZero hE) (budget_const (encB := encBool) false)
        (budget_boolAnd (budget_natLe (budget_natAdd hW hD2) hdst)
          (budget_natLt hdst (budget_natAdd hW (budget_natMul (budget_const (encB :=
            encNat) 2) hD2))))
      refine hfull.of_enc_eq fun x => congrArg encBool ?_
      dsimp only [kasS6dNeg_eq]; by_cases h0 : x.1 = 0 <;> simp [h0])

/-- Kasteleyn stage `S7a` uniform `TC^1` block specification. -/
@[expose] def kasS7aUniform : UniformBlockSpec encNat kasWidth :=
  UniformBlockSpec.oneLayer (encB := encNat) kasWidth kasS7aWW kasS7aTh (fun _ _ => false)
    (fun _ => 2) kasS7a_fanIn kas_hWtot_inSpace (budget_const (encB := encNat) 2)
    (by
      have hE := kas_wwE; have hdst := kas_wwDst; have hsrc := kas_wwSrc
      have hD := budget_comp_linear kas_hD_inSpace hE
      have hW := budget_comp_linear kas_hWimm_inSpace hE
      have hoPE := budget_comp_linear kas_hOffPE_inSpace hE
      have hD2 := budget_natMul hD hD; have hD3 := budget_natMul hD2 hD
      have hrel := budget_natSub hdst hW
      have hf := budget_natMod hrel hD; have hg := budget_natMod (budget_natDiv hrel hD) hD
      have ht := budget_natDiv (budget_natDiv hrel hD) hD
      have hsum := budget_natAdd
        (budget_ite (budget_natEq hsrc (budget_natAdd (budget_natAdd hW (budget_natMul ht hD)) hg))
          (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0))
        (budget_ite (budget_natEq hsrc (budget_natAdd (budget_natAdd (budget_natAdd hW hD2)
            (budget_natMul ht hD)) hf))
          (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0))
      have hfull := budget_ite (budget_natIsZero hE) (budget_const (encB := encNat) 0)
        (budget_ite (budget_natLt hdst hoPE)
          (budget_ite (budget_natEq hsrc hdst) (budget_const (encB := encNat) 1)
            (budget_const (encB := encNat) 0))
          (budget_ite (budget_boolAnd (budget_natLe hW hdst)
              (budget_natLt hdst (budget_natAdd hW hD3)))
            hsum (budget_const (encB := encNat) 0)))
      refine hfull.of_enc_eq fun x => congrArg encNat ?_
      dsimp only [kasS7aWW_eq]; simp only [Bool.and_eq_true, decide_eq_true_eq])
    (by
      have hE := kas_thE; have hdst := kas_thDst
      have hD := budget_comp_linear kas_hD_inSpace hE
      have hW := budget_comp_linear kas_hWimm_inSpace hE
      have hD3 := budget_natMul (budget_natMul hD hD) hD
      have hfull := budget_ite (budget_natIsZero hE) (budget_const (encB := encNat) 1)
        (budget_ite (budget_boolAnd (budget_natLe hW hdst)
          (budget_natLt hdst (budget_natAdd hW hD3)))
          (budget_const (encB := encNat) 2) (budget_const (encB := encNat) 1))
      refine hfull.of_enc_eq fun x => congrArg encNat ?_
      dsimp only [kasS7aTh_eq]; simp only [Bool.and_eq_true, decide_eq_true_eq])
    (budget_const (encB := encBool) false)

/-- Kasteleyn stage `S7b` uniform `TC^1` block specification. -/
@[expose] def kasS7bUniform : UniformBlockSpec encNat kasWidth :=
  UniformBlockSpec.oneLayer (encB := encNat) kasWidth kasS7bWW (fun _ _ => 1) (fun _ _ => false)
    (fun Ecap => kasD Ecap + 1) kasS7b_fanIn kas_hWtot_inSpace (budget_natSucc kas_hD_inSpace)
    (by
      have hE := kas_wwE; have hdst := kas_wwDst; have hsrc := kas_wwSrc
      have hD := budget_comp_linear kas_hD_inSpace hE
      have hW := budget_comp_linear kas_hWimm_inSpace hE
      have hoPE := budget_comp_linear kas_hOffPE_inSpace hE
      have hD2 := budget_natMul hD hD; have hD3 := budget_natMul hD2 hD
      have hfull := budget_ite (budget_natIsZero hE) (budget_const (encB := encNat) 0)
        (budget_ite (budget_natLt hdst hoPE)
          (budget_ite (budget_natEq hsrc hdst) (budget_const (encB := encNat) 1)
            (budget_const (encB := encNat) 0))
          (budget_ite (budget_boolAnd (budget_natLe hW hdst)
              (budget_natLt hdst (budget_natAdd hW hD2)))
            (budget_ite (budget_boolAnd (budget_natLe hW hsrc)
                (budget_boolAnd (budget_natLt hsrc (budget_natAdd hW hD3))
                  (budget_natEq (budget_natMod (budget_natSub hsrc hW) hD2)
                    (budget_natSub hdst hW))))
              (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0))
            (budget_const (encB := encNat) 0)))
      refine hfull.of_enc_eq fun x => congrArg encNat ?_
      dsimp only [kasS7bWW_eq]; simp only [Bool.and_eq_true, decide_eq_true_eq])
    (budget_const (encB := encNat) 1) (budget_const (encB := encBool) false)

/-- Kasteleyn stage `S8a` uniform `TC^1` block specification. -/
@[expose] def kasS8aUniform : UniformBlockSpec encNat kasWidth :=
  UniformBlockSpec.oneLayer (encB := encNat) kasWidth kasS8aWW kasS8aTh (fun _ _ => false)
    (fun _ => 3) kasS8a_fanIn kas_hWtot_inSpace (budget_const (encB := encNat) 3)
    (by
      have hE := kas_wwE; have hdst := kas_wwDst; have hsrc := kas_wwSrc
      have hD := budget_comp_linear kas_hD_inSpace hE
      have hW := budget_comp_linear kas_hWimm_inSpace hE
      have hoPE := budget_comp_linear kas_hOffPE_inSpace hE
      have hD3 := budget_natMul (budget_natMul hD hD) hD
      have hrel := budget_natSub hdst hW
      have hg := budget_natMod hrel hD; have hf := budget_natMod (budget_natDiv hrel hD) hD
      have hd := budget_natDiv (budget_natDiv hrel hD) hD
      have hsum := budget_natAdd
        (budget_natAdd
          (budget_ite (budget_natEq hsrc (budget_natAdd (budget_natMul hd hD) hf))
            (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0))
          (budget_ite (budget_natEq hsrc
            (budget_natAdd (budget_natMul (budget_revDartIdx hd) hD) hg))
            (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0)))
        (budget_ite (budget_natEq hsrc (budget_natAdd (budget_natAdd hW (budget_natMul hg hD)) hf))
          (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0))
      have hfull := budget_ite (budget_natIsZero hE) (budget_const (encB := encNat) 0)
        (budget_ite (budget_natLt hdst hoPE)
          (budget_ite (budget_natEq hsrc hdst) (budget_const (encB := encNat) 1)
            (budget_const (encB := encNat) 0))
          (budget_ite (budget_boolAnd (budget_natLe hW hdst)
              (budget_natLt hdst (budget_natAdd hW hD3)))
            hsum (budget_const (encB := encNat) 0)))
      refine hfull.of_enc_eq fun x => congrArg encNat ?_
      dsimp only [kasS8aWW_eq]; simp only [Bool.and_eq_true, decide_eq_true_eq])
    (by
      have hE := kas_thE; have hdst := kas_thDst
      have hD := budget_comp_linear kas_hD_inSpace hE
      have hW := budget_comp_linear kas_hWimm_inSpace hE
      have hD3 := budget_natMul (budget_natMul hD hD) hD
      have hfull := budget_ite (budget_natIsZero hE) (budget_const (encB := encNat) 1)
        (budget_ite (budget_boolAnd (budget_natLe hW hdst)
          (budget_natLt hdst (budget_natAdd hW hD3)))
          (budget_const (encB := encNat) 3) (budget_const (encB := encNat) 1))
      refine hfull.of_enc_eq fun x => congrArg encNat ?_
      dsimp only [kasS8aTh_eq]; simp only [Bool.and_eq_true, decide_eq_true_eq])
    (budget_const (encB := encBool) false)

/-- Kasteleyn stage `S8b` uniform `TC^1` block specification. -/
@[expose] def kasS8bUniform : UniformBlockSpec encNat kasWidth :=
  UniformBlockSpec.oneLayer (encB := encNat) kasWidth kasS8bWW (fun _ _ => 1) kasS8bNeg
    (fun Ecap => kasD Ecap * kasD Ecap + 1) kasS8b_fanIn kas_hWtot_inSpace
    (budget_natSucc (budget_natMul kas_hD_inSpace kas_hD_inSpace))
    (by
      have hE := kas_wwE; have hdst := kas_wwDst; have hsrc := kas_wwSrc
      have hD := budget_comp_linear kas_hD_inSpace hE
      have hW := budget_comp_linear kas_hWimm_inSpace hE
      have hoPE := budget_comp_linear kas_hOffPE_inSpace hE
      have hoCE := budget_natAdd hW (budget_natMul (budget_natMul hD hD) hD)
      have hoNS := budget_natAdd hoCE (budget_natMul hD hE)
      have hsrel := budget_natSub hsrc hW
      have hse := budget_natDiv (budget_natDiv (budget_natDiv hsrel hD) hD)
        (budget_const (encB := encNat) 2)
      have hsf := budget_natMod (budget_natDiv hsrel hD) hD
      have hbrCE := budget_ite
        (budget_boolAnd (budget_natLe hW hsrc)
          (budget_boolAnd (budget_natLt hsrc hoCE)
            (budget_boolAnd (budget_natEq hse (budget_natMod (budget_natSub hdst hoCE) hE))
              (budget_natEq hsf (budget_natDiv (budget_natSub hdst hoCE) hE)))))
        (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0)
      have hbrNS := budget_ite
        (budget_boolAnd (budget_natLe hW hsrc)
          (budget_boolAnd (budget_natLt hsrc hoCE)
            (budget_boolAnd (budget_natLt hse (budget_natMod (budget_natSub hdst hoNS) hE))
              (budget_natEq hsf (budget_natDiv (budget_natSub hdst hoNS) hE)))))
        (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0)
      have hfull := budget_ite (budget_natIsZero hE) (budget_const (encB := encNat) 0)
        (budget_ite (budget_boolOr (budget_natLt hdst hoPE)
            (budget_boolAnd (budget_natLe hW hdst) (budget_natLt hdst hoCE)))
          (budget_ite (budget_natEq hsrc hdst) (budget_const (encB := encNat) 1)
            (budget_const (encB := encNat) 0))
          (budget_ite (budget_boolAnd (budget_natLe hoCE hdst) (budget_natLt hdst hoNS)) hbrCE
            (budget_ite (budget_boolAnd (budget_natLe hoNS hdst)
                (budget_natLt hdst (budget_natAdd hoNS (budget_natMul hD hE))))
              hbrNS (budget_const (encB := encNat) 0))))
      refine hfull.of_enc_eq fun x => congrArg encNat ?_
      simp only [kasS8bWW_eq, kasS8bOffNS_eq, kasS8bOffCE_eq,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; congr)
    (budget_const (encB := encNat) 1)
    (by
      have hE := kas_thE; have hdst := kas_thDst
      have hD := budget_comp_linear kas_hD_inSpace hE
      have hW := budget_comp_linear kas_hWimm_inSpace hE
      have hoNS := budget_natAdd (budget_natAdd hW (budget_natMul (budget_natMul hD hD) hD))
        (budget_natMul hD hE)
      have hfull := budget_ite (budget_natIsZero hE) (budget_const (encB := encBool) false)
        (budget_boolAnd (budget_natLe hoNS hdst)
          (budget_natLt hdst (budget_natAdd hoNS (budget_natMul hD hE))))
      refine hfull.of_enc_eq fun x => congrArg encBool ?_
      simp only [kasS8bNeg_eq, kasS8bOffNS_eq, kasS8bOffCE_eq]
      by_cases h0 : x.1 = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte, decide_eq_true_eq]
        rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact decide_eq_true_iff)

/-- Kasteleyn stage `S8c` uniform `TC^1` block specification. -/
@[expose] def kasS8cUniform : UniformBlockSpec encNat kasWidth :=
  UniformBlockSpec.oneLayer (encB := encNat) kasWidth kasS8cWW kasS8cTh (fun _ _ => false)
    (fun _ => 2) kasS8c_fanIn kas_hWtot_inSpace (budget_const (encB := encNat) 2)
    (by
      have hE := kas_wwE; have hdst := kas_wwDst; have hsrc := kas_wwSrc
      have hD := budget_comp_linear kas_hD_inSpace hE
      have hW := budget_comp_linear kas_hWimm_inSpace hE
      have hoPE := budget_comp_linear kas_hOffPE_inSpace hE
      have hoEnd := budget_comp_linear kas_hCarryEnd_inSpace hE
      have hoCE := budget_natAdd hW (budget_natMul (budget_natMul hD hD) hD)
      have hoNS := budget_natAdd hoCE (budget_natMul hD hE)
      have hrel := budget_natSub hdst hoPE
      have hsum := budget_natAdd
        (budget_ite (budget_natEq hsrc (budget_natAdd hoCE hrel))
          (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0))
        (budget_ite (budget_natEq hsrc (budget_natAdd hoNS hrel))
          (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0))
      have hfull := budget_ite (budget_natIsZero hE) (budget_const (encB := encNat) 0)
        (budget_ite (budget_boolOr (budget_natLt hdst hoPE)
            (budget_boolAnd (budget_natLe hW hdst) (budget_natLt hdst hoCE)))
          (budget_ite (budget_natEq hsrc hdst) (budget_const (encB := encNat) 1)
            (budget_const (encB := encNat) 0))
          (budget_ite (budget_boolAnd (budget_natLe hoPE hdst) (budget_natLt hdst hoEnd))
            hsum (budget_const (encB := encNat) 0)))
      refine hfull.of_enc_eq fun x => congrArg encNat ?_
      simp only [kasS8cWW_eq, kasS8bOffNS_eq, kasS8bOffCE_eq,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; congr)
    (by
      have hE := kas_thE; have hdst := kas_thDst
      have hoPE := budget_comp_linear kas_hOffPE_inSpace hE
      have hoEnd := budget_comp_linear kas_hCarryEnd_inSpace hE
      have hfull := budget_ite (budget_natIsZero hE) (budget_const (encB := encNat) 1)
        (budget_ite (budget_boolAnd (budget_natLe hoPE hdst) (budget_natLt hdst hoEnd))
          (budget_const (encB := encNat) 2) (budget_const (encB := encNat) 1))
      refine hfull.of_enc_eq fun x => congrArg encNat ?_
      dsimp only [kasS8cTh_eq]; simp only [Bool.and_eq_true, decide_eq_true_eq])
    (budget_const (encB := encBool) false)

/-- Kasteleyn stage `S8d` uniform `TC^1` block specification. -/
@[expose] def kasS8dUniform : UniformBlockSpec encNat kasWidth :=
  UniformBlockSpec.oneLayer (encB := encNat) kasWidth kasS8dWW kasS8dTh (fun _ _ => false)
    (fun _ => 2) kasS8d_fanIn kas_hWtot_inSpace (budget_const (encB := encNat) 2)
    (by
      have hE := kas_wwE; have hdst := kas_wwDst; have hsrc := kas_wwSrc
      have hD := budget_comp_linear kas_hD_inSpace hE
      have hW := budget_comp_linear kas_hWimm_inSpace hE
      have hoPE := budget_comp_linear kas_hOffPE_inSpace hE
      have hoEnd := budget_comp_linear kas_hCarryEnd_inSpace hE
      have hD3 := budget_natMul (budget_natMul hD hD) hD
      have hrel := budget_natSub hdst hW
      have hf := budget_natMod (budget_natDiv hrel hD) hD
      have hd := budget_natDiv (budget_natDiv hrel hD) hD
      have hsum := budget_natAdd
        (budget_ite (budget_natEq hsrc (budget_natAdd (budget_natAdd hoPE (budget_natMul hf hE))
            (budget_natDiv hd (budget_const (encB := encNat) 2))))
          (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0))
        (budget_ite (budget_natEq hsrc hdst) (budget_const (encB := encNat) 1)
          (budget_const (encB := encNat) 0))
      have hfull := budget_ite (budget_natIsZero hE) (budget_const (encB := encNat) 0)
        (budget_ite (budget_natLt hdst hoEnd)
          (budget_ite (budget_natEq hsrc hdst) (budget_const (encB := encNat) 1)
            (budget_const (encB := encNat) 0))
          (budget_ite (budget_boolAnd (budget_natLe hW hdst)
              (budget_natLt hdst (budget_natAdd hW hD3)))
            hsum (budget_const (encB := encNat) 0)))
      refine hfull.of_enc_eq fun x => congrArg encNat ?_
      dsimp only [kasS8dWW_eq]; simp only [Bool.and_eq_true, decide_eq_true_eq])
    (by
      have hE := kas_thE; have hdst := kas_thDst
      have hD := budget_comp_linear kas_hD_inSpace hE
      have hW := budget_comp_linear kas_hWimm_inSpace hE
      have hD3 := budget_natMul (budget_natMul hD hD) hD
      have hfull := budget_ite (budget_natIsZero hE) (budget_const (encB := encNat) 1)
        (budget_ite (budget_boolAnd (budget_natLe hW hdst)
          (budget_natLt hdst (budget_natAdd hW hD3)))
          (budget_const (encB := encNat) 2) (budget_const (encB := encNat) 1))
      refine hfull.of_enc_eq fun x => congrArg encNat ?_
      dsimp only [kasS8dTh_eq]; simp only [Bool.and_eq_true, decide_eq_true_eq])
    (budget_const (encB := encBool) false)

/-- Kasteleyn stage `S8e` uniform `TC^1` block specification. -/
@[expose] def kasS8eUniform : UniformBlockSpec encNat kasWidth :=
  UniformBlockSpec.oneLayer (encB := encNat) kasWidth kasS8eWW kasS8eTh (fun _ _ => false)
    (fun Ecap => kasD Ecap + 1) kasS8e_fanIn kas_hWtot_inSpace (budget_natSucc kas_hD_inSpace)
    (by
      have hE := kas_wwE; have hdst := kas_wwDst; have hsrc := kas_wwSrc
      have hD := budget_comp_linear kas_hD_inSpace hE
      have h2L := budget_comp_linear kas_h2L_inSpace hE
      have hW := budget_comp_linear kas_hWimm_inSpace hE
      have hoEnd := budget_comp_linear kas_hCarryEnd_inSpace hE
      have hD2 := budget_natMul hD hD; have hD3 := budget_natMul hD2 hD
      have hw := budget_natSub hdst hW
      have hf := budget_natMod hw hD; have hg := budget_natMod (budget_natDiv hw hD) hD
      have hq := budget_natDiv (budget_natDiv hw hD) hD
      have hbr := budget_ite
        (budget_boolAnd (budget_natLt hq hD) (budget_boolNot (budget_natEq hg hf)))
        (budget_ite (budget_boolAnd (budget_natLe hW hsrc)
            (budget_boolAnd (budget_natLt hsrc (budget_natAdd hW hD3))
              (budget_natEq (budget_natMod (budget_natSub hsrc hW) hD2)
                (budget_natAdd (budget_natMul hg hD) hf))))
          (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0))
        (budget_const (encB := encNat) 0)
      have hfull := budget_ite (budget_natIsZero hE) (budget_const (encB := encNat) 0)
        (budget_ite (budget_natLt hdst hoEnd)
          (budget_ite (budget_natEq hsrc hdst) (budget_const (encB := encNat) 1)
            (budget_const (encB := encNat) 0))
          (budget_ite (budget_boolAnd (budget_natLe hW hdst)
              (budget_natLt hdst (budget_natAdd hW (budget_natMul (budget_natMul h2L hD) hD))))
            hbr (budget_const (encB := encNat) 0)))
      refine hfull.of_enc_eq fun x => congrArg encNat ?_
      dsimp only [kasS8eWW_eq]
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not])
    (by
      have hE := kas_thE; have hdst := kas_thDst
      have hD := budget_comp_linear kas_hD_inSpace hE
      have h2L := budget_comp_linear kas_h2L_inSpace hE
      have hW := budget_comp_linear kas_hWimm_inSpace hE
      have hw := budget_natSub hdst hW
      have hfull := budget_ite (budget_natIsZero hE) (budget_const (encB := encNat) 1)
        (budget_ite (budget_boolAnd (budget_natLe hW hdst)
            (budget_natLt hdst (budget_natAdd hW (budget_natMul (budget_natMul h2L hD) hD))))
          (budget_ite (budget_natEq (budget_natMod (budget_natDiv hw hD) hD) (budget_natMod hw hD))
            (budget_const (encB := encNat) 0) (budget_const (encB := encNat) 1))
          (budget_const (encB := encNat) 1))
      refine hfull.of_enc_eq fun x => congrArg encNat ?_
      dsimp only [kasS8eTh_eq]; simp only [Bool.and_eq_true, decide_eq_true_eq])
    (budget_const (encB := encBool) false)

/-- Kasteleyn stage `S11a` uniform `TC^1` block specification. -/
@[expose] def kasS11aUniform : UniformBlockSpec encNat kasWidth :=
  UniformBlockSpec.oneLayer (encB := encNat) kasWidth kasS11aWW kasS11aTh (fun _ _ => false)
    (fun _ => 3) kasS11a_fanIn kas_hWtot_inSpace (budget_const (encB := encNat) 3)
    (by
      have hE := kas_wwE; have hdst := kas_wwDst; have hsrc := kas_wwSrc
      have hD := budget_comp_linear kas_hD_inSpace hE
      have hW := budget_comp_linear kas_hWimm_inSpace hE
      have hoE := budget_comp_linear kas_hOffEven_inSpace hE
      have hoPE := budget_comp_linear kas_hOffPE_inSpace hE
      have hrel := budget_natSub hdst hW
      have hg := budget_natMod hrel hD; have hf := budget_natMod (budget_natDiv hrel hD) hD
      have he := budget_natDiv (budget_natDiv hrel hD) hD
      have hsum := budget_natAdd
        (budget_natAdd
          (budget_ite (budget_natEq hsrc
            (budget_natAdd (budget_natAdd hoPE (budget_natMul hf hE)) he))
            (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0))
          (budget_ite (budget_natEq hsrc
            (budget_natAdd (budget_natAdd hW (budget_natMul hg hD)) hf))
            (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0)))
        (budget_ite (budget_natEq hsrc (budget_natAdd hoE hg))
          (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0))
      have hfull := budget_ite (budget_natIsZero hE) (budget_const (encB := encNat) 0)
        (budget_ite (budget_boolAnd (budget_natLe hW hdst)
            (budget_natLt hdst (budget_natAdd hW (budget_natMul (budget_natMul hE hD) hD))))
          hsum (budget_const (encB := encNat) 0))
      refine hfull.of_enc_eq fun x => congrArg encNat ?_
      dsimp only [kasS11aWW_eq]; simp only [Bool.and_eq_true, decide_eq_true_eq])
    (by
      have hE := kas_thE; have hdst := kas_thDst
      have hD := budget_comp_linear kas_hD_inSpace hE
      have hW := budget_comp_linear kas_hWimm_inSpace hE
      have hfull := budget_ite (budget_natIsZero hE) (budget_const (encB := encNat) 1)
        (budget_ite (budget_boolAnd (budget_natLe hW hdst)
            (budget_natLt hdst (budget_natAdd hW (budget_natMul (budget_natMul hE hD) hD))))
          (budget_const (encB := encNat) 3) (budget_const (encB := encNat) 1))
      refine hfull.of_enc_eq fun x => congrArg encNat ?_
      dsimp only [kasS11aTh_eq]; simp only [Bool.and_eq_true, decide_eq_true_eq])
    (budget_const (encB := encBool) false)

/-- Kasteleyn stage `S11b` uniform `TC^1` block specification. -/
@[expose] def kasS11bUniform : UniformBlockSpec encNat kasWidth :=
  UniformBlockSpec.oneLayer (encB := encNat) kasWidth kasS11bWW (fun _ _ => 1) (fun _ _ => false)
    (fun Ecap => kasD Ecap + 1) kasS11b_fanIn kas_hWtot_inSpace (budget_natSucc kas_hD_inSpace)
    (by
      have hE := kas_wwE; have hdst := kas_wwDst; have hsrc := kas_wwSrc
      have hD := budget_comp_linear kas_hD_inSpace hE
      have hW := budget_comp_linear kas_hWimm_inSpace hE
      have he := budget_natDiv (budget_natSub hdst hW) hD
      have hg := budget_natMod (budget_natSub hdst hW) hD
      have hsrel := budget_natSub hsrc hW
      have hfull := budget_ite (budget_natIsZero hE) (budget_const (encB := encNat) 0)
        (budget_ite (budget_boolAnd (budget_natLe hW hdst)
            (budget_natLt hdst (budget_natAdd hW (budget_natMul hE hD))))
          (budget_ite (budget_boolAnd (budget_natLe hW hsrc)
              (budget_boolAnd (budget_natLt hsrc
                (budget_natAdd hW (budget_natMul (budget_natMul hE hD) hD)))
                (budget_boolAnd (budget_natEq (budget_natDiv (budget_natDiv hsrel hD) hD) he)
                  (budget_natEq (budget_natMod hsrel hD) hg))))
            (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0))
          (budget_const (encB := encNat) 0))
      refine hfull.of_enc_eq fun x => congrArg encNat ?_
      dsimp only [kasS11bWW_eq]; simp only [Bool.and_eq_true, decide_eq_true_eq])
    (budget_const (encB := encNat) 1) (budget_const (encB := encBool) false)

/-- Kasteleyn stage `S11c` uniform `TC^1` block specification. -/
@[expose] def kasS11cUniform : UniformBlockSpec encNat kasWidth :=
  UniformBlockSpec.oneLayer (encB := encNat) kasWidth kasS11cWW kasS11cTh kasS11cNeg
    (fun Ecap => kasD Ecap + 1) kasS11c_fanIn kas_hWtot_inSpace (budget_natSucc kas_hD_inSpace)
    (by
      have hE := kas_wwE; have hdst := kas_wwDst; have hsrc := kas_wwSrc
      have hD := budget_comp_linear kas_hD_inSpace hE; have hD1 := budget_natSucc hD
      have hW := budget_comp_linear kas_hWimm_inSpace hE
      have he := budget_natDiv (budget_natDiv (budget_natSub hdst hW)
        (budget_const (encB := encNat) 2)) hD1
      have hbase := budget_natAdd hW (budget_natMul he hD)
      have hfull := budget_ite (budget_natIsZero hE) (budget_const (encB := encNat) 0)
        (budget_ite (budget_boolAnd (budget_natLe hW hdst)
            (budget_natLt hdst (budget_natAdd hW
              (budget_natMul (budget_natMul hE hD1) (budget_const (encB := encNat) 2)))))
          (budget_ite (budget_boolAnd (budget_natLe hbase hsrc)
              (budget_natLt hsrc (budget_natAdd hbase hD)))
            (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0))
          (budget_const (encB := encNat) 0))
      refine hfull.of_enc_eq fun x => congrArg encNat ?_
      dsimp only [kasS11cWW_eq]; simp only [Bool.and_eq_true, decide_eq_true_eq])
    (by
      have hE := kas_thE; have hdst := kas_thDst
      have hD := budget_comp_linear kas_hD_inSpace hE; have hD1 := budget_natSucc hD
      have hW := budget_comp_linear kas_hWimm_inSpace hE
      have hrel := budget_natSub hdst hW
      have hside := budget_natMod hrel (budget_const (encB := encNat) 2)
      have hc := budget_natMod (budget_natDiv hrel (budget_const (encB := encNat) 2)) hD1
      have hfull := budget_ite (budget_natIsZero hE) (budget_const (encB := encNat) 1)
        (budget_ite (budget_boolAnd (budget_natLe hW hdst)
            (budget_natLt hdst (budget_natAdd hW
              (budget_natMul (budget_natMul hE hD1) (budget_const (encB := encNat) 2)))))
          (budget_ite (budget_natIsZero hside) hc (budget_natSucc hc))
          (budget_const (encB := encNat) 1))
      refine hfull.of_enc_eq fun x => congrArg encNat ?_
      dsimp only [kasS11cTh_eq]; simp only [Bool.and_eq_true, decide_eq_true_eq])
    (by
      have hE := kas_thE; have hdst := kas_thDst
      have hD := budget_comp_linear kas_hD_inSpace hE; have hD1 := budget_natSucc hD
      have hW := budget_comp_linear kas_hWimm_inSpace hE
      have hfull := budget_ite (budget_natIsZero hE) (budget_const (encB := encBool) false)
        (budget_ite (budget_boolAnd (budget_natLe hW hdst)
            (budget_natLt hdst (budget_natAdd hW
              (budget_natMul (budget_natMul hE hD1) (budget_const (encB := encNat) 2)))))
          (budget_natEq (budget_natMod (budget_natSub hdst hW) (budget_const (encB := encNat) 2))
            (budget_const (encB := encNat) 1))
          (budget_const (encB := encBool) false))
      refine hfull.of_enc_eq fun x => congrArg encBool ?_
      dsimp only [kasS11cNeg_eq]; simp only [Bool.and_eq_true, decide_eq_true_eq])

/-- Kasteleyn stage `S11d` uniform `TC^1` block specification. -/
@[expose] def kasS11dUniform : UniformBlockSpec encNat kasWidth :=
  UniformBlockSpec.oneLayer (encB := encNat) kasWidth kasS11dWW kasS11dTh (fun _ _ => false)
    (fun _ => 2) kasS11d_fanIn kas_hWtot_inSpace (budget_const (encB := encNat) 2)
    (by
      have hE := kas_wwE; have hdst := kas_wwDst; have hsrc := kas_wwSrc
      have hD := budget_comp_linear kas_hD_inSpace hE; have hD1 := budget_natSucc hD
      have hW := budget_comp_linear kas_hWimm_inSpace hE
      have hrel := budget_natSub hdst hW
      have hc := budget_natMod hrel hD1
      have hsum := budget_natAdd
        (budget_ite (budget_natEq hsrc (budget_natAdd hW
            (budget_natMul hrel (budget_const (encB := encNat) 2))))
          (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0))
        (budget_ite (budget_natEq hsrc (budget_natSucc (budget_natAdd hW
            (budget_natMul hrel (budget_const (encB := encNat) 2)))))
          (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0))
      have hfull := budget_ite (budget_natIsZero hE) (budget_const (encB := encNat) 0)
        (budget_ite (budget_boolAnd (budget_natLe hW hdst)
            (budget_natLt hdst (budget_natAdd hW (budget_natMul hE hD1))))
          (budget_ite (budget_natEq (budget_natMod hc (budget_const (encB := encNat) 2))
              (budget_const (encB := encNat) 1))
            hsum (budget_const (encB := encNat) 0))
          (budget_const (encB := encNat) 0))
      refine hfull.of_enc_eq fun x => congrArg encNat ?_
      dsimp only [kasS11dWW_eq]; simp only [Bool.and_eq_true, decide_eq_true_eq])
    (by
      have hE := kas_thE; have hdst := kas_thDst
      have hD := budget_comp_linear kas_hD_inSpace hE; have hD1 := budget_natSucc hD
      have hW := budget_comp_linear kas_hWimm_inSpace hE
      have hfull := budget_ite (budget_natIsZero hE) (budget_const (encB := encNat) 1)
        (budget_ite (budget_boolAnd (budget_natLe hW hdst)
            (budget_natLt hdst (budget_natAdd hW (budget_natMul hE hD1))))
          (budget_ite (budget_natEq (budget_natMod (budget_natMod (budget_natSub hdst hW) hD1)
              (budget_const (encB := encNat) 2)) (budget_const (encB := encNat) 1))
            (budget_const (encB := encNat) 2) (budget_const (encB := encNat) 1))
          (budget_const (encB := encNat) 1))
      refine hfull.of_enc_eq fun x => congrArg encNat ?_
      dsimp only [kasS11dTh_eq]; simp only [Bool.and_eq_true, decide_eq_true_eq])
    (budget_const (encB := encBool) false)

/-- Kasteleyn stage `S11e` uniform `TC^1` block specification. -/
@[expose] def kasS11eUniform : UniformBlockSpec encNat kasWidth :=
  UniformBlockSpec.oneLayer (encB := encNat) kasWidth kasS11eWW (fun _ _ => 1) (fun _ _ => false)
    (fun Ecap => kasD Ecap + 1) kasS11e_fanIn kas_hWtot_inSpace (budget_natSucc kas_hD_inSpace)
    (by
      have hE := kas_wwE; have hdst := kas_wwDst; have hsrc := kas_wwSrc
      have hD := budget_comp_linear kas_hD_inSpace hE; have hD1 := budget_natSucc hD
      have hW := budget_comp_linear kas_hWimm_inSpace hE
      have hbase := budget_natAdd hW (budget_natMul hdst hD1)
      have hfull := budget_ite (budget_natIsZero hE) (budget_const (encB := encNat) 0)
        (budget_ite (budget_natLt hdst hE)
          (budget_ite (budget_boolAnd (budget_natLe hbase hsrc)
              (budget_natLt hsrc (budget_natAdd hbase hD1)))
            (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0))
          (budget_const (encB := encNat) 0))
      refine hfull.of_enc_eq fun x => congrArg encNat ?_
      dsimp only [kasS11eWW_eq]; simp only [Bool.and_eq_true, decide_eq_true_eq])
    (budget_const (encB := encNat) 1) (budget_const (encB := encBool) false)

/-- Complete logspace-uniform `UniformBlockSpec` for `kasteleynOriBlock`. -/
@[expose] def kasteleynOriUniformBlock : UniformBlockSpec encNat kasWidth :=
  (((((((((((((((((((((((kasS1Uniform.seq kasImmUniform).seq kasS3aUniform).seq
    kasS3bUniform).seq kasS4aUniform).seq kasS4bUniform).seq kasS4cUniform).seq
    kasImmUniform).seq kasS6aUniform).seq kasS6bUniform).seq kasS6cUniform).seq
    kasS6dUniform).seq kasS7aUniform).seq kasS7bUniform).seq kasS8aUniform).seq
    kasS8bUniform).seq kasS8cUniform).seq kasS8dUniform).seq kasS8eUniform).seq
    kasImmUniform).seq kasS11aUniform).seq kasS11bUniform).seq kasS11cUniform).seq
    kasS11dUniform).seq kasS11eUniform

theorem kasteleynOriUniformBlock_block (Ecap : ℕ) :
    kasteleynOriUniformBlock.block Ecap = kasteleynOriBlock Ecap := by
  dsimp only [kasteleynOriUniformBlock, kasteleynOriBlock_eq, UniformBlockSpec.seq_block]
  repeat refine congrArg₂ LayeredBlock.seq ?_ rfl
  rfl

end KasUniform

end Papers.arxiv_2512_09374
