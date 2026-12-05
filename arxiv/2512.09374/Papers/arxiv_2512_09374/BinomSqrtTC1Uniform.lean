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

public import Papers.arxiv_2512_09374.BinomSqrtTC1
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Tactic.Linarith

/-!
# Logspace Uniformity of `binomSqrtBlock`

Constructs the logspace-uniform `UniformBlockSpec` (`binomSqrtUniformBlock`) for the 10-stage
binomial square-root threshold block `binomSqrtBlock`.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpace
  Cslib.Complexity

/-! ### 3. Logspace Uniformity (`binomSqrtUniformBlock`) -/

section SqrtUniform

/-- Parameter pair `(p, D)` for `binomSqrtUniformBlock`. -/
abbrev Param2 := ℕ × ℕ

/-- Encoding of `Param2 = ℕ × ℕ`. -/
@[expose] def encParam2 : Param2 ↪ List Bool := encPair encNat encNat

theorem sqrtLog_inO_encParam2 :
    (fun t : Param2 => sqrtLog t.2) ≼ (fun t => (encParam2 t).length) := by
  refine ⟨4, fun t => ?_⟩
  have h1 := nat_log2_le_of_le_pow_size (t.2 + 1)
  have h2 : (encNat (t.2 + 1)).length ≤ (encNat t.2).length + 1 := by
    rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
    have hlt : t.2 + 1 < 2 ^ (t.2.size + 1) := by
      have := Nat.lt_size_self t.2
      have hpow : 1 ≤ 2 ^ t.2.size := Nat.one_le_two_pow
      rw [pow_add]; nlinarith
    exact Nat.size_le.mpr hlt
  have h3 : (encNat t.2).length ≤ (encParam2 t).length := by
    simp only [encParam2, length_encPair]; omega
  dsimp only [sqrtLog_eq]; omega

theorem sq_hp_inSpace :
    ComputableInSpace (fun t : Param2 => t.1) encParam2 encNat (fun t => (encParam2 t).length) :=
  ComputableInSpace.fst encNat encNat

theorem sq_hD_inSpace :
    ComputableInSpace (fun t : Param2 => t.2) encParam2 encNat (fun t => (encParam2 t).length) :=
  ComputableInSpace.snd encNat encNat

theorem sq_hD1_inSpace :
    ComputableInSpace (fun t : Param2 => t.2 + 1) encParam2 encNat
      (fun t => (encParam2 t).length) :=
  budget_natSucc sq_hD_inSpace

theorem sq_hL_inSpace :
    ComputableInSpace (fun t : Param2 => sqrtLog t.2) encParam2 encNat
      (fun t => (encParam2 t).length) :=
  budget_natSucc (budget_natLog2 sq_hD1_inSpace)

theorem sq_h2L_inSpace :
    ComputableInSpace (fun t : Param2 => 2 ^ sqrtLog t.2) encParam2 encNat
      (fun t => (encParam2 t).length) :=
  budget_twoPow sq_hL_inSpace sqrtLog_inO_encParam2

theorem sq_hWimm_inSpace :
    ComputableInSpace (fun t : Param2 => sqrtWimm t.1 t.2) encParam2 encNat
      (fun t => (encParam2 t).length) :=
  budget_natSucc (budget_natMul (budget_natMul
    (budget_natMul (budget_const (encB := encNat) 2) sq_h2L_inSpace)
    (budget_natPow (budget_natSucc sq_hD1_inSpace) 3))
    (budget_natPow (budget_natSucc sq_hp_inSpace) 2))

theorem sq_hMs_inSpace :
    ComputableInSpace (fun t : Param2 => sqrtMsum t.1 t.2) encParam2 encNat
      (fun t => (encParam2 t).length) :=
  budget_natSucc (budget_natMul sq_hD1_inSpace sq_hp_inSpace)

theorem sq_hWP_inSpace :
    ComputableInSpace (fun t : Param2 => sqrtWP t.1 t.2) encParam2 encNat
      (fun t => (encParam2 t).length) :=
  budget_natMul (budget_natSucc (budget_natMul (budget_const (encB := encNat) 3) sq_hD_inSpace))
    sq_hp_inSpace

theorem sq_hWtot_inSpace :
    ComputableInSpace (fun t : Param2 => binomSqrtWidth t.1 t.2) encParam2 encNat
      (fun t => (encParam2 t).length) :=
  budget_natAdd sq_hD1_inSpace (budget_natMul sq_hD1_inSpace sq_hWimm_inSpace)

theorem sq_hwwP : ComputableInSpace (fun x : Param2 × ℕ × ℕ => x.1)
    (encPair encParam2 (encPair encNat encNat)) encParam2
    (fun x => (encPair encParam2 (encPair encNat encNat) x).length) :=
  ComputableInSpace.fst encParam2 (encPair encNat encNat)

theorem sq_hwwDst : ComputableInSpace (fun x : Param2 × ℕ × ℕ => x.2.1)
    (encPair encParam2 (encPair encNat encNat)) encNat
    (fun x => (encPair encParam2 (encPair encNat encNat) x).length) :=
  budget_comp_linear (ComputableInSpace.fst encNat encNat)
    (ComputableInSpace.snd encParam2 (encPair encNat encNat))

theorem sq_hwwSrc : ComputableInSpace (fun x : Param2 × ℕ × ℕ => x.2.2)
    (encPair encParam2 (encPair encNat encNat)) encNat
    (fun x => (encPair encParam2 (encPair encNat encNat) x).length) :=
  budget_comp_linear (ComputableInSpace.snd encNat encNat)
    (ComputableInSpace.snd encParam2 (encPair encNat encNat))

theorem sq_hthP : ComputableInSpace (fun x : Param2 × ℕ => x.1)
    (encPair encParam2 encNat) encParam2 (fun x => (encPair encParam2 encNat x).length) :=
  ComputableInSpace.fst encParam2 encNat

theorem sq_hthDst : ComputableInSpace (fun x : Param2 × ℕ => x.2)
    (encPair encParam2 encNat) encNat (fun x => (encPair encParam2 encNat x).length) :=
  ComputableInSpace.snd encParam2 encNat

/-- Stage 1 uniform block for `binomSqrtBlock`. -/
@[expose] def sqStage1Uniform : UniformBlockSpec encParam2 (fun t => binomSqrtWidth t.1 t.2) :=
  UniformBlockSpec.oneLayer (encB := encParam2) (fun t : Param2 => binomSqrtWidth t.1 t.2)
    (fun t => sq1WW t.1 t.2) (fun t => sq1Th t.1 t.2) (fun t => sq1Neg t.1 t.2)
    (fun _ => 1) (fun t => sq1_fanIn t.1 t.2) sq_hWtot_inSpace (budget_const (encB := encNat) 1)
    (by
      have hwwP := sq_hwwP; have hwwDst := sq_hwwDst; have hwwSrc := sq_hwwSrc
      have hp' := budget_comp_linear sq_hp_inSpace hwwP
      have hD' := budget_comp_linear sq_hD_inSpace hwwP
      have hwp' := budget_comp_linear sq_hWP_inSpace hwwP
      have h3D1 := budget_natSucc (budget_natMul (budget_const (encB := encNat) 3) hD')
      have hfull := budget_ite (budget_natLt hp' (budget_const (encB := encNat) 2))
        (budget_const (encB := encNat) 0)
        (budget_ite (budget_natLt hwwDst hwp')
          (budget_ite (budget_natEq hwwSrc hwwDst)
            (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0))
          (budget_ite (budget_natLt hwwDst (budget_natAdd hwp' h3D1))
            (budget_ite (budget_natEq hwwSrc (budget_natMul (budget_natSub hwwDst hwp') hp'))
              (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0))
            (budget_const (encB := encNat) 0)))
      refine hfull.of_enc_eq fun x => congrArg encNat ?_
      dsimp only [sq1WW_eq]; simp only [decide_eq_true_eq])
    (by
      refine (budget_const (encB := encNat) 1).of_enc_eq fun x => congrArg encNat ?_
      dsimp only [sq1Th_eq]; simp)
    (by
      have hthP := sq_hthP; have hthDst := sq_hthDst
      have hp' := budget_comp_linear sq_hp_inSpace hthP
      have hD' := budget_comp_linear sq_hD_inSpace hthP
      have hwp' := budget_comp_linear sq_hWP_inSpace hthP
      have h3D1 := budget_natSucc (budget_natMul (budget_const (encB := encNat) 3) hD')
      have hfull := budget_ite (budget_natLt hp' (budget_const (encB := encNat) 2))
        (budget_const (encB := encBool) false)
        (budget_boolAnd (budget_natLe hwp' hthDst)
          (budget_natLt hthDst (budget_natAdd hwp' h3D1)))
      refine hfull.of_enc_eq fun x => congrArg encBool ?_
      dsimp only [sq1Neg_eq]; simp only [decide_eq_true_eq]
      by_cases h : x.1.1 < 2 <;> simp [h])

/-- Stage 2 uniform block for `binomSqrtBlock`. -/
@[expose] def sqStage2Uniform : UniformBlockSpec encParam2 (fun t => binomSqrtWidth t.1 t.2) :=
  UniformBlockSpec.oneLayer (encB := encParam2) (fun t : Param2 => binomSqrtWidth t.1 t.2)
    (fun t => sq2WW t.1 t.2) (fun t => sq2Th t.1 t.2) (fun _ _ => false)
    (fun t => 2 * t.2 + 2) (fun t => sq2_fanIn t.1 t.2) sq_hWtot_inSpace
    (budget_natAdd (budget_natMul (budget_const (encB := encNat) 2) sq_hD_inSpace)
      (budget_const (encB := encNat) 2))
    (by
      have hwwP := sq_hwwP; have hwwDst := sq_hwwDst; have hwwSrc := sq_hwwSrc
      have hp' := budget_comp_linear sq_hp_inSpace hwwP
      have hD1' := budget_comp_linear sq_hD1_inSpace hwwP
      have hwp' := budget_comp_linear sq_hWP_inSpace hwwP
      have h2d := budget_natMul (budget_const (encB := encNat) 2) hwwDst
      have hbr1 := budget_natAdd
        (budget_ite (budget_boolAnd (budget_natLt hwwSrc (budget_natMul h2d hp'))
            (budget_natIsZero (budget_natMod hwwSrc hp')))
          (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0))
        (budget_ite (budget_natEq hwwSrc (budget_natAdd hwp' h2d))
          (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0))
      have hbr2 := budget_ite (budget_natEq hwwSrc (budget_natSub hwwDst hD1'))
        (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0)
      have hfull := budget_ite (budget_natLt hp' (budget_const (encB := encNat) 2))
        (budget_const (encB := encNat) 0)
        (budget_ite (budget_natLt hwwDst hD1') hbr1
          (budget_ite (budget_natLt hwwDst (budget_natAdd hD1' hwp')) hbr2
            (budget_const (encB := encNat) 0)))
      refine hfull.of_enc_eq fun x => congrArg encNat ?_
      dsimp only [sq2WW_eq]; simp only [Bool.and_eq_true, decide_eq_true_eq])
    (by
      have hthP := sq_hthP; have hthDst := sq_hthDst
      have hp' := budget_comp_linear sq_hp_inSpace hthP
      have hD1' := budget_comp_linear sq_hD1_inSpace hthP
      have hfull := budget_ite (budget_natLt hp' (budget_const (encB := encNat) 2))
        (budget_const (encB := encNat) 1)
        (budget_ite (budget_natLt hthDst hD1')
          (budget_natSucc (budget_natMul (budget_const (encB := encNat) 2) hthDst))
          (budget_const (encB := encNat) 1))
      refine hfull.of_enc_eq fun x => congrArg encNat ?_
      dsimp only [sq2Th_eq]; simp only [decide_eq_true_eq])
    (budget_const (encB := encBool) false)

/-- Stage 3 uniform block for `binomSqrtBlock`. -/
@[expose] def sqStage3Uniform : UniformBlockSpec encParam2 (fun t => binomSqrtWidth t.1 t.2) :=
  UniformBlockSpec.oneLayer (encB := encParam2) (fun t : Param2 => binomSqrtWidth t.1 t.2)
    (fun t => sq3WW t.1 t.2) (fun t => sq3Th t.1 t.2) (fun _ _ => false)
    (fun _ => 3) (fun t => sq3_fanIn t.1 t.2) sq_hWtot_inSpace (budget_const (encB := encNat) 3)
    (by
      have hwwP := sq_hwwP; have hwwDst := sq_hwwDst; have hwwSrc := sq_hwwSrc
      have hp' := budget_comp_linear sq_hp_inSpace hwwP
      have hD1' := budget_comp_linear sq_hD1_inSpace hwwP
      have hQlim := budget_natAdd hD1'
        (budget_natMul (budget_natMul (budget_natMul hD1' hp') hD1') hp')
      have hrel := budget_natSub hwwDst hD1'
      have hc := budget_natMod hrel hp'; have hr1 := budget_natDiv hrel hp'
      have hj := budget_natMod hr1 hD1'; have hr2 := budget_natDiv hr1 hD1'
      have hc0 := budget_natMod hr2 hp'; have hd0 := budget_natDiv hr2 hp'
      have h2d0 := budget_natMul (budget_const (encB := encNat) 2) hd0
      have hsum3 := budget_natAdd
        (budget_natAdd
          (budget_ite (budget_natEq hwwSrc hd0)
            (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0))
          (budget_ite (budget_natEq hwwSrc (budget_natAdd (budget_natAdd hD1'
              (budget_natMul h2d0 hp')) hc0))
            (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0)))
        (budget_ite (budget_natEq hwwSrc (budget_natAdd (budget_natAdd hD1'
            (budget_natMul (budget_natAdd h2d0 hj) hp')) hc))
          (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0))
      have hbr2 := budget_ite
        (budget_boolAnd (budget_natLe (budget_const (encB := encNat) 1) hc0)
          (budget_natLe (budget_const (encB := encNat) 1) hj))
        hsum3 (budget_const (encB := encNat) 0)
      have hfull := budget_ite (budget_natLt hp' (budget_const (encB := encNat) 2))
        (budget_const (encB := encNat) 0)
        (budget_ite (budget_natLt hwwDst hD1')
          (budget_ite (budget_natEq hwwSrc hwwDst)
            (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0))
          (budget_ite (budget_natLt hwwDst hQlim) hbr2 (budget_const (encB := encNat) 0)))
      refine hfull.of_enc_eq fun x => congrArg encNat ?_
      dsimp only [sq3WW_eq]; simp only [Bool.and_eq_true, decide_eq_true_eq])
    (by
      have hthP := sq_hthP; have hthDst := sq_hthDst
      have hp' := budget_comp_linear sq_hp_inSpace hthP
      have hD1' := budget_comp_linear sq_hD1_inSpace hthP
      have hQlim := budget_natAdd hD1'
        (budget_natMul (budget_natMul (budget_natMul hD1' hp') hD1') hp')
      have hfull := budget_ite (budget_natLt hp' (budget_const (encB := encNat) 2))
        (budget_const (encB := encNat) 1)
        (budget_ite (budget_natLt hthDst hD1') (budget_const (encB := encNat) 1)
          (budget_ite (budget_natLt hthDst hQlim) (budget_const (encB := encNat) 3)
            (budget_const (encB := encNat) 1)))
      refine hfull.of_enc_eq fun x => congrArg encNat ?_
      dsimp only [sq3Th_eq]; simp only [decide_eq_true_eq])
    (budget_const (encB := encBool) false)

/-- Stage 4 uniform block for `binomSqrtBlock`. -/
@[expose] def sqStage4Uniform : UniformBlockSpec encParam2 (fun t => binomSqrtWidth t.1 t.2) :=
  UniformBlockSpec.oneLayer (encB := encParam2) (fun t : Param2 => binomSqrtWidth t.1 t.2)
    (fun t => sq4WW t.1 t.2) (fun t => sq4Th t.1 t.2) (fun _ _ => false)
    (fun t => (t.2 + 1) * t.1 ^ 2 + 1) (fun t => sq4_fanIn t.1 t.2) sq_hWtot_inSpace
    (budget_natSucc (budget_natMul sq_hD1_inSpace (budget_natPow sq_hp_inSpace 2)))
    (by
      have hwwP := sq_hwwP; have hwwDst := sq_hwwDst; have hwwSrc := sq_hwwSrc
      have hp' := budget_comp_linear sq_hp_inSpace hwwP
      have hD1' := budget_comp_linear sq_hD1_inSpace hwwP
      have hWimm' := budget_comp_linear sq_hWimm_inSpace hwwP
      have hWtot' := budget_comp_linear sq_hWtot_inSpace hwwP
      have hQlim := budget_natAdd hD1'
        (budget_natMul (budget_natMul (budget_natMul hD1' hp') hD1') hp')
      have hrel := budget_natSub hwwDst hD1'
      have hr := budget_natDiv hrel hWimm'; have hw := budget_natMod hrel hWimm'
      have hval := budget_natMod hw hp'; have hr1 := budget_natDiv hw hp'
      have hv := budget_natMod hr1 hD1'; have hr2 := budget_natDiv hr1 hD1'
      have hu := budget_natMod hr2 hD1'; have hq := budget_natDiv hr2 hD1'
      have hzw := budget_natAdd
        (budget_natAdd
          (budget_natMul hq (budget_natMul (budget_natMul hD1' hD1') hp'))
          (budget_natMul (budget_natAdd (budget_natMul hu hD1') hv) hp')) hval
      have hsrel := budget_natSub hwwSrc hD1'
      have hsc := budget_natMod hsrel hp'; have hs1 := budget_natDiv hsrel hp'
      have hsj := budget_natMod hs1 hD1'; have hs2 := budget_natDiv hs1 hD1'
      have hsc0 := budget_natMod hs2 hp'
      have hinv : ComputableInSpace (fun x : Param2 × ℕ × ℕ =>
          modInvNat x.1.1 ((x.2.2 - (x.1.2 + 1)) / x.1.1 / (x.1.2 + 1) % x.1.1))
          (encPair encParam2 (encPair encNat encNat)) encNat
          (fun x => (encPair encParam2 (encPair encNat encNat) x).length) :=
        budget_modInvNat hp' hsc0 ⟨4, fun x => by
          have hle : (encNat ((x.2.2 - (x.1.2 + 1)) / x.1.1 / (x.1.2 + 1) % x.1.1)).length ≤
              (encNat x.1.1).length + (encNat x.2.2).length := by
            by_cases hp0' : x.1.1 = 0
            · rw [hp0', Nat.mod_zero]
              have hdiv0 : (x.2.2 - (x.1.2 + 1)) / 0 / (x.1.2 + 1) = 0 := by simp
              rw [hdiv0]; simp
            · have hlt := Nat.mod_lt ((x.2.2 - (x.1.2 + 1)) / x.1.1 / (x.1.2 + 1))
                (Nat.pos_of_ne_zero hp0')
              rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
              exact (Nat.size_le_size hlt.le).trans (Nat.le_add_right _ _)
          simp only [encParam2, length_encPair] at hle ⊢; omega⟩
      have hcondIn := budget_boolAnd (budget_natLe (budget_const (encB := encNat) 1) hsc0)
        (budget_boolAnd (budget_natEq hsj (budget_natSub hu hv))
          (budget_natEq (budget_natMod (budget_natMul hinv hsc) hp') hval))
      have hbrSrc := budget_ite
        (budget_boolAnd (budget_natLe hD1' hwwSrc) (budget_natLt hwwSrc hQlim))
        (budget_ite hcondIn (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0))
        (budget_const (encB := encNat) 0)
      have hcondDst := budget_boolAnd (budget_natLt hq hr)
        (budget_boolAnd (budget_natLt hv hu) (budget_natEq hw hzw))
      have hfull := budget_ite (budget_natLt hp' (budget_const (encB := encNat) 2))
        (budget_const (encB := encNat) 0)
        (budget_ite (budget_natLt hwwDst hD1')
          (budget_ite (budget_natEq hwwSrc hwwDst)
            (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0))
          (budget_ite (budget_natLt hwwDst hWtot')
            (budget_ite hcondDst hbrSrc (budget_const (encB := encNat) 0))
            (budget_const (encB := encNat) 0)))
      refine hfull.of_enc_eq fun x => congrArg encNat ?_
      simp only [sq4WW_eq, zmodMatWire_eq, Bool.and_eq_true, decide_eq_true_eq])
    (by
      have hthP := sq_hthP; have hthDst := sq_hthDst
      have hp' := budget_comp_linear sq_hp_inSpace hthP
      have hD1' := budget_comp_linear sq_hD1_inSpace hthP
      have hWimm' := budget_comp_linear sq_hWimm_inSpace hthP
      have hWtot' := budget_comp_linear sq_hWtot_inSpace hthP
      have h2L' := budget_comp_linear sq_h2L_inSpace hthP
      have hrel := budget_natSub hthDst hD1'
      have hr := budget_natDiv hrel hWimm'; have hw := budget_natMod hrel hWimm'
      have hval := budget_natMod hw hp'; have hr1 := budget_natDiv hw hp'
      have hv := budget_natMod hr1 hD1'; have hr2 := budget_natDiv hr1 hD1'
      have hu := budget_natMod hr2 hD1'; have hq := budget_natDiv hr2 hD1'
      have hzw := budget_natAdd
        (budget_natAdd
          (budget_natMul hq (budget_natMul (budget_natMul hD1' hD1') hp'))
          (budget_natMul (budget_natAdd (budget_natMul hu hD1') hv) hp')) hval
      have hbr := budget_ite (budget_natEq hw hzw)
        (budget_ite (budget_natLt hq hr)
          (budget_ite (budget_natLt hv hu) (budget_const (encB := encNat) 1)
            (budget_ite (budget_natIsZero hval)
              (budget_const (encB := encNat) 0) (budget_const (encB := encNat) 1)))
          (budget_ite (budget_natLt hq h2L')
            (budget_ite (budget_natEq hval (budget_ite (budget_natEq hu hv)
                (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0)))
              (budget_const (encB := encNat) 0) (budget_const (encB := encNat) 1))
            (budget_const (encB := encNat) 1)))
        (budget_const (encB := encNat) 1)
      have hfull := budget_ite (budget_natLt hp' (budget_const (encB := encNat) 2))
        (budget_const (encB := encNat) 1)
        (budget_ite (budget_natLt hthDst hD1') (budget_const (encB := encNat) 1)
          (budget_ite (budget_natLt hthDst hWtot') hbr (budget_const (encB := encNat) 1)))
      refine hfull.of_enc_eq fun x => congrArg encNat ?_
      simp only [sq4Th_eq, zmodMatWire_eq, decide_eq_true_eq]; congr)
    (budget_const (encB := encBool) false)

/-- Stage 5 inner IMM uniform block for `binomSqrtBlock`. -/
@[expose] def sqStage5ImmUniform :
    UniformBlockSpec (encPair encParam2 encNat) (fun q => sqrtWimm q.1.1 q.1.2) :=
  UniformBlockSpec.immZMod (encB := encPair encParam2 encNat)
    (fun q : Param2 × ℕ => q.1.1) (fun q => q.1.2 + 1) (fun q => sqrtLog q.1.2)
    (budget_comp_linear (g := fun t : Param2 => t.1) sq_hp_inSpace
      (ComputableInSpace.fst encParam2 encNat))
    (budget_comp_linear (g := fun t : Param2 => t.2 + 1) sq_hD1_inSpace
      (ComputableInSpace.fst encParam2 encNat))
    (budget_comp_linear (g := fun t : Param2 => sqrtLog t.2) sq_hL_inSpace
      (ComputableInSpace.fst encParam2 encNat))
    (by
      obtain ⟨c, hc⟩ := sqrtLog_inO_encParam2
      exact ⟨c, fun q => (hc q.1).trans (by simp only [length_encPair]; nlinarith)⟩)

/-- Stage 5 uniform block for `binomSqrtBlock`. -/
@[expose] def sqStage5Uniform : UniformBlockSpec encParam2 (fun t => binomSqrtWidth t.1 t.2) :=
  (UniformBlockSpec.parRep (encB := encParam2) (fun t : Param2 => t.2 + 1)
    (fun t => sqrtWimm t.1 t.2) (fun t => sqrtLog t.2 * 4)
    (fun t => immStepFanIn t.1 (t.2 + 1))
    sqStage5ImmUniform (fun _ _ => rfl) (fun _ _ => le_rfl)
    sq_hD1_inSpace sq_hWimm_inSpace (budget_natMul sq_hL_inSpace (budget_const (encB := encNat) 4))
    (budget_natAdd (budget_natAdd (budget_natMul sq_hD1_inSpace (budget_natPow sq_hp_inSpace 3))
      (budget_natMul sq_hD1_inSpace sq_hp_inSpace)) (budget_const (encB := encNat) 3))).shift
    (fun t => t.2 + 1) sq_hD1_inSpace

/-- Stage 6 uniform block for `binomSqrtBlock`. -/
@[expose] def sqStage6Uniform : UniformBlockSpec encParam2 (fun t => binomSqrtWidth t.1 t.2) :=
  UniformBlockSpec.oneLayer (encB := encParam2) (fun t : Param2 => binomSqrtWidth t.1 t.2)
    (fun t => sq6WW t.1 t.2) (fun t => sq6Th t.1 t.2) (fun t => sq6Neg t.1 t.2)
    (fun t => (t.2 + 1) * t.1 ^ 2 + 1) (fun t => sq6_fanIn t.1 t.2) sq_hWtot_inSpace
    (budget_natSucc (budget_natMul sq_hD1_inSpace (budget_natPow sq_hp_inSpace 2)))
    (by
      have hwwP := sq_hwwP; have hwwDst := sq_hwwDst; have hwwSrc := sq_hwwSrc
      have hp' := budget_comp_linear sq_hp_inSpace hwwP
      have hD1' := budget_comp_linear sq_hD1_inSpace hwwP
      have hWimm' := budget_comp_linear sq_hWimm_inSpace hwwP
      have hMs' := budget_comp_linear sq_hMs_inSpace hwwP
      have hWtot' := budget_comp_linear sq_hWtot_inSpace hwwP
      have hClim := budget_natAdd hD1'
        (budget_natMul (budget_natMul hD1' hMs') (budget_const (encB := encNat) 2))
      have hu := budget_natDiv (budget_natDiv (budget_natSub hwwDst hD1')
        (budget_const (encB := encNat) 2)) hMs'
      have hsrel := budget_natSub hwwSrc hD1'
      have hr := budget_natDiv hsrel hWimm'; have hsw := budget_natMod hsrel hWimm'
      have hv := budget_natMod hsw hp'
      have hzw := budget_natAdd (budget_natMul (budget_natMul hu hD1') hp') hv
      have hbh : ComputableInSpace (fun x : Param2 × ℕ × ℕ =>
          binomHalfNat x.1.1 ((x.2.2 - (x.1.2 + 1)) / sqrtWimm x.1.1 x.1.2))
          (encPair encParam2 (encPair encNat encNat)) encNat
          (fun x => (encPair encParam2 (encPair encNat encNat) x).length) :=
        budget_binomHalfNat hp' hr ⟨4, fun x => by
          have hle : (encNat ((x.2.2 - (x.1.2 + 1)) / sqrtWimm x.1.1 x.1.2)).length ≤
              (encNat x.2.2).length := by
            rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
            exact Nat.size_le_size ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
          simp only [encParam2, length_encPair] at hle ⊢; omega⟩
      have hbr := budget_ite
        (budget_boolAnd (budget_natLe hD1' hwwSrc) (budget_natLt hwwSrc hWtot'))
        (budget_ite (budget_boolAnd (budget_natLt hr hD1') (budget_natEq hsw hzw))
          (budget_natMod (budget_natMul hbh hv) hp') (budget_const (encB := encNat) 0))
        (budget_const (encB := encNat) 0)
      have hfull := budget_ite (budget_natLt hp' (budget_const (encB := encNat) 2))
        (budget_const (encB := encNat) 0)
        (budget_ite (budget_natLt hwwDst hD1')
          (budget_ite (budget_natEq hwwSrc hwwDst)
            (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0))
          (budget_ite (budget_natLt hwwDst hClim) hbr (budget_const (encB := encNat) 0)))
      refine hfull.of_enc_eq fun x => congrArg encNat ?_
      dsimp only [sq6WW_eq, zmodMatWire_eq]
      simp only [Bool.and_eq_true, decide_eq_true_eq, zero_mul, zero_add, add_zero])
    (by
      have hthP := sq_hthP; have hthDst := sq_hthDst
      have hp' := budget_comp_linear sq_hp_inSpace hthP
      have hD1' := budget_comp_linear sq_hD1_inSpace hthP
      have hMs' := budget_comp_linear sq_hMs_inSpace hthP
      have hClim := budget_natAdd hD1'
        (budget_natMul (budget_natMul hD1' hMs') (budget_const (encB := encNat) 2))
      have hrel := budget_natSub hthDst hD1'
      have hside := budget_natMod hrel (budget_const (encB := encNat) 2)
      have hval := budget_natMod (budget_natDiv hrel (budget_const (encB := encNat) 2)) hMs'
      have hfull := budget_ite (budget_natLt hp' (budget_const (encB := encNat) 2))
        (budget_const (encB := encNat) 1)
        (budget_ite (budget_natLt hthDst hD1') (budget_const (encB := encNat) 1)
          (budget_ite (budget_natLt hthDst hClim)
            (budget_ite (budget_natIsZero hside) hval (budget_natSucc hval))
            (budget_const (encB := encNat) 1)))
      refine hfull.of_enc_eq fun x => congrArg encNat ?_
      dsimp only [sq6Th_eq]; simp only [decide_eq_true_eq])
    (by
      have hthP := sq_hthP; have hthDst := sq_hthDst
      have hp' := budget_comp_linear sq_hp_inSpace hthP
      have hD1' := budget_comp_linear sq_hD1_inSpace hthP
      have hMs' := budget_comp_linear sq_hMs_inSpace hthP
      have hClim := budget_natAdd hD1'
        (budget_natMul (budget_natMul hD1' hMs') (budget_const (encB := encNat) 2))
      have hfull := budget_ite (budget_natLt hp' (budget_const (encB := encNat) 2))
        (budget_const (encB := encBool) false)
        (budget_ite (budget_boolAnd (budget_natLe hD1' hthDst) (budget_natLt hthDst hClim))
          (budget_natEq (budget_natMod (budget_natSub hthDst hD1')
            (budget_const (encB := encNat) 2)) (budget_const (encB := encNat) 1))
          (budget_const (encB := encBool) false))
      refine hfull.of_enc_eq fun x => congrArg encBool ?_
      dsimp only [sq6Neg_eq]; simp only [Bool.and_eq_true, decide_eq_true_eq])

/-- Stage 7 uniform block for `binomSqrtBlock`. -/
@[expose] def sqStage7Uniform : UniformBlockSpec encParam2 (fun t => binomSqrtWidth t.1 t.2) :=
  UniformBlockSpec.oneLayer (encB := encParam2) (fun t : Param2 => binomSqrtWidth t.1 t.2)
    (fun t => sq7WW t.1 t.2) (fun t => sq7Th t.1 t.2) (fun _ _ => false)
    (fun _ => 2) (fun t => sq7_fanIn t.1 t.2) sq_hWtot_inSpace (budget_const (encB := encNat) 2)
    (by
      have hwwP := sq_hwwP; have hwwDst := sq_hwwDst; have hwwSrc := sq_hwwSrc
      have hp' := budget_comp_linear sq_hp_inSpace hwwP
      have hD1' := budget_comp_linear sq_hD1_inSpace hwwP
      have hMs' := budget_comp_linear sq_hMs_inSpace hwwP
      have hElim := budget_natAdd hD1' (budget_natMul hD1' hMs')
      have h2r := budget_natMul (budget_const (encB := encNat) 2) (budget_natSub hwwDst hD1')
      have hbase := budget_natAdd hD1' h2r
      have hbr := budget_natAdd
        (budget_ite (budget_natEq hwwSrc hbase)
          (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0))
        (budget_ite (budget_natEq hwwSrc (budget_natSucc hbase))
          (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0))
      have hfull := budget_ite (budget_natLt hp' (budget_const (encB := encNat) 2))
        (budget_const (encB := encNat) 0)
        (budget_ite (budget_natLt hwwDst hD1')
          (budget_ite (budget_natEq hwwSrc hwwDst)
            (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0))
          (budget_ite (budget_natLt hwwDst hElim) hbr (budget_const (encB := encNat) 0)))
      refine hfull.of_enc_eq fun x => congrArg encNat ?_
      dsimp only [sq7WW_eq]; simp only [decide_eq_true_eq])
    (by
      have hthP := sq_hthP; have hthDst := sq_hthDst
      have hp' := budget_comp_linear sq_hp_inSpace hthP
      have hD1' := budget_comp_linear sq_hD1_inSpace hthP
      have hMs' := budget_comp_linear sq_hMs_inSpace hthP
      have hElim := budget_natAdd hD1' (budget_natMul hD1' hMs')
      have hfull := budget_ite (budget_natLt hp' (budget_const (encB := encNat) 2))
        (budget_const (encB := encNat) 1)
        (budget_ite (budget_natLt hthDst hD1') (budget_const (encB := encNat) 1)
          (budget_ite (budget_natLt hthDst hElim) (budget_const (encB := encNat) 2)
            (budget_const (encB := encNat) 1)))
      refine hfull.of_enc_eq fun x => congrArg encNat ?_
      dsimp only [sq7Th_eq]; simp only [decide_eq_true_eq])
    (budget_const (encB := encBool) false)

/-- Stage 8 uniform block for `binomSqrtBlock`. -/
@[expose] def sqStage8Uniform : UniformBlockSpec encParam2 (fun t => binomSqrtWidth t.1 t.2) :=
  UniformBlockSpec.oneLayer (encB := encParam2) (fun t : Param2 => binomSqrtWidth t.1 t.2)
    (fun t => sq8WW t.1 t.2) (fun _ _ => 1) (fun _ _ => false)
    (fun t => sqrtMsum t.1 t.2 + 1) (fun t => sq8_fanIn t.1 t.2) sq_hWtot_inSpace
    (budget_natSucc sq_hMs_inSpace)
    (by
      have hwwP := sq_hwwP; have hwwDst := sq_hwwDst; have hwwSrc := sq_hwwSrc
      have hp' := budget_comp_linear sq_hp_inSpace hwwP
      have hD1' := budget_comp_linear sq_hD1_inSpace hwwP
      have hMs' := budget_comp_linear sq_hMs_inSpace hwwP
      have hElim := budget_natAdd hD1' (budget_natMul hD1' hMs')
      have hu := budget_natSub hwwDst hD1'
      have hsrel := budget_natSub hwwSrc hD1'
      have hcond := budget_boolAnd (budget_natEq (budget_natDiv hsrel hMs') hu)
        (budget_boolNot (budget_natIsZero (budget_natMod (budget_natMod hsrel hMs') hp')))
      have hbr := budget_ite
        (budget_boolAnd (budget_natLe hD1' hwwSrc) (budget_natLt hwwSrc hElim))
        (budget_ite hcond (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0))
        (budget_const (encB := encNat) 0)
      have hfull := budget_ite (budget_natLt hp' (budget_const (encB := encNat) 2))
        (budget_const (encB := encNat) 0)
        (budget_ite (budget_natLt hwwDst hD1')
          (budget_ite (budget_natEq hwwSrc hwwDst)
            (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0))
          (budget_ite (budget_natLt hwwDst (budget_natAdd hD1' hD1')) hbr
            (budget_const (encB := encNat) 0)))
      refine hfull.of_enc_eq fun x => congrArg encNat ?_
      dsimp only [sq8WW_eq]
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not])
    (budget_const (encB := encNat) 1) (budget_const (encB := encBool) false)

/-- Stage 9 uniform block for `binomSqrtBlock`. -/
@[expose] def sqStage9Uniform : UniformBlockSpec encParam2 (fun t => binomSqrtWidth t.1 t.2) :=
  UniformBlockSpec.oneLayer (encB := encParam2) (fun t : Param2 => binomSqrtWidth t.1 t.2)
    (fun t => sq9WW t.1 t.2) (fun t => sq9Th t.1 t.2) (fun _ _ => false)
    (fun _ => 2) (fun t => sq9_fanIn t.1 t.2) sq_hWtot_inSpace (budget_const (encB := encNat) 2)
    (by
      have hwwP := sq_hwwP; have hwwDst := sq_hwwDst; have hwwSrc := sq_hwwSrc
      have hp' := budget_comp_linear sq_hp_inSpace hwwP
      have hD1' := budget_comp_linear sq_hD1_inSpace hwwP
      have hk := budget_natDiv hwwDst hD1'; have hd0 := budget_natMod hwwDst hD1'
      have hsum2 := budget_natAdd
        (budget_ite (budget_natEq hwwSrc hd0)
          (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0))
        (budget_ite (budget_natEq hwwSrc (budget_natAdd hD1' (budget_natSub hk hd0)))
          (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0))
      have hfull := budget_ite (budget_natLt hp' (budget_const (encB := encNat) 2))
        (budget_const (encB := encNat) 0)
        (budget_ite (budget_natLt hwwDst (budget_natMul hD1' hD1'))
          (budget_ite (budget_natLe hd0 hk) hsum2 (budget_const (encB := encNat) 0))
          (budget_const (encB := encNat) 0))
      refine hfull.of_enc_eq fun x => congrArg encNat ?_
      dsimp only [sq9WW_eq]; simp only [decide_eq_true_eq])
    (by
      have hthP := sq_hthP; have hthDst := sq_hthDst
      have hp' := budget_comp_linear sq_hp_inSpace hthP
      have hD1' := budget_comp_linear sq_hD1_inSpace hthP
      have hfull := budget_ite (budget_natLt hp' (budget_const (encB := encNat) 2))
        (budget_const (encB := encNat) 1)
        (budget_ite (budget_natLt hthDst (budget_natMul hD1' hD1'))
          (budget_const (encB := encNat) 2) (budget_const (encB := encNat) 1))
      refine hfull.of_enc_eq fun x => congrArg encNat ?_
      dsimp only [sq9Th_eq]; simp only [decide_eq_true_eq])
    (budget_const (encB := encBool) false)

/-- Stage 10 uniform block for `binomSqrtBlock`. -/
@[expose] def sqStage10Uniform : UniformBlockSpec encParam2 (fun t => binomSqrtWidth t.1 t.2) :=
  UniformBlockSpec.oneLayer (encB := encParam2) (fun t : Param2 => binomSqrtWidth t.1 t.2)
    (fun t => sq10WW t.1 t.2) (fun _ _ => 1) (fun _ _ => false)
    (fun t => t.2 + 1) (fun t => sq10_fanIn t.1 t.2) sq_hWtot_inSpace sq_hD1_inSpace
    (by
      have hwwP := sq_hwwP; have hwwDst := sq_hwwDst; have hwwSrc := sq_hwwSrc
      have hp' := budget_comp_linear sq_hp_inSpace hwwP
      have hD1' := budget_comp_linear sq_hD1_inSpace hwwP
      have hcond := budget_boolAnd (budget_natLt hwwSrc (budget_natMul hD1' hD1'))
        (budget_boolAnd (budget_natEq (budget_natDiv hwwSrc hD1') hwwDst)
          (budget_natLe (budget_natMod hwwSrc hD1') hwwDst))
      have hfull := budget_ite (budget_natLt hp' (budget_const (encB := encNat) 2))
        (budget_const (encB := encNat) 0)
        (budget_ite (budget_natLt hwwDst hD1')
          (budget_ite hcond (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0))
          (budget_const (encB := encNat) 0))
      refine hfull.of_enc_eq fun x => congrArg encNat ?_
      dsimp only [sq10WW_eq]; simp only [Bool.and_eq_true, decide_eq_true_eq])
    (budget_const (encB := encNat) 1) (budget_const (encB := encBool) false)

/-- Complete logspace-uniform `UniformBlockSpec` for `binomSqrtBlock`. -/
@[expose] def binomSqrtUniformBlock :
    UniformBlockSpec encParam2 (fun t => binomSqrtWidth t.1 t.2) :=
  ((((((((sqStage1Uniform.seq sqStage2Uniform).seq sqStage3Uniform).seq sqStage4Uniform).seq
    sqStage5Uniform).seq sqStage6Uniform).seq sqStage7Uniform).seq sqStage8Uniform).seq
    sqStage9Uniform).seq sqStage10Uniform

theorem binomSqrtUniformBlock_block (t : Param2) :
    binomSqrtUniformBlock.block t = binomSqrtBlock t.1 t.2 := by
  dsimp only [binomSqrtUniformBlock, binomSqrtBlock_eq, UniformBlockSpec.seq_block]
  repeat refine congrArg₂ LayeredBlock.seq ?_ rfl
  rfl

end SqrtUniform

end Papers.arxiv_2512_09374
