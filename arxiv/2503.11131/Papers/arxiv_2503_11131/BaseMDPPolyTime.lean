module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay Bhattiprolu, Venkatesan Guruswami,
   Xuandi Ren, "PCP-free APX-Hardness of Nearest Codeword and Minimum Distance",
   arXiv:2503.11131, https://arxiv.org/abs/2503.11131. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import Papers.arxiv_2503_11131.BalancedCodePolyTime
public import Papers.arxiv_2503_11131.BaseMDPReduction

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-!
# Polynomial-Time Certificate for the Base MDP Reduction (`arXiv:2503.11131`)

This module proves that the base reduction `quadEqToBaseDistMDP F` of Section 4 and Appendix B of
`arXiv:2503.11131` is computable in deterministic polynomial time, yielding the Karp reduction
`polyTimeReducible_distHomQuadEq_baseDistGapMDP`.
-/

public section

namespace Papers.arxiv_2503_11131

open Turing.MultiTapeTM ComputableInPolyTime

private theorem computableInPolyTime_padQuadRow (F : Type) [Field F] [Finite F] :
    ComputableInPolyTime (fun p : ℕ × List (List F) => padQuadRow p.1 p.2)
      (encPair encUnary (encList (encList (encFinite F)))) (encList (encFinite F)) := by
  let encVec := encList (encFinite F)
  let encMat := encList encVec
  let encIn := encPair encUnary encMat
  let enc1 := encPair encIn encUnary
  let enc2 := encPair enc1 encUnary
  have hn' : ComputableInPolyTime (fun p : ℕ × List (List F) => p.1 + 2) encIn encUnary :=
    unary_add.comp ((fst encUnary encMat).prod (const 2))
  have hres : ComputableInPolyTime
      (fun p : ℕ × List (List F) =>
        (List.range (p.1 + 2)).flatMap fun i =>
          (List.range (p.1 + 2)).map fun j =>
            if i < p.1 ∧ j < p.1 then (p.2.getD i []).getD j 0 else 0)
      encIn encVec := by
    refine flatMapWithInput (range.comp hn') ?_
    refine mapWithInput (range.comp (hn'.comp (fst encIn encUnary))) ?_
    have hn : ComputableInPolyTime (fun t : ((ℕ × List (List F)) × ℕ) × ℕ => t.1.1.1)
        enc2 encUnary := (fst encUnary encMat).comp ((fst encIn encUnary).comp (fst enc1 encUnary))
    have hM : ComputableInPolyTime (fun t : ((ℕ × List (List F)) × ℕ) × ℕ => t.1.1.2)
        enc2 encMat := (snd encUnary encMat).comp ((fst encIn encUnary).comp (fst enc1 encUnary))
    have hi : ComputableInPolyTime (fun t : ((ℕ × List (List F)) × ℕ) × ℕ => t.1.2)
        enc2 encUnary := (snd encIn encUnary).comp (fst enc1 encUnary)
    have hj : ComputableInPolyTime (fun t : ((ℕ × List (List F)) × ℕ) × ℕ => t.2)
        enc2 encUnary := snd enc1 encUnary
    have hcond : ComputableInPolyTime
        (fun t : ((ℕ × List (List F)) × ℕ) × ℕ =>
          decide (t.1.2 < t.1.1.1) && decide (t.2 < t.1.1.1))
        enc2 encBool :=
      bool_and.comp ((unary_lt.comp (hi.prod hn)).prod (unary_lt.comp (hj.prod hn)))
    have hrow : ComputableInPolyTime
        (fun t : ((ℕ × List (List F)) × ℕ) × ℕ => t.1.1.2.getD t.1.2 [])
        enc2 encVec :=
      listGetDWithInput hM hi []
    have hentry : ComputableInPolyTime
        (fun t : ((ℕ × List (List F)) × ℕ) × ℕ => (t.1.1.2.getD t.1.2 []).getD t.2 0)
        enc2 (encFinite F) :=
      listGetDWithInput hrow hj (0 : F)
    refine (hcond.ite hentry (const (0 : F))).of_enc_eq fun t => ?_
    simp [Bool.and_eq_true]
  exact hres

private theorem computableInPolyTime_baseConstraintRows (F : Type) [Field F] [Finite F] :
    ComputableInPolyTime (baseConstraintRows (F := F)) (encQuadEqSystem F)
      (encList (encList (encFinite F))) := by
  have hsub : ComputableInPolyTime (fun p : F × F => p.1 - p.2)
      (encPair (encFinite F) (encFinite F)) (encFinite F) := of_finite _
  have hn : ComputableInPolyTime (QuadEqSystem.numVars (F := F)) (encQuadEqSystem F) encUnary :=
    computableInPolyTime_quadEqSystem_numVars
  have heqs : ComputableInPolyTime (QuadEqSystem.equations (F := F)) (encQuadEqSystem F)
      (encList (encList (encList (encFinite F)))) :=
    computableInPolyTime_quadEqSystem_equations
  have hn' : ComputableInPolyTime (fun s : QuadEqSystem F => s.numVars + 2)
      (encQuadEqSystem F) encUnary := unary_add.comp (hn.prod (const 2))
  have hn'2 : ComputableInPolyTime (fun s : QuadEqSystem F => (s.numVars + 2) * (s.numVars + 2))
      (encQuadEqSystem F) encUnary := unary_mul.comp (hn'.prod hn')
  have heqRows : ComputableInPolyTime
      (fun s : QuadEqSystem F => s.equations.map (padQuadRow s.numVars))
      (encQuadEqSystem F) (encList (encList (encFinite F))) :=
    mapWithInput heqs ((computableInPolyTime_padQuadRow F).comp
      ((hn.comp (fst _ _)).prod (snd _ _)))
  have hrow1 : ComputableInPolyTime
      (fun s : QuadEqSystem F =>
        (List.range ((s.numVars + 2) * (s.numVars + 2))).map fun idx =>
          if idx == s.numVars * (s.numVars + 2) + s.numVars then (1 : F) else 0)
      (encQuadEqSystem F) (encList (encFinite F)) := by
    refine mapWithInput (range.comp hn'2) ?_
    have htarget : ComputableInPolyTime
        (fun p : QuadEqSystem F × ℕ => p.1.numVars * (p.1.numVars + 2) + p.1.numVars)
        (encPair (encQuadEqSystem F) encUnary) encUnary :=
      unary_add.comp ((unary_mul.comp ((hn.comp (fst _ _)).prod (hn'.comp (fst _ _)))).prod
        (hn.comp (fst _ _)))
    exact (unary_beq (snd _ _) htarget).ite (const (1 : F)) (const (0 : F))
  have hrow2 : ComputableInPolyTime
      (fun s : QuadEqSystem F =>
        (List.range ((s.numVars + 2) * (s.numVars + 2))).map fun idx =>
          if idx == (s.numVars + 1) * (s.numVars + 2) + (s.numVars + 1) then (1 : F) else 0)
      (encQuadEqSystem F) (encList (encFinite F)) := by
    refine mapWithInput (range.comp hn'2) ?_
    have hn1 : ComputableInPolyTime (fun p : QuadEqSystem F × ℕ => p.1.numVars + 1)
        (encPair (encQuadEqSystem F) encUnary) encUnary :=
      unary_add.comp ((hn.comp (fst _ _)).prod (const 1))
    have htarget : ComputableInPolyTime
        (fun p : QuadEqSystem F × ℕ =>
          (p.1.numVars + 1) * (p.1.numVars + 2) + (p.1.numVars + 1))
        (encPair (encQuadEqSystem F) encUnary) encUnary :=
      unary_add.comp ((unary_mul.comp (hn1.prod (hn'.comp (fst _ _)))).prod hn1)
    exact (unary_beq (snd _ _) htarget).ite (const (1 : F)) (const (0 : F))
  have hdummy : ComputableInPolyTime
      (fun s : QuadEqSystem F =>
        [ (List.range ((s.numVars + 2) * (s.numVars + 2))).map fun idx =>
            if idx == s.numVars * (s.numVars + 2) + s.numVars then (1 : F) else 0,
          (List.range ((s.numVars + 2) * (s.numVars + 2))).map fun idx =>
            if idx == (s.numVars + 1) * (s.numVars + 2) + (s.numVars + 1) then (1 : F) else 0 ])
      (encQuadEqSystem F) (encList (encList (encFinite F))) :=
    hrow1.cons' (hrow2.cons' (const []))
  have hsym : ComputableInPolyTime
      (fun s : QuadEqSystem F =>
        (List.range (s.numVars + 2)).flatMap fun i =>
          (List.range (s.numVars + 2)).map fun j =>
            (List.range ((s.numVars + 2) * (s.numVars + 2))).map fun idx =>
              (if idx == i * (s.numVars + 2) + j then (1 : F) else 0) -
                (if idx == j * (s.numVars + 2) + i then (1 : F) else 0))
      (encQuadEqSystem F) (encList (encList (encFinite F))) := by
    let enc1 := encPair (encQuadEqSystem F) encUnary
    let enc2 := encPair enc1 encUnary
    let enc3 := encPair enc2 encUnary
    refine flatMapWithInput (range.comp hn') ?_
    refine mapWithInput (range.comp (hn'.comp (fst (encQuadEqSystem F) encUnary))) ?_
    refine mapWithInput (range.comp ((hn'2.comp (fst (encQuadEqSystem F) encUnary)).comp
      (fst enc1 encUnary))) ?_
    have hn'_t : ComputableInPolyTime
        (fun t : ((QuadEqSystem F × ℕ) × ℕ) × ℕ => t.1.1.1.numVars + 2) enc3 encUnary :=
      hn'.comp ((fst (encQuadEqSystem F) encUnary).comp
        ((fst enc1 encUnary).comp (fst enc2 encUnary)))
    have hi : ComputableInPolyTime
        (fun t : ((QuadEqSystem F × ℕ) × ℕ) × ℕ => t.1.1.2) enc3 encUnary :=
      (snd (encQuadEqSystem F) encUnary).comp ((fst enc1 encUnary).comp (fst enc2 encUnary))
    have hj : ComputableInPolyTime
        (fun t : ((QuadEqSystem F × ℕ) × ℕ) × ℕ => t.1.2) enc3 encUnary :=
      (snd enc1 encUnary).comp (fst enc2 encUnary)
    have hidx : ComputableInPolyTime
        (fun t : ((QuadEqSystem F × ℕ) × ℕ) × ℕ => t.2) enc3 encUnary := snd enc2 encUnary
    have hij := unary_add.comp ((unary_mul.comp (hi.prod hn'_t)).prod hj)
    have hji := unary_add.comp ((unary_mul.comp (hj.prod hn'_t)).prod hi)
    exact hsub.comp
      (((unary_beq hidx hij).ite (const (1 : F)) (const (0 : F))).prod
        ((unary_beq hidx hji).ite (const (1 : F)) (const (0 : F))))
  exact listAppend' (listAppend' heqRows hdummy) hsym

private theorem computableInPolyTime_mapKernelVec (F : Type) [Field F] [Finite F] :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List (List F)) × List F => mapKernelVec p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) (encList (encList (encFinite F))))
        (encList (encFinite F)))
      (encList (encFinite F)) := by
  have hadd : ComputableInPolyTime (fun p : F × F => p.1 + p.2)
      (encPair (encFinite F) (encFinite F)) (encFinite F) := of_finite _
  have hmul : ComputableInPolyTime (fun p : F × F => p.1 * p.2)
      (encPair (encFinite F) (encFinite F)) (encFinite F) := of_finite _
  have hdot := computableInPolyTime_listDot F
  let encVec := encList (encFinite F)
  let encMat := encList encVec
  let encIn := encPair (encPair (encPair encUnary encUnary) encMat) encVec
  have hCX : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List (List F)) × List F =>
        p.1.2.map fun crow =>
          (List.range p.1.1.1).map fun j =>
            (List.range p.1.1.1).foldl
              (fun acc k => acc + crow.getD k 0 * p.2.getD (k * p.1.1.1 + j) 0) 0)
      encIn encMat := by
    refine mapWithInput (fst _ _).snd' ?_
    refine mapWithInput (range.comp ((fst _ _).fst'.fst'.comp (fst _ _))) ?_
    let encPar1 := encPair encUnary encVec
    let encPar2 := encPair encVec encUnary
    let encPar := encPair encPar1 encPar2
    let encQ := encPair (encPair encPar (encFinite F)) encUnary
    have hstep : ComputableInPolyTime
        (fun q : (((ℕ × List F) × (List F × ℕ)) × F) × ℕ =>
          q.1.2 + q.1.1.1.2.getD q.2 0 * q.1.1.2.1.getD (q.2 * q.1.1.1.1 + q.1.1.2.2) 0)
        encQ (encFinite F) := by
      have hq1 := fst (encPair encPar (encFinite F)) encUnary
      have hpar := (fst encPar (encFinite F)).comp hq1
      have hacc := (snd encPar (encFinite F)).comp hq1
      have hcrow := (snd encUnary encVec).comp ((fst encPar1 encPar2).comp hpar)
      have hx := (fst encVec encUnary).comp ((snd encPar1 encPar2).comp hpar)
      have hn' := (fst encUnary encVec).comp ((fst encPar1 encPar2).comp hpar)
      have hj := (snd encVec encUnary).comp ((snd encPar1 encPar2).comp hpar)
      have hk := snd (encPair encPar (encFinite F)) encUnary
      have hck := listGetDWithInput hcrow hk (0 : F)
      have hidx := unary_add.comp ((unary_mul.comp (hk.prod hn')).prod hj)
      have hxk := listGetDWithInput hx hidx (0 : F)
      exact hadd.comp (hacc.prod (hmul.comp (hck.prod hxk)))
    exact foldlWith (encA := encUnary) (encL := encList encUnary) (encB := encFinite F)
      (par := fun t : ((((ℕ × ℕ) × List (List F)) × List F) × List F) × ℕ =>
        ((t.1.1.1.1.1, t.1.2), (t.1.1.2, t.2)))
      (list := fun t : ((((ℕ × ℕ) × List (List F)) × List F) × List F) × ℕ =>
        List.range t.1.1.1.1.1)
      (step := fun (par : (ℕ × List F) × (List F × ℕ)) (acc : F) (k : ℕ) =>
        acc + par.1.2.getD k 0 * par.2.1.getD (k * par.1.1 + par.2.2) 0)
      ((((fst _ _).fst'.fst'.fst'.fst'.prod (fst _ _).snd').prod
        ((fst _ _).fst'.snd'.prod (snd _ _))))
      (range.comp (fst _ _).fst'.fst'.fst'.fst')
      (const (0 : F)) hstep
      (B := fun _ => Nat.card F) (.const _) (fun _ _ _ => (length_encFinite_lt _).le)
  have hflat : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List (List F)) × List F =>
        let CX := p.1.2.map fun crow =>
          (List.range p.1.1.1).map fun j =>
            (List.range p.1.1.1).foldl
              (fun acc k => acc + crow.getD k 0 * p.2.getD (k * p.1.1.1 + j) 0) 0
        CX.flatMap fun cxRow => p.1.2.map fun crow => listDot cxRow crow)
      encIn encVec := by
    refine flatMapWithInput hCX ?_
    refine mapWithInput (((fst _ _).snd').comp (fst _ _)) ?_
    exact hdot.comp (((snd _ _).comp (fst _ _)).prod (snd _ _))
  have hlast_idx : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List (List F)) × List F => p.1.1.2 * p.1.1.1 + p.1.1.2)
      encIn encUnary :=
    unary_add.comp ((unary_mul.comp ((fst _ _).fst'.snd'.prod (fst _ _).fst'.fst')).prod
      (fst _ _).fst'.snd')
  have hlast_val : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List (List F)) × List F => [p.2.getD (p.1.1.2 * p.1.1.1 + p.1.1.2) 0])
      encIn encVec :=
    (listGetDWithInput (snd _ _) hlast_idx (0 : F)).cons' (const [])
  exact listAppend' hflat hlast_val

/-- `quadEqToBaseDistMDP F` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_quadEqToBaseDistMDP (F : Type) [Field F] [Fintype F]
    [DecidableEq F] :
    ComputableInPolyTime (quadEqToBaseDistMDP F) (encQuadEqSystem F) (encGapMDP F) := by
  let q := Fintype.card F
  let encVec := encList (encFinite F)
  let encMat := encList encVec
  have hn : ComputableInPolyTime (QuadEqSystem.numVars (F := F)) (encQuadEqSystem F) encUnary :=
    computableInPolyTime_quadEqSystem_numVars
  have hn' : ComputableInPolyTime (fun s : QuadEqSystem F => s.numVars + 2)
      (encQuadEqSystem F) encUnary :=
    (unary_add.comp (hn.prod (const 2))).of_enc_eq fun _ => rfl
  have hn'2 : ComputableInPolyTime (fun s : QuadEqSystem F => (s.numVars + 2) * (s.numVars + 2))
      (encQuadEqSystem F) encUnary :=
    (unary_mul.comp (hn'.prod hn')).of_enc_eq fun _ => rfl
  have hlastOrig : ComputableInPolyTime (fun s : QuadEqSystem F => s.numVars - 1)
      (encQuadEqSystem F) encUnary :=
    (unary_sub.comp (hn.prod (const 1))).of_enc_eq fun _ => rfl
  have hC : ComputableInPolyTime
      (fun s : QuadEqSystem F => balancedCodeMatrix F (18 * q) (s.numVars + 2))
      (encQuadEqSystem F) encMat :=
    ((computableInPolyTime_balancedCodeMatrix F (18 * q)).comp hn').of_enc_eq fun _ => rfl
  have hN : ComputableInPolyTime
      (fun s : QuadEqSystem F => (balancedCodeMatrix F (18 * q) (s.numVars + 2)).length)
      (encQuadEqSystem F) encUnary :=
    ((length (enc := encVec)).comp hC).of_enc_eq fun _ => rfl
  have hdim : ComputableInPolyTime
      (fun s : QuadEqSystem F =>
        (balancedCodeMatrix F (18 * q) (s.numVars + 2)).length *
          (balancedCodeMatrix F (18 * q) (s.numVars + 2)).length + 1)
      (encQuadEqSystem F) encUnary :=
    (unary_add.comp ((unary_mul.comp (hN.prod hN)).prod (const 1))).of_enc_eq fun _ => rfl
  have hrows : ComputableInPolyTime (baseConstraintRows (F := F)) (encQuadEqSystem F) encMat :=
    computableInPolyTime_baseConstraintRows F
  have hB : ComputableInPolyTime
      (fun s : QuadEqSystem F =>
        nonzeroKernelBasisList F ((s.numVars + 2) * (s.numVars + 2)) (baseConstraintRows s))
      (encQuadEqSystem F) encMat :=
    ((computableInPolyTime_nonzeroKernelBasisList F).comp (hn'2.prod hrows)).of_enc_eq fun _ => rfl
  have hbasis : ComputableInPolyTime
      (fun s : QuadEqSystem F =>
        (nonzeroKernelBasisList F ((s.numVars + 2) * (s.numVars + 2)) (baseConstraintRows s)).map
          (mapKernelVec (s.numVars + 2) (s.numVars - 1)
            (balancedCodeMatrix F (18 * q) (s.numVars + 2))))
      (encQuadEqSystem F) encMat := by
    have hinner : ComputableInPolyTime
        (fun p : QuadEqSystem F × List F =>
          mapKernelVec (p.1.numVars + 2) (p.1.numVars - 1)
            (balancedCodeMatrix F (18 * q) (p.1.numVars + 2)) p.2)
        (encPair (encQuadEqSystem F) encVec) encVec :=
      ((computableInPolyTime_mapKernelVec F).comp
        ((((hn'.comp (fst (encQuadEqSystem F) encVec)).prod
            (hlastOrig.comp (fst (encQuadEqSystem F) encVec))).prod
          (hC.comp (fst (encQuadEqSystem F) encVec))).prod
          (snd (encQuadEqSystem F) encVec))).of_enc_eq fun _ => rfl
    exact mapWithInput hB hinner
  have hu : ComputableInPolyTime
      (fun s : QuadEqSystem F =>
        (q - 1) * ((balancedCodeMatrix F (18 * q) (s.numVars + 2)).length / q))
      (encQuadEqSystem F) encUnary :=
    (unary_mul.comp ((const (q - 1)).prod ((unary_div_const q).comp hN))).of_enc_eq fun _ => rfl
  have hk : ComputableInPolyTime
      (fun s : QuadEqSystem F =>
        let u := (q - 1) * ((balancedCodeMatrix F (18 * q) (s.numVars + 2)).length / q)
        u * u + 1)
      (encQuadEqSystem F) encNat :=
    (unary_to_binary.comp
      (unary_add.comp ((unary_mul.comp (hu.prod hu)).prod (const 1)))).of_enc_eq fun _ => rfl
  have hmdp := computableInPolyTime_mdpInstance_mk hdim hbasis
  exact (computableInPolyTime_gapMDPInstance_mk hmdp hk).of_enc_eq fun _ =>
    congrArg (encGapMDP F) rfl

/-- **Polynomial-time Karp reduction from `DistHomQuadEqPromise F` to
`DistGapMDP F (baseGapFactor F)` (`main.tex:335-363, 452-468`)**. -/
theorem polyTimeReducible_distHomQuadEq_baseDistGapMDP (F : Type) [Field F] [Fintype F]
    [DecidableEq F] :
    Cslib.Complexity.PromiseProblem.PolyTimeReducible (encQuadEqSystem F) (encGapMDP F)
      (DistHomQuadEqPromise F) (DistGapMDP F (baseGapFactor F) (one_lt_baseGapFactor F).le) :=
  ⟨quadEqToBaseDistMDP F, computableInPolyTime_quadEqToBaseDistMDP F,
    quadEqToBaseDistMDP_yes F, quadEqToBaseDistMDP_no F⟩

end Papers.arxiv_2503_11131
