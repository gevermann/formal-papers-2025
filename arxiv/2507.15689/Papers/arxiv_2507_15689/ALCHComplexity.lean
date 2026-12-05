module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Christoph Jung, Jędrzej Kołodziejski,
   Frank Wolter, "Computation of Interpolants for Description Logic Concepts in Hard Cases",
   arXiv:2507.15689, https://arxiv.org/abs/2507.15689. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15689.ALCHPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Tactic.PolyTime

/-!
# Double-Exponential Time Complexity for ALCH Interpolant Computation (Theorem 4)

This module certifies polynomial-time computability of the padded ALCH mosaic-elimination DAG
algorithm (`alchInterpolantDAGPad`), composes it with the double-exponential padding theorem
`exists_computableInO_pad_tower2`, and establishes **Theorem 4 (`thm:construction ALCH`)**:
interpolants for ALCH ontologies can be represented as DAGs of double-exponential size and
computed in double-exponential time and space on a deterministic multi-tape Turing machine.

## Main results

* `Papers.arxiv_2507_15689.computableInPolyTime_alchInterpolantDAGPad`: polynomial-time
  certificate for the padded executable ALCH DAG interpolant algorithm.
* `Papers.arxiv_2507_15689.thm_construction_alch`: Theorem 4 (`thm:construction ALCH`) on
  canonical `ALCHQuery` inputs, providing deterministic multi-tape Turing machine double-exponential
  time and space bounds, double-exponential DAG size bound, and semantic correctness.
* `Papers.arxiv_2507_15689.thm_construction_alch_exists_dag`: arbitrary-signature and
  universe-polymorphic existence of a double-exponential-size interpolant DAG for ALCH.
-/

public section

namespace Papers.arxiv_2507_15689

universe u

open Turing.MultiTapeTM

/-! ### Polynomial-Time Certificates for Mosaic Elimination and Final DAG Assembly -/

private theorem computableInPolyTime_alchMosElimOneStep :
    ComputableInPolyTime
      (fun p : ALCHMosCtx × ALCHMosState =>
        alchMosElimOneStep p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2)
      (encPair encALCHMosCtx encALCHMosState) encALCHMosState := by
  refine ptEq ?_ (fun p =>
    alchMosElimOneStep_eq p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2)
  let P := ALCHMosCtx × ALCHMosState
  let encP : P ↪ List Bool := encPair encALCHMosCtx encALCHMosState
  let encQ := encPair encP encUnary
  have hctx := ptFst (ptId encP)
  have hst := ptSnd (ptId encP)
  have hraw := ptFst hctx
  have hsub := ptFst (ptSnd hctx)
  have hroles := ptFst (ptSnd (ptSnd hctx))
  have hrT := ptFst (ptSnd (ptSnd (ptSnd hctx)))
  have hnMos := ptSnd (ptSnd (ptSnd (ptSnd hctx)))
  have htab := ptFst hst
  have hnodes := ptSnd hst
  have hrangeNMos := ptRange hnMos
  have hq1 := ptFst (ptId encQ)
  have hq2 := ptSnd (ptId encQ)
  have hNotElim := ptComp ComputableInPolyTime.bool_not
    (ptComp computableInPolyTime_isMosElim (ptPair (ptComp htab hq1) hq2))
  have hBadAtList := ComputableInPolyTime.filterWith (encP := encP) (encA := encUnary)
    (test := fun q : P × ℕ =>
      !(isMosElim q.1.2.1 q.2) && isBadAtomic q.1.1.1 q.1.1.2.1 q.1.1.2.2.2.1 q.2)
    (ComputableInPolyTime.bool_and' hNotElim
      (ptComp computableInPolyTime_isBadAtomic
        (ptPair (ptPair (ptComp hraw hq1) (ptPair (ptComp hsub hq1) (ptComp hrT hq1))) hq2)))
    (ptId encP) hrangeNMos
  have hCondAt := ptComp ComputableInPolyTime.bool_not
    (ptComp (ComputableInPolyTime.listIsEmpty' encUnary) hBadAtList)
  have hmAt := ptHeadD (encA := encUnary) 0 hBadAtList
  have hSubR := ptPair hsub hrT
  let encATPar := encPair (encPair encALCHSubL (encList encUnary)) encUnary
  let encATQ := encPair encATPar encNat
  have hAlist := ComputableInPolyTime.filterWith (encP := encATPar) (encA := encNat)
    (test := fun q : ((ALCHSubL × List ℕ) × ℕ) × ℕ =>
      isBadAtomicWitness q.1.1.1 q.1.1.2 q.1.2 q.2)
    (ptComp computableInPolyTime_isBadAtomicWitness
      (ptPair (ptFst (ptFst (ptId encATQ)))
        (ptPair (ptSnd (ptFst (ptId encATQ))) (ptSnd (ptId encATQ)))))
    (ptPair hSubR hmAt) (ptFst (ptSnd (ptSnd hraw)))
  have hA := ptHeadD (encA := encNat) 0 hAlist
  have hresAt := ptComp computableInPolyTime_buildAtomicStep (ptPair hSubR (ptPair hnodes hA))
  have hThenAt := ptPair (ptCons (ptPair hmAt (ptFst hresAt)) htab) (ptSnd hresAt)
  have hBadExList := ComputableInPolyTime.filterWith (encP := encP) (encA := encUnary)
    (test := fun q : P × ℕ =>
      !(isMosElim q.1.2.1 q.2) &&
        isBadEx q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2.1 q.1.1.2.2.2.2 q.1.2.1 q.2)
    (ComputableInPolyTime.bool_and' hNotElim
      (ptComp computableInPolyTime_isBadEx
        (ptPair (ptPair (ptComp hctx hq1) (ptComp htab hq1)) hq2)))
    (ptId encP) hrangeNMos
  have hCondEx := ptComp ComputableInPolyTime.bool_not
    (ptComp (ComputableInPolyTime.listIsEmpty' encUnary) hBadExList)
  have hmEx := ptHeadD (encA := encUnary) 0 hBadExList
  let encJPar := encPair (encPair encALCHMosCtx (encList encALCHSepEntry)) encUnary
  let encJQ := encPair encJPar encUnary
  let encJR := encPair encJQ encUnary
  have hjList := ComputableInPolyTime.filterWith (encP := encJPar) (encA := encUnary)
    (test := fun q : ((ALCHMosCtx × List ALCHSepEntry) × ℕ) × ℕ =>
      (List.range q.1.1.1.2.1.length).any fun cIdx =>
        isBadExWitness q.1.1.1.1 q.1.1.1.2.1 q.1.1.1.2.2.1 q.1.1.1.2.2.2.1 q.1.1.1.2.2.2.2
          q.1.1.2 q.1.2 q.2 cIdx)
    (ComputableInPolyTime.anyWithInput (encA := encUnary)
      (test := fun (q : ((ALCHMosCtx × List ALCHSepEntry) × ℕ) × ℕ) (cIdx : ℕ) =>
        isBadExWitness q.1.1.1.1 q.1.1.1.2.1 q.1.1.1.2.2.1 q.1.1.1.2.2.2.1 q.1.1.1.2.2.2.2
          q.1.1.2 q.1.2 q.2 cIdx)
      (ptRange (ptLength (ptFst (ptSnd (ptFst (ptFst (ptFst (ptId encJQ))))))))
      (ptComp computableInPolyTime_isBadExWitness
        (ptPair (ptFst (ptFst (ptFst (ptId encJR))))
          (ptPair (ptSnd (ptFst (ptFst (ptId encJR))))
            (ptPair (ptSnd (ptFst (ptId encJR))) (ptSnd (ptId encJR)))))))
    (ptPair (ptPair hctx htab) hmEx) (ptRange (ptLength hrT))
  have hj := ptHeadD (encA := encUnary) 0 hjList
  let encCPar := encPair (encPair encALCHMosCtx (encList encALCHSepEntry))
    (encPair encUnary encUnary)
  let encCQ := encPair encCPar encUnary
  have hcList := ComputableInPolyTime.filterWith (encP := encCPar) (encA := encUnary)
    (test := fun q : ((ALCHMosCtx × List ALCHSepEntry) × (ℕ × ℕ)) × ℕ =>
      isBadExWitness q.1.1.1.1 q.1.1.1.2.1 q.1.1.1.2.2.1 q.1.1.1.2.2.2.1 q.1.1.1.2.2.2.2
        q.1.1.2 q.1.2.1 q.1.2.2 q.2)
    (ptComp computableInPolyTime_isBadExWitness
      (ptPair (ptFst (ptFst (ptId encCQ)))
        (ptPair (ptFst (ptSnd (ptFst (ptId encCQ))))
          (ptPair (ptSnd (ptSnd (ptFst (ptId encCQ)))) (ptSnd (ptId encCQ))))))
    (ptPair (ptPair hctx htab) (ptPair hmEx hj)) (ptRange (ptLength hsub))
  have hcIdx := ptHeadD (encA := encUnary) 0 hcList
  have hresEx := ptComp computableInPolyTime_buildExStep
    (ptPair (ptPair hraw (ptPair hsub (ptPair hroles hrT)))
      (ptPair hst (ptPair hmEx (ptPair hj hcIdx))))
  have hThenEx := ptPair (ptCons (ptPair hmEx (ptFst hresEx)) htab) (ptSnd hresEx)
  exact ComputableInPolyTime.ite' hCondAt hThenAt (ComputableInPolyTime.ite' hCondEx hThenEx hst)

private theorem computableInPolyTime_alchBuildFinalDAG :
    ComputableInPolyTime
      (fun p : (RawALCH × ALCHSubL × List ℕ) × ALCHMosState =>
        alchBuildFinalDAG p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (encPair (encPair encRawALCH (encPair encALCHSubL (encList encUnary))) encALCHMosState)
      encConceptDAG := by
  refine ptEq ?_ (fun p => alchBuildFinalDAG_eq p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
  let P := (RawALCH × ALCHSubL × List ℕ) × ALCHMosState
  let encP : P ↪ List Bool :=
    encPair (encPair encRawALCH (encPair encALCHSubL (encList encUnary))) encALCHMosState
  have hraw := ptFst (ptFst (ptId encP))
  have hsub := ptFst (ptSnd (ptFst (ptId encP)))
  have hrT := ptSnd (ptSnd (ptFst (ptId encP)))
  have htab := ptFst (ptSnd (ptId encP))
  have hnodes := ptSnd (ptSnd (ptId encP))
  have hc0Idx := ComputableInPolyTime.idxOfWithInput (encA := encList encToken) hsub
    (ptFst (ptFst (ptSnd hraw)))
  have hnd0Tok := ptCons (encA := encToken) (ptConst encP encToken (2, 0, 0))
    (ptSnd (ptFst (ptSnd hraw)))
  have hnd0Idx := ComputableInPolyTime.idxOfWithInput (encA := encList encToken) hsub hnd0Tok
  let encCDPar := encPair (encList encUnary) (encPair encUnary encUnary)
  let encCDQ := encPair encCDPar encALCHSepEntry
  have hcdMos := ComputableInPolyTime.filterWith (encP := encCDPar) (encA := encALCHSepEntry)
    (test := fun q : (List ℕ × ℕ × ℕ) × ALCHSepEntry =>
      isCDComp q.1.1 q.1.2.1 q.1.2.2 q.2.1)
    (ptComp computableInPolyTime_isCDComp
      (ptPair (ptFst (ptId encCDQ)) (ptFst (ptSnd (ptId encCDQ)))))
    (ptPair hrT (ptPair hc0Idx hnd0Idx)) htab
  let encC0Par := encPair (encList encUnary) encUnary
  let encC0Q := encPair encC0Par encUnary
  have hc0Types := ComputableInPolyTime.filterWith (encP := encC0Par) (encA := encUnary)
    (test := fun q : (List ℕ × ℕ) × ℕ => (q.1.1.getD q.2 0).testBit q.1.2)
    (computableInPolyTime_testBit_unary_apply
      (ptGetD (encA := encUnary) 0 (ptFst (ptFst (ptId encC0Q))) (ptSnd (ptId encC0Q)))
      (ptSnd (ptFst (ptId encC0Q))))
    (ptPair hrT hc0Idx) (ptRange (ptLength hrT))
  have hFold := ptComp computableInPolyTime_foldl_dagBigAnd
    (ptPair hcdMos (ptPair hnodes hc0Types))
  have hPairOut := ptComp computableInPolyTime_dagBigOr hFold
  exact hPairOut.of_enc_eq fun p => by
    dsimp only
    rw [encConceptDAG_apply]
    have hidx : ∀ (l : List (List ConceptToken)) (x : List ConceptToken),
        @List.idxOf _ instBEqOfDecidableEq x l = l.idxOf x := by
      intro l x
      simp only [List.idxOf]
      congr 1
      funext y
      by_cases h : y = x <;> simp [h]
    simp only [hidx]

/-- **Polynomial-time certificate for `alchInterpolantDAGPad`**: on `(raw, pad)` with unary `pad`,
`alchInterpolantDAGPad` runs in polynomial time. -/
theorem computableInPolyTime_alchInterpolantDAGPad :
    ComputableInPolyTime (fun p : RawALCH × ℕ => alchInterpolantDAGPad p.1 p.2)
      (encPair encRawALCH encUnary) encConceptDAG := by
  refine ptEq ?_ (fun p => alchInterpolantDAGPad_eq p.1 p.2)
  let P := RawALCH × ℕ
  let encP : P ↪ List Bool := encPair encRawALCH encUnary
  have hraw := ptFst (ptId encP)
  have hpad := ptSnd (ptId encP)
  have hsub := ptComp computableInPolyTime_subListALCH hraw
  have hroles := ptComp computableInPolyTime_allRolesALCH hraw
  have htypes := computableInPolyTime_alchTypeElimExec
  have hnMos := ptComp computableInPolyTime_cappedTwoPow (ptPair (ptLength htypes) hpad)
  have hctx := ptPair hraw (ptPair hsub (ptPair hroles (ptPair htypes hnMos)))
  have hIter : ComputableInPolyTime
      (fun p : P =>
        let sub := subListALCH p.1
        let roles := allRolesALCH p.1
        let rTypes := alchTypeElimExec p.1 p.2
        let nMos := cappedTwoPow rTypes.length p.2
        (alchMosElimOneStep p.1 sub roles rTypes nMos)^[nMos] ([], []))
      encP encALCHMosState := by
    refine ComputableInPolyTime.iterateWith
      (encIn := encP) (encPar := encALCHMosCtx) (encState := encALCHMosState)
      (par := fun p : P => (p.1, (subListALCH p.1, (allRolesALCH p.1,
        (alchTypeElimExec p.1 p.2, cappedTwoPow (alchTypeElimExec p.1 p.2).length p.2)))))
      (count := fun p : P => cappedTwoPow (alchTypeElimExec p.1 p.2).length p.2)
      (init := fun _ : P => (([] : List ALCHSepEntry), ([] : List (DAGNode ℕ ℕ))))
      (step := fun ctx st => alchMosElimOneStep ctx.1 ctx.2.1 ctx.2.2.1 ctx.2.2.2.1 ctx.2.2.2.2 st)
      hctx hnMos (ptConst encP encALCHMosState ([], [])) computableInPolyTime_alchMosElimOneStep
      (bound := fun p => 10000 * ((encP p).length + 1) ^ 9)
      (PolyBounded.of_forall_le 10000 9 fun _ => le_rfl)
      (fun p i hi => ?_)
    set L := (encP p).length
    have hLdef : L = 2 * (2 * (2 * (encList (encPair (encList encToken) (encList encToken))
          p.1.1.1).length + 1 + (encList (encPair encNat encNat) p.1.1.2).length) + 1 +
          (2 * (2 * (encList encToken p.1.2.1.1).length + 1 +
            (encList encToken p.1.2.1.2).length) + 1 +
            (2 * (encList encNat p.1.2.2.1).length + 1 +
              (encList encNat p.1.2.2.2).length))) + 1 + p.2 := by
      have h0 : L = (encPair (encPair
          (encPair (encList (encPair (encList encToken) (encList encToken)))
            (encList (encPair encNat encNat)))
          (encPair (encPair (encList encToken) (encList encToken))
            (encPair (encList encNat) (encList encNat)))) encUnary p).length := rfl
      rw [h0, length_encPair, length_encPair, length_encPair, length_encPair,
        length_encPair, length_encPair, encUnary_apply, List.length_replicate]
    set sub := subListALCH p.1
    set roles := allRolesALCH p.1
    set rTypes := alchTypeElimExec p.1 p.2
    set nMos := cappedTwoPow rTypes.length p.2
    have hGen := alchMosElimOneStep_iter_generic p.1 sub roles rTypes nMos i hi
    rcases hGen with ⟨hInv, hTabLen, hNdLen⟩
    rcases (genericMosInv_iff _ _ _ _).mp hInv with ⟨hwf, hSig, _, hEntries⟩
    set st := (alchMosElimOneStep p.1 sub roles rTypes nMos)^[i] ([], [])
    have hPadLe : p.2 ≤ L := by omega
    have hNMosLe : nMos ≤ L := (cappedTwoPow_le _ _).trans hPadLe
    have hKLe : rTypes.length ≤ L :=
      (length_alchTypeElimExec_le p.1 p.2).trans ((cappedTwoPow_le _ _).trans hPadLe)
    have hSigC : (encList encNat p.1.2.2.1).length ≤ L := by omega
    have hSigR : (encList encNat p.1.2.2.2).length ≤ L := by omega
    have hSigRLen : p.1.2.2.2.length ≤ L := (length_le_encList encNat p.1.2.2.2).trans hSigR
    have hCapLe : alchStepNodeCap p.1 rTypes nMos ≤ 20 * (L + 1) ^ 3 := by
      rw [alchStepNodeCap_eq]
      have hP1 : 1 ≤ L + 1 := Nat.succ_pos L
      have h1Le3 : L + 1 ≤ (L + 1) ^ 3 := by
        simpa [Nat.pow_one] using Nat.pow_le_pow_right hP1 (show 1 ≤ 3 by omega)
      have h2Le3 : (L + 1) ^ 2 ≤ (L + 1) ^ 3 := Nat.pow_le_pow_right hP1 (by omega)
      have h1 : rTypes.length * (nMos + 1) ≤ (L + 1) ^ 2 :=
        (Nat.mul_le_mul (show rTypes.length ≤ L + 1 by omega)
          (show nMos + 1 ≤ L + 1 by omega)).trans_eq (by ring)
      have h2 : p.1.2.2.2.length * (4 * rTypes.length + 6) + 1 ≤ 10 * (L + 1) ^ 2 := by
        have h2a : p.1.2.2.2.length * (4 * rTypes.length + 6) ≤ 6 * (L + 1) ^ 2 :=
          (Nat.mul_le_mul (show p.1.2.2.2.length ≤ L + 1 by omega)
            (show 4 * rTypes.length + 6 ≤ 6 * (L + 1) by omega)).trans_eq (by ring)
        have h1Le2 : L + 1 ≤ (L + 1) ^ 2 := by
          simpa [Nat.pow_one] using Nat.pow_le_pow_right hP1 (show 1 ≤ 2 by omega)
        omega
      have h3 : rTypes.length * (p.1.2.2.2.length * (4 * rTypes.length + 6) + 1) ≤
          10 * (L + 1) ^ 3 :=
        (Nat.mul_le_mul (show rTypes.length ≤ L + 1 by omega) h2).trans_eq (by ring)
      omega
    have hNdBd : st.2.length ≤ 20 * (L + 1) ^ 4 := by
      have h1 : i * alchStepNodeCap p.1 rTypes nMos ≤ (L + 1) * (20 * (L + 1) ^ 3) :=
        Nat.mul_le_mul (by omega) hCapLe
      exact hNdLen.trans (h1.trans_eq (by ring))
    have hNdEnc : (encList encDAGNode st.2).length ≤ 4000 * (L + 1) ^ 8 := by
      have hfor : ∀ nd ∈ st.2, (encDAGNode nd).length ≤ 4 * (L + L + st.2.length) + 12 := by
        intro nd hnd
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hnd
        have hwk := (ConceptDAG.wellFormed_iff.mp
          (conceptDAG_wellFormed_of_dagNodesWF hwf (Nat.lt_of_le_of_lt (Nat.zero_le k) hk))).2 k hk
        have hsk := (ConceptDAG.inSignature_iff.mp
          (conceptDAG_inSignature_of_dagNodesSig (root := 0) hSig)) st.2[k] (List.getElem_mem hk)
        refine encDAGNode_le_of_bounds (fun A hA => ?_) (fun c hc => ?_) (fun l r hlr => ?_)
          (fun r c hrc => ?_)
        · rw [hA, ConceptDAG.nodeInSignature_atom, rawSig_concepts] at hsk
          exact (enc_mem_le_encList encNat hsk).trans hSigC
        · rw [hc, ConceptDAG.nodeWellFormed_neg] at hwk
          exact (length_encNat_le_self' c).trans (by omega)
        · rw [hlr, ConceptDAG.nodeWellFormed_and_iff] at hwk
          exact ⟨(length_encNat_le_self' l).trans (by omega),
            (length_encNat_le_self' r).trans (by omega)⟩
        · rw [hrc, ConceptDAG.nodeInSignature_existsRole, rawSig_roles] at hsk
          rw [hrc, ConceptDAG.nodeWellFormed_existsRole] at hwk
          exact ⟨(enc_mem_le_encList encNat hsk).trans hSigR,
            (length_encNat_le_self' c).trans (by omega)⟩
      have h1 := encList_le_of_forall encDAGNode st.2 _ hfor
      have h2 : 2 * (4 * (L + L + st.2.length) + 12) + 1 ≤ 200 * (L + 1) ^ 4 := by
        have hL4 : L + 1 ≤ (L + 1) ^ 4 := by
          calc L + 1 = (L + 1) ^ 1 := (Nat.pow_one _).symm
            _ ≤ (L + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
        omega
      calc (encList encDAGNode st.2).length
          ≤ st.2.length * (2 * (4 * (L + L + st.2.length) + 12) + 1) := h1
        _ ≤ (20 * (L + 1) ^ 4) * (200 * (L + 1) ^ 4) := Nat.mul_le_mul hNdBd h2
        _ = 4000 * (L + 1) ^ 8 := by ring
    have hTabEnc : (encList encALCHSepEntry st.1).length ≤ 2000 * (L + 1) ^ 7 := by
      have hfor : ∀ e ∈ st.1, (encALCHSepEntry e).length ≤ 100 * (L + 1) ^ 5 := by
        intro e he
        obtain ⟨he1, he2L, he2B⟩ := hEntries e he
        have hE2 : (encList encNat e.2).length ≤ 50 * (L + 1) ^ 5 := by
          have hforI : ∀ idx ∈ e.2, (encNat idx).length ≤ st.2.length := by
            intro idx hidx
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hidx
            have hjB := he2B j (by omega)
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at hjB
            exact (length_encNat_le_self' _).trans (Nat.le_of_lt hjB)
          have h1 := encList_le_of_forall encNat e.2 st.2.length hforI
          have h2 : 2 * st.2.length + 1 ≤ 50 * (L + 1) ^ 4 := by
            have : 1 ≤ (L + 1) ^ 4 := Nat.pow_pos (Nat.succ_pos _)
            omega
          calc (encList encNat e.2).length ≤ e.2.length * (2 * st.2.length + 1) := h1
            _ ≤ (L + 1) * (50 * (L + 1) ^ 4) := Nat.mul_le_mul (by omega) h2
            _ = 50 * (L + 1) ^ 5 := by ring
        rw [length_encALCHSepEntry]
        have hL5 : L + 1 ≤ (L + 1) ^ 5 := by
          calc L + 1 = (L + 1) ^ 1 := (Nat.pow_one _).symm
            _ ≤ (L + 1) ^ 5 := Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
        omega
      have h1 := encList_le_of_forall encALCHSepEntry st.1 _ hfor
      have h3 : 2 * (100 * (L + 1) ^ 5) + 1 ≤ 2000 * (L + 1) ^ 6 := by
        have hP : (L + 1) ^ 5 ≤ (L + 1) ^ 6 := Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
        have h1' : 1 ≤ (L + 1) ^ 6 := Nat.pow_pos (Nat.succ_pos _)
        omega
      calc (encList encALCHSepEntry st.1).length
          ≤ st.1.length * (2 * (100 * (L + 1) ^ 5) + 1) := h1
        _ ≤ (L + 1) * (2000 * (L + 1) ^ 6) := Nat.mul_le_mul (by omega) h3
        _ = 2000 * (L + 1) ^ 7 := by ring
    rw [length_encALCHMosState]
    have hP7 : (L + 1) ^ 7 ≤ (L + 1) ^ 9 := Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    have hP8 : (L + 1) ^ 8 ≤ (L + 1) ^ 9 := Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    have hP9 : 1 ≤ (L + 1) ^ 9 := Nat.pow_pos (Nat.succ_pos _)
    omega
  exact ptComp computableInPolyTime_alchBuildFinalDAG
    (ptPair (ptPair hraw (ptPair hsub htypes)) hIter)

/-! ### Theorem 4 (`thm:construction ALCH`) -/

private theorem tower2_absorb (c C₀ a : ℕ) :
    c * (2 ^ (2 ^ (2 * (a + 1) + 1600 * (a + 1) + C₀)) + 1) ≤
      2 ^ (2 ^ ((c + C₀ + 1610) * (a + 1))) := by
  set E := 2 * (a + 1) + 1600 * (a + 1) + C₀
  have h1 : 1 ≤ 2 ^ (2 ^ E) := Nat.one_le_two_pow
  have h2 : c * (2 ^ (2 ^ E) + 1) ≤ 2 ^ c * (2 * 2 ^ (2 ^ E)) :=
    Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self) (by omega)
  have h3 : 2 ^ c * (2 * 2 ^ (2 ^ E)) = 2 ^ (c + 1 + 2 ^ E) := by
    rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
  have h4 : c + 1 + 2 ^ E ≤ 2 ^ (c + 1 + E + 1) := by
    have hc : c + 1 ≤ 2 ^ (c + 1 + E) :=
      (Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hE : 2 ^ E ≤ 2 ^ (c + 1 + E) := Nat.pow_le_pow_right (by decide) (by omega)
    have hdbl : 2 ^ (c + 1 + E) + 2 ^ (c + 1 + E) = 2 ^ (c + 1 + E + 1) := by
      rw [← Nat.two_mul, ← Nat.pow_succ']
    omega
  have h5 : c + 1 + E + 1 ≤ (c + C₀ + 1610) * (a + 1) := by
    have hmul : (c + C₀ + 1610) * (a + 1) = (c + C₀) * (a + 1) + 1610 * (a + 1) := by ring
    have hge : c + C₀ ≤ (c + C₀) * (a + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos a)
    dsimp only [E]; omega
  calc c * (2 ^ (2 ^ E) + 1)
      ≤ 2 ^ c * (2 * 2 ^ (2 ^ E)) := h2
    _ = 2 ^ (c + 1 + 2 ^ E) := h3
    _ ≤ 2 ^ (2 ^ (c + 1 + E + 1)) := Nat.pow_le_pow_right (by decide) h4
    _ ≤ 2 ^ (2 ^ ((c + C₀ + 1610) * (a + 1))) :=
        Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) h5)

/-- **Theorem 4 (`thm:construction ALCH`)**: For ALCH ontologies, `ALC(Σ)` interpolants (whenever
they exist) are represented as well-formed, signature-respecting DAGs of double-exponential size
and are computed by `alchInterpolantDAG` in double-exponential deterministic multi-tape Turing
machine time and space. -/
theorem thm_construction_alch :
    ∃ C : ℕ,
      Turing.MultiTapeTM.ComputableInTimeAndSpace alchInterpolantDAG encALCHQuery encConceptDAG
        (fun q => 2 ^ (2 ^ (C * (q.wordSize + 1))))
        (fun q => 2 ^ (2 ^ (C * (q.wordSize + 1)))) ∧
      (∀ q : ALCHQuery, (alchInterpolantDAG q).size ≤ 2 ^ (2 ^ (C * (q.wordSize + 1)))) ∧
      (∀ q : ALCHQuery,
        (∃ E : Concept ℕ ℕ, IsALCInterpolantALCH.{u} q.toOntology q.C₀ q.D₀ q.toSignature E) →
          let dag := alchInterpolantDAG q
          dag.WellFormed ∧ dag.InSignature q.toSignature ∧
            IsALCInterpolantALCH.{u} q.toOntology q.C₀ q.D₀ q.toSignature dag.unfold) := by
  have hν : ComputableInPolyTime (fun raw : RawALCH => (subListALCH raw).length)
      encRawALCH encUnary :=
    ptLength computableInPolyTime_subListALCH
  obtain ⟨C₀, hOraw⟩ := exists_computableInO_pad_tower2
    computableInPolyTime_alchInterpolantDAGPad hν
  have hOq : ComputableInO alchInterpolantDAG encALCHQuery encConceptDAG
      (fun q => 2 ^ (2 ^ ((subListALCH q.toRaw).length + (encRawALCH q.toRaw).length + C₀)))
      (fun q => 2 ^ (2 ^ ((subListALCH q.toRaw).length + (encRawALCH q.toRaw).length + C₀))) := by
    have h1 := hOraw.of_encIn_eq (encD := encALCHQuery) ALCHQuery.toRaw
      (fun q => (encALCHQuery_apply q).symm)
    have hEq : (fun a => alchInterpolantDAGPad a (2 ^ 2 ^ (subListALCH a).length)) ∘
        ALCHQuery.toRaw = alchInterpolantDAG := funext fun q => (alchInterpolantDAG_eq q).symm
    rwa [hEq] at h1
  rcases hOq with ⟨c, hTS, _⟩
  refine ⟨c + C₀ + 1610, ?_, ?_, fun q hEx => alchInterpolantDAG_correct.{u} q hEx⟩
  · refine hTS.mono (fun q => ?_) (fun q => ?_)
    · have hsub := length_subListALCH_le q
      have henc := length_encALCHQuery_le q
      rw [encALCHQuery_apply] at henc
      have hmono : 2 ^ (2 ^ ((subListALCH q.toRaw).length + (encRawALCH q.toRaw).length + C₀)) ≤
          2 ^ (2 ^ (2 * (q.wordSize + 1) + 1600 * (q.wordSize + 1) + C₀)) :=
        Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega))
      exact (Nat.mul_le_mul_left c (Nat.add_le_add_right hmono 1)).trans
        (tower2_absorb c C₀ q.wordSize)
    · have hsub := length_subListALCH_le q
      have henc := length_encALCHQuery_le q
      rw [encALCHQuery_apply] at henc
      have hmono : 2 ^ (2 ^ ((subListALCH q.toRaw).length + (encRawALCH q.toRaw).length + C₀)) ≤
          2 ^ (2 ^ (2 * (q.wordSize + 1) + 1600 * (q.wordSize + 1) + C₀)) :=
        Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega))
      exact (Nat.mul_le_mul_left c (Nat.add_le_add_right hmono 1)).trans
        (tower2_absorb c C₀ q.wordSize)
  · intro q
    refine (alchInterpolantDAG_size_le q).trans ?_
    refine Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) ?_)
    have hmul : 20 * (q.wordSize + 1) ≤ (c + C₀ + 1610) * (q.wordSize + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega

/-- **Theorem 4 (`thm:construction ALCH`, arbitrary-signature DAG existence)**: For any finite ALCH
ontology `O`, ALC concepts `C₀, D₀`, and arbitrary (possibly infinite) signature `sig` in any
universe `u`, if an `ALC(sig)` interpolant exists then there exists a well-formed,
signature-respecting `ConceptDAG` interpolant of double-exponential size
`≤ 2 ^ (2 ^ (C * (‖O‖ + ‖C₀‖ + ‖D₀‖ + 1)))`. -/
theorem thm_construction_alch_exists_dag :
    ∃ C : ℕ, ∀ (O : ALCHOntology ℕ ℕ) (C₀ D₀ : Concept ℕ ℕ),
      C₀.IsALC → D₀.IsALC → ∀ (sig : Signature ℕ ℕ),
        (∃ E : Concept ℕ ℕ, IsALCInterpolantALCH.{u} O C₀ D₀ sig E) →
          ∃ dag : ConceptDAG ℕ ℕ,
            dag.WellFormed ∧ dag.InSignature sig ∧
              IsALCInterpolantALCH.{u} O C₀ D₀ sig dag.unfold ∧
              dag.size ≤ 2 ^ (2 ^ (C * (O.wordSize + C₀.wordSize + D₀.wordSize + 1))) := by
  refine ⟨20, fun O C₀ D₀ hC₀ hD₀ sig hEx => ?_⟩
  let q := ALCHQuery.ofOntology O C₀ D₀ hC₀ hD₀ sig
  have hO : q.toOntology = O := ALCHQuery.ofOntology_toOntology O C₀ D₀ hC₀ hD₀ sig
  have hSig : q.toSignature = restrictSigALCH O C₀ D₀ sig :=
    ALCHQuery.ofOntology_toSignature O C₀ D₀ hC₀ hD₀ sig
  have hC : q.C₀ = C₀ := ALCHQuery.ofOntology_C₀ O C₀ D₀ hC₀ hD₀ sig
  have hD : q.D₀ = D₀ := ALCHQuery.ofOntology_D₀ O C₀ D₀ hC₀ hD₀ sig
  have hExQ : ∃ E : Concept ℕ ℕ,
      IsALCInterpolantALCH.{u} q.toOntology q.C₀ q.D₀ q.toSignature E := by
    rw [hO, hC, hD, hSig]
    exact (alch_interpolant_iff_restrictSig.{u} hC₀ hD₀).mp hEx
  obtain ⟨hWF, hInSigQ, hInterpQ⟩ := alchInterpolantDAG_correct.{u} q hExQ
  have hInSig : (alchInterpolantDAG q).InSignature sig := by
    rw [ConceptDAG.inSignature_iff] at hInSigQ ⊢
    intro nd hnd
    have h1 := hInSigQ nd hnd
    rw [hSig] at h1
    cases nd with
    | top => exact ConceptDAG.nodeInSignature_top sig
    | atom A =>
      rw [ConceptDAG.nodeInSignature_atom] at h1 ⊢
      exact (Concept.inSignature_atom A).mp
        (inSignature_of_restrictSigALCH ((Concept.inSignature_atom A).mpr h1))
    | neg i => exact ConceptDAG.nodeInSignature_neg sig i
    | and i j => exact ConceptDAG.nodeInSignature_and sig i j
    | existsRole r i =>
      rw [ConceptDAG.nodeInSignature_existsRole] at h1 ⊢
      exact (Concept.inSignature_existsRole_iff.mp
        (inSignature_of_restrictSigALCH
          (Concept.inSignature_existsRole_iff.mpr ⟨h1, Concept.inSignature_top⟩))).1
  have hInterp : IsALCInterpolantALCH.{u} O C₀ D₀ sig (alchInterpolantDAG q).unfold := by
    rw [hO, hC, hD, hSig] at hInterpQ
    exact isALCInterpolantALCH_of_restrictSig hInterpQ
  have hSz : (alchInterpolantDAG q).size ≤
      2 ^ (2 ^ (20 * (O.wordSize + C₀.wordSize + D₀.wordSize + 1))) := by
    refine (alchInterpolantDAG_size_le q).trans ?_
    refine Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) ?_)
    rw [ALCHQuery.wordSize_eq, hO, hC, hD]
    omega
  exact ⟨alchInterpolantDAG q, hWF, hInSig, hInterp, hSz⟩

end Papers.arxiv_2507_15689
