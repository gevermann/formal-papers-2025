module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Meer, Adrian Wurm, "Some structural
   complexity results for $\exists\mathbb R$", arXiv:2502.00680,
   https://arxiv.org/abs/2502.00680, DOI: https://doi.org/10.1007/978-3-031-95908-0_22. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00680.DescriptiveComplexityFPCompile
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Functional Fixed-Point Logic Equals Constant-Free Polynomial-Time BSS Computation (Theorem 4)

This module proves polynomial-time computability of the `FFP^0`-to-`OptOp` compiler from
`DescriptiveComplexityFPCompile` and derives the backward inclusions
`FFP^0 ⊆ PolyTimeBSSPartialFunc`, `FFP^0_total ⊆ PolyTimeBSSFunc`, and `FP^0 ⊆ BP(P_R^0)`.
Combining with the forward inclusions from `DescriptiveComplexityFPBSS` yields **Theorem 4**
(`satz:dkt-fuer-prn`) of Meer and Wurm (`arXiv:2502.00680`).

## Main results

* `Papers.arxiv_2502_00680.FFP0_subset_PolyTimeBSSPartialFunc`: every `FFP^0` partial function is
  computable in polynomial time by a constant-free deterministic BSS machine.
* `Papers.arxiv_2502_00680.FFP0Total_subset_PolyTimeBSSFunc`: total specialization.
* `Papers.arxiv_2502_00680.FP0_subset_BP_PR0`: Boolean decision specialization `FP^0 ⊆ BP(P_R^0)`.
* `Papers.arxiv_2502_00680.FFP0_eq_PolyTimeBSSPartialFunc`,
  `Papers.arxiv_2502_00680.FFP0Total_eq_PolyTimeBSSFunc`,
  `Papers.arxiv_2502_00680.FP0_eq_BP_PR0`: **Theorem 4 (`satz:dkt-fuer-prn`)**.
-/

public section

namespace Papers.arxiv_2502_00680

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

private theorem pt_of_eq {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encIn encOut) (h : ∀ a, g a = f a) :
    ComputableInPolyTime g encIn encOut :=
  hf.of_enc_eq fun a => congrArg encOut (h a)

/-! ### Polynomial-time computability of `encodeOptOps ∘ compileFFP0Term` -/

private theorem pt_compileFFP0Term {γ : List ℕ} {d : ℕ} (t : FFP0Term γ d) :
    ComputableInPolyTime
      (fun p : (List Bool × List ℕ) × (List ℕ × ℕ) =>
        encodeOptOps (compileFFP0Term t p.1.1 p.1.2 p.2.1 p.2.2))
      (encPair (encPair encBits (encList encUnary)) (encPair (encList encUnary) encUnary))
      encBits := by
  let encIn := encPair (encPair encBits (encList encUnary)) (encPair (encList encUnary) encUnary)
  have hW : ComputableInPolyTime (fun p : (List Bool × List ℕ) × (List ℕ × ℕ) => p.1.1)
      encIn encBits := (fst _ _).comp (fst _ _)
  have hFP : ComputableInPolyTime (fun p : (List Bool × List ℕ) × (List ℕ × ℕ) => p.1.2)
      encIn (encList encUnary) := (snd _ _).comp (fst _ _)
  have hRho : ComputableInPolyTime (fun p : (List Bool × List ℕ) × (List ℕ × ℕ) => p.2.1)
      encIn (encList encUnary) := (fst _ _).comp (snd _ _)
  have hFB : ComputableInPolyTime (fun p : (List Bool × List ℕ) × (List ℕ × ℕ) => p.2.2)
      encIn encUnary := (snd _ _).comp (snd _ _)
  have hLenW : ComputableInPolyTime (fun p : (List Bool × List ℕ) × (List ℕ × ℕ) => p.1.1.length)
      encIn encUnary := length_bits.comp hW
  induction t with
  | rat q => exact .const (encodeOptOps (optPushRat q))
  | rank v =>
    exact pt_encode_optPushNat.comp (listGetDWithInput hRho (.const v.val) 0)
  | chi φ =>
    have hEv := (pt_discreteFOEvalNat φ).comp (hW.prod hRho)
    have h : ComputableInPolyTime
        (fun p : (List Bool × List ℕ) × (List ℕ × ℕ) =>
          if discreteFOEvalNat p.1.1 φ p.2.1 then encodeOptOps (optPushNat 1)
          else encodeOptOps (optPushNat 0))
        encIn encBits :=
      ComputableInPolyTime.ite' hEv
        (.const (encodeOptOps (optPushNat 1))) (.const (encodeOptOps (optPushNat 0)))
    exact pt_of_eq h fun p => by
      rw [compileFFP0Term_chi]; cases discreteFOEvalNat p.1.1 φ p.2.1 <;> rfl
  | add _ _ ihA ihB =>
    have h := bitsAppend (bitsAppend ihA ihB) (.const (encodeOptOp .optAdd))
    exact pt_of_eq h fun p => by
      rw [compileFFP0Term_add]; simp
  | sub _ _ ihA ihB =>
    have h := bitsAppend (bitsAppend ihA ihB) (.const (encodeOptOps [.neg, .optAdd]))
    exact pt_of_eq h fun p => by
      rw [compileFFP0Term_sub, encodeOptOps_append, encodeOptOps_append]
  | mul _ _ ihA ihB =>
    have h := bitsAppend (bitsAppend ihA ihB) (.const (encodeOptOp .optMul))
    exact pt_of_eq h fun p => by
      rw [compileFFP0Term_mul]; simp
  | div _ _ ihA ihB =>
    have h := bitsAppend (bitsAppend ihA ihB) (.const (encodeOptOp .optDiv))
    exact pt_of_eq h fun p => by
      rw [compileFFP0Term_div]; simp
  | sg _ ihA =>
    have h := bitsAppend ihA (.const (encodeOptOp .optSg))
    exact pt_of_eq h fun p => by
      rw [compileFFP0Term_sg]; simp
  | maxOver k body ihBody =>
    have hTups : ComputableInPolyTime
        (fun p : (List Bool × List ℕ) × (List ℕ × ℕ) => enumTuplesNat p.1.1.length k)
        encIn (encList (encList encUnary)) := (pt_enumTuplesNat k).comp hLenW
    have hEmpty : ComputableInPolyTime
        (fun p : (List Bool × List ℕ) × (List ℕ × ℕ) => (enumTuplesNat p.1.1.length k).isEmpty)
        encIn encBool := (listIsEmpty' (encList encUnary)).comp hTups
    have hHd : ComputableInPolyTime
        (fun p : (List Bool × List ℕ) × (List ℕ × ℕ) => (enumTuplesNat p.1.1.length k).headD [])
        encIn (encList encUnary) := (headD (encA := encList encUnary) []).comp hTups
    have hTl : ComputableInPolyTime
        (fun p : (List Bool × List ℕ) × (List ℕ × ℕ) => (enumTuplesNat p.1.1.length k).tail)
        encIn (encList (encList encUnary)) := (listTail (encList encUnary)).comp hTups
    have hFirst : ComputableInPolyTime
        (fun p : (List Bool × List ℕ) × (List ℕ × ℕ) =>
          encodeOptOps (compileFFP0Term body p.1.1 p.1.2
            (p.2.1 ++ (enumTuplesNat p.1.1.length k).headD []) p.2.2))
        encIn encBits :=
      ihBody.comp ((fst _ _).prod (((listAppend encUnary).comp (hRho.prod hHd)).prod hFB))
    have hStep : ComputableInPolyTime
        (fun q : ((List Bool × List ℕ) × (List ℕ × ℕ)) × List ℕ =>
          encodeOptOps (compileFFP0Term body q.1.1.1 q.1.1.2 (q.1.2.1 ++ q.2) q.1.2.2) ++
          encodeOptOp .optMax)
        (encPair encIn (encList encUnary)) encBits := by
      have hArg : ComputableInPolyTime
          (fun q : ((List Bool × List ℕ) × (List ℕ × ℕ)) × List ℕ =>
            ((q.1.1.1, q.1.1.2), (q.1.2.1 ++ q.2, q.1.2.2)))
          (encPair encIn (encList encUnary)) encIn :=
        ((fst _ _).comp (fst _ _)).prod
          (((listAppend encUnary).comp ((hRho.comp (fst _ _)).prod (snd _ _))).prod
            (hFB.comp (fst _ _)))
      exact bitsAppend (ihBody.comp hArg) (.const (encodeOptOp .optMax))
    have hRest : ComputableInPolyTime
        (fun p : (List Bool × List ℕ) × (List ℕ × ℕ) =>
          (enumTuplesNat p.1.1.length k).tail.flatMap fun x =>
            encodeOptOps (compileFFP0Term body p.1.1 p.1.2 (p.2.1 ++ x) p.2.2) ++
            encodeOptOp .optMax)
        encIn encBits :=
      flatMapToBitsWithInput hTl hStep
    have hComb := ComputableInPolyTime.ite' hEmpty
      (.const (encodeOptOps optPushNone)) (bitsAppend hFirst hRest)
    refine pt_of_eq hComb fun p => ?_
    cases ht : enumTuplesNat p.1.1.length k with
    | nil => rw [compileFFP0Term_maxOver, ht]; simp
    | cons s ss =>
      rw [compileFFP0Term_maxOver, ht]
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        List.headD_cons, List.tail_cons, encodeOptOps_append, encodeOptOps_flatMap]
      congr 1
  | @fpApp γ' _ idx args =>
    let r := γ'[idx.val]'idx.isLt
    have hArgs : ComputableInPolyTime
        (fun p : (List Bool × List ℕ) × (List ℕ × ℕ) =>
          (List.finRange r).map fun i => p.2.1.getD (args i).val 0)
        encIn (encList encUnary) :=
      mapConst (List.finRange r) fun i _ => listGetDWithInput hRho (.const (args i).val) 0
    have hTV : ComputableInPolyTime
        (fun p : (List Bool × List ℕ) × (List ℕ × ℕ) =>
          tupleValList p.1.1.length ((List.finRange r).map fun i => p.2.1.getD (args i).val 0))
        encIn encUnary := by
      refine pt_of_eq ((pt_tupleValList_fixed r).comp (hLenW.prod hArgs)) fun p => ?_
      have hlen : ((List.finRange r).map fun i => p.2.1.getD (args i).val 0).length = r := by simp
      have htake := List.take_of_length_le (le_of_eq hlen)
      simp only [Function.comp_def, htake]
    have hAddr := unary_add' (listGetDWithInput hFP (.const idx.val) 0) hTV
    have h := bitsAppend (pt_encode_optSetAddr.comp hAddr) (.const (encodeOptOp .loadSlot))
    exact pt_of_eq h fun p => by rw [compileFFP0Term_fpApp]; simp [r]
  | fixpoint r body args ihBody =>
    have hSz : ComputableInPolyTime
        (fun p : (List Bool × List ℕ) × (List ℕ × ℕ) => p.1.1.length ^ r)
        encIn encUnary := (unary_pow r).comp hLenW
    have hRangeSz : ComputableInPolyTime
        (fun p : (List Bool × List ℕ) × (List ℕ × ℕ) => List.range (p.1.1.length ^ r))
        encIn (encList encUnary) := range.comp hSz
    have hTmp : ComputableInPolyTime
        (fun p : (List Bool × List ℕ) × (List ℕ × ℕ) => p.2.2 + p.1.1.length ^ r)
        encIn encUnary := unary_add' hFB hSz
    have hBodyFree : ComputableInPolyTime
        (fun p : (List Bool × List ℕ) × (List ℕ × ℕ) => p.2.2 + 2 * p.1.1.length ^ r)
        encIn encUnary := unary_add' hFB (unary_mul' (.const 2) hSz)
    -- Step A: initOps
    have hInit : ComputableInPolyTime
        (fun p : (List Bool × List ℕ) × (List ℕ × ℕ) =>
          (List.range (p.1.1.length ^ r)).flatMap fun j =>
            encodeOptOps optPushNone ++ encodeOptOps (optSetAddr (p.2.2 + j)) ++
            encodeOptOp .storeSlot)
        encIn encBits :=
      flatMapToBitsWithInput hRangeSz
        (bitsAppend (bitsAppend (.const (encodeOptOps optPushNone))
          (pt_encode_optSetAddr.comp (unary_add' (hFB.comp (fst _ _)) (snd _ _))))
          (.const (encodeOptOp .storeSlot)))
    -- Pass 1
    have hTups : ComputableInPolyTime
        (fun p : (List Bool × List ℕ) × (List ℕ × ℕ) => enumTuplesNat p.1.1.length r)
        encIn (encList (encList encUnary)) := (pt_enumTuplesNat r).comp hLenW
    have hBodyArg : ComputableInPolyTime
        (fun q : ((List Bool × List ℕ) × (List ℕ × ℕ)) × List ℕ =>
          ((q.1.1.1, q.1.2.2 :: q.1.1.2), (q.1.2.1 ++ q.2, q.1.2.2 + 2 * q.1.1.1.length ^ r)))
        (encPair encIn (encList encUnary)) encIn :=
      ((hW.comp (fst _ _)).prod ((cons encUnary).comp
        ((hFB.comp (fst _ _)).prod (hFP.comp (fst _ _))))).prod
        (((listAppend encUnary).comp ((hRho.comp (fst _ _)).prod (snd _ _))).prod
          (hBodyFree.comp (fst _ _)))
    have hPass1Step : ComputableInPolyTime
        (fun q : ((List Bool × List ℕ) × (List ℕ × ℕ)) × List ℕ =>
          encodeOptOps (compileFFP0Term body q.1.1.1 (q.1.2.2 :: q.1.1.2)
            (q.1.2.1 ++ q.2) (q.1.2.2 + 2 * q.1.1.1.length ^ r)) ++
          encodeOptOps (optSetAddr (q.1.2.2 + q.1.1.1.length ^ r +
            tupleValList q.1.1.1.length (q.2.take r))) ++
          encodeOptOp .storeSlot)
        (encPair encIn (encList encUnary)) encBits :=
      bitsAppend (bitsAppend (ihBody.comp hBodyArg)
        (pt_encode_optSetAddr.comp (unary_add' (hTmp.comp (fst _ _))
          ((pt_tupleValList_fixed r).comp ((hLenW.comp (fst _ _)).prod (snd _ _))))))
        (.const (encodeOptOp .storeSlot))
    have hPass1Raw : ComputableInPolyTime
        (fun p : (List Bool × List ℕ) × (List ℕ × ℕ) =>
          (enumTuplesNat p.1.1.length r).flatMap fun x =>
            encodeOptOps (compileFFP0Term body p.1.1 (p.2.2 :: p.1.2)
              (p.2.1 ++ x) (p.2.2 + 2 * p.1.1.length ^ r)) ++
            encodeOptOps (optSetAddr (p.2.2 + p.1.1.length ^ r +
              tupleValList p.1.1.length (x.take r))) ++
            encodeOptOp .storeSlot)
        encIn encBits :=
      flatMapToBitsWithInput hTups hPass1Step
    have hPass1 : ComputableInPolyTime
        (fun p : (List Bool × List ℕ) × (List ℕ × ℕ) =>
          (enumTuplesNat p.1.1.length r).flatMap fun x =>
            encodeOptOps (compileFFP0Term body p.1.1 (p.2.2 :: p.1.2)
              (p.2.1 ++ x) (p.2.2 + 2 * p.1.1.length ^ r)) ++
            encodeOptOps (optSetAddr (p.2.2 + p.1.1.length ^ r +
              tupleValList p.1.1.length x)) ++
            encodeOptOp .storeSlot)
        encIn encBits := by
      refine pt_of_eq hPass1Raw fun p => ?_
      refine List.flatMap_congr fun x hx => ?_
      have hlen : x.length = r := by
        rw [enumTuplesNat_eq_map] at hx
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
        exact finTupleToList_length u
      have htake := List.take_of_length_le (le_of_eq hlen)
      rw [htake]
    -- Pass 2
    have hPass2 : ComputableInPolyTime
        (fun p : (List Bool × List ℕ) × (List ℕ × ℕ) =>
          (List.range (p.1.1.length ^ r)).flatMap fun j =>
            encodeOptOps (optSetAddr (p.2.2 + j)) ++ encodeOptOp .loadSlot ++
            encodeOptOps (optSetAddr (p.2.2 + p.1.1.length ^ r + j)) ++
            encodeOptOps [.loadSlot, .optCoalesce] ++
            encodeOptOps (optSetAddr (p.2.2 + j)) ++ encodeOptOp .storeSlot)
        encIn encBits :=
      flatMapToBitsWithInput hRangeSz
        (bitsAppend (bitsAppend (bitsAppend (bitsAppend (bitsAppend
          (pt_encode_optSetAddr.comp (unary_add' (hFB.comp (fst _ _)) (snd _ _)))
          (.const (encodeOptOp .loadSlot)))
          (pt_encode_optSetAddr.comp (unary_add' (hTmp.comp (fst _ _)) (snd _ _))))
          (.const (encodeOptOps [.loadSlot, .optCoalesce])))
          (pt_encode_optSetAddr.comp (unary_add' (hFB.comp (fst _ _)) (snd _ _))))
          (.const (encodeOptOp .storeSlot)))
    have hRound : ComputableInPolyTime
        (fun p : (List Bool × List ℕ) × (List ℕ × ℕ) => _ ++ _) encIn encBits :=
      bitsAppend hPass1 hPass2
    have hIter : ComputableInPolyTime
        (fun p : (List Bool × List ℕ) × (List ℕ × ℕ) =>
          (List.range (p.1.1.length ^ r)).flatMap fun _ =>
            ((enumTuplesNat p.1.1.length r).flatMap fun x =>
              encodeOptOps (compileFFP0Term body p.1.1 (p.2.2 :: p.1.2)
                (p.2.1 ++ x) (p.2.2 + 2 * p.1.1.length ^ r)) ++
              encodeOptOps (optSetAddr (p.2.2 + p.1.1.length ^ r +
                tupleValList p.1.1.length x)) ++
              encodeOptOp .storeSlot) ++
            ((List.range (p.1.1.length ^ r)).flatMap fun j =>
              encodeOptOps (optSetAddr (p.2.2 + j)) ++ encodeOptOp .loadSlot ++
              encodeOptOps (optSetAddr (p.2.2 + p.1.1.length ^ r + j)) ++
              encodeOptOps [.loadSlot, .optCoalesce] ++
              encodeOptOps (optSetAddr (p.2.2 + j)) ++ encodeOptOp .storeSlot))
        encIn encBits :=
      flatMapToBitsWithInput hRangeSz (hRound.comp (fst encIn encUnary))
    -- Step C: final load
    have hArgs : ComputableInPolyTime
        (fun p : (List Bool × List ℕ) × (List ℕ × ℕ) =>
          (List.finRange r).map fun i => p.2.1.getD (args i).val 0)
        encIn (encList encUnary) :=
      mapConst (List.finRange r) fun i _ => listGetDWithInput hRho (.const (args i).val) 0
    have hTVArg : ComputableInPolyTime
        (fun p : (List Bool × List ℕ) × (List ℕ × ℕ) =>
          tupleValList p.1.1.length ((List.finRange r).map fun i => p.2.1.getD (args i).val 0))
        encIn encUnary := by
      refine pt_of_eq ((pt_tupleValList_fixed r).comp (hLenW.prod hArgs)) fun p => ?_
      have hlen : ((List.finRange r).map fun i => p.2.1.getD (args i).val 0).length = r := by simp
      have htake := List.take_of_length_le (le_of_eq hlen)
      simp only [Function.comp_def, htake]
    have hFinal := bitsAppend (pt_encode_optSetAddr.comp (unary_add' hFB hTVArg))
      (.const (encodeOptOp .loadSlot))
    have hAll := bitsAppend (bitsAppend hInit hIter) hFinal
    refine pt_of_eq hAll fun p => ?_
    rw [compileFFP0Term_fixpoint]
    simp only [encodeOptOps_append, encodeOptOps_flatMap, encodeOptOps_cons, encodeOptOps_nil,
      List.append_nil, List.append_assoc, Function.comp_def]

/-! ### Backward inclusions and Theorem 4 (`satz:dkt-fuer-prn`) -/

private theorem closed_compile_props (t : FFP0Term [] 0) :
    ComputableInPolyTime (fun w => encodeOptOps (compileFFP0Term t w [] [] 0 ++ [.halt]))
      encBits encBits ∧
    (∀ w, evalOptOps 0 (fun _ => none) [] (compileFFP0Term t w [] [] 0 ++ [.halt]) =
      t.eval w .nil Fin.elim0) ∧
    (∀ w, optWellFormed (fun _ => False) 0 (compileFFP0Term t w [] [] 0 ++ [.halt])) ∧
    (∀ w, optMaxAddr 0 (compileFFP0Term t w [] [] 0 ++ [.halt]) ≤ t.ramPoly.eval w.length) := by
  have hPT : ComputableInPolyTime (fun w => encodeOptOps (compileFFP0Term t w [] [] 0 ++ [.halt]))
      encBits encBits := by
    have hArg : ComputableInPolyTime (fun w : List Bool => ((w, ([] : List ℕ)), (([] : List ℕ), 0)))
        encBits
        (encPair (encPair encBits (encList encUnary)) (encPair (encList encUnary) encUnary)) :=
      (id'.prod (const ([] : List ℕ))).prod ((const ([] : List ℕ)).prod (const 0))
    have h := bitsAppend ((pt_compileFFP0Term t).comp hArg) (.const (encodeOptOp .halt))
    exact pt_of_eq h fun w => by simp
  refine ⟨hPT, fun w => ?_, fun w => ?_, fun w => ?_⟩
  · have hEnv : EnvMatches w.length (.nil : FFP0Env w.length []) [] (fun _ => none)
        (fun _ => False) 0 := fun idx => Fin.elim0 idx
    obtain ⟨addr', slots', _, _, _, _, hEv, _, _⟩ :=
      compileFFP0Term_spec t w .nil [] Fin.elim0 0 0 (fun _ => none) (fun _ => False) hEnv
    exact hEv [] [.halt]
  · have hEnv : EnvMatches w.length (.nil : FFP0Env w.length []) [] (fun _ => none)
        (fun _ => False) 0 := fun idx => Fin.elim0 idx
    obtain ⟨_, _, _, _, _, _, _, _, hWF⟩ :=
      compileFFP0Term_spec t w .nil [] Fin.elim0 0 0 (fun _ => none) (fun _ => False) hEnv
    exact hWF [.halt] trivial
  · have hEnv : EnvMatches w.length (.nil : FFP0Env w.length []) [] (fun _ => none)
        (fun _ => False) 0 := fun idx => Fin.elim0 idx
    obtain ⟨addr', _, _, hA', _, _, _, hMax, _⟩ :=
      compileFFP0Term_spec t w .nil [] Fin.elim0 0 0 (fun _ => none) (fun _ => False) hEnv
    have hm := hMax [.halt]
    rw [optMaxAddr_other _ (op := .halt) (by decide) (by decide) (by decide), optMaxAddr_nil] at hm
    simp only [Nat.zero_add, max_self, Nat.zero_max] at hA' hm
    have hrp := ramSlots_le_ramPoly t w.length
    exact hm.trans (by omega)

/-- Backward inclusion `FFP^0 ⊆ PolyTimeBSSPartialFunc`: every closed `FFP^0` term is computed in
polynomial time by an oracle-free deterministic constant-free BSS machine. -/
theorem FFP0_subset_PolyTimeBSSPartialFunc : FFP0 ⊆ PolyTimeBSSPartialFunc := by
  rintro f ⟨t, ht⟩
  obtain ⟨hPT, hEv, hWF, hAddr⟩ := closed_compile_props t
  obtain ⟨M, hfree, p, hMatch⟩ := exists_bssMachine_for_optOps hPT hWF t.ramPoly hAddr false
  refine ⟨M, hfree, p, fun w => ?_⟩
  have hm := hMatch w
  rw [hEv w, ht w] at hm
  cases hfw : f w with
  | none =>
    rw [hfw, OptHaltMatches_false_none_iff] at hm
    exact ⟨by simp [hm], BSSMachine.outputAt_of_halted_false hm⟩
  | some v =>
    rw [hfw, OptHaltMatches_false_some_iff] at hm
    exact ⟨by simp [hm.1], (BSSMachine.outputAt_of_halted_true hm.1).trans (congrArg some hm.2)⟩

/-- Backward inclusion `FFP0Total ⊆ PolyTimeBSSFunc`. -/
theorem FFP0Total_subset_PolyTimeBSSFunc : FFP0Total ⊆ PolyTimeBSSFunc :=
  fun _ hf => FFP0_subset_PolyTimeBSSPartialFunc hf

/-- Backward inclusion `FP^0 ⊆ BP(P_R^0)`. -/
theorem FP0_subset_BP_PR0 : FP0 ⊆ BP_PR0 := by
  rintro L ⟨t, ht⟩
  obtain ⟨hPT, hEv, hWF, hAddr⟩ := closed_compile_props t
  obtain ⟨M, hfree, p, hMatch⟩ := exists_bssMachine_for_optOps hPT hWF t.ramPoly hAddr true
  refine ⟨M, hfree, p, fun w => ?_⟩
  have hm := hMatch w
  rw [hEv w, OptHaltMatches_true_iff] at hm
  simp only [BSSMachine.decidesIn_iff]
  by_cases hw : w ∈ L
  · simp only [hw]
    rw [(ht w).1 hw] at hm
    simpa using hm
  · simp only [hw]
    rw [(ht w).2 hw] at hm
    have h01 : (some (0 : ℝ) ≠ some (1 : ℝ)) := by norm_num
    simpa [h01] using hm

/-- **Theorem 4 (`satz:dkt-fuer-prn`, partial-function form)**: on ranked discrete `ℝ`-structures,
the partial real-valued functions definable in functional fixed-point logic `FFP^0` are exactly
those computable in polynomial time by constant-free deterministic BSS machines. -/
theorem FFP0_eq_PolyTimeBSSPartialFunc : FFP0 = PolyTimeBSSPartialFunc :=
  Set.Subset.antisymm FFP0_subset_PolyTimeBSSPartialFunc PolyTimeBSSPartialFunc_subset_FFP0

/-- **Theorem 4 (`satz:dkt-fuer-prn`, total-function form)**: on ranked discrete `ℝ`-structures,
the total real-valued functions definable in `FFP^0` are exactly those computable in polynomial time
by constant-free deterministic BSS machines. -/
theorem FFP0Total_eq_PolyTimeBSSFunc : FFP0Total = PolyTimeBSSFunc :=
  Set.Subset.antisymm FFP0Total_subset_PolyTimeBSSFunc PolyTimeBSSFunc_subset_FFP0Total

/-- **Theorem 4 (`satz:dkt-fuer-prn`, decision-problem form)**: `FP^0 = BP(P_R^0)`. -/
theorem FP0_eq_BP_PR0 : FP0 = BP_PR0 :=
  Set.Subset.antisymm FP0_subset_BP_PR0 BP_PR0_subset_FP0

end Papers.arxiv_2502_00680
