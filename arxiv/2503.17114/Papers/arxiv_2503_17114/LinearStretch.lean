module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neha Kuntewar, Jayalal Sarma, "Range
   Avoidance in Boolean Circuits via Turan-type Bounds", arXiv:2503.17114,
   https://arxiv.org/abs/2503.17114. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17114.LinearStretchPolyBase
public import Papers.arxiv_2503_17114.Reductions
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size

/-!
# Linear-Stretch `Mon-NC⁰₃-Avoid` (`FP`) and Main Theorems

This module proves polynomial-time (`FP`) computability of `solveMonNC03Avoid` unconditionally
under standard Lean axioms, yielding the paper's headline algorithmic results:

- `thm_improvedmonavoid` (Main Theorem): deterministic polynomial-time algorithm for
  `Mon-NC⁰₃-Avoid` with linear stretch `m > n`.
- `thm_monavoid`: deterministic polynomial-time algorithm for `Mon-NC⁰₃-Avoid` with quadratic
  stretch `m > c n²` (`m > n`).
- `thm_2_inter`: deterministic polynomial-time reduction from `2-Inter₃-Avoid` to `1-Inter₃-Avoid`.
- `prop_special_case1`: deterministic polynomial-time algorithm for monotone range avoidance when
  `m > m₁` (depth-`1` top layer).
-/

public section

namespace Papers.arxiv_2503_17114

open Cslib Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime

private theorem polyTime_congrL {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f g : α → β} (hg : ComputableInPolyTime g encA encB) (h : ∀ x, f x = g x) :
    ComputableInPolyTime f encA encB := by
  rwa [show f = g from funext h]

private theorem allWithInputL {α γ : Type} {encA : α ↪ List Bool} {encIn : γ ↪ List Bool}
    {test : γ → α → Bool} {list : γ → List α}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (htest : ComputableInPolyTime (fun p : γ × α => test p.1 p.2) (encPair encIn encA) encBool) :
    ComputableInPolyTime (fun x => (list x).all (test x)) encIn encBool :=
  allWith htest id' hlist

private theorem unary_le' {α : Type} {input : α ↪ List Bool} {left right : α → ℕ}
    (hleft : ComputableInPolyTime left input encUnary)
    (hright : ComputableInPolyTime right input encUnary) :
    ComputableInPolyTime (fun a => decide (left a ≤ right a)) input encBool :=
  polyTime_congrL (bool_not.comp (unary_lt' hright hleft)) fun a => by
    dsimp only [Function.comp_def]
    by_cases h : left a ≤ right a
    · simp [h, Nat.not_lt.mpr h]
    · simp [h, Nat.lt_of_not_ge h]

private def lsCase3Body (p : (ℕ × ℕ) × LSState) (cyc : List ℕ) : LSState :=
  let n := p.1.1
  let m := p.1.2
  let vm := p.2.1.1
  let active := p.2.1.2
  let outAssign := p.2.2.1
  if cyc.length ≤ active.length * 2 && cyc.all (fun v => decide (v < n + m)) then
    let recs := cycleStepRecords n vm active cyc
    let (vm', conflict) := applyCycleForcing vm recs
    let usedIds := recs.map fun r => r.1.1
    let active' := active.filter fun h => !usedIds.contains h.1.1
    let newAssign := (recs.map Prod.fst) ++ outAssign
    ((vm', active'), (newAssign, conflict))
  else ((vm, active), (outAssign, true))

private def lsCase2Body (p : (ℕ × ℕ) × LSState) (g : Gate3) : LSState :=
  let f := (gate3Forcing p.2.1.1 g).getD (false, (0, false))
  let vm' := setRootConst p.2.1.1 f.2.1 f.2.2
  let active' := p.2.1.2.filter fun h => h.1.1 != g.1.1
  ((vm', active'), ((g.1.1, f.1) :: p.2.2.1, false))

private def lsCase1Body (p : (ℕ × ℕ) × LSState) (g : Gate3) : LSState :=
  let b := (gate3Unreachable p.2.1.1 g).getD false
  let active' := p.2.1.2.filter fun h => h.1.1 != g.1.1
  ((p.2.1.1, active'), ((g.1.1, b) :: p.2.2.1, true))

private theorem computableInPolyTime_lsStep :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × LSState => lsStep p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encLSState) encLSState := by
  let encNM := encPair encUnary encUnary
  let encL := encPair (encList encVarVal) (encList encGate3)
  let encR := encPair (encList (encPair encNat encBool)) encBool
  let encIn := encPair encNM encLSState
  have pNM : ComputableInPolyTime (fun p : (ℕ × ℕ) × LSState => p.1) encIn encNM :=
    fst encNM encLSState
  have pN : ComputableInPolyTime (fun p : (ℕ × ℕ) × LSState => p.1.1) encIn encUnary :=
    (fst encUnary encUnary).comp pNM
  have pM : ComputableInPolyTime (fun p : (ℕ × ℕ) × LSState => p.1.2) encIn encUnary :=
    (snd encUnary encUnary).comp pNM
  have pSt : ComputableInPolyTime (fun p : (ℕ × ℕ) × LSState => p.2) encIn encLSState :=
    snd encNM encLSState
  have pVM : ComputableInPolyTime (fun p : (ℕ × ℕ) × LSState => p.2.1.1)
      encIn (encList encVarVal) :=
    (fst (encList encVarVal) (encList encGate3)).comp ((fst encL encR).comp pSt)
  have pAct : ComputableInPolyTime (fun p : (ℕ × ℕ) × LSState => p.2.1.2)
      encIn (encList encGate3) :=
    (snd (encList encVarVal) (encList encGate3)).comp ((fst encL encR).comp pSt)
  have pOut : ComputableInPolyTime (fun p : (ℕ × ℕ) × LSState => p.2.2.1)
      encIn (encList (encPair encNat encBool)) :=
    (fst (encList (encPair encNat encBool)) encBool).comp ((snd encL encR).comp pSt)
  have pDone : ComputableInPolyTime (fun p : (ℕ × ℕ) × LSState => p.2.2.2) encIn encBool :=
    (snd (encList (encPair encNat encBool)) encBool).comp ((snd encL encR).comp pSt)
  -- Case 3: signed cycle branch.
  have pG := computableInPolyTime_buildMaj3WGraph.comp (pNM.prod (pVM.prod pAct))
  have pCycOpt := computableInPolyTime_findZeroMod4Cycle.comp pG
  have hCycSome : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × LSState) × List ℕ => lsCase3Body q.1 q.2)
      (encPair encIn (encList encNat)) encLSState := by
    let encQ := encPair encIn (encList encNat)
    have q1 := fst encIn (encList encNat)
    have qCyc := snd encIn (encList encNat)
    have qN := pN.comp q1
    have qM := pM.comp q1
    have qVM := pVM.comp q1
    have qAct := pAct.comp q1
    have qOut := pOut.comp q1
    have hcond1 := unary_le' ((length_list encNat).comp qCyc)
      (unary_mul' ((length_list encGate3).comp qAct) (const 2))
    have hcond2 : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × LSState) × List ℕ =>
          q.2.all fun v => decide (v < q.1.1.1 + q.1.1.2)) encQ encBool := by
      refine allWithInputL qCyc ?_
      exact binary_lt' (snd encQ encNat)
        (unary_to_binary.comp (unary_add' (qN.comp (fst encQ encNat)) (qM.comp (fst encQ encNat))))
    have hrecs := computableInPolyTime_cycleStepRecords.comp
      ((qN.prod (qVM.prod qAct)).prod qCyc)
    have happ := computableInPolyTime_applyCycleForcing.comp (qVM.prod hrecs)
    have hvm' := (fst (encList encVarVal) encBool).comp happ
    have hconf := (snd (encList encVarVal) encBool).comp happ
    have hused := (map ((fst encNat encBool).comp (fst _ _))).comp hrecs
    have hact' : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × LSState) × List ℕ =>
          let recs := cycleStepRecords q.1.1.1 q.1.2.1.1 q.1.2.1.2 q.2
          let usedIds := recs.map fun r => r.1.1
          q.1.2.1.2.filter fun h => !usedIds.contains h.1.1)
        encQ (encList encGate3) := by
      refine filterWithInput qAct ?_
      exact bool_not.comp (contains (hused.comp (fst encQ encGate3))
        ((fst encNat _).comp ((fst _ encTT3).comp (snd encQ encGate3))))
    have hnewOut := (listAppend (encPair encNat encBool)).comp
      (((map (fst (encPair encNat encBool) _)).comp hrecs).prod qOut)
    have hbrT := (hvm'.prod hact').prod (hnewOut.prod hconf)
    have hbrF := (qVM.prod qAct).prod (qOut.prod (const (encOut := encBool) true))
    exact polyTime_congrL ((bool_and' hcond1 hcond2).ite hbrT hbrF) fun _ => rfl
  have hCase3 := optionElimWithInput (body := lsCase3Body) pCycOpt pSt hCycSome
  -- Case 2: single-variable forcing gate.
  have hFind2 : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × LSState => p.2.1.2.find? fun g => (gate3Forcing p.2.1.1 g).isSome)
      encIn (encOption encGate3) := by
    refine findWithInput pAct ?_
    exact polyTime_congrL
      (optionIsSome (computableInPolyTime_gate3Forcing.comp
        ((pVM.comp (fst encIn encGate3)).prod (snd encIn encGate3))))
      fun _ => rfl
  have hCase2Some : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × LSState) × Gate3 => lsCase2Body q.1 q.2)
      (encPair encIn encGate3) encLSState := by
    let encQ := encPair encIn encGate3
    have q1 := fst encIn encGate3
    have qG := snd encIn encGate3
    have qVM := pVM.comp q1
    have qAct := pAct.comp q1
    have qOut := pOut.comp q1
    have qGID := (fst encNat _).comp ((fst _ encTT3).comp qG)
    have hfOpt := computableInPolyTime_gate3Forcing.comp (qVM.prod qG)
    have hf : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × LSState) × Gate3 =>
          (gate3Forcing q.1.2.1.1 q.2).getD (false, (0, false)))
        encQ (encPair encBool (encPair encNat encBool)) :=
      polyTime_congrL
        (optionElimWithInput (body := fun _ x => x) hfOpt (const (false, (0, false)))
          (snd encQ (encPair encBool (encPair encNat encBool))))
        fun q => by
          dsimp only [Function.comp_def]
          generalize gate3Forcing q.1.2.1.1 q.2 = o
          cases o <;> rfl
    have hvm' := computableInPolyTime_setRootConst.comp
      (qVM.prod ((snd encBool (encPair encNat encBool)).comp hf))
    have hact' : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × LSState) × Gate3 =>
          q.1.2.1.2.filter fun h => h.1.1 != q.2.1.1) encQ (encList encGate3) := by
      refine filterWithInput qAct ?_
      exact bool_not.comp
        (((fst encNat _).comp ((fst _ encTT3).comp (snd encQ encGate3))).beq
          (qGID.comp (fst encQ encGate3)))
    have hout' := cons' (qGID.prod ((fst encBool _).comp hf)) qOut
    exact polyTime_congrL ((hvm'.prod hact').prod (hout'.prod (const false))) fun _ => rfl
  have hCase2 := optionElimWithInput (body := lsCase2Body) hFind2 hCase3 hCase2Some
  -- Case 1: constant/unreachable gate.
  have hFind1 : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × LSState => p.2.1.2.find? fun g => (gate3Unreachable p.2.1.1 g).isSome)
      encIn (encOption encGate3) := by
    refine findWithInput pAct ?_
    exact polyTime_congrL
      (optionIsSome (computableInPolyTime_gate3Unreachable.comp
        ((pVM.comp (fst encIn encGate3)).prod (snd encIn encGate3))))
      fun _ => rfl
  have hCase1Some : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × LSState) × Gate3 => lsCase1Body q.1 q.2)
      (encPair encIn encGate3) encLSState := by
    let encQ := encPair encIn encGate3
    have q1 := fst encIn encGate3
    have qG := snd encIn encGate3
    have qVM := pVM.comp q1
    have qAct := pAct.comp q1
    have qOut := pOut.comp q1
    have qGID := (fst encNat _).comp ((fst _ encTT3).comp qG)
    have hbOpt := computableInPolyTime_gate3Unreachable.comp (qVM.prod qG)
    have hb : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × LSState) × Gate3 =>
          (gate3Unreachable q.1.2.1.1 q.2).getD false)
        encQ encBool :=
      polyTime_congrL
        (optionElimWithInput (body := fun _ x => x) hbOpt (const false) (snd encQ encBool))
        fun q => by
          dsimp only [Function.comp_def]
          generalize gate3Unreachable q.1.2.1.1 q.2 = o
          cases o <;> rfl
    have hact' : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × LSState) × Gate3 =>
          q.1.2.1.2.filter fun h => h.1.1 != q.2.1.1) encQ (encList encGate3) := by
      refine filterWithInput qAct ?_
      exact bool_not.comp
        (((fst encNat _).comp ((fst _ encTT3).comp (snd encQ encGate3))).beq
          (qGID.comp (fst encQ encGate3)))
    have hout' := cons' (qGID.prod hb) qOut
    exact polyTime_congrL ((qVM.prod hact').prod (hout'.prod (const true))) fun _ => rfl
  have hCase1 := optionElimWithInput (body := lsCase1Body) hFind1 hCase2 hCase1Some
  exact polyTime_congrL (pDone.ite pSt hCase1) fun p => by
    dsimp only [Function.comp_def]
    cases hd : p.2.2.2 with
    | true => rw [lsStep_of_done hd]; rfl
    | false =>
      rw [lsStep_of_not_done hd]
      generalize p.2.1.2.find? (fun g => (gate3Unreachable p.2.1.1 g).isSome) = o1
      cases o1 with
      | some _ => rfl
      | none =>
        generalize p.2.1.2.find? (fun g => (gate3Forcing p.2.1.1 g).isSome) = o2
        cases o2 with
        | some _ => rfl
        | none =>
          generalize findZeroMod4Cycle (buildMaj3WGraph p.1.1 p.1.2 p.2.1.1 p.2.1.2) = o3
          cases o3 <;> rfl

/-! ### 5. Polynomial-Time Loop (`lsRunLoop`) and Full Solver `solveMonNC03Avoid` -/

private theorem computableInPolyTime_lsRunLoop :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × LSState => (lsStep p.1.1 p.1.2)^[p.1.2] p.2)
      (encPair (encPair encUnary encUnary) encLSState) encLSState := by
  let encNM := encPair encUnary encUnary
  let encIn := encPair encNM encLSState
  have pNM := fst encNM encLSState
  have pM := (snd encUnary encUnary).comp pNM
  have pInit := snd encNM encLSState
  refine (iterateWith_spec
    (step := fun (nm : ℕ × ℕ) (st : LSState) => lsStep nm.1 nm.2 st)
    pNM pM pInit computableInPolyTime_lsStep
    (fun p k st =>
      st.1.1.length = p.2.1.1.length ∧
      (∀ e ∈ st.1.1, (encNat e.2.2).length ≤ (encIn p).length) ∧
      st.1.2.length ≤ p.2.1.2.length ∧
      (∀ g ∈ st.1.2, g ∈ p.2.1.2) ∧
      st.2.1.length ≤ p.2.2.1.length + k * (p.2.1.2.length + 1) ∧
      ∀ x ∈ st.2.1, (encNat x.1).length ≤ (encIn p).length)
    (fun p => by
      set L := (encIn p).length
      have hp2 : (encLSState p.2).length ≤ L := by
        have h := length_encPair (enc₁ := encNM) (enc₂ := encLSState) p
        change L = _ at h; omega
      have hvm_enc : (encList encVarVal p.2.1.1).length ≤ L := by
        have h := hp2; have := length_encLSState p.2; omega
      have hout_enc : (encList (encPair encNat encBool) p.2.2.1).length ≤ L := by
        have h := hp2; have := length_encLSState p.2; omega
      refine ⟨rfl, fun e he => ?_, le_rfl, fun _ h => h, by omega, fun x hx => ?_⟩
      · have h1 := (SizedListEncoding.length_elem_le (encA := encVarVal) p.2.1.1 e he).trans hvm_enc
        rw [length_encVarVal_le] at h1; omega
      · have h1 := (SizedListEncoding.length_elem_le (encA := encPair encNat encBool)
          p.2.2.1 x hx).trans hout_enc
        simp only [length_encPair] at h1; omega)
    (fun p k st _ hinv => by
      obtain ⟨hvml, hvm_b, hal, hsub, hol, hout_b⟩ := hinv
      set L := (encIn p).length
      have hp1 : p.1.1 + p.1.2 ≤ L := by
        have h := length_encPair (enc₁ := encNM) (enc₂ := encLSState) p
        change L = _ at h
        have h1 : (encNM p.1).length ≤ L := by omega
        simp only [encNM, length_encPair, encUnary_apply, List.length_replicate] at h1; omega
      have hact_enc : (encList encGate3 p.2.1.2).length ≤ L := by
        have h := length_encPair (enc₁ := encNM) (enc₂ := encLSState) p
        change L = _ at h
        have h1 : (encLSState p.2).length ≤ L := by omega
        have := length_encLSState p.2; omega
      have hgid_le : ∀ g ∈ st.1.2, (encNat g.1.1).length ≤ L := fun g hg => by
        have h1 := (SizedListEncoding.length_elem_le (encA := encGate3) p.2.1.2 g
          (hsub g hg)).trans hact_enc
        have := length_encGate3 g; omega
      cases hd : st.2.2 with
      | true => rw [lsStep_of_done hd]; exact ⟨hvml, hvm_b, hal, hsub, by nlinarith, hout_b⟩
      | false =>
        rw [lsStep_of_not_done hd]
        cases h1 : st.1.2.find? fun g => (gate3Unreachable st.1.1 g).isSome with
        | some g =>
          dsimp only
          have hgm := List.mem_of_find?_eq_some h1
          refine ⟨hvml, hvm_b, (List.length_filter_le _ _).trans hal,
            fun h hh => hsub h (List.mem_filter.mp hh).1,
            by simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega,
            fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hgid_le g hgm
          · exact hout_b x hx
        | none =>
          cases h2 : st.1.2.find? fun g => (gate3Forcing st.1.1 g).isSome with
          | some g =>
            dsimp only
            have hgm := List.mem_of_find?_eq_some h2
            refine ⟨by simp [hvml], fun e he => ?_,
              (List.length_filter_le _ _).trans hal,
              fun h hh => hsub h (List.mem_filter.mp hh).1,
              by simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega,
              fun x hx => ?_⟩
            · obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
              split_ifs
              · rw [length_encNat_eq_size]; simp
              · exact hvm_b e0 he0
            · rcases List.mem_cons.mp hx with rfl | hx
              · exact hgid_le g hgm
              · exact hout_b x hx
          | none =>
            cases findZeroMod4Cycle (buildMaj3WGraph p.1.1 p.1.2 st.1.1 st.1.2) with
            | none =>
              exact ⟨hvml, hvm_b, hal, hsub,
                by simp only [Nat.add_mul, Nat.one_mul]; omega, hout_b⟩
            | some cyc =>
              dsimp only
              by_cases hgrd : (cyc.length ≤ st.1.2.length * 2 &&
                  cyc.all fun v => decide (v < p.1.1 + p.1.2)) = true
              · simp only [hgrd, ↓reduceIte]
                obtain ⟨hlen_c, hall_c⟩ := Bool.and_eq_true _ _ |>.mp hgrd
                rw [decide_eq_true_eq] at hlen_c
                rw [List.all_eq_true] at hall_c
                set cyc' := if cyc.headD 0 < p.1.1 then cyc else rotateLeft cyc 1
                have hcyc'_len : cyc'.length = cyc.length := by
                  dsimp only [cyc']; split_ifs
                  · rfl
                  · simp
                have hcyc'_lt : ∀ v ∈ cyc', v < p.1.1 + p.1.2 := fun v hv => by
                  have hvc : v ∈ cyc := by
                    dsimp only [cyc'] at hv
                    split_ifs at hv
                    · exact hv
                    · exact mem_rotateLeft_iff.mp hv
                  exact of_decide_eq_true (hall_c v hvc)
                have hget_lt : ∀ idx, cyc'.getD idx 0 ≤ p.1.1 + p.1.2 := fun idx => by
                  rw [List.getD_eq_getElem?_getD]
                  by_cases hlt : idx < cyc'.length
                  · rw [List.getElem?_eq_getElem hlt, Option.getD_some]
                    exact Nat.le_of_lt (hcyc'_lt _ (List.getElem_mem hlt))
                  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none]
                    exact Nat.zero_le _
                set recs := cycleStepRecords p.1.1 st.1.1 st.1.2 cyc
                have hrecs_inv : ∀ r,
                    let res := (List.range r).foldl
                      (fun (acc : Bool × List ((ℕ × Bool) × ((ℕ × Bool) × (ℕ × Bool)))) (idx : ℕ) =>
                        let ck := acc.1
                        let xk := cyc'.getD (2 * idx) 0
                        let gk := cyc'.getD (2 * idx + 1) 0
                        let xNext := cyc'.getD ((2 * idx + 2) % cyc'.length) 0
                        let jk := gk - p.1.1
                        let g := (st.1.2.find? fun h => h.1.1 == jk).getD ((0, (0, (0, 0))), maj3TT)
                        let eu := st.1.1.getD g.1.2.1 (false, (false, 0))
                        let ev := st.1.1.getD g.1.2.2.1 (false, (false, 0))
                        let ew := st.1.1.getD g.1.2.2.2 (false, (false, 0))
                        let lits := [eu, ev, ew]
                        let sk := (lits.find? fun e => e.2.2 == xk).elim true fun e => e.2.1
                        let tk := (lits.find? fun e => e.2.2 == xNext).elim true fun e => e.2.1
                        let third := (lits.find? fun e => e.2.2 != xk && e.2.2 != xNext).getD
                          (false, (false, 0))
                        let bk := !(sk == ck)
                        let cNext := !(ck == (sk == tk))
                        let uk := third.2.2
                        let dk := (bk == third.2.1)
                        (cNext, acc.2 ++ [((jk, bk), ((xk, ck), (uk, dk)))]))
                      (true, [])
                    res.2.length = r ∧
                    ∀ z ∈ res.2, z.1.1 ≤ p.1.1 + p.1.2 ∧ z.2.1.1 ≤ p.1.1 + p.1.2 := by
                  intro r; induction r with
                  | zero => exact ⟨rfl, fun _ h => by cases h⟩
                  | succ r ihr =>
                    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
                    refine ⟨by dsimp only; rw [List.length_append, List.length_singleton, ihr.1],
                      fun z hz => ?_⟩
                    simp only [List.mem_append, List.mem_singleton] at hz
                    rcases hz with hz | rfl
                    · exact ihr.2 z hz
                    · exact ⟨(Nat.sub_le _ _).trans (hget_lt _), hget_lt _⟩
                obtain ⟨hrecs_len, hrecs_bnd⟩ := hrecs_inv (cyc'.length / 2)
                have hrecs_len' : recs.length = cyc'.length / 2 := hrecs_len
                have hrecs_bnd' : ∀ z ∈ recs, z.1.1 ≤ p.1.1 + p.1.2 ∧ z.2.1.1 ≤ p.1.1 + p.1.2 :=
                  hrecs_bnd
                have hx0_le : (encNat (recs.head?.elim 0 fun r => r.2.1.1)).length ≤ L := by
                  cases hr : recs with
                  | nil => rw [length_encNat_eq_size]; simp
                  | cons r0 rs =>
                    simp only [List.head?_cons, Option.elim_some]
                    exact (length_encNat_le_self _).trans
                      ((hrecs_bnd' r0 (by simp [hr])).2.trans hp1)
                have hvm1_inv : ∀ (l : List ((ℕ × Bool) × ((ℕ × Bool) × (ℕ × Bool))))
                    (vm0 : List VarVal),
                    vm0.length = p.2.1.1.length →
                    (∀ e ∈ vm0, (encNat e.2.2).length ≤ L) →
                    let vmf := l.foldl
                      (fun vm r => setRootEquiv vm r.2.1.1 r.2.1.2
                        (recs.head?.elim 0 fun r => r.2.1.1)) vm0
                    vmf.length = p.2.1.1.length ∧ ∀ e ∈ vmf, (encNat e.2.2).length ≤ L := by
                  intro l; induction l with
                  | nil => intro vm0 hl hb; exact ⟨hl, hb⟩
                  | cons r rs ih =>
                    intro vm0 hl hb
                    refine ih _ (by simp [hl]) fun e he => ?_
                    obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
                    split_ifs
                    · exact hx0_le
                    · exact hb e0 he0
                have hvm2_inv : ∀ (l : List ((ℕ × Bool) × ((ℕ × Bool) × (ℕ × Bool))))
                    (st0 : List VarVal × Bool),
                    st0.1.length = p.2.1.1.length →
                    (∀ e ∈ st0.1, (encNat e.2.2).length ≤ L) →
                    let stf := l.foldl
                      (fun (s : List VarVal × Bool) r =>
                        if s.2 then s
                        else
                          let e := s.1.getD r.2.2.1 (false, (false, 0))
                          if !e.1 then if e.2.1 == r.2.2.2 then s else (s.1, true)
                          else (setRootConst s.1 e.2.2 (r.2.2.2 == e.2.1), false)) st0
                    stf.1.length = p.2.1.1.length ∧ ∀ e ∈ stf.1, (encNat e.2.2).length ≤ L := by
                  intro l; induction l with
                  | nil => intro st0 hl hb; exact ⟨hl, hb⟩
                  | cons r rs ih =>
                    intro st0 hl hb
                    simp only [List.foldl_cons]
                    split_ifs
                    · exact ih _ hl hb
                    · exact ih _ hl hb
                    · exact ih _ hl hb
                    · refine ih _ (by simp [hl]) fun e he => ?_
                      obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
                      split_ifs
                      · rw [length_encNat_eq_size]; simp
                      · exact hb e0 he0
                have h1 := hvm1_inv (recs.drop 1) st.1.1 hvml hvm_b
                have h2 := hvm2_inv recs (_, false) h1.1 h1.2
                refine ⟨h2.1, h2.2, (List.length_filter_le _ _).trans hal,
                  fun h hh => hsub h (List.mem_filter.mp hh).1, ?_, fun x hx => ?_⟩
                · simp only [List.length_append, List.length_map, hrecs_len', hcyc'_len,
                    Nat.add_mul, Nat.one_mul]
                  omega
                · rcases List.mem_append.mp hx with hx | hx
                  · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
                    exact (length_encNat_le_self _).trans ((hrecs_bnd' z hz).1.trans hp1)
                  · exact hout_b x hx
              · simp only [Bool.eq_false_iff.mpr hgrd, Bool.false_eq_true, ↓reduceIte]
                exact ⟨hvml, hvm_b, hal, hsub,
                  by simp only [Nat.add_mul, Nat.one_mul]; omega, hout_b⟩)
    (size := fun p => 128 * ((encIn p).length + 1) ^ 3)
    (PolyBounded.of_forall_le 128 3 fun _ => le_rfl)
    (fun p k st hk hinv => by
      obtain ⟨hvml, hvm_b, hal, hsub, hol, hout_b⟩ := hinv
      set L := (encIn p).length
      have hp1_m : p.1.2 ≤ L := by
        have h := length_encPair (enc₁ := encNM) (enc₂ := encLSState) p
        change L = _ at h
        have h1 : (encNM p.1).length ≤ L := by omega
        simp only [encNM, length_encPair, encUnary_apply, List.length_replicate] at h1; omega
      have hp2 : (encLSState p.2).length ≤ L := by
        have h := length_encPair (enc₁ := encNM) (enc₂ := encLSState) p
        change L = _ at h; omega
      have hvm0_enc : (encList encVarVal p.2.1.1).length ≤ L := by
        have h := hp2; have := length_encLSState p.2; omega
      have hvm0_len : p.2.1.1.length ≤ L :=
        (SizedListEncoding.length_le (encA := encVarVal) p.2.1.1).trans hvm0_enc
      have hact0_enc : (encList encGate3 p.2.1.2).length ≤ L := by
        have h := hp2; have := length_encLSState p.2; omega
      have hact0_len : p.2.1.2.length ≤ L :=
        (SizedListEncoding.length_le (encA := encGate3) p.2.1.2).trans hact0_enc
      have hout0_enc : (encList (encPair encNat encBool) p.2.2.1).length ≤ L := by
        have h := hp2; have := length_encLSState p.2; omega
      have hout0_len : p.2.2.1.length ≤ L :=
        (SizedListEncoding.length_le (encA := encPair encNat encBool) p.2.2.1).trans hout0_enc
      have hVM_enc : (encList encVarVal st.1.1).length ≤ L * (2 * (L + 6) + 1) := by
        have h1 := length_encList_le encVarVal st.1.1 (b := L + 6) (fun e he => by
          rw [length_encVarVal_le]; have := hvm_b e he; omega)
        exact h1.trans (Nat.mul_le_mul_right _ (by omega))
      have hAct_enc : (encList encGate3 st.1.2).length ≤ L * (2 * L + 1) := by
        have h1 := length_encList_le encGate3 st.1.2 (b := L) (fun g hg =>
          (SizedListEncoding.length_elem_le (encA := encGate3) p.2.1.2 g (hsub g hg)).trans
            hact0_enc)
        exact h1.trans (Nat.mul_le_mul_right _ (hal.trans hact0_len))
      have hk_le : k ≤ L := hk.trans hp1_m
      have hol_le : st.2.1.length ≤ (L + 1) * (L + 1) := by
        have hmul : k * (p.2.1.2.length + 1) ≤ L * (L + 1) :=
          Nat.mul_le_mul hk_le (Nat.add_le_add_right hact0_len 1)
        have h1 : L + L * (L + 1) ≤ (L + 1) * (L + 1) := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        omega
      have hOut_enc : (encList (encPair encNat encBool) st.2.1).length ≤
          (L + 1) * (L + 1) * (4 * L + 5) := by
        have h1 := length_encList_le (encPair encNat encBool) st.2.1 (b := 2 * L + 2)
          (fun x hx => by
            have := hout_b x hx
            simp only [length_encPair, encBool_apply, List.length_singleton]; omega)
        exact h1.trans (Nat.mul_le_mul hol_le (by omega))
      have hcube : (L + 1) ^ 3 = (L + 1) * (L + 1) * (L + 1) := by
        rw [pow_succ, sq]
      have hOut_c : (L + 1) * (L + 1) * (4 * L + 5) ≤ 5 * (L + 1) ^ 3 := by
        rw [hcube]
        calc (L + 1) * (L + 1) * (4 * L + 5)
            ≤ (L + 1) * (L + 1) * (5 * (L + 1)) := Nat.mul_le_mul_left _ (by omega)
          _ = 5 * ((L + 1) * (L + 1) * (L + 1)) := by rw [Nat.mul_left_comm]
      have hVM_c : L * (2 * (L + 6) + 1) ≤ 15 * (L + 1) ^ 3 := by
        rw [hcube]
        have h1 : L ≤ L + 1 := Nat.le_succ L
        have h2 : 2 * (L + 6) + 1 ≤ 15 * (L + 1) := by omega
        have h3 : (L + 1) * (15 * (L + 1)) ≤ (L + 1) * (15 * (L + 1)) * (L + 1) :=
          Nat.le_mul_of_pos_right _ (Nat.succ_pos L)
        have h4 : (L + 1) * (15 * (L + 1)) * (L + 1) = 15 * ((L + 1) * (L + 1) * (L + 1)) := by
          rw [Nat.mul_left_comm (L + 1) 15 (L + 1), Nat.mul_assoc]
        exact (Nat.mul_le_mul h1 h2).trans (h3.trans (le_of_eq h4))
      have hAct_c : L * (2 * L + 1) ≤ 3 * (L + 1) ^ 3 := by
        rw [hcube]
        have h1 : L ≤ L + 1 := Nat.le_succ L
        have h2 : 2 * L + 1 ≤ 3 * (L + 1) := by omega
        have h3 : (L + 1) * (3 * (L + 1)) ≤ (L + 1) * (3 * (L + 1)) * (L + 1) :=
          Nat.le_mul_of_pos_right _ (Nat.succ_pos L)
        have h4 : (L + 1) * (3 * (L + 1)) * (L + 1) = 3 * ((L + 1) * (L + 1) * (L + 1)) := by
          rw [Nat.mul_left_comm (L + 1) 3 (L + 1), Nat.mul_assoc]
        exact (Nat.mul_le_mul h1 h2).trans (h3.trans (le_of_eq h4))
      have h1_c : 1 ≤ (L + 1) ^ 3 := Nat.one_le_pow 3 (L + 1) (Nat.succ_pos L)
      have := length_encLSState st; omega)).1

/-- Polynomial-time computability of `solveMonNC03Avoid`. -/
theorem computableInPolyTime_solveMonNC03Avoid :
    ComputableInPolyTime solveMonNC03Avoid (encMultiCircuit Monotone.encOp) encBits := by
  have hview := computableInPolyTime_multiCircuit_view (σ := Monotone.signature) Monotone.encOp
  have hn := hview.fst'
  have hm := hview.snd'.fst'
  have hinitVM : ComputableInPolyTime
      (fun c : MultiMonotoneCircuit => (List.range c.1).map fun i => (true, (true, i)))
      (encMultiCircuit Monotone.encOp) (encList encVarVal) := by
    have hmap : ComputableInPolyTime
        (fun l : List ℕ => l.map fun i => (true, (true, i)))
        (encList encUnary) (encList encVarVal) :=
      map ((const true).prod ((const true).prod unary_to_binary))
    exact polyTime_congrL (hmap.comp (range.comp hn)) fun _ => rfl
  have hinit : ComputableInPolyTime
      (fun c : MultiMonotoneCircuit =>
        (((List.range c.1).map fun i => (true, (true, i)), extractAllGate3 c), ([], false)))
      (encMultiCircuit Monotone.encOp) encLSState :=
    polyTime_congrL
      ((hinitVM.prod computableInPolyTime_extractAllGate3).prod ((const []).prod (const false)))
      fun _ => rfl
  have hloop : ComputableInPolyTime
      (fun c : MultiMonotoneCircuit =>
        (lsStep c.1 c.2.1)^[c.2.1]
          (((List.range c.1).map fun i => (true, (true, i)), extractAllGate3 c), ([], false)))
      (encMultiCircuit Monotone.encOp) encLSState :=
    polyTime_congrL (computableInPolyTime_lsRunLoop.comp ((hn.prod hm).prod hinit)) fun _ => rfl
  have hmain := computableInPolyTime_boolListOfAssign.comp
    (hm.prod ((fst (encList (encPair encNat encBool)) encBool).comp ((snd _ _).comp hloop)))
  have hbf := computableInPolyTime_bruteForceAvoid Monotone.encOp 1 Monotone.interpretation
  exact polyTime_congrL ((hn.beq (const 0)).ite hbf hmain) fun _ => rfl

/-! ### 6. Main Theorems (`thm_improvedmonavoid`, `thm_monavoid`, `thm_2_inter`) -/

/-- **Main Theorem (`Theorem \ref{thm:improvedmonavoid}`)**: For linear stretch `m > n`,
`Mon-NC⁰₃-Avoid` can be solved in deterministic polynomial time (`FP`), unconditionally under
standard Lean axioms. -/
theorem thm_improvedmonavoid :
    SolvesAvoidOn (fun c => c.1 < c.2.1 ∧ IsMonNC0 3 c.2.2)
      Monotone.interpretation Monotone.encOp :=
  ⟨solveMonNC03Avoid, computableInPolyTime_solveMonNC03Avoid,
    fun c ⟨hm, hnc⟩ => solveMonNC03Avoid_avoids c hm hnc⟩

/-- **Theorem (`Theorem \ref{thm:monavoid}`)**: For every constant `ε : ℝ`, `Mon-NC⁰₃-Avoid` with
quadratic stretch `m > ε n²` (and `m > n`) can be solved in deterministic polynomial time (`FP`). -/
theorem thm_monavoid (ε : ℝ) :
    SolvesAvoidOn (fun c => c.1 < c.2.1 ∧ IsMonNC0 3 c.2.2 ∧ ε * (c.1 : ℝ) ^ 2 < (c.2.1 : ℝ))
      Monotone.interpretation Monotone.encOp :=
  ⟨solveMonNC03Avoid, computableInPolyTime_solveMonNC03Avoid,
    fun c ⟨hm, hnc, _⟩ => solveMonNC03Avoid_avoids c hm hnc⟩

/-- Every `Maj_k` circuit is a monotone `k`-local circuit (`IsMonNC0 k`). -/
theorem IsMajK.isMonNC0 {k n m : ℕ} {c : Circuit Monotone.signature n m}
    (hmaj : IsMajK k c) : IsMonNC0 k c :=
  fun j => le_of_eq (hmaj j).1

/-- Check in polynomial time whether a support list family has a pair of distinct outputs sharing
at least `2` inputs. -/
@[expose]
def hasTwoSharedInputs (supps : List (List ℕ)) : Bool :=
  (List.range supps.length).any fun i =>
    (List.range supps.length).any fun j =>
      (i != j) &&
        2 ≤ ((supps.getD i []).filter fun v => (supps.getD j []).contains v).length

/-- Explicit deterministic polynomial-time reduction from `2-Inter₃-Avoid` to `1-Inter₃-Avoid`:
returns `(y, none)` when an avoiding string `y` is produced directly (whenever two distinct outputs
share at least two inputs), or `([], some c)` when `c` is already a `1-Inter₃` instance. -/
@[expose]
def reduceTwoInterToOneInter (c : MultiMonotoneCircuit) :
    List Bool × Option MultiMonotoneCircuit :=
  let supps := outputSupportsCode c.1 c.2.2.code
  if hasTwoSharedInputs supps then
    (solveMonNC03Avoid c, none)
  else
    ([], some c)

private theorem computableInPolyTime_hasTwoSharedInputs :
    ComputableInPolyTime hasTwoSharedInputs (encList (encList encNat)) encBool := by
  let encS := encList (encList encNat)
  unfold hasTwoSharedInputs
  refine anyWithInput (range.comp (length_list (encList encNat))) ?_
  let encQ := encPair encS encUnary
  refine anyWithInput (range.comp ((length_list (encList encNat)).comp (fst encS encUnary))) ?_
  have r1 := fst encQ encUnary
  have rJ := snd encQ encUnary
  have rS := (fst encS encUnary).comp r1
  have rI := (snd encS encUnary).comp r1
  have hSi := listGetDWithInput rS rI []
  have hSj := listGetDWithInput rS rJ []
  have hinter : ComputableInPolyTime
      (fun r : (List (List ℕ) × ℕ) × ℕ =>
        (r.1.1.getD r.1.2 []).filter fun v => (r.1.1.getD r.2 []).contains v)
      (encPair encQ encUnary) (encList encNat) := by
    refine filterWithInput hSi ?_
    exact contains (hSj.comp (fst _ encNat)) (snd _ encNat)
  exact bool_and' (bool_not.comp (unary_beq rI rJ))
    (unary_le' (const 2) ((length_list encNat).comp hinter))

/-- Polynomial-time computability of `reduceTwoInterToOneInter`. -/
theorem computableInPolyTime_reduceTwoInterToOneInter :
    ComputableInPolyTime reduceTwoInterToOneInter
      (encMultiCircuit Monotone.encOp)
      (encPair encBits (encOption (encMultiCircuit Monotone.encOp))) := by
  have hsupps := computableInPolyTime_outputSupportsCode (σ := Monotone.signature) Monotone.encOp
  have hcond := computableInPolyTime_hasTwoSharedInputs.comp hsupps
  have hT := computableInPolyTime_solveMonNC03Avoid.prod
    (const (encOut := encOption (encMultiCircuit (σ := Monotone.signature) Monotone.encOp)) none)
  have hF := (const (encOut := encBits) []).prod
    (optionSome (encMultiCircuit (σ := Monotone.signature) Monotone.encOp))
  exact polyTime_congrL (hcond.ite hT hF) fun _ => rfl

/-- Soundness of the explicit Karp/Levin reduction `reduceTwoInterToOneInter`:
on any `2-Inter₃-Avoid` instance `c` with `m > n`, either `reduceTwoInterToOneInter c = (y, none)`
with `AvoidsRange c.2.2 Monotone.interpretation y`, or `reduceTwoInterToOneInter c = ([], some c')`
with `c'.1 < c'.2.1`, `IsOneIntersectMaj 3 c'.2.2`, and every string avoiding `c'` also avoids
`c`. -/
theorem reduceTwoInterToOneInter_spec (c : MultiMonotoneCircuit)
    (hm : c.1 < c.2.1) (h2 : IsTwoIntersectMaj 3 c.2.2) :
    match reduceTwoInterToOneInter c with
    | (y, none) => AvoidsRange c.2.2 Monotone.interpretation y
    | (_, some c') =>
      c'.1 < c'.2.1 ∧ IsOneIntersectMaj 3 c'.2.2 ∧
        ∀ y, AvoidsRange c'.2.2 Monotone.interpretation y →
          AvoidsRange c.2.2 Monotone.interpretation y := by
  unfold reduceTwoInterToOneInter
  dsimp only
  by_cases hsh : hasTwoSharedInputs (outputSupportsCode c.1 c.2.2.code) = true
  · simp only [hsh, ↓reduceIte]
    exact solveMonNC03Avoid_avoids c hm h2.1.isMonNC0
  · simp only [Bool.eq_false_iff.mpr hsh, Bool.false_eq_true, ↓reduceIte]
    refine ⟨hm, ⟨h2.1, fun i j hij => ?_⟩, fun y hy => hy⟩
    obtain ⟨hlen_s, hnd_s, hmem_s, _⟩ := outputSupportsCode_spec c.2.2
    set supps := outputSupportsCode c.1 c.2.2.code
    have hfalse : hasTwoSharedInputs supps = false := Bool.eq_false_iff.mpr hsh
    unfold hasTwoSharedInputs at hfalse
    rw [List.any_eq_false] at hfalse
    have hfalse_i : ((List.range supps.length).any fun j =>
        (i.val != j) &&
          2 ≤ ((supps.getD i.val []).filter fun v => (supps.getD j []).contains v).length) =
        false :=
      Bool.eq_false_iff.mpr (hfalse i.val (List.mem_range.mpr (by omega)))
    rw [List.any_eq_false] at hfalse_i
    have hpair := hfalse_i j.val (List.mem_range.mpr (by omega))
    have hne_ij : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have hlt2 : ((supps.getD i.val []).filter fun v =>
        (supps.getD j.val []).contains v).length < 2 := by
      by_contra hge
      push Not at hge
      exact hpair (by
        rw [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
        exact ⟨hne_ij, hge⟩)
    have hcard_eq :
        (c.2.2.program.wireSupport (c.2.2.outputs i) ∩
          c.2.2.program.wireSupport (c.2.2.outputs j)).card =
        ((supps.getD i.val []).filter fun v => (supps.getD j.val []).contains v).length := by
      have hnd_f : ((supps.getD i.val []).filter fun v =>
          (supps.getD j.val []).contains v).Nodup := (hnd_s i).filter _
      rw [← List.toFinset_card_of_nodup hnd_f]
      refine Finset.card_bij (fun x _ => x.val) (fun x hx => ?_)
        (fun _ _ _ _ h => Fin.ext h) (fun v hv => ?_)
      · obtain ⟨hxi, hxj⟩ := Finset.mem_inter.mp hx
        rw [List.mem_toFinset, List.mem_filter, List.contains_iff_mem]
        exact ⟨(hmem_s i x.val).mpr ⟨x.isLt, hxi⟩, (hmem_s j x.val).mpr ⟨x.isLt, hxj⟩⟩
      · rw [List.mem_toFinset, List.mem_filter, List.contains_iff_mem] at hv
        obtain ⟨hvi_lt, hvi_s⟩ := (hmem_s i v).mp hv.1
        obtain ⟨_, hvj_s⟩ := (hmem_s j v).mp hv.2
        exact ⟨⟨v, hvi_lt⟩, Finset.mem_inter.mpr ⟨hvi_s, hvj_s⟩, rfl⟩
    omega

/-- **Lemma (`Lemma \ref{thm-2-inter}`)**: Deterministic polynomial-time reduction from
`2-Inter₃-Avoid` to `1-Inter₃-Avoid`. -/
theorem thm_2_inter :
    SolvesAvoidOn (fun c => c.1 < c.2.1 ∧ IsOneIntersectMaj 3 c.2.2)
      Monotone.interpretation Monotone.encOp →
    SolvesAvoidOn (fun c => c.1 < c.2.1 ∧ IsTwoIntersectMaj 3 c.2.2)
      Monotone.interpretation Monotone.encOp := by
  rintro ⟨f, hf_pt, hf_ok⟩
  refine ⟨fun c => match reduceTwoInterToOneInter c with
      | (y, none) => y
      | (_, some c') => f c', ?_, fun c ⟨hm, h2⟩ => ?_⟩
  · have hsupps := computableInPolyTime_outputSupportsCode (σ := Monotone.signature) Monotone.encOp
    have hcond := computableInPolyTime_hasTwoSharedInputs.comp hsupps
    exact polyTime_congrL (hcond.ite computableInPolyTime_solveMonNC03Avoid hf_pt) fun c => by
      unfold reduceTwoInterToOneInter; dsimp only
      by_cases h : hasTwoSharedInputs (outputSupportsCode c.1 c.2.2.code) = true
      · simp [h]
      · simp [Bool.eq_false_iff.mpr h]
  · have hspec := reduceTwoInterToOneInter_spec c hm h2
    dsimp only
    cases h : reduceTwoInterToOneInter c with
    | mk y opt =>
      rw [h] at hspec
      cases opt with
      | none => exact hspec
      | some c' => exact hspec.2.2 (f c') (hf_ok c' ⟨hspec.1, hspec.2.1⟩)

/-- **Proposition (`Proposition \ref{prop:special-case1}`)**: If a monotone circuit `D` factors as
`D = D₁ ∘ D̂₁` where the top layer `D₁ : {0, 1}^{m₁} → {0, 1}^m` is a depth-`1` monotone circuit
with `m > m₁`, then the deterministic polynomial-time algorithm `solveDepth1Monotone` produces a
string outside `Range(D)`. -/
theorem prop_special_case1 :
    ComputableInPolyTime solveDepth1Monotone encDepth1Monotone encBits ∧
      ∀ {n m₁ : ℕ} (D₁ : Depth1MonotoneCircuit) (hm₁ : D₁.numInputs = m₁)
        (Dhat : (Fin n → Bool) → (Fin m₁ → Bool)),
        m₁ < D₁.gates.length →
        (solveDepth1Monotone D₁).length = D₁.gates.length ∧
          ∀ x : Fin n → Bool, D₁.eval (hm₁ ▸ Dhat x) ≠ solveDepth1Monotone D₁ :=
  ⟨computableInPolyTime_solveDepth1Monotone,
    fun D₁ hm₁ Dhat hm =>
      avoidsRange_comp D₁ hm₁ Dhat (solveDepth1Monotone_avoids (hm₁.symm ▸ hm))⟩

end Papers.arxiv_2503_17114
