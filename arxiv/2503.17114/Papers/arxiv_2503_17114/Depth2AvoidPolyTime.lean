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

public import Papers.arxiv_2503_17114.Depth2Avoid
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Complexity of Depth-2 Monotone and Multi-CNF Range Avoidance

This module proves deterministic polynomial-time computability (`FP`, and hence `FP^NP`) of
`solveMultiCNF` and `solveDepth2Monotone`, concluding `Proposition \ref{prop:special-case2}`.

## Main results

* `Papers.arxiv_2503_17114.computableInPolyTime_solveMultiCNF`: polynomial-time computability of
  `solveMultiCNF`.
* `Papers.arxiv_2503_17114.computableInPolyTime_solveDepth2Monotone`: polynomial-time
  computability of `solveDepth2Monotone`.
* `Papers.arxiv_2503_17114.prop_special_case2`: `FP` and `FP^NP` range avoidance for depth-`2`
  monotone circuits (`Proposition \ref{prop:special-case2}`).
-/

public section

namespace Papers.arxiv_2503_17114

open Cslib Cslib.Complexity Cslib.LinearAlgebra Cslib.Logic.PL Finset
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### 4. Polynomial-Time Computability (`FP` and `FP^NP`) -/

private abbrev encLit : Literal ℕ ↪ List Bool := encPair encNat encBool
private abbrev encClause : Clause ℕ ↪ List Bool := encList encLit
private abbrev encCNF : CNF ℕ ↪ List Bool := encList encClause
private abbrev encLeaf : (List (Literal ℕ) × CNF ℕ) ↪ List Bool := encPair encClause encCNF
private abbrev encTreeState :
    (List (List (Literal ℕ) × CNF ℕ) × List (List (Literal ℕ) × CNF ℕ)) ↪ List Bool :=
  encPair (encList encLeaf) (encList encLeaf)

private theorem computableInPolyTime_dedupLits :
    ComputableInPolyTime dedupLits encClause encClause := by
  have hstep : ComputableInPolyTime
      (fun p : Clause ℕ × Literal ℕ => if p.1.contains p.2 then p.1 else p.1 ++ [p.2])
      (encPair encClause encLit) encClause := by
    have hcont : ComputableInPolyTime (fun p : Clause ℕ × Literal ℕ => p.1.contains p.2)
        (encPair encClause encLit) encBool :=
      contains (fst _ _) (snd _ _)
    have hsnoc : ComputableInPolyTime (fun p : Clause ℕ × Literal ℕ => p.1 ++ [p.2])
        (encPair encClause encLit) encClause :=
      (listAppend encLit).comp ((fst _ _).prod (cons' (snd _ _) (const [])))
    exact hcont.ite (fst _ _) hsnoc
  refine foldl' (encA := encLit) (encB := encClause) (encL := encClause)
    (list := id) (init := fun _ => [])
    (step := fun acc l => if acc.contains l then acc else acc ++ [l])
    id' (const []) hstep
    (B := fun c => (encClause c).length) .self fun c i hi => ?_
  have hsub : ∀ (l acc : Clause ℕ),
      (encClause (l.foldl (fun a x => if a.contains x then a else a ++ [x]) acc)).length ≤
        (encClause acc).length + (encClause l).length := by
    intro l
    induction l with
    | nil => intro acc; simp [encClause, encList_nil]
    | cons a as ih =>
      intro acc
      simp only [List.foldl_cons]
      split_ifs
      · exact (ih acc).trans (by
          dsimp only [encClause]
          rw [encList_cons, List.length_append]
          omega)
      · refine (ih (acc ++ [a])).trans ?_
        have h1 : (encClause (acc ++ [a])).length =
            (encClause acc).length + (frame (encLit a)).length := by
          simp [encClause, encList_append, encList_cons, encList_nil]
        dsimp only [encClause] at h1 ⊢
        rw [h1, encList_cons, List.length_append]
        omega
  have h1 := hsub (c.take i) []
  simp only [encClause, encList_nil, List.length_nil, Nat.zero_add] at h1
  exact h1.trans (length_encList_take_le encLit c i)

private theorem computableInPolyTime_cleanClause :
    ComputableInPolyTime (fun p : ℕ × Clause ℕ => cleanClause p.1 p.2)
      (encPair encUnary encClause) (encOption encClause) := by
  have hn : ComputableInPolyTime (fun p : ℕ × Clause ℕ => p.1)
      (encPair encUnary encClause) encUnary := fst _ _
  have hc : ComputableInPolyTime (fun p : ℕ × Clause ℕ => p.2)
      (encPair encUnary encClause) encClause := snd _ _
  have hoob : ComputableInPolyTime
      (fun p : ℕ × Clause ℕ => p.2.any (fun l => !(l.1 < p.1) && !l.2))
      (encPair encUnary encClause) encBool := by
    refine anyWithInput hc ?_
    exact bool_and'
      (bool_not.comp (binary_lt' ((fst encNat encBool).comp (snd _ _))
        (unary_to_binary.comp (hn.comp (fst _ _)))))
      (bool_not.comp ((snd encNat encBool).comp (snd _ _)))
  have hinRange : ComputableInPolyTime
      (fun p : ℕ × Clause ℕ => dedupLits (p.2.filter (fun l => l.1 < p.1)))
      (encPair encUnary encClause) encClause := by
    refine computableInPolyTime_dedupLits.comp (filterWithInput hc ?_)
    exact binary_lt' ((fst encNat encBool).comp (snd _ _))
      (unary_to_binary.comp (hn.comp (fst _ _)))
  have htaut : ComputableInPolyTime
      (fun p : ℕ × Clause ℕ =>
        let r := dedupLits (p.2.filter (fun l => l.1 < p.1))
        r.any (fun l => r.contains (l.1, !l.2)))
      (encPair encUnary encClause) encBool := by
    refine anyWithInput hinRange ?_
    exact contains (hinRange.comp (fst _ _))
      (((fst encNat encBool).comp (snd _ _)).prod
        (bool_not.comp ((snd encNat encBool).comp (snd _ _))))
  simp_rw [cleanClause_eq_ite]
  exact hoob.ite (const none) (htaut.ite (const none) ((optionSome encClause).comp hinRange))

private theorem computableInPolyTime_cleanCNF :
    ComputableInPolyTime (fun p : ℕ × CNF ℕ => cleanCNF p.1 p.2)
      (encPair encUnary encCNF) encCNF := by
  have heq : (fun p : ℕ × CNF ℕ => cleanCNF p.1 p.2) =
      fun p => p.2.flatMap fun c => (cleanClause p.1 c).elim [] (fun c' => [c']) := by
    funext ⟨n, φ⟩
    rw [cleanCNF_eq_filterMap]
    induction φ with
    | nil => rfl
    | cons c cs ih =>
      simp only [List.filterMap_cons, List.flatMap_cons, ih]
      cases cleanClause n c <;> simp
  rw [heq]
  refine flatMapWithInput (snd encUnary encCNF) ?_
  have hcl : ComputableInPolyTime
      (fun q : (ℕ × CNF ℕ) × Clause ℕ => cleanClause q.1.1 q.2)
      (encPair (encPair encUnary encCNF) encClause) (encOption encClause) :=
    computableInPolyTime_cleanClause.comp (((fst _ _).comp (fst _ _)).prod (snd _ _))
  refine optionElimWithInput (body := fun _ c' => [c']) hcl (const [])
    (cons' (snd (encPair (encPair encUnary encCNF) encClause) encClause) (const []))

private theorem computableInPolyTime_restrictCNF :
    ComputableInPolyTime (fun p : (Literal ℕ × Bool) × CNF ℕ => restrictCNF p.1.1 p.1.2 p.2)
      (encPair (encPair encLit encBool) encCNF) encCNF := by
  have hlit : ComputableInPolyTime (fun p : (Literal ℕ × Bool) × CNF ℕ => p.1.1)
      (encPair (encPair encLit encBool) encCNF) encLit := by fun_prop
  have hval : ComputableInPolyTime (fun p : (Literal ℕ × Bool) × CNF ℕ => p.1.2)
      (encPair (encPair encLit encBool) encCNF) encBool := by fun_prop
  have hφ : ComputableInPolyTime (fun p : (Literal ℕ × Bool) × CNF ℕ => p.2)
      (encPair (encPair encLit encBool) encCNF) encCNF := by fun_prop
  have hflip : ComputableInPolyTime (fun p : (Literal ℕ × Bool) × CNF ℕ => (p.1.1.1, !p.1.1.2))
      (encPair (encPair encLit encBool) encCNF) encLit :=
    (hlit.fst').prod (bool_not.comp hlit.snd')
  have hsat : ComputableInPolyTime
      (fun p : (Literal ℕ × Bool) × CNF ℕ => if p.1.2 then p.1.1 else (p.1.1.1, !p.1.1.2))
      (encPair (encPair encLit encBool) encCNF) encLit :=
    hval.ite hlit hflip
  have hdrop : ComputableInPolyTime
      (fun p : (Literal ℕ × Bool) × CNF ℕ => if p.1.2 then (p.1.1.1, !p.1.1.2) else p.1.1)
      (encPair (encPair encLit encBool) encCNF) encLit :=
    hval.ite hflip hlit
  have hfilt : ComputableInPolyTime
      (fun p : (Literal ℕ × Bool) × CNF ℕ =>
        p.2.filter (fun c => !c.contains (if p.1.2 then p.1.1 else (p.1.1.1, !p.1.1.2))))
      (encPair (encPair encLit encBool) encCNF) encCNF := by
    refine filterWithInput hφ ?_
    exact bool_not.comp (contains (snd _ _) (hsat.comp (fst _ _)))
  simp_rw [restrictCNF_eq_map_filter]
  refine mapWithInput hfilt ?_
  refine filterWithInput (snd _ _) ?_
  exact bool_not.comp ((snd _ _).beq (hdrop.comp ((fst _ _).comp (fst _ _))))

private theorem computableInPolyTime_bestWideLiteral :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × CNF ℕ => bestWideLiteral p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encCNF) encLit := by
  have hn : ComputableInPolyTime (fun p : (ℕ × ℕ) × CNF ℕ => p.1.1)
      (encPair (encPair encUnary encUnary) encCNF) encUnary := by fun_prop
  have ht : ComputableInPolyTime (fun p : (ℕ × ℕ) × CNF ℕ => p.1.2)
      (encPair (encPair encUnary encUnary) encCNF) encUnary := by fun_prop
  have hφ : ComputableInPolyTime (fun p : (ℕ × ℕ) × CNF ℕ => p.2)
      (encPair (encPair encUnary encUnary) encCNF) encCNF := by fun_prop
  have hwide : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × CNF ℕ => p.2.filter (fun c => p.1.2 < c.length))
      (encPair (encPair encUnary encUnary) encCNF) encCNF := by
    refine filterWithInput hφ ?_
    exact unary_lt' (ht.comp (fst _ _)) ((length_list encLit).comp (snd _ _))
  have hcands : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × CNF ℕ => (List.range p.1.1).flatMap fun v => [(v, false), (v, true)])
      (encPair (encPair encUnary encUnary) encCNF) encClause := by
    refine flatMapWithInput (range.comp hn) ?_
    have hv : ComputableInPolyTime (fun q : ((ℕ × ℕ) × CNF ℕ) × ℕ => q.2)
        (encPair (encPair (encPair encUnary encUnary) encCNF) encUnary) encNat :=
      unary_to_binary.comp (snd _ _)
    exact cons' (hv.prod (const false)) (cons' (hv.prod (const true)) (const []))
  have hscore : ComputableInPolyTime
      (fun q : CNF ℕ × Literal ℕ => (q.1.filter (fun c => c.contains q.2)).length)
      (encPair encCNF encLit) encUnary := by
    refine (length_list encClause).comp (filterWithInput (fst _ _) ?_)
    exact contains (snd _ _) ((snd encCNF encLit).comp (fst _ _))
  have hstep : ComputableInPolyTime
      (fun q : (CNF ℕ × Literal ℕ) × Literal ℕ =>
        if (q.1.1.filter (fun c => c.contains q.1.2)).length <
            (q.1.1.filter (fun c => c.contains q.2)).length
        then q.2 else q.1.2)
      (encPair (encPair encCNF encLit) encLit) encLit := by
    have hq1 : ComputableInPolyTime (fun q : (CNF ℕ × Literal ℕ) × Literal ℕ => q.1)
        (encPair (encPair encCNF encLit) encLit) (encPair encCNF encLit) := by fun_prop
    have hq11 : ComputableInPolyTime (fun q : (CNF ℕ × Literal ℕ) × Literal ℕ => q.1.1)
        (encPair (encPair encCNF encLit) encLit) encCNF := by fun_prop
    have hq12 : ComputableInPolyTime (fun q : (CNF ℕ × Literal ℕ) × Literal ℕ => q.1.2)
        (encPair (encPair encCNF encLit) encLit) encLit := by fun_prop
    have hq2 : ComputableInPolyTime (fun q : (CNF ℕ × Literal ℕ) × Literal ℕ => q.2)
        (encPair (encPair encCNF encLit) encLit) encLit := by fun_prop
    have hlt : ComputableInPolyTime
        (fun q : (CNF ℕ × Literal ℕ) × Literal ℕ =>
          decide ((q.1.1.filter (fun c => c.contains q.1.2)).length <
            (q.1.1.filter (fun c => c.contains q.2)).length))
        (encPair (encPair encCNF encLit) encLit) encBool :=
      unary_lt' (hscore.comp hq1) (hscore.comp (hq11.prod hq2))
    refine (hlt.ite hq2 hq12).of_enc_eq fun q => ?_
    simp only [decide_eq_true_eq]
  simp_rw [bestWideLiteral_eq_foldl]
  refine foldlWith (encA := encLit) (encB := encLit) (encL := encClause) (encP := encCNF)
    (par := fun p : (ℕ × ℕ) × CNF ℕ => p.2.filter (fun c => p.1.2 < c.length))
    (list := fun p => (List.range p.1.1).flatMap fun v => [(v, false), (v, true)])
    (init := fun _ => (0, false))
    (step := fun wide best l =>
      if (wide.filter (fun c => c.contains best)).length <
          (wide.filter (fun c => c.contains l)).length then l else best)
    hwide hcands (const (0, false)) hstep
    (B := fun p => 2 * (p.1.1 + 1) + 4)
    (by
      obtain ⟨_, d1, -, c1, h1⟩ := hn.exists_degree
      refine PolyBounded.of_forall_le (2 * c1 + 6) d1 fun p => ?_
      have h1' : p.1.1 ≤ c1 * ((encPair (encPair encUnary encUnary) encCNF p).length + 1) ^ d1 := by
        simpa [encUnary_apply] using h1 p
      have hpow0 : 1 ≤ ((encPair (encPair encUnary encUnary) encCNF p).length + 1) ^ d1 :=
        Nat.one_le_pow _ _ (Nat.succ_pos _)
      nlinarith)
    fun p i _ => by
      have hmem_or : ∀ (ls : List (Literal ℕ)) (init : Literal ℕ),
          (init.1 ≤ p.1.1) → (∀ l ∈ ls, l.1 ≤ p.1.1) →
          (ls.foldl (fun best l =>
            if ((p.2.filter (fun c => p.1.2 < c.length)).filter (fun c => c.contains best)).length <
               ((p.2.filter (fun c => p.1.2 < c.length)).filter (fun c => c.contains l)).length
            then l else best) init).1 ≤ p.1.1 := by
        intro ls
        induction ls with
        | nil => intro init h _; exact h
        | cons a as ih =>
          intro init h hls
          simp only [List.foldl_cons]
          apply ih
          · split_ifs
            · exact hls a (List.mem_cons_self ..)
            · exact h
          · exact fun l hl => hls l (List.mem_cons_of_mem _ hl)
      have hle : ((List.take i ((List.range p.1.1).flatMap fun v => [(v, false), (v, true)])).foldl
          (fun best l =>
            if ((p.2.filter (fun c => p.1.2 < c.length)).filter (fun c => c.contains best)).length <
               ((p.2.filter (fun c => p.1.2 < c.length)).filter (fun c => c.contains l)).length
            then l else best) (0, false)).1 ≤ p.1.1 := by
        refine hmem_or _ _ (Nat.zero_le _) fun l hl => ?_
        have hl' := List.mem_of_mem_take hl
        simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
          or_false] at hl'
        obtain ⟨v, hv, hlv | hlv⟩ := hl' <;> subst hlv <;> omega
      set res := (List.take i ((List.range p.1.1).flatMap fun v => [(v, false), (v, true)])).foldl
        (fun best l =>
          if ((p.2.filter (fun c => p.1.2 < c.length)).filter (fun c => c.contains best)).length <
             ((p.2.filter (fun c => p.1.2 < c.length)).filter (fun c => c.contains l)).length
          then l else best) (0, false)
      have hbits : (encNat res.1).length ≤ res.1 := by
        rw [encNat_apply, Nat.size_eq_bits_len]
        exact Nat.size_le_self _
      have hb : (encBool res.2).length = 1 := by cases res.2 <;> rfl
      rw [encLit, length_encPair, hb]
      omega

private theorem computableInPolyTime_ptfTreeStep :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × _ => ptfTreeStep p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encTreeState) encTreeState := by
  have hn : ComputableInPolyTime (fun p : (ℕ × ℕ) × _ => p.1.1)
      (encPair (encPair encUnary encUnary) encTreeState) encUnary := by fun_prop
  have ht : ComputableInPolyTime (fun p : (ℕ × ℕ) × _ => p.1.2)
      (encPair (encPair encUnary encUnary) encTreeState) encUnary := by fun_prop
  have hst : ComputableInPolyTime (fun p : (ℕ × ℕ) × _ => p.2)
      (encPair (encPair encUnary encUnary) encTreeState) encTreeState := by fun_prop
  have hstack := hst.fst'
  have hleaves := hst.snd'
  have hhead : ComputableInPolyTime (fun p : (ℕ × ℕ) × _ => p.2.1.headD ([], []))
      (encPair (encPair encUnary encUnary) encTreeState) encLeaf :=
    listHeadDWithInput hstack (const ([], []))
  have htail : ComputableInPolyTime (fun p : (ℕ × ℕ) × _ => p.2.1.tail)
      (encPair (encPair encUnary encUnary) encTreeState) (encList encLeaf) :=
    (listTail encLeaf).comp hstack
  have hleftLits := hhead.fst'
  have hcur := hhead.snd'
  have hemp : ComputableInPolyTime (fun p : (ℕ × ℕ) × _ => (p.2.1.headD ([],
    [])).2.any List.isEmpty)
      (encPair (encPair encUnary encUnary) encTreeState) encBool := by
    have hsub : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × (List (List (Literal ℕ) × CNF ℕ) × List (List (Literal ℕ) × CNF ℕ))) ×
            Clause ℕ => q.2.isEmpty)
        (encPair (encPair (encPair encUnary encUnary) encTreeState) encClause) encBool :=
      (listIsEmpty' encLit).comp (snd _ _)
    exact anyWithInput (test := fun _ c => c.isEmpty) hcur hsub
  have hwide : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × _ => (p.2.1.headD ([], [])).2.any (fun c => p.1.2 < c.length))
      (encPair (encPair encUnary encUnary) encTreeState) encBool := by
    have hq1 : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × (List (List (Literal ℕ) × CNF ℕ) × List (List (Literal ℕ) × CNF ℕ))) ×
            Clause ℕ => q.1.1.2)
        (encPair (encPair (encPair encUnary encUnary) encTreeState) encClause) encUnary := by
      fun_prop
    have hq2 : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × (List (List (Literal ℕ) × CNF ℕ) × List (List (Literal ℕ) × CNF ℕ))) ×
            Clause ℕ => q.2)
        (encPair (encPair (encPair encUnary encUnary) encTreeState) encClause) encClause := by
      fun_prop
    exact anyWithInput (test := fun p c => decide (p.1.2 < c.length)) hcur
      (unary_lt' hq1 ((length_list encLit).comp hq2))
  have hlit : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × _ => bestWideLiteral p.1.1 p.1.2 (p.2.1.headD ([], [])).2)
      (encPair (encPair encUnary encUnary) encTreeState) encLit :=
    (computableInPolyTime_bestWideLiteral.comp ((hn.prod ht).prod hcur)).of_enc_eq fun _ => rfl
  have hleftChild : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × _ =>
        let lit := bestWideLiteral p.1.1 p.1.2 (p.2.1.headD ([], [])).2
        ((p.2.1.headD ([], [])).1 ++ [lit], restrictCNF lit true (p.2.1.headD ([], [])).2))
      (encPair (encPair encUnary encUnary) encTreeState) encLeaf :=
    (((listAppend encLit).comp (hleftLits.prod (cons' hlit (const [])))).prod
      (computableInPolyTime_restrictCNF.comp ((hlit.prod (const true)).prod hcur))).of_enc_eq
      fun _ => rfl
  have hrightChild : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × _ =>
        let lit := bestWideLiteral p.1.1 p.1.2 (p.2.1.headD ([], [])).2
        ((p.2.1.headD ([], [])).1, restrictCNF lit false (p.2.1.headD ([], [])).2))
      (encPair (encPair encUnary encUnary) encTreeState) encLeaf :=
    (hleftLits.prod
      (computableInPolyTime_restrictCNF.comp ((hlit.prod (const false)).prod hcur))).of_enc_eq
      fun _ => rfl
  have hleaf1 : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × _ =>
        (p.2.1.tail, p.2.2 ++ [((p.2.1.headD ([], [])).1, ([[]] : CNF ℕ))]))
      (encPair (encPair encUnary encUnary) encTreeState) encTreeState :=
    (htail.prod ((listAppend encLeaf).comp
      (hleaves.prod (cons' (hleftLits.prod (const [[]])) (const []))))).of_enc_eq fun _ => rfl
  have hleaf2 : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × _ =>
        (p.2.1.tail, p.2.2 ++ [((p.2.1.headD ([], [])).1, (p.2.1.headD ([], [])).2)]))
      (encPair (encPair encUnary encUnary) encTreeState) encTreeState :=
    (htail.prod ((listAppend encLeaf).comp
      (hleaves.prod (cons' (hleftLits.prod hcur) (const []))))).of_enc_eq fun _ => rfl
  have hsplit : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × _ =>
        let lit := bestWideLiteral p.1.1 p.1.2 (p.2.1.headD ([], [])).2
        (((p.2.1.headD ([], [])).1 ++ [lit], restrictCNF lit true (p.2.1.headD ([], [])).2) ::
          ((p.2.1.headD ([], [])).1, restrictCNF lit false (p.2.1.headD ([], [])).2) :: p.2.1.tail,
          p.2.2))
      (encPair (encPair encUnary encUnary) encTreeState) encTreeState :=
    (cons' hleftChild (cons' hrightChild htail)).prod hleaves
  have hbranch := hemp.ite hleaf1 (hwide.ite hsplit hleaf2)
  have hres := ((listIsEmpty' encLeaf).comp hstack).ite hst hbranch
  refine hres.of_enc_eq fun ⟨⟨n, t⟩, ⟨stack, leaves⟩⟩ => congrArg encTreeState ?_
  cases stack with
  | nil => simp
  | cons hd tl =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      List.headD_cons, List.tail_cons, Function.comp_apply]
    rfl

private theorem encList_filter_le {α : Type} (enc : α ↪ List Bool) (p : α → Bool) (l : List α) :
    (encList enc (l.filter p)).length ≤ (encList enc l).length := by
  induction l with
  | nil => simp [encList_nil]
  | cons a as ih =>
    simp only [List.filter_cons]
    split_ifs <;> simp only [encList_cons, List.length_append] <;> omega

private theorem encCNF_restrictCNF_le (lit : Literal ℕ) (val : Bool) (φ : CNF ℕ) :
    (encCNF (restrictCNF lit val φ)).length ≤ (encCNF φ).length := by
  rw [restrictCNF_eq_map_filter]
  have hmap : ∀ (l : CNF ℕ) (p : Literal ℕ → Bool),
      (encCNF (l.map fun c => c.filter p)).length ≤ (encCNF l).length := by
    intro l p
    induction l with
    | nil => simp [encCNF, encList_nil]
    | cons c cs ih =>
      simp only [List.map_cons, encCNF, encList_cons, List.length_append, length_frame] at ih ⊢
      have := encList_filter_le encLit p c
      dsimp only [encClause] at *
      omega
  exact (hmap _ _).trans (encList_filter_le encClause _ φ)

private theorem encCNF_cleanCNF_le (n : ℕ) (φ : CNF ℕ) :
    (encCNF (cleanCNF n φ)).length ≤ (encCNF φ).length := by
  rw [cleanCNF_eq_filterMap]
  induction φ with
  | nil => simp [encCNF, encList_nil]
  | cons c cs ih =>
    simp only [List.filterMap_cons, encCNF, encList_cons, List.length_append] at ih ⊢
    cases hcl : cleanClause n c with
    | none =>
      dsimp only
      omega
    | some c' =>
      simp only [encList_cons, List.length_append, length_frame]
      have hlen : (encClause c').length ≤ (encClause c).length := by
        rw [cleanClause_eq_ite] at hcl
        dsimp only at hcl
        split_ifs at hcl
        cases hcl
        have hdd : ∀ (l acc : Clause ℕ),
            (encClause (l.foldl (fun a x => if a.contains x then a else a ++ [x]) acc)).length ≤
              (encClause acc).length + (encClause l).length := by
          intro l; induction l with
          | nil => intro acc; simp [encClause, encList_nil]
          | cons a as iha =>
            intro acc; simp only [List.foldl_cons]
            split_ifs
            · exact (iha acc).trans (by
                dsimp only [encClause]; rw [encList_cons, List.length_append]; omega)
            · refine (iha (acc ++ [a])).trans ?_
              have h1 : (encClause (acc ++ [a])).length =
                  (encClause acc).length + (frame (encLit a)).length := by
                simp [encClause, encList_append, encList_cons, encList_nil]
              dsimp only [encClause] at h1 ⊢
              rw [h1, encList_cons, List.length_append]; omega
        have h1 := hdd (c.filter (fun l => l.1 < n)) []
        simp only [encClause, encList_nil, List.length_nil, Nat.zero_add] at h1
        exact h1.trans (encList_filter_le encLit _ c)
      omega

private theorem computableInPolyTime_buildPtfLeaves :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × CNF ℕ => buildPtfLeaves p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encCNF) (encList encLeaf) := by
  have hn : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × CNF ℕ => p.1.1.1)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encCNF) encUnary := by fun_prop
  have ht : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × CNF ℕ => p.1.1.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encCNF) encUnary := by fun_prop
  have hfuel : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × CNF ℕ => p.1.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encCNF) encUnary := by fun_prop
  have hφ : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × CNF ℕ => p.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encCNF) encCNF := by fun_prop
  have hinit : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × CNF ℕ => ([([], cleanCNF p.1.1.1 p.2)],
        ([] : List (List (Literal ℕ) × CNF ℕ))))
      (encPair (encPair (encPair encUnary encUnary) encUnary) encCNF) encTreeState :=
    (cons' ((const []).prod (computableInPolyTime_cleanCNF.comp (hn.prod hφ))) (const [])).prod
      (const [])
  have hlit_bound : ∀ n t (cur : CNF ℕ),
      (encLit (bestWideLiteral n t cur)).length ≤ 2 * n + 4 := by
    intro n t cur
    have h1 : (bestWideLiteral n t cur).1 ≤ n := by
      rw [bestWideLiteral_eq_foldl]
      have hfold : ∀ (ls : List (Literal ℕ)) (init : Literal ℕ), init.1 ≤ n →
          (∀ l ∈ ls, l.1 ≤ n) →
          (ls.foldl (fun b a =>
            if ((cur.filter (fun c => t < c.length)).filter (fun c => c.contains b)).length <
              ((cur.filter (fun c => t < c.length)).filter (fun c => c.contains a)).length
            then a else b) init).1 ≤ n := by
        intro ls; induction ls with
        | nil => intro init h _; exact h
        | cons a as ih =>
          intro init h hls; simp only [List.foldl_cons]
          refine ih _ ?_ (fun l hl => hls l (List.mem_cons_of_mem _ hl))
          split_ifs
          · exact hls a (List.mem_cons_self ..)
          · exact h
      refine hfold _ _ (Nat.zero_le _) fun l hl => ?_
      simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hl
      obtain ⟨v, hv, rfl | rfl⟩ := hl <;> omega
    have hbits : (encNat (bestWideLiteral n t cur).1).length ≤ n := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact (Nat.size_le_self _).trans h1
    have hb : (encBool (bestWideLiteral n t cur).2).length = 1 := by
      cases (bestWideLiteral n t cur).2 <;> rfl
    rw [encLit, length_encPair, hb]
    omega
  -- Per-step invariant on `(stack, leaves)`: lengths and entry encoding sizes grow polynomially.
  let entryB (p : ((ℕ × ℕ) × ℕ) × CNF ℕ) : ℕ :=
    2 * (p.1.2 * (4 * p.1.1.1 + 9)) + 1 + ((encCNF p.2).length + 4)
  have hiter := iterateWith (encPar := encPair encUnary encUnary) (encState := encTreeState)
    (par := fun p : ((ℕ × ℕ) × ℕ) × CNF ℕ => p.1.1)
    (count := fun p => p.1.2)
    (init := fun p => ([([], cleanCNF p.1.1.1 p.2)], []))
    (step := fun q st => ptfTreeStep q.1 q.2 st)
    (hn.prod ht) hfuel hinit computableInPolyTime_ptfTreeStep
    (bound := fun p => 2 * ((p.1.2 + 1) * (2 * entryB p + 1)) + 1 + p.1.2 * (2 * entryB p + 1))
    (by
      obtain ⟨_, dn, -, cn, hbn⟩ := hn.exists_degree
      obtain ⟨_, df, -, cf, hbf⟩ := hfuel.exists_degree
      obtain ⟨_, dφ, -, cφ, hbφ⟩ := hφ.exists_degree
      set D := max (max dn df) dφ
      refine PolyBounded.of_forall_le (400 * (cf + 1) * (cf + 1) * (cn + 1) + 400 * (cf + 1) * (cφ +
        1) + 200) (D + D + D) fun p => ?_
      set L := (encPair (encPair (encPair encUnary encUnary) encUnary) encCNF p).length + 1
      have hL1 : 1 ≤ L := Nat.succ_pos _
      have h10 : p.1.1.1 ≤ cn * L ^ dn := by
        simpa only [encUnary_apply, List.length_replicate] using hbn p
      have h1 : p.1.1.1 ≤ cn * L ^ D :=
        h10.trans (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right hL1 ((le_max_left _ _).trans (le_max_left _ _))))
      have h20 : p.1.2 ≤ cf * L ^ df := by
        simpa only [encUnary_apply, List.length_replicate] using hbf p
      have h2 : p.1.2 ≤ cf * L ^ D :=
        h20.trans (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right hL1 ((le_max_right _ _).trans (le_max_left _ _))))
      have h3 : (encCNF p.2).length ≤ cφ * L ^ D :=
        (hbφ p).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL1 (le_max_right _ _)))
      have hpow1 : 1 ≤ L ^ D := Nat.one_le_pow _ _ hL1
      have hpow2 : L ^ D ≤ L ^ (D + D) := Nat.pow_le_pow_right hL1 (by omega)
      have hpow3 : L ^ (D + D) ≤ L ^ (D + D + D) := Nat.pow_le_pow_right hL1 (by omega)
      have hpowD3 : L ^ D * L ^ D * L ^ D = L ^ (D + D + D) := by rw [← pow_add, ← pow_add]
      have hB : entryB p ≤ (8 * cf * cn + 18 * cf + cφ + 5) * L ^ (D + D) := by
        dsimp only [entryB]
        have hm1 : p.1.2 * p.1.1.1 ≤ (cf * cn) * L ^ (D + D) := by
          calc p.1.2 * p.1.1.1 ≤ (cf * L ^ D) * (cn * L ^ D) := Nat.mul_le_mul h2 h1
            _ = (cf * cn) * (L ^ D * L ^ D) := by ring
            _ = (cf * cn) * L ^ (D + D) := by rw [← pow_add]
        nlinarith
      have hfp : p.1.2 + 1 ≤ (cf + 1) * L ^ D := by nlinarith
      have hmulB : (p.1.2 + 1) * (2 * entryB p + 1) ≤
          (cf + 1) * (2 * (8 * cf * cn + 18 * cf + cφ + 5) + 1) * L ^ (D + D + D) := by
        calc (p.1.2 + 1) * (2 * entryB p + 1)
            ≤ ((cf + 1) * L ^ D) * ((2 * (8 * cf * cn + 18 * cf + cφ + 5) + 1) * L ^ (D + D)) := by
              refine Nat.mul_le_mul hfp ?_
              have : 1 ≤ L ^ (D + D) := Nat.one_le_pow _ _ hL1
              nlinarith
          _ = (cf + 1) * (2 * (8 * cf * cn + 18 * cf + cφ + 5) + 1) * (L ^ D * L ^ (D + D)) := by
            ring
          _ = (cf + 1) * (2 * (8 * cf * cn + 18 * cf + cφ + 5) + 1) * L ^ (D + D + D) := by
              rw [← pow_add, show D + (D + D) = D + D + D by omega]
      have hinner : 2 * (8 * cf * cn + 18 * cf + cφ + 5) + 1 ≤
          40 * (cf + 1) * (cn + 1) + 40 * (cφ + 1) := by nlinarith
      have hcoeff : 3 * ((cf + 1) * (2 * (8 * cf * cn + 18 * cf + cφ + 5) + 1)) + 1 ≤
          400 * (cf + 1) * (cf + 1) * (cn + 1) + 400 * (cf + 1) * (cφ + 1) + 200 := by
        calc 3 * ((cf + 1) * (2 * (8 * cf * cn + 18 * cf + cφ + 5) + 1)) + 1
            = 3 * (cf + 1) * (2 * (8 * cf * cn + 18 * cf + cφ + 5) + 1) + 1 := by ring
          _ ≤ 3 * (cf + 1) * (40 * (cf + 1) * (cn + 1) + 40 * (cφ + 1)) + 1 :=
              Nat.add_le_add_right (Nat.mul_le_mul_left _ hinner) 1
          _ ≤ 400 * (cf + 1) * (cf + 1) * (cn + 1) + 400 * (cf + 1) * (cφ + 1) + 200 := by
              have h120 : 3 * (cf + 1) * (40 * (cf + 1) * (cn + 1) + 40 * (cφ + 1)) =
                  120 * ((cf + 1) * (cf + 1) * (cn + 1)) + 120 * ((cf + 1) * (cφ + 1)) := by ring
              have h400 : 400 * (cf + 1) * (cf + 1) * (cn + 1) + 400 * (cf + 1) * (cφ + 1) =
                  400 * ((cf + 1) * (cf + 1) * (cn + 1)) + 400 * ((cf + 1) * (cφ + 1)) := by ring
              rw [h120, h400]
              omega
      have h1pow : 1 ≤ L ^ (D + D + D) := Nat.one_le_pow _ _ hL1
      have hle1 : 2 * ((p.1.2 + 1) * (2 * entryB p + 1)) + 1 + p.1.2 * (2 * entryB p + 1) ≤
          3 * ((p.1.2 + 1) * (2 * entryB p + 1)) + 1 := by nlinarith
      have hle2 : 3 * ((p.1.2 + 1) * (2 * entryB p + 1)) + 1 ≤
          (3 * ((cf + 1) * (2 * (8 * cf * cn + 18 * cf + cφ + 5) + 1)) + 1) * L ^ (D + D + D) := by
        calc 3 * ((p.1.2 + 1) * (2 * entryB p + 1)) + 1
            ≤ 3 * ((cf + 1) * (2 * (8 * cf * cn + 18 * cf + cφ + 5) + 1) * L ^ (D + D + D)) +
                1 * L ^ (D + D + D) := by nlinarith
          _ = (3 * ((cf + 1) * (2 * (8 * cf * cn + 18 * cf + cφ + 5) + 1)) + 1) *
                L ^ (D + D + D) := by ring
      exact hle1.trans (hle2.trans (Nat.mul_le_mul_right _ hcoeff)))
    fun p i hi => by
      have hstep_inv : ∀ k,
          let st := (ptfTreeStep p.1.1.1 p.1.1.2)^[k] ([([], cleanCNF p.1.1.1 p.2)], [])
          st.1.length ≤ k + 1 ∧ st.2.length ≤ k ∧
          (∀ e ∈ st.1 ++ st.2,
            (encClause e.1).length ≤ k * (4 * p.1.1.1 + 9) ∧
            (encCNF e.2).length ≤ (encCNF p.2).length + 4) := by
        intro k
        induction k with
        | zero =>
          refine ⟨by simp, by simp, fun e he => ?_⟩
          simp only [Function.iterate_zero_apply, List.append_nil, List.mem_singleton] at he
          subst he
          exact ⟨by simp [encClause, encList_nil], (encCNF_cleanCNF_le _ _).trans (by omega)⟩
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          set st := (ptfTreeStep p.1.1.1 p.1.1.2)^[k] ([([], cleanCNF p.1.1.1 p.2)], [])
          obtain ⟨hs1, hs2, hall⟩ := ih
          rcases hst_eq : st.1 with _ | ⟨⟨leftLits, cur⟩, rest⟩
          · rw [show st = ([], st.2) from Prod.ext hst_eq rfl, ptfTreeStep_nil]
            rw [hst_eq] at hall
            refine ⟨by simp, by dsimp only; omega, fun e he => ?_⟩
            have := hall e he
            exact ⟨this.1.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)), this.2⟩
          · have hhd := hall (leftLits,
            cur) (List.mem_append_left _ (hst_eq ▸ List.mem_cons_self ..))
            have hrest : ∀ e ∈ rest, (encClause e.1).length ≤ k * (4 * p.1.1.1 + 9) ∧
                (encCNF e.2).length ≤ (encCNF p.2).length + 4 :=
              fun e he => hall e (List.mem_append_left _ (hst_eq ▸ List.mem_cons_of_mem _ he))
            have hlv : ∀ e ∈ st.2, (encClause e.1).length ≤ k * (4 * p.1.1.1 + 9) ∧
                (encCNF e.2).length ≤ (encCNF p.2).length + 4 :=
              fun e he => hall e (List.mem_append_right _ he)
            rw [hst_eq] at hs1
            simp only [List.length_cons] at hs1
            rw [show st = ((leftLits, cur) :: rest, st.2) from Prod.ext hst_eq rfl,
              ptfTreeStep_cons]
            have hnil_cnf : (encCNF [[]]).length ≤ 4 := by decide
            split_ifs with h1 h2
            · refine ⟨by dsimp only; omega, by simp; omega, fun e he => ?_⟩
              simp only [List.mem_append, List.mem_singleton] at he
              rcases he with hr | (hl | rfl)
              · exact ⟨(hrest e hr).1.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)),
                (hrest e hr).2⟩
              · exact ⟨(hlv e hl).1.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)), (hlv e hl).2⟩
              · exact ⟨hhd.1.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)), by dsimp only; omega⟩
            · refine ⟨by simp only [List.length_cons]; omega, by dsimp only; omega, fun e he => ?_⟩
              simp only [List.mem_append, List.mem_cons] at he
              rcases he with (rfl | rfl | hr) | hl
              · have hlit_b := hlit_bound p.1.1.1 p.1.1.2 cur
                have happ : (encClause (leftLits ++ [bestWideLiteral p.1.1.1 p.1.1.2 cur])).length =
                    (encClause leftLits).length +
                      (frame (encLit (bestWideLiteral p.1.1.1 p.1.1.2 cur))).length := by
                  simp [encClause, encList_append, encList_cons, encList_nil]
                rw [happ, length_frame]
                refine ⟨by nlinarith, (encCNF_restrictCNF_le _ _ _).trans hhd.2⟩
              · exact ⟨hhd.1.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)),
                  (encCNF_restrictCNF_le _ _ _).trans hhd.2⟩
              · exact ⟨(hrest e hr).1.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)),
                (hrest e hr).2⟩
              · exact ⟨(hlv e hl).1.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)), (hlv e hl).2⟩
            · refine ⟨by dsimp only; omega, by simp; omega, fun e he => ?_⟩
              simp only [List.mem_append, List.mem_singleton] at he
              rcases he with hr | (hl | rfl)
              · exact ⟨(hrest e hr).1.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)),
                (hrest e hr).2⟩
              · exact ⟨(hlv e hl).1.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)), (hlv e hl).2⟩
              · exact ⟨hhd.1.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)), hhd.2⟩
      obtain ⟨hs1, hs2, hall⟩ := hstep_inv i
      have hentry : ∀ e ∈ ((ptfTreeStep p.1.1.1 p.1.1.2)^[i] ([([], cleanCNF p.1.1.1 p.2)],
        [])).1 ++
          ((ptfTreeStep p.1.1.1 p.1.1.2)^[i] ([([], cleanCNF p.1.1.1 p.2)], [])).2,
          (encLeaf e).length ≤ entryB p := by
        intro e he
        obtain ⟨h1, h2⟩ := hall e he
        have h1' : (encClause e.1).length ≤ p.1.2 * (4 * p.1.1.1 + 9) :=
          h1.trans (Nat.mul_le_mul_right _ hi)
        rw [encLeaf, length_encPair]
        dsimp only [entryB]
        omega
      have hl1 := length_encList_le encLeaf _ fun e he => hentry e (List.mem_append_left _ he)
      have hl2 := length_encList_le encLeaf _ fun e he => hentry e (List.mem_append_right _ he)
      rw [encTreeState, length_encPair]
      have hmul1 : ((ptfTreeStep p.1.1.1 p.1.1.2)^[i] ([([], cleanCNF p.1.1.1 p.2)], [])).1.length *
          (2 * entryB p + 1) ≤ (p.1.2 + 1) * (2 * entryB p + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      have hmul2 : ((ptfTreeStep p.1.1.1 p.1.1.2)^[i] ([([], cleanCNF p.1.1.1 p.2)], [])).2.length *
          (2 * entryB p + 1) ≤ p.1.2 * (2 * entryB p + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      change 2 * ((encList encLeaf) ((ptfTreeStep p.1.1.1 p.1.1.2)^[i]
          ([([], cleanCNF p.1.1.1 p.2)], [])).1).length + 1 +
          ((encList encLeaf) ((ptfTreeStep p.1.1.1 p.1.1.2)^[i]
            ([([], cleanCNF p.1.1.1 p.2)], [])).2).length ≤ _
      omega
  exact hiter.snd'

private theorem computableInPolyTime_prodLinCoeff :
    ComputableInPolyTime (fun p : List ℕ × (List (Literal ℕ) × List (Literal ℕ)) =>
        prodLinCoeff p.1 p.2.1 p.2.2)
      (encPair (encList encNat) (encPair encClause encClause)) encIntBin := by
  have hS : ComputableInPolyTime (fun p : List ℕ × (List (Literal ℕ) × List (Literal ℕ)) => p.1)
      (encPair (encList encNat) (encPair encClause encClause)) (encList encNat) := by fun_prop
  have hpos : ComputableInPolyTime (fun p : List ℕ × (List (Literal ℕ) × List (Literal ℕ)) => p.2.1)
      (encPair (encList encNat) (encPair encClause encClause)) encClause := by fun_prop
  have hneg : ComputableInPolyTime (fun p : List ℕ × (List (Literal ℕ) × List (Literal ℕ)) => p.2.2)
      (encPair (encList encNat) (encPair encClause encClause)) encClause := by fun_prop
  have hv1 : ComputableInPolyTime
      (fun p : List ℕ × (List (Literal ℕ) × List (Literal ℕ)) =>
        (p.2.1.filter (fun l => l.2)).map Prod.fst ++
          (p.2.2.filter (fun l => !l.2)).map Prod.fst)
      (encPair (encList encNat) (encPair encClause encClause)) (encList encNat) :=
    (listAppend encNat).comp
      (((map (fst encNat encBool)).comp
          (filterWithInput hpos ((snd encNat encBool).comp (snd _ _)))).prod
        ((map (fst encNat encBool)).comp
          (filterWithInput hneg (bool_not.comp ((snd encNat encBool).comp (snd _ _))))))
  have hv0 : ComputableInPolyTime
      (fun p : List ℕ × (List (Literal ℕ) × List (Literal ℕ)) =>
        (p.2.1.filter (fun l => !l.2)).map Prod.fst ++
          (p.2.2.filter (fun l => l.2)).map Prod.fst)
      (encPair (encList encNat) (encPair encClause encClause)) (encList encNat) :=
    (listAppend encNat).comp
      (((map (fst encNat encBool)).comp
          (filterWithInput hpos (bool_not.comp ((snd encNat encBool).comp (snd _ _))))).prod
        ((map (fst encNat encBool)).comp
          (filterWithInput hneg ((snd encNat encBool).comp (snd _ _)))))
  have hclash : ComputableInPolyTime
      (fun p : List ℕ × (List (Literal ℕ) × List (Literal ℕ)) =>
        ((p.2.1.filter (fun l => l.2)).map Prod.fst ++
          (p.2.2.filter (fun l => !l.2)).map Prod.fst).any fun v =>
          ((p.2.1.filter (fun l => !l.2)).map Prod.fst ++
            (p.2.2.filter (fun l => l.2)).map Prod.fst).contains v)
      (encPair (encList encNat) (encPair encClause encClause)) encBool :=
    anyWithInput hv1 (contains (hv0.comp (fst _ _)) (snd _ _))
  have hall1 : ComputableInPolyTime
      (fun p : List ℕ × (List (Literal ℕ) × List (Literal ℕ)) =>
        ((p.2.1.filter (fun l => l.2)).map Prod.fst ++
          (p.2.2.filter (fun l => !l.2)).map Prod.fst).all fun v => p.1.contains v)
      (encPair (encList encNat) (encPair encClause encClause)) encBool :=
    allWithInput hv1 (contains (hS.comp (fst _ _)) (snd _ _))
  have hall2 : ComputableInPolyTime
      (fun p : List ℕ × (List (Literal ℕ) × List (Literal ℕ)) =>
        p.1.all fun v =>
          ((p.2.1.filter (fun l => l.2)).map Prod.fst ++
            (p.2.2.filter (fun l => !l.2)).map Prod.fst).contains v ||
          ((p.2.1.filter (fun l => !l.2)).map Prod.fst ++
            (p.2.2.filter (fun l => l.2)).map Prod.fst).contains v)
      (encPair (encList encNat) (encPair encClause encClause)) encBool :=
    allWithInput hS (bool_or' (contains (hv1.comp (fst _ _)) (snd _ _))
      (contains (hv0.comp (fst _ _)) (snd _ _)))
  have hk : ComputableInPolyTime
      (fun p : List ℕ × (List (Literal ℕ) × List (Literal ℕ)) =>
        (p.1.filter fun v =>
          ((p.2.1.filter (fun l => !l.2)).map Prod.fst ++
            (p.2.2.filter (fun l => l.2)).map Prod.fst).contains v).length)
      (encPair (encList encNat) (encPair encClause encClause)) encUnary :=
    (length_list encNat).comp (filterWithInput hS (contains (hv0.comp (fst _ _)) (snd _ _)))
  have heven : ComputableInPolyTime
      (fun p : List ℕ × (List (Literal ℕ) × List (Literal ℕ)) =>
        decide ((p.1.filter fun v =>
          ((p.2.1.filter (fun l => !l.2)).map Prod.fst ++
            (p.2.2.filter (fun l => l.2)).map Prod.fst).contains v).length % 2 = 0))
      (encPair (encList encNat) (encPair encClause encClause)) encBool :=
    (binary_mod' (unary_to_binary.comp hk) (const 2)).decide_eq' (const 0)
  have hres : ComputableInPolyTime _
      (encPair (encList encNat) (encPair encClause encClause)) encIntBin :=
    hclash.ite (const (encOut := encIntBin) (0 : ℤ))
      ((bool_and' hall1 hall2).ite
        (heven.ite (const (encOut := encIntBin) (1 : ℤ)) (const (encOut := encIntBin) (-1 : ℤ)))
        (const (encOut := encIntBin) (0 : ℤ)))
  refine hres.of_enc_eq fun p => congrArg encIntBin ?_
  rw [prodLinCoeff_eq_ite]
  simp only [decide_eq_true_eq]

private theorem computableInPolyTime_ptfLeafCoeff :
    ComputableInPolyTime
      (fun p : List ℕ × (List (Literal ℕ) × CNF ℕ) =>
        prodLinCoeff p.1 p.2.1 [] - 2 * (p.2.2.map fun c => prodLinCoeff p.1 p.2.1 c).sum)
      (encPair (encList encNat) encLeaf) encIntBin := by
  let encL := encPair (encList encNat) encLeaf
  have hS := fst (encList encNat) encLeaf
  have hlf := snd (encList encNat) encLeaf
  have hq0 : ComputableInPolyTime
      (fun p : List ℕ × (List (Literal ℕ) × CNF ℕ) => prodLinCoeff p.1 p.2.1 [])
      encL encIntBin :=
    (computableInPolyTime_prodLinCoeff.comp (hS.prod (hlf.fst'.prod (const [])))).of_enc_eq
      fun _ => rfl
  have hterm : ComputableInPolyTime
      (fun r : (List ℕ × (List (Literal ℕ) × CNF ℕ)) × Clause ℕ =>
        prodLinCoeff r.1.1 r.1.2.1 r.2)
      (encPair encL encClause) encIntBin := by
    have hr1 := fst encL encClause
    have hr2 := snd encL encClause
    exact (computableInPolyTime_prodLinCoeff.comp
      ((hS.comp hr1).prod ((hlf.fst'.comp hr1).prod hr2))).of_enc_eq fun _ => rfl
  have hqCl : ComputableInPolyTime
      (fun p : List ℕ × (List (Literal ℕ) × CNF ℕ) =>
        (p.2.2.map fun c => prodLinCoeff p.1 p.2.1 c).sum)
      encL encIntBin :=
    (intBin_sum.comp (mapWithInput
      (f := fun (p : List ℕ × (List (Literal ℕ) × CNF ℕ)) (c : Clause ℕ) =>
        prodLinCoeff p.1 p.2.1 c)
      hlf.snd' hterm)).of_enc_eq fun _ => rfl
  exact intBin_sub' hq0 (intBin_mul' (const 2) hqCl)

private theorem computableInPolyTime_ptfMonomialCoeff :
    ComputableInPolyTime
      (fun p : (ℕ × List (List (Literal ℕ) × CNF ℕ)) × List ℕ =>
        ptfMonomialCoeff p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encLeaf)) (encList encNat)) encIntBin := by
  let encP0 := encPair encUnary (encList encLeaf)
  let encP := encPair encP0 (encList encNat)
  let encQ := encPair encP encUnary
  have hleaves : ComputableInPolyTime
      (fun p : (ℕ × List (List (Literal ℕ) × CNF ℕ)) × List ℕ => p.1.2)
      encP (encList encLeaf) := (fst encP0 (encList encNat)).snd'
  have hK : ComputableInPolyTime
      (fun p : (ℕ × List (List (Literal ℕ) × CNF ℕ)) × List ℕ => p.1.2.length)
      encP encUnary :=
    (length_list encLeaf).comp hleaves
  have hinner : ComputableInPolyTime
      (fun q : ((ℕ × List (List (Literal ℕ) × CNF ℕ)) × List ℕ) × ℕ =>
        let lf := q.1.1.2.getD q.2 ([], [])
        ((2 * q.1.1.1 + 2 : ℕ) : ℤ) ^ (q.1.1.2.length - 1 - q.2) *
          (prodLinCoeff q.1.2 lf.1 [] - 2 * (lf.2.map (fun c => prodLinCoeff q.1.2 lf.1 c)).sum))
      encQ encIntBin := by
    have hq1 := fst encP encUnary
    have hq11 := hq1.fst'
    have hqs := hq11.fst'
    have hql := hq11.snd'
    have hqS := hq1.snd'
    have hqi := snd encP encUnary
    have hqK : ComputableInPolyTime
        (fun q : ((ℕ × List (List (Literal ℕ) × CNF ℕ)) × List ℕ) × ℕ => q.1.1.2.length)
        encQ encUnary :=
      (length_list encLeaf).comp hql
    have hlf : ComputableInPolyTime
        (fun q : ((ℕ × List (List (Literal ℕ) × CNF ℕ)) × List ℕ) × ℕ =>
          q.1.1.2.getD q.2 ([], [])) encQ encLeaf :=
      listGetDWithInput hql hqi ([], [])
    have hbase : ComputableInPolyTime
        (fun q : ((ℕ × List (List (Literal ℕ) × CNF ℕ)) × List ℕ) × ℕ =>
          ((2 * q.1.1.1 + 2 : ℕ) : ℤ)) encQ encIntBin :=
      (intBin_natCast_unary.comp (unary_add' (unary_mul' (const 2) hqs) (const 2))).of_enc_eq
        fun _ => rfl
    have hexp : ComputableInPolyTime
        (fun q : ((ℕ × List (List (Literal ℕ) × CNF ℕ)) × List ℕ) × ℕ =>
          q.1.1.2.length - 1 - q.2) encQ encUnary :=
      unary_sub' (unary_sub' hqK (const 1)) hqi
    have hlc : ComputableInPolyTime
        (fun q : ((ℕ × List (List (Literal ℕ) × CNF ℕ)) × List ℕ) × ℕ =>
          let lf := q.1.1.2.getD q.2 ([], [])
          prodLinCoeff q.1.2 lf.1 [] - 2 * (lf.2.map (fun c => prodLinCoeff q.1.2 lf.1 c)).sum)
        encQ encIntBin :=
      (computableInPolyTime_ptfLeafCoeff.comp (hqS.prod hlf)).of_enc_eq fun _ => rfl
    exact intBin_mul' (intBin_pow' hbase hexp) hlc
  exact (intBin_sum.comp (mapWithInput
    (f := fun (p : (ℕ × List (List (Literal ℕ) × CNF ℕ)) × List ℕ) (i : ℕ) =>
      let lf := p.1.2.getD i ([], [])
      ((2 * p.1.1 + 2 : ℕ) : ℤ) ^ (p.1.2.length - 1 - i) *
        (prodLinCoeff p.2 lf.1 [] - 2 * (lf.2.map (fun c => prodLinCoeff p.2 lf.1 c)).sum))
    (range.comp hK) hinner)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_cappedSubsetsUpTo :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => cappedSubsetsUpTo p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) (encList (encList encNat)) := by
  have hn : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by fun_prop
  have hd : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by fun_prop
  have hcap : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by fun_prop
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List (List ℕ)) × ℕ =>
        (q.1.2 ++ ((q.1.2.filter (fun s => s.length < q.1.1.1)).map
          (fun s => s ++ [q.2]))).take q.1.1.2)
      (encPair (encPair (encPair encUnary encUnary) (encList (encList encNat))) encUnary)
      (encList (encList encNat)) := by
    have hacc : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × List (List ℕ)) × ℕ => q.1.2)
        (encPair (encPair (encPair encUnary encUnary) (encList (encList encNat))) encUnary)
        (encList (encList encNat)) := by fun_prop
    have hd' : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × List (List ℕ)) × ℕ => q.1.1.1)
        (encPair (encPair (encPair encUnary encUnary) (encList (encList encNat))) encUnary)
        encUnary := by fun_prop
    have hcap' : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × List (List ℕ)) × ℕ => q.1.1.2)
        (encPair (encPair (encPair encUnary encUnary) (encList (encList encNat))) encUnary)
        encUnary := by fun_prop
    have hv : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × List (List ℕ)) × ℕ => q.2)
        (encPair (encPair (encPair encUnary encUnary) (encList (encList encNat))) encUnary)
        encNat := unary_to_binary.comp (snd _ _)
    have hfilt := filterWithInput (test := fun q s => decide (s.length < q.1.1.1)) hacc
      (unary_lt' ((length_list encNat).comp (snd _ _)) (hd'.comp (fst _ _)))
    have hsnoc : ComputableInPolyTime
        (fun p : (((ℕ × ℕ) × List (List ℕ)) × ℕ) × List ℕ => p.2 ++ [p.1.2])
        (encPair (encPair (encPair (encPair encUnary encUnary) (encList (encList encNat))) encUnary)
          (encList encNat)) (encList encNat) :=
      ((listAppend encNat).comp
        ((snd _ _).prod (cons' (hv.comp (fst _ _)) (const [])))).of_enc_eq fun _ => rfl
    have hext := mapWithInput (f := fun q s => s ++ [q.2]) hfilt hsnoc
    exact listTakeWithInput ((listAppend (encList encNat)).comp (hacc.prod hext)) hcap'
  simp_rw [cappedSubsetsUpTo_eq_foldl]
  refine foldlWith (encA := encUnary) (encB := encList (encList encNat)) (encL := encList encUnary)
    (encP := encPair encUnary encUnary)
    (par := fun p : (ℕ × ℕ) × ℕ => (p.1.2, p.2))
    (list := fun p => List.range p.1.1)
    (init := fun _ => [[]])
    (step := fun dc acc v =>
      let ext := (acc.filter (fun s => s.length < dc.1)).map (fun s => s ++ [v])
      (acc ++ ext).take dc.2)
    (hd.prod hcap) (range.comp hn) (const [[]]) hstep
    (B := fun p => (p.2 + 1) * (2 * (p.1.1 * (2 * p.1.1 + 1)) + 1))
    (by
      obtain ⟨_, dn, -, cn, hbn⟩ := hn.exists_degree
      obtain ⟨_, dc, -, cc, hbc⟩ := hcap.exists_degree
      set D := max dn dc
      refine PolyBounded.of_forall_le (16 * (cc + 1) * (cn + 1) * (cn + 1) + 16) (D + D +
        D) fun p => ?_
      set L := (encPair (encPair encUnary encUnary) encUnary p).length + 1
      have hL1 : 1 ≤ L := Nat.succ_pos _
      have h10 : p.1.1 ≤ cn * L ^ dn := by
        simpa only [encUnary_apply, List.length_replicate] using hbn p
      have h1 : p.1.1 ≤ cn * L ^ D :=
        h10.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL1 (le_max_left _ _)))
      have h20 : p.2 ≤ cc * L ^ dc := by
        simpa only [encUnary_apply, List.length_replicate] using hbc p
      have h2 : p.2 ≤ cc * L ^ D :=
        h20.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL1 (le_max_right _ _)))
      have h1p : 1 ≤ L ^ D := Nat.one_le_pow _ _ hL1
      have h2p : 1 ≤ L ^ (D + D) := Nat.one_le_pow _ _ hL1
      have h3p : 1 ≤ L ^ (D + D + D) := Nat.one_le_pow _ _ hL1
      have hsq : p.1.1 * (2 * p.1.1 + 1) ≤ (2 * cn * cn + cn) * L ^ (D + D) := by
        have hmul : p.1.1 * p.1.1 ≤ cn * cn * L ^ (D + D) := by
          calc p.1.1 * p.1.1 ≤ (cn * L ^ D) * (cn * L ^ D) := Nat.mul_le_mul h1 h1
            _ = cn * cn * (L ^ D * L ^ D) := by ring
            _ = cn * cn * L ^ (D + D) := by rw [← pow_add]
        have h1' : p.1.1 ≤ cn * L ^ (D + D) :=
          h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL1 (by omega)))
        nlinarith
      have hprod : (p.2 + 1) * (2 * (p.1.1 * (2 * p.1.1 + 1)) + 1) ≤
          (cc + 1) * (4 * cn * cn + 2 * cn + 1) * L ^ (D + D + D) := by
        calc (p.2 + 1) * (2 * (p.1.1 * (2 * p.1.1 + 1)) + 1)
            ≤ ((cc + 1) * L ^ D) * ((4 * cn * cn + 2 * cn + 1) * L ^ (D + D)) :=
              Nat.mul_le_mul (by nlinarith) (by nlinarith)
          _ = (cc + 1) * (4 * cn * cn + 2 * cn + 1) * (L ^ D * L ^ (D + D)) := by ring
          _ = (cc + 1) * (4 * cn * cn + 2 * cn + 1) * L ^ (D + D + D) := by
              rw [← pow_add, show D + (D + D) = D + D + D by omega]
      have hinner : 4 * cn * cn + 2 * cn + 1 ≤ 16 * (cn + 1) * (cn + 1) := by nlinarith
      have hcoeff : (cc + 1) * (4 * cn * cn + 2 * cn + 1) ≤
          16 * (cc + 1) * (cn + 1) * (cn + 1) + 16 := by
        have hm := Nat.mul_le_mul_left (cc + 1) hinner
        linarith
      exact hprod.trans (Nat.mul_le_mul_right _ hcoeff))
    fun p i hi => by
      have hinv : ∀ k ≤ p.1.1,
          let acc := ((List.range p.1.1).take k).foldl
            (fun acc v =>
              let ext := (acc.filter (fun s => s.length < p.1.2)).map (fun s => s ++ [v])
              (acc ++ ext).take p.2) [[]]
          acc.length ≤ p.2 + 1 ∧
          ∀ s ∈ acc, s.length ≤ k ∧ ∀ u ∈ s, u < p.1.1 := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
          have htk : (List.range p.1.1).take (k + 1) = (List.range p.1.1).take k ++ [k] := by
            rw [List.take_succ_eq_append_getElem (by simp; omega), List.getElem_range]
          rw [htk, List.foldl_append, List.foldl_cons, List.foldl_nil]
          obtain ⟨hlen, hall⟩ := ih (Nat.le_of_succ_le hk)
          refine ⟨(List.length_take_le ..).trans (Nat.le_succ _), fun s hs => ?_⟩
          have hs' := List.mem_of_mem_take hs
          rcases List.mem_append.mp hs' with h1 | h2
          · obtain ⟨hl, hu⟩ := hall s h1
            exact ⟨hl.trans (Nat.le_succ _), hu⟩
          · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h2
            obtain ⟨hl, hu⟩ := hall t (List.mem_filter.mp ht).1
            refine ⟨by simp; omega, fun u hu' => ?_⟩
            rcases List.mem_append.mp hu' with h3 | h4
            · exact hu u h3
            · simp at h4; omega
      have hik : i ≤ p.1.1 := by simpa using hi
      obtain ⟨hlen, hall⟩ := hinv i hik
      have hmem_len : ∀ s ∈ ((List.range p.1.1).take i).foldl
          (fun acc v =>
            let ext := (acc.filter (fun s => s.length < p.1.2)).map (fun s => s ++ [v])
            (acc ++ ext).take p.2) [[]],
          (encList encNat s).length ≤ p.1.1 * (2 * p.1.1 + 1) := by
        intro s hs
        obtain ⟨hsl, hsu⟩ := hall s hs
        refine (length_encList_le encNat s fun u hu => ?_).trans
          (Nat.mul_le_mul_right _ (hsl.trans hik))
        rw [encNat_apply, Nat.size_eq_bits_len]
        exact (Nat.size_le_self u).trans (hsu u hu).le
      exact (length_encList_le (encList encNat) _ hmem_len).trans
        (Nat.mul_le_mul_right _ hlen)

private theorem nat_log2_max1_add_one_eq_size (s : ℕ) :
    Nat.log 2 (max 1 s) + 1 = (max 1 s).size := by
  have hpos : 0 < max 1 s := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 s)
  have h1 : 2 ^ Nat.log 2 (max 1 s) ≤ max 1 s := Nat.pow_log_le_self 2 hpos.ne'
  have h2 : max 1 s < 2 ^ (Nat.log 2 (max 1 s) + 1) := Nat.lt_pow_succ_log_self (by omega) _
  have hle : (max 1 s).size ≤ Nat.log 2 (max 1 s) + 1 := Nat.size_le.mpr h2
  have hge : Nat.log 2 (max 1 s) + 1 ≤ (max 1 s).size := by
    by_contra hlt
    have hlt' : (max 1 s).size ≤ Nat.log 2 (max 1 s) := by omega
    have h3 : max 1 s < 2 ^ (max 1 s).size := Nat.lt_size_self _
    have h4 : 2 ^ (max 1 s).size ≤ 2 ^ Nat.log 2 (max 1 s) := Nat.pow_le_pow_right (by omega) hlt'
    omega
  omega

private theorem computableInPolyTime_cnfPtfWidth :
    ComputableInPolyTime (fun p : ℕ × ℕ => cnfPtfWidth p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  have hlg : ComputableInPolyTime (fun p : ℕ × ℕ => Nat.log 2 (max 1 p.2) + 1)
      (encPair encUnary encUnary) encUnary := by
    have h : ComputableInPolyTime (fun p : ℕ × ℕ => (max 1 p.2).size)
        (encPair encUnary encUnary) encUnary :=
      binary_size.comp (unary_to_binary.comp (unary_max.comp ((const 1).prod (snd _ _))))
    exact h.of_enc_eq fun p => congrArg encUnary (nat_log2_max1_add_one_eq_size p.2)
  have hcond : ComputableInPolyTime
      (fun p : ℕ × ℕ => decide (p.1 ≤ 2 * (Nat.log 2 (max 1 p.2) + 1)))
      (encPair encUnary encUnary) encBool :=
    unary_le' (fst _ _) (unary_mul' (const 2) hlg)
  have hsqrt : ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        ((List.range (p.1 + 1)).countP fun r =>
          decide (r * r ≤ 2 * p.1 * (Nat.log 2 (max 1 p.2) + 1))) - 1)
      (encPair encUnary encUnary) encUnary := by
    have hcnt : ComputableInPolyTime
        (fun p : ℕ × ℕ =>
          (List.range (p.1 + 1)).countP fun r =>
            decide (r * r ≤ 2 * p.1 * (Nat.log 2 (max 1 p.2) + 1)))
        (encPair encUnary encUnary) encUnary := by
      refine countPWithInput (range.comp (unary_add' (fst _ _) (const 1))) ?_
      exact unary_le' (unary_mul' (snd _ _) (snd _ _))
        (unary_mul' (unary_mul' (const 2) ((fst _ _).comp (fst _ _))) (hlg.comp (fst _ _)))
    exact unary_sub' hcnt (const 1)
  have hres := hcond.ite (fst _ _) (unary_max.comp ((const 1).prod hsqrt))
  refine hres.of_enc_eq fun ⟨n, s⟩ => congrArg encUnary ?_
  rw [cnfPtfWidth_eq_ite]
  simp only [Function.comp_apply, decide_eq_true_eq]
  split_ifs with hn
  · rfl
  · congr 1
    set lg := Nat.log 2 (max 1 s) + 1
    have hlt_sq : 2 * n * lg < n * n := by nlinarith
    have hsq_lt : Nat.sqrt (2 * n * lg) < n := by
      by_contra hge
      have hle : n ≤ Nat.sqrt (2 * n * lg) := not_lt.mp hge
      have := Nat.le_sqrt.mp hle
      nlinarith
    have hcount_eq : ∀ (k m : ℕ), Nat.sqrt m < k →
        (List.range k).countP (fun r => decide (r * r ≤ m)) = Nat.sqrt m + 1 := by
      intro k m hk
      have hfilt : (List.range k).filter (fun r => decide (r * r ≤ m)) =
          List.range (Nat.sqrt m + 1) := by
        have hnd1 : ((List.range k).filter (fun r => decide (r * r ≤ m))).Nodup :=
          List.nodup_range.filter _
        have hpw1 : ((List.range k).filter (fun r => decide (r * r ≤ m))).Pairwise (· ≤ ·) :=
          (List.pairwise_lt_range.imp fun h => le_of_lt h).filter _
        have hpw2 : (List.range (Nat.sqrt m + 1)).Pairwise (· ≤ ·) :=
          List.pairwise_lt_range.imp fun h => le_of_lt h
        have hperm : ((List.range k).filter (fun r => decide (r * r ≤ m))).Perm
            (List.range (Nat.sqrt m + 1)) := by
          rw [List.perm_ext_iff_of_nodup hnd1 List.nodup_range]
          intro r
          simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, ← Nat.le_sqrt]
          omega
        exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hpw1 hpw2
      rw [List.countP_eq_length_filter, hfilt, List.length_range]
    rw [hcount_eq (n + 1) (2 * n * lg) (by omega), Nat.add_sub_cancel]

private theorem computableInPolyTime_cnfPtfDegree :
    ComputableInPolyTime (fun p : ℕ × ℕ => cnfPtfDegree p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  have hlg : ComputableInPolyTime (fun p : ℕ × ℕ => Nat.log 2 (max 1 p.2) + 1)
      (encPair encUnary encUnary) encUnary := by
    have h : ComputableInPolyTime (fun p : ℕ × ℕ => (max 1 p.2).size)
        (encPair encUnary encUnary) encUnary :=
      binary_size.comp (unary_to_binary.comp (unary_max.comp ((const 1).prod (snd _ _))))
    exact h.of_enc_eq fun p => congrArg encUnary (nat_log2_max1_add_one_eq_size p.2)
  have ht := computableInPolyTime_cnfPtfWidth
  have hq : ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        min (2 * p.1 + 1) ((2 * p.1 + cnfPtfWidth p.1 p.2 - 1) / cnfPtfWidth p.1 p.2))
      (encPair encUnary encUnary) encUnary := by
    refine binary_min_unary' (unary_add' (unary_mul' (const 2) (fst _ _)) (const 1)) ?_
    exact binary_div'
      (unary_to_binary.comp (unary_sub' (unary_add' (unary_mul' (const 2) (fst _ _)) ht) (const 1)))
      (unary_to_binary.comp ht)
  have hL : ComputableInPolyTime (fun p : ℕ × ℕ => cnfPtfLeftDepth p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
    have h := (unary_le' (fst _ _) ht).ite (const 0) (unary_mul' hq hlg)
    refine h.of_enc_eq fun ⟨n, s⟩ => congrArg encUnary ?_
    rw [cnfPtfLeftDepth_eq_ite]
    simp only [decide_eq_true_eq]
    split_ifs with hnt
    · rfl
    · congr 1
      have ht_pos : 1 ≤ cnfPtfWidth n s := by
        rw [cnfPtfWidth_eq_ite]; split_ifs <;> omega
      have hdiv_le : (2 * n + cnfPtfWidth n s - 1) / cnfPtfWidth n s ≤ 2 * n + 1 := by
        have h1 : (2 * n + cnfPtfWidth n s - 1) / cnfPtfWidth n s ≤
            (2 * n + cnfPtfWidth n s) / cnfPtfWidth n s :=
          Nat.div_le_div_right (by omega)
        rw [Nat.add_div_right _ (by omega)] at h1
        have h2 : 2 * n / cnfPtfWidth n s ≤ 2 * n := Nat.div_le_self _ _
        omega
      exact (Nat.min_eq_right hdiv_le).symm
  simp_rw [cnfPtfDegree_eq_min]
  exact unary_min.comp ((fst _ _).prod (unary_add' hL ht))

/-- **Polynomial-time computability of `solveMultiCNF`**: `solveMultiCNF` runs in deterministic
polynomial time. -/
theorem computableInPolyTime_solveMultiCNF :
    ComputableInPolyTime solveMultiCNF encMultiCNF encBits := by
  have hn : ComputableInPolyTime (fun c : MultiCNF => c.numVars) encMultiCNF encUnary := by fun_prop
  have hfs : ComputableInPolyTime (fun c : MultiCNF => c.formulas) encMultiCNF (encList encCNF)
    := by
    fun_prop
  have hm : ComputableInPolyTime (fun c : MultiCNF => c.formulas.length) encMultiCNF encUnary :=
    (length_list encCNF).comp hfs
  have hs : ComputableInPolyTime
      (fun c : MultiCNF => (c.formulas.map List.length).foldl max 1) encMultiCNF encUnary := by
    have hstep : ComputableInPolyTime (fun p : ℕ × ℕ => max p.1 p.2)
        (encPair encUnary encUnary) encUnary := unary_max
    refine foldl' (encA := encUnary) (encB := encUnary) (encL := encList encUnary)
      (list := fun c : MultiCNF => c.formulas.map List.length)
      (init := fun _ => 1) (step := max)
      ((map (length_list encClause)).comp hfs) (const 1) hstep
      (B := fun c => (encMultiCNF c).length + 1)
      (PolyBounded.self.add (.const 1)) fun c i _ => by
        simp only [encUnary_apply, List.length_replicate]
        have hfold_le : ∀ (l : List ℕ) (init B : ℕ), init ≤ B → (∀ a ∈ l, a ≤ B) →
            l.foldl max init ≤ B := by
          intro l; induction l with
          | nil => intro _ _ h _; exact h
          | cons a as ih =>
            intro init B h ha
            exact ih _ B (max_le h (ha a (List.mem_cons_self ..)))
              (fun b hb => ha b (List.mem_cons_of_mem _ hb))
        refine hfold_le _ 1 ((encMultiCNF c).length + 1) (by omega) fun a ha => ?_
        obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take ha)
        have h1 : φ.length ≤ (encCNF φ).length :=
          SizedListEncoding.length_le (encA := encClause) (encL := encCNF) φ
        have h2 : (encCNF φ).length ≤ (encList encCNF c.formulas).length :=
          length_le_encList_of_mem encCNF hφ
        have h3 : (encList encCNF c.formulas).length ≤ (encMultiCNF c).length := by
          change (encList encCNF c.formulas).length ≤
            (encPair encUnary (encList encCNF) (c.numVars, c.formulas)).length
          exact length_le_encPair_right encUnary (encList encCNF) (c.numVars, c.formulas)
        omega
  have ht : ComputableInPolyTime
      (fun c : MultiCNF => cnfPtfWidth c.numVars ((c.formulas.map List.length).foldl max 1))
      encMultiCNF encUnary :=
    computableInPolyTime_cnfPtfWidth.comp (hn.prod hs)
  have hd : ComputableInPolyTime
      (fun c : MultiCNF => cnfPtfDegree c.numVars ((c.formulas.map List.length).foldl max 1))
      encMultiCNF encUnary :=
    computableInPolyTime_cnfPtfDegree.comp (hn.prod hs)
  have hmonoms : ComputableInPolyTime
      (fun c : MultiCNF =>
        cappedSubsetsUpTo c.numVars
          (cnfPtfDegree c.numVars ((c.formulas.map List.length).foldl max 1)) c.formulas.length)
      encMultiCNF (encList (encList encNat)) :=
    computableInPolyTime_cappedSubsetsUpTo.comp ((hn.prod hd).prod hm)
  have hallLeaves : ComputableInPolyTime
      (fun c : MultiCNF =>
        c.formulas.map fun φ =>
          buildPtfLeaves c.numVars
            (cnfPtfWidth c.numVars ((c.formulas.map List.length).foldl max 1))
            (2 * c.formulas.length) φ)
      encMultiCNF (encList (encList encLeaf)) := by
    refine mapWithInput hfs ?_
    have hp1 : ComputableInPolyTime (fun p : MultiCNF × CNF ℕ => p.1)
        (encPair encMultiCNF encCNF) encMultiCNF := by fun_prop
    have hp2 : ComputableInPolyTime (fun p : MultiCNF × CNF ℕ => p.2)
        (encPair encMultiCNF encCNF) encCNF := by fun_prop
    exact computableInPolyTime_buildPtfLeaves.comp
      ((((hn.comp hp1).prod (ht.comp hp1)).prod (unary_mul' (const 2) (hm.comp hp1))).prod hp2)
  have hrows : ComputableInPolyTime
      (fun c : MultiCNF =>
        (cappedSubsetsUpTo c.numVars
          (cnfPtfDegree c.numVars ((c.formulas.map List.length).foldl max 1)) c.formulas.length).map
          fun S =>
            (c.formulas.map fun φ =>
              buildPtfLeaves c.numVars
                (cnfPtfWidth c.numVars ((c.formulas.map List.length).foldl max 1))
                (2 * c.formulas.length) φ).map fun leaves =>
              ((ptfMonomialCoeff ((c.formulas.map List.length).foldl max 1) leaves S : ℤ) : ℚ))
      encMultiCNF (encList (encList encRat)) := by
    refine mapWithInput
      (f := fun (c : MultiCNF) (S : List ℕ) =>
        (c.formulas.map fun φ =>
          buildPtfLeaves c.numVars
            (cnfPtfWidth c.numVars ((c.formulas.map List.length).foldl max 1))
            (2 * c.formulas.length) φ).map fun leaves =>
          ((ptfMonomialCoeff ((c.formulas.map List.length).foldl max 1) leaves S : ℤ) : ℚ))
      hmonoms ?_
    have hq1 : ComputableInPolyTime (fun q : MultiCNF × List ℕ => q.1)
        (encPair encMultiCNF (encList encNat)) encMultiCNF := by fun_prop
    refine mapWithInput
      (f := fun (q : MultiCNF × List ℕ) (leaves : List (List (Literal ℕ) × CNF ℕ)) =>
        ((ptfMonomialCoeff ((q.1.formulas.map List.length).foldl max 1) leaves q.2 : ℤ) : ℚ))
      (hallLeaves.comp hq1) ?_
    let encR := encPair (encPair encMultiCNF (encList encNat)) (encList encLeaf)
    have hr11 : ComputableInPolyTime
        (fun r : (MultiCNF × List ℕ) × List (List (Literal ℕ) × CNF ℕ) => r.1.1)
        encR encMultiCNF := by fun_prop
    have hr12 : ComputableInPolyTime
        (fun r : (MultiCNF × List ℕ) × List (List (Literal ℕ) × CNF ℕ) => r.1.2)
        encR (encList encNat) := by fun_prop
    have hr2 : ComputableInPolyTime
        (fun r : (MultiCNF × List ℕ) × List (List (Literal ℕ) × CNF ℕ) => r.2)
        encR (encList encLeaf) := by fun_prop
    exact (rat_intCast.comp (computableInPolyTime_ptfMonomialCoeff.comp
      (((hs.comp hr11).prod hr2).prod hr12))).of_enc_eq fun _ => rfl
  have htable : ComputableInPolyTime
      (fun c : MultiCNF =>
        let s := (c.formulas.map List.length).foldl max 1
        let monoms := cappedSubsetsUpTo c.numVars (cnfPtfDegree c.numVars s) c.formulas.length
        let allLeaves := c.formulas.map fun φ =>
          buildPtfLeaves c.numVars (cnfPtfWidth c.numVars s) (2 * c.formulas.length) φ
        let rows : List (List ℚ) := monoms.map fun S =>
          allLeaves.map fun leaves => ((ptfMonomialCoeff s leaves S : ℤ) : ℚ)
        (⟨monoms.length, c.formulas.length, rows⟩ : RatTable))
      encMultiCNF RatTable.enc := by
    have hpair := ((length_list (encList encNat)).comp hmonoms).prod (hm.prod hrows)
    exact hpair.of_enc_eq fun c => rfl
  have hvec : ComputableInPolyTime
      (fun c : MultiCNF =>
        let s := (c.formulas.map List.length).foldl max 1
        let monoms := cappedSubsetsUpTo c.numVars (cnfPtfDegree c.numVars s) c.formulas.length
        let allLeaves := c.formulas.map fun φ =>
          buildPtfLeaves c.numVars (cnfPtfWidth c.numVars s) (2 * c.formulas.length) φ
        let rows : List (List ℚ) := monoms.map fun S =>
          allLeaves.map fun leaves => ((ptfMonomialCoeff s leaves S : ℤ) : ℚ)
        (ratKernelBasis ⟨monoms.length, c.formulas.length, rows⟩).headD [])
      encMultiCNF (encList encRat) :=
    listHeadDWithInput (ratKernelBasis_computableInPolyTime.comp htable) (const [])
  have hlistBool : ComputableInPolyTime solveMultiCNF encMultiCNF (encList encBool) := by
    change ComputableInPolyTime (fun c => solveMultiCNF c) _ _
    simp_rw [solveMultiCNF_eq_map]
    refine mapWithInput (range.comp hm) ?_
    exact rat_lt' (const (0 : ℚ)) (listGetDWithInput (hvec.comp (fst _ _)) (snd _ _) 0)
  exact (bits_encList_polyTime encBool).2.comp hlistBool

/-- **Polynomial-time computability of `solveDepth2Monotone`**
(`Proposition \ref{prop:special-case2}`): `solveDepth2Monotone` runs in deterministic polynomial
time. -/
theorem computableInPolyTime_solveDepth2Monotone :
    ComputableInPolyTime solveDepth2Monotone encDepth2Monotone encBits := by
  let encL1 := encPair encBool (encList encNat)
  let encG2 := encPair encBool (encList encL1)
  have hflatAnd : ComputableInPolyTime flattenAndOutput (encList encL1) encCNF := by
    change ComputableInPolyTime (fun l => flattenAndOutput l) _ _
    simp_rw [flattenAndOutput_eq_flatMap]
    refine flatMapWithInput id' ?_
    have hb : ComputableInPolyTime (fun q : List (Bool × List ℕ) × (Bool × List ℕ) => q.2.1)
        (encPair (encList encL1) encL1) encBool := by fun_prop
    have hvs : ComputableInPolyTime (fun q : List (Bool × List ℕ) × (Bool × List ℕ) => q.2.2)
        (encPair (encList encL1) encL1) (encList encNat) := by fun_prop
    exact hb.ite
      (mapWithInput hvs (cons' ((snd _ _).prod (const true)) (const [])))
      (cons' (mapWithInput hvs ((snd _ _).prod (const true))) (const []))
  have hflatNegOr : ComputableInPolyTime flattenNegOrOutput (encList encL1) encCNF := by
    change ComputableInPolyTime (fun l => flattenNegOrOutput l) _ _
    simp_rw [flattenNegOrOutput_eq_flatMap]
    refine flatMapWithInput id' ?_
    have hb : ComputableInPolyTime (fun q : List (Bool × List ℕ) × (Bool × List ℕ) => q.2.1)
        (encPair (encList encL1) encL1) encBool := by fun_prop
    have hvs : ComputableInPolyTime (fun q : List (Bool × List ℕ) × (Bool × List ℕ) => q.2.2)
        (encPair (encList encL1) encL1) (encList encNat) := by fun_prop
    exact hb.ite
      (cons' (mapWithInput hvs ((snd _ _).prod (const false))) (const []))
      (mapWithInput hvs (cons' ((snd _ _).prod (const false)) (const [])))
  have hn : ComputableInPolyTime (fun c : Depth2MonotoneCircuit => c.numInputs)
      encDepth2Monotone encUnary := by fun_prop
  have houts : ComputableInPolyTime (fun c : Depth2MonotoneCircuit => c.outputs)
      encDepth2Monotone (encList encG2) := by fun_prop
  have hpol : ComputableInPolyTime depth2MajorityPolarity encDepth2Monotone encBool := by
    change ComputableInPolyTime (fun c => depth2MajorityPolarity c) _ _
    simp_rw [depth2MajorityPolarity_eq_decide]
    exact unary_le'
      ((length_list encG2).comp (filterWithInput houts (bool_not.comp ((fst _ _).comp (snd _ _)))))
      ((length_list encG2).comp (filterWithInput houts ((fst _ _).comp (snd _ _))))
  have htoCNF : ComputableInPolyTime depth2ToMultiCNF encDepth2Monotone encMultiCNF := by
    have hfs : ComputableInPolyTime (fun c : Depth2MonotoneCircuit => (depth2ToMultiCNF c).formulas)
        encDepth2Monotone (encList encCNF) := by
      have h := hpol.ite
        (mapWithInput (f := fun _ (g : Bool × List (Bool × List ℕ)) => flattenAndOutput g.2)
          (filterWithInput (test := fun _ (g : Bool × List (Bool × List ℕ)) => g.1) houts
            ((fst _ _).comp (snd _ _)))
          (hflatAnd.comp ((snd _ _).comp (snd _ _))))
        (mapWithInput (f := fun _ (g : Bool × List (Bool × List ℕ)) => flattenNegOrOutput g.2)
          (filterWithInput (test := fun _ (g : Bool × List (Bool × List ℕ)) => !g.1) houts
            (bool_not.comp ((fst _ _).comp (snd _ _))))
          (hflatNegOr.comp ((snd _ _).comp (snd _ _))))
      refine h.of_enc_eq fun c => congrArg (encList encCNF) ?_
      rw [depth2ToMultiCNF_eq_mk]
    have hpair := hn.prod hfs
    exact hpair.of_enc_eq fun c => rfl
  have hy' : ComputableInPolyTime
      (fun c : Depth2MonotoneCircuit => solveMultiCNF (depth2ToMultiCNF c))
      encDepth2Monotone encBits :=
    computableInPolyTime_solveMultiCNF.comp htoCNF
  -- Lifting `y'` via `foldlWith`.
  have hstep : ComputableInPolyTime
      (fun q : (Bool × (List Bool × List Bool)) × (Bool × List (Bool × List ℕ)) =>
        if q.2.1 == q.1.1 then
          let b := q.1.2.1.headD false
          (q.1.2.1.tail, q.1.2.2 ++ [if q.1.1 then b else !b])
        else
          (q.1.2.1, q.1.2.2 ++ [false]))
      (encPair (encPair encBool (encPair encBits encBits)) encG2) (encPair encBits encBits) := by
    have hp : ComputableInPolyTime
        (fun q : (Bool × (List Bool × List Bool)) × (Bool × List (Bool × List ℕ)) => q.1.1)
        (encPair (encPair encBool (encPair encBits encBits)) encG2) encBool := by fun_prop
    have hys : ComputableInPolyTime
        (fun q : (Bool × (List Bool × List Bool)) × (Bool × List (Bool × List ℕ)) => q.1.2.1)
        (encPair (encPair encBool (encPair encBits encBits)) encG2) encBits := by fun_prop
    have hout : ComputableInPolyTime
        (fun q : (Bool × (List Bool × List Bool)) × (Bool × List (Bool × List ℕ)) => q.1.2.2)
        (encPair (encPair encBool (encPair encBits encBits)) encG2) encBits := by fun_prop
    have hg1 : ComputableInPolyTime
        (fun q : (Bool × (List Bool × List Bool)) × (Bool × List (Bool × List ℕ)) => q.2.1)
        (encPair (encPair encBool (encPair encBits encBits)) encG2) encBool := by fun_prop
    have hb : ComputableInPolyTime
        (fun q : (Bool × (List Bool × List Bool)) × (Bool × List (Bool × List ℕ)) =>
          q.1.2.1.headD false)
        (encPair (encPair encBool (encPair encBits encBits)) encG2) encBool :=
      (headD (encA := encBool) (encL := encBits) false).comp hys
    have htl : ComputableInPolyTime
        (fun q : (Bool × (List Bool × List Bool)) × (Bool × List (Bool × List ℕ)) => q.1.2.1.tail)
        (encPair (encPair encBool (encPair encBits encBits)) encG2) encBits :=
      bitsTail.comp hys
    have hbit : ComputableInPolyTime
        (fun q : (Bool × (List Bool × List Bool)) × (Bool × List (Bool × List ℕ)) =>
          [if q.1.1 then q.1.2.1.headD false else !q.1.2.1.headD false])
        (encPair (encPair encBool (encPair encBits encBits)) encG2) encBits :=
      bitsCons (hp.ite hb (bool_not.comp hb)) (const [])
    exact (hg1.beq hp).ite
      (htl.prod (hout.bitsAppend hbit))
      (hys.prod (hout.bitsAppend (const [false])))
  have hfold := foldlWith (encIn := encDepth2Monotone) (encA := encG2)
    (encB := encPair encBits encBits) (encL := encList encG2) (encP := encBool)
    (par := depth2MajorityPolarity) (list := fun c => c.outputs)
    (init := fun c => (solveMultiCNF (depth2ToMultiCNF c), []))
    (step := fun pol st g =>
      if g.1 == pol then
        let b := st.1.headD false
        (st.1.tail, st.2 ++ [if pol then b else !b])
      else
        (st.1, st.2 ++ [false]))
    hpol houts (hy'.prod (const [])) hstep
    (B := fun c => 2 * (solveMultiCNF (depth2ToMultiCNF c)).length + 1 + c.outputs.length)
    (by
      obtain ⟨_, d1, -, c1, h1⟩ := hy'.exists_degree
      obtain ⟨_, d2, -, c2, h2⟩ := ((length_list encG2).comp houts).exists_degree
      refine PolyBounded.of_forall_le (2 * c1 + c2 + 2) (max d1 d2) fun c => ?_
      have h1' : (solveMultiCNF (depth2ToMultiCNF c)).length ≤
          c1 * ((encDepth2Monotone c).length + 1) ^ d1 := by simpa [encBits_apply] using h1 c
      have h2' : c.outputs.length ≤ c2 * ((encDepth2Monotone c).length + 1) ^ d2 := by
        simpa [encUnary_apply] using h2 c
      have hp1 := Nat.pow_le_pow_right (Nat.succ_pos (encDepth2Monotone c).length)
        (le_max_left d1 d2)
      have hp2 := Nat.pow_le_pow_right (Nat.succ_pos (encDepth2Monotone c).length)
        (le_max_right d1 d2)
      have hp0 := Nat.one_le_pow (max d1 d2) _ (Nat.succ_pos (encDepth2Monotone c).length)
      have ha := h1'.trans (Nat.mul_le_mul_left c1 hp1)
      have hb := h2'.trans (Nat.mul_le_mul_left c2 hp2)
      nlinarith)
    fun c i hi => by
      have hlen_inv : ∀ (pol : Bool) (l : List (Bool × List (Bool × List ℕ)))
          (s : List Bool × List Bool),
          let res := l.foldl (fun st g =>
            if g.1 == pol then
              (st.1.tail, st.2 ++ [if pol then st.1.headD false else !st.1.headD false])
            else (st.1, st.2 ++ [false])) s
          res.1.length ≤ s.1.length ∧ res.2.length = s.2.length + l.length := by
        intro pol l; induction l with
        | nil => intro s; simp
        | cons a as ih =>
          intro s; simp only [List.foldl_cons]
          by_cases hmatch : (a.1 == pol) = true
          · simp only [hmatch, ↓reduceIte]
            have ⟨h1, h2⟩ :=
              ih (s.1.tail, s.2 ++ [if pol then s.1.headD false else !s.1.headD false])
            exact ⟨h1.trans (by simp), by rw [h2, List.length_append]; simp; omega⟩
          · simp only [hmatch, Bool.false_eq_true, ↓reduceIte]
            have ⟨h1, h2⟩ := ih (s.1, s.2 ++ [false])
            exact ⟨h1, by rw [h2, List.length_append]; simp; omega⟩
      have ⟨h1, h2⟩ := hlen_inv (depth2MajorityPolarity c) (c.outputs.take i)
        (solveMultiCNF (depth2ToMultiCNF c), [])
      simp only [length_encPair, encBits_apply] at h1 h2 ⊢
      rw [h2, List.length_nil, Nat.zero_add, List.length_take, Nat.min_eq_left hi]
      omega
  exact hfold.snd'

/-- **Proposition (`prop:special-case2`)**: Depth-`2` unbounded-fan-in monotone circuit range
avoidance with stretch `m > 2 * ∑_{j ≤ d} C(m₂, j)` (`d = O(√(m₂ log s))`) is solvable in
deterministic polynomial time (`FP`), and in particular in `FP^NP`. -/
theorem prop_special_case2 :
    (∃ alg : Depth2MonotoneCircuit → List Bool,
      ComputableInPolyTime alg encDepth2Monotone encBits ∧
      ∀ c : Depth2MonotoneCircuit,
        2 * ptfMonomialCount c.numInputs
          (cnfPtfDegreeBound c.numInputs (max 1 c.maxFlattenedClauses)) < c.outputs.length →
        (alg c).length = c.outputs.length ∧
          ∀ x : Fin c.numInputs → Bool, c.eval x ≠ alg c) ∧
    (∃ O : Set (List Bool), O ∈ Cslib.Complexity.NP encBits ∧
      ∃ alg : Depth2MonotoneCircuit → List Bool,
      ComputableInPolyTimeWithOracle O alg encDepth2Monotone encBits ∧
      ∀ c : Depth2MonotoneCircuit,
        2 * ptfMonomialCount c.numInputs
          (cnfPtfDegreeBound c.numInputs (max 1 c.maxFlattenedClauses)) < c.outputs.length →
        (alg c).length = c.outputs.length ∧
          ∀ x : Fin c.numInputs → Bool, c.eval x ≠ alg c) :=
  ⟨⟨solveDepth2Monotone, computableInPolyTime_solveDepth2Monotone,
      fun _ hm => solveDepth2Monotone_avoids hm⟩,
    ⟨∅, empty_mem_NP, solveDepth2Monotone,
      computableInPolyTime_solveDepth2Monotone.computableInPolyTimeWithOracle ∅,
      fun _ hm => solveDepth2Monotone_avoids hm⟩⟩

end Papers.arxiv_2503_17114
