module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sougata Bose, Daniel Hausmann, Soumyajit
   Paul, Sven Schewe, Tansholpan Zhanabekova, "Generalised Reachability Games Revisited",
   arXiv:2509.14091, https://arxiv.org/abs/2509.14091. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14091.Encoding
public import Papers.arxiv_2509_14091.QBFExpanded
public import CslibFrontier.Computability.Complexity.Classes.Space.TQBF.Prenex
public import CslibFrontier.Computability.Complexity.Problems.MaxTwoSAT

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# PSPACE-Hardness Reductions from QBF

This module certifies the polynomial-time computability of `qbfExpandedGame w` and establishes
all PSPACE-hardness results of the paper from `TQBFCNF_pspaceHard`:

* **Theorem 1 / Section 3 (`main.tex:195, 267–356`)**: `GenReach` is `PSPACE`-hard even on
  DAGs (with sink self-loops) of pathwidth at most `2` with all target sets of exact size `3`
  (`genReachSizeThreeDAGPW2_pspaceHard`, `genReachSizeThree_pspaceHard`, `genReach_pspaceHard`).
* **Theorem 9(1) (`thm:maxgr2p`, `main.tex:727–745`)**: `MaxGenReach` is `PSPACE`-hard even with
  all target sets of exact size `2` (`maxGenReachSizeTwo_pspaceHard`, `maxGenReach_pspaceHard`).
* **Theorem 10(2) (`thm:maxgrp2p`, `main.tex:790–795`)**: `MaxGenReachPromise` is `PSPACE`-hard
  even with all target sets of exact size `3` (`maxGenReachPromiseSizeThree_pspaceHard`,
  `maxGenReachPromise_pspaceHard`).
-/

public section

namespace Papers.arxiv_2509_14091

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Polynomial-Time Computability of `qbfExpandedGame` -/

/-- List-based characterization of `lastVarIdx` without `foldl`, used for polynomial-time
computability. -/
theorem lastVarIdx_eq_headD (qs : List (Bool × ℕ)) (v : ℕ) :
    lastVarIdx qs v =
      (((qs.zipIdx.filter fun p => p.1.2 == v).reverse).map Prod.snd).headD qs.length := by
  by_cases hmem : v ∈ qs.map Prod.snd
  · obtain ⟨hlt, hvar, hmax⟩ := lastVarIdx_lt_of_mem hmem
    set i := lastVarIdx qs v
    set filt := qs.zipIdx.filter fun p => p.1.2 == v
    have hmem_filt : (qs[i]'hlt, i) ∈ filt := by
      simp only [filt, List.mem_filter, beq_iff_eq]
      exact ⟨List.mem_zipIdx_iff_getElem?.mpr (by simp [hlt]), hvar⟩
    have hne : filt ≠ [] := List.ne_nil_of_mem hmem_filt
    have hlast_eq : filt.getLast hne = (qs[i]'hlt, i) := by
      -- Every element of `filt` has index `≤ i`, and indices along `filt` are strictly increasing
      have hpair : List.Pairwise (fun a b : (Bool × ℕ) × ℕ => a.2 < b.2) filt := by
        refine List.Pairwise.filter _ ?_
        rw [List.pairwise_iff_getElem]
        intro a b ha hb hab
        simp [hab]
      have hlast_mem : filt.getLast hne ∈ filt := List.getLast_mem hne
      have hlast_zip : filt.getLast hne ∈ qs.zipIdx := (List.mem_filter.mp hlast_mem).1
      have hlast_v : (filt.getLast hne).1.2 = v := beq_iff_eq.mp (List.mem_filter.mp hlast_mem).2
      have hlast_lt : (filt.getLast hne).2 < qs.length :=
        (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hlast_zip)).1
      have hlast_get : qs[(filt.getLast hne).2]'hlast_lt = (filt.getLast hne).1 :=
        (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hlast_zip)).2
      have hle_i : (filt.getLast hne).2 ≤ i := by
        by_contra hgt
        exact hmax (filt.getLast hne).2 hlast_lt (by omega) (by rw [hlast_get, hlast_v])
      have hge_i : i ≤ (filt.getLast hne).2 := by
        obtain ⟨k, hk, hkf⟩ := List.getElem_of_mem hmem_filt
        rw [List.getLast_eq_getElem]
        by_cases hkeq : k = filt.length - 1
        · subst hkeq; rw [hkf]
        · have hlt_k : k < filt.length - 1 := by omega
          have hpw := (List.pairwise_iff_getElem.mp hpair) k (filt.length - 1) hk (by omega) hlt_k
          rw [hkf] at hpw
          omega
      have heq_idx : (filt.getLast hne).2 = i := by omega
      apply Prod.ext
      · rw [← hlast_get]; congr 1
      · exact heq_idx
    have hhead : filt.reverse.head? = some (qs[i]'hlt, i) := by
      rw [List.head?_reverse, List.getLast?_eq_some_getLast hne, hlast_eq]
    rw [List.headD_eq_head?_getD, List.head?_map, hhead]
    rfl
  · have hfilt_nil : (qs.zipIdx.filter fun p => p.1.2 == v) = [] := by
      rw [List.filter_eq_nil_iff]
      intro p hp
      have hz := List.mem_zipIdx_iff_getElem?.mp hp
      obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hz
      simp only [beq_iff_eq]
      intro hveq
      apply hmem
      exact List.mem_map.mpr ⟨p.1, hget ▸ List.getElem_mem hlt, hveq⟩
    rw [hfilt_nil]
    simp only [List.reverse_nil, List.map_nil, List.headD_nil]
    have hgen : ∀ m ≤ qs.length,
        (List.range m).foldl
          (fun acc i => if (qs.getD i (false, 0)).2 == v then i else acc) qs.length =
            qs.length := by
      intro m hm
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
        have hne : (qs.getD m (false, 0)).2 ≠ v := by
          rw [List.getD_eq_getElem _ _ (by omega)]
          intro heq
          exact hmem (List.mem_map.mpr ⟨qs[m]'(by omega), List.getElem_mem (by omega), heq⟩)
        simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte]
    exact hgen qs.length le_rfl

/-- `lastVarIdx` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_lastVarIdx :
    ComputableInPolyTime (fun p : List (Bool × ℕ) × ℕ => lastVarIdx p.1 p.2)
      (encPair (encList (encPair encBool encNat)) encNat) encUnary := by
  let encQ := encPair encBool encNat
  let encIn := encPair (encList encQ) encNat
  have hqs : ComputableInPolyTime (fun p : List (Bool × ℕ) × ℕ => p.1) encIn (encList encQ) :=
    fst (encList encQ) encNat
  have hv : ComputableInPolyTime (fun p : List (Bool × ℕ) × ℕ => p.2) encIn encNat :=
    snd (encList encQ) encNat
  have hzip : ComputableInPolyTime (fun p : List (Bool × ℕ) × ℕ => p.1.zipIdx) encIn
      (encList (encPair encQ encUnary)) :=
    (zipIdx encQ).comp hqs
  have hfilt : ComputableInPolyTime
      (fun p : List (Bool × ℕ) × ℕ => p.1.zipIdx.filter fun q => q.1.2 == p.2)
      encIn (encList (encPair encQ encUnary)) := by
    refine filterWithInput hzip ?_
    let encR := encPair encIn (encPair encQ encUnary)
    have h1 : ComputableInPolyTime (fun r : (List (Bool × ℕ) × ℕ) × ((Bool × ℕ) × ℕ) => r.2.1.2)
        encR encNat :=
      (snd encBool encNat).comp ((fst encQ encUnary).comp (snd encIn (encPair encQ encUnary)))
    have h2 : ComputableInPolyTime (fun r : (List (Bool × ℕ) × ℕ) × ((Bool × ℕ) × ℕ) => r.1.2)
        encR encNat :=
      hv.comp (fst encIn (encPair encQ encUnary))
    exact (decide_eq' h1 h2).of_enc_eq fun r => by
      cases h : (r.2.1.2 == r.1.2) <;> simp_all
  have hrev := (listReverse (encPair encQ encUnary)).comp hfilt
  have hmap : ComputableInPolyTime
      (fun p : List (Bool × ℕ) × ℕ =>
        ((p.1.zipIdx.filter fun q => q.1.2 == p.2).reverse).map Prod.snd)
      encIn (encList encUnary) :=
    (ComputableInPolyTime.map (snd encQ encUnary)).comp hrev
  have hlen : ComputableInPolyTime (fun p : List (Bool × ℕ) × ℕ => p.1.length) encIn encUnary :=
    (length_list encQ).comp hqs
  refine (listHeadDWithInput hmap hlen).of_enc_eq fun p => ?_
  rw [lastVarIdx_eq_headD]

/-- `diamondChainAdj` is computable in polynomial time on unary coordinates. -/
@[fun_prop]
theorem computableInPolyTime_diamondChainAdj :
    ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => diamondChainAdj p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encBool := by
  let encA := encPair (encPair (encPair encUnary encUnary) encUnary) encUnary
  have hk : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.1.1) encA encUnary :=
    ((fst encUnary encUnary).comp (fst (encPair encUnary encUnary) encUnary)).comp
      (fst (encPair (encPair encUnary encUnary) encUnary) encUnary)
  have hL : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.1.2) encA encUnary :=
    ((snd encUnary encUnary).comp (fst (encPair encUnary encUnary) encUnary)).comp
      (fst (encPair (encPair encUnary encUnary) encUnary) encUnary)
  have hx : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.2) encA encUnary :=
    (snd (encPair encUnary encUnary) encUnary).comp
      (fst (encPair (encPair encUnary encUnary) encUnary) encUnary)
  have hy : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.2) encA encUnary :=
    snd (encPair (encPair encUnary encUnary) encUnary) encUnary
  have h2L := unary_mul.comp ((const 2).prod hL)
  have hstride := unary_add.comp (h2L.prod (const 1))
  have hkS := unary_mul.comp (hk.prod hstride)
  have hi := unary_div.comp (hx.prod hstride)
  have hr := unary_mod.comp (hx.prod hstride)
  have hiS := unary_mul.comp (hi.prod hstride)
  have hi1S := unary_mul.comp ((unary_add.comp (hi.prod (const 1))).prod hstride)
  have hcond_main := unary_lt' hx hkS
  have hcond_r0 := unary_eq' hr (const 0)
  have hcond_rL := unary_lt' hr hL
  have hcond_eqL := unary_eq' hr hL
  have hcond_r2L := unary_lt' hr h2L
  have hbr0 := bool_or.comp
    ((unary_eq' hy (unary_add.comp (hiS.prod (const 1)))).prod
      (unary_eq' hy (unary_add.comp ((unary_add.comp (hiS.prod (const 1))).prod hL))))
  have hsucc := unary_eq' hy (unary_add.comp (hx.prod (const 1)))
  have hnext := unary_eq' hy hi1S
  have hself := unary_eq' hy hx
  have hbody := ite hcond_main
    (ite hcond_r0 hbr0
      (ite hcond_rL hsucc
        (ite hcond_eqL hnext
          (ite hcond_r2L hsucc hnext))))
    hself
  refine hbody.of_enc_eq fun p => congrArg encBool ?_
  dsimp only [Function.comp_apply]
  by_cases h1 : p.1.2 < p.1.1.1 * (2 * p.1.1.2 + 1)
  · simp only [h1, decide_true, ↓reduceIte]
    by_cases h2 : p.1.2 % (2 * p.1.1.2 + 1) = 0
    · simp only [h2, decide_true, ↓reduceIte, diamondChainAdj_choice h1 h2]
    · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : p.1.2 % (2 * p.1.1.2 + 1) < p.1.1.2
      · simp only [h3, decide_true, ↓reduceIte, diamondChainAdj_true_step h1 h2 h3]
      · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : p.1.2 % (2 * p.1.1.2 + 1) = p.1.1.2
        · simp only [h4, decide_true, ↓reduceIte, diamondChainAdj_true_end h1 h2 h4]
        · simp only [h4, decide_false, Bool.false_eq_true, ↓reduceIte]
          by_cases h5 : p.1.2 % (2 * p.1.1.2 + 1) < 2 * p.1.1.2
          · simp only [h5, decide_true, ↓reduceIte,
              diamondChainAdj_false_step h1 h2 h3 h4 h5]
          · simp only [h5, decide_false, Bool.false_eq_true, ↓reduceIte,
              diamondChainAdj_false_end h1 h2 h3 h4 h5]
  · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte, diamondChainAdj_of_ge h1]

/-- `qbfSlotVert w` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_qbfSlotVert (w : ℕ) :
    ComputableInPolyTime
      (fun p : ((List (Bool × ℕ) × CNF ℕ) × ℕ) × ℕ => qbfSlotVert w p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encList (encPair encBool encNat)) encCNF) encUnary) encUnary)
      encUnary := by
  let encQ := encPair encBool encNat
  let encIn := encPair (encList encQ) encCNF
  let encP := encPair (encPair encIn encUnary) encUnary
  have hqs : ComputableInPolyTime (fun p : ((List (Bool × ℕ) × CNF ℕ) × ℕ) × ℕ => p.1.1.1)
      encP (encList encQ) :=
    ((fst (encList encQ) encCNF).comp (fst encIn encUnary)).comp
      (fst (encPair encIn encUnary) encUnary)
  have hψ : ComputableInPolyTime (fun p : ((List (Bool × ℕ) × CNF ℕ) × ℕ) × ℕ => p.1.1.2)
      encP encCNF :=
    ((snd (encList encQ) encCNF).comp (fst encIn encUnary)).comp
      (fst (encPair encIn encUnary) encUnary)
  have hj : ComputableInPolyTime (fun p : ((List (Bool × ℕ) × CNF ℕ) × ℕ) × ℕ => p.1.2)
      encP encUnary :=
    (snd encIn encUnary).comp (fst (encPair encIn encUnary) encUnary)
  have hpos : ComputableInPolyTime (fun p : ((List (Bool × ℕ) × CNF ℕ) × ℕ) × ℕ => p.2)
      encP encUnary :=
    snd (encPair encIn encUnary) encUnary
  have hk := (length_list encQ).comp hqs
  have hm := (length_list (encList (encPair encNat encBool))).comp hψ
  have hmw := unary_mul.comp (hm.prod (const w))
  have hL := unary_max.comp ((const 1).prod hmw)
  have hstride := unary_add.comp ((unary_mul.comp ((const 2).prod hL)).prod (const 1))
  have hslot := unary_add.comp ((unary_mul.comp (hj.prod (const w))).prod hpos)
  have hdummy := unary_add.comp
    ((unary_add.comp ((unary_mul.comp (hk.prod hstride)).prod (const 1))).prod hslot)
  have hc : ComputableInPolyTime
      (fun p : ((List (Bool × ℕ) × CNF ℕ) × ℕ) × ℕ => p.1.1.2.getD p.1.2 [])
      encP (encList (encPair encNat encBool)) :=
    listGetDWithInput hψ hj []
  have hclen := (length_list (encPair encNat encBool)).comp hc
  have hcond_pos := unary_lt' hpos hclen
  have hl := listGetDWithInput hc hpos (0, false)
  have hl1 := (fst encNat encBool).comp hl
  have hl2 := (snd encNat encBool).comp hl
  have hi := computableInPolyTime_lastVarIdx.comp (hqs.prod hl1)
  have hcond_i := unary_lt' hi hk
  have hiS1 := unary_add.comp ((unary_mul.comp (hi.prod hstride)).prod (const 1))
  have htrueV := unary_add.comp (hiS1.prod hslot)
  have hfalseV := unary_add.comp ((unary_add.comp (hiS1.prod hL)).prod hslot)
  have hres := ite hcond_pos (ite hcond_i (ite hl2 htrueV hfalseV) hdummy) hdummy
  refine hres.of_enc_eq fun p => congrArg encUnary ?_
  dsimp only [Function.comp_apply]
  by_cases hp : p.2 < (p.1.1.2.getD p.1.2 []).length
  · simp only [hp, decide_true, ↓reduceIte, List.getD_eq_getElem _ _ hp]
    by_cases hi' : lastVarIdx p.1.1.1 ((p.1.1.2.getD p.1.2 [])[p.2]'hp).1 < p.1.1.1.length
    · simp only [hi', decide_true, ↓reduceIte, qbfSlotVert_of_lt_of_bound hp hi']
    · simp only [hi', decide_false, Bool.false_eq_true, ↓reduceIte,
        qbfSlotVert_of_lt_of_unbound hp hi']
  · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte, qbfSlotVert_of_ge hp]

/-- For every fixed `w : ℕ`, `(qs, ψ) ↦ qbfExpandedGame w qs ψ` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_qbfExpandedGame (w : ℕ) :
    ComputableInPolyTime (fun p : List (Bool × ℕ) × CNF ℕ => qbfExpandedGame w p.1 p.2)
      (encPair (encList (encPair encBool encNat)) encCNF) encGame := by
  let encQ := encPair encBool encNat
  let encIn := encPair (encList encQ) encCNF
  have hqs : ComputableInPolyTime (fun p : List (Bool × ℕ) × CNF ℕ => p.1) encIn (encList encQ) :=
    fst (encList encQ) encCNF
  have hψ : ComputableInPolyTime (fun p : List (Bool × ℕ) × CNF ℕ => p.2) encIn encCNF :=
    snd (encList encQ) encCNF
  have hk := (length_list encQ).comp hqs
  have hm := (length_list (encList (encPair encNat encBool))).comp hψ
  have hmw := unary_mul.comp (hm.prod (const w))
  have hL := unary_max.comp ((const 1).prod hmw)
  have hstride := unary_add.comp ((unary_mul.comp ((const 2).prod hL)).prod (const 1))
  have hN : ComputableInPolyTime
      (fun p : List (Bool × ℕ) × CNF ℕ => (qbfExpandedGame w p.1 p.2).numVerts)
      encIn encUnary :=
    unary_add.comp ((unary_add.comp ((unary_mul.comp (hk.prod hstride)).prod (const 1))).prod hmw)
  refine computableInPolyTime_toGame hN (const 0) hm ?_ ?_ ?_
  · -- `adjBits`
    have hN2 := unary_mul.comp (hN.prod hN)
    have hadj_flat : ComputableInPolyTime
        (fun p : List (Bool × ℕ) × CNF ℕ =>
          (List.range
            ((qbfExpandedGame w p.1 p.2).numVerts * (qbfExpandedGame w p.1 p.2).numVerts)).map
            fun idx => diamondChainAdj p.1.length (max 1 (p.2.length * w))
              (idx / (qbfExpandedGame w p.1 p.2).numVerts)
              (idx % (qbfExpandedGame w p.1 p.2).numVerts))
        encIn encBits := by
      refine mapToBitsWithInput (range.comp hN2) ?_
      let encR := encPair encIn encUnary
      have h1 := fst encIn encUnary
      have hidx := snd encIn encUnary
      have hNr := hN.comp h1
      exact computableInPolyTime_diamondChainAdj.comp
        ((((hk.comp h1).prod (hL.comp h1)).prod (unary_div.comp (hidx.prod hNr))).prod
          (unary_mod.comp (hidx.prod hNr)))
    refine hadj_flat.of_enc_eq fun p => congrArg encBits ?_
    set G := qbfExpandedGame w p.1 p.2
    have hlen1 : G.adjBits.length = G.numVerts * G.numVerts := G.length_adjBits
    refine List.ext_getElem (by simp [hlen1]) fun idx h1 h2 => ?_
    simp only [List.length_map, List.length_range] at h2
    have hNpos : 0 < G.numVerts := G.numVerts_pos
    have hu : idx / G.numVerts < G.numVerts :=
      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq h2 (Nat.mul_comm _ _))
    have hv : idx % G.numVerts < G.numVerts := Nat.mod_lt _ hNpos
    have hget_adj := G.getD_adjBits ⟨idx / G.numVerts, hu⟩ ⟨idx % G.numVerts, hv⟩
    have hdm : idx / G.numVerts * G.numVerts + idx % G.numVerts = idx := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod idx G.numVerts
    rw [hdm, List.getD_eq_getElem _ _ h1] at hget_adj
    simp only [List.getElem_map, List.getElem_range]
    exact hget_adj
  · -- `isEveBits`
    have heve_flat : ComputableInPolyTime
        (fun p : List (Bool × ℕ) × CNF ℕ =>
          (List.range (qbfExpandedGame w p.1 p.2).numVerts).map fun u =>
            let L := max 1 (p.2.length * w)
            if u < p.1.length * (2 * L + 1) && (u % (2 * L + 1) == 0) then
              (p.1.getD (u / (2 * L + 1)) (true, 0)).1
            else true)
        encIn encBits := by
      refine mapToBitsWithInput (range.comp hN) ?_
      let encR := encPair encIn encUnary
      have h1 := fst encIn encUnary
      have hu := snd encIn encUnary
      have hSr := hstride.comp h1
      have hcond := bool_and.comp
        ((unary_lt' hu (unary_mul.comp ((hk.comp h1).prod hSr))).prod
          (unary_beq (unary_mod.comp (hu.prod hSr)) (const 0)))
      have hbit := (fst encBool encNat).comp
        (listGetDWithInput (hqs.comp h1) (unary_div.comp (hu.prod hSr)) (true, 0))
      exact ite hcond hbit (const true)
    refine heve_flat.of_enc_eq fun p => congrArg encBits ?_
    set G := qbfExpandedGame w p.1 p.2
    refine List.ext_getElem (by simp [G.length_isEveBits]) fun u hu1 hu2 => ?_
    simp only [List.length_map, List.length_range] at hu2
    have hget := G.getD_isEveBits ⟨u, hu2⟩
    rw [List.getD_eq_getElem _ _ hu1] at hget
    rw [hget]
    simp only [List.getElem_map, List.getElem_range]
    dsimp only [G]
    rw [qbfExpandedGame_isEve]
    dsimp only
    by_cases h1 : u < p.1.length * (2 * max 1 (p.2.length * w) + 1)
    · by_cases h2 : u % (2 * max 1 (p.2.length * w) + 1) = 0
      · simp [h1, h2]
      · simp [h1, h2]
    · simp [h1]
  · -- `targetBits`
    have hmN := unary_mul.comp (hm.prod hN)
    have htgt_flat : ComputableInPolyTime
        (fun p : List (Bool × ℕ) × CNF ℕ =>
          (List.range (p.2.length * (qbfExpandedGame w p.1 p.2).numVerts)).map fun idx =>
            let j := idx / (qbfExpandedGame w p.1 p.2).numVerts
            let v := idx % (qbfExpandedGame w p.1 p.2).numVerts
            (List.range w).any fun pos => qbfSlotVert w p.1 p.2 j pos == v)
        encIn encBits := by
      refine mapToBitsWithInput (range.comp hmN) ?_
      let encR := encPair encIn encUnary
      have h1 := fst encIn encUnary
      have hidx := snd encIn encUnary
      have hNr := hN.comp h1
      refine anyWithInput (encA := encUnary) (const (List.range w)) ?_
      let encS := encPair encR encUnary
      have hs1 := fst encR encUnary
      have hpos := snd encR encUnary
      have hpin := h1.comp hs1
      have hidxS := hidx.comp hs1
      have hNS := hNr.comp hs1
      have hjS := unary_div.comp (hidxS.prod hNS)
      have hvS := unary_mod.comp (hidxS.prod hNS)
      exact unary_beq (computableInPolyTime_qbfSlotVert w |>.comp ((hpin.prod hjS).prod hpos)) hvS
    refine htgt_flat.of_enc_eq fun p => congrArg encBits ?_
    set G := qbfExpandedGame w p.1 p.2
    have hlen1 : G.targetBits.length = p.2.length * G.numVerts := G.length_targetBits
    refine List.ext_getElem (by simp [hlen1]) fun idx h1 h2 => ?_
    simp only [List.length_map, List.length_range] at h2
    have hNpos : 0 < G.numVerts := G.numVerts_pos
    have hj : idx / G.numVerts < G.numTargets :=
      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq h2 (Nat.mul_comm _ _))
    have hv : idx % G.numVerts < G.numVerts := Nat.mod_lt _ hNpos
    have hget := G.getD_targetBits ⟨idx / G.numVerts, hj⟩ ⟨idx % G.numVerts, hv⟩
    have hdm : idx / G.numVerts * G.numVerts + idx % G.numVerts = idx := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod idx G.numVerts
    rw [hdm, List.getD_eq_getElem _ _ h1] at hget
    rw [hget]
    simp only [List.getElem_map, List.getElem_range]
    dsimp only [G]
    rw [qbfExpandedGame_targets]
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    simp only [List.mem_range, beq_iff_eq, decide_eq_true_eq]
    exact exists_congr fun _ => and_congr_right fun _ => eq_comm

/-! ### QBF Semantic Preservation under Tseitin 3-CNF and MAX-2-QSAT -/

/-- Updating a list of variables `l` with `l.map f` assigns `f v` on `v ∈ l` and leaves `σ₀`
unchanged outside `l`. -/
theorem updates_map (σ₀ f : ℕ → Bool) (l : List ℕ) (v : ℕ) :
    QBF.updates σ₀ l (l.map f) v = if v ∈ l then f v else σ₀ v := by
  induction l generalizing σ₀ with
  | nil => simp [QBF.updates]
  | cons a l ih =>
    simp only [List.map_cons, QBF.updates, ih, List.mem_cons]
    by_cases hvl : v ∈ l
    · simp [hvl]
    · by_cases hva : v = a
      · subst hva; simp [hvl, Function.update_self]
      · simp [hvl, hva, Function.update_of_ne]

/-- Existential block over a list of variables `aux` is equivalent to choosing an assignment
agreeing with `σ` outside `aux`. -/
theorem qbfGameEval_exists_vars (aux : List ℕ) (σ : ℕ → Bool) (P : (ℕ → Bool) → Prop) :
    QBFGameEval (aux.map (true, ·)) σ P ↔
      ∃ τ : ℕ → Bool, (∀ v ∉ aux, τ v = σ v) ∧ P τ := by
  rw [qbfGameEval_exists_list]
  constructor
  · rintro ⟨bs, hlen, hP⟩
    refine ⟨QBF.updates σ aux bs, fun v hv => QBF.updates_of_notMem hv bs, hP⟩
  · rintro ⟨τ, hagree, hP⟩
    refine ⟨aux.map τ, by simp, ?_⟩
    have heq : QBF.updates σ aux (aux.map τ) = τ := by
      funext v
      rw [updates_map]
      by_cases hv : v ∈ aux
      · simp [hv]
      · simp [hv, hagree v hv]
    rwa [heq]

/-- Doubling every variable index in a quantifier prefix preserves `QBFGameEval`. -/
theorem qbfGameEval_map_two (qs : List (Bool × ℕ)) (σ₀ : ℕ → Bool) (P : (ℕ → Bool) → Prop) :
    QBFGameEval (qs.map fun q => (q.1, 2 * q.2)) σ₀ (fun σ => P (fun v => σ (2 * v))) ↔
      QBFGameEval qs (fun v => σ₀ (2 * v)) P := by
  induction qs generalizing σ₀ with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨b₀, v₀⟩ := q
    have hupd : ∀ (b : Bool), (fun v => Function.update σ₀ (2 * v₀) b (2 * v)) =
        Function.update (fun v => σ₀ (2 * v)) v₀ b := fun b => by
      funext v
      by_cases h : v = v₀
      · subst h; simp [Function.update_self]
      · have h2 : 2 * v ≠ 2 * v₀ := by omega
        simp [Function.update_of_ne h, Function.update_of_ne h2]
    cases b₀
    · simp only [List.map_cons, qbfGameEval_cons_false]
      exact forall_congr' fun b => by rw [← hupd b]; exact ih (Function.update σ₀ (2 * v₀) b)
    · simp only [List.map_cons, qbfGameEval_cons_true]
      exact exists_congr fun b => by rw [← hupd b]; exact ih (Function.update σ₀ (2 * v₀) b)

/-- Helper: splitting a nonempty clause produces only nonempty clauses. -/
private theorem split3_ne_nil {V : Type*} (fresh : ℕ → V) (j : ℕ) {c : Clause V} (hc : c ≠ []) :
    ∀ d ∈ Clause.split3 fresh j c, d ≠ [] := by
  have haux : ∀ (j : ℕ) (carry : Literal V) (rest : Clause V) (d : Clause V),
      d ∈ Clause.splitAux fresh j carry rest → d ≠ [] := by
    intro j carry rest
    fun_induction Clause.splitAux fresh j carry rest with
    | case1 j carry b c d' rest ih =>
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · simp
      · exact ih d hd
    | case2 j carry rest _ =>
      intro d hd
      obtain rfl := List.mem_singleton.mp hd
      simp
  cases c with
  | nil => exact absurd rfl hc
  | cons carry rest => exact haux j carry rest

/-- Every clause of `toExactThreeSAT (toThreeSAT φ)` has exact length `3` when `φ` has no empty
clause. -/
theorem length_eq_three_of_mem_toExactThreeSAT_toThreeSAT {φ : CNF ℕ}
    (hne : ∀ c ∈ φ, c ≠ []) :
    ∀ c ∈ toExactThreeSAT (toThreeSAT φ), c.length = 3 := by
  intro c hc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
  have hd3 : d.length ≤ 3 := by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
    simpa using CNF.length_le_three_of_mem_to3CNF he
  have hdne : d ≠ [] := by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
    obtain ⟨⟨orig, idx⟩, hmem, he'⟩ := List.mem_flatMap.mp he
    have horig : orig ∈ φ := List.fst_mem_of_mem_zipIdx hmem
    have hre : orig.relabel (Sum.inl (β := ℕ × ℕ)) ≠ [] := by
      simpa [Clause.relabel] using hne orig horig
    have hene : e ≠ [] := split3_ne_nil _ 0 hre e he'
    simpa [Clause.relabel] using hene
  exact ExactThreeSAT.length_padClause hdne hd3

/-- Variables of `toExactThreeSAT (toThreeSAT φ)` are either odd or `2 * v` with `v ∈ φ.vars`. -/
private theorem vars_toExactThreeSAT_toThreeSAT {φ : CNF ℕ} {u : ℕ}
    (hu : u ∈ (toExactThreeSAT (toThreeSAT φ)).vars) :
    u % 2 = 1 ∨ ∃ v ∈ φ.vars, u = 2 * v := by
  simp only [CNF.vars, toExactThreeSAT, toThreeSAT, List.mem_map, List.mem_flatten] at hu
  obtain ⟨l, ⟨c, ⟨d, hd, rfl⟩, hl⟩, rfl⟩ := hu
  have hld : l ∈ d := by
    rcases d with _ | ⟨a, _ | ⟨b, _ | ⟨e, t⟩⟩⟩
    · simp [ExactThreeSAT.padClause] at hl
    · simp only [ExactThreeSAT.padClause, List.length_singleton, ↓reduceIte, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl <;> simp
    · simp only [ExactThreeSAT.padClause, List.length_cons, List.length_nil, Nat.reduceAdd,
        show (2 : ℕ) ≠ 1 by omega, ↓reduceIte, List.headD_cons, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl <;> simp
    · simpa [ExactThreeSAT.padClause] using hl
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
  obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hld
  cases hv : l'.1 with
  | inr p =>
    left; simp [hv, splitVarToNat]
  | inl v =>
    right
    refine ⟨v, ?_, by simp [hv, splitVarToNat]⟩
    obtain ⟨⟨orig, idx⟩, horig_zip, he'⟩ := List.mem_flatMap.mp he
    have horig : orig ∈ φ := List.fst_mem_of_mem_zipIdx horig_zip
    -- `Sum.inl v` occurs in `Clause.split3` only if `v` occurs in `orig`
    have haux : ∀ (fresh : ℕ → ℕ ⊕ (ℕ × ℕ)) (hfr : ∀ k, ∀ w, fresh k ≠ Sum.inl w)
        (j : ℕ) (carry : Literal (ℕ ⊕ (ℕ × ℕ))) (rest : Clause (ℕ ⊕ (ℕ × ℕ)))
        (d : Clause (ℕ ⊕ (ℕ × ℕ))) (hd : d ∈ Clause.splitAux fresh j carry rest)
        (lit : Literal (ℕ ⊕ (ℕ × ℕ))) (hlit : lit ∈ d) (w : ℕ),
        lit.1 = Sum.inl w → ∃ lit' ∈ carry :: rest, lit'.1 = Sum.inl w := by
      intro fresh hfr j carry rest
      fun_induction Clause.splitAux fresh j carry rest with
      | case1 j carry b c d' rest ih =>
        intro d hd lit hlit w hw
        rcases List.mem_cons.mp hd with rfl | hd
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
          rcases hlit with rfl | rfl | rfl
          · exact ⟨lit, by simp, hw⟩
          · exact ⟨lit, by simp, hw⟩
          · exact absurd hw (hfr j w)
        · obtain ⟨lit', hmem', hw'⟩ := ih d hd lit hlit w hw
          rcases List.mem_cons.mp hmem' with rfl | hmem'
          · exact absurd hw' (hfr j w)
          · exact ⟨lit', by simp [hmem'], hw'⟩
      | case2 j carry rest _ =>
        intro d hd lit hlit w hw
        obtain rfl := List.mem_singleton.mp hd
        exact ⟨lit, hlit, hw⟩
    cases hrel : orig.relabel (Sum.inl (β := ℕ × ℕ)) with
    | nil =>
      rw [hrel, Clause.split3] at he'
      obtain rfl := List.mem_singleton.mp he'
      simp at hl'
    | cons carry rest =>
      rw [hrel, Clause.split3] at he'
      obtain ⟨lit', hlit'_mem, hlit'_eq⟩ :=
        haux _ (fun k w => Sum.inr_ne_inl) 0 carry rest e he' l' hl' v hv
      rw [← hrel] at hlit'_mem
      obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hlit'_mem
      have hl₀v : l₀.1 = v := Sum.inl.inj hlit'_eq
      exact List.mem_map.mpr ⟨l₀, List.mem_flatten.mpr ⟨orig, horig, hl₀⟩, hl₀v⟩

/-- Tseitin 3-CNF transformation on a `PrenexCNF` instance `x`: doubled prefix followed by
existential quantifiers on all odd auxiliary variables. -/
@[expose]
def prenexTo3QBF (x : PrenexCNF) : List (Bool × ℕ) × CNF ℕ :=
  let φ₃ := toExactThreeSAT (toThreeSAT x.matrix)
  let qsBase := x.rounds.flatMap fun p => [(true, 2 * p.1), (false, 2 * p.2)]
  let aux := φ₃.vars.filter fun v => decide (v % 2 = 1)
  (qsBase ++ aux.map (true, ·), φ₃)

/-- `prenexTo3QBF` preserves QBF truth on closed formulas without empty clauses. -/
theorem qbfGameEval_prenexTo3QBF_iff (x : PrenexCNF)
    (hclosed : ∀ c ∈ x.matrix, ∀ l ∈ c, l.1 ∈ QBF.roundVars x.rounds)
    (hne : ∀ c ∈ x.matrix, c ≠ []) :
    let p := prenexTo3QBF x
    (∀ c ∈ p.2, c.length = 3) ∧
    (∀ c ∈ p.2, ∀ l ∈ c, l.1 ∈ p.1.map Prod.snd) ∧
    (QBFGameEval p.1 (fun _ => false) (fun σ => CNF.eval σ p.2 = true) ↔ x ∈ TQBFCNF) := by
  dsimp only [prenexTo3QBF]
  set φ₃ := toExactThreeSAT (toThreeSAT x.matrix)
  set qsBase := x.rounds.flatMap fun p => [(true, 2 * p.1), (false, 2 * p.2)]
  set aux := φ₃.vars.filter fun v => decide (v % 2 = 1)
  refine ⟨length_eq_three_of_mem_toExactThreeSAT_toThreeSAT hne, ?_, ?_⟩
  · intro c hc l hl
    have hl_var : l.1 ∈ φ₃.vars :=
      List.mem_map.mpr ⟨l, List.mem_flatten.mpr ⟨c, hc, hl⟩, rfl⟩
    rcases vars_toExactThreeSAT_toThreeSAT hl_var with hodd | ⟨v, hv, heq⟩
    · apply List.mem_map.mpr
      refine ⟨(true, l.1), List.mem_append_right _ (List.mem_map.mpr ⟨l.1, ?_, rfl⟩), rfl⟩
      exact List.mem_filter.mpr ⟨hl_var, decide_eq_true hodd⟩
    · simp only [CNF.vars, List.mem_map, List.mem_flatten] at hv
      obtain ⟨l₀, ⟨c₀, hc₀, hl₀⟩, rfl⟩ := hv
      have hrv := hclosed c₀ hc₀ l₀ hl₀
      simp only [QBF.roundVars, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hrv
      obtain ⟨pr, hpr, hrv | hrv⟩ := hrv
      · refine List.mem_map.mpr ⟨(true, l.1), List.mem_append_left _ ?_, rfl⟩
        simp only [qsBase, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
        exact ⟨pr, hpr, Or.inl (by simp [heq, hrv])⟩
      · refine List.mem_map.mpr ⟨(false, l.1), List.mem_append_left _ ?_, rfl⟩
        simp only [qsBase, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
        exact ⟨pr, hpr, Or.inr (by simp [heq, hrv])⟩
  · have hcl : (QBF.rounds x.rounds (QBF.ofCNF x.matrix)).Closed :=
      (QBF.closed_rounds_ofCNF_iff x.rounds x.matrix).mpr hclosed
    rw [mem_TQBFCNF, mem_TQBF_iff_of_closed hcl (fun _ => false), ← qbfGameEval_rounds_iff]
    have hqsBase : qsBase =
        (x.rounds.flatMap fun p => [(true, p.1), (false, p.2)]).map fun q => (q.1, 2 * q.2) := by
      simp [qsBase, List.map_flatMap]
    rw [qbfGameEval_append, hqsBase]
    have hinner : ∀ σ : ℕ → Bool,
        QBFGameEval (aux.map (true, ·)) σ (fun τ => CNF.eval τ φ₃ = true) ↔
          CNF.eval (fun v => σ (2 * v)) x.matrix = true := fun σ => by
      rw [qbfGameEval_exists_vars]
      have hpad : ∀ τ : ℕ → Bool, CNF.eval τ φ₃ = CNF.eval τ (toThreeSAT x.matrix) := fun τ => by
        simp [φ₃, toExactThreeSAT, CNF.eval, List.all_map, Function.comp_def,
          ExactThreeSAT.eval_padClause]
      constructor
      · rintro ⟨τ, hagree, hτ⟩
        rw [hpad, toThreeSAT, CNF.eval_relabel] at hτ
        have h1 := CNF.eval_comp_inl_of_eval_to3CNF hτ
        have h2 : (τ ∘ splitVarToNat) ∘ Sum.inl = fun v => σ (2 * v) := by
          funext v
          have heven : 2 * v ∉ aux := by
            simp only [aux, List.mem_filter, decide_eq_true_eq]
            omega
          exact hagree (2 * v) heven
        rwa [h2] at h1
      · intro hσ
        let τ₀ := x.matrix.to3CNFAssignment (fun v => σ (2 * v))
        let τ : ℕ → Bool := fun u =>
          if u ∈ aux then τ₀ (Sum.inr (Nat.unpair (u / 2))) else σ u
        refine ⟨τ, fun v hv => by simp [τ, hv], ?_⟩
        rw [hpad, toThreeSAT, CNF.eval_relabel]
        have hagree3 : ∀ c ∈ x.matrix.to3CNF, ∀ l ∈ c,
            (τ ∘ splitVarToNat) l.1 = τ₀ l.1 := fun c hc l hl => by
          cases hv : l.1 with
          | inl v =>
            have heven : 2 * v ∉ aux := by
              simp only [aux, List.mem_filter, decide_eq_true_eq]
              omega
            simp [Function.comp_apply, splitVarToNat, τ, τ₀, heven]
          | inr p =>
            have hodd : (2 * Nat.pair p.1 p.2 + 1) % 2 = 1 := by omega
            have hmem3 : 2 * Nat.pair p.1 p.2 + 1 ∈ φ₃.vars := by
              have hc_mem : Clause.relabel splitVarToNat c ∈ toThreeSAT x.matrix :=
                List.mem_map.mpr ⟨c, hc, rfl⟩
              have hc_pad : ExactThreeSAT.padClause (Clause.relabel splitVarToNat c) ∈ φ₃ :=
                List.mem_map.mpr ⟨_, hc_mem, rfl⟩
              have hl_rel : (2 * Nat.pair p.1 p.2 + 1, l.2) ∈ Clause.relabel splitVarToNat c :=
                List.mem_map.mpr ⟨l, hl, Prod.ext (by simp [hv, splitVarToNat]) rfl⟩
              have hl_pad : (2 * Nat.pair p.1 p.2 + 1, l.2) ∈
                  ExactThreeSAT.padClause (Clause.relabel splitVarToNat c) := by
                rcases hcr : Clause.relabel splitVarToNat c with _ | ⟨a, _ | ⟨b, _ | ⟨e, t⟩⟩⟩ <;>
                  rw [hcr] at hl_rel <;> simp [ExactThreeSAT.padClause] at hl_rel ⊢ <;> tauto
              exact List.mem_map.mpr
                ⟨(2 * Nat.pair p.1 p.2 + 1, l.2), List.mem_flatten.mpr ⟨_, hc_pad, hl_pad⟩, rfl⟩
            have hin_aux : 2 * Nat.pair p.1 p.2 + 1 ∈ aux :=
              List.mem_filter.mpr ⟨hmem3, decide_eq_true hodd⟩
            have hdiv : (2 * Nat.pair p.1 p.2 + 1) / 2 = Nat.pair p.1 p.2 := by omega
            simp [Function.comp_apply, splitVarToNat, τ, hin_aux, hdiv]
        have heq_eval : CNF.eval (τ ∘ splitVarToNat) x.matrix.to3CNF =
            CNF.eval τ₀ x.matrix.to3CNF := by
          rw [Bool.eq_iff_iff, CNF.eval_eq_true_iff, CNF.eval_eq_true_iff]
          refine forall₂_congr fun c hc => ?_
          rw [Clause.eval_eq_true_iff, Clause.eval_eq_true_iff]
          exact exists_congr fun l => and_congr_right fun hl => by rw [hagree3 c hc l hl]
        rw [heq_eval]
        exact CNF.eval_to3CNF_to3CNFAssignment hσ
    rw [qbfGameEval_congr hinner,
      qbfGameEval_map_two (P := fun σ => CNF.eval σ x.matrix = true)]
    exact qbfGameEval_congr fun _ => by simp [QBF.eval_ofCNF]

/-- MAX-2-QSAT transformation from an exact 3-CNF QBF `(qs₃, φ₃)` via Garey–Johnson–Stockmeyer
gadgets (`toMaxTwoSAT`). -/
@[expose]
def threeQBFToMax2QBF (qs₃ : List (Bool × ℕ)) (φ₃ : CNF ℕ) : List (Bool × ℕ) × CNF ℕ :=
  ((qs₃.map fun q => (q.1, 2 * q.2)) ++ (List.range φ₃.length).map fun i => (true, 2 * i + 1),
    (toMaxTwoSAT φ₃).formula)

/-- `threeQBFToMax2QBF` preserves exact QBF value at threshold `7 * φ₃.length`, with all clauses
of width at most `2` and all variables bound. -/
theorem qbfGameEval_threeQBFToMax2QBF_iff (qs₃ : List (Bool × ℕ)) (φ₃ : CNF ℕ)
    (h3 : ∀ c ∈ φ₃, c.length = 3)
    (hclosed : ∀ c ∈ φ₃, ∀ l ∈ c, l.1 ∈ qs₃.map Prod.snd) :
    let p := threeQBFToMax2QBF qs₃ φ₃
    (∀ c ∈ p.2, c.length ≤ 2) ∧
    (∀ c ∈ p.2, ∀ l ∈ c, l.1 ∈ p.1.map Prod.snd) ∧
    (QBFGameEval p.1 (fun _ => false) (fun σ => 7 * φ₃.length ≤ p.2.countP (Clause.eval σ)) ↔
      QBFGameEval qs₃ (fun _ => false) (fun σ => CNF.eval σ φ₃ = true)) := by
  have hall3 : (φ₃.all fun c => c.length == 3) = true := by
    simpa [List.all_eq_true, beq_iff_eq] using h3
  dsimp only [threeQBFToMax2QBF]
  have hform : (toMaxTwoSAT φ₃).formula =
    φ₃.zipIdx.flatMap fun c => MaxTwoSAT.clauseGadget c.1 c.2 := by
    simp [toMaxTwoSAT, hall3]
  rw [hform]
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨⟨d, idx⟩, hmem, hc'⟩ := List.mem_flatMap.mp hc
    simp only [MaxTwoSAT.clauseGadget, MaxTwoSAT.gadget, List.mem_cons, List.not_mem_nil,
      or_false] at hc'
    rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro c hc l hl
    obtain ⟨⟨d, idx⟩, hmem, hc'⟩ := List.mem_flatMap.mp hc
    have hd_mem : d ∈ φ₃ := List.fst_mem_of_mem_zipIdx hmem
    have hidx_lt : idx < φ₃.length :=
      (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hmem)).1
    obtain ⟨a, b, e, rfl⟩ := List.length_eq_three.mp (h3 d hd_mem)
    have hin_even : ∀ lit ∈ [a, b, e], 2 * lit.1 ∈
        ((qs₃.map fun q : Bool × ℕ => (q.1, 2 * q.2)) ++
          (List.range φ₃.length).map fun i => (true, 2 * i + 1)).map Prod.snd := fun lit hlit => by
      have hlit_v := hclosed [a, b, e] hd_mem lit hlit
      obtain ⟨q, hq, hqv⟩ := List.mem_map.mp hlit_v
      exact List.mem_map.mpr
        ⟨(q.1, 2 * q.2), List.mem_append_left _ (List.mem_map.mpr ⟨q, hq, rfl⟩), by simp [hqv]⟩
    have hin_odd : 2 * idx + 1 ∈
        ((qs₃.map fun q : Bool × ℕ => (q.1, 2 * q.2)) ++
          (List.range φ₃.length).map fun i => (true, 2 * i + 1)).map Prod.snd :=
      List.mem_map.mpr ⟨(true, 2 * idx + 1),
        List.mem_append_right _ (List.mem_map.mpr ⟨idx, List.mem_range.mpr hidx_lt, rfl⟩), rfl⟩
    simp only [MaxTwoSAT.clauseGadget, MaxTwoSAT.gadget, MaxTwoSAT.doubleLiteral, List.headD_cons,
      List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; subst hl
      exact hin_even a (by simp)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; subst hl
      exact hin_even b (by simp)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; subst hl
      exact hin_even e (by simp)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; subst hl
      exact hin_odd
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Std.Sat.Literal.negate] at hl
      rcases hl with rfl | rfl
      · exact hin_even a (by simp)
      · exact hin_even b (by simp)
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Std.Sat.Literal.negate] at hl
      rcases hl with rfl | rfl
      · exact hin_even a (by simp)
      · exact hin_even e (by simp)
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Std.Sat.Literal.negate] at hl
      rcases hl with rfl | rfl
      · exact hin_even b (by simp)
      · exact hin_even e (by simp)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact hin_even a (by simp)
      · exact hin_odd
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact hin_even b (by simp)
      · exact hin_odd
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact hin_even e (by simp)
      · exact hin_odd
  · rw [qbfGameEval_append]
    have hinner : ∀ σ : ℕ → Bool,
        QBFGameEval ((List.range φ₃.length).map fun i => (true, 2 * i + 1)) σ
          (fun τ => 7 * φ₃.length ≤
            (φ₃.zipIdx.flatMap fun c => MaxTwoSAT.clauseGadget c.1 c.2).countP (Clause.eval τ)) ↔
          CNF.eval (fun v => σ (2 * v)) φ₃ = true := fun σ => by
      have hmap : ((List.range φ₃.length).map fun i => (true, 2 * i + 1)) =
          ((List.range φ₃.length).map fun i => 2 * i + 1).map (true, ·) := by
        simp [List.map_map, Function.comp_def]
      rw [hmap, qbfGameEval_exists_vars]
      set odds := (List.range φ₃.length).map fun i => 2 * i + 1
      have hsum : ∀ τ : ℕ → Bool,
          (φ₃.zipIdx.flatMap fun c => MaxTwoSAT.clauseGadget c.1 c.2).countP (Clause.eval τ) =
            (φ₃.zipIdx.map fun c => (MaxTwoSAT.clauseGadget c.1 c.2).countP (Clause.eval τ)).sum :=
        fun τ => List.countP_flatMap ..
      constructor
      · rintro ⟨τ, hagree, hge⟩
        rw [hsum] at hge
        refine (CNF.eval_eq_true_iff _ _).mpr fun c hc => ?_
        by_contra hfalse
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
        obtain ⟨a, b, e, hce⟩ := List.length_eq_three.mp (h3 _ hc)
        have hmem_zip : (φ₃[i]'hi, i) ∈ φ₃.zipIdx :=
          List.mem_zipIdx_iff_getElem?.mpr (by simp [hi])
        have hτ_even : ∀ v, τ (2 * v) = σ (2 * v) := fun v => by
          apply hagree (2 * v)
          simp only [odds, List.mem_map, List.mem_range]
          rintro ⟨j, -, hj⟩; omega
        have hgi : (MaxTwoSAT.clauseGadget (φ₃[i]'hi) i).countP (Clause.eval τ) ≤ 6 := by
          rw [hce]
          have hsc : (MaxTwoSAT.clauseGadget [a, b, e] i).countP (Clause.eval τ) =
              MaxTwoSAT.gadgetScore (Literal.eval (fun v => σ (2 * v)) a)
                (Literal.eval (fun v => σ (2 * v)) b)
                (Literal.eval (fun v => σ (2 * v)) e) (τ (2 * i + 1)) := by
            have h1 := MaxTwoSAT.countP_gadget τ (MaxTwoSAT.doubleLiteral a)
              (MaxTwoSAT.doubleLiteral b) (MaxTwoSAT.doubleLiteral e) (2 * i + 1)
            simpa [MaxTwoSAT.clauseGadget, MaxTwoSAT.doubleLiteral, Literal.eval, hτ_even] using h1
          rw [hsc]
          rw [hce] at hfalse
          simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Bool.or_eq_true,
            not_or, Bool.not_eq_true] at hfalse
          rcases hfalse with ⟨ha, hb, he⟩
          rw [ha, hb, he]
          exact MaxTwoSAT.gadgetScore_false_le _
        have hle7 : ∀ x ∈ φ₃.zipIdx,
            (MaxTwoSAT.clauseGadget x.1 x.2).countP (Clause.eval τ) ≤ 7 := fun x hx => by
          obtain ⟨a', b', e', hxe⟩ :=
            List.length_eq_three.mp (h3 x.1 (List.fst_mem_of_mem_zipIdx hx))
          rw [hxe]
          have h1 := MaxTwoSAT.countP_gadget τ (MaxTwoSAT.doubleLiteral a')
            (MaxTwoSAT.doubleLiteral b') (MaxTwoSAT.doubleLiteral e') (2 * x.2 + 1)
          simpa [MaxTwoSAT.clauseGadget] using h1 ▸ MaxTwoSAT.gadgetScore_le _ _ _ _
        -- Split the sum at index `i` of `φ₃.zipIdx`
        have hlt_sum : (φ₃.zipIdx.map fun x =>
            (MaxTwoSAT.clauseGadget x.1 x.2).countP (Clause.eval τ)).sum < 7 * φ₃.length := by
          have hlen_zip : φ₃.zipIdx.length = φ₃.length := List.length_zipIdx
          have hsum_bound : ∀ (l : List (Clause ℕ × ℕ)) (f : Clause ℕ × ℕ → ℕ),
              (∀ x ∈ l, f x ≤ 7) → (∃ x ∈ l, f x ≤ 6) → (l.map f).sum < 7 * l.length := by
            intro l f h7 hex
            induction l with
            | nil => obtain ⟨_, h, _⟩ := hex; cases h
            | cons y ys ih =>
              simp only [List.map_cons, List.sum_cons, List.length_cons]
              obtain ⟨x, hx, hx6⟩ := hex
              rcases List.mem_cons.mp hx with rfl | hx'
              · have hrest : (ys.map f).sum ≤ 7 * ys.length := by
                  have h1 : ∀ z ∈ ys.map f, z ≤ 7 := fun z hz => by
                    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
                    exact h7 w (List.mem_cons_of_mem _ hw)
                  calc (ys.map f).sum ≤ (ys.map f).length * 7 := List.sum_le_length_nsmul _ 7 h1
                    _ = 7 * ys.length := by simp [Nat.mul_comm]
                omega
              · have h1 := h7 y (List.mem_cons_self ..)
                have h2 := ih (fun z hz => h7 z (List.mem_cons_of_mem _ hz)) ⟨x, hx', hx6⟩
                omega
          rw [← hlen_zip]
          exact hsum_bound φ₃.zipIdx _ hle7 ⟨(φ₃[i]'hi, i), hmem_zip, hgi⟩
        omega
      · intro hsat
        let σ' : ℕ → Bool := fun v => σ (2 * v)
        let τ : ℕ → Bool := fun u =>
          if h : u % 2 = 1 ∧ u / 2 < φ₃.length then
            let c := φ₃[u / 2]'h.2
            MaxTwoSAT.majority
              (Literal.eval σ' (c.headD (0, true)))
              (Literal.eval σ' (c.tail.headD (0, true)))
              (Literal.eval σ' (c.tail.tail.headD (0, true)))
          else σ u
        refine ⟨τ, fun v hv => ?_, ?_⟩
        · have hnot : ¬ (v % 2 = 1 ∧ v / 2 < φ₃.length) := by
            rintro ⟨hodd, hlt⟩
            apply hv
            exact List.mem_map.mpr ⟨v / 2, List.mem_range.mpr hlt, by omega⟩
          simp [τ, hnot]
        · rw [hsum]
          have heq7 : ∀ x ∈ φ₃.zipIdx,
              (MaxTwoSAT.clauseGadget x.1 x.2).countP (Clause.eval τ) = 7 := fun ⟨c, idx⟩ hx => by
            obtain ⟨hidx, hget⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hx)
            dsimp only at hidx hget
            have hc_mem : c ∈ φ₃ := hget ▸ List.getElem_mem hidx
            obtain ⟨a, b, e, rfl⟩ := List.length_eq_three.mp (h3 c hc_mem)
            have hτ_even : ∀ v, τ (2 * v) = σ' v := fun v => by simp [τ, σ']
            have hτ_odd : τ (2 * idx + 1) =
                MaxTwoSAT.majority (Literal.eval σ' a) (Literal.eval σ' b) (Literal.eval σ' e) := by
              have h1 : (2 * idx + 1) % 2 = 1 := by omega
              have h2 : (2 * idx + 1) / 2 = idx := by omega
              have h3' : (2 * idx + 1) / 2 < φ₃.length := by omega
              simp only [τ, h1, h3', and_self, ↓reduceDIte]
              have hc_eq : φ₃[(2 * idx + 1) / 2]'h3' = [a, b, e] := by
                have : (2 * idx + 1) / 2 = idx := h2
                simpa [this] using hget
              simp [hc_eq]
            have h1 := MaxTwoSAT.countP_gadget τ (MaxTwoSAT.doubleLiteral a)
              (MaxTwoSAT.doubleLiteral b) (MaxTwoSAT.doubleLiteral e) (2 * idx + 1)
            have h2 : (MaxTwoSAT.clauseGadget [a, b, e] idx).countP (Clause.eval τ) =
                MaxTwoSAT.gadgetScore (Literal.eval σ' a) (Literal.eval σ' b) (Literal.eval σ' e)
                  (τ (2 * idx + 1)) := by
              simpa [MaxTwoSAT.clauseGadget, MaxTwoSAT.doubleLiteral, Literal.eval,
                hτ_even] using h1
            rw [h2, hτ_odd]
            have hc_sat := (CNF.eval_eq_true_iff _ _).mp hsat [a, b, e] hc_mem
            simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false] at hc_sat
            exact MaxTwoSAT.gadgetScore_majority (by simpa [Bool.or_assoc] using hc_sat)
          have hmap7 : (φ₃.zipIdx.map fun x =>
              (MaxTwoSAT.clauseGadget x.1 x.2).countP (Clause.eval τ)) =
              List.replicate φ₃.length 7 := by
            refine List.ext_getElem (by simp) fun i hi _ => ?_
            simp only [List.length_map, List.length_zipIdx] at hi
            simp only [List.getElem_map, List.getElem_replicate]
            exact heq7 _ (List.getElem_mem (by simp [hi]))
          rw [hmap7, List.sum_replicate, smul_eq_mul, Nat.mul_comm]
    rw [qbfGameEval_congr hinner,
      qbfGameEval_map_two (P := fun σ => CNF.eval σ φ₃ = true)]

/-! ### Fixed NO-Instance Gadget & PSPACE-Hardness Theorems -/

/-- A fixed `(w + 1)`-vertex DAG with self-loops on every vertex, pathwidth `0 ≤ 2`, and a single
unreachable target set `{1, ..., w}` of exact cardinality `w`. -/
@[expose]
def noInstGenReach (w : ℕ) (hw : 0 < w) : GenReachGame where
  numVerts := w + 1
  adj u v := decide (u = v)
  deadlockFree u := ⟨u, by simp⟩
  start := ⟨0, by omega⟩
  isEve _ := true
  numTargets := 1
  targets _ v := decide (0 < v.val)

theorem noInstGenReach_isDAGWithSinkLoops (w : ℕ) (hw : 0 < w) :
    (noInstGenReach w hw).IsDAGWithSinkLoops := by
  refine ⟨⟨fun u => u.val, fun u v huv hne => ?_⟩, fun u v _ huv => ?_⟩
  · simp only [noInstGenReach, decide_eq_true_eq] at huv
    exact absurd huv hne
  · simp only [noInstGenReach, decide_eq_true_eq] at huv
    exact huv.symm

theorem noInstGenReach_pathwidth_le_two (w : ℕ) (hw : 0 < w) :
    (noInstGenReach w hw).simpleGraph.pathwidth ≤ 2 := by
  refine SimpleGraph.pathwidth_le_iff.mpr
    ⟨w + 1, fun u => ({u} : Set (Fin (w + 1))), ⟨⟨by omega, ?_, ?_, ?_⟩, ?_⟩⟩
  · exact Set.eq_univ_iff_forall.mpr fun v => Set.mem_iUnion.mpr ⟨v, Set.mem_singleton v⟩
  · intro u v huv
    rw [GenReachGame.simpleGraph_adj] at huv
    simp only [noInstGenReach, decide_eq_true_eq] at huv
    rcases huv with ⟨hne, h | h⟩
    · exact absurd h hne
    · exact absurd h.symm hne
  · intro i j k hij hjk v ⟨hvi, hvk⟩
    have h1 : i = v := hvi.symm
    have h2 : k = v := hvk.symm
    subst h1
    exact le_antisymm hij (hjk.trans h2.le)
  · intro b
    refine ⟨Set.finite_singleton b, ?_⟩
    change ({b} : Set (Fin (w + 1))).ncard ≤ 2 + 1
    rw [Set.ncard_singleton]
    omega

theorem noInstGenReach_allTargetsCard (w : ℕ) (hw : 0 < w) :
    (noInstGenReach w hw).AllTargetsCard w := by
  intro F hF
  obtain ⟨j, rfl⟩ := (noInstGenReach w hw).mem_targetFamily.mp hF
  have hbij : ((noInstGenReach w hw).targetSet j).card = (Finset.univ : Finset (Fin w)).card := by
    refine Finset.card_bij (fun v hv => ⟨v.val - 1, by
      have h1 := ((noInstGenReach w hw).mem_targetSet).mp hv
      have hlt : v.val < w + 1 := v.isLt
      simp only [noInstGenReach, decide_eq_true_eq] at h1
      omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun v₁ hv₁ v₂ hv₂ h => by
        have h1 := ((noInstGenReach w hw).mem_targetSet).mp hv₁
        have h2 := ((noInstGenReach w hw).mem_targetSet).mp hv₂
        simp only [noInstGenReach, decide_eq_true_eq] at h1 h2
        have hval := congrArg Fin.val h
        dsimp only at hval
        exact Fin.ext (by omega))
      (fun b _ => ⟨⟨b.val + 1, show b.val + 1 < w + 1 by omega⟩, by
        refine ((noInstGenReach w hw).mem_targetSet).mpr ?_
        simp [noInstGenReach], Fin.ext (by simp)⟩)
  simpa using hbij

theorem noInstGenReach_targetFamily_card (w : ℕ) (hw : 0 < w) :
    (noInstGenReach w hw).targetFamily.card = 1 := by
  let j0 : Fin (noInstGenReach w hw).numTargets := ⟨0, show 0 < 1 by omega⟩
  have h : (noInstGenReach w hw).targetFamily = {(noInstGenReach w hw).targetSet j0} := by
    ext F
    simp only [GenReachGame.mem_targetFamily, Finset.mem_singleton]
    constructor
    · rintro ⟨j, rfl⟩
      congr 1
      have hj : j.val < 1 := by simpa [noInstGenReach] using j.isLt
      exact Fin.ext (by dsimp [j0]; omega)
    · rintro rfl; exact ⟨j0, rfl⟩
  rw [h, Finset.card_singleton]

theorem noInstGenReach_not_evWinsMaxGenReach (w : ℕ) (hw : 0 < w) {k : ℕ} (hk : 1 ≤ k) :
    ¬ (noInstGenReach w hw).EvWinsMaxGenReach k := by
  rintro ⟨σ, hσ⟩
  let τ : (noInstGenReach w hw).AdamStrategy :=
    { move := fun _ u => u
      valid := fun _ u _ => by change decide (u = u) = true; simp }
  let v0 : Fin (noInstGenReach w hw).numVerts := ⟨0, show 0 < w + 1 by omega⟩
  have hstay : ∀ n, (noInstGenReach w hw).play σ τ (noInstGenReach w hw).start n = v0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have hadj := (noInstGenReach w hw).play_adj σ τ (noInstGenReach w hw).start n
      rw [ih] at hadj
      simp only [noInstGenReach, decide_eq_true_eq] at hadj
      exact hadj.symm
  have hempty : (noInstGenReach w hw).visitedTargets
      ((noInstGenReach w hw).play σ τ (noInstGenReach w hw).start) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro F hF
    obtain ⟨hFm, ⟨n, hn⟩⟩ := ((noInstGenReach w hw).mem_visitedTargets).mp hF
    obtain ⟨j, rfl⟩ := ((noInstGenReach w hw).mem_targetFamily).mp hFm
    rw [hstay n] at hn
    have := ((noInstGenReach w hw).mem_targetSet).mp hn
    simp [noInstGenReach, v0] at this
  have hcard := hσ τ
  rw [hempty, Finset.card_empty] at hcard
  omega

theorem noInstGenReach_not_evWinsGenReach (w : ℕ) (hw : 0 < w) :
    ¬ (noInstGenReach w hw).EvWinsGenReach := by
  intro h
  apply noInstGenReach_not_evWinsMaxGenReach w hw (k := 1) le_rfl
  obtain ⟨σ, hσ⟩ := h
  refine ⟨σ, fun τ => ?_⟩
  have hfull : (noInstGenReach w hw).visitedTargets
      ((noInstGenReach w hw).play σ τ (noInstGenReach w hw).start) =
      (noInstGenReach w hw).targetFamily := by
    ext F
    simp only [GenReachGame.mem_visitedTargets, and_iff_left_iff_imp]
    exact hσ τ F
  rw [hfull, noInstGenReach_targetFamily_card]

/-- Executable guard checking that a `PrenexCNF` instance is closed and has no empty clause. -/
@[expose]
def isValidPrenexCNF (x : PrenexCNF) : Bool :=
  let rv := QBF.roundVars x.rounds
  x.matrix.all fun c => !c.isEmpty && c.all fun l => decide (l.1 ∈ rv)

theorem isValidPrenexCNF_eq_true_iff (x : PrenexCNF) :
    isValidPrenexCNF x = true ↔
      (∀ c ∈ x.matrix, c ≠ []) ∧ (∀ c ∈ x.matrix, ∀ l ∈ c, l.1 ∈ QBF.roundVars x.rounds) := by
  simp only [isValidPrenexCNF, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨fun c hc => (h c hc).1, fun c hc l hl => (h c hc).2 l hl⟩
  · rintro ⟨h1, h2⟩ c hc
    exact ⟨h1 c hc, fun l hl => h2 c hc l hl⟩

/-- `PrenexCNF.rounds` is polynomial-time under `encPrenexCNF`. -/
@[fun_prop]
theorem computableInPolyTime_prenexCNF_rounds :
    ComputableInPolyTime PrenexCNF.rounds encPrenexCNF (encList (encPair encNat encNat)) := by
  have hpair : ComputableInPolyTime (fun x : PrenexCNF => (x.rounds, x.matrix))
      encPrenexCNF (encPair (encList (encPair encNat encNat)) encCNF) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact (fst (encList (encPair encNat encNat)) encCNF).comp hpair

/-- `PrenexCNF.matrix` is polynomial-time under `encPrenexCNF`. -/
@[fun_prop]
theorem computableInPolyTime_prenexCNF_matrix :
    ComputableInPolyTime PrenexCNF.matrix encPrenexCNF encCNF := by
  have hpair : ComputableInPolyTime (fun x : PrenexCNF => (x.rounds, x.matrix))
      encPrenexCNF (encPair (encList (encPair encNat encNat)) encCNF) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact (snd (encList (encPair encNat encNat)) encCNF).comp hpair

/-- `QBF.roundVars ∘ PrenexCNF.rounds` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_roundVars :
    ComputableInPolyTime (fun x : PrenexCNF => QBF.roundVars x.rounds)
      encPrenexCNF (encList encNat) := by
  refine flatMapWithInput computableInPolyTime_prenexCNF_rounds ?_
  let encP := encPair encPrenexCNF (encPair encNat encNat)
  have h1 : ComputableInPolyTime (fun p : PrenexCNF × (ℕ × ℕ) => p.2.1) encP encNat :=
    (fst encNat encNat).comp (snd encPrenexCNF (encPair encNat encNat))
  have h2 : ComputableInPolyTime (fun p : PrenexCNF × (ℕ × ℕ) => p.2.2) encP encNat :=
    (snd encNat encNat).comp (snd encPrenexCNF (encPair encNat encNat))
  exact (cons encNat).comp (h1.prod ((cons encNat).comp (h2.prod (const []))))

/-- `isValidPrenexCNF` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_isValidPrenexCNF :
    ComputableInPolyTime isValidPrenexCNF encPrenexCNF encBool := by
  refine allWithInput computableInPolyTime_prenexCNF_matrix ?_
  let encC := encList (encPair encNat encBool)
  let encP := encPair encPrenexCNF encC
  have hx := fst encPrenexCNF encC
  have hc := snd encPrenexCNF encC
  have hne := bool_not.comp ((listIsEmpty' (encPair encNat encBool)).comp hc)
  have hcl : ComputableInPolyTime
      (fun p : PrenexCNF × Clause ℕ => p.2.all fun l => decide (l.1 ∈ QBF.roundVars p.1.rounds))
      encP encBool := by
    refine allWithInput hc ?_
    let encQ := encPair encP (encPair encNat encBool)
    have hrv := computableInPolyTime_roundVars.comp (hx.comp (fst encP (encPair encNat encBool)))
    have hv := (fst encNat encBool).comp (snd encP (encPair encNat encBool))
    have htest : ComputableInPolyTime (fun r : ((PrenexCNF × Clause ℕ) × Literal ℕ) × ℕ =>
        decide (r.1.2.1 = r.2)) (encPair encQ encNat) encBool :=
      decide_eq' (hv.comp (fst encQ encNat)) (snd encQ encNat)
    refine (anyWithInput (test := fun (q : (PrenexCNF × Clause ℕ) × Literal ℕ) (w : ℕ) =>
        decide (q.2.1 = w)) hrv htest).of_enc_eq fun q => congrArg encBool ?_
    dsimp only [Function.comp_apply]
    rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
    constructor
    · intro h; exact ⟨q.2.1, h, decide_eq_true rfl⟩
    · rintro ⟨w, hw, heq⟩; rw [decide_eq_true_eq] at heq; rwa [heq]
  exact bool_and.comp (hne.prod hcl)

/-- `prenexTo3QBF` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_prenexTo3QBF :
    ComputableInPolyTime prenexTo3QBF encPrenexCNF
      (encPair (encList (encPair encBool encNat)) encCNF) := by
  let encQ := encPair encBool encNat
  have hφ₃ : ComputableInPolyTime (fun x : PrenexCNF => toExactThreeSAT (toThreeSAT x.matrix))
      encPrenexCNF encCNF :=
    computableInPolyTime_toExactThreeSAT.comp
      (computableInPolyTime_toThreeSAT.comp computableInPolyTime_prenexCNF_matrix)
  have hqsBase : ComputableInPolyTime
      (fun x : PrenexCNF => x.rounds.flatMap fun p => [(true, 2 * p.1), (false, 2 * p.2)])
      encPrenexCNF (encList encQ) := by
    refine flatMapWithInput computableInPolyTime_prenexCNF_rounds ?_
    let encP := encPair encPrenexCNF (encPair encNat encNat)
    have h1 := (fst encNat encNat).comp (snd encPrenexCNF (encPair encNat encNat))
    have h2 := (snd encNat encNat).comp (snd encPrenexCNF (encPair encNat encNat))
    have h21 : ComputableInPolyTime (fun p : PrenexCNF × (ℕ × ℕ) => 2 * p.2.1) encP encNat :=
      binary_mul.comp ((const 2).prod h1)
    have h22 : ComputableInPolyTime (fun p : PrenexCNF × (ℕ × ℕ) => 2 * p.2.2) encP encNat :=
      binary_mul.comp ((const 2).prod h2)
    have ht : ComputableInPolyTime (fun p : PrenexCNF × (ℕ × ℕ) => (true, 2 * p.2.1)) encP encQ :=
      (const true).prod h21
    have hf : ComputableInPolyTime (fun p : PrenexCNF × (ℕ × ℕ) => (false, 2 * p.2.2)) encP encQ :=
      (const false).prod h22
    exact (cons encQ).comp (ht.prod ((cons encQ).comp (hf.prod (const []))))
  have hvars : ComputableInPolyTime
      (fun x : PrenexCNF => (toExactThreeSAT (toThreeSAT x.matrix)).vars)
      encPrenexCNF (encList encNat) :=
    (CNF.computableInPolyTime_vars encNat).comp hφ₃
  have haux : ComputableInPolyTime
      (fun x : PrenexCNF =>
        ((toExactThreeSAT (toThreeSAT x.matrix)).vars.filter fun v => decide (v % 2 = 1)).map
          (true, ·))
      encPrenexCNF (encList encQ) := by
    have hpred : ComputableInPolyTime (fun p : PrenexCNF × ℕ => decide (p.2 % 2 = 1))
        (encPair encPrenexCNF encNat) encBool :=
      decide_eq' (binary_mod' (snd encPrenexCNF encNat) (const 2)) (const 1)
    have hfilt := filterWithInput (test := fun (_ : PrenexCNF) (v : ℕ) => decide (v % 2 = 1))
      hvars hpred
    exact (ComputableInPolyTime.map ((const true).prod (id' (encIn := encNat)))).comp hfilt
  exact ((listAppend encQ).comp (hqsBase.prod haux)).prod hφ₃

/-- `GenReach` restricted to DAGs with sink self-loops, pathwidth at most `2`, and all target sets
of exact size `3` (Section 3, `main.tex:267–356`). -/
@[expose]
def GenReachSizeThreeDAGPW2 : Set GenReachGame :=
  {G | G.IsDAGWithSinkLoops ∧ G.simpleGraph.pathwidth ≤ 2 ∧ G.AllTargetsCard 3 ∧ G.EvWinsGenReach}

/-- Polynomial-time reduction from `TQBFCNF` to `GenReachSizeThreeDAGPW2` (and `GenReachSizeThree`
and `GenReach`). -/
@[expose]
def prenexToGenReachSizeThree (x : PrenexCNF) : GenReachGame :=
  if isValidPrenexCNF x then
    let p := prenexTo3QBF x
    qbfExpandedGame 3 p.1 p.2
  else
    noInstGenReach 3 (by omega)

@[fun_prop]
theorem computableInPolyTime_prenexToGenReachSizeThree :
    ComputableInPolyTime prenexToGenReachSizeThree encPrenexCNF encGame :=
  ite computableInPolyTime_isValidPrenexCNF
    ((computableInPolyTime_qbfExpandedGame 3).comp computableInPolyTime_prenexTo3QBF)
    (const (noInstGenReach 3 (by omega)))

theorem prenexToGenReachSizeThree_props (x : PrenexCNF) :
    (prenexToGenReachSizeThree x).IsDAGWithSinkLoops ∧
    (prenexToGenReachSizeThree x).simpleGraph.pathwidth ≤ 2 ∧
    (prenexToGenReachSizeThree x).AllTargetsCard 3 ∧
    (prenexToGenReachSizeThree x).targetFamily.card = (prenexToGenReachSizeThree x).numTargets ∧
    ((prenexToGenReachSizeThree x).EvWinsGenReach ↔ x ∈ TQBFCNF) := by
  by_cases hval : isValidPrenexCNF x = true
  · obtain ⟨hne, hclosed⟩ := (isValidPrenexCNF_eq_true_iff x).mp hval
    have h3qbf := qbfGameEval_prenexTo3QBF_iff x hclosed hne
    have hG : prenexToGenReachSizeThree x =
        qbfExpandedGame 3 (prenexTo3QBF x).1 (prenexTo3QBF x).2 := by
      simp [prenexToGenReachSizeThree, hval]
    rw [hG]
    generalize prenexTo3QBF x = p at h3qbf ⊢
    obtain ⟨h3, hcl3, hiff⟩ := h3qbf
    have hle3 : ∀ c ∈ p.2, c.length ≤ 3 := fun c hc => (h3 c hc).le
    refine ⟨qbfExpandedGame_isDAGWithSinkLoops 3 p.1 p.2,
      qbfExpandedGame_pathwidth_le_two 3 p.1 p.2,
      qbfExpandedGame_allTargetsCard 3 p.1 p.2,
      qbfExpandedGame_targetFamily_card (show 0 < 3 by omega) p.1 p.2,
      (evWinsGenReach_qbfExpandedGame_iff (show 0 < 3 by omega) p.1 p.2 hle3 hcl3).trans hiff⟩
  · have hvf : isValidPrenexCNF x = false := Bool.eq_false_iff.mpr hval
    have hG : prenexToGenReachSizeThree x = noInstGenReach 3 (by omega) := by
      simp [prenexToGenReachSizeThree, hvf]
    rw [hG]
    refine ⟨noInstGenReach_isDAGWithSinkLoops 3 (by omega),
      noInstGenReach_pathwidth_le_two 3 (by omega),
      noInstGenReach_allTargetsCard 3 (by omega),
      noInstGenReach_targetFamily_card 3 (by omega),
      ⟨fun h => absurd h (noInstGenReach_not_evWinsGenReach 3 (by omega)), fun hx => ?_⟩⟩
    exfalso
    apply hval
    rw [isValidPrenexCNF_eq_true_iff]
    rw [mem_TQBFCNF, mem_TQBF] at hx
    have hcl := (QBF.closed_rounds_ofCNF_iff x.rounds x.matrix).mp hx.1
    refine ⟨fun c hc hnil => ?_, hcl⟩
    -- If `[] ∈ x.matrix`, then `QBF.ofCNF x.matrix` evaluates to `false` under every assignment
    have hfalse : ∀ (ps : List (ℕ × ℕ)) (σ : ℕ → Bool),
        (QBF.rounds ps (QBF.ofCNF x.matrix)).eval σ = false := by
      intro ps
      induction ps with
      | nil =>
        intro σ
        simp only [QBF.rounds, List.foldr_nil, QBF.eval_ofCNF]
        rw [Bool.eq_false_iff]
        intro htrue
        have := (CNF.eval_eq_true_iff σ x.matrix).mp htrue c hc
        rw [hnil] at this
        simp at this
      | cons pr ps ih =>
        intro σ
        change (QBF.ex pr.1 (QBF.all pr.2 (QBF.rounds ps (QBF.ofCNF x.matrix)))).eval σ = false
        simp only [QBF.eval_ex, QBF.eval_all, ih, Bool.and_self, Bool.or_self]
    rw [hfalse x.rounds (fun _ => false)] at hx
    exact Bool.noConfusion hx.2

/-- **Theorem 1 / Section 3 (`main.tex:195, 267–356`)**: `GenReach` on DAGs (with sink self-loops)
of pathwidth at most `2` and target sets of exact size `3` is `PSPACE`-hard. -/
theorem genReachSizeThreeDAGPW2_pspaceHard :
    PSPACEHard encGame GenReachSizeThreeDAGPW2 :=
  TQBFCNF_pspaceHard.trans
    ⟨prenexToGenReachSizeThree, computableInPolyTime_prenexToGenReachSizeThree, fun x => by
      obtain ⟨hdag, hpw, h3, -, hiff⟩ := prenexToGenReachSizeThree_props x
      simp only [GenReachSizeThreeDAGPW2, Set.mem_ofPred_eq, hdag, hpw, h3, true_and]
      exact hiff.symm⟩

/-- **Theorem 1(1) (`main.tex:195`)**: `GenReachSizeThree` is `PSPACE`-hard. -/
theorem genReachSizeThree_pspaceHard : PSPACEHard encGame GenReachSizeThree :=
  TQBFCNF_pspaceHard.trans
    ⟨prenexToGenReachSizeThree, computableInPolyTime_prenexToGenReachSizeThree, fun x => by
      obtain ⟨-, -, h3, -, hiff⟩ := prenexToGenReachSizeThree_props x
      simp only [mem_GenReachSizeThree_iff, h3, true_and]
      exact hiff.symm⟩

/-- **Theorem 1 (`main.tex:195`)**: `GenReach` is `PSPACE`-hard. -/
theorem genReach_pspaceHard : PSPACEHard encGame GenReach :=
  TQBFCNF_pspaceHard.trans
    ⟨prenexToGenReachSizeThree, computableInPolyTime_prenexToGenReachSizeThree, fun x =>
      (prenexToGenReachSizeThree_props x).2.2.2.2.symm⟩

/-- Reduction from `TQBFCNF` to `MaxGenReachSizeTwo` (Theorem 9(1), `main.tex:727–745`). -/
@[expose]
def prenexToMaxGenReachSizeTwo (x : PrenexCNF) : MaxGenReachInstance :=
  if isValidPrenexCNF x then
    let p3 := prenexTo3QBF x
    let p2 := threeQBFToMax2QBF p3.1 p3.2
    ⟨qbfExpandedGame 2 p2.1 p2.2, 7 * p3.2.length⟩
  else
    ⟨noInstGenReach 2 (by omega), 1⟩

@[fun_prop]
theorem computableInPolyTime_prenexToMaxGenReachSizeTwo :
    ComputableInPolyTime prenexToMaxGenReachSizeTwo encPrenexCNF encMaxGenReach := by
  let encQ := encPair encBool encNat
  have hqs₃ : ComputableInPolyTime (fun x : PrenexCNF => (prenexTo3QBF x).1)
      encPrenexCNF (encList encQ) :=
    (fst (encList encQ) encCNF).comp computableInPolyTime_prenexTo3QBF
  have hφ₃ : ComputableInPolyTime (fun x : PrenexCNF => (prenexTo3QBF x).2)
      encPrenexCNF encCNF :=
    (snd (encList encQ) encCNF).comp computableInPolyTime_prenexTo3QBF
  have hm := (length_list (encList (encPair encNat encBool))).comp hφ₃
  have hqs₂_left : ComputableInPolyTime
      (fun x : PrenexCNF => (prenexTo3QBF x).1.map fun q => (q.1, 2 * q.2))
      encPrenexCNF (encList encQ) :=
    (ComputableInPolyTime.map
      ((fst encBool encNat).prod (binary_mul.comp ((const 2).prod (snd encBool encNat))))).comp hqs₃
  have hqs₂_right : ComputableInPolyTime
      (fun x : PrenexCNF => (List.range (prenexTo3QBF x).2.length).map fun i => (true, 2 * i + 1))
      encPrenexCNF (encList encQ) := by
    refine (ComputableInPolyTime.map ?_).comp (range.comp hm)
    exact (const true).prod
      (binary_add' (binary_mul.comp ((const 2).prod unary_to_binary)) (const 1))
  have hqs₂ : ComputableInPolyTime (fun x : PrenexCNF => (threeQBFToMax2QBF (prenexTo3QBF x).1
      (prenexTo3QBF x).2).1) encPrenexCNF (encList encQ) :=
    (listAppend encQ).comp (hqs₂_left.prod hqs₂_right)
  have hφ₂ : ComputableInPolyTime (fun x : PrenexCNF => (threeQBFToMax2QBF (prenexTo3QBF x).1
      (prenexTo3QBF x).2).2) encPrenexCNF encCNF :=
    encMaxTwoSAT_formula_polyTime (computableInPolyTime_toMaxTwoSAT.comp hφ₃)
  have hG := (computableInPolyTime_qbfExpandedGame 2).comp (hqs₂.prod hφ₂)
  have hk := binary_mul.comp ((const 7).prod (unary_to_binary.comp hm))
  exact ite computableInPolyTime_isValidPrenexCNF
    (computableInPolyTime_maxGenReach_mk hG hk)
    (const (⟨noInstGenReach 2 (by omega), 1⟩ : MaxGenReachInstance))

theorem prenexToMaxGenReachSizeTwo_props (x : PrenexCNF) :
    (prenexToMaxGenReachSizeTwo x).game.AllTargetsCard 2 ∧
    ((prenexToMaxGenReachSizeTwo x).game.EvWinsMaxGenReach
      (prenexToMaxGenReachSizeTwo x).threshold ↔ x ∈ TQBFCNF) := by
  by_cases hval : isValidPrenexCNF x = true
  · obtain ⟨hne, hclosed⟩ := (isValidPrenexCNF_eq_true_iff x).mp hval
    have h3qbf := qbfGameEval_prenexTo3QBF_iff x hclosed hne
    have hM : prenexToMaxGenReachSizeTwo x =
        ⟨qbfExpandedGame 2 (threeQBFToMax2QBF (prenexTo3QBF x).1 (prenexTo3QBF x).2).1
          (threeQBFToMax2QBF (prenexTo3QBF x).1 (prenexTo3QBF x).2).2,
          7 * (prenexTo3QBF x).2.length⟩ := by
      simp [prenexToMaxGenReachSizeTwo, hval]
    rw [hM]
    generalize prenexTo3QBF x = p3 at h3qbf ⊢
    obtain ⟨h3, hcl3, hiff3⟩ := h3qbf
    have h2qbf := qbfGameEval_threeQBFToMax2QBF_iff p3.1 p3.2 h3 hcl3
    generalize threeQBFToMax2QBF p3.1 p3.2 = p2 at h2qbf ⊢
    obtain ⟨h2, hcl2, hiff2⟩ := h2qbf
    refine ⟨qbfExpandedGame_allTargetsCard 2 p2.1 p2.2, ?_⟩
    exact (evWinsMaxGenReach_qbfExpandedGame_iff (show 0 < 2 by omega) p2.1 p2.2 h2 hcl2
      (7 * p3.2.length)).trans (hiff2.trans hiff3)
  · have hvf : isValidPrenexCNF x = false := Bool.eq_false_iff.mpr hval
    have hM : prenexToMaxGenReachSizeTwo x = ⟨noInstGenReach 2 (by omega), 1⟩ := by
      simp [prenexToMaxGenReachSizeTwo, hvf]
    rw [hM]
    refine ⟨noInstGenReach_allTargetsCard 2 (by omega),
      ⟨fun h => absurd h (noInstGenReach_not_evWinsMaxGenReach 2 (by omega) le_rfl), fun hx => ?_⟩⟩
    have hcontra := (prenexToGenReachSizeThree_props x).2.2.2.2.mpr hx
    simp only [prenexToGenReachSizeThree, hvf, Bool.false_eq_true, ↓reduceIte] at hcontra
    exact absurd hcontra (noInstGenReach_not_evWinsGenReach 3 (by omega))

/-- **Theorem 9(1) (`thm:maxgr2p`, `main.tex:727–745`)**: `MaxGenReachSizeTwo` is `PSPACE`-hard. -/
theorem maxGenReachSizeTwo_pspaceHard : PSPACEHard encMaxGenReach MaxGenReachSizeTwo :=
  TQBFCNF_pspaceHard.trans
    ⟨prenexToMaxGenReachSizeTwo, computableInPolyTime_prenexToMaxGenReachSizeTwo, fun x => by
      obtain ⟨h2, hiff⟩ := prenexToMaxGenReachSizeTwo_props x
      simp only [mem_MaxGenReachSizeTwo_iff, h2, true_and]
      exact hiff.symm⟩

/-- **Theorem 9(1) (`thm:maxgr2p`, `main.tex:727–745`)**: `MaxGenReach` is `PSPACE`-hard. -/
theorem maxGenReach_pspaceHard : PSPACEHard encMaxGenReach MaxGenReach :=
  TQBFCNF_pspaceHard.trans
    ⟨prenexToMaxGenReachSizeTwo, computableInPolyTime_prenexToMaxGenReachSizeTwo, fun x =>
      (prenexToMaxGenReachSizeTwo_props x).2.symm⟩

/-- Reduction from `TQBFCNF` to `MaxGenReachPromiseSizeThree` (Theorem 10(2), `main.tex:790–795`):
ask Eve to promise all `G.numTargets = G.targetFamily.card` targets. -/
@[expose]
def prenexToMaxGenReachPromiseSizeThree (x : PrenexCNF) : MaxGenReachInstance :=
  let G := prenexToGenReachSizeThree x
  ⟨G, G.numTargets⟩

@[fun_prop]
theorem computableInPolyTime_prenexToMaxGenReachPromiseSizeThree :
    ComputableInPolyTime prenexToMaxGenReachPromiseSizeThree encPrenexCNF encMaxGenReach :=
  computableInPolyTime_maxGenReach_mk computableInPolyTime_prenexToGenReachSizeThree
    (unary_to_binary.comp
      (computableInPolyTime_numTargets.comp computableInPolyTime_prenexToGenReachSizeThree))

/-- Promising all `G.targetFamily.card` targets is equivalent to `GenReach`. -/
theorem evWinsMaxGenReachPromise_card_iff (G : GenReachGame) :
    G.EvWinsMaxGenReachPromise G.targetFamily.card ↔ G.EvWinsGenReach := by
  constructor
  · rintro ⟨S, hsub, hcard, hwin⟩
    have hEq : S = G.targetFamily := Finset.eq_of_subset_of_card_le hsub hcard
    rwa [hEq] at hwin
  · intro hwin
    exact ⟨G.targetFamily, Finset.Subset.rfl, le_rfl, hwin⟩

/-- **Theorem 10(2) (`thm:maxgrp2p`, `main.tex:790–795`)**: `MaxGenReachPromiseSizeThree` is
`PSPACE`-hard. -/
theorem maxGenReachPromiseSizeThree_pspaceHard :
    PSPACEHard encMaxGenReach MaxGenReachPromiseSizeThree :=
  TQBFCNF_pspaceHard.trans
    ⟨prenexToMaxGenReachPromiseSizeThree,
      computableInPolyTime_prenexToMaxGenReachPromiseSizeThree, fun x => by
      obtain ⟨-, -, h3, hcard, hiff⟩ := prenexToGenReachSizeThree_props x
      simp only [mem_MaxGenReachPromiseSizeThree_iff, prenexToMaxGenReachPromiseSizeThree,
        h3, true_and, ← hcard, evWinsMaxGenReachPromise_card_iff]
      exact hiff.symm⟩

/-- **Theorem 10(2) (`thm:maxgrp2p`, `main.tex:790–795`)**: `MaxGenReachPromise` is
`PSPACE`-hard. -/
theorem maxGenReachPromise_pspaceHard : PSPACEHard encMaxGenReach MaxGenReachPromise :=
  TQBFCNF_pspaceHard.trans
    ⟨prenexToMaxGenReachPromiseSizeThree,
      computableInPolyTime_prenexToMaxGenReachPromiseSizeThree, fun x => by
      obtain ⟨-, -, -, hcard, hiff⟩ := prenexToGenReachSizeThree_props x
      simp only [mem_MaxGenReachPromise_iff, prenexToMaxGenReachPromiseSizeThree,
        ← hcard, evWinsMaxGenReachPromise_card_iff]
      exact hiff.symm⟩

end Papers.arxiv_2509_14091
