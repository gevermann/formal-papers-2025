/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Rohwedder, "ETH-Tight FPT Algorithm
   for Makespan Minimization on Uniform Machines", arXiv:2501.04859,
   https://arxiv.org/abs/2501.04859. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2501_04859/README.md.
-/

public import Papers.arxiv_2501_04859.Defs
public import Papers.arxiv_2501_04859.MultiChoiceILP
public import Papers.arxiv_2501_04859.MultiChoiceILPDP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Certificates for Padded Multi-Choice ILP DP Subroutines

This module establishes `Turing.MultiTapeTM.ComputableInPolyTime` for the padded layered-graph
dynamic programming solver `solveRawMCILPPad` and all of its subroutines (`truncDiv`,
`decodeDigitsIter`, `encodeDigitsFold`, `bpLe`, `sortedBreakpoints`, `rawLayerCenter`,
`offsetEncode`, `offsetDecode`, `bestDPEntry`, `initMCILPDP`, `mcilpDPEntry`).

## Main definitions

* `Papers.arxiv_2501_04859.encDPEntry`, `Papers.arxiv_2501_04859.encDPTable`: canonical
  multi-tape TM encodings of DP entries and DP layer tables.

## Main results

* `Papers.arxiv_2501_04859.computableInPolyTime_truncDiv`
* `Papers.arxiv_2501_04859.computableInPolyTime_decodeDigitsIter`
* `Papers.arxiv_2501_04859.computableInPolyTime_encodeDigitsFold`
* `Papers.arxiv_2501_04859.computableInPolyTime_sortedBreakpoints_cap`
* `Papers.arxiv_2501_04859.computableInPolyTime_solveRawMCILPPad`
-/

public section

namespace Papers.arxiv_2501_04859

open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-- Encoding of a DP table entry `Option (ℤ × List ℕ)`. -/
abbrev encDPEntry : Option (ℤ × List ℕ) ↪ List Bool :=
  encOption (encPair encIntBin (encList encNat))

/-- Encoding of a DP layer table `List (Option (ℤ × List ℕ))`. -/
abbrev encDPTable : List (Option (ℤ × List ℕ)) ↪ List Bool :=
  encList encDPEntry

private theorem length_encList_filter_partition {α : Type*} (enc : α ↪ List Bool)
    (l : List α) (p : α → Bool) :
    (encList enc (l.filter fun x => !p x)).length + (encList enc (l.filter p)).length =
      (encList enc l).length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.filter_cons]
    cases p a <;> simp [encList_cons] <;> omega

private theorem length_encNat_eq_size (n : ℕ) : (encNat n).length = n.size := by
  simp [encNat_apply, Nat.size_eq_bits_len]

/-- `truncDiv` is polynomial-time on binary integers and binary naturals. -/
theorem computableInPolyTime_truncDiv :
    ComputableInPolyTime (fun p : ℤ × ℕ => truncDiv p.1 p.2)
      (encPair encIntBin encNat) encIntBin := by
  have hpos : ComputableInPolyTime (fun p : ℤ × ℕ => ((p.1.natAbs / p.2 : ℕ) : ℤ))
      (encPair encIntBin encNat) encIntBin := by fun_prop
  have hres : ComputableInPolyTime
      (fun p : ℤ × ℕ =>
        if decide (p.1 < 0) then -((p.1.natAbs / p.2 : ℕ) : ℤ)
        else ((p.1.natAbs / p.2 : ℕ) : ℤ))
      (encPair encIntBin encNat) encIntBin :=
    (by fun_prop : ComputableInPolyTime (fun p : ℤ × ℕ => decide (p.1 < 0))
      (encPair encIntBin encNat) encBool).ite' (intBin_neg.comp hpos) hpos
  refine hres.of_enc_eq fun ⟨z, q⟩ => congrArg encIntBin ?_
  by_cases hz : z < 0
  · simp [hz, truncDiv_of_neg hz]
  · simp [hz, truncDiv_of_nonneg (not_lt.mp hz)]

/-- `decodeDigitsIter` is polynomial-time with `d` in unary and `W, idx` in binary. -/
theorem computableInPolyTime_decodeDigitsIter :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => decodeDigitsIter p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encNat) encNat) (encList encNat) := by
  let encIn := encPair (encPair encUnary encNat) encNat
  let encSt := encPair encNat (encList encNat)
  have hstep : ComputableInPolyTime
      (fun q : ℕ × (ℕ × List ℕ) => (q.2.1 / q.1, (q.2.1 % q.1) :: q.2.2))
      (encPair encNat encSt) encSt := by
    have hq : ComputableInPolyTime (fun q : ℕ × (ℕ × List ℕ) => q.2.1)
        (encPair encNat encSt) encNat := by fun_prop
    have hW : ComputableInPolyTime (fun q : ℕ × (ℕ × List ℕ) => q.1)
        (encPair encNat encSt) encNat := by fun_prop
    exact (binary_div' hq hW).prod
      ((cons encNat).comp ((binary_mod' hq hW).prod (by fun_prop)))
  have hL : PolyBounded (fun p : (ℕ × ℕ) × ℕ => (encIn p).length) (fun p => (encIn p).length) :=
    .self
  have hiter := (iterateWith_spec (encIn := encIn) (encState := encSt) (encPar := encNat)
    (par := fun p => p.1.2) (count := fun p => p.1.1) (init := fun p => (p.2, []))
    (step := fun W st => (st.1 / W, (st.1 % W) :: st.2))
    (by fun_prop) (by fun_prop) (by fun_prop) hstep
    (fun p i st => st.1 ≤ p.2 ∧ st.2.length = i ∧ ∀ a ∈ st.2, a ≤ p.2)
    (fun _ => ⟨le_rfl, rfl, by simp⟩)
    (fun p i st _ ⟨h1, h2, h3⟩ => by
      refine ⟨(Nat.div_le_self _ _).trans h1, by simp [h2], fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | hmem
      · exact (Nat.mod_le _ _).trans h1
      · exact h3 a hmem)
    (size := fun p => 2 * (encIn p).length + 1 + (encIn p).length * (2 * (encIn p).length + 1))
    ((((PolyBounded.const 2).mul hL).add (.const 1)).add
      (hL.mul (((PolyBounded.const 2).mul hL).add (.const 1))))
    (fun p i st hi ⟨h1, h2, h3⟩ => by
      have hidx_len : p.2.size ≤ (encIn p).length := by
        rw [← length_encNat_eq_size]; exact length_le_encPair_right _ _ p
      have hd_len : p.1.1 ≤ (encIn p).length := by
        have h1' : (encUnary p.1.1).length ≤ (encPair encUnary encNat p.1).length :=
          length_le_encPair_left _ _ p.1
        have h2' : (encPair encUnary encNat p.1).length ≤ (encIn p).length :=
          length_le_encPair_left _ _ p
        rw [encUnary_apply, List.length_replicate] at h1'
        exact h1'.trans h2'
      have hst1 : (encNat st.1).length ≤ (encIn p).length := by
        rw [length_encNat_eq_size]; exact (Nat.size_le_size h1).trans hidx_len
      have hst2 : (encList encNat st.2).length ≤ (encIn p).length * (2 * (encIn p).length + 1) := by
        have hbl := length_encList_le encNat st.2 (b := (encIn p).length) fun a ha => by
          rw [length_encNat_eq_size]; exact (Nat.size_le_size (h3 a ha)).trans hidx_len
        rw [h2] at hbl
        exact hbl.trans (Nat.mul_le_mul_right _ (hi.trans hd_len))
      rw [length_encPair]
      omega)).1
  exact ((listReverse encNat).comp
    ((snd encNat (encList encNat)).comp hiter)).of_enc_eq fun _ => rfl

/-- `encodeDigitsFold` is polynomial-time on binary `W` and binary list `ds`. -/
theorem computableInPolyTime_encodeDigitsFold :
    ComputableInPolyTime (fun p : ℕ × List ℕ => encodeDigitsFold p.1 p.2)
      (encPair encNat (encList encNat)) encNat := by
  let encIn := encPair encNat (encList encNat)
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × List ℕ) × ℕ) × ℕ => q.1.2 * q.1.1.1 + q.2)
      (encPair (encPair encIn encNat) encNat) encNat := by fun_prop
  refine foldlWithInput_of_bounded_growth (encIn := encIn) (encA := encNat) (encB := encNat)
    (encL := encList encNat) (list := fun p => p.2.reverse) (init := fun _ => 0)
    (step := fun p acc a => acc * p.1 + a)
    (const 0) ⟨by fun_prop, hstep, inferInstance, inferInstance⟩
    (growth := fun p => 2 * (encIn p).length + 1)
    ⟨((PolyBounded.const 2).mul .self).add (.const 1), fun p acc a ha => ?_⟩
  have ha_mem : a ∈ p.2 := List.mem_reverse.mp ha
  have ha_len : a.size ≤ (encIn p).length := by
    rw [← length_encNat_eq_size]
    exact (SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat)
      p.2 a ha_mem).trans (length_le_encPair_right _ _ p)
  have hW_len : p.1.size ≤ (encIn p).length := by
    rw [← length_encNat_eq_size]; exact length_le_encPair_left _ _ p
  rw [length_encNat_eq_size, length_encNat_eq_size]
  have h1 : (acc * p.1 + a).size ≤ max (acc * p.1).size a.size + 1 := Nat.size_add_le_max _ _
  have h2 : (acc * p.1).size ≤ acc.size + p.1.size := Nat.size_mul_le _ _
  omega

/-- `bpLe` is polynomial-time on binary target list and binary breakpoint pairs. -/
theorem computableInPolyTime_bpLe :
    ComputableInPolyTime (fun q : (List ℕ × (ℕ × ℕ)) × (ℕ × ℕ) => bpLe q.1.1 q.1.2 q.2)
      (encPair (encPair (encList encNat) (encPair encNat encNat)) (encPair encNat encNat))
      encBool := by
  let encP := encPair encNat encNat
  let encIn := encPair (encPair (encList encNat) encP) encP
  have hta : ComputableInPolyTime (fun q : (List ℕ × (ℕ × ℕ)) × (ℕ × ℕ) => q.1.1.getD q.1.2.1 1)
      encIn encNat := listGetD_binary 1 (by fun_prop) (by fun_prop)
  have htb : ComputableInPolyTime (fun q : (List ℕ × (ℕ × ℕ)) × (ℕ × ℕ) => q.1.1.getD q.2.1 1)
      encIn encNat := listGetD_binary 1 (by fun_prop) (by fun_prop)
  have hlhs : ComputableInPolyTime
      (fun q : (List ℕ × (ℕ × ℕ)) × (ℕ × ℕ) => q.1.2.2 * q.1.1.getD q.2.1 1) encIn encNat :=
    binary_mul' (by fun_prop) htb
  have hrhs : ComputableInPolyTime
      (fun q : (List ℕ × (ℕ × ℕ)) × (ℕ × ℕ) => q.2.2 * q.1.1.getD q.1.2.1 1) encIn encNat :=
    binary_mul' (by fun_prop) hta
  have hres := bool_or' (binary_lt' hlhs hrhs)
    (bool_and' (beq hlhs hrhs)
      (bool_or' (binary_lt' (by fun_prop : ComputableInPolyTime (fun q => q.1.2.1) encIn encNat)
          (by fun_prop : ComputableInPolyTime (fun q => q.2.1) encIn encNat))
        (bool_and' (beq (by fun_prop : ComputableInPolyTime (fun q => q.1.2.1) encIn encNat)
            (by fun_prop : ComputableInPolyTime (fun q => q.2.1) encIn encNat))
          (binary_le' (by fun_prop : ComputableInPolyTime (fun q => q.1.2.2) encIn encNat)
            (by fun_prop : ComputableInPolyTime (fun q => q.2.2) encIn encNat)))))
  refine hres.of_enc_eq fun q => congrArg encBool ?_
  rw [Bool.eq_iff_iff, bpLe_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]

/-- `sortedBreakpoints (targets.map (min pad))` is polynomial-time in `(targets, pad)` with
`pad` in unary. -/
theorem computableInPolyTime_sortedBreakpoints_cap :
    ComputableInPolyTime
      (fun p : List ℕ × ℕ => sortedBreakpoints (p.1.map (min p.2)))
      (encPair (encList encNat) encUnary) (encList (encPair encNat encNat)) := by
  let encIn := encPair (encList encNat) encUnary
  let encBP := encPair encNat encNat
  have hcapU : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.map (min p.2))
      encIn (encList encUnary) :=
    mapWithInput (fst (encList encNat) encUnary)
      (binary_min_unary' ((snd (encList encNat) encUnary).comp (fst encIn encNat))
        (snd encIn encNat))
  have hcapB : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.map (min p.2))
      encIn (encList encNat) :=
    mapWithInput (fst (encList encNat) encUnary)
      (unary_to_binary.comp
        (binary_min_unary' ((snd (encList encNat) encUnary).comp (fst encIn encNat))
          (snd encIn encNat)))
  have hraw : ComputableInPolyTime
      (fun p : List ℕ × ℕ => rawBreakpoints (p.1.map (min p.2)))
      encIn (encList encBP) := by
    have hqs : ComputableInPolyTime (fun p : List ℕ × ℕ => List.range (p.1.map (min p.2)).length)
        encIn (encList encUnary) := range.comp ((length_list encUnary).comp hcapU)
    have hinner : ComputableInPolyTime
        (fun pq : (List ℕ × ℕ) × ℕ =>
          (List.range ((pq.1.1.map (min pq.1.2)).getD pq.2 0)).map fun r => (pq.2, r + 1))
        (encPair encIn encUnary) (encList encBP) := by
      have hlen_q : ComputableInPolyTime
          (fun pq : (List ℕ × ℕ) × ℕ => (pq.1.1.map (min pq.1.2)).getD pq.2 0)
          (encPair encIn encUnary) encUnary :=
        listGetDWithInput (hcapU.comp (fst encIn encUnary)) (snd encIn encUnary) 0
      exact mapWithInput (range.comp hlen_q)
        ((unary_to_binary.comp
            ((snd encIn encUnary).comp (fst (encPair encIn encUnary) encUnary))).prod
          (unary_to_binary.comp (unary_add' (snd (encPair encIn encUnary) encUnary) (const 1))))
    exact flatMapWithInput hqs hinner
  have hstep : ComputableInPolyTime
      (fun q : ((List ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ) =>
        insertSortedBy (bpLe (q.1.1.1.map (min q.1.1.2))) q.1.2 q.2)
      (encPair (encPair encIn (encList encBP)) encBP) (encList encBP) := by
    let encQ := encPair (encPair encIn (encList encBP)) encBP
    have hq_in : ComputableInPolyTime
        (fun q : ((List ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ) => q.1.1) encQ encIn :=
      (fst encIn (encList encBP)).comp (fst (encPair encIn (encList encBP)) encBP)
    have hys : ComputableInPolyTime
        (fun q : ((List ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ) => q.1.2) encQ (encList encBP) :=
      (snd encIn (encList encBP)).comp (fst (encPair encIn (encList encBP)) encBP)
    have hqx : ComputableInPolyTime
        (fun q : ((List ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ) => q.2) encQ encBP :=
      snd (encPair encIn (encList encBP)) encBP
    have hle_test : ComputableInPolyTime
        (fun qy : (((List ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) =>
          bpLe (qy.1.1.1.1.map (min qy.1.1.1.2)) qy.1.2 qy.2)
        (encPair encQ encBP) encBool :=
      computableInPolyTime_bpLe.comp
        ((((hcapB.comp hq_in).comp (fst encQ encBP)).prod
          (hqx.comp (fst encQ encBP))).prod (snd encQ encBP))
    have hnot_test : ComputableInPolyTime
        (fun qy : (((List ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) =>
          !bpLe (qy.1.1.1.1.map (min qy.1.1.1.2)) qy.1.2 qy.2)
        (encPair encQ encBP) encBool := bool_not.comp hle_test
    have hlt_filt : ComputableInPolyTime
        (fun q : ((List ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ) =>
          q.1.2.filter fun y => !bpLe (q.1.1.1.map (min q.1.1.2)) q.2 y)
        encQ (encList encBP) :=
      filterWithInput hys hnot_test
    have hge_filt : ComputableInPolyTime
        (fun q : ((List ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ) =>
          q.1.2.filter fun y => bpLe (q.1.1.1.map (min q.1.1.2)) q.2 y)
        encQ (encList encBP) :=
      filterWithInput hys hle_test
    have hnil : ComputableInPolyTime
        (fun _ : ((List ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ) => ([] : List (ℕ × ℕ)))
        encQ (encList encBP) := const []
    have hsing : ComputableInPolyTime
        (fun q : ((List ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ) => [q.2])
        encQ (encList encBP) :=
      ((cons encBP).comp (hqx.prod hnil)).of_enc_eq fun _ => rfl
    have happ := (listAppend encBP).comp
      (((listAppend encBP).comp (hlt_filt.prod hsing)).prod hge_filt)
    exact happ.of_enc_eq fun _ => rfl
  have hfold : ComputableInPolyTime
      (fun p : List ℕ × ℕ =>
        (rawBreakpoints (p.1.map (min p.2))).foldl
          (fun ys x => insertSortedBy (bpLe (p.1.map (min p.2))) ys x) [])
      encIn (encList encBP) := by
    refine foldlWithInput_of_bounded_growth (encIn := encIn) (encA := encBP)
      (encB := encList encBP) (encL := encList encBP)
      (list := fun p => rawBreakpoints (p.1.map (min p.2))) (init := fun _ => [])
      (step := fun p ys x => insertSortedBy (bpLe (p.1.map (min p.2))) ys x)
      (const []) ⟨hraw, hstep, inferInstance, inferInstance⟩
      (growth := fun p => 2 * (2 * (encIn p).length + 1 + (encIn p).length) + 1)
      ⟨(((PolyBounded.const 2).mul
          ((((PolyBounded.const 2).mul .self).add (.const 1)).add .self)).add (.const 1)),
        fun p ys x hx => ?_⟩
    rw [insertSortedBy_eq_filter_append]
    simp only [encList_append, List.length_append, encList_cons, encList_nil, List.append_nil,
      length_frame]
    have hpart := length_encList_filter_partition encBP ys (fun y => bpLe (p.1.map (min p.2)) x y)
    have hx_len : (encBP x).length ≤ 2 * (encIn p).length + 1 + (encIn p).length := by
      rcases (mem_rawBreakpoints_iff _ x).mp hx with ⟨hq, _, hr_le_get⟩
      have hq_lt : x.1 < p.1.length := by simpa using hq
      have hr_le : x.2 ≤ p.2 := by
        have hget : (p.1.map (min p.2)).getD x.1 0 = min p.2 (p.1[x.1]'hq_lt) := by
          simp [List.getD_eq_getElem?_getD, hq_lt]
        omega
      have hq_size : x.1.size ≤ (encIn p).length := by
        have hlen_p : p.1.length ≤ (encList encNat p.1).length :=
          SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) p.1
        have hpair : (encList encNat p.1).length ≤ (encIn p).length :=
          length_le_encPair_left _ _ p
        exact (Nat.size_le_self x.1).trans (hq_lt.le.trans (hlen_p.trans hpair))
      have hr_size : x.2.size ≤ (encIn p).length := by
        have hpad := length_le_encPair_right (encList encNat) encUnary p
        rw [encUnary_apply, List.length_replicate] at hpad
        exact (Nat.size_le_self _).trans (hr_le.trans hpad)
      rw [length_encPair, length_encNat_eq_size, length_encNat_eq_size]
      omega
    omega
  exact hfold.of_enc_eq fun _ => rfl

/-- Private context structure for `rawLayerCenter`. -/
private structure LayerCenterCtx where
  b : List ℤ
  targets : List ℕ
  bps : List (ℕ × ℕ)
  k : ℕ

private enc_structure encLayerCenterCtx : LayerCenterCtx where
  b : (encList encIntBin), targets : (encList encNat),
  bps : (encList (encPair encNat encNat)), k : encUnary

private def layerCenterElem (x : LayerCenterCtx) (br : ℤ) : ℤ :=
  truncDiv ((bpNum x.bps x.k : ℤ) * br) (bpDen x.targets x.bps x.k)

private theorem computableInPolyTime_rawLayerCenterCtx :
    ComputableInPolyTime (fun x : LayerCenterCtx => rawLayerCenter x.b x.targets x.bps x.k)
      encLayerCenterCtx (encList encIntBin) := by
  let encBP := encPair encNat encNat
  have hb := encLayerCenterCtx_b_polyTime id'
  have htargets := encLayerCenterCtx_targets_polyTime id'
  have hbps := encLayerCenterCtx_bps_polyTime id'
  have hk := encLayerCenterCtx_k_polyTime id'
  have hkm1 : ComputableInPolyTime (fun x : LayerCenterCtx => x.k - 1)
      encLayerCenterCtx encUnary := unary_sub' hk (const 1)
  have hpair_k : ComputableInPolyTime (fun x : LayerCenterCtx => x.bps.getD (x.k - 1) (0, 0))
      encLayerCenterCtx encBP := listGetDWithInput hbps hkm1 (0, 0)
  have hk0 : ComputableInPolyTime (fun x : LayerCenterCtx => x.k == 0)
      encLayerCenterCtx encBool := unary_beq hk (const 0)
  have hnum : ComputableInPolyTime (fun x : LayerCenterCtx => (bpNum x.bps x.k : ℤ))
      encLayerCenterCtx encIntBin := by
    have hnat := hk0.ite' (const 0) ((snd encNat encNat).comp hpair_k)
    refine (intBin_natCast.comp hnat).of_enc_eq fun x => congrArg encIntBin ?_
    rcases x with ⟨b, targets, bps, k⟩
    cases k with
    | zero => simp [bpNum_zero]
    | succ k => simp [bpNum_succ]
  have hden : ComputableInPolyTime (fun x : LayerCenterCtx => bpDen x.targets x.bps x.k)
      encLayerCenterCtx encNat := by
    have ht_lk : ComputableInPolyTime
        (fun x : LayerCenterCtx => x.targets.getD (x.bps.getD (x.k - 1) (0, 0)).1 1)
        encLayerCenterCtx encNat :=
      listGetD_binary (encA := encNat) (encL := encList encNat) 1 htargets
        ((fst encNat encNat).comp hpair_k)
    have hmax := (binary_le' ht_lk (const 1)).ite' (const 1) ht_lk
    have hres := hk0.ite' (const 1) hmax
    refine hres.of_enc_eq fun x => congrArg encNat ?_
    rcases x with ⟨b, targets, bps, k⟩
    cases k with
    | zero => simp [bpDen_zero]
    | succ k =>
      simp only [bpDen_succ, Nat.succ_ne_zero, ↓reduceIte, beq_iff_eq, Nat.add_sub_cancel,
        decide_eq_true_eq]
      split_ifs with hle
      · exact Nat.max_eq_right hle
      · exact Nat.max_eq_left (Nat.le_of_not_le hle)
  have h1 : ComputableInPolyTime
      (fun p : LayerCenterCtx × ℤ => (bpNum p.1.bps p.1.k : ℤ) * p.2)
      (encPair encLayerCenterCtx encIntBin) encIntBin :=
    (intBin_mul' (hnum.comp (fst encLayerCenterCtx encIntBin))
      (snd encLayerCenterCtx encIntBin)).of_enc_eq fun _ => by simp only [Function.comp_def]
  have h2 : ComputableInPolyTime
      (fun p : LayerCenterCtx × ℤ => bpDen p.1.targets p.1.bps p.1.k)
      (encPair encLayerCenterCtx encIntBin) encNat :=
    (hden.comp (fst encLayerCenterCtx encIntBin)).of_enc_eq fun _ => by
      simp only [Function.comp_def]
  have hinner : ComputableInPolyTime (fun p : LayerCenterCtx × ℤ => layerCenterElem p.1 p.2)
      (encPair encLayerCenterCtx encIntBin) encIntBin :=
    (computableInPolyTime_truncDiv.comp (h1.prod h2)).of_enc_eq fun _ => by
      unfold layerCenterElem
      simp only [Function.comp_def]
  have hmap : ComputableInPolyTime (fun x : LayerCenterCtx => x.b.map (layerCenterElem x))
      encLayerCenterCtx (encList encIntBin) := mapWithInput hb hinner
  exact hmap.of_enc_eq fun x =>
    congrArg (encList encIntBin) (by rw [rawLayerCenter_eq_map]; rfl)

/-- Private context structure for `offsetEncode`. -/
private structure OffsetEncodeCtx where
  d : ℕ
  R : ℕ
  center : List ℤ
  z : List ℤ

private enc_structure encOffsetEncodeCtx : OffsetEncodeCtx where
  d : encUnary, R : encNat, center : (encList encIntBin), z : (encList encIntBin)

private theorem computableInPolyTime_offsetEncodeCtx :
    ComputableInPolyTime (fun x : OffsetEncodeCtx => offsetEncode x.d x.R x.center x.z)
      encOffsetEncodeCtx (encOption encNat) := by
  have hd := encOffsetEncodeCtx_d_polyTime id'
  have hR := encOffsetEncodeCtx_R_polyTime id'
  have hcenter := encOffsetEncodeCtx_center_polyTime id'
  have hz := encOffsetEncodeCtx_z_polyTime id'
  have hdiffs : ComputableInPolyTime
      (fun x : OffsetEncodeCtx =>
        (List.range x.d).map fun r => x.z.getD r 0 - x.center.getD r 0 + (x.R : ℤ))
      encOffsetEncodeCtx (encList encIntBin) := by
    have hzr : ComputableInPolyTime (fun p : OffsetEncodeCtx × ℕ => p.1.z.getD p.2 0)
        (encPair encOffsetEncodeCtx encUnary) encIntBin :=
      listGetDWithInput (hz.comp (fst encOffsetEncodeCtx encUnary))
        (snd encOffsetEncodeCtx encUnary) 0
    have hcr : ComputableInPolyTime (fun p : OffsetEncodeCtx × ℕ => p.1.center.getD p.2 0)
        (encPair encOffsetEncodeCtx encUnary) encIntBin :=
      listGetDWithInput (hcenter.comp (fst encOffsetEncodeCtx encUnary))
        (snd encOffsetEncodeCtx encUnary) 0
    have hRi : ComputableInPolyTime (fun p : OffsetEncodeCtx × ℕ => (p.1.R : ℤ))
        (encPair encOffsetEncodeCtx encUnary) encIntBin :=
      intBin_natCast.comp (hR.comp (fst encOffsetEncodeCtx encUnary))
    exact mapWithInput (range.comp hd) (intBin_add' (intBin_sub' hzr hcr) hRi)
  have h2Ri : ComputableInPolyTime (fun x : OffsetEncodeCtx => (2 * x.R : ℤ))
      encOffsetEncodeCtx encIntBin :=
    (intBin_mul' (const 2) (intBin_natCast.comp hR)).of_enc_eq fun x => congrArg encIntBin (by simp)
  have hbox : ComputableInPolyTime
      (fun x : OffsetEncodeCtx =>
        ((List.range x.d).map fun r => x.z.getD r 0 - x.center.getD r 0 + (x.R : ℤ)).all
          fun v => decide (0 ≤ v) && decide (v ≤ (2 * x.R : ℤ)))
      encOffsetEncodeCtx encBool := by
    have htest : ComputableInPolyTime
        (fun p : OffsetEncodeCtx × ℤ => decide (0 ≤ p.2) && decide (p.2 ≤ (2 * p.1.R : ℤ)))
        (encPair encOffsetEncodeCtx encIntBin) encBool :=
      bool_and' (intBin_le' (const 0) (snd encOffsetEncodeCtx encIntBin))
        (intBin_le' (snd encOffsetEncodeCtx encIntBin)
          (h2Ri.comp (fst encOffsetEncodeCtx encIntBin)))
    exact allWith htest id' hdiffs
  have hnat_diffs : ComputableInPolyTime
      (fun x : OffsetEncodeCtx =>
        ((List.range x.d).map fun r =>
          x.z.getD r 0 - x.center.getD r 0 + (x.R : ℤ)).map Int.toNat)
      encOffsetEncodeCtx (encList encNat) :=
    mapWithInput hdiffs (intBin_toNat.comp (snd encOffsetEncodeCtx encIntBin))
  have hW : ComputableInPolyTime (fun x : OffsetEncodeCtx => 2 * x.R + 1)
      encOffsetEncodeCtx encNat := binary_add' (binary_mul' (const 2) hR) (const 1)
  have henc := computableInPolyTime_encodeDigitsFold.comp (hW.prod hnat_diffs)
  exact hbox.ite' ((optionSome encNat).comp henc) (const none)

/-- Private context structure for `offsetDecode`. -/
private structure OffsetDecodeCtx where
  d : ℕ
  R : ℕ
  center : List ℤ
  idx : ℕ

private enc_structure encOffsetDecodeCtx : OffsetDecodeCtx where
  d : encUnary, R : encNat, center : (encList encIntBin), idx : encNat

private theorem computableInPolyTime_offsetDecodeCtx :
    ComputableInPolyTime (fun x : OffsetDecodeCtx => offsetDecode x.d x.R x.center x.idx)
      encOffsetDecodeCtx (encList encIntBin) := by
  have hd := encOffsetDecodeCtx_d_polyTime id'
  have hR := encOffsetDecodeCtx_R_polyTime id'
  have hcenter := encOffsetDecodeCtx_center_polyTime id'
  have hidx := encOffsetDecodeCtx_idx_polyTime id'
  have hW : ComputableInPolyTime (fun x : OffsetDecodeCtx => 2 * x.R + 1)
      encOffsetDecodeCtx encNat := binary_add' (binary_mul' (const 2) hR) (const 1)
  have hdigs : ComputableInPolyTime
      (fun x : OffsetDecodeCtx => decodeDigitsIter x.d (2 * x.R + 1) x.idx)
      encOffsetDecodeCtx (encList encNat) :=
    computableInPolyTime_decodeDigitsIter.comp ((hd.prod hW).prod hidx)
  have hcr : ComputableInPolyTime (fun p : OffsetDecodeCtx × ℕ => p.1.center.getD p.2 0)
      (encPair encOffsetDecodeCtx encUnary) encIntBin :=
    listGetDWithInput (hcenter.comp (fst encOffsetDecodeCtx encUnary))
      (snd encOffsetDecodeCtx encUnary) 0
  have hdr : ComputableInPolyTime
      (fun p : OffsetDecodeCtx × ℕ =>
        ((decodeDigitsIter p.1.d (2 * p.1.R + 1) p.1.idx).getD p.2 0 : ℤ))
      (encPair encOffsetDecodeCtx encUnary) encIntBin :=
    intBin_natCast.comp
      (listGetDWithInput (hdigs.comp (fst encOffsetDecodeCtx encUnary))
        (snd encOffsetDecodeCtx encUnary) 0)
  have hRi : ComputableInPolyTime (fun p : OffsetDecodeCtx × ℕ => (p.1.R : ℤ))
      (encPair encOffsetDecodeCtx encUnary) encIntBin :=
    intBin_natCast.comp (hR.comp (fst encOffsetDecodeCtx encUnary))
  exact mapWithInput (range.comp hd) (intBin_sub' (intBin_add' hcr hdr) hRi)

/-- `bestDPEntry` is polynomial-time on `encDPEntry`. -/
theorem computableInPolyTime_bestDPEntry :
    ComputableInPolyTime (fun p : Option (ℤ × List ℕ) × Option (ℤ × List ℕ) =>
        bestDPEntry p.1 p.2)
      (encPair encDPEntry encDPEntry) encDPEntry := by
  let encP := encPair encIntBin (encList encNat)
  let encIn := encPair encDPEntry encDPEntry
  have hinner : ComputableInPolyTime
      (fun q : (Option (ℤ × List ℕ) × Option (ℤ × List ℕ)) × (ℤ × List ℕ) =>
        q.1.2.elim (some q.2) fun pb => if decide (q.2.1 < pb.1) then some pb else some q.2)
      (encPair encIn encP) encDPEntry := by
    have hbr : ComputableInPolyTime
        (fun r : ((Option (ℤ × List ℕ) × Option (ℤ × List ℕ)) × (ℤ × List ℕ)) × (ℤ × List ℕ) =>
          if decide (r.1.2.1 < r.2.1) then some r.2 else some r.1.2)
        (encPair (encPair encIn encP) encP) encDPEntry := by
      have ha1 := (fst encIntBin (encList encNat)).comp
        ((snd encIn encP).comp (fst (encPair encIn encP) encP))
      have hb1 := (fst encIntBin (encList encNat)).comp (snd (encPair encIn encP) encP)
      exact (intBin_lt' ha1 hb1).ite'
        ((optionSome encP).comp (snd (encPair encIn encP) encP))
        ((optionSome encP).comp ((snd encIn encP).comp (fst (encPair encIn encP) encP)))
    exact optionElimWithInput
      (body := fun (q : (Option (ℤ × List ℕ) × Option (ℤ × List ℕ)) × (ℤ × List ℕ))
        (pb : ℤ × List ℕ) => if decide (q.2.1 < pb.1) then some pb else some q.2)
      ((snd encDPEntry encDPEntry).comp (fst encIn encP))
      ((optionSome encP).comp (snd encIn encP)) hbr
  have h := optionElimWithInput
    (body := fun (a : Option (ℤ × List ℕ) × Option (ℤ × List ℕ)) (b : ℤ × List ℕ) =>
      a.2.elim (some b) fun pb => if decide (b.1 < pb.1) then some pb else some b)
    (fst encDPEntry encDPEntry) (snd encDPEntry encDPEntry) hinner
  refine h.of_enc_eq fun ⟨a, b⟩ => congrArg encDPEntry ?_
  cases a with
  | none => simp [bestDPEntry_none_left]
  | some p =>
    cases b with
    | none => simp [bestDPEntry_none_right]
    | some q => simp [bestDPEntry_some_some]

/-- `initMCILPDP` is polynomial-time with `d, M` in unary and `R` in binary. -/
theorem computableInPolyTime_initMCILPDP :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => initMCILPDP q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary encNat) encUnary) encDPTable := by
  let encIn := encPair (encPair encUnary encNat) encUnary
  have hd : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.1) encIn encUnary :=
    (fst encUnary encNat).comp (fst (encPair encUnary encNat) encUnary)
  have hR : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.2) encIn encNat :=
    (snd encUnary encNat).comp (fst (encPair encUnary encNat) encUnary)
  have hM : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.2) encIn encUnary :=
    snd (encPair encUnary encNat) encUnary
  have hW : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => 2 * q.1.2 + 1) encIn encNat :=
    binary_add' (binary_mul' (const 2) hR) (const 1)
  have hidx0 : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ => encodeDigitsFold (2 * q.1.2 + 1) (List.replicate q.1.1 q.1.2))
      encIn encNat :=
    computableInPolyTime_encodeDigitsFold.comp (hW.prod (replicate hd hR))
  have hitem : ComputableInPolyTime
      (fun qi : ((ℕ × ℕ) × ℕ) × ℕ =>
        if qi.2 == encodeDigitsFold (2 * qi.1.1.2 + 1) (List.replicate qi.1.1.1 qi.1.1.2)
        then some ((0 : ℤ), ([] : List ℕ)) else none)
      (encPair encIn encUnary) encDPEntry :=
    (beq (unary_to_binary.comp (snd encIn encUnary)) (hidx0.comp (fst encIn encUnary))).ite'
      (const (some ((0 : ℤ), ([] : List ℕ)))) (const none)
  exact mapWithInput (range.comp hM) hitem

/-- Private context structure for one pull-style DP entry `mcilpDPEntry`. -/
private structure DPEntryCtx where
  d : ℕ
  R : ℕ
  cols : List (List ℤ)
  c : List ℤ
  centerPrev : List ℤ
  centerNext : List ℤ
  cands : List ℕ
  prevDP : List (Option (ℤ × List ℕ))
  idx : ℕ

private enc_structure encDPEntryCtx : DPEntryCtx where
  d : encUnary, R : encNat, cols : (encList (encList encIntBin)), c : (encList encIntBin),
  centerPrev : (encList encIntBin), centerNext : (encList encIntBin),
  cands : (encList encUnary), prevDP : encDPTable, idx : encUnary

private theorem computableInPolyTime_mcilpDPEntryCtx :
    ComputableInPolyTime
      (fun x : DPEntryCtx =>
        mcilpDPEntry x.d x.R x.cols x.c x.centerPrev x.centerNext x.cands x.prevDP x.idx)
      encDPEntryCtx encDPEntry := by
  let encP := encPair encIntBin (encList encNat)
  have hd0 := encDPEntryCtx_d_polyTime id'
  have hR0 := encDPEntryCtx_R_polyTime id'
  have hcNext0 := encDPEntryCtx_centerNext_polyTime id'
  have hidx0 := encDPEntryCtx_idx_polyTime id'
  have hzNext : ComputableInPolyTime
      (fun x : DPEntryCtx => offsetDecode x.d x.R x.centerNext x.idx)
      encDPEntryCtx (encList encIntBin) :=
    (computableInPolyTime_offsetDecodeCtx.comp
      (encOffsetDecodeCtx_mk_polyTime hd0 hR0 hcNext0 (unary_to_binary.comp hidx0))).of_enc_eq
      fun _ => rfl
  let stepFn := fun (x : DPEntryCtx) (acc : Option (ℤ × List ℕ)) (j : ℕ) =>
    let zNext := offsetDecode x.d x.R x.centerNext x.idx
    let col := x.cols.getD j []
    let zPrev := (List.range x.d).map fun r => zNext.getD r 0 - col.getD r 0
    match offsetEncode x.d x.R x.centerPrev zPrev with
    | none => acc
    | some prevIdx =>
      match x.prevDP.getD prevIdx none with
      | none => acc
      | some (prevW, prevSeq) =>
        bestDPEntry acc (some (prevW + x.c.getD j 0, j :: prevSeq))
  let encS := encPair (encPair encDPEntryCtx encDPEntry) encUnary
  have hstep : ComputableInPolyTime (fun s : (DPEntryCtx × Option (ℤ × List ℕ)) × ℕ =>
      stepFn s.1.1 s.1.2 s.2) encS encDPEntry := by
    have hs_x : ComputableInPolyTime
        (fun s : (DPEntryCtx × Option (ℤ × List ℕ)) × ℕ => s.1.1) encS encDPEntryCtx :=
      (fst encDPEntryCtx encDPEntry).comp (fst (encPair encDPEntryCtx encDPEntry) encUnary)
    have hs_acc : ComputableInPolyTime
        (fun s : (DPEntryCtx × Option (ℤ × List ℕ)) × ℕ => s.1.2) encS encDPEntry :=
      (snd encDPEntryCtx encDPEntry).comp (fst (encPair encDPEntryCtx encDPEntry) encUnary)
    have hs_j : ComputableInPolyTime
        (fun s : (DPEntryCtx × Option (ℤ × List ℕ)) × ℕ => s.2) encS encUnary :=
      snd (encPair encDPEntryCtx encDPEntry) encUnary
    have hcol : ComputableInPolyTime
        (fun s : (DPEntryCtx × Option (ℤ × List ℕ)) × ℕ => s.1.1.cols.getD s.2 [])
        encS (encList encIntBin) :=
      listGetDWithInput (encDPEntryCtx_cols_polyTime hs_x) hs_j []
    have hzPrev : ComputableInPolyTime
        (fun s : (DPEntryCtx × Option (ℤ × List ℕ)) × ℕ =>
          (List.range s.1.1.d).map fun r =>
            (offsetDecode s.1.1.d s.1.1.R s.1.1.centerNext s.1.1.idx).getD r 0 -
              (s.1.1.cols.getD s.2 []).getD r 0)
        encS (encList encIntBin) := by
      have hzNr := listGetDWithInput ((hzNext.comp hs_x).comp (fst encS encUnary))
        (snd encS encUnary) 0
      have hcolr := listGetDWithInput (hcol.comp (fst encS encUnary)) (snd encS encUnary) 0
      exact mapWithInput (range.comp (encDPEntryCtx_d_polyTime hs_x)) (intBin_sub' hzNr hcolr)
    have hencPrev : ComputableInPolyTime
        (fun s : (DPEntryCtx × Option (ℤ × List ℕ)) × ℕ =>
          offsetEncode s.1.1.d s.1.1.R s.1.1.centerPrev
            ((List.range s.1.1.d).map fun r =>
              (offsetDecode s.1.1.d s.1.1.R s.1.1.centerNext s.1.1.idx).getD r 0 -
                (s.1.1.cols.getD s.2 []).getD r 0))
        encS (encOption encNat) :=
      (computableInPolyTime_offsetEncodeCtx.comp
        (encOffsetEncodeCtx_mk_polyTime
          (encDPEntryCtx_d_polyTime hs_x) (encDPEntryCtx_R_polyTime hs_x)
          (encDPEntryCtx_centerPrev_polyTime hs_x) hzPrev)).of_enc_eq fun _ => rfl
    have hbody1 : ComputableInPolyTime
        (fun sp : ((DPEntryCtx × Option (ℤ × List ℕ)) × ℕ) × ℕ =>
          (sp.1.1.1.prevDP.getD sp.2 none).elim sp.1.1.2 fun p =>
            bestDPEntry sp.1.1.2 (some (p.1 + sp.1.1.1.c.getD sp.1.2 0, sp.1.2 :: p.2)))
        (encPair encS encNat) encDPEntry := by
      let encSN := encPair encS encNat
      let encSNP := encPair encSN encP
      have hsp_s := fst encS encNat
      have hlk := listGetD_binary (encA := encDPEntry) none
        (encDPEntryCtx_prevDP_polyTime (hs_x.comp hsp_s)) (snd encS encNat)
      have hbody2 : ComputableInPolyTime
          (fun spp : (((DPEntryCtx × Option (ℤ × List ℕ)) × ℕ) × ℕ) × (ℤ × List ℕ) =>
            bestDPEntry spp.1.1.1.2
              (some (spp.2.1 + spp.1.1.1.1.c.getD spp.1.1.2 0, spp.1.1.2 :: spp.2.2)))
          encSNP encDPEntry := by
        have hspp_s := hsp_s.comp (fst encSN encP)
        have hcj : ComputableInPolyTime
            (fun spp : (((DPEntryCtx × Option (ℤ × List ℕ)) × ℕ) × ℕ) × (ℤ × List ℕ) =>
              spp.1.1.1.1.c.getD spp.1.1.2 0)
            encSNP encIntBin :=
          listGetDWithInput (encDPEntryCtx_c_polyTime (hs_x.comp hspp_s)) (hs_j.comp hspp_s) 0
        have hnewW := intBin_add' ((fst encIntBin (encList encNat)).comp (snd encSN encP)) hcj
        have hnewSeq : ComputableInPolyTime
            (fun spp : (((DPEntryCtx × Option (ℤ × List ℕ)) × ℕ) × ℕ) × (ℤ × List ℕ) =>
              spp.1.1.2 :: spp.2.2)
            encSNP (encList encNat) :=
          ((cons encNat).comp
            ((unary_to_binary.comp (hs_j.comp hspp_s)).prod
              ((snd encIntBin (encList encNat)).comp (snd encSN encP)))).of_enc_eq fun _ => rfl
        exact (computableInPolyTime_bestDPEntry.comp
          ((hs_acc.comp hspp_s).prod ((optionSome encP).comp (hnewW.prod hnewSeq)))).of_enc_eq
          fun _ => rfl
      exact optionElimWithInput
        (body := fun (sp : ((DPEntryCtx × Option (ℤ × List ℕ)) × ℕ) × ℕ) (p : ℤ × List ℕ) =>
          bestDPEntry sp.1.1.2 (some (p.1 + sp.1.1.1.c.getD sp.1.2 0, sp.1.2 :: p.2)))
        hlk (hs_acc.comp hsp_s) hbody2
    have helim := optionElimWithInput
      (body := fun (s : (DPEntryCtx × Option (ℤ × List ℕ)) × ℕ) (prevIdx : ℕ) =>
        (s.1.1.prevDP.getD prevIdx none).elim s.1.2 fun p =>
          bestDPEntry s.1.2 (some (p.1 + s.1.1.c.getD s.2 0, s.2 :: p.2)))
      hencPrev hs_acc hbody1
    exact helim.of_enc_eq fun s =>
      congrArg encDPEntry (by
        dsimp only [stepFn]
        cases offsetEncode _ _ _ _ with
        | none => rfl
        | some prevIdx =>
          simp only [Option.elim_some]
          cases s.1.1.prevDP.getD prevIdx none <;> rfl)
  refine (foldlWith_spec (encIn := encDPEntryCtx) (encA := encUnary) (encB := encDPEntry)
    (encL := encList encUnary) (encP := encDPEntryCtx)
    (par := id) (list := fun x => x.cands) (init := fun _ => none) (step := stepFn)
    id' (encDPEntryCtx_cands_polyTime id') (const none) hstep
    (fun x _ acc => (encDPEntry acc).length ≤ 6 * (encDPEntryCtx x).length + 20)
    (fun _ => by simp [encDPEntry])
    (fun x _ acc j hpref hacc => ?_)
    (((PolyBounded.const 6).mul .self).add (.const 20))
    (fun _ _ _ _ h => h)).1
  have hj_mem : j ∈ x.cands := hpref.subset (by simp)
  have hj_size : j.size ≤ (encDPEntryCtx x).length := by
    have h1 := SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary)
      x.cands j hj_mem
    rw [encUnary_apply, List.length_replicate] at h1
    exact (Nat.size_le_self j).trans (h1.trans (encDPEntryCtx_cands_length_le x))
  have hcj_size : (x.c.getD j 0).natAbs.size ≤ (encDPEntryCtx x).length := by
    by_cases hjl : j < x.c.length
    · have hmem : x.c.getD j 0 ∈ x.c := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl, Option.getD_some]
        exact List.getElem_mem hjl
      have h1 := SizedListEncoding.length_elem_le (encA := encIntBin) (encL := encList encIntBin)
        x.c _ hmem
      have h2 := encDPEntryCtx_c_length_le x
      rw [length_encIntBin] at h1; omega
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hjl),
        Option.getD_none, Int.natAbs_zero, Nat.size_zero]
      exact Nat.zero_le _
  dsimp only [stepFn, id_eq]
  cases offsetEncode _ _ _ _ with
  | none => exact hacc
  | some prevIdx =>
    dsimp only
    cases hlk : x.prevDP.getD prevIdx none with
    | none => exact hacc
    | some pPrev =>
      rcases pPrev with ⟨prevW, prevSeq⟩
      dsimp only
      have hcand_len :
          (encDPEntry (some (prevW + x.c.getD j 0, j :: prevSeq))).length ≤
            6 * (encDPEntryCtx x).length + 20 := by
        have hmem_dp : some (prevW, prevSeq) ∈ x.prevDP := by
          by_cases hlt : prevIdx < x.prevDP.length
          · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
              Option.getD_some] at hlk
            rw [← hlk]; exact List.getElem_mem hlt
          · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hlt),
              Option.getD_none] at hlk
            exact absurd hlk (by simp)
        have hprev_len := (SizedListEncoding.length_elem_le (encA := encDPEntry)
          (encL := encDPTable) x.prevDP _ hmem_dp).trans (encDPEntryCtx_prevDP_length_le x)
        simp only [encDPEntry, encOption_some, List.length_cons, length_encPair,
          length_encIntBin, encList_cons, List.length_append, length_frame,
          length_encNat_eq_size] at hprev_len ⊢
        have hadd := Int.size_natAbs_add_le prevW (x.c.getD j 0)
        omega
      cases hbest : bestDPEntry acc (some (prevW + x.c.getD j 0, j :: prevSeq)) with
      | none => simp [encDPEntry]
      | some p =>
        rcases bestDPEntry_mem hbest with hl | hr
        · rw [← hl]; exact hacc
        · rw [← hr]; exact hcand_len

private def maxNatAbsList (c : List ℤ) : ℕ :=
  c.foldl (fun acc z => max acc z.natAbs) 0

private theorem natAbs_le_maxNatAbsList (c : List ℤ) {z : ℤ} (hz : z ∈ c) :
    z.natAbs ≤ maxNatAbsList c := by
  unfold maxNatAbsList
  have hgen : ∀ (l : List ℤ) (acc : ℕ),
      acc ≤ l.foldl (fun a v => max a v.natAbs) acc ∧
      ∀ v ∈ l, v.natAbs ≤ l.foldl (fun a u => max a u.natAbs) acc := by
    intro l
    induction l with
    | nil => intro acc; exact ⟨le_rfl, by simp⟩
    | cons a rest ih =>
      intro acc
      obtain ⟨h1, h2⟩ := ih (max acc a.natAbs)
      refine ⟨(le_max_left _ _).trans h1, fun v hv => ?_⟩
      rcases List.mem_cons.mp hv with rfl | hrest
      · exact (le_max_right _ _).trans h1
      · exact h2 v hrest
  exact (hgen c 0).2 z hz

private theorem maxNatAbsList_size_le (c : List ℤ) :
    (maxNatAbsList c).size ≤ (encList encIntBin c).length := by
  unfold maxNatAbsList
  have hgen : ∀ (l : List ℤ) (acc : ℕ),
      (l.foldl (fun a v => max a v.natAbs) acc).size ≤
        max acc.size (encList encIntBin l).length := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons a rest ih =>
      intro acc
      have hih := ih (max acc a.natAbs)
      have ha_sz : a.natAbs.size ≤ (encList encIntBin (a :: rest)).length := by
        have h1 := SizedListEncoding.length_elem_le (encA := encIntBin)
          (encL := encList encIntBin) (a :: rest) a (by simp)
        rw [length_encIntBin] at h1; omega
      have hrest_sz : (encList encIntBin rest).length ≤ (encList encIntBin (a :: rest)).length :=
        length_encList_sublist encIntBin (List.sublist_cons_self a rest)
      have hmax_sz : (max acc a.natAbs).size ≤ max acc.size a.natAbs.size := by
        rcases le_total acc a.natAbs with h | h
        · rw [max_eq_right h]; exact le_max_right _ _
        · rw [max_eq_left h]; exact le_max_left _ _
      simp only [List.foldl_cons]
      omega
  simpa using hgen c 0

private abbrev encMCILPPad : RawMCILP × ℕ ↪ List Bool :=
  encPair encRawMCILP encUnary

private theorem mcilpPad_delta_poly :
    ComputableInPolyTime (fun p : RawMCILP × ℕ => p.1.1.2) encMCILPPad encNat :=
  (snd encNat encNat).comp ((fst _ _).comp (fst encRawMCILP encUnary))

private theorem mcilpPad_b_poly :
    ComputableInPolyTime (fun p : RawMCILP × ℕ => p.1.2.1.1) encMCILPPad (encList encIntBin) :=
  (fst _ _).comp ((fst _ _).comp ((snd _ _).comp (fst encRawMCILP encUnary)))

private theorem mcilpPad_cols_poly :
    ComputableInPolyTime (fun p : RawMCILP × ℕ => p.1.2.1.2) encMCILPPad
      (encList (encList encIntBin)) :=
  (snd _ _).comp ((fst _ _).comp ((snd _ _).comp (fst encRawMCILP encUnary)))

private theorem mcilpPad_c_poly :
    ComputableInPolyTime (fun p : RawMCILP × ℕ => p.1.2.2.1) encMCILPPad (encList encIntBin) :=
  (fst _ _).comp ((snd _ _).comp ((snd _ _).comp (fst encRawMCILP encUnary)))

private theorem mcilpPad_part_poly :
    ComputableInPolyTime (fun p : RawMCILP × ℕ => p.1.2.2.2.1) encMCILPPad (encList encNat) :=
  (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp (fst encRawMCILP encUnary))))

private theorem mcilpPad_targets_poly :
    ComputableInPolyTime (fun p : RawMCILP × ℕ => p.1.2.2.2.2) encMCILPPad (encList encNat) :=
  (snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp (fst encRawMCILP encUnary))))

private theorem mcilpPad_dU_poly :
    ComputableInPolyTime (fun p : RawMCILP × ℕ => p.1.2.1.1.length) encMCILPPad encUnary :=
  (length_list encIntBin).comp mcilpPad_b_poly

private theorem mcilpPad_R_poly :
    ComputableInPolyTime
      (fun p : RawMCILP × ℕ => 4 * p.1.2.1.1.length * p.1.1.2 * p.1.2.2.2.2.length)
      encMCILPPad encNat :=
  binary_mul'
    (binary_mul' (binary_mul' (const 4) (unary_to_binary.comp mcilpPad_dU_poly))
      mcilpPad_delta_poly)
    (unary_to_binary.comp ((length_list encNat).comp mcilpPad_targets_poly))

private theorem mcilpPad_M_poly :
    ComputableInPolyTime
      (fun p : RawMCILP × ℕ =>
        min p.2 ((2 * (4 * p.1.2.1.1.length * p.1.1.2 * p.1.2.2.2.2.length) + 1) ^
          p.1.2.1.1.length))
      encMCILPPad encUnary :=
  binary_min_unary' (snd encRawMCILP encUnary)
    (binary_pow' (binary_add' (binary_mul' (const 2) mcilpPad_R_poly) (const 1)) mcilpPad_dU_poly)

private theorem mcilpPad_capT_poly :
    ComputableInPolyTime (fun p : RawMCILP × ℕ => p.1.2.2.2.2.map (min p.2))
      encMCILPPad (encList encNat) :=
  mapWithInput mcilpPad_targets_poly
    (unary_to_binary.comp
      (binary_min_unary' ((snd encRawMCILP encUnary).comp (fst encMCILPPad encNat))
        (snd encMCILPPad encNat)))

private theorem mcilpPad_bps_poly :
    ComputableInPolyTime
      (fun p : RawMCILP × ℕ => sortedBreakpoints (p.1.2.2.2.2.map (min p.2)))
      encMCILPPad (encList (encPair encNat encNat)) :=
  (computableInPolyTime_sortedBreakpoints_cap.comp
    (mcilpPad_targets_poly.prod (snd encRawMCILP encUnary))).of_enc_eq fun _ => rfl

private def mcilpStepOuter (p : RawMCILP × ℕ) (prevDP : List (Option (ℤ × List ℕ))) (k : ℕ) :
    List (Option (ℤ × List ℕ)) :=
  let d := p.1.2.1.1.length
  let R := 4 * d * p.1.1.2 * p.1.2.2.2.2.length
  let W := 2 * R + 1
  let M := min p.2 (W ^ d)
  let capT := p.1.2.2.2.2.map (min p.2)
  let bps := sortedBreakpoints capT
  mcilpDPStep d R M p.1.2.2.2.2.length p.1.2.1.1 p.1.2.1.2 p.1.2.2.1 p.1.2.2.2.1 capT bps prevDP k

private theorem computableInPolyTime_mcilpStepOuter :
    ComputableInPolyTime
      (fun q : ((RawMCILP × ℕ) × List (Option (ℤ × List ℕ))) × ℕ =>
        mcilpStepOuter q.1.1 q.1.2 q.2)
      (encPair (encPair encMCILPPad encDPTable) encUnary) encDPTable := by
  let encBP := encPair encNat encNat
  let encQ := encPair (encPair encMCILPPad encDPTable) encUnary
  have hp : ComputableInPolyTime
      (fun q : ((RawMCILP × ℕ) × List (Option (ℤ × List ℕ))) × ℕ => q.1.1) encQ encMCILPPad :=
    (fst encMCILPPad encDPTable).comp (fst (encPair encMCILPPad encDPTable) encUnary)
  have hdp : ComputableInPolyTime
      (fun q : ((RawMCILP × ℕ) × List (Option (ℤ × List ℕ))) × ℕ => q.1.2) encQ encDPTable :=
    (snd encMCILPPad encDPTable).comp (fst (encPair encMCILPPad encDPTable) encUnary)
  have hk : ComputableInPolyTime
      (fun q : ((RawMCILP × ℕ) × List (Option (ℤ × List ℕ))) × ℕ => q.2) encQ encUnary :=
    snd (encPair encMCILPPad encDPTable) encUnary
  have hP_B : ComputableInPolyTime (fun p : RawMCILP × ℕ => p.1.2.2.2.2.length) encMCILPPad
      encNat := unary_to_binary.comp ((length_list encNat).comp mcilpPad_targets_poly)
  have hnU : ComputableInPolyTime (fun p : RawMCILP × ℕ => p.1.2.1.2.length) encMCILPPad
      encUnary := (length_list (encList encIntBin)).comp mcilpPad_cols_poly
  have hblk : ComputableInPolyTime
      (fun q : ((RawMCILP × ℕ) × List (Option (ℤ × List ℕ))) × ℕ =>
        ((sortedBreakpoints (q.1.1.1.2.2.2.2.map (min q.1.1.2))).getD q.2 (0, 0)).1)
      encQ encNat :=
    ((fst encNat encNat).comp (listGetDWithInput (mcilpPad_bps_poly.comp hp) hk (0, 0))).of_enc_eq
      fun _ => rfl
  have hcands : ComputableInPolyTime
      (fun q : ((RawMCILP × ℕ) × List (Option (ℤ × List ℕ))) × ℕ =>
        (List.range q.1.1.1.2.1.2.length).filter fun j =>
          q.1.1.1.2.2.2.1.getD j q.1.1.1.2.2.2.2.length ==
            ((sortedBreakpoints (q.1.1.1.2.2.2.2.map (min q.1.1.2))).getD q.2 (0, 0)).1)
      encQ (encList encUnary) := by
    have hgetP : ComputableInPolyTime
        (fun qj : (((RawMCILP × ℕ) × List (Option (ℤ × List ℕ))) × ℕ) × ℕ =>
          qj.1.1.1.1.2.2.2.1.getD qj.2 qj.1.1.1.1.2.2.2.2.length)
        (encPair encQ encUnary) encNat := by
      have hpart_qj := mcilpPad_part_poly.comp (hp.comp (fst encQ encUnary))
      have hlen_part := (length_list encNat).comp hpart_qj
      have hlt := unary_lt' (snd encQ encUnary) hlen_part
      have hget0 := listGetDWithInput hpart_qj (snd encQ encUnary) 0
      exact (hlt.ite' hget0 (hP_B.comp (hp.comp (fst encQ encUnary)))).of_enc_eq fun qj =>
        congrArg encNat (by
          by_cases h : qj.2 < qj.1.1.1.1.2.2.2.1.length
          · simp [List.getD_eq_getElem?_getD, h]
          · simp [List.getD_eq_getElem?_getD, h])
    exact filterWithInput (range.comp (hnU.comp hp)) (beq hgetP (hblk.comp (fst encQ encUnary)))
  have hcPrev : ComputableInPolyTime
      (fun q : ((RawMCILP × ℕ) × List (Option (ℤ × List ℕ))) × ℕ =>
        rawLayerCenter q.1.1.1.2.1.1 (q.1.1.1.2.2.2.2.map (min q.1.1.2))
          (sortedBreakpoints (q.1.1.1.2.2.2.2.map (min q.1.1.2))) q.2)
      encQ (encList encIntBin) :=
    (computableInPolyTime_rawLayerCenterCtx.comp
      (encLayerCenterCtx_mk_polyTime (mcilpPad_b_poly.comp hp) (mcilpPad_capT_poly.comp hp)
        (mcilpPad_bps_poly.comp hp) hk)).of_enc_eq fun _ => rfl
  have hcNext : ComputableInPolyTime
      (fun q : ((RawMCILP × ℕ) × List (Option (ℤ × List ℕ))) × ℕ =>
        rawLayerCenter q.1.1.1.2.1.1 (q.1.1.1.2.2.2.2.map (min q.1.1.2))
          (sortedBreakpoints (q.1.1.1.2.2.2.2.map (min q.1.1.2))) (q.2 + 1))
      encQ (encList encIntBin) :=
    (computableInPolyTime_rawLayerCenterCtx.comp
      (encLayerCenterCtx_mk_polyTime (mcilpPad_b_poly.comp hp) (mcilpPad_capT_poly.comp hp)
        (mcilpPad_bps_poly.comp hp) (unary_add' hk (const 1)))).of_enc_eq fun _ => rfl
  have hqi_q := fst encQ encUnary
  have hqi_p := hp.comp hqi_q
  have hctx : ComputableInPolyTime
      (fun qi : (((RawMCILP × ℕ) × List (Option (ℤ × List ℕ))) × ℕ) × ℕ =>
        (⟨qi.1.1.1.1.2.1.1.length,
          4 * qi.1.1.1.1.2.1.1.length * qi.1.1.1.1.1.2 * qi.1.1.1.1.2.2.2.2.length,
          qi.1.1.1.1.2.1.2, qi.1.1.1.1.2.2.1,
          rawLayerCenter qi.1.1.1.1.2.1.1 (qi.1.1.1.1.2.2.2.2.map (min qi.1.1.1.2))
            (sortedBreakpoints (qi.1.1.1.1.2.2.2.2.map (min qi.1.1.1.2))) qi.1.2,
          rawLayerCenter qi.1.1.1.1.2.1.1 (qi.1.1.1.1.2.2.2.2.map (min qi.1.1.1.2))
            (sortedBreakpoints (qi.1.1.1.1.2.2.2.2.map (min qi.1.1.1.2))) (qi.1.2 + 1),
          (List.range qi.1.1.1.1.2.1.2.length).filter fun j =>
            qi.1.1.1.1.2.2.2.1.getD j qi.1.1.1.1.2.2.2.2.length ==
              ((sortedBreakpoints (qi.1.1.1.1.2.2.2.2.map (min qi.1.1.1.2))).getD qi.1.2 (0, 0)).1,
          qi.1.1.2, qi.2⟩ : DPEntryCtx))
      (encPair encQ encUnary) encDPEntryCtx :=
    (encDPEntryCtx_mk_polyTime
      (mcilpPad_dU_poly.comp hqi_p) (mcilpPad_R_poly.comp hqi_p)
      (mcilpPad_cols_poly.comp hqi_p) (mcilpPad_c_poly.comp hqi_p)
      (hcPrev.comp hqi_q) (hcNext.comp hqi_q)
      (hcands.comp hqi_q) (hdp.comp hqi_q) (snd encQ encUnary)).of_enc_eq fun _ => rfl
  exact (mapWithInput (range.comp (mcilpPad_M_poly.comp hp))
    (computableInPolyTime_mcilpDPEntryCtx.comp hctx)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_mcilpFinalDP :
    ComputableInPolyTime
      (fun p : RawMCILP × ℕ =>
        (List.range (sortedBreakpoints (p.1.2.2.2.2.map (min p.2))).length).foldl
          (mcilpStepOuter p)
          (initMCILPDP p.1.2.1.1.length
            (4 * p.1.2.1.1.length * p.1.1.2 * p.1.2.2.2.2.length)
            (min p.2 ((2 * (4 * p.1.2.1.1.length * p.1.1.2 * p.1.2.2.2.2.length) + 1) ^
              p.1.2.1.1.length))))
      encMCILPPad encDPTable := by
  let encBP := encPair encNat encNat
  have htCap : ComputableInPolyTime
      (fun p : RawMCILP × ℕ => (sortedBreakpoints (p.1.2.2.2.2.map (min p.2))).length)
      encMCILPPad encUnary := ((length_list encBP).comp mcilpPad_bps_poly).of_enc_eq fun _ => rfl
  have hinit : ComputableInPolyTime
      (fun p : RawMCILP × ℕ =>
        initMCILPDP p.1.2.1.1.length
          (4 * p.1.2.1.1.length * p.1.1.2 * p.1.2.2.2.2.length)
          (min p.2 ((2 * (4 * p.1.2.1.1.length * p.1.1.2 * p.1.2.2.2.2.length) + 1) ^
            p.1.2.1.1.length)))
      encMCILPPad encDPTable :=
    (computableInPolyTime_initMCILPDP.comp
      ((mcilpPad_dU_poly.prod mcilpPad_R_poly).prod mcilpPad_M_poly)).of_enc_eq fun _ => rfl
  let inv := fun (p : RawMCILP × ℕ) (consumed : List ℕ) (dp : List (Option (ℤ × List ℕ))) =>
    dp.length ≤ p.2 ∧
    ∀ e ∈ dp, ∀ w revSeq, e = some (w, revSeq) →
      w.natAbs ≤ consumed.length * maxNatAbsList p.1.2.2.1 ∧
      revSeq.length ≤ consumed.length ∧
      ∀ j ∈ revSeq, j < p.1.2.1.2.length
  refine (foldlWith_spec (encIn := encMCILPPad) (encA := encUnary) (encB := encDPTable)
    (encL := encList encUnary) (encP := encMCILPPad)
    (par := id)
    (list := fun p => List.range (sortedBreakpoints (p.1.2.2.2.2.map (min p.2))).length)
    (init := fun p => initMCILPDP p.1.2.1.1.length
      (4 * p.1.2.1.1.length * p.1.1.2 * p.1.2.2.2.2.length)
      (min p.2 ((2 * (4 * p.1.2.1.1.length * p.1.1.2 * p.1.2.2.2.2.length) + 1) ^
        p.1.2.1.1.length)))
    (step := mcilpStepOuter)
    id' ((range.comp htCap).of_enc_eq fun _ => rfl) hinit computableInPolyTime_mcilpStepOuter
    inv ?_ ?_
    (size := fun p =>
      let L := (encMCILPPad p).length
      L * (2 * (1 + (2 * (L * L + L + 2) + 1 + L * L * (2 * L + 1))) + 1))
    ?_ ?_).1
  · intro p
    refine ⟨by rw [initMCILPDP_length]; exact Nat.min_le_left _ _, fun e he w revSeq hsome => ?_⟩
    rcases mem_initMCILPDP_some he hsome with ⟨rfl, rfl⟩
    simp
  · intro p consumed dp k _ ⟨_, hdp_inv⟩
    dsimp only [mcilpStepOuter, id_eq]
    rw [mcilpDPStep_eq_map]
    refine ⟨by simp, fun e he w revSeq hsome => ?_⟩
    rcases List.mem_map.mp he with ⟨idx, _, rfl⟩
    set d := p.1.2.1.1.length
    set R := 4 * d * p.1.1.2 * p.1.2.2.2.2.length
    set capT := p.1.2.2.2.2.map (min p.2)
    set bps := sortedBreakpoints capT
    set cands := (List.range p.1.2.1.2.length).filter fun j =>
      p.1.2.2.2.1.getD j p.1.2.2.2.2.length == (bps.getD k (0, 0)).1
    set cPrev := rawLayerCenter p.1.2.1.1 capT bps k
    set cNext := rawLayerCenter p.1.2.1.1 capT bps (k + 1)
    have hinner_inv : ∀ (ls : List ℕ) (acc : Option (ℤ × List ℕ)),
        (∀ j ∈ ls, j < p.1.2.1.2.length) →
        (∀ w0 s0, acc = some (w0, s0) →
          w0.natAbs ≤ (consumed.length + 1) * maxNatAbsList p.1.2.2.1 ∧
          s0.length ≤ consumed.length + 1 ∧
          ∀ j ∈ s0, j < p.1.2.1.2.length) →
        ∀ w0 s0,
          ls.foldl (fun acc j =>
            let zNext := offsetDecode d R cNext idx
            let col := p.1.2.1.2.getD j []
            let zPrev := (List.range d).map fun r => zNext.getD r 0 - col.getD r 0
            match offsetEncode d R cPrev zPrev with
            | none => acc
            | some prevIdx =>
              match dp.getD prevIdx none with
              | none => acc
              | some (prevW, prevSeq) =>
                bestDPEntry acc (some (prevW + p.1.2.2.1.getD j 0, j :: prevSeq))) acc =
            some (w0, s0) →
          w0.natAbs ≤ (consumed.length + 1) * maxNatAbsList p.1.2.2.1 ∧
          s0.length ≤ consumed.length + 1 ∧
          ∀ j ∈ s0, j < p.1.2.1.2.length := by
      intro ls
      induction ls with
      | nil => intro acc _ hacc w0 s0 hs; exact hacc w0 s0 hs
      | cons j rest ih =>
        intro acc hls hacc w0 s0 hs
        refine ih _ (fun x hx => hls x (by simp [hx])) ?_ w0 s0 hs
        intro w1 s1 hs1
        dsimp only at hs1
        cases henc : offsetEncode d R cPrev _ with
        | none => rw [henc] at hs1; exact hacc w1 s1 hs1
        | some prevIdx =>
          rw [henc] at hs1; dsimp only at hs1
          cases hlk : dp.getD prevIdx none with
          | none => rw [hlk] at hs1; exact hacc w1 s1 hs1
          | some pPrev =>
            rcases pPrev with ⟨prevW, prevSeq⟩
            rw [hlk] at hs1; dsimp only at hs1
            rcases bestDPEntry_mem hs1 with hl | hr
            · exact hacc w1 s1 hl
            · simp only [Option.some.injEq, Prod.mk.injEq] at hr
              rcases hr with ⟨rfl, rfl⟩
              have hmem_dp : some (prevW, prevSeq) ∈ dp := by
                by_cases hlt : prevIdx < dp.length
                · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
                    Option.getD_some] at hlk
                  rw [← hlk]; exact List.getElem_mem hlt
                · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hlt),
                    Option.getD_none] at hlk
                  exact absurd hlk (by simp)
              obtain ⟨hw_prev, hlen_prev, hmem_prev⟩ := hdp_inv _ hmem_dp prevW prevSeq rfl
              have hcj_le : (p.1.2.2.1.getD j 0).natAbs ≤ maxNatAbsList p.1.2.2.1 := by
                by_cases hjl : j < p.1.2.2.1.length
                · have hmem_c : p.1.2.2.1.getD j 0 ∈ p.1.2.2.1 := by
                    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl,
                      Option.getD_some]
                    exact List.getElem_mem hjl
                  exact natAbs_le_maxNatAbsList p.1.2.2.1 hmem_c
                · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hjl),
                    Option.getD_none, Int.natAbs_zero]
                  exact Nat.zero_le _
              refine ⟨?_, by simp; omega, fun x hx => ?_⟩
              · have htri := Int.natAbs_add_le prevW (p.1.2.2.1.getD j 0)
                have hmul : (consumed.length + 1) * maxNatAbsList p.1.2.2.1 =
                    consumed.length * maxNatAbsList p.1.2.2.1 + maxNatAbsList p.1.2.2.1 := by
                  ring
                omega
              · rcases List.mem_cons.mp hx with rfl | hx'
                · exact hls x (by simp)
                · exact hmem_prev x hx'
    have hcands_lt : ∀ j ∈ cands, j < p.1.2.1.2.length := fun j hj =>
      List.mem_range.mp (List.mem_filter.mp hj).1
    simpa [List.length_append] using
      hinner_inv cands none hcands_lt (fun _ _ h => by simp at h) w revSeq hsome
  · have hL : PolyBounded (fun p : RawMCILP × ℕ => (encMCILPPad p).length)
        (fun p => (encMCILPPad p).length) := .self
    have hL2 := hL.mul hL
    have h1 := ((PolyBounded.const 2).mul ((hL2.add hL).add (.const 2))).add (.const 1)
    have h2 := hL2.mul (((PolyBounded.const 2).mul hL).add (.const 1))
    exact hL.mul (((PolyBounded.const 2).mul ((PolyBounded.const 1).add (h1.add h2))).add
      (.const 1))
  · intro p consumed dp hpref ⟨hlen_dp, hdp_inv⟩
    set L := (encMCILPPad p).length
    have hpad_le : p.2 ≤ L := by
      have h := length_le_encPair_right encRawMCILP encUnary p
      rw [encUnary_apply, List.length_replicate] at h
      exact h
    have hP_le : p.1.2.2.2.2.length ≤ L :=
      (SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) _).trans
        ((length_le_encPair_right _ _ _).trans ((length_le_encPair_right _ _ _).trans
          ((length_le_encPair_right _ _ _).trans ((length_le_encPair_right _ _ _).trans
            (length_le_encPair_left _ _ _)))))
    have hn_le : p.1.2.1.2.length ≤ L :=
      (SizedListEncoding.length_le (encA := encList encIntBin)
        (encL := encList (encList encIntBin)) _).trans
        ((length_le_encPair_right _ _ _).trans ((length_le_encPair_left _ _ _).trans
          ((length_le_encPair_right _ _ _).trans (length_le_encPair_left _ _ _))))
    have hcMax_sz : (maxNatAbsList p.1.2.2.1).size ≤ L :=
      (maxNatAbsList_size_le p.1.2.2.1).trans
        ((length_le_encPair_left _ _ _).trans ((length_le_encPair_right _ _ _).trans
          ((length_le_encPair_right _ _ _).trans (length_le_encPair_left _ _ _))))
    have hcons_le : consumed.length ≤ L * L := by
      have hlen_bp := length_sortedBreakpoints (p.1.2.2.2.2.map (min p.2))
      have hsum_le : (p.1.2.2.2.2.map (min p.2)).sum ≤ p.1.2.2.2.2.length * p.2 := by
        have hgen : ∀ l : List ℕ, (l.map (min p.2)).sum ≤ l.length * p.2 := by
          intro l
          induction l with
          | nil => simp
          | cons a rest ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
            have : min p.2 a ≤ p.2 := Nat.min_le_left _ _
            omega
        exact hgen _
      have h1 : consumed.length ≤ (sortedBreakpoints (p.1.2.2.2.2.map (min p.2))).length := by
        simpa using hpref.length_le
      exact h1.trans (hlen_bp.le.trans (hsum_le.trans (Nat.mul_le_mul hP_le hpad_le)))
    have hentry_le : ∀ e ∈ dp, (encDPEntry e).length ≤
        1 + (2 * (L * L + L + 2) + 1 + L * L * (2 * L + 1)) := by
      intro e he
      cases e with
      | none => simp [encDPEntry]
      | some pe =>
        rcases pe with ⟨w, revSeq⟩
        obtain ⟨hw, hseq_len, hseq_mem⟩ := hdp_inv _ he w revSeq rfl
        have hw_sz : w.natAbs.size ≤ L * L + L := by
          have h1 := Nat.size_le_size hw
          have h2 := Nat.size_mul_le consumed.length (maxNatAbsList p.1.2.2.1)
          have h3 := (Nat.size_le_self consumed.length).trans hcons_le
          omega
        have hseq_enc : (encList encNat revSeq).length ≤ L * L * (2 * L + 1) := by
          have h1 := length_encList_le encNat revSeq (b := L) fun j hj => by
            rw [length_encNat_eq_size]
            exact (Nat.size_le_self j).trans ((hseq_mem j hj).le.trans hn_le)
          exact h1.trans (Nat.mul_le_mul_right _ (hseq_len.trans hcons_le))
        simp only [encDPEntry, encOption_some, List.length_cons, length_encPair,
          length_encIntBin]
        omega
    exact (length_encList_le encDPEntry dp hentry_le).trans
      (Nat.mul_le_mul_right _ (hlen_dp.trans hpad_le))

/-- **Polynomial-time certificate for `solveRawMCILPPad`**:
`solveRawMCILPPad` is computable in polynomial time on a multi-tape Turing machine in the binary
encoding of `raw : RawMCILP` plus the unary encoding of `pad : ℕ`. -/
theorem computableInPolyTime_solveRawMCILPPad :
    ComputableInPolyTime (fun p : RawMCILP × ℕ => solveRawMCILPPad p.1 p.2)
      (encPair encRawMCILP encUnary) (encOption (encList encNat)) := by
  let encBP := encPair encNat encNat
  let encP := encPair encIntBin (encList encNat)
  have htCap : ComputableInPolyTime
      (fun p : RawMCILP × ℕ => (sortedBreakpoints (p.1.2.2.2.2.map (min p.2))).length)
      encMCILPPad encUnary := ((length_list encBP).comp mcilpPad_bps_poly).of_enc_eq fun _ => rfl
  have hnU : ComputableInPolyTime (fun p : RawMCILP × ℕ => p.1.2.1.2.length) encMCILPPad
      encUnary := (length_list (encList encIntBin)).comp mcilpPad_cols_poly
  have hcenterT : ComputableInPolyTime
      (fun p : RawMCILP × ℕ =>
        rawLayerCenter p.1.2.1.1 (p.1.2.2.2.2.map (min p.2))
          (sortedBreakpoints (p.1.2.2.2.2.map (min p.2)))
          (sortedBreakpoints (p.1.2.2.2.2.map (min p.2))).length)
      encMCILPPad (encList encIntBin) :=
    (computableInPolyTime_rawLayerCenterCtx.comp
      (encLayerCenterCtx_mk_polyTime mcilpPad_b_poly mcilpPad_capT_poly mcilpPad_bps_poly
        htCap)).of_enc_eq fun _ => rfl
  have hencB : ComputableInPolyTime
      (fun p : RawMCILP × ℕ =>
        offsetEncode p.1.2.1.1.length
          (4 * p.1.2.1.1.length * p.1.1.2 * p.1.2.2.2.2.length)
          (rawLayerCenter p.1.2.1.1 (p.1.2.2.2.2.map (min p.2))
            (sortedBreakpoints (p.1.2.2.2.2.map (min p.2)))
            (sortedBreakpoints (p.1.2.2.2.2.map (min p.2))).length)
          p.1.2.1.1)
      encMCILPPad (encOption encNat) :=
    (computableInPolyTime_offsetEncodeCtx.comp
      (encOffsetEncodeCtx_mk_polyTime mcilpPad_dU_poly mcilpPad_R_poly hcenterT
        mcilpPad_b_poly)).of_enc_eq fun _ => rfl
  have hfin_lk : ComputableInPolyTime
      (fun pi : (RawMCILP × ℕ) × ℕ =>
        let p := pi.1
        (((List.range (sortedBreakpoints (p.1.2.2.2.2.map (min p.2))).length).foldl
            (mcilpStepOuter p)
            (initMCILPDP p.1.2.1.1.length
              (4 * p.1.2.1.1.length * p.1.1.2 * p.1.2.2.2.2.length)
              (min p.2 ((2 * (4 * p.1.2.1.1.length * p.1.1.2 * p.1.2.2.2.2.length) + 1) ^
                p.1.2.1.1.length)))).getD pi.2 none).elim none
          fun pr => some ((List.range p.1.2.1.2.length).map fun j => pr.2.count j))
      (encPair encMCILPPad encNat) (encOption (encList encNat)) := by
    let encPN := encPair encMCILPPad encNat
    let encPNP := encPair encPN encP
    have hlk := listGetD_binary (encA := encDPEntry) none
      (computableInPolyTime_mcilpFinalDP.comp (fst encMCILPPad encNat)) (snd encMCILPPad encNat)
    have hcnts : ComputableInPolyTime
        (fun pip : ((RawMCILP × ℕ) × ℕ) × (ℤ × List ℕ) =>
          some ((List.range pip.1.1.1.2.1.2.length).map fun j => pip.2.2.count j))
        encPNP (encOption (encList encNat)) := by
      have hrange := range.comp (hnU.comp ((fst encMCILPPad encNat).comp (fst encPN encP)))
      have hseq := (snd encIntBin (encList encNat)).comp
        ((snd encPN encP).comp (fst encPNP encUnary))
      have hcnt_elem : ComputableInPolyTime
          (fun x : (((RawMCILP × ℕ) × ℕ) × (ℤ × List ℕ)) × ℕ => x.1.2.2.count x.2)
          (encPair encPNP encUnary) encNat :=
        (unary_to_binary.comp
          (countWithInput hseq (unary_to_binary.comp (snd encPNP encUnary)))).of_enc_eq fun _ => rfl
      have hmap := mapWithInput (f := fun (pip : ((RawMCILP × ℕ) × ℕ) × (ℤ × List ℕ)) (j : ℕ) =>
          pip.2.2.count j) hrange hcnt_elem
      exact ((optionSome (encList encNat)).comp hmap).of_enc_eq fun _ => rfl
    exact optionElimWithInput
      (body := fun (pi : (RawMCILP × ℕ) × ℕ) (pr : ℤ × List ℕ) =>
        some ((List.range pi.1.1.2.1.2.length).map fun j => pr.2.count j))
      hlk (const none) hcnts
  have helim := optionElimWithInput
    (body := fun (p : RawMCILP × ℕ) (idxB : ℕ) =>
      (((List.range (sortedBreakpoints (p.1.2.2.2.2.map (min p.2))).length).foldl
          (mcilpStepOuter p)
          (initMCILPDP p.1.2.1.1.length
            (4 * p.1.2.1.1.length * p.1.1.2 * p.1.2.2.2.2.length)
            (min p.2 ((2 * (4 * p.1.2.1.1.length * p.1.1.2 * p.1.2.2.2.2.length) + 1) ^
              p.1.2.1.1.length)))).getD idxB none).elim none
        fun pr => some ((List.range p.1.2.1.2.length).map fun j => pr.2.count j))
    hencB (const none) hfin_lk
  exact helim.of_enc_eq fun p =>
    congrArg (encOption (encList encNat)) (by
      rw [solveRawMCILPPad_eq_elim]
      rfl)

end Papers.arxiv_2501_04859
