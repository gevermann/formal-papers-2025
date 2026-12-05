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
public import Papers.arxiv_2501_04859.ModIP
public import Papers.arxiv_2501_04859.ModIPPoly
public import Papers.arxiv_2501_04859.ConfigILP
public import Papers.arxiv_2501_04859.ConfigILPPoly
public import Papers.arxiv_2501_04859.MultiwaySolver
public import Papers.arxiv_2501_04859.MakespanCheck
public import Papers.arxiv_2501_04859.Makespan
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Certificates for Padded Makespan Solvers (`MakespanCheck.lean`, `Makespan.lean`)

This module proves `Turing.MultiTapeTM.ComputableInPolyTime` for:
* the dummy-job column stripper `stripDummyCol` and threshold feasibility oracle
  `rawCheckHMThresholdPad` (`main.tex:598-611`);
* the weighted-median exact rational binary search (`ratLe`, `wmPickMedian`, `wmStep`,
  `solveRawHighMultPad`, `solveRawUniformPad`, `main.tex:597-635`);
* the natural-encoding `mod-IP(a)`-to-Multiway-Partitioning procedure `rawModIPToPartition`
  (`main.tex:363-372`).

## Main definitions

* `Papers.arxiv_2501_04859.CheckHMArgs`, `Papers.arxiv_2501_04859.encCheckHMArgs`: argument
  bundle and encoding for `rawCheckHMThresholdPad`.
* `Papers.arxiv_2501_04859.encWMState`: multi-tape TM encoding of `WMState`.
* `Papers.arxiv_2501_04859.rawModIPToPartition`: polynomial-time natural-encoding `mod-IP(a)`
  partition constructor (**Theorem 5**, `main.tex:363-372`).

## Main results

* `Papers.arxiv_2501_04859.computableInPolyTime_rawCheckHMThresholdPad`
* `Papers.arxiv_2501_04859.computableInPolyTime_wmStep`
* `Papers.arxiv_2501_04859.computableInPolyTime_solveRawHighMultPad`
* `Papers.arxiv_2501_04859.computableInPolyTime_solveRawUniformPad`
* `Papers.arxiv_2501_04859.computableInPolyTime_rawModIPToPartition`
-/

public section

namespace Papers.arxiv_2501_04859

open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-! ### 1. Polynomial-Time Certificates for `stripDummyCol` and `rawCheckHMThresholdPad` -/

private theorem length_encNat_eq_size (n : ℕ) : (encNat n).length = n.size := by
  simp [encNat_apply, Nat.size_eq_bits_len]

private theorem length_encList_le_of_le (l₁ l₂ : List ℕ) (hlen : l₁.length = l₂.length)
    (hle : ∀ i (h1 : i < l₁.length) (h2 : i < l₂.length), l₁[i] ≤ l₂[i]) :
    (encList encNat l₁).length ≤ (encList encNat l₂).length := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact le_rfl
    | cons _ _ => simp at hlen
  | cons a t₁ ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons b t₂ =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [length_encList_cons, length_encList_cons]
      have h0 : a ≤ b := hle 0 (by simp) (by simp)
      have hsz : (encNat a).length ≤ (encNat b).length := by
        rw [length_encNat_eq_size, length_encNat_eq_size]
        exact Nat.size_le_size h0
      have hrec := ih t₂ hlen fun i h1 h2 =>
        hle (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
      omega

private def stripStep (p : List (List ℕ) × (ℕ × ℕ)) (acc : List (List ℕ) × ℕ)
    (row : List ℕ) : List (List ℕ) × ℕ :=
  let cur := row.getD p.2.1 0
  let take := min cur acc.2
  let row' := (List.range row.length).map fun k =>
    if k == p.2.1 then cur - take else row.getD k 0
  (acc.1 ++ [row'], acc.2 - take)

/-- `stripDummyCol` is polynomial-time with unary column index `colIdx`. -/
theorem computableInPolyTime_stripDummyCol :
    ComputableInPolyTime (fun p : List (List ℕ) × (ℕ × ℕ) => stripDummyCol p.1 p.2.1 p.2.2)
      (encPair encHMSchedule (encPair encUnary encNat)) encHMSchedule := by
  let encIn := encPair encHMSchedule (encPair encUnary encNat)
  let encSt := encPair encHMSchedule encNat
  let encStepIn := encPair (encPair encIn encSt) (encList encNat)
  have hmat : ComputableInPolyTime (fun p : List (List ℕ) × (ℕ × ℕ) => p.1) encIn encHMSchedule :=
    fst _ _
  have hcol : ComputableInPolyTime (fun p : List (List ℕ) × (ℕ × ℕ) => p.2.1) encIn encUnary :=
    (fst encUnary encNat).comp (snd _ _)
  have hdummy : ComputableInPolyTime (fun p : List (List ℕ) × (ℕ × ℕ) => p.2.2) encIn encNat :=
    (snd encUnary encNat).comp (snd _ _)
  have hstep : ComputableInPolyTime
      (fun q : ((List (List ℕ) × (ℕ × ℕ)) × (List (List ℕ) × ℕ)) × List ℕ =>
        stripStep q.1.1 q.1.2 q.2)
      encStepIn encSt := by
    have hP : ComputableInPolyTime (fun q => q.1.1) encStepIn encIn :=
      (fst encIn encSt).comp (fst _ _)
    have haccM : ComputableInPolyTime (fun q => q.1.2.1) encStepIn encHMSchedule :=
      (fst encHMSchedule encNat).comp ((snd encIn encSt).comp (fst _ _))
    have haccD : ComputableInPolyTime (fun q => q.1.2.2) encStepIn encNat :=
      (snd encHMSchedule encNat).comp ((snd encIn encSt).comp (fst _ _))
    have hrow : ComputableInPolyTime (fun q => q.2) encStepIn (encList encNat) := snd _ _
    have hcol' := hcol.comp hP
    have hcur := listGetDWithInput hrow hcol' 0
    have htake := poly_binary_min' hcur haccD
    have hnewRow : ComputableInPolyTime
        (fun q : ((List (List ℕ) × (ℕ × ℕ)) × (List (List ℕ) × ℕ)) × List ℕ =>
          (List.range q.2.length).map fun k =>
            if k == q.1.1.2.1 then q.2.getD q.1.1.2.1 0 - min (q.2.getD q.1.1.2.1 0) q.1.2.2
            else q.2.getD k 0)
        encStepIn (encList encNat) :=
      mapWithInput
        (f := fun q k =>
          if k == q.1.1.2.1 then q.2.getD q.1.1.2.1 0 - min (q.2.getD q.1.1.2.1 0) q.1.2.2
          else q.2.getD k 0)
        (range.comp ((length_list encNat).comp hrow))
        (((unary_beq (snd encStepIn encUnary) (hcol'.comp (fst encStepIn encUnary))).ite'
          (binary_sub' (hcur.comp (fst encStepIn encUnary)) (htake.comp (fst encStepIn encUnary)))
          (listGetDWithInput (hrow.comp (fst encStepIn encUnary))
            (snd encStepIn encUnary) 0)).of_enc_eq fun _ => rfl)
    have hnil : ComputableInPolyTime
        (fun _ : ((List (List ℕ) × (ℕ × ℕ)) × (List (List ℕ) × ℕ)) × List ℕ =>
          ([] : List (List ℕ)))
        encStepIn encHMSchedule := const []
    have happ := (listAppend (encList encNat)).comp
      (haccM.prod ((cons (encList encNat)).comp (hnewRow.prod hnil)))
    exact (happ.prod (binary_sub' haccD htake)).of_enc_eq fun q => congrArg encSt (by
      unfold stripStep; rfl)
  have hnil0 : ComputableInPolyTime (fun _ : List (List ℕ) × (ℕ × ℕ) => ([] : List (List ℕ)))
      encIn encHMSchedule := const []
  have hinit : ComputableInPolyTime
      (fun p : List (List ℕ) × (ℕ × ℕ) => (([] : List (List ℕ)), p.2.2)) encIn encSt :=
    hnil0.prod hdummy
  have hL : PolyBounded (fun p => (encIn p).length) (fun p => (encIn p).length) := .self
  have hsize : PolyBounded (fun p => (encIn p).length)
      (fun p => 2 * ((encIn p).length * (2 * (encIn p).length + 1)) + 1 + (encIn p).length) :=
    (((PolyBounded.const 2).mul (hL.mul (((PolyBounded.const 2).mul hL).add (.const 1)))).add
      (.const 1)).add hL
  have hfold := (foldlWith_spec (encIn := encIn) (encP := encIn) (encA := encList encNat)
    (encB := encSt) (encL := encList (encList encNat)) (step := stripStep)
    id' hmat hinit hstep
    (fun p consumed st =>
      st.2 ≤ p.2.2 ∧
      (encList (encList encNat) st.1).length ≤ consumed.length * (2 * (encIn p).length + 1))
    (fun _ => ⟨le_rfl, by simp⟩)
    (fun p consumed st row hpref ⟨hrem, hacc⟩ => by
      dsimp only [stripStep]
      have hrow_mem : row ∈ p.1 := hpref.subset (by simp)
      have hrow_le : (encList encNat row).length ≤ (encIn p).length :=
        (length_le_encList_of_mem (encList encNat) hrow_mem).trans
          (length_le_encPair_left encHMSchedule (encPair encUnary encNat) p)
      set row' := (List.range row.length).map fun k =>
        if k == p.2.1 then row.getD p.2.1 0 - min (row.getD p.2.1 0) st.2 else row.getD k 0
      have hrow'_le : (encList encNat row').length ≤ (encList encNat row).length := by
        refine length_encList_le_of_le row' row (by simp [row']) fun i h1 h2 => ?_
        simp only [row', List.getElem_map, List.getElem_range]
        by_cases hik : i = p.2.1
        · subst hik
          simp only [beq_self_eq_true, ↓reduceIte, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem h2, Option.getD_some]
          exact Nat.sub_le _ _
        · simp only [beq_eq_false_iff_ne.mpr hik, Bool.false_eq_true, ↓reduceIte,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
          exact le_rfl
      refine ⟨(Nat.sub_le _ _).trans hrem, ?_⟩
      rw [length_encList_append, length_encList_cons, List.length_append, List.length_singleton]
      simp only [encList_nil, List.length_nil]
      have hmul : (consumed.length + 1) * (2 * (encIn p).length + 1) =
          consumed.length * (2 * (encIn p).length + 1) + (2 * (encIn p).length + 1) := by ring
      omega)
    hsize
    (fun p consumed st hpref ⟨hrem, hacc⟩ => by
      have hdummy_le : (encNat p.2.2).length ≤ (encIn p).length :=
        (length_le_encPair_right encUnary encNat p.2).trans
          (length_le_encPair_right encHMSchedule (encPair encUnary encNat) p)
      have hst2_le : (encNat st.2).length ≤ (encIn p).length := by
        rw [length_encNat_eq_size] at hdummy_le ⊢
        exact (Nat.size_le_size hrem).trans hdummy_le
      have hcons_le : consumed.length ≤ (encIn p).length :=
        (hpref.length_le.trans
          (SizedListEncoding.length_le (encA := encList encNat)
            (encL := encList (encList encNat)) p.1)).trans
          (length_le_encPair_left encHMSchedule (encPair encUnary encNat) p)
      rw [length_encPair, length_encHMSchedule]
      have hmul := Nat.mul_le_mul_right (2 * (encIn p).length + 1) hcons_le
      omega)).1
  exact ((fst encHMSchedule encNat).comp hfold).of_enc_eq fun p => congrArg encHMSchedule (by
    rw [stripDummyCol_eq_foldl]; rfl)

/-- Argument bundle `(((ps, mults), speeds), ((num, den), pad))` for `rawCheckHMThresholdPad`. -/
abbrev CheckHMArgs : Type :=
  ((List ℕ × List ℕ) × List ℕ) × ((ℕ × ℕ) × ℕ)

/-- Canonical multi-tape TM encoding of `CheckHMArgs` (`pad` in unary). -/
abbrev encCheckHMArgs : CheckHMArgs ↪ List Bool :=
  encPair (encPair (encPair (encList encNat) (encList encNat)) (encList encNat))
    (encPair (encPair encNat encNat) encUnary)

private def checkHMBranchIn (x : CheckHMArgs) (Ts : List ℕ) (dummy idx1 : ℕ) :
    Option (List (List ℕ)) :=
  let mults' := (List.range x.1.1.2.length).map fun k =>
    if k == idx1 then x.1.1.2.getD k 0 + dummy else x.1.1.2.getD k 0
  match solveRawHMPartitionPad x.1.1.1 mults' Ts x.2.2 with
  | none => none
  | some mat => some (stripDummyCol mat idx1 dummy)

private def checkHMBranchOut (x : CheckHMArgs) (Ts : List ℕ) (dummy : ℕ) :
    Option (List (List ℕ)) :=
  match solveRawHMPartitionPad (x.1.1.1 ++ [1]) (x.1.1.2 ++ [dummy]) Ts x.2.2 with
  | none => none
  | some mat => some (mat.map fun row => row.take x.1.1.1.length)

/-- **Dummy-Job Threshold Feasibility Oracle (`main.tex:598-611`)** is polynomial-time on
`CheckHMArgs`. -/
theorem computableInPolyTime_rawCheckHMThresholdPad :
    ComputableInPolyTime
      (fun x : CheckHMArgs =>
        rawCheckHMThresholdPad x.1.1.1 x.1.1.2 x.1.2 x.2.1.1 x.2.1.2 x.2.2)
      encCheckHMArgs (encOption encHMSchedule) := by
  let encX := encCheckHMArgs
  have hps : ComputableInPolyTime (fun x : CheckHMArgs => x.1.1.1) encX (encList encNat) :=
    (fst _ _).comp ((fst _ _).comp (fst _ _))
  have hmults : ComputableInPolyTime (fun x : CheckHMArgs => x.1.1.2) encX (encList encNat) :=
    (snd _ _).comp ((fst _ _).comp (fst _ _))
  have hspeeds : ComputableInPolyTime (fun x : CheckHMArgs => x.1.2) encX (encList encNat) :=
    (snd _ _).comp (fst _ _)
  have hnum : ComputableInPolyTime (fun x : CheckHMArgs => x.2.1.1) encX encNat :=
    (fst _ _).comp ((fst _ _).comp (snd _ _))
  have hden : ComputableInPolyTime (fun x : CheckHMArgs => x.2.1.2) encX encNat :=
    (snd _ _).comp ((fst _ _).comp (snd _ _))
  have hpad : ComputableInPolyTime (fun x : CheckHMArgs => x.2.2) encX encUnary :=
    (snd _ _).comp (snd _ _)
  have hlenPsU := (length_list encNat).comp hps
  have hlenMultsU := (length_list encNat).comp hmults
  have hguard1 : ComputableInPolyTime
      (fun x : CheckHMArgs =>
        x.1.1.1.isEmpty || x.1.2.isEmpty || (x.2.1.2 == 0) ||
          (x.1.1.1.length != x.1.1.2.length))
      encX encBool :=
    bool_or'
      (bool_or'
        (bool_or' ((listIsEmpty' encNat).comp hps) ((listIsEmpty' encNat).comp hspeeds))
        (poly_binary_beq' hden (const 0)))
      (bne (unary_to_binary.comp hlenPsU) (unary_to_binary.comp hlenMultsU))
  have hP := computableInPolyTime_dotNat.comp (hps.prod hmults)
  have hTs : ComputableInPolyTime
      (fun x : CheckHMArgs =>
        x.1.2.map fun s => min ((s * x.2.1.1) / x.2.1.2) (dotNat x.1.1.1 x.1.1.2))
      encX (encList encNat) :=
    mapWithInput
      (f := fun (x : CheckHMArgs) s => min ((s * x.2.1.1) / x.2.1.2) (dotNat x.1.1.1 x.1.1.2))
      hspeeds
      ((poly_binary_min'
        (binary_div'
          (binary_mul.comp ((snd encX encNat).prod (hnum.comp (fst encX encNat))))
          (hden.comp (fst encX encNat)))
        (hP.comp (fst encX encNat))).of_enc_eq fun _ => rfl)
  have hsumT := binary_sum.comp hTs
  have hguard2 := binary_lt' hsumT hP
  have hdummy := binary_sub' hsumT hP
  have hfind1 := findWithInput
    (test := fun (x : CheckHMArgs) k => x.1.1.1.getD k 0 == 1)
    (range.comp hlenPsU)
    ((poly_binary_beq'
      (listGetDWithInput (hps.comp (fst encX encUnary)) (snd encX encUnary) 0)
      (const 1)).of_enc_eq fun _ => rfl)
  have hidx1 : ComputableInPolyTime
      (fun x : CheckHMArgs =>
        (((List.range x.1.1.1.length).find? fun k => x.1.1.1.getD k 0 == 1).getD x.1.1.1.length))
      encX encUnary :=
    optionGetDWithInput hfind1 hlenPsU
  -- Bundle `(x, (Ts, (dummy, idx1)))` once so both branches stay compact and fast.
  let encB := encPair encX (encPair (encList encNat) (encPair encNat encUnary))
  have hpack : ComputableInPolyTime
      (fun x : CheckHMArgs =>
        let P := dotNat x.1.1.1 x.1.1.2
        let Ts := x.1.2.map fun s => min ((s * x.2.1.1) / x.2.1.2) P
        let dummy := Ts.sum - P
        let idx1 :=
          (((List.range x.1.1.1.length).find? fun k => x.1.1.1.getD k 0 == 1).getD x.1.1.1.length)
        (x, (Ts, (dummy, idx1))))
      encX encB :=
    (id'.prod (hTs.prod (hdummy.prod hidx1))).of_enc_eq fun _ => rfl
  have hbranchIn : ComputableInPolyTime
      (fun q : CheckHMArgs × (List ℕ × (ℕ × ℕ)) => checkHMBranchIn q.1 q.2.1 q.2.2.1 q.2.2.2)
      encB (encOption encHMSchedule) := by
    have hX : ComputableInPolyTime (fun q => q.1) encB encX := fst _ _
    have hTs' : ComputableInPolyTime (fun q => q.2.1) encB (encList encNat) :=
      (fst _ _).comp (snd _ _)
    have hdum' : ComputableInPolyTime (fun q => q.2.2.1) encB encNat :=
      (fst _ _).comp ((snd _ _).comp (snd _ _))
    have hidx' : ComputableInPolyTime (fun q => q.2.2.2) encB encUnary :=
      (snd _ _).comp ((snd _ _).comp (snd _ _))
    have hmults' : ComputableInPolyTime
        (fun q : CheckHMArgs × (List ℕ × (ℕ × ℕ)) =>
          (List.range q.1.1.1.2.length).map fun k =>
            if k == q.2.2.2 then q.1.1.1.2.getD k 0 + q.2.2.1 else q.1.1.1.2.getD k 0)
        encB (encList encNat) :=
      mapWithInput
        (f := fun q k =>
          if k == q.2.2.2 then q.1.1.1.2.getD k 0 + q.2.2.1 else q.1.1.1.2.getD k 0)
        (range.comp (hlenMultsU.comp hX))
        (((unary_beq (snd encB encUnary) (hidx'.comp (fst encB encUnary))).ite'
          (binary_add'
            (listGetDWithInput (hmults.comp (hX.comp (fst encB encUnary)))
              (snd encB encUnary) 0)
            (hdum'.comp (fst encB encUnary)))
          (listGetDWithInput (hmults.comp (hX.comp (fst encB encUnary)))
            (snd encB encUnary) 0)).of_enc_eq fun _ => rfl)
    have hsol := computableInPolyTime_solveRawHMPartitionPad.comp
      ((((hps.comp hX).prod hmults').prod hTs').prod (hpad.comp hX))
    have hstrip : ComputableInPolyTime
        (fun r : (CheckHMArgs × (List ℕ × (ℕ × ℕ))) × List (List ℕ) =>
          stripDummyCol r.2 r.1.2.2.2 r.1.2.2.1)
        (encPair encB encHMSchedule) encHMSchedule :=
      (computableInPolyTime_stripDummyCol.comp
        ((snd encB encHMSchedule).prod
          ((hidx'.comp (fst encB encHMSchedule)).prod
            (hdum'.comp (fst encB encHMSchedule))))).of_enc_eq fun _ => rfl
    exact (optionMapWithInput
      (f := fun (q : CheckHMArgs × (List ℕ × (ℕ × ℕ))) mat => stripDummyCol mat q.2.2.2 q.2.2.1)
      hsol hstrip).of_enc_eq fun q => congrArg (encOption encHMSchedule) (by
        unfold checkHMBranchIn
        dsimp only [Function.comp_def]
        cases solveRawHMPartitionPad q.1.1.1.1
          ((List.range q.1.1.1.2.length).map fun k =>
            if k == q.2.2.2 then q.1.1.1.2.getD k 0 + q.2.2.1 else q.1.1.1.2.getD k 0)
          q.2.1 q.1.2.2 <;> rfl)
  have hbranchOut : ComputableInPolyTime
      (fun q : CheckHMArgs × (List ℕ × (ℕ × ℕ)) => checkHMBranchOut q.1 q.2.1 q.2.2.1)
      encB (encOption encHMSchedule) := by
    have hX : ComputableInPolyTime (fun q => q.1) encB encX := fst _ _
    have hTs' : ComputableInPolyTime (fun q => q.2.1) encB (encList encNat) :=
      (fst _ _).comp (snd _ _)
    have hdum' : ComputableInPolyTime (fun q => q.2.2.1) encB encNat :=
      (fst _ _).comp ((snd _ _).comp (snd _ _))
    have honeL : ComputableInPolyTime (fun _ : CheckHMArgs × (List ℕ × (ℕ × ℕ)) => ([1] : List ℕ))
        encB (encList encNat) := const [1]
    have hnilL : ComputableInPolyTime (fun _ : CheckHMArgs × (List ℕ × (ℕ × ℕ)) => ([] : List ℕ))
        encB (encList encNat) := const []
    have hps' := (listAppend encNat).comp ((hps.comp hX).prod honeL)
    have hmults' := (listAppend encNat).comp
      ((hmults.comp hX).prod ((cons encNat).comp (hdum'.prod hnilL)))
    have hsol := computableInPolyTime_solveRawHMPartitionPad.comp
      (((hps'.prod hmults').prod hTs').prod (hpad.comp hX))
    have htakeMap : ComputableInPolyTime
        (fun r : (CheckHMArgs × (List ℕ × (ℕ × ℕ))) × List (List ℕ) =>
          r.2.map fun row => row.take r.1.1.1.1.1.length)
        (encPair encB encHMSchedule) encHMSchedule :=
      mapWithInput
        (f := fun (r : (CheckHMArgs × (List ℕ × (ℕ × ℕ))) × List (List ℕ)) (row : List ℕ) =>
          row.take r.1.1.1.1.1.length)
        (snd encB encHMSchedule)
        (listTakeWithInput (snd (encPair encB encHMSchedule) (encList encNat))
          (hlenPsU.comp (hX.comp ((fst encB encHMSchedule).comp
            (fst (encPair encB encHMSchedule) (encList encNat))))))
    exact (optionMapWithInput
      (f := fun (q : CheckHMArgs × (List ℕ × (ℕ × ℕ))) mat =>
        mat.map fun row => row.take q.1.1.1.1.length)
      hsol htakeMap).of_enc_eq fun q => congrArg (encOption encHMSchedule) (by
        unfold checkHMBranchOut
        dsimp only [Function.comp_def]
        cases solveRawHMPartitionPad (q.1.1.1.1 ++ [1]) (q.1.1.1.2 ++ [q.2.2.1]) q.2.1 q.1.2.2 <;>
          rfl)
  have hcondIdx : ComputableInPolyTime
      (fun q : CheckHMArgs × (List ℕ × (ℕ × ℕ)) => decide (q.2.2.2 < q.1.1.1.1.length))
      encB encBool :=
    binary_lt'
      (unary_to_binary.comp ((snd encNat encUnary).comp ((snd _ _).comp (snd _ _))))
      (unary_to_binary.comp (hlenPsU.comp (fst _ _)))
  have hbody := (hcondIdx.ite' hbranchIn hbranchOut).comp hpack
  have hnoneX : ComputableInPolyTime
      (fun _ : CheckHMArgs => (none : Option (List (List ℕ))))
      encX (encOption encHMSchedule) := const none
  exact (hguard1.ite' hnoneX (hguard2.ite' hnoneX hbody)).of_enc_eq fun x =>
    congrArg (encOption encHMSchedule) (by
      rw [rawCheckHMThresholdPad_eq_ite]
      dsimp only [Function.comp_def]
      cases h1 :
          (x.1.1.1.isEmpty || x.1.2.isEmpty || (x.2.1.2 == 0) ||
            (x.1.1.1.length != x.1.1.2.length))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases h2 :
            (x.1.2.map fun s => min (s * x.2.1.1 / x.2.1.2) (dotNat x.1.1.1 x.1.1.2)).sum <
              dotNat x.1.1.1 x.1.1.2
        · simp [h2]
        · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
          rw [find_range_eq_idxOf]
          by_cases h3 : x.1.1.1.idxOf 1 < x.1.1.1.length
          · simp only [h3, decide_true, ↓reduceIte, checkHMBranchIn]; rfl
          · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte, checkHMBranchOut]; rfl
      · simp only [↓reduceIte])

/-! ### 2. Polynomial-Time Certificates for Weighted-Median Binary Search (`Makespan.lean`) -/

/-- Canonical multi-tape TM encoding of `WMState`. -/
abbrev encWMState : WMState ↪ List Bool :=
  encPair (encList (encPair encNat encNat)) (encPair (encPair encNat encNat) encHMSchedule)

/-- `ratLe` is polynomial-time on binary rational pairs. -/
theorem computableInPolyTime_ratLe :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => ratLe p.1 p.2)
      (encPair (encPair encNat encNat) (encPair encNat encNat)) encBool := by
  let encP := encPair (encPair encNat encNat) (encPair encNat encNat)
  have ha1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.1) encP encNat :=
    (fst encNat encNat).comp (fst _ _)
  have ha2 : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.2) encP encNat :=
    (snd encNat encNat).comp (fst _ _)
  have hb1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.1) encP encNat :=
    (fst encNat encNat).comp (snd _ _)
  have hb2 : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.2) encP encNat :=
    (snd encNat encNat).comp (snd _ _)
  exact (poly_binary_le' (binary_mul.comp (ha1.prod hb2))
    (binary_mul.comp (hb1.prod ha2))).of_enc_eq fun _ => rfl

private def wmMedianTest (p : List ((ℕ × ℕ) × ℕ) × ℕ) (c : (ℕ × ℕ) × ℕ) : Bool :=
  let wLe := ((p.1.filter fun c' => ratLe c'.1 c.1).map Prod.snd).sum
  let wGe := ((p.1.filter fun c' => ratLe c.1 c'.1).map Prod.snd).sum
  decide (p.2 ≤ 2 * wLe) && decide (p.2 ≤ 2 * wGe)

/-- `wmPickMedian` is polynomial-time on `(cands, totalW)`. -/
theorem computableInPolyTime_wmPickMedian :
    ComputableInPolyTime (fun p : List ((ℕ × ℕ) × ℕ) × ℕ => wmPickMedian p.1 p.2)
      (encPair (encList (encPair (encPair encNat encNat) encNat)) encNat)
      (encOption (encPair encNat encNat)) := by
  let encCand := encPair (encPair encNat encNat) encNat
  let encIn := encPair (encList encCand) encNat
  let encInC := encPair encIn encCand
  have hcands : ComputableInPolyTime (fun p : List ((ℕ × ℕ) × ℕ) × ℕ => p.1)
      encIn (encList encCand) := fst _ _
  have htot : ComputableInPolyTime (fun p : List ((ℕ × ℕ) × ℕ) × ℕ => p.2) encIn encNat :=
    snd _ _
  have htest : ComputableInPolyTime
      (fun q : (List ((ℕ × ℕ) × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ) => wmMedianTest q.1 q.2)
      encInC encBool := by
    have hC1 : ComputableInPolyTime (fun q => q.1.1) encInC (encList encCand) :=
      hcands.comp (fst _ _)
    have hT1 : ComputableInPolyTime (fun q => q.1.2) encInC encNat :=
      htot.comp (fst _ _)
    have hcRat : ComputableInPolyTime (fun q => q.2.1) encInC (encPair encNat encNat) :=
      (fst (encPair encNat encNat) encNat).comp (snd _ _)
    have hfiltLe := filterWithInput
      (test := fun (q : (List ((ℕ × ℕ) × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ)) (c' : (ℕ × ℕ) × ℕ) =>
        ratLe c'.1 q.2.1)
      hC1
      ((computableInPolyTime_ratLe.comp
        (((fst (encPair encNat encNat) encNat).comp (snd encInC encCand)).prod
          (hcRat.comp (fst encInC encCand)))).of_enc_eq fun _ => rfl)
    have hfiltGe := filterWithInput
      (test := fun (q : (List ((ℕ × ℕ) × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ)) (c' : (ℕ × ℕ) × ℕ) =>
        ratLe q.2.1 c'.1)
      hC1
      ((computableInPolyTime_ratLe.comp
        ((hcRat.comp (fst encInC encCand)).prod
          ((fst (encPair encNat encNat) encNat).comp (snd encInC encCand)))).of_enc_eq fun _ => rfl)
    have hsumSnd : ComputableInPolyTime (fun l : List ((ℕ × ℕ) × ℕ) => (l.map Prod.snd).sum)
        (encList encCand) encNat :=
      binary_sum.comp (mapWithInput (f := fun _ (c : (ℕ × ℕ) × ℕ) => c.2) id'
        ((snd (encPair encNat encNat) encNat).comp (snd (encList encCand) encCand)))
    have hwLe := hsumSnd.comp hfiltLe
    have hwGe := hsumSnd.comp hfiltGe
    exact (poly_bool_and'
      (poly_binary_le' hT1 (binary_mul.comp ((const 2).prod hwLe)))
      (poly_binary_le' hT1 (binary_mul.comp ((const 2).prod hwGe)))).of_enc_eq fun _ => rfl
  have hgood := filterWithInput (test := wmMedianTest) hcands htest
  have hnone : ComputableInPolyTime
      (fun _ : List ((ℕ × ℕ) × ℕ) × ℕ => (none : Option (ℕ × ℕ)))
      encIn (encOption (encPair encNat encNat)) := const none
  have hhead : ComputableInPolyTime
      (fun p : List ((ℕ × ℕ) × ℕ) × ℕ =>
        some ((p.1.filter (wmMedianTest p)).headD ((0, 0), 0)).1)
      encIn (encOption (encPair encNat encNat)) :=
    (optionSome (encPair encNat encNat)).comp
      ((fst (encPair encNat encNat) encNat).comp ((headD (encA := encCand) ((0, 0), 0)).comp hgood))
  exact (((listIsEmpty' encCand).comp hgood).ite' hnone hhead).of_enc_eq fun p =>
    congrArg (encOption (encPair encNat encNat)) (by
      rw [wmPickMedian_eq_head]; rfl)

/-- Parameter bundle `(((ps, mults), speeds), (P, pad))` for `wmStep`. -/
abbrev WMParams : Type := ((List ℕ × List ℕ) × List ℕ) × (ℕ × ℕ)

/-- Canonical multi-tape TM encoding of `WMParams` (`pad` in unary). -/
abbrev encWMParams : WMParams ↪ List Bool :=
  encPair (encPair (encPair (encList encNat) (encList encNat)) (encList encNat))
    (encPair encNat encUnary)

private def wmStepSomeMat (p : WMParams × WMState) (u : ℕ × ℕ) (mat : List (List ℕ)) : WMState :=
  let speeds := p.1.1.2
  let P := p.1.2.1
  let ivs := p.2.1
  let best := p.2.2
  let ivs' := (List.range speeds.length).map fun i =>
    let iv := ivs.getD i (0, 0)
    let si := speeds.getD i 1
    (min (P + 1) iv.1, min (P + 1) (min iv.2 ((si * u.1 + u.2 - 1) / u.2)))
  let best' := if u.1 * best.1.2 < best.1.1 * u.2 then (u, mat) else best
  (ivs', best')

private def wmStepNoneMat (p : WMParams × WMState) (u : ℕ × ℕ) : WMState :=
  let speeds := p.1.1.2
  let P := p.1.2.1
  let ivs := p.2.1
  let best := p.2.2
  let ivs' := (List.range speeds.length).map fun i =>
    let iv := ivs.getD i (0, 0)
    let si := speeds.getD i 1
    (min (P + 1) (max iv.1 ((si * u.1) / u.2 + 1)), min (P + 1) iv.2)
  (ivs', best)

private def wmMedVal (q : WMParams × WMState) : Option (ℕ × ℕ) :=
  let cands := ((List.range q.1.1.2.length).filter fun i =>
    let iv := q.2.1.getD i (0, 0)
    decide (iv.1 < iv.2)).map fun i =>
    let iv := q.2.1.getD i (0, 0)
    (((iv.1 + iv.2) / 2, q.1.1.2.getD i 1), iv.2 - iv.1)
  wmPickMedian cands (cands.map Prod.snd).sum

private def wmCheckVal (r : (WMParams × WMState) × (ℕ × ℕ)) : Option (List (List ℕ)) :=
  rawCheckHMThresholdPad r.1.1.1.1.1 r.1.1.1.1.2 r.1.1.1.2 r.2.1 r.2.2 r.1.1.2.2

private def wmStepOnMed (p : WMParams × WMState) (u : ℕ × ℕ) : WMState :=
  if u.2 == 0 then p.2
  else
    match wmCheckVal (p, u) with
    | some mat => wmStepSomeMat p u mat
    | none => wmStepNoneMat p u

/-- One iteration `wmStep` of the weighted-median exact rational binary search is polynomial-time.
-/
theorem computableInPolyTime_wmStep :
    ComputableInPolyTime
      (fun q : WMParams × WMState =>
        wmStep q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2.1 q.1.2.2 q.2)
      (encPair encWMParams encWMState) encWMState := by
  let encIn := encPair encWMParams encWMState
  let encCand := encPair (encPair encNat encNat) encNat
  have hps : ComputableInPolyTime (fun q : WMParams × WMState => q.1.1.1.1)
      encIn (encList encNat) := (fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
  have hmults : ComputableInPolyTime (fun q : WMParams × WMState => q.1.1.1.2)
      encIn (encList encNat) := (snd _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
  have hspeeds : ComputableInPolyTime (fun q : WMParams × WMState => q.1.1.2)
      encIn (encList encNat) := (snd _ _).comp ((fst _ _).comp (fst _ _))
  have hP : ComputableInPolyTime (fun q : WMParams × WMState => q.1.2.1) encIn encNat :=
    (fst encNat encUnary).comp ((snd _ _).comp (fst _ _))
  have hpad : ComputableInPolyTime (fun q : WMParams × WMState => q.1.2.2) encIn encUnary :=
    (snd encNat encUnary).comp ((snd _ _).comp (fst _ _))
  have hst : ComputableInPolyTime (fun q : WMParams × WMState => q.2) encIn encWMState := snd _ _
  have hivs : ComputableInPolyTime (fun q : WMParams × WMState => q.2.1)
      encIn (encList (encPair encNat encNat)) := (fst _ _).comp hst
  have hbest : ComputableInPolyTime (fun q : WMParams × WMState => q.2.2)
      encIn (encPair (encPair encNat encNat) encHMSchedule) := (snd _ _).comp hst
  have hmU := (length_list encNat).comp hspeeds
  have hfiltI := filterWithInput
    (test := fun (q : WMParams × WMState) i =>
      let iv := q.2.1.getD i (0, 0)
      decide (iv.1 < iv.2))
    (range.comp hmU)
    ((binary_lt'
      ((fst encNat encNat).comp
        (listGetDWithInput (hivs.comp (fst encIn encUnary)) (snd encIn encUnary) (0, 0)))
      ((snd encNat encNat).comp
        (listGetDWithInput (hivs.comp (fst encIn encUnary)) (snd encIn encUnary) (0, 0)))).of_enc_eq
      fun _ => rfl)
  have hcands : ComputableInPolyTime
      (fun q : WMParams × WMState =>
        ((List.range q.1.1.2.length).filter fun i =>
          let iv := q.2.1.getD i (0, 0)
          decide (iv.1 < iv.2)).map fun i =>
          let iv := q.2.1.getD i (0, 0)
          (((iv.1 + iv.2) / 2, q.1.1.2.getD i 1), iv.2 - iv.1))
      encIn (encList encCand) := by
    let encIU := encPair encIn encUnary
    have hiv := listGetDWithInput (hivs.comp (fst encIn encUnary)) (snd encIn encUnary) (0, 0)
    have hl := (fst encNat encNat).comp hiv
    have hr := (snd encNat encNat).comp hiv
    have hmid := binary_div' (binary_add' hl hr) (const 2)
    have hsi := listGetDWithInput (hspeeds.comp (fst encIn encUnary)) (snd encIn encUnary) 1
    have hwt := binary_sub' hr hl
    exact mapWithInput
      (f := fun q i =>
        let iv := q.2.1.getD i (0, 0)
        (((iv.1 + iv.2) / 2, q.1.1.2.getD i 1), iv.2 - iv.1))
      hfiltI (((hmid.prod hsi).prod hwt).of_enc_eq fun _ => rfl)
  have htotW : ComputableInPolyTime
      (fun q : WMParams × WMState =>
        ((((List.range q.1.1.2.length).filter fun i =>
            let iv := q.2.1.getD i (0, 0)
            decide (iv.1 < iv.2)).map fun i =>
            let iv := q.2.1.getD i (0, 0)
            (((iv.1 + iv.2) / 2, q.1.1.2.getD i 1), iv.2 - iv.1)).map Prod.snd).sum)
      encIn encNat :=
    binary_sum.comp (mapWithInput (f := fun _ (c : (ℕ × ℕ) × ℕ) => c.2) hcands
      ((snd (encPair encNat encNat) encNat).comp (snd encIn encCand)))
  have hmed : ComputableInPolyTime wmMedVal encIn (encOption (encPair encNat encNat)) :=
    (computableInPolyTime_wmPickMedian.comp (hcands.prod htotW)).of_enc_eq fun _ => rfl
  let encInU := encPair encIn (encPair encNat encNat)
  have honMed : ComputableInPolyTime
      (fun r : (WMParams × WMState) × (ℕ × ℕ) => wmStepOnMed r.1 r.2)
      encInU encWMState := by
    have hQ : ComputableInPolyTime (fun r => r.1) encInU encIn := fst _ _
    have hu : ComputableInPolyTime (fun r => r.2) encInU (encPair encNat encNat) := snd _ _
    have hu1 : ComputableInPolyTime (fun r => r.2.1) encInU encNat := (fst encNat encNat).comp hu
    have hu2 : ComputableInPolyTime (fun r => r.2.2) encInU encNat := (snd encNat encNat).comp hu
    have hchk : ComputableInPolyTime wmCheckVal encInU (encOption encHMSchedule) :=
      (computableInPolyTime_rawCheckHMThresholdPad.comp
        ((((hps.comp hQ).prod (hmults.comp hQ)).prod (hspeeds.comp hQ)).prod
          ((hu1.prod hu2).prod (hpad.comp hQ)))).of_enc_eq fun _ => rfl
    have hnoneBranch : ComputableInPolyTime
        (fun r : (WMParams × WMState) × (ℕ × ℕ) => wmStepNoneMat r.1 r.2)
        encInU encWMState := by
      let encR := encPair encInU encUnary
      have hR := fst encInU encUnary
      have hi := snd encInU encUnary
      have hiv := listGetDWithInput (hivs.comp (hQ.comp hR)) hi (0, 0)
      have hl := (fst encNat encNat).comp hiv
      have hr := (snd encNat encNat).comp hiv
      have hsi := listGetDWithInput (hspeeds.comp (hQ.comp hR)) hi 1
      have hP1 := binary_add' (hP.comp (hQ.comp hR)) (const 1)
      have hlo := poly_binary_min' hP1
        (poly_binary_max' hl
          (binary_add' (binary_div' (binary_mul.comp (hsi.prod (hu1.comp hR))) (hu2.comp hR))
            (const 1)))
      have hhi := poly_binary_min' hP1 hr
      have hivs' := mapWithInput
        (f := fun (r : (WMParams × WMState) × (ℕ × ℕ)) i =>
          let iv := r.1.2.1.getD i (0, 0)
          let si := r.1.1.1.2.getD i 1
          (min (r.1.1.2.1 + 1) (max iv.1 ((si * r.2.1) / r.2.2 + 1)), min (r.1.1.2.1 + 1) iv.2))
        (range.comp (hmU.comp hQ))
        ((hlo.prod hhi).of_enc_eq fun _ => rfl)
      exact (hivs'.prod (hbest.comp hQ)).of_enc_eq fun r => congrArg encWMState (by
        unfold wmStepNoneMat; rfl)
    have hsomeBranch : ComputableInPolyTime
        (fun s : ((WMParams × WMState) × (ℕ × ℕ)) × List (List ℕ) =>
          wmStepSomeMat s.1.1 s.1.2 s.2)
        (encPair encInU encHMSchedule) encWMState := by
      let encS := encPair encInU encHMSchedule
      let encSU := encPair encS encUnary
      have hR : ComputableInPolyTime (fun s => s.1) encS encInU := fst _ _
      have hmat : ComputableInPolyTime (fun s => s.2) encS encHMSchedule := snd _ _
      have hS := fst encS encUnary
      have hi := snd encS encUnary
      have hiv := listGetDWithInput (hivs.comp (hQ.comp (hR.comp hS))) hi (0, 0)
      have hl := (fst encNat encNat).comp hiv
      have hr := (snd encNat encNat).comp hiv
      have hsi := listGetDWithInput (hspeeds.comp (hQ.comp (hR.comp hS))) hi 1
      have hP1 := binary_add' (hP.comp (hQ.comp (hR.comp hS))) (const 1)
      have hcap := binary_div'
        (binary_sub'
          (binary_add' (binary_mul.comp (hsi.prod (hu1.comp (hR.comp hS))))
            (hu2.comp (hR.comp hS)))
          (const 1))
        (hu2.comp (hR.comp hS))
      have hlo := poly_binary_min' hP1 hl
      have hhi := poly_binary_min' hP1 (poly_binary_min' hr hcap)
      have hivs' := mapWithInput
        (f := fun (s : ((WMParams × WMState) × (ℕ × ℕ)) × List (List ℕ)) i =>
          let iv := s.1.1.2.1.getD i (0, 0)
          let si := s.1.1.1.1.2.getD i 1
          (min (s.1.1.1.2.1 + 1) iv.1,
            min (s.1.1.1.2.1 + 1) (min iv.2 ((si * s.1.2.1 + s.1.2.2 - 1) / s.1.2.2))))
        (range.comp (hmU.comp (hQ.comp hR)))
        ((hlo.prod hhi).of_enc_eq fun _ => rfl)
      have hbestS := hbest.comp (hQ.comp hR)
      have hbNum := (fst encNat encNat).comp
        ((fst (encPair encNat encNat) encHMSchedule).comp hbestS)
      have hbDen := (snd encNat encNat).comp
        ((fst (encPair encNat encNat) encHMSchedule).comp hbestS)
      have hbetter := binary_lt' (binary_mul.comp ((hu1.comp hR).prod hbDen))
        (binary_mul.comp (hbNum.prod (hu2.comp hR)))
      have hbest' := hbetter.ite' ((hu.comp hR).prod hmat) hbestS
      exact (hivs'.prod hbest').of_enc_eq fun s => congrArg encWMState (by
        unfold wmStepSomeMat
        by_cases hlt : s.1.2.1 * s.1.1.2.2.1.2 < s.1.1.2.2.1.1 * s.1.2.2 <;> simp [hlt])
    have helim := optionElimWithInput
      (encA := encInU) (encB := encHMSchedule) (encC := encWMState)
      (body := fun r mat => wmStepSomeMat r.1 r.2 mat)
      hchk hnoneBranch hsomeBranch
    exact ((poly_binary_beq' hu2 (const 0)).ite' (hst.comp hQ) helim).of_enc_eq fun r =>
      congrArg encWMState (by
        unfold wmStepOnMed
        cases h0 : (r.2.2 == 0)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases wmCheckVal r <;> rfl
        · simp only [↓reduceIte]; rfl)
  exact (optionElimWithInput (encA := encIn) (encB := encPair encNat encNat) (encC := encWMState)
    (body := wmStepOnMed) hmed hst honMed).of_enc_eq fun q =>
    congrArg encWMState (by
      rw [wmStep_eq_match]
      unfold wmStepOnMed wmStepSomeMat wmStepNoneMat wmMedVal wmCheckVal
      dsimp only [Function.comp_def]
      cases wmPickMedian _ _ with
      | none => rfl
      | some u =>
        simp only [Option.elim_some]
        cases h0 : (u.2 == 0)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases rawCheckHMThresholdPad q.1.1.1.1 q.1.1.1.2 q.1.1.2 u.1 u.2 q.1.2.2 <;> rfl
        · simp only [↓reduceIte])

private theorem le_foldl_max_init (l : List ℕ) (a : ℕ) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons x rest ih =>
    simp only [List.foldl_cons]
    exact (le_max_left a x).trans (ih (max a x))

private theorem mem_le_foldl_max (l : List ℕ) (a : ℕ) {x : ℕ} (hx : x ∈ l) :
    x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simp at hx
  | cons y rest ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact (le_max_right a x).trans (le_foldl_max_init rest (max a x))
    · exact ih (max a y) hmem

private theorem getD_le_foldl_max_one (l : List ℕ) (i : ℕ) : l.getD i 1 ≤ l.foldl max 1 := by
  by_cases hi : i < l.length
  · have hget : l.getD i 1 = l[i] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rw [hget]
    exact mem_le_foldl_max l 1 (List.getElem_mem hi)
  · have hget : l.getD i 1 = 1 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)]
    rw [hget]
    exact le_foldl_max_init l 1

private theorem length_le_encOption_some {α : Type*} (enc : α ↪ List Bool) (a : α) :
    (enc a).length ≤ (encOption enc (some a)).length := by
  rw [encOption_some]
  simp

/-- **Padded High-Multiplicity Makespan Solver (`main.tex:612-635`)** is polynomial-time in
`(raw, pad)` with `pad` in unary. -/
theorem computableInPolyTime_solveRawHighMultPad :
    ComputableInPolyTime (fun p : RawHighMultInput × ℕ => solveRawHighMultPad p.1 p.2)
      (encPair encRawHighMult encUnary) (encOption encHMSchedule) := by
  let encIn := encPair encRawHighMult encUnary
  have hjt : ComputableInPolyTime (fun p : RawHighMultInput × ℕ => p.1.1)
      encIn (encList (encPair encNat encNat)) := (fst _ _).comp (fst _ _)
  have hsp : ComputableInPolyTime (fun p : RawHighMultInput × ℕ => p.1.2)
      encIn (encList encNat) := (snd _ _).comp (fst _ _)
  have hpad : ComputableInPolyTime (fun p : RawHighMultInput × ℕ => p.2) encIn encUnary := snd _ _
  have hguard : ComputableInPolyTime
      (fun p : RawHighMultInput × ℕ => p.1.1.isEmpty || p.1.2.isEmpty) encIn encBool :=
    bool_or' ((listIsEmpty' (encPair encNat encNat)).comp hjt) ((listIsEmpty' encNat).comp hsp)
  have hps : ComputableInPolyTime (fun p : RawHighMultInput × ℕ => p.1.1.map Prod.fst)
      encIn (encList encNat) :=
    mapWithInput (f := fun _ (q : ℕ × ℕ) => q.1) hjt
      ((fst encNat encNat).comp (snd encIn (encPair encNat encNat)))
  have hmults : ComputableInPolyTime (fun p : RawHighMultInput × ℕ => p.1.1.map Prod.snd)
      encIn (encList encNat) :=
    mapWithInput (f := fun _ (q : ℕ × ℕ) => q.2) hjt
      ((snd encNat encNat).comp (snd encIn (encPair encNat encNat)))
  have hdU := (length_list encNat).comp hps
  have hmU := (length_list encNat).comp hsp
  have hmB := length_list_binary' hsp
  have hP := computableInPolyTime_dotNat.comp (hps.prod hmults)
  have hP1 := binary_add' hP (const 1)
  have hpar : ComputableInPolyTime
      (fun p : RawHighMultInput × ℕ =>
        (((p.1.1.map Prod.fst, p.1.1.map Prod.snd), p.1.2),
          (dotNat (p.1.1.map Prod.fst) (p.1.1.map Prod.snd), p.2)))
      encIn encWMParams :=
    (((hps.prod hmults).prod hsp).prod (hP.prod hpad)).of_enc_eq fun _ => rfl
  have hcount : ComputableInPolyTime
      (fun p : RawHighMultInput × ℕ =>
        3 * (p.1.2.length * (dotNat (p.1.1.map Prod.fst) (p.1.1.map Prod.snd) + 1)).size)
      encIn encUnary :=
    unary_mul' (const 3) (binary_size.comp (binary_mul.comp (hmB.prod hP1)))
  have hinitIvs : ComputableInPolyTime
      (fun p : RawHighMultInput × ℕ =>
        List.replicate p.1.2.length (0, dotNat (p.1.1.map Prod.fst) (p.1.1.map Prod.snd) + 1))
      encIn (encList (encPair encNat encNat)) :=
    replicate hmU ((const 0).prod hP1)
  have hinitMat : ComputableInPolyTime
      (fun p : RawHighMultInput × ℕ =>
        (List.range p.1.2.length).map fun i =>
          if i == 0 then p.1.1.map Prod.snd else List.replicate (p.1.1.map Prod.fst).length 0)
      encIn encHMSchedule :=
    mapWithInput
      (f := fun (p : RawHighMultInput × ℕ) i =>
        if i == 0 then p.1.1.map Prod.snd else List.replicate (p.1.1.map Prod.fst).length 0)
      (range.comp hmU)
      (((unary_beq (snd encIn encUnary) (const 0)).ite'
        (hmults.comp (fst encIn encUnary))
        (replicate (hdU.comp (fst encIn encUnary)) (const 0))).of_enc_eq fun _ => rfl)
  have hinit : ComputableInPolyTime
      (fun p : RawHighMultInput × ℕ =>
        let ps := p.1.1.map Prod.fst
        let mults := p.1.1.map Prod.snd
        let P := dotNat ps mults
        let initIvs := List.replicate p.1.2.length (0, P + 1)
        let initMat := (List.range p.1.2.length).map fun i =>
          if i == 0 then mults else List.replicate ps.length 0
        ((initIvs, ((P, p.1.2.getD 0 1), initMat)) : WMState))
      encIn encWMState :=
    (hinitIvs.prod ((hP.prod (listGetDWithInput hsp (const 0) 1)).prod hinitMat)).of_enc_eq
      fun _ => rfl
  -- Polynomial output-length bound for `rawCheckHMThresholdPad`
  obtain ⟨Q, hQ⟩ := computableInPolyTime_rawCheckHMThresholdPad.polyBounded_length.exists_polynomial
  have hPMS_pb := ((hps.prod hmults).prod hsp).polyBounded_length
  have hP1_pb := hP1.polyBounded_length
  have hinitMat_pb := hinitMat.polyBounded_length
  have hL : PolyBounded (fun p : RawHighMultInput × ℕ => (encIn p).length)
      (fun p => (encIn p).length) := .self
  -- `argBound p` bounds `(encCheckHMArgs (((ps, mults), speeds), ((u1, u2), pad))).length`
  -- whenever `u1 ≤ P + 1` and `u2 ≤ speeds.foldl max 1`.
  let argBound : RawHighMultInput × ℕ → ℕ := fun p =>
    2 * (encPair (encPair (encList encNat) (encList encNat)) (encList encNat)
      ((p.1.1.map Prod.fst, p.1.1.map Prod.snd), p.1.2)).length + 1 +
      (4 * (encNat (dotNat (p.1.1.map Prod.fst) (p.1.1.map Prod.snd) + 1)).length +
        2 * ((encIn p).length + 1) + (encIn p).length + 4)
  have harg_pb : PolyBounded (fun p : RawHighMultInput × ℕ => (encIn p).length) argBound :=
    (((PolyBounded.const 2).mul hPMS_pb).add (.const 1)).add
      (((((PolyBounded.const 4).mul hP1_pb).add
        ((PolyBounded.const 2).mul (hL.add (.const 1)))).add hL).add (.const 4))
  have hQ_pb : PolyBounded (fun p : RawHighMultInput × ℕ => (encIn p).length)
      (fun p => Q.eval (argBound p)) :=
    polyBounded_eval_poly Q harg_pb
  let stSize : RawHighMultInput × ℕ → ℕ := fun p =>
    2 * ((encIn p).length *
      (6 * (encNat (dotNat (p.1.1.map Prod.fst) (p.1.1.map Prod.snd) + 1)).length + 3)) + 1 +
      (2 * (2 * (encNat (dotNat (p.1.1.map Prod.fst) (p.1.1.map Prod.snd) + 1)).length + 1 +
        ((encIn p).length + 1)) + 1 +
        ((encHMSchedule ((List.range p.1.2.length).map fun i =>
          if i == 0 then p.1.1.map Prod.snd
          else List.replicate (p.1.1.map Prod.fst).length 0)).length + Q.eval (argBound p)))
  have hstSize_pb : PolyBounded (fun p : RawHighMultInput × ℕ => (encIn p).length) stSize :=
    (((PolyBounded.const 2).mul
        (hL.mul (((PolyBounded.const 6).mul hP1_pb).add (.const 3)))).add (.const 1)).add
      ((((PolyBounded.const 2).mul
          ((((PolyBounded.const 2).mul hP1_pb).add (.const 1)).add (hL.add (.const 1)))).add
        (.const 1)).add (hinitMat_pb.add hQ_pb))
  let inv : (RawHighMultInput × ℕ) → ℕ → WMState → Prop := fun p _ st =>
    let ps := p.1.1.map Prod.fst
    let mults := p.1.1.map Prod.snd
    let P := dotNat ps mults
    let initMat := (List.range p.1.2.length).map fun i =>
      if i == 0 then mults else List.replicate ps.length 0
    st.1.length = p.1.2.length ∧
    (∀ iv ∈ st.1, iv.1 ≤ P + 1 ∧ iv.2 ≤ P + 1) ∧
    st.2.1.1 ≤ P + 1 ∧
    st.2.1.2 ≤ p.1.2.foldl max 1 ∧
    (encHMSchedule st.2.2).length ≤ (encHMSchedule initMat).length + Q.eval (argBound p)
  have hS_len : ∀ p : RawHighMultInput × ℕ,
      (encNat (p.1.2.foldl max 1)).length ≤ (encIn p).length + 1 := by
    intro p
    have hmem_or : p.1.2.foldl max 1 = 1 ∨ p.1.2.foldl max 1 ∈ p.1.2 := by
      have hgen : ∀ (l : List ℕ) (a : ℕ), l.foldl max a = a ∨ l.foldl max a ∈ l := by
        intro l; induction l with
        | nil => intro a; exact Or.inl rfl
        | cons y rest ih =>
          intro a
          simp only [List.foldl_cons]
          rcases ih (max a y) with h1 | h2
          · by_cases hlt : a < y
            · right; rw [h1, Nat.max_eq_right hlt.le]; simp
            · left; rw [h1, Nat.max_eq_left (Nat.le_of_not_lt hlt)]
          · right; simp [h2]
      exact hgen p.1.2 1
    rcases hmem_or with h1 | hmem
    · rw [h1, length_encNat_eq_size]; simp
    · exact ((length_le_encList_of_mem encNat hmem).trans
        ((length_le_encPair_right _ _ p.1).trans (length_le_encPair_left _ _ p))).trans
        (Nat.le_succ _)
  have hiter := (iterateWith_spec (encIn := encIn) (encState := encWMState) (encPar := encWMParams)
    (step := fun par st => wmStep par.1.1.1 par.1.1.2 par.1.2 par.2.1 par.2.2 st)
    hpar hcount hinit computableInPolyTime_wmStep inv
    (fun p => by
      dsimp only [inv]
      refine ⟨by simp, fun iv hiv => ?_, Nat.le_succ _, getD_le_foldl_max_one p.1.2 0,
        Nat.le_add_right _ _⟩
      have heq := (List.mem_replicate.mp hiv).2
      rw [heq]; exact ⟨Nat.zero_le _, le_rfl⟩)
    (fun p _ st _ hinv => by
      obtain ⟨hlen, hivs_le, hb1, hb2, hmat_le⟩ := hinv
      dsimp only [inv]
      rw [wmStep_eq_match]
      dsimp only
      cases hmed : wmPickMedian _ _ with
      | none => exact ⟨hlen, hivs_le, hb1, hb2, hmat_le⟩
      | some u =>
        obtain ⟨c, hc_mem, hc_eq⟩ := wmPickMedian_mem hmed
        rcases List.mem_map.mp hc_mem with ⟨i, _, rfl⟩
        have hu1_le : u.1 ≤ dotNat (p.1.1.map Prod.fst) (p.1.1.map Prod.snd) + 1 := by
          rw [← hc_eq]
          by_cases hi : i < st.1.length
          · have hget : st.1.getD i (0, 0) = st.1[i] := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
            rw [hget]
            obtain ⟨h1, h2⟩ := hivs_le st.1[i] (List.getElem_mem hi)
            dsimp only
            omega
          · have hget : st.1.getD i (0, 0) = (0, 0) := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)]
            rw [hget]; simp
        have hu2_le : u.2 ≤ p.1.2.foldl max 1 := by
          rw [← hc_eq]; exact getD_le_foldl_max_one p.1.2 i
        cases h0 : (u.2 == 0)
        · simp only [h0, Bool.false_eq_true, ↓reduceIte]
          cases hchk : rawCheckHMThresholdPad (p.1.1.map Prod.fst) (p.1.1.map Prod.snd)
              p.1.2 u.1 u.2 p.2 with
          | none =>
            refine ⟨by simp, fun iv hiv => ?_, hb1, hb2, hmat_le⟩
            rcases List.mem_map.mp hiv with ⟨j, _, rfl⟩
            exact ⟨Nat.min_le_left _ _, Nat.min_le_left _ _⟩
          | some mat =>
            refine ⟨by simp, fun iv hiv => ?_, ?_, ?_, ?_⟩
            · rcases List.mem_map.mp hiv with ⟨j, _, rfl⟩
              exact ⟨Nat.min_le_left _ _, Nat.min_le_left _ _⟩
            · split_ifs
              · exact hu1_le
              · exact hb1
            · split_ifs
              · exact hu2_le
              · exact hb2
            · split_ifs
              · have hu1_sz : (encNat u.1).length ≤
                    (encNat (dotNat (p.1.1.map Prod.fst) (p.1.1.map Prod.snd) + 1)).length := by
                  rw [length_encNat_eq_size, length_encNat_eq_size]
                  exact Nat.size_le_size hu1_le
                have hu2_sz : (encNat u.2).length ≤ (encIn p).length + 1 := by
                  have h1 : (encNat u.2).length ≤ (encNat (p.1.2.foldl max 1)).length := by
                    rw [length_encNat_eq_size, length_encNat_eq_size]
                    exact Nat.size_le_size hu2_le
                  exact h1.trans (hS_len p)
                have hpad_sz : (encUnary p.2).length ≤ (encIn p).length :=
                  length_le_encPair_right encRawHighMult encUnary p
                have harg_le :
                    (encCheckHMArgs (((p.1.1.map Prod.fst, p.1.1.map Prod.snd), p.1.2),
                      ((u.1, u.2), p.2))).length ≤ argBound p := by
                  simp only [encCheckHMArgs, length_encPair, argBound]
                  omega
                have hmat_q : (encHMSchedule mat).length ≤ Q.eval (argBound p) := by
                  have h1 := length_le_encOption_some encHMSchedule mat
                  rw [← hchk] at h1
                  exact h1.trans ((hQ _).trans (natPoly_eval_mono Q harg_le))
                exact hmat_q.trans (Nat.le_add_left _ _)
              · exact hmat_le
        · simp only [h0, ↓reduceIte]
          exact ⟨hlen, hivs_le, hb1, hb2, hmat_le⟩)
    hstSize_pb
    (fun p _ st _ ⟨hlen, hivs_le, hb1, hb2, hmat_le⟩ => by
      have hm_le : p.1.2.length ≤ (encIn p).length :=
        (SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) p.1.2).trans
          ((length_le_encPair_right _ _ p.1).trans (length_le_encPair_left _ _ p))
      have hivs_len : (encList (encPair encNat encNat) st.1).length ≤
          (encIn p).length *
            (6 * (encNat (dotNat (p.1.1.map Prod.fst) (p.1.1.map Prod.snd) + 1)).length + 3) := by
        have hbl := length_encList_le (encPair encNat encNat) st.1
          (b := 3 * (encNat (dotNat (p.1.1.map Prod.fst) (p.1.1.map Prod.snd) + 1)).length + 1)
          fun iv hiv => by
            obtain ⟨h1, h2⟩ := hivs_le iv hiv
            have hs1 : (encNat iv.1).length ≤
                (encNat (dotNat (p.1.1.map Prod.fst) (p.1.1.map Prod.snd) + 1)).length := by
              rw [length_encNat_eq_size, length_encNat_eq_size]; exact Nat.size_le_size h1
            have hs2 : (encNat iv.2).length ≤
                (encNat (dotNat (p.1.1.map Prod.fst) (p.1.1.map Prod.snd) + 1)).length := by
              rw [length_encNat_eq_size, length_encNat_eq_size]; exact Nat.size_le_size h2
            rw [length_encPair]; omega
        rw [hlen] at hbl
        have hrew : 2 * (3 * (encNat (dotNat (p.1.1.map Prod.fst)
            (p.1.1.map Prod.snd) + 1)).length + 1) + 1 =
            6 * (encNat (dotNat (p.1.1.map Prod.fst) (p.1.1.map Prod.snd) + 1)).length + 3 := by
          omega
        rw [hrew] at hbl
        exact hbl.trans (Nat.mul_le_mul_right _ hm_le)
      have hb1_sz : (encNat st.2.1.1).length ≤
          (encNat (dotNat (p.1.1.map Prod.fst) (p.1.1.map Prod.snd) + 1)).length := by
        rw [length_encNat_eq_size, length_encNat_eq_size]; exact Nat.size_le_size hb1
      have hb2_sz : (encNat st.2.1.2).length ≤ (encIn p).length + 1 := by
        have h1 : (encNat st.2.1.2).length ≤ (encNat (p.1.2.foldl max 1)).length := by
          rw [length_encNat_eq_size, length_encNat_eq_size]; exact Nat.size_le_size hb2
        exact h1.trans (hS_len p)
      dsimp only [stSize, encWMState]
      rw [length_encPair, length_encPair, length_encPair]
      omega)).1
  have hnone : ComputableInPolyTime
      (fun _ : RawHighMultInput × ℕ => (none : Option (List (List ℕ))))
      encIn (encOption encHMSchedule) := const none
  have hsome := (optionSome encHMSchedule).comp
    ((snd (encPair encNat encNat) encHMSchedule).comp
      ((snd (encList (encPair encNat encNat)) _).comp hiter))
  exact (hguard.ite' hnone hsome).of_enc_eq fun p =>
    congrArg (encOption encHMSchedule) (by
      rw [solveRawHighMultPad_eq_ite]
      by_cases h1 : (p.1.1.isEmpty || p.1.2.isEmpty) = true
      · simp [h1]
      · simp only [h1]; rfl)

/-- **Padded Natural-Encoding Uniform-Machine Makespan Solver (`main.tex:161-164, 597-611`)**
is polynomial-time in `(raw, pad)` with `pad` in unary. -/
theorem computableInPolyTime_solveRawUniformPad :
    ComputableInPolyTime (fun p : RawUniformInput × ℕ => solveRawUniformPad p.1 p.2)
      (encPair encRawUniform encUnary) (encOption (encList encNat)) := by
  let encIn := encPair encRawUniform encUnary
  have hps : ComputableInPolyTime (fun p : RawUniformInput × ℕ => p.1.1) encIn (encList encNat) :=
    (fst _ _).comp (fst _ _)
  have hsp : ComputableInPolyTime (fun p : RawUniformInput × ℕ => p.1.2) encIn (encList encNat) :=
    (snd _ _).comp (fst _ _)
  have hpad : ComputableInPolyTime (fun p : RawUniformInput × ℕ => p.2) encIn encUnary := snd _ _
  have hguard : ComputableInPolyTime
      (fun p : RawUniformInput × ℕ => p.1.1.isEmpty || p.1.2.isEmpty) encIn encBool :=
    bool_or' ((listIsEmpty' encNat).comp hps) ((listIsEmpty' encNat).comp hsp)
  have hds := computableInPolyTime_rawDistinctSizes.comp hps
  have hjt : ComputableInPolyTime
      (fun p : RawUniformInput × ℕ =>
        (rawDistinctSizes p.1.1).map fun v => (v, p.1.1.count v))
      encIn (encList (encPair encNat encNat)) :=
    mapWithInput
      (f := fun (p : RawUniformInput × ℕ) v => (v, p.1.1.count v))
      hds
      ((snd encIn encNat).prod
        (unary_to_binary.comp (countWithInput (hps.comp (fst encIn encNat)) (snd encIn encNat))))
  have hhm := computableInPolyTime_solveRawHighMultPad.comp ((hjt.prod hsp).prod hpad)
  have hexp := optionMapWithInput
    (f := fun (p : RawUniformInput × ℕ) mat =>
      rawAssignFromMatrix p.1.1 (rawDistinctSizes p.1.1) mat)
    hhm
    ((computableInPolyTime_rawAssignFromMatrix.comp
      (((hps.comp (fst encIn encHMSchedule)).prod (hds.comp (fst encIn encHMSchedule))).prod
        (snd encIn encHMSchedule))).of_enc_eq fun _ => rfl)
  have hnone : ComputableInPolyTime
      (fun _ : RawUniformInput × ℕ => (none : Option (List ℕ)))
      encIn (encOption (encList encNat)) := const none
  exact (hguard.ite' hnone hexp).of_enc_eq fun p => congrArg (encOption (encList encNat)) (by
    rw [solveRawUniformPad_eq_ite]
    by_cases h1 : (p.1.1.isEmpty || p.1.2.isEmpty) = true
    · simp [h1]
    · simp only [h1]
      dsimp only [Function.comp_def]
      cases solveRawHighMultPad
        ((rawDistinctSizes p.1.1).map fun v => (v, p.1.1.count v), p.1.2) p.2 <;> rfl)

/-! ### 3. Polynomial-Time Natural-Encoding `mod-IP(a)` Procedure (**Theorem 5**) -/

/-- **Polynomial-time `mod-IP(a)`-to-Multiway-Partitioning procedure (`main.tex:363-372`)**:
given raw `((ps, Ts), (a, σ))`, builds the `m × d` multiplicity matrix of `σ`, applies bulk
Phases I–II–III (`rawModIPMatrixToPartition`), and expands the resulting matrix back to a
job-to-machine assignment. -/
@[expose]
def rawModIPToPartition (raw : RawModIPInput) : List ℕ :=
  let ps := raw.1.1
  let Ts := raw.1.2
  let a := raw.2.1
  let σ := raw.2.2
  let ds := rawDistinctSizes ps
  let pMax := ps.foldl max 0
  let ka := ds.idxOf a
  let mat := (List.range Ts.length).map fun i =>
    (List.range ds.length).map fun k =>
      ((List.range ps.length).filter fun j =>
        (σ.getD j 0 == i) && (ps.getD j 0 == ds.getD k 0)).length
  let mat' := rawModIPMatrixToPartition ds Ts pMax ka mat
  rawAssignFromMatrix ps ds mat'

theorem rawModIPToPartition_eq_expand (raw : RawModIPInput) :
    let ps := raw.1.1
    let Ts := raw.1.2
    let ds := rawDistinctSizes ps
    let mat := (List.range Ts.length).map fun i =>
      (List.range ds.length).map fun k =>
        ((List.range ps.length).filter fun j =>
          (raw.2.2.getD j 0 == i) && (ps.getD j 0 == ds.getD k 0)).length
    rawModIPToPartition raw =
      rawAssignFromMatrix ps ds
        (rawModIPMatrixToPartition ds Ts (ps.foldl max 0) (ds.idxOf raw.2.1) mat) := by rfl

private def modIPCountTest (q : ((RawModIPInput × List ℕ) × ℕ) × ℕ) (j : ℕ) : Bool :=
  (q.1.1.1.2.2.getD j 0 == q.1.2) && (q.1.1.1.1.1.getD j 0 == q.1.1.2.getD q.2 0)

/-- `rawModIPToPartition` is polynomial-time on `RawModIPInput` (`encRawModIP`). -/
theorem computableInPolyTime_rawModIPToPartition :
    ComputableInPolyTime rawModIPToPartition encRawModIP (encList encNat) := by
  have hps : ComputableInPolyTime (fun r : RawModIPInput => r.1.1) encRawModIP (encList encNat) :=
    (fst _ _).comp (fst _ _)
  have hTs : ComputableInPolyTime (fun r : RawModIPInput => r.1.2) encRawModIP (encList encNat) :=
    (snd _ _).comp (fst _ _)
  have ha : ComputableInPolyTime (fun r : RawModIPInput => r.2.1) encRawModIP encNat :=
    (fst _ _).comp (snd _ _)
  have hσ : ComputableInPolyTime (fun r : RawModIPInput => r.2.2) encRawModIP (encList encNat) :=
    (snd _ _).comp (snd _ _)
  have hds := computableInPolyTime_rawDistinctSizes.comp hps
  let encRD := encPair encRawModIP (encList encNat)
  have hpre : ComputableInPolyTime (fun r : RawModIPInput => (r, rawDistinctSizes r.1.1))
      encRawModIP encRD := id'.prod hds
  have hbody : ComputableInPolyTime
      (fun q : RawModIPInput × List ℕ =>
        let r := q.1
        let ds := q.2
        let pMax := r.1.1.foldl max 0
        let ka := (((List.range ds.length).find? fun k => ds.getD k 0 == r.2.1).getD ds.length)
        let mat := (List.range r.1.2.length).map fun i =>
          (List.range ds.length).map fun k =>
            ((List.range r.1.1.length).filter fun j =>
              (r.2.2.getD j 0 == i) && (r.1.1.getD j 0 == ds.getD k 0)).length
        rawAssignFromMatrix r.1.1 ds (rawModIPMatrixToPartition ds r.1.2 pMax ka mat))
      encRD (encList encNat) := by
    have hR : ComputableInPolyTime (fun q => q.1) encRD encRawModIP := fst _ _
    have hD : ComputableInPolyTime (fun q => q.2) encRD (encList encNat) := snd _ _
    have hpMax := computableInPolyTime_listMax.comp (hps.comp hR)
    have hfindKa := findWithInput
      (test := fun (q : RawModIPInput × List ℕ) k => q.2.getD k 0 == q.1.2.1)
      (range.comp ((length_list encNat).comp hD))
      ((poly_binary_beq'
        (listGetDWithInput (hD.comp (fst encRD encUnary)) (snd encRD encUnary) 0)
        (ha.comp (hR.comp (fst encRD encUnary)))).of_enc_eq fun _ => rfl)
    have hka := optionGetDWithInput hfindKa ((length_list encNat).comp hD)
    let encRDU := encPair encRD encUnary
    let encRDUU := encPair encRDU encUnary
    have hcell : ComputableInPolyTime
        (fun s : ((RawModIPInput × List ℕ) × ℕ) × ℕ =>
          ((List.range s.1.1.1.1.1.length).filter (modIPCountTest s)).length)
        encRDUU encNat := by
      have hS := fst encRDUU encUnary
      have hj := snd encRDUU encUnary
      have hR' := hR.comp ((fst encRD encUnary).comp ((fst encRDU encUnary).comp hS))
      have hD' := hD.comp ((fst encRD encUnary).comp ((fst encRDU encUnary).comp hS))
      have hi' := (snd encRD encUnary).comp ((fst encRDU encUnary).comp hS)
      have hk' := (snd encRDU encUnary).comp hS
      have htest : ComputableInPolyTime
          (fun t : (((RawModIPInput × List ℕ) × ℕ) × ℕ) × ℕ => modIPCountTest t.1 t.2)
          (encPair encRDUU encUnary) encBool :=
        (poly_bool_and'
          (poly_binary_beq' (listGetDWithInput (hσ.comp hR') hj 0) (unary_to_binary.comp hi'))
          (poly_binary_beq' (listGetDWithInput (hps.comp hR') hj 0)
            (listGetDWithInput hD' hk' 0))).of_enc_eq fun _ => rfl
      exact length_list_binary'
        (filterWithInput (test := modIPCountTest)
          (range.comp ((length_list encNat).comp
            (hps.comp (hR.comp ((fst encRD encUnary).comp (fst encRDU encUnary))))))
          htest)
    have hrow : ComputableInPolyTime
        (fun u : (RawModIPInput × List ℕ) × ℕ =>
          (List.range u.1.2.length).map fun k =>
            ((List.range u.1.1.1.1.length).filter fun j =>
              (u.1.1.2.2.getD j 0 == u.2) && (u.1.1.1.1.getD j 0 == u.1.2.getD k 0)).length)
        encRDU (encList encNat) :=
      (mapWithInput
        (f := fun u k => ((List.range u.1.1.1.1.length).filter (modIPCountTest (u, k))).length)
        (range.comp ((length_list encNat).comp (hD.comp (fst encRD encUnary))))
        hcell).of_enc_eq fun _ => rfl
    have hmat : ComputableInPolyTime
        (fun q : RawModIPInput × List ℕ =>
          (List.range q.1.1.2.length).map fun i =>
            (List.range q.2.length).map fun k =>
              ((List.range q.1.1.1.length).filter fun j =>
                (q.1.2.2.getD j 0 == i) && (q.1.1.1.getD j 0 == q.2.getD k 0)).length)
        encRD encHMSchedule :=
      mapWithInput
        (f := fun q i =>
          (List.range q.2.length).map fun k =>
            ((List.range q.1.1.1.length).filter fun j =>
              (q.1.2.2.getD j 0 == i) && (q.1.1.1.getD j 0 == q.2.getD k 0)).length)
        (range.comp ((length_list encNat).comp (hTs.comp hR)))
        hrow
    have hmat' := computableInPolyTime_rawModIPMatrixToPartition.comp
      ((hD.prod (hTs.comp hR)).prod ((hpMax.prod hka).prod hmat))
    exact (computableInPolyTime_rawAssignFromMatrix.comp
      (((hps.comp hR).prod hD).prod hmat')).of_enc_eq fun _ => rfl
  exact (hbody.comp hpre).of_enc_eq fun r => congrArg (encList encNat) (by
    unfold rawModIPToPartition
    dsimp only [Function.comp_def]
    rw [find_range_eq_idxOf])

end Papers.arxiv_2501_04859
