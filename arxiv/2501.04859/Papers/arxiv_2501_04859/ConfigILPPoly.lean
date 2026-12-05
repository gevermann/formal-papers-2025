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
public import Papers.arxiv_2501_04859.MultiChoiceILP
public import Papers.arxiv_2501_04859.MultiChoiceILPDP
public import Papers.arxiv_2501_04859.MultiChoiceILPPoly
public import Papers.arxiv_2501_04859.MultiChoiceILPComplexity
public import Papers.arxiv_2501_04859.ConfigILP
public import Papers.arxiv_2501_04859.MultiwaySolver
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Certificates for Configuration ILP & Multiway Partitioning

This module establishes `Turing.MultiTapeTM.ComputableInPolyTime` for the padded configuration
Multi-Choice ILP builder, solution decoder, relaxation lifter, high-multiplicity partition solver
`solveRawHMPartitionPad` (`main.tex:545-595`, `628-635`), and natural-encoding Multiway
Partitioning solver `solveRawMultiwayPad` (`main.tex:545-596`).

## Main definitions

* `Papers.arxiv_2501_04859.ConfigBuildArgs`, `Papers.arxiv_2501_04859.encConfigBuildArgs`:
  argument bundle and encoding for configuration ILP construction and pivot solving.
* `Papers.arxiv_2501_04859.DecodeConfigArgs`, `Papers.arxiv_2501_04859.encDecodeConfigArgs`:
  argument bundle and encoding for configuration solution decoding.

## Main results

* `Papers.arxiv_2501_04859.computableInPolyTime_rawBuildConfigMCILPPad`
* `Papers.arxiv_2501_04859.computableInPolyTime_decodeConfigSol`
* `Papers.arxiv_2501_04859.computableInPolyTime_rawLiftRelaxToModIP`
* `Papers.arxiv_2501_04859.computableInPolyTime_solveRawHMPartitionPad`
* `Papers.arxiv_2501_04859.computableInPolyTime_rawDistinctSizes`
* `Papers.arxiv_2501_04859.computableInPolyTime_rawAssignFromMatrix`
* `Papers.arxiv_2501_04859.computableInPolyTime_solveRawMultiwayPad`
-/

public section

namespace Papers.arxiv_2501_04859

open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-! ### 1. Polynomial-Time Certificates for Configuration ILP & Solver (`ConfigILP.lean`) -/

/-- `machineTypeOf` is polynomial-time on binary `(thresh, a, t)`. -/
theorem computableInPolyTime_machineTypeOf :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => machineTypeOf p.1.1 p.1.2 p.2)
      (encPair (encPair encNat encNat) encNat) encNat := by
  let encIn := encPair (encPair encNat encNat) encNat
  have hth : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1) encIn encNat :=
    (fst encNat encNat).comp (fst _ _)
  have ha : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) encIn encNat :=
    (snd encNat encNat).comp (fst _ _)
  have ht : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) encIn encNat := snd _ _
  have hite := (binary_lt' ht hth).ite' ht (binary_add' hth (binary_mod' ht ha))
  exact hite.of_enc_eq fun ⟨⟨th, a⟩, t⟩ => congrArg encNat (by
    by_cases h : t < th
    · simp [h, machineTypeOf_of_lt h]
    · simp [h, machineTypeOf_of_ge (Nat.le_of_not_lt h)])

/-- `rawSmallConfigsPad` is polynomial-time with `pad` in unary. -/
theorem computableInPolyTime_rawSmallConfigsPad :
    ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => rawSmallConfigsPad p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) encNat) encUnary) encHMSchedule := by
  let encIn := encPair (encPair (encList encNat) encNat) encUnary
  have hps : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.1.1) encIn (encList encNat) :=
    (fst _ _).comp (fst _ _)
  have hth : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.1.2) encIn encNat :=
    (snd _ _).comp (fst _ _)
  have hpad : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.2) encIn encUnary := snd _ _
  have hdU := (length_list encNat).comp hps
  have hcap := binary_min_unary' hpad (binary_pow' hth hdU)
  have hdec : ComputableInPolyTime
      (fun q : ((List ℕ × ℕ) × ℕ) × ℕ => decodeDigitsIter q.1.1.1.length q.1.1.2 q.2)
      (encPair encIn encUnary) (encList encNat) :=
    (computableInPolyTime_decodeDigitsIter.comp
      (((hdU.comp (fst encIn encUnary)).prod (hth.comp (fst encIn encUnary))).prod
        (unary_to_binary.comp (snd encIn encUnary)))).of_enc_eq fun _ => rfl
  have hmap := mapWithInput
    (f := fun (p : (List ℕ × ℕ) × ℕ) code => decodeDigitsIter p.1.1.length p.1.2 code)
    (range.comp hcap) hdec
  have htest : ComputableInPolyTime
      (fun q : ((List ℕ × ℕ) × ℕ) × List ℕ => decide (dotNat q.1.1.1 q.2 < q.1.1.2))
      (encPair encIn (encList encNat)) encBool :=
    (binary_lt'
      (computableInPolyTime_dotNat.comp
        ((hps.comp (fst encIn (encList encNat))).prod (snd encIn (encList encNat))))
      (hth.comp (fst encIn (encList encNat)))).of_enc_eq fun _ => rfl
  have hfilt := filterWithInput
    (test := fun (p : (List ℕ × ℕ) × ℕ) cfg => decide (dotNat p.1.1 cfg < p.1.2))
    hmap htest
  exact hfilt.of_enc_eq fun _ => rfl

/-- `rawBigConfigsPad` is polynomial-time with `d` and `pad` in unary. -/
theorem computableInPolyTime_rawBigConfigsPad :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => rawBigConfigsPad p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encNat) encUnary) encHMSchedule := by
  let encIn := encPair (encPair encUnary encNat) encUnary
  have hd : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1) encIn encUnary :=
    (fst _ _).comp (fst _ _)
  have ha : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) encIn encNat :=
    (snd _ _).comp (fst _ _)
  have hpad : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) encIn encUnary := snd _ _
  have hcap := binary_min_unary' hpad (binary_pow' ha hd)
  have hdec : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ => decodeDigitsIter q.1.1.1 q.1.1.2 q.2)
      (encPair encIn encUnary) (encList encNat) :=
    (computableInPolyTime_decodeDigitsIter.comp
      (((hd.comp (fst encIn encUnary)).prod (ha.comp (fst encIn encUnary))).prod
        (unary_to_binary.comp (snd encIn encUnary)))).of_enc_eq fun _ => rfl
  exact (mapWithInput
    (f := fun (p : (ℕ × ℕ) × ℕ) code => decodeDigitsIter p.1.1 p.1.2 code)
    (range.comp hcap) hdec).of_enc_eq fun _ => rfl

/-- Argument bundle `(((ps, mults), Ts), ((pMax, ka), pad))` for `rawBuildConfigMCILPPad` and
`solveRawHMPartitionPivotPad`. -/
abbrev ConfigBuildArgs : Type :=
  ((List ℕ × List ℕ) × List ℕ) × ((ℕ × ℕ) × ℕ)

/-- Canonical multi-tape TM encoding of `ConfigBuildArgs` (`ka` and `pad` in unary). -/
abbrev encConfigBuildArgs : ConfigBuildArgs ↪ List Bool :=
  encPair (encPair (encPair (encList encNat) (encList encNat)) (encList encNat))
    (encPair (encPair encNat encUnary) encUnary)

/-- `rawBuildConfigMCILPPad` is polynomial-time on `ConfigBuildArgs`. -/
theorem computableInPolyTime_rawBuildConfigMCILPPad :
    ComputableInPolyTime
      (fun x : ConfigBuildArgs =>
        rawBuildConfigMCILPPad x.1.1.1 x.1.1.2 x.1.2 x.2.1.1 x.2.1.2 x.2.2)
      encConfigBuildArgs (encOption encRawMCILP) := by
  let encX := encConfigBuildArgs
  have hps : ComputableInPolyTime (fun x : ConfigBuildArgs => x.1.1.1) encX (encList encNat) :=
    (fst _ _).comp ((fst _ _).comp (fst _ _))
  have hmults : ComputableInPolyTime (fun x : ConfigBuildArgs => x.1.1.2) encX (encList encNat) :=
    (snd _ _).comp ((fst _ _).comp (fst _ _))
  have hTs : ComputableInPolyTime (fun x : ConfigBuildArgs => x.1.2) encX (encList encNat) :=
    (snd _ _).comp (fst _ _)
  have hpMax : ComputableInPolyTime (fun x : ConfigBuildArgs => x.2.1.1) encX encNat :=
    (fst _ _).comp ((fst _ _).comp (snd _ _))
  have hka : ComputableInPolyTime (fun x : ConfigBuildArgs => x.2.1.2) encX encUnary :=
    (snd _ _).comp ((fst _ _).comp (snd _ _))
  have hpad : ComputableInPolyTime (fun x : ConfigBuildArgs => x.2.2) encX encUnary :=
    (snd _ _).comp (snd _ _)
  have hdU := (length_list encNat).comp hps
  have hdB := length_list_binary' hps
  have ha := listGetDWithInput hps hka 1
  have hth := binary_pow' hpMax (const 4)
  have hnumBig := length_list_binary' (filterWithInput
    (test := fun (x : ConfigBuildArgs) t => decide (x.2.1.1 ^ 4 ≤ t))
    hTs
    ((poly_binary_le' (hth.comp (fst encX encNat)) (snd encX encNat)).of_enc_eq fun _ => rfl))
  have hpivReq := binary_mul.comp ((binary_pow' hpMax (const 2)).prod hnumBig)
  have hmultKa := listGetDWithInput hmults hka 0
  have hguard := binary_lt' hmultKa hpivReq
  have hpivCap := binary_sub' hmultKa hpivReq
  have hsmallCfgs := computableInPolyTime_rawSmallConfigsPad.comp ((hps.prod hth).prod hpad)
  have hbigCfgs := computableInPolyTime_rawBigConfigsPad.comp ((hdU.prod ha).prod hpad)
  have htoZ : ComputableInPolyTime (fun l : List ℕ => l.map Int.ofNat)
      (encList encNat) (encList encIntBin) :=
    mapWithInput (f := fun _ (v : ℕ) => Int.ofNat v) id' (intBin_natCast.comp (snd _ _))
  have hsmallCols : ComputableInPolyTime
      (fun x : ConfigBuildArgs =>
        (rawSmallConfigsPad x.1.1.1 (x.2.1.1 ^ 4) x.2.2).map fun cfg =>
          cfg.map Int.ofNat ++ [(cfg.getD x.2.1.2 0 : ℤ)])
      encX (encList (encList encIntBin)) := by
    let encXL := encPair encX (encList encNat)
    have hnilZ : ComputableInPolyTime (fun _ : ConfigBuildArgs × List ℕ => ([] : List ℤ))
        encXL (encList encIntBin) := const []
    have hlast : ComputableInPolyTime
        (fun q : ConfigBuildArgs × List ℕ => [(q.2.getD q.1.2.1.2 0 : ℤ)])
        encXL (encList encIntBin) :=
      (cons encIntBin).comp
        ((intBin_natCast.comp
          (listGetDWithInput (snd encX (encList encNat))
            (hka.comp (fst encX (encList encNat))) 0)).prod hnilZ)
    exact mapWithInput
      (f := fun (x : ConfigBuildArgs) cfg => cfg.map Int.ofNat ++ [(cfg.getD x.2.1.2 0 : ℤ)])
      hsmallCfgs
      (((listAppend encIntBin).comp ((htoZ.comp (snd encX (encList encNat))).prod hlast)).of_enc_eq
        fun _ => rfl)
  have hbigCols : ComputableInPolyTime
      (fun x : ConfigBuildArgs =>
        (rawBigConfigsPad x.1.1.1.length (x.1.1.1.getD x.2.1.2 1) x.2.2).map fun cfg =>
          cfg.map Int.ofNat ++ [(0 : ℤ)])
      encX (encList (encList encIntBin)) := by
    let encXL := encPair encX (encList encNat)
    have hzeroSing : ComputableInPolyTime (fun _ : ConfigBuildArgs × List ℕ => [(0 : ℤ)])
        encXL (encList encIntBin) := const [0]
    exact mapWithInput
      (f := fun (_ : ConfigBuildArgs) cfg => cfg.map Int.ofNat ++ [(0 : ℤ)])
      hbigCfgs
      (((listAppend encIntBin).comp
        ((htoZ.comp (snd encX (encList encNat))).prod hzeroSing)).of_enc_eq fun _ => rfl)
  have hcols := (listAppend (encList encIntBin)).comp (hsmallCols.prod hbigCols)
  have hsmallParts := mapWithInput
    (f := fun (x : ConfigBuildArgs) cfg => dotNat x.1.1.1 cfg)
    hsmallCfgs
    ((computableInPolyTime_dotNat.comp
      ((hps.comp (fst encX (encList encNat))).prod (snd encX (encList encNat)))).of_enc_eq
      fun _ => rfl)
  have hbigParts := mapWithInput
    (f := fun (x : ConfigBuildArgs) cfg =>
      x.2.1.1 ^ 4 + dotNat x.1.1.1 cfg % x.1.1.1.getD x.2.1.2 1)
    hbigCfgs
    ((binary_add' (hth.comp (fst encX (encList encNat)))
      (binary_mod'
        (computableInPolyTime_dotNat.comp
          ((hps.comp (fst encX (encList encNat))).prod (snd encX (encList encNat))))
        (ha.comp (fst encX (encList encNat))))).of_enc_eq fun _ => rfl)
  have hparts := (listAppend encNat).comp (hsmallParts.prod hbigParts)
  have hnilZX : ComputableInPolyTime (fun _ : ConfigBuildArgs => ([] : List ℤ))
      encX (encList encIntBin) := const []
  have hb := (listAppend encIntBin).comp
    ((htoZ.comp hmults).prod ((cons encIntBin).comp ((intBin_natCast.comp hpivCap).prod hnilZX)))
  have hzeroZ : ComputableInPolyTime (fun _ : ConfigBuildArgs => (0 : ℤ)) encX encIntBin :=
    const 0
  have hc := replicate ((length_list (encList encIntBin)).comp hcols) hzeroZ
  have hsmallTargets : ComputableInPolyTime
      (fun x : ConfigBuildArgs =>
        (List.range (min x.2.2 (x.2.1.1 ^ 4))).map fun τ =>
          (x.1.2.filter fun t => t == τ).length)
      encX (encList encNat) := by
    let encXU := encPair encX encUnary
    have hfilt := filterWithInput
      (test := fun (q : ConfigBuildArgs × ℕ) t => t == q.2)
      (hTs.comp (fst encX encUnary))
      ((poly_binary_beq' (snd encXU encNat)
        (unary_to_binary.comp ((snd encX encUnary).comp (fst encXU encNat)))).of_enc_eq
        fun _ => rfl)
    exact mapWithInput
      (f := fun (x : ConfigBuildArgs) τ => (x.1.2.filter fun t => t == τ).length)
      (range.comp (binary_min_unary' hpad hth))
      (length_list_binary' hfilt)
  have hbigTargets : ComputableInPolyTime
      (fun x : ConfigBuildArgs =>
        (List.range (min x.2.2 (x.1.1.1.getD x.2.1.2 1))).map fun r =>
          (x.1.2.filter fun t =>
            decide (x.2.1.1 ^ 4 ≤ t) && (t % x.1.1.1.getD x.2.1.2 1 == r)).length)
      encX (encList encNat) := by
    let encXU := encPair encX encUnary
    have hfilt := filterWithInput
      (test := fun (q : ConfigBuildArgs × ℕ) t =>
        decide (q.1.2.1.1 ^ 4 ≤ t) && (t % q.1.1.1.1.getD q.1.2.1.2 1 == q.2))
      (hTs.comp (fst encX encUnary))
      ((poly_bool_and'
        (poly_binary_le' (hth.comp ((fst encX encUnary).comp (fst encXU encNat)))
          (snd encXU encNat))
        (poly_binary_beq'
          (binary_mod' (snd encXU encNat) (ha.comp ((fst encX encUnary).comp (fst encXU encNat))))
          (unary_to_binary.comp ((snd encX encUnary).comp (fst encXU encNat))))).of_enc_eq
        fun _ => rfl)
    exact mapWithInput
      (f := fun (x : ConfigBuildArgs) r =>
        (x.1.2.filter fun t =>
          decide (x.2.1.1 ^ 4 ≤ t) && (t % x.1.1.1.getD x.2.1.2 1 == r)).length)
      (range.comp (binary_min_unary' hpad ha))
      (length_list_binary' hfilt)
  have htargets := (listAppend encNat).comp (hsmallTargets.prod hbigTargets)
  have hrawILP : ComputableInPolyTime
      (fun x : ConfigBuildArgs =>
        let d := x.1.1.1.length
        let a := x.1.1.1.getD x.2.1.2 1
        let thresh := x.2.1.1 ^ 4
        let numBig := (x.1.2.filter fun t => decide (thresh ≤ t)).length
        let pivCap := x.1.1.2.getD x.2.1.2 0 - x.2.1.1 ^ 2 * numBig
        let smallCfgs := rawSmallConfigsPad x.1.1.1 thresh x.2.2
        let bigCfgs := rawBigConfigsPad d a x.2.2
        let smallCols := smallCfgs.map fun cfg => cfg.map Int.ofNat ++ [(cfg.getD x.2.1.2 0 : ℤ)]
        let bigCols := bigCfgs.map fun cfg => cfg.map Int.ofNat ++ [(0 : ℤ)]
        let cols := smallCols ++ bigCols
        let parts := (smallCfgs.map fun cfg => dotNat x.1.1.1 cfg) ++
          (bigCfgs.map fun cfg => thresh + dotNat x.1.1.1 cfg % a)
        let b := x.1.1.2.map Int.ofNat ++ [(pivCap : ℤ)]
        let c := List.replicate cols.length (0 : ℤ)
        let targets :=
          ((List.range (min x.2.2 thresh)).map fun τ => (x.1.2.filter fun t => t == τ).length) ++
          ((List.range (min x.2.2 a)).map fun r =>
            (x.1.2.filter fun t => decide (thresh ≤ t) && (t % a == r)).length)
        ((d + 1, thresh), (b, cols), (c, parts, targets)))
      encX encRawMCILP :=
    (((binary_add' hdB (const 1)).prod hth).prod
      ((hb.prod hcols).prod (hc.prod (hparts.prod htargets)))).of_enc_eq fun _ => rfl
  have hnone : ComputableInPolyTime (fun _ : ConfigBuildArgs => (none : Option RawMCILP))
      encX (encOption encRawMCILP) := const none
  exact (hguard.ite' hnone ((optionSome encRawMCILP).comp hrawILP)).of_enc_eq fun x =>
    congrArg (encOption encRawMCILP) (by
      dsimp only [Function.comp_def]
      by_cases h : x.1.1.2.getD x.2.1.2 0 <
          x.2.1.1 ^ 2 * (x.1.2.filter fun t => decide (x.2.1.1 ^ 4 ≤ t)).length
      · rw [rawBuildConfigMCILPPad_of_lt h]
        simp only [h, decide_true, ↓reduceIte]
      · rw [rawBuildConfigMCILPPad_of_ge h]
        simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte])

/-- Argument bundle `((((ps, Ts), (pMax, ka)), pad), y)` for `decodeConfigSol`. -/
abbrev DecodeConfigArgs : Type :=
  (((List ℕ × List ℕ) × (ℕ × ℕ)) × ℕ) × List ℕ

/-- Canonical multi-tape TM encoding of `DecodeConfigArgs` (`ka` and `pad` in unary). -/
abbrev encDecodeConfigArgs : DecodeConfigArgs ↪ List Bool :=
  encPair
    (encPair (encPair (encPair (encList encNat) (encList encNat)) (encPair encNat encUnary))
      encUnary)
    (encList encNat)

private def decodeConfigRow (x : DecodeConfigArgs) (allCfgs : List (List ℕ))
    (parts : List ℕ) (i : ℕ) : List ℕ :=
  let d := x.1.1.1.1.length
  let a := x.1.1.1.1.getD x.1.1.2.2 1
  let thresh := x.1.1.2.1 ^ 4
  let m := x.1.1.1.2.length
  let τ := machineTypeOf thresh a (x.1.1.1.2.getD i 0)
  let rank := ((x.1.1.1.2.take i).filter fun t => machineTypeOf thresh a t == τ).length
  let cfgsτ := ((List.range allCfgs.length).filter fun v =>
      parts.getD v (thresh + a) == τ).flatMap fun v =>
    List.replicate (min m (x.2.getD v 0)) (allCfgs.getD v (List.replicate d 0))
  cfgsτ.getD rank (List.replicate d 0)

private def decodeRankTest (q : (DecodeConfigArgs × (List (List ℕ) × List ℕ)) × ℕ) (t : ℕ) :
    Bool :=
  let thresh := q.1.1.1.1.2.1 ^ 4
  let a := q.1.1.1.1.1.1.getD q.1.1.1.1.2.2 1
  machineTypeOf thresh a t == machineTypeOf thresh a (q.1.1.1.1.1.2.getD q.2 0)

private def decodePartTest (q : (DecodeConfigArgs × (List (List ℕ) × List ℕ)) × ℕ) (v : ℕ) :
    Bool :=
  let thresh := q.1.1.1.1.2.1 ^ 4
  let a := q.1.1.1.1.1.1.getD q.1.1.1.1.2.2 1
  q.1.2.2.getD v (thresh + a) == machineTypeOf thresh a (q.1.1.1.1.1.2.getD q.2 0)

private def decodeRepBody (q : (DecodeConfigArgs × (List (List ℕ) × List ℕ)) × ℕ) (v : ℕ) :
    List (List ℕ) :=
  List.replicate (min q.1.1.1.1.1.2.length (q.1.1.2.getD v 0))
    (q.1.2.1.getD v (List.replicate q.1.1.1.1.1.1.length 0))

/-- `decodeConfigSol` is polynomial-time on `DecodeConfigArgs`. -/
theorem computableInPolyTime_decodeConfigSol :
    ComputableInPolyTime
      (fun x : DecodeConfigArgs =>
        decodeConfigSol x.1.1.1.1 x.1.1.1.2 x.1.1.2.1 x.1.1.2.2 x.1.2 x.2)
      encDecodeConfigArgs encHMSchedule := by
  let encX := encDecodeConfigArgs
  have hps : ComputableInPolyTime (fun x : DecodeConfigArgs => x.1.1.1.1) encX (encList encNat) :=
    (fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
  have hTs : ComputableInPolyTime (fun x : DecodeConfigArgs => x.1.1.1.2) encX (encList encNat) :=
    (snd _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
  have hpMax : ComputableInPolyTime (fun x : DecodeConfigArgs => x.1.1.2.1) encX encNat :=
    (fst _ _).comp ((snd _ _).comp ((fst _ _).comp (fst _ _)))
  have hka : ComputableInPolyTime (fun x : DecodeConfigArgs => x.1.1.2.2) encX encUnary :=
    (snd _ _).comp ((snd _ _).comp ((fst _ _).comp (fst _ _)))
  have hpad : ComputableInPolyTime (fun x : DecodeConfigArgs => x.1.2) encX encUnary :=
    (snd _ _).comp (fst _ _)
  have hy : ComputableInPolyTime (fun x : DecodeConfigArgs => x.2) encX (encList encNat) :=
    snd _ _
  have hdU := (length_list encNat).comp hps
  have ha := listGetDWithInput hps hka 1
  have hth := binary_pow' hpMax (const 4)
  have hsmallCfgs := computableInPolyTime_rawSmallConfigsPad.comp ((hps.prod hth).prod hpad)
  have hbigCfgs := computableInPolyTime_rawBigConfigsPad.comp ((hdU.prod ha).prod hpad)
  have hallCfgs := (listAppend (encList encNat)).comp (hsmallCfgs.prod hbigCfgs)
  have hsmallParts := mapWithInput
    (f := fun (x : DecodeConfigArgs) cfg => dotNat x.1.1.1.1 cfg)
    hsmallCfgs
    ((computableInPolyTime_dotNat.comp
      ((hps.comp (fst encX (encList encNat))).prod (snd encX (encList encNat)))).of_enc_eq
      fun _ => rfl)
  have hbigParts := mapWithInput
    (f := fun (x : DecodeConfigArgs) cfg =>
      x.1.1.2.1 ^ 4 + dotNat x.1.1.1.1 cfg % x.1.1.1.1.getD x.1.1.2.2 1)
    hbigCfgs
    ((binary_add' (hth.comp (fst encX (encList encNat)))
      (binary_mod'
        (computableInPolyTime_dotNat.comp
          ((hps.comp (fst encX (encList encNat))).prod (snd encX (encList encNat))))
        (ha.comp (fst encX (encList encNat))))).of_enc_eq fun _ => rfl)
  have hparts := (listAppend encNat).comp (hsmallParts.prod hbigParts)
  let encP := encPair encX (encPair encHMSchedule (encList encNat))
  let encPU := encPair encP encUnary
  have hrowFn : ComputableInPolyTime
      (fun q : (DecodeConfigArgs × (List (List ℕ) × List ℕ)) × ℕ =>
        decodeConfigRow q.1.1 q.1.2.1 q.1.2.2 q.2)
      encPU (encList encNat) := by
    have hX : ComputableInPolyTime
        (fun q : (DecodeConfigArgs × (List (List ℕ) × List ℕ)) × ℕ => q.1.1) encPU encX :=
      (fst encX _).comp (fst _ _)
    have hA : ComputableInPolyTime
        (fun q : (DecodeConfigArgs × (List (List ℕ) × List ℕ)) × ℕ => q.1.2.1)
        encPU encHMSchedule :=
      (fst encHMSchedule (encList encNat)).comp ((snd encX _).comp (fst _ _))
    have hPt : ComputableInPolyTime
        (fun q : (DecodeConfigArgs × (List (List ℕ) × List ℕ)) × ℕ => q.1.2.2)
        encPU (encList encNat) :=
      (snd encHMSchedule (encList encNat)).comp ((snd encX _).comp (fst _ _))
    have hi : ComputableInPolyTime
        (fun q : (DecodeConfigArgs × (List (List ℕ) × List ℕ)) × ℕ => q.2) encPU encUnary :=
      snd _ _
    have hth' := hth.comp hX
    have ha' := ha.comp hX
    have hTs' := hTs.comp hX
    have hdU' := hdU.comp hX
    have hmU' := (length_list encNat).comp hTs'
    have hτ := computableInPolyTime_machineTypeOf.comp
      ((hth'.prod ha').prod (listGetDWithInput hTs' hi 0))
    have hrankTest : ComputableInPolyTime
        (fun r : ((DecodeConfigArgs × (List (List ℕ) × List ℕ)) × ℕ) × ℕ =>
          decodeRankTest r.1 r.2)
        (encPair encPU encNat) encBool :=
      (poly_binary_beq'
        (computableInPolyTime_machineTypeOf.comp
          (((hth'.comp (fst encPU encNat)).prod (ha'.comp (fst encPU encNat))).prod
            (snd encPU encNat)))
        (hτ.comp (fst encPU encNat))).of_enc_eq fun _ => rfl
    have hrank := (length_list encNat).comp
      (filterWithInput (test := decodeRankTest) (listTakeWithInput hTs' hi) hrankTest)
    have hpartTest : ComputableInPolyTime
        (fun r : ((DecodeConfigArgs × (List (List ℕ) × List ℕ)) × ℕ) × ℕ =>
          decodePartTest r.1 r.2)
        (encPair encPU encUnary) encBool :=
      (poly_binary_beq'
        (poly_listGetDFallback (hPt.comp (fst encPU encUnary)) (snd encPU encUnary)
          (binary_add' (hth'.comp (fst encPU encUnary)) (ha'.comp (fst encPU encUnary))) 0)
        (hτ.comp (fst encPU encUnary))).of_enc_eq fun _ => rfl
    have hfiltV := filterWithInput (test := decodePartTest)
      (range.comp ((length_list (encList encNat)).comp hA)) hpartTest
    have hrepBody : ComputableInPolyTime
        (fun r : ((DecodeConfigArgs × (List (List ℕ) × List ℕ)) × ℕ) × ℕ =>
          decodeRepBody r.1 r.2)
        (encPair encPU encUnary) encHMSchedule :=
      (replicate
        (binary_min_unary' (hmU'.comp (fst encPU encUnary))
          (listGetDWithInput (hy.comp (hX.comp (fst encPU encUnary))) (snd encPU encUnary) 0))
        (poly_listGetDFallback (hA.comp (fst encPU encUnary)) (snd encPU encUnary)
          (replicate (hdU'.comp (fst encPU encUnary)) (const 0)) [])).of_enc_eq fun _ => rfl
    have hcfgsτ := flatMapWithInput (f := decodeRepBody) hfiltV hrepBody
    exact (poly_listGetDFallback hcfgsτ hrank (replicate hdU' (const 0)) []).of_enc_eq fun q =>
      congrArg (encList encNat) (by
        unfold decodeConfigRow decodeRankTest decodePartTest decodeRepBody
        rfl)
  have hpre : ComputableInPolyTime
      (fun x : DecodeConfigArgs =>
        (x,
          (rawSmallConfigsPad x.1.1.1.1 (x.1.1.2.1 ^ 4) x.1.2 ++
            rawBigConfigsPad x.1.1.1.1.length (x.1.1.1.1.getD x.1.1.2.2 1) x.1.2,
          (rawSmallConfigsPad x.1.1.1.1 (x.1.1.2.1 ^ 4) x.1.2).map
              (fun cfg => dotNat x.1.1.1.1 cfg) ++
            (rawBigConfigsPad x.1.1.1.1.length (x.1.1.1.1.getD x.1.1.2.2 1) x.1.2).map fun cfg =>
              x.1.1.2.1 ^ 4 + dotNat x.1.1.1.1 cfg % x.1.1.1.1.getD x.1.1.2.2 1)))
      encX encP :=
    (id'.prod (hallCfgs.prod hparts)).of_enc_eq fun _ => rfl
  have hmap := mapWithInput (f := fun (p : DecodeConfigArgs × (List (List ℕ) × List ℕ)) i =>
      decodeConfigRow p.1 p.2.1 p.2.2 i)
    (range.comp ((length_list encNat).comp (hTs.comp (fst encX _))))
    hrowFn
  exact (hmap.comp hpre).of_enc_eq fun x => congrArg encHMSchedule (by
    rw [decodeConfigSol_eq_map]; unfold decodeConfigRow; rfl)

/-- `rawLiftRelaxToModIP` is polynomial-time on `(((mults, Ts), pMax), x)`. -/
theorem computableInPolyTime_rawLiftRelaxToModIP :
    ComputableInPolyTime
      (fun p : ((List ℕ × List ℕ) × ℕ) × List (List ℕ) =>
        rawLiftRelaxToModIP p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encList encNat) (encList encNat)) encNat) encHMSchedule)
      encHMSchedule := by
  let encP := encPair (encPair (encPair (encList encNat) (encList encNat)) encNat) encHMSchedule
  have hmults : ComputableInPolyTime
      (fun p : ((List ℕ × List ℕ) × ℕ) × List (List ℕ) => p.1.1.1) encP (encList encNat) :=
    (fst _ _).comp ((fst _ _).comp (fst _ _))
  have hTs : ComputableInPolyTime
      (fun p : ((List ℕ × List ℕ) × ℕ) × List (List ℕ) => p.1.1.2) encP (encList encNat) :=
    (snd _ _).comp ((fst _ _).comp (fst _ _))
  have hpMax : ComputableInPolyTime
      (fun p : ((List ℕ × List ℕ) × ℕ) × List (List ℕ) => p.1.2) encP encNat :=
    (snd _ _).comp (fst _ _)
  have hx : ComputableInPolyTime
      (fun p : ((List ℕ × List ℕ) × ℕ) × List (List ℕ) => p.2) encP encHMSchedule := snd _ _
  have hdU := (length_list encNat).comp hmults
  have hth := binary_pow' hpMax (const 4)
  have hrems : ComputableInPolyTime
      (fun p : ((List ℕ × List ℕ) × ℕ) × List (List ℕ) =>
        (List.range p.1.1.1.length).map fun k =>
          p.1.1.1.getD k 0 - (p.2.map fun row => row.getD k 0).sum)
      encP (encList encNat) := by
    let encPU := encPair encP encUnary
    have hcolSum : ComputableInPolyTime
        (fun q : (((List ℕ × List ℕ) × ℕ) × List (List ℕ)) × ℕ =>
          (q.1.2.map fun row => row.getD q.2 0).sum)
        encPU encNat :=
      binary_sum.comp (mapWithInput
        (f := fun q (row : List ℕ) => row.getD q.2 0)
        (hx.comp (fst encP encUnary))
        (listGetDWithInput (snd encPU (encList encNat))
          ((snd encP encUnary).comp (fst encPU (encList encNat))) 0))
    exact mapWithInput
      (f := fun p k => p.1.1.1.getD k 0 - (p.2.map fun row => row.getD k 0).sum)
      (range.comp hdU)
      (binary_sub' (listGetDWithInput (hmults.comp (fst encP encUnary)) (snd encP encUnary) 0)
        hcolSum)
  have hfind := findWithInput
    (test := fun (p : ((List ℕ × List ℕ) × ℕ) × List (List ℕ)) i =>
      decide (p.1.2 ^ 4 ≤ p.1.1.2.getD i 0))
    (range.comp ((length_list encNat).comp hTs))
    ((poly_binary_le' (hth.comp (fst encP encUnary))
      (listGetDWithInput (hTs.comp (fst encP encUnary)) (snd encP encUnary) 0)).of_enc_eq
      fun _ => rfl)
  let encQ := encPair encP (encList encNat)
  have hbody : ComputableInPolyTime
      (fun q : ((((List ℕ × List ℕ) × ℕ) × List (List ℕ)) × List ℕ) × ℕ =>
        (List.range q.1.1.1.1.2.length).map fun i =>
          let row := q.1.1.2.getD i (List.replicate q.1.1.1.1.1.length 0)
          if i == q.2 then
            (List.range q.1.1.1.1.1.length).map fun k => row.getD k 0 + q.1.2.getD k 0
          else row)
      (encPair encQ encUnary) encHMSchedule := by
    let encQU := encPair encQ encUnary
    let encQUU := encPair encQU encUnary
    have hP' : ComputableInPolyTime (fun r => r.1.1.1) encQUU encP :=
      (fst encP (encList encNat)).comp ((fst encQ encUnary).comp (fst encQU encUnary))
    have hrems' : ComputableInPolyTime (fun r => r.1.1.2) encQUU (encList encNat) :=
      (snd encP (encList encNat)).comp ((fst encQ encUnary).comp (fst encQU encUnary))
    have hi₀ : ComputableInPolyTime (fun r => r.1.2) encQUU encUnary :=
      (snd encQ encUnary).comp (fst encQU encUnary)
    have hi : ComputableInPolyTime (fun r => r.2) encQUU encUnary := snd encQU encUnary
    have hrow := poly_listGetDFallback (hx.comp hP') hi (replicate (hdU.comp hP') (const 0)) []
    have haddRow := mapWithInput
      (f := fun r k =>
        (r.1.1.1.2.getD r.2 (List.replicate r.1.1.1.1.1.1.length 0)).getD k 0 + r.1.1.2.getD k 0)
      (range.comp (hdU.comp hP'))
      (binary_add'
        (listGetDWithInput (hrow.comp (fst encQUU encUnary)) (snd encQUU encUnary) 0)
        (listGetDWithInput (hrems'.comp (fst encQUU encUnary)) (snd encQUU encUnary) 0))
    exact mapWithInput
      (f := fun q i =>
        let row := q.1.1.2.getD i (List.replicate q.1.1.1.1.1.length 0)
        if i == q.2 then
          (List.range q.1.1.1.1.1.length).map fun k => row.getD k 0 + q.1.2.getD k 0
        else row)
      (range.comp ((length_list encNat).comp
        (hTs.comp ((fst encP (encList encNat)).comp (fst encQ encUnary)))))
      ((unary_beq hi hi₀).ite' haddRow hrow)
  have helim := optionElimWithInput
    (body := fun (q : (((List ℕ × List ℕ) × ℕ) × List (List ℕ)) × List ℕ) i₀ =>
      (List.range q.1.1.1.2.length).map fun i =>
        let row := q.1.2.getD i (List.replicate q.1.1.1.1.length 0)
        if i == i₀ then
          (List.range q.1.1.1.1.length).map fun k => row.getD k 0 + q.2.getD k 0
        else row)
    (hfind.comp (fst encP (encList encNat)))
    (hx.comp (fst encP (encList encNat)))
    hbody
  exact (helim.comp (id'.prod hrems)).of_enc_eq fun p => congrArg encHMSchedule (by
    rw [rawLiftRelaxToModIP_eq_match]
    dsimp only [Function.comp_def]
    cases (List.range p.1.1.2.length).find? fun i => decide (p.1.2 ^ 4 ≤ p.1.1.2.getD i 0) <;>
      rfl)

private def pivotPost (x : ConfigBuildArgs) (y : List ℕ) : Option (List (List ℕ)) :=
  let xRelax := decodeConfigSol x.1.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2 y
  let xModIP := rawLiftRelaxToModIP x.1.1.2 x.1.2 x.2.1.1 xRelax
  some (rawModIPMatrixToPartition x.1.1.1 x.1.2 x.2.1.1 x.2.1.2 xModIP)

private def pivotInner (x : ConfigBuildArgs) (rawILP : RawMCILP) : Option (List (List ℕ)) :=
  match solveRawMCILPLePad rawILP x.2.2 with
  | none => none
  | some y => pivotPost x y

/-- `solveRawHMPartitionPivotPad` is polynomial-time on `ConfigBuildArgs`. -/
theorem computableInPolyTime_solveRawHMPartitionPivotPad :
    ComputableInPolyTime
      (fun x : ConfigBuildArgs =>
        solveRawHMPartitionPivotPad x.1.1.1 x.1.1.2 x.1.2 x.2.1.1 x.2.1.2 x.2.2)
      encConfigBuildArgs (encOption encHMSchedule) := by
  let encX := encConfigBuildArgs
  have hps : ComputableInPolyTime (fun x : ConfigBuildArgs => x.1.1.1) encX (encList encNat) :=
    (fst _ _).comp ((fst _ _).comp (fst _ _))
  have hmults : ComputableInPolyTime (fun x : ConfigBuildArgs => x.1.1.2) encX (encList encNat) :=
    (snd _ _).comp ((fst _ _).comp (fst _ _))
  have hTs : ComputableInPolyTime (fun x : ConfigBuildArgs => x.1.2) encX (encList encNat) :=
    (snd _ _).comp (fst _ _)
  have hpMax : ComputableInPolyTime (fun x : ConfigBuildArgs => x.2.1.1) encX encNat :=
    (fst _ _).comp ((fst _ _).comp (snd _ _))
  have hka : ComputableInPolyTime (fun x : ConfigBuildArgs => x.2.1.2) encX encUnary :=
    (snd _ _).comp ((fst _ _).comp (snd _ _))
  have hpad : ComputableInPolyTime (fun x : ConfigBuildArgs => x.2.2) encX encUnary :=
    (snd _ _).comp (snd _ _)
  have hnoneX : ComputableInPolyTime
      (fun _ : ConfigBuildArgs => (none : Option (List (List ℕ))))
      encX (encOption encHMSchedule) := const none
  let encXR := encPair encX encRawMCILP
  have hnoneXR : ComputableInPolyTime
      (fun _ : ConfigBuildArgs × RawMCILP => (none : Option (List (List ℕ))))
      encXR (encOption encHMSchedule) := const none
  have hsolveILP : ComputableInPolyTime
      (fun q : ConfigBuildArgs × RawMCILP => solveRawMCILPLePad q.2 q.1.2.2)
      encXR (encOption (encList encNat)) :=
    (computableInPolyTime_solveRawMCILPLePad.comp
      ((snd encX encRawMCILP).prod (hpad.comp (fst encX encRawMCILP)))).of_enc_eq fun _ => rfl
  let encXRY := encPair encXR (encList encNat)
  have hpost : ComputableInPolyTime
      (fun r : (ConfigBuildArgs × RawMCILP) × List ℕ => pivotPost r.1.1 r.2)
      encXRY (encOption encHMSchedule) := by
    have hX : ComputableInPolyTime (fun r => r.1.1) encXRY encX :=
      (fst encX encRawMCILP).comp (fst encXR (encList encNat))
    have hy : ComputableInPolyTime (fun r => r.2) encXRY (encList encNat) :=
      snd encXR (encList encNat)
    have hdec := computableInPolyTime_decodeConfigSol.comp
      ((((((hps.comp hX).prod (hTs.comp hX)).prod
        ((hpMax.comp hX).prod (hka.comp hX))).prod (hpad.comp hX)).prod hy))
    have hlift := computableInPolyTime_rawLiftRelaxToModIP.comp
      ((((hmults.comp hX).prod (hTs.comp hX)).prod (hpMax.comp hX)).prod hdec)
    have hpart := computableInPolyTime_rawModIPMatrixToPartition.comp
      (((hps.comp hX).prod (hTs.comp hX)).prod
        (((hpMax.comp hX).prod (hka.comp hX)).prod hlift))
    exact ((optionSome encHMSchedule).comp hpart).of_enc_eq fun _ => rfl
  have hinner : ComputableInPolyTime
      (fun q : ConfigBuildArgs × RawMCILP => pivotInner q.1 q.2)
      encXR (encOption encHMSchedule) :=
    (optionElimWithInput (body := fun (q : ConfigBuildArgs × RawMCILP) y => pivotPost q.1 y)
      hsolveILP hnoneXR hpost).of_enc_eq fun q => congrArg (encOption encHMSchedule) (by
        unfold pivotInner
        cases solveRawMCILPLePad q.2 q.1.2.2 <;> rfl)
  have houter := optionElimWithInput (body := pivotInner)
    computableInPolyTime_rawBuildConfigMCILPPad hnoneX hinner
  exact houter.of_enc_eq fun x => congrArg (encOption encHMSchedule) (by
    rw [solveRawHMPartitionPivotPad_eq_match]
    unfold pivotInner pivotPost
    cases rawBuildConfigMCILPPad x.1.1.1 x.1.1.2 x.1.2 x.2.1.1 x.2.1.2 x.2.2 <;> rfl)

private def hmPivotStep (p : ((List ℕ × List ℕ) × List ℕ) × ℕ) (acc : Option (List (List ℕ)))
    (ka : ℕ) : Option (List (List ℕ)) :=
  match acc with
  | some mat => some mat
  | none =>
    solveRawHMPartitionPivotPad p.1.1.1 p.1.1.2 p.1.2 (p.1.1.1.foldl max 0) ka p.2

/-- **Padded High-Multiplicity Multiway Partitioning (`main.tex:545-595`, `628-635`)** is
polynomial-time in `((ps, mults, Ts), pad)` with `pad` in unary. -/
theorem computableInPolyTime_solveRawHMPartitionPad :
    ComputableInPolyTime
      (fun p : ((List ℕ × List ℕ) × List ℕ) × ℕ =>
        solveRawHMPartitionPad p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encList encNat) (encList encNat)) (encList encNat)) encUnary)
      (encOption encHMSchedule) := by
  let encIn :=
    encPair (encPair (encPair (encList encNat) (encList encNat)) (encList encNat)) encUnary
  have hps : ComputableInPolyTime (fun p => p.1.1.1) encIn (encList encNat) :=
    (fst _ _).comp ((fst _ _).comp (fst _ _))
  have hmults : ComputableInPolyTime (fun p => p.1.1.2) encIn (encList encNat) :=
    (snd _ _).comp ((fst _ _).comp (fst _ _))
  have hTs : ComputableInPolyTime (fun p => p.1.2) encIn (encList encNat) :=
    (snd _ _).comp (fst _ _)
  have hpad : ComputableInPolyTime (fun p => p.2) encIn encUnary := snd _ _
  have hpMax : ComputableInPolyTime (fun p => p.1.1.1.foldl max 0) encIn encNat :=
    computableInPolyTime_listMax.comp hps
  have hguard1 : ComputableInPolyTime
      (fun p : ((List ℕ × List ℕ) × List ℕ) × ℕ =>
        p.1.1.1.isEmpty || p.1.2.isEmpty || (dotNat p.1.1.1 p.1.1.2 != p.1.2.sum))
      encIn encBool :=
    bool_or'
      (bool_or' ((listIsEmpty' encNat).comp hps) ((listIsEmpty' encNat).comp hTs))
      (bne (computableInPolyTime_dotNat.comp (hps.prod hmults)) (binary_sum.comp hTs))
  have hguard2 : ComputableInPolyTime
      (fun p : ((List ℕ × List ℕ) × List ℕ) × ℕ => p.1.1.1.foldl max 0 == 0)
      encIn encBool :=
    poly_binary_beq' hpMax (const 0)
  have hpiv : ComputableInPolyTime
      (fun q : ((((List ℕ × List ℕ) × List ℕ) × ℕ) × ℕ) =>
        solveRawHMPartitionPivotPad q.1.1.1.1 q.1.1.1.2 q.1.1.2 (q.1.1.1.1.foldl max 0) q.2 q.1.2)
      (encPair encIn encUnary) (encOption encHMSchedule) :=
    (computableInPolyTime_solveRawHMPartitionPivotPad.comp
      (((fst _ _).comp (fst encIn encUnary)).prod
        (((hpMax.comp (fst encIn encUnary)).prod (snd encIn encUnary)).prod
          (hpad.comp (fst encIn encUnary))))).of_enc_eq fun _ => rfl
  obtain ⟨Q, hQ⟩ := hpiv.polyBounded_length.exists_polynomial
  let encOpt := encOption encHMSchedule
  let encStepIn := encPair (encPair encIn encOpt) encUnary
  have hstep : ComputableInPolyTime
      (fun q : (((((List ℕ × List ℕ) × List ℕ) × ℕ) × Option (List (List ℕ))) × ℕ) =>
        hmPivotStep q.1.1 q.1.2 q.2)
      encStepIn encOpt := by
    have hP : ComputableInPolyTime (fun q => q.1.1) encStepIn encIn :=
      (fst encIn encOpt).comp (fst _ _)
    have hacc : ComputableInPolyTime (fun q => q.1.2) encStepIn encOpt :=
      (snd encIn encOpt).comp (fst _ _)
    have hka : ComputableInPolyTime (fun q => q.2) encStepIn encUnary := snd _ _
    have hres := optionElimWithInput
      (body := fun _ mat => some mat)
      hacc
      (hpiv.comp (hP.prod hka))
      ((optionSome encHMSchedule).comp (snd encStepIn encHMSchedule))
    exact hres.of_enc_eq fun q => congrArg encOpt (by
      unfold hmPivotStep; cases q.1.2 <;> rfl)
  have hnoneIn : ComputableInPolyTime
      (fun _ : ((List ℕ × List ℕ) × List ℕ) × ℕ => (none : Option (List (List ℕ))))
      encIn encOpt := const none
  have hL : PolyBounded (fun p => (encIn p).length) (fun p => (encIn p).length) := .self
  have hgrowth_pb : PolyBounded (fun p => (encIn p).length)
      (fun p => Q.eval (3 * (encIn p).length + 1)) :=
    polyBounded_eval_poly Q (((PolyBounded.const 3).mul hL).add (.const 1))
  have hfold := foldlWithInput_of_bounded_growth (encIn := encIn) (encA := encUnary)
    (encB := encOpt) (encL := encList encUnary) (step := hmPivotStep)
    hnoneIn
    ⟨range.comp ((length_list encNat).comp hps), hstep, inferInstance, inferInstance⟩
    ⟨hgrowth_pb, fun p acc ka hka_mem => by
      dsimp only [hmPivotStep]
      cases acc with
      | some mat => exact Nat.le_add_right _ _
      | none =>
        have hka_lt : ka < p.1.1.1.length := List.mem_range.mp hka_mem
        have hps_le : p.1.1.1.length ≤ (encIn p).length := by
          have h1 : p.1.1.1.length ≤ (encList encNat p.1.1.1).length :=
            SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) p.1.1.1
          have h3 := length_le_encPair_left (encList encNat) (encList encNat) p.1.1
          have h4 := length_le_encPair_left (encPair (encList encNat) (encList encNat))
            (encList encNat) p.1
          have h5 := length_le_encPair_left
            (encPair (encPair (encList encNat) (encList encNat)) (encList encNat)) encUnary p
          exact h1.trans (h3.trans (h4.trans h5))
        have hpair_le : (encPair encIn encUnary (p, ka)).length ≤ 3 * (encIn p).length + 1 := by
          rw [length_encPair, encUnary_apply, List.length_replicate]
          dsimp only
          omega
        have hq := (hQ (p, ka)).trans (natPoly_eval_mono Q hpair_le)
        exact hq.trans (Nat.le_add_left _ _)⟩
  exact (hguard1.ite' hnoneIn (hguard2.ite' hnoneIn hfold)).of_enc_eq fun p =>
    congrArg encOpt (by
      rw [solveRawHMPartitionPad_eq_ite]
      by_cases h1 :
          (p.1.1.1.isEmpty || p.1.2.isEmpty || (dotNat p.1.1.1 p.1.1.2 != p.1.2.sum)) = true
      · simp [h1]
      · simp only [h1]
        by_cases h2 : (p.1.1.1.foldl max 0 == 0) = true
        · simp [h2]
        · simp only [h2]
          rfl)

/-! ### 2. Polynomial-Time Certificates for `MultiwaySolver.lean` -/

private theorem list_contains_eq_any (l : List ℕ) (v : ℕ) :
    l.contains v = l.any (fun a => a == v) := by
  induction l with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.contains_cons, List.any_cons, ih]
    have hcomm : (v == x) = (x == v) := by
      by_cases h : v = x
      · subst h; simp
      · simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr (Ne.symm h)]
    rw [hcomm]

private def distinctStep (_ : List ℕ) (acc : List ℕ) (v : ℕ) : List ℕ :=
  if acc.contains v then acc else acc ++ [v]

/-- `rawDistinctSizes` is polynomial-time on binary lists of natural numbers. -/
theorem computableInPolyTime_rawDistinctSizes :
    ComputableInPolyTime rawDistinctSizes (encList encNat) (encList encNat) := by
  let encL := encList encNat
  let encStepIn := encPair (encPair encL encL) encNat
  have hstep : ComputableInPolyTime
      (fun q : (List ℕ × List ℕ) × ℕ => distinctStep q.1.1 q.1.2 q.2)
      encStepIn encL := by
    have hacc : ComputableInPolyTime (fun q : (List ℕ × List ℕ) × ℕ => q.1.2) encStepIn encL :=
      (snd encL encL).comp (fst _ _)
    have hv : ComputableInPolyTime (fun q : (List ℕ × List ℕ) × ℕ => q.2) encStepIn encNat :=
      snd _ _
    have hcont : ComputableInPolyTime
        (fun q : (List ℕ × List ℕ) × ℕ => q.1.2.contains q.2) encStepIn encBool := by
      have hany := anyWithInput
        (test := fun (q : (List ℕ × List ℕ) × ℕ) a => a == q.2)
        hacc
        ((poly_binary_beq' (snd encStepIn encNat) (hv.comp (fst encStepIn encNat))).of_enc_eq
          fun _ => rfl)
      exact hany.of_enc_eq fun q => congrArg encBool (list_contains_eq_any q.1.2 q.2)
    have hnil : ComputableInPolyTime (fun _ : (List ℕ × List ℕ) × ℕ => ([] : List ℕ))
        encStepIn encL := const []
    have happ := (listAppend encNat).comp (hacc.prod ((cons encNat).comp (hv.prod hnil)))
    exact (hcont.ite' hacc happ).of_enc_eq fun _ => rfl
  have hnil0 : ComputableInPolyTime (fun _ : List ℕ => ([] : List ℕ)) encL encL := const []
  have hL : PolyBounded (fun l : List ℕ => (encL l).length) (fun l => (encL l).length) := .self
  have hres := foldlWithInput_of_bounded_growth (encIn := encL) (encA := encNat)
    (encB := encL) (encL := encL) (step := distinctStep)
    hnil0
    ⟨id', hstep, inferInstance, inferInstance⟩
    ⟨((PolyBounded.const 2).mul hL).add (.const 1), fun ps acc v hv_mem => by
      dsimp only [distinctStep]
      by_cases hc : acc.contains v
      · simp only [hc, ↓reduceIte]; exact Nat.le_add_right _ _
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, encL]
        rw [length_encList_append, length_encList_cons]
        simp only [encList_nil, List.length_nil]
        have hv_le := length_le_encList_of_mem encNat hv_mem
        omega⟩
  exact hres.of_enc_eq fun _ => rfl

/-- Express `List.idxOf` via `List.find?` over `List.range`, yielding a unary index. -/
theorem find_range_eq_idxOf (ds : List ℕ) (v : ℕ) :
    (((List.range ds.length).find? fun k => ds.getD k 0 == v).getD ds.length) = ds.idxOf v := by
  have hgen : ∀ (l : List ℕ) (off : ℕ),
      (((List.range l.length).find? fun k => l.getD k 0 == v).map (· + off)).getD
        (l.length + off) = l.idxOf v + off := by
    intro l
    induction l with
    | nil => intro off; simp
    | cons a rest ih =>
      intro off
      have hrange : List.range (a :: rest).length = 0 :: (List.range rest.length).map (· + 1) := by
        simp [List.range_succ_eq_map]
      rw [hrange, List.find?_cons]
      by_cases ha : a = v
      · subst ha
        simp
      · have hne : (a == v) = false := beq_eq_false_iff_ne.mpr ha
        simp only [List.getD_cons_zero, hne, List.find?_map]
        have hcomp : ((fun k => (a :: rest).getD k 0 == v) ∘ (· + 1)) =
            (fun k => rest.getD k 0 == v) := by
          funext k; simp
        rw [hcomp, Option.map_map]
        have hfn : ((· + off) ∘ (· + 1)) = (· + (off + 1)) := by
          funext k; dsimp only [Function.comp_def]; omega
        rw [hfn]
        have hrec := ih (off + 1)
        have hidx : (a :: rest).idxOf v = rest.idxOf v + 1 := by
          simp [List.idxOf_cons, hne]
        rw [hidx]
        have hlen : (a :: rest).length + off = rest.length + (off + 1) := by simp; omega
        rw [hlen, hrec]
        omega
  have h0 := hgen ds 0
  simpa using h0

/-- `rawAssignFromMatrix` is polynomial-time on `((ps, ds), mat)`. -/
theorem computableInPolyTime_rawAssignFromMatrix :
    ComputableInPolyTime
      (fun p : (List ℕ × List ℕ) × List (List ℕ) => rawAssignFromMatrix p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) (encList encNat)) encHMSchedule) (encList encNat) := by
  let encP := encPair (encPair (encList encNat) (encList encNat)) encHMSchedule
  let encPU := encPair encP encUnary
  have hps : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × List (List ℕ) => p.1.1)
      encP (encList encNat) := (fst _ _).comp (fst _ _)
  have hds : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × List (List ℕ) => p.1.2)
      encP (encList encNat) := (snd _ _).comp (fst _ _)
  have hmat : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × List (List ℕ) => p.2)
      encP encHMSchedule := snd _ _
  have hP := fst encP encUnary
  have hj := snd encP encUnary
  have hps' := hps.comp hP
  have hds' := hds.comp hP
  have hmat' := hmat.comp hP
  have hpj := listGetDWithInput hps' hj 0
  have hfindK := findWithInput
    (test := fun (q : ((List ℕ × List ℕ) × List (List ℕ)) × ℕ) k =>
      q.1.1.2.getD k 0 == q.1.1.1.getD q.2 0)
    (range.comp ((length_list encNat).comp hds'))
    ((poly_binary_beq'
      (listGetDWithInput (hds'.comp (fst encPU encUnary)) (snd encPU encUnary) 0)
      (hpj.comp (fst encPU encUnary))).of_enc_eq fun _ => rfl)
  have hk : ComputableInPolyTime
      (fun q : ((List ℕ × List ℕ) × List (List ℕ)) × ℕ =>
        (((List.range q.1.1.2.length).find? fun k =>
          q.1.1.2.getD k 0 == q.1.1.1.getD q.2 0).getD q.1.1.2.length))
      encPU encUnary :=
    optionGetDWithInput hfindK ((length_list encNat).comp hds')
  have hrank : ComputableInPolyTime
      (fun q : ((List ℕ × List ℕ) × List (List ℕ)) × ℕ =>
        ((q.1.1.1.take q.2).filter fun v => v == q.1.1.1.getD q.2 0).length)
      encPU encUnary :=
    (length_list encNat).comp (filterWithInput
      (test := fun q v => v == q.1.1.1.getD q.2 0)
      (listTakeWithInput hps' hj)
      ((poly_binary_beq' (snd encPU encNat) (hpj.comp (fst encPU encNat))).of_enc_eq fun _ => rfl))
  have hmachs : ComputableInPolyTime
      (fun q : ((List ℕ × List ℕ) × List (List ℕ)) × ℕ =>
        let k := (((List.range q.1.1.2.length).find? fun k =>
          q.1.1.2.getD k 0 == q.1.1.1.getD q.2 0).getD q.1.1.2.length)
        (List.range q.1.2.length).flatMap fun i =>
          List.replicate (min q.1.1.1.length ((q.1.2.getD i []).getD k 0)) i)
      encPU (encList encNat) :=
    flatMapWithInput
      (f := fun q i =>
        let k := (((List.range q.1.1.2.length).find? fun k =>
          q.1.1.2.getD k 0 == q.1.1.1.getD q.2 0).getD q.1.1.2.length)
        List.replicate (min q.1.1.1.length ((q.1.2.getD i []).getD k 0)) i)
      (range.comp ((length_list (encList encNat)).comp hmat'))
      ((replicate
        (binary_min_unary'
          ((length_list encNat).comp (hps'.comp (fst encPU encUnary)))
          (listGetDWithInput
            (listGetDWithInput (hmat'.comp (fst encPU encUnary)) (snd encPU encUnary) [])
            (hk.comp (fst encPU encUnary)) 0))
        (unary_to_binary.comp (snd encPU encUnary))).of_enc_eq fun _ => rfl)
  have hres := mapWithInput
    (f := fun p j =>
      let pj := p.1.1.getD j 0
      let k :=
        (((List.range p.1.2.length).find? fun k => p.1.2.getD k 0 == pj).getD p.1.2.length)
      let rank := ((p.1.1.take j).filter fun v => v == pj).length
      let machs := (List.range p.2.length).flatMap fun i =>
        List.replicate (min p.1.1.length ((p.2.getD i []).getD k 0)) i
      machs.getD rank 0)
    (range.comp ((length_list encNat).comp hps))
    (listGetDWithInput hmachs hrank 0)
  exact hres.of_enc_eq fun p => congrArg (encList encNat) (by
    rw [rawAssignFromMatrix_eq_map]
    refine List.map_congr_left fun j _ => ?_
    simp only [find_range_eq_idxOf])

/-- **Padded Natural-Encoding Multiway Partitioning (`main.tex:545-596`)** is polynomial-time in
`(raw, pad)` with `pad` in unary. -/
theorem computableInPolyTime_solveRawMultiwayPad :
    ComputableInPolyTime (fun p : RawMultiwayInput × ℕ => solveRawMultiwayPad p.1 p.2)
      (encPair encRawMultiway encUnary) (encOption (encList encNat)) := by
  let encIn := encPair encRawMultiway encUnary
  have hps : ComputableInPolyTime (fun p : RawMultiwayInput × ℕ => p.1.1) encIn (encList encNat) :=
    (fst _ _).comp (fst _ _)
  have hTs : ComputableInPolyTime (fun p : RawMultiwayInput × ℕ => p.1.2) encIn (encList encNat) :=
    (snd _ _).comp (fst _ _)
  have hpad : ComputableInPolyTime (fun p : RawMultiwayInput × ℕ => p.2) encIn encUnary :=
    snd _ _
  have hds := computableInPolyTime_rawDistinctSizes.comp hps
  have hmults : ComputableInPolyTime
      (fun p : RawMultiwayInput × ℕ => (rawDistinctSizes p.1.1).map fun v => p.1.1.count v)
      encIn (encList encNat) :=
    mapWithInput
      (f := fun (p : RawMultiwayInput × ℕ) v => p.1.1.count v)
      hds
      (unary_to_binary.comp
        (countWithInput (hps.comp (fst encIn encNat)) (snd encIn encNat)))
  have hhm := computableInPolyTime_solveRawHMPartitionPad.comp
    (((hds.prod hmults).prod hTs).prod hpad)
  have hres := optionMapWithInput
    (f := fun (p : RawMultiwayInput × ℕ) mat =>
      rawAssignFromMatrix p.1.1 (rawDistinctSizes p.1.1) mat)
    hhm
    ((computableInPolyTime_rawAssignFromMatrix.comp
      (((hps.comp (fst encIn encHMSchedule)).prod (hds.comp (fst encIn encHMSchedule))).prod
        (snd encIn encHMSchedule))).of_enc_eq fun _ => rfl)
  exact hres.of_enc_eq fun p => congrArg (encOption (encList encNat)) (by
    rw [solveRawMultiwayPad_eq_map]; rfl)

end Papers.arxiv_2501_04859
