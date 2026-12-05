module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katzper Michno, "On Boolean PCSPs with
   Polynomial Threshold Polymorphisms", arXiv:2509.26248, https://arxiv.org/abs/2509.26248.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Problems.LinearProgramming
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_2509_26248.EllipsoidAlgorithm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.Int.DotProduct
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Computability.PolyTime.Int.Table
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Polynomial-Time Certificate for Khachiyan's Ellipsoid Algorithm (`LPFeasibility ∈ P`)

This module certifies multi-tape Turing machine polynomial-time computability for
`lpFeasibleDecider` (defined and proved correct in `EllipsoidAlgorithm`), establishing
Khachiyan's theorem `LPFeasibility ∈ P LPFeasibility.encSystem`.

## Main results

* `computableInPolyTime_lpFeasibleDecider`: polynomial-time computability of `lpFeasibleDecider`.
* `lpFeasibility_mem_P`: `LPFeasibility ∈ P LPFeasibility.encSystem`.
-/

public section

namespace Papers.arxiv_2509_26248

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Part 4: Multi-Tape Turing Machine Polynomial-Time Certificate -/

private theorem lpNumVars_poly :
    ComputableInPolyTime lpNumVars LPFeasibility.encSystem encUnary := by
  refine (foldl_spec
    (encA := encLinearInequality) (encB := encUnary) (encL := LPFeasibility.encSystem)
    (list := id) (init := fun _ ↦ 0) (step := fun acc c ↦ max acc c.coeffs.length)
    id' (const 0) (unary_max' (fst _ _) (by fun_prop))
    (fun C _ acc ↦ acc ≤ (LPFeasibility.encSystem C).length)
    (fun _ ↦ Nat.zero_le _)
    (fun C _ acc c hpre hacc ↦ by
      refine max_le hacc ?_
      have hc : c ∈ C := hpre.subset (by simp)
      exact (length_le_length_encList encIntBin c.coeffs).trans
        ((encLinearInequality_coeffs_length_le c).trans (length_le_encList_of_mem _ hc)))
    .self (fun _ _ _ _ hacc ↦ by simpa only [encUnary_apply, List.length_replicate] using hacc)).1

private theorem listUnarySum_poly :
    ComputableInPolyTime listUnarySum (encList encUnary) encUnary := by
  refine (foldl_spec
    (encA := encUnary) (encB := encUnary) (encL := encList encUnary)
    (list := id) (init := fun _ ↦ 0) (step := fun acc x ↦ acc + x)
    id' (const 0) (by fun_prop)
    (fun l consumed acc ↦ acc ≤ consumed.length * (encList encUnary l).length)
    (fun _ ↦ by simp)
    (fun l consumed acc x hpre hacc ↦ by
      have hx_mem : x ∈ l := hpre.subset (by simp)
      have hx : x ≤ (encList encUnary l).length := by
        have h1 := length_le_encList_of_mem encUnary hx_mem
        simpa only [encUnary_apply, List.length_replicate] using h1
      simp only [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]
      omega)
    (PolyBounded.mul PolyBounded.self PolyBounded.self) (fun l consumed acc hpre hacc ↦ by
      have hlen : consumed.length ≤ (encList encUnary l).length :=
        hpre.length_le.trans (length_le_length_encList encUnary l)
      simpa only [encUnary_apply, List.length_replicate] using
        hacc.trans (Nat.mul_le_mul_right _ hlen))).1

private theorem lpBitSize_poly :
    ComputableInPolyTime lpBitSize LPFeasibility.encSystem encUnary := by
  have hmap : ComputableInPolyTime
      (fun C : List LinearInequality ↦ C.map fun c ↦
        c.bound.natAbs.size + listUnarySum (c.coeffs.map fun z ↦ z.natAbs.size))
      LPFeasibility.encSystem (encList encUnary) := by
    refine mapWithInput id' ?_
    have h1 : ComputableInPolyTime
        (fun p : List LinearInequality × LinearInequality ↦ p.2.bound.natAbs.size)
        (encPair LPFeasibility.encSystem encLinearInequality) encUnary :=
      binary_size.comp (by fun_prop)
    have h2 : ComputableInPolyTime
        (fun p : List LinearInequality × LinearInequality ↦
          listUnarySum (p.2.coeffs.map fun z ↦ z.natAbs.size))
        (encPair LPFeasibility.encSystem encLinearInequality) encUnary :=
      listUnarySum_poly.comp (mapWithInput (by fun_prop) (binary_size.comp (by fun_prop)))
    exact unary_add.comp (h1.prod h2)
  have hsum : ComputableInPolyTime
      (fun C : List LinearInequality ↦ listUnarySum (C.map fun c ↦
        c.bound.natAbs.size + listUnarySum (c.coeffs.map fun z ↦ z.natAbs.size)))
      LPFeasibility.encSystem encUnary := listUnarySum_poly.comp hmap
  have hlen : ComputableInPolyTime List.length LPFeasibility.encSystem encUnary := by fun_prop
  have hn : ComputableInPolyTime lpNumVars LPFeasibility.encSystem encUnary := lpNumVars_poly
  exact unary_add.comp ((unary_add.comp ((unary_add.comp (hlen.prod hn)).prod hsum)).prod (const 1))

private abbrev encEllParams : EllParams ↪ List Bool :=
  encPair (encPair (encPair LPFeasibility.encSystem encUnary) (encPair encUnary encUnary))
    (encPair (encPair encIntBin encIntBin) (encPair encIntBin encIntBin))

private abbrev encEllState : EllState ↪ List Bool :=
  encPair encBool (encPair encIntTable (encList encIntBin))

private theorem clampInt_poly {α : Type} {encIn : α ↪ List Bool} {M x : α → ℤ}
    (hM : ComputableInPolyTime M encIn encIntBin) (hx : ComputableInPolyTime x encIn encIntBin) :
    ComputableInPolyTime (fun a ↦ clampInt (M a) (x a)) encIn encIntBin :=
  (intBin_lt' hM hx).ite_decide hM
    ((intBin_lt' hx (intBin_neg.comp hM)).ite_decide (intBin_neg.comp hM) hx)

private theorem ellipsoidIntStep_poly :
    ComputableInPolyTime (fun p : EllParams × EllState ↦ ellipsoidIntStep p.1 p.2)
      (encPair encEllParams encEllState) encEllState := by
  let encIn := encPair encEllParams encEllState
  have hC : ComputableInPolyTime (fun p : EllParams × EllState ↦ p.1.1.1.1)
      encIn LPFeasibility.encSystem := by fun_prop
  have hn : ComputableInPolyTime (fun p : EllParams × EllState ↦ p.1.1.1.2)
      encIn encUnary := by fun_prop
  have hps : ComputableInPolyTime (fun p : EllParams × EllState ↦ p.1.1.2.2)
      encIn encUnary := by fun_prop
  have h2p : ComputableInPolyTime (fun p : EllParams × EllState ↦ p.1.2.1.1)
      encIn encIntBin := by fun_prop
  have h2sl : ComputableInPolyTime (fun p : EllParams × EllState ↦ p.1.2.1.2)
      encIn encIntBin := by fun_prop
  have h2hps : ComputableInPolyTime (fun p : EllParams × EllState ↦ p.1.2.2.1)
      encIn encIntBin := by fun_prop
  have hM : ComputableInPolyTime (fun p : EllParams × EllState ↦ p.1.2.2.2)
      encIn encIntBin := by fun_prop
  have hst : ComputableInPolyTime (fun p : EllParams × EllState ↦ p.2)
      encIn encEllState := by fun_prop
  have hfound : ComputableInPolyTime (fun p : EllParams × EllState ↦ p.2.1)
      encIn encBool := by fun_prop
  have hP : ComputableInPolyTime (fun p : EllParams × EllState ↦ p.2.2.1)
      encIn encIntTable := by fun_prop
  have hc : ComputableInPolyTime (fun p : EllParams × EllState ↦ p.2.2.2)
      encIn (encList encIntBin) := by fun_prop
  have hfind : ComputableInPolyTime
      (fun p : EllParams × EllState ↦
        p.1.1.1.1.find? (rowViolated p.1.1.1.2 p.1.2.1.1 p.1.2.1.2 p.2.2.2))
      encIn (encOption encLinearInequality) := by
    refine findWithInput hC ?_
    have hdot : ComputableInPolyTime
        (fun q : (EllParams × EllState) × LinearInequality ↦
          Mathlib.Tactic.Matrix.ListMatrix.dotProduct q.1.1.1.1.2 q.2.coeffs q.1.2.2.2)
        (encPair encIn encLinearInequality) encIntBin :=
      listDotProduct.comp ((hn.comp (fst _ _)).prod
        ((by fun_prop : ComputableInPolyTime
          (fun q : (EllParams × EllState) × LinearInequality ↦ q.2.coeffs)
          (encPair encIn encLinearInequality) (encList encIntBin)).prod (hc.comp (fst _ _))))
    have hrhs : ComputableInPolyTime
        (fun q : (EllParams × EllState) × LinearInequality ↦
          q.1.1.2.1.1 * q.2.bound + q.1.1.2.1.2)
        (encPair encIn encLinearInequality) encIntBin :=
      intBin_add' (intBin_mul' (h2p.comp (fst _ _)) (by fun_prop)) (h2sl.comp (fst _ _))
    exact intBin_lt' hrhs hdot
  -- Polynomial-time certificate for the `some ineq` branch.
  let encSome := encPair encIn encLinearInequality
  have hnS : ComputableInPolyTime (fun q : (EllParams × EllState) × LinearInequality ↦ q.1.1.1.1.2)
      encSome encUnary := hn.comp (fst _ _)
  have hpsS : ComputableInPolyTime (fun q : (EllParams × EllState) × LinearInequality ↦ q.1.1.1.2.2)
      encSome encUnary := hps.comp (fst _ _)
  have h2hpsS : ComputableInPolyTime
      (fun q : (EllParams × EllState) × LinearInequality ↦ q.1.1.2.2.1)
      encSome encIntBin := h2hps.comp (fst _ _)
  have hMS : ComputableInPolyTime (fun q : (EllParams × EllState) × LinearInequality ↦ q.1.1.2.2.2)
      encSome encIntBin := hM.comp (fst _ _)
  have hPS : ComputableInPolyTime (fun q : (EllParams × EllState) × LinearInequality ↦ q.1.2.2.1)
      encSome encIntTable := hP.comp (fst _ _)
  have hcS : ComputableInPolyTime (fun q : (EllParams × EllState) × LinearInequality ↦ q.1.2.2.2)
      encSome (encList encIntBin) := hc.comp (fst _ _)
  have hstS : ComputableInPolyTime (fun q : (EllParams × EllState) × LinearInequality ↦ q.1.2)
      encSome encEllState := hst.comp (fst _ _)
  have haS : ComputableInPolyTime
      (fun q : (EllParams × EllState) × LinearInequality ↦
        (List.range q.1.1.1.1.2).map fun j ↦ q.2.coeffs.getD j 0)
      encSome (encList encIntBin) :=
    mapWithInput (unary_range' hnS) (by fun_prop)
  have huS : ComputableInPolyTime
      (fun q : (EllParams × EllState) × LinearInequality ↦
        let a := (List.range q.1.1.1.1.2).map fun j ↦ q.2.coeffs.getD j 0
        (List.range q.1.1.1.1.2).map fun i ↦
          Mathlib.Tactic.Matrix.ListMatrix.dotProduct q.1.1.1.1.2 (q.1.2.2.1.getD i []) a)
      encSome (encList encIntBin) := by
    refine mapWithInput (unary_range' hnS) ?_
    exact listDotProduct.comp ((hnS.comp (fst _ _)).prod
      (((listGetD (encA := encList encIntBin) []).comp ((hPS.comp (fst _ _)).prod (snd _ _))).prod
        (haS.comp (fst _ _))))
  have hqS : ComputableInPolyTime
      (fun q : (EllParams × EllState) × LinearInequality ↦
        let a := (List.range q.1.1.1.1.2).map fun j ↦ q.2.coeffs.getD j 0
        let u := (List.range q.1.1.1.1.2).map fun i ↦
          Mathlib.Tactic.Matrix.ListMatrix.dotProduct q.1.1.1.1.2 (q.1.2.2.1.getD i []) a
        Mathlib.Tactic.Matrix.ListMatrix.dotProduct q.1.1.1.1.2 a u)
      encSome encIntBin :=
    listDotProduct.comp (hnS.prod (haS.prod huS))
  have hsS : ComputableInPolyTime
      (fun q : (EllParams × EllState) × LinearInequality ↦
        let a := (List.range q.1.1.1.1.2).map fun j ↦ q.2.coeffs.getD j 0
        let u := (List.range q.1.1.1.1.2).map fun i ↦
          Mathlib.Tactic.Matrix.ListMatrix.dotProduct q.1.1.1.1.2 (q.1.2.2.1.getD i []) a
        let qv := Mathlib.Tactic.Matrix.ListMatrix.dotProduct q.1.1.1.1.2 a u
        ((Nat.sqrt (qv.toNat * 2 ^ (2 * q.1.1.1.2.2)) : ℕ) : ℤ))
      encSome encIntBin := by
    have h2ps : ComputableInPolyTime
        (fun q : (EllParams × EllState) × LinearInequality ↦ 2 ^ (2 * q.1.1.1.2.2))
        encSome encNat :=
      binary_two_pow.comp (unary_mul.comp ((const 2).prod hpsS))
    exact intBin_natCast.comp (binary_sqrt' (binary_mul' (intBin_toNat.comp hqS) h2ps))
  have hnZS : ComputableInPolyTime
      (fun q : (EllParams × EllState) × LinearInequality ↦ (q.1.1.1.1.2 : ℤ))
      encSome encIntBin := intBin_natCast_unary.comp hnS
  have hdDeltaS : ComputableInPolyTime
      (fun q : (EllParams × EllState) × LinearInequality ↦
        4 * (q.1.1.1.1.2 : ℤ) * ((q.1.1.1.1.2 : ℤ) + 1))
      encSome encIntBin :=
    intBin_mul' (intBin_mul' (const 4) hnZS) (intBin_add' hnZS (const 1))
  have hcNextS : ComputableInPolyTime
      (fun q : (EllParams × EllState) × LinearInequality ↦
        let a := (List.range q.1.1.1.1.2).map fun j ↦ q.2.coeffs.getD j 0
        let u := (List.range q.1.1.1.1.2).map fun i ↦
          Mathlib.Tactic.Matrix.ListMatrix.dotProduct q.1.1.1.1.2 (q.1.2.2.1.getD i []) a
        let qv := Mathlib.Tactic.Matrix.ListMatrix.dotProduct q.1.1.1.1.2 a u
        let s : ℤ := (Nat.sqrt (qv.toNat * 2 ^ (2 * q.1.1.1.2.2)) : ℤ)
        (List.range q.1.1.1.1.2).map fun j ↦
          clampInt q.1.1.2.2.2 (q.1.2.2.2.getD j 0 -
            (q.1.1.2.2.1 * u.getD j 0) / (((q.1.1.1.1.2 : ℤ) + 1) * s)))
      encSome (encList encIntBin) := by
    refine mapWithInput (unary_range' hnS) ?_
    have hj := snd encSome encUnary
    have hcj := (listGetD (encA := encIntBin) 0).comp ((hcS.comp (fst _ _)).prod hj)
    have huj := (listGetD (encA := encIntBin) 0).comp ((huS.comp (fst _ _)).prod hj)
    have hstep := intBin_ediv'
      (intBin_mul' (h2hpsS.comp (fst _ _)) huj)
      (intBin_mul' (intBin_add' (hnZS.comp (fst _ _)) (const 1)) (hsS.comp (fst _ _)))
    exact clampInt_poly (hMS.comp (fst _ _)) (intBin_sub' hcj hstep)
  have hP1S : ComputableInPolyTime
      (fun q : (EllParams × EllState) × LinearInequality ↦
        let nZ : ℤ := (q.1.1.1.1.2 : ℤ)
        let dDelta : ℤ := 4 * nZ * (nZ + 1)
        tabulateTable q.1.1.1.1.2 q.1.1.1.1.2 fun i j ↦
          let base := ((dDelta + 1) * rowEntry q.1.2.2.1 i j) / (4 * dDelta)
          clampInt q.1.1.2.2.2 (if i = j then base + 4 * nZ else base))
      encSome encIntTable := by
    refine computableInPolyTime_tabulateTable hnS hnS ?_
    have hctx := (fst encSome encUnary).comp (fst (encPair encSome encUnary) encUnary)
    have hi := (snd encSome encUnary).comp (fst (encPair encSome encUnary) encUnary)
    have hj := snd (encPair encSome encUnary) encUnary
    have hdD := hdDeltaS.comp hctx
    have hnZ := hnZS.comp hctx
    have hent := computableInPolyTime_rowEntry (hPS.comp hctx) hi hj
    have hbase := intBin_ediv' (intBin_mul' (intBin_add' hdD (const 1)) hent)
      (intBin_mul' (const 4) hdD)
    exact clampInt_poly (hMS.comp hctx)
      ((decide_eq' hi hj).ite_decide (intBin_add' hbase (intBin_mul' (const 4) hnZ)) hbase)
  have hP2S : ComputableInPolyTime
      (fun q : (EllParams × EllState) × LinearInequality ↦
        let a := (List.range q.1.1.1.1.2).map fun j ↦ q.2.coeffs.getD j 0
        let u := (List.range q.1.1.1.1.2).map fun i ↦
          Mathlib.Tactic.Matrix.ListMatrix.dotProduct q.1.1.1.1.2 (q.1.2.2.1.getD i []) a
        let qv := Mathlib.Tactic.Matrix.ListMatrix.dotProduct q.1.1.1.1.2 a u
        let nZ : ℤ := (q.1.1.1.1.2 : ℤ)
        let dDelta : ℤ := 4 * nZ * (nZ + 1)
        let numScale : ℤ := (dDelta + 1) * (nZ * nZ)
        let den : ℤ := dDelta * (nZ * nZ - 1) * (nZ + 1) * qv
        tabulateTable q.1.1.1.1.2 q.1.1.1.1.2 fun i j ↦
          let num := numScale * ((nZ + 1) * qv * rowEntry q.1.2.2.1 i j -
            2 * u.getD i 0 * u.getD j 0)
          let base := num / den
          clampInt q.1.1.2.2.2 (if i = j then base + 4 * nZ else base))
      encSome encIntTable := by
    refine computableInPolyTime_tabulateTable hnS hnS ?_
    have hctx := (fst encSome encUnary).comp (fst (encPair encSome encUnary) encUnary)
    have hi := (snd encSome encUnary).comp (fst (encPair encSome encUnary) encUnary)
    have hj := snd (encPair encSome encUnary) encUnary
    have hdD := hdDeltaS.comp hctx
    have hnZ := hnZS.comp hctx
    have hqC := hqS.comp hctx
    have huC := huS.comp hctx
    have hui := (listGetD (encA := encIntBin) 0).comp (huC.prod hi)
    have huj := (listGetD (encA := encIntBin) 0).comp (huC.prod hj)
    have hent := computableInPolyTime_rowEntry (hPS.comp hctx) hi hj
    have hn2 := intBin_mul' hnZ hnZ
    have hnumScale := intBin_mul' (intBin_add' hdD (const 1)) hn2
    have hden := intBin_mul'
      (intBin_mul' (intBin_mul' hdD (intBin_sub' hn2 (const 1))) (intBin_add' hnZ (const 1))) hqC
    have hnum := intBin_mul' hnumScale
      (intBin_sub' (intBin_mul' (intBin_mul' (intBin_add' hnZ (const 1)) hqC) hent)
        (intBin_mul' (intBin_mul' (const 2) hui) huj))
    have hbase := intBin_ediv' hnum hden
    exact clampInt_poly (hMS.comp hctx)
      ((decide_eq' hi hj).ite_decide (intBin_add' hbase (intBin_mul' (const 4) hnZ)) hbase)
  have hPNextS := (unary_le' hnS (const 1)).ite_decide hP1S hP2S
  have hsomeBranch : ComputableInPolyTime
      (fun q : (EllParams × EllState) × LinearInequality ↦
        let a := (List.range q.1.1.1.1.2).map fun j ↦ q.2.coeffs.getD j 0
        let u := (List.range q.1.1.1.1.2).map fun i ↦
          Mathlib.Tactic.Matrix.ListMatrix.dotProduct q.1.1.1.1.2 (q.1.2.2.1.getD i []) a
        let qv := Mathlib.Tactic.Matrix.ListMatrix.dotProduct q.1.1.1.1.2 a u
        if qv ≤ 0 then q.1.2
        else
          let s : ℤ := (Nat.sqrt (qv.toNat * 2 ^ (2 * q.1.1.1.2.2)) : ℤ)
          if s ≤ 0 then q.1.2
          else
            let nZ : ℤ := (q.1.1.1.1.2 : ℤ)
            let dDelta : ℤ := 4 * nZ * (nZ + 1)
            let cNext := (List.range q.1.1.1.1.2).map fun j ↦
              clampInt q.1.1.2.2.2 (q.1.2.2.2.getD j 0 -
                (q.1.1.2.2.1 * u.getD j 0) / ((nZ + 1) * s))
            let PNext :=
              if q.1.1.1.1.2 ≤ 1 then
                tabulateTable q.1.1.1.1.2 q.1.1.1.1.2 fun i j ↦
                  let base := ((dDelta + 1) * rowEntry q.1.2.2.1 i j) / (4 * dDelta)
                  clampInt q.1.1.2.2.2 (if i = j then base + 4 * nZ else base)
              else
                let numScale : ℤ := (dDelta + 1) * (nZ * nZ)
                let den : ℤ := dDelta * (nZ * nZ - 1) * (nZ + 1) * qv
                tabulateTable q.1.1.1.1.2 q.1.1.1.1.2 fun i j ↦
                  let num := numScale * ((nZ + 1) * qv * rowEntry q.1.2.2.1 i j -
                    2 * u.getD i 0 * u.getD j 0)
                  let base := num / den
                  clampInt q.1.1.2.2.2 (if i = j then base + 4 * nZ else base)
            (false, PNext, cNext))
      encSome encEllState :=
    (intBin_le' hqS (const 0)).ite_decide hstS
      ((intBin_le' hsS (const 0)).ite_decide hstS ((const false).prod (hPNextS.prod hcNextS)))
  exact hfound.ite hst (optionElimWithInput hfind ((const true).prod (hP.prod hc)) hsomeBranch)

/-- **Polynomial-time computability of `lpFeasibleDecider`** on multi-tape Turing machines. -/
@[fun_prop]
theorem computableInPolyTime_lpFeasibleDecider :
    ComputableInPolyTime lpFeasibleDecider LPFeasibility.encSystem encBool := by
  have hn := lpNumVars_poly
  have hL := lpBitSize_poly
  have hDet : ComputableInPolyTime (fun C ↦ lpDetExp (lpBitSize C))
      LPFeasibility.encSystem encUnary :=
    (by fun_prop : ComputableInPolyTime (fun C ↦ (3 * lpBitSize C + 3) * (6 * lpBitSize C))
      LPFeasibility.encSystem encUnary)
  have hEps : ComputableInPolyTime (fun C ↦ lpEpsExp (lpBitSize C))
      LPFeasibility.encSystem encUnary :=
    (by fun_prop : ComputableInPolyTime (fun C ↦ lpDetExp (lpBitSize C) + lpBitSize C + 2)
      LPFeasibility.encSystem encUnary)
  have hR : ComputableInPolyTime (fun C ↦ lpRExp (lpBitSize C))
      LPFeasibility.encSystem encUnary :=
    (by fun_prop : ComputableInPolyTime (fun C ↦ lpDetExp (lpBitSize C) + lpBitSize C + 2)
      LPFeasibility.encSystem encUnary)
  have hr : ComputableInPolyTime (fun C ↦ lpSmallRExp (lpBitSize C))
      LPFeasibility.encSystem encUnary :=
    (by fun_prop : ComputableInPolyTime (fun C ↦ lpDetExp (lpBitSize C) + 3 * lpBitSize C + 4)
      LPFeasibility.encSystem encUnary)
  have hN : ComputableInPolyTime (fun C ↦ lpNumSteps (lpNumVars C) (lpBitSize C))
      LPFeasibility.encSystem encUnary :=
    (by fun_prop : ComputableInPolyTime
      (fun C ↦ 4 * lpNumVars C * (lpNumVars C + 1) *
        (lpRExp (lpBitSize C) + lpSmallRExp (lpBitSize C) + 2))
      LPFeasibility.encSystem encUnary)
  have hh : ComputableInPolyTime (fun C ↦ lpHalfPrec (lpBitSize C))
      LPFeasibility.encSystem encUnary :=
    (by fun_prop : ComputableInPolyTime
      (fun C ↦ lpSmallRExp (lpBitSize C) + 2 * lpBitSize C + 4)
      LPFeasibility.encSystem encUnary)
  have hps : ComputableInPolyTime (fun C ↦ lpSqrtPrec (lpNumVars C) (lpBitSize C))
      LPFeasibility.encSystem encUnary :=
    (by fun_prop : ComputableInPolyTime
      (fun C ↦ 2 * lpHalfPrec (lpBitSize C) + lpNumSteps (lpNumVars C) (lpBitSize C) +
        lpRExp (lpBitSize C) + lpBitSize C + 2)
      LPFeasibility.encSystem encUnary)
  have hCap : ComputableInPolyTime (fun C ↦ lpCapExp (lpNumVars C) (lpBitSize C))
      LPFeasibility.encSystem encUnary :=
    (by fun_prop : ComputableInPolyTime
      (fun C ↦ 2 * lpHalfPrec (lpBitSize C) + 2 * lpNumSteps (lpNumVars C) (lpBitSize C) +
        2 * lpRExp (lpBitSize C) + 2 * lpBitSize C + 16)
      LPFeasibility.encSystem encUnary)
  have hpar : ComputableInPolyTime mkEllParams LPFeasibility.encSystem encEllParams := by
    have h2p : ComputableInPolyTime (fun C ↦ (2 : ℤ) ^ (2 * lpHalfPrec (lpBitSize C)))
        LPFeasibility.encSystem encIntBin := intBin_pow' (const 2) (by fun_prop)
    have h2sl : ComputableInPolyTime
        (fun C ↦ (2 : ℤ) ^ (2 * lpHalfPrec (lpBitSize C) - lpEpsExp (lpBitSize C)))
        LPFeasibility.encSystem encIntBin := intBin_pow' (const 2) (by fun_prop)
    have h2hps : ComputableInPolyTime
        (fun C ↦ (2 : ℤ) ^ (lpHalfPrec (lpBitSize C) + lpSqrtPrec (lpNumVars C) (lpBitSize C)))
        LPFeasibility.encSystem encIntBin := intBin_pow' (const 2) (by fun_prop)
    have hMCap : ComputableInPolyTime
        (fun C ↦ (2 : ℤ) ^ lpCapExp (lpNumVars C) (lpBitSize C))
        LPFeasibility.encSystem encIntBin := intBin_pow' (const 2) hCap
    exact ((id'.prod hn).prod (hh.prod hps)).prod ((h2p.prod h2sl).prod (h2hps.prod hMCap))
  have hinit : ComputableInPolyTime mkEllInit LPFeasibility.encSystem encEllState := by
    have hdiag : ComputableInPolyTime
        (fun C ↦ (2 : ℤ) ^ (2 * lpHalfPrec (lpBitSize C) + 2 * lpRExp (lpBitSize C)))
        LPFeasibility.encSystem encIntBin := intBin_pow' (const 2) (by fun_prop)
    have hP0 : ComputableInPolyTime
        (fun C ↦ tabulateTable (lpNumVars C) (lpNumVars C) fun i j ↦
          if i = j then (2 : ℤ) ^ (2 * lpHalfPrec (lpBitSize C) + 2 * lpRExp (lpBitSize C)) else 0)
        LPFeasibility.encSystem encIntTable := by
      refine computableInPolyTime_tabulateTable hn hn ?_
      have hctx := (fst LPFeasibility.encSystem encUnary).comp
        (fst (encPair LPFeasibility.encSystem encUnary) encUnary)
      have hi := (snd LPFeasibility.encSystem encUnary).comp
        (fst (encPair LPFeasibility.encSystem encUnary) encUnary)
      have hj := snd (encPair LPFeasibility.encSystem encUnary) encUnary
      exact (decide_eq' hi hj).ite_decide (hdiag.comp hctx) (const 0)
    have hc0 : ComputableInPolyTime (fun C ↦ List.replicate (lpNumVars C) (0 : ℤ))
        LPFeasibility.encSystem (encList encIntBin) := by fun_prop
    exact (const false).prod (hP0.prod hc0)
  have hcount : ComputableInPolyTime (fun C ↦ lpNumSteps (lpNumVars C) (lpBitSize C) + 1)
      LPFeasibility.encSystem encUnary := by fun_prop
  have hpolyB : PolyBounded (fun C ↦ (LPFeasibility.encSystem C).length)
      (fun C ↦ 3 + 2 * (lpNumVars C * (2 * (lpNumVars C *
        (2 * (lpCapExp (lpNumVars C) (lpBitSize C) + 2) + 1)) + 1)) + 1 +
        lpNumVars C * (2 * (lpCapExp (lpNumVars C) (lpBitSize C) + 2) + 1)) := by
    have hnB : PolyBounded (fun C ↦ (LPFeasibility.encSystem C).length) lpNumVars := hn.polyBounded
    have hCapB : PolyBounded (fun C ↦ (LPFeasibility.encSystem C).length)
        (fun C ↦ lpCapExp (lpNumVars C) (lpBitSize C)) := hCap.polyBounded
    growth_poly
  have hiter : ComputableInPolyTime
      (fun C ↦ (ellipsoidIntStep (mkEllParams C))^[lpNumSteps (lpNumVars C) (lpBitSize C) + 1]
        (mkEllInit C))
      LPFeasibility.encSystem encEllState :=
    (iterateWith_spec hpar hcount hinit ellipsoidIntStep_poly (fun C _ st ↦ EllCapInv C st)
      (fun C ↦ mkEllInit_capInv C)
      (fun C _ _ _ hst ↦ ellipsoidIntStep_capInv C hst)
      hpolyB (fun C _ st _ ⟨hsh, hclen, hPz, hcz⟩ ↦ by
        have hlen_z : ∀ z : ℤ, |z| ≤ (2 : ℤ) ^ lpCapExp (lpNumVars C) (lpBitSize C) →
            (encIntBin z).length ≤ lpCapExp (lpNumVars C) (lpBitSize C) + 2 := fun z hz ↦ by
          rw [length_encIntBin]
          have h1 : z.natAbs ≤ 2 ^ lpCapExp (lpNumVars C) (lpBitSize C) := by
            rw [Int.abs_eq_natAbs] at hz
            exact_mod_cast hz
          have h2 : z.natAbs.size ≤ lpCapExp (lpNumVars C) (lpBitSize C) + 1 :=
            Nat.size_le.2 (h1.trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega)))
          omega
        rw [length_encPair, length_encPair]
        have hbool : (encBool st.1).length = 1 := by cases st.1 <;> rfl
        have hP_len : (encIntTable st.2.1).length ≤
            lpNumVars C * (2 * (lpNumVars C *
              (2 * (lpCapExp (lpNumVars C) (lpBitSize C) + 2) + 1)) + 1) := by
          refine (length_encList_le (encList encIntBin) st.2.1
            (b := lpNumVars C * (2 * (lpCapExp (lpNumVars C) (lpBitSize C) + 2) + 1))
            fun row hrow ↦ ?_).trans (by rw [hsh.1])
          exact (length_encList_le encIntBin row
            (b := lpCapExp (lpNumVars C) (lpBitSize C) + 2)
            fun z hz ↦ hlen_z z (hPz row hrow z hz)).trans (by rw [hsh.2 row hrow])
        have hc_len : (encList encIntBin st.2.2).length ≤
            lpNumVars C * (2 * (lpCapExp (lpNumVars C) (lpBitSize C) + 2) + 1) :=
          (length_encList_le encIntBin st.2.2
            (b := lpCapExp (lpNumVars C) (lpBitSize C) + 2)
            fun z hz ↦ hlen_z z (hcz z hz)).trans (by rw [hclen])
        omega)).1
  have htriv : ComputableInPolyTime
      (fun C : List LinearInequality ↦ C.all fun c ↦ decide (0 ≤ c.bound))
      LPFeasibility.encSystem encBool :=
    allWithInput id' (by fun_prop)
  exact (decide_eq' hn (const 0)).ite_decide htriv hiter.fst'

/-- **Khachiyan's Theorem (`LPFeasibility ∈ P`)**: rational linear programming feasibility is
decidable in polynomial time on multi-tape Turing machines. -/
theorem lpFeasibility_mem_P : LPFeasibility ∈ P LPFeasibility.encSystem :=
  ⟨lpFeasibleDecider, computableInPolyTime_lpFeasibleDecider,
    fun C ↦ (lpFeasibleDecider_spec C).symm⟩

end Papers.arxiv_2509_26248
