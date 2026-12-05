module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven van den Broek, Marc van Kreveld,
   Wouter Meulemans, Arjen Simons, "Minimizing Vertical Length in Linked Bar Charts",
   arXiv:2511.16812, https://arxiv.org/abs/2511.16812. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.OneInThreeSAT.Reduction
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith

/-!
# Unary 3-Dimensional Matching NP-Hardness

Proves that 3-Dimensional Matching (`ThreeDM`) encoded in **unary** (`encThreeDMUnary`) is
NP-hard via a polynomial-time reduction from `Cslib.Complexity.PositiveOneInExactThreeSATThree`
(which is NP-hard by `Cslib.Complexity.PositiveOneInExactThreeSATThree_npHard`).

This serves as Step 1 of the self-contained strong NP-hardness proof of 3-Partition needed for
Theorem 4 of `arXiv:2511.16812`.

## Main definitions

* `ThreeDMInstance`, `encThreeDMUnary`, `IsThreeDMatching`, `ThreeDM`.
* `satToThreeDM`: polynomial-time reduction mapping an `m`-clause positive exact-1 3SAT instance
  to a unary `ThreeDMInstance` of dimension `4 * m` and `O(m ^ 2)` triples.

## Main results

* `computableInPolyTime_satToThreeDM`: polynomial-time computability into unary encoding.
* `satToThreeDM_mem_iff`: exact yes/no equivalence.
* `threeDM_npHard`: `Cslib.Complexity.NPHard encThreeDMUnary ThreeDM`.
-/

public section

namespace Papers.arxiv_2511_16812

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Unary 3-Dimensional Matching (`ThreeDM`) -/

/-- An instance of 3-Dimensional Matching: dimension `size` and a list of triples in
`{0, ..., size - 1} ^ 3`. -/
@[ext]
structure ThreeDMInstance where
  /-- Common size `q` of the three disjoint index sets `X = Y = Z = {0, ..., q - 1}`. -/
  size : ℕ
  /-- Candidate triples `(x, y, z)`. -/
  triples : List (ℕ × ℕ × ℕ)
  deriving DecidableEq

/-- Unary encoding of a triple `(x, y, z) : ℕ × ℕ × ℕ`. -/
abbrev encTripleUnary : (ℕ × ℕ × ℕ) ↪ List Bool :=
  encPair encUnary (encPair encUnary encUnary)

/-- Unary encoding of a `ThreeDMInstance`: dimension `size` and all triple coordinates in unary. -/
def encThreeDMUnary : ThreeDMInstance ↪ List Bool :=
  ⟨fun inst => encPair encUnary (encList encTripleUnary) (inst.size, inst.triples),
   fun a b h => by
     have hp := (encPair encUnary (encList encTripleUnary)).injective h
     exact ThreeDMInstance.ext (congrArg Prod.fst hp) (congrArg Prod.snd hp)⟩

/-- Unfolding rule for `encThreeDMUnary`. -/
lemma encThreeDMUnary_apply (inst : ThreeDMInstance) :
    encThreeDMUnary inst =
      encPair encUnary (encList encTripleUnary) (inst.size, inst.triples) := by
  rfl

/-- Reading `ThreeDMInstance.size` in unary is polynomial-time. -/
theorem computableInPolyTime_threeDM_size :
    ComputableInPolyTime ThreeDMInstance.size encThreeDMUnary encUnary :=
  (fst encUnary (encList encTripleUnary)).comp
    (of_eq (encIn := encThreeDMUnary)
      (encOut := encPair encUnary (encList encTripleUnary))
      (f := fun inst => (inst.size, inst.triples)) fun _ => rfl)

/-- Reading `ThreeDMInstance.triples` in unary is polynomial-time. -/
theorem computableInPolyTime_threeDM_triples :
    ComputableInPolyTime ThreeDMInstance.triples encThreeDMUnary (encList encTripleUnary) :=
  (snd encUnary (encList encTripleUnary)).comp
    (of_eq (encIn := encThreeDMUnary)
      (encOut := encPair encUnary (encList encTripleUnary))
      (f := fun inst => (inst.size, inst.triples)) fun _ => rfl)

/-- Constructing a `ThreeDMInstance` from unary fields is polynomial-time. -/
theorem computableInPolyTime_threeDM_mk :
    ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ × ℕ) => ThreeDMInstance.mk p.1 p.2)
      (encPair encUnary (encList encTripleUnary)) encThreeDMUnary :=
  of_eq fun _ => rfl

/-- `sel` is a valid 3-dimensional matching of `inst`: every selected triple belongs to
`inst.triples`, and each of the three coordinates covers `{0, ..., inst.size - 1}` once. -/
@[expose] def IsThreeDMatching (inst : ThreeDMInstance) (sel : List (ℕ × ℕ × ℕ)) : Prop :=
  (∀ t ∈ sel, t ∈ inst.triples) ∧
  (sel.map Prod.fst).Perm (List.range inst.size) ∧
  (sel.map fun t => t.2.1).Perm (List.range inst.size) ∧
  (sel.map fun t => t.2.2).Perm (List.range inst.size)

/-- The **3-Dimensional Matching** language (`ThreeDM`): well-formed instances (`< size`) that
admit a 3-dimensional matching. -/
@[expose] def ThreeDM : Set ThreeDMInstance :=
  {inst | (∀ t ∈ inst.triples, t.1 < inst.size ∧ t.2.1 < inst.size ∧ t.2.2 < inst.size) ∧
    ∃ sel, IsThreeDMatching inst sel}

/-! ### 2. Reduction from `PositiveOneInExactThreeSATThree` to Unary `ThreeDM` -/

/-- List of occurrence indices `3 * j + s` (for clause `j < φ.length`, slot `s < 3`) where
variable `v` appears in `φ`. -/
def posList (φ : CNF ℕ) (v : ℕ) : List ℕ :=
  (List.range φ.length).flatMap fun j =>
    ((List.range 3).filter fun s => ((φ.getD j []).getD s (0, false)).1 == v).map fun s =>
      3 * j + s

/-- Cyclic successor of index `r` in a nonempty list `P` of length `d`. -/
private def cyclicNext (P : List ℕ) (r : ℕ) : ℕ :=
  if r + 1 == P.length then P.getD 0 0 else P.getD (r + 1) 0

/-- Polynomial-time reduction from `PositiveOneInExactThreeSATThree` to unary `ThreeDM`.
An `m`-clause formula (`m ≥ 1`) maps to dimension `4 * m` with `3m` false triples `(p, p, p)`,
`3m` clause triples `(3m + j, 3m + j, 3j + s)`, and `3m^2` cyclic true triples
`(P[r], P[(r+1) mod d], 3m + k)`. -/
def satToThreeDM (φ : CNF ℕ) : ThreeDMInstance :=
  if PositiveOneInExactThreeSATThree.syntaxCheck φ then
    let m := φ.length
    if m == 0 then ⟨0, []⟩
    else
      let falseTriples : List (ℕ × ℕ × ℕ) := (List.range (3 * m)).map fun p => (p, p, p)
      let clauseTriples : List (ℕ × ℕ × ℕ) := (List.range m).flatMap fun j =>
        (List.range 3).map fun s => (3 * m + j, 3 * m + j, 3 * j + s)
      let trueTriples : List (ℕ × ℕ × ℕ) := φ.distinctVars.flatMap fun v =>
        let P := posList φ v
        (List.range P.length).flatMap fun r =>
          let p := P.getD r 0
          let pNext := cyclicNext P r
          (List.range m).map fun k => (p, pNext, 3 * m + k)
      ⟨4 * m, falseTriples ++ clauseTriples ++ trueTriples⟩
  else
    ⟨1, []⟩

/-! ### 3. Polynomial-Time Computability into `encThreeDMUnary` -/

private theorem computableInPolyTime_posList :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ => posList p.1 p.2)
      (encPair encCNF encNat) (encList encUnary) := by
  unfold posList
  have hlen : ComputableInPolyTime (fun p : CNF ℕ × ℕ => List.range p.1.length)
      (encPair encCNF encNat) (encList encUnary) := by
    have h1 : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.1.length)
        (encPair encCNF encNat) encUnary :=
      (length_list (encList (encPair encNat encBool))).comp (fst encCNF encNat)
    exact range.comp h1
  have hslot : ComputableInPolyTime
      (fun q : ((CNF ℕ × ℕ) × ℕ) × ℕ =>
        ((q.1.1.1.getD q.1.2 []).getD q.2 (0, false)).1 == q.1.1.2)
      (encPair (encPair (encPair encCNF encNat) encUnary) encUnary) encBool := by
    have hcnf : ComputableInPolyTime
        (fun q : ((CNF ℕ × ℕ) × ℕ) × ℕ => q.1.1.1)
        (encPair (encPair (encPair encCNF encNat) encUnary) encUnary)
        (encList (encList (encPair encNat encBool))) :=
      (fst encCNF encNat).comp ((fst (encPair encCNF encNat) encUnary).comp
        (fst (encPair (encPair encCNF encNat) encUnary) encUnary))
    have hj : ComputableInPolyTime
        (fun q : ((CNF ℕ × ℕ) × ℕ) × ℕ => q.1.2)
        (encPair (encPair (encPair encCNF encNat) encUnary) encUnary) encUnary :=
      (snd (encPair encCNF encNat) encUnary).comp
        (fst (encPair (encPair encCNF encNat) encUnary) encUnary)
    have hclause : ComputableInPolyTime
        (fun q : ((CNF ℕ × ℕ) × ℕ) × ℕ => q.1.1.1.getD q.1.2 [])
        (encPair (encPair (encPair encCNF encNat) encUnary) encUnary)
        (encList (encPair encNat encBool)) :=
      listGetDWithInput (encA := encList (encPair encNat encBool)) hcnf hj []
    have hlit : ComputableInPolyTime
        (fun q : ((CNF ℕ × ℕ) × ℕ) × ℕ => (q.1.1.1.getD q.1.2 []).getD q.2 (0, false))
        (encPair (encPair (encPair encCNF encNat) encUnary) encUnary)
        (encPair encNat encBool) :=
      listGetDWithInput (encA := encPair encNat encBool) hclause
        (snd (encPair (encPair encCNF encNat) encUnary) encUnary) (0, false)
    have hvar : ComputableInPolyTime
        (fun q : ((CNF ℕ × ℕ) × ℕ) × ℕ =>
          ((q.1.1.1.getD q.1.2 []).getD q.2 (0, false)).1)
        (encPair (encPair (encPair encCNF encNat) encUnary) encUnary) encNat :=
      (fst encNat encBool).comp hlit
    have htgt : ComputableInPolyTime
        (fun q : ((CNF ℕ × ℕ) × ℕ) × ℕ => q.1.1.2)
        (encPair (encPair (encPair encCNF encNat) encUnary) encUnary) encNat :=
      (snd encCNF encNat).comp ((fst (encPair encCNF encNat) encUnary).comp
        (fst (encPair (encPair encCNF encNat) encUnary) encUnary))
    exact beq hvar htgt
  have hfilt : ComputableInPolyTime
      (fun q : (CNF ℕ × ℕ) × ℕ =>
        (List.range 3).filter fun s => ((q.1.1.getD q.2 []).getD s (0, false)).1 == q.1.2)
      (encPair (encPair encCNF encNat) encUnary) (encList encUnary) :=
    filterWithInput (encA := encUnary) (const (List.range 3)) hslot
  have hinner : ComputableInPolyTime
      (fun q : (CNF ℕ × ℕ) × ℕ =>
        ((List.range 3).filter fun s =>
          ((q.1.1.getD q.2 []).getD s (0, false)).1 == q.1.2).map fun s => 3 * q.2 + s)
      (encPair (encPair encCNF encNat) encUnary) (encList encUnary) :=
    mapWithInput (encA := encUnary) (encB := encUnary) hfilt (by fun_prop)
  exact flatMapWithInput (encA := encUnary) (encB := encUnary) hlen hinner

attribute [local fun_prop] computableInPolyTime_posList

private theorem computableInPolyTime_cyclicNext :
    ComputableInPolyTime (fun p : List ℕ × ℕ => cyclicNext p.1 p.2)
      (encPair (encList encUnary) encUnary) encUnary := by
  unfold cyclicNext
  have hcond : ComputableInPolyTime (fun p : List ℕ × ℕ => p.2 + 1 == p.1.length)
      (encPair (encList encUnary) encUnary) encBool :=
    unary_beq (by fun_prop) ((length_list encUnary).comp (fst _ _))
  have hthen : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.getD 0 0)
      (encPair (encList encUnary) encUnary) encUnary :=
    (listGetD (encA := encUnary) (encL := encList encUnary) 0).comp
      ((fst _ _).prod (const 0))
  have helse : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.getD (p.2 + 1) 0)
      (encPair (encList encUnary) encUnary) encUnary :=
    (listGetD (encA := encUnary) (encL := encList encUnary) 0).comp
      ((fst (encList encUnary) encUnary).prod
        (unary_add.comp ((snd (encList encUnary) encUnary).prod (const 1))))
  exact hcond.ite' hthen helse

attribute [local fun_prop] computableInPolyTime_cyclicNext

/-- `satToThreeDM` is polynomial-time computable into the unary `ThreeDMInstance` encoding. -/
@[fun_prop]
theorem computableInPolyTime_satToThreeDM :
    ComputableInPolyTime satToThreeDM encCNF encThreeDMUnary := by
  have hm : ComputableInPolyTime (fun φ : CNF ℕ => φ.length) encCNF encUnary :=
    CNF.computableInPolyTime_length (encV := encNat) id'
  have hfalse : ComputableInPolyTime
      (fun φ : CNF ℕ => (List.range (3 * φ.length)).map fun p => (p, p, p))
      encCNF (encList encTripleUnary) :=
    mapWithInput (encA := encUnary) (encB := encTripleUnary)
      (range.comp (by fun_prop)) (by fun_prop)
  have hclauseInner : ComputableInPolyTime
      (fun q : CNF ℕ × ℕ =>
        (List.range 3).map fun s => (3 * q.1.length + q.2, 3 * q.1.length + q.2, 3 * q.2 + s))
      (encPair encCNF encUnary) (encList encTripleUnary) :=
    mapWithInput (encA := encUnary) (encB := encTripleUnary) (const (List.range 3))
      (by
        have hlen : ComputableInPolyTime (fun r : (CNF ℕ × ℕ) × ℕ => r.1.1.length)
            (encPair (encPair encCNF encUnary) encUnary) encUnary :=
          hm.comp ((fst encCNF encUnary).comp (fst _ _))
        fun_prop)
  have hclause : ComputableInPolyTime
      (fun φ : CNF ℕ => (List.range φ.length).flatMap fun j =>
        (List.range 3).map fun s => (3 * φ.length + j, 3 * φ.length + j, 3 * j + s))
      encCNF (encList encTripleUnary) :=
    flatMapWithInput (encA := encUnary) (encB := encTripleUnary) (range.comp hm) hclauseInner
  have htrueK : ComputableInPolyTime
      (fun q : ((CNF ℕ × ℕ) × ℕ) =>
        let P := posList q.1.1 q.1.2
        let p := P.getD q.2 0
        let pNext := cyclicNext P q.2
        (List.range q.1.1.length).map fun k => (p, pNext, 3 * q.1.1.length + k))
      (encPair (encPair encCNF encNat) encUnary) (encList encTripleUnary) := by
    have hP : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × ℕ => posList q.1.1 q.1.2)
        (encPair (encPair encCNF encNat) encUnary) (encList encUnary) :=
      computableInPolyTime_posList.comp (fst _ _)
    have hp : ComputableInPolyTime
        (fun q : (CNF ℕ × ℕ) × ℕ => (posList q.1.1 q.1.2).getD q.2 0)
        (encPair (encPair encCNF encNat) encUnary) encUnary :=
      (listGetD (encA := encUnary) (encL := encList encUnary) 0).comp (hP.prod (snd _ _))
    have hpN : ComputableInPolyTime
        (fun q : (CNF ℕ × ℕ) × ℕ => cyclicNext (posList q.1.1 q.1.2) q.2)
        (encPair (encPair encCNF encNat) encUnary) encUnary :=
      computableInPolyTime_cyclicNext.comp (hP.prod (snd _ _))
    have hlen : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × ℕ => q.1.1.length)
        (encPair (encPair encCNF encNat) encUnary) encUnary :=
      hm.comp ((fst encCNF encNat).comp (fst _ _))
    refine mapWithInput (encA := encUnary) (encB := encTripleUnary) (range.comp hlen) ?_
    have hp' : ComputableInPolyTime
        (fun r : ((CNF ℕ × ℕ) × ℕ) × ℕ => (posList r.1.1.1 r.1.1.2).getD r.1.2 0)
        (encPair (encPair (encPair encCNF encNat) encUnary) encUnary) encUnary :=
      hp.comp (fst _ _)
    have hpN' : ComputableInPolyTime
        (fun r : ((CNF ℕ × ℕ) × ℕ) × ℕ => cyclicNext (posList r.1.1.1 r.1.1.2) r.1.2)
        (encPair (encPair (encPair encCNF encNat) encUnary) encUnary) encUnary :=
      hpN.comp (fst _ _)
    have hlen' : ComputableInPolyTime
        (fun r : ((CNF ℕ × ℕ) × ℕ) × ℕ => r.1.1.1.length)
        (encPair (encPair (encPair encCNF encNat) encUnary) encUnary) encUnary :=
      hlen.comp (fst _ _)
    fun_prop
  have htrueV : ComputableInPolyTime
      (fun q : CNF ℕ × ℕ =>
        let P := posList q.1 q.2
        (List.range P.length).flatMap fun r =>
          let p := P.getD r 0
          let pNext := cyclicNext P r
          (List.range q.1.length).map fun k => (p, pNext, 3 * q.1.length + k))
      (encPair encCNF encNat) (encList encTripleUnary) :=
    flatMapWithInput (encA := encUnary) (encB := encTripleUnary)
      (range.comp ((length_list encUnary).comp computableInPolyTime_posList)) htrueK
  have htrue : ComputableInPolyTime
      (fun φ : CNF ℕ => φ.distinctVars.flatMap fun v =>
        let P := posList φ v
        (List.range P.length).flatMap fun r =>
          let p := P.getD r 0
          let pNext := cyclicNext P r
          (List.range φ.length).map fun k => (p, pNext, 3 * φ.length + k))
      encCNF (encList encTripleUnary) :=
    flatMapWithInput (encA := encNat) (encB := encTripleUnary)
      (CNF.computableInPolyTime_distinctVars encNat) htrueV
  have hallTriples : ComputableInPolyTime
      (fun φ : CNF ℕ =>
        ((List.range (3 * φ.length)).map fun p => (p, p, p)) ++
        ((List.range φ.length).flatMap fun j =>
          (List.range 3).map fun s => (3 * φ.length + j, 3 * φ.length + j, 3 * j + s)) ++
        (φ.distinctVars.flatMap fun v =>
          let P := posList φ v
          (List.range P.length).flatMap fun r =>
            let p := P.getD r 0
            let pNext := cyclicNext P r
            (List.range φ.length).map fun k => (p, pNext, 3 * φ.length + k)))
      encCNF (encList encTripleUnary) :=
    (listAppend encTripleUnary).comp
      (((listAppend encTripleUnary).comp (hfalse.prod hclause)).prod htrue)
  have hmain : ComputableInPolyTime
      (fun φ : CNF ℕ => ThreeDMInstance.mk (4 * φ.length)
        (((List.range (3 * φ.length)).map fun p => (p, p, p)) ++
        ((List.range φ.length).flatMap fun j =>
          (List.range 3).map fun s => (3 * φ.length + j, 3 * φ.length + j, 3 * j + s)) ++
        (φ.distinctVars.flatMap fun v =>
          let P := posList φ v
          (List.range P.length).flatMap fun r =>
            let p := P.getD r 0
            let pNext := cyclicNext P r
            (List.range φ.length).map fun k => (p, pNext, 3 * φ.length + k))))
      encCNF encThreeDMUnary :=
    computableInPolyTime_threeDM_mk.comp
      ((by fun_prop : ComputableInPolyTime (fun φ : CNF ℕ => 4 * φ.length) encCNF encUnary).prod
        hallTriples)
  have hzero : ComputableInPolyTime (fun φ : CNF ℕ => φ.length == 0) encCNF encBool :=
    unary_beq hm (const 0)
  have hinner : ComputableInPolyTime
      (fun φ : CNF ℕ => if φ.length == 0 then (⟨0, []⟩ : ThreeDMInstance) else
        ThreeDMInstance.mk (4 * φ.length)
          (((List.range (3 * φ.length)).map fun p => (p, p, p)) ++
          ((List.range φ.length).flatMap fun j =>
            (List.range 3).map fun s => (3 * φ.length + j, 3 * φ.length + j, 3 * j + s)) ++
          (φ.distinctVars.flatMap fun v =>
            let P := posList φ v
            (List.range P.length).flatMap fun r =>
              let p := P.getD r 0
              let pNext := cyclicNext P r
              (List.range φ.length).map fun k => (p, pNext, 3 * φ.length + k))))
      encCNF encThreeDMUnary :=
    hzero.ite' (const (⟨0, []⟩ : ThreeDMInstance)) hmain
  have hres := PositiveOneInExactThreeSATThree.computableInPolyTime_syntaxCheck.ite'
    hinner (const (⟨1, []⟩ : ThreeDMInstance))
  exact hres

/-! ### 4. Correctness of `satToThreeDM` -/

/-- Variable at occurrence index `p < 3 * φ.length` (`j = p / 3`, `s = p % 3`). -/
private def occVar (φ : CNF ℕ) (p : ℕ) : ℕ :=
  ((φ.getD (p / 3) []).getD (p % 3) (0, false)).1

private lemma mem_posList_iff (φ : CNF ℕ) (v p : ℕ) :
    p ∈ posList φ v ↔ p < 3 * φ.length ∧ occVar φ p = v := by
  simp only [posList, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    beq_iff_eq, occVar]
  constructor
  · rintro ⟨j, hj, s, ⟨hs, hvar⟩, rfl⟩
    refine ⟨by omega, ?_⟩
    have hdiv : (3 * j + s) / 3 = j := by omega
    have hmod : (3 * j + s) % 3 = s := by omega
    rw [hdiv, hmod]; exact hvar
  · rintro ⟨hp, hvar⟩
    exact ⟨p / 3, by omega, p % 3, ⟨by omega, hvar⟩, by omega⟩

private lemma nodup_posList (φ : CNF ℕ) (v : ℕ) : (posList φ v).Nodup := by
  unfold posList
  refine List.nodup_flatMap.2 ⟨fun j _ => ?_, ?_⟩
  · exact (List.nodup_range.filter _).map fun a b hab => by omega
  · refine List.nodup_range.imp_of_mem fun {j₁ j₂} _ _ hne => ?_
    refine List.disjoint_left.2 fun x hx₁ hx₂ => ?_
    simp only [List.mem_map, List.mem_filter, List.mem_range] at hx₁ hx₂
    obtain ⟨s₁, ⟨hs₁, _⟩, rfl⟩ := hx₁
    obtain ⟨s₂, ⟨hs₂, _⟩, heq⟩ := hx₂
    omega

private lemma occVar_mem_distinctVars {φ : CNF ℕ}
    (hcl : ∀ c ∈ φ, c.length = 3 ∧ (c.map Prod.fst).Nodup) {p : ℕ}
    (hp : p < 3 * φ.length) :
    occVar φ p ∈ φ.distinctVars := by
  rw [CNF.mem_distinctVars]
  have hj : p / 3 < φ.length := by omega
  have hcl_j := hcl φ[p / 3] (List.getElem_mem hj)
  have hs : p % 3 < φ[p / 3].length := by omega
  rw [CNF.mem_vars]
  refine ⟨φ[p / 3], List.getElem_mem hj, φ[p / 3][p % 3].2, ?_⟩
  have hmem : (φ[p / 3][p % 3].1, φ[p / 3][p % 3].2) ∈ φ[p / 3] := List.getElem_mem hs
  have heq : occVar φ p = φ[p / 3][p % 3].1 := by
    unfold occVar
    rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hs]
  rw [heq]; exact hmem

private lemma mem_posList_of_lt {φ : CNF ℕ} {p : ℕ} (hp : p < 3 * φ.length) :
    p ∈ posList φ (occVar φ p) :=
  (mem_posList_iff φ (occVar φ p) p).2 ⟨hp, rfl⟩

private lemma cyclicNext_mem {P : List ℕ} {r : ℕ} (hr : r < P.length) :
    cyclicNext P r ∈ P := by
  unfold cyclicNext
  by_cases hlast : r + 1 = P.length
  · rw [ite_eq_left (beq_iff_eq.2 hlast), List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  · rw [ite_eq_right (by simpa using hlast), List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _

private lemma cyclicNext_eq_getElem {P : List ℕ} {r : ℕ} (hr : r < P.length) :
    cyclicNext P r = P[(r + 1) % P.length]'(Nat.mod_lt _ (by omega)) := by
  unfold cyclicNext
  by_cases hlast : r + 1 = P.length
  · rw [ite_eq_left (beq_iff_eq.2 hlast), List.getD_eq_getElem _ _ (by omega)]
    congr 1; simp [hlast]
  · rw [ite_eq_right (by simpa using hlast), List.getD_eq_getElem _ _ (by omega)]
    congr 1; exact (Nat.mod_eq_of_lt (by omega)).symm

private lemma perm_map_cyclicNext (P : List ℕ) :
    ((List.range P.length).map fun r => cyclicNext P r).Perm P := by
  cases P with
  | nil => simp
  | cons x xs =>
    have hlen : (x :: xs).length = xs.length + 1 := rfl
    have hrot : ((List.range (xs.length + 1)).map fun r => cyclicNext (x :: xs) r) =
        xs ++ [x] := by
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
      simp only [List.getElem_map, List.getElem_range]
      rw [cyclicNext_eq_getElem (by simpa using hi₁)]
      by_cases hi : i < xs.length
      · have hmod : (i + 1) % (xs.length + 1) = i + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hlen, hmod, List.getElem_cons_succ, List.getElem_append_left hi]
      · have hi_eq : i = xs.length := by simp at hi₁; omega
        subst hi_eq
        simp [hlen]
    rw [hlen, hrot]
    exact List.perm_append_singleton x xs

private lemma map_getD_range (P : List ℕ) :
    (List.range P.length).map (fun r => P.getD r 0) = P := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
  simp only [List.getElem_map, List.getElem_range]
  exact List.getD_eq_getElem _ _ hi₂

private lemma satToThreeDM_triples_lt (φ : CNF ℕ) :
    ∀ t ∈ (satToThreeDM φ).triples,
      t.1 < (satToThreeDM φ).size ∧ t.2.1 < (satToThreeDM φ).size ∧
      t.2.2 < (satToThreeDM φ).size := by
  by_cases hs : PositiveOneInExactThreeSATThree.syntaxCheck φ = true
  · by_cases hm : φ.length = 0
    · simp [satToThreeDM, hs, hm]
    · have hmb : (φ.length == 0) = false := beq_false_of_ne hm
      intro t ht
      simp only [satToThreeDM, hs, hmb, ↓reduceIte, Bool.false_eq_true, List.mem_append] at ht ⊢
      rcases ht with (ht | ht) | ht
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
        rw [List.mem_range] at hp; dsimp only; omega
      · obtain ⟨j, hj, h2⟩ := List.mem_flatMap.1 ht
        obtain ⟨s, hs', rfl⟩ := List.mem_map.1 h2
        rw [List.mem_range] at hj hs'; dsimp only; omega
      · obtain ⟨v, _, h1⟩ := List.mem_flatMap.1 ht
        obtain ⟨r, hr, h2⟩ := List.mem_flatMap.1 h1
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 h2
        rw [List.mem_range] at hr hk
        have hp_mem : (posList φ v).getD r 0 ∈ posList φ v := by
          rw [List.getD_eq_getElem _ _ hr]; exact List.getElem_mem hr
        have hpN_mem : cyclicNext (posList φ v) r ∈ posList φ v := cyclicNext_mem hr
        have hp_lt := ((mem_posList_iff φ v _).1 hp_mem).1
        have hpN_lt := ((mem_posList_iff φ v _).1 hpN_mem).1
        dsimp only; omega
  · simp [satToThreeDM, hs]

private lemma notMem_threeDM_bad : (⟨1, []⟩ : ThreeDMInstance) ∉ ThreeDM := by
  rintro ⟨_, sel, hsel, hfst, _, _⟩
  have h0 : 0 ∈ sel.map Prod.fst := hfst.symm.subset (by simp)
  obtain ⟨t, ht, _⟩ := List.mem_map.1 h0
  exact List.not_mem_nil (hsel t ht)

private lemma clause_evalOne_iff {c : Clause ℕ} (hlen : c.length = 3)
    (hpos : ∀ l ∈ c, l.2 = true) (τ : ℕ → Bool) :
    c.evalOne τ = true ↔
      ∃! s : Fin 3, τ (c.getD s.val (0, false)).1 = true := by
  rcases c with _ | ⟨l₀, _ | ⟨l₁, _ | ⟨l₂, _ | ⟨l₃, rest⟩⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · have h0 : l₀.2 = true := hpos l₀ (by simp)
    have h1 : l₁.2 = true := hpos l₁ (by simp)
    have h2 : l₂.2 = true := hpos l₂ (by simp)
    rcases l₀ with ⟨v₀, b₀⟩
    rcases l₁ with ⟨v₁, b₁⟩
    rcases l₂ with ⟨v₂, b₂⟩
    subst h0; subst h1; subst h2
    simp only [Clause.evalOne, Literal.eval, beq_true, List.countP_cons, List.countP_nil,
      beq_iff_eq]
    cases hτ0 : τ v₀ <;> cases hτ1 : τ v₁ <;> cases hτ2 : τ v₂
    · simp only [Bool.false_eq_true, ite_false, Nat.zero_add, show (0 = 1) = False by decide,
        false_iff]
      rintro ⟨s, hs, _⟩; fin_cases s <;> simp [hτ0, hτ1, hτ2] at hs
    · simp only [Bool.false_eq_true, ite_true, ite_false, Nat.zero_add, true_iff]
      refine ⟨2, by simp [hτ2], fun s hs => ?_⟩
      fin_cases s <;> simp [hτ0, hτ1, hτ2] at hs ⊢
    · simp only [Bool.false_eq_true, ite_true, ite_false, Nat.zero_add, true_iff]
      refine ⟨1, by simp [hτ1], fun s hs => ?_⟩
      fin_cases s <;> simp [hτ0, hτ1, hτ2] at hs ⊢
    · simp only [Bool.false_eq_true, ite_true, ite_false, Nat.zero_add,
        show (1 + 1 = 1) = False by decide, false_iff]
      rintro ⟨s, _, hu⟩
      have h1 := hu 1 (by simp [hτ1])
      have h2 := hu 2 (by simp [hτ2])
      exact absurd (h1.trans h2.symm) (by decide)
    · simp only [Bool.false_eq_true, ite_true, ite_false, Nat.zero_add, true_iff]
      refine ⟨0, by simp [hτ0], fun s hs => ?_⟩
      fin_cases s <;> simp [hτ0, hτ1, hτ2] at hs ⊢
    · simp only [Bool.false_eq_true, ite_true, ite_false, Nat.zero_add,
        show (1 + 1 = 1) = False by decide, false_iff]
      rintro ⟨s, _, hu⟩
      have h0 := hu 0 (by simp [hτ0])
      have h2 := hu 2 (by simp [hτ2])
      exact absurd (h0.trans h2.symm) (by decide)
    · simp only [Bool.false_eq_true, ite_true, ite_false, Nat.zero_add,
        show (1 + 1 = 1) = False by decide, false_iff]
      rintro ⟨s, _, hu⟩
      have h0 := hu 0 (by simp [hτ0])
      have h1 := hu 1 (by simp [hτ1])
      exact absurd (h0.trans h1.symm) (by decide)
    · simp only [ite_true, Nat.zero_add, show (1 + 1 + 1 = 1) = False by decide, false_iff]
      rintro ⟨s, _, hu⟩
      have h0 := hu 0 (by simp [hτ0])
      have h1 := hu 1 (by simp [hτ1])
      exact absurd (h0.trans h1.symm) (by decide)
  · simp at hlen

/-- Forward direction: an exact-1 satisfying assignment of `φ` yields a 3-dimensional matching of
`satToThreeDM φ`. -/
private lemma threeDM_of_sat {φ : CNF ℕ}
    (hs : PositiveOneInExactThreeSATThree.syntaxCheck φ = true) (hsat : φ.OneSatisfiable) :
    satToThreeDM φ ∈ ThreeDM := by
  refine ⟨satToThreeDM_triples_lt φ, ?_⟩
  obtain ⟨hcl, hpos, _⟩ := (PositiveOneInExactThreeSATThree.syntaxCheck_iff φ).1 hs
  rw [OneSAT.positiveCheck_iff] at hpos
  obtain ⟨τ, hτ⟩ := hsat
  set m := φ.length
  by_cases hm0 : m = 0
  · refine ⟨[], ?_⟩
    simp [satToThreeDM, hs, m, hm0, IsThreeDMatching]
  have hm0b : (m == 0) = false := beq_false_of_ne hm0
  have hsize : (satToThreeDM φ).size = 4 * m := by
    simp [satToThreeDM, hs, m, hm0b]
  have hcl_one : ∀ j < m, ∃! s : Fin 3, τ (occVar φ (3 * j + s.val)) = true := by
    intro j hj
    have hev : φ[j].evalOne τ = true := List.all_eq_true.1 hτ _ (List.getElem_mem hj)
    obtain ⟨s₀, hs₀, huniq⟩ := (clause_evalOne_iff (hcl _ (List.getElem_mem hj)).1
      (hpos _ (List.getElem_mem hj)) τ).1 hev
    have heq_occ : ∀ s : Fin 3, occVar φ (3 * j + s.val) = (φ[j].getD s.val (0, false)).1 := by
      intro s
      have hdiv : (3 * j + s.val) / 3 = j := by omega
      have hmod : (3 * j + s.val) % 3 = s.val := by omega
      simp only [occVar, hdiv, hmod, List.getD_eq_getElem _ _ hj]
    exact ⟨s₀, by dsimp only; rw [heq_occ]; exact hs₀,
      fun s h => huniq s (by dsimp only at h ⊢; rwa [heq_occ] at h)⟩
  -- Choose the unique true slot `s_j < 3` in each clause `j < m`.
  let slotOf (j : ℕ) : ℕ :=
    if h0 : τ (occVar φ (3 * j + 0)) then 0
    else if h1 : τ (occVar φ (3 * j + 1)) then 1
    else 2
  have hslot_lt : ∀ j < m, slotOf j < 3 := by
    intro j _; unfold slotOf; split_ifs <;> omega
  have hslot_true : ∀ j < m, τ (occVar φ (3 * j + slotOf j)) = true := by
    intro j hj
    obtain ⟨s, hs_true, _⟩ := hcl_one j hj
    unfold slotOf
    split_ifs with h0 h1
    · exact h0
    · exact h1
    · have hs2 : s = 2 := by
        fin_cases s
        · exact absurd hs_true (by simpa using h0)
        · exact absurd hs_true (by simpa using h1)
        · rfl
      subst hs2; exact hs_true
  have hslot_unique : ∀ j < m, ∀ s < 3, τ (occVar φ (3 * j + s)) = true → s = slotOf j := by
    intro j hj s hs_lt hst
    obtain ⟨s₀, _, hs_uniq⟩ := hcl_one j hj
    have h1 : (⟨s, hs_lt⟩ : Fin 3) = s₀ := hs_uniq ⟨s, hs_lt⟩ hst
    have h2 : (⟨slotOf j, hslot_lt j hj⟩ : Fin 3) = s₀ :=
      hs_uniq ⟨slotOf j, hslot_lt j hj⟩ (hslot_true j hj)
    exact congrArg Fin.val (h1.trans h2.symm)
  -- Build the matching `sel` from the `m` clause triples and `3m` variable-cycle triples.
  let selC : List (ℕ × ℕ × ℕ) :=
    (List.range m).map fun j => (3 * m + j, 3 * m + j, 3 * j + slotOf j)
  let selV : List (ℕ × ℕ × ℕ) :=
    φ.distinctVars.flatMap fun v =>
      let P := posList φ v
      if τ v then
        (List.range P.length).map fun r =>
          let p := P.getD r 0
          (p, cyclicNext P r, 3 * m + p / 3)
      else
        P.map fun p => (p, p, p)
  -- Shared partition fact: `(φ.distinctVars.flatMap (posList φ)).Perm (List.range (3 * m))`.
  have hpart : (φ.distinctVars.flatMap (posList φ)).Perm (List.range (3 * m)) := by
    have hnd : (φ.distinctVars.flatMap (posList φ)).Nodup := by
      refine List.nodup_flatMap.2 ⟨fun v _ => nodup_posList φ v, ?_⟩
      refine (CNF.nodup_distinctVars φ).imp_of_mem fun {v₁ v₂} _ _ hne => ?_
      refine List.disjoint_left.2 fun p hp₁ hp₂ => hne ?_
      exact ((mem_posList_iff φ v₁ p).1 hp₁).2.symm.trans
        ((mem_posList_iff φ v₂ p).1 hp₂).2
    refine (List.perm_ext_iff_of_nodup hnd List.nodup_range).2 fun p => ?_
    simp only [List.mem_flatMap, List.mem_range]
    constructor
    · rintro ⟨v, _, hp⟩; exact ((mem_posList_iff φ v p).1 hp).1
    · intro hp; exact ⟨occVar φ p, occVar_mem_distinctVars hcl hp, mem_posList_of_lt hp⟩
  have hrange4 : List.range (4 * m) = List.range (3 * m) ++ (List.range m).map (3 * m + ·) := by
    rw [show 4 * m = 3 * m + m by omega, List.range_add]
  refine ⟨selC ++ selV, ?_, ?_, ?_, ?_⟩
  · -- Membership in `(satToThreeDM φ).triples`.
    intro t ht
    simp only [satToThreeDM, hs, ↓reduceIte, m, hm0b, Bool.false_eq_true]
    rcases List.mem_append.1 ht with hC | hV
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hC
      rw [List.mem_range] at hj
      refine List.mem_append_left _ (List.mem_append_right _ ?_)
      exact List.mem_flatMap.2 ⟨j, List.mem_range.2 hj,
        List.mem_map.2 ⟨slotOf j, List.mem_range.2 (hslot_lt j hj), rfl⟩⟩
    · obtain ⟨v, hv, htv⟩ := List.mem_flatMap.1 hV
      by_cases hτv : τ v = true
      · rw [ite_eq_left hτv] at htv
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 htv
        rw [List.mem_range] at hr
        have hp_mem : (posList φ v).getD r 0 ∈ posList φ v := by
          rw [List.getD_eq_getElem _ _ hr]; exact List.getElem_mem hr
        have hp_lt := ((mem_posList_iff φ v _).1 hp_mem).1
        refine List.mem_append_right _ ?_
        exact List.mem_flatMap.2 ⟨v, hv, List.mem_flatMap.2 ⟨r, List.mem_range.2 hr,
          List.mem_map.2 ⟨(posList φ v).getD r 0 / 3, List.mem_range.2 (by omega), rfl⟩⟩⟩
      · rw [ite_eq_right hτv] at htv
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 htv
        have hp_lt := ((mem_posList_iff φ v p).1 hp).1
        refine List.mem_append_left _ (List.mem_append_left _ ?_)
        exact List.mem_map.2 ⟨p, List.mem_range.2 hp_lt, rfl⟩
  · -- Coordinate 1 (`X`).
    rw [hsize, List.map_append, hrange4]
    have hC1 : selC.map Prod.fst = (List.range m).map (3 * m + ·) := by
      simp [selC]
    have hV1 : selV.map Prod.fst = φ.distinctVars.flatMap (posList φ) := by
      simp only [selV, List.map_flatMap]
      congr 1; funext v
      by_cases hτv : τ v = true
      · rw [ite_eq_left hτv, List.map_map]; exact map_getD_range (posList φ v)
      · simp only [ite_eq_right hτv, List.map_map, Function.comp_def, List.map_id']
    rw [hC1, hV1]
    exact (List.perm_append_comm).trans (hpart.append_right _)
  · -- Coordinate 2 (`Y`).
    rw [hsize, List.map_append, hrange4]
    have hC2 : (selC.map fun t => t.2.1) = (List.range m).map (3 * m + ·) := by
      simp [selC]
    have hV2 : (selV.map fun t => t.2.1).Perm (φ.distinctVars.flatMap (posList φ)) := by
      simp only [selV, List.map_flatMap]
      have hflat : ∀ L : List ℕ,
          (L.flatMap fun v =>
            (if τ v then (List.range (posList φ v).length).map fun r =>
              ((posList φ v).getD r 0, cyclicNext (posList φ v) r,
                3 * m + (posList φ v).getD r 0 / 3)
            else (posList φ v).map fun p => (p, p, p)).map fun t => t.2.1).Perm
          (L.flatMap (posList φ)) := by
        intro L
        induction L with
        | nil => simp
        | cons v vs ih =>
          simp only [List.flatMap_cons]
          refine List.Perm.append ?_ ih
          by_cases hτv : τ v = true
          · rw [ite_eq_left hτv, List.map_map]; exact perm_map_cyclicNext (posList φ v)
          · simp only [ite_eq_right hτv, List.map_map, Function.comp_def, List.map_id']
            exact List.Perm.refl _
      exact hflat φ.distinctVars
    rw [hC2]
    exact (List.perm_append_comm).trans ((hV2.trans hpart).append_right _)
  · -- Coordinate 3 (`Z`).
    rw [hsize]
    -- Prove nodup + exact membership of `{0, ..., 4m - 1}`!
    have hC3 : (selC.map fun t => t.2.2) = (List.range m).map fun j => 3 * j + slotOf j := by
      simp [selC]
    have hC3_nd : (selC.map fun t => t.2.2).Nodup := by
      rw [hC3]
      refine List.nodup_range.map_on fun j₁ hj₁ j₂ hj₂ heq => ?_
      rw [List.mem_range] at hj₁ hj₂
      have h1 := hslot_lt j₁ hj₁; have h2 := hslot_lt j₂ hj₂; omega
    have hV3_eq : (selV.map fun t => t.2.2) =
        φ.distinctVars.flatMap fun v =>
          if τ v then (posList φ v).map fun p => 3 * m + p / 3
          else posList φ v := by
      simp only [selV, List.map_flatMap]
      congr 1; funext v
      by_cases hτv : τ v = true
      · simp only [ite_eq_left hτv, List.map_map, Function.comp_def]
        have hcomp : (fun r => 3 * m + (posList φ v).getD r 0 / 3) =
            (fun p => 3 * m + p / 3) ∘ (fun r => (posList φ v).getD r 0) := rfl
        rw [hcomp, ← List.map_map, map_getD_range]
      · simp only [ite_eq_right hτv, List.map_map, Function.comp_def, List.map_id']
    have hV3_nd : (selV.map fun t => t.2.2).Nodup := by
      rw [hV3_eq]
      refine List.nodup_flatMap.2 ⟨fun v _ => ?_, ?_⟩
      · by_cases hτv : τ v = true
        · rw [ite_eq_left hτv]
          refine (nodup_posList φ v).map_on fun p₁ hp₁ p₂ hp₂ heq => ?_
          have h1 := (mem_posList_iff φ v p₁).1 hp₁
          have h2 := (mem_posList_iff φ v p₂).1 hp₂
          have hdiv : p₁ / 3 = p₂ / 3 := by omega
          have hs1 := hslot_unique (p₁ / 3) (by omega) (p₁ % 3) (by omega) (by
            have : 3 * (p₁ / 3) + p₁ % 3 = p₁ := by omega
            rw [this, h1.2]; exact hτv)
          have hs2 := hslot_unique (p₂ / 3) (by omega) (p₂ % 3) (by omega) (by
            have : 3 * (p₂ / 3) + p₂ % 3 = p₂ := by omega
            rw [this, h2.2]; exact hτv)
          have hmod : p₁ % 3 = p₂ % 3 := by rw [hs1, hs2, hdiv]
          omega
        · rw [ite_eq_right hτv]; exact nodup_posList φ v
      · refine (CNF.nodup_distinctVars φ).imp_of_mem fun {v₁ v₂} _ _ hne => ?_
        refine List.disjoint_left.2 fun x hx₁ hx₂ => hne ?_
        dsimp only at hx₁ hx₂
        by_cases h1 : τ v₁ = true <;> by_cases h2 : τ v₂ = true
        · rw [ite_eq_left h1] at hx₁; rw [ite_eq_left h2] at hx₂
          obtain ⟨p₁, hp₁, rfl⟩ := List.mem_map.1 hx₁
          obtain ⟨p₂, hp₂, heq⟩ := List.mem_map.1 hx₂
          have h1' := (mem_posList_iff φ v₁ p₁).1 hp₁
          have h2' := (mem_posList_iff φ v₂ p₂).1 hp₂
          have hdiv : p₁ / 3 = p₂ / 3 := by omega
          have hs1 := hslot_unique (p₁ / 3) (by omega) (p₁ % 3) (by omega) (by
            have : 3 * (p₁ / 3) + p₁ % 3 = p₁ := by omega
            rw [this, h1'.2]; exact h1)
          have hs2 := hslot_unique (p₂ / 3) (by omega) (p₂ % 3) (by omega) (by
            have : 3 * (p₂ / 3) + p₂ % 3 = p₂ := by omega
            rw [this, h2'.2]; exact h2)
          have hmod : p₁ % 3 = p₂ % 3 := by rw [hs1, hs2, hdiv]
          have hp_eq : p₁ = p₂ := by omega
          subst hp_eq; exact h1'.2.symm.trans h2'.2
        · rw [ite_eq_left h1] at hx₁; rw [ite_eq_right h2] at hx₂
          obtain ⟨p₁, _, rfl⟩ := List.mem_map.1 hx₁
          have hlt := ((mem_posList_iff φ v₂ _).1 hx₂).1; omega
        · rw [ite_eq_right h1] at hx₁; rw [ite_eq_left h2] at hx₂
          obtain ⟨p₂, _, heq⟩ := List.mem_map.1 hx₂
          have hlt := ((mem_posList_iff φ v₁ _).1 hx₁).1; omega
        · rw [ite_eq_right h1] at hx₁; rw [ite_eq_right h2] at hx₂
          exact ((mem_posList_iff φ v₁ x).1 hx₁).2.symm.trans
            ((mem_posList_iff φ v₂ x).1 hx₂).2
    have hdisj : List.Disjoint (selC.map fun t => t.2.2) (selV.map fun t => t.2.2) := by
      rw [hC3, hV3_eq]
      refine List.disjoint_left.2 fun x hxC hxV => ?_
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hxC
      rw [List.mem_range] at hj
      obtain ⟨v, _, hvx⟩ := List.mem_flatMap.1 hxV
      have hlt_x : 3 * j + slotOf j < 3 * m := by have := hslot_lt j hj; omega
      by_cases hτv : τ v = true
      · rw [ite_eq_left hτv] at hvx
        obtain ⟨p, _, heq⟩ := List.mem_map.1 hvx; omega
      · rw [ite_eq_right hτv] at hvx
        have hv_eq := ((mem_posList_iff φ v _).1 hvx).2
        have htr := hslot_true j hj
        rw [hv_eq] at htr
        exact hτv htr
    rw [List.map_append]
    refine (List.perm_ext_iff_of_nodup
      (List.nodup_append.2 ⟨hC3_nd, hV3_nd, fun a ha b hb heq => hdisj ha (heq ▸ hb)⟩)
      List.nodup_range).2 fun x => ?_
    simp only [List.mem_append, List.mem_range, hC3, hV3_eq, List.mem_map, List.mem_flatMap]
    constructor
    · rintro (⟨j, hj, rfl⟩ | ⟨v, _, hvx⟩)
      · have := hslot_lt j hj; omega
      · by_cases hτv : τ v = true
        · rw [ite_eq_left hτv] at hvx
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hvx
          have := ((mem_posList_iff φ v p).1 hp).1; omega
        · rw [ite_eq_right hτv] at hvx
          have := ((mem_posList_iff φ v x).1 hvx).1; omega
    · intro hx
      by_cases hlt : x < 3 * m
      · by_cases hτx : τ (occVar φ x) = true
        · left
          refine ⟨x / 3, by omega, ?_⟩
          have hs_eq := hslot_unique (x / 3) (by omega) (x % 3) (by omega) (by
            have : 3 * (x / 3) + x % 3 = x := by omega
            rw [this]; exact hτx)
          omega
        · right
          refine ⟨occVar φ x, occVar_mem_distinctVars hcl hlt, ?_⟩
          rw [ite_eq_right hτx]
          exact mem_posList_of_lt hlt
      · right
        set j := x - 3 * m
        have hj : j < m := by omega
        set p := 3 * j + slotOf j
        have hp : p < 3 * m := by have := hslot_lt j hj; omega
        refine ⟨occVar φ p, occVar_mem_distinctVars hcl hp, ?_⟩
        rw [ite_eq_left (hslot_true j hj)]
        refine List.mem_map.2 ⟨p, mem_posList_of_lt hp, ?_⟩
        have := hslot_lt j hj
        omega

/-- Backward direction: a 3-dimensional matching of `satToThreeDM φ` yields an exact-1
satisfying assignment of `φ`. -/
private lemma sat_of_threeDM {φ : CNF ℕ}
    (hs : PositiveOneInExactThreeSATThree.syntaxCheck φ = true)
    (h3 : satToThreeDM φ ∈ ThreeDM) :
    φ.OneSatisfiable := by
  obtain ⟨hcl, hpos, _⟩ := (PositiveOneInExactThreeSATThree.syntaxCheck_iff φ).1 hs
  rw [OneSAT.positiveCheck_iff] at hpos
  set m := φ.length
  by_cases hm0 : m = 0
  · refine ⟨fun _ => false, ?_⟩
    have hemp : φ = [] := List.eq_nil_of_length_eq_zero hm0
    simp [hemp, CNF.evalOne]
  have hm0b : (m == 0) = false := beq_false_of_ne hm0
  have hsize : (satToThreeDM φ).size = 4 * m := by
    simp [satToThreeDM, hs, m, hm0b]
  obtain ⟨_, sel, hsel, hX, hY, hZ⟩ := h3
  rw [hsize] at hX hY hZ
  have hmem_triples : ∀ t ∈ sel,
      (∃ p < 3 * m, t = (p, p, p)) ∨
      (∃ j < m, ∃ s < 3, t = (3 * m + j, 3 * m + j, 3 * j + s)) ∨
      (∃ v ∈ φ.distinctVars, ∃ r < (posList φ v).length, ∃ k < m,
        t = ((posList φ v).getD r 0, cyclicNext (posList φ v) r, 3 * m + k)) := by
    intro t ht
    have h1 := hsel t ht
    simp only [satToThreeDM, hs, ↓reduceIte, m, hm0b, Bool.false_eq_true,
      List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at h1
    rcases h1 with (⟨p, hp, rfl⟩ | ⟨j, hj, s, hs', rfl⟩) | ⟨v, hv, r, hr, k, hk, rfl⟩
    · exact Or.inl ⟨p, hp, rfl⟩
    · exact Or.inr (Or.inl ⟨j, hj, s, hs', rfl⟩)
    · exact Or.inr (Or.inr ⟨v, hv, r, hr, k, hk, rfl⟩)
  -- Uniqueness of coordinates in `sel` via `Perm (List.range (4 * m))`.
  have hX_nd : (sel.map Prod.fst).Nodup := hX.nodup_iff.2 List.nodup_range
  have hY_nd : (sel.map fun t => t.2.1).Nodup := hY.nodup_iff.2 List.nodup_range
  have hZ_nd : (sel.map fun t => t.2.2).Nodup := hZ.nodup_iff.2 List.nodup_range
  have nodup_map_inj : ∀ {l : List (ℕ × ℕ × ℕ)} {f : ℕ × ℕ × ℕ → ℕ},
      (l.map f).Nodup → ∀ {x y}, x ∈ l → y ∈ l → f x = f y → x = y := by
    intro l f hnd
    induction l with
    | nil => intro x y hx; simp at hx
    | cons a as ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      intro x y hx hy hfeq
      rcases List.mem_cons.1 hx with rfl | hx' <;> rcases List.mem_cons.1 hy with rfl | hy'
      · rfl
      · exact absurd (List.mem_map.2 ⟨y, hy', hfeq.symm⟩) hnd.1
      · exact absurd (List.mem_map.2 ⟨x, hx', hfeq⟩) hnd.1
      · exact ih hnd.2 hx' hy' hfeq
  have uniqX : ∀ {t₁ t₂}, t₁ ∈ sel → t₂ ∈ sel → t₁.1 = t₂.1 → t₁ = t₂ :=
    fun ht₁ ht₂ heq => nodup_map_inj hX_nd ht₁ ht₂ heq
  have uniqY : ∀ {t₁ t₂}, t₁ ∈ sel → t₂ ∈ sel →
      t₁.2.1 = t₂.2.1 → t₁ = t₂ :=
    fun ht₁ ht₂ heq => nodup_map_inj hY_nd ht₁ ht₂ heq
  have uniqZ : ∀ {t₁ t₂}, t₁ ∈ sel → t₂ ∈ sel →
      t₁.2.2 = t₂.2.2 → t₁ = t₂ :=
    fun ht₁ ht₂ heq => nodup_map_inj hZ_nd ht₁ ht₂ heq
  -- Cycle propagation: if `F(P[(r+1) mod d]) ∈ sel` then `F(P[r]) ∈ sel`.
  have hstep : ∀ v ∈ φ.distinctVars, ∀ r (hr : r < (posList φ v).length),
      (cyclicNext (posList φ v) r, cyclicNext (posList φ v) r,
        cyclicNext (posList φ v) r) ∈ sel →
      ((posList φ v).getD r 0, (posList φ v).getD r 0, (posList φ v).getD r 0) ∈ sel := by
    intro v hv r hr hnext
    set p := (posList φ v).getD r 0
    have hp_mem : p ∈ posList φ v := by
      dsimp only [p]; rw [List.getD_eq_getElem _ _ hr]; exact List.getElem_mem hr
    have hp_lt : p < 3 * m := ((mem_posList_iff φ v p).1 hp_mem).1
    have hp_inX : p ∈ sel.map Prod.fst := hX.symm.subset (List.mem_range.2 (by omega))
    obtain ⟨t, ht_sel, ht1⟩ := List.mem_map.1 hp_inX
    rcases hmem_triples t ht_sel with ⟨p', _, rfl⟩ | ⟨j, _, s, _, rfl⟩ |
        ⟨v', _, r', hr', k, _, rfl⟩
    · dsimp only at ht1; subst ht1; exact ht_sel
    · dsimp only at ht1; omega
    · dsimp only at ht1
      have hp'_mem : (posList φ v').getD r' 0 ∈ posList φ v' := by
        rw [List.getD_eq_getElem _ _ hr']; exact List.getElem_mem hr'
      have hv_eq : v' = v :=
        ((mem_posList_iff φ v' _).1 hp'_mem).2.symm.trans
          (ht1.symm ▸ ((mem_posList_iff φ v p).1 hp_mem).2)
      subst v'
      have hr_eq : r' = r := by
        dsimp only [p] at ht1
        rw [List.getD_eq_getElem _ _ hr', List.getD_eq_getElem _ _ hr] at ht1
        exact congrArg Fin.val ((List.nodup_iff_injective_getElem.1 (nodup_posList φ v))
          (a₁ := ⟨r', hr'⟩) (a₂ := ⟨r, hr⟩) ht1)
      subst r'
      have hsame := uniqY ht_sel hnext rfl
      have hlt_next := ((mem_posList_iff φ v _).1 (cyclicNext_mem hr)).1
      have hthird : 3 * m + k = cyclicNext (posList φ v) r := congrArg (fun x => x.2.2) hsame
      omega
  -- Hence for each `v`, either all `p ∈ posList φ v` have `(p, p, p) ∈ sel`, or none do.
  have hcons : ∀ v ∈ φ.distinctVars, ∀ p₁ ∈ posList φ v, ∀ p₂ ∈ posList φ v,
      (p₁, p₁, p₁) ∈ sel → (p₂, p₂, p₂) ∈ sel := by
    intro v hv p₁ hp₁ p₂ hp₂ h1
    set P := posList φ v
    have hpos_len : 0 < P.length := List.length_pos_of_mem hp₁
    obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem hp₁
    obtain ⟨i₂, hi₂, rfl⟩ := List.getElem_of_mem hp₂
    -- Induct on steps `t` backwards from `i₁`: `(i₁ - t) mod d`.
    have hback : ∀ t : ℕ,
        let r := (i₁ + P.length - t % P.length) % P.length
        (P[r]'(Nat.mod_lt _ hpos_len), P[r]'(Nat.mod_lt _ hpos_len),
          P[r]'(Nat.mod_lt _ hpos_len)) ∈ sel := by
      intro t
      induction t with
      | zero =>
        simpa [Nat.mod_eq_of_lt hi₁] using h1
      | succ t ih =>
        set r := (i₁ + P.length - (t + 1) % P.length) % P.length
        have hr : r < P.length := Nat.mod_lt _ hpos_len
        have hdm := Nat.div_add_mod t P.length
        have hstep_mod : (r + 1) % P.length = (i₁ + P.length - t % P.length) % P.length := by
          have hlt1 := Nat.mod_lt t hpos_len
          have hlt2 := Nat.mod_lt (t + 1) hpos_len
          by_cases hwrap : t % P.length + 1 = P.length
          · have hzero : (t + 1) % P.length = 0 := by
              rw [show t + 1 = P.length * (t / P.length + 1) by nlinarith]
              exact Nat.mul_mod_right _ _
            have hr_eq : r = i₁ := by
              dsimp only [r]; rw [hzero, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hi₁]
            rw [hr_eq]
            have hsub : i₁ + P.length - t % P.length = i₁ + 1 := by omega
            rw [hsub]
          · have hinc : (t + 1) % P.length = t % P.length + 1 := by
              have hq : t + 1 = P.length * (t / P.length) + (t % P.length + 1) := by omega
              rw [hq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            have hr_add : r + 1 ≡ i₁ + P.length - t % P.length [MOD P.length] := by
              dsimp only [r, Nat.ModEq]
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              congr 1; omega
            exact hr_add
        have hnext_mem : (cyclicNext P r, cyclicNext P r, cyclicNext P r) ∈ sel := by
          rw [cyclicNext_eq_getElem hr]
          simpa [hstep_mod] using ih
        have hres := hstep v hv r hr hnext_mem
        rw [List.getD_eq_getElem _ _ hr] at hres
        exact hres
    -- Pick `t = (i₁ + P.length - i₂) % P.length`.
    set t := (i₁ + P.length - i₂) % P.length
    have ht_lt : t < P.length := Nat.mod_lt _ hpos_len
    have hidx : (i₁ + P.length - t % P.length) % P.length = i₂ := by
      rw [Nat.mod_eq_of_lt ht_lt]
      by_cases hle : i₂ ≤ i₁
      · have ht_eq : t = i₁ - i₂ := by
          dsimp only [t]
          rw [show i₁ + P.length - i₂ = (i₁ - i₂) + P.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [ht_eq, show i₁ + P.length - (i₁ - i₂) = i₂ + P.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hi₂]
      · have ht_eq : t = i₁ + P.length - i₂ := Nat.mod_eq_of_lt (by omega)
        rw [ht_eq, show i₁ + P.length - (i₁ + P.length - i₂) = i₂ by omega,
          Nat.mod_eq_of_lt hi₂]
    simpa [hidx] using hback t
  -- Define `τ v := true` iff `∀ p ∈ posList φ v, (p, p, p) ∉ sel`.
  let τ : ℕ → Bool := fun v => decide (∀ p ∈ posList φ v, (p, p, p) ∉ sel)
  refine ⟨τ, List.all_eq_true.2 fun c hc => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
  rw [clause_evalOne_iff (hcl _ (List.getElem_mem hj)).1 (hpos _ (List.getElem_mem hj)) τ]
  -- `3 * m + j` appears in `sel.map Prod.fst`, hence some unique `C(j, s₀) ∈ sel`.
  have hcmem : 3 * m + j ∈ sel.map Prod.fst := hX.symm.subset (List.mem_range.2 (by omega))
  obtain ⟨tc, htc_sel, htc1⟩ := List.mem_map.1 hcmem
  rcases hmem_triples tc htc_sel with ⟨p', hp', rfl⟩ | ⟨j', hj', s₀, hs₀, rfl⟩ |
      ⟨v', _, r', hr', k, _, rfl⟩
  · dsimp only at htc1; omega
  · dsimp only at htc1
    have hjj : j' = j := by omega
    subst j'
    refine ⟨⟨s₀, hs₀⟩, ?_, ?_⟩
    · -- `s₀` is true under `τ`: `(3j + s₀, 3j + s₀, 3j + s₀) ∉ sel` (conflicts in Z).
      dsimp only
      have hvar_eq : (φ[j].getD s₀ (0, false)).1 = occVar φ (3 * j + s₀) := by
        unfold occVar
        have hdiv : (3 * j + s₀) / 3 = j := by omega
        have hmod : (3 * j + s₀) % 3 = s₀ := by omega
        rw [hdiv, hmod, List.getD_eq_getElem _ _ hj]
      rw [hvar_eq]
      have hp0_lt : 3 * j + s₀ < 3 * m := by omega
      have hnotF : (3 * j + s₀, 3 * j + s₀, 3 * j + s₀) ∉ sel := fun hF => by
        have hsame := uniqZ htc_sel hF rfl
        have h1 : 3 * m + j = 3 * j + s₀ := congrArg Prod.fst hsame
        omega
      refine decide_eq_true fun p hp hFp => hnotF ?_
      exact hcons (occVar φ (3 * j + s₀)) (occVar_mem_distinctVars hcl hp0_lt) p hp
        (3 * j + s₀) (mem_posList_of_lt hp0_lt) hFp
    · -- Any `s : Fin 3` with `τ (var(j, s)) = true` must equal `s₀`.
      intro s hs_true
      by_contra hne
      have hs_ne : s.val ≠ s₀ := fun h => hne (Fin.ext h)
      have hp_lt : 3 * j + s.val < 3 * m := by omega
      have hZ_in : 3 * j + s.val ∈ sel.map fun t => t.2.2 :=
        hZ.symm.subset (List.mem_range.2 (by omega))
      obtain ⟨tz, htz_sel, htz3⟩ := List.mem_map.1 hZ_in
      rcases hmem_triples tz htz_sel with ⟨p', _, rfl⟩ | ⟨j'', _, s'', hs'', rfl⟩ |
          ⟨_, _, _, _, k, _, rfl⟩
      · dsimp only at htz3; subst htz3
        have hvar_eq : (φ[j].getD s.val (0, false)).1 = occVar φ (3 * j + s.val) := by
          unfold occVar
          have hdiv : (3 * j + s.val) / 3 = j := by omega
          have hmod : (3 * j + s.val) % 3 = s.val := by omega
          rw [hdiv, hmod, List.getD_eq_getElem _ _ hj]
        rw [hvar_eq] at hs_true
        exact (of_decide_eq_true hs_true) (3 * j + s.val) (mem_posList_of_lt hp_lt) htz_sel
      · dsimp only at htz3
        have hj_eq : j'' = j := by omega
        have hs_eq : s'' = s.val := by omega
        subst j''; subst s''
        have hsame := uniqX htc_sel htz_sel rfl
        have h3 : 3 * j + s₀ = 3 * j + s.val := congrArg (fun x => x.2.2) hsame
        omega
      · dsimp only at htz3; omega
  · dsimp only at htc1
    have hp'_mem : (posList φ v').getD r' 0 ∈ posList φ v' := by
      rw [List.getD_eq_getElem _ _ hr']; exact List.getElem_mem hr'
    have := ((mem_posList_iff φ v' _).1 hp'_mem).1; omega

/-- Exact yes/no equivalence for `satToThreeDM`. -/
theorem satToThreeDM_mem_iff (φ : CNF ℕ) :
    satToThreeDM φ ∈ ThreeDM ↔ φ ∈ PositiveOneInExactThreeSATThree := by
  rw [PositiveOneInExactThreeSATThree.mem_iff_syntaxCheck]
  by_cases hs : PositiveOneInExactThreeSATThree.syntaxCheck φ = true
  · simp only [hs, true_and, OneSAT, Set.mem_ofPred_eq]
    exact ⟨sat_of_threeDM hs, threeDM_of_sat hs⟩
  · have hno : satToThreeDM φ = ⟨1, []⟩ := by simp [satToThreeDM, hs]
    rw [hno]
    exact ⟨fun h => absurd h notMem_threeDM_bad, fun h => absurd h.1 hs⟩

/-- `PositiveOneInExactThreeSATThree` polynomial-time reduces to unary `ThreeDM`. -/
theorem polyTimeReducible_sat_threeDM :
    PolyTimeReducible encCNF encThreeDMUnary PositiveOneInExactThreeSATThree ThreeDM :=
  ⟨satToThreeDM, computableInPolyTime_satToThreeDM, fun φ => (satToThreeDM_mem_iff φ).symm⟩

/-- Unary 3-Dimensional Matching (`ThreeDM`) is NP-hard. -/
theorem threeDM_npHard : NPHard encThreeDMUnary ThreeDM :=
  PositiveOneInExactThreeSATThree_npHard.trans polyTimeReducible_sat_threeDM

end Papers.arxiv_2511_16812
