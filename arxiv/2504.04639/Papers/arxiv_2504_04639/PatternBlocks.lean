module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Larrauri, "Ineffectiveness for
   Search and Undecidability of PCSP Meta-Problems", arXiv:2504.04639,
   https://arxiv.org/abs/2504.04639. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04639.PatternBuilder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Generic Fixed-Stride Pattern Compiler (`PatternBlockSpec`)

This module provides a unified polynomial-time minor-condition compiler shared by all five
pattern constructions (`AIP` Super-Grid, `AIP` Grid, `BLP` Super-Grid, `BLP` Grid, and `BLP+AIP`
Super-Grid; Sections 6.2–6.4 of Larrauri, `arXiv:2504.04639`).

Given a `PatternBlockSpec sig h`, it lays out variable arities and equations in four contiguous
sections:
1. A global prefix of length `(globArs J.size).length` with shared reference `refIdx J.size`.
2. Vertex variables `x_v` (`v < J.size`) at indices `G + v`.
3. Per-relation-symbol fixed-stride blocks `(x_{R, r}, aux_0, ..., aux_{k-1})` with compatibility
   identities `x_{r(i)} = x_{R, r}^{Π_{R, i}}` and relation gadget equations.
4. Per-vertex climb blocks consisting of `originGadget` auxiliaries followed by `L` fixed-stride
   step blocks `(node_s, stepAux_0, ..., stepAux_{S-1})`, with `node_L = x_v` (unified across
   `L = 0` and `L ≥ 1`).
-/

public section

namespace Papers.arxiv_2504_04639

open Turing.MultiTapeTM

section StepGadgets

private theorem computableInPolyTime_getD_auxArs (gs : List StepGadget) (d : StepGadget) :
    ComputableInPolyTime (fun t : ℕ => (gs.getD t d).auxArs) encUnary (encList encUnary) := by
  have haux : ∀ (l : List StepGadget) (k : ℕ),
      ComputableInPolyTime (fun t : ℕ => (l.getD (t - k) d).auxArs)
        encUnary (encList encUnary) := by
    intro l
    induction l with
    | nil =>
      intro k
      exact (ComputableInPolyTime.const d.auxArs :
        ComputableInPolyTime _ encUnary (encList encUnary)).of_enc_eq fun t =>
        congrArg (encList encUnary) (by simp)
    | cons g rest ih =>
      intro k
      have hcond : ComputableInPolyTime (fun t : ℕ => decide (t ≤ k)) encUnary encBool := by
        fun_prop
      exact (ComputableInPolyTime.ite' hcond (ComputableInPolyTime.const g.auxArs)
        (ih (k + 1))).of_enc_eq fun t => congrArg (encList encUnary) <| by
          by_cases htk : t ≤ k
          · have hz : t - k = 0 := by omega
            simp [htk, hz]
          · have hs : t - k = (t - (k + 1)) + 1 := by omega
            simp [htk, hs]
  exact (haux gs 0).of_enc_eq fun t => congrArg (encList encUnary) (by simp)

private theorem computableInPolyTime_getD_instEqs (gs : List StepGadget) (d : StepGadget) :
    ComputableInPolyTime
      (fun p : ℕ × ((ℕ × ℕ) × (ℕ × ℕ)) =>
        (gs.getD p.1 d).instEqs p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)
      (encPair encUnary (encPair (encPair encNat encNat) (encPair encNat encNat)))
      (encList (encPair (encPair encNat encNat) (encList encUnary))) := by
  let encQ := encPair (encPair encNat encNat) (encPair encNat encNat)
  let encR := encList (encPair (encPair encNat encNat) (encList encUnary))
  have haux : ∀ (l : List StepGadget) (k : ℕ),
      ComputableInPolyTime
        (fun p : ℕ × ((ℕ × ℕ) × (ℕ × ℕ)) =>
          (l.getD (p.1 - k) d).instEqs p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)
        (encPair encUnary encQ) encR := by
    intro l
    induction l with
    | nil =>
      intro k
      exact ((computableInPolyTime_stepGadget_instEqs d).comp
        (ComputableInPolyTime.snd encUnary encQ)).of_enc_eq fun p => congrArg encR (by simp)
    | cons g rest ih =>
      intro k
      have hcond : ComputableInPolyTime
          (fun p : ℕ × ((ℕ × ℕ) × (ℕ × ℕ)) => decide (p.1 ≤ k))
          (encPair encUnary encQ) encBool := by fun_prop
      exact (ComputableInPolyTime.ite' hcond
        ((computableInPolyTime_stepGadget_instEqs g).comp (ComputableInPolyTime.snd encUnary encQ))
        (ih (k + 1))).of_enc_eq fun p => congrArg encR <| by
          by_cases htk : p.1 ≤ k
          · have hz : p.1 - k = 0 := by omega
            simp [htk, hz]
          · have hs : p.1 - k = (p.1 - (k + 1)) + 1 := by omega
            simp [htk, hs]
  exact (haux gs 0).of_enc_eq fun p => congrArg encR (by simp)

end StepGadgets

section BlockCompiler

/-! ### Fixed-Stride Pattern Block Specification -/

/-- Specification of a fixed-stride pattern compiler for a finite relational signature `sig` and
arity bound `h`. -/
structure PatternBlockSpec (sig : RelSig) (h : ℕ+) where
  /-- Domain variable arity `ar(U^I)`. -/
  domAr : ℕ+
  /-- `domAr ≤ h`. -/
  domAr_le : domAr ≤ h
  /-- Relation variable arity `ar(R^I)` for each symbol `R`. -/
  relAr : sig.Sym → ℕ+
  /-- `relAr R ≤ h`. -/
  relAr_le : ∀ R, relAr R ≤ h
  /-- Raw minor-map list for projection `Π_{R, i}` (`length = relAr R`, entries `< domAr`). -/
  projMap : (R : sig.Sym) → Fin (sig.ar R) → List ℕ
  /-- Length of `projMap R i` equals `relAr R`. -/
  projMap_len : ∀ R i, (projMap R i).length = (relAr R).val
  /-- Every entry of `projMap R i` is `< domAr`. -/
  projMap_lt : ∀ R i y, y ∈ projMap R i → y < domAr.val
  /-- Global prefix variable arities as a function of `J.size`. -/
  globArs : ℕ → List ℕ
  /-- Global prefix equations as a function of `J.size`. -/
  globEqs : ℕ → List RawMinorEq
  /-- Index of the shared global reference variable (`< (globArs N).length`). -/
  refIdx : ℕ → ℕ
  /-- `refIdx N < (globArs N).length`. -/
  refIdx_lt : ∀ N, refIdx N < (globArs N).length
  /-- Arity of the shared global reference variable. -/
  refAr : ℕ
  /-- `(globArs N).getD (refIdx N) 0 = refAr`. -/
  refAr_eq : ∀ N, (globArs N).getD (refIdx N) 0 = refAr
  /-- Global prefix validity. -/
  globValid : ∀ N, RawMCValid h (globArs N) (globEqs N)
  /-- Per-symbol relation gadget (anchored at `prev = x_{R, r}`). -/
  relGadget : sig.Sym → StepGadget
  /-- Local validity of each relation gadget for every `N`. -/
  relGadget_valid : ∀ N R,
    (relGadget R).Valid h (globArs N).length (fun k => (globArs N).getD k 0)
      refAr (relAr R).val (relAr R).val
  /-- Origin gadget anchored at `prev = node 0` of every vertex climb. -/
  originGadget : StepGadget
  /-- Local validity of `originGadget` for every `N`. -/
  originGadget_valid : ∀ N,
    originGadget.Valid h (globArs N).length (fun k => (globArs N).getD k 0)
      refAr domAr.val domAr.val
  /-- Constant table of step gadgets indexed by tag `t : ℕ`. -/
  stepGadgets : List StepGadget
  /-- Fallback step gadget for out-of-range tags. -/
  defaultStep : StepGadget
  /-- Uniform auxiliary variable count across all step gadgets. -/
  stepAuxLen : ℕ
  /-- Every step gadget has exactly `stepAuxLen` auxiliary variables. -/
  stepAuxLen_eq : ∀ g, g ∈ defaultStep :: stepGadgets → g.auxArs.length = stepAuxLen
  /-- Local validity of every step gadget for every `N`. -/
  stepGadget_valid : ∀ N g, g ∈ defaultStep :: stepGadgets →
    g.Valid h (globArs N).length (fun k => (globArs N).getD k 0)
      refAr domAr.val domAr.val
  /-- Polynomial-time per-vertex climb tag lists (`steps J` has entry `v` for vertex `v`). -/
  steps : FinRelStruct sig → List (List ℕ)
  /-- `globArs` is computable in polynomial time. -/
  globArs_poly : ComputableInPolyTime globArs encUnary (encList encUnary)
  /-- `globEqs` is computable in polynomial time. -/
  globEqs_poly : ComputableInPolyTime globEqs encUnary
    (encList (encPair (encPair encNat encNat) (encList encUnary)))
  /-- `refIdx` is computable in polynomial time. -/
  refIdx_poly : ComputableInPolyTime refIdx encUnary encNat
  /-- `steps` is computable in polynomial time. -/
  steps_poly : ComputableInPolyTime steps (encFinRelStruct sig) (encList (encList encUnary))

variable {sig : RelSig} {h : ℕ+} (spec : PatternBlockSpec sig h)

/-- Step gadget selected by tag `t`. -/
@[expose] def PatternBlockSpec.stepAt (t : ℕ) : StepGadget :=
  spec.stepGadgets.getD t spec.defaultStep

theorem PatternBlockSpec.stepAt_mem (t : ℕ) :
    spec.stepAt t ∈ spec.defaultStep :: spec.stepGadgets := by
  dsimp only [PatternBlockSpec.stepAt]
  by_cases ht : t < spec.stepGadgets.length
  · rw [List.getD_eq_getElem _ _ ht]
    exact List.mem_cons_of_mem _ (List.getElem_mem ht)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact List.mem_cons_self

theorem PatternBlockSpec.stepAt_of_lt {t : ℕ} (ht : t < spec.stepGadgets.length) :
    spec.stepAt t = spec.stepGadgets[t] := List.getD_eq_getElem _ _ ht

theorem PatternBlockSpec.stepAt_of_ge {t : ℕ} (ht : spec.stepGadgets.length ≤ t) :
    spec.stepAt t = spec.defaultStep := List.getD_eq_default _ _ ht

theorem PatternBlockSpec.stepAt_auxLen (t : ℕ) :
    (spec.stepAt t).auxArs.length = spec.stepAuxLen :=
  spec.stepAuxLen_eq _ (spec.stepAt_mem t)

/-- Fixed stride of a relation block for symbol `R`: `1 + (relGadget R).auxArs.length`. -/
@[expose] def PatternBlockSpec.relStride (R : sig.Sym) : ℕ :=
  1 + (spec.relGadget R).auxArs.length

theorem PatternBlockSpec.relStride_eq (R : sig.Sym) :
    spec.relStride R = 1 + (spec.relGadget R).auxArs.length := rfl

theorem PatternBlockSpec.relStride_pos (R : sig.Sym) : 0 < spec.relStride R :=
  Nat.add_pos_left Nat.one_pos _

/-- Fixed stride of a single climb step: `1 + stepAuxLen`. -/
@[expose] def PatternBlockSpec.stepStride : ℕ :=
  1 + spec.stepAuxLen

theorem PatternBlockSpec.stepStride_eq : spec.stepStride = 1 + spec.stepAuxLen := rfl

/-- Start offset of relation section `k` (`0 ≤ k ≤ FinEnum.card sig.Sym`). -/
@[expose] def PatternBlockSpec.relSecOff (J : FinRelStruct sig) (k : ℕ) : ℕ :=
  (spec.globArs J.size).length + J.size +
    (((List.finRange (FinEnum.card sig.Sym)).take k).map fun idx =>
      let R := (FinEnum.equiv (α := sig.Sym)).symm idx
      (J.rels R).length * spec.relStride R).sum

/-- Base index of relation tuple `r` of symbol `R`. -/
@[expose] def PatternBlockSpec.relBase (J : FinRelStruct sig) (R : sig.Sym) (r : ℕ) : ℕ :=
  spec.relSecOff J (FinEnum.equiv R).val + r * spec.relStride R

/-- Start offset of the vertex climb section. -/
@[expose] def PatternBlockSpec.climbStart (J : FinRelStruct sig) : ℕ :=
  spec.relSecOff J (FinEnum.card sig.Sym)

/-- Length of vertex `v`'s climb arity block. -/
@[expose] def PatternBlockSpec.vBlockLen (J : FinRelStruct sig) (v : ℕ) : ℕ :=
  spec.originGadget.auxArs.length + ((spec.steps J).getD v []).length * spec.stepStride

theorem PatternBlockSpec.vBlockLen_eq (J : FinRelStruct sig) (v : ℕ) :
    spec.vBlockLen J v =
      spec.originGadget.auxArs.length + ((spec.steps J).getD v []).length * spec.stepStride := rfl

/-- Start offset of vertex `v`'s climb block. -/
@[expose] def PatternBlockSpec.vOff (J : FinRelStruct sig) (v : ℕ) : ℕ :=
  spec.climbStart J + ((List.range v).map (spec.vBlockLen J)).sum

/-- Unified climb node index for vertex `v` at step `s ≤ ((steps J).getD v []).length`:
equals `G + v` when `s = L`, and `vOff J v + O_aux + s * stepStride` when `s < L`. -/
@[expose] def PatternBlockSpec.nodeIdx (J : FinRelStruct sig) (v s : ℕ) : ℕ :=
  if s = ((spec.steps J).getD v []).length then (spec.globArs J.size).length + v
  else spec.vOff J v + spec.originGadget.auxArs.length + s * spec.stepStride

theorem PatternBlockSpec.nodeIdx_length (J : FinRelStruct sig) (v : ℕ) :
    spec.nodeIdx J v ((spec.steps J).getD v []).length = (spec.globArs J.size).length + v := by
  simp [PatternBlockSpec.nodeIdx]

theorem PatternBlockSpec.nodeIdx_of_lt {J : FinRelStruct sig} {v s : ℕ}
    (hs : s < ((spec.steps J).getD v []).length) :
    spec.nodeIdx J v s =
      spec.vOff J v + spec.originGadget.auxArs.length + s * spec.stepStride := by
  dsimp only [PatternBlockSpec.nodeIdx]
  simp only [Nat.ne_of_lt hs, ↓reduceIte]

/-- Base index of step `s`'s auxiliary variables inside vertex `v`'s climb block. -/
@[expose] def PatternBlockSpec.stepAuxBase (J : FinRelStruct sig) (v s : ℕ) : ℕ :=
  spec.vOff J v + spec.originGadget.auxArs.length + s * spec.stepStride + 1

theorem PatternBlockSpec.stepAuxBase_eq (J : FinRelStruct sig) (v s : ℕ) :
    spec.stepAuxBase J v s =
      spec.vOff J v + spec.originGadget.auxArs.length + s * spec.stepStride + 1 := rfl

/-- Arities emitted for relation symbol `R`. -/
@[expose] def PatternBlockSpec.relSecArs (J : FinRelStruct sig) (R : sig.Sym) : List ℕ :=
  (List.range (J.rels R).length).flatMap fun _ => (spec.relAr R).val :: (spec.relGadget R).auxArs

/-- Arities emitted for vertex `v`'s climb block. -/
@[expose] def PatternBlockSpec.vClimbArs (J : FinRelStruct sig) (v : ℕ) : List ℕ :=
  spec.originGadget.auxArs ++
    ((spec.steps J).getD v []).flatMap fun t => spec.domAr.val :: (spec.stepAt t).auxArs

/-- Full raw arity list for `J`. -/
@[expose] def PatternBlockSpec.blockArs (J : FinRelStruct sig) : List ℕ :=
  spec.globArs J.size ++
  List.replicate J.size spec.domAr.val ++
  (List.finRange (FinEnum.card sig.Sym)).flatMap (fun idx =>
    spec.relSecArs J ((FinEnum.equiv (α := sig.Sym)).symm idx)) ++
  (List.range J.size).flatMap (spec.vClimbArs J)

/-- Equations emitted for relation symbol `R`. -/
@[expose] def PatternBlockSpec.relSecEqs (J : FinRelStruct sig) (R : sig.Sym) : List RawMinorEq :=
  let G := (spec.globArs J.size).length
  let ref := spec.refIdx J.size
  let rawRels := (finRelStructToRaw J).2.getD (FinEnum.equiv R).val []
  (List.range rawRels.length).flatMap fun r =>
    let tup := rawRels.getD r []
    let base := spec.relBase J R r
    let compat := (List.finRange (sig.ar R)).map fun i =>
      ((G + tup.getD i.val 0, base), spec.projMap R i)
    compat ++ (spec.relGadget R).instEqs base base ref (base + 1)

/-- Equations emitted for vertex `v`'s climb block. -/
@[expose] def PatternBlockSpec.vClimbEqs (J : FinRelStruct sig) (v : ℕ) : List RawMinorEq :=
  let ref := spec.refIdx J.size
  let st := (spec.steps J).getD v []
  let L := st.length
  let off := spec.vOff J v
  let n0 := spec.nodeIdx J v 0
  let origEqs := spec.originGadget.instEqs n0 n0 ref off
  let stepEqs := (List.range L).flatMap fun s =>
    let t := st.getD s 0
    (spec.stepAt t).instEqs (spec.nodeIdx J v s) (spec.nodeIdx J v (s + 1)) ref
      (spec.stepAuxBase J v s)
  origEqs ++ stepEqs

/-- Full raw equation list for `J`. -/
@[expose] def PatternBlockSpec.blockEqs (J : FinRelStruct sig) : List RawMinorEq :=
  spec.globEqs J.size ++
  (List.finRange (FinEnum.card sig.Sym)).flatMap (fun idx =>
    spec.relSecEqs J ((FinEnum.equiv (α := sig.Sym)).symm idx)) ++
  (List.range J.size).flatMap (spec.vClimbEqs J)

/-! ### Length and Offset Arithmetic Lemmas -/

private theorem length_flatMap_eq_sum {α β : Type*} (l : List α) (f : α → List β) :
    (l.flatMap f).length = (l.map fun x => (f x).length).sum := by
  induction l with
  | nil => rfl
  | cons a rest ih => simp [List.flatMap_cons, ih]

theorem PatternBlockSpec.length_relSecArs (J : FinRelStruct sig) (R : sig.Sym) :
    (spec.relSecArs J R).length = (J.rels R).length * spec.relStride R := by
  rw [PatternBlockSpec.relSecArs, length_flatMap_eq_sum]
  simp [PatternBlockSpec.relStride, List.map_const', List.sum_replicate, smul_eq_mul, Nat.add_comm]

theorem PatternBlockSpec.length_vClimbArs (J : FinRelStruct sig) (v : ℕ) :
    (spec.vClimbArs J v).length = spec.vBlockLen J v := by
  rw [PatternBlockSpec.vClimbArs, List.length_append, length_flatMap_eq_sum]
  have hmap : (((spec.steps J).getD v []).map fun t =>
      (spec.domAr.val :: (spec.stepAt t).auxArs).length) =
      List.replicate ((spec.steps J).getD v []).length spec.stepStride := by
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    simp only [List.getElem_map, List.length_cons, List.getElem_replicate,
      PatternBlockSpec.stepStride]
    have := spec.stepAt_auxLen (((spec.steps J).getD v [])[i]'(by simpa using hi1))
    omega
  rw [hmap, List.sum_replicate, smul_eq_mul]
  rfl

theorem PatternBlockSpec.length_allRelArs (J : FinRelStruct sig) :
    ((List.finRange (FinEnum.card sig.Sym)).flatMap fun idx =>
      spec.relSecArs J ((FinEnum.equiv (α := sig.Sym)).symm idx)).length =
      spec.climbStart J - ((spec.globArs J.size).length + J.size) := by
  rw [length_flatMap_eq_sum, PatternBlockSpec.climbStart, PatternBlockSpec.relSecOff]
  rw [List.take_of_length_le (by simp)]
  have hmap : ((List.finRange (FinEnum.card sig.Sym)).map fun idx =>
      (spec.relSecArs J ((FinEnum.equiv (α := sig.Sym)).symm idx)).length) =
      ((List.finRange (FinEnum.card sig.Sym)).map fun idx =>
        (J.rels ((FinEnum.equiv (α := sig.Sym)).symm idx)).length *
          spec.relStride ((FinEnum.equiv (α := sig.Sym)).symm idx)) := by
    refine List.map_congr_left fun idx _ => spec.length_relSecArs J _
  rw [hmap, Nat.add_sub_cancel_left]

theorem PatternBlockSpec.blockArs_length (J : FinRelStruct sig) :
    (spec.blockArs J).length = spec.vOff J J.size := by
  rw [PatternBlockSpec.blockArs, List.length_append, List.length_append, List.length_append,
    List.length_replicate, spec.length_allRelArs J, length_flatMap_eq_sum]
  have hle : (spec.globArs J.size).length + J.size ≤ spec.climbStart J := by
    dsimp only [PatternBlockSpec.climbStart, PatternBlockSpec.relSecOff]; omega
  have hmap : ((List.range J.size).map fun v => (spec.vClimbArs J v).length) =
      ((List.range J.size).map (spec.vBlockLen J)) :=
    List.map_congr_left fun v _ => spec.length_vClimbArs J v
  rw [hmap, PatternBlockSpec.vOff]
  omega

private theorem PatternBlockSpec.relSecOff_mono (J : FinRelStruct sig) {k₁ k₂ : ℕ}
    (h12 : k₁ ≤ k₂) :
    spec.relSecOff J k₁ ≤ spec.relSecOff J k₂ := by
  dsimp only [PatternBlockSpec.relSecOff]
  have hpref : (List.finRange (FinEnum.card sig.Sym)).take k₁ <+:
      (List.finRange (FinEnum.card sig.Sym)).take k₂ :=
    List.take_prefix_take_left h12
  obtain ⟨t, ht⟩ := hpref
  rw [← ht, List.map_append, List.sum_append]
  omega

private theorem PatternBlockSpec.relSecOff_succ (J : FinRelStruct sig) {k : ℕ}
    (hk : k < FinEnum.card sig.Sym) :
    spec.relSecOff J (k + 1) =
      spec.relSecOff J k +
        (J.rels ((FinEnum.equiv (α := sig.Sym)).symm ⟨k, hk⟩)).length *
          spec.relStride ((FinEnum.equiv (α := sig.Sym)).symm ⟨k, hk⟩) := by
  dsimp only [PatternBlockSpec.relSecOff]
  rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hk]), Option.toList_some,
    List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
    List.getElem_finRange]
  simp only [Fin.cast_mk]
  omega

private theorem PatternBlockSpec.vOff_mono (J : FinRelStruct sig) {v₁ v₂ : ℕ} (h12 : v₁ ≤ v₂) :
    spec.vOff J v₁ ≤ spec.vOff J v₂ := by
  dsimp only [PatternBlockSpec.vOff]
  have hpref : List.range v₁ <+: List.range v₂ := by
    rw [show List.range v₁ = (List.range v₂).take v₁ by
      rw [List.take_range, Nat.min_eq_left h12]]
    exact List.take_prefix _ _
  obtain ⟨t, ht⟩ := hpref
  rw [← ht, List.map_append, List.sum_append]
  omega

private theorem PatternBlockSpec.vOff_succ (J : FinRelStruct sig) (v : ℕ) :
    spec.vOff J (v + 1) = spec.vOff J v + spec.vBlockLen J v := by
  dsimp only [PatternBlockSpec.vOff]
  rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  omega

private theorem getElem_flatMap_of_prefix {α β : Type*} (l : List α) (f : α → List β)
    (k j : ℕ) (hk : k < l.length) (hj : j < (f (l[k]'hk)).length) :
    let off := ((l.take k).map fun x => (f x).length).sum
    ∃ hlt : off + j < (l.flatMap f).length,
      (l.flatMap f)[off + j]'hlt = (f (l[k]'hk))[j]'hj := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a rest ih =>
    cases k with
    | zero =>
      simp only [List.take_zero, List.map_nil, List.sum_nil, zero_add, List.flatMap_cons,
        List.getElem_cons_zero] at hj ⊢
      exact ⟨by simp only [List.length_append]; omega, List.getElem_append_left hj⟩
    | succ k =>
      have hk' : k < rest.length := Nat.lt_of_succ_lt_succ hk
      simp only [List.getElem_cons_succ] at hj ⊢
      obtain ⟨hlt, hEq⟩ := ih k hk' hj
      have hlen : (((a :: rest).take (k + 1)).map fun x => (f x).length).sum + j =
          (f a).length + (((rest.take k).map fun x => (f x).length).sum + j) := by
        simp only [List.take_succ_cons, List.map_cons, List.sum_cons]; omega
      have hlt' : (((a :: rest).take (k + 1)).map fun x => (f x).length).sum + j <
          ((a :: rest).flatMap f).length := by
        simp only [List.flatMap_cons, List.length_append]; omega
      refine ⟨hlt', ?_⟩
      have hcongr : ∀ {l : List β} {n₁ n₂ : ℕ} (hn : n₁ = n₂) (h1 : n₁ < l.length)
          (h2 : n₂ < l.length), l[n₁]'h1 = l[n₂]'h2 := fun hn h1 h2 => by subst hn; rfl
      have hlt2 : (f a).length + (((rest.take k).map fun x => (f x).length).sum + j) <
          (f a ++ rest.flatMap f).length := by simp only [List.length_append]; omega
      change (f a ++ rest.flatMap f)[_]'(by simpa [List.flatMap_cons] using hlt') = _
      rw [hcongr hlen _ hlt2, List.getElem_append_right (Nat.le_add_right _ _)]
      rw [hcongr (Nat.add_sub_cancel_left _ _) _ hlt]
      exact hEq

theorem PatternBlockSpec.glob_lt (J : FinRelStruct sig) {k : ℕ}
    (hk : k < (spec.globArs J.size).length) : k < (spec.blockArs J).length := by
  rw [spec.blockArs_length]
  have h1 : (spec.globArs J.size).length ≤ spec.climbStart J := by
    dsimp only [PatternBlockSpec.climbStart, PatternBlockSpec.relSecOff]; omega
  have h2 : spec.climbStart J ≤ spec.vOff J J.size := by
    dsimp only [PatternBlockSpec.vOff]; omega
  omega

theorem PatternBlockSpec.blockArs_getD_glob (J : FinRelStruct sig) {k : ℕ}
    (hk : k < (spec.globArs J.size).length) :
    (spec.blockArs J).getD k 0 = (spec.globArs J.size).getD k 0 := by
  rw [List.getD_eq_getElem _ _ (spec.glob_lt J hk), List.getD_eq_getElem _ _ hk]
  simp only [PatternBlockSpec.blockArs]
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
    List.getElem_append_left hk]

theorem PatternBlockSpec.vert_lt (J : FinRelStruct sig) {v : ℕ} (hv : v < J.size) :
    (spec.globArs J.size).length + v < (spec.blockArs J).length := by
  rw [spec.blockArs_length]
  have h1 : (spec.globArs J.size).length + J.size ≤ spec.climbStart J := by
    dsimp only [PatternBlockSpec.climbStart, PatternBlockSpec.relSecOff]; omega
  have h2 : spec.climbStart J ≤ spec.vOff J J.size := by
    dsimp only [PatternBlockSpec.vOff]; omega
  omega

theorem PatternBlockSpec.blockArs_getD_vert (J : FinRelStruct sig) {v : ℕ} (hv : v < J.size) :
    (spec.blockArs J).getD ((spec.globArs J.size).length + v) 0 = spec.domAr.val := by
  rw [List.getD_eq_getElem _ _ (spec.vert_lt J hv)]
  simp only [PatternBlockSpec.blockArs]
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
    List.getElem_append_right (Nat.le_add_right _ _)]
  simp

theorem PatternBlockSpec.relBase_add_lt_climbStart (J : FinRelStruct sig) (R : sig.Sym)
    {r j : ℕ} (hr : r < (J.rels R).length) (hj : j < spec.relStride R) :
    spec.relBase J R r + j < spec.climbStart J := by
  have h1 : spec.relBase J R r + j < spec.relSecOff J ((FinEnum.equiv R).val + 1) := by
    rw [PatternBlockSpec.relBase, spec.relSecOff_succ J (FinEnum.equiv R).isLt]
    have hsym : (FinEnum.equiv (α := sig.Sym)).symm
        ⟨(FinEnum.equiv R).val, (FinEnum.equiv R).isLt⟩ = R := by simp
    rw [hsym]
    have hmul : (r + 1) * spec.relStride R ≤ (J.rels R).length * spec.relStride R :=
      Nat.mul_le_mul_right _ hr
    rw [Nat.succ_mul] at hmul; omega
  have h2 := spec.relSecOff_mono J (by have := (FinEnum.equiv R).isLt; omega :
    (FinEnum.equiv R).val + 1 ≤ FinEnum.card sig.Sym)
  exact Nat.lt_of_lt_of_le h1 h2

theorem PatternBlockSpec.rel_lt (J : FinRelStruct sig) (R : sig.Sym) {r j : ℕ}
    (hr : r < (J.rels R).length) (hj : j < spec.relStride R) :
    spec.relBase J R r + j < (spec.blockArs J).length := by
  rw [spec.blockArs_length]
  have h1 := spec.relBase_add_lt_climbStart J R hr hj
  have h3 : spec.climbStart J ≤ spec.vOff J J.size := by dsimp only [PatternBlockSpec.vOff]; omega
  omega

theorem PatternBlockSpec.climbStart_ge (J : FinRelStruct sig) :
    (spec.globArs J.size).length + J.size ≤ spec.climbStart J := by
  dsimp only [PatternBlockSpec.climbStart, PatternBlockSpec.relSecOff]; omega

theorem PatternBlockSpec.climbStart_sub_prefix (J : FinRelStruct sig) :
    spec.climbStart J - ((spec.globArs J.size).length + J.size) =
      ((List.finRange (FinEnum.card sig.Sym)).map fun idx =>
        let R := (FinEnum.equiv (α := sig.Sym)).symm idx
        (J.rels R).length * spec.relStride R).sum := by
  rw [PatternBlockSpec.climbStart, PatternBlockSpec.relSecOff,
    List.take_of_length_le (by simp), Nat.add_sub_cancel_left]

theorem PatternBlockSpec.relBase_ge_prefix (J : FinRelStruct sig) (R : sig.Sym) (r : ℕ) :
    (spec.globArs J.size).length + J.size ≤ spec.relBase J R r := by
  dsimp only [PatternBlockSpec.relBase, PatternBlockSpec.relSecOff]; omega

theorem PatternBlockSpec.relBase_add_sub_prefix (J : FinRelStruct sig) (R : sig.Sym) (r j : ℕ) :
    spec.relBase J R r + j - ((spec.globArs J.size).length + J.size) =
      (((List.finRange (FinEnum.card sig.Sym)).take (FinEnum.equiv R).val).map fun idx =>
        let S := (FinEnum.equiv (α := sig.Sym)).symm idx
        (J.rels S).length * spec.relStride S).sum + (r * spec.relStride R + j) := by
  rw [PatternBlockSpec.relBase, PatternBlockSpec.relSecOff, Nat.add_assoc, Nat.add_assoc,
    Nat.add_sub_cancel_left]

theorem PatternBlockSpec.vOff_eq (J : FinRelStruct sig) (v : ℕ) :
    spec.vOff J v = spec.climbStart J + ((List.range v).map (spec.vBlockLen J)).sum := rfl

theorem PatternBlockSpec.vOff_ge_climbStart (J : FinRelStruct sig) (v : ℕ) :
    spec.climbStart J ≤ spec.vOff J v := by dsimp only [PatternBlockSpec.vOff]; omega

theorem PatternBlockSpec.blockArs_getD_rel (J : FinRelStruct sig) (R : sig.Sym) {r j : ℕ}
    (hr : r < (J.rels R).length) (hj : j < spec.relStride R) :
    (spec.blockArs J).getD (spec.relBase J R r + j) 0 =
      ((spec.relAr R).val :: (spec.relGadget R).auxArs).getD j 0 := by
  have hlt := spec.rel_lt J R hr hj
  rw [List.getD_eq_getElem _ _ hlt, List.getD_eq_getElem _ _ (by
    dsimp only [PatternBlockSpec.relStride] at hj; simp only [List.length_cons]; omega)]
  simp only [PatternBlockSpec.blockArs]
  set p12 := (spec.globArs J.size).length + J.size
  have hlen12 : (spec.globArs J.size ++ List.replicate J.size spec.domAr.val).length = p12 := by
    simp [p12]
  have hge12 : p12 ≤ spec.relBase J R r + j := by
    dsimp only [PatternBlockSpec.relBase, PatternBlockSpec.relSecOff, p12]; omega
  have hlt123 : spec.relBase J R r + j <
      (spec.globArs J.size ++ List.replicate J.size spec.domAr.val ++
        (List.finRange (FinEnum.card sig.Sym)).flatMap fun idx =>
          spec.relSecArs J ((FinEnum.equiv (α := sig.Sym)).symm idx)).length := by
    rw [List.length_append, hlen12, spec.length_allRelArs J]
    have h1 : spec.relBase J R r + j < spec.relSecOff J ((FinEnum.equiv R).val + 1) := by
      rw [PatternBlockSpec.relBase, spec.relSecOff_succ J (FinEnum.equiv R).isLt]
      have hsym : (FinEnum.equiv (α := sig.Sym)).symm
          ⟨(FinEnum.equiv R).val, (FinEnum.equiv R).isLt⟩ = R := by simp
      rw [hsym]
      have hmul : (r + 1) * spec.relStride R ≤ (J.rels R).length * spec.relStride R :=
        Nat.mul_le_mul_right _ hr
      rw [Nat.succ_mul] at hmul; omega
    have h2 := spec.relSecOff_mono J (by have := (FinEnum.equiv R).isLt; omega :
      (FinEnum.equiv R).val + 1 ≤ FinEnum.card sig.Sym)
    have h3 : p12 ≤ spec.climbStart J := by
      dsimp only [PatternBlockSpec.climbStart, PatternBlockSpec.relSecOff, p12]; omega
    change spec.relSecOff J ((FinEnum.equiv R).val + 1) ≤ spec.climbStart J at h2
    omega
  rw [List.getElem_append_left hlt123, List.getElem_append_right (by rw [hlen12]; exact hge12)]
  have hidx1 : spec.relBase J R r + j -
      (spec.globArs J.size ++ List.replicate J.size spec.domAr.val).length =
      (((List.finRange (FinEnum.card sig.Sym)).take (FinEnum.equiv R).val).map fun idx =>
        (spec.relSecArs J ((FinEnum.equiv (α := sig.Sym)).symm idx)).length).sum +
        (r * spec.relStride R + j) := by
    rw [hlen12, PatternBlockSpec.relBase, PatternBlockSpec.relSecOff]
    have hmap : (((List.finRange (FinEnum.card sig.Sym)).take (FinEnum.equiv R).val).map fun idx =>
        (spec.relSecArs J ((FinEnum.equiv (α := sig.Sym)).symm idx)).length) =
        (((List.finRange (FinEnum.card sig.Sym)).take (FinEnum.equiv R).val).map fun idx =>
          (J.rels ((FinEnum.equiv (α := sig.Sym)).symm idx)).length *
            spec.relStride ((FinEnum.equiv (α := sig.Sym)).symm idx)) :=
      List.map_congr_left fun idx _ => spec.length_relSecArs J _
    rw [hmap]; dsimp only [p12]; omega
  have h1 := getElem_flatMap_of_prefix (List.finRange (FinEnum.card sig.Sym))
    (fun idx => spec.relSecArs J ((FinEnum.equiv (α := sig.Sym)).symm idx))
    (FinEnum.equiv R).val (r * spec.relStride R + j)
    (by simp [(FinEnum.equiv R).isLt])
    (by
      have hsym : (FinEnum.equiv (α := sig.Sym)).symm
          ((List.finRange (FinEnum.card sig.Sym))[(FinEnum.equiv R).val]'(by
            simp [(FinEnum.equiv R).isLt])) = R := by simp [List.getElem_finRange]
      rw [hsym, spec.length_relSecArs J R]
      have hmul : (r + 1) * spec.relStride R ≤ (J.rels R).length * spec.relStride R :=
        Nat.mul_le_mul_right _ hr
      rw [Nat.succ_mul] at hmul; omega)
  obtain ⟨hltA, hEqA⟩ := h1
  have hsym : (FinEnum.equiv (α := sig.Sym)).symm
      ((List.finRange (FinEnum.card sig.Sym))[(FinEnum.equiv R).val]'(by
        simp [(FinEnum.equiv R).isLt])) = R := by simp [List.getElem_finRange]
  have hstep1 : ((List.finRange (FinEnum.card sig.Sym)).flatMap fun idx =>
      spec.relSecArs J ((FinEnum.equiv (α := sig.Sym)).symm idx))[
        spec.relBase J R r + j -
          (spec.globArs J.size ++ List.replicate J.size spec.domAr.val).length]'(by
            rw [List.length_append] at hlt123; omega) =
      (spec.relSecArs J R)[r * spec.relStride R + j]'(by
        rw [spec.length_relSecArs J R]
        have hmul : (r + 1) * spec.relStride R ≤ (J.rels R).length * spec.relStride R :=
          Nat.mul_le_mul_right _ hr
        rw [Nat.succ_mul] at hmul; omega) := by
    have hcongr : ∀ {l : List ℕ} {n₁ n₂ : ℕ} (hn : n₁ = n₂) (h1 : n₁ < l.length)
        (h2 : n₂ < l.length), l[n₁]'h1 = l[n₂]'h2 := fun hn h1 h2 => by subst hn; rfl
    rw [hcongr hidx1 _ hltA, hEqA]
    generalize_proofs _ hp1 hp2
    revert hp1 hp2; rw [hsym]; intro _ _; rfl
  rw [hstep1]
  have h2 := getElem_flatMap_of_prefix (List.range (J.rels R).length)
    (fun _ => (spec.relAr R).val :: (spec.relGadget R).auxArs)
    r j (by simp [hr]) (by
      dsimp only [PatternBlockSpec.relStride] at hj; simp only [List.length_cons]; omega)
  obtain ⟨hltB, hEqB⟩ := h2
  have hsumR : (((List.range (J.rels R).length).take r).map fun _ =>
      ((spec.relAr R).val :: (spec.relGadget R).auxArs).length).sum = r * spec.relStride R := by
    rw [List.take_range, Nat.min_eq_left (le_of_lt hr), List.map_const', List.length_range,
      List.sum_replicate, smul_eq_mul]
    simp [PatternBlockSpec.relStride, Nat.add_comm]
  have hcongr : ∀ {l : List ℕ} {n₁ n₂ : ℕ} (hn : n₁ = n₂) (h1 : n₁ < l.length)
      (h2 : n₂ < l.length), l[n₁]'h1 = l[n₂]'h2 := fun hn h1 h2 => by subst hn; rfl
  have hrew : (spec.relSecArs J R)[r * spec.relStride R + j]'(by
      rw [spec.length_relSecArs]
      have hmul : (r + 1) * spec.relStride R ≤ (J.rels R).length * spec.relStride R :=
        Nat.mul_le_mul_right _ hr
      rw [Nat.succ_mul] at hmul; omega) =
      (List.flatMap (fun _ => (spec.relAr R).val :: (spec.relGadget R).auxArs)
        (List.range (J.rels R).length))[r * spec.relStride R + j]'(by rw [← hsumR]; exact hltB) :=
    rfl
  rw [hrew, hcongr (by rw [hsumR]) _ hltB, hEqB]

theorem PatternBlockSpec.climb_lt (J : FinRelStruct sig) {v j : ℕ}
    (hv : v < J.size) (hj : j < spec.vBlockLen J v) :
    spec.vOff J v + j < (spec.blockArs J).length := by
  rw [spec.blockArs_length]
  have h1 := spec.vOff_succ J v
  have h2 := spec.vOff_mono J (by omega : v + 1 ≤ J.size)
  omega

theorem PatternBlockSpec.blockArs_getD_climb (J : FinRelStruct sig) {v j : ℕ}
    (hv : v < J.size) (hj : j < spec.vBlockLen J v) :
    (spec.blockArs J).getD (spec.vOff J v + j) 0 = (spec.vClimbArs J v).getD j 0 := by
  have hlt := spec.climb_lt J hv hj
  rw [List.getD_eq_getElem _ _ hlt,
    List.getD_eq_getElem _ _ (by rw [spec.length_vClimbArs J v]; exact hj)]
  simp only [PatternBlockSpec.blockArs]
  have hlenP : (spec.globArs J.size ++ List.replicate J.size spec.domAr.val ++
      (List.finRange (FinEnum.card sig.Sym)).flatMap fun idx =>
        spec.relSecArs J ((FinEnum.equiv (α := sig.Sym)).symm idx)).length = spec.climbStart J := by
    rw [List.length_append, List.length_append, List.length_replicate, spec.length_allRelArs J]
    have hle : (spec.globArs J.size).length + J.size ≤ spec.climbStart J := by
      dsimp only [PatternBlockSpec.climbStart, PatternBlockSpec.relSecOff]; omega
    omega
  rw [List.getElem_append_right (by rw [hlenP]; dsimp only [PatternBlockSpec.vOff]; omega)]
  have hidx : spec.vOff J v + j - spec.climbStart J =
      (((List.range J.size).take v).map fun u => (spec.vClimbArs J u).length).sum + j := by
    rw [PatternBlockSpec.vOff, Nat.add_assoc, Nat.add_sub_cancel_left, List.take_range,
      Nat.min_eq_left (le_of_lt hv)]
    congr 2
    exact List.map_congr_left fun u _ => (spec.length_vClimbArs J u).symm
  have h1 := getElem_flatMap_of_prefix (List.range J.size) (spec.vClimbArs J) v j
    (by simp [hv]) (by simp only [List.getElem_range, spec.length_vClimbArs J v]; exact hj)
  obtain ⟨hltA, hEqA⟩ := h1
  have hcongr : ∀ {l : List ℕ} {n₁ n₂ : ℕ} (hn : n₁ = n₂) (h1 : n₁ < l.length)
      (h2 : n₂ < l.length), l[n₁]'h1 = l[n₂]'h2 := fun hn h1 h2 => by subst hn; rfl
  have hsub : spec.vOff J v + j -
      (spec.globArs J.size ++ List.replicate J.size spec.domAr.val ++
        (List.finRange (FinEnum.card sig.Sym)).flatMap fun idx =>
          spec.relSecArs J ((FinEnum.equiv (α := sig.Sym)).symm idx)).length =
      (((List.range J.size).take v).map fun u => (spec.vClimbArs J u).length).sum + j := by
    rw [hlenP]; exact hidx
  rw [hcongr hsub _ hltA, hEqA]
  simp

theorem PatternBlockSpec.blockArs_getD_origAux (J : FinRelStruct sig) {v k : ℕ}
    (hv : v < J.size) (hk : k < spec.originGadget.auxArs.length) :
    (spec.blockArs J).getD (spec.vOff J v + k) 0 = spec.originGadget.auxArs.getD k 0 := by
  have hj : k < spec.vBlockLen J v := by dsimp only [PatternBlockSpec.vBlockLen]; omega
  rw [spec.blockArs_getD_climb J hv hj, List.getD_eq_getElem _ _ (by
      rw [spec.length_vClimbArs J v]; exact hj),
    List.getD_eq_getElem _ _ hk]
  simp only [PatternBlockSpec.vClimbArs]
  rw [List.getElem_append_left hk]

theorem PatternBlockSpec.nodeIdx_lt (J : FinRelStruct sig) {v s : ℕ}
    (hv : v < J.size) (hs : s ≤ ((spec.steps J).getD v []).length) :
    spec.nodeIdx J v s < (spec.blockArs J).length := by
  dsimp only [PatternBlockSpec.nodeIdx]
  split_ifs with hEq
  · exact spec.vert_lt J hv
  · have hlt : s < ((spec.steps J).getD v []).length := by omega
    have hj : spec.originGadget.auxArs.length + s * spec.stepStride < spec.vBlockLen J v := by
      dsimp only [PatternBlockSpec.vBlockLen]
      have hmul : (s + 1) * spec.stepStride ≤
          ((spec.steps J).getD v []).length * spec.stepStride :=
        Nat.mul_le_mul_right _ hlt
      rw [Nat.succ_mul] at hmul
      dsimp only [PatternBlockSpec.stepStride] at hmul ⊢
      omega
    rw [Nat.add_assoc]
    exact spec.climb_lt J hv hj

theorem PatternBlockSpec.blockArs_getD_node (J : FinRelStruct sig) {v s : ℕ}
    (hv : v < J.size) (hs : s ≤ ((spec.steps J).getD v []).length) :
    (spec.blockArs J).getD (spec.nodeIdx J v s) 0 = spec.domAr.val := by
  dsimp only [PatternBlockSpec.nodeIdx]
  split_ifs with hEq
  · exact spec.blockArs_getD_vert J hv
  · have hlt : s < ((spec.steps J).getD v []).length := by omega
    have hmul : (s + 1) * spec.stepStride ≤
        ((spec.steps J).getD v []).length * spec.stepStride :=
      Nat.mul_le_mul_right _ hlt
    rw [Nat.succ_mul] at hmul
    have hpos : 0 < spec.stepStride := by dsimp only [PatternBlockSpec.stepStride]; omega
    have hj : spec.originGadget.auxArs.length + s * spec.stepStride < spec.vBlockLen J v := by
      dsimp only [PatternBlockSpec.vBlockLen]; omega
    rw [Nat.add_assoc, spec.blockArs_getD_climb J hv hj,
      List.getD_eq_getElem _ _ (by rw [spec.length_vClimbArs J v]; exact hj)]
    simp only [PatternBlockSpec.vClimbArs]
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left]
    have hstep := getElem_flatMap_of_prefix ((spec.steps J).getD v [])
      (fun t => spec.domAr.val :: (spec.stepAt t).auxArs) s 0 hlt (by simp)
    obtain ⟨hltB, hEqB⟩ := hstep
    have hsum : ((((spec.steps J).getD v []).take s).map fun t =>
        (spec.domAr.val :: (spec.stepAt t).auxArs).length).sum = s * spec.stepStride := by
      have hm : ((((spec.steps J).getD v []).take s).map fun t =>
          (spec.domAr.val :: (spec.stepAt t).auxArs).length) =
          List.replicate s spec.stepStride := by
        refine List.ext_getElem (by
            simp only [List.length_map, List.length_take, List.length_replicate]; omega)
          fun i hi1 _ => ?_
        simp only [List.getElem_map, List.length_cons, List.getElem_replicate,
          PatternBlockSpec.stepStride]
        have := spec.stepAt_auxLen ((((spec.steps J).getD v []).take s)[i]'(by simpa using hi1))
        omega
      rw [hm, List.sum_replicate, smul_eq_mul]
    have hcongr : ∀ {l : List ℕ} {n₁ n₂ : ℕ} (hn : n₁ = n₂) (h1 : n₁ < l.length)
        (h2 : n₂ < l.length), l[n₁]'h1 = l[n₂]'h2 := fun hn h1 h2 => by subst hn; rfl
    rw [hcongr (by rw [hsum, add_zero]) _ hltB, hEqB]
    rfl

theorem PatternBlockSpec.stepAux_lt (J : FinRelStruct sig) {v s k : ℕ}
    (hv : v < J.size) (hs : s < ((spec.steps J).getD v []).length) (hk : k < spec.stepAuxLen) :
    spec.stepAuxBase J v s + k < (spec.blockArs J).length := by
  have hmul : (s + 1) * spec.stepStride ≤
      ((spec.steps J).getD v []).length * spec.stepStride :=
    Nat.mul_le_mul_right _ hs
  rw [Nat.succ_mul] at hmul
  have hj : spec.originGadget.auxArs.length + s * spec.stepStride + (1 + k) <
      spec.vBlockLen J v := by
    dsimp only [PatternBlockSpec.vBlockLen, PatternBlockSpec.stepStride] at hmul ⊢; omega
  have hrew : spec.stepAuxBase J v s + k =
      spec.vOff J v + (spec.originGadget.auxArs.length + s * spec.stepStride + (1 + k)) := by
    dsimp only [PatternBlockSpec.stepAuxBase]; omega
  rw [hrew]
  exact spec.climb_lt J hv hj

theorem PatternBlockSpec.blockArs_getD_stepAux (J : FinRelStruct sig) {v s k : ℕ}
    (hv : v < J.size) (hs : s < ((spec.steps J).getD v []).length) (hk : k < spec.stepAuxLen) :
    (spec.blockArs J).getD (spec.stepAuxBase J v s + k) 0 =
      (spec.stepAt (((spec.steps J).getD v []).getD s 0)).auxArs.getD k 0 := by
  have hmul : (s + 1) * spec.stepStride ≤
      ((spec.steps J).getD v []).length * spec.stepStride :=
    Nat.mul_le_mul_right _ hs
  rw [Nat.succ_mul] at hmul
  have hj : spec.originGadget.auxArs.length + s * spec.stepStride + (1 + k) <
      spec.vBlockLen J v := by
    dsimp only [PatternBlockSpec.vBlockLen, PatternBlockSpec.stepStride] at hmul ⊢; omega
  have hrew : spec.stepAuxBase J v s + k =
      spec.vOff J v + (spec.originGadget.auxArs.length + s * spec.stepStride + (1 + k)) := by
    dsimp only [PatternBlockSpec.stepAuxBase]; omega
  rw [hrew, spec.blockArs_getD_climb J hv hj,
    List.getD_eq_getElem _ _ (by rw [spec.length_vClimbArs J v]; exact hj)]
  simp only [PatternBlockSpec.vClimbArs]
  rw [List.getElem_append_right (by omega)]
  have hsub : spec.originGadget.auxArs.length + s * spec.stepStride + (1 + k) -
      spec.originGadget.auxArs.length = s * spec.stepStride + (1 + k) := by omega
  have hstep := getElem_flatMap_of_prefix ((spec.steps J).getD v [])
    (fun t => spec.domAr.val :: (spec.stepAt t).auxArs) s (1 + k) hs
    (by
      simp only [List.length_cons]
      have := spec.stepAt_auxLen (((spec.steps J).getD v [])[s]'hs); omega)
  obtain ⟨hltB, hEqB⟩ := hstep
  have hsum : ((((spec.steps J).getD v []).take s).map fun t =>
      (spec.domAr.val :: (spec.stepAt t).auxArs).length).sum = s * spec.stepStride := by
    have hm : ((((spec.steps J).getD v []).take s).map fun t =>
        (spec.domAr.val :: (spec.stepAt t).auxArs).length) =
        List.replicate s spec.stepStride := by
      refine List.ext_getElem (by
        simp only [List.length_map, List.length_take, List.length_replicate]; omega)
        fun i hi1 _ => ?_
      simp only [List.getElem_map, List.length_cons, List.getElem_replicate,
        PatternBlockSpec.stepStride]
      have := spec.stepAt_auxLen ((((spec.steps J).getD v []).take s)[i]'(by simpa using hi1))
      omega
    rw [hm, List.sum_replicate, smul_eq_mul]
  have hcongr : ∀ {l : List ℕ} {n₁ n₂ : ℕ} (hn : n₁ = n₂) (h1 : n₁ < l.length)
      (h2 : n₂ < l.length), l[n₁]'h1 = l[n₂]'h2 := fun hn h1 h2 => by subst hn; rfl
  rw [hcongr (by rw [hsub, hsum]) _ hltB, hEqB]
  have hgs : ((spec.steps J).getD v []).getD s 0 = ((spec.steps J).getD v [])[s]'hs :=
    List.getD_eq_getElem ((spec.steps J).getD v []) 0 hs
  rw [hgs]
  conv_rhs => rw [List.getD_eq_getElem _ _ (by rw [spec.stepAt_auxLen]; exact hk)]
  simp [Nat.add_comm]

/-! ### Global Raw Validity `blockCondValid` -/

private theorem PatternBlockSpec.rawRel_length_eq (J : FinRelStruct sig) (R : sig.Sym) :
    ((finRelStructToRaw J).2.getD (FinEnum.equiv R).val []).length = (J.rels R).length := by
  rw [finRelStructToRaw_snd, List.getD_eq_getElem _ _ (by simp [(FinEnum.equiv R).isLt]),
    List.getElem_map]
  have hR : (FinEnum.equiv (α := sig.Sym)).symm
      ((List.finRange (FinEnum.card sig.Sym))[(FinEnum.equiv R).val]'(by
        simp [(FinEnum.equiv R).isLt])) = R := by simp [List.getElem_finRange]
  rw [hR, List.length_map]

private theorem PatternBlockSpec.rawRel_getD_entry (J : FinRelStruct sig) (R : sig.Sym)
    {r : ℕ} (hr : r < (J.rels R).length) (i : Fin (sig.ar R)) :
    (((finRelStructToRaw J).2.getD (FinEnum.equiv R).val []).getD r []).getD i.val 0 =
      (((J.rels R)[r]'hr) i).val := by
  have htbl : (finRelStructToRaw J).2.getD (FinEnum.equiv R).val [] =
      (J.rels R).map fun t => (List.finRange (sig.ar R)).map fun j => (t j).val := by
    rw [finRelStructToRaw_snd, List.getD_eq_getElem _ _ (by simp [(FinEnum.equiv R).isLt]),
      List.getElem_map]
    have hR : (FinEnum.equiv (α := sig.Sym)).symm
        ((List.finRange (FinEnum.card sig.Sym))[(FinEnum.equiv R).val]'(by
          simp [(FinEnum.equiv R).isLt])) = R := by simp [List.getElem_finRange]
    rw [hR]
  rw [htbl]
  have h1 := List.getD_eq_getElem
    ((J.rels R).map fun t => (List.finRange (sig.ar R)).map fun j => (t j).val) [] (n := r)
    (by simp [hr])
  rw [h1, List.getElem_map]
  have h2 := List.getD_eq_getElem
    ((List.finRange (sig.ar R)).map fun j => (((J.rels R)[r]'hr) j).val) 0 (n := i.val)
    (by simp [i.isLt])
  rw [h2, List.getElem_map, List.getElem_finRange]
  rfl

private theorem PatternBlockSpec.instEqs_valid_of_gadget (J : FinRelStruct sig) (g : StepGadget)
    (prev next base prevAr nextAr : ℕ)
    (hprevLt : prev < (spec.blockArs J).length)
    (hnextLt : next < (spec.blockArs J).length)
    (hprevAr : (spec.blockArs J).getD prev 0 = prevAr)
    (hnextAr : (spec.blockArs J).getD next 0 = nextAr)
    (hauxLt : ∀ k < g.auxArs.length, base + k < (spec.blockArs J).length)
    (hauxAr : ∀ k < g.auxArs.length, (spec.blockArs J).getD (base + k) 0 = g.auxArs.getD k 0)
    (hgv : g.Valid h (spec.globArs J.size).length (fun k => (spec.globArs J.size).getD k 0)
      spec.refAr prevAr nextAr)
    {e : RawMinorEq} (he : e ∈ g.instEqs prev next (spec.refIdx J.size) base) :
    e.1.1 < (spec.blockArs J).length ∧ e.1.2 < (spec.blockArs J).length ∧
    e.2.length = (spec.blockArs J).getD e.1.2 0 ∧
    ∀ y ∈ e.2, y < (spec.blockArs J).getD e.1.1 0 := by
  obtain ⟨ge, hge, rfl⟩ := List.mem_map.mp he
  obtain ⟨hlb, hrb, hlen, hlt⟩ := hgv.2 ge hge
  have hrefLt : spec.refIdx J.size < (spec.blockArs J).length :=
    spec.glob_lt J (spec.refIdx_lt J.size)
  have hrefAr : (spec.blockArs J).getD (spec.refIdx J.size) 0 = spec.refAr := by
    rw [spec.blockArs_getD_glob J (spec.refIdx_lt J.size), spec.refAr_eq J.size]
  have hres : ∀ r : StepVarRef, r.InBounds (spec.globArs J.size).length g.auxArs.length →
      r.resolve prev next (spec.refIdx J.size) base < (spec.blockArs J).length ∧
      (spec.blockArs J).getD (r.resolve prev next (spec.refIdx J.size) base) 0 =
        r.ar prevAr nextAr spec.refAr (fun k => (spec.globArs J.size).getD k 0) g.auxArs := by
    intro r hr
    cases r with
    | prev => exact ⟨hprevLt, hprevAr⟩
    | next => exact ⟨hnextLt, hnextAr⟩
    | ref => exact ⟨hrefLt, hrefAr⟩
    | glob k => exact ⟨spec.glob_lt J hr, spec.blockArs_getD_glob J hr⟩
    | aux k => exact ⟨hauxLt k hr, hauxAr k hr⟩
  obtain ⟨h1, h2⟩ := hres ge.lhs hlb
  obtain ⟨h3, h4⟩ := hres ge.rhs hrb
  exact ⟨h1, h3, hlen.trans h4.symm, fun y hy => h2.symm ▸ hlt y hy⟩

/-- The raw arity and equation lists generated by `PatternBlockSpec` satisfy `RawMCValid h`. -/
theorem PatternBlockSpec.blockCondValid (J : FinRelStruct sig) :
    RawMCValid h (spec.blockArs J) (spec.blockEqs J) := by
  refine ⟨?_, ?_⟩
  · intro a ha
    simp only [PatternBlockSpec.blockArs, List.mem_append, List.mem_replicate, List.mem_flatMap,
      List.mem_finRange, true_and, List.mem_range] at ha
    rcases ha with ((ha | ⟨_, rfl⟩) | ⟨idx, ha⟩) | ⟨v, _, ha⟩
    · exact (spec.globValid J.size).1 a ha
    · exact ⟨spec.domAr.pos, spec.domAr_le⟩
    · simp only [PatternBlockSpec.relSecArs, List.mem_flatMap, List.mem_range, List.mem_cons] at ha
      obtain ⟨_, _, rfl | ha⟩ := ha
      · exact ⟨(spec.relAr _).pos, spec.relAr_le _⟩
      · exact (spec.relGadget_valid J.size _).1 a ha
    · simp only [PatternBlockSpec.vClimbArs, List.mem_append, List.mem_flatMap, List.mem_cons] at ha
      rcases ha with ha | ⟨t, _, rfl | ha⟩
      · exact (spec.originGadget_valid J.size).1 a ha
      · exact ⟨spec.domAr.pos, spec.domAr_le⟩
      · exact (spec.stepGadget_valid J.size _ (spec.stepAt_mem t)).1 a ha
  · intro e he
    simp only [PatternBlockSpec.blockEqs, List.mem_append, List.mem_flatMap, List.mem_finRange,
      true_and, List.mem_range] at he
    rcases he with (he | ⟨idx, he⟩) | ⟨v, hv, he⟩
    · obtain ⟨h1, h2, h3, h4⟩ := (spec.globValid J.size).2 e he
      refine ⟨spec.glob_lt J h1, spec.glob_lt J h2, ?_, fun y hy => ?_⟩
      · rw [spec.blockArs_getD_glob J h2]; exact h3
      · rw [spec.blockArs_getD_glob J h1]; exact h4 y hy
    · set R := (FinEnum.equiv (α := sig.Sym)).symm idx
      simp only [PatternBlockSpec.relSecEqs, List.mem_flatMap, List.mem_range,
        List.mem_append] at he
      obtain ⟨r, hr, he⟩ := he
      have hr' : r < (J.rels R).length := by rwa [PatternBlockSpec.rawRel_length_eq J R] at hr
      rcases he with he | he
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
        have hv : (((finRelStructToRaw J).2.getD (FinEnum.equiv R).val []).getD r []).getD
            i.val 0 < J.size := by
          rw [PatternBlockSpec.rawRel_getD_entry J R hr' i]; exact (((J.rels R)[r]'hr') i).isLt
        have hbLt : spec.relBase J R r < (spec.blockArs J).length := by
          simpa using (spec.rel_lt J R hr' (j := 0)
            (by dsimp only [PatternBlockSpec.relStride]; omega))
        have hbAr : (spec.blockArs J).getD (spec.relBase J R r) 0 = (spec.relAr R).val := by
          simpa using (spec.blockArs_getD_rel J R hr' (j := 0)
            (by dsimp only [PatternBlockSpec.relStride]; omega))
        refine ⟨spec.vert_lt J hv, hbLt, ?_, fun y hy => ?_⟩
        · rw [hbAr]; exact spec.projMap_len R i
        · rw [spec.blockArs_getD_vert J hv]; exact spec.projMap_lt R i y hy
      · exact spec.instEqs_valid_of_gadget J (spec.relGadget R)
          (spec.relBase J R r) (spec.relBase J R r) (spec.relBase J R r + 1)
          (spec.relAr R).val (spec.relAr R).val
          (by simpa using (spec.rel_lt J R hr' (j := 0)
            (by dsimp only [PatternBlockSpec.relStride]; omega)))
          (by simpa using (spec.rel_lt J R hr' (j := 0)
            (by dsimp only [PatternBlockSpec.relStride]; omega)))
          (by simpa using (spec.blockArs_getD_rel J R hr' (j := 0)
            (by dsimp only [PatternBlockSpec.relStride]; omega)))
          (by simpa using (spec.blockArs_getD_rel J R hr' (j := 0)
            (by dsimp only [PatternBlockSpec.relStride]; omega)))
          (fun k hk => by
            rw [Nat.add_assoc]
            exact spec.rel_lt J R hr' (by dsimp only [PatternBlockSpec.relStride]; omega))
          (fun k hk => by
            rw [Nat.add_assoc, spec.blockArs_getD_rel J R hr'
              (by dsimp only [PatternBlockSpec.relStride]; omega)]
            rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hk]
            simp [Nat.add_comm])
          (spec.relGadget_valid J.size R) he
    · simp only [PatternBlockSpec.vClimbEqs, List.mem_append, List.mem_flatMap,
        List.mem_range] at he
      rcases he with he | ⟨s, hs, he⟩
      · exact spec.instEqs_valid_of_gadget J spec.originGadget
          (spec.nodeIdx J v 0) (spec.nodeIdx J v 0) (spec.vOff J v)
          spec.domAr.val spec.domAr.val
          (spec.nodeIdx_lt J hv (Nat.zero_le _))
          (spec.nodeIdx_lt J hv (Nat.zero_le _))
          (spec.blockArs_getD_node J hv (Nat.zero_le _))
          (spec.blockArs_getD_node J hv (Nat.zero_le _))
          (fun k hk => spec.climb_lt J hv (by dsimp only [PatternBlockSpec.vBlockLen]; omega))
          (fun k hk => spec.blockArs_getD_origAux J hv hk)
          (spec.originGadget_valid J.size) he
      · set t := ((spec.steps J).getD v []).getD s 0
        exact spec.instEqs_valid_of_gadget J (spec.stepAt t)
          (spec.nodeIdx J v s) (spec.nodeIdx J v (s + 1)) (spec.stepAuxBase J v s)
          spec.domAr.val spec.domAr.val
          (spec.nodeIdx_lt J hv (le_of_lt hs))
          (spec.nodeIdx_lt J hv hs)
          (spec.blockArs_getD_node J hv (le_of_lt hs))
          (spec.blockArs_getD_node J hv hs)
          (fun k hk => spec.stepAux_lt J hv hs (by rwa [spec.stepAt_auxLen] at hk))
          (fun k hk => spec.blockArs_getD_stepAux J hv hs (by rwa [spec.stepAt_auxLen] at hk))
          (spec.stepGadget_valid J.size _ (spec.stepAt_mem t)) he

/-- The compiled `MinorCondition h` for a finite structure `J`. -/
@[expose] def PatternBlockSpec.blockCond (J : FinRelStruct sig) : MinorCondition h :=
  minorConditionOfRaw h (spec.blockArs J) (spec.blockEqs J) (spec.blockCondValid J)

/-- Vertex variable index `x_v` inside `blockCond spec J`. -/
@[expose] def PatternBlockSpec.blockVarV (J : FinRelStruct sig) (v : Fin J.size) :
    Fin (spec.blockCond J).numVars :=
  ⟨(spec.globArs J.size).length + v.val, spec.vert_lt J v.isLt⟩

/-- Relation variable index `x_{R, r}` inside `blockCond spec J`. -/
@[expose] def PatternBlockSpec.blockVarR (J : FinRelStruct sig) (R : sig.Sym)
    (r : Fin (J.rels R).length) : Fin (spec.blockCond J).numVars :=
  ⟨spec.relBase J R r.val, by
    change spec.relBase J R r.val < (spec.blockArs J).length
    simpa using (spec.rel_lt J R r.isLt (j := 0)
      (by dsimp only [PatternBlockSpec.relStride]; omega))⟩

theorem PatternBlockSpec.blockVarV_ar (J : FinRelStruct sig) (v : Fin J.size) :
    ((spec.blockCond J).varAr (spec.blockVarV J v)).val = spec.domAr := by
  apply PNat.eq
  have h1 := spec.blockArs_getD_vert J v.isLt
  rw [List.getD_eq_getElem _ _ (spec.vert_lt J v.isLt)] at h1
  exact h1

theorem PatternBlockSpec.blockVarR_ar (J : FinRelStruct sig) (R : sig.Sym)
    (r : Fin (J.rels R).length) :
    ((spec.blockCond J).varAr (spec.blockVarR J R r)).val = spec.relAr R := by
  apply PNat.eq
  have h1 := spec.blockArs_getD_rel J R r.isLt (j := 0)
    (by dsimp only [PatternBlockSpec.relStride]; omega)
  simp only [add_zero, List.getD_cons_zero] at h1
  rw [List.getD_eq_getElem _ _ (by
    simpa using (spec.rel_lt J R r.isLt (j := 0)
      (by dsimp only [PatternBlockSpec.relStride]; omega)))] at h1
  exact h1

/-! ### Polynomial-Time Compilation Proofs -/

private theorem poly_listSumUnary {α : Type} {enc : α ↪ List Bool} {f : α → List ℕ}
    (hf : ComputableInPolyTime f enc (encList encUnary)) :
    ComputableInPolyTime (fun x => (f x).sum) enc encNat :=
  (ComputableInPolyTime.binary_sum.comp
    ((ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp hf)).of_enc_eq
    fun x => congrArg encNat (by simp)

/-- `blockVarV` is computable in polynomial time. -/
theorem PatternBlockSpec.computableInPolyTime_blockVarV :
    ComputableInPolyTime
      (fun p : FinRelStruct sig × ℕ =>
        if hlt : p.2 < p.1.size then (spec.blockVarV p.1 ⟨p.2, hlt⟩).val else 0)
      (encPair (encFinRelStruct sig) encUnary) encUnary := by
  have hraw : ComputableInPolyTime (finRelStructToRaw (sig := sig))
      (encFinRelStruct sig) (encPair encUnary (encList (encList (encList encNat)))) :=
    ComputableInPolyTime.of_eq fun J => (encFinRelStruct_apply sig J).symm
  have hN : ComputableInPolyTime (fun J : FinRelStruct sig => J.size)
      (encFinRelStruct sig) encUnary :=
    ((ComputableInPolyTime.fst _ _).comp hraw).of_enc_eq fun J =>
      congrArg encUnary (finRelStructToRaw_fst J).symm
  have hG : ComputableInPolyTime (fun J : FinRelStruct sig => (spec.globArs J.size).length)
      (encFinRelStruct sig) encUnary :=
    (ComputableInPolyTime.length (enc := encUnary)).comp (spec.globArs_poly.comp hN)
  have hJ := ComputableInPolyTime.fst (encFinRelStruct sig) encUnary
  have hv := ComputableInPolyTime.snd (encFinRelStruct sig) encUnary
  exact (ComputableInPolyTime.ite'
    (ComputableInPolyTime.unary_lt' hv (hN.comp hJ))
    (ComputableInPolyTime.unary_add' (hG.comp hJ) hv)
    (ComputableInPolyTime.const 0)).of_enc_eq fun p => congrArg encUnary (by
      dsimp only [PatternBlockSpec.blockVarV, Function.comp_apply]
      by_cases hlt : p.2 < p.1.size <;> simp [hlt])

/-- `blockCond` is computable in polynomial time under `encFinRelStruct` → `encMinorCondition h`. -/
theorem PatternBlockSpec.computableInPolyTime_blockCond :
    ComputableInPolyTime spec.blockCond (encFinRelStruct sig) (encMinorCondition h) := by
  let encJ := encFinRelStruct sig
  let encEq := encPair (encPair encNat encNat) (encList encUnary)
  have hraw : ComputableInPolyTime (finRelStructToRaw (sig := sig))
      encJ (encPair encUnary (encList (encList (encList encNat)))) :=
    ComputableInPolyTime.of_eq fun J => (encFinRelStruct_apply sig J).symm
  have hN : ComputableInPolyTime (fun J : FinRelStruct sig => J.size) encJ encUnary :=
    ((ComputableInPolyTime.fst _ _).comp hraw).of_enc_eq fun J =>
      congrArg encUnary (finRelStructToRaw_fst J).symm
  have hGArs : ComputableInPolyTime (fun J : FinRelStruct sig => spec.globArs J.size)
      encJ (encList encUnary) := spec.globArs_poly.comp hN
  have hG : ComputableInPolyTime (fun J : FinRelStruct sig => (spec.globArs J.size).length)
      encJ encUnary := (ComputableInPolyTime.length (enc := encUnary)).comp hGArs
  have hRef : ComputableInPolyTime (fun J : FinRelStruct sig => spec.refIdx J.size) encJ encNat :=
    spec.refIdx_poly.comp hN
  have hRawRel : ∀ R : sig.Sym,
      ComputableInPolyTime
        (fun J : FinRelStruct sig => (finRelStructToRaw J).2.getD (FinEnum.equiv R).val [])
        encJ (encList (encList encNat)) := fun R =>
    (ComputableInPolyTime.listGetD []).comp
      (((ComputableInPolyTime.snd _ _).comp hraw).prod
        (ComputableInPolyTime.const (FinEnum.equiv R).val))
  have hRelLen : ∀ R : sig.Sym,
      ComputableInPolyTime (fun J : FinRelStruct sig => (J.rels R).length) encJ encUnary := fun R =>
    ((ComputableInPolyTime.length (enc := encList encNat)).comp (hRawRel R)).of_enc_eq fun J =>
      congrArg encUnary (PatternBlockSpec.rawRel_length_eq J R).symm
  have hRelOff : ∀ k : ℕ,
      ComputableInPolyTime (fun J : FinRelStruct sig => spec.relSecOff J k) encJ encNat := by
    intro k
    have hsum : ComputableInPolyTime
        (fun J : FinRelStruct sig =>
          (((List.finRange (FinEnum.card sig.Sym)).take k).map fun idx =>
            (J.rels ((FinEnum.equiv (α := sig.Sym)).symm idx)).length *
              spec.relStride ((FinEnum.equiv (α := sig.Sym)).symm idx)).sum)
        encJ encNat :=
      poly_listSumUnary <| ComputableInPolyTime.mapConst
        ((List.finRange (FinEnum.card sig.Sym)).take k) fun idx _ =>
          ComputableInPolyTime.unary_mul' (hRelLen _) (ComputableInPolyTime.const _)
    exact ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_add' hG hN)) hsum
  have hClimbStart : ComputableInPolyTime (spec.climbStart) encJ encNat :=
    hRelOff (FinEnum.card sig.Sym)
  have hVBlockLen : ComputableInPolyTime
      (fun p : FinRelStruct sig × ℕ => spec.vBlockLen p.1 p.2)
      (encPair encJ encUnary) encUnary := by
    have hst : ComputableInPolyTime
        (fun p : FinRelStruct sig × ℕ => (spec.steps p.1).getD p.2 [])
        (encPair encJ encUnary) (encList encUnary) :=
      ComputableInPolyTime.listGetDWithInput
        (spec.steps_poly.comp (ComputableInPolyTime.fst encJ encUnary))
        (ComputableInPolyTime.snd encJ encUnary) []
    exact ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.const spec.originGadget.auxArs.length)
      (ComputableInPolyTime.unary_mul'
        ((ComputableInPolyTime.length (enc := encUnary)).comp hst)
        (ComputableInPolyTime.const spec.stepStride))
  have hVOff : ComputableInPolyTime (fun p : FinRelStruct sig × ℕ => spec.vOff p.1 p.2)
      (encPair encJ encUnary) encNat := by
    have hlist : ComputableInPolyTime
        (fun p : FinRelStruct sig × ℕ => (List.range p.2).map (spec.vBlockLen p.1))
        (encPair encJ encUnary) (encList encUnary) := by
      refine ComputableInPolyTime.mapWithInput
        (ComputableInPolyTime.range.comp (ComputableInPolyTime.snd encJ encUnary)) ?_
      exact hVBlockLen.comp
        (((ComputableInPolyTime.fst encJ encUnary).comp
          (ComputableInPolyTime.fst (encPair encJ encUnary) encUnary)).prod
          (ComputableInPolyTime.snd (encPair encJ encUnary) encUnary))
    exact ComputableInPolyTime.binary_add'
      (hClimbStart.comp (ComputableInPolyTime.fst encJ encUnary))
      (poly_listSumUnary hlist)
  -- Arities are polytime
  have hArsPoly : ComputableInPolyTime spec.blockArs encJ (encList encUnary) := by
    have hVertArs : ComputableInPolyTime (fun J : FinRelStruct sig =>
        List.replicate J.size spec.domAr.val) encJ (encList encUnary) :=
      (ComputableInPolyTime.mapWithInput (f := fun _ _ => spec.domAr.val)
        (ComputableInPolyTime.range.comp hN)
        (ComputableInPolyTime.const spec.domAr.val)).of_enc_eq fun J =>
          congrArg (encList encUnary) (by simp)
    have hRelArs : ComputableInPolyTime
        (fun J : FinRelStruct sig =>
          (List.finRange (FinEnum.card sig.Sym)).flatMap fun idx =>
            spec.relSecArs J ((FinEnum.equiv (α := sig.Sym)).symm idx))
        encJ (encList encUnary) := by
      refine ComputableInPolyTime.flatMapConst (List.finRange (FinEnum.card sig.Sym))
        fun idx _ => ?_
      set R := (FinEnum.equiv (α := sig.Sym)).symm idx
      exact ComputableInPolyTime.flatMapWithInput
        (ComputableInPolyTime.range.comp (hRelLen R))
        (ComputableInPolyTime.const ((spec.relAr R).val :: (spec.relGadget R).auxArs) :
          ComputableInPolyTime _ (encPair encJ encUnary) (encList encUnary))
    have hClimbArs : ComputableInPolyTime
        (fun J : FinRelStruct sig => (List.range J.size).flatMap (spec.vClimbArs J))
        encJ (encList encUnary) := by
      refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hN) ?_
      have hst : ComputableInPolyTime
          (fun p : FinRelStruct sig × ℕ => (spec.steps p.1).getD p.2 [])
          (encPair encJ encUnary) (encList encUnary) :=
        ComputableInPolyTime.listGetDWithInput
          (spec.steps_poly.comp (ComputableInPolyTime.fst encJ encUnary))
          (ComputableInPolyTime.snd encJ encUnary) []
      have hstepA : ComputableInPolyTime
          (fun p : FinRelStruct sig × ℕ =>
            ((spec.steps p.1).getD p.2 []).flatMap fun t =>
              spec.domAr.val :: (spec.stepAt t).auxArs)
          (encPair encJ encUnary) (encList encUnary) := by
        refine ComputableInPolyTime.flatMapWithInput hst ?_
        exact ComputableInPolyTime.cons' (ComputableInPolyTime.const spec.domAr.val)
          ((computableInPolyTime_getD_auxArs spec.stepGadgets spec.defaultStep).comp
            (ComputableInPolyTime.snd (encPair encJ encUnary) encUnary))
      exact (ComputableInPolyTime.listAppend encUnary).comp
        ((ComputableInPolyTime.const spec.originGadget.auxArs).prod hstepA)
    have h12 := (ComputableInPolyTime.listAppend encUnary).comp (hGArs.prod hVertArs)
    have h123 := (ComputableInPolyTime.listAppend encUnary).comp (h12.prod hRelArs)
    exact (ComputableInPolyTime.listAppend encUnary).comp (h123.prod hClimbArs)
  -- Equations are polytime
  have hEqsPoly : ComputableInPolyTime spec.blockEqs encJ (encList encEq) := by
    have hGEqs := spec.globEqs_poly.comp hN
    have hRelEqs : ComputableInPolyTime
        (fun J : FinRelStruct sig =>
          (List.finRange (FinEnum.card sig.Sym)).flatMap fun idx =>
            spec.relSecEqs J ((FinEnum.equiv (α := sig.Sym)).symm idx))
        encJ (encList encEq) := by
      refine ComputableInPolyTime.flatMapConst (List.finRange (FinEnum.card sig.Sym))
        fun idx _ => ?_
      set R := (FinEnum.equiv (α := sig.Sym)).symm idx
      refine ComputableInPolyTime.flatMapWithInput
        (ComputableInPolyTime.range.comp
          ((ComputableInPolyTime.length (enc := encList encNat)).comp (hRawRel R))) ?_
      have hJ1 := ComputableInPolyTime.fst encJ encUnary
      have hr1 := ComputableInPolyTime.snd encJ encUnary
      have htup : ComputableInPolyTime
          (fun p : FinRelStruct sig × ℕ =>
            ((finRelStructToRaw p.1).2.getD (FinEnum.equiv R).val []).getD p.2 [])
          (encPair encJ encUnary) (encList encNat) :=
        ComputableInPolyTime.listGetDWithInput ((hRawRel R).comp hJ1) hr1 []
      have hbase : ComputableInPolyTime
          (fun p : FinRelStruct sig × ℕ => spec.relBase p.1 R p.2)
          (encPair encJ encUnary) encNat :=
        ComputableInPolyTime.binary_add'
          ((hRelOff (FinEnum.equiv R).val).comp hJ1)
          (ComputableInPolyTime.unary_to_binary.comp
            (ComputableInPolyTime.unary_mul' hr1 (ComputableInPolyTime.const (spec.relStride R))))
      have hcompat : ComputableInPolyTime
          (fun p : FinRelStruct sig × ℕ =>
            (List.finRange (sig.ar R)).map fun i =>
              (((spec.globArs p.1.size).length +
                (((finRelStructToRaw p.1).2.getD (FinEnum.equiv R).val []).getD p.2 []).getD
                  i.val 0, spec.relBase p.1 R p.2), spec.projMap R i))
          (encPair encJ encUnary) (encList encEq) := by
        refine ComputableInPolyTime.mapConst (List.finRange (sig.ar R)) fun i _ => ?_
        have hentry : ComputableInPolyTime
            (fun p : FinRelStruct sig × ℕ =>
              (((finRelStructToRaw p.1).2.getD (FinEnum.equiv R).val []).getD p.2 []).getD
                i.val 0) (encPair encJ encUnary) encNat :=
          (ComputableInPolyTime.listGetD 0).comp (htup.prod (ComputableInPolyTime.const i.val))
        exact ((ComputableInPolyTime.binary_add'
            (ComputableInPolyTime.unary_to_binary.comp (hG.comp hJ1)) hentry).prod hbase).prod
          (ComputableInPolyTime.const (spec.projMap R i))
      have hgad : ComputableInPolyTime
          (fun p : FinRelStruct sig × ℕ =>
            (spec.relGadget R).instEqs (spec.relBase p.1 R p.2) (spec.relBase p.1 R p.2)
              (spec.refIdx p.1.size) (spec.relBase p.1 R p.2 + 1))
          (encPair encJ encUnary) (encList encEq) :=
        (computableInPolyTime_stepGadget_instEqs (spec.relGadget R)).comp
          ((hbase.prod hbase).prod ((hRef.comp hJ1).prod
            (ComputableInPolyTime.binary_add' hbase (ComputableInPolyTime.const 1))))
      exact (ComputableInPolyTime.listAppend encEq).comp (hcompat.prod hgad)
    have hClimbEqs : ComputableInPolyTime
        (fun J : FinRelStruct sig => (List.range J.size).flatMap (spec.vClimbEqs J))
        encJ (encList encEq) := by
      refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hN) ?_
      have hJ1 := ComputableInPolyTime.fst encJ encUnary
      have hv1 := ComputableInPolyTime.snd encJ encUnary
      have hst : ComputableInPolyTime
          (fun p : FinRelStruct sig × ℕ => (spec.steps p.1).getD p.2 [])
          (encPair encJ encUnary) (encList encUnary) :=
        ComputableInPolyTime.listGetDWithInput (spec.steps_poly.comp hJ1) hv1 []
      have hL : ComputableInPolyTime
          (fun p : FinRelStruct sig × ℕ => ((spec.steps p.1).getD p.2 []).length)
          (encPair encJ encUnary) encUnary :=
        (ComputableInPolyTime.length (enc := encUnary)).comp hst
      have hNode : ComputableInPolyTime
          (fun q : (FinRelStruct sig × ℕ) × ℕ => spec.nodeIdx q.1.1 q.1.2 q.2)
          (encPair (encPair encJ encUnary) encUnary) encNat := by
        have hp := ComputableInPolyTime.fst (encPair encJ encUnary) encUnary
        have hs := ComputableInPolyTime.snd (encPair encJ encUnary) encUnary
        have hEqL := ComputableInPolyTime.unary_beq hs (hL.comp hp)
        have hLast := ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.unary_add' ((hG.comp hJ1).comp hp) (hv1.comp hp))
        have hMid := ComputableInPolyTime.binary_add'
          (ComputableInPolyTime.binary_add' (hVOff.comp hp)
            (ComputableInPolyTime.const spec.originGadget.auxArs.length))
          (ComputableInPolyTime.unary_to_binary.comp
            (ComputableInPolyTime.unary_mul' hs (ComputableInPolyTime.const spec.stepStride)))
        exact (ComputableInPolyTime.ite' hEqL hLast hMid).of_enc_eq fun q => congrArg encNat (by
          dsimp only [PatternBlockSpec.nodeIdx, Function.comp_apply]
          by_cases h : q.2 = ((spec.steps q.1.1).getD q.1.2 []).length <;> simp [h])
      have hn0 : ComputableInPolyTime
          (fun p : FinRelStruct sig × ℕ => spec.nodeIdx p.1 p.2 0)
          (encPair encJ encUnary) encNat :=
        hNode.comp (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 0))
      have hOrigEqs : ComputableInPolyTime
          (fun p : FinRelStruct sig × ℕ =>
            spec.originGadget.instEqs (spec.nodeIdx p.1 p.2 0) (spec.nodeIdx p.1 p.2 0)
              (spec.refIdx p.1.size) (spec.vOff p.1 p.2))
          (encPair encJ encUnary) (encList encEq) :=
        (computableInPolyTime_stepGadget_instEqs spec.originGadget).comp
          ((hn0.prod hn0).prod ((hRef.comp hJ1).prod hVOff))
      have hStepEqs : ComputableInPolyTime
          (fun p : FinRelStruct sig × ℕ =>
            (List.range ((spec.steps p.1).getD p.2 []).length).flatMap fun s =>
              (spec.stepAt (((spec.steps p.1).getD p.2 []).getD s 0)).instEqs
                (spec.nodeIdx p.1 p.2 s) (spec.nodeIdx p.1 p.2 (s + 1))
                (spec.refIdx p.1.size) (spec.stepAuxBase p.1 p.2 s))
          (encPair encJ encUnary) (encList encEq) := by
        refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hL) ?_
        have hp := ComputableInPolyTime.fst (encPair encJ encUnary) encUnary
        have hs := ComputableInPolyTime.snd (encPair encJ encUnary) encUnary
        have htag : ComputableInPolyTime
            (fun q : (FinRelStruct sig × ℕ) × ℕ => ((spec.steps q.1.1).getD q.1.2 []).getD q.2 0)
            (encPair (encPair encJ encUnary) encUnary) encUnary :=
          ComputableInPolyTime.listGetDWithInput (hst.comp hp) hs 0
        have hnNext : ComputableInPolyTime
            (fun q : (FinRelStruct sig × ℕ) × ℕ => spec.nodeIdx q.1.1 q.1.2 (q.2 + 1))
            (encPair (encPair encJ encUnary) encUnary) encNat :=
          hNode.comp (hp.prod (ComputableInPolyTime.unary_add' hs (ComputableInPolyTime.const 1)))
        have hAuxBase : ComputableInPolyTime
            (fun q : (FinRelStruct sig × ℕ) × ℕ => spec.stepAuxBase q.1.1 q.1.2 q.2)
            (encPair (encPair encJ encUnary) encUnary) encNat :=
          ComputableInPolyTime.binary_add'
            (ComputableInPolyTime.binary_add'
              (ComputableInPolyTime.binary_add' (hVOff.comp hp)
                (ComputableInPolyTime.const spec.originGadget.auxArs.length))
              (ComputableInPolyTime.unary_to_binary.comp
                (ComputableInPolyTime.unary_mul' hs (ComputableInPolyTime.const spec.stepStride))))
            (ComputableInPolyTime.const 1)
        exact (computableInPolyTime_getD_instEqs spec.stepGadgets spec.defaultStep).comp
          (htag.prod ((hNode.prod hnNext).prod (((hRef.comp hJ1).comp hp).prod hAuxBase)))
      exact (ComputableInPolyTime.listAppend encEq).comp (hOrigEqs.prod hStepEqs)
    have h12 := (ComputableInPolyTime.listAppend encEq).comp (hGEqs.prod hRelEqs)
    exact (ComputableInPolyTime.listAppend encEq).comp (h12.prod hClimbEqs)
  exact computableInPolyTime_minorConditionOfRaw h spec.blockArs spec.blockEqs spec.blockCondValid
    hArsPoly hEqsPoly

/-! ### Equation Membership & `PatternInstance.has_compat` -/

theorem PatternBlockSpec.mem_blockEqs_glob (J : FinRelStruct sig)
    {e : RawMinorEq} (he : e ∈ spec.globEqs J.size) : e ∈ spec.blockEqs J :=
  List.mem_append_left _ (List.mem_append_left _ he)

theorem PatternBlockSpec.mem_blockEqs_relCompat (J : FinRelStruct sig) (R : sig.Sym)
    (r : Fin (J.rels R).length) (i : Fin (sig.ar R)) :
    (((spec.globArs J.size).length + ((J.rels R)[r.val] i).val, spec.relBase J R r.val),
      spec.projMap R i) ∈ spec.blockEqs J := by
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  refine List.mem_flatMap.mpr ⟨FinEnum.equiv R, List.mem_finRange _, ?_⟩
  rw [Equiv.symm_apply_apply]
  refine List.mem_flatMap.mpr ⟨r.val,
    List.mem_range.mpr (by rw [PatternBlockSpec.rawRel_length_eq]; exact r.isLt),
    List.mem_append_left _ ?_⟩
  refine List.mem_map.mpr ⟨i, List.mem_finRange _, ?_⟩
  rw [PatternBlockSpec.rawRel_getD_entry J R r.isLt i]

theorem PatternBlockSpec.mem_blockEqs_relGadget (J : FinRelStruct sig) (R : sig.Sym)
    (r : Fin (J.rels R).length) {e : RawMinorEq}
    (he : e ∈ (spec.relGadget R).instEqs (spec.relBase J R r.val) (spec.relBase J R r.val)
      (spec.refIdx J.size) (spec.relBase J R r.val + 1)) :
    e ∈ spec.blockEqs J := by
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  refine List.mem_flatMap.mpr ⟨FinEnum.equiv R, List.mem_finRange _, ?_⟩
  rw [Equiv.symm_apply_apply]
  exact List.mem_flatMap.mpr ⟨r.val,
    List.mem_range.mpr (by rw [PatternBlockSpec.rawRel_length_eq]; exact r.isLt),
    List.mem_append_right _ he⟩

theorem PatternBlockSpec.mem_blockEqs_origin (J : FinRelStruct sig) (v : Fin J.size)
    {e : RawMinorEq}
    (he : e ∈ spec.originGadget.instEqs (spec.nodeIdx J v.val 0) (spec.nodeIdx J v.val 0)
      (spec.refIdx J.size) (spec.vOff J v.val)) :
    e ∈ spec.blockEqs J :=
  List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨v.val, List.mem_range.mpr v.isLt, List.mem_append_left _ he⟩)

theorem PatternBlockSpec.mem_blockEqs_step (J : FinRelStruct sig) (v : Fin J.size)
    {s : ℕ} (hs : s < ((spec.steps J).getD v.val []).length) {e : RawMinorEq}
    (he : e ∈ (spec.stepAt (((spec.steps J).getD v.val []).getD s 0)).instEqs
      (spec.nodeIdx J v.val s) (spec.nodeIdx J v.val (s + 1))
      (spec.refIdx J.size) (spec.stepAuxBase J v.val s)) :
    e ∈ spec.blockEqs J :=
  List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨v.val, List.mem_range.mpr v.isLt,
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, List.mem_range.mpr hs, he⟩)⟩)

/-- Automatic proof of `PatternInstance.has_compat` for any `PatternBlockSpec` whose `projMap`
agrees with `I.proj`. -/
theorem PatternBlockSpec.has_compat_of_proj {M : Minion} (I : Interpretation sig M)
    (hrel : ∀ R, (I.rel R).ar = spec.relAr R)
    (hproj : ∀ (R : sig.Sym) (i : Fin (sig.ar R)) (k : Fin (spec.relAr R)),
      (spec.projMap R i).getD k.val 0 = (I.proj R i ⟨k.val, by rw [hrel R]; exact k.isLt⟩).val)
    (J : FinRelStruct sig) (R : sig.Sym) (r : Fin (J.rels R).length) (i : Fin (sig.ar R)) :
    ∃ e ∈ (spec.blockCond J).eqns,
      e.lhs = spec.blockVarV J ((J.rels R)[r.val] i) ∧
      ∃ (hr : e.rhs = spec.blockVarR J R r),
        ∀ (k : Fin ((spec.blockCond J).varAr e.rhs).val),
          (e.map k).val =
            (I.proj R i ⟨k.val, by
              rw [hrel R, ← spec.blockVarR_ar J R r, ← hr]; exact k.isLt⟩).val := by
  let rawE : RawMinorEq :=
    (((spec.globArs J.size).length + ((J.rels R)[r.val] i).val, spec.relBase J R r.val),
      spec.projMap R i)
  have hmemRaw : rawE ∈ spec.blockEqs J := spec.mem_blockEqs_relCompat J R r i
  let fMap : { e // e ∈ spec.blockEqs J } →
      MinorEq (fun idx : Fin (spec.blockCond J).numVars => ((spec.blockCond J).varAr idx).val) :=
    fun ⟨e, he⟩ =>
      let hev := (spec.blockCondValid J).2 e he
      { lhs := ⟨e.1.1, hev.1⟩
        rhs := ⟨e.1.2, hev.2.1⟩
        map := fun k =>
          have hk : k.val < e.2.length := by
            have hk' : k.val < (spec.blockArs J)[e.1.2]'hev.2.1 := k.isLt
            have hget := List.getD_eq_getElem (spec.blockArs J) 0 hev.2.1
            have := hev.2.2.1; omega
          have hlt : e.2[k.val]'hk < (spec.blockArs J)[e.1.1]'hev.1 := by
            have hget := List.getD_eq_getElem (spec.blockArs J) 0 hev.1
            have := hev.2.2.2 e.2[k.val] (List.getElem_mem hk); omega
          ⟨e.2[k.val]'hk, hlt⟩ }
  have hrEq : (fMap ⟨rawE, hmemRaw⟩).rhs = spec.blockVarR J R r := rfl
  refine ⟨fMap ⟨rawE, hmemRaw⟩,
    List.mem_map.mpr ⟨⟨rawE, hmemRaw⟩, List.mem_attach _ _, rfl⟩, rfl, hrEq, fun k => ?_⟩
  have hkr : k.val < (spec.relAr R).val :=
    Nat.lt_of_lt_of_eq k.isLt (by rw [hrEq, spec.blockVarR_ar J R r])
  have hlen : (spec.projMap R i).length = (spec.relAr R).val := spec.projMap_len R i
  have hget := hproj R i ⟨k.val, hkr⟩
  rw [List.getD_eq_getElem _ _ (by omega)] at hget
  exact hget

theorem PatternBlockSpec.relSecArs_eq (J : FinRelStruct sig) (R : sig.Sym) :
    spec.relSecArs J R =
      (List.range (J.rels R).length).flatMap fun _ =>
        (spec.relAr R).val :: (spec.relGadget R).auxArs := rfl

theorem PatternBlockSpec.vClimbArs_eq (J : FinRelStruct sig) (v : ℕ) :
    spec.vClimbArs J v =
      spec.originGadget.auxArs ++
        ((spec.steps J).getD v []).flatMap fun t => spec.domAr.val :: (spec.stepAt t).auxArs := rfl

theorem PatternBlockSpec.blockArs_eq (J : FinRelStruct sig) :
    spec.blockArs J =
      spec.globArs J.size ++ List.replicate J.size spec.domAr.val ++
        (List.finRange (FinEnum.card sig.Sym)).flatMap (fun idx =>
          spec.relSecArs J ((FinEnum.equiv (α := sig.Sym)).symm idx)) ++
        (List.range J.size).flatMap (spec.vClimbArs J) := rfl

theorem PatternBlockSpec.mem_blockEqs_iff (J : FinRelStruct sig) (e : RawMinorEq) :
    e ∈ spec.blockEqs J ↔
      (e ∈ spec.globEqs J.size ∨
        ∃ idx : Fin (FinEnum.card sig.Sym),
          e ∈ spec.relSecEqs J ((FinEnum.equiv (α := sig.Sym)).symm idx)) ∨
        ∃ v < J.size, e ∈ spec.vClimbEqs J v := by
  simp only [PatternBlockSpec.blockEqs, List.mem_append, List.mem_flatMap, List.mem_finRange,
    true_and, List.mem_range]

theorem PatternBlockSpec.mem_relSecEqs_iff (J : FinRelStruct sig) (R : sig.Sym)
    (e : RawMinorEq) :
    e ∈ spec.relSecEqs J R ↔
      ∃ r < ((finRelStructToRaw J).2.getD (FinEnum.equiv R).val []).length,
        e ∈ ((List.finRange (sig.ar R)).map fun i =>
              (((spec.globArs J.size).length +
                (((finRelStructToRaw J).2.getD (FinEnum.equiv R).val []).getD r []).getD i.val 0,
                spec.relBase J R r), spec.projMap R i)) ∨
          e ∈ (spec.relGadget R).instEqs (spec.relBase J R r) (spec.relBase J R r)
              (spec.refIdx J.size) (spec.relBase J R r + 1) := by
  simp only [PatternBlockSpec.relSecEqs, List.mem_flatMap, List.mem_range, List.mem_append]

theorem PatternBlockSpec.mem_vClimbEqs_iff (J : FinRelStruct sig) (v : ℕ) (e : RawMinorEq) :
    e ∈ spec.vClimbEqs J v ↔
      e ∈ spec.originGadget.instEqs (spec.nodeIdx J v 0) (spec.nodeIdx J v 0)
            (spec.refIdx J.size) (spec.vOff J v) ∨
        ∃ s < ((spec.steps J).getD v []).length,
          e ∈ (spec.stepAt (((spec.steps J).getD v []).getD s 0)).instEqs
            (spec.nodeIdx J v s) (spec.nodeIdx J v (s + 1)) (spec.refIdx J.size)
            (spec.stepAuxBase J v s) := by
  simp only [PatternBlockSpec.vClimbEqs, List.mem_append, List.mem_flatMap, List.mem_range]

end BlockCompiler

end Papers.arxiv_2504_04639
