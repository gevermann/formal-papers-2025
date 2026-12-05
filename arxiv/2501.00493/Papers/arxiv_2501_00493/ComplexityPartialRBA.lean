module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Płaczek, "Complexity of
   Nonassociative Lambek Calculus with classical logic", arXiv:2501.00493,
   https://arxiv.org/abs/2501.00493, DOI: https://doi.org/10.4204/EPTCS.415.15. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00493.SmallModel
public import CslibFrontier.Computability.Complexity.Classes.EXP.Padding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD

/-!
# Turing-Machine Encoding and Poset/Boolean Checks for Finite Partial RBAs

Under standard Lean axioms, this module formalizes the finite table representation
`EncodedPartialRBA`, its binary Turing-machine encoding `encPartialRBA`, and Steps 1--2 of the
decision procedure of Lemma `partial-expB1` (`example.tex:511-528`) in Section 4 of Płaczek
(`arXiv:2501.00493`).

## Main definitions

- `Papers.arxiv_2501_00493.EncodedPartialRBA`, `Papers.arxiv_2501_00493.encPartialRBA`:
  explicit finite table representation and binary Turing-machine encoding of partial structures of
  signature `(⊗, \, /, ∨, ∧, ¬, 1, ⊤, ⊥, ≤)`.
- `Papers.arxiv_2501_00493.checkWellFormedBool`,
  `Papers.arxiv_2501_00493.EncodedPartialRBA.toPartialRBA`,
  `Papers.arxiv_2501_00493.EncodedPartialRBA.ofFinPartialRBA`: well-formedness check and
  round-trip decoding/encoding with `PartialRBA.{0}` on `Fin (k + 1)`.
- `Papers.arxiv_2501_00493.checkPosetBool`, `Papers.arxiv_2501_00493.checkTotalNegBool`,
  `Papers.arxiv_2501_00493.checkUnitMulBool`, `Papers.arxiv_2501_00493.checkWeakUnitMulBool`,
  `Papers.arxiv_2501_00493.unitCompleteEncoded`: executable polynomial-time checks for Steps 1--2
  of Lemma `partial-expB1` and unit completion.

## Main results

- `Papers.arxiv_2501_00493.EncodedPartialRBA.ofFinPartialRBA_spec`: round-trip correctness of
  `ofFinPartialRBA`.
- `Papers.arxiv_2501_00493.checkPosetBool_iff`,
  `Papers.arxiv_2501_00493.checkTotalNegBool_iff`,
  `Papers.arxiv_2501_00493.checkUnitMulBool_iff`,
  `Papers.arxiv_2501_00493.checkWeakUnitMulBool_iff`,
  `Papers.arxiv_2501_00493.unitCompleteEncoded_spec`: exact characterizations of Steps 1--2.
-/

public section

namespace Papers.arxiv_2501_00493

open PaperLib Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Encoded finite partial residuated Boolean algebras -/

/-- Explicit finite table representation of a partial structure of signature
`(⊗, \, /, ∨, ∧, ¬, 1, ⊤, ⊥, ≤)` over `{0, ..., card - 1}`. -/
@[ext]
structure EncodedPartialRBA where
  /-- Carrier cardinality `|B|`. -/
  card : ℕ
  /-- Flattened `card × card` partial multiplication table `⊗`. -/
  mulTable : List (Option ℕ)
  /-- Flattened `card × card` partial left-residual table `\`. -/
  ldivTable : List (Option ℕ)
  /-- Flattened `card × card` partial right-residual table `/`. -/
  rdivTable : List (Option ℕ)
  /-- Flattened `card × card` partial join table `∨`. -/
  supTable : List (Option ℕ)
  /-- Flattened `card × card` partial meet table `∧`. -/
  infTable : List (Option ℕ)
  /-- Length-`card` partial negation table `¬`. -/
  negTable : List (Option ℕ)
  /-- Index of multiplicative unit `1`. -/
  oneIdx : ℕ
  /-- Index of top element `⊤`. -/
  topIdx : ℕ
  /-- Index of bottom element `⊥`. -/
  botIdx : ℕ
  /-- Flattened `card × card` Boolean order table `≤`. -/
  leTable : List Bool
  deriving DecidableEq

/-- Framed binary encoding of `EncodedPartialRBA` for multi-tape Turing machines. -/
enc_structure encPartialRBA : EncodedPartialRBA where
  card : encUnary,
  mulTable : (encList (encOption encUnary)),
  ldivTable : (encList (encOption encUnary)),
  rdivTable : (encList (encOption encUnary)),
  supTable : (encList (encOption encUnary)),
  infTable : (encList (encOption encUnary)),
  negTable : (encList (encOption encUnary)),
  oneIdx : encUnary,
  topIdx : encUnary,
  botIdx : encUnary,
  leTable : encBits

/-- Look up a binary partial operation entry `(a, b)` in a flattened `m × m` table. -/
@[expose]
def binOpLookup (m : ℕ) (tbl : List (Option ℕ)) (a b : ℕ) : Option ℕ :=
  tbl.getD (a * m + b) none

/-- Look up a unary partial operation entry `a` in a length-`m` table. -/
@[expose]
def unOpLookup (tbl : List (Option ℕ)) (a : ℕ) : Option ℕ :=
  tbl.getD a none

/-- Look up the order relation entry `(a, b)` in a flattened `m × m` Boolean table. -/
@[expose]
def leLookup (m : ℕ) (tbl : List Bool) (a b : ℕ) : Bool :=
  tbl.getD (a * m + b) false

/-- Test whether an `Option ℕ` equals `some v`. -/
@[expose]
def optEqSome (o : Option ℕ) (v : ℕ) : Bool :=
  o.elim false fun c => c == v

theorem optEqSome_eq_true_iff (o : Option ℕ) (v : ℕ) :
    optEqSome o v = true ↔ o = some v := by
  cases o with
  | none => simp [optEqSome]
  | some c => simp [optEqSome]

/-- Check that every defined entry in an `Option ℕ` table lies below `m`. -/
@[expose]
def tableEntriesValid (m : ℕ) (tbl : List (Option ℕ)) : Bool :=
  tbl.all fun entry => entry.elim true fun c => decide (c < m)

theorem tableEntriesValid_lt {m : ℕ} {tbl : List (Option ℕ)}
    (h : tableEntriesValid m tbl = true) {i c : ℕ} (hi : tbl.getD i none = some c) :
    c < m := by
  rw [List.getD_eq_getElem?_getD] at hi
  cases hget : tbl[i]? with
  | none => simp [hget] at hi
  | some val =>
    simp only [hget, Option.getD_some] at hi
    subst hi
    have hmem : (some c : Option ℕ) ∈ tbl := List.mem_of_getElem? hget
    have hall := List.all_eq_true.mp h (some c) hmem
    simpa using hall

/-- Syntactic well-formedness check ensuring that `x : EncodedPartialRBA` has nonempty carrier
`{0, ..., x.card - 1}`, valid constant indices, and properly sized tables with in-range entries. -/
@[expose]
def checkWellFormedBool (x : EncodedPartialRBA) : Bool :=
  decide (0 < x.card) &&
  decide (x.oneIdx < x.card) && decide (x.topIdx < x.card) && decide (x.botIdx < x.card) &&
  (x.mulTable.length == x.card * x.card) && tableEntriesValid x.card x.mulTable &&
  (x.ldivTable.length == x.card * x.card) && tableEntriesValid x.card x.ldivTable &&
  (x.rdivTable.length == x.card * x.card) && tableEntriesValid x.card x.rdivTable &&
  (x.supTable.length == x.card * x.card) && tableEntriesValid x.card x.supTable &&
  (x.infTable.length == x.card * x.card) && tableEntriesValid x.card x.infTable &&
  (x.negTable.length == x.card) && tableEntriesValid x.card x.negTable &&
  (x.leTable.length == x.card * x.card)

/-- Convert an `Option ℕ` entry into `Option (Fin m)` by guarding `< m`. -/
@[expose]
def toOptFin (m : ℕ) (o : Option ℕ) : Option (Fin m) :=
  o.bind fun c => if hc : c < m then some ⟨c, hc⟩ else none

@[simp]
theorem toOptFin_none (m : ℕ) : toOptFin m none = none := rfl

@[simp]
theorem toOptFin_some (m c : ℕ) :
    toOptFin m (some c) = if hc : c < m then some ⟨c, hc⟩ else none := rfl

theorem toOptFin_eq_some_iff {m : ℕ} {o : Option ℕ} (ho : ∀ c, o = some c → c < m)
    (y : Fin m) : toOptFin m o = some y ↔ o = some y.1 := by
  cases o with
  | none => simp [toOptFin]
  | some c =>
    have hc : c < m := ho c rfl
    simp only [toOptFin, Option.bind_some, dite_eq_left_of_eq_true (eq_true hc),
      Option.some.injEq, Fin.ext_iff]

theorem wf_facts {x : EncodedPartialRBA} (hwf : checkWellFormedBool x = true) :
    0 < x.card ∧ x.oneIdx < x.card ∧ x.topIdx < x.card ∧ x.botIdx < x.card ∧
    x.mulTable.length = x.card * x.card ∧ tableEntriesValid x.card x.mulTable = true ∧
    x.ldivTable.length = x.card * x.card ∧ tableEntriesValid x.card x.ldivTable = true ∧
    x.rdivTable.length = x.card * x.card ∧ tableEntriesValid x.card x.rdivTable = true ∧
    x.supTable.length = x.card * x.card ∧ tableEntriesValid x.card x.supTable = true ∧
    x.infTable.length = x.card * x.card ∧ tableEntriesValid x.card x.infTable = true ∧
    x.negTable.length = x.card ∧ tableEntriesValid x.card x.negTable = true ∧
    x.leTable.length = x.card * x.card := by
  simp only [checkWellFormedBool, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hwf
  tauto

/-- Decode a well-formed `EncodedPartialRBA` into a `PartialRBA.{0}` on `Fin x.card`. -/
abbrev EncodedPartialRBA.toPartialRBA (x : EncodedPartialRBA)
    (hwf : checkWellFormedBool x = true) : PartialRBA.{0} where
  carrier := Fin x.card
  mul a b := toOptFin x.card (binOpLookup x.card x.mulTable a.1 b.1)
  ldiv a b := toOptFin x.card (binOpLookup x.card x.ldivTable a.1 b.1)
  rdiv a b := toOptFin x.card (binOpLookup x.card x.rdivTable a.1 b.1)
  sup a b := toOptFin x.card (binOpLookup x.card x.supTable a.1 b.1)
  inf a b := toOptFin x.card (binOpLookup x.card x.infTable a.1 b.1)
  neg a := toOptFin x.card (unOpLookup x.negTable a.1)
  one := ⟨x.oneIdx, (wf_facts hwf).2.1⟩
  top := ⟨x.topIdx, (wf_facts hwf).2.2.1⟩
  bot := ⟨x.botIdx, (wf_facts hwf).2.2.2.1⟩
  leRel := {p | leLookup x.card x.leTable p.1.1 p.2.1 = true}

/-- Canonical encoding of any finite `PartialRBA.{0}` on `Fin (k + 1)`. -/
noncomputable def EncodedPartialRBA.ofFinPartialRBA (k : ℕ) (B : PartialRBA.{0})
    (hcar : B.carrier = Fin (k + 1)) : EncodedPartialRBA :=
  let m := k + 1
  let toB : Fin m → B.carrier := cast hcar.symm
  let fromB : B.carrier → Fin m := cast hcar
  { card := m
    mulTable := (List.range m).flatMap fun a => (List.range m).map fun b =>
      if ha : a < m then if hb : b < m then
        ((B.mul (toB ⟨a, ha⟩) (toB ⟨b, hb⟩)).map fun c => (fromB c).1)
      else none else none
    ldivTable := (List.range m).flatMap fun a => (List.range m).map fun b =>
      if ha : a < m then if hb : b < m then
        ((B.ldiv (toB ⟨a, ha⟩) (toB ⟨b, hb⟩)).map fun c => (fromB c).1)
      else none else none
    rdivTable := (List.range m).flatMap fun a => (List.range m).map fun b =>
      if ha : a < m then if hb : b < m then
        ((B.rdiv (toB ⟨a, ha⟩) (toB ⟨b, hb⟩)).map fun c => (fromB c).1)
      else none else none
    supTable := (List.range m).flatMap fun a => (List.range m).map fun b =>
      if ha : a < m then if hb : b < m then
        ((B.sup (toB ⟨a, ha⟩) (toB ⟨b, hb⟩)).map fun c => (fromB c).1)
      else none else none
    infTable := (List.range m).flatMap fun a => (List.range m).map fun b =>
      if ha : a < m then if hb : b < m then
        ((B.inf (toB ⟨a, ha⟩) (toB ⟨b, hb⟩)).map fun c => (fromB c).1)
      else none else none
    negTable := (List.range m).map fun a =>
      if ha : a < m then (B.neg (toB ⟨a, ha⟩)).map fun c => (fromB c).1 else none
    oneIdx := (fromB B.one).1
    topIdx := (fromB B.top).1
    botIdx := (fromB B.bot).1
    leTable := (List.range m).flatMap fun a => (List.range m).map fun b =>
      if ha : a < m then if hb : b < m then
        @decide (B.le (toB ⟨a, ha⟩) (toB ⟨b, hb⟩)) (Classical.propDecidable _)
      else false else false }

private lemma flatMap_range_getD {α : Type*} (m : ℕ) (f : Fin m → Fin m → α) (d : α)
    (a b : Fin m) :
    ((List.range m).flatMap fun i => (List.range m).map fun j =>
      if hi : i < m then if hj : j < m then f ⟨i, hi⟩ ⟨j, hj⟩ else d else d).getD
        (a.1 * m + b.1) d = f a b := by
  have hlen_pre : ∀ k ≤ m,
      (((List.range k).flatMap fun i => (List.range m).map fun j =>
        if hi : i < m then if hj : j < m then f ⟨i, hi⟩ ⟨j, hj⟩ else d else d)).length =
          k * m := by
    intro k _
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih (by omega)]
      simp [Nat.succ_mul]
  have split_range : List.range m =
      List.range a.1 ++ (a.1 :: List.drop (a.1 + 1) (List.range m)) := by
    conv_lhs => rw [← List.take_append_drop a.1 (List.range m)]
    rw [List.take_range, Nat.min_eq_left (Nat.le_of_lt a.2)]
    congr 1
    have hget : (List.range m)[a.1]'(by simp) = a.1 := List.getElem_range _
    rw [← List.cons_getElem_drop_succ (h := by simp), hget]
  let g := fun i => (List.range m).map fun j =>
    if hi : i < m then if hj : j < m then f ⟨i, hi⟩ ⟨j, hj⟩ else d else d
  change ((List.range m).flatMap g).getD (a.1 * m + b.1) d = f a b
  rw [split_range, List.flatMap_append, List.flatMap_cons, List.getD_eq_getElem?_getD]
  have hpre : ((List.range a.1).flatMap g).length = a.1 * m := hlen_pre a.1 (Nat.le_of_lt a.2)
  rw [List.getElem?_append_right (by omega)]
  have hsub : a.1 * m + b.1 - ((List.range a.1).flatMap g).length = b.1 := by omega
  rw [hsub, List.getElem?_append_left (by simp [g, b.2])]
  simp [g, a.2, b.2]

/-- `EncodedPartialRBA.ofFinPartialRBA` always produces a well-formed encoding whose decoded
`PartialRBA` equals `B`. -/
theorem EncodedPartialRBA.ofFinPartialRBA_spec (k : ℕ) (B : PartialRBA.{0})
    (hcar : B.carrier = Fin (k + 1)) :
    ∃ hwf : checkWellFormedBool (EncodedPartialRBA.ofFinPartialRBA k B hcar) = true,
      (EncodedPartialRBA.ofFinPartialRBA k B hcar).toPartialRBA hwf = B := by
  cases B with
  | mk carrier mul ldiv rdiv sup inf neg one top bot leRel =>
    dsimp at hcar
    subst hcar
    let enc := EncodedPartialRBA.ofFinPartialRBA k
      ⟨Fin (k + 1), mul, ldiv, rdiv, sup, inf, neg, one, top, bot, leRel⟩ rfl
    have hlen2 : ∀ (op : Fin (k + 1) → Fin (k + 1) → Option (Fin (k + 1))),
        (((List.range (k + 1)).flatMap fun a => (List.range (k + 1)).map fun b =>
          if ha : a < k + 1 then if hb : b < k + 1 then (op ⟨a, ha⟩ ⟨b, hb⟩).map Fin.val
          else none else none)).length = (k + 1) * (k + 1) ∧
        tableEntriesValid (k + 1)
          ((List.range (k + 1)).flatMap fun a => (List.range (k + 1)).map fun b =>
            if ha : a < k + 1 then if hb : b < k + 1 then (op ⟨a, ha⟩ ⟨b, hb⟩).map Fin.val
            else none else none) = true := by
      intro op
      constructor
      · simp [List.length_flatMap]
      · apply List.all_eq_true.mpr
        intro entry hentry
        rcases List.mem_flatMap.mp hentry with ⟨a, _, hbmem⟩
        rcases List.mem_map.mp hbmem with ⟨b, _, rfl⟩
        split_ifs with ha hb
        · cases op ⟨a, ha⟩ ⟨b, hb⟩ with
          | none => rfl
          | some c => simp; have := c.2; omega
        · rfl
        · rfl
    have hwf : checkWellFormedBool enc = true := by
      simp only [checkWellFormedBool, enc, EncodedPartialRBA.ofFinPartialRBA,
        Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨Nat.succ_pos k, one.2⟩, top.2⟩, bot.2⟩,
        (hlen2 mul).1⟩, (hlen2 mul).2⟩, (hlen2 ldiv).1⟩, (hlen2 ldiv).2⟩,
        (hlen2 rdiv).1⟩, (hlen2 rdiv).2⟩, (hlen2 sup).1⟩, (hlen2 sup).2⟩,
        (hlen2 inf).1⟩, (hlen2 inf).2⟩, by simp⟩, ?_⟩, ?_⟩
      · apply List.all_eq_true.mpr
        intro entry hentry
        rcases List.mem_map.mp hentry with ⟨a, _, rfl⟩
        split_ifs with ha
        · simp only [cast_eq]
          cases neg ⟨a, ha⟩ with
          | none => rfl
          | some c => simp; have := c.2; omega
        · rfl
      · simp [List.length_flatMap]
    refine ⟨hwf, ?_⟩
    have hop_eq : ∀ (op : Fin (k + 1) → Fin (k + 1) → Option (Fin (k + 1))) (a b : Fin (k + 1)),
        toOptFin (k + 1) (binOpLookup (k + 1)
          ((List.range (k + 1)).flatMap fun i => (List.range (k + 1)).map fun j =>
            if hi : i < k + 1 then if hj : j < k + 1 then (op ⟨i, hi⟩ ⟨j, hj⟩).map Fin.val
            else none else none) a.1 b.1) = op a b := by
      intro op a b
      unfold binOpLookup
      rw [flatMap_range_getD (k + 1) (fun x y => (op x y).map Fin.val) none a b]
      cases op a b with
      | none => rfl
      | some c => simp; have := c.2; omega
    ext
    · rfl
    · exact heq_of_eq (funext fun a => funext fun b => hop_eq mul a b)
    · exact heq_of_eq (funext fun a => funext fun b => hop_eq ldiv a b)
    · exact heq_of_eq (funext fun a => funext fun b => hop_eq rdiv a b)
    · exact heq_of_eq (funext fun a => funext fun b => hop_eq sup a b)
    · exact heq_of_eq (funext fun a => funext fun b => hop_eq inf a b)
    · refine heq_of_eq (funext fun (a : Fin (k + 1)) => ?_)
      change toOptFin (k + 1) (unOpLookup enc.negTable a.1) = neg a
      have hneg_get : unOpLookup enc.negTable a.1 = (neg a).map Fin.val := by
        unfold unOpLookup
        dsimp only [enc, EncodedPartialRBA.ofFinPartialRBA]
        rw [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem (by simp; have := a.2; omega), List.getElem_range]
        dsimp only [Option.map_some, Option.getD_some]
        split_ifs with ha
        · simp [cast_eq]
        · exfalso; exact ha a.2
      rw [hneg_get]
      cases neg a with
      | none => rfl
      | some c => simp; have := c.2; omega
    · exact heq_of_eq (Fin.ext rfl)
    · exact heq_of_eq (Fin.ext rfl)
    · exact heq_of_eq (Fin.ext rfl)
    · refine heq_of_eq (Set.ext fun ⟨a, b⟩ => ?_)
      change leLookup (k + 1) enc.leTable a.1 b.1 = true ↔ (a, b) ∈ leRel
      unfold leLookup
      have hget : enc.leTable.getD (a.1 * (k + 1) + b.1) false =
          @decide ((a, b) ∈ leRel) (Classical.propDecidable _) :=
        flatMap_range_getD (k + 1)
          (fun x y => @decide ((x, y) ∈ leRel) (Classical.propDecidable _)) false a b
      rw [hget]
      exact @decide_eq_true_iff ((a, b) ∈ leRel) (Classical.propDecidable _)

/-! ### Steps 1 and 2 of Lemma `partial-expB1` (`example.tex:518-528`) -/

/-- Step 1 (`example.tex:518-524`): Boolean test for `IsCompatiblePoset` on `x`. -/
@[expose]
def checkPosetBool (x : EncodedPartialRBA) : Bool :=
  let m := x.card
  let elems := List.range m
  (elems.all fun a => leLookup m x.leTable a a) &&
  (elems.all fun a => elems.all fun b =>
    !(leLookup m x.leTable a b && leLookup m x.leTable b a) || (a == b)) &&
  (elems.all fun a => elems.all fun b => elems.all fun c =>
    !(leLookup m x.leTable a b && leLookup m x.leTable b c) || leLookup m x.leTable a c) &&
  (elems.all fun a => leLookup m x.leTable a x.topIdx && leLookup m x.leTable x.botIdx a) &&
  (elems.all fun a => elems.all fun b =>
    (binOpLookup m x.supTable a b).elim true fun c =>
      leLookup m x.leTable a c && leLookup m x.leTable b c &&
      elems.all fun d =>
        !(leLookup m x.leTable a d && leLookup m x.leTable b d) || leLookup m x.leTable c d) &&
  (elems.all fun a => elems.all fun b =>
    (binOpLookup m x.infTable a b).elim true fun c =>
      leLookup m x.leTable c a && leLookup m x.leTable c b &&
      elems.all fun d =>
        !(leLookup m x.leTable d a && leLookup m x.leTable d b) || leLookup m x.leTable d c)

/-- Step 2a (`example.tex:527`): Boolean test for `HasTotalNeg` (`a ∨ ¬a = ⊤` and `a ∧ ¬a = ⊥`). -/
@[expose]
def checkTotalNegBool (x : EncodedPartialRBA) : Bool :=
  (List.range x.card).all fun a =>
    (unOpLookup x.negTable a).elim false fun na =>
      optEqSome (binOpLookup x.card x.supTable a na) x.topIdx &&
      optEqSome (binOpLookup x.card x.infTable a na) x.botIdx

/-- Step 2b (`example.tex:526`): Boolean test for two-sided unit multiplication `HasUnitMul`
(`1 ⊗ a = a` and `a ⊗ 1 = a`). -/
@[expose]
def checkUnitMulBool (x : EncodedPartialRBA) : Bool :=
  (List.range x.card).all fun a =>
    optEqSome (binOpLookup x.card x.mulTable x.oneIdx a) a &&
    optEqSome (binOpLookup x.card x.mulTable a x.oneIdx) a

/-- Weak unit multiplication check (`HasWeakUnitMul`): whenever `1 ⊗ a` or `a ⊗ 1` is defined, it
equals `a`. -/
@[expose]
def checkWeakUnitMulBool (x : EncodedPartialRBA) : Bool :=
  (List.range x.card).all fun a =>
    ((binOpLookup x.card x.mulTable x.oneIdx a).elim true fun c => c == a) &&
    ((binOpLookup x.card x.mulTable a x.oneIdx).elim true fun c => c == a)

/-- Canonical unit completion on `EncodedPartialRBA`, adjoining `1 ⊗ a = a` and `a ⊗ 1 = a`. -/
@[expose]
def unitCompleteEncoded (x : EncodedPartialRBA) : EncodedPartialRBA where
  card := x.card
  mulTable := (List.range x.card).flatMap fun a => (List.range x.card).map fun b =>
    if a == x.oneIdx then some b else if b == x.oneIdx then some a else
      binOpLookup x.card x.mulTable a b
  ldivTable := x.ldivTable
  rdivTable := x.rdivTable
  supTable := x.supTable
  infTable := x.infTable
  negTable := x.negTable
  oneIdx := x.oneIdx
  topIdx := x.topIdx
  botIdx := x.botIdx
  leTable := x.leTable

/-- Soundness and completeness of `checkPosetBool`. -/
theorem checkPosetBool_iff {x : EncodedPartialRBA} (hwf : checkWellFormedBool x = true) :
    checkPosetBool x = true ↔
      (x.toPartialRBA hwf).toPartialBoundedLattice.IsCompatiblePoset := by
  have hf := wf_facts hwf
  have hsup_lt : ∀ (a b : Fin x.card) (c : ℕ),
      binOpLookup x.card x.supTable a.1 b.1 = some c → c < x.card :=
    fun _ _ _ hc => tableEntriesValid_lt hf.2.2.2.2.2.2.2.2.2.2.2.1 hc
  have hinf_lt : ∀ (a b : Fin x.card) (c : ℕ),
      binOpLookup x.card x.infTable a.1 b.1 = some c → c < x.card :=
    fun _ _ _ hc => tableEntriesValid_lt hf.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hc
  constructor
  · intro h
    simp only [checkPosetBool, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_imp, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨hrefl, hanti⟩, htrans⟩, hbnds⟩, hsup⟩, hinf⟩
    refine
      { le_refl := fun a => hrefl a.1 a.2
        le_trans := fun a b c hab hbc => by
          rcases htrans a.1 a.2 b.1 b.2 c.1 c.2 with hfalse | hok
          · exfalso; have hf0 := hfalse hab; rw [hbc] at hf0; cases hf0
          · exact hok
        le_antisymm := fun a b hab hba => Fin.ext (by
          rcases hanti a.1 a.2 b.1 b.2 with hfalse | heq
          · exfalso; have hf0 := hfalse hab; rw [hba] at hf0; cases hf0
          · exact heq)
        le_top := fun a => (hbnds a.1 a.2).1
        bot_le := fun a => (hbnds a.1 a.2).2
        sup_spec := fun a b c hc => ?_
        inf_spec := fun a b c hc => ?_ }
    · have hc' := (toOptFin_eq_some_iff (hsup_lt a b) c).mp hc
      have hs := hsup a.1 a.2 b.1 b.2
      rw [hc'] at hs
      simp only [Option.elim_some, Bool.and_eq_true, List.all_eq_true, List.mem_range,
        Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_imp] at hs
      refine ⟨hs.1.1, hs.1.2, fun d had hbd => ?_⟩
      rcases hs.2 d.1 d.2 with hfalse | hok
      · exfalso; have hf0 := hfalse had; rw [hbd] at hf0; cases hf0
      · exact hok
    · have hc' := (toOptFin_eq_some_iff (hinf_lt a b) c).mp hc
      have hi := hinf a.1 a.2 b.1 b.2
      rw [hc'] at hi
      simp only [Option.elim_some, Bool.and_eq_true, List.all_eq_true, List.mem_range,
        Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_imp] at hi
      refine ⟨hi.1.1, hi.1.2, fun d hda hdb => ?_⟩
      rcases hi.2 d.1 d.2 with hfalse | hok
      · exfalso; have hf0 := hfalse hda; rw [hdb] at hf0; cases hf0
      · exact hok
  · intro h
    simp only [checkPosetBool, Bool.and_eq_true, List.all_eq_true, List.mem_range]
    refine ⟨⟨⟨⟨⟨fun a ha => h.le_refl ⟨a, ha⟩, ?_⟩, ?_⟩,
      fun a ha => ⟨h.le_top ⟨a, ha⟩, h.bot_le ⟨a, ha⟩⟩⟩, ?_⟩, ?_⟩
    · intro a ha b hb
      by_cases hab : leLookup x.card x.leTable a b = true
      · by_cases hba : leLookup x.card x.leTable b a = true
        · have heq : a = b := Fin.ext_iff.mp (h.le_antisymm ⟨a, ha⟩ ⟨b, hb⟩ hab hba)
          simp [heq]
        · simp [hab, hba]
      · simp [hab]
    · intro a ha b hb c hc
      by_cases hab : leLookup x.card x.leTable a b = true
      · by_cases hbc : leLookup x.card x.leTable b c = true
        · have hac : leLookup x.card x.leTable a c = true :=
            h.le_trans ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ hab hbc
          simp [hac]
        · simp [hab, hbc]
      · simp [hab]
    · intro a ha b hb
      cases hget : binOpLookup x.card x.supTable a b with
      | none => rfl
      | some c =>
        have hc_lt : c < x.card := hsup_lt ⟨a, ha⟩ ⟨b, hb⟩ c hget
        have hspec := h.sup_spec ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc_lt⟩
          ((toOptFin_eq_some_iff (hsup_lt ⟨a, ha⟩ ⟨b, hb⟩) ⟨c, hc_lt⟩).mpr hget)
        simp only [Option.elim_some, Bool.and_eq_true, List.all_eq_true, List.mem_range]
        refine ⟨⟨hspec.1, hspec.2.1⟩, fun d hd => ?_⟩
        by_cases had : leLookup x.card x.leTable a d = true
        · by_cases hbd : leLookup x.card x.leTable b d = true
          · have hcd : leLookup x.card x.leTable c d = true := hspec.2.2 ⟨d, hd⟩ had hbd
            simp [hcd]
          · simp [had, hbd]
        · simp [had]
    · intro a ha b hb
      cases hget : binOpLookup x.card x.infTable a b with
      | none => rfl
      | some c =>
        have hc_lt : c < x.card := hinf_lt ⟨a, ha⟩ ⟨b, hb⟩ c hget
        have hspec := h.inf_spec ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc_lt⟩
          ((toOptFin_eq_some_iff (hinf_lt ⟨a, ha⟩ ⟨b, hb⟩) ⟨c, hc_lt⟩).mpr hget)
        simp only [Option.elim_some, Bool.and_eq_true, List.all_eq_true, List.mem_range]
        refine ⟨⟨hspec.1, hspec.2.1⟩, fun d hd => ?_⟩
        by_cases hda : leLookup x.card x.leTable d a = true
        · by_cases hdb : leLookup x.card x.leTable d b = true
          · have hdc : leLookup x.card x.leTable d c = true := hspec.2.2 ⟨d, hd⟩ hda hdb
            simp [hdc]
          · simp [hda, hdb]
        · simp [hda]

/-- Soundness and completeness of `checkTotalNegBool`. -/
theorem checkTotalNegBool_iff {x : EncodedPartialRBA} (hwf : checkWellFormedBool x = true) :
    checkTotalNegBool x = true ↔ (x.toPartialRBA hwf).HasTotalNeg := by
  have hf := wf_facts hwf
  have hneg_lt : ∀ (a : Fin x.card) (c : ℕ), unOpLookup x.negTable a.1 = some c → c < x.card :=
    fun _ _ hc => tableEntriesValid_lt hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hc
  have hsup_lt : ∀ (a b : Fin x.card) (c : ℕ),
      binOpLookup x.card x.supTable a.1 b.1 = some c → c < x.card :=
    fun _ _ _ hc => tableEntriesValid_lt hf.2.2.2.2.2.2.2.2.2.2.2.1 hc
  have hinf_lt : ∀ (a b : Fin x.card) (c : ℕ),
      binOpLookup x.card x.infTable a.1 b.1 = some c → c < x.card :=
    fun _ _ _ hc => tableEntriesValid_lt hf.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hc
  constructor
  · intro h a
    have ha := List.all_eq_true.mp h a.1 (List.mem_range.mpr a.2)
    cases hget : unOpLookup x.negTable a.1 with
    | none => simp [hget] at ha
    | some na =>
      rw [hget] at ha
      simp only [Option.elim_some, Bool.and_eq_true, optEqSome_eq_true_iff] at ha
      have hna_lt : na < x.card := hneg_lt a na hget
      refine ⟨⟨na, hna_lt⟩, (toOptFin_eq_some_iff (hneg_lt a) ⟨na, hna_lt⟩).mpr hget,
        (toOptFin_eq_some_iff (hsup_lt a ⟨na, hna_lt⟩) (x.toPartialRBA hwf).top).mpr ha.1,
        (toOptFin_eq_some_iff (hinf_lt a ⟨na, hna_lt⟩) (x.toPartialRBA hwf).bot).mpr ha.2⟩
  · intro h
    apply List.all_eq_true.mpr
    intro a ha
    rw [List.mem_range] at ha
    obtain ⟨na, hna, hsup, hinf⟩ := h ⟨a, ha⟩
    have hna' := (toOptFin_eq_some_iff (hneg_lt ⟨a, ha⟩) na).mp hna
    have hsup' := (toOptFin_eq_some_iff (hsup_lt ⟨a, ha⟩ na) (x.toPartialRBA hwf).top).mp hsup
    have hinf' := (toOptFin_eq_some_iff (hinf_lt ⟨a, ha⟩ na) (x.toPartialRBA hwf).bot).mp hinf
    simp [hna', optEqSome_eq_true_iff, hsup', hinf']

/-- Soundness and completeness of `checkUnitMulBool`. -/
theorem checkUnitMulBool_iff {x : EncodedPartialRBA} (hwf : checkWellFormedBool x = true) :
    checkUnitMulBool x = true ↔ (x.toPartialRBA hwf).HasUnitMul := by
  have hf := wf_facts hwf
  have hmul_lt : ∀ (a b : Fin x.card) (c : ℕ),
      binOpLookup x.card x.mulTable a.1 b.1 = some c → c < x.card :=
    fun _ _ _ hc => tableEntriesValid_lt hf.2.2.2.2.2.1 hc
  constructor
  · intro h a
    have ha := List.all_eq_true.mp h a.1 (List.mem_range.mpr a.2)
    simp only [Bool.and_eq_true, optEqSome_eq_true_iff] at ha
    exact ⟨(toOptFin_eq_some_iff (hmul_lt (x.toPartialRBA hwf).one a) a).mpr ha.1,
      (toOptFin_eq_some_iff (hmul_lt a (x.toPartialRBA hwf).one) a).mpr ha.2⟩
  · intro h
    apply List.all_eq_true.mpr
    intro a ha
    rw [List.mem_range] at ha
    obtain ⟨h1, h2⟩ := h ⟨a, ha⟩
    have h1' := (toOptFin_eq_some_iff (hmul_lt (x.toPartialRBA hwf).one ⟨a, ha⟩) ⟨a, ha⟩).mp h1
    have h2' := (toOptFin_eq_some_iff (hmul_lt ⟨a, ha⟩ (x.toPartialRBA hwf).one) ⟨a, ha⟩).mp h2
    simp [optEqSome_eq_true_iff, h1', h2']

/-- Soundness and completeness of `checkWeakUnitMulBool`. -/
theorem checkWeakUnitMulBool_iff {x : EncodedPartialRBA}
    (hwf : checkWellFormedBool x = true) :
    checkWeakUnitMulBool x = true ↔ (x.toPartialRBA hwf).HasWeakUnitMul := by
  have hf := wf_facts hwf
  have hmul_lt : ∀ (a b : Fin x.card) (c : ℕ),
      binOpLookup x.card x.mulTable a.1 b.1 = some c → c < x.card :=
    fun _ _ _ hc => tableEntriesValid_lt hf.2.2.2.2.2.1 hc
  constructor
  · intro h a c
    have ha := List.all_eq_true.mp h a.1 (List.mem_range.mpr a.2)
    simp only [Bool.and_eq_true] at ha
    constructor
    · intro h1
      have h1' := (toOptFin_eq_some_iff (hmul_lt (x.toPartialRBA hwf).one a) c).mp h1
      have := ha.1; rw [h1'] at this
      exact Fin.ext (by simpa using this)
    · intro h2
      have h2' := (toOptFin_eq_some_iff (hmul_lt a (x.toPartialRBA hwf).one) c).mp h2
      have := ha.2; rw [h2'] at this
      exact Fin.ext (by simpa using this)
  · intro h
    apply List.all_eq_true.mpr
    intro a ha
    rw [List.mem_range] at ha
    simp only [Bool.and_eq_true]
    constructor
    · cases hget : binOpLookup x.card x.mulTable x.oneIdx a with
      | none => rfl
      | some c =>
        have hc_lt := hmul_lt (x.toPartialRBA hwf).one ⟨a, ha⟩ c hget
        have heq := (h ⟨a, ha⟩ ⟨c, hc_lt⟩).1
          ((toOptFin_eq_some_iff (hmul_lt (x.toPartialRBA hwf).one ⟨a, ha⟩) ⟨c, hc_lt⟩).mpr hget)
        have hca : c = a := Fin.ext_iff.mp heq
        simp [hca]
    · cases hget : binOpLookup x.card x.mulTable a x.oneIdx with
      | none => rfl
      | some c =>
        have hc_lt := hmul_lt ⟨a, ha⟩ (x.toPartialRBA hwf).one c hget
        have heq := (h ⟨a, ha⟩ ⟨c, hc_lt⟩).2
          ((toOptFin_eq_some_iff (hmul_lt ⟨a, ha⟩ (x.toPartialRBA hwf).one) ⟨c, hc_lt⟩).mpr hget)
        have hca : c = a := Fin.ext_iff.mp heq
        simp [hca]

/-- `unitCompleteEncoded` agrees with `PartialRBA.unitCompletion`. -/
theorem unitCompleteEncoded_spec {x : EncodedPartialRBA}
    (hwf : checkWellFormedBool x = true) :
    ∃ hwf' : checkWellFormedBool (unitCompleteEncoded x) = true,
      (unitCompleteEncoded x).toPartialRBA hwf' = (x.toPartialRBA hwf).unitCompletion := by
  have hf := wf_facts hwf
  have hwf' : checkWellFormedBool (unitCompleteEncoded x) = true := by
    simp only [checkWellFormedBool, unitCompleteEncoded, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hf.1, hf.2.1⟩, hf.2.2.1⟩, hf.2.2.2.1⟩,
      by simp [List.length_flatMap]⟩, ?_⟩, hf.2.2.2.2.2.2.1⟩, hf.2.2.2.2.2.2.2.1⟩,
      hf.2.2.2.2.2.2.2.2.1⟩, hf.2.2.2.2.2.2.2.2.2.1⟩, hf.2.2.2.2.2.2.2.2.2.2.1⟩,
      hf.2.2.2.2.2.2.2.2.2.2.2.1⟩, hf.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
      hf.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩, hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
      hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩, hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    apply List.all_eq_true.mpr
    intro entry hentry
    rcases List.mem_flatMap.mp hentry with ⟨a, ha, hbmem⟩
    rcases List.mem_map.mp hbmem with ⟨b, hb, rfl⟩
    rw [List.mem_range] at ha hb
    split_ifs with h1 h2
    · simp [hb]
    · simp [ha]
    · cases hget : binOpLookup x.card x.mulTable a b with
      | none => rfl
      | some c => simp [tableEntriesValid_lt hf.2.2.2.2.2.1 hget]
  refine ⟨hwf', PartialRBA.ext rfl
    (heq_of_eq (funext fun (a : Fin x.card) => funext fun (b : Fin x.card) => ?_))
    HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl⟩
  let oneFin : Fin x.card := (x.toPartialRBA hwf).one
  change toOptFin x.card (binOpLookup x.card (unitCompleteEncoded x).mulTable a.1 b.1) =
    if a = oneFin then some b else
    if b = oneFin then some a else (x.toPartialRBA hwf).mul a b
  have hrow : binOpLookup x.card (unitCompleteEncoded x).mulTable a.1 b.1 =
      if a.1 == x.oneIdx then some b.1 else if b.1 == x.oneIdx then some a.1 else
        binOpLookup x.card x.mulTable a.1 b.1 := by
    rw [binOpLookup]
    dsimp only [unitCompleteEncoded]
    have h := flatMap_range_getD x.card
      (fun i j : Fin x.card =>
        if i.1 == x.oneIdx then some j.1 else if j.1 == x.oneIdx then some i.1 else
          binOpLookup x.card x.mulTable i.1 j.1)
      none a b
    rw [← h]
    congr 1
    apply List.flatMap_congr
    intro i hi
    have hi' : i < x.card := List.mem_range.mp hi
    apply List.map_congr_left
    intro j hj
    have hj' : j < x.card := List.mem_range.mp hj
    simp [hi', hj']
  rw [hrow]
  by_cases ha : a = oneFin
  · subst ha; simp [oneFin]
  · have ha' : (a.1 == x.oneIdx) = false :=
      Bool.eq_false_iff.mpr fun h => ha (Fin.ext (beq_iff_eq.mp h))
    by_cases hb : b = oneFin
    · subst hb; simp [ha, ha', oneFin]
    · have hb' : (b.1 == x.oneIdx) = false :=
        Bool.eq_false_iff.mpr fun h => hb (Fin.ext (beq_iff_eq.mp h))
      simp [ha, ha', hb, hb']

@[fun_prop]
theorem computableInPolyTime_binOpLookup {γ : Type} {encIn : γ ↪ List Bool}
    {m : γ → ℕ} {tbl : γ → List (Option ℕ)} {a b : γ → ℕ}
    (hm : ComputableInPolyTime m encIn encUnary)
    (htbl : ComputableInPolyTime tbl encIn (encList (encOption encUnary)))
    (ha : ComputableInPolyTime a encIn encUnary)
    (hb : ComputableInPolyTime b encIn encUnary) :
    ComputableInPolyTime (fun x => binOpLookup (m x) (tbl x) (a x) (b x))
      encIn (encOption encUnary) := by
  unfold binOpLookup; fun_prop

@[fun_prop]
theorem computableInPolyTime_unOpLookup {γ : Type} {encIn : γ ↪ List Bool}
    {tbl : γ → List (Option ℕ)} {a : γ → ℕ}
    (htbl : ComputableInPolyTime tbl encIn (encList (encOption encUnary)))
    (ha : ComputableInPolyTime a encIn encUnary) :
    ComputableInPolyTime (fun x => unOpLookup (tbl x) (a x))
      encIn (encOption encUnary) := by
  unfold unOpLookup; fun_prop

@[fun_prop]
theorem computableInPolyTime_leLookup {γ : Type} {encIn : γ ↪ List Bool}
    {m : γ → ℕ} {tbl : γ → List Bool} {a b : γ → ℕ}
    (hm : ComputableInPolyTime m encIn encUnary)
    (htbl : ComputableInPolyTime tbl encIn encBits)
    (ha : ComputableInPolyTime a encIn encUnary)
    (hb : ComputableInPolyTime b encIn encUnary) :
    ComputableInPolyTime (fun x => leLookup (m x) (tbl x) (a x) (b x))
      encIn encBool := by
  unfold leLookup; fun_prop

@[fun_prop]
theorem computableInPolyTime_checkWellFormedBool :
    ComputableInPolyTime checkWellFormedBool encPartialRBA encBool := by
  unfold checkWellFormedBool tableEntriesValid; fun_prop

@[fun_prop]
theorem computableInPolyTime_checkPosetBool :
    ComputableInPolyTime checkPosetBool encPartialRBA encBool := by
  unfold checkPosetBool; fun_prop

@[fun_prop]
theorem computableInPolyTime_checkTotalNegBool :
    ComputableInPolyTime checkTotalNegBool encPartialRBA encBool := by
  unfold checkTotalNegBool optEqSome; fun_prop

@[fun_prop]
theorem computableInPolyTime_checkUnitMulBool :
    ComputableInPolyTime checkUnitMulBool encPartialRBA encBool := by
  unfold checkUnitMulBool optEqSome; fun_prop

@[fun_prop]
theorem computableInPolyTime_checkWeakUnitMulBool :
    ComputableInPolyTime checkWeakUnitMulBool encPartialRBA encBool := by
  unfold checkWeakUnitMulBool; fun_prop

/-- `unitCompleteEncoded` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_unitCompleteEncoded :
    ComputableInPolyTime unitCompleteEncoded encPartialRBA encPartialRBA := by
  unfold unitCompleteEncoded
  fun_prop

end Papers.arxiv_2501_00493

end
