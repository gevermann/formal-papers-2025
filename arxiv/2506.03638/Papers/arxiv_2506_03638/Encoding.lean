module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haricharan Balasundaram, J B Krishnashree,
   Girija Limaye, Meghana Nasre, "Stability Notions for Hospital Residents with Sizes",
   arXiv:2506.03638, https://arxiv.org/abs/2506.03638. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03638.Defs
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListBinaryLookup

/-!
# Concrete Binary Encoding for HRS Instances and Decision Languages

This module defines the concrete list-based representation `RawHRS` of Hospital Residents with
Sizes instances together with its standard binary encoding `encRawHRS : RawHRS ↪ List Bool`,
the exact bijection with `HRSInstance`, reusable `ComputableInPolyTime` helper lemmas, and the
decision languages for Theorems 2 and 4 of `arXiv:2506.03638`.

## Main definitions

* `Papers.arxiv_2506_03638.RawHRS`, `encRawHRS`: concrete HRS instances and binary encoding,
  with polynomial-time list helpers including `computableInPolyTime_range_unary` and
  `computableInPolyTime_listGetD_nat`.
* `Papers.arxiv_2506_03638.RawHRS.IsValid`, `RawHRS.toHRSInstance`, `HRSInstance.toRawHRS`:
  validity predicate and faithful conversion to/from `HRSInstance`.
* `Papers.arxiv_2506_03638.NonUnitDegOneStableHRS`: decision language of Theorem 2
  (`thm:nonunit_Reduction`).
* `Papers.arxiv_2506_03638.BoundedAgentPerfectOccStableHRS`,
  `Papers.arxiv_2506_03638.BoundedMaxOccStableHRS`: decision languages of Section 3 and
  Theorem 4 (`thm:occ_stable_hardness`).
-/

public section

namespace Papers.arxiv_2506_03638

open Turing.MultiTapeTM

/-! ### Reusable Polynomial-Time Encoding Helpers -/

/-- Unary-to-binary natural number conversion is computable in polynomial time. -/
theorem computableInPolyTime_unaryToNat :
    ComputableInPolyTime (fun n : ℕ => n) encUnary encNat := by
  have hrep : ComputableInPolyTime (fun n : ℕ => List.replicate n false)
      encUnary (encList encBool) :=
    ComputableInPolyTime.replicate ComputableInPolyTime.id' (ComputableInPolyTime.const false)
  have hlen := (ComputableInPolyTime.length_list_binary encBool).comp hrep
  simpa [Function.comp_def, List.length_replicate] using hlen

/-- Converting a unary-encoded value to binary preserves `ComputableInPolyTime`. -/
theorem computableInPolyTime_toNat {α : Type} {encIn : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) :
    ComputableInPolyTime f encIn encNat :=
  computableInPolyTime_unaryToNat.comp hf

/-- Computing `List.range n` from a unary natural number `n` is polynomial-time. -/
theorem computableInPolyTime_range_unary {α : Type} {encIn : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) :
    ComputableInPolyTime (fun x => List.range (f x)) encIn (encList encUnary) :=
  ComputableInPolyTime.range.comp hf

/-- Computing `l.getD i d` at a binary index `i` is polynomial-time. -/
theorem computableInPolyTime_listGetD_nat {α β : Type} {encIn : α ↪ List Bool}
    {encA : β ↪ List Bool} {l : α → List β} {i : α → ℕ} (d : β)
    (hl : ComputableInPolyTime l encIn (encList encA))
    (hi : ComputableInPolyTime i encIn encNat) :
    ComputableInPolyTime (fun x => (l x).getD (i x) d) encIn encA :=
  ComputableInPolyTime.listGetD_binary d hl hi

/-- Computing `l.take i` at a binary count `i` is polynomial-time (using `min l.length i`). -/
theorem computableInPolyTime_listTake_nat {α β : Type} {encIn : α ↪ List Bool}
    {encA : β ↪ List Bool} {l : α → List β} {i : α → ℕ}
    (hl : ComputableInPolyTime l encIn (encList encA))
    (hi : ComputableInPolyTime i encIn encNat) :
    ComputableInPolyTime (fun x => (l x).take (i x)) encIn (encList encA) := by
  have hmin : ComputableInPolyTime (fun x => min (l x).length (i x)) encIn encUnary :=
    ComputableInPolyTime.binary_min_unary'
      ((ComputableInPolyTime.length_list encA).comp hl) hi
  have htake := ComputableInPolyTime.listTakeWithInput hl hmin
  have heq : (fun x => (l x).take (min (l x).length (i x))) = fun x => (l x).take (i x) := by
    funext x
    by_cases h : (l x).length ≤ i x
    · rw [Nat.min_eq_left h, List.take_of_length_le h, List.take_length]
    · rw [Nat.min_eq_right (Nat.le_of_not_le h)]
  rwa [heq] at htake

/-- Computing the unary index of the first occurrence of `a` in `l` (`l.idxOf a`) is
polynomial-time. -/
theorem computableInPolyTime_idxOf_unary {α β : Type} [DecidableEq β]
    {encIn : α ↪ List Bool} {encA : β ↪ List Bool}
    {l : α → List β} {a : α → β}
    (hl : ComputableInPolyTime l encIn (encList encA))
    (ha : ComputableInPolyTime a encIn encA) :
    ComputableInPolyTime (fun x => (l x).idxOf (a x)) encIn encUnary := by
  have hzip : ComputableInPolyTime (fun x => (l x).zipIdx)
      encIn (encList (encPair encA encUnary)) :=
    (ComputableInPolyTime.zipIdx encA).comp hl
  have hfilt : ComputableInPolyTime
      (fun x => (l x).zipIdx.filter fun p => p.1 == a x)
      encIn (encList (encPair encA encUnary)) :=
    ComputableInPolyTime.filterWithInput hzip
      (ComputableInPolyTime.beq
        ((ComputableInPolyTime.fst encA encUnary).comp
          (ComputableInPolyTime.snd encIn (encPair encA encUnary)))
        (ha.comp (ComputableInPolyTime.fst encIn (encPair encA encUnary))))
  have hfb : ComputableInPolyTime (fun x => (a x, (l x).length))
      encIn (encPair encA encUnary) :=
    ha.prod ((ComputableInPolyTime.length_list encA).comp hl)
  have hhd : ComputableInPolyTime
      (fun x => (((l x).zipIdx.filter fun p => p.1 == a x).headD (a x, (l x).length)).2)
      encIn encUnary :=
    (ComputableInPolyTime.snd encA encUnary).comp
      (ComputableInPolyTime.listHeadDWithInput hfilt hfb)
  have heq : ∀ (xs : List β) (v : β),
      ((xs.zipIdx.filter fun p => p.1 == v).headD (v, xs.length)).2 = xs.idxOf v := by
    intro xs v
    have hgen : ∀ (k : ℕ) (ys : List β),
        (((ys.zipIdx k).filter fun p => p.1 == v).headD (v, k + ys.length)).2 =
          k + ys.idxOf v := by
      intro k ys
      induction ys generalizing k with
      | nil => simp
      | cons y ys ih =>
        simp only [List.zipIdx_cons, List.filter_cons]
        by_cases hy : y = v
        · subst hy
          simp [List.idxOf_cons_self]
        · have hbeq : (y == v) = false := beq_false_of_ne hy
          rw [hbeq]
          simp only [Bool.false_eq_true, ↓reduceIte, List.idxOf_cons_ne _ hy]
          have hlen : k + (y :: ys).length = (k + 1) + ys.length := by
            simp only [List.length_cons]
            omega
          rw [hlen, ih (k + 1)]
          omega
    simpa using hgen 0 xs
  have hfun : (fun x =>
      (((l x).zipIdx.filter fun p => p.1 == a x).headD (a x, (l x).length)).2) =
      fun x => (l x).idxOf (a x) := by
    funext x
    exact heq (l x) (a x)
  rwa [hfun] at hhd

/-! ### Concrete `RawHRS` Representation and Binary Encoding -/

/-- Concrete list-based representation of an HRS instance suitable for standard binary
bit-string encoding (`encRawHRS`). -/
@[ext]
structure RawHRS where
  /-- Number of agents `m`. -/
  numAgents : ℕ
  /-- Number of hospitals `n`. -/
  numHospitals : ℕ
  /-- Preference lists of agents `0, …, m - 1` (each listing hospital IDs `< n`). -/
  agentPref : List (List ℕ)
  /-- Preference lists of hospitals `0, …, n - 1` (each listing agent IDs `< m`). -/
  hospPref : List (List ℕ)
  /-- Positive integer sizes of agents `0, …, m - 1`. -/
  agentSize : List ℕ
  /-- Positive integer capacities of hospitals `0, …, n - 1`. -/
  hospCap : List ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Tuple representation of `RawHRS` for canonical framed binary encoding. -/
private abbrev RawHRSTuple :=
  ℕ × ℕ × List (List ℕ) × List (List ℕ) × List ℕ × List ℕ

/-- Framed binary encoding of `RawHRSTuple`. -/
private def encRawHRSTuple : RawHRSTuple ↪ List Bool :=
  encPair encNat (encPair encNat
    (encPair (encList (encList encNat))
      (encPair (encList (encList encNat))
        (encPair (encList encNat) (encList encNat)))))

/-- Equivalence between `RawHRS` and its field tuple. -/
private def rawHRSToTuple (x : RawHRS) : RawHRSTuple :=
  (x.numAgents, x.numHospitals, x.agentPref, x.hospPref, x.agentSize, x.hospCap)

private theorem rawHRSToTuple_injective : Function.Injective rawHRSToTuple := by
  intro x y h
  rcases x with ⟨a1, b1, c1, d1, e1, f1⟩
  rcases y with ⟨a2, b2, c2, d2, e2, f2⟩
  simp only [rawHRSToTuple, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

/-- Canonical binary encoding `RawHRS ↪ List Bool` framing all numeric fields in binary (`encNat`)
and preference tables as framed lists (`encList`). -/
def encRawHRS : RawHRS ↪ List Bool :=
  Function.Embedding.trans ⟨rawHRSToTuple, rawHRSToTuple_injective⟩ encRawHRSTuple

/-- Constructing a `RawHRS` from polynomial-time components is polynomial-time. -/
theorem computableInPolyTime_rawHRS_mk {α : Type} {encIn : α ↪ List Bool}
    {m n : α → ℕ} {ap hp : α → List (List ℕ)} {as hc : α → List ℕ}
    (hm : ComputableInPolyTime m encIn encNat)
    (hn : ComputableInPolyTime n encIn encNat)
    (hap : ComputableInPolyTime ap encIn (encList (encList encNat)))
    (hhp : ComputableInPolyTime hp encIn (encList (encList encNat)))
    (has : ComputableInPolyTime as encIn (encList encNat))
    (hhc : ComputableInPolyTime hc encIn (encList encNat)) :
    ComputableInPolyTime (fun x => RawHRS.mk (m x) (n x) (ap x) (hp x) (as x) (hc x))
      encIn encRawHRS := by
  have ht : ComputableInPolyTime
      (fun x => (m x, n x, ap x, hp x, as x, hc x)) encIn encRawHRSTuple :=
    hm.prod (hn.prod (hap.prod (hhp.prod (has.prod hhc))))
  exact ht.of_enc_eq fun _ => by simp [encRawHRS, rawHRSToTuple]

/-- Projecting `RawHRS.agentPref` is polynomial-time. -/
theorem computableInPolyTime_rawHRS_agentPref :
    ComputableInPolyTime RawHRS.agentPref encRawHRS (encList (encList encNat)) := by
  have h1 : ComputableInPolyTime rawHRSToTuple encRawHRS encRawHRSTuple :=
    ComputableInPolyTime.of_eq fun _ => by simp [encRawHRS]
  have h2 : ComputableInPolyTime
      (fun t : RawHRSTuple => t.2.2.1) encRawHRSTuple (encList (encList encNat)) := by
    exact (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  exact h2.comp h1

/-- Projecting `RawHRS.agentSize` is polynomial-time. -/
theorem computableInPolyTime_rawHRS_agentSize :
    ComputableInPolyTime RawHRS.agentSize encRawHRS (encList encNat) := by
  have h1 : ComputableInPolyTime rawHRSToTuple encRawHRS encRawHRSTuple :=
    ComputableInPolyTime.of_eq fun _ => by simp [encRawHRS]
  have h2 : ComputableInPolyTime
      (fun t : RawHRSTuple => t.2.2.2.2.1) encRawHRSTuple (encList encNat) :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))))
  exact h2.comp h1

/-! ### Validity and Bijection with `HRSInstance` -/

namespace RawHRS

/-- Well-formedness predicate for a concrete `RawHRS` instance: exact list lengths, positive sizes
and capacities, duplicate-free in-range preference lists, and mutual acceptability. -/
structure IsValid (x : RawHRS) : Prop where
  /-- Agent preference list table has length `numAgents`. -/
  agentPref_length : x.agentPref.length = x.numAgents
  /-- Hospital preference list table has length `numHospitals`. -/
  hospPref_length : x.hospPref.length = x.numHospitals
  /-- Agent size table has length `numAgents`. -/
  agentSize_length : x.agentSize.length = x.numAgents
  /-- Hospital capacity table has length `numHospitals`. -/
  hospCap_length : x.hospCap.length = x.numHospitals
  /-- Every agent has positive size. -/
  agentSize_pos : ∀ a < x.numAgents, 0 < x.agentSize.getD a 0
  /-- Every hospital has positive capacity. -/
  hospCap_pos : ∀ h < x.numHospitals, 0 < x.hospCap.getD h 0
  /-- Every agent preference list is duplicate-free. -/
  agentPref_nodup : ∀ a < x.numAgents, (x.agentPref.getD a []).Nodup
  /-- Every hospital preference list is duplicate-free. -/
  hospPref_nodup : ∀ h < x.numHospitals, (x.hospPref.getD h []).Nodup
  /-- Every entry in an agent preference list is `< numHospitals`. -/
  agentPref_lt : ∀ a < x.numAgents, ∀ h ∈ x.agentPref.getD a [], h < x.numHospitals
  /-- Every entry in a hospital preference list is `< numAgents`. -/
  hospPref_lt : ∀ h < x.numHospitals, ∀ a ∈ x.hospPref.getD h [], a < x.numAgents
  /-- Acceptability is mutual. -/
  mutual_accept : ∀ a < x.numAgents, ∀ h < x.numHospitals,
    h ∈ x.agentPref.getD a [] ↔ a ∈ x.hospPref.getD h []

/-- Helper converting a list of bounded naturals to `List (Fin k)` preserving order and `Nodup`. -/
private def listToFin {k : ℕ} (l : List ℕ) (hl : ∀ u ∈ l, u < k) : List (Fin k) :=
  l.pmap Fin.mk hl

private theorem map_val_listToFin {k : ℕ} (l : List ℕ) (hl : ∀ u ∈ l, u < k) :
    (listToFin l hl).map Fin.val = l := by
  induction l with
  | nil => rfl
  | cons u us ih =>
    simp only [listToFin, List.pmap, List.map_cons]
    congr 1
    exact ih (fun v hv => hl v (List.mem_cons_of_mem u hv))

private theorem length_listToFin {k : ℕ} (l : List ℕ) (hl : ∀ u ∈ l, u < k) :
    (listToFin l hl).length = l.length := by
  rw [← List.length_map (f := Fin.val), map_val_listToFin]

private theorem mem_listToFin_iff {k : ℕ} (l : List ℕ) (hl : ∀ u ∈ l, u < k) (i : Fin k) :
    i ∈ listToFin l hl ↔ i.val ∈ l := by
  have hmap := map_val_listToFin l hl
  constructor
  · intro hi
    rw [← hmap]
    exact List.mem_map_of_mem hi
  · intro hi
    rw [← hmap, List.mem_map] at hi
    rcases hi with ⟨j, hj, hval⟩
    exact (Fin.ext hval) ▸ hj

private theorem nodup_listToFin {k : ℕ} {l : List ℕ} (hl : ∀ u ∈ l, u < k) (hnd : l.Nodup) :
    (listToFin l hl).Nodup := by
  rw [← map_val_listToFin l hl] at hnd
  exact List.Nodup.of_map Fin.val hnd

private theorem idxOf_listToFin {k : ℕ} (l : List ℕ) (hl : ∀ u ∈ l, u < k) (i : Fin k) :
    (listToFin l hl).idxOf i = l.idxOf i.val := by
  induction l with
  | nil => rfl
  | cons u us ih =>
    simp only [listToFin, List.pmap]
    by_cases h : u = i.val
    · have hfin : (⟨u, hl u (List.mem_cons_self ..)⟩ : Fin k) = i := Fin.ext h
      rw [hfin, List.idxOf_cons_self]
      have hne : List.idxOf i.val (u :: us) = 0 := by rw [h, List.idxOf_cons_self]
      exact hne.symm
    · have hfin : (⟨u, hl u (List.mem_cons_self ..)⟩ : Fin k) ≠ i :=
        fun heq => h (congrArg Fin.val heq)
      rw [List.idxOf_cons_ne _ hfin, List.idxOf_cons_ne _ h]
      exact congrArg Nat.succ (ih (fun v hv => hl v (List.mem_cons_of_mem u hv)))

/-- Convert a valid `RawHRS` into an `HRSInstance x.numAgents x.numHospitals`. -/
def toHRSInstance (x : RawHRS) (hx : x.IsValid) : HRSInstance x.numAgents x.numHospitals where
  agentPref a := listToFin (x.agentPref.getD a.val []) (hx.agentPref_lt a.val a.isLt)
  hospPref h := listToFin (x.hospPref.getD h.val []) (hx.hospPref_lt h.val h.isLt)
  agentSize a := x.agentSize.getD a.val 0
  hospCap h := x.hospCap.getD h.val 0
  agentSize_pos a := hx.agentSize_pos a.val a.isLt
  hospCap_pos h := hx.hospCap_pos h.val h.isLt
  agentPref_nodup a := nodup_listToFin _ (hx.agentPref_nodup a.val a.isLt)
  hospPref_nodup h := nodup_listToFin _ (hx.hospPref_nodup h.val h.isLt)
  mutual_accept a h := by
    rw [mem_listToFin_iff, mem_listToFin_iff]
    exact hx.mutual_accept a.val a.isLt h.val h.isLt

/-- Membership in `(x.toHRSInstance hx).agentPref a`. -/
theorem mem_toHRSInstance_agentPref (x : RawHRS) (hx : x.IsValid)
    (a : Fin x.numAgents) (h : Fin x.numHospitals) :
    h ∈ (x.toHRSInstance hx).agentPref a ↔ h.val ∈ x.agentPref.getD a.val [] :=
  mem_listToFin_iff _ _ h

/-- Membership in `(x.toHRSInstance hx).hospPref h`. -/
theorem mem_toHRSInstance_hospPref (x : RawHRS) (hx : x.IsValid)
    (h : Fin x.numHospitals) (a : Fin x.numAgents) :
    a ∈ (x.toHRSInstance hx).hospPref h ↔ a.val ∈ x.hospPref.getD h.val [] :=
  mem_listToFin_iff _ _ a

/-- Length of `(x.toHRSInstance hx).agentPref a`. -/
theorem length_toHRSInstance_agentPref (x : RawHRS) (hx : x.IsValid) (a : Fin x.numAgents) :
    ((x.toHRSInstance hx).agentPref a).length = (x.agentPref.getD a.val []).length :=
  length_listToFin _ _

/-- Length of `(x.toHRSInstance hx).hospPref h`. -/
theorem length_toHRSInstance_hospPref (x : RawHRS) (hx : x.IsValid) (h : Fin x.numHospitals) :
    ((x.toHRSInstance hx).hospPref h).length = (x.hospPref.getD h.val []).length :=
  length_listToFin _ _

/-- Rank lookup in `(x.toHRSInstance hx).agentPref a`. -/
theorem idxOf_toHRSInstance_agentPref (x : RawHRS) (hx : x.IsValid)
    (a : Fin x.numAgents) (h : Fin x.numHospitals) :
    ((x.toHRSInstance hx).agentPref a).idxOf h = (x.agentPref.getD a.val []).idxOf h.val :=
  idxOf_listToFin _ _ h

/-- Rank lookup in `(x.toHRSInstance hx).hospPref h`. -/
theorem idxOf_toHRSInstance_hospPref (x : RawHRS) (hx : x.IsValid)
    (h : Fin x.numHospitals) (a : Fin x.numAgents) :
    ((x.toHRSInstance hx).hospPref h).idxOf a = (x.hospPref.getD h.val []).idxOf a.val :=
  idxOf_listToFin _ _ a

/-- Agent size in `x.toHRSInstance hx`. -/
theorem agentSize_toHRSInstance (x : RawHRS) (hx : x.IsValid) (a : Fin x.numAgents) :
    (x.toHRSInstance hx).agentSize a = x.agentSize.getD a.val 0 := by
  rfl

/-- Hospital capacity in `x.toHRSInstance hx`. -/
theorem hospCap_toHRSInstance (x : RawHRS) (hx : x.IsValid) (h : Fin x.numHospitals) :
    (x.toHRSInstance hx).hospCap h = x.hospCap.getD h.val 0 := by
  rfl

end RawHRS

/-- Canonical serialization of any `HRSInstance m n` into a valid `RawHRS`. -/
@[expose] def HRSInstance.toRawHRS {m n : ℕ} (G : HRSInstance m n) : RawHRS where
  numAgents := m
  numHospitals := n
  agentPref := (List.finRange m).map fun a => (G.agentPref a).map Fin.val
  hospPref := (List.finRange n).map fun h => (G.hospPref h).map Fin.val
  agentSize := (List.finRange m).map G.agentSize
  hospCap := (List.finRange n).map G.hospCap

/-- Every `HRSInstance.toRawHRS` is valid. -/
theorem HRSInstance.isValid_toRawHRS {m n : ℕ} (G : HRSInstance m n) : G.toRawHRS.IsValid := by
  have hgetA : ∀ a : Fin m, G.toRawHRS.agentPref.getD a.val [] = (G.agentPref a).map Fin.val := by
    intro a
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [HRSInstance.toRawHRS])]
    simp [HRSInstance.toRawHRS]
  have hgetH : ∀ h : Fin n, G.toRawHRS.hospPref.getD h.val [] = (G.hospPref h).map Fin.val := by
    intro h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [HRSInstance.toRawHRS])]
    simp [HRSInstance.toRawHRS]
  have hgetS : ∀ a : Fin m, G.toRawHRS.agentSize.getD a.val 0 = G.agentSize a := by
    intro a
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [HRSInstance.toRawHRS])]
    simp [HRSInstance.toRawHRS]
  have hgetC : ∀ h : Fin n, G.toRawHRS.hospCap.getD h.val 0 = G.hospCap h := by
    intro h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [HRSInstance.toRawHRS])]
    simp [HRSInstance.toRawHRS]
  refine ⟨by simp [HRSInstance.toRawHRS], by simp [HRSInstance.toRawHRS],
    by simp [HRSInstance.toRawHRS], by simp [HRSInstance.toRawHRS], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha; rw [hgetS ⟨a, ha⟩]; exact G.agentSize_pos ⟨a, ha⟩
  · intro h hh; rw [hgetC ⟨h, hh⟩]; exact G.hospCap_pos ⟨h, hh⟩
  · intro a ha; rw [hgetA ⟨a, ha⟩]; exact (G.agentPref_nodup ⟨a, ha⟩).map Fin.val_injective
  · intro h hh; rw [hgetH ⟨h, hh⟩]; exact (G.hospPref_nodup ⟨h, hh⟩).map Fin.val_injective
  · intro a ha u hu
    rw [hgetA ⟨a, ha⟩, List.mem_map] at hu
    rcases hu with ⟨h, _, rfl⟩
    exact h.isLt
  · intro h hh u hu
    rw [hgetH ⟨h, hh⟩, List.mem_map] at hu
    rcases hu with ⟨a, _, rfl⟩
    exact a.isLt
  · intro a ha h hh
    rw [hgetA ⟨a, ha⟩, hgetH ⟨h, hh⟩, List.mem_map, List.mem_map]
    constructor
    · rintro ⟨h', hh', hval⟩
      have heq : h' = ⟨h, hh⟩ := Fin.ext hval
      subst heq
      exact ⟨⟨a, ha⟩, (G.mutual_accept ⟨a, ha⟩ ⟨h, hh⟩).1 hh', rfl⟩
    · rintro ⟨a', ha', hval⟩
      have heq : a' = ⟨a, ha⟩ := Fin.ext hval
      subst heq
      exact ⟨⟨h, hh⟩, (G.mutual_accept ⟨a, ha⟩ ⟨h, hh⟩).2 ha', rfl⟩

/-- Round-trip identity: `G.toRawHRS.toHRSInstance G.isValid_toRawHRS = G`. -/
theorem HRSInstance.toHRSInstance_toRawHRS {m n : ℕ} (G : HRSInstance m n) :
    G.toRawHRS.toHRSInstance G.isValid_toRawHRS = G := by
  apply HRSInstance.ext
  · funext a
    apply List.map_injective_iff.2 Fin.val_injective
    rw [RawHRS.toHRSInstance, RawHRS.map_val_listToFin]
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simpa [HRSInstance.toRawHRS] using a.isLt)]
    simp [HRSInstance.toRawHRS]
    rfl
  · funext h
    apply List.map_injective_iff.2 Fin.val_injective
    rw [RawHRS.toHRSInstance, RawHRS.map_val_listToFin]
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simpa [HRSInstance.toRawHRS] using h.isLt)]
    simp [HRSInstance.toRawHRS]
    rfl
  · funext a
    rw [RawHRS.agentSize_toHRSInstance, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simpa [HRSInstance.toRawHRS] using a.isLt)]
    simp [HRSInstance.toRawHRS]
    rfl
  · funext h
    rw [RawHRS.hospCap_toHRSInstance, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simpa [HRSInstance.toRawHRS] using h.isLt)]
    simp [HRSInstance.toRawHRS]
    rfl

/-! ### Decision Languages for Theorems 2 and 4 -/

/-- **Decision language for Theorem 2 (`thm:nonunit_Reduction`)**: valid HRS instances where every
non-unit sized agent (`s(a) > 1`) has preference list of length exactly `1`, admitting a stable
matching. -/
def NonUnitDegOneStableHRS : Set RawHRS :=
  { x | ∃ hx : x.IsValid,
      (∀ a : Fin x.numAgents, (x.toHRSInstance hx).IsNonUnit a →
        ((x.toHRSInstance hx).agentPref a).length = 1) ∧
      ∃ M : HRSMatching x.numAgents x.numHospitals, (x.toHRSInstance hx).IsStable M }

/-- **Bounded parameter condition for Theorem 4 (`thm:occ_stable_hardness`)**: every resident size
and hospital capacity is at most `2`, and every resident and hospital preference list has length
at most `4`. -/
@[expose] def HRSInstance.IsBounded24 {m n : ℕ} (G : HRSInstance m n) : Prop :=
  (∀ a : Fin m, G.agentSize a ≤ 2) ∧
  (∀ h : Fin n, G.hospCap h ≤ 2) ∧
  (∀ a : Fin m, (G.agentPref a).length ≤ 4) ∧
  (∀ h : Fin n, (G.hospPref h).length ≤ 4)

/-- **Decision language for Section 3 (`main.tex:309`)**: valid bounded HRS instances (`s ≤ 2`,
`q ≤ 2`, preference lengths `≤ 4`) admitting an $\mathcal{A}$-perfect occupancy-stable matching. -/
def BoundedAgentPerfectOccStableHRS : Set RawHRS :=
  { x | ∃ hx : x.IsValid,
      (x.toHRSInstance hx).IsBounded24 ∧
      ∃ M : HRSMatching x.numAgents x.numHospitals,
        (x.toHRSInstance hx).IsOccupancyStable M ∧ HRSInstance.IsAgentPerfect M }

/-- **Threshold decision language for Theorem 4 (`thm:occ_stable_hardness`)**: pairs `(x, k)` of a
valid bounded HRS instance (`s ≤ 2`, `q ≤ 2`, preference lengths `≤ 4`) and a target total
occupancy `k` such that `x` admits an occupancy-stable matching of total occupancy at least `k`. -/
def BoundedMaxOccStableHRS : Set (RawHRS × ℕ) :=
  { p | ∃ hx : p.1.IsValid,
      (p.1.toHRSInstance hx).IsBounded24 ∧
      ∃ M : HRSMatching p.1.numAgents p.1.numHospitals,
        (p.1.toHRSInstance hx).IsOccupancyStable M ∧ p.2 ≤ (p.1.toHRSInstance hx).totalOccupancy M }

/-- Membership characterization for `NonUnitDegOneStableHRS`. -/
theorem mem_nonUnitDegOneStableHRS_iff (x : RawHRS) :
    x ∈ NonUnitDegOneStableHRS ↔
      ∃ hx : x.IsValid,
        (∀ a : Fin x.numAgents, (x.toHRSInstance hx).IsNonUnit a →
          ((x.toHRSInstance hx).agentPref a).length = 1) ∧
        ∃ M : HRSMatching x.numAgents x.numHospitals, (x.toHRSInstance hx).IsStable M :=
  Iff.rfl

/-- Membership characterization for `BoundedAgentPerfectOccStableHRS`. -/
theorem mem_boundedAgentPerfectOccStableHRS_iff (x : RawHRS) :
    x ∈ BoundedAgentPerfectOccStableHRS ↔
      ∃ hx : x.IsValid,
        (x.toHRSInstance hx).IsBounded24 ∧
        ∃ M : HRSMatching x.numAgents x.numHospitals,
          (x.toHRSInstance hx).IsOccupancyStable M ∧ HRSInstance.IsAgentPerfect M :=
  Iff.rfl

/-- Membership characterization for `BoundedMaxOccStableHRS`. -/
theorem mem_boundedMaxOccStableHRS_iff (p : RawHRS × ℕ) :
    p ∈ BoundedMaxOccStableHRS ↔
      ∃ hx : p.1.IsValid,
        (p.1.toHRSInstance hx).IsBounded24 ∧
        ∃ M : HRSMatching p.1.numAgents p.1.numHospitals,
          (p.1.toHRSInstance hx).IsOccupancyStable M ∧
            p.2 ≤ (p.1.toHRSInstance hx).totalOccupancy M :=
  Iff.rfl

end Papers.arxiv_2506_03638
