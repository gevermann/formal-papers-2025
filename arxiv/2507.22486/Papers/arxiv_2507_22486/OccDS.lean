module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Itai Boneh, Shay Golan, Matan Kraus,
   "Deterministic Longest Common Subsequence Approximation in Near-Linear Time",
   arXiv:2507.22486, https://arxiv.org/abs/2507.22486. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.DataStructure.StateTransition.Resource
public import CslibFrontier.DataStructure.StateTransition.StepFunction
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2507_22486.AugAVLTree
import Mathlib.Data.List.Count
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Sort

/-!
# Dynamic Symbol Occurrences Data Structure (`lem:occ-ds`, Appendix A)

Formalizes Lemma `lem:occ-ds` (`main.tex:383-393`) and its balanced search tree
implementation from Appendix A (`app:occ-ds`, `main.tex:724-740`) of Boneh, Golan, and
Kraus (`arXiv:2507.22486`).

Using `AugAVLTree` (`Papers.arxiv_2507_22486.AugAVLTree`), `OccIndex α` maintains:
* `orderTree : AugAVLTree ℕ α` (`T_I`), storing surviving `(origId, symbol)` entries
  ordered by immutable original index `origId`, supporting `O(log n)` `select` and `rank`;
* `symMap : AugAVLTree α (AugAVLTree ℕ Unit)` (`T_σ`), mapping each active symbol `σ` to
  the balanced search tree of surviving original indices where `σ` occurs.

Every operation (`initTimed`, `occTimed`, `deleteTimed`) counts every tree-node visit in
`Cslib.Algorithms.Lean.TimeM ℕ`, and `occImpl` / `occBound` realize the stateful
`Cslib.DataStructure.StateTransitionSpec` interface with verified `Õ(|x|)`, `Õ(#_σ(x))`,
and `Õ(1)` worst-case bounds.

## Main definitions

* `OccIndex`, `OccIndex.Rep`: Appendix A dynamic symbol-occurrences structure and invariant.
* `OccIndex.initTimed`, `OccIndex.occTimed`, `OccIndex.deleteTimed`: timed operations.
* `OccOp`, `occSpec`, `occImpl`, `occCharge`: `StateTransitionSpec` realization and budget.

## Main results

* `OccIndex.initTimed_spec`, `OccIndex.occTimed_spec`, `OccIndex.deleteTimed_spec`:
  functional correctness and exact `Õ(|x|)`, `Õ(#_σ(x))`, and `Õ(1)` tree-operation bounds
  (`lem:occ-ds`).
* `occBound`: `Cslib.DataStructure.Bound` resource certificate for `occImpl`.
-/

public section

namespace Papers.arxiv_2507_22486

open Cslib.Algorithms.Lean Cslib.DataStructure
open scoped List

/-- Dynamic sequence index implementing Appendix A (`lem:occ-ds`, `main.tex:724-740`):
* `orderTree` (`T_I`) is a size-augmented balanced search tree storing surviving
  `(origId, symbol)` pairs ordered by immutable original index `origId`;
* `symMap` (`T_σ`) is a balanced search tree mapping each active symbol `σ` to the balanced
  search tree of surviving `origId`s where `σ` occurs. -/
structure OccIndex (α : Type*) where
  /-- Size-augmented balanced search tree `T_I` of surviving `(origId, sym)` entries. -/
  orderTree : AugAVLTree ℕ α
  /-- Balanced dictionary mapping each active symbol `σ` to its tree `T_σ` of original ids. -/
  symMap : AugAVLTree α (AugAVLTree ℕ Unit)
  /-- Strictly greater than every original id currently stored in `orderTree`. -/
  nextId : ℕ

namespace OccIndex

private theorem eq_snd_of_nodup_map_fst {κ ν : Type*} {l : List (κ × ν)}
    (hnd : (l.map Prod.fst).Nodup) {k : κ} {v₁ v₂ : ν}
    (h1 : (k, v₁) ∈ l) (h2 : (k, v₂) ∈ l) : v₁ = v₂ := by
  induction l with
  | nil => cases h1
  | cons p rest ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with h2' | h2'
    · cases h2'; rfl
    · exact absurd (List.mem_map.mpr ⟨(k, v₂), h2', rfl⟩) hnd.1
    · rw [← h2'] at hnd
      exact absurd (List.mem_map.mpr ⟨(k, v₁), h1', rfl⟩) hnd.1
    · exact ih hnd.2 h1' h2'

section Operations

variable {α : Type*} [LinearOrder α]

/-- Representation invariant coupling an `OccIndex α` to the current dynamic sequence `cur`. -/
structure Rep (cur : List α) (ds : OccIndex α) : Prop where
  orderValid : ds.orderTree.Valid
  symValid : ds.symMap.Valid
  seqEq : ds.orderTree.toList.map Prod.snd = cur
  idBound : ∀ p ∈ ds.orderTree.toList, p.1 < ds.nextId
  bucketsValid : ∀ σ Tσ, (σ, Tσ) ∈ ds.symMap.toList → Tσ.Valid ∧ 0 < Tσ.cachedSize
  bucketsMatch : ∀ p σ, (p, σ) ∈ ds.orderTree.toList ↔
    ∃ Tσ, (σ, Tσ) ∈ ds.symMap.toList ∧ (p, ()) ∈ Tσ.toList

/-- Empty `OccIndex`. -/
def empty : OccIndex α :=
  ⟨.nil, .nil, 0⟩

theorem rep_empty : Rep ([] : List α) (empty (α := α)) where
  orderValid := AugAVLTree.valid_nil
  symValid := AugAVLTree.valid_nil
  seqEq := rfl
  idBound := fun _ hp => by cases hp
  bucketsValid := fun _ _ hm => by cases hm
  bucketsMatch := fun _ _ => by simp [empty]

theorem Rep.orderSize_eq {cur : List α} {ds : OccIndex α} (hr : Rep cur ds) :
    ds.orderTree.cachedSize = cur.length := by
  rw [← hr.orderValid.2.length_toList, ← hr.seqEq, List.length_map]

theorem Rep.bucketSize_eq_count {cur : List α} {ds : OccIndex α} (hr : Rep cur ds)
    {σ : α} {Tσ : AugAVLTree ℕ Unit} (hmem : (σ, Tσ) ∈ ds.symMap.toList) :
    Tσ.cachedSize = cur.count σ := by
  have hv := (hr.bucketsValid σ Tσ hmem).1
  rw [← hv.2.length_toList, ← hr.seqEq]
  have hnodup_ord : (ds.orderTree.toList.map Prod.fst).Nodup :=
    (AugAVLTree.pairwise_lt_map_fst_toList hr.orderValid.1.ordered).imp fun h => ne_of_lt h
  have hnodup_T : (Tσ.toList.map Prod.fst).Nodup :=
    (AugAVLTree.pairwise_lt_map_fst_toList hv.1.ordered).imp fun h => ne_of_lt h
  have hnd_sym : (ds.symMap.toList.map Prod.fst).Nodup :=
    (AugAVLTree.pairwise_lt_map_fst_toList hr.symValid.1.ordered).imp fun h => ne_of_lt h
  have hbij : (ds.orderTree.toList.filter (fun p => decide (p.2 = σ))).map Prod.fst ~
      Tσ.toList.map Prod.fst := by
    refine (List.perm_ext_iff_of_nodup
      (hnodup_ord.sublist (List.filter_sublist.map Prod.fst)) hnodup_T).mpr fun p => ?_
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨p', σ'⟩, ⟨hord, rfl⟩, rfl⟩
      obtain ⟨T', hT', hp'⟩ := (hr.bucketsMatch p' σ').mp hord
      rw [eq_snd_of_nodup_map_fst hnd_sym hT' hmem] at hp'
      exact ⟨(p', ()), hp', rfl⟩
    · rintro ⟨⟨p', ⟨⟩⟩, hp', rfl⟩
      have hord := (hr.bucketsMatch p' σ).mpr ⟨Tσ, hmem, hp'⟩
      exact ⟨(p', σ), ⟨hord, rfl⟩, rfl⟩
  have hcnt : (ds.orderTree.toList.map Prod.snd).count σ =
      (ds.orderTree.toList.filter (fun p => decide (p.2 = σ))).length := by
    induction ds.orderTree.toList with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.filter_cons]
      by_cases h : x.2 = σ
      · subst h; simp [List.count_cons_self, ih]
      · simp [List.count_cons_of_ne h, h, ih]
  calc
    Tσ.toList.length = (Tσ.toList.map Prod.fst).length := (List.length_map _).symm
    _ = ((ds.orderTree.toList.filter (fun p => decide (p.2 = σ))).map Prod.fst).length :=
        hbij.symm.length_eq
    _ = (ds.orderTree.toList.filter (fun p => decide (p.2 = σ))).length := List.length_map _
    _ = (ds.orderTree.toList.map Prod.snd).count σ := hcnt.symm

theorem Rep.symSize_le {cur : List α} {ds : OccIndex α} (hr : Rep cur ds) :
    ds.symMap.cachedSize ≤ cur.length := by
  rw [← hr.symValid.2.length_toList]
  have hsub : ds.symMap.toList.map Prod.fst ⊆ cur := by
    intro τ hτ
    obtain ⟨⟨_, Tτ⟩, hmem, rfl⟩ := List.mem_map.mp hτ
    have hpos := (hr.bucketsValid _ Tτ hmem).2
    rw [hr.bucketSize_eq_count hmem] at hpos
    exact List.count_pos_iff.mp hpos
  have hnd : (ds.symMap.toList.map Prod.fst).Nodup :=
    (AugAVLTree.pairwise_lt_map_fst_toList hr.symValid.1.ordered).imp fun h => ne_of_lt h
  calc
    ds.symMap.toList.length = (ds.symMap.toList.map Prod.fst).length := (List.length_map _).symm
    _ = (ds.symMap.toList.map Prod.fst).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ cur.toFinset.card := Finset.card_le_card fun a ha =>
        List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp ha))
    _ ≤ cur.length := List.toFinset_card_le cur

/-- Append one symbol at the back during `Init(x)`, charging all AVL tree visits. -/
private def pushBackTimed (ds : OccIndex α) (σ : α) : TimeM ℕ (OccIndex α) :=
  let p := ds.nextId
  let insOrd := ds.orderTree.insertTimed p σ
  let lk := ds.symMap.lookupTimed σ
  let Tσ := match lk.ret with | some t => t | none => .nil
  let insB := Tσ.insertTimed p ()
  let insSym := ds.symMap.insertTimed σ insB.ret
  ⟨⟨insOrd.ret, insSym.ret, p + 1⟩, insOrd.time + lk.time + insB.time + insSym.time⟩

private theorem pushBackTimed_spec {cur : List α} {ds : OccIndex α} (hr : Rep cur ds) (σ : α) :
    Rep (cur ++ [σ]) (pushBackTimed ds σ).ret ∧
    (pushBackTimed ds σ).time ≤ 8 * Nat.log 2 (cur.length + 1) + 4 := by
  let p := ds.nextId
  let Tσ := match (ds.symMap.lookupTimed σ).ret with | some t => t | none => .nil
  have hTσ_valid : Tσ.Valid := by
    have hlk := (AugAVLTree.lookupTimed_spec hr.symValid σ).1
    cases h : (ds.symMap.lookupTimed σ).ret with
    | none => simpa [Tσ, h] using AugAVLTree.valid_nil
    | some t =>
      have ht := (hlk t).mp h
      simpa [Tσ, h] using (hr.bucketsValid σ t ht).1
  have hTσ_size : Tσ.cachedSize ≤ cur.length := by
    have hlk := (AugAVLTree.lookupTimed_spec hr.symValid σ).1
    cases h : (ds.symMap.lookupTimed σ).ret with
    | none => simp [Tσ, h]
    | some t =>
      have ht := (hlk t).mp h
      rw [show Tσ = t by simp [Tσ, h], hr.bucketSize_eq_count ht]
      exact List.count_le_length
  have hord_list : (ds.orderTree.insertTimed p σ).ret.toList = ds.orderTree.toList ++ [(p, σ)] :=
    AugAVLTree.toList_insertTimed_of_gt hr.orderValid p σ hr.idBound
  have hrep' : Rep (cur ++ [σ])
      ⟨(ds.orderTree.insertTimed p σ).ret,
        (ds.symMap.insertTimed σ (Tσ.insertTimed p ()).ret).ret, p + 1⟩ := {
    orderValid := AugAVLTree.insertTimed_valid hr.orderValid p σ
    symValid := AugAVLTree.insertTimed_valid hr.symValid σ (Tσ.insertTimed p ()).ret
    seqEq := by rw [hord_list, List.map_append, List.map_singleton, hr.seqEq]
    idBound := fun q hq => by
      rw [hord_list, List.mem_append, List.mem_singleton] at hq
      rcases hq with hq | rfl
      · exact Nat.lt_succ_of_lt (hr.idBound q hq)
      · exact Nat.lt_succ_self p
    bucketsValid := fun τ T hmem => by
      rw [AugAVLTree.mem_toList_insertTimed hr.symValid σ (Tσ.insertTimed p ()).ret τ T] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨_, hm⟩
      · refine ⟨AugAVLTree.insertTimed_valid hTσ_valid p (), ?_⟩
        have hv' := AugAVLTree.insertTimed_valid hTσ_valid p ()
        rw [← hv'.2.length_toList]
        have hmem_p : (p, ()) ∈ (Tσ.insertTimed p ()).ret.toList :=
          (AugAVLTree.mem_toList_insertTimed hTσ_valid p () p ()).mpr (Or.inl ⟨rfl, rfl⟩)
        exact List.length_pos_of_mem hmem_p
      · exact hr.bucketsValid τ T hm
    bucketsMatch := fun q τ => by
      rw [hord_list, List.mem_append, List.mem_singleton, Prod.mk.injEq]
      have hlk1 := (AugAVLTree.lookupTimed_spec hr.symValid σ).1
      constructor
      · rintro (hq | ⟨rfl, rfl⟩)
        · by_cases hτσ : τ = σ
          · subst hτσ
            refine ⟨(Tσ.insertTimed p ()).ret,
              (AugAVLTree.mem_toList_insertTimed hr.symValid τ _ τ _).mpr (Or.inl ⟨rfl, rfl⟩), ?_⟩
            rw [AugAVLTree.mem_toList_insertTimed hTσ_valid p () q ()]
            have hqp : q ≠ p := ne_of_lt (hr.idBound (q, τ) hq)
            right
            refine ⟨hqp, ?_⟩
            obtain ⟨T', hT', hq'⟩ := (hr.bucketsMatch q τ).mp hq
            have hlks : (ds.symMap.lookupTimed τ).ret = some T' := (hlk1 T').mpr hT'
            simpa [Tσ, hlks] using hq'
          · obtain ⟨T', hT', hq'⟩ := (hr.bucketsMatch q τ).mp hq
            exact ⟨T', (AugAVLTree.mem_toList_insertTimed hr.symValid σ _ τ T').mpr
              (Or.inr ⟨hτσ, hT'⟩), hq'⟩
        · refine ⟨(Tσ.insertTimed p ()).ret,
            (AugAVLTree.mem_toList_insertTimed hr.symValid τ _ τ _).mpr (Or.inl ⟨rfl, rfl⟩), ?_⟩
          exact (AugAVLTree.mem_toList_insertTimed hTσ_valid p () p ()).mpr (Or.inl ⟨rfl, rfl⟩)
      · rintro ⟨T', hT', hq'⟩
        rw [AugAVLTree.mem_toList_insertTimed hr.symValid σ (Tσ.insertTimed p ()).ret τ T'] at hT'
        rcases hT' with ⟨rfl, rfl⟩ | ⟨_, hT'⟩
        · rw [AugAVLTree.mem_toList_insertTimed hTσ_valid p () q ()] at hq'
          rcases hq' with ⟨rfl, _⟩ | ⟨_, hq'⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · left
            cases h : (ds.symMap.lookupTimed τ).ret with
            | none => simp [Tσ, h] at hq'
            | some t =>
              have ht := (hlk1 t).mp h
              exact (hr.bucketsMatch q τ).mpr ⟨t, ht, by simpa [Tσ, h] using hq'⟩
        · exact Or.inl ((hr.bucketsMatch q τ).mpr ⟨T', hT', hq'⟩)
  }
  have h1 := AugAVLTree.insertTimed_time_le hr.orderValid p σ
  have h2 := (AugAVLTree.lookupTimed_spec hr.symValid σ).2.2
  have h3 := AugAVLTree.insertTimed_time_le hTσ_valid p ()
  have h4 := AugAVLTree.insertTimed_time_le hr.symValid σ (Tσ.insertTimed p ()).ret
  have hh1 : ds.orderTree.cachedHeight ≤ 2 * Nat.log 2 (cur.length + 1) := by
    simpa [hr.orderSize_eq] using hr.orderValid.cachedHeight_le_two_mul_log
  have hh2 : ds.symMap.cachedHeight ≤ 2 * Nat.log 2 (cur.length + 1) :=
    hr.symValid.cachedHeight_le_two_mul_log.trans
      (Nat.mul_le_mul_left 2 (Nat.log_mono_right (Nat.add_le_add_right hr.symSize_le 1)))
  have hh3 : Tσ.cachedHeight ≤ 2 * Nat.log 2 (cur.length + 1) :=
    hTσ_valid.cachedHeight_le_two_mul_log.trans
      (Nat.mul_le_mul_left 2 (Nat.log_mono_right (Nat.add_le_add_right hTσ_size 1)))
  refine ⟨hrep', ?_⟩
  change (ds.orderTree.insertTimed p σ).time + (ds.symMap.lookupTimed σ).time +
    (Tσ.insertTimed p ()).time + (ds.symMap.insertTimed σ (Tσ.insertTimed p ()).ret).time ≤ _
  omega

/-- Initialize `OccIndex` from a sequence `x` (`Init(x)` in `lem:occ-ds`, `main.tex:388`). -/
def initTimed (x : List α) : TimeM ℕ (OccIndex α) :=
  go x empty
where
  /-- Iteratively push symbols into `ds`. -/
  go : List α → OccIndex α → TimeM ℕ (OccIndex α)
    | [], ds => ⟨ds, 1⟩
    | a :: xs, ds =>
      let s := pushBackTimed ds a
      let r := go xs s.ret
      ⟨r.ret, s.time + r.time⟩

private theorem initTimed_go_spec (p xs : List α) (ds : OccIndex α) (hr : Rep p ds) :
    Rep (p ++ xs) (initTimed.go xs ds).ret ∧
    (initTimed.go xs ds).time ≤
      xs.length * (8 * Nat.log 2 (p.length + xs.length + 1) + 4) + 1 := by
  induction xs generalizing p ds with
  | nil => simp [initTimed.go, hr]
  | cons a xs ih =>
    obtain ⟨hr1, ht1⟩ := pushBackTimed_spec hr a
    obtain ⟨hr2, ht2⟩ := ih (p ++ [a]) (pushBackTimed ds a).ret hr1
    have happ : p ++ a :: xs = (p ++ [a]) ++ xs := by simp
    refine ⟨happ ▸ hr2, ?_⟩
    change (pushBackTimed ds a).time + (initTimed.go xs (pushBackTimed ds a).ret).time ≤ _
    have hlog1 : Nat.log 2 (p.length + 1) ≤ Nat.log 2 (p.length + (xs.length + 1) + 1) :=
      Nat.log_mono_right (by omega)
    have hlen1 : (p ++ [a]).length + xs.length + 1 = p.length + (xs.length + 1) + 1 := by
      simp; omega
    rw [hlen1] at ht2
    simp only [List.length_cons]
    have hmul : (xs.length + 1) * (8 * Nat.log 2 (p.length + (xs.length + 1) + 1) + 4) =
        (8 * Nat.log 2 (p.length + (xs.length + 1) + 1) + 4) +
          xs.length * (8 * Nat.log 2 (p.length + (xs.length + 1) + 1) + 4) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    omega

/-- **Lemma `lem:occ-ds` (`Init`)**: `initTimed x` builds a valid `OccIndex` representing `x`
in `O(|x| log(|x| + 1))` counted tree operations. -/
theorem initTimed_spec (x : List α) :
    Rep x (initTimed x).ret ∧
    (initTimed x).time ≤ x.length * (8 * Nat.log 2 (x.length + 1) + 4) + 1 := by
  unfold initTimed
  simpa using initTimed_go_spec [] x empty rep_empty

/-- Helper computing current indices via `rankTimed` for a list of original ids. -/
private def ranksOfIdsTimed (ord : AugAVLTree ℕ α) : List (ℕ × Unit) → TimeM ℕ (List ℕ)
  | [] => ⟨[], 0⟩
  | (p, ()) :: rest =>
    let rk := ord.rankTimed p
    let tl := ranksOfIdsTimed ord rest
    ⟨rk.ret :: tl.ret, rk.time + tl.time⟩

omit [LinearOrder α] in
private theorem ranksOfIdsTimed_spec {ord : AugAVLTree ℕ α} (hv : ord.Valid)
    (ps : List (ℕ × Unit)) :
    (ranksOfIdsTimed ord ps).ret =
      ps.map (fun q => (ord.toList.filter fun e => decide (e.1 < q.1)).length) ∧
    (ranksOfIdsTimed ord ps).time ≤ ps.length * (ord.cachedHeight + 1) := by
  induction ps with
  | nil => simp [ranksOfIdsTimed]
  | cons q rest ih =>
    rcases q with ⟨p, ⟨⟩⟩
    obtain ⟨hret_r, ht_r⟩ := AugAVLTree.rankTimed_spec hv p
    obtain ⟨hret_tl, ht_tl⟩ := ih
    refine ⟨?_, ?_⟩
    · simp [ranksOfIdsTimed, hret_r, hret_tl]
    · simp only [ranksOfIdsTimed, List.length_cons]
      have : (rest.length + 1) * (ord.cachedHeight + 1) =
          (ord.cachedHeight + 1) + rest.length * (ord.cachedHeight + 1) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      omega

/-- Return all current `0`-based indices where symbol `σ` occurs (`Occ(σ)` in `lem:occ-ds`,
`main.tex:389`). -/
def occTimed (ds : OccIndex α) (σ : α) : TimeM ℕ (List ℕ) :=
  let lk := ds.symMap.lookupTimed σ
  match lk.ret with
  | none => ⟨[], lk.time⟩
  | some Tσ =>
    let ps := Tσ.toListTimed
    let idxs := ranksOfIdsTimed ds.orderTree ps.ret
    ⟨idxs.ret, lk.time + ps.time + idxs.time⟩

omit [LinearOrder α] in
private theorem rank_eq_idxOf_of_sorted {xs : List (ℕ × α)}
    (hpw : (xs.map Prod.fst).Pairwise (· < ·)) {i : ℕ} (hi : i < xs.length) :
    (xs.filter fun e => decide (e.1 < xs[i].1)).length = i := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    rw [List.map_cons, List.pairwise_cons] at hpw
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.filter_cons, lt_irrefl, decide_false,
        Bool.false_eq_true, ↓reduceIte]
      have hnil : rest.filter (fun e => decide (e.1 < a.1)) = [] :=
        List.filter_eq_nil_iff.mpr fun e he => by
          have hlt := hpw.1 e.1 (List.mem_map.mpr ⟨e, he, rfl⟩)
          simp [not_lt.mpr (le_of_lt hlt)]
      rw [hnil, List.length_nil]
    | succ j =>
      have hj : j < rest.length := by simpa using hi
      have ha_lt : a.1 < rest[j].1 :=
        hpw.1 rest[j].1 (List.mem_map.mpr ⟨rest[j], List.getElem_mem hj, rfl⟩)
      simp only [List.getElem_cons_succ, List.filter_cons, decide_eq_true ha_lt, ↓reduceIte,
        List.length_cons, ih hpw.2 hj]

/-- **Lemma `lem:occ-ds` (`Occ`)**: `occTimed ds σ` returns the exact strictly increasing list
of current indices `{i < |cur| | cur[i] = σ}` in `O((#_σ(cur) + 1) * (log₂(|cur| + 1) + 1))`
counted tree operations. -/
theorem occTimed_spec {cur : List α} {ds : OccIndex α} (hr : Rep cur ds) (σ : α) :
    (occTimed ds σ).ret = (List.range cur.length).filter (fun i => decide (cur[i]? = some σ)) ∧
    (occTimed ds σ).time ≤ (cur.count σ + 1) * (2 * Nat.log 2 (cur.length + 1) + 5) := by
  have hlk := AugAVLTree.lookupTimed_spec hr.symValid σ
  have hh_sym : ds.symMap.cachedHeight ≤ 2 * Nat.log 2 (cur.length + 1) :=
    hr.symValid.cachedHeight_le_two_mul_log.trans
      (Nat.mul_le_mul_left 2 (Nat.log_mono_right (Nat.add_le_add_right hr.symSize_le 1)))
  have hh_ord : ds.orderTree.cachedHeight ≤ 2 * Nat.log 2 (cur.length + 1) := by
    simpa [hr.orderSize_eq] using hr.orderValid.cachedHeight_le_two_mul_log
  dsimp only [occTimed]
  cases h : (ds.symMap.lookupTimed σ).ret with
  | none =>
    have hnotmem : σ ∉ ds.symMap.toList.map Prod.fst := hlk.2.1.mp h
    have hcnt0 : cur.count σ = 0 := by
      rw [List.count_eq_zero, ← hr.seqEq]
      intro hm
      obtain ⟨⟨p, _⟩, hp, rfl⟩ := List.mem_map.mp hm
      obtain ⟨Tσ, hTσ, _⟩ := (hr.bucketsMatch p _).mp hp
      exact hnotmem (List.mem_map.mpr ⟨(_, Tσ), hTσ, rfl⟩)
    refine ⟨?_, ?_⟩
    · symm
      refine List.filter_eq_nil_iff.mpr fun i hi => ?_
      have hi' : i < cur.length := List.mem_range.mp hi
      rw [List.getElem?_eq_getElem hi']
      have hne : cur[i] ≠ σ := fun heq =>
        (List.count_eq_zero.mp hcnt0) (heq ▸ List.getElem_mem hi')
      simp [hne]
    · have ht := hlk.2.2
      simp only [hcnt0, Nat.zero_add, Nat.one_mul]
      omega
  | some Tσ =>
    have hmemT : (σ, Tσ) ∈ ds.symMap.toList := (hlk.1 Tσ).mp h
    have hvT := (hr.bucketsValid σ Tσ hmemT).1
    have hszT : Tσ.cachedSize = cur.count σ := hr.bucketSize_eq_count hmemT
    obtain ⟨hps_ret, hps_t⟩ := AugAVLTree.toListTimed_spec Tσ hvT.2
    obtain ⟨hrk_ret, hrk_t⟩ := ranksOfIdsTimed_spec hr.orderValid (Tσ.toListTimed).ret
    have hpw_ord : (ds.orderTree.toList.map Prod.fst).Pairwise (· < ·) :=
      AugAVLTree.pairwise_lt_map_fst_toList hr.orderValid.1.ordered
    have hpw_T : (Tσ.toList.map Prod.fst).Pairwise (· < ·) :=
      AugAVLTree.pairwise_lt_map_fst_toList hvT.1.ordered
    have hnd_sym : (ds.symMap.toList.map Prod.fst).Nodup :=
      (AugAVLTree.pairwise_lt_map_fst_toList hr.symValid.1.ordered).imp fun h => ne_of_lt h
    have hlen_ord : ds.orderTree.toList.length = cur.length := by
      rw [← hr.seqEq, List.length_map]
    have hret_eq : (ranksOfIdsTimed ds.orderTree (Tσ.toListTimed).ret).ret =
        (List.range cur.length).filter (fun i => decide (cur[i]? = some σ)) := by
      rw [hrk_ret, hps_ret]
      set lhs := Tσ.toList.map
        (fun q => (ds.orderTree.toList.filter fun e => decide (e.1 < q.1)).length)
      set rhs := (List.range cur.length).filter (fun i => decide (cur[i]? = some σ))
      have hmem_iff : ∀ i : ℕ, i ∈ lhs ↔ i ∈ rhs := by
        intro i
        constructor
        · intro hi
          obtain ⟨⟨p, ⟨⟩⟩, hpT, rfl⟩ := List.mem_map.mp hi
          have hp_ord : (p, σ) ∈ ds.orderTree.toList :=
            (hr.bucketsMatch p σ).mpr ⟨Tσ, hmemT, hpT⟩
          obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hp_ord
          have hrk_eq : (ds.orderTree.toList.filter fun e => decide (e.1 < p)).length = j := by
            have := rank_eq_idxOf_of_sorted hpw_ord hj
            simpa [hj_eq] using this
          rw [hrk_eq]
          refine List.mem_filter.mpr ⟨List.mem_range.mpr (hlen_ord ▸ hj), ?_⟩
          have hcur_j : cur[j]? = some σ := by
            rw [← hr.seqEq, List.getElem?_map, List.getElem?_eq_getElem hj, hj_eq]; rfl
          simpa using hcur_j
        · intro hi
          obtain ⟨hi_rng, hi_eq⟩ := List.mem_filter.mp hi
          have hi_lt : i < ds.orderTree.toList.length := hlen_ord.symm ▸ List.mem_range.mp hi_rng
          have hcur_i : cur[i]? = some σ := by simpa using hi_eq
          have hsnd : ds.orderTree.toList[i].2 = σ := by
            rw [← hr.seqEq, List.getElem?_map, List.getElem?_eq_getElem hi_lt] at hcur_i
            exact Option.some.inj hcur_i
          have hp_ord : (ds.orderTree.toList[i].1, σ) ∈ ds.orderTree.toList := by
            have hmem_i : ds.orderTree.toList[i] ∈ ds.orderTree.toList := List.getElem_mem hi_lt
            rwa [← hsnd]
          obtain ⟨T', hT', hpT'⟩ := (hr.bucketsMatch ds.orderTree.toList[i].1 σ).mp hp_ord
          have hTeq : T' = Tσ := eq_snd_of_nodup_map_fst hnd_sym hT' hmemT
          subst hTeq
          exact List.mem_map.mpr ⟨(ds.orderTree.toList[i].1, ()), hpT',
            rank_eq_idxOf_of_sorted hpw_ord hi_lt⟩
      have hlhs_pw : lhs.Pairwise (· < ·) := by
        rw [List.pairwise_map]
        rw [List.pairwise_map] at hpw_T
        refine hpw_T.imp_of_mem fun {q₁ q₂} hq₁ hq₂ hlt => ?_
        have hp₁ : (q₁.1, σ) ∈ ds.orderTree.toList :=
          (hr.bucketsMatch q₁.1 σ).mpr ⟨Tσ, hmemT, by rcases q₁ with ⟨p₁, ⟨⟩⟩; exact hq₁⟩
        have hp₂ : (q₂.1, σ) ∈ ds.orderTree.toList :=
          (hr.bucketsMatch q₂.1 σ).mpr ⟨Tσ, hmemT, by rcases q₂ with ⟨p₂, ⟨⟩⟩; exact hq₂⟩
        obtain ⟨j₁, hj₁, hjeq₁⟩ := List.mem_iff_getElem.mp hp₁
        obtain ⟨j₂, hj₂, hjeq₂⟩ := List.mem_iff_getElem.mp hp₂
        have hr₁ := rank_eq_idxOf_of_sorted hpw_ord hj₁
        have hr₂ := rank_eq_idxOf_of_sorted hpw_ord hj₂
        rw [hjeq₁] at hr₁; rw [hjeq₂] at hr₂
        rw [hr₁, hr₂]
        by_contra hge
        rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hgt
        · have hqeq : q₁.1 = q₂.1 := (Prod.mk.inj (hjeq₁.symm.trans hjeq₂)).1
          exact lt_irrefl _ (hqeq ▸ hlt)
        · have hord_lt := List.pairwise_iff_getElem.mp hpw_ord j₂ j₁ (by simpa using hj₂)
            (by simpa using hj₁) hgt
          simp only [List.getElem_map, hjeq₁, hjeq₂] at hord_lt
          exact lt_asymm hlt hord_lt
      have hrhs_pw : rhs.Pairwise (· < ·) :=
        List.pairwise_lt_range.filter _
      have eq_of_pw : ∀ l₁ l₂ : List ℕ, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
          (∀ a, a ∈ l₁ ↔ a ∈ l₂) → l₁ = l₂ := by
        intro l₁
        induction l₁ with
        | nil =>
          intro l₂ _ _ hmem
          cases l₂ with
          | nil => rfl
          | cons b _ => exact absurd ((hmem b).mpr List.mem_cons_self) (by simp)
        | cons a t₁ ih =>
          intro l₂ h₁ h₂ hmem
          cases l₂ with
          | nil => exact absurd ((hmem a).mp List.mem_cons_self) (by simp)
          | cons b t₂ =>
            rw [List.pairwise_cons] at h₁ h₂
            have hab : a = b := by
              rcases lt_trichotomy a b with hlt | rfl | hgt
              · rcases List.mem_cons.mp ((hmem a).mp List.mem_cons_self) with rfl | ha2
                · exact absurd hlt (lt_irrefl _)
                · exact absurd (lt_trans hlt (h₂.1 a ha2)) (lt_irrefl _)
              · rfl
              · rcases List.mem_cons.mp ((hmem b).mpr List.mem_cons_self) with rfl | hb1
                · exact absurd hgt (lt_irrefl _)
                · exact absurd (lt_trans hgt (h₁.1 b hb1)) (lt_irrefl _)
            subst hab
            congr 1
            refine ih t₂ h₁.2 h₂.2 fun c => ?_
            constructor
            · intro hc
              rcases List.mem_cons.mp ((hmem c).mp (List.mem_cons_of_mem a hc)) with rfl | hc2
              · exact absurd (h₁.1 c hc) (lt_irrefl _)
              · exact hc2
            · intro hc
              rcases List.mem_cons.mp ((hmem c).mpr (List.mem_cons_of_mem a hc)) with rfl | hc1
              · exact absurd (h₂.1 c hc) (lt_irrefl _)
              · exact hc1
      exact eq_of_pw lhs rhs hlhs_pw hrhs_pw hmem_iff
    refine ⟨hret_eq, ?_⟩
    dsimp only
    have ht_lk := hlk.2.2
    have hps_len : (Tσ.toListTimed).ret.length = cur.count σ := by
      rw [hps_ret, hvT.2.length_toList, hszT]
    rw [hps_len] at hrk_t
    rw [hszT] at hps_t
    have hmul : (cur.count σ + 1) * (2 * Nat.log 2 (cur.length + 1) + 5) =
        cur.count σ * (2 * Nat.log 2 (cur.length + 1) + 5) +
          (2 * Nat.log 2 (cur.length + 1) + 5) := by
      rw [Nat.add_mul, Nat.one_mul]
    have hmul2 : cur.count σ * (ds.orderTree.cachedHeight + 1) + 3 * cur.count σ ≤
        cur.count σ * (2 * Nat.log 2 (cur.length + 1) + 5) := by
      have : cur.count σ * (ds.orderTree.cachedHeight + 1) + 3 * cur.count σ =
          cur.count σ * (ds.orderTree.cachedHeight + 4) := by
        rw [Nat.mul_add, Nat.mul_add]; omega
      rw [this]
      exact Nat.mul_le_mul_left _ (by omega)
    omega

/-- Delete the `i`-th surviving element of the sequence (`Delete(i)` in `lem:occ-ds`,
`main.tex:390`). -/
def deleteTimed (ds : OccIndex α) (i : ℕ) : TimeM ℕ (OccIndex α) :=
  let sel := ds.orderTree.selectTimed i
  match sel.ret with
  | none => ⟨ds, sel.time⟩
  | some (p, σ) =>
    let erOrd := ds.orderTree.eraseTimed p
    let lk := ds.symMap.lookupTimed σ
    match lk.ret with
    | none => ⟨⟨erOrd.ret, ds.symMap, ds.nextId⟩, sel.time + erOrd.time + lk.time⟩
    | some Tσ =>
      let erB := Tσ.eraseTimed p
      let updSym :=
        if erB.ret.cachedSize = 0 then ds.symMap.eraseTimed σ
        else ds.symMap.insertTimed σ erB.ret
      ⟨⟨erOrd.ret, updSym.ret, ds.nextId⟩,
        sel.time + erOrd.time + lk.time + erB.time + updSym.time⟩

omit [LinearOrder α] in
private theorem filter_ne_fst_of_sorted {xs : List (ℕ × α)}
    (hpw : (xs.map Prod.fst).Pairwise (· < ·)) {i : ℕ} (hi : i < xs.length) :
    xs.filter (fun e => decide (e.1 ≠ xs[i].1)) = xs.eraseIdx i := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    rw [List.map_cons, List.pairwise_cons] at hpw
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.filter_cons, ne_eq, not_true_eq_false,
        decide_false, Bool.false_eq_true, ↓reduceIte, List.eraseIdx_zero]
      exact List.filter_eq_self.mpr fun e he =>
        decide_eq_true (ne_of_gt (hpw.1 e.1 (List.mem_map.mpr ⟨e, he, rfl⟩)))
    | succ j =>
      have hj : j < rest.length := by simpa using hi
      have hne : a.1 ≠ rest[j].1 :=
        ne_of_lt (hpw.1 rest[j].1 (List.mem_map.mpr ⟨rest[j], List.getElem_mem hj, rfl⟩))
      simp only [List.getElem_cons_succ, List.filter_cons, decide_eq_true hne, ↓reduceIte,
        List.eraseIdx_cons_succ, ih hpw.2 hj]

/-- **Lemma `lem:occ-ds` (`Delete`)**: `deleteTimed ds i` deletes the `i`-th element of `cur`
in `O(log₂(|cur| + 1) + 1)` counted tree operations. -/
theorem deleteTimed_spec {cur : List α} {ds : OccIndex α} (hr : Rep cur ds) (i : ℕ) :
    Rep (cur.eraseIdx i) (deleteTimed ds i).ret ∧
    (deleteTimed ds i).time ≤ 16 * Nat.log 2 (cur.length + 1) + 10 := by
  have hsel := AugAVLTree.selectTimed_spec hr.orderValid.2 hr.orderValid.1.heightConsistent i
  have hh_ord : ds.orderTree.cachedHeight ≤ 2 * Nat.log 2 (cur.length + 1) := by
    simpa [hr.orderSize_eq] using hr.orderValid.cachedHeight_le_two_mul_log
  have hh_sym : ds.symMap.cachedHeight ≤ 2 * Nat.log 2 (cur.length + 1) :=
    hr.symValid.cachedHeight_le_two_mul_log.trans
      (Nat.mul_le_mul_left 2 (Nat.log_mono_right (Nat.add_le_add_right hr.symSize_le 1)))
  have hlen_ord : ds.orderTree.toList.length = cur.length := by
    rw [← hr.seqEq, List.length_map]
  dsimp only [deleteTimed]
  cases h : (ds.orderTree.selectTimed i).ret with
  | none =>
    have hge : cur.length ≤ i := by
      have hnone : ds.orderTree.toList[i]? = none := hsel.1.symm.trans h
      rw [List.getElem?_eq_none_iff, hlen_ord] at hnone
      exact hnone
    rw [List.eraseIdx_of_length_le hge]
    dsimp only
    exact ⟨hr, by have := hsel.2; omega⟩
  | some pair =>
    rcases pair with ⟨p, σ⟩
    dsimp only
    have hi_lt : i < ds.orderTree.toList.length := by
      by_contra hge
      have hnone : ds.orderTree.toList[i]? = none :=
        List.getElem?_eq_none (Nat.le_of_not_lt hge)
      rw [hnone] at hsel
      rw [h] at hsel
      cases hsel.1
    have hget_i : ds.orderTree.toList[i] = (p, σ) := by
      have hsome := hsel.1.symm.trans h
      rw [List.getElem?_eq_getElem hi_lt, Option.some.injEq] at hsome
      exact hsome
    have hmem_p : (p, σ) ∈ ds.orderTree.toList := hget_i ▸ List.getElem_mem hi_lt
    have hlk := AugAVLTree.lookupTimed_spec hr.symValid σ
    obtain ⟨Tσ, hTσ_mem, _⟩ := (hr.bucketsMatch p σ).mp hmem_p
    have hlk_some : (ds.symMap.lookupTimed σ).ret = some Tσ := (hlk.1 Tσ).mpr hTσ_mem
    rw [hlk_some]
    dsimp only
    have hvT := (hr.bucketsValid σ Tσ hTσ_mem).1
    have hszT : Tσ.cachedSize ≤ cur.length :=
      (hr.bucketSize_eq_count hTσ_mem).symm ▸ List.count_le_length
    have hh_T : Tσ.cachedHeight ≤ 2 * Nat.log 2 (cur.length + 1) :=
      hvT.cachedHeight_le_two_mul_log.trans
        (Nat.mul_le_mul_left 2 (Nat.log_mono_right (Nat.add_le_add_right hszT 1)))
    have herOrd_list : (ds.orderTree.eraseTimed p).ret.toList = ds.orderTree.toList.eraseIdx i := by
      rw [AugAVLTree.toList_eraseTimed hr.orderValid p]
      have hpw := AugAVLTree.pairwise_lt_map_fst_toList hr.orderValid.1.ordered
      have hfilt := filter_ne_fst_of_sorted hpw hi_lt
      simpa [hget_i] using hfilt
    have herOrd_filt : (ds.orderTree.eraseTimed p).ret.toList =
        ds.orderTree.toList.filter (fun e => decide (e.1 ≠ p)) :=
      AugAVLTree.toList_eraseTimed hr.orderValid p
    have herB_valid : (Tσ.eraseTimed p).ret.Valid := AugAVLTree.eraseTimed_valid hvT p
    have herB_list : (Tσ.eraseTimed p).ret.toList =
        Tσ.toList.filter (fun e => decide (e.1 ≠ p)) :=
      AugAVLTree.toList_eraseTimed hvT p
    have hnd_sym : (ds.symMap.toList.map Prod.fst).Nodup :=
      (AugAVLTree.pairwise_lt_map_fst_toList hr.symValid.1.ordered).imp fun h => ne_of_lt h
    have hnd_ord : (ds.orderTree.toList.map Prod.fst).Nodup :=
      (AugAVLTree.pairwise_lt_map_fst_toList hr.orderValid.1.ordered).imp fun h => ne_of_lt h
    have hseq : (ds.orderTree.eraseTimed p).ret.toList.map Prod.snd = cur.eraseIdx i := by
      have hmap_er : ∀ (xs : List (ℕ × α)) (j : ℕ),
          (xs.eraseIdx j).map Prod.snd = (xs.map Prod.snd).eraseIdx j := by
        intro xs
        induction xs with
        | nil => intro j; simp
        | cons a rest ih =>
          intro j
          cases j with
          | zero => simp
          | succ k => simp [ih k]
      rw [herOrd_list, ← hr.seqEq, hmap_er]
    have hid : ∀ q ∈ (ds.orderTree.eraseTimed p).ret.toList, q.1 < ds.nextId := fun q hq => by
      rw [herOrd_filt, List.mem_filter] at hq
      exact hr.idBound q hq.1
    have ht_ord := AugAVLTree.eraseTimed_time_le hr.orderValid p
    have ht_lk := hlk.2.2
    have ht_B := AugAVLTree.eraseTimed_time_le hvT p
    split_ifs with hzero
    · have herB_nil : (Tσ.eraseTimed p).ret.toList = [] :=
        List.eq_nil_of_length_eq_zero (herB_valid.2.length_toList.trans hzero)
      have hrep' : Rep (cur.eraseIdx i)
          ⟨(ds.orderTree.eraseTimed p).ret, (ds.symMap.eraseTimed σ).ret, ds.nextId⟩ := {
        orderValid := AugAVLTree.eraseTimed_valid hr.orderValid p
        symValid := AugAVLTree.eraseTimed_valid hr.symValid σ
        seqEq := hseq
        idBound := hid
        bucketsValid := fun τ T hmem => by
          rw [AugAVLTree.toList_eraseTimed hr.symValid σ, List.mem_filter] at hmem
          exact hr.bucketsValid τ T hmem.1
        bucketsMatch := fun q τ => by
          rw [herOrd_filt, List.mem_filter, decide_eq_true_eq]
          constructor
          · rintro ⟨hq_ord, hqp⟩
            obtain ⟨T', hT', hqT'⟩ := (hr.bucketsMatch q τ).mp hq_ord
            have hτσ : τ ≠ σ := by
              rintro rfl
              have hTeq : T' = Tσ := eq_snd_of_nodup_map_fst hnd_sym hT' hTσ_mem
              rw [hTeq] at hqT'
              have hm : (q, ()) ∈ (Tσ.eraseTimed p).ret.toList := by
                rw [herB_list, List.mem_filter]
                exact ⟨hqT', decide_eq_true hqp⟩
              rw [herB_nil] at hm
              cases hm
            refine ⟨T', ?_, hqT'⟩
            rw [AugAVLTree.toList_eraseTimed hr.symValid σ, List.mem_filter]
            exact ⟨hT', decide_eq_true hτσ⟩
          · rintro ⟨T', hT', hqT'⟩
            rw [AugAVLTree.toList_eraseTimed hr.symValid σ, List.mem_filter,
              decide_eq_true_eq] at hT'
            have hq_ord := (hr.bucketsMatch q τ).mpr ⟨T', hT'.1, hqT'⟩
            have hqp : q ≠ p := by
              rintro rfl
              exact hT'.2 (eq_snd_of_nodup_map_fst hnd_ord hq_ord hmem_p)
            exact ⟨hq_ord, hqp⟩
      }
      have ht_sym := AugAVLTree.eraseTimed_time_le hr.symValid σ
      exact ⟨hrep', by have := hsel.2; omega⟩
    · have hposB : 0 < (Tσ.eraseTimed p).ret.cachedSize := Nat.pos_of_ne_zero hzero
      have hrep' : Rep (cur.eraseIdx i)
          ⟨(ds.orderTree.eraseTimed p).ret,
            (ds.symMap.insertTimed σ (Tσ.eraseTimed p).ret).ret, ds.nextId⟩ := {
        orderValid := AugAVLTree.eraseTimed_valid hr.orderValid p
        symValid := AugAVLTree.insertTimed_valid hr.symValid σ (Tσ.eraseTimed p).ret
        seqEq := hseq
        idBound := hid
        bucketsValid := fun τ T hmem => by
          rw [AugAVLTree.mem_toList_insertTimed hr.symValid σ _ τ T] at hmem
          rcases hmem with ⟨rfl, rfl⟩ | ⟨_, hm⟩
          · exact ⟨herB_valid, hposB⟩
          · exact hr.bucketsValid τ T hm
        bucketsMatch := fun q τ => by
          rw [herOrd_filt, List.mem_filter, decide_eq_true_eq]
          constructor
          · rintro ⟨hq_ord, hqp⟩
            obtain ⟨T', hT', hqT'⟩ := (hr.bucketsMatch q τ).mp hq_ord
            by_cases hτσ : τ = σ
            · subst hτσ
              have hTeq : T' = Tσ := eq_snd_of_nodup_map_fst hnd_sym hT' hTσ_mem
              rw [hTeq] at hqT'
              refine ⟨(Tσ.eraseTimed p).ret,
                (AugAVLTree.mem_toList_insertTimed hr.symValid τ _ τ _).mpr (Or.inl ⟨rfl, rfl⟩), ?_⟩
              rw [herB_list, List.mem_filter]
              exact ⟨hqT', decide_eq_true hqp⟩
            · exact ⟨T', (AugAVLTree.mem_toList_insertTimed hr.symValid σ _ τ T').mpr
                (Or.inr ⟨hτσ, hT'⟩), hqT'⟩
          · rintro ⟨T', hT', hqT'⟩
            rw [AugAVLTree.mem_toList_insertTimed hr.symValid σ _ τ T'] at hT'
            rcases hT' with ⟨rfl, rfl⟩ | ⟨hne, hT'⟩
            · rw [herB_list, List.mem_filter, decide_eq_true_eq] at hqT'
              exact ⟨(hr.bucketsMatch q τ).mpr ⟨Tσ, hTσ_mem, hqT'.1⟩, hqT'.2⟩
            · have hq_ord := (hr.bucketsMatch q τ).mpr ⟨T', hT', hqT'⟩
              have hqp : q ≠ p := by
                rintro rfl
                exact hne (eq_snd_of_nodup_map_fst hnd_ord hq_ord hmem_p)
              exact ⟨hq_ord, hqp⟩
      }
      have ht_sym := AugAVLTree.insertTimed_time_le hr.symValid σ (Tσ.eraseTimed p).ret
      exact ⟨hrep', by have := hsel.2; omega⟩

end Operations

end OccIndex

/-! ## `StateTransitionSpec` realization of Lemma `lem:occ-ds` -/

section StateTransition

/-- Operations supported by the dynamic symbol-occurrences data structure (`lem:occ-ds`). -/
inductive OccOp (α : Type) where
  | occ (σ : α)
  | delete (i : ℕ)
  deriving DecidableEq

/-- Return type for each `OccOp`. -/
abbrev OccOp.Result {α : Type} : OccOp α → Type
  | .occ _ => List ℕ
  | .delete _ => Unit

/-- Pure mathematical transition function on `cur : List α` for `lem:occ-ds`. -/
abbrev occStep {α : Type} [DecidableEq α] (cur : List α) : (o : OccOp α) → List α × o.Result
  | .occ σ => (cur, (List.range cur.length).filter fun i => decide (cur[i]? = some σ))
  | .delete i => (cur.eraseIdx i, ())

/-- Representation-independent `StateTransitionSpec` for Lemma `lem:occ-ds`. -/
abbrev occSpec (α : Type) [DecidableEq α] : StateTransitionSpec :=
  StateTransitionSpec.ofFn (State := List α) (Op := OccOp α) (Result := OccOp.Result) occStep

variable {α : Type} [LinearOrder α]

/-- Concrete step execution of `OccOp α` on `OccIndex α`, recording exact tree node visits. -/
@[expose] def occIndexStep (ds : OccIndex α) (o : OccOp α) :
    StepResult (OccIndex α) ℕ ((occSpec α).Result o) :=
  match o with
  | .occ σ =>
    let res := OccIndex.occTimed ds σ
    ⟨ds, res.ret, res.time⟩
  | .delete i =>
    let res := OccIndex.deleteTimed ds i
    ⟨res.ret, (), res.time⟩

/-- Native execution relation for `occSpec α` via `OccIndex α`. -/
abbrev occExec : Execution (occSpec α) (OccIndex α) ℕ :=
  Execution.ofStep occIndexStep

/-- `StateTransitionImpl` realizing `occSpec α` via Appendix A's `OccIndex α`. -/
@[expose] def occImpl : StateTransitionImpl (occSpec α) (occExec (α := α)) :=
  StateTransitionImpl.ofStep (D := occSpec α) OccIndex.Rep occIndexStep fun {cur ds} o hr _ => by
    cases o with
    | occ σ =>
      have hs := OccIndex.occTimed_spec hr σ
      exact ⟨hs.1, hr⟩
    | delete i =>
      have hs := OccIndex.deleteTimed_spec hr i
      exact ⟨rfl, hs.1⟩

/-- Representation-independent `Õ` operation cost budget for Lemma `lem:occ-ds`:
* `Occ(σ)` costs at most `(#_σ(cur) + 1) * (2 log₂(|cur| + 1) + 5)` tree operations (`Õ(#_σ)`);
* `Delete(i)` costs at most `16 log₂(|cur| + 1) + 10` tree operations (`Õ(1)`). -/
@[expose] def occCharge (cur : List α) : OccOp α → ℕ
  | .occ σ => (cur.count σ + 1) * (2 * Nat.log 2 (cur.length + 1) + 5)
  | .delete _ => 16 * Nat.log 2 (cur.length + 1) + 10

/-- **Resource certificate for Lemma `lem:occ-ds`**: `occImpl` satisfies the worst-case
`Õ(#_σ(cur))` / `Õ(1)` tree-operation budget `occCharge`. -/
theorem occBound : Bound (occImpl (α := α)) id occCharge := by
  intro cur ds o a ds' trace hr _ he
  cases o with
  | occ σ =>
    cases he
    exact (OccIndex.occTimed_spec hr σ).2
  | delete i =>
    cases he
    exact (OccIndex.deleteTimed_spec hr i).2

end StateTransition

end Papers.arxiv_2507_22486
