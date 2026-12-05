module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dobler, Martin Nöllenburg, "On
   Minimizing Wiggle in Stacked Area Charts", arXiv:2506.21175,
   https://arxiv.org/abs/2506.21175. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Problems.Partition
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import Papers.arxiv_2506_21175.DecisionProblems
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Section 3.2 Auxiliary Problem: `1-in-2 Partition` and Restricted `Min-Σ|Prefixsum|` NP Membership

Formalizes **1-in-2 Partition** (`main.tex:572-586`), its polynomial-time reduction from
`Cslib.Complexity.Partition`, and binary `NP` membership of `Min-Σ|Prefixsum|` restricted to
instances with exactly one negative or one positive element (`main.tex:512-514`).

## Main definitions

* `Papers.arxiv_2506_21175.OneInTwoPartitionInstance`,
  `Papers.arxiv_2506_21175.encOneInTwoPartition`,
  `Papers.arxiv_2506_21175.OneInTwoPartition`.
* `Papers.arxiv_2506_21175.partitionToOneInTwoPartition`.
* `Papers.arxiv_2506_21175.MinAbsPrefixSumOneNegDecision` and
  `Papers.arxiv_2506_21175.MinAbsPrefixSumOnePosDecision`.

## Main results

* `Papers.arxiv_2506_21175.polyTimeReducible_partition_oneInTwoPartition`,
  `Papers.arxiv_2506_21175.oneInTwoPartition_npHard`.
* `Papers.arxiv_2506_21175.minAbsPrefixSumOneNeg_mem_NP_bin`,
  `Papers.arxiv_2506_21175.minAbsPrefixSumOnePos_mem_NP_bin`.
-/

public section

namespace Papers.arxiv_2506_21175

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### `1-in-2 Partition` and reduction from `Partition` -/

/-- An instance of `1-in-2 Partition`: a list of pairs of positive integers (`main.tex:572-574`). -/
abbrev OneInTwoPartitionInstance := List (ℕ × ℕ)

/-- Binary encoding of `OneInTwoPartitionInstance`. -/
def encOneInTwoPartition : OneInTwoPartitionInstance ↪ List Bool :=
  encList (encPair encNat encNat)

/-- Unfolding equation for `encOneInTwoPartition`. -/
theorem encOneInTwoPartition_apply (X : OneInTwoPartitionInstance) :
    encOneInTwoPartition X = encList (encPair encNat encNat) X := by
  rfl

/-- **`1-in-2 Partition`** (`main.tex:572-574`): pairs of strictly positive integers with no
repeated integer across all pairs, admitting a selection of one element from each pair whose sum
equals the sum of the unselected elements. -/
def OneInTwoPartition : Set OneInTwoPartitionInstance :=
  {X | (∀ p ∈ X, 0 < p.1 ∧ 0 < p.2) ∧
    (X.flatMap fun p => [p.1, p.2]).Nodup ∧
    ∃ c : Fin X.length → Bool,
      (∑ i : Fin X.length, if c i then X[i.val].1 else X[i.val].2) =
      (∑ i : Fin X.length, if c i then X[i.val].2 else X[i.val].1)}

/-- Membership characterization for `OneInTwoPartition`. -/
theorem mem_oneInTwoPartition_iff {X : OneInTwoPartitionInstance} :
    X ∈ OneInTwoPartition ↔
      (∀ p ∈ X, 0 < p.1 ∧ 0 < p.2) ∧
      (X.flatMap fun p => [p.1, p.2]).Nodup ∧
      ∃ c : Fin X.length → Bool,
        (∑ i : Fin X.length, if c i then X[i.val].1 else X[i.val].2) =
        (∑ i : Fin X.length, if c i then X[i.val].2 else X[i.val].1) := by
  rfl

/-- Polynomial-time reduction from `Cslib.Complexity.Partition` to `OneInTwoPartition`
(`main.tex:584-586`, using `b = Y.sum + 1` so pairs `((i+1)b + y_i, (i+1)b)` are strictly
disjoint even when `|Y| = 1`). -/
def partitionToOneInTwoPartition (l : List ℕ) : OneInTwoPartitionInstance :=
  let Y := l.filter fun y => !(y == 0)
  if Y.length == 0 then [(1, 2), (4, 3)]
  else
    let b := Y.sum + 1
    (List.range Y.length).map fun i =>
      let y := Y.getD i 0
      ((i + 1) * b + y, (i + 1) * b)

private lemma npPair {α β γ : Type} {encIn : γ ↪ List Bool}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {f : γ → α} {g : γ → β}
    (hf : ComputableInPolyTime f encIn encA) (hg : ComputableInPolyTime g encIn encB) :
    ComputableInPolyTime (fun x => (f x, g x)) encIn (encPair encA encB) :=
  ComputableInPolyTime.pair (enc := encPair encA encB) hf hg

private lemma npAnd {γ : Type} {encIn : γ ↪ List Bool} {p q : γ → Bool}
    (hp : ComputableInPolyTime p encIn encBool) (hq : ComputableInPolyTime q encIn encBool) :
    ComputableInPolyTime (fun x => p x && q x) encIn encBool :=
  (ComputableInPolyTime.of_finite (encIn := encPair encBool encBool)
    (encOut := encBool) (fun b : Bool × Bool => b.1 && b.2)).comp (npPair hp hq)

private lemma npNot {γ : Type} {encIn : γ ↪ List Bool} {p : γ → Bool}
    (hp : ComputableInPolyTime p encIn encBool) :
    ComputableInPolyTime (fun x => !p x) encIn encBool :=
  (ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBool)
    (fun b : Bool => !b)).comp hp

private lemma npBinBeq {γ : Type} {encIn : γ ↪ List Bool} {f g : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encNat) (hg : ComputableInPolyTime g encIn encNat) :
    ComputableInPolyTime (fun x => f x == g x) encIn encBool := by
  have hle1 := ComputableInPolyTime.binary_le' hf hg
  have hle2 := ComputableInPolyTime.binary_le' hg hf
  have hand := npAnd hle1 hle2
  have hfun : (fun x => decide (f x ≤ g x) && decide (g x ≤ f x)) =
      (fun x => f x == g x) := by
    funext x
    by_cases h : f x = g x
    · simp [h]
    · have hlt : f x < g x ∨ g x < f x := by omega
      rcases hlt with h1 | h1
      · have h2 : ¬ g x ≤ f x := by omega
        simp [h, h2]
      · have h2 : ¬ f x ≤ g x := by omega
        simp [h, h2]
  rwa [hfun] at hand

private lemma computableInPolyTime_partitionToOneInTwoPartition :
    ComputableInPolyTime partitionToOneInTwoPartition (encList encNat) encOneInTwoPartition := by
  have hY : ComputableInPolyTime (fun l : List ℕ => l.filter fun y => !(y == 0))
      (encList encNat) (encList encNat) :=
    ComputableInPolyTime.filterWithInput ComputableInPolyTime.id'
      (npNot (npBinBeq (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.const 0)))
  have hlenY : ComputableInPolyTime (fun l : List ℕ => (l.filter fun y => !(y == 0)).length)
      (encList encNat) encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hY
  have h0 : ComputableInPolyTime (fun l : List ℕ => (l.filter fun y => !(y == 0)).length == 0)
      (encList encNat) encBool :=
    ComputableInPolyTime.unary_beq hlenY (ComputableInPolyTime.const 0)
  have hrange : ComputableInPolyTime
      (fun l : List ℕ => List.range (l.filter fun y => !(y == 0)).length)
      (encList encNat) (encList encUnary) :=
    ComputableInPolyTime.range.comp hlenY
  have hY_p := hY.comp (ComputableInPolyTime.fst (encList encNat) encUnary)
  have hb_p : ComputableInPolyTime
      (fun p : List ℕ × ℕ => (p.1.filter fun y => !(y == 0)).sum + 1)
      (encPair (encList encNat) encUnary) encNat :=
    ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_sum.comp hY_p)
      (ComputableInPolyTime.const 1)
  have hi_u : ComputableInPolyTime (fun p : List ℕ × ℕ => p.2)
      (encPair (encList encNat) encUnary) encUnary :=
    ComputableInPolyTime.snd (encList encNat) encUnary
  have hi_b : ComputableInPolyTime (fun p : List ℕ × ℕ => p.2)
      (encPair (encList encNat) encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp hi_u
  have hy_p : ComputableInPolyTime
      (fun p : List ℕ × ℕ => (p.1.filter fun y => !(y == 0)).getD p.2 0)
      (encPair (encList encNat) encUnary) encNat :=
    ComputableInPolyTime.listGetDWithInput hY_p hi_u 0
  have hbase : ComputableInPolyTime
      (fun p : List ℕ × ℕ => (p.2 + 1) * ((p.1.filter fun y => !(y == 0)).sum + 1))
      (encPair (encList encNat) encUnary) encNat :=
    ComputableInPolyTime.binary_mul'
      (ComputableInPolyTime.binary_add' hi_b (ComputableInPolyTime.const 1)) hb_p
  have hstep : ComputableInPolyTime
      (fun p : List ℕ × ℕ =>
        let Y := p.1.filter fun y => !(y == 0)
        let b := Y.sum + 1
        ((p.2 + 1) * b + Y.getD p.2 0, (p.2 + 1) * b))
      (encPair (encList encNat) encUnary) (encPair encNat encNat) :=
    npPair (ComputableInPolyTime.binary_add' hbase hy_p) hbase
  have hmain : ComputableInPolyTime
      (fun l : List ℕ =>
        let Y := l.filter fun y => !(y == 0)
        let b := Y.sum + 1
        (List.range Y.length).map fun i => ((i + 1) * b + Y.getD i 0, (i + 1) * b))
      (encList encNat) (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.mapWithInput hrange hstep
  have hres := ComputableInPolyTime.ite' h0
    (ComputableInPolyTime.const ([(1, 2), (4, 3)] : List (ℕ × ℕ))) hmain
  exact (ComputableInPolyTime.of_eq fun X => (encOneInTwoPartition_apply X).symm).comp hres

private lemma list_sum_eq_fin_sum_nat (l : List ℕ) :
    l.sum = ∑ i : Fin l.length, l[i.val] := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.sum_cons, ih]
    change a + ∑ i : Fin t.length, t[i.val] = ∑ i : Fin (t.length + 1), (a :: t)[i.val]
    rw [Fin.sum_univ_succ]
    rfl

private lemma partition_iff_exists_mask (l : List ℕ) :
    l ∈ Partition ↔
      ∃ c : Fin l.length → Bool,
        2 * (∑ i : Fin l.length, if c i then l[i.val] else 0) = l.sum := by
  rw [mem_Partition_iff_sublist]
  have hmask : ∀ {u v : List ℕ}, u.Sublist v →
      ∃ c : Fin v.length → Bool,
        (∑ i : Fin v.length, if c i then v[i.val] else 0) = u.sum := by
    intro u v huv
    induction huv with
    | slnil => exact ⟨fun i => i.elim0, by simp⟩
    | cons x _ ih' =>
      obtain ⟨c, hc⟩ := ih'
      refine ⟨Fin.cases false c, ?_⟩
      change ∑ i : Fin (_ + 1), _ = _
      rw [Fin.sum_univ_succ]
      simp only [Fin.cases_zero, Bool.false_eq_true, ↓reduceIte, zero_add]
      rw [← hc]; rfl
    | cons_cons x _ ih' =>
      obtain ⟨c, hc⟩ := ih'
      refine ⟨Fin.cases true c, ?_⟩
      change ∑ i : Fin (_ + 1), _ = _
      rw [Fin.sum_univ_succ]
      simp only [Fin.cases_zero, ↓reduceIte, Fin.val_zero, List.getElem_cons_zero, List.sum_cons]
      rw [← hc]; rfl
  have hsub : ∀ (v : List ℕ) (f : Fin v.length → Bool),
      ∃ u : List ℕ, u.Sublist v ∧ u.sum = ∑ i : Fin v.length, if f i then v[i.val] else 0 := by
    intro v
    induction v with
    | nil => intro _; exact ⟨[], List.Sublist.slnil, by simp⟩
    | cons x xs ihv =>
      intro f
      obtain ⟨u, hu, hsumu⟩ := ihv (fun i => f i.succ)
      change ∃ u : List ℕ, u.Sublist (x :: xs) ∧
        u.sum = ∑ i : Fin (xs.length + 1), if f i then (x :: xs)[i.val] else 0
      rw [Fin.sum_univ_succ]
      cases hf0 : f 0 with
      | false =>
        refine ⟨u, List.Sublist.cons x hu, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte, zero_add, Fin.val_succ,
          List.getElem_cons_succ]
        exact hsumu
      | true =>
        refine ⟨x :: u, List.Sublist.cons_cons x hu, ?_⟩
        simp only [↓reduceIte, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
          List.getElem_cons_succ, List.sum_cons]
        rw [hsumu]
  constructor
  · rintro ⟨s, hs, hsum⟩
    obtain ⟨c, hc⟩ := hmask hs
    exact ⟨c, by omega⟩
  · rintro ⟨c, hc⟩
    obtain ⟨u, hu, hsumu⟩ := hsub l c
    exact ⟨u, hu, by omega⟩

private lemma partition_filter_nonzero_iff (l : List ℕ) :
    (l.filter fun y => !(y == 0)) ∈ Partition ↔ l ∈ Partition := by
  rw [mem_Partition_iff_sublist, mem_Partition_iff_sublist]
  have hsum_filt : ∀ s : List ℕ, (s.filter fun y => !(y == 0)).sum = s.sum := by
    intro s
    induction s with
    | nil => simp
    | cons a t ih =>
      by_cases ha : a = 0
      · subst ha; simp [ih]
      · have hne : (a == 0) = false := beq_eq_false_iff_ne.mpr ha
        simp [hne, ih]
  have hsum_eq := hsum_filt l
  constructor
  · rintro ⟨s, hs, h2⟩
    exact ⟨s, hs.trans (List.filter_sublist), by omega⟩
  · rintro ⟨s, hs, h2⟩
    have hsf := hsum_filt s
    exact ⟨s.filter fun y => !(y == 0), hs.filter _, by omega⟩

private lemma partitionToOneInTwoPartition_mem_iff (l : List ℕ) :
    partitionToOneInTwoPartition l ∈ OneInTwoPartition ↔ l ∈ Partition := by
  rw [← partition_filter_nonzero_iff l]
  set Y := l.filter fun y => !(y == 0)
  have hY_pos : ∀ y ∈ Y, 0 < y := by
    intro y hy
    have := (List.mem_filter.mp hy).2
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at this
    omega
  by_cases hY0 : Y.length = 0
  · have hYnil : Y = [] := List.eq_nil_of_length_eq_zero hY0
    have hb : (Y.length == 0) = true := beq_iff_eq.mpr hY0
    simp only [partitionToOneInTwoPartition, Y, hb, ↓reduceIte, mem_oneInTwoPartition_iff,
      mem_Partition_iff_sublist]
    constructor
    · intro _; exact ⟨[], by simp, by change 0 = Y.sum; simp [hYnil]⟩
    · intro _
      refine ⟨by decide, by decide, fun _ => true, by decide⟩
  · have hb : (Y.length == 0) = false := beq_eq_false_iff_ne.mpr hY0
    have hred : partitionToOneInTwoPartition l =
        (List.range Y.length).map fun i =>
          ((i + 1) * (Y.sum + 1) + Y.getD i 0, (i + 1) * (Y.sum + 1)) := by
      unfold partitionToOneInTwoPartition
      change (if (Y.length == 0) = true then _ else _) = _
      simp only [hb, Bool.false_eq_true, ↓reduceIte]; rfl
    rw [hred, mem_oneInTwoPartition_iff, partition_iff_exists_mask]
    set b := Y.sum + 1
    set X := (List.range Y.length).map fun i => ((i + 1) * b + Y.getD i 0, (i + 1) * b)
    have hXlen : X.length = Y.length := by simp [X]
    have hpos_all : ∀ p ∈ X, 0 < p.1 ∧ 0 < p.2 := by
      intro p hp
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      have hb1 : 1 ≤ b := by omega
      have hmul : 1 ≤ (i + 1) * b := Nat.mul_pos (by omega) hb1
      exact ⟨by omega, hmul⟩
    have hnd : (X.flatMap fun p => [p.1, p.2]).Nodup := by
      have hflat : (X.flatMap fun p => [p.1, p.2]) =
          ((List.range Y.length).flatMap fun i => [(i, true), (i, false)]).map
            fun q => (q.1 + 1) * b + if q.2 then Y.getD q.1 0 else 0 := by
        simp only [X, List.flatMap_map, List.map_flatMap]; rfl
      rw [hflat]
      have hnd_idx : ((List.range Y.length).flatMap fun i => [(i, true), (i, false)]).Nodup := by
        rw [List.nodup_flatMap]
        refine ⟨fun i _ => by simp, ?_⟩
        refine List.nodup_range.pairwise_of_forall_ne fun i _ j _ hij => ?_
        intro q hqi hqj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hqi hqj
        rcases hqi with rfl | rfl <;> rcases hqj with h | h <;> simp_all
      rw [List.nodup_map_iff_inj_on hnd_idx]
      intro q₁ hq₁ q₂ hq₂ heq
      obtain ⟨i₁, hi₁, hq₁'⟩ := List.mem_flatMap.mp hq₁
      obtain ⟨i₂, hi₂, hq₂'⟩ := List.mem_flatMap.mp hq₂
      have hi₁_lt : i₁ < Y.length := List.mem_range.mp hi₁
      have hi₂_lt : i₂ < Y.length := List.mem_range.mp hi₂
      have hq1_fst : q₁.1 = i₁ := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq₁'
        rcases hq₁' with rfl | rfl <;> rfl
      have hq2_fst : q₂.1 = i₂ := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq₂'
        rcases hq₂' with rfl | rfl <;> rfl
      have hy1_pos : 0 < Y.getD q₁.1 0 := by
        rw [hq1_fst, List.getD_eq_getElem _ _ hi₁_lt]; exact hY_pos _ (List.getElem_mem hi₁_lt)
      have hy2_pos : 0 < Y.getD q₂.1 0 := by
        rw [hq2_fst, List.getD_eq_getElem _ _ hi₂_lt]; exact hY_pos _ (List.getElem_mem hi₂_lt)
      have hy1_lt : Y.getD q₁.1 0 < b := by
        rw [hq1_fst, List.getD_eq_getElem _ _ hi₁_lt]
        have := List.le_sum_of_mem (List.getElem_mem hi₁_lt); omega
      have hy2_lt : Y.getD q₂.1 0 < b := by
        rw [hq2_fst, List.getD_eq_getElem _ _ hi₂_lt]
        have := List.le_sum_of_mem (List.getElem_mem hi₂_lt); omega
      have hr1 : (if q₁.2 then Y.getD q₁.1 0 else 0) < b := by split_ifs <;> omega
      have hr2 : (if q₂.2 then Y.getD q₂.1 0 else 0) < b := by split_ifs <;> omega
      have hdiv := congrArg (· / b) heq
      have hmod := congrArg (· % b) heq
      rw [mul_comm (q₁.1 + 1) b, mul_comm (q₂.1 + 1) b,
        Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt hr1, Nat.div_eq_of_lt hr2] at hdiv
      rw [mul_comm (q₁.1 + 1) b, mul_comm (q₂.1 + 1) b,
        Nat.mul_add_mod, Nat.mul_add_mod,
        Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr2] at hmod
      have hfst : q₁.1 = q₂.1 := by omega
      have hsnd : q₁.2 = q₂.2 := by
        rw [hfst] at heq
        rcases Bool.eq_false_or_eq_true q₁.2 with h1 | h1 <;>
          rcases Bool.eq_false_or_eq_true q₂.2 with h2 | h2
        · rw [h1, h2]
        · rw [h1, h2] at heq; simp only [Bool.false_eq_true, ↓reduceIte] at heq; omega
        · rw [h1, h2] at heq; simp only [Bool.false_eq_true, ↓reduceIte] at heq; omega
        · rw [h1, h2]
      exact Prod.ext hfst hsnd
    have hXget : ∀ i : Fin X.length,
        X[i.val] = ((i.val + 1) * b + Y[i.val]'(by omega), (i.val + 1) * b) := by
      intro i
      have hi : i.val < Y.length := by omega
      simp only [X, List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hi]
    let e : Fin X.length ≃ Fin Y.length := finCongr hXlen
    constructor
    · rintro ⟨-, -, c, hc⟩
      refine ⟨fun i => c (e.symm i), ?_⟩
      have hL : (∑ i : Fin X.length, if c i then X[i.val].1 else X[i.val].2) =
          (∑ i : Fin X.length, (i.val + 1) * b) +
            ∑ i : Fin X.length, if c i then Y[i.val]'(by omega) else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hXget i]; split_ifs <;> dsimp
      have hR : (∑ i : Fin X.length, if c i then X[i.val].2 else X[i.val].1) =
          (∑ i : Fin X.length, (i.val + 1) * b) +
            ∑ i : Fin X.length, if c i then 0 else Y[i.val]'(by omega) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hXget i]; split_ifs <;> dsimp
      have htot :
          (∑ i : Fin X.length, if c i then Y[i.val]'(by omega) else 0) +
          (∑ i : Fin X.length, if c i then 0 else Y[i.val]'(by omega)) = Y.sum := by
        rw [← Finset.sum_add_distrib, list_sum_eq_fin_sum_nat]
        refine Fintype.sum_equiv e _ _ fun i => ?_
        split_ifs <;> simp [e]
      have heq_sub :
          (∑ i : Fin Y.length, if c (e.symm i) then Y[i.val] else 0) =
          (∑ i : Fin X.length, if c i then Y[i.val]'(by omega) else 0) :=
        (Fintype.sum_equiv e _ _ fun i => by simp [e]).symm
      dsimp only; omega
    · rintro ⟨c, hc⟩
      refine ⟨hpos_all, hnd, fun i => c (e i), ?_⟩
      have hL : (∑ i : Fin X.length, if c (e i) then X[i.val].1 else X[i.val].2) =
          (∑ i : Fin X.length, (i.val + 1) * b) +
            ∑ i : Fin Y.length, if c i then Y[i.val] else 0 := by
        have h1 : (∑ i : Fin X.length, if c (e i) then X[i.val].1 else X[i.val].2) =
            (∑ i : Fin X.length, (i.val + 1) * b) +
              ∑ i : Fin X.length, if c (e i) then Y[i.val]'(by omega) else 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hXget i]; split_ifs <;> dsimp
        rw [h1]; congr 1
        exact Fintype.sum_equiv e _ _ fun i => by simp [e]
      have hR : (∑ i : Fin X.length, if c (e i) then X[i.val].2 else X[i.val].1) =
          (∑ i : Fin X.length, (i.val + 1) * b) +
            ∑ i : Fin Y.length, if c i then 0 else Y[i.val] := by
        have h1 : (∑ i : Fin X.length, if c (e i) then X[i.val].2 else X[i.val].1) =
            (∑ i : Fin X.length, (i.val + 1) * b) +
              ∑ i : Fin X.length, if c (e i) then 0 else Y[i.val]'(by omega) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hXget i]; split_ifs <;> dsimp
        rw [h1]; congr 1
        exact Fintype.sum_equiv e _ _ fun i => by simp [e]
      have htot :
          (∑ i : Fin Y.length, if c i then Y[i.val] else 0) +
          (∑ i : Fin Y.length, if c i then 0 else Y[i.val]) = Y.sum := by
        rw [← Finset.sum_add_distrib, list_sum_eq_fin_sum_nat]
        refine Finset.sum_congr rfl fun i _ => by split_ifs <;> omega
      dsimp only; omega

/-- `Partition` reduces in polynomial time to `OneInTwoPartition` (`main.tex:584-586`). -/
theorem polyTimeReducible_partition_oneInTwoPartition :
    PolyTimeReducible (encList encNat) encOneInTwoPartition Partition OneInTwoPartition :=
  ⟨partitionToOneInTwoPartition, computableInPolyTime_partitionToOneInTwoPartition,
    fun l => (partitionToOneInTwoPartition_mem_iff l).symm⟩

/-- **`1-in-2 Partition` is NP-hard** (`main.tex:584`). -/
theorem oneInTwoPartition_npHard : NPHard encOneInTwoPartition OneInTwoPartition :=
  Partition_npComplete.2.trans polyTimeReducible_partition_oneInTwoPartition

/-! ### Restricted `Min-Σ|Prefixsum|` decision problems and NP membership -/

/-- Binary decision variant of `Min-Σ|Prefixsum|` restricted to multisets containing exactly one
negative element (`main.tex:512-514`). -/
def MinAbsPrefixSumOneNegDecision : Set MinAbsPrefixSumInstance :=
  {inst | inst ∈ MinAbsPrefixSumDecision ∧
    inst.elements.countP (fun z => decide (z < 0)) = 1}

/-- Membership characterization for `MinAbsPrefixSumOneNegDecision`. -/
theorem mem_minAbsPrefixSumOneNegDecision_iff {inst : MinAbsPrefixSumInstance} :
    inst ∈ MinAbsPrefixSumOneNegDecision ↔
      inst ∈ MinAbsPrefixSumDecision ∧
      inst.elements.countP (fun z => decide (z < 0)) = 1 := by
  rfl

/-- Binary decision variant of `Min-Σ|Prefixsum|` restricted to multisets containing exactly one
positive element (`main.tex:512-514`). -/
def MinAbsPrefixSumOnePosDecision : Set MinAbsPrefixSumInstance :=
  {inst | inst ∈ MinAbsPrefixSumDecision ∧
    inst.elements.countP (fun z => decide (0 < z)) = 1}

/-- Membership characterization for `MinAbsPrefixSumOnePosDecision`. -/
theorem mem_minAbsPrefixSumOnePosDecision_iff {inst : MinAbsPrefixSumInstance} :
    inst ∈ MinAbsPrefixSumOnePosDecision ↔
      inst ∈ MinAbsPrefixSumDecision ∧
      inst.elements.countP (fun z => decide (0 < z)) = 1 := by
  rfl

private lemma mem_NP_inter_polyBool {α : Type} {enc : α ↪ List Bool} {L : Set α}
    (hL : L ∈ NP enc) {pred : α → Bool} (hpred : ComputableInPolyTime pred enc encBool) :
    {a | a ∈ L ∧ pred a = true} ∈ NP enc := by
  obtain ⟨p, v, hv_pt, hv_ver⟩ := hL
  refine ⟨p, fun x => pred x.1 && v x,
    npAnd (hpred.comp (ComputableInPolyTime.fst enc encBits)) hv_pt, fun a => ?_⟩
  simp only [Set.mem_ofPred_eq, Bool.and_eq_true]
  constructor
  · rintro ⟨haL, hpa⟩
    obtain ⟨w, hw, hvw⟩ := (hv_ver a).mp haL
    exact ⟨w, hw, hpa, hvw⟩
  · rintro ⟨w, hw, hpa, hvw⟩
    exact ⟨(hv_ver a).mpr ⟨w, hw, hvw⟩, hpa⟩

/-- `MinAbsPrefixSumOneNegDecision` belongs to binary `NP`. -/
theorem minAbsPrefixSumOneNeg_mem_NP_bin :
    MinAbsPrefixSumOneNegDecision ∈ NP encMinAbsPrefixSumBin := by
  have helems : ComputableInPolyTime (fun inst : MinAbsPrefixSumInstance => inst.elements)
      encMinAbsPrefixSumBin (encList encIntBin) :=
    (ComputableInPolyTime.fst (encList encIntBin) encNat).comp
      (ComputableInPolyTime.of_eq fun inst => (encMinAbsPrefixSumBin_apply inst).symm)
  have hisNeg : ComputableInPolyTime
      (fun p : MinAbsPrefixSumInstance × ℤ => decide (p.2 < 0))
      (encPair encMinAbsPrefixSumBin encIntBin) encBool :=
    ComputableInPolyTime.intBin_lt' (ComputableInPolyTime.snd _ _)
      (ComputableInPolyTime.const (0 : ℤ))
  have hcnt : ComputableInPolyTime
      (fun inst : MinAbsPrefixSumInstance => inst.elements.countP (fun z => decide (z < 0)))
      encMinAbsPrefixSumBin encUnary :=
    ComputableInPolyTime.countPWithInput helems hisNeg
  have hpred := ComputableInPolyTime.unary_beq hcnt (ComputableInPolyTime.const 1)
  have hset : MinAbsPrefixSumOneNegDecision =
      {inst | inst ∈ MinAbsPrefixSumDecision ∧
        (inst.elements.countP (fun z => decide (z < 0)) == 1) = true} := by
    ext inst; simp [mem_minAbsPrefixSumOneNegDecision_iff]
  rw [hset]
  exact mem_NP_inter_polyBool minAbsPrefixSum_mem_NP_bin hpred

/-- `MinAbsPrefixSumOnePosDecision` belongs to binary `NP`. -/
theorem minAbsPrefixSumOnePos_mem_NP_bin :
    MinAbsPrefixSumOnePosDecision ∈ NP encMinAbsPrefixSumBin := by
  have helems : ComputableInPolyTime (fun inst : MinAbsPrefixSumInstance => inst.elements)
      encMinAbsPrefixSumBin (encList encIntBin) :=
    (ComputableInPolyTime.fst (encList encIntBin) encNat).comp
      (ComputableInPolyTime.of_eq fun inst => (encMinAbsPrefixSumBin_apply inst).symm)
  have hisPos : ComputableInPolyTime
      (fun p : MinAbsPrefixSumInstance × ℤ => decide (0 < p.2))
      (encPair encMinAbsPrefixSumBin encIntBin) encBool :=
    ComputableInPolyTime.intBin_lt' (ComputableInPolyTime.const (0 : ℤ))
      (ComputableInPolyTime.snd _ _)
  have hcnt : ComputableInPolyTime
      (fun inst : MinAbsPrefixSumInstance => inst.elements.countP (fun z => decide (0 < z)))
      encMinAbsPrefixSumBin encUnary :=
    ComputableInPolyTime.countPWithInput helems hisPos
  have hpred := ComputableInPolyTime.unary_beq hcnt (ComputableInPolyTime.const 1)
  have hset : MinAbsPrefixSumOnePosDecision =
      {inst | inst ∈ MinAbsPrefixSumDecision ∧
        (inst.elements.countP (fun z => decide (0 < z)) == 1) = true} := by
    ext inst; simp [mem_minAbsPrefixSumOnePosDecision_iff]
  rw [hset]
  exact mem_NP_inter_polyBool minAbsPrefixSum_mem_NP_bin hpred


end Papers.arxiv_2506_21175
