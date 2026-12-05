module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md. Tanzeem Rahat, Md. Manzurul Hasan,
   Sadia Sharmin, "The Longest Common Bitonic Subsequence: Match-Sensitive Algorithms and
   Conditional Hardness", arXiv:2511.08958, https://arxiv.org/abs/2511.08958. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Longest Common Bitonic Subsequence (LCBS)

This module defines the mathematical objects of `main.tex`
(`arXiv:2511.08958`):

* Value-level bitonic sequences (`IsBitonic`) and common bitonic subsequences
  (`IsCommonBitonicSubseq`), matching `main.tex:280-292` and `main.tex:423-424`.
* Match positions `MatchPos A B`, the increasing/decreasing compatibility DAG relations `incEdge`
  and `decEdge` (`main.tex:1050-1056`), and index-pair match paths (`IsIncMatchPath`,
  `IsDecMatchPath`, `IsBitonicMatchPath`), together with their 1-to-1 correspondence with common
  subsequences.
* The specification quantities `lcbsLength`, `incLenEndingAt`, `decLenStartingAt`, `bitLenEndingAt`,
  `incLenCol`, `decLenCol`, and `bitLenCol`, the peak decomposition identity
  `lcbsLength_eq_sup_peak`, and reversal duality.
* A lightweight `Resource` additive monoid (`time` by addition, `peakSpace` by `max`) plugging into
  `Cslib.Algorithms.Lean.TimeM` for verified time-and-space instrumentation.
* Verification of the paper's running example (`main.tex:294-318`, Fig. 1).
-/

public section

namespace Papers.arxiv_2511_08958

open Cslib.Algorithms.Lean
open scoped List

/-! ### Time and Peak-Space Resource Monoid -/

/-- Additive cost carrier recording total step count (`time`) and peak working memory in words
(`peakSpace`), forming an `AddMonoid` for `Cslib.Algorithms.Lean.TimeM`. -/
@[ext]
structure Resource where
  /-- Total primitive step count. -/
  time : ℕ
  /-- Peak auxiliary working memory in words. -/
  peakSpace : ℕ
  deriving DecidableEq, Repr

instance : Zero Resource where
  zero := ⟨0, 0⟩

instance : Add Resource where
  add a b := ⟨a.time + b.time, max a.peakSpace b.peakSpace⟩

@[simp]
theorem Resource.zero_time : (0 : Resource).time = 0 := by rfl

@[simp]
theorem Resource.zero_peakSpace : (0 : Resource).peakSpace = 0 := by rfl

@[simp]
theorem Resource.add_time (a b : Resource) : (a + b).time = a.time + b.time := by rfl

@[simp]
theorem Resource.add_peakSpace (a b : Resource) :
    (a + b).peakSpace = max a.peakSpace b.peakSpace := by rfl

instance : AddMonoid Resource where
  add_assoc a b c := by
    ext
    · exact Nat.add_assoc _ _ _
    · exact Nat.max_assoc _ _ _
  zero_add a := by
    ext
    · exact Nat.zero_add _
    · exact Nat.zero_max _
  add_zero a := by
    ext
    · exact Nat.add_zero _
    · exact Nat.max_zero _
  nsmul := nsmulRec

/-- Charge `t` primitive time steps with `0` extra space. -/
@[expose] def tickTime (t : ℕ) : TimeM Resource PUnit :=
  TimeM.tick ⟨t, 0⟩

/-- Record a live auxiliary space footprint of `s` words at `0` time cost. -/
@[expose] def recordSpace (s : ℕ) : TimeM Resource PUnit :=
  TimeM.tick ⟨0, s⟩

/-- Charge `t` primitive time steps while holding `s` auxiliary words. -/
@[expose] def tickRes (t s : ℕ) : TimeM Resource PUnit :=
  TimeM.tick ⟨t, s⟩

/-- Lift a `TimeM ℕ` computation into `TimeM Resource` with explicit peak space `s`. -/
@[expose] def liftTimeM {α : Type*} (m : TimeM ℕ α) (s : ℕ) : TimeM Resource α :=
  ⟨m.ret, ⟨m.time, s⟩⟩

@[simp]
theorem ret_tickTime (t : ℕ) : (tickTime t).ret = () := by rfl

@[simp]
theorem time_tickTime (t : ℕ) : (tickTime t).time = ⟨t, 0⟩ := by rfl

@[simp]
theorem ret_recordSpace (s : ℕ) : (recordSpace s).ret = () := by rfl

@[simp]
theorem time_recordSpace (s : ℕ) : (recordSpace s).time = ⟨0, s⟩ := by rfl

@[simp]
theorem ret_tickRes (t s : ℕ) : (tickRes t s).ret = () := by rfl

@[simp]
theorem time_tickRes (t s : ℕ) : (tickRes t s).time = ⟨t, s⟩ := by rfl

@[simp]
theorem ret_liftTimeM {α : Type*} (m : TimeM ℕ α) (s : ℕ) : (liftTimeM m s).ret = m.ret := by rfl

@[simp]
theorem time_liftTimeM {α : Type*} (m : TimeM ℕ α) (s : ℕ) :
    (liftTimeM m s).time = ⟨m.time, s⟩ := by rfl

/-! ### Bitonic Sequences and Common Bitonic Subsequences -/

section Bitonic

variable {α : Type*} [LinearOrder α]

/-- A sequence `l` is *bitonic* (`main.tex:286-290, 423-424`) if it is empty or decomposes around
a peak element `p` into a strictly increasing prefix `pre ++ [p]` and a strictly decreasing suffix
`p :: suf`. Purely strictly increasing (`suf = []`) and purely strictly decreasing (`pre = []`)
sequences are allowed. -/
def IsBitonic (l : List α) : Prop :=
  l = [] ∨ ∃ (pre suf : List α) (p : α),
    l = pre ++ p :: suf ∧ (pre ++ [p]).Pairwise (· < ·) ∧ (p :: suf).Pairwise (· > ·)

@[simp]
theorem isBitonic_nil : IsBitonic ([] : List α) :=
  Or.inl rfl

@[simp]
theorem isBitonic_singleton (x : α) : IsBitonic [x] :=
  Or.inr ⟨[], [], x, rfl, List.pairwise_singleton _ _, List.pairwise_singleton _ _⟩

/-- Every strictly increasing list is bitonic (empty decreasing phase). -/
theorem isBitonic_of_pairwise_lt {l : List α} (h : l.Pairwise (· < ·)) : IsBitonic l := by
  cases l using List.reverseRecOn with
  | nil => exact isBitonic_nil
  | append_singleton xs x =>
    exact Or.inr ⟨xs, [], x, rfl, h, List.pairwise_singleton _ _⟩

/-- Every strictly decreasing list is bitonic (empty increasing phase). -/
theorem isBitonic_of_pairwise_gt {l : List α} (h : l.Pairwise (· > ·)) : IsBitonic l := by
  cases l with
  | nil => exact isBitonic_nil
  | cons x xs =>
    exact Or.inr ⟨[], xs, x, rfl, List.pairwise_singleton _ _, h⟩

/-- Reversing a sequence preserves bitonicity. -/
theorem isBitonic_reverse {l : List α} (h : IsBitonic l) : IsBitonic l.reverse := by
  rcases h with rfl | ⟨pre, suf, p, rfl, hinc, hdec⟩
  · exact isBitonic_nil
  · refine Or.inr ⟨suf.reverse, pre.reverse, p, ?_, ?_, ?_⟩
    · simp [List.reverse_append, List.append_assoc]
    · have h1 : (p :: suf).reverse.Pairwise (fun a b ↦ b > a) :=
        List.pairwise_reverse.mpr hdec
      simpa only [List.reverse_cons] using h1
    · have h2 : (pre ++ [p]).reverse.Pairwise (fun a b ↦ b < a) :=
        List.pairwise_reverse.mpr hinc
      simpa only [List.reverse_append, List.reverse_singleton, List.singleton_append] using h2

@[simp]
theorem isBitonic_reverse_iff {l : List α} : IsBitonic l.reverse ↔ IsBitonic l :=
  ⟨fun h ↦ by simpa using isBitonic_reverse h, isBitonic_reverse⟩

/-- Appending a strictly smaller element to a nonempty bitonic sequence preserves bitonicity. -/
theorem isBitonic_append_singleton_of_gt {l : List α} {x y : α}
    (hb : IsBitonic (l ++ [x])) (hxy : y < x) : IsBitonic (l ++ [x, y]) := by
  rcases hb with hnil | ⟨pre, suf, p, heq, hinc, hdec⟩
  · simp at hnil
  · refine Or.inr ⟨pre, suf ++ [y], p, ?_, hinc, ?_⟩
    · have := congrArg (· ++ [y]) heq
      simpa [List.append_assoc] using this
    · have hlast_eq : (p :: suf).getLast (List.cons_ne_nil _ _) = x := by
        have h1 : (l ++ [x]).getLast? = some x := by simp
        rw [heq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at h1
        exact Option.some.inj h1
      have hgt_all : ∀ z ∈ p :: suf, y < z := by
        intro z hz
        cases suf using List.reverseRecOn with
        | nil =>
          simp only [List.getLast_singleton] at hlast_eq
          simp only [List.mem_singleton] at hz
          rw [hz, hlast_eq]; exact hxy
        | append_singleton mid last =>
          have hlast_val : last = x := by
            have h1 : (p :: (mid ++ [last])).getLast (List.cons_ne_nil _ _) = last := by
              have hc : p :: (mid ++ [last]) = (p :: mid) ++ [last] := rfl
              simp only [hc, List.getLast_concat]
            exact h1.symm.trans hlast_eq
          have hdec' : ((p :: mid) ++ [last]).Pairwise (· > ·) := hdec
          rw [List.pairwise_append] at hdec'
          simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
          rcases hz with hz | hmid | hz
          · rw [hz]
            exact lt_trans (hlast_val ▸ hxy)
              (hdec'.2.2 p (List.mem_cons_self ..) last (List.mem_singleton_self _))
          · exact lt_trans (hlast_val ▸ hxy)
              (hdec'.2.2 z (List.mem_cons_of_mem _ hmid) last (List.mem_singleton_self _))
          · rw [hz, hlast_val]; exact hxy
      have hcons : p :: (suf ++ [y]) = (p :: suf) ++ [y] := rfl
      rw [hcons, List.pairwise_append]
      exact ⟨hdec, List.pairwise_singleton _ _, fun z hz w hw ↦ by
        rw [List.mem_singleton.mp hw]; exact hgt_all z hz⟩

/-- Concatenating a strictly increasing sequence ending at `p` with a strictly decreasing sequence
starting at `p` (omitting the duplicated peak `p`) yields a bitonic sequence. -/
theorem isBitonic_of_rising_falling {rising falling : List α} {p : α}
    (hr : rising.Pairwise (· < ·)) (hr_last : rising.getLast? = some p)
    (hf : falling.Pairwise (· > ·)) (hf_head : falling.head? = some p) :
    IsBitonic (rising ++ falling.tail) := by
  cases rising using List.reverseRecOn with
  | nil => simp at hr_last
  | append_singleton pre rlast =>
    simp only [List.getLast?_concat, Option.some.injEq] at hr_last
    cases falling with
    | nil => simp at hf_head
    | cons fhead suf =>
      simp only [List.head?_cons, Option.some.injEq] at hf_head
      have hp : rlast = fhead := hr_last.trans hf_head.symm
      rw [hp] at hr ⊢
      exact Or.inr ⟨pre, suf, fhead, by simp [List.append_assoc], hr, hf⟩

/-- Characterization of `IsBitonic`. -/
theorem isBitonic_iff {l : List α} :
    IsBitonic l ↔
      l = [] ∨ ∃ (pre suf : List α) (p : α),
        l = pre ++ p :: suf ∧ (pre ++ [p]).Pairwise (· < ·) ∧ (p :: suf).Pairwise (· > ·) :=
  Iff.rfl

/-- `l` is a common bitonic subsequence of `A` and `B`. -/
def IsCommonBitonicSubseq (A B l : List α) : Prop :=
  IsBitonic l ∧ l <+ A ∧ l <+ B

/-- Constructor for `IsCommonBitonicSubseq`. -/
theorem isCommonBitonicSubseq_of_sublist {A B l : List α}
    (hb : IsBitonic l) (hA : l <+ A) (hB : l <+ B) : IsCommonBitonicSubseq A B l :=
  ⟨hb, hA, hB⟩

theorem IsCommonBitonicSubseq.isBitonic {A B l : List α}
    (h : IsCommonBitonicSubseq A B l) : IsBitonic l := h.1

theorem IsCommonBitonicSubseq.sublist_left {A B l : List α}
    (h : IsCommonBitonicSubseq A B l) : l <+ A := h.2.1

theorem IsCommonBitonicSubseq.sublist_right {A B l : List α}
    (h : IsCommonBitonicSubseq A B l) : l <+ B := h.2.2

/-- Characterization of `IsCommonBitonicSubseq`. -/
theorem isCommonBitonicSubseq_iff {A B l : List α} :
    IsCommonBitonicSubseq A B l ↔ IsBitonic l ∧ l <+ A ∧ l <+ B :=
  Iff.rfl

theorem isCommonBitonicSubseq_nil (A B : List α) : IsCommonBitonicSubseq A B [] :=
  ⟨isBitonic_nil, List.nil_sublist _, List.nil_sublist _⟩

theorem IsCommonBitonicSubseq.length_le_left {A B l : List α}
    (h : IsCommonBitonicSubseq A B l) : l.length ≤ A.length :=
  h.2.1.length_le

theorem IsCommonBitonicSubseq.length_le_right {A B l : List α}
    (h : IsCommonBitonicSubseq A B l) : l.length ≤ B.length :=
  h.2.2.length_le

theorem IsCommonBitonicSubseq.symm {A B l : List α}
    (h : IsCommonBitonicSubseq A B l) : IsCommonBitonicSubseq B A l :=
  ⟨h.1, h.2.2, h.2.1⟩

theorem IsCommonBitonicSubseq.reverse {A B l : List α}
    (h : IsCommonBitonicSubseq A B l) : IsCommonBitonicSubseq A.reverse B.reverse l.reverse :=
  ⟨isBitonic_reverse h.1, h.2.1.reverse, h.2.2.reverse⟩

/-- The canonical length of a Longest Common Bitonic Subsequence of `A` and `B`
(`main.tex:292`). -/
noncomputable def lcbsLength (A B : List α) : ℕ :=
  sSup { n : ℕ | ∃ l : List α, IsCommonBitonicSubseq A B l ∧ l.length = n }

private theorem lcbsLengthSet_nonempty (A B : List α) :
    { n : ℕ | ∃ l : List α, IsCommonBitonicSubseq A B l ∧ l.length = n }.Nonempty :=
  ⟨0, [], isCommonBitonicSubseq_nil A B, rfl⟩

private theorem lcbsLengthSet_bddAbove (A B : List α) :
    BddAbove { n : ℕ | ∃ l : List α, IsCommonBitonicSubseq A B l ∧ l.length = n } :=
  ⟨A.length, fun _ ⟨_, hl, hlen⟩ ↦ hlen ▸ hl.length_le_left⟩

/-- Every common bitonic subsequence of `A` and `B` has length at most `lcbsLength A B`. -/
theorem IsCommonBitonicSubseq.length_le_lcbsLength {A B l : List α}
    (h : IsCommonBitonicSubseq A B l) : l.length ≤ lcbsLength A B :=
  le_csSup (lcbsLengthSet_bddAbove A B) ⟨l, h, rfl⟩

/-- `lcbsLength A B` is achieved by some common bitonic subsequence of `A` and `B`. -/
theorem exists_isCommonBitonicSubseq_length_eq (A B : List α) :
    ∃ l : List α, IsCommonBitonicSubseq A B l ∧ l.length = lcbsLength A B :=
  Nat.sSup_mem (lcbsLengthSet_nonempty A B) (lcbsLengthSet_bddAbove A B)

/-- `lcbsLength A B` is the greatest length among all common bitonic subsequences. -/
theorem isGreatest_lcbsLength (A B : List α) :
    IsGreatest { n : ℕ | ∃ l : List α, IsCommonBitonicSubseq A B l ∧ l.length = n }
      (lcbsLength A B) :=
  ⟨exists_isCommonBitonicSubseq_length_eq A B,
    fun _ ⟨_, h, hlen⟩ ↦ hlen ▸ h.length_le_lcbsLength⟩

theorem lcbsLength_le_left (A B : List α) : lcbsLength A B ≤ A.length := by
  obtain ⟨_, hl, hlen⟩ := exists_isCommonBitonicSubseq_length_eq A B
  exact hlen ▸ hl.length_le_left

theorem lcbsLength_le_right (A B : List α) : lcbsLength A B ≤ B.length := by
  obtain ⟨_, hl, hlen⟩ := exists_isCommonBitonicSubseq_length_eq A B
  exact hlen ▸ hl.length_le_right

theorem lcbsLength_comm (A B : List α) : lcbsLength A B = lcbsLength B A :=
  le_antisymm
    (by
      obtain ⟨l, hl, hlen⟩ := exists_isCommonBitonicSubseq_length_eq A B
      exact hlen ▸ hl.symm.length_le_lcbsLength)
    (by
      obtain ⟨l, hl, hlen⟩ := exists_isCommonBitonicSubseq_length_eq B A
      exact hlen ▸ hl.symm.length_le_lcbsLength)

theorem lcbsLength_reverse (A B : List α) : lcbsLength A.reverse B.reverse = lcbsLength A B :=
  le_antisymm
    (by
      obtain ⟨l, hl, hlen⟩ := exists_isCommonBitonicSubseq_length_eq A.reverse B.reverse
      have h : IsCommonBitonicSubseq A B l.reverse := by
        simpa only [List.reverse_reverse] using hl.reverse
      have hle := h.length_le_lcbsLength
      rw [List.length_reverse, hlen] at hle
      exact hle)
    (by
      obtain ⟨l, hl, hlen⟩ := exists_isCommonBitonicSubseq_length_eq A B
      have hle := hl.reverse.length_le_lcbsLength
      rw [List.length_reverse, hlen] at hle
      exact hle)

@[simp]
theorem lcbsLength_nil_left (B : List α) : lcbsLength [] B = 0 :=
  Nat.eq_zero_of_le_zero (lcbsLength_le_left [] B)

@[simp]
theorem lcbsLength_nil_right (A : List α) : lcbsLength A [] = 0 :=
  Nat.eq_zero_of_le_zero (lcbsLength_le_right A [])

end Bitonic

/-! ### Match Positions and Compatibility DAG -/

/-- A value-equal match position `(i, j)` with `A[i] = B[j]` (`main.tex:283-284, 1050`). -/
@[ext]
structure MatchPos {α : Type*} (A B : List α) where
  /-- Index in sequence `A`. -/
  i : Fin A.length
  /-- Index in sequence `B`. -/
  j : Fin B.length
  /-- Value equality `A[i] = B[j]`. -/
  eq : A[i] = B[j]

section MatchPosAPI

variable {α : Type*} {A B : List α}

instance : DecidableEq (MatchPos A B) := fun u v ↦
  if hi : u.i = v.i then
    if hj : u.j = v.j then isTrue (MatchPos.ext hi hj)
    else isFalse (fun h ↦ hj (congrArg MatchPos.j h))
  else isFalse (fun h ↦ hi (congrArg MatchPos.i h))

instance [DecidableEq α] : Fintype (MatchPos A B) :=
  Fintype.ofEquiv { p : Fin A.length × Fin B.length // A[p.1] = B[p.2] }
    { toFun := fun p ↦ ⟨p.1.1, p.1.2, p.2⟩
      invFun := fun v ↦ ⟨(v.i, v.j), v.eq⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- The matched symbol `A[v.i]` (= `B[v.j]`) at match position `v`. -/
@[expose] def MatchPos.val (v : MatchPos A B) : α := A[v.i]

theorem MatchPos.val_eq_B (v : MatchPos A B) : v.val = B[v.j] := v.eq

/-- Mirror a match position `(i, j)` in `(A, B)` to `(n - 1 - i, m - 1 - j)` in
`(A.reverse, B.reverse)`. -/
def MatchPos.rev (v : MatchPos A B) : MatchPos A.reverse B.reverse where
  i := v.i.rev.cast (List.length_reverse).symm
  j := v.j.rev.cast (List.length_reverse).symm
  eq := by
    have hi : A.length - 1 - (A.length - (v.i.val + 1)) = v.i.val := by omega
    have hj : B.length - 1 - (B.length - (v.j.val + 1)) = v.j.val := by omega
    have hA : A.reverse[(v.i.rev.cast (List.length_reverse).symm).val] = A[v.i.val] := by
      rw [List.getElem_reverse]
      simp only [Fin.val_cast, Fin.val_rev, hi]
    have hB : B.reverse[(v.j.rev.cast (List.length_reverse).symm).val] = B[v.j.val] := by
      rw [List.getElem_reverse]
      simp only [Fin.val_cast, Fin.val_rev, hj]
    exact hA.trans (v.eq.trans hB.symm)

theorem MatchPos.rev_i_val (v : MatchPos A B) :
    v.rev.i.val = A.length - 1 - v.i.val := by
  simp only [MatchPos.rev, Fin.val_cast, Fin.val_rev]
  omega

theorem MatchPos.rev_j_val (v : MatchPos A B) :
    v.rev.j.val = B.length - 1 - v.j.val := by
  simp only [MatchPos.rev, Fin.val_cast, Fin.val_rev]
  omega

@[simp]
theorem MatchPos.rev_val (v : MatchPos A B) : v.rev.val = v.val := by
  change A.reverse[v.rev.i.val] = A[v.i.val]
  rw [List.getElem_reverse]
  have hi : A.length - 1 - v.rev.i.val = v.i.val := by
    rw [MatchPos.rev_i_val]
    omega
  simp only [hi]

/-- Equivalence `MatchPos A B ≃ MatchPos A.reverse B.reverse` induced by reversal. -/
def matchPosRevEquiv (A B : List α) : MatchPos A B ≃ MatchPos A.reverse B.reverse where
  toFun := MatchPos.rev
  invFun w :=
    ⟨w.i.rev.cast (by simp), w.j.rev.cast (by simp), by
      have hw : A.reverse[w.i.val] = B.reverse[w.j.val] := w.eq
      rw [List.getElem_reverse, List.getElem_reverse] at hw
      have hi1 : w.i.val < A.length := by simpa [List.length_reverse] using w.i.isLt
      have hj1 : w.j.val < B.length := by simpa [List.length_reverse] using w.j.isLt
      have hi : (w.i.rev.cast (by simp) : Fin A.length).val = A.length - 1 - w.i.val := by
        simp only [Fin.val_cast, Fin.val_rev, List.length_reverse]; omega
      have hj : (w.j.rev.cast (by simp) : Fin B.length).val = B.length - 1 - w.j.val := by
        simp only [Fin.val_cast, Fin.val_rev, List.length_reverse]; omega
      simpa only [Fin.getElem_fin, hi, hj] using hw⟩
  left_inv v := by
    ext <;> simp only [Fin.val_cast, Fin.val_rev, MatchPos.rev_i_val, MatchPos.rev_j_val,
      List.length_reverse] <;> omega
  right_inv w := by
    have hi : w.i.val < A.length := by simpa [List.length_reverse] using w.i.isLt
    have hj : w.j.val < B.length := by simpa [List.length_reverse] using w.j.isLt
    ext <;> simp only [MatchPos.rev_i_val, MatchPos.rev_j_val, Fin.val_cast, Fin.val_rev,
      List.length_reverse] <;> omega

@[simp]
theorem matchPosRevEquiv_apply (v : MatchPos A B) : matchPosRevEquiv A B v = v.rev := by rfl

@[simp]
theorem MatchPos.rev_i (v : MatchPos A B) :
    v.rev.i = v.i.rev.cast (List.length_reverse).symm := by rfl

@[simp]
theorem MatchPos.rev_j (v : MatchPos A B) :
    v.rev.j = v.j.rev.cast (List.length_reverse).symm := by rfl

@[simp]
theorem matchPosRevEquiv_symm_rev (w : MatchPos A.reverse B.reverse) :
    ((matchPosRevEquiv A B).symm w).rev = w :=
  (matchPosRevEquiv A B).apply_symm_apply w

@[simp]
theorem matchPosRevEquiv_symm_i (w : MatchPos A.reverse B.reverse) :
    ((matchPosRevEquiv A B).symm w).i = w.i.rev.cast List.length_reverse := by rfl

@[simp]
theorem matchPosRevEquiv_symm_j (w : MatchPos A.reverse B.reverse) :
    ((matchPosRevEquiv A B).symm w).j = w.j.rev.cast List.length_reverse := by rfl

end MatchPosAPI

section DAGAndPaths

variable {α : Type*} [LinearOrder α] {A B : List α}

/-- Increasing compatibility DAG edge `u → v` (`main.tex:1054-1056`): `u.i < v.i`, `u.j < v.j`,
and `A[u.i] < A[v.i]`. -/
def incEdge (u v : MatchPos A B) : Prop :=
  u.i < v.i ∧ u.j < v.j ∧ u.val < v.val

/-- Decreasing compatibility DAG edge `u → v` (`main.tex:1056`): `u.i < v.i`, `u.j < v.j`,
and `A[u.i] > A[v.i]`. -/
def decEdge (u v : MatchPos A B) : Prop :=
  u.i < v.i ∧ u.j < v.j ∧ v.val < u.val

instance (u v : MatchPos A B) : Decidable (incEdge u v) :=
  inferInstanceAs (Decidable (u.i < v.i ∧ u.j < v.j ∧ u.val < v.val))

instance (u v : MatchPos A B) : Decidable (decEdge u v) :=
  inferInstanceAs (Decidable (u.i < v.i ∧ u.j < v.j ∧ v.val < u.val))

theorem incEdge_trans {u v w : MatchPos A B} (h1 : incEdge u v) (h2 : incEdge v w) :
    incEdge u w :=
  ⟨lt_trans h1.1 h2.1, lt_trans h1.2.1 h2.2.1, lt_trans h1.2.2 h2.2.2⟩

theorem decEdge_trans {u v w : MatchPos A B} (h1 : decEdge u v) (h2 : decEdge v w) :
    decEdge u w :=
  ⟨lt_trans h1.1 h2.1, lt_trans h1.2.1 h2.2.1, lt_trans h2.2.2 h1.2.2⟩

theorem decEdge_iff_incEdge_rev (u v : MatchPos A B) :
    decEdge u v ↔ incEdge v.rev u.rev := by
  simp only [decEdge, incEdge, Fin.lt_def, MatchPos.rev_i_val, MatchPos.rev_j_val,
    MatchPos.rev_val]
  constructor
  · rintro ⟨hi, hj, hv⟩
    exact ⟨by omega, by omega, hv⟩
  · rintro ⟨hi, hj, hv⟩
    exact ⟨by omega, by omega, hv⟩

/-- Characterization of `incEdge`. -/
theorem incEdge_iff {u v : MatchPos A B} :
    incEdge u v ↔ u.i < v.i ∧ u.j < v.j ∧ u.val < v.val := Iff.rfl

/-- Characterization of `decEdge`. -/
theorem decEdge_iff {u v : MatchPos A B} :
    decEdge u v ↔ u.i < v.i ∧ u.j < v.j ∧ v.val < u.val := Iff.rfl

/-- A strictly increasing common match path (`main.tex:283-288`). -/
def IsIncMatchPath (p : List (MatchPos A B)) : Prop :=
  p.Pairwise incEdge

/-- A strictly decreasing common match path (`main.tex:283-290`). -/
def IsDecMatchPath (p : List (MatchPos A B)) : Prop :=
  p.Pairwise decEdge

/-- A bitonic common match path (`main.tex:283-291`). -/
def IsBitonicMatchPath (p : List (MatchPos A B)) : Prop :=
  p = [] ∨ ∃ (pre suf : List (MatchPos A B)) (pk : MatchPos A B),
    p = pre ++ pk :: suf ∧ IsIncMatchPath (pre ++ [pk]) ∧ IsDecMatchPath (pk :: suf)

theorem isIncMatchPath_iff {p : List (MatchPos A B)} :
    IsIncMatchPath p ↔ p.Pairwise incEdge := Iff.rfl

theorem isDecMatchPath_iff {p : List (MatchPos A B)} :
    IsDecMatchPath p ↔ p.Pairwise decEdge := Iff.rfl

theorem isBitonicMatchPath_of_split {pre suf : List (MatchPos A B)} {pk : MatchPos A B}
    (hinc : IsIncMatchPath (pre ++ [pk])) (hdec : IsDecMatchPath (pk :: suf)) :
    IsBitonicMatchPath (pre ++ pk :: suf) :=
  Or.inr ⟨pre, suf, pk, rfl, hinc, hdec⟩

theorem isBitonicMatchPath_nil : IsBitonicMatchPath ([] : List (MatchPos A B)) :=
  Or.inl rfl

theorem isBitonicMatchPath_of_inc {p : List (MatchPos A B)} (hp : IsIncMatchPath p) :
    IsBitonicMatchPath p := by
  cases p using List.reverseRecOn with
  | nil => exact isBitonicMatchPath_nil
  | append_singleton pre pk =>
    exact isBitonicMatchPath_of_split hp (List.pairwise_singleton _ _)

private theorem sublist_of_strictMono_indices {β : Type*} {L : List β} :
    ∀ (idx : List (Fin L.length)), idx.Pairwise (· < ·) → (idx.map (fun k ↦ L[k])) <+ L := by
  intro idx hidx
  have haux : ∀ (k : ℕ) (js : List (Fin L.length)),
      js.Pairwise (· < ·) → (∀ j ∈ js, k ≤ j.val) → (js.map (fun j ↦ L[j])) <+ L.drop k := by
    intro k js hjs hk
    induction js generalizing k with
    | nil => exact List.nil_sublist _
    | cons j rest ih =>
      rw [List.pairwise_cons] at hjs
      have hkj : k ≤ j.val := hk j (List.mem_cons_self ..)
      have hrest : (rest.map (fun j' ↦ L[j'])) <+ L.drop (j.val + 1) :=
        ih (j.val + 1) hjs.2 (fun j' hj' ↦ Nat.succ_le_of_lt (hjs.1 j' hj'))
      have hdrop_eq : L.drop j.val = L[j.val] :: L.drop (j.val + 1) :=
        List.drop_eq_getElem_cons j.isLt
      have hsub1 : (L[j] :: rest.map (fun j' ↦ L[j'])) <+ L.drop j.val := by
        rw [hdrop_eq]
        exact List.Sublist.cons_cons _ hrest
      have hsub2 : L.drop j.val <+ L.drop k := by
        have hdrop_add : L.drop j.val = (L.drop k).drop (j.val - k) := by
          rw [List.drop_drop, Nat.add_sub_of_le hkj]
        rw [hdrop_add]
        exact List.drop_sublist _ _
      exact hsub1.trans hsub2
  simpa using haux 0 idx hidx (fun _ _ ↦ Nat.zero_le _)

private theorem exists_strictMono_indices_of_sublist {β : Type*} {l L : List β} (h : l <+ L) :
    ∃ idx : List (Fin L.length), idx.Pairwise (· < ·) ∧ idx.map (fun k ↦ L[k]) = l := by
  induction h with
  | slnil => exact ⟨[], List.Pairwise.nil, rfl⟩
  | @cons l₁ l₂ a _ ih =>
    rcases ih with ⟨idx, hidx, hmap⟩
    refine ⟨idx.map Fin.succ, ?_, ?_⟩
    · rw [List.pairwise_map]
      exact hidx.imp (fun hlt ↦ Fin.succ_lt_succ_iff.mpr hlt)
    · simpa [List.map_map, Function.comp_def] using hmap
  | @cons_cons l₁ l₂ a _ ih =>
    rcases ih with ⟨idx, hidx, hmap⟩
    refine ⟨⟨0, Nat.succ_pos _⟩ :: idx.map Fin.succ, ?_, ?_⟩
    · rw [List.pairwise_cons]
      refine ⟨fun x hx ↦ ?_, ?_⟩
      · rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
        exact Fin.succ_pos j
      · rw [List.pairwise_map]
        exact hidx.imp (fun hlt ↦ Fin.succ_lt_succ_iff.mpr hlt)
    · simpa [List.map_map, Function.comp_def] using hmap

/-- Any bitonic match path maps to a common bitonic subsequence of `A` and `B`. -/
theorem IsBitonicMatchPath.map_val_isCommonBitonicSubseq {p : List (MatchPos A B)}
    (hp : IsBitonicMatchPath p) : IsCommonBitonicSubseq A B (p.map MatchPos.val) := by
  rcases hp with rfl | ⟨pre, suf, pk, rfl, hinc, hdec⟩
  · exact isCommonBitonicSubseq_nil A B
  · have hstrict_i : (pre ++ pk :: suf).Pairwise (fun u v ↦ u.i < v.i) := by
      have h1 : (pre ++ [pk]).Pairwise (fun u v ↦ u.i < v.i) := hinc.imp (fun h ↦ h.1)
      have h2 : (pk :: suf).Pairwise (fun u v ↦ u.i < v.i) := hdec.imp (fun h ↦ h.1)
      rw [List.pairwise_append] at h1 ⊢
      refine ⟨h1.1, h2, fun u hu v hv ↦ ?_⟩
      have hupk : u.i < pk.i := h1.2.2 u hu pk (List.mem_singleton_self _)
      rcases List.mem_cons.mp hv with rfl | hvsuf
      · exact hupk
      · exact lt_trans hupk ((List.pairwise_cons.mp h2).1 v hvsuf)
    have hstrict_j : (pre ++ pk :: suf).Pairwise (fun u v ↦ u.j < v.j) := by
      have h1 : (pre ++ [pk]).Pairwise (fun u v ↦ u.j < v.j) := hinc.imp (fun h ↦ h.2.1)
      have h2 : (pk :: suf).Pairwise (fun u v ↦ u.j < v.j) := hdec.imp (fun h ↦ h.2.1)
      rw [List.pairwise_append] at h1 ⊢
      refine ⟨h1.1, h2, fun u hu v hv ↦ ?_⟩
      have hupk : u.j < pk.j := h1.2.2 u hu pk (List.mem_singleton_self _)
      rcases List.mem_cons.mp hv with rfl | hvsuf
      · exact hupk
      · exact lt_trans hupk ((List.pairwise_cons.mp h2).1 v hvsuf)
    refine ⟨?_, ?_, ?_⟩
    · refine Or.inr ⟨pre.map MatchPos.val, suf.map MatchPos.val, pk.val, by simp, ?_, ?_⟩
      · have hmap : (pre ++ [pk]).map MatchPos.val = pre.map MatchPos.val ++ [pk.val] := by simp
        rw [← hmap, List.pairwise_map]
        exact hinc.imp (fun h ↦ h.2.2)
      · have hmap : (pk :: suf).map MatchPos.val = pk.val :: suf.map MatchPos.val := rfl
        rw [← hmap, List.pairwise_map]
        exact hdec.imp (fun h ↦ h.2.2)
    · have hsub := sublist_of_strictMono_indices ((pre ++ pk :: suf).map MatchPos.i)
        (List.pairwise_map.mpr hstrict_i)
      have heqA : (pre ++ pk :: suf).map MatchPos.val =
          ((pre ++ pk :: suf).map MatchPos.i).map (fun k ↦ A[k]) := by
        rw [List.map_map]
        rfl
      rw [heqA]
      exact hsub
    · have hsub := sublist_of_strictMono_indices ((pre ++ pk :: suf).map MatchPos.j)
        (List.pairwise_map.mpr hstrict_j)
      have heq : (pre ++ pk :: suf).map MatchPos.val =
          ((pre ++ pk :: suf).map MatchPos.j).map (fun j ↦ B[j]) := by
        rw [List.map_map]
        exact List.map_congr_left (fun v _ ↦ v.eq)
      rw [heq]
      exact hsub

/-- Every common bitonic subsequence lifts to a bitonic match path of the same values. -/
theorem exists_bitonicMatchPath_of_isCommonBitonicSubseq {l : List α}
    (hl : IsCommonBitonicSubseq A B l) :
    ∃ p : List (MatchPos A B), IsBitonicMatchPath p ∧ p.map MatchPos.val = l := by
  rcases hl with ⟨hbit, hsubA, hsubB⟩
  obtain ⟨idxA, hidxA, hmapA⟩ := exists_strictMono_indices_of_sublist hsubA
  obtain ⟨idxB, hidxB, hmapB⟩ := exists_strictMono_indices_of_sublist hsubB
  have hlenA : idxA.length = l.length := by simpa using congrArg List.length hmapA
  have hlenB : idxB.length = l.length := by simpa using congrArg List.length hmapB
  let p : List (MatchPos A B) :=
    (List.finRange l.length).map fun k ↦
      ⟨idxA[k.val]'(by omega), idxB[k.val]'(by omega), by
        have h1 : A[idxA[k.val]'(by omega)] = l[k.val]'(k.isLt) := by
          have := congrArg (fun xs ↦ xs[k.val]?) hmapA
          simp only [List.getElem?_map, List.getElem?_eq_getElem (by omega : k.val < idxA.length),
            List.getElem?_eq_getElem k.isLt, Option.map_some, Option.some.injEq] at this
          exact this
        have h2 : B[idxB[k.val]'(by omega)] = l[k.val]'(k.isLt) := by
          have := congrArg (fun xs ↦ xs[k.val]?) hmapB
          simp only [List.getElem?_map, List.getElem?_eq_getElem (by omega : k.val < idxB.length),
            List.getElem?_eq_getElem k.isLt, Option.map_some, Option.some.injEq] at this
          exact this
        exact h1.trans h2.symm⟩
  have hp_len : p.length = l.length := by simp [p]
  have hp_val : p.map MatchPos.val = l := by
    apply List.ext_getElem
    · simp [p]
    · intro k hk1 hk2
      simp only [p, List.getElem_map, List.getElem_finRange, MatchPos.val]
      have := congrArg (fun xs ↦ xs[k]?) hmapA
      simp only [List.getElem?_map, List.getElem?_eq_getElem (by omega : k < idxA.length),
        List.getElem?_eq_getElem hk2, Option.map_some, Option.some.injEq] at this
      exact this
  have hp_i : ∀ {a b : ℕ} (ha : a < p.length) (hb : b < p.length), a < b → p[a].i < p[b].i := by
    intro a b ha hb hab
    simp only [p, List.getElem_map, List.getElem_finRange]
    exact List.pairwise_iff_getElem.mp hidxA a b (by omega) (by omega) hab
  have hp_j : ∀ {a b : ℕ} (ha : a < p.length) (hb : b < p.length), a < b → p[a].j < p[b].j := by
    intro a b ha hb hab
    simp only [p, List.getElem_map, List.getElem_finRange]
    exact List.pairwise_iff_getElem.mp hidxB a b (by omega) (by omega) hab
  refine ⟨p, ?_, hp_val⟩
  rcases hbit with rfl | ⟨pre, suf, pk, hl_eq, hinc, hdec⟩
  · left
    exact List.eq_nil_of_length_eq_zero (by simpa using hp_len)
  · right
    have hk_lt : pre.length < p.length := by
      rw [hp_len, hl_eq]
      simp
    refine ⟨p.take pre.length, p.drop (pre.length + 1), p[pre.length]'hk_lt, ?_, ?_, ?_⟩
    · have htake := List.take_append_drop pre.length p
      have hdrop : p.drop pre.length = p[pre.length]'hk_lt :: p.drop (pre.length + 1) :=
        List.drop_eq_getElem_cons hk_lt
      rw [← hdrop]
      exact htake.symm
    · rw [IsIncMatchPath, List.pairwise_iff_getElem]
      intro a b ha hb hab
      have htake_eq : p.take pre.length ++ [p[pre.length]'hk_lt] = p.take (pre.length + 1) := by
        rw [List.take_succ_eq_append_getElem hk_lt]
      simp only [htake_eq, List.length_take, List.getElem_take] at ha hb ⊢
      have ha' : a < p.length := lt_of_lt_of_le ha (Nat.min_le_right _ _)
      have hb' : b < p.length := lt_of_lt_of_le hb (Nat.min_le_right _ _)
      have ha_inc : a < (pre ++ [pk]).length := by
        simp only [List.length_append, List.length_singleton]
        exact lt_of_lt_of_le ha (Nat.min_le_left _ _)
      have hb_inc : b < (pre ++ [pk]).length := by
        simp only [List.length_append, List.length_singleton]
        exact lt_of_lt_of_le hb (Nat.min_le_left _ _)
      have hval_lt : p[a].val < p[b].val := by
        have hlt := List.pairwise_iff_getElem.mp hinc a b ha_inc hb_inc hab
        have hv : ∀ t (ht : t < (pre ++ [pk]).length) (htp : t < p.length),
            p[t].val = (pre ++ [pk])[t] := by
          intro t ht htp
          have h1 : p[t].val = l[t]'(hp_len ▸ htp) := by
            have := congrArg (fun xs ↦ xs[t]?) hp_val
            simp only [List.getElem?_map, List.getElem?_eq_getElem htp,
              List.getElem?_eq_getElem (hp_len ▸ htp), Option.map_some, Option.some.injEq] at this
            exact this
          have h2 : l[t]'(hp_len ▸ htp) = (pre ++ [pk])[t] := by
            have hl2 : l = (pre ++ [pk]) ++ suf := by simpa [List.append_assoc] using hl_eq
            have := congrArg (fun xs ↦ xs[t]?) hl2
            simp only [List.getElem?_eq_getElem (hp_len ▸ htp),
              List.getElem?_append_left ht, List.getElem?_eq_getElem ht, Option.some.injEq] at this
            exact this
          exact h1.trans h2
        rw [hv a ha_inc ha', hv b hb_inc hb']
        exact hlt
      exact ⟨hp_i ha' hb' hab, hp_j ha' hb' hab, hval_lt⟩
    · rw [IsDecMatchPath, List.pairwise_iff_getElem]
      intro a b ha hb hab
      have hdrop_eq : p[pre.length]'hk_lt :: p.drop (pre.length + 1) = p.drop pre.length :=
        (List.drop_eq_getElem_cons hk_lt).symm
      simp only [hdrop_eq, List.length_drop, List.getElem_drop] at ha hb ⊢
      have ha' : pre.length + a < p.length := by omega
      have hb' : pre.length + b < p.length := by omega
      have ha_dec : a < (pk :: suf).length := by
        have : l.length = pre.length + (pk :: suf).length := by simp [hl_eq]
        omega
      have hb_dec : b < (pk :: suf).length := by
        have : l.length = pre.length + (pk :: suf).length := by simp [hl_eq]
        omega
      have hval_gt : p[pre.length + b].val < p[pre.length + a].val := by
        have hgt := List.pairwise_iff_getElem.mp hdec a b ha_dec hb_dec hab
        have hv : ∀ t (ht : t < (pk :: suf).length) (htp : pre.length + t < p.length),
            p[pre.length + t].val = (pk :: suf)[t] := by
          intro t ht htp
          have h1 : p[pre.length + t].val = l[pre.length + t]'(hp_len ▸ htp) := by
            have := congrArg (fun xs ↦ xs[pre.length + t]?) hp_val
            simp only [List.getElem?_map, List.getElem?_eq_getElem htp,
              List.getElem?_eq_getElem (hp_len ▸ htp), Option.map_some, Option.some.injEq] at this
            exact this
          have h2 : l[pre.length + t]'(hp_len ▸ htp) = (pk :: suf)[t] := by
            have := congrArg (fun xs ↦ xs[pre.length + t]?) hl_eq
            simp only [List.getElem?_eq_getElem (hp_len ▸ htp),
              List.getElem?_append_right (Nat.le_add_right pre.length t),
              Nat.add_sub_cancel_left, List.getElem?_eq_getElem ht, Option.some.injEq] at this
            exact this
          exact h1.trans h2
        rw [hv a ha_dec ha', hv b hb_dec hb']
        exact hgt
      exact ⟨hp_i ha' hb' (by omega), hp_j ha' hb' (by omega), hval_gt⟩

/-! ### Exact Match-Indexed DP Specifications -/

/-- Exact length of a longest strictly increasing common subsequence ending at match `v`
(`main.tex:566-568, 808-809, 1094`). -/
def incLenEndingAt (A B : List α) (v : MatchPos A B) : ℕ :=
  1 + ((Finset.univ.filter (fun u : MatchPos A B ↦ incEdge u v)).attach.sup
    (fun u ↦ have : u.1.i.val < v.i.val := (Finset.mem_filter.mp u.2).2.1
             incLenEndingAt A B u.1))
termination_by v.i.val

/-- Exact DP recurrence for `incLenEndingAt` (`main.tex:1094`). -/
theorem incLenEndingAt_eq (A B : List α) (v : MatchPos A B) :
    incLenEndingAt A B v =
      1 + (Finset.univ.filter (fun u : MatchPos A B ↦ incEdge u v)).sup (incLenEndingAt A B) := by
  rw [incLenEndingAt]
  congr 1
  exact Finset.sup_attach _ _

theorem one_le_incLenEndingAt (A B : List α) (v : MatchPos A B) :
    1 ≤ incLenEndingAt A B v := by
  rw [incLenEndingAt_eq]
  exact Nat.le_add_right 1 _

theorem incLenEndingAt_lt_of_incEdge {u v : MatchPos A B} (h : incEdge u v) :
    incLenEndingAt A B u < incLenEndingAt A B v := by
  rw [incLenEndingAt_eq A B v]
  have hmem : u ∈ Finset.univ.filter (fun w : MatchPos A B ↦ incEdge w v) := by
    simp [h]
  have hle := Finset.le_sup (f := incLenEndingAt A B) hmem
  omega

/-- Every strictly increasing match path ending at `v` has length at most `incLenEndingAt A B v`. -/
theorem IsIncMatchPath.length_le_incLenEndingAt :
    ∀ {p : List (MatchPos A B)} {v : MatchPos A B},
      IsIncMatchPath p → p.getLast? = some v → p.length ≤ incLenEndingAt A B v := by
  intro p
  induction p using List.reverseRecOn with
  | nil => intro v _ h; simp at h
  | append_singleton xs x ih =>
    intro v hp hlast
    simp only [List.getLast?_concat, Option.some.injEq] at hlast
    subst hlast
    cases xs using List.reverseRecOn with
    | nil =>
      simpa using one_le_incLenEndingAt A B x
    | append_singleton ys y =>
      have hpair : (ys ++ [y]).Pairwise incEdge :=
        hp.sublist (List.sublist_append_left _ _)
      have hxy : incEdge y x :=
        (List.pairwise_append.mp hp).2.2 y (by simp) x (List.mem_singleton_self _)
      have hle_y : (ys ++ [y]).length ≤ incLenEndingAt A B y := ih hpair (by simp)
      have hlt := incLenEndingAt_lt_of_incEdge hxy
      simp only [List.length_append, List.length_singleton] at hle_y ⊢
      omega

/-- Every match `v` is witnessed by a strictly increasing match path of length
`incLenEndingAt A B v`. -/
theorem exists_incMatchPath_endingAt (A B : List α) :
    ∀ v : MatchPos A B, ∃ p : List (MatchPos A B),
      IsIncMatchPath p ∧ p.getLast? = some v ∧ p.length = incLenEndingAt A B v := by
  intro v
  induction h : v.i.val using Nat.strong_induction_on generalizing v with
  | ind k ih =>
    rw [incLenEndingAt_eq]
    set S := Finset.univ.filter (fun u : MatchPos A B ↦ incEdge u v)
    by_cases hS : S.Nonempty
    · obtain ⟨u, huS, hmax⟩ := Finset.exists_mem_eq_sup S hS (incLenEndingAt A B)
      have huv : incEdge u v := (Finset.mem_filter.mp huS).2
      obtain ⟨p, hp_inc, hp_last, hp_len⟩ := ih u.i.val (h ▸ huv.1) u rfl
      refine ⟨p ++ [v], ?_, by simp, ?_⟩
      · rw [IsIncMatchPath, List.pairwise_append]
        refine ⟨hp_inc, List.pairwise_singleton _ _, fun w hw z hz ↦ ?_⟩
        rw [List.mem_singleton.mp hz]
        cases p using List.reverseRecOn with
        | nil => simp at hp_last
        | append_singleton qs q =>
          simp only [List.getLast?_concat, Option.some.injEq] at hp_last
          subst hp_last
          rcases List.mem_append.mp hw with hwq | hwlast
          · have hw_lt : incEdge w q :=
              (List.pairwise_append.mp hp_inc).2.2 w hwq q (List.mem_singleton_self _)
            exact incEdge_trans hw_lt huv
          · rw [List.mem_singleton.mp hwlast]
            exact huv
      · rw [List.length_append, List.length_singleton, hp_len, ← hmax, Nat.add_comm]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sup_empty]
      exact ⟨[v], List.pairwise_singleton _ _, rfl, rfl⟩

/-- `incLenEndingAt` is bounded by `v.j.val + 1`. -/
theorem incLenEndingAt_le_succ_j (A B : List α) (v : MatchPos A B) :
    incLenEndingAt A B v ≤ v.j.val + 1 := by
  induction h : v.i.val using Nat.strong_induction_on generalizing v with
  | ind k ih =>
    rw [incLenEndingAt_eq]
    have hsup : (Finset.univ.filter (fun u : MatchPos A B ↦ incEdge u v)).sup
        (incLenEndingAt A B) ≤ v.j.val := by
      refine Finset.sup_le fun u hu ↦ ?_
      have huv : incEdge u v := (Finset.mem_filter.mp hu).2
      have hle := ih u.i.val (h ▸ huv.1) u rfl
      have hj : u.j.val < v.j.val := huv.2.1
      omega
    omega

/-- In any fixed column `j`, `incLenEndingAt` is monotone in row index `i`. -/
theorem incLenEndingAt_mono_i {u v : MatchPos A B} (hi : u.i ≤ v.i) (hj : u.j = v.j) :
    incLenEndingAt A B u ≤ incLenEndingAt A B v := by
  rw [incLenEndingAt_eq A B u, incLenEndingAt_eq A B v]
  refine Nat.add_le_add_left (Finset.sup_mono fun w hw ↦ ?_) 1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  have hval : u.val = v.val := by
    rw [u.val_eq_B, v.val_eq_B]
    exact congrArg (fun k : Fin B.length ↦ B[k]) hj
  exact ⟨lt_of_lt_of_le hw.1 hi, hj ▸ hw.2.1, hval ▸ hw.2.2⟩

/-- Exact length of a longest strictly decreasing common subsequence starting at match `v`
(`main.tex:478, 808-809, 1096`), defined via reversal duality. -/
def decLenStartingAt (A B : List α) (v : MatchPos A B) : ℕ :=
  incLenEndingAt A.reverse B.reverse v.rev

/-- Reversal duality (`main.tex:475-480`). -/
theorem decLenStartingAt_eq_incLenEndingAt_reverse (A B : List α) (v : MatchPos A B) :
    decLenStartingAt A B v = incLenEndingAt A.reverse B.reverse v.rev := by rfl

theorem one_le_decLenStartingAt (A B : List α) (v : MatchPos A B) :
    1 ≤ decLenStartingAt A B v :=
  one_le_incLenEndingAt A.reverse B.reverse v.rev

/-- Exact DP recurrence for `decLenStartingAt` (`main.tex:1096`). -/
theorem decLenStartingAt_eq (A B : List α) (v : MatchPos A B) :
    decLenStartingAt A B v =
      1 + (Finset.univ.filter (fun w : MatchPos A B ↦ decEdge v w)).sup (decLenStartingAt A B) := by
  rw [decLenStartingAt, incLenEndingAt_eq]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun u hu ↦ ?_
    have huv : incEdge u v.rev := (Finset.mem_filter.mp hu).2
    let w : MatchPos A B := (matchPosRevEquiv A B).symm u
    have hw_rev : w.rev = u := (matchPosRevEquiv A B).apply_symm_apply u
    have hvw : decEdge v w := (decEdge_iff_incEdge_rev v w).mpr (hw_rev.symm ▸ huv)
    have hwmem : w ∈ Finset.univ.filter (fun w' : MatchPos A B ↦ decEdge v w') := by simp [hvw]
    have hle := Finset.le_sup (f := decLenStartingAt A B) hwmem
    simpa [decLenStartingAt, hw_rev] using hle
  · refine Finset.sup_le fun w hw ↦ ?_
    have hvw : decEdge v w := (Finset.mem_filter.mp hw).2
    have hrev : incEdge w.rev v.rev := (decEdge_iff_incEdge_rev v w).mp hvw
    have hmem : w.rev ∈ Finset.univ.filter (fun u ↦ incEdge u v.rev) := by simp [hrev]
    exact Finset.le_sup (f := incLenEndingAt A.reverse B.reverse) hmem

/-- Reversing a decreasing match path produces an increasing match path on reversed inputs. -/
theorem IsDecMatchPath.reverse_map_rev {p : List (MatchPos A B)} (hp : IsDecMatchPath p) :
    IsIncMatchPath (p.reverse.map MatchPos.rev) := by
  rw [IsIncMatchPath, List.pairwise_map, List.pairwise_reverse]
  exact hp.imp (fun h ↦ (decEdge_iff_incEdge_rev _ _).mp h)

/-- Every strictly decreasing match path starting at `v` has length at most
`decLenStartingAt A B v`. -/
theorem IsDecMatchPath.length_le_decLenStartingAt {p : List (MatchPos A B)} {v : MatchPos A B}
    (hp : IsDecMatchPath p) (hhead : p.head? = some v) :
    p.length ≤ decLenStartingAt A B v := by
  have hrev := hp.reverse_map_rev
  have hlast : (p.reverse.map MatchPos.rev).getLast? = some v.rev := by
    rw [List.getLast?_map, List.getLast?_reverse, hhead]
    rfl
  have hle := hrev.length_le_incLenEndingAt hlast
  simpa [decLenStartingAt] using hle

/-- Every match `v` is witnessed by a strictly decreasing match path of length
`decLenStartingAt A B v`. -/
theorem exists_decMatchPath_startingAt (A B : List α) (v : MatchPos A B) :
    ∃ p : List (MatchPos A B),
      IsDecMatchPath p ∧ p.head? = some v ∧ p.length = decLenStartingAt A B v := by
  obtain ⟨q, hq_inc, hq_last, hq_len⟩ := exists_incMatchPath_endingAt A.reverse B.reverse v.rev
  let p := (q.map (matchPosRevEquiv A B).symm).reverse
  refine ⟨p, ?_, ?_, by simpa [p, decLenStartingAt] using hq_len⟩
  · rw [IsDecMatchPath, List.pairwise_reverse, List.pairwise_map]
    exact hq_inc.imp fun {x y} hxy ↦ by
      rw [decEdge_iff_incEdge_rev]
      have hx : ((matchPosRevEquiv A B).symm x).rev = x := (matchPosRevEquiv A B).apply_symm_apply x
      have hy : ((matchPosRevEquiv A B).symm y).rev = y := (matchPosRevEquiv A B).apply_symm_apply y
      rw [hx, hy]
      exact hxy
  · simp only [p, List.head?_reverse, List.getLast?_map, hq_last, Option.map_some]
    congr 1
    exact (matchPosRevEquiv A B).symm_apply_apply v

/-- In any fixed column `j`, `decLenStartingAt` is antitone in row index `i`. -/
theorem decLenStartingAt_anti_i {u v : MatchPos A B} (hi : u.i ≤ v.i) (hj : u.j = v.j) :
    decLenStartingAt A B v ≤ decLenStartingAt A B u := by
  apply incLenEndingAt_mono_i
  · simp only [Fin.le_def, MatchPos.rev_i_val]
    have : u.i.val ≤ v.i.val := hi
    omega
  · ext
    simp only [MatchPos.rev_j_val, hj]

/-- Peak decomposition identity (`main.tex:488, 661, 889-891, 1106`):
`lcbsLength A B` equals `max_{v ∈ MatchPos A B} (incLenEndingAt v + decLenStartingAt v - 1)`. -/
theorem lcbsLength_eq_sup_peak (A B : List α) :
    lcbsLength A B = (Finset.univ : Finset (MatchPos A B)).sup
      (fun v ↦ incLenEndingAt A B v + decLenStartingAt A B v - 1) := by
  apply le_antisymm
  · obtain ⟨l, hl, hlen⟩ := exists_isCommonBitonicSubseq_length_eq A B
    obtain ⟨p, hp, hval⟩ := exists_bitonicMatchPath_of_isCommonBitonicSubseq hl
    have hplen : p.length = lcbsLength A B := by
      have := congrArg List.length hval
      simp only [List.length_map] at this
      exact this.trans hlen
    rw [← hplen]
    rcases hp with rfl | ⟨pre, suf, pk, rfl, hinc, hdec⟩
    · exact Nat.zero_le _
    · have h1 : (pre ++ [pk]).length ≤ incLenEndingAt A B pk :=
        hinc.length_le_incLenEndingAt (by simp)
      have h2 : (pk :: suf).length ≤ decLenStartingAt A B pk :=
        hdec.length_le_decLenStartingAt rfl
      have hmem : pk ∈ (Finset.univ : Finset (MatchPos A B)) := Finset.mem_univ pk
      have hle_sup := Finset.le_sup
        (f := fun v ↦ incLenEndingAt A B v + decLenStartingAt A B v - 1) hmem
      simp only [List.length_append, List.length_cons] at h1 h2 ⊢
      omega
  · refine Finset.sup_le fun v _ ↦ ?_
    obtain ⟨p, hp_inc, hp_last, hp_len⟩ := exists_incMatchPath_endingAt A B v
    obtain ⟨q, hq_dec, hq_head, hq_len⟩ := exists_decMatchPath_startingAt A B v
    cases p using List.reverseRecOn with
    | nil => simp at hp_last
    | append_singleton pre plast =>
      simp only [List.getLast?_concat, Option.some.injEq] at hp_last
      cases q with
      | nil => simp at hq_head
      | cons qhead suf =>
        simp only [List.head?_cons, Option.some.injEq] at hq_head
        rw [hp_last] at hp_inc
        rw [hq_head] at hq_dec
        have hbit : IsBitonicMatchPath (pre ++ v :: suf) :=
          Or.inr ⟨pre, suf, v, rfl, hp_inc, hq_dec⟩
        have hsub := hbit.map_val_isCommonBitonicSubseq
        have hle := hsub.length_le_lcbsLength
        simp only [List.length_map, List.length_append, List.length_cons,
          List.length_nil] at hp_len hq_len hle
        omega

/-! ### Bitonic Ending-At DP and Column-Indexed Aggregates -/

/-- Exact maximum length of a bitonic common match path ending at match `v`. -/
def bitLenEndingAt (A B : List α) (v : MatchPos A B) : ℕ :=
  1 + max
    ((Finset.univ.filter (fun u : MatchPos A B ↦ incEdge u v)).attach.sup
      (fun u ↦ incLenEndingAt A B u.1))
    ((Finset.univ.filter (fun u : MatchPos A B ↦ decEdge u v)).attach.sup
      (fun u ↦ have : u.1.i.val < v.i.val := (Finset.mem_filter.mp u.2).2.1
               bitLenEndingAt A B u.1))
termination_by v.i.val

/-- Exact DP recurrence for `bitLenEndingAt`. -/
theorem bitLenEndingAt_eq (A B : List α) (v : MatchPos A B) :
    bitLenEndingAt A B v =
      1 + max
        ((Finset.univ.filter (fun u : MatchPos A B ↦ incEdge u v)).sup (incLenEndingAt A B))
        ((Finset.univ.filter (fun u : MatchPos A B ↦ decEdge u v)).sup (bitLenEndingAt A B)) := by
  rw [bitLenEndingAt]
  congr 1
  simp only [Finset.sup_attach]

theorem one_le_bitLenEndingAt (A B : List α) (v : MatchPos A B) :
    1 ≤ bitLenEndingAt A B v := by
  rw [bitLenEndingAt_eq]
  exact Nat.le_add_right 1 _

theorem incLenEndingAt_le_bitLenEndingAt (A B : List α) (v : MatchPos A B) :
    incLenEndingAt A B v ≤ bitLenEndingAt A B v := by
  rw [incLenEndingAt_eq, bitLenEndingAt_eq]
  exact Nat.add_le_add_left (le_max_left _ _) 1

/-- Every bitonic match path ending at `v` has length at most `bitLenEndingAt A B v`. -/
theorem IsBitonicMatchPath.length_le_bitLenEndingAt :
    ∀ {p : List (MatchPos A B)} {v : MatchPos A B},
      IsBitonicMatchPath p → p.getLast? = some v → p.length ≤ bitLenEndingAt A B v := by
  intro p
  induction p using List.reverseRecOn with
  | nil => intro v _ h; simp at h
  | append_singleton xs x ih =>
    intro v hp hlast
    simp only [List.getLast?_concat, Option.some.injEq] at hlast
    subst hlast
    rcases hp with hnil | ⟨pre, suf, pk, heq, hinc, hdec⟩
    · simp at hnil
    · cases suf using List.reverseRecOn with
      | nil =>
        have hpx : xs ++ [x] = pre ++ [pk] := by simpa using heq
        have hx_pk : x = pk := List.singleton_injective (List.append_inj_right' hpx rfl)
        have hle := hinc.length_le_incLenEndingAt (v := pk) (by simp)
        rw [← hpx] at hle
        rw [hx_pk]
        exact le_trans (by simpa [hx_pk] using hle) (incLenEndingAt_le_bitLenEndingAt A B pk)
      | append_singleton mid last =>
        have heq' : xs ++ [x] = (pre ++ pk :: mid) ++ [last] := by
          simpa [List.append_assoc] using heq
        have hxs : xs = pre ++ pk :: mid := List.append_inj_left' heq' rfl
        have hlast_eq : x = last := List.singleton_injective (List.append_inj_right' heq' rfl)
        subst hlast_eq
        have hbit_xs : IsBitonicMatchPath xs := by
          refine Or.inr ⟨pre, mid, pk, hxs, hinc, ?_⟩
          have hsub : pk :: mid <+ pk :: (mid ++ [x]) :=
            List.Sublist.cons_cons pk (List.sublist_append_left mid [x])
          exact hdec.sublist hsub
        have hdec_last : ∀ u ∈ pk :: mid, decEdge u x := by
          have hdec' : ((pk :: mid) ++ [x]).Pairwise decEdge := hdec
          exact fun u hu ↦ (List.pairwise_append.mp hdec').2.2 u hu x (List.mem_singleton_self _)
        cases mid using List.reverseRecOn with
        | nil =>
          have hxs_last : xs.getLast? = some pk := by simp [hxs]
          have hle_pk := ih hbit_xs hxs_last
          have hux : decEdge pk x := hdec_last pk (List.mem_cons_self ..)
          have hsup := Finset.le_sup (f := bitLenEndingAt A B)
            (show pk ∈ Finset.univ.filter (fun u : MatchPos A B ↦ decEdge u x) by simp [hux])
          rw [bitLenEndingAt_eq]
          simp only [List.length_append, List.length_singleton]
          omega
        | append_singleton mid' y =>
          have hxs_last : xs.getLast? = some y := by
            have hc : pk :: (mid' ++ [y]) = (pk :: mid') ++ [y] := rfl
            rw [hxs, hc, ← List.append_assoc, List.getLast?_concat]
          have hle_y := ih hbit_xs hxs_last
          have huy : decEdge y x := hdec_last y (by simp)
          have hsup := Finset.le_sup (f := bitLenEndingAt A B)
            (show y ∈ Finset.univ.filter (fun u : MatchPos A B ↦ decEdge u x) by simp [huy])
          rw [bitLenEndingAt_eq]
          simp only [List.length_append, List.length_singleton]
          omega

/-- Every match `v` is witnessed by a bitonic match path ending at `v` of length
`bitLenEndingAt A B v`. -/
theorem exists_bitonicMatchPath_endingAt (A B : List α) :
    ∀ v : MatchPos A B, ∃ p : List (MatchPos A B),
      IsBitonicMatchPath p ∧ p.getLast? = some v ∧ p.length = bitLenEndingAt A B v := by
  intro v
  induction h : v.i.val using Nat.strong_induction_on generalizing v with
  | ind k ih =>
    rw [bitLenEndingAt_eq]
    set S1 := Finset.univ.filter (fun u : MatchPos A B ↦ incEdge u v)
    set S2 := Finset.univ.filter (fun u : MatchPos A B ↦ decEdge u v)
    by_cases hle : S1.sup (incLenEndingAt A B) ≥ S2.sup (bitLenEndingAt A B)
    · rw [max_eq_left hle]
      have hinc_eq : 1 + S1.sup (incLenEndingAt A B) = incLenEndingAt A B v :=
        (incLenEndingAt_eq A B v).symm
      rw [hinc_eq]
      obtain ⟨p, hp_inc, hp_last, hp_len⟩ := exists_incMatchPath_endingAt A B v
      cases p using List.reverseRecOn with
      | nil => simp at hp_last
      | append_singleton pre plast =>
        simp only [List.getLast?_concat, Option.some.injEq] at hp_last
        subst hp_last
        exact ⟨pre ++ [plast], Or.inr ⟨pre, [], plast, rfl, hp_inc, List.pairwise_singleton _ _⟩,
          by simp, hp_len⟩
    · have hlt : S1.sup (incLenEndingAt A B) < S2.sup (bitLenEndingAt A B) := Nat.lt_of_not_ge hle
      rw [max_eq_right (le_of_lt hlt)]
      have hS2 : S2.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sup_empty, Nat.bot_eq_zero] at hlt
        omega
      obtain ⟨u, huS2, hmax⟩ := Finset.exists_mem_eq_sup S2 hS2 (bitLenEndingAt A B)
      have huv : decEdge u v := (Finset.mem_filter.mp huS2).2
      obtain ⟨p, hp_bit, hp_last, hp_len⟩ := ih u.i.val (h ▸ huv.1) u rfl
      rcases hp_bit with rfl | ⟨pre, suf, pk, rfl, hp_inc, hp_dec⟩
      · simp at hp_last
      · refine ⟨(pre ++ pk :: suf) ++ [v], ?_, List.getLast?_concat, ?_⟩
        · refine Or.inr ⟨pre, suf ++ [v], pk, by simp [List.append_assoc], hp_inc, ?_⟩
          have hcons : pk :: (suf ++ [v]) = (pk :: suf) ++ [v] := rfl
          rw [IsDecMatchPath, hcons, List.pairwise_append]
          refine ⟨hp_dec, List.pairwise_singleton _ _, fun w hw z hz ↦ ?_⟩
          rw [List.mem_singleton.mp hz]
          have hlast_suf : (pk :: suf).getLast? = some u := by
            rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hp_last
            exact hp_last
          cases suf using List.reverseRecOn with
          | nil =>
            simp only [List.getLast?_singleton, Option.some.injEq] at hlast_suf
            rw [List.mem_singleton.mp hw, hlast_suf]; exact huv
          | append_singleton mid last =>
            have hlast_eq : last = u := by
              have hc : pk :: (mid ++ [last]) = (pk :: mid) ++ [last] := rfl
              rw [hc, List.getLast?_concat, Option.some.injEq] at hlast_suf
              exact hlast_suf
            have hdec' : ((pk :: mid) ++ [last]).Pairwise decEdge := hp_dec
            rw [List.pairwise_append] at hdec'
            simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hw
            rcases hw with hw | hmid | hw
            · rw [hw]
              exact decEdge_trans
                (hdec'.2.2 pk (List.mem_cons_self ..) last (List.mem_singleton_self _))
                (hlast_eq ▸ huv)
            · exact decEdge_trans
                (hdec'.2.2 w (List.mem_cons_of_mem _ hmid) last (List.mem_singleton_self _))
                (hlast_eq ▸ huv)
            · rw [hw, hlast_eq]; exact huv
        · rw [List.length_append, List.length_singleton, hp_len, ← hmax, Nat.add_comm]

/-- `lcbsLength A B` also equals `max_{v ∈ MatchPos A B} bitLenEndingAt A B v`. -/
theorem lcbsLength_eq_sup_bitLen (A B : List α) :
    lcbsLength A B = (Finset.univ : Finset (MatchPos A B)).sup (bitLenEndingAt A B) := by
  apply le_antisymm
  · obtain ⟨l, hl, hlen⟩ := exists_isCommonBitonicSubseq_length_eq A B
    obtain ⟨p, hp, hval⟩ := exists_bitonicMatchPath_of_isCommonBitonicSubseq hl
    have hplen : p.length = lcbsLength A B := by
      have := congrArg List.length hval
      simp only [List.length_map] at this
      exact this.trans hlen
    rw [← hplen]
    cases p using List.reverseRecOn with
    | nil => exact Nat.zero_le _
    | append_singleton xs x =>
      exact le_trans (hp.length_le_bitLenEndingAt (by simp))
        (Finset.le_sup (f := bitLenEndingAt A B) (Finset.mem_univ x))
  · refine Finset.sup_le fun v _ ↦ ?_
    obtain ⟨p, hp_bit, _, hp_len⟩ := exists_bitonicMatchPath_endingAt A B v
    have hle := hp_bit.map_val_isCommonBitonicSubseq.length_le_lcbsLength
    simpa [hp_len] using hle

/-- Maximum length of a strictly increasing common subsequence using rows `< r` of `A` and
ending at column `j` of `B` (`0` if no match in column `j` occurs before row `r`). -/
def incLenCol (A B : List α) (r : ℕ) (j : Fin B.length) : ℕ :=
  (Finset.univ.filter (fun v : MatchPos A B ↦ v.i.val < r ∧ v.j = j)).sup (incLenEndingAt A B)

/-- Maximum length of a strictly decreasing common subsequence using rows `≥ r` of `A` and
starting at column `j` of `B` (`0` if no match in column `j` occurs at or after row `r`). -/
def decLenCol (A B : List α) (r : ℕ) (j : Fin B.length) : ℕ :=
  (Finset.univ.filter (fun v : MatchPos A B ↦ r ≤ v.i.val ∧ v.j = j)).sup (decLenStartingAt A B)

/-- Maximum length of a bitonic common subsequence using rows `< r` of `A` and ending at
column `j` of `B` (`0` if none). -/
def bitLenCol (A B : List α) (r : ℕ) (j : Fin B.length) : ℕ :=
  (Finset.univ.filter (fun v : MatchPos A B ↦ v.i.val < r ∧ v.j = j)).sup (bitLenEndingAt A B)

@[simp]
theorem incLenCol_zero (A B : List α) (j : Fin B.length) : incLenCol A B 0 j = 0 := by
  simp [incLenCol]

@[simp]
theorem bitLenCol_zero (A B : List α) (j : Fin B.length) : bitLenCol A B 0 j = 0 := by
  simp [bitLenCol]

@[simp]
theorem decLenCol_length (A B : List α) (j : Fin B.length) : decLenCol A B A.length j = 0 := by
  have hempty : Finset.univ.filter (fun v : MatchPos A B ↦ A.length ≤ v.i.val ∧ v.j = j) = ∅ := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_and]
    intro hle
    exact absurd hle (not_le_of_gt v.i.isLt)
  simp [decLenCol, hempty]

/-- Prefix max of `incLenCol A B i k` over `k < j` with `B[k] < A[i]` equals the predecessor
supremum of `incLenEndingAt` at a match `(i, j)`. -/
theorem incLenEndingAt_eq_succ_sup_incLenCol (A B : List α) (v : MatchPos A B) :
    incLenEndingAt A B v =
      1 + (Finset.univ.filter (fun k : Fin B.length ↦ k < v.j ∧ B[k] < A[v.i])).sup
        (incLenCol A B v.i.val) := by
  rw [incLenEndingAt_eq]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun u hu ↦ ?_
    have huv : incEdge u v := (Finset.mem_filter.mp hu).2
    have hk_mem : u.j ∈ Finset.univ.filter (fun k : Fin B.length ↦ k < v.j ∧ B[k] < A[v.i]) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨huv.2.1, u.val_eq_B ▸ huv.2.2⟩
    have hu_in_col :
        u ∈ Finset.univ.filter (fun w : MatchPos A B ↦ w.i.val < v.i.val ∧ w.j = u.j) := by
      simp [huv.1]
    exact le_trans (Finset.le_sup (f := incLenEndingAt A B) hu_in_col)
      (Finset.le_sup (f := incLenCol A B v.i.val) hk_mem)
  · refine Finset.sup_le fun k hk ↦ ?_
    have hk' := (Finset.mem_filter.mp hk).2
    refine Finset.sup_le fun u hu ↦ ?_
    have hu' := (Finset.mem_filter.mp hu).2
    have hval_u : u.val = B[k] := u.val_eq_B.trans (congrArg (fun x : Fin B.length ↦ B[x]) hu'.2)
    have huv : incEdge u v := ⟨hu'.1, hu'.2 ▸ hk'.1, hval_u ▸ hk'.2⟩
    exact Finset.le_sup (f := incLenEndingAt A B) (by simp [huv])

/-- Row step formula for `incLenCol`. -/
theorem incLenCol_succ (A B : List α) (i : Fin A.length) (j : Fin B.length) :
    incLenCol A B (i.val + 1) j =
      if h : A[i] = B[j] then
        max (incLenCol A B i.val j) (incLenEndingAt A B ⟨i, j, h⟩)
      else
        incLenCol A B i.val j := by
  split_ifs with h
  · let v : MatchPos A B := ⟨i, j, h⟩
    apply le_antisymm
    · refine Finset.sup_le fun u hu ↦ ?_
      have hu' := (Finset.mem_filter.mp hu).2
      rcases Nat.lt_succ_iff_lt_or_eq.mp hu'.1 with hlt | heq
      · have hmem : u ∈ Finset.univ.filter (fun w : MatchPos A B ↦ w.i.val < i.val ∧ w.j = j) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hu'.2⟩
        exact le_trans (Finset.le_sup (f := incLenEndingAt A B) hmem) (le_max_left _ _)
      · have huv : u = v := MatchPos.ext (Fin.ext heq) hu'.2
        rw [huv]
        exact le_max_right _ _
    · refine max_le ?_ ?_
      · refine Finset.sup_le fun u hu ↦ ?_
        have hu' := (Finset.mem_filter.mp hu).2
        have hmem : u ∈ Finset.univ.filter (fun w : MatchPos A B ↦ w.i.val < i.val + 1 ∧ w.j = j) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_of_lt hu'.1, hu'.2⟩
        exact Finset.le_sup (f := incLenEndingAt A B) hmem
      · exact Finset.le_sup (f := incLenEndingAt A B) (by simp)
  · apply le_antisymm
    · refine Finset.sup_le fun u hu ↦ ?_
      have hu' := (Finset.mem_filter.mp hu).2
      rcases Nat.lt_succ_iff_lt_or_eq.mp hu'.1 with hlt | heq
      · have hmem : u ∈ Finset.univ.filter (fun w : MatchPos A B ↦ w.i.val < i.val ∧ w.j = j) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hu'.2⟩
        exact Finset.le_sup (f := incLenEndingAt A B) hmem
      · exfalso
        have hui : u.i = i := Fin.ext heq
        have heq_val : A[i] = B[j] := by
          have := u.eq
          simpa [hui, hu'.2] using this
        exact h heq_val
    · refine Finset.sup_le fun u hu ↦ ?_
      have hu' := (Finset.mem_filter.mp hu).2
      have hmem : u ∈ Finset.univ.filter (fun w : MatchPos A B ↦ w.i.val < i.val + 1 ∧ w.j = j) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_of_lt hu'.1, hu'.2⟩
      exact Finset.le_sup (f := incLenEndingAt A B) hmem

/-- Row step formula for `bitLenCol`, paired with `incLenCol`. -/
theorem bitLenEndingAt_eq_succ_max_sup_col (A B : List α) (v : MatchPos A B) :
    bitLenEndingAt A B v =
      1 + max
        ((Finset.univ.filter (fun k : Fin B.length ↦ k < v.j ∧ B[k] < A[v.i])).sup
          (incLenCol A B v.i.val))
        ((Finset.univ.filter (fun k : Fin B.length ↦ k < v.j ∧ A[v.i] < B[k])).sup
          (bitLenCol A B v.i.val)) := by
  rw [bitLenEndingAt_eq]
  congr 1
  congr 1
  · have := incLenEndingAt_eq_succ_sup_incLenCol A B v
    rw [incLenEndingAt_eq] at this
    omega
  · apply le_antisymm
    · refine Finset.sup_le fun u hu ↦ ?_
      have huv : decEdge u v := (Finset.mem_filter.mp hu).2
      have hk_mem : u.j ∈ Finset.univ.filter (fun k : Fin B.length ↦ k < v.j ∧ A[v.i] < B[k]) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨huv.2.1, u.val_eq_B ▸ huv.2.2⟩
      have hu_in_col :
          u ∈ Finset.univ.filter (fun w : MatchPos A B ↦ w.i.val < v.i.val ∧ w.j = u.j) := by
        simp [huv.1]
      exact le_trans (Finset.le_sup (f := bitLenEndingAt A B) hu_in_col)
        (Finset.le_sup (f := bitLenCol A B v.i.val) hk_mem)
    · refine Finset.sup_le fun k hk ↦ ?_
      have hk' := (Finset.mem_filter.mp hk).2
      refine Finset.sup_le fun u hu ↦ ?_
      have hu' := (Finset.mem_filter.mp hu).2
      have hval_u : u.val = B[k] := u.val_eq_B.trans (congrArg (fun x : Fin B.length ↦ B[x]) hu'.2)
      have huv : decEdge u v := ⟨hu'.1, hu'.2 ▸ hk'.1, hval_u ▸ hk'.2⟩
      exact Finset.le_sup (f := bitLenEndingAt A B) (by simp [huv])

theorem bitLenCol_succ (A B : List α) (i : Fin A.length) (j : Fin B.length) :
    bitLenCol A B (i.val + 1) j =
      if h : A[i] = B[j] then
        max (bitLenCol A B i.val j) (bitLenEndingAt A B ⟨i, j, h⟩)
      else
        bitLenCol A B i.val j := by
  split_ifs with h
  · let v : MatchPos A B := ⟨i, j, h⟩
    apply le_antisymm
    · refine Finset.sup_le fun u hu ↦ ?_
      have hu' := (Finset.mem_filter.mp hu).2
      rcases Nat.lt_succ_iff_lt_or_eq.mp hu'.1 with hlt | heq
      · have hmem : u ∈ Finset.univ.filter (fun w : MatchPos A B ↦ w.i.val < i.val ∧ w.j = j) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hu'.2⟩
        exact le_trans (Finset.le_sup (f := bitLenEndingAt A B) hmem) (le_max_left _ _)
      · have huv : u = v := MatchPos.ext (Fin.ext heq) hu'.2
        rw [huv]
        exact le_max_right _ _
    · refine max_le ?_ ?_
      · refine Finset.sup_le fun u hu ↦ ?_
        have hu' := (Finset.mem_filter.mp hu).2
        have hmem : u ∈ Finset.univ.filter (fun w : MatchPos A B ↦ w.i.val < i.val + 1 ∧ w.j = j) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_of_lt hu'.1, hu'.2⟩
        exact Finset.le_sup (f := bitLenEndingAt A B) hmem
      · exact Finset.le_sup (f := bitLenEndingAt A B) (by simp)
  · apply le_antisymm
    · refine Finset.sup_le fun u hu ↦ ?_
      have hu' := (Finset.mem_filter.mp hu).2
      rcases Nat.lt_succ_iff_lt_or_eq.mp hu'.1 with hlt | heq
      · have hmem : u ∈ Finset.univ.filter (fun w : MatchPos A B ↦ w.i.val < i.val ∧ w.j = j) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hu'.2⟩
        exact Finset.le_sup (f := bitLenEndingAt A B) hmem
      · exfalso
        have hui : u.i = i := Fin.ext heq
        have heq_val : A[i] = B[j] := by
          have := u.eq
          simpa [hui, hu'.2] using this
        exact h heq_val
    · refine Finset.sup_le fun u hu ↦ ?_
      have hu' := (Finset.mem_filter.mp hu).2
      have hmem : u ∈ Finset.univ.filter (fun w : MatchPos A B ↦ w.i.val < i.val + 1 ∧ w.j = j) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_of_lt hu'.1, hu'.2⟩
      exact Finset.le_sup (f := bitLenEndingAt A B) hmem

/-- `lcbsLength A B` equals the column maximum of `bitLenCol A B A.length`. -/
theorem lcbsLength_eq_sup_bitLenCol (A B : List α) :
    lcbsLength A B = (Finset.univ : Finset (Fin B.length)).sup (bitLenCol A B A.length) := by
  rw [lcbsLength_eq_sup_bitLen]
  apply le_antisymm
  · refine Finset.sup_le fun v _ ↦ ?_
    have hv : v ∈ Finset.univ.filter (fun u : MatchPos A B ↦ u.i.val < A.length ∧ u.j = v.j) := by
      simp
    exact le_trans (Finset.le_sup (f := bitLenEndingAt A B) hv)
      (Finset.le_sup (f := bitLenCol A B A.length) (Finset.mem_univ v.j))
  · refine Finset.sup_le fun j _ ↦ ?_
    refine Finset.sup_le fun v _ ↦ ?_
    exact Finset.le_sup (f := bitLenEndingAt A B) (Finset.mem_univ v)

/-- Reversal symmetry connecting `decLenCol` and `incLenCol` on reversed sequences. -/
theorem decLenCol_eq_incLenCol_reverse (A B : List α) {r : ℕ} (hr : r ≤ A.length)
    (j : Fin B.length) :
    decLenCol A B r j =
      incLenCol A.reverse B.reverse (A.length - r) (j.rev.cast (List.length_reverse).symm) := by
  apply le_antisymm
  · refine Finset.sup_le fun v hv ↦ ?_
    have hv' := (Finset.mem_filter.mp hv).2
    have hmem : v.rev ∈ Finset.univ.filter (fun w : MatchPos A.reverse B.reverse ↦
        w.i.val < A.length - r ∧ w.j = j.rev.cast (List.length_reverse).symm) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, MatchPos.rev_i_val]
      refine ⟨by omega, ?_⟩
      ext
      simp only [MatchPos.rev_j_val, Fin.val_cast, Fin.val_rev, hv'.2]
      omega
    exact Finset.le_sup (f := incLenEndingAt A.reverse B.reverse) hmem
  · refine Finset.sup_le fun w hw ↦ ?_
    have hw' := (Finset.mem_filter.mp hw).2
    let v : MatchPos A B := (matchPosRevEquiv A B).symm w
    have hv_rev : v.rev = w := (matchPosRevEquiv A B).apply_symm_apply w
    have hv_i : r ≤ v.i.val := by
      have hi : w.i.val = A.length - 1 - v.i.val := by
        rw [← hv_rev, MatchPos.rev_i_val]
      omega
    have hv_j : v.j = j := by
      ext
      have hj1 : w.j.val = B.length - 1 - v.j.val := by
        rw [← hv_rev, MatchPos.rev_j_val]
      have hj2 : w.j.val = B.length - (j.val + 1) := by
        rw [hw'.2]
        simp [Fin.val_rev]
      omega
    have hv_mem : v ∈ Finset.univ.filter (fun u : MatchPos A B ↦ r ≤ u.i.val ∧ u.j = j) := by
      simp [hv_i, hv_j]
    have hle : decLenStartingAt A B v ≤ decLenCol A B r j :=
      Finset.le_sup (f := decLenStartingAt A B) hv_mem
    simpa only [decLenStartingAt, hv_rev] using hle

end DAGAndPaths

/-! ### Running Example Verification (`main.tex:294-318`, Fig. 1) -/

/-- Sequence `A = ⟨2, 1, 3, 4, 6, 5, 4⟩` from the paper's running example (`main.tex:294`). -/
@[expose] def exampleA : List ℕ := [2, 1, 3, 4, 6, 5, 4]

/-- Sequence `B = ⟨1, 2, 3, 5, 6, 4⟩` from the paper's running example (`main.tex:294`). -/
@[expose] def exampleB : List ℕ := [1, 2, 3, 5, 6, 4]

/-- Computable bitonicity check used to verify small concrete examples. -/
private def isBitonicBool {α : Type*} [LinearOrder α] (l : List α) : Bool :=
  l.isEmpty ||
    (List.range l.length).any fun k ↦
      let pre := l.take (k + 1)
      let suf := l.drop k
      decide (pre.Pairwise (· < ·)) && decide (suf.Pairwise (· > ·))

private theorem isBitonicBool_of_isBitonic {α : Type*} [LinearOrder α] {l : List α}
    (h : IsBitonic l) : isBitonicBool l = true := by
  rcases h with rfl | ⟨pre, suf, p, rfl, hinc, hdec⟩
  · simp [isBitonicBool]
  · simp only [isBitonicBool, Bool.or_eq_true, List.any_eq_true, List.mem_range,
      Bool.and_eq_true, decide_eq_true_eq]
    right
    refine ⟨pre.length, by simp, ?_, ?_⟩
    · have htake : (pre ++ p :: suf).take (pre.length + 1) = pre ++ [p] := by
        have h1 : pre ++ p :: suf = (pre ++ [p]) ++ suf := by simp
        rw [h1, List.take_left' (by simp)]
      simpa [htake] using hinc
    · have hdrop : (pre ++ p :: suf).drop pre.length = p :: suf := by
        simp
      simpa [hdrop] using hdec

/-- Witness sequence `⟨1, 3, 5, 4⟩` is a common bitonic subsequence of `exampleA` and `exampleB`
of length `4` (`main.tex:295`). -/
theorem example_witness_isCommonBitonicSubseq :
    IsCommonBitonicSubseq exampleA exampleB [1, 3, 5, 4] := by
  refine ⟨Or.inr ⟨[1, 3], [4], 5, rfl, by decide, by decide⟩, by decide, by decide⟩

/-- The running example satisfies `lcbsLength exampleA exampleB = 4` (`main.tex:295`). -/
theorem lcbsLength_example : lcbsLength exampleA exampleB = 4 := by
  apply le_antisymm
  · obtain ⟨l, hl, hlen⟩ := exists_isCommonBitonicSubseq_length_eq exampleA exampleB
    rw [← hlen]
    have hmem : l ∈ exampleB.sublists := List.mem_sublists.mpr hl.2.2
    have hA : decide (l <+ exampleA) = true := decide_eq_true hl.2.1
    have hbit : isBitonicBool l = true := isBitonicBool_of_isBitonic hl.1
    have hall : ∀ s ∈ exampleB.sublists,
        decide (s <+ exampleA) = true → isBitonicBool s = true → s.length ≤ 4 := by
      decide
    exact hall l hmem hA hbit
  · exact example_witness_isCommonBitonicSubseq.length_le_lcbsLength

end Papers.arxiv_2511_08958
