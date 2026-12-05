module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ion Chirica, Mário Pereira, "Unfolding
   Iterators: Specification and Verification of Higher-Order Iterators, in OCaml",
   arXiv:2506.20310, https://arxiv.org/abs/2506.20310. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.Queue.Spec
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2506_20310.Translation

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.List.Infix

/-!
# Sequence Iterators, Motivating Examples, and Mutable Stack/Queue Clients

This module formalizes the sequence iteration specifications and verified clients from
Sections 2, 3, 4, 5, 7, and Table 1 (`Sequences`) of Chirica & Pereira (`arXiv:2506.20310`):

* **Section 2** (`main.tex:618-637`): sequence `permitted` / `complete` predicates, including a
  counterexample (`not_seqPermittedLiteral_nil_of_nonempty`) to the inclusive upper bound
  `0 ≤ i ≤ ||v||` in `main.tex:624` and its sharp repair `0 ≤ i < ||v||` matching
  `main.tex:819, 968, 1215`.
* **Section 3** (`main.tex:661-721`): `sumRecursive`, `sumCycle`, and their equality with the
  Why3 half-open range sum `seqRangeSum`.
* **Section 4** (`main.tex:812-870`): sequence cursor `seqCursorSpec`, concrete
  `StateTransitionImpl` `seqCursorImpl`, and `sumCursor` verified via `Hoare` and `Hoare.realize`.
* **Sections 5, 7, and Table 1** (`main.tex:872-1051, 1200-1265, 1488-1504, 1533-1545`):
  `sumFold`, `stackOfSeq` (directly over upstream `Cslib.DataStructure.Queue.stack`),
  `queueOfSeq` (directly over upstream `Cslib.DataStructure.Queue.queue`), `gtSeq`,
  `counterFilterSeq`, and `counterMapSeq`.
-/

public section

namespace Papers.arxiv_2506_20310

open Cslib.DataStructure

universe u

/-! ### Section 2: Sequence `permitted` and `complete` Predicates (`main.tex:618-637`) -/

/-- Sequence `permitted` predicate (`main.tex:818-819, 967-968, 1214-1215`): `v` has length at
most `s.length` and agrees with `s` at every index `0 ≤ i < v.length`. -/
def seqPermitted {α : Type u} (s v : List α) : Prop :=
  v.length ≤ s.length ∧ ∀ i, i < v.length → v[i]? = s[i]?

/-- Sequence `complete` predicate (`main.tex:631, 820, 969, 1216`): `||v|| = ||s||`. -/
def seqComplete {α : Type u} (s v : List α) : Prop :=
  v.length = s.length

/-- Characterization of `seqComplete`. -/
theorem seqComplete_iff {α : Type u} (s v : List α) :
    seqComplete s v ↔ v.length = s.length := by rfl

/-- Characterization of `seqPermitted`: `v` is permitted for `s` iff `v` is a prefix of `s`. -/
theorem seqPermitted_iff_isPrefix {α : Type u} (s v : List α) :
    seqPermitted s v ↔ v <+: s := by
  constructor
  · rintro ⟨_, hget⟩
    refine ⟨s.drop v.length, ?_⟩
    refine List.ext_getElem? fun i => ?_
    by_cases hi : i < v.length
    · rw [List.getElem?_append_left hi, hget i hi]
    · have hge : v.length ≤ i := Nat.le_of_not_lt hi
      rw [List.getElem?_append_right hge, List.getElem?_drop, Nat.add_sub_of_le hge]
  · rintro ⟨t, rfl⟩
    refine ⟨by simp only [List.length_append]; omega, ?_⟩
    intro i hi
    rw [List.getElem?_append_left hi]

/-- The empty visited sequence is always permitted. -/
theorem seqPermitted_nil {α : Type u} (s : List α) : seqPermitted s [] :=
  (seqPermitted_iff_isPrefix s []).mpr (List.nil_prefix)

/-- A permitted visited sequence `v` equals `s.take v.length`. -/
theorem eq_take_of_seqPermitted {α : Type u} {s v : List α} (h : seqPermitted s v) :
    v = s.take v.length := by
  obtain ⟨t, rfl⟩ := (seqPermitted_iff_isPrefix s v).mp h
  simp only [List.take_left]

/-- A permitted and complete sequence equals `s`. -/
theorem eq_of_seqPermitted_complete {α : Type u} {s v : List α}
    (hp : seqPermitted s v) (hc : seqComplete s v) : v = s := by
  have htake := eq_take_of_seqPermitted hp
  rw [htake, hc, List.take_length]

/-- Literal display-equation version of `permitted` from `main.tex:624`, with inclusive upper
bound `0 ≤ i ≤ ||v||` instead of strict `0 ≤ i < ||v||`. -/
def seqPermittedLiteral {α : Type u} (s v : List α) : Prop :=
  v.length ≤ s.length ∧ ∀ i, i ≤ v.length → v[i]? = s[i]?

/-- **Formalization Note Counterexample (`main.tex:624`)**:
under the literal inclusive bound `0 ≤ i ≤ ||v||`, the empty initial visited sequence `[]` is
not permitted for any nonempty sequence `s` (at `i = 0`, `v[0]? = none ≠ some x = s[0]?`).
The paper itself uses the sharp strict bound `0 ≤ i < ||v||` in `main.tex:819, 968, 1215`. -/
theorem not_seqPermittedLiteral_nil_of_nonempty {α : Type u} {s : List α} (hs : s ≠ []) :
    ¬ seqPermittedLiteral s [] := by
  intro ⟨_, hget⟩
  cases s with
  | nil => exact hs rfl
  | cons x rest =>
    have h0 := hget 0 (le_refl 0)
    simp only [List.getElem?_nil, List.getElem?_cons_zero] at h0
    cases h0

/-- Concrete counterexample for `main.tex:624` on `s = [1] : List ℤ`. -/
theorem seqPermittedLiteral_counterexample : ¬ seqPermittedLiteral ([1] : List ℤ) [] :=
  not_seqPermittedLiteral_nil_of_nonempty (by decide)

/-! ### Section 3: Motivating Example — `sum_recursive` and `sum_cycle` (`main.tex:661-721`) -/

/-- Half-open range sum `∑ i ∈ [lower, upper), s[i]` matching Why3's `int.Sum.sum`
(`main.tex:682, 701, 712, 854-856`). -/
def seqRangeSum (s : List ℤ) (lower upper : ℕ) : ℤ :=
  ∑ i ∈ Finset.Ico lower upper, s.getD i 0

/-- Stepping the upper bound of `seqRangeSum` by one adds `s.getD n 0`. -/
theorem seqRangeSum_succ_right (s : List ℤ) {lower n : ℕ} (h : lower ≤ n) :
    seqRangeSum s lower (n + 1) = seqRangeSum s lower n + s.getD n 0 := by
  simp only [seqRangeSum, Finset.sum_Ico_succ_top h]

/-- `seqRangeSum s 0 n` agrees with `(s.take n).sum` for all `n ≤ s.length`. -/
theorem seqRangeSum_zero_eq_take_sum (s : List ℤ) :
    ∀ n ≤ s.length, seqRangeSum s 0 n = (s.take n).sum := by
  intro n
  induction n with
  | zero =>
    intro _
    simp only [seqRangeSum, Finset.Ico_self, Finset.sum_empty, List.take_zero, List.sum_nil]
  | succ k ih =>
    intro hk
    have hklt : k < s.length := Nat.lt_of_succ_le hk
    rw [seqRangeSum_succ_right s (Nat.zero_le k), ih (Nat.le_of_lt hklt)]
    have htake : s.take (k + 1) = s.take k ++ [s[k]] :=
      List.take_add_one.trans (by simp [List.getElem?_eq_getElem hklt])
    rw [htake, List.sum_append, List.sum_cons, List.sum_nil, add_zero]
    simp only [List.getD, List.getElem?_eq_getElem hklt, Option.getD_some]

/-- Full range sum `seqRangeSum s 0 s.length` equals `s.sum`. -/
theorem seqRangeSum_zero_length (s : List ℤ) : seqRangeSum s 0 s.length = s.sum := by
  simpa only [List.take_length] using seqRangeSum_zero_eq_take_sum s s.length (le_refl _)

/-- Recursive sequence summation `sum_recursive` (`main.tex:676-682`), decreasing on `upper`. -/
def sumRecursive (s : List ℤ) (lower : ℕ) : ℕ → ℤ
  | 0 => 0
  | n + 1 =>
    if n + 1 ≤ lower then 0
    else s.getD n 0 + sumRecursive s lower n

/-- **Correctness of `sum_recursive`** (`main.tex:679-682`):
for `lower ≤ upper ≤ s.length`, `sumRecursive s lower upper = seqRangeSum s lower upper`. -/
theorem sumRecursive_eq_seqRangeSum (s : List ℤ) (lower : ℕ) :
    ∀ upper, lower ≤ upper → upper ≤ s.length →
      sumRecursive s lower upper = seqRangeSum s lower upper := by
  intro upper
  induction upper with
  | zero =>
    intro hle _
    have hl0 : lower = 0 := Nat.eq_zero_of_le_zero hle
    subst hl0
    simp only [sumRecursive, seqRangeSum, Finset.Ico_self, Finset.sum_empty]
  | succ n ih =>
    intro hle hlen
    dsimp only [sumRecursive]
    by_cases hcond : n + 1 ≤ lower
    · have heq : lower = n + 1 := Nat.le_antisymm hle hcond
      subst heq
      simp only [hcond, ite_true, seqRangeSum, Finset.Ico_self, Finset.sum_empty]
    · have hln : lower ≤ n := by omega
      simp only [hcond, ite_false]
      rw [ih hln (Nat.le_of_lt (Nat.lt_of_succ_le hlen)),
        seqRangeSum_succ_right s hln, add_comm]

/-- Full `sumRecursive s 0 s.length` equals `s.sum`. -/
theorem sumRecursive_full_eq_sum (s : List ℤ) : sumRecursive s 0 s.length = s.sum := by
  rw [sumRecursive_eq_seqRangeSum s 0 s.length (Nat.zero_le _) (le_refl _),
    seqRangeSum_zero_length]

/-- Loop body of imperative `sum_cycle` (`main.tex:690-713`), decreasing on `s.length - index`. -/
def sumCycleLoop (s : List ℤ) (index : ℕ) (acc : ℤ) : ℤ :=
  if index < s.length then
    sumCycleLoop s (index + 1) (acc + s.getD index 0)
  else
    acc
termination_by s.length - index

/-- Imperative `sum_cycle` (`main.tex:690-713`). -/
def sumCycle (s : List ℤ) : ℤ :=
  sumCycleLoop s 0 0

/-- Loop invariant for `sumCycleLoop` (`main.tex:700-701`):
`index ≤ s.length ∧ acc = seqRangeSum s 0 index` implies the loop returns
`seqRangeSum s 0 s.length`. -/
theorem sumCycleLoop_invariant (s : List ℤ) :
    ∀ (k index : ℕ) (acc : ℤ),
      s.length - index = k → index ≤ s.length → acc = seqRangeSum s 0 index →
      sumCycleLoop s index acc = seqRangeSum s 0 s.length := by
  intro k
  induction k with
  | zero =>
    intro index acc hsub hle hacc
    have heq : index = s.length := by omega
    subst heq
    rw [sumCycleLoop]
    simp only [lt_irrefl, ite_false, hacc]
  | succ m ih =>
    intro index acc hsub hle hacc
    have hlt : index < s.length := by omega
    rw [sumCycleLoop]
    simp only [hlt, ite_true]
    refine ih (index + 1) (acc + s.getD index 0) (by omega) (Nat.succ_le_of_lt hlt) ?_
    rw [hacc, seqRangeSum_succ_right s (Nat.zero_le index)]

/-- **Correctness of `sum_cycle`** (`main.tex:711-713`): `sumCycle s = seqRangeSum s 0 s.length`. -/
theorem sumCycle_eq_seqRangeSum (s : List ℤ) :
    sumCycle s = seqRangeSum s 0 s.length :=
  sumCycleLoop_invariant s s.length 0 0 (Nat.sub_zero _) (Nat.zero_le _) (by
    simp only [seqRangeSum, Finset.Ico_self, Finset.sum_empty])

/-- `sumCycle s` equals `s.sum`, agreeing with `sumRecursive s 0 s.length`. -/
theorem sumCycle_eq_sum (s : List ℤ) : sumCycle s = s.sum :=
  (sumCycle_eq_seqRangeSum s).trans (seqRangeSum_zero_length s)

/-- Equivalence of recursive and cycle-based summation (`main.tex:676-713`). -/
theorem sumRecursive_eq_sumCycle (s : List ℤ) :
    sumRecursive s 0 s.length = sumCycle s :=
  (sumRecursive_full_eq_sum s).trans (sumCycle_eq_sum s).symm

/-! ### Section 4: Sequence Cursor and `sum_cursor` (`main.tex:812-870`) -/

/-- Gospel `fold` interface declaration for sequences (`main.tex:953-978, 1212-1217`). -/
def seqFoldDecl (α : Type u) : FoldDecl (List α) α where
  permitted := seqPermitted
  complete := seqComplete

/-- Sequence cursor specification created by `Fold.create s` (`main.tex:816-821`). -/
def seqCursorSpec {α : Type u} (s : List α) : CursorSpec α :=
  (seqFoldDecl α).translate s

/-- `seqCursorSpec s` permits `v` iff `seqPermitted s v`. -/
@[simp]
theorem seqCursorSpec_permitted_iff {α : Type u} (s v : List α) :
    (seqCursorSpec s).permitted v ↔ seqPermitted s v := by
  simp only [seqCursorSpec, FoldDecl.translate_permitted, seqFoldDecl]

/-- `seqCursorSpec s` completes at `v` iff `seqComplete s v`. -/
@[simp]
theorem seqCursorSpec_complete_iff {α : Type u} (s v : List α) :
    (seqCursorSpec s).complete v ↔ seqComplete s v := by
  simp only [seqCursorSpec, FoldDecl.translate_complete, seqFoldDecl]

/-- `seqCursorSpec s` satisfies `Progress`, so its transition system is `Total`. -/
theorem seqCursorSpec_progress {α : Type u} (s : List α) : (seqCursorSpec s).Progress := by
  rw [CursorSpec.progress_iff]
  intro v hp hnc
  rw [seqCursorSpec_permitted_iff] at hp
  rw [seqCursorSpec_complete_iff] at hnc
  obtain ⟨t, hcat⟩ := (seqPermitted_iff_isPrefix s v).mp hp
  cases t with
  | nil =>
    rw [List.append_nil] at hcat
    exact absurd (congrArg List.length hcat) hnc
  | cons x rest =>
    refine ⟨x, (seqCursorSpec_permitted_iff s (v ++ [x])).mpr ?_⟩
    exact (seqPermitted_iff_isPrefix s (v ++ [x])).mpr ⟨rest, by
      simpa only [List.append_assoc, List.singleton_append] using hcat⟩

/-- Total `StateTransitionSpec` instance for `seqCursorSpec s`. -/
instance instTotalSeqCursor {α : Type u} (s : List α) :
    (seqCursorSpec s).toStateTransitionSpec.Total :=
  (seqCursorSpec s).total_of_progress (seqCursorSpec_progress s)

/-- Sequence convergence measure `||s|| - ||v||` is a valid termination variant
(`main.tex:842, 1031, 1235`). -/
theorem seqCursorSpec_isVariant {α : Type u} (s : List α) :
    (seqCursorSpec s).IsVariant (fun v => s.length - v.length) := by
  rw [CursorSpec.isVariant_iff]
  intro v x _ _ hp'
  rw [seqCursorSpec_permitted_iff] at hp'
  have hle' : (v ++ [x]).length ≤ s.length := hp'.1
  rw [List.length_append, List.length_singleton] at hle' ⊢
  omega

/-- Deterministic uniqueness of sequence traversal: `xs` conforms to `seqCursorSpec s` iff `xs = s`.
-/
theorem seqCursorSpec_conformingList_iff {α : Type u} (s xs : List α) :
    (seqCursorSpec s).ConformingList xs ↔ xs = s := by
  constructor
  · intro hconf
    have hp : seqPermitted s xs :=
      (seqCursorSpec_permitted_iff s xs).mp ((seqCursorSpec s).permitted_of_conformingList hconf)
    have hc : seqComplete s xs :=
      (seqCursorSpec_complete_iff s xs).mp (((seqCursorSpec s).conformingList_iff xs).mp hconf).2.2
    exact eq_of_seqPermitted_complete hp hc
  · intro hxs
    subst xs
    refine ((seqCursorSpec s).conformingList_iff s).mpr ⟨?_, ?_, ?_⟩
    · intro i _
      exact (seqCursorSpec_permitted_iff s (s.take i)).mpr
        ((seqPermitted_iff_isPrefix s (s.take i)).mpr (List.take_prefix i s))
    · intro i hi
      rw [seqCursorSpec_complete_iff]
      change (s.take i).length ≠ s.length
      rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
      omega
    · exact (seqCursorSpec_complete_iff s s).mpr rfl

/-- Concrete `StateTransitionImpl` for `seqCursorSpec s`. -/
def seqCursorImpl {α : Type u} (s : List α) :
    StateTransitionImpl (seqCursorSpec s).toStateTransitionSpec
      (listCursorExec (seqCursorSpec s)) :=
  listCursorImpl (seqCursorSpec s) ((seqCursorSpec_conformingList_iff s s).mpr rfl)

/-- Unfolded cursor client for `sum_cursor` (`main.tex:837-850`). -/
@[expose] def sumCursorClient (s : List ℤ) :
    (seqCursorSpec s).toStateTransitionSpec.Client ℤ :=
  cursorFoldClient (seqCursorSpec s) (· + ·) (s.length + 1) 0

/-- **Verification of `sum_cursor`** (`main.tex:837-850`):
using exact loop invariant `acc = seqRangeSum v 0 v.length` (`main.tex:843`) and variant
`s.length - v.length` (`main.tex:842`), `sumCursorClient s` establishes
`res = seqRangeSum s 0 s.length ∧ s'.visited = s` (and hence `res = s.sum`). -/
theorem sumCursor_hoare (s : List ℤ) :
    (seqCursorSpec s).toStateTransitionSpec.Hoare
      (fun st => st.visited = [])
      (sumCursorClient s)
      (fun res st' => res = seqRangeSum s 0 s.length ∧ res = s.sum ∧ st'.visited = s) := by
  have hmain : (seqCursorSpec s).toStateTransitionSpec.Hoare
      (fun st => st.visited = [])
      (sumCursorClient s)
      (fun res st' =>
        res = seqRangeSum st'.visited 0 st'.visited.length ∧ (seqCursorSpec s).complete st'.visited)
      := by
    refine cursorFold_from_init_hoare (seqCursorSpec s) (· + ·) 0
      (fun a v => a = seqRangeSum v 0 v.length) (fun v => s.length - v.length)
      (seqCursorSpec_isVariant s) ?_ ?_
    · simp only [List.length_nil, seqRangeSum, Finset.Ico_self, Finset.sum_empty]
    · intro a v x _ _ _ ha
      rw [ha, seqRangeSum_zero_length, List.length_append, List.length_singleton]
      rw [seqRangeSum_zero_eq_take_sum (v ++ [x]) (v.length + 1)
        (by simp only [List.length_append, List.length_singleton]; exact le_refl _)]
      have hlen : v.length + 1 = (v ++ [x]).length := by
        simp only [List.length_append, List.length_singleton]
      rw [hlen, List.take_length, List.sum_append, List.sum_singleton]
  refine StateTransitionSpec.Hoare.consequence hmain (fun _ h => h) ?_
  intro res st' ⟨hres, hc⟩
  have hvis : st'.visited = s :=
    eq_of_seqPermitted_complete
      ((seqCursorSpec_permitted_iff s st'.visited).mp st'.permitted_visited)
      ((seqCursorSpec_complete_iff s st'.visited).mp hc)
  rw [hvis] at hres
  exact ⟨hres, hres.trans (seqRangeSum_zero_length s), hvis⟩

/-- Transporting `sumCursor_hoare` through the concrete implementation `seqCursorImpl s` via
`StateTransitionSpec.Hoare.realize`. -/
theorem sumCursor_realize (s : List ℤ) {res : ℤ} {c' : List ℤ × List ℤ}
    {traces : List PUnit}
    (he : Executes (listCursorExec (seqCursorSpec s)) (sumCursorClient s) ([], s) res c' traces) :
    res = seqRangeSum s 0 s.length ∧ res = s.sum := by
  let st₀ : CursorState (seqCursorSpec s) :=
    CursorState.init ((seqCursorSpec_permitted_iff s []).mpr (seqPermitted_nil s))
  have hrep : (seqCursorImpl s).rep st₀ ([], s) :=
    (listCursorImpl_rep _ _ _ _).mpr ⟨CursorState.visited_init _, rfl⟩
  obtain ⟨st', _, hres, hsum, _⟩ :=
    StateTransitionSpec.Hoare.realize (seqCursorImpl s) (sumCursor_hoare s)
      (CursorState.visited_init _) hrep he
  exact ⟨hres, hsum⟩

/-! ### Sections 5 & 7 and Table 1: Higher-Order Sequence Clients -/

/-- Higher-order `sum_fold` (`main.tex:910, 1007, 1489`). -/
def sumFold (s : List ℤ) : ℤ :=
  s.foldl (· + ·) 0

/-- **Verification of `sum_fold`** (`main.tex:1007-1036, 1489`) via `foldCall_translate_sound`:
`sumFold s = seqRangeSum s 0 s.length = s.sum`. -/
theorem sumFold_eq_sum (s : List ℤ) :
    sumFold s = seqRangeSum s 0 s.length ∧ sumFold s = s.sum := by
  let call : FoldCall (List ℤ) ℤ ℤ :=
    { decl := seqFoldDecl ℤ
      col := s
      initAcc := 0
      consumer := (· + ·)
      inv := fun a v => a = seqRangeSum v 0 v.length
      convergence := fun col v => col.length - v.length }
  have hsound := foldCall_translate_sound call (seqCursorSpec_isVariant s)
    (by simp only [call, List.length_nil, seqRangeSum, Finset.Ico_self, Finset.sum_empty])
    (by
      intro a v x _ _ _ ha
      dsimp only [call] at ha ⊢
      rw [ha, seqRangeSum_zero_length, seqRangeSum_zero_length, List.sum_append,
        List.sum_singleton])
  have ⟨hres, _⟩ := hsound.2 s ((seqCursorSpec_conformingList_iff s s).mpr rfl)
  exact ⟨hres, hres.trans (seqRangeSum_zero_length s)⟩

/-- Higher-order `stack_of_seq` client (`main.tex:912-914, 1231-1237, 1491`), built directly on
upstream `Cslib.DataStructure.Queue.stack` and `cursorIterClient`. -/
@[expose] def stackOfSeqClient {α : Type} (s : List α) :
    (product (seqCursorSpec s).toStateTransitionSpec (Cslib.DataStructure.Queue.stack α)).Client
      PUnit :=
  cursorIterClient (seqCursorSpec s) (Cslib.DataStructure.Queue.stack α)
    (fun x => .liftBind (Cslib.DataStructure.Queue.StackOp.push x) fun _ => .pure PUnit.unit)
    (s.length + 1)

/-- **Verification of `stack_of_seq`** (`main.tex:1231-1247, 1491`):
using the paper's exact loop invariant `reverse stack = s[..||v||]` (`main.tex:1234`) and
variant `||s|| - ||v||` (`main.tex:1235`), iterating `Stack.push` over `s` starting from an
empty stack establishes `stack'.reverse = s` (`main.tex:1237`). -/
theorem stackOfSeq_hoare {α : Type} (s : List α) :
    (product (seqCursorSpec s).toStateTransitionSpec (Cslib.DataStructure.Queue.stack α)).Hoare
      (fun st => st.1.visited = [] ∧ st.2 = [])
      (stackOfSeqClient s)
      (fun _ st' => st'.2.reverse = s ∧ st'.1.visited = s) := by
  have hiter := cursorIter_hoare (seqCursorSpec s) (Cslib.DataStructure.Queue.stack α)
    (fun x => .liftBind (Cslib.DataStructure.Queue.StackOp.push x) fun _ => .pure PUnit.unit)
    (fun stack => stack = [])
    (fun v stack => stack.reverse = s.take v.length)
    (fun v => s.length - v.length)
    (seqCursorSpec_isVariant s)
    (fun _ he => by rw [he]; simp only [List.reverse_nil, List.length_nil, List.take_zero])
    (by
      intro v x hp _ hp'
      have hstepCall :
          (Cslib.DataStructure.Queue.stack α).Hoare
            (fun stack => stack.reverse = s.take v.length)
            (.liftBind (Cslib.DataStructure.Queue.StackOp.push x) .pure)
            (fun _ stack' => stack'.reverse = s.take (v ++ [x]).length) :=
        StateTransitionSpec.Hoare.call_ofFn (D := Cslib.DataStructure.Queue.stack α)
          (fun stack => stack.reverse = s.take v.length)
          (Cslib.DataStructure.Queue.StackOp.push x)
          (fun _ stack' => stack'.reverse = s.take (v ++ [x]).length)
          fun stack hinv => by
            refine ⟨trivial, ?_⟩
            change (x :: stack).reverse = s.take (v ++ [x]).length
            have hv : v = s.take v.length :=
              eq_take_of_seqPermitted ((seqCursorSpec_permitted_iff s v).mp hp)
            have hvx : v ++ [x] = s.take (v ++ [x]).length :=
              eq_take_of_seqPermitted ((seqCursorSpec_permitted_iff s (v ++ [x])).mp hp')
            rw [List.reverse_cons, hinv, ← hv, ← hvx]
      exact StateTransitionSpec.Hoare.bind hstepCall
        (fun _ => StateTransitionSpec.Hoare.pure _ PUnit.unit _ fun _ h => h))
  refine StateTransitionSpec.Hoare.consequence hiter (fun _ h => h) ?_
  intro _ st' ⟨hrev, hc⟩
  have hvis : st'.1.visited = s :=
    eq_of_seqPermitted_complete
      ((seqCursorSpec_permitted_iff s st'.1.visited).mp st'.1.permitted_visited)
      ((seqCursorSpec_complete_iff s st'.1.visited).mp hc)
  rw [hvis, List.take_length] at hrev
  exact ⟨hrev, hvis⟩

/-- Higher-order `queue_of_seq` client (`main.tex:1493, 1537-1539`), built directly on upstream
`Cslib.DataStructure.Queue.queue` and `cursorIterClient`. -/
@[expose] def queueOfSeqClient {α : Type} (s : List α) :
    (product (seqCursorSpec s).toStateTransitionSpec (Cslib.DataStructure.Queue.queue α)).Client
      PUnit :=
  cursorIterClient (seqCursorSpec s) (Cslib.DataStructure.Queue.queue α)
    (fun x => .liftBind (Cslib.DataStructure.Queue.QueueOp.enqueue x) fun _ => .pure PUnit.unit)
    (s.length + 1)

/-- **Verification of `queue_of_seq`** (`main.tex:1493, 1537-1539`):
enqueuing each element of `s` into an initially empty FIFO queue establishes `queue' = s`. -/
theorem queueOfSeq_hoare {α : Type} (s : List α) :
    (product (seqCursorSpec s).toStateTransitionSpec (Cslib.DataStructure.Queue.queue α)).Hoare
      (fun st => st.1.visited = [] ∧ st.2 = [])
      (queueOfSeqClient s)
      (fun _ st' => st'.2 = s ∧ st'.1.visited = s) := by
  have hiter := cursorIter_hoare (seqCursorSpec s) (Cslib.DataStructure.Queue.queue α)
    (fun x => .liftBind (Cslib.DataStructure.Queue.QueueOp.enqueue x) fun _ => .pure PUnit.unit)
    (fun q => q = [])
    (fun v q => q = s.take v.length)
    (fun v => s.length - v.length)
    (seqCursorSpec_isVariant s)
    (fun _ he => by rw [he]; simp only [List.length_nil, List.take_zero])
    (by
      intro v x hp _ hp'
      have hstepCall :
          (Cslib.DataStructure.Queue.queue α).Hoare
            (fun q => q = s.take v.length)
            (.liftBind (Cslib.DataStructure.Queue.QueueOp.enqueue x) .pure)
            (fun _ q' => q' = s.take (v ++ [x]).length) :=
        StateTransitionSpec.Hoare.call_ofFn (D := Cslib.DataStructure.Queue.queue α)
          (fun q => q = s.take v.length)
          (Cslib.DataStructure.Queue.QueueOp.enqueue x)
          (fun _ q' => q' = s.take (v ++ [x]).length)
          fun q hinv => by
            refine ⟨trivial, ?_⟩
            change q ++ [x] = s.take (v ++ [x]).length
            have hv : v = s.take v.length :=
              eq_take_of_seqPermitted ((seqCursorSpec_permitted_iff s v).mp hp)
            have hvx : v ++ [x] = s.take (v ++ [x]).length :=
              eq_take_of_seqPermitted ((seqCursorSpec_permitted_iff s (v ++ [x])).mp hp')
            rw [hinv, ← hv, ← hvx]
      exact StateTransitionSpec.Hoare.bind hstepCall
        (fun _ => StateTransitionSpec.Hoare.pure _ PUnit.unit _ fun _ h => h))
  refine StateTransitionSpec.Hoare.consequence hiter (fun _ h => h) ?_
  intro _ st' ⟨hq, hc⟩
  have hvis : st'.1.visited = s :=
    eq_of_seqPermitted_complete
      ((seqCursorSpec_permitted_iff s st'.1.visited).mp st'.1.permitted_visited)
      ((seqCursorSpec_complete_iff s st'.1.visited).mp hc)
  rw [hvis, List.take_length] at hq
  exact ⟨hq, hvis⟩

/-- Higher-order `gt_seq` client (`main.tex:1499, 1540-1541`): filters elements strictly greater
than threshold `t` and returns the resulting count. -/
@[expose] def gtSeqClient (t : ℤ) (s : List ℤ) :
    (seqCursorSpec s).toStateTransitionSpec.Client ℕ :=
  (cursorFilterClient (seqCursorSpec s) (fun x => decide (t < x)) (s.length + 1)).bind fun ys =>
    .pure ys.length

/-- **Verification of `gt_seq`** (`main.tex:1499, 1540-1541`):
filtering elements strictly above `t` and taking the length equals
`s.countP (fun x ↦ decide (t < x))`. -/
theorem gtSeq_hoare (t : ℤ) (s : List ℤ) :
    (seqCursorSpec s).toStateTransitionSpec.Hoare
      (fun st => st.visited = [])
      (gtSeqClient t s)
      (fun n st' => n = s.countP (fun x => decide (t < x)) ∧ st'.visited = s) := by
  have hfilt := cursorFilter_hoare (seqCursorSpec s) (fun x => decide (t < x))
    (fun v => s.length - v.length) (seqCursorSpec_isVariant s)
  refine StateTransitionSpec.Hoare.bind hfilt fun ys => ?_
  refine StateTransitionSpec.Hoare.pure _ ys.length _ ?_
  intro st' ⟨hys, hc⟩
  have hvis : st'.visited = s :=
    eq_of_seqPermitted_complete
      ((seqCursorSpec_permitted_iff s st'.visited).mp st'.permitted_visited)
      ((seqCursorSpec_complete_iff s st'.visited).mp hc)
  exact ⟨by rw [hys, hvis, List.countP_eq_length_filter], hvis⟩

/-- Higher-order `counter_filter_seq` client (`main.tex:1501, 1542-1545`): filters positive
integers while incrementing a mutable counter reference on every visited element. -/
@[expose] def counterFilterSeqClient (s : List ℤ) :
    (product (seqCursorSpec s).toStateTransitionSpec counterSpec.{0}).Client (List ℤ) :=
  statefulCursorFilterClient (seqCursorSpec s) counterSpec.{0}
    (fun x => .liftBind CounterOp.inc fun _ => .pure (decide (0 < x)))
    (s.length + 1)

/-- **Verification of `counter_filter_seq`** (`main.tex:1501, 1542-1545`):
returns `s.filter (fun x ↦ decide (0 < x))` and increments the counter to `s.length`. -/
theorem counterFilterSeq_hoare (s : List ℤ) :
    (product (seqCursorSpec s).toStateTransitionSpec counterSpec.{0}).Hoare
      (fun st => st.1.visited = [] ∧ st.2.down = 0)
      (counterFilterSeqClient s)
      (fun res st' =>
        res = s.filter (fun x => decide (0 < x)) ∧
        st'.2.down = s.length ∧ st'.1.visited = s) := by
  have hmain := statefulCursorFold_from_init_hoare (seqCursorSpec s) counterSpec.{0}
    (fun acc x =>
      (PFunctor.FreeM.liftBind (P := counterSpec.{0}.signature) CounterOp.inc
        fun _ => .pure (decide (0 < x))).bind fun b =>
        .pure (if b then acc ++ [x] else acc))
    [] (fun c => c.down = 0)
    (fun acc v c => acc = v.filter (fun x => decide (0 < x)) ∧ c.down = v.length)
    (fun v => s.length - v.length)
    (seqCursorSpec_isVariant s)
    (fun _ hc0 => ⟨rfl, hc0⟩)
    (by
      intro acc v x _ _ _
      have hinc : counterSpec.{0}.Hoare
          (fun c => acc = v.filter (fun y => decide (0 < y)) ∧ c.down = v.length)
          (.liftBind CounterOp.inc .pure)
          (fun _ c' =>
            acc = v.filter (fun y => decide (0 < y)) ∧ c'.down = (v ++ [x]).length) :=
        counterSpec_hoare_inc _ _ fun c ⟨hacc, hlen⟩ =>
          ⟨hacc, by simp only [hlen, List.length_append, List.length_singleton]⟩
      have hpred : counterSpec.{0}.Hoare
          (fun c => acc = v.filter (fun y => decide (0 < y)) ∧ c.down = v.length)
          (.liftBind CounterOp.inc fun _ => .pure (decide (0 < x)))
          (fun b c' =>
            b = decide (0 < x) ∧
            acc = v.filter (fun y => decide (0 < y)) ∧ c'.down = (v ++ [x]).length) :=
        StateTransitionSpec.Hoare.bind hinc fun _ =>
          StateTransitionSpec.Hoare.pure _ (decide (0 < x)) _ fun _ h => ⟨rfl, h⟩
      refine StateTransitionSpec.Hoare.bind hpred fun b =>
        StateTransitionSpec.Hoare.pure _ (if b then acc ++ [x] else acc) _ ?_
      intro c' ⟨hb, hacc, hlen⟩
      refine ⟨?_, hlen⟩
      rw [hb, hacc, List.filter_append, List.filter_cons, List.filter_nil]
      cases decide (0 < x) with
      | true => simp only [ite_true]
      | false => simp only [Bool.false_eq_true, ite_false, List.append_nil])
  refine StateTransitionSpec.Hoare.consequence hmain (fun _ h => h) ?_
  intro res st' ⟨⟨hres, hcnt⟩, hc⟩
  have hvis : st'.1.visited = s :=
    eq_of_seqPermitted_complete
      ((seqCursorSpec_permitted_iff s st'.1.visited).mp st'.1.permitted_visited)
      ((seqCursorSpec_complete_iff s st'.1.visited).mp hc)
  rw [hvis] at hres hcnt
  exact ⟨hres, hcnt, hvis⟩

/-- Higher-order `counter_map_seq` client (`main.tex:1503, 1542-1545`): increments each element
of `s` by `1` while incrementing a mutable counter reference on every visited element. -/
@[expose] def counterMapSeqClient (s : List ℤ) :
    (product (seqCursorSpec s).toStateTransitionSpec counterSpec.{0}).Client (List ℤ) :=
  statefulCursorMapClient (seqCursorSpec s) counterSpec.{0}
    (fun x => .liftBind CounterOp.inc fun _ => .pure (x + 1))
    (s.length + 1)

/-- **Verification of `counter_map_seq`** (`main.tex:1503, 1542-1545`):
returns `s.map (· + 1)` and increments the counter to `s.length`. -/
theorem counterMapSeq_hoare (s : List ℤ) :
    (product (seqCursorSpec s).toStateTransitionSpec counterSpec.{0}).Hoare
      (fun st => st.1.visited = [] ∧ st.2.down = 0)
      (counterMapSeqClient s)
      (fun res st' =>
        res = s.map (· + 1) ∧ st'.2.down = s.length ∧ st'.1.visited = s) := by
  have hmain := statefulCursorFold_from_init_hoare (seqCursorSpec s) counterSpec.{0}
    (fun acc x =>
      (PFunctor.FreeM.liftBind (P := counterSpec.{0}.signature) CounterOp.inc
        fun _ => .pure (x + 1)).bind fun y =>
        .pure (acc ++ [y]))
    [] (fun c => c.down = 0)
    (fun acc v c => acc = v.map (· + 1) ∧ c.down = v.length)
    (fun v => s.length - v.length)
    (seqCursorSpec_isVariant s)
    (fun _ hc0 => ⟨rfl, hc0⟩)
    (by
      intro acc v x _ _ _
      have hinc : counterSpec.{0}.Hoare
          (fun c => acc = v.map (· + 1) ∧ c.down = v.length)
          (.liftBind CounterOp.inc .pure)
          (fun _ c' => acc = v.map (· + 1) ∧ c'.down = (v ++ [x]).length) :=
        counterSpec_hoare_inc _ _ fun c ⟨hacc, hlen⟩ =>
          ⟨hacc, by simp only [hlen, List.length_append, List.length_singleton]⟩
      have hmap : counterSpec.{0}.Hoare
          (fun c => acc = v.map (· + 1) ∧ c.down = v.length)
          (.liftBind CounterOp.inc fun _ => .pure (x + 1))
          (fun y c' =>
            y = x + 1 ∧ acc = v.map (· + 1) ∧ c'.down = (v ++ [x]).length) :=
        StateTransitionSpec.Hoare.bind hinc fun _ =>
          StateTransitionSpec.Hoare.pure _ (x + 1) _ fun _ h => ⟨rfl, h⟩
      refine StateTransitionSpec.Hoare.bind hmap fun y =>
        StateTransitionSpec.Hoare.pure _ (acc ++ [y]) _ ?_
      intro c' ⟨hy, hacc, hlen⟩
      exact ⟨by rw [hy, hacc, List.map_append, List.map_cons, List.map_nil], hlen⟩)
  refine StateTransitionSpec.Hoare.consequence hmain (fun _ h => h) ?_
  intro res st' ⟨⟨hres, hcnt⟩, hc⟩
  have hvis : st'.1.visited = s :=
    eq_of_seqPermitted_complete
      ((seqCursorSpec_permitted_iff s st'.1.visited).mp st'.1.permitted_visited)
      ((seqCursorSpec_complete_iff s st'.1.visited).mp hc)
  rw [hvis] at hres hcnt
  exact ⟨hres, hcnt, hvis⟩

/-! ### Non-Degenerate Concrete Witness -/

/-- Non-degenerate concrete witness on `s = [3, -1, 4, 2] : List ℤ`, inhabiting the initial
cursor state, conforming traversal, and exact numerical sum `8`. -/
theorem sequences_nonvacuity_witness :
    let s : List ℤ := [3, -1, 4, 2]
    (seqCursorSpec s).ConformingList s ∧
    sumRecursive s 0 s.length = 8 ∧
    sumCycle s = 8 ∧
    sumFold s = 8 := by
  refine ⟨(seqCursorSpec_conformingList_iff [3, -1, 4, 2] [3, -1, 4, 2]).mpr rfl, ?_, ?_, ?_⟩
  · rw [sumRecursive_full_eq_sum]; decide
  · rw [sumCycle_eq_sum]; decide
  · rw [(sumFold_eq_sum _).2]; decide

end Papers.arxiv_2506_20310

end
