module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivor van der Hoog, Eva Rotenberg, Daniel
   Rutschmann, "Simpler Universally Optimal Dijkstra", arXiv:2504.17327,
   https://arxiv.org/abs/2504.17327. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.WithBot
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Order.Lattice.Nat

/-!
# Working-Set Size, Timestamps, and the Suffix-Minimum Bitstring `S_M`

Formalizes:
1. Iacono's working-set size `φ(x_i)` (Definition `\ref{def:working_set_size}`, `main.tex:263-271`)
   and its relation `φ(x_i) ≤ b_i - a_i` to heap timestamps (`main.tex:291-294`).
2. The suffix-minimum bitstring `S_M` (`main.tex:331-332`, `main.tex:367-390`) where
   `S_M[j] = true ↔ ∀ k > j, M[j] ≤ M[k]`, together with its word-RAM bitstring primitives
   (`leftmostOne`, `nextOneAfter`, `prevOneBefore`), the `Push` meld update, the `DecreaseKey`
   right-to-left clearing loop `clearPrevOnes`, and the `Pop` top-down refresh loop
   `refreshSuffixDownFrom`.

## Main definitions

* `Papers.arxiv_2504_17327.HeapOp`: heap operation trace entries (`push`, `decreaseKey`, `pop`).
* `Papers.arxiv_2504_17327.workingSet`, `workingSetSize`: working set `W(x_i, t)` and
  working-set size `φ(x_i)` (`main.tex:263-271`).
* `Papers.arxiv_2504_17327.SuffixMinInv`: invariant `S_M[j] = true ↔ ∀ k > j, M[j] ≤ M[k]`.
* `Papers.arxiv_2504_17327.leftmostOne`, `nextOneAfter`, `prevOneBefore`, `updateBitAt`,
  `clearPrevOnes`, `refreshSuffixDownFrom`.

## Main results

* `Papers.arxiv_2504_17327.workingSetSize_le_timestampDiff`: `φ(x_i) ≤ b_i - a_i`.
* `Papers.arxiv_2504_17327.leftmostOne_global_min`: the leftmost `1`-bit of `S_M` locates the
  global minimum bucket (`main.tex:385-386`).
* `Papers.arxiv_2504_17327.clearPrevOnes_spec`: correctness and exact popcount-drop payment
  for `DecreaseKey` (`main.tex:378-381`).
* `Papers.arxiv_2504_17327.refreshSuffixDownFrom_spec`: correctness and `O(j + 1)` cost for
  `Pop` (`main.tex:388-389`).
-/

public section

namespace Papers.arxiv_2504_17327

universe u v

/-! ## Working-set size and timestamp traces (`main.tex:263-294`) -/

section WorkingSet

variable {α : Type u} {K : Type v}

/-- An operation in a heap execution trace. -/
inductive HeapOp (α : Type u) (K : Type v) : Type (max u v)
  | push (x : α) (k : K) : HeapOp α K
  | decreaseKey (x : α) (k : K) : HeapOp α K
  | pop (x : α) : HeapOp α K

/-- Predicate testing whether a heap operation is a `Push`. -/
def HeapOp.isPush : HeapOp α K → Bool
  | .push _ _ => true
  | _ => false

/-- Number of `Push` operations strictly before step index `s` in trace `ops`
(the time counter `t` of `main.tex:291-294`). -/
def traceTime (ops : List (HeapOp α K)) (s : ℕ) : ℕ :=
  (ops.take s).countP HeapOp.isPush

/-- A heap trace where each element is pushed at most once and popped at most once after push. -/
structure ValidHeapTrace (ops : List (HeapOp α K)) : Prop where
  /-- Each element is pushed at most once. -/
  push_unique : ∀ s₁ s₂ (h₁ : s₁ < ops.length) (h₂ : s₂ < ops.length) x k₁ k₂,
    ops[s₁] = .push x k₁ → ops[s₂] = .push x k₂ → s₁ = s₂
  /-- Each element is popped at most once. -/
  pop_unique : ∀ s₁ s₂ (h₁ : s₁ < ops.length) (h₂ : s₂ < ops.length) x,
    ops[s₁] = .pop x → ops[s₂] = .pop x → s₁ = s₂
  /-- Every popped element was pushed at an earlier step. -/
  pop_after_push : ∀ s₂ (h₂ : s₂ < ops.length) x, ops[s₂] = .pop x →
    ∃ s₁, ∃ (h₁ : s₁ < s₂), ∃ k, ops[s₁]'(by omega) = .push x k

/-- Whether element `y` was pushed at step `s_y` in `ops`. -/
def PushedAt (ops : List (HeapOp α K)) (y : α) (s : ℕ) : Prop :=
  ∃ (h : s < ops.length) (k : K), ops[s] = .push y k

/-- Whether element `y` was popped strictly before step `t` in `ops`. -/
def PoppedBefore (ops : List (HeapOp α K)) (y : α) (t : ℕ) : Prop :=
  ∃ (s : ℕ) (h : s < ops.length), s < t ∧ ops[s] = .pop y

/-- Working set `W(x, t)` (`main.tex:266-268`): the set of elements `y` pushed at or after `x`'s
push step `s_push`, pushed by step `t`, and not popped strictly before step `t`
(so `x ∈ W(x, t)` for `s_push ≤ t ≤ s_pop`). -/
noncomputable def workingSet (ops : List (HeapOp α K)) (s_push t : ℕ) : Finset α := by
  classical
  let idxs := (Finset.Icc s_push t).filter (fun s ↦ s < ops.length)
  exact idxs.biUnion fun s ↦
    if hs : s < ops.length then
      match ops[s] with
      | .push y _ => if PoppedBefore ops y t then ∅ else {y}
      | _ => ∅
    else ∅

/-- Iacono's working-set size `φ(x)` (`main.tex:263-271`): maximum of `|W(x, t)|` over all steps
`t` between pushing `x` (`s_push`) and popping `x` (`s_pop`). -/
noncomputable def workingSetSize (ops : List (HeapOp α K)) (s_push s_pop : ℕ) : ℕ :=
  (Finset.Icc s_push s_pop).sup fun t ↦ (workingSet ops s_push t).card

/-- Every element in `W(x, t)` (for `s_push ≤ t ≤ s_pop`) corresponds to a distinct `Push` step in
`[s_push, s_pop)`, so `|W(x, t)| ≤ traceTime ops s_pop - traceTime ops s_push`
(`φ(x_i) ≤ b_i - a_i`). -/
theorem workingSet_card_le_timestampDiff {ops : List (HeapOp α K)}
    {s_push s_pop t : ℕ} (hpop_lt : s_pop < ops.length)
    (hpop_op : ∃ x, ops[s_pop] = .pop x)
    (ht_ge : s_push ≤ t) (ht_le : t ≤ s_pop) :
    (workingSet ops s_push t).card ≤ traceTime ops s_pop - traceTime ops s_push := by
  classical
  let S_push := (Finset.Ico s_push s_pop).filter fun s ↦
    if hs : s < ops.length then (ops[s]).isPush = true else false
  have hcard_le : (workingSet ops s_push t).card ≤ S_push.card := by
    let f : ℕ → Finset α := fun s ↦
      if hs : s < ops.length then
        match ops[s] with
        | .push y _ => if PoppedBefore ops y t then ∅ else {y}
        | _ => ∅
      else ∅
    have hsub : workingSet ops s_push t ⊆ S_push.biUnion f := by
      intro y hy
      simp only [workingSet, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc] at hy
      obtain ⟨s, ⟨⟨hs1, hs2⟩, hslt⟩, hyf⟩ := hy
      simp only [hslt, ↓reduceDIte] at hyf
      cases hop : ops[s] with
      | push z k =>
        rw [hop] at hyf
        have hs_lt_pop : s < s_pop := by
          by_contra hge
          have hseq : s = s_pop := by omega
          subst hseq
          obtain ⟨x, hx⟩ := hpop_op
          rw [hx] at hop
          cases hop
        refine Finset.mem_biUnion.mpr ⟨s, ?_, ?_⟩
        · exact Finset.mem_filter.mpr
            ⟨Finset.mem_Ico.mpr ⟨hs1, hs_lt_pop⟩, by simp [hslt, hop, HeapOp.isPush]⟩
        · simpa only [f, hslt, ↓reduceDIte, hop] using hyf
      | decreaseKey _ _ => rw [hop] at hyf; simp at hyf
      | pop _ => rw [hop] at hyf; simp at hyf
    have hcard_bi : (S_push.biUnion f).card ≤ ∑ s ∈ S_push, (f s).card :=
      Finset.card_biUnion_le
    have hcard_one : ∀ s ∈ S_push, (f s).card ≤ 1 := by
      intro s _
      simp only [f]
      split_ifs with hs
      · cases ops[s] with
        | push y _ => dsimp only; split_ifs <;> simp
        | decreaseKey _ _ => simp
        | pop _ => simp
      · simp
    calc (workingSet ops s_push t).card
        ≤ (S_push.biUnion f).card := Finset.card_le_card hsub
      _ ≤ ∑ s ∈ S_push, (f s).card := hcard_bi
      _ ≤ ∑ _s ∈ S_push, 1 := Finset.sum_le_sum hcard_one
      _ = S_push.card := by simp
  -- Relate `S_push.card` to `traceTime ops s_pop - traceTime ops s_push`.
  have hcount_take : ∀ m ≤ ops.length,
      traceTime ops m = ((Finset.range m).filter fun s ↦
        if hs : s < ops.length then (ops[s]).isPush = true else false).card := by
    intro m hm
    induction m with
    | zero => simp [traceTime]
    | succ m ih =>
      have hm' : m < ops.length := by omega
      have htake : ops.take (m + 1) = ops.take m ++ [ops[m]] := List.take_succ_eq_append_getElem hm'
      rw [traceTime, htake, List.countP_append, List.countP_cons, List.countP_nil]
      rw [Finset.range_add_one, Finset.filter_insert]
      have hnotmem : m ∉ (Finset.range m).filter fun s ↦
          if hs : s < ops.length then (ops[s]).isPush = true else false := by
        simp
      have ih' := ih (by omega)
      rw [traceTime] at ih'
      rw [ih']
      cases hpush : (ops[m]).isPush
      · simp [hpush, hm']
      · simp [hpush, hm']
  have hdisj : Disjoint
      ((Finset.range s_push).filter fun s ↦
        if hs : s < ops.length then (ops[s]).isPush = true else false) S_push := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [S_push, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hs1 hs2
    omega
  have hunion : ((Finset.range s_push).filter fun s ↦
        if hs : s < ops.length then (ops[s]).isPush = true else false) ∪ S_push =
      (Finset.range s_pop).filter fun s ↦
        if hs : s < ops.length then (ops[s]).isPush = true else false := by
    ext s
    simp only [S_push, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩)
      · exact ⟨by omega, h2⟩
      · exact ⟨h2, h3⟩
    · rintro ⟨h1, h2⟩
      by_cases hlt : s < s_push
      · exact Or.inl ⟨hlt, h2⟩
      · exact Or.inr ⟨⟨by omega, h1⟩, h2⟩
  have hsum_card : traceTime ops s_push + S_push.card = traceTime ops s_pop := by
    rw [hcount_take s_push (by omega), hcount_take s_pop (by omega), ← hunion,
      Finset.card_union_of_disjoint hdisj]
  omega

/-- Working-set size is bounded above by the timestamp difference `b_i - a_i`. -/
theorem workingSetSize_le_timestampDiff {ops : List (HeapOp α K)}
    {s_push s_pop : ℕ} (hpop_lt : s_pop < ops.length)
    (hpop_op : ∃ x, ops[s_pop] = .pop x) :
    workingSetSize ops s_push s_pop ≤ traceTime ops s_pop - traceTime ops s_push := by
  unfold workingSetSize
  refine Finset.sup_le fun t ht ↦ ?_
  rw [Finset.mem_Icc] at ht
  exact workingSet_card_le_timestampDiff hpop_lt hpop_op ht.1 ht.2

/-- If `x` is pushed at `s_push` and popped at `s_pop > s_push`,
then `a_x < b_x` (`main.tex:293`). -/
theorem traceTime_lt_of_push_lt {ops : List (HeapOp α K)}
    {s_push s_pop : ℕ} (hpop_lt : s_pop < ops.length) (hlt : s_push < s_pop)
    {x : α} {k : K} (hpush : ops[s_push]'(by omega) = .push x k) :
    traceTime ops s_push < traceTime ops s_pop := by
  have h1 : traceTime ops (s_push + 1) = traceTime ops s_push + 1 := by
    unfold traceTime
    rw [List.take_succ_eq_append_getElem (by omega), List.countP_append, List.countP_cons,
      List.countP_nil, hpush]
    simp [HeapOp.isPush]
  have hmono : ∀ a b, a ≤ b → traceTime ops a ≤ traceTime ops b := by
    intro a b hab
    induction b with
    | zero =>
      have : a = 0 := by omega
      subst this; exact le_rfl
    | succ b ih =>
      by_cases heq : a = b + 1
      · subst heq; exact le_rfl
      · have ih' := ih (by omega)
        unfold traceTime at ih' ⊢
        by_cases hb : b < ops.length
        · rw [List.take_succ_eq_append_getElem hb, List.countP_append]
          omega
        · have htake : ops.take (b + 1) = ops.take b := by
            rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
          rw [htake]
          exact ih'
  have h2 := hmono (s_push + 1) s_pop (by omega)
  omega

end WorkingSet

/-! ## Suffix-minimum bitstring `S_M` (`main.tex:331-332`, `main.tex:367-390`) -/

section SuffixMinBitstring

variable {K : Type v} [LinearOrder K]

/-- Number of `true` bits (popcount) in a bitstring `S`. -/
def trueBits (S : List Bool) : ℕ :=
  S.count true

@[simp]
theorem trueBits_nil : trueBits [] = 0 := by rfl

@[simp]
theorem trueBits_singleton_true : trueBits [true] = 1 := by rfl

theorem trueBits_append (s₁ s₂ : List Bool) :
    trueBits (s₁ ++ s₂) = trueBits s₁ + trueBits s₂ := by
  simp [trueBits, List.count_append]

/-- Setting one bit in `S` from `false` to `true` increases `trueBits` by at most `1`, and
never increases it by more than `1`. -/
theorem trueBits_set_le (S : List Bool) (j : ℕ) (b : Bool) :
    trueBits (S.set j b) ≤ trueBits S + 1 := by
  induction S generalizing j with
  | nil => simp [trueBits]
  | cons x xs ih =>
    cases j with
    | zero =>
      simp only [List.set_cons_zero, trueBits, List.count_cons]
      cases x <;> cases b <;> simp only [beq_self_eq_true, Bool.false_eq_true,
        ↓reduceIte, beq_iff_eq] <;> omega
    | succ j =>
      simp only [List.set_cons_succ, trueBits, List.count_cons]
      have := ih j
      simp only [trueBits] at this
      omega

/-- Clearing a `true` bit at index `j` decreases `trueBits` by exactly `1`. -/
theorem trueBits_set_false_of_true {S : List Bool} {j : ℕ} (hj : j < S.length)
    (htrue : S[j] = true) :
    trueBits (S.set j false) + 1 = trueBits S := by
  induction S generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero] at htrue
      subst htrue
      simp [trueBits]
    | succ j =>
      simp only [List.getElem_cons_succ] at htrue
      simp only [List.length_cons] at hj
      have ih' := ih (by omega) htrue
      simp only [List.set_cons_succ, trueBits, List.count_cons] at ih' ⊢
      omega

/-- Suffix-minimum invariant for `S_M` (`main.tex:332`):
`S_M[j] = 1` iff for all `k > j`, `M[j] ≤ M[k]`. -/
structure SuffixMinInv (M : List (WithTop K)) (S : List Bool) : Prop where
  /-- Length matches `M`. -/
  length_eq : S.length = M.length
  /-- Bit `j` is `true` iff `M[j]` is a minimum over the suffix `j..M.length-1`. -/
  iff_min : ∀ j (hj : j < M.length),
    S[j]'(by rw [length_eq]; exact hj) = true ↔ ∀ k (hk : k < M.length), j < k → M[j] ≤ M[k]

/-- Leftmost `1`-bit of a bitstring (`O(1)` word-RAM `ctz` operation). -/
def leftmostOne : List Bool → Option ℕ
  | [] => none
  | true :: _ => some 0
  | false :: rest => (leftmostOne rest).map (· + 1)

theorem leftmostOne_eq_some {S : List Bool} {j : ℕ} (h : leftmostOne S = some j) :
    ∃ (hj : j < S.length), S[j] = true ∧ ∀ i (hi : i < j), S[i]'(by omega) = false := by
  induction S generalizing j with
  | nil => simp [leftmostOne] at h
  | cons b rest ih =>
    cases b with
    | true =>
      simp only [leftmostOne, Option.some.injEq] at h
      subst h
      exact ⟨by simp, rfl, fun _ hi ↦ by omega⟩
    | false =>
      simp only [leftmostOne, Option.map_eq_some_iff] at h
      obtain ⟨j', hj', rfl⟩ := h
      obtain ⟨hj'lt, htrue, hfalse⟩ := ih hj'
      refine ⟨by simp; omega, by simpa using htrue, fun i hi ↦ ?_⟩
      cases i with
      | zero => rfl
      | succ i' => exact hfalse i' (by omega)

theorem leftmostOne_eq_none_iff {S : List Bool} :
    leftmostOne S = none ↔ ∀ i (hi : i < S.length), S[i] = false := by
  induction S with
  | nil => simp [leftmostOne]
  | cons b rest ih =>
    cases b with
    | true =>
      simp only [leftmostOne, reduceCtorEq, false_iff, not_forall]
      exact ⟨0, by simp, by simp⟩
    | false =>
      simp only [leftmostOne, Option.map_eq_none_iff, ih]
      constructor
      · intro h i hi
        cases i with
        | zero => rfl
        | succ i' => exact h i' (by simp at hi; omega)
      · intro h i hi
        exact h (i + 1) (by simp; omega)

/-- Under `SuffixMinInv M S`, the leftmost `1`-bit of `S` identifies a global minimum of `M`
(`main.tex:385-386`). -/
theorem leftmostOne_global_min {M : List (WithTop K)} {S : List Bool}
    (hinv : SuffixMinInv M S) (hne : 0 < M.length) :
    ∃ (j : ℕ) (hj : j < M.length),
      leftmostOne S = some j ∧ ∀ k (hk : k < M.length), M[j] ≤ M[k] := by
  have hlen := hinv.length_eq
  have hlast_true : S[M.length - 1]'(by omega) = true :=
    (hinv.iff_min (M.length - 1) (by omega)).mpr (fun k hk hlt ↦ by omega)
  cases hlm : leftmostOne S with
  | none =>
    have hfalse := (leftmostOne_eq_none_iff.mp hlm) (M.length - 1) (by omega)
    rw [hlast_true] at hfalse
    cases hfalse
  | some j =>
    obtain ⟨hjS, hj_true, hj_prev⟩ := leftmostOne_eq_some hlm
    have hjM : j < M.length := by omega
    refine ⟨j, hjM, rfl, fun k hk ↦ ?_⟩
    by_cases hjk : j < k
    · exact (hinv.iff_min j hjM).mp hj_true k hk hjk
    · by_cases hjeq : j = k
      · subst hjeq; exact le_rfl
      · -- `k < j`: take min index in `Finset.range j` to contradict `M[k] < M[j]`.
        by_contra hnot
        have hlt : M[k] < M[j] := lt_of_not_ge hnot
        have hne_range : (Finset.range j).Nonempty := ⟨k, Finset.mem_range.mpr (by omega)⟩
        obtain ⟨k₀, hk₀_mem, hk₀_min⟩ :=
          Finset.exists_min_image (Finset.range j) (fun i ↦ M.getD i ⊤) hne_range
        have hk₀_lt : k₀ < j := Finset.mem_range.mp hk₀_mem
        have hk₀_M : k₀ < M.length := by omega
        have hk₀_le_k : M[k₀] ≤ M[k] := by
          have := hk₀_min k (Finset.mem_range.mpr (by omega))
          simpa [List.getD_eq_getElem?_getD, hk₀_M, hk] using this
        have hk₀_lt_j : M[k₀] < M[j] := lt_of_le_of_lt hk₀_le_k hlt
        have hk₀_true : S[k₀]'(by omega) = true := by
          refine (hinv.iff_min k₀ hk₀_M).mpr fun r hr hkr ↦ ?_
          by_cases hrj : r < j
          · have := hk₀_min r (Finset.mem_range.mpr hrj)
            simpa [List.getD_eq_getElem?_getD, hk₀_M, hr] using this
          · by_cases hreq : r = j
            · subst hreq; exact hk₀_lt_j.le
            · exact hk₀_lt_j.le.trans ((hinv.iff_min j hjM).mp hj_true r hr (by omega))
        have hk₀_false := hj_prev k₀ hk₀_lt
        rw [hk₀_true] at hk₀_false
        cases hk₀_false

/-- `SuffixMinInv` is inherited by any suffix `drop m`. -/
theorem SuffixMinInv.drop {M : List (WithTop K)} {S : List Bool}
    (hinv : SuffixMinInv M S) (m : ℕ) :
    SuffixMinInv (M.drop m) (S.drop m) := by
  have hlen := hinv.length_eq
  refine ⟨by simp [hlen], fun j hj ↦ ?_⟩
  simp only [List.length_drop] at hj
  have hjm : m + j < M.length := by omega
  simp only [List.getElem_drop]
  rw [hinv.iff_min (m + j) hjm]
  constructor
  · intro hall k hk hjk
    simp only [List.length_drop] at hk
    simpa [List.getElem_drop] using hall (m + k) (by omega) (by omega)
  · intro hall k hk hlt
    have hk' := hall (k - m) (by simp; omega) (by omega)
    have hmk : m + (k - m) = k := by omega
    simpa [List.getElem_drop, hmk] using hk'

/-- Leftmost `1`-bit strictly after index `j` (`O(1)` word-RAM bitstring operation). -/
def nextOneAfter (S : List Bool) (j : ℕ) : Option ℕ :=
  (leftmostOne (S.drop (j + 1))).map (· + (j + 1))

/-- Under `SuffixMinInv` on indices `> j`, `nextOneAfter S j` identifies the suffix minimum
strictly after `j` (`main.tex:374-375`, `main.tex:388-389`). -/
theorem nextOneAfter_spec {M : List (WithTop K)} {S : List Bool} {j : ℕ}
    (hinv : SuffixMinInv (M.drop (j + 1)) (S.drop (j + 1))) (hj : j < M.length) :
    (nextOneAfter S j = none → j + 1 = M.length) ∧
    (∀ k, nextOneAfter S j = some k →
      ∃ (hk : k < M.length), j < k ∧ ∀ r (hr : r < M.length), j < r → M[k] ≤ M[r]) := by
  constructor
  · intro hnone
    by_contra hne
    have hpos : 0 < (M.drop (j + 1)).length := by simp; omega
    obtain ⟨d, _, hd, _⟩ := leftmostOne_global_min hinv hpos
    simp [nextOneAfter, hd] at hnone
  · intro k hsome
    simp only [nextOneAfter, Option.map_eq_some_iff] at hsome
    obtain ⟨d, hd, rfl⟩ := hsome
    have hpos : 0 < (M.drop (j + 1)).length := by
      obtain ⟨hdlt, _, _⟩ := leftmostOne_eq_some hd
      rw [hinv.length_eq] at hdlt
      omega
    obtain ⟨d', hd'lt, hd', hmin⟩ := leftmostOne_global_min hinv hpos
    rw [hd'] at hd
    injection hd with hdeq
    subst hdeq
    simp only [List.length_drop] at hd'lt
    refine ⟨by omega, by omega, fun r hr hjr ↦ ?_⟩
    have hr' := hmin (r - (j + 1)) (by simp; omega)
    have heq1 : j + 1 + d' = d' + (j + 1) := by omega
    have heq2 : j + 1 + (r - (j + 1)) = r := by omega
    simpa [List.getElem_drop, heq1, heq2] using hr'

/-- Rightmost `1`-bit strictly before index `k` (`O(1)` word-RAM bitstring operation). -/
def prevOneBefore (S : List Bool) : ℕ → Option ℕ
  | 0 => none
  | k + 1 =>
    if h : k < S.length then
      if S[k] then some k else prevOneBefore S k
    else
      prevOneBefore S k

theorem prevOneBefore_lt {S : List Bool} {k j' : ℕ} (h : prevOneBefore S k = some j') :
    j' < k := by
  induction k with
  | zero => simp [prevOneBefore] at h
  | succ k ih =>
    simp only [prevOneBefore] at h
    by_cases hlt : k < S.length
    · simp only [hlt, ↓reduceDIte] at h
      cases hSk : S[k]
      · simp only [hSk, Bool.false_eq_true, ↓reduceIte] at h
        exact Nat.lt_succ_of_lt (ih h)
      · simp only [hSk, ↓reduceIte, Option.some.injEq] at h
        omega
    · simp only [hlt, ↓reduceDIte] at h
      exact Nat.lt_succ_of_lt (ih h)

theorem prevOneBefore_spec {S : List Bool} {k : ℕ} :
    (prevOneBefore S k = none → ∀ i, i < k → (hiS : i < S.length) → S[i] = false) ∧
    (∀ j', prevOneBefore S k = some j' →
      ∃ (hjS : j' < S.length), j' < k ∧ S[j'] = true ∧
        ∀ i, j' < i → i < k → (hiS : i < S.length) → S[i] = false) := by
  induction k with
  | zero =>
    exact ⟨fun _ i hi _ ↦ by omega, fun _ h ↦ by simp [prevOneBefore] at h⟩
  | succ k ih =>
    constructor
    · intro hnone i hi hiS
      simp only [prevOneBefore] at hnone
      by_cases hlt : k < S.length
      · simp only [hlt, ↓reduceDIte] at hnone
        cases hSk : S[k]
        · simp only [hSk, Bool.false_eq_true, ↓reduceIte] at hnone
          by_cases hik : i = k
          · subst hik; exact hSk
          · exact ih.1 hnone i (by omega) hiS
        · simp only [hSk, ↓reduceIte, reduceCtorEq] at hnone
      · simp only [hlt, ↓reduceDIte] at hnone
        exact ih.1 hnone i (by omega) hiS
    · intro j' hsome
      simp only [prevOneBefore] at hsome
      by_cases hlt : k < S.length
      · simp only [hlt, ↓reduceDIte] at hsome
        cases hSk : S[k]
        · simp only [hSk, Bool.false_eq_true, ↓reduceIte] at hsome
          obtain ⟨hjS, hjk, hjtrue, hbetween⟩ := ih.2 j' hsome
          refine ⟨hjS, Nat.lt_succ_of_lt hjk, hjtrue, fun i hi1 hi2 hiS ↦ ?_⟩
          by_cases hik : i = k
          · subst hik; exact hSk
          · exact hbetween i hi1 (by omega) hiS
        · simp only [hSk, ↓reduceIte, Option.some.injEq] at hsome
          subst hsome
          exact ⟨hlt, Nat.lt_succ_self k, hSk, fun i hi1 hi2 _ ↦ by omega⟩
      · simp only [hlt, ↓reduceDIte] at hsome
        obtain ⟨hjS, hjk, hjtrue, hbetween⟩ := ih.2 j' hsome
        refine ⟨hjS, Nat.lt_succ_of_lt hjk, hjtrue, fun i hi1 hi2 hiS ↦ ?_⟩
        by_cases hik : i = k
        · omega
        · exact hbetween i hi1 (by omega) hiS

/-- Update `S[ℓ]` using `nextOneAfter S ℓ` in `O(1)` time and `≤ 1` comparison. -/
def updateBitAt (M : List (WithTop K)) (S : List Bool) (ℓ : ℕ) : List Bool × ℕ :=
  match nextOneAfter S ℓ with
  | none => (S.set ℓ true, 0)
  | some k => (S.set ℓ (decide (M.getD ℓ ⊤ ≤ M.getD k ⊤)), 1)

theorem updateBitAt_length (M : List (WithTop K)) (S : List Bool) (ℓ : ℕ) :
    (updateBitAt M S ℓ).1.length = S.length := by
  unfold updateBitAt
  cases nextOneAfter S ℓ <;> simp

theorem updateBitAt_spec {M : List (WithTop K)} {S : List Bool} {ℓ : ℕ}
    (hlen : S.length = M.length) (hℓ : ℓ < M.length)
    (hsuf : SuffixMinInv (M.drop (ℓ + 1)) (S.drop (ℓ + 1))) :
    let res := updateBitAt M S ℓ
    res.1.length = M.length ∧
    res.2 ≤ 1 ∧
    trueBits res.1 ≤ trueBits S + 1 ∧
    (∀ i (hi : i < M.length), i ≠ ℓ →
      res.1[i]'(by rw [updateBitAt_length, hlen]; exact hi) = S[i]'(by omega)) ∧
    SuffixMinInv (M.drop ℓ) (res.1.drop ℓ) := by
  have hnext := nextOneAfter_spec hsuf hℓ
  dsimp only
  cases hn : nextOneAfter S ℓ with
  | none =>
    have hlast : ℓ + 1 = M.length := hnext.1 hn
    have hres : updateBitAt M S ℓ = (S.set ℓ true, 0) := by simp [updateBitAt, hn]
    simp only [hres]
    refine ⟨by simp [hlen], Nat.zero_le 1, trueBits_set_le S ℓ true, ?_, ?_⟩
    · intro i hi hne
      simp [List.getElem_set_ne hne.symm]
    · refine ⟨by simp [hlen], fun j hj ↦ ?_⟩
      simp only [List.length_drop] at hj
      have hj0 : j = 0 := by omega
      subst hj0
      simp only [List.getElem_drop, Nat.add_zero, List.getElem_set_self, true_iff]
      intro k hk hlt
      simp only [List.length_drop] at hk
      omega
  | some k =>
    obtain ⟨hkM, hℓk, hkmin⟩ := hnext.2 k hn
    have hres : updateBitAt M S ℓ = (S.set ℓ (decide (M.getD ℓ ⊤ ≤ M.getD k ⊤)), 1) := by
      simp [updateBitAt, hn]
    simp only [hres]
    refine ⟨by simp [hlen], le_rfl, trueBits_set_le S ℓ _, ?_, ?_⟩
    · intro i hi hne
      simp [List.getElem_set_ne hne.symm]
    · refine ⟨by simp [hlen], fun j hj ↦ ?_⟩
      simp only [List.length_drop] at hj
      cases j with
      | zero =>
        simp only [List.getElem_drop, Nat.add_zero, List.getElem_set_self, decide_eq_true_eq,
          List.getD_eq_getElem?_getD, hℓ, hkM, List.getElem?_eq_getElem, Option.getD_some]
        constructor
        · intro hle r hr hpos
          simp only [List.length_drop] at hr
          have hkr := hkmin (ℓ + r) (by omega) (by omega)
          simpa [List.getElem_drop] using hle.trans hkr
        · intro hall
          have h1 := hall (k - ℓ) (by simp; omega) (by omega)
          have heq : ℓ + (k - ℓ) = k := by omega
          simpa [List.getElem_drop, heq] using h1
      | succ j' =>
        have hdrop := hsuf.iff_min j' (by simp; omega)
        have hne : ℓ ≠ ℓ + (j' + 1) := by omega
        have heq1 : ℓ + 1 + j' = ℓ + (j' + 1) := by omega
        simp only [List.getElem_drop, List.getElem_set_ne hne]
        rw [show S[ℓ + (j' + 1)]'(by omega) = (S.drop (ℓ + 1))[j']'(by simp [hlen]; omega) by
          simp [List.getElem_drop, heq1]]
        rw [hdrop]
        constructor
        · intro hall r hr hjr
          simp only [List.length_drop] at hr
          have h1 := hall (r - 1) (by simp; omega) (by omega)
          have heq2 : ℓ + 1 + (r - 1) = ℓ + r := by omega
          simpa [List.getElem_drop, heq1, heq2] using h1
        · intro hall r hr hjr
          simp only [List.length_drop] at hr
          have h1 := hall (r + 1) (by simp; omega) (by omega)
          have heq2 : ℓ + (r + 1) = ℓ + 1 + r := by omega
          simpa [List.getElem_drop, heq1, heq2] using h1

/-- `DecreaseKey` right-to-left scan clearing `1`-bits `j' < j` with `M[j] < M[j']`
(`main.tex:378-381`). Returns `(updatedBitstring, numCleared)`. -/
def clearPrevOnes (M : List (WithTop K)) (S : List Bool) (Mj : WithTop K) :
    ℕ → List Bool × ℕ
  | k =>
    match h : prevOneBefore S k with
    | none => (S, 0)
    | some j' =>
      have : j' < k := prevOneBefore_lt h
      if Mj < M.getD j' ⊤ then
        let res := clearPrevOnes M (S.set j' false) Mj j'
        (res.1, res.2 + 1)
      else
        (S, 0)
termination_by k => k

private theorem clearPrevOnes_eq_none {M : List (WithTop K)} {S : List Bool} {Mj : WithTop K}
    {k : ℕ} (hp : prevOneBefore S k = none) :
    clearPrevOnes M S Mj k = (S, 0) := by
  rw [clearPrevOnes]; split <;> simp_all

private theorem clearPrevOnes_eq_some_lt {M : List (WithTop K)} {S : List Bool} {Mj : WithTop K}
    {k j' : ℕ} (hp : prevOneBefore S k = some j') (hlt : Mj < M.getD j' ⊤) :
    clearPrevOnes M S Mj k =
      let res := clearPrevOnes M (S.set j' false) Mj j'
      (res.1, res.2 + 1) := by
  rw [clearPrevOnes]; split <;> simp_all

private theorem clearPrevOnes_eq_some_not_lt {M : List (WithTop K)} {S : List Bool}
    {Mj : WithTop K} {k j' : ℕ} (hp : prevOneBefore S k = some j') (hlt : ¬Mj < M.getD j' ⊤) :
    clearPrevOnes M S Mj k = (S, 0) := by
  rw [clearPrevOnes]; split <;> simp_all

/-- Correctness and exact popcount-drop payment of `clearPrevOnes`:
starting after `M[j]` decreased and `S[j]` was updated to `true`, `clearPrevOnes M S M[j] j`
restores full `SuffixMinInv M S'` while decreasing `trueBits` by exactly `numCleared`. -/
theorem clearPrevOnes_spec {M : List (WithTop K)} {S : List Bool} {j k : ℕ}
    (hlen : S.length = M.length) (hj : j < M.length) (hk : k ≤ j)
    (hdrop : SuffixMinInv (M.drop j) (S.drop j))
    (hS_j : S[j]'(by omega) = true)
    (hprev_ok : ∀ i (hi : i < k),
      S[i]'(by omega) = true → ∀ r (hr : r < M.length), i < r → r ≠ j → M[i] ≤ M[r])
    (hprev_false : ∀ i (hi : i < k),
      S[i]'(by omega) = false → ∃ r, ∃ (hr : r < M.length), i < r ∧ M[r] < M[i])
    (hmid_ok : ∀ i (hi : i < j), k ≤ i →
      (S[i]'(by omega) = true ↔ ∀ r (hr : r < M.length), i < r → M[i] ≤ M[r])) :
    let res := clearPrevOnes M S M[j] k
    res.1.length = M.length ∧
    trueBits res.1 + res.2 = trueBits S ∧
    SuffixMinInv M res.1 := by
  induction k using Nat.strong_induction_on generalizing S with
  | _ k ih =>
    dsimp only
    cases hp : prevOneBefore S k with
    | none =>
      rw [clearPrevOnes_eq_none hp]
      refine ⟨hlen, by simp, hlen, fun i hi ↦ ?_⟩
      by_cases hik : i < k
      · have hfalse : S[i]'(by omega) = false := prevOneBefore_spec.1 hp i hik (by omega)
        rw [hfalse]
        simp only [Bool.false_eq_true, false_iff, not_forall]
        obtain ⟨r, hr, hir, hlt⟩ := hprev_false i hik hfalse
        exact ⟨r, hr, hir, not_le_of_gt hlt⟩
      · by_cases hij : i < j
        · exact hmid_ok i hij (by omega)
        · have h1 := hdrop.iff_min (i - j) (by simp; omega)
          have heq : j + (i - j) = i := by omega
          simp only [List.getElem_drop, heq] at h1
          rw [h1]
          constructor
          · intro hall r hr hir
            have h2 := hall (r - j) (by simp; omega) (by omega)
            have heq2 : j + (r - j) = r := by omega
            simpa [List.getElem_drop, heq2] using h2
          · intro hall r hr hir
            simp only [List.length_drop] at hr
            have h2 := hall (j + r) (by omega) (by omega)
            simpa [List.getElem_drop] using h2
    | some j' =>
      obtain ⟨hj'S, hj'k, hj'true, hbetween⟩ := prevOneBefore_spec.2 j' hp
      have hj'M : j' < M.length := by omega
      have hgetD : M.getD j' ⊤ = M[j'] := by
        simp [List.getD_eq_getElem?_getD, hj'M]
      by_cases hlt : M[j] < M.getD j' ⊤
      · rw [clearPrevOnes_eq_some_lt hp hlt]
        rw [hgetD] at hlt
        let S₁ := S.set j' false
        have hS₁_len : S₁.length = M.length := by simp [S₁, hlen]
        have hS₁_drop : S₁.drop j = S.drop j := by
          apply List.ext_getElem (by simp [S₁])
          intro i hi1 hi2
          have hne : j' ≠ j + i := by omega
          simp [S₁, List.getElem_drop, List.getElem_set_ne hne]
        have hS₁_j : S₁[j]'(by omega) = true := by
          simpa [S₁, List.getElem_set_ne (show j' ≠ j by omega)] using hS_j
        have hdrop₁ : SuffixMinInv (M.drop j) (S₁.drop j) := hS₁_drop ▸ hdrop
        have hprev_ok₁ : ∀ i (hi : i < j'),
            S₁[i]'(by omega) = true → ∀ r (hr : r < M.length), i < r → r ≠ j → M[i] ≤ M[r] := by
          intro i hi htrue
          have hne : j' ≠ i := by omega
          have heqi : S₁[i]'(by omega) = S[i]'(by omega) := by
            simp [S₁, List.getElem_set_ne hne]
          rw [heqi] at htrue
          exact hprev_ok i (by omega) htrue
        have hprev_false₁ : ∀ i (hi : i < j'),
            S₁[i]'(by omega) = false → ∃ r, ∃ (hr : r < M.length), i < r ∧ M[r] < M[i] := by
          intro i hi hfalse
          have hne : j' ≠ i := by omega
          have heqi : S₁[i]'(by omega) = S[i]'(by omega) := by
            simp [S₁, List.getElem_set_ne hne]
          rw [heqi] at hfalse
          exact hprev_false i (by omega) hfalse
        have hmid_ok₁ : ∀ i (hi : i < j), j' ≤ i →
            (S₁[i]'(by omega) = true ↔ ∀ r (hr : r < M.length), i < r → M[i] ≤ M[r]) := by
          intro i hi hji
          by_cases hieq : i = j'
          · subst hieq
            simp only [S₁, List.getElem_set_self, Bool.false_eq_true, false_iff, not_forall]
            exact ⟨j, hj, by omega, not_le_of_gt hlt⟩
          · have hne : j' ≠ i := Ne.symm hieq
            rw [show S₁[i]'(by omega) = S[i]'(by omega) by simp [S₁, List.getElem_set_ne hne]]
            by_cases hik : i < k
            · have hfalse := hbetween i (by omega) hik (by omega)
              rw [hfalse]
              simp only [Bool.false_eq_true, false_iff, not_forall]
              obtain ⟨r, hr, hir, hlt'⟩ := hprev_false i hik hfalse
              exact ⟨r, hr, hir, not_le_of_gt hlt'⟩
            · exact hmid_ok i hi (by omega)
        have ih' := ih j' hj'k hS₁_len (by omega) hdrop₁ hS₁_j hprev_ok₁ hprev_false₁ hmid_ok₁
        have htb := trueBits_set_false_of_true hj'S hj'true
        dsimp only [S₁] at ih' ⊢
        refine ⟨ih'.1, ?_, ih'.2.2⟩
        omega
      · rw [clearPrevOnes_eq_some_not_lt hp hlt]
        rw [hgetD] at hlt
        have hle : M[j'] ≤ M[j] := le_of_not_gt hlt
        refine ⟨hlen, by simp, hlen, fun i hi ↦ ?_⟩
        by_cases hik : i < k
        · by_cases hij' : j' < i
          · have hfalse := hbetween i hij' hik (by omega)
            rw [hfalse]
            simp only [Bool.false_eq_true, false_iff, not_forall]
            obtain ⟨r, hr, hir, hlt'⟩ := hprev_false i hik hfalse
            exact ⟨r, hr, hir, not_le_of_gt hlt'⟩
          · constructor
            · intro htrue r hr hir
              by_cases hrj : r = j
              · subst hrj
                by_cases hieq : i = j'
                · subst hieq; exact hle
                · exact (hprev_ok i hik htrue j' hj'M (by omega) (by omega)).trans hle
              · exact hprev_ok i hik htrue r hr hir hrj
            · intro hall
              by_contra hnot
              have hfalse := Bool.eq_false_iff.mpr hnot
              obtain ⟨r, hr, hir, hlt'⟩ := hprev_false i hik hfalse
              exact not_le_of_gt hlt' (hall r hr hir)
        · by_cases hij : i < j
          · exact hmid_ok i hij (by omega)
          · have h1 := hdrop.iff_min (i - j) (by simp; omega)
            have heq : j + (i - j) = i := by omega
            simp only [List.getElem_drop, heq] at h1
            rw [h1]
            constructor
            · intro hall r hr hir
              have h2 := hall (r - j) (by simp; omega) (by omega)
              have heq2 : j + (r - j) = r := by omega
              simpa [List.getElem_drop, heq2] using h2
            · intro hall r hr hir
              simp only [List.length_drop] at hr
              have h2 := hall (j + r) (by omega) (by omega)
              simpa [List.getElem_drop] using h2

/-- `Pop` refresh loop: iterate `ℓ` from `j` down to `0`, updating `S[ℓ]` using `nextOneAfter`
(`main.tex:388-389`, fixed for `0`-indexed buckets). Returns `(updatedBitstring, compCost)`. -/
def refreshSuffixDownFrom (M : List (WithTop K)) (S : List Bool) :
    ℕ → List Bool × ℕ
  | 0 => updateBitAt M S 0
  | ℓ + 1 =>
    let r₁ := updateBitAt M S (ℓ + 1)
    let r₂ := refreshSuffixDownFrom M r₁.1 ℓ
    (r₂.1, r₁.2 + r₂.2)

theorem refreshSuffixDownFrom_spec {M : List (WithTop K)} {S : List Bool} {j : ℕ}
    (hlen : S.length = M.length) (hj : j < M.length)
    (hsuf : SuffixMinInv (M.drop (j + 1)) (S.drop (j + 1))) :
    let res := refreshSuffixDownFrom M S j
    res.1.length = M.length ∧
    res.2 ≤ j + 1 ∧
    trueBits res.1 ≤ trueBits S + (j + 1) ∧
    SuffixMinInv M res.1 := by
  induction j generalizing S with
  | zero =>
    obtain ⟨hl, hc, htb, _, hdrop⟩ := updateBitAt_spec hlen hj hsuf
    simp only [refreshSuffixDownFrom]
    exact ⟨hl, hc, htb, by simpa using hdrop⟩
  | succ j ih =>
    obtain ⟨hl1, hc1, htb1, _, hdrop1⟩ := updateBitAt_spec hlen hj hsuf
    obtain ⟨hl2, hc2, htb2, hinv2⟩ := ih hl1 (by omega) hdrop1
    simp only [refreshSuffixDownFrom]
    exact ⟨hl2, by omega, by omega, hinv2⟩

/-- Meld-step bitstring invariant (`main.tex:368-369`): if `M'` agrees with `M` outside `{j, j+1}`
and `min M'[j] M'[j+1] = min M[j] M[j+1]`, then updating `S[j+1]` then `S[j]` restores
`SuffixMinInv M' S'`. -/
theorem suffixMinInv_meld_update {M M' : List (WithTop K)} {S : List Bool} {j : ℕ}
    (hinv : SuffixMinInv M S) (hlen : M'.length = M.length) (hj1 : j + 1 < M.length)
    (hout : ∀ i (hi : i < M.length), i ≠ j → i ≠ j + 1 → M'[i]'(by omega) = M[i])
    (hmin : min (M'[j]'(by omega)) (M'[j + 1]'(by omega)) = min M[j] M[j + 1]) :
    let r₁ := updateBitAt M' S (j + 1)
    let r₂ := updateBitAt M' r₁.1 j
    r₂.1.length = M'.length ∧
    r₁.2 + r₂.2 ≤ 2 ∧
    trueBits r₂.1 ≤ trueBits S + 2 ∧
    SuffixMinInv M' r₂.1 := by
  have hS_len : S.length = M'.length := by rw [hinv.length_eq, hlen]
  have hdrop2 : SuffixMinInv (M'.drop (j + 2)) (S.drop (j + 2)) := by
    have hMeq : M'.drop (j + 2) = M.drop (j + 2) := by
      apply List.ext_getElem (by simp [hlen])
      intro i hi1 hi2
      simp only [List.length_drop] at hi1 hi2
      simp only [List.getElem_drop]
      exact hout (j + 2 + i) (by omega) (by omega) (by omega)
    rw [hMeq]
    exact hinv.drop (j + 2)
  obtain ⟨hl1, hc1, htb1, hout1, hdrop1⟩ := updateBitAt_spec hS_len (by omega) hdrop2
  obtain ⟨hl2, hc2, htb2, hout2, hdrop0⟩ := updateBitAt_spec hl1 (by omega) hdrop1
  dsimp only
  refine ⟨hl2, by omega, by omega, hl2, fun i hi ↦ ?_⟩
  by_cases hij : i < j
  · have hS_eq : (updateBitAt M' (updateBitAt M' S (j + 1)).1 j).1[i]'(by omega) =
        S[i]'(by omega) := by
      rw [hout2 i hi (by omega), hout1 i hi (by omega)]
    have hM_eq : M'[i] = M[i]'(by omega) := hout i (by omega) (by omega) (by omega)
    rw [hS_eq, hM_eq, hinv.iff_min i (by omega)]
    constructor
    · intro hall k hk hik
      by_cases hkj : k = j
      · simp only [hkj]
        have h1 : M[i]'(by omega) ≤ min M[j] M[j + 1] :=
          le_min (hall j (by omega) hij) (hall (j + 1) hj1 (by omega))
        rw [← hmin] at h1
        exact h1.trans (min_le_left _ _)
      · by_cases hkj1 : k = j + 1
        · simp only [hkj1]
          have h1 : M[i]'(by omega) ≤ min M[j] M[j + 1] :=
            le_min (hall j (by omega) hij) (hall (j + 1) hj1 (by omega))
          rw [← hmin] at h1
          exact h1.trans (min_le_right _ _)
        · rw [hout k (by omega) hkj hkj1]
          exact hall k (by omega) hik
    · intro hall k hk hik
      by_cases hkj : k = j
      · simp only [hkj]
        have h1 : M[i]'(by omega) ≤ min (M'[j]'(by omega)) (M'[j + 1]'(by omega)) :=
          le_min (hall j (by omega) hij) (hall (j + 1) (by omega) (by omega))
        rw [hmin] at h1
        exact h1.trans (min_le_left _ _)
      · by_cases hkj1 : k = j + 1
        · simp only [hkj1]
          have h1 : M[i]'(by omega) ≤ min (M'[j]'(by omega)) (M'[j + 1]'(by omega)) :=
            le_min (hall j (by omega) hij) (hall (j + 1) (by omega) (by omega))
          rw [hmin] at h1
          exact h1.trans (min_le_right _ _)
        · rw [← hout k hk hkj hkj1]
          exact hall k (by omega) hik
  · have h1 := hdrop0.iff_min (i - j) (by simp; omega)
    have heq : j + (i - j) = i := by omega
    simp only [List.getElem_drop, heq] at h1
    rw [h1]
    constructor
    · intro hall k hk hik
      have h2 := hall (k - j) (by simp; omega) (by omega)
      have heq2 : j + (k - j) = k := by omega
      simpa [List.getElem_drop, heq2] using h2
    · intro hall k hk hik
      simp only [List.length_drop] at hk
      have h2 := hall (j + k) (by omega) (by omega)
      simpa [List.getElem_drop] using h2

end SuffixMinBitstring

end Papers.arxiv_2504_17327
