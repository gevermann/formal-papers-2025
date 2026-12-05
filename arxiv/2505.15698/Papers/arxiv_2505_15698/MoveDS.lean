module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahsan Sanaullah, Degui Zhi, Shaojie Zhang,
   "An Efficient Data Structure and Algorithm for Long-Match Query in Run-Length Compressed
   BWT", arXiv:2505.15698, https://arxiv.org/abs/2505.15698. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Fin.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Disjoint Interval Sequences and Balanced Move Data Structures

Formalization of disjoint interval sequences, the interval-balancing theorem of Nishimoto and
Tabei (ICALP 2021, Lemma 6, Section 3.2) and Brown, Gagie, and Rossi (SEA 2022), and the
`O(d)`-time move data structure `F(I)` and its PLCP-augmented variant (`arXiv:2505.15698`,
Section 2.2, `main.tex:130-141`, and Lemmas 5 & 7, `main.tex:221-244`).

All positions are `0`-based in `[0, n)` (corresponding to `[1, n]` in the paper).

## Main definitions

* `Papers.arxiv_2505_15698.DisjointIntervalSeq`: a `0`-based disjoint interval sequence of `k`
  pairs `(p x, q x)` partitioning `[0, n)` into input intervals `[p x, pEnd x)` and output
  intervals `[q x, q x + len x)`.
* `Papers.arxiv_2505_15698.DisjointIntervalSeq.IsBalanced`: every output interval contains fewer
  than `2 * d` input interval start points.
* `Papers.arxiv_2505_15698.DisjointIntervalSeq.balance`: constructive interval balancing via
  potential-guided splitting (`k' ≤ k + k / (d - 1)` for all `d ≥ 2`, hence `k' ≤ 2 * k` at
  `d = 2`).
* `Papers.arxiv_2505_15698.MoveDS`: the move data structure `F(I)` answering move queries
  `(i, x) ↦ (i', x')` in fewer than `2 * d` steps (`≤ 3` steps for `d = 2`) and `3 * k'` words.
* `Papers.arxiv_2505_15698.AugmentedMoveDS`: a move data structure augmented with a per-interval
  value array `extra` (used for `F(I_{φ, PLCP})` and `F(I_{φ⁻¹, PLCP})`).

## Main results

* `Papers.arxiv_2505_15698.DisjointIntervalSeq.eval_bijective`: every disjoint interval sequence
  represents a bijection on `Fin n`.
* `Papers.arxiv_2505_15698.DisjointIntervalSeq.balance_spec`: balancing preserves the
  represented bijection, refines every input interval, achieves `d`-balance, and produces at most
  `k + k / (d - 1)` intervals.
* `Papers.arxiv_2505_15698.MoveDS.moveQuery_correct` and `MoveDS.moveQuery_steps_lt`: exact
  correctness and `< 2 * d` step bound (`≤ 3` at `d = 2`) for move queries.
-/

public section

namespace Papers.arxiv_2505_15698

open Finset

/-! ## Disjoint Interval Sequences (`main.tex:134-138`) -/

/-- A `0`-based disjoint interval sequence of `k` pairs `(p x, q x)` over `[0, n)`
(`main.tex:134`). The `x`-th input interval is `[p x, pEnd x)` and the `x`-th output interval is
`[q x, q x + len x)`. -/
structure DisjointIntervalSeq (n : ℕ) where
  /-- Number of intervals `k`. -/
  k : ℕ
  /-- At least one interval (`0 < k`, corresponding to `0 < n`). -/
  hk : 0 < k
  /-- Input interval start positions `p₀ = 0 < p₁ < … < p_{k-1} < n`. -/
  p : Fin k → ℕ
  /-- Output interval start positions `q₀, …, q_{k-1}`. -/
  q : Fin k → ℕ
  /-- Permutation `π` ordering the output intervals contiguously from `0` to `n`. -/
  perm : Equiv.Perm (Fin k)
  /-- Condition (i)(a): `p 0 = 0`. -/
  p_zero : p ⟨0, hk⟩ = 0
  /-- Condition (i)(b): `p` is strictly increasing. -/
  p_strictMono : StrictMono p
  /-- Condition (i)(c): every input start lies in `[0, n)`. -/
  p_lt : ∀ x, p x < n
  /-- Condition (ii): the first output interval starts at `0`. -/
  q_perm_zero : q (perm ⟨0, hk⟩) = 0
  /-- Condition (iii): consecutive output intervals are adjacent. -/
  q_perm_succ : ∀ t (ht : t + 1 < k),
    q (perm ⟨t + 1, ht⟩) =
      q (perm ⟨t, by omega⟩) +
        ((if h : (perm ⟨t, by omega⟩).1 + 1 < k then
            p ⟨(perm ⟨t, by omega⟩).1 + 1, h⟩ else n) - p (perm ⟨t, by omega⟩))

namespace DisjointIntervalSeq

variable {n : ℕ}

/-- Exclusive right endpoint `p_{x+1}` of input interval `x` (with `p_k = n`). -/
def pEnd (I : DisjointIntervalSeq n) (x : Fin I.k) : ℕ :=
  if h : x.1 + 1 < I.k then I.p ⟨x.1 + 1, h⟩ else n

/-- Length `p_{x+1} - p_x` of interval `x`. -/
def len (I : DisjointIntervalSeq n) (x : Fin I.k) : ℕ :=
  I.pEnd x - I.p x

theorem pEnd_of_lt (I : DisjointIntervalSeq n) {x : Fin I.k} (h : x.1 + 1 < I.k) :
    I.pEnd x = I.p ⟨x.1 + 1, h⟩ := by
  simp only [pEnd, h, ↓reduceDIte]

theorem pEnd_of_last (I : DisjointIntervalSeq n) {x : Fin I.k} (h : ¬ x.1 + 1 < I.k) :
    I.pEnd x = n := by
  simp only [pEnd, h, ↓reduceDIte]

theorem pEnd_le_p_of_lt (I : DisjointIntervalSeq n) {x y : Fin I.k} (hxy : x < y) :
    I.pEnd x ≤ I.p y := by
  have hx1 : x.1 + 1 < I.k := by omega
  rw [I.pEnd_of_lt hx1]
  exact I.p_strictMono.monotone (show (⟨x.1 + 1, hx1⟩ : Fin I.k) ≤ y from Nat.succ_le_of_lt hxy)

theorem len_eq (I : DisjointIntervalSeq n) (x : Fin I.k) :
    I.len x = I.pEnd x - I.p x := by rfl

theorem pos_n (I : DisjointIntervalSeq n) : 0 < n := by
  have := I.p_lt ⟨0, I.hk⟩
  omega

theorem p_lt_pEnd (I : DisjointIntervalSeq n) (x : Fin I.k) : I.p x < I.pEnd x := by
  rw [pEnd]
  split_ifs with h
  · exact I.p_strictMono (show x < ⟨x.1 + 1, h⟩ from Nat.lt_succ_self x.1)
  · exact I.p_lt x

theorem pEnd_le (I : DisjointIntervalSeq n) (x : Fin I.k) : I.pEnd x ≤ n := by
  rw [pEnd]
  split_ifs with h
  · exact le_of_lt (I.p_lt ⟨x.1 + 1, h⟩)
  · exact le_rfl

theorem len_pos (I : DisjointIntervalSeq n) (x : Fin I.k) : 0 < I.len x := by
  have := I.p_lt_pEnd x
  rw [len]; omega

theorem p_add_len (I : DisjointIntervalSeq n) (x : Fin I.k) : I.p x + I.len x = I.pEnd x := by
  have := I.p_lt_pEnd x
  rw [len]; omega

theorem q_perm_succ_eq (I : DisjointIntervalSeq n) {t : ℕ} (ht : t + 1 < I.k) :
    I.q (I.perm ⟨t + 1, ht⟩) = I.q (I.perm ⟨t, by omega⟩) + I.len (I.perm ⟨t, by omega⟩) :=
  I.q_perm_succ t ht

/-- Telescoping sum of input interval lengths up to index `m ≤ k`. -/
private theorem sum_len_range (I : DisjointIntervalSeq n) :
    ∀ m, m ≤ I.k →
      ∑ t ∈ Finset.range m, (if ht : t < I.k then I.len ⟨t, ht⟩ else 0) =
        if hm' : m < I.k then I.p ⟨m, hm'⟩ else n := by
  intro m
  induction m with
  | zero =>
    intro _
    simp [I.hk, I.p_zero]
  | succ m ih =>
    intro hm
    rw [Finset.sum_range_succ, ih (by omega)]
    have hm' : m < I.k := by omega
    simp only [hm', ↓reduceDIte]
    rw [I.p_add_len ⟨m, hm'⟩, pEnd]

/-- The sum of all interval lengths equals `n`. -/
theorem sum_len (I : DisjointIntervalSeq n) : ∑ x : Fin I.k, I.len x = n := by
  have h1 := I.sum_len_range I.k le_rfl
  simp only [lt_irrefl, ↓reduceDIte] at h1
  calc
    ∑ x : Fin I.k, I.len x
        = ∑ x : Fin I.k, (if hx : x.1 < I.k then I.len ⟨x.1, hx⟩ else 0) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [x.2, ↓reduceDIte, Fin.eta]
    _ = ∑ t ∈ Finset.range I.k, (if ht : t < I.k then I.len ⟨t, ht⟩ else 0) :=
          Fin.sum_univ_eq_sum_range (fun t => if ht : t < I.k then I.len ⟨t, ht⟩ else 0) I.k
    _ = n := h1

/-- Output starts are partial sums of permuted interval lengths. -/
theorem q_perm_eq_sum (I : DisjointIntervalSeq n) :
    ∀ t (ht : t < I.k),
      I.q (I.perm ⟨t, ht⟩) =
        ∑ s ∈ Finset.range t, (if hs : s < I.k then I.len (I.perm ⟨s, hs⟩) else 0) := by
  intro t
  induction t with
  | zero =>
    intro _
    simp [I.q_perm_zero]
  | succ t ih =>
    intro ht
    rw [I.q_perm_succ_eq ht, ih (by omega), Finset.sum_range_succ]
    have ht' : t < I.k := by omega
    simp only [ht', ↓reduceDIte]

theorem q_perm_strictMono (I : DisjointIntervalSeq n) :
    StrictMono (fun t : Fin I.k => I.q (I.perm t)) := by
  intro a b hab
  have hstep : ∀ d (hd : a.1 + d < I.k), d > 0 →
      I.q (I.perm a) < I.q (I.perm ⟨a.1 + d, hd⟩) := by
    intro d
    induction d with
    | zero => intro _ h0; omega
    | succ d ih =>
      intro hd _
      have heq : (⟨a.1 + (d + 1), hd⟩ : Fin I.k) = ⟨(a.1 + d) + 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [heq, I.q_perm_succ_eq (by omega)]
      have hpos := I.len_pos (I.perm ⟨a.1 + d, by omega⟩)
      rcases Nat.eq_zero_or_pos d with rfl | hd0
      · simp only [Nat.add_zero, Fin.eta] at hpos ⊢; omega
      · have := ih (by omega) hd0; omega
  have h := hstep (b.1 - a.1) (by omega) (by omega)
  have hb : b = ⟨a.1 + (b.1 - a.1), by omega⟩ := Fin.ext (by dsimp only; omega)
  rw [hb]
  exact h

private theorem sum_range_len_perm (I : DisjointIntervalSeq n) :
    ∑ s ∈ Finset.range I.k, (if hs : s < I.k then I.len (I.perm ⟨s, hs⟩) else 0) = n := by
  calc
    ∑ s ∈ Finset.range I.k, (if hs : s < I.k then I.len (I.perm ⟨s, hs⟩) else 0)
        = ∑ s : Fin I.k, (if hs : s.1 < I.k then I.len (I.perm ⟨s.1, hs⟩) else 0) :=
          (Fin.sum_univ_eq_sum_range
            (fun s => if hs : s < I.k then I.len (I.perm ⟨s, hs⟩) else 0) I.k).symm
    _ = ∑ s : Fin I.k, I.len (I.perm s) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          simp only [s.2, ↓reduceDIte, Fin.eta]
    _ = ∑ x : Fin I.k, I.len x := Equiv.sum_comp I.perm I.len
    _ = n := I.sum_len

/-- Every output interval `[q x, q x + len x)` lies inside `[0, n)`. -/
theorem q_add_len_le (I : DisjointIntervalSeq n) (x : Fin I.k) : I.q x + I.len x ≤ n := by
  set t := I.perm.symm x
  have hxt : I.perm t = x := I.perm.apply_symm_apply x
  have hq := I.q_perm_eq_sum t.1 t.2
  rw [Fin.eta, hxt] at hq
  have hsub : Finset.range (t.1 + 1) ⊆ Finset.range I.k :=
    Finset.range_mono (Nat.succ_le_of_lt t.2)
  have hle := Finset.sum_le_sum_of_subset
    (f := fun s => if hs : s < I.k then I.len (I.perm ⟨s, hs⟩) else 0) hsub
  rw [Finset.sum_range_succ, I.sum_range_len_perm] at hle
  simp only [t.2, ↓reduceDIte, Fin.eta, hxt] at hle
  omega

theorem q_lt (I : DisjointIntervalSeq n) (x : Fin I.k) : I.q x < n := by
  have h1 := I.q_add_len_le x
  have h2 := I.len_pos x
  omega

/-- Output intervals end exactly at `n` at the last permuted index. -/
theorem q_perm_last_add_len (I : DisjointIntervalSeq n) :
    I.q (I.perm ⟨I.k - 1, by have := I.hk; omega⟩) +
      I.len (I.perm ⟨I.k - 1, by have := I.hk; omega⟩) = n := by
  have hq := I.q_perm_eq_sum (I.k - 1) (by have := I.hk; omega)
  have hsum := I.sum_range_len_perm
  have hk1 : I.k = (I.k - 1) + 1 := by have := I.hk; omega
  have hlt : I.k - 1 < I.k := by have := I.hk; omega
  calc
    I.q (I.perm ⟨I.k - 1, hlt⟩) + I.len (I.perm ⟨I.k - 1, hlt⟩)
        = (∑ s ∈ Finset.range (I.k - 1),
            if hs : s < I.k then I.len (I.perm ⟨s, hs⟩) else 0) +
            (if hs : I.k - 1 < I.k then I.len (I.perm ⟨I.k - 1, hs⟩) else 0) := by
          simp only [hq, hlt, ↓reduceDIte]
    _ = ∑ s ∈ Finset.range ((I.k - 1) + 1),
          if hs : s < I.k then I.len (I.perm ⟨s, hs⟩) else 0 := (Finset.sum_range_succ _ _).symm
    _ = n := by rw [← hk1]; exact hsum

/-- Linear scan from `x` finding the unique input interval containing `i < n`. -/
def findInputAux (I : DisjointIntervalSeq n) (i : ℕ) (x : Fin I.k) : Fin I.k :=
  if h : x.1 + 1 < I.k then
    if I.p ⟨x.1 + 1, h⟩ ≤ i then I.findInputAux i ⟨x.1 + 1, h⟩ else x
  else x
termination_by I.k - x.1

/-- The unique input interval index containing `i` (for `i < n`). -/
def inputIdx (I : DisjointIntervalSeq n) (i : ℕ) : Fin I.k :=
  I.findInputAux i ⟨0, I.hk⟩

private theorem findInputAux_spec (I : DisjointIntervalSeq n) {i : ℕ} (hi : i < n)
    (x : Fin I.k) (hx : I.p x ≤ i) :
    I.p (I.findInputAux i x) ≤ i ∧ i < I.pEnd (I.findInputAux i x) := by
  fun_induction findInputAux I i x with
  | case1 x h hle ih => exact ih hle
  | case2 x h hlt =>
    refine ⟨hx, ?_⟩
    simp only [pEnd, h, ↓reduceDIte]; omega
  | case3 x h =>
    refine ⟨hx, ?_⟩
    simp only [pEnd, h, ↓reduceDIte]; exact hi

/-- `I.inputIdx i` is the unique input interval containing `i` for `i < n`. -/
theorem inputIdx_spec (I : DisjointIntervalSeq n) {i : ℕ} (hi : i < n) :
    I.p (I.inputIdx i) ≤ i ∧ i < I.pEnd (I.inputIdx i) :=
  I.findInputAux_spec hi ⟨0, I.hk⟩ (by rw [I.p_zero]; exact Nat.zero_le i)

/-- Uniqueness of the input interval containing `i`. -/
theorem eq_of_mem_input (I : DisjointIntervalSeq n) {i : ℕ} {x y : Fin I.k}
    (hx1 : I.p x ≤ i) (hx2 : i < I.pEnd x) (hy1 : I.p y ≤ i) (hy2 : i < I.pEnd y) :
    x = y := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep : x.1 + 1 < I.k := by omega
    have hle : I.pEnd x ≤ I.p y := by
      simp only [pEnd, hstep, ↓reduceDIte]
      exact I.p_strictMono.monotone (show ⟨x.1 + 1, hstep⟩ ≤ y from Nat.succ_le_of_lt hlt)
    omega
  · have hstep : y.1 + 1 < I.k := by omega
    have hle : I.pEnd y ≤ I.p x := by
      simp only [pEnd, hstep, ↓reduceDIte]
      exact I.p_strictMono.monotone (show ⟨y.1 + 1, hstep⟩ ≤ x from Nat.succ_le_of_lt hgt)
    omega

theorem inputIdx_eq_of_mem (I : DisjointIntervalSeq n) {i : ℕ} {x : Fin I.k}
    (hx1 : I.p x ≤ i) (hx2 : i < I.pEnd x) : I.inputIdx i = x := by
  have hi : i < n := lt_of_lt_of_le hx2 (I.pEnd_le x)
  obtain ⟨h1, h2⟩ := I.inputIdx_spec hi
  exact I.eq_of_mem_input h1 h2 hx1 hx2

theorem inputIdx_mono (I : DisjointIntervalSeq n) {i j : ℕ} (hij : i ≤ j) (hj : j < n) :
    I.inputIdx i ≤ I.inputIdx j := by
  obtain ⟨hi1, hi2⟩ := I.inputIdx_spec (lt_of_le_of_lt hij hj)
  obtain ⟨hj1, hj2⟩ := I.inputIdx_spec hj
  by_contra hlt
  have hgt : I.inputIdx j < I.inputIdx i := not_le.mp hlt
  have hle := I.pEnd_le_p_of_lt hgt
  omega

/-- Linear scan over permuted indices finding the unique output interval containing `j < n`. -/
private def findOutputAux (I : DisjointIntervalSeq n) (j : ℕ) (t : Fin I.k) : Fin I.k :=
  if h : t.1 + 1 < I.k then
    if I.q (I.perm ⟨t.1 + 1, h⟩) ≤ j then I.findOutputAux j ⟨t.1 + 1, h⟩ else I.perm t
  else I.perm t
termination_by I.k - t.1

/-- The unique output interval index `x` such that `j ∈ [q x, q x + len x)` (for `j < n`). -/
def outputIdx (I : DisjointIntervalSeq n) (j : ℕ) : Fin I.k :=
  I.findOutputAux j ⟨0, I.hk⟩

private theorem findOutputAux_spec (I : DisjointIntervalSeq n) {j : ℕ} (hj : j < n)
    (t : Fin I.k) (ht : I.q (I.perm t) ≤ j) :
    I.q (I.findOutputAux j t) ≤ j ∧
      j < I.q (I.findOutputAux j t) + I.len (I.findOutputAux j t) := by
  fun_induction findOutputAux I j t with
  | case1 t h hle ih => exact ih hle
  | case2 t h hlt =>
    refine ⟨ht, ?_⟩
    rw [I.q_perm_succ_eq h, Fin.eta] at hlt
    omega
  | case3 t h =>
    refine ⟨ht, ?_⟩
    have hlast : t = ⟨I.k - 1, by have := I.hk; omega⟩ := Fin.ext (by change t.1 = I.k - 1; omega)
    rw [hlast, I.q_perm_last_add_len]
    exact hj

/-- `I.outputIdx j` is the unique output interval containing `j` for `j < n`. -/
theorem outputIdx_spec (I : DisjointIntervalSeq n) {j : ℕ} (hj : j < n) :
    I.q (I.outputIdx j) ≤ j ∧ j < I.q (I.outputIdx j) + I.len (I.outputIdx j) :=
  I.findOutputAux_spec hj ⟨0, I.hk⟩ (by rw [I.q_perm_zero]; exact Nat.zero_le j)

/-- Uniqueness of the output interval containing `j`. -/
theorem eq_of_mem_output (I : DisjointIntervalSeq n) {j : ℕ} {x y : Fin I.k}
    (hx1 : I.q x ≤ j) (hx2 : j < I.q x + I.len x)
    (hy1 : I.q y ≤ j) (hy2 : j < I.q y + I.len y) : x = y := by
  by_contra hne
  set tx := I.perm.symm x
  set ty := I.perm.symm y
  have htx : I.perm tx = x := I.perm.apply_symm_apply x
  have hty : I.perm ty = y := I.perm.apply_symm_apply y
  have hne' : tx ≠ ty := fun h => hne (by rw [← htx, ← hty, h])
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · have hstep : tx.1 + 1 < I.k := by omega
    have hle : I.q (I.perm ⟨tx.1 + 1, hstep⟩) ≤ I.q y := by
      rw [← hty]
      exact I.q_perm_strictMono.monotone (show ⟨tx.1 + 1, hstep⟩ ≤ ty from Nat.succ_le_of_lt hlt)
    rw [I.q_perm_succ_eq hstep, Fin.eta, htx] at hle
    omega
  · have hstep : ty.1 + 1 < I.k := by omega
    have hle : I.q (I.perm ⟨ty.1 + 1, hstep⟩) ≤ I.q x := by
      rw [← htx]
      exact I.q_perm_strictMono.monotone (show ⟨ty.1 + 1, hstep⟩ ≤ tx from Nat.succ_le_of_lt hgt)
    rw [I.q_perm_succ_eq hstep, Fin.eta, hty] at hle
    omega

theorem outputIdx_eq_of_mem (I : DisjointIntervalSeq n) {j : ℕ} {x : Fin I.k}
    (hx1 : I.q x ≤ j) (hx2 : j < I.q x + I.len x) : I.outputIdx j = x := by
  have hj : j < n := lt_of_lt_of_le hx2 (I.q_add_len_le x)
  obtain ⟨h1, h2⟩ := I.outputIdx_spec hj
  exact I.eq_of_mem_output h1 h2 hx1 hx2

/-- The bijective function `[0, n) → [0, n)` represented by `I` (`main.tex:138`). -/
def eval (I : DisjointIntervalSeq n) (i : ℕ) : ℕ :=
  let x := I.inputIdx i
  I.q x + (i - I.p x)

/-- Predicate stating that `I` represents the function `f` on `[0, n)`. -/
def Represents (I : DisjointIntervalSeq n) (f : ℕ → ℕ) : Prop :=
  ∀ i < n, I.eval i = f i

theorem represents_iff (I : DisjointIntervalSeq n) (f : ℕ → ℕ) :
    I.Represents f ↔ ∀ i < n, I.eval i = f i := Iff.rfl

theorem Represents.eval_eq {I : DisjointIntervalSeq n} {f : ℕ → ℕ}
    (h : I.Represents f) {i : ℕ} (hi : i < n) : I.eval i = f i :=
  h i hi

theorem Represents.trans {I₁ I₂ : DisjointIntervalSeq n} {f : ℕ → ℕ}
    (h1 : I₁.Represents I₂.eval) (h2 : I₂.Represents f) : I₁.Represents f :=
  fun i hi => (h1 i hi).trans (h2 i hi)

theorem eval_eq_of_mem (I : DisjointIntervalSeq n) {i : ℕ} {x : Fin I.k}
    (hx1 : I.p x ≤ i) (hx2 : i < I.pEnd x) :
    I.eval i = I.q x + (i - I.p x) := by
  simp only [eval, I.inputIdx_eq_of_mem hx1 hx2]

theorem eval_lt (I : DisjointIntervalSeq n) {i : ℕ} (hi : i < n) : I.eval i < n := by
  obtain ⟨h1, h2⟩ := I.inputIdx_spec hi
  have hlen := I.q_add_len_le (I.inputIdx i)
  have hadd := I.p_add_len (I.inputIdx i)
  rw [eval]; omega

/-- `I.eval` is a bijection on `Fin n` (`main.tex:138`). -/
theorem eval_bijective (I : DisjointIntervalSeq n) :
    Function.Bijective (fun i : Fin n => (⟨I.eval i.1, I.eval_lt i.2⟩ : Fin n)) := by
  constructor
  · intro a b hab
    have heq : I.eval a.1 = I.eval b.1 := congrArg Fin.val hab
    obtain ⟨ha1, ha2⟩ := I.inputIdx_spec a.2
    obtain ⟨hb1, hb2⟩ := I.inputIdx_spec b.2
    have hqa := I.p_add_len (I.inputIdx a.1)
    have hqb := I.p_add_len (I.inputIdx b.1)
    have hx : I.inputIdx a.1 = I.inputIdx b.1 :=
      I.eq_of_mem_output (j := I.eval a.1)
        (by rw [eval]; omega) (by rw [eval]; omega)
        (by rw [heq, eval]; omega) (by rw [heq, eval]; omega)
    simp only [eval, hx] at heq
    rw [hx] at ha1
    ext; omega
  · intro y
    obtain ⟨h1, h2⟩ := I.outputIdx_spec y.2
    set x := I.outputIdx y.1
    set i := I.p x + (y.1 - I.q x)
    have hadd := I.p_add_len x
    have hi_lt : i < I.pEnd x := by omega
    have hi_n : i < n := lt_of_lt_of_le hi_lt (I.pEnd_le x)
    refine ⟨⟨i, hi_n⟩, ?_⟩
    ext
    dsimp only
    rw [I.eval_eq_of_mem (x := x) (by omega) hi_lt]
    omega

/-- `B` refines `I` if every input interval start of `I` is an input interval start of `B`. -/
def IsRefinementOf (B I : DisjointIntervalSeq n) : Prop :=
  ∀ x : Fin I.k, ∃ y : Fin B.k, B.p y = I.p x

theorem isRefinementOf_iff (B I : DisjointIntervalSeq n) :
    B.IsRefinementOf I ↔ ∀ x : Fin I.k, ∃ y : Fin B.k, B.p y = I.p x := Iff.rfl

theorem isRefinementOf_refl (I : DisjointIntervalSeq n) : I.IsRefinementOf I :=
  fun x => ⟨x, rfl⟩

theorem isRefinementOf_trans {I₁ I₂ I₃ : DisjointIntervalSeq n}
    (h12 : I₁.IsRefinementOf I₂) (h23 : I₂.IsRefinementOf I₃) : I₁.IsRefinementOf I₃ := by
  intro x
  obtain ⟨y, hy⟩ := h23 x
  obtain ⟨z, hz⟩ := h12 y
  exact ⟨z, hz.trans hy⟩

/-- If `B` refines `I`, every input interval of `B` lies inside a unique input interval of `I`. -/
theorem refinement_interval_subset {B I : DisjointIntervalSeq n} (href : B.IsRefinementOf I)
    (y : Fin B.k) :
    I.p (I.inputIdx (B.p y)) ≤ B.p y ∧ B.pEnd y ≤ I.pEnd (I.inputIdx (B.p y)) := by
  set x := I.inputIdx (B.p y)
  obtain ⟨hx1, hx2⟩ := I.inputIdx_spec (B.p_lt y)
  refine ⟨hx1, ?_⟩
  by_contra hgt
  push Not at hgt
  have hx1_lt : x.1 + 1 < I.k := by
    by_contra hge
    have hpEnd : I.pEnd x = n := by simp only [pEnd, hge, ↓reduceDIte]
    have hBy := B.pEnd_le y
    omega
  have hpEnd_eq : I.pEnd x = I.p ⟨x.1 + 1, hx1_lt⟩ := by simp only [pEnd, hx1_lt, ↓reduceDIte]
  obtain ⟨z, hz⟩ := href ⟨x.1 + 1, hx1_lt⟩
  rw [hpEnd_eq, ← hz] at hx2 hgt
  have hyz : y < z := by
    by_contra hle
    have hge' : z ≤ y := not_lt.mp hle
    have := B.p_strictMono.monotone hge'
    omega
  have hy1_lt : y.1 + 1 < B.k := by omega
  have hle' : B.pEnd y ≤ B.p z := by
    simp only [pEnd, hy1_lt, ↓reduceDIte]
    exact B.p_strictMono.monotone (show ⟨y.1 + 1, hy1_lt⟩ ≤ z from Nat.succ_le_of_lt hyz)
  omega

/-! ## Interval Balancing (`main.tex:140`; Nishimoto–Tabei 2021, Brown–Gagie–Rossi 2022) -/

/-- The set of input interval indices whose start `p s` falls inside output interval `x`. -/
def outputStarts (I : DisjointIntervalSeq n) (x : Fin I.k) : Finset (Fin I.k) :=
  Finset.univ.filter fun s => I.q x ≤ I.p s ∧ I.p s < I.q x + I.len x

/-- Number of input start points inside output interval `x`. -/
def outputCount (I : DisjointIntervalSeq n) (x : Fin I.k) : ℕ :=
  (I.outputStarts x).card

/-- A disjoint interval sequence is `d`-balanced if every output interval contains fewer than
`2 * d` input interval start points. -/
def IsBalanced (d : ℕ) (I : DisjointIntervalSeq n) : Prop :=
  ∀ x : Fin I.k, I.outputCount x < 2 * d

/-- Potential function `Φ_d(I) = ∑ x, (outputCount x - d)` proving termination and the exact
`k + k / (d - 1)` size bound. -/
def balancePotential (d : ℕ) (I : DisjointIntervalSeq n) : ℕ :=
  ∑ x : Fin I.k, (I.outputCount x - d)

/-- The total number of input starts across all output intervals equals `I.k`. -/
theorem sum_outputCount (I : DisjointIntervalSeq n) :
    ∑ x : Fin I.k, I.outputCount x = I.k := by
  have hbij : ∑ x : Fin I.k, (I.outputStarts x).card =
      ∑ _s : Fin I.k, (1 : ℕ) := by
    simp only [outputStarts, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    have huniq : ∀ x : Fin I.k,
        (I.q x ≤ I.p s ∧ I.p s < I.q x + I.len x) ↔ x = I.outputIdx (I.p s) := by
      intro x
      constructor
      · intro ⟨h1, h2⟩; exact (I.outputIdx_eq_of_mem h1 h2).symm
      · rintro rfl; exact I.outputIdx_spec (I.p_lt s)
    simp only [huniq]
    simp
  simpa [outputCount] using hbij

theorem balancePotential_le_k (d : ℕ) (I : DisjointIntervalSeq n) :
    I.balancePotential d ≤ I.k := by
  calc
    I.balancePotential d = ∑ x : Fin I.k, (I.outputCount x - d) := rfl
    _ ≤ ∑ x : Fin I.k, I.outputCount x :=
      Finset.sum_le_sum fun x _ => Nat.sub_le _ _
    _ = I.k := I.sum_outputCount

private def splitLiftIdx {k : ℕ} (j : Fin k) (a : Fin k) : Fin (k + 1) :=
  if h : a.1 ≤ j.1 then ⟨a.1, by omega⟩ else ⟨a.1 + 1, by omega⟩

private theorem splitLiftIdx_inj {k : ℕ} (j : Fin k) : Function.Injective (splitLiftIdx j) := by
  intro a b hab
  have hval := congrArg Fin.val hab
  simp only [splitLiftIdx] at hval
  split_ifs at hval with ha hb hb
  · exact Fin.ext hval
  · dsimp only at hval; omega
  · dsimp only at hval; omega
  · exact Fin.ext (by dsimp only at hval; omega)

private theorem splitLiftIdx_ne_succ {k : ℕ} (j : Fin k) (a : Fin k) :
    splitLiftIdx j a ≠ ⟨j.1 + 1, by omega⟩ := by
  intro h
  have hval := congrArg Fin.val h
  simp only [splitLiftIdx] at hval
  split_ifs at hval with ha <;> (dsimp only at hval; omega)

private theorem fin_univ_eq_insert_image_splitLiftIdx {k : ℕ} (j : Fin k) :
    (Finset.univ : Finset (Fin (k + 1))) =
      insert ⟨j.1 + 1, by omega⟩ (Finset.univ.image (splitLiftIdx j)) := by
  ext y
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
  by_cases h1 : y.1 ≤ j.1
  · right; refine ⟨⟨y.1, by omega⟩, ?_⟩
    simp [splitLiftIdx, h1]
  · by_cases h2 : y.1 = j.1 + 1
    · left; ext; exact h2
    · right; refine ⟨⟨y.1 - 1, by omega⟩, ?_⟩
      have h3 : ¬ y.1 - 1 ≤ j.1 := by omega
      simp only [splitLiftIdx, h3, ↓reduceDIte]
      ext; dsimp only; omega

private def splitPermFun {k : ℕ} (perm : Equiv.Perm (Fin k)) (j : Fin k)
    (t : Fin (k + 1)) : Fin (k + 1) :=
  let t0 := perm.symm j
  if h1 : t.1 ≤ t0.1 then splitLiftIdx j (perm ⟨t.1, by omega⟩)
  else if t.1 = t0.1 + 1 then ⟨j.1 + 1, by omega⟩
  else splitLiftIdx j (perm ⟨t.1 - 1, by omega⟩)

private def splitPermInvFun {k : ℕ} (perm : Equiv.Perm (Fin k)) (j : Fin k)
    (x : Fin (k + 1)) : Fin (k + 1) :=
  let t0 := perm.symm j
  if h1 : x.1 ≤ j.1 then
    let t := perm.symm ⟨x.1, by omega⟩
    if t.1 ≤ t0.1 then ⟨t.1, by omega⟩ else ⟨t.1 + 1, by omega⟩
  else if x.1 = j.1 + 1 then ⟨t0.1 + 1, by omega⟩
  else
    let t := perm.symm ⟨x.1 - 1, by omega⟩
    if t.1 ≤ t0.1 then ⟨t.1, by omega⟩ else ⟨t.1 + 1, by omega⟩

private theorem splitPermInvFun_lift {k : ℕ} (perm : Equiv.Perm (Fin k)) (j : Fin k) (a : Fin k) :
    splitPermInvFun perm j (splitLiftIdx j a) =
      if (perm.symm a).1 ≤ (perm.symm j).1 then ⟨(perm.symm a).1, by omega⟩
      else ⟨(perm.symm a).1 + 1, by omega⟩ := by
  simp only [splitPermInvFun, splitLiftIdx]
  by_cases ha : a.1 ≤ j.1
  · simp only [ha, ↓reduceDIte, Fin.eta]
  · have h1 : ¬ a.1 + 1 ≤ j.1 := by omega
    have h2 : a.1 + 1 ≠ j.1 + 1 := by omega
    simp only [ha, ↓reduceDIte, h1, h2, ↓reduceIte, Nat.add_sub_cancel, Fin.eta]

private theorem splitPermInvFun_new {k : ℕ} (perm : Equiv.Perm (Fin k)) (j : Fin k) :
    splitPermInvFun perm j ⟨j.1 + 1, by omega⟩ = ⟨(perm.symm j).1 + 1, by omega⟩ := by
  have h1 : ¬ j.1 + 1 ≤ j.1 := by omega
  simp only [splitPermInvFun, h1, ↓reduceDIte, ↓reduceIte]

private theorem splitPermFun_of_le {k : ℕ} (perm : Equiv.Perm (Fin k)) (j : Fin k)
    (t : Fin (k + 1)) (ht : t.1 ≤ (perm.symm j).1) :
    splitPermFun perm j t = splitLiftIdx j (perm ⟨t.1, by omega⟩) := by
  simp only [splitPermFun, ht, ↓reduceDIte]

private theorem splitPermFun_eq_succ {k : ℕ} (perm : Equiv.Perm (Fin k)) (j : Fin k)
    (t : Fin (k + 1)) (ht : t.1 = (perm.symm j).1 + 1) :
    splitPermFun perm j t = ⟨j.1 + 1, by omega⟩ := by
  have h1 : ¬ t.1 ≤ (perm.symm j).1 := by omega
  dsimp only [splitPermFun]
  rw [dite_eq_right (fun h => (h1 h).elim)]
  simp only [ht, ↓reduceIte]

private theorem splitPermFun_of_gt {k : ℕ} (perm : Equiv.Perm (Fin k)) (j : Fin k)
    (t : Fin (k + 1)) (ht : (perm.symm j).1 + 1 < t.1) :
    splitPermFun perm j t = splitLiftIdx j (perm ⟨t.1 - 1, by omega⟩) := by
  have h1 : ¬ t.1 ≤ (perm.symm j).1 := by omega
  have h2 : t.1 ≠ (perm.symm j).1 + 1 := by omega
  dsimp only [splitPermFun]
  rw [dite_eq_right (fun h => (h1 h).elim)]
  simp only [h2, ↓reduceIte]

private def splitPerm {k : ℕ} (perm : Equiv.Perm (Fin k)) (j : Fin k) :
    Equiv.Perm (Fin (k + 1)) where
  toFun := splitPermFun perm j
  invFun := splitPermInvFun perm j
  left_inv t := by
    rcases lt_trichotomy t.1 ((perm.symm j).1 + 1) with hlt | heq | hgt
    · have hle : t.1 ≤ (perm.symm j).1 := by omega
      rw [splitPermFun_of_le perm j t hle, splitPermInvFun_lift]
      simp only [perm.symm_apply_apply, hle, ↓reduceIte]
    · rw [splitPermFun_eq_succ perm j t heq, splitPermInvFun_new]
      exact Fin.ext heq.symm
    · rw [splitPermFun_of_gt perm j t hgt, splitPermInvFun_lift]
      have hnle : ¬ t.1 - 1 ≤ (perm.symm j).1 := by omega
      simp only [perm.symm_apply_apply, hnle, ↓reduceIte]
      exact Fin.ext (by dsimp only; omega)
  right_inv x := by
    have hmem := fin_univ_eq_insert_image_splitLiftIdx j
    have hxin : x ∈ insert (⟨j.1 + 1, by omega⟩ : Fin (k + 1))
        (Finset.univ.image (splitLiftIdx j)) := by rw [← hmem]; exact Finset.mem_univ x
    rcases Finset.mem_insert.mp hxin with rfl | himg
    · rw [splitPermInvFun_new, splitPermFun_eq_succ perm j _ rfl]
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp himg
      rw [splitPermInvFun_lift]
      split_ifs with ht
      · rw [splitPermFun_of_le perm j _ (by dsimp only; exact ht), Fin.eta, perm.apply_symm_apply]
      · rw [splitPermFun_of_gt perm j _ (by dsimp only; omega)]
        simp only [Nat.add_sub_cancel, Fin.eta, perm.apply_symm_apply]

private def splitArr {k : ℕ} (arr : Fin k → ℕ) (j : Fin k) (Δ : ℕ) (x : Fin (k + 1)) : ℕ :=
  if h1 : x.1 ≤ j.1 then arr ⟨x.1, by omega⟩
  else if x.1 = j.1 + 1 then arr j + Δ
  else arr ⟨x.1 - 1, by omega⟩

private theorem splitArr_lift {k : ℕ} (arr : Fin k → ℕ) (j : Fin k) (Δ : ℕ) (a : Fin k) :
    splitArr arr j Δ (splitLiftIdx j a) = arr a := by
  simp only [splitArr, splitLiftIdx]
  by_cases ha : a.1 ≤ j.1
  · simp only [ha, ↓reduceDIte, Fin.eta]
  · have h1 : ¬ a.1 + 1 ≤ j.1 := by omega
    have h2 : a.1 + 1 ≠ j.1 + 1 := by omega
    simp only [ha, ↓reduceDIte, h1, h2, ↓reduceIte, Nat.add_sub_cancel, Fin.eta]

private theorem splitArr_new {k : ℕ} (arr : Fin k → ℕ) (j : Fin k) (Δ : ℕ) :
    splitArr arr j Δ ⟨j.1 + 1, by omega⟩ = arr j + Δ := by
  have h1 : ¬ j.1 + 1 ≤ j.1 := by omega
  simp [splitArr, h1]

private def splitLen (I : DisjointIntervalSeq n) (j : Fin I.k) (Δ : ℕ) (x : Fin (I.k + 1)) : ℕ :=
  (if h : x.1 + 1 < I.k + 1 then splitArr I.p j Δ ⟨x.1 + 1, h⟩ else n) - splitArr I.p j Δ x

private theorem splitLen_left (I : DisjointIntervalSeq n) (j : Fin I.k) (Δ : ℕ) :
    splitLen I j Δ (splitLiftIdx j j) = Δ := by
  have hj1 : j.1 + 1 < I.k + 1 := by omega
  have h1 : splitLiftIdx j j = ⟨j.1, by omega⟩ := by simp [splitLiftIdx]
  rw [splitLen, h1]
  simp only [hj1, ↓reduceDIte, splitArr_new]
  simp [splitArr]

private theorem splitLen_right (I : DisjointIntervalSeq n) (j : Fin I.k) (Δ : ℕ) :
    splitLen I j Δ ⟨j.1 + 1, by omega⟩ = I.len j - Δ := by
  rw [splitLen, splitArr_new, len, pEnd]
  by_cases hj' : j.1 + 1 < I.k
  · have hj'' : j.1 + 1 + 1 < I.k + 1 := by omega
    have h1 : ¬ j.1 + 1 + 1 ≤ j.1 := by omega
    have h2 : j.1 + 1 + 1 ≠ j.1 + 1 := by omega
    simp only [hj', hj'', ↓reduceDIte, splitArr, h1, h2, ↓reduceIte, Nat.add_sub_cancel]; omega
  · have hj'' : ¬ j.1 + 1 + 1 < I.k + 1 := by omega
    simp only [hj', hj'', ↓reduceDIte]; omega

private theorem splitLen_of_ne (I : DisjointIntervalSeq n) (j : Fin I.k) (Δ : ℕ)
    {a : Fin I.k} (hne : a ≠ j) :
    splitLen I j Δ (splitLiftIdx j a) = I.len a := by
  rw [splitLen, splitArr_lift, len, pEnd]
  have hne' : a.1 ≠ j.1 := fun h => hne (Fin.ext h)
  by_cases ha : a.1 ≤ j.1
  · have h1 : a.1 + 1 < I.k + 1 := by omega
    have h2 : a.1 + 1 ≤ j.1 := by omega
    have h3 : a.1 + 1 < I.k := by omega
    simp [splitLiftIdx, ha, h1, h2, h3, splitArr]
  · have h1 : ¬ a.1 + 1 + 1 ≤ j.1 := by omega
    have h2 : a.1 + 1 + 1 ≠ j.1 + 1 := by omega
    simp only [splitLiftIdx, ha, ↓reduceDIte]
    by_cases ha1 : a.1 + 1 < I.k
    · have ha2 : a.1 + 1 + 1 < I.k + 1 := by omega
      simp only [ha1, ha2, ↓reduceDIte, splitArr, h1, h2, ↓reduceIte, Nat.add_sub_cancel]
    · have ha2 : ¬ a.1 + 1 + 1 < I.k + 1 := by omega
      simp only [ha1, ha2, ↓reduceDIte]

/-- Split interval `j` at offset `Δ` (`0 < Δ < I.len j`), increasing `k` by `1`. -/
private def split (I : DisjointIntervalSeq n) (j : Fin I.k) (Δ : ℕ)
    (hΔ0 : 0 < Δ) (hΔ : Δ < I.len j) : DisjointIntervalSeq n where
  k := I.k + 1
  hk := Nat.succ_pos I.k
  p := splitArr I.p j Δ
  q := splitArr I.q j Δ
  perm := splitPerm I.perm j
  p_zero := by simp [splitArr, I.p_zero]
  p_strictMono := by
    intro a b hab
    have hpj : I.p j + Δ < I.pEnd j := by have := I.p_add_len j; omega
    simp only [splitArr]
    split_ifs with ha1 hb1 hb2 ha2 hb3 hb4 hb5 hb6
    · exact I.p_strictMono (show (⟨a.1, by omega⟩ : Fin I.k) < ⟨b.1, by omega⟩ from hab)
    · have hle : I.p ⟨a.1, by omega⟩ ≤ I.p j :=
        I.p_strictMono.monotone (show (⟨a.1, by omega⟩ : Fin I.k) ≤ j from ha1)
      omega
    · exact I.p_strictMono (show (⟨a.1, by omega⟩ : Fin I.k) < ⟨b.1 - 1, by omega⟩ by
        change a.1 < b.1 - 1; omega)
    · omega
    · omega
    · have hj1 : j.1 + 1 < I.k := by omega
      have h1 : I.pEnd j = I.p ⟨j.1 + 1, hj1⟩ := by simp only [pEnd, hj1, ↓reduceDIte]
      have h2 : I.p ⟨j.1 + 1, hj1⟩ ≤ I.p ⟨b.1 - 1, by omega⟩ :=
        I.p_strictMono.monotone (show (⟨j.1 + 1, hj1⟩ : Fin I.k) ≤ ⟨b.1 - 1, by omega⟩ by
          change j.1 + 1 ≤ b.1 - 1; omega)
      omega
    · omega
    · omega
    · exact I.p_strictMono (show (⟨a.1 - 1, by omega⟩ : Fin I.k) < ⟨b.1 - 1, by omega⟩ by
        change a.1 - 1 < b.1 - 1; omega)
  p_lt x := by
    simp only [splitArr]
    split_ifs with h1 h2
    · exact I.p_lt _
    · have := I.p_add_len j; have := I.pEnd_le j; omega
    · exact I.p_lt _
  q_perm_zero := by
    change splitArr I.q j Δ (splitPermFun I.perm j ⟨0, _⟩) = 0
    rw [splitPermFun_of_le I.perm j ⟨0, _⟩ (Nat.zero_le _), splitArr_lift, I.q_perm_zero]
  q_perm_succ t ht := by
    change splitArr I.q j Δ (splitPermFun I.perm j ⟨t + 1, ht⟩) =
      splitArr I.q j Δ (splitPermFun I.perm j ⟨t, by omega⟩) +
        splitLen I j Δ (splitPermFun I.perm j ⟨t, by omega⟩)
    set t0 := I.perm.symm j
    have hpt0 : I.perm t0 = j := I.perm.apply_symm_apply j
    rcases lt_trichotomy t t0.1 with hlt | heq | hgt
    · have hne : I.perm ⟨t, by omega⟩ ≠ j := by
        intro h; have := I.perm.injective (h.trans hpt0.symm)
        have hval := congrArg Fin.val this; dsimp only at hval; omega
      rw [splitPermFun_of_le I.perm j ⟨t + 1, ht⟩ (by dsimp only; omega),
        splitPermFun_of_le I.perm j ⟨t, by omega⟩ (by dsimp only; omega),
        splitArr_lift, splitArr_lift, splitLen_of_ne I j Δ hne, I.q_perm_succ_eq (by omega)]
    · have hpt : I.perm ⟨t, by omega⟩ = j := by
        have : (⟨t, by omega⟩ : Fin I.k) = t0 := Fin.ext heq
        rw [this, hpt0]
      rw [splitPermFun_eq_succ I.perm j ⟨t + 1, ht⟩ (by dsimp only; omega),
        splitPermFun_of_le I.perm j ⟨t, by omega⟩ (by dsimp only; omega),
        hpt, splitArr_new, splitArr_lift, splitLen_left]
    · rcases eq_or_ne t (t0.1 + 1) with heq1 | hne1
      · rw [splitPermFun_of_gt I.perm j ⟨t + 1, ht⟩ (by dsimp only; omega),
          splitPermFun_eq_succ I.perm j ⟨t, by omega⟩ (by dsimp only; exact heq1),
          splitArr_lift, splitArr_new, splitLen_right]
        have htsucc : t0.1 + 1 < I.k := by omega
        have hsub : (⟨t + 1 - 1, by omega⟩ : Fin I.k) = ⟨t0.1 + 1, htsucc⟩ := by
          ext; dsimp only; omega
        rw [hsub, I.q_perm_succ_eq htsucc, Fin.eta, hpt0]
        omega
      · have hne : I.perm ⟨t - 1, by omega⟩ ≠ j := by
          intro h; have := I.perm.injective (h.trans hpt0.symm)
          have hval := congrArg Fin.val this; dsimp only at hval; omega
        rw [splitPermFun_of_gt I.perm j ⟨t + 1, ht⟩ (by dsimp only; omega),
          splitPermFun_of_gt I.perm j ⟨t, by omega⟩ (by dsimp only; omega),
          splitArr_lift, splitArr_lift, splitLen_of_ne I j Δ hne]
        have hsub : (⟨t + 1 - 1, by omega⟩ : Fin I.k) = ⟨(t - 1) + 1, by omega⟩ := by
          ext; dsimp only; omega
        rw [hsub, I.q_perm_succ_eq (by omega)]

private theorem split_k (I : DisjointIntervalSeq n) (j : Fin I.k) (Δ : ℕ)
    (hΔ0 : 0 < Δ) (hΔ : Δ < I.len j) : (I.split j Δ hΔ0 hΔ).k = I.k + 1 := rfl

private theorem split_p_lift (I : DisjointIntervalSeq n) (j : Fin I.k) (Δ : ℕ)
    (hΔ0 : 0 < Δ) (hΔ : Δ < I.len j) (a : Fin I.k) :
    (I.split j Δ hΔ0 hΔ).p (splitLiftIdx j a) = I.p a :=
  splitArr_lift I.p j Δ a

private theorem split_q_lift (I : DisjointIntervalSeq n) (j : Fin I.k) (Δ : ℕ)
    (hΔ0 : 0 < Δ) (hΔ : Δ < I.len j) (a : Fin I.k) :
    (I.split j Δ hΔ0 hΔ).q (splitLiftIdx j a) = I.q a :=
  splitArr_lift I.q j Δ a

private theorem split_p_new (I : DisjointIntervalSeq n) (j : Fin I.k) (Δ : ℕ)
    (hΔ0 : 0 < Δ) (hΔ : Δ < I.len j) :
    (I.split j Δ hΔ0 hΔ).p ⟨j.1 + 1, show j.1 + 1 < I.k + 1 by omega⟩ = I.p j + Δ :=
  splitArr_new I.p j Δ

private theorem split_q_new (I : DisjointIntervalSeq n) (j : Fin I.k) (Δ : ℕ)
    (hΔ0 : 0 < Δ) (hΔ : Δ < I.len j) :
    (I.split j Δ hΔ0 hΔ).q ⟨j.1 + 1, show j.1 + 1 < I.k + 1 by omega⟩ = I.q j + Δ :=
  splitArr_new I.q j Δ

private theorem split_len_left (I : DisjointIntervalSeq n) (j : Fin I.k) (Δ : ℕ)
    (hΔ0 : 0 < Δ) (hΔ : Δ < I.len j) :
    (I.split j Δ hΔ0 hΔ).len (splitLiftIdx j j) = Δ :=
  splitLen_left I j Δ

private theorem split_len_right (I : DisjointIntervalSeq n) (j : Fin I.k) (Δ : ℕ)
    (hΔ0 : 0 < Δ) (hΔ : Δ < I.len j) :
    (I.split j Δ hΔ0 hΔ).len ⟨j.1 + 1, show j.1 + 1 < I.k + 1 by omega⟩ = I.len j - Δ :=
  splitLen_right I j Δ

private theorem split_len_of_ne (I : DisjointIntervalSeq n) (j : Fin I.k) (Δ : ℕ)
    (hΔ0 : 0 < Δ) (hΔ : Δ < I.len j) {a : Fin I.k} (hne : a ≠ j) :
    (I.split j Δ hΔ0 hΔ).len (splitLiftIdx j a) = I.len a :=
  splitLen_of_ne I j Δ hne

/-- Splitting refines `I`. -/
private theorem split_isRefinementOf (I : DisjointIntervalSeq n) (j : Fin I.k) (Δ : ℕ)
    (hΔ0 : 0 < Δ) (hΔ : Δ < I.len j) :
    (I.split j Δ hΔ0 hΔ).IsRefinementOf I :=
  fun x => ⟨splitLiftIdx j x, I.split_p_lift j Δ hΔ0 hΔ x⟩

/-- Splitting preserves the represented bijection on `[0, n)`. -/
private theorem split_represents (I : DisjointIntervalSeq n) (j : Fin I.k) (Δ : ℕ)
    (hΔ0 : 0 < Δ) (hΔ : Δ < I.len j) :
    (I.split j Δ hΔ0 hΔ).Represents I.eval := by
  intro i hi
  set x := I.inputIdx i
  obtain ⟨hx1, hx2⟩ := I.inputIdx_spec hi
  change I.p x ≤ i at hx1
  change i < I.pEnd x at hx2
  rw [I.eval_eq_of_mem hx1 hx2]
  by_cases hxj : x = j
  · subst hxj
    by_cases hlt : i < I.p x + Δ
    · have hp := I.split_p_lift x Δ hΔ0 hΔ x
      have hq := I.split_q_lift x Δ hΔ0 hΔ x
      have hlen := I.split_len_left x Δ hΔ0 hΔ
      have hadd := (I.split x Δ hΔ0 hΔ).p_add_len (splitLiftIdx x x)
      rw [(I.split x Δ hΔ0 hΔ).eval_eq_of_mem (x := splitLiftIdx x x)
        (by omega) (by omega), hp, hq]
    · have hp := I.split_p_new x Δ hΔ0 hΔ
      have hq := I.split_q_new x Δ hΔ0 hΔ
      have hlen := I.split_len_right x Δ hΔ0 hΔ
      have hadd := (I.split x Δ hΔ0 hΔ).p_add_len ⟨x.1 + 1, show x.1 + 1 < I.k + 1 by omega⟩
      have haddI := I.p_add_len x
      rw [(I.split x Δ hΔ0 hΔ).eval_eq_of_mem (x := ⟨x.1 + 1, show x.1 + 1 < I.k + 1 by omega⟩)
        (by omega) (by omega), hp, hq]
      omega
  · have hp := I.split_p_lift j Δ hΔ0 hΔ x
    have hq := I.split_q_lift j Δ hΔ0 hΔ x
    have hlen := I.split_len_of_ne j Δ hΔ0 hΔ hxj
    have hadd := (I.split j Δ hΔ0 hΔ).p_add_len (splitLiftIdx j x)
    have haddI := I.p_add_len x
    rw [(I.split j Δ hΔ0 hΔ).eval_eq_of_mem (x := splitLiftIdx j x)
      (by omega) (by omega), hp, hq]

/-- Split offset `Δ = L[d] - q j` for an overloaded interval `j`. -/
private def overloadedDelta (I : DisjointIntervalSeq n) (j : Fin I.k) (d : ℕ) : ℕ :=
  let L := ((I.outputStarts j).image I.p).sort (· ≤ ·)
  L[d]! - I.q j

private theorem mem_outputStarts_iff (I : DisjointIntervalSeq n) (x y : Fin I.k) :
    y ∈ I.outputStarts x ↔ I.q x ≤ I.p y ∧ I.p y < I.q x + I.len x := by
  simp [outputStarts]

/-- Splitting an overloaded interval `j` (`outputCount j ≥ 2 * d`) at `overloadedDelta I j d`
is valid and decreases `balancePotential d` by at least `d - 1`. -/
private theorem overloadedDelta_spec {d : ℕ} (hd : 2 ≤ d) (I : DisjointIntervalSeq n)
    (j : Fin I.k) (hj : 2 * d ≤ I.outputCount j) :
    ∃ (hΔ0 : 0 < overloadedDelta I j d) (hΔ : overloadedDelta I j d < I.len j),
      (I.split j (overloadedDelta I j d) hΔ0 hΔ).balancePotential d + (d - 1) ≤
        I.balancePotential d := by
  set S : Finset ℕ := (I.outputStarts j).image I.p
  have hScard : S.card = I.outputCount j :=
    Finset.card_image_of_injective _ I.p_strictMono.injective
  set L : List ℕ := S.sort (· ≤ ·)
  have hLlen : L.length = I.outputCount j := by rw [Finset.length_sort, hScard]
  have hLpw : L.Pairwise (· < ·) :=
    ((S.pairwise_sort (· ≤ ·)).and (S.sort_nodup (· ≤ ·))).imp
      fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2
  have hLmem : ∀ u, u ∈ L ↔ u ∈ S := fun u => Finset.mem_sort (· ≤ ·)
  have hd_lt : d < L.length := by omega
  have h0_lt : 0 < L.length := by omega
  set s : ℕ := L[d]'hd_lt
  have hdelta_eq : overloadedDelta I j d = s - I.q j := by
    simp only [overloadedDelta, S, L, s, getElem!_pos L d hd_lt]
  have hs_mem : s ∈ S := (hLmem s).mp (List.getElem_mem hd_lt)
  have h0_mem : L[0]'h0_lt ∈ S := (hLmem _).mp (List.getElem_mem h0_lt)
  have h0_lt_s : L[0]'h0_lt < s := List.pairwise_iff_getElem.mp hLpw 0 d h0_lt hd_lt (by omega)
  have hs_bounds : I.q j ≤ s ∧ s < I.q j + I.len j := by
    obtain ⟨a, ha, hpa⟩ := Finset.mem_image.mp hs_mem
    rw [← hpa]
    exact (Finset.mem_filter.mp ha).2
  have h0_bounds : I.q j ≤ L[0]'h0_lt := by
    obtain ⟨a, ha, hpa⟩ := Finset.mem_image.mp h0_mem
    rw [← hpa]
    exact (Finset.mem_filter.mp ha).2.1
  have hΔ0 : 0 < overloadedDelta I j d := by rw [hdelta_eq]; omega
  have hΔ : overloadedDelta I j d < I.len j := by rw [hdelta_eq]; omega
  refine ⟨hΔ0, hΔ, ?_⟩
  set Δ := overloadedDelta I j d
  let jNew : Fin (I.k + 1) := ⟨j.1 + 1, by omega⟩
  let oldStarts (x : Fin (I.k + 1)) : Finset (Fin I.k) :=
    Finset.univ.filter fun a =>
      (I.split j Δ hΔ0 hΔ).q x ≤ I.p a ∧
        I.p a < (I.split j Δ hΔ0 hΔ).q x + (I.split j Δ hΔ0 hΔ).len x
  let hasNew (x : Fin (I.k + 1)) : ℕ :=
    if (I.split j Δ hΔ0 hΔ).q x ≤ I.p j + Δ ∧
        I.p j + Δ < (I.split j Δ hΔ0 hΔ).q x + (I.split j Δ hΔ0 hΔ).len x then 1 else 0
  have hcount_eq : ∀ x : Fin (I.k + 1),
      (I.split j Δ hΔ0 hΔ).outputCount x = (oldStarts x).card + hasNew x := by
    intro x
    set qX : ℕ := (I.split j Δ hΔ0 hΔ).q x
    set lenX : ℕ := (I.split j Δ hΔ0 hΔ).len x
    let newSet : Finset (Fin (I.k + 1)) :=
      if qX ≤ I.p j + Δ ∧ I.p j + Δ < qX + lenX then {jNew} else ∅
    have hsplit : ((I.split j Δ hΔ0 hΔ).outputStarts x : Finset (Fin (I.k + 1))) =
        ((oldStarts x).image (splitLiftIdx j)) ∪ newSet := by
      refine Finset.ext fun (y : Fin (I.k + 1)) => ?_
      refine (mem_outputStarts_iff (I.split j Δ hΔ0 hΔ) x y).trans ?_
      change (qX ≤ (I.split j Δ hΔ0 hΔ).p y ∧ (I.split j Δ hΔ0 hΔ).p y < qX + lenX) ↔
        y ∈ ((oldStarts x).image (splitLiftIdx j)) ∪ newSet
      have hmemR : y ∈ ((oldStarts x).image (splitLiftIdx j)) ∪ newSet ↔
          (∃ a : Fin I.k, (qX ≤ I.p a ∧ I.p a < qX + lenX) ∧ splitLiftIdx j a = y) ∨
            y ∈ newSet := by
        simp only [Finset.mem_union, Finset.mem_image, oldStarts, Finset.mem_filter,
          Finset.mem_univ, true_and, qX, lenX]
      refine Iff.trans ?_ hmemR.symm
      by_cases hy : y = jNew
      · subst hy
        have hpnew : (I.split j Δ hΔ0 hΔ).p jNew = I.p j + Δ := I.split_p_new j Δ hΔ0 hΔ
        rw [hpnew]
        simp only [newSet]
        split_ifs with hnew
        · simp only [Finset.mem_singleton, or_true, iff_true]; exact hnew
        · simp only [Finset.notMem_empty, or_false]
          exact ⟨fun h => (hnew h).elim, fun ⟨a, _, ha⟩ => (splitLiftIdx_ne_succ j a ha).elim⟩
      · have hmem := fin_univ_eq_insert_image_splitLiftIdx j
        have hyin : y ∈ insert jNew (Finset.univ.image (splitLiftIdx j)) := by
          rw [← hmem]; exact Finset.mem_univ y
        rcases Finset.mem_insert.mp hyin with rfl | himg
        · exact (hy rfl).elim
        · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp himg
          have hplift : (I.split j Δ hΔ0 hΔ).p (splitLiftIdx j a) = I.p a :=
            I.split_p_lift j Δ hΔ0 hΔ a
          have hnot_new : splitLiftIdx j a ∉ newSet := by
            simp only [newSet]
            split_ifs
            · exact Finset.notMem_singleton.mpr (splitLiftIdx_ne_succ j a)
            · exact Finset.notMem_empty _
          rw [hplift]
          simp only [hnot_new, or_false]
          exact ⟨fun h => ⟨a, h, rfl⟩, fun ⟨b, hb, hba⟩ => splitLiftIdx_inj j hba ▸ hb⟩
    have hdisj : Disjoint ((oldStarts x).image (splitLiftIdx j)) newSet := by
      simp only [newSet]
      split_ifs
      · rw [Finset.disjoint_singleton_right, Finset.mem_image]
        rintro ⟨a, _, ha⟩
        exact splitLiftIdx_ne_succ j a ha
      · exact Finset.disjoint_empty_right _
    calc
      (I.split j Δ hΔ0 hΔ).outputCount x
          = (((oldStarts x).image (splitLiftIdx j)) ∪ newSet).card :=
            congrArg Finset.card hsplit
      _ = ((oldStarts x).image (splitLiftIdx j)).card + newSet.card :=
            Finset.card_union_of_disjoint hdisj
      _ = (oldStarts x).card + hasNew x := by
            rw [Finset.card_image_of_injective _ (splitLiftIdx_inj j)]
            congr 1
            simp only [newSet, hasNew, qX, lenX]
            split_ifs <;> simp
  have hsum_new : ∑ x : Fin (I.k + 1), hasNew x = 1 := by
    have hpnew_lt : I.p j + Δ < n := by have := I.p_add_len j; have := I.pEnd_le j; omega
    set x0 : Fin (I.k + 1) := (I.split j Δ hΔ0 hΔ).outputIdx (I.p j + Δ)
    have hx0 : ∀ x : Fin (I.k + 1),
        ((I.split j Δ hΔ0 hΔ).q x ≤ I.p j + Δ ∧
          I.p j + Δ < (I.split j Δ hΔ0 hΔ).q x + (I.split j Δ hΔ0 hΔ).len x) ↔ x = x0 := by
      intro x
      exact ⟨fun ⟨h1, h2⟩ => ((I.split j Δ hΔ0 hΔ).outputIdx_eq_of_mem h1 h2).symm,
        fun h => h ▸ (I.split j Δ hΔ0 hΔ).outputIdx_spec hpnew_lt⟩
    simp only [hasNew, hx0]
    simp
  have hold_left : (oldStarts (splitLiftIdx j j)).card = d := by
    have himg : (oldStarts (splitLiftIdx j j)).image I.p = (L.take d).toFinset := by
      ext u
      simp only [oldStarts, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_toFinset]
      have hq : (I.split j Δ hΔ0 hΔ).q (splitLiftIdx j j) = I.q j := I.split_q_lift j Δ hΔ0 hΔ j
      have hlen : (I.split j Δ hΔ0 hΔ).len (splitLiftIdx j j) = Δ := I.split_len_left j Δ hΔ0 hΔ
      rw [hq, hlen, show I.q j + Δ = s by rw [hdelta_eq]; omega]
      constructor
      · rintro ⟨a, ⟨h1, h2⟩, rfl⟩
        have huS : I.p a ∈ S := Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr
          ⟨Finset.mem_univ a, h1, by omega⟩, rfl⟩
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp ((hLmem _).mpr huS)
        have hidx_lt : idx < d := by
          by_contra hge
          have hle : d ≤ idx := not_lt.mp hge
          rcases eq_or_lt_of_le hle with rfl | hlt
          · exact (ne_of_lt h2) hget.symm
          · have := List.pairwise_iff_getElem.mp hLpw d idx hd_lt hidx hlt
            rw [hget] at this
            exact (not_lt_of_gt h2) this
        rw [List.mem_iff_getElem]
        exact ⟨idx, by rw [List.length_take]; omega, by rw [List.getElem_take, hget]⟩
      · intro hu
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hu
        rw [List.length_take] at hidx
        have hidx' : idx < L.length := by omega
        rw [List.getElem_take]
        have huS : L[idx]'hidx' ∈ S := (hLmem _).mp (List.getElem_mem hidx')
        obtain ⟨a, ha, hpa⟩ := Finset.mem_image.mp huS
        have hlt : L[idx]'hidx' < s :=
          List.pairwise_iff_getElem.mp hLpw idx d hidx' hd_lt (by omega)
        exact ⟨a, ⟨hpa ▸ (Finset.mem_filter.mp ha).2.1, hpa ▸ hlt⟩, hpa⟩
    have hcard := congrArg Finset.card himg
    rw [Finset.card_image_of_injective _ I.p_strictMono.injective,
      List.toFinset_card_of_nodup (S.sort_nodup (· ≤ ·)).take, List.length_take] at hcard
    change (oldStarts (splitLiftIdx j j)).card = min d L.length at hcard
    omega
  have hold_right : (oldStarts jNew).card = I.outputCount j - d := by
    have hunion : oldStarts (splitLiftIdx j j) ∪ oldStarts jNew =
        I.outputStarts j := by
      ext a
      have hqL : (I.split j Δ hΔ0 hΔ).q (splitLiftIdx j j) = I.q j := I.split_q_lift j Δ hΔ0 hΔ j
      have hlenL : (I.split j Δ hΔ0 hΔ).len (splitLiftIdx j j) = Δ := I.split_len_left j Δ hΔ0 hΔ
      have hqR : (I.split j Δ hΔ0 hΔ).q jNew = I.q j + Δ := I.split_q_new j Δ hΔ0 hΔ
      have hlenR : (I.split j Δ hΔ0 hΔ).len jNew = I.len j - Δ := I.split_len_right j Δ hΔ0 hΔ
      simp only [oldStarts, outputStarts, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, hqL, hlenL, hqR, hlenR]
      omega
    have hdisj : Disjoint (oldStarts (splitLiftIdx j j)) (oldStarts jNew) := by
      rw [Finset.disjoint_left]
      intro a h1 h2
      have hqL : (I.split j Δ hΔ0 hΔ).q (splitLiftIdx j j) = I.q j := I.split_q_lift j Δ hΔ0 hΔ j
      have hlenL : (I.split j Δ hΔ0 hΔ).len (splitLiftIdx j j) = Δ := I.split_len_left j Δ hΔ0 hΔ
      have hqR : (I.split j Δ hΔ0 hΔ).q jNew = I.q j + Δ := I.split_q_new j Δ hΔ0 hΔ
      simp only [oldStarts, Finset.mem_filter, Finset.mem_univ, true_and, hqL, hlenL, hqR] at h1 h2
      omega
    have hcard := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, hold_left] at hcard
    change d + (oldStarts jNew).card = I.outputCount j at hcard
    omega
  have hold_ne : ∀ a : Fin I.k, a ≠ j → (oldStarts (splitLiftIdx j a)).card = I.outputCount a := by
    intro a hne
    have hqa : (I.split j Δ hΔ0 hΔ).q (splitLiftIdx j a) = I.q a := I.split_q_lift j Δ hΔ0 hΔ a
    have hlena : (I.split j Δ hΔ0 hΔ).len (splitLiftIdx j a) = I.len a :=
      I.split_len_of_ne j Δ hΔ0 hΔ hne
    congr 1
    ext u
    simp only [oldStarts, outputStarts, Finset.mem_filter, Finset.mem_univ, true_and, hqa, hlena]
  have hpot_le : (I.split j Δ hΔ0 hΔ).balancePotential d ≤
      (∑ x : Fin (I.k + 1), ((oldStarts x).card - d)) + ∑ x : Fin (I.k + 1), hasNew x := by
    rw [balancePotential, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [hcount_eq x]; omega
  have hsum_old : ∑ x : Fin (I.k + 1), ((oldStarts x).card - d) =
      ((oldStarts jNew).card - d) +
        ∑ a : Fin I.k, ((oldStarts (splitLiftIdx j a)).card - d) := by
    rw [fin_univ_eq_insert_image_splitLiftIdx j, Finset.sum_insert]
    · rw [Finset.sum_image (fun a _ b _ h => splitLiftIdx_inj j h)]
    · rw [Finset.mem_image]; rintro ⟨a, _, ha⟩; exact splitLiftIdx_ne_succ j a ha
  have hsum_lift : ∑ a : Fin I.k, ((oldStarts (splitLiftIdx j a)).card - d) =
      ∑ a ∈ Finset.univ.erase j, (I.outputCount a - d) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hold_left, Nat.sub_self, Nat.zero_add]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [hold_ne a (Finset.ne_of_mem_erase ha)]
  have hpot_I : I.balancePotential d =
      (I.outputCount j - d) + ∑ a ∈ Finset.univ.erase j, (I.outputCount a - d) := by
    rw [balancePotential, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  rw [hsum_old, hsum_lift, hold_right, hsum_new] at hpot_le
  change (I.split j Δ hΔ0 hΔ).balancePotential d + (d - 1) ≤ I.balancePotential d
  omega

/-- One balancing split step: split the smallest overloaded interval, if one exists. -/
private def balanceStep (d : ℕ) (I : DisjointIntervalSeq n) : Option (DisjointIntervalSeq n) :=
  let overloaded := Finset.univ.filter fun x : Fin I.k => 2 * d ≤ I.outputCount x
  if hne : overloaded.Nonempty then
    let j := overloaded.min' hne
    let Δ := overloadedDelta I j d
    if hΔ : 0 < Δ ∧ Δ < I.len j then some (I.split j Δ hΔ.1 hΔ.2) else none
  else none

/-- Structurally recursive balancing loop bounded by `fuel`. -/
private def balanceFuel (d : ℕ) : ℕ → DisjointIntervalSeq n → DisjointIntervalSeq n
  | 0, I => I
  | fuel + 1, I =>
    match balanceStep d I with
    | none => I
    | some I' => balanceFuel d fuel I'

private theorem balanceFuel_spec {d : ℕ} (hd : 2 ≤ d) :
    ∀ (fuel : ℕ) (I : DisjointIntervalSeq n), I.balancePotential d ≤ fuel →
      (balanceFuel d fuel I).Represents I.eval ∧
        (balanceFuel d fuel I).IsRefinementOf I ∧
        (balanceFuel d fuel I).IsBalanced d ∧
        I.k ≤ (balanceFuel d fuel I).k ∧
        (d - 1) * ((balanceFuel d fuel I).k - I.k) ≤ I.balancePotential d := by
  intro fuel
  induction fuel with
  | zero =>
    intro I hpot
    have hbal : I.IsBalanced d := by
      intro x
      have hterm : I.outputCount x - d ≤ I.balancePotential d :=
        Finset.single_le_sum (f := fun y : Fin I.k => I.outputCount y - d)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
      omega
    exact ⟨fun _ _ => rfl, I.isRefinementOf_refl, hbal, le_rfl, by simp [balanceFuel]⟩
  | succ fuel ih =>
    intro I hpot
    rw [balanceFuel]
    let overloaded := Finset.univ.filter fun x : Fin I.k => 2 * d ≤ I.outputCount x
    by_cases hne : overloaded.Nonempty
    · let j := overloaded.min' hne
      have hj : 2 * d ≤ I.outputCount j :=
        (Finset.mem_filter.mp (Finset.min'_mem overloaded hne)).2
      obtain ⟨hΔ0, hΔ, hdec⟩ := I.overloadedDelta_spec hd j hj
      have hstep : balanceStep d I = some (I.split j (overloadedDelta I j d) hΔ0 hΔ) := by
        simp only [balanceStep, overloaded, hne, ↓reduceDIte, j, hΔ0, hΔ, and_self]
      rw [hstep]
      dsimp only
      set I' := I.split j (overloadedDelta I j d) hΔ0 hΔ
      have hpot' : I'.balancePotential d ≤ fuel := by omega
      obtain ⟨hrep, href, hbal, hkle, hmul⟩ := ih I' hpot'
      refine ⟨fun i hi => (hrep i hi).trans (I.split_represents j _ hΔ0 hΔ i hi),
        isRefinementOf_trans href (I.split_isRefinementOf j _ hΔ0 hΔ),
        hbal,
        by change I.k + 1 ≤ _ at hkle; omega,
        ?_⟩
      change I.k + 1 ≤ _ at hkle
      have hdiff : (balanceFuel d fuel I').k - I.k = ((balanceFuel d fuel I').k - I'.k) + 1 := by
        change (balanceFuel d fuel I').k - I.k = ((balanceFuel d fuel I').k - (I.k + 1)) + 1
        omega
      rw [hdiff, Nat.mul_add, Nat.mul_one]
      omega
    · have hstep : balanceStep d I = none := by
        simp only [balanceStep, overloaded, hne, ↓reduceDIte]
      rw [hstep]
      dsimp only
      have hbal : I.IsBalanced d := by
        intro x
        by_contra hge
        exact hne ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, not_lt.mp hge⟩⟩
      exact ⟨fun _ _ => rfl, I.isRefinementOf_refl, hbal, le_rfl, by simp⟩

/-- The balanced disjoint interval sequence `B_d(I)` (`main.tex:140`; Nishimoto–Tabei 2021 for
`d = 2` and Brown–Gagie–Rossi 2022 for general `d ≥ 2`). -/
def balance (d : ℕ) (_hd : 2 ≤ d) (I : DisjointIntervalSeq n) : DisjointIntervalSeq n :=
  balanceFuel d (I.balancePotential d) I

/-- **Balancing Theorem** (Nishimoto–Tabei 2021 Lemma 6; Brown–Gagie–Rossi 2022; `main.tex:140`):
for any `d ≥ 2` and disjoint interval sequence `I` of `k` intervals, `I.balance d hd` represents
the same bijection, refines `I`, is `d`-balanced, and has at most `k + k / (d - 1)` intervals. -/
theorem balance_spec (d : ℕ) (hd : 2 ≤ d) (I : DisjointIntervalSeq n) :
    (I.balance d hd).Represents I.eval ∧
      (I.balance d hd).IsRefinementOf I ∧
      (I.balance d hd).IsBalanced d ∧
      (I.balance d hd).k ≤ I.k + I.k / (d - 1) := by
  obtain ⟨hrep, href, hbal, hkle, hpot⟩ := balanceFuel_spec hd (I.balancePotential d) I le_rfl
  refine ⟨hrep, href, hbal, ?_⟩
  have hle : (d - 1) * ((I.balance d hd).k - I.k) ≤ I.k :=
    le_trans hpot (I.balancePotential_le_k d)
  have hdiv : (I.balance d hd).k - I.k ≤ I.k / (d - 1) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    simpa [Nat.mul_comm] using hle
  omega

/-- Nishimoto–Tabei specialization (`d = 2`): `B(I)` has at most `2 * k` intervals and every output
interval contains at most `3` input interval start points (`main.tex:140`). -/
theorem balance_two_k_le (I : DisjointIntervalSeq n) :
    (I.balance 2 le_rfl).k ≤ 2 * I.k := by
  have h := (I.balance_spec 2 le_rfl).2.2.2
  omega

end DisjointIntervalSeq

/-! ## Move Data Structure `F(I)` and PLCP-Augmented Variant (`main.tex:140, 221-244`) -/

/-- Move data structure `F(I)` (`main.tex:140`) built on a `d`-balanced disjoint interval sequence
`seq` over `[0, n)`, storing `p`, `q`, and the starting input interval index `nextIdx x` containing
`q x`. -/
structure MoveDS (n d : ℕ) where
  /-- The underlying `d`-balanced disjoint interval sequence `B(I)`. -/
  seq : DisjointIntervalSeq n
  /-- `seq` is `d`-balanced (`outputCount x < 2 * d` for every `x`). -/
  balanced : seq.IsBalanced d
  /-- For each interval `x`, the input interval index containing `seq.q x`. -/
  nextIdx : Fin seq.k → Fin seq.k
  /-- `seq.q x` lies in input interval `nextIdx x`. -/
  nextIdx_spec : ∀ x, seq.p (nextIdx x) ≤ seq.q x ∧ seq.q x < seq.pEnd (nextIdx x)

namespace MoveDS

variable {n d : ℕ}

/-- Build the move data structure `F(I)` from any disjoint interval sequence `I` and `d ≥ 2`. -/
def ofDisjointIntervalSeq (d : ℕ) (hd : 2 ≤ d) (I : DisjointIntervalSeq n) : MoveDS n d :=
  let B := I.balance d hd
  { seq := B
    balanced := (I.balance_spec d hd).2.2.1
    nextIdx := fun x => B.inputIdx (B.q x)
    nextIdx_spec := fun x => B.inputIdx_spec (B.q_lt x) }

theorem seq_ofDisjointIntervalSeq (d : ℕ) (hd : 2 ≤ d) (I : DisjointIntervalSeq n) :
    (ofDisjointIntervalSeq d hd I).seq = I.balance d hd := by rfl

/-- Space usage of `F(I)` in words (`p`, `q`, and `nextIdx` arrays of length `seq.k`). -/
def wordSpace (M : MoveDS n d) : ℕ := 3 * M.seq.k

theorem wordSpace_eq (M : MoveDS n d) : M.wordSpace = 3 * M.seq.k := by rfl

/-- Inner scan loop of `Move(B(I), i, x)` starting from `x' = nextIdx x`, returning `(x', steps)`.
-/
def advanceInterval (seq : DisjointIntervalSeq n) (i' : ℕ) (x' : Fin seq.k) (steps : ℕ) :
    Fin seq.k × ℕ :=
  if h : x'.1 + 1 < seq.k then
    if seq.p ⟨x'.1 + 1, h⟩ ≤ i' then
      advanceInterval seq i' ⟨x'.1 + 1, h⟩ (steps + 1)
    else (x', steps)
  else (x', steps)
termination_by seq.k - x'.1

/-- Execute a move query `(i, x) ↦ (i', x', steps)` on `M` (`main.tex:136, 140`). -/
def moveQueryWithSteps (M : MoveDS n d) (i : ℕ) (x : Fin M.seq.k) : ℕ × Fin M.seq.k × ℕ :=
  let i' := M.seq.q x + (i - M.seq.p x)
  let res := advanceInterval M.seq i' (M.nextIdx x) 0
  (i', res.1, res.2)

/-- Move query returning `(i', x')` without the step counter. -/
def moveQuery (M : MoveDS n d) (i : ℕ) (x : Fin M.seq.k) : ℕ × Fin M.seq.k :=
  let res := M.moveQueryWithSteps i x
  (res.1, res.2.1)

theorem moveQueryWithSteps_fst (M : MoveDS n d) (i : ℕ) (x : Fin M.seq.k) :
    (M.moveQueryWithSteps i x).1 = (M.moveQuery i x).1 := by rfl

theorem moveQueryWithSteps_snd_fst (M : MoveDS n d) (i : ℕ) (x : Fin M.seq.k) :
    (M.moveQueryWithSteps i x).2.1 = (M.moveQuery i x).2 := by rfl

private theorem advanceInterval_spec (seq : DisjointIntervalSeq n) {i' : ℕ} (hi' : i' < n)
    (x0 : Fin seq.k) (hx0 : seq.p x0 ≤ i') (s : ℕ) :
    let res := advanceInterval seq i' x0 s
    seq.p res.1 ≤ i' ∧ i' < seq.pEnd res.1 ∧ res.1.1 = x0.1 + (res.2 - s) ∧ s ≤ res.2 := by
  fun_induction advanceInterval seq i' x0 s with
  | case1 x0 s h hle ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih hle
    dsimp only at h3 ⊢
    exact ⟨h1, h2, by omega, by omega⟩
  | case2 x0 s h hgt =>
    refine ⟨hx0, ?_, by dsimp only; omega, le_rfl⟩
    simp only [DisjointIntervalSeq.pEnd, h, ↓reduceDIte]; omega
  | case3 x0 s h =>
    refine ⟨hx0, ?_, by dsimp only; omega, le_rfl⟩
    simp only [DisjointIntervalSeq.pEnd, h, ↓reduceDIte]; exact hi'

/-- **Move query correctness** (`main.tex:136`): for `p x ≤ i < pEnd x`, `moveQuery M i x` returns
`(i', x')` with `i' = M.seq.eval i` and `p x' ≤ i' < pEnd x'`. -/
theorem moveQuery_correct (M : MoveDS n d) {i : ℕ} {x : Fin M.seq.k}
    (hx1 : M.seq.p x ≤ i) (hx2 : i < M.seq.pEnd x) :
    let res := M.moveQuery i x
    res.1 = M.seq.eval i ∧ M.seq.p res.2 ≤ res.1 ∧ res.1 < M.seq.pEnd res.2 := by
  have hi' : M.seq.q x + (i - M.seq.p x) < n := by
    have h1 := M.seq.p_add_len x
    have h2 := M.seq.q_add_len_le x
    omega
  have hx0 : M.seq.p (M.nextIdx x) ≤ M.seq.q x + (i - M.seq.p x) :=
    le_trans (M.nextIdx_spec x).1 (Nat.le_add_right _ _)
  obtain ⟨h1, h2, -, -⟩ := advanceInterval_spec M.seq hi' (M.nextIdx x) hx0 0
  refine ⟨(M.seq.eval_eq_of_mem hx1 hx2).symm, h1, h2⟩

/-- **Constant-time (`< 2 * d` steps) move query bound** (`main.tex:140`; Nishimoto–Tabei 2021
Section 3.2): every move query executes strictly fewer than `2 * d` scan iterations (at most `3`
iterations when `d = 2`). -/
theorem moveQuery_steps_lt (M : MoveDS n d) {i : ℕ} {x : Fin M.seq.k}
    (hx1 : M.seq.p x ≤ i) (hx2 : i < M.seq.pEnd x) :
    (M.moveQueryWithSteps i x).2.2 < 2 * d := by
  set i' := M.seq.q x + (i - M.seq.p x)
  have hi'_lt_end : i' < M.seq.q x + M.seq.len x := by
    have := M.seq.p_add_len x; omega
  have hi'_lt_n : i' < n := lt_of_lt_of_le hi'_lt_end (M.seq.q_add_len_le x)
  have hx0 : M.seq.p (M.nextIdx x) ≤ i' := le_trans (M.nextIdx_spec x).1 (Nat.le_add_right _ _)
  obtain ⟨hp_le, -, hval, -⟩ := advanceInterval_spec M.seq hi'_lt_n (M.nextIdx x) hx0 0
  set res := advanceInterval M.seq i' (M.nextIdx x) 0
  have hres_lt : res.1.1 < M.seq.k := res.1.2
  have hval' : res.1.1 = (M.nextIdx x).1 + res.2 := by simpa only [Nat.sub_zero] using hval
  change res.2 < 2 * d
  -- Each stepped-over interval `nextIdx x + 1 + t` (`t < res.2`) starts in `outputStarts x`.
  have hsteps_le : res.2 ≤ M.seq.outputCount x := by
    let f : Fin res.2 → Fin M.seq.k := fun t => ⟨(M.nextIdx x).1 + 1 + t.1, by have := t.2; omega⟩
    have hf_inj : Function.Injective f := by
      intro a b hab
      ext; have := congrArg Fin.val hab; simp only [f] at this; omega
    have hf_mem : ∀ t : Fin res.2, f t ∈ M.seq.outputStarts x := by
      intro t
      rw [DisjointIntervalSeq.outputStarts, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · have hstep : (M.nextIdx x).1 + 1 < M.seq.k := by have := t.2; omega
        have hq_lt : M.seq.q x < M.seq.p ⟨(M.nextIdx x).1 + 1, hstep⟩ := by
          have := (M.nextIdx_spec x).2
          simpa only [DisjointIntervalSeq.pEnd, hstep, ↓reduceDIte] using this
        have hmono : M.seq.p ⟨(M.nextIdx x).1 + 1, hstep⟩ ≤ M.seq.p (f t) :=
          M.seq.p_strictMono.monotone (show (⟨(M.nextIdx x).1 + 1, hstep⟩ : Fin M.seq.k) ≤ f t by
            change (M.nextIdx x).1 + 1 ≤ (M.nextIdx x).1 + 1 + t.1; omega)
        omega
      · have hle : M.seq.p (f t) ≤ M.seq.p res.1 :=
          M.seq.p_strictMono.monotone (show f t ≤ res.1 by
            change (M.nextIdx x).1 + 1 + t.1 ≤ res.1.1; have := t.2; omega)
        omega
    have hsub : Finset.univ.image f ⊆ M.seq.outputStarts x := by
      intro y hy
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hy
      exact hf_mem t
    calc
      res.2 = (Finset.univ : Finset (Fin res.2)).card := by simp
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ (M.seq.outputStarts x).card := Finset.card_le_card hsub
      _ = M.seq.outputCount x := rfl
  exact lt_of_le_of_lt hsteps_le (M.balanced x)

/-- Space bound for `ofDisjointIntervalSeq`: `wordSpace ≤ 3 * (I.k + I.k / (d - 1))`. -/
theorem wordSpace_ofDisjointIntervalSeq_le (d : ℕ) (hd : 2 ≤ d) (I : DisjointIntervalSeq n) :
    (ofDisjointIntervalSeq d hd I).wordSpace ≤ 3 * (I.k + I.k / (d - 1)) := by
  have h := (I.balance_spec d hd).2.2.2
  rw [wordSpace]
  change 3 * (I.balance d hd).k ≤ 3 * (I.k + I.k / (d - 1))
  omega

/-- At `d = 2` (Nishimoto–Tabei), `F(I)` uses at most `6 * I.k` words and at most `3` scan steps.
-/
theorem wordSpace_two_le (I : DisjointIntervalSeq n) :
    (ofDisjointIntervalSeq 2 le_rfl I).wordSpace ≤ 6 * I.k := by
  have h := wordSpace_ofDisjointIntervalSeq_le 2 le_rfl I
  omega

end MoveDS

/-- A move data structure augmented with an auxiliary per-interval array `extra : Fin seq.k → ℕ`
(storing `PLCP[p⁺_x]` for `F(I_{φ, PLCP})` or `PLCP[φ⁻¹(p⁻_x)]` for `F(I_{φ⁻¹, PLCP})`,
`main.tex:225, 243`). -/
structure AugmentedMoveDS (n d : ℕ) where
  /-- The underlying move data structure. -/
  base : MoveDS n d
  /-- Auxiliary value stored at the start of each balanced input interval. -/
  extra : Fin base.seq.k → ℕ

namespace AugmentedMoveDS

variable {n d : ℕ}

/-- Space usage of an augmented move data structure in words (`4 * k'` words). -/
def wordSpace (A : AugmentedMoveDS n d) : ℕ := 4 * A.base.seq.k

theorem wordSpace_eq (A : AugmentedMoveDS n d) : A.wordSpace = 4 * A.base.seq.k := by rfl

/-- Compute the augmented value `extra x - (i - p x)` in `O(1)` time (`main.tex:225, 243`). -/
def evalExtra (A : AugmentedMoveDS n d) (i : ℕ) (x : Fin A.base.seq.k) : ℕ :=
  A.extra x - (i - A.base.seq.p x)

theorem evalExtra_eq (A : AugmentedMoveDS n d) (i : ℕ) (x : Fin A.base.seq.k) :
    A.evalExtra i x = A.extra x - (i - A.base.seq.p x) := by rfl

/-- Combined query returning `(i', x', evalExtra i x, steps)`. -/
def queryWithSteps (A : AugmentedMoveDS n d) (i : ℕ) (x : Fin A.base.seq.k) :
    ℕ × Fin A.base.seq.k × ℕ × ℕ :=
  let (i', x', steps) := A.base.moveQueryWithSteps i x
  (i', x', A.evalExtra i x, steps)

theorem queryWithSteps_fst (A : AugmentedMoveDS n d) (i : ℕ) (x : Fin A.base.seq.k) :
    (A.queryWithSteps i x).1 = (A.base.moveQuery i x).1 := by rfl

theorem queryWithSteps_snd_fst (A : AugmentedMoveDS n d) (i : ℕ) (x : Fin A.base.seq.k) :
    (A.queryWithSteps i x).2.1 = (A.base.moveQuery i x).2 := by rfl

theorem queryWithSteps_extra (A : AugmentedMoveDS n d) (i : ℕ) (x : Fin A.base.seq.k) :
    (A.queryWithSteps i x).2.2.1 = A.evalExtra i x := by rfl

theorem queryWithSteps_steps (A : AugmentedMoveDS n d) (i : ℕ) (x : Fin A.base.seq.k) :
    (A.queryWithSteps i x).2.2.2 = (A.base.moveQueryWithSteps i x).2.2 := by rfl

theorem queryWithSteps_steps_lt (A : AugmentedMoveDS n d) {i : ℕ} {x : Fin A.base.seq.k}
    (hx1 : A.base.seq.p x ≤ i) (hx2 : i < A.base.seq.pEnd x) :
    (A.queryWithSteps i x).2.2.2 < 2 * d :=
  A.base.moveQuery_steps_lt hx1 hx2

end AugmentedMoveDS

end Papers.arxiv_2505_15698
