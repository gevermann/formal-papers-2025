module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Rohwedder, "ETH-Tight FPT Algorithm
   for Makespan Minimization on Uniform Machines", arXiv:2501.04859,
   https://arxiv.org/abs/2501.04859. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2501_04859/README.md.
-/

public import Papers.arxiv_2501_04859.Defs
public import Papers.arxiv_2501_04859.Steinitz
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Choice Integer Programming: Balanced Breakpoints and Steinitz Path Lemma

This module formalizes the balanced breakpoint schedule, the layered DAG, and Lemma
`lem:steinitz-path` (`main.tex:375-480`) of `arXiv:2501.04859`.

## Main definitions

* `Papers.arxiv_2501_04859.truncDiv`: integer division truncated toward zero, giving an exact
  integer anchor within `< 1` of any rational multiple `d_k * b_r`.
* `Papers.arxiv_2501_04859.sortedBreakpoints`: balanced breakpoint sequence
  `(S_1, d_1), …, (S_t, d_t)` (`main.tex:389-398`).
* `Papers.arxiv_2501_04859.MultiChoiceILP.IsLayeredPath`: valid paths in the layered DAG
  `V_0, …, V_t` with window radius `4 * d * Δ * |P|` (`main.tex:399-413`).

## Main results

* `Papers.arxiv_2501_04859.mem_take_sortedBreakpoints_iff`: exact characterization of the
  breakpoints of block `q` occurring in the first `k` steps (`i ≤ s_q`).
* `Papers.arxiv_2501_04859.prefix_count_bounds`: exact prefix-count invariant
  `0 ≤ d_k - s_S / t_S ≤ 1 / t_S` at every iteration `k ∈ {0, …, t}`.
* `Papers.arxiv_2501_04859.MultiChoiceILP.isFeasibleEq_pathVector`: every path in the layered
  DAG yields a feasible solution to Multi-Choice ILP of equal objective weight (`main.tex:415-416`).
* `Papers.arxiv_2501_04859.MultiChoiceILP.lemma_steinitz_path`: Lemma `lem:steinitz-path`
  (`main.tex:420-480`) — every feasible solution `x` corresponds to a valid path of exact weight
  `cᵀ x` in the layered DAG, proved via `steinitz_lemma_pi_inf`.
-/

public section

namespace Papers.arxiv_2501_04859

/-! ### 1. Exact Truncated-Toward-Zero Integer Division -/

/-- Integer division of `z : ℤ` by `q : ℕ` truncated toward zero. -/
@[expose]
def truncDiv (z : ℤ) (q : ℕ) : ℤ :=
  if z < 0 then -((z.natAbs / q : ℕ) : ℤ) else ((z.natAbs / q : ℕ) : ℤ)

theorem truncDiv_zero_left (q : ℕ) : truncDiv 0 q = 0 := by
  simp [truncDiv]

theorem truncDiv_of_neg {z : ℤ} (hz : z < 0) (q : ℕ) :
    truncDiv z q = -((z.natAbs / q : ℕ) : ℤ) := by
  simp [truncDiv, hz]

theorem truncDiv_of_nonneg {z : ℤ} (hz : 0 ≤ z) (q : ℕ) :
    truncDiv z q = ((z.natAbs / q : ℕ) : ℤ) := by
  simp [truncDiv, not_lt.mpr hz]

theorem truncDiv_mul_self (z : ℤ) {q : ℕ} (hq : 0 < q) :
    truncDiv ((q : ℤ) * z) q = z := by
  unfold truncDiv
  have hmul : ((q : ℤ) * z).natAbs / q = z.natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_div_cancel_left _ hq]
  rw [hmul]
  have hqpos : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr hq
  by_cases hz : z < 0
  · have hneg : (q : ℤ) * z < 0 := mul_neg_of_pos_of_neg hqpos hz
    simp only [hneg, ↓reduceIte]
    omega
  · have hnonneg : ¬ (q : ℤ) * z < 0 := not_lt.mpr (mul_nonneg hqpos.le (not_lt.mp hz))
    simp only [hnonneg, ↓reduceIte]
    omega

theorem abs_div_sub_truncDiv_lt_one (z : ℤ) {q : ℕ} (hq : 0 < q) :
    |(z : ℝ) / (q : ℝ) - (truncDiv z q : ℝ)| < 1 := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hdiv : z.natAbs / q * q ≤ z.natAbs := Nat.div_mul_le_self z.natAbs q
  have hlt : z.natAbs < (z.natAbs / q + 1) * q := by
    have hmod := Nat.mod_lt z.natAbs hq
    have hdm := Nat.div_add_mod z.natAbs q
    nlinarith
  have hdivR : ((z.natAbs / q : ℕ) : ℝ) * (q : ℝ) ≤ (z.natAbs : ℝ) := by exact_mod_cast hdiv
  have hltR : (z.natAbs : ℝ) < (((z.natAbs / q : ℕ) : ℝ) + 1) * (q : ℝ) := by exact_mod_cast hlt
  have hlo : ((z.natAbs / q : ℕ) : ℝ) ≤ (z.natAbs : ℝ) / (q : ℝ) :=
    (le_div_iff₀ hqR).mpr hdivR
  have hhi : (z.natAbs : ℝ) / (q : ℝ) < ((z.natAbs / q : ℕ) : ℝ) + 1 :=
    (div_lt_iff₀ hqR).mpr hltR
  unfold truncDiv
  by_cases hz : z < 0
  · simp only [hz, ↓reduceIte, Int.cast_neg, Int.cast_natCast]
    have hz_int : z = -(z.natAbs : ℤ) := by omega
    have hz_eq : (z : ℝ) = -(z.natAbs : ℝ) := by
      rw [hz_int]
      simp
    rw [hz_eq, neg_div, abs_lt]
    constructor <;> linarith
  · simp only [hz, ↓reduceIte, Int.cast_natCast]
    have hz_int : z = (z.natAbs : ℤ) := by omega
    have hz_eq : (z : ℝ) = (z.natAbs : ℝ) := by
      rw [hz_int]
      simp
    rw [hz_eq, abs_lt]
    constructor <;> linarith

theorem natAbs_sub_truncDiv_le_of_abs_le {x z : ℤ} {q R : ℕ} (hq : 0 < q)
    (h : |(x : ℝ) - (z : ℝ) / (q : ℝ)| ≤ (R : ℝ)) :
    (x - truncDiv z q).natAbs ≤ R := by
  have h1 := abs_div_sub_truncDiv_lt_one z hq
  have htri : |(x : ℝ) - (truncDiv z q : ℝ)| < (R : ℝ) + 1 := by
    have heq : (x : ℝ) - (truncDiv z q : ℝ) =
        ((x : ℝ) - (z : ℝ) / (q : ℝ)) + ((z : ℝ) / (q : ℝ) - (truncDiv z q : ℝ)) := by ring
    rw [heq]
    calc |((x : ℝ) - (z : ℝ) / (q : ℝ)) + ((z : ℝ) / (q : ℝ) - (truncDiv z q : ℝ))|
        ≤ |(x : ℝ) - (z : ℝ) / (q : ℝ)| + |(z : ℝ) / (q : ℝ) - (truncDiv z q : ℝ)| :=
          abs_add_le _ _
      _ < (R : ℝ) + 1 := add_lt_add_of_le_of_lt h h1
  have habs_cast : ((x - truncDiv z q).natAbs : ℝ) = |(x : ℝ) - (truncDiv z q : ℝ)| := by
    rw [← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs]
    simp
  rw [← habs_cast] at htri
  have hnat : (x - truncDiv z q).natAbs < R + 1 := by exact_mod_cast htri
  omega

/-! ### 2. Balanced Breakpoint Schedule (`main.tex:380-398`) -/

/-- Exact total linear-order comparator on breakpoint pairs `(q, i)` representing `i / t_q`,
with tie-breaking by block index `q` then step `i`. -/
@[expose]
def bpLe (targets : List ℕ) (a b : ℕ × ℕ) : Bool :=
  let ta := targets.getD a.1 1
  let tb := targets.getD b.1 1
  let lhs := a.2 * tb
  let rhs := b.2 * ta
  decide (lhs < rhs ∨ (lhs = rhs ∧ (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2))))

/-- Insert an element into a sorted list using `List.filter` (making Turing-machine
polynomial-time certification immediate). -/
@[expose]
def insertSortedBy (le : (ℕ × ℕ) → (ℕ × ℕ) → Bool) (ys : List (ℕ × ℕ)) (x : ℕ × ℕ) :
    List (ℕ × ℕ) :=
  ys.filter (fun y => !le x y) ++ [x] ++ ys.filter (fun y => le x y)

/-- Unsorted list of all breakpoint pairs `(q, i)` with `q < targets.length` and
`1 ≤ i ≤ targets[q]`. -/
@[expose]
def rawBreakpoints (targets : List ℕ) : List (ℕ × ℕ) :=
  (List.range targets.length).flatMap fun q =>
    (List.range (targets.getD q 0)).map fun r => (q, r + 1)

/-- Balanced sorted breakpoint schedule `(S_1, i_1), …, (S_t, i_t)` (`main.tex:395-398`). -/
@[expose]
def sortedBreakpoints (targets : List ℕ) : List (ℕ × ℕ) :=
  (rawBreakpoints targets).foldl (insertSortedBy (bpLe targets)) []

/-- Numerator `n_k` of breakpoint `d_k = n_k / t_k` at layer `k ∈ {0, …, t}` (`d_0 = 0`). -/
@[expose]
def bpNum (bps : List (ℕ × ℕ)) (k : ℕ) : ℕ :=
  if k = 0 then 0 else (bps.getD (k - 1) (0, 0)).2

/-- Denominator `t_k ≥ 1` of breakpoint `d_k = n_k / t_k` at layer `k ∈ {0, …, t}` (`t_0 = 1`). -/
@[expose]
def bpDen (targets : List ℕ) (bps : List (ℕ × ℕ)) (k : ℕ) : ℕ :=
  if k = 0 then 1 else max (targets.getD (bps.getD (k - 1) (0, 0)).1 1) 1

/-- Semantic characterization of the breakpoint comparison predicate `bpLe`. -/
theorem bpLe_iff (targets : List ℕ) (a b : ℕ × ℕ) :
    bpLe targets a b = true ↔
      let ta := targets.getD a.1 1
      let tb := targets.getD b.1 1
      a.2 * tb < b.2 * ta ∨ (a.2 * tb = b.2 * ta ∧ (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2))) := by
  simp [bpLe]

/-- `insertSortedBy` partitions `ys` into elements strictly before `x` and at least `x`. -/
theorem insertSortedBy_eq_filter_append (le : (ℕ × ℕ) → (ℕ × ℕ) → Bool)
    (ys : List (ℕ × ℕ)) (x : ℕ × ℕ) :
    insertSortedBy le ys x =
      ys.filter (fun y => !le x y) ++ [x] ++ ys.filter (fun y => le x y) := by
  rfl

theorem bpNum_zero (bps : List (ℕ × ℕ)) : bpNum bps 0 = 0 := by rfl

theorem bpNum_succ (bps : List (ℕ × ℕ)) (k : ℕ) :
    bpNum bps (k + 1) = (bps.getD k (0, 0)).2 := by
  simp [bpNum]

theorem bpDen_zero (targets : List ℕ) (bps : List (ℕ × ℕ)) :
    bpDen targets bps 0 = 1 := by rfl

theorem bpDen_succ (targets : List ℕ) (bps : List (ℕ × ℕ)) (k : ℕ) :
    bpDen targets bps (k + 1) = max (targets.getD (bps.getD k (0, 0)).1 1) 1 := by
  simp [bpDen]

private theorem list_getD_eq_getElem {α : Type*} (l : List α) {i : ℕ} (hi : i < l.length)
    (d : α) : l.getD i d = l[i]'hi := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem flatMap_ite_eq_of_nodup {α β : Type*} [DecidableEq α] (l : List α)
    (hnd : l.Nodup) {q : α} (hq : q ∈ l) (val : List β) :
    l.flatMap (fun a => if a = q then val else []) = val := by
  induction l with
  | nil => simp at hq
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.flatMap_cons]
    by_cases ha : a = q
    · subst ha
      simp only [↓reduceIte]
      have hnil : t.flatMap (fun x => if x = a then val else []) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro x hx
        have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
        simp [hne]
      rw [hnil, List.append_nil]
    · simp only [ha, ↓reduceIte, List.nil_append]
      exact ih hnd.2 (List.mem_of_ne_of_mem (Ne.symm ha) hq)

private theorem bpLe_total (targets : List ℕ) (a b : ℕ × ℕ) :
    bpLe targets a b = true ∨ bpLe targets b a = true := by
  unfold bpLe
  simp only [decide_eq_true_eq]
  omega

private theorem bpLe_trans (targets : List ℕ) {a b c : ℕ × ℕ}
    (ha : 0 < targets.getD a.1 1) (hb : 0 < targets.getD b.1 1) (hc : 0 < targets.getD c.1 1)
    (hab : bpLe targets a b = true) (hbc : bpLe targets b c = true) :
    bpLe targets a c = true := by
  unfold bpLe at hab hbc ⊢
  simp only [decide_eq_true_eq] at hab hbc ⊢
  set ta := targets.getD a.1 1
  set tb := targets.getD b.1 1
  set tc := targets.getD c.1 1
  have h1 : a.2 * tb ≤ b.2 * ta := by omega
  have h2 : b.2 * tc ≤ c.2 * tb := by omega
  have hmul : a.2 * tc * tb ≤ c.2 * ta * tb := by
    calc a.2 * tc * tb = (a.2 * tb) * tc := by ring
      _ ≤ (b.2 * ta) * tc := Nat.mul_le_mul_right tc h1
      _ = (b.2 * tc) * ta := by ring
      _ ≤ (c.2 * tb) * ta := Nat.mul_le_mul_right ta h2
      _ = c.2 * ta * tb := by ring
  have hle : a.2 * tc ≤ c.2 * ta := Nat.le_of_mul_le_mul_right hmul hb
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact Or.inl hlt
  · right
    refine ⟨heq, ?_⟩
    have heq_mul : a.2 * tc * tb = c.2 * ta * tb := congrArg (· * tb) heq
    have heq1 : a.2 * tb = b.2 * ta := by
      rcases lt_or_eq_of_le h1 with hlt1 | heq1
      · have hstrict : a.2 * tc * tb < c.2 * ta * tb := by
          calc a.2 * tc * tb = (a.2 * tb) * tc := by ring
            _ < (b.2 * ta) * tc := Nat.mul_lt_mul_of_pos_right hlt1 hc
            _ = (b.2 * tc) * ta := by ring
            _ ≤ (c.2 * tb) * ta := Nat.mul_le_mul_right ta h2
            _ = c.2 * ta * tb := by ring
        omega
      · exact heq1
    have heq2 : b.2 * tc = c.2 * tb := by
      rcases lt_or_eq_of_le h2 with hlt2 | heq2
      · have hstrict : a.2 * tc * tb < c.2 * ta * tb := by
          calc a.2 * tc * tb = (a.2 * tb) * tc := by ring
            _ ≤ (b.2 * ta) * tc := Nat.mul_le_mul_right tc h1
            _ = (b.2 * tc) * ta := by ring
            _ < (c.2 * tb) * ta := Nat.mul_lt_mul_of_pos_right hlt2 ha
            _ = c.2 * ta * tb := by ring
        omega
      · exact heq2
    omega

private theorem perm_insertSortedBy (le : (ℕ × ℕ) → (ℕ × ℕ) → Bool)
    (ys : List (ℕ × ℕ)) (x : ℕ × ℕ) :
    (insertSortedBy le ys x).Perm (x :: ys) := by
  unfold insertSortedBy
  have hfilt : (ys.filter (fun y => !le x y) ++ ys.filter (fun y => le x y)).Perm ys := by
    induction ys with
    | nil => simp
    | cons y t ih =>
      by_cases h : le x y = true
      · simp only [List.filter_cons, h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact List.perm_middle.trans (List.Perm.cons y ih)
      · have hf : le x y = false := Bool.eq_false_iff.mpr h
        simp only [List.filter_cons, hf, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
          List.cons_append]
        exact List.Perm.cons y ih
  rw [List.append_assoc]
  exact List.perm_middle.trans (List.Perm.cons x hfilt)

private theorem pairwise_insertSortedBy (targets : List ℕ) {ys : List (ℕ × ℕ)} {x : ℕ × ℕ}
    (hx_pos : 0 < targets.getD x.1 1)
    (hys_pos : ∀ y ∈ ys, 0 < targets.getD y.1 1)
    (hpair : ys.Pairwise (fun a b => bpLe targets a b = true)) :
    (insertSortedBy (bpLe targets) ys x).Pairwise (fun a b => bpLe targets a b = true) := by
  unfold insertSortedBy
  rw [List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.pairwise_append]
    refine ⟨hpair.filter _, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
    rw [List.mem_singleton.mp hb]
    have hnot : bpLe targets x a = false := by
      simpa using (List.mem_filter.mp ha).2
    rcases bpLe_total targets a x with h | h
    · exact h
    · rw [h] at hnot
      exact absurd hnot (by decide)
  · exact hpair.filter _
  · intro a ha b hb
    have hxb : bpLe targets x b = true := (List.mem_filter.mp hb).2
    have hb_pos : 0 < targets.getD b.1 1 := hys_pos b (List.mem_filter.mp hb).1
    rcases List.mem_append.mp ha with ha1 | ha2
    · have ha_pos : 0 < targets.getD a.1 1 := hys_pos a (List.mem_filter.mp ha1).1
      have hnot : bpLe targets x a = false := by simpa using (List.mem_filter.mp ha1).2
      have hax : bpLe targets a x = true := by
        rcases bpLe_total targets a x with h | h
        · exact h
        · rw [h] at hnot; exact absurd hnot (by decide)
      exact bpLe_trans targets ha_pos hx_pos hb_pos hax hxb
    · rw [List.mem_singleton.mp ha2]
      exact hxb

theorem mem_rawBreakpoints_iff (targets : List ℕ) (p : ℕ × ℕ) :
    p ∈ rawBreakpoints targets ↔
      p.1 < targets.length ∧ 1 ≤ p.2 ∧ p.2 ≤ targets.getD p.1 0 := by
  unfold rawBreakpoints
  simp only [List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨q, hq, r, hr, rfl⟩
    exact ⟨hq, by omega, by simpa using hr⟩
  · rintro ⟨hq, h1, hle⟩
    refine ⟨p.1, hq, p.2 - 1, by omega, ?_⟩
    ext
    · rfl
    · simp; omega

theorem length_rawBreakpoints (targets : List ℕ) :
    (rawBreakpoints targets).length = targets.sum := by
  unfold rawBreakpoints
  rw [List.length_flatMap]
  simp only [List.length_map, List.length_range]
  have hmap : (List.range targets.length).map (fun q => targets.getD q 0) = targets := by
    refine List.ext_getElem ?_ fun i h1 h2 => ?_
    · simp
    · simp [List.getD_eq_getElem?_getD, h2]
  rw [hmap]

theorem nodup_rawBreakpoints (targets : List ℕ) : (rawBreakpoints targets).Nodup := by
  unfold rawBreakpoints
  rw [List.nodup_flatMap]
  refine ⟨fun q _ => ?_, ?_⟩
  · exact (List.nodup_range).map fun r₁ r₂ h => by
      have : r₁ + 1 = r₂ + 1 := congrArg Prod.snd h
      omega
  · refine (List.nodup_range).pairwise_of_forall_ne fun q₁ _ q₂ _ hne => ?_
    change List.Disjoint _ _
    rw [List.disjoint_left]
    intro p hp1 hp2
    rcases List.mem_map.mp hp1 with ⟨r₁, _, rfl⟩
    rcases List.mem_map.mp hp2 with ⟨r₂, _, h⟩
    exact hne (congrArg Prod.fst h).symm

theorem perm_sortedBreakpoints (targets : List ℕ) :
    (sortedBreakpoints targets).Perm (rawBreakpoints targets) := by
  unfold sortedBreakpoints
  suffices ∀ (xs acc : List (ℕ × ℕ)),
      (xs.foldl (insertSortedBy (bpLe targets)) acc).Perm (xs ++ acc) by
    simpa using this (rawBreakpoints targets) []
  intro xs
  induction xs with
  | nil => intro acc; simp
  | cons x t ih =>
    intro acc
    simp only [List.foldl_cons, List.cons_append]
    exact (ih _).trans
      ((List.Perm.append_left t (perm_insertSortedBy _ acc x)).trans List.perm_middle)

theorem length_sortedBreakpoints (targets : List ℕ) :
    (sortedBreakpoints targets).length = targets.sum :=
  (perm_sortedBreakpoints targets).length_eq.trans (length_rawBreakpoints targets)

theorem nodup_sortedBreakpoints (targets : List ℕ) : (sortedBreakpoints targets).Nodup :=
  (perm_sortedBreakpoints targets).nodup_iff.mpr (nodup_rawBreakpoints targets)

theorem mem_sortedBreakpoints_iff (targets : List ℕ) (p : ℕ × ℕ) :
    p ∈ sortedBreakpoints targets ↔
      p.1 < targets.length ∧ 1 ≤ p.2 ∧ p.2 ≤ targets.getD p.1 0 :=
  (perm_sortedBreakpoints targets).mem_iff.trans (mem_rawBreakpoints_iff targets p)

theorem pairwise_sortedBreakpoints (targets : List ℕ) :
    (sortedBreakpoints targets).Pairwise (fun a b => bpLe targets a b = true) := by
  unfold sortedBreakpoints
  have hpos : ∀ p ∈ rawBreakpoints targets, 0 < targets.getD p.1 1 := by
    intro p hp
    rcases (mem_rawBreakpoints_iff targets p).mp hp with ⟨hq, h1, hle⟩
    have heq : targets.getD p.1 1 = targets.getD p.1 0 := by
      simp [List.getD_eq_getElem?_getD, hq]
    omega
  suffices ∀ (xs acc : List (ℕ × ℕ)),
      (∀ p ∈ xs, 0 < targets.getD p.1 1) →
      (∀ p ∈ acc, 0 < targets.getD p.1 1) →
      acc.Pairwise (fun a b => bpLe targets a b = true) →
      (xs.foldl (insertSortedBy (bpLe targets)) acc).Pairwise
        (fun a b => bpLe targets a b = true) from
    this (rawBreakpoints targets) [] hpos (by simp) List.Pairwise.nil
  intro xs
  induction xs with
  | nil => intro acc _ _ hacc; exact hacc
  | cons x t ih =>
    intro acc hxs hacc hpacc
    simp only [List.foldl_cons]
    refine ih _ (fun p hp => hxs p (List.mem_cons_of_mem x hp)) ?_
      (pairwise_insertSortedBy targets (hxs x List.mem_cons_self) hacc hpacc)
    intro p hp
    rcases List.mem_cons.mp ((perm_insertSortedBy _ acc x).subset hp) with rfl | hp'
    · exact hxs p List.mem_cons_self
    · exact hacc p hp'

theorem count_sortedBreakpoints_block (targets : List ℕ) {q : ℕ} (hq : q < targets.length) :
    ((sortedBreakpoints targets).filter fun p => p.1 == q).length = targets.getD q 0 := by
  have hperm := (perm_sortedBreakpoints targets).filter (fun p => p.1 == q)
  rw [hperm.length_eq]
  unfold rawBreakpoints
  rw [List.filter_flatMap]
  have hstep : ∀ q' ∈ List.range targets.length,
      (((List.range (targets.getD q' 0)).map fun r => (q', r + 1)).filter fun p => p.1 == q) =
        if q' = q then (List.range (targets.getD q 0)).map fun r => (q, r + 1) else [] := by
    intro q' _
    by_cases hqq : q' = q
    · subst hqq; simp
    · simp [hqq]
  rw [List.flatMap_congr hstep,
    flatMap_ite_eq_of_nodup (List.range targets.length) List.nodup_range (List.mem_range.mpr hq),
    List.length_map, List.length_range]

theorem bpDen_pos (targets : List ℕ) (bps : List (ℕ × ℕ)) (k : ℕ) :
    0 < bpDen targets bps k := by
  unfold bpDen
  split_ifs <;> omega

/-- Exact characterization of which breakpoints `(q, i)` occur in the first `k` elements of
`sortedBreakpoints targets`: they are precisely `1 ≤ i ≤ s_q`, where `s_q` is the count of
occurrences of block `q` in the first `k` elements. -/
theorem mem_take_sortedBreakpoints_iff (targets : List ℕ) (k : ℕ) {q : ℕ}
    (hq : q < targets.length) {i : ℕ} (hi1 : 1 ≤ i) (hile : i ≤ targets.getD q 0) :
    (q, i) ∈ (sortedBreakpoints targets).take k ↔
      i ≤ (((sortedBreakpoints targets).take k).filter fun p => p.1 == q).length := by
  set bps := sortedBreakpoints targets
  set s := ((bps.take k).filter fun p => p.1 == q).length
  set tq := targets.getD q 0
  have hpair : bps.Pairwise (fun a b => bpLe targets a b = true) :=
    pairwise_sortedBreakpoints targets
  have hnodup : bps.Nodup := nodup_sortedBreakpoints targets
  have hdown : ∀ i₁ i₂ : ℕ, 1 ≤ i₁ → i₁ < i₂ → (q, i₂) ∈ bps.take k → (q, i₁) ∈ bps.take k := by
    intro i₁ i₂ h1 hlt hmem2
    have hmem2_all : (q, i₂) ∈ bps := List.mem_of_mem_take hmem2
    have hi2_le : i₂ ≤ tq := ((mem_sortedBreakpoints_iff targets (q, i₂)).mp hmem2_all).2.2
    have hmem1_all : (q, i₁) ∈ bps :=
      (mem_sortedBreakpoints_iff targets (q, i₁)).mpr ⟨hq, h1, by dsimp [tq] at hi2_le ⊢; omega⟩
    obtain ⟨idx₂, hidx₂_lt, hidx₂_eq⟩ := List.getElem_of_mem hmem2
    obtain ⟨idx₁, hidx₁_lt, hidx₁_eq⟩ := List.getElem_of_mem hmem1_all
    have hidx₂_k : idx₂ < k := by
      have := hidx₂_lt; rw [List.length_take] at this; omega
    have hidx₂_bps_lt : idx₂ < bps.length := by
      have := hidx₂_lt; rw [List.length_take] at this; omega
    have hidx₂_bps : bps[idx₂]'hidx₂_bps_lt = (q, i₂) := by
      simpa [List.getElem_take] using hidx₂_eq
    have hidx₁_lt2 : idx₁ < idx₂ := by
      by_contra hge
      have hne : idx₁ ≠ idx₂ := by
        intro heq; subst heq
        have : (q, i₁) = (q, i₂) := hidx₁_eq.symm.trans hidx₂_bps
        have : i₁ = i₂ := congrArg Prod.snd this
        omega
      have hle := List.pairwise_iff_getElem.mp hpair idx₂ idx₁ hidx₂_bps_lt hidx₁_lt (by omega)
      rw [hidx₂_bps, hidx₁_eq] at hle
      unfold bpLe at hle
      simp only [decide_eq_true_eq] at hle
      have hq_pos : 0 < targets.getD q 1 := by
        have heq1 : targets.getD q 1 = tq := by
          simp [tq, List.getD_eq_getElem?_getD, hq]
        omega
      rcases hle with hlt' | ⟨_, _ | ⟨_, hle'⟩⟩
      · have := Nat.mul_lt_mul_of_pos_right hlt hq_pos; omega
      · omega
      · omega
    have hlt_take : idx₁ < (bps.take k).length := by rw [List.length_take]; omega
    have hget : (bps.take k)[idx₁]'hlt_take = (q, i₁) := by
      simpa [List.getElem_take] using hidx₁_eq
    rw [← hget]
    exact List.getElem_mem hlt_take
  let F := (bps.take k).filter fun p => p.1 == q
  have hF_nodup : F.Nodup := (hnodup.sublist (List.take_sublist k bps)).filter _
  have hF_snd_nodup : (F.map Prod.snd).Nodup :=
    hF_nodup.map_on fun p₁ hp₁ p₂ hp₂ hsnd =>
      Prod.ext (by
        have h1 : p₁.1 = q := by simpa using (List.mem_filter.mp hp₁).2
        have h2 : p₂.1 = q := by simpa using (List.mem_filter.mp hp₂).2
        exact h1.trans h2.symm) hsnd
  have hF_eq_Icc : (F.map Prod.snd).toFinset = Finset.Icc 1 s := by
    have hcard : (F.map Prod.snd).toFinset.card = s := by
      rw [List.toFinset_card_of_nodup hF_snd_nodup, List.length_map]
    have hsub : (F.map Prod.snd).toFinset ⊆ Finset.Icc 1 s := by
      intro u hu
      rcases List.mem_map.mp (List.mem_toFinset.mp hu) with ⟨p, hpF, rfl⟩
      have hpq : p.1 = q := by simpa using (List.mem_filter.mp hpF).2
      have hinfo := (mem_sortedBreakpoints_iff targets p).mp
        (List.mem_of_mem_take (List.mem_filter.mp hpF).1)
      refine Finset.mem_Icc.mpr ⟨hinfo.2.1, ?_⟩
      have hIcc : Finset.Icc 1 p.2 ⊆ (F.map Prod.snd).toFinset := by
        intro j hj
        rcases Finset.mem_Icc.mp hj with ⟨hj1, hjp⟩
        have hpi : (q, p.2) ∈ bps.take k := by
          have := (List.mem_filter.mp hpF).1; rwa [← hpq]
        have hqj : (q, j) ∈ bps.take k := by
          rcases eq_or_lt_of_le hjp with rfl | hlt
          · exact hpi
          · exact hdown j p.2 hj1 hlt hpi
        exact List.mem_toFinset.mpr
          (List.mem_map.mpr ⟨(q, j), List.mem_filter.mpr ⟨hqj, by simp⟩, rfl⟩)
      have hle := Finset.card_le_card hIcc
      rw [Nat.card_Icc, hcard] at hle
      omega
    exact Finset.eq_of_subset_of_card_le hsub (by rw [Nat.card_Icc, hcard]; omega)
  constructor
  · intro hm
    have hiF : i ∈ (F.map Prod.snd).toFinset :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨(q, i), List.mem_filter.mpr ⟨hm, by simp⟩, rfl⟩)
    rw [hF_eq_Icc] at hiF
    exact (Finset.mem_Icc.mp hiF).2
  · intro his
    have hiF : i ∈ (F.map Prod.snd).toFinset := by
      rw [hF_eq_Icc]; exact Finset.mem_Icc.mpr ⟨hi1, his⟩
    rcases List.mem_map.mp (List.mem_toFinset.mp hiF) with ⟨p, hpF, hp2⟩
    have hpq : p.1 = q := by simpa using (List.mem_filter.mp hpF).2
    have hpeq : p = (q, i) := Prod.ext hpq hp2
    exact hpeq ▸ (List.mem_filter.mp hpF).1

/-- Exact prefix-count invariant (`main.tex:464-467`, sharpened): after `k` steps of the balanced
breakpoint schedule, if `s_q` is the number of increments to block `q` in the first `k` steps
(with `t_q = targets[q] > 0`), then `s_q / t_q ≤ d_k ≤ (s_q + 1) / t_q`. -/
theorem prefix_count_bounds (targets : List ℕ) {k : ℕ}
    (hk : k ≤ targets.sum) {q : ℕ} (hq : q < targets.length)
    (htq : 0 < targets.getD q 0) :
    let bps := sortedBreakpoints targets
    let s := ((bps.take k).filter fun p => p.1 == q).length
    let tq := targets.getD q 0
    let dk : ℝ := (bpNum bps k : ℝ) / (bpDen targets bps k : ℝ)
    (s : ℝ) / (tq : ℝ) ≤ dk ∧ dk ≤ ((s : ℝ) + 1) / (tq : ℝ) := by
  intro bps s tq dk
  have hlen : bps.length = targets.sum := length_sortedBreakpoints targets
  have hpair : bps.Pairwise (fun a b => bpLe targets a b = true) :=
    pairwise_sortedBreakpoints targets
  have htqR : (0 : ℝ) < (tq : ℝ) := Nat.cast_pos.mpr htq
  have hs_le : s ≤ tq := by
    have hsub : ((bps.take k).filter fun p => p.1 == q).Sublist
        (bps.filter fun p => p.1 == q) :=
      (List.take_sublist k bps).filter _
    exact hsub.length_le.trans_eq (count_sortedBreakpoints_block targets hq)
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hs0 : s = 0 := by simp [s]
    have hdk0 : dk = 0 := by simp [dk, bpNum, bpDen]
    rw [hs0, hdk0]
    simp only [Nat.cast_zero, zero_div, le_refl, true_and, zero_add]
    positivity
  · have hkm1_lt : k - 1 < bps.length := by omega
    set last := bps[k - 1]'hkm1_lt
    have hlast_info := (mem_sortedBreakpoints_iff targets last).mp (List.getElem_mem hkm1_lt)
    have hlast_t_pos : 0 < targets.getD last.1 0 := by omega
    have hnum_eq : bpNum bps k = last.2 := by
      simp only [bpNum, hk_pos.ne', ↓reduceIte, list_getD_eq_getElem bps hkm1_lt, last]
    have hden_eq : bpDen targets bps k = targets.getD last.1 0 := by
      simp only [bpDen, hk_pos.ne', ↓reduceIte, list_getD_eq_getElem bps hkm1_lt]
      have h1 : targets.getD last.1 1 = targets[last.1]'hlast_info.1 :=
        list_getD_eq_getElem targets hlast_info.1 1
      have h0 : targets.getD last.1 0 = targets[last.1]'hlast_info.1 :=
        list_getD_eq_getElem targets hlast_info.1 0
      dsimp only [last] at h1 h0 hlast_t_pos ⊢
      rw [h1, ← h0]
      exact max_eq_left hlast_t_pos
    have hdk_eq : dk = (last.2 : ℝ) / (targets.getD last.1 0 : ℝ) := by
      simp [dk, hnum_eq, hden_eq]
    have hlast_denR : (0 : ℝ) < (targets.getD last.1 0 : ℝ) := Nat.cast_pos.mpr hlast_t_pos
    have hlast_t1 : targets.getD last.1 1 = targets.getD last.1 0 :=
      (list_getD_eq_getElem targets hlast_info.1 1).trans
        (list_getD_eq_getElem targets hlast_info.1 0).symm
    have hqt1 : targets.getD q 1 = tq :=
      (list_getD_eq_getElem targets hq 1).trans (list_getD_eq_getElem targets hq 0).symm
    constructor
    · rcases Nat.eq_zero_or_pos s with hs0 | hs_pos
      · rw [hs0, Nat.cast_zero, zero_div, hdk_eq]
        positivity
      · have hmem_s : (q, s) ∈ bps.take k :=
          (mem_take_sortedBreakpoints_iff targets k hq hs_pos hs_le).mpr le_rfl
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hmem_s
        have hidx_k : idx < k := by have := hidx_lt; rw [List.length_take] at this; omega
        have hidx_bps_lt : idx < bps.length := by omega
        have hidx_bps : bps[idx]'hidx_bps_lt = (q, s) := by
          simpa [List.getElem_take] using hidx_eq
        have hcross : s * targets.getD last.1 0 ≤ last.2 * tq := by
          by_cases hlt : idx < k - 1
          · have hle := List.pairwise_iff_getElem.mp hpair idx (k - 1) hidx_bps_lt hkm1_lt hlt
            rw [hidx_bps] at hle
            unfold bpLe at hle
            simp only [decide_eq_true_eq] at hle
            dsimp only [last] at hlast_t1 ⊢
            rw [hqt1, hlast_t1] at hle
            omega
          · have heq : idx = k - 1 := by omega
            subst heq
            have hpeq : (q, s) = last := hidx_bps.symm
            rw [← hpeq]
        rw [hdk_eq, div_le_div_iff₀ htqR hlast_denR]
        exact_mod_cast hcross
    · by_cases hst : s = tq
      · rw [hst, hdk_eq]
        have hlast_le1 : (last.2 : ℝ) / (targets.getD last.1 0 : ℝ) ≤ 1 := by
          rw [div_le_one hlast_denR]
          exact_mod_cast hlast_info.2.2
        have h1_le : (1 : ℝ) ≤ ((tq : ℝ) + 1) / (tq : ℝ) := by
          rw [one_le_div htqR]
          linarith
        exact hlast_le1.trans h1_le
      · have hs1_le : s + 1 ≤ tq := by omega
        have hnot_mem : (q, s + 1) ∉ bps.take k := by
          intro hm
          have hle_s : s + 1 ≤ s :=
            (mem_take_sortedBreakpoints_iff targets k hq (by omega) hs1_le).mp hm
          omega
        have hmem_all : (q, s + 1) ∈ bps :=
          (mem_sortedBreakpoints_iff targets (q, s + 1)).mpr ⟨hq, by omega, hs1_le⟩
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hmem_all
        have hidx_ge : k ≤ idx := by
          by_contra hlt
          have htake_lt : idx < (bps.take k).length := by rw [List.length_take]; omega
          have hget : (bps.take k)[idx]'htake_lt = (q, s + 1) := by
            simpa [List.getElem_take] using hidx_eq
          exact hnot_mem (hget ▸ List.getElem_mem htake_lt)
        have hcross : last.2 * tq ≤ (s + 1) * targets.getD last.1 0 := by
          have hle := List.pairwise_iff_getElem.mp hpair (k - 1) idx hkm1_lt hidx_lt (by omega)
          rw [hidx_eq] at hle
          unfold bpLe at hle
          simp only [decide_eq_true_eq] at hle
          dsimp only [last] at hlast_t1 ⊢
          rw [hqt1, hlast_t1] at hle
          omega
        rw [hdk_eq, div_le_div_iff₀ hlast_denR htqR]
        exact_mod_cast hcross

/-! ### 3. Layered DAG and Lemma `lem:steinitz-path` (`main.tex:399-480`) -/

namespace MultiChoiceILP

variable (I : MultiChoiceILP)

/-- Window half-width `R = 4 * d * Δ * |P|` of each layer `V_k` (`main.tex:403`). -/
def layerRadius : ℕ :=
  4 * I.d * I.Δ * I.numParts

/-- Breakpoint list for `I`, computed from `List.ofFn I.target`. -/
def breakpoints : List (ℕ × ℕ) :=
  sortedBreakpoints (List.ofFn I.target)

/-- Integer center of layer `k ∈ {0, …, t}` at coordinate `r : Fin I.d`. -/
def layerCenter (k : ℕ) (r : Fin I.d) : ℤ :=
  truncDiv ((bpNum I.breakpoints k : ℤ) * I.b r)
    (bpDen (List.ofFn I.target) I.breakpoints k)

/-- Block index `S_k ∈ Fin I.numParts` scheduled at iteration `k : Fin I.totalTarget`. -/
def stepBlock (k : Fin I.totalTarget) : ℕ :=
  (I.breakpoints.getD k.val (0, 0)).1

/-- Solution vector `x_j = |{k | seq k = j}|` extracted from an increment sequence `seq`. -/
def pathVector (seq : Fin I.totalTarget → Fin I.n) (j : Fin I.n) : ℕ :=
  (Finset.univ.filter fun k : Fin I.totalTarget => seq k = j).card

/-- Partial right-hand side `∑_{j < k} A_{r, seq(j)}` after `k` steps of `seq`. -/
def pathPartialRHS (seq : Fin I.totalTarget → Fin I.n) (k : ℕ) (r : Fin I.d) : ℤ :=
  ∑ j : Fin I.totalTarget with j.val < k, I.A r (seq j)

/-- Total weight `∑_k c_{seq(k)}` of an increment sequence `seq`. -/
def pathWeight (seq : Fin I.totalTarget → Fin I.n) : ℤ :=
  ∑ k : Fin I.totalTarget, I.c (seq k)

theorem layerCenter_zero (r : Fin I.d) : I.layerCenter 0 r = 0 := by
  unfold layerCenter bpNum truncDiv
  simp

/-- A sequence `seq : Fin t → Fin n` is a **valid path in the layered DAG** (`main.tex:399-413`)
if at every step `k` it picks a variable in block `S_k`, at every layer `0 ≤ k ≤ t` its partial
RHS lies in the layer window `|b'_r - layerCenter k r| ≤ 4 d Δ |P|`, and at `k = t` it hits `b`.
-/
structure IsLayeredPath (seq : Fin I.totalTarget → Fin I.n) : Prop where
  /-- Each increment `seq k` belongs to the scheduled block `S_k`. -/
  mem_block : ∀ k : Fin I.totalTarget, (I.part (seq k)).val = I.stepBlock k
  /-- Every partial right-hand side lies inside layer `V_k`. -/
  in_layer : ∀ k : ℕ, k ≤ I.totalTarget → ∀ r : Fin I.d,
    (I.pathPartialRHS seq k r - I.layerCenter k r).natAbs ≤ I.layerRadius
  /-- The path ends at the target right-hand side `b`. -/
  end_eq : ∀ r : Fin I.d, I.pathPartialRHS seq I.totalTarget r = I.b r

theorem layerRadius_eq : I.layerRadius = 4 * I.d * I.Δ * I.numParts := by rfl

theorem breakpoints_eq : I.breakpoints = sortedBreakpoints (List.ofFn I.target) := by rfl

theorem layerCenter_eq (k : ℕ) (r : Fin I.d) :
    I.layerCenter k r =
      truncDiv ((bpNum I.breakpoints k : ℤ) * I.b r)
        (bpDen (List.ofFn I.target) I.breakpoints k) := by rfl

theorem stepBlock_eq (k : Fin I.totalTarget) :
    I.stepBlock k = (I.breakpoints.getD k.val (0, 0)).1 := by rfl

theorem pathPartialRHS_eq (seq : Fin I.totalTarget → Fin I.n) (k : ℕ) (r : Fin I.d) :
    I.pathPartialRHS seq k r = ∑ j : Fin I.totalTarget with j.val < k, I.A r (seq j) := by rfl

theorem pathWeight_eq (seq : Fin I.totalTarget → Fin I.n) :
    I.pathWeight seq = ∑ k : Fin I.totalTarget, I.c (seq k) := by rfl

theorem length_breakpoints : I.breakpoints.length = I.totalTarget := by
  unfold breakpoints
  rw [length_sortedBreakpoints, List.sum_ofFn, I.totalTarget_eq]

theorem evalA_pathVector (seq : Fin I.totalTarget → Fin I.n) (r : Fin I.d) :
    I.evalA (I.pathVector seq) r = I.pathPartialRHS seq I.totalTarget r := by
  rw [I.evalA_eq]
  unfold pathVector pathPartialRHS
  have hterm : ∀ j : Fin I.n,
      I.A r j * ((Finset.univ.filter fun k : Fin I.totalTarget => seq k = j).card : ℤ) =
        ∑ k : Fin I.totalTarget with seq k = j, I.A r (seq k) := by
    intro j
    have hconst : ∑ k : Fin I.totalTarget with seq k = j, I.A r (seq k) =
        ∑ _k : Fin I.totalTarget with seq _k = j, I.A r j :=
      Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
  simp_rw [hterm]
  rw [Finset.sum_fiberwise Finset.univ seq (fun k => I.A r (seq k))]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext k
  simp

theorem evalObj_pathVector (seq : Fin I.totalTarget → Fin I.n) :
    I.evalObj (I.pathVector seq) = I.pathWeight seq := by
  rw [I.evalObj_eq]
  unfold pathVector pathWeight
  have hterm : ∀ j : Fin I.n,
      I.c j * ((Finset.univ.filter fun k : Fin I.totalTarget => seq k = j).card : ℤ) =
        ∑ k : Fin I.totalTarget with seq k = j, I.c (seq k) := by
    intro j
    have hconst : ∑ k : Fin I.totalTarget with seq k = j, I.c (seq k) =
        ∑ _k : Fin I.totalTarget with seq _k = j, I.c j :=
      Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
  simp_rw [hterm]
  exact Finset.sum_fiberwise Finset.univ seq (fun k => I.c (seq k))

/-- **Soundness of layered paths (`main.tex:415-416`)**: every valid path in the layered DAG
produces a feasible solution to Multi-Choice ILP of equal objective weight. -/
theorem isFeasibleEq_pathVector {seq : Fin I.totalTarget → Fin I.n}
    (hpath : I.IsLayeredPath seq) :
    I.IsFeasibleEq (I.pathVector seq) ∧ I.evalObj (I.pathVector seq) = I.pathWeight seq := by
  refine ⟨(I.isFeasibleEq_iff _).mpr ⟨fun r => ?_, (I.satisfiesParts_iff _).mpr fun q => ?_⟩,
    I.evalObj_pathVector seq⟩
  · rw [I.evalA_pathVector, hpath.end_eq r]
  · unfold pathVector
    have hsum :
        ∑ j : Fin I.n with I.part j = q,
          (Finset.univ.filter fun k : Fin I.totalTarget => seq k = j).card =
          (Finset.univ.filter fun k : Fin I.totalTarget => I.part (seq k) = q).card := by
      have h1 : ∀ j : Fin I.n,
          (Finset.univ.filter fun k : Fin I.totalTarget => seq k = j).card =
            ∑ k : Fin I.totalTarget, if seq k = j then 1 else 0 := fun j => by simp
      simp_rw [h1]
      rw [Finset.sum_comm]
      have h2 : ∀ k : Fin I.totalTarget,
          (∑ j : Fin I.n with I.part j = q, if seq k = j then 1 else 0) =
            if I.part (seq k) = q then 1 else 0 := fun k => by
        rw [Finset.sum_ite_eq]
        simp
      simp_rw [h2]
      simp
    rw [hsum]
    have hlen := I.length_breakpoints
    have hblock :
        (Finset.univ.filter fun k : Fin I.totalTarget => I.part (seq k) = q).card =
          (I.breakpoints.filter fun p => p.1 == q.val).length := by
      let fbp : Fin I.totalTarget → ℕ × ℕ := fun k =>
        I.breakpoints[k.val]'(Nat.lt_of_lt_of_eq k.isLt hlen.symm)
      have hlist : I.breakpoints = List.ofFn fbp := by
        refine List.ext_getElem ?_ fun idx h1 h2 => ?_
        · simp [hlen]
        · simp [fbp]
      have hcard_ofFn : ∀ {m : ℕ} (f : Fin m → ℕ × ℕ),
          ((List.ofFn f).filter fun p => p.1 == q.val).length =
            (Finset.univ.filter fun k : Fin m => (f k).1 = q.val).card := by
        intro m f
        induction m with
        | zero => simp
        | succ m ih =>
          rw [List.ofFn_succ, List.filter_cons, Fin.card_filter_univ_succ]
          by_cases h0 : (f 0).1 = q.val
          · simp [h0, ih, Nat.add_comm]
          · simp [h0, ih]
      rw [hlist, hcard_ofFn]
      congr 1
      ext k
      have hk_lt : k.val < I.breakpoints.length := Nat.lt_of_lt_of_eq k.isLt hlen.symm
      have hsb : I.stepBlock k = (fbp k).1 := by
        unfold stepBlock
        rw [list_getD_eq_getElem I.breakpoints hk_lt]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, hpath.mem_block k, hsb]
    rw [hblock]
    unfold breakpoints
    have hq_lt : q.val < (List.ofFn I.target).length := by simp
    rw [count_sortedBreakpoints_block (List.ofFn I.target) hq_lt,
      list_getD_eq_getElem (List.ofFn I.target) hq_lt]
    simp

/-- Helper: expand nonnegative counts `x : Fin n → ℕ` on a block `S` with sum `t_q` into an
indexed family `f : Fin t_q → Fin n` with multiplicity `x j` for each `j ∈ S`. -/
private theorem exists_multiset_family {n tq : ℕ} (S : Finset (Fin n)) (x : Fin n → ℕ)
    (hsum : ∑ j ∈ S, x j = tq) :
    ∃ f : Fin tq → Fin n,
      (∀ r : Fin tq, f r ∈ S) ∧
      (∀ j ∈ S, (Finset.univ.filter fun r : Fin tq => f r = j).card = x j) := by
  classical
  let l : List (Fin n) := S.toList.flatMap fun j => List.replicate (x j) j
  have hlen : l.length = tq := by
    rw [List.length_flatMap]
    simp only [List.length_replicate]
    rw [← hsum]
    have hmap := List.sum_toFinset x S.nodup_toList
    have hto : S.toList.toFinset = S := by ext a; simp
    rw [hto] at hmap
    exact hmap.symm
  let f : Fin tq → Fin n := fun r => l[r.val]'(Nat.lt_of_lt_of_eq r.isLt hlen.symm)
  refine ⟨f, ?_, ?_⟩
  · intro r
    have hmem : f r ∈ l := List.getElem_mem _
    rcases List.mem_flatMap.mp hmem with ⟨j, hjS, hrep⟩
    rw [(List.mem_replicate.mp hrep).2]
    exact Finset.mem_toList.mp hjS
  · intro j hjS
    have hcount_l : l.count j = x j := by
      have hcount_fm : ∀ (xs : List (Fin n)), xs.Nodup → j ∈ xs →
          (xs.flatMap fun a => List.replicate (x a) a).count j = x j := by
        intro xs hnd hjx
        induction xs with
        | nil => simp at hjx
        | cons a t ih =>
          rw [List.nodup_cons] at hnd
          rw [List.flatMap_cons, List.count_append]
          by_cases haj : a = j
          · subst haj
            have hnot : (t.flatMap fun b => List.replicate (x b) b).count a = 0 := by
              rw [List.count_eq_zero]
              intro hm
              rcases List.mem_flatMap.mp hm with ⟨b, hbt, hrep⟩
              have hab : a = b := (List.mem_replicate.mp hrep).2
              exact hnd.1 (hab ▸ hbt)
            rw [hnot, add_zero, List.count_replicate_self]
          · have hzero : (List.replicate (x a) a).count j = 0 := by
              rw [List.count_eq_zero]
              intro hm
              exact haj (List.mem_replicate.mp hm).2.symm
            rw [hzero, zero_add]
            exact ih hnd.2 (List.mem_of_ne_of_mem (Ne.symm haj) hjx)
      exact hcount_fm S.toList S.nodup_toList (Finset.mem_toList.mpr hjS)
    rw [← hcount_l]
    have hl_ofFn : l = List.ofFn f := by
      refine List.ext_getElem ?_ fun idx h1 h2 => ?_
      · simp [hlen]
      · simp [f]
    rw [hl_ofFn]
    have hcount_ofFn : ∀ {m : ℕ} (g : Fin m → Fin n),
        (List.ofFn g).count j = (Finset.univ.filter fun r : Fin m => g r = j).card := by
      intro m g
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.ofFn_succ, List.count_cons, Fin.card_filter_univ_succ]
        by_cases h0 : g 0 = j
        · simp [h0, ih, Nat.add_comm]
        · simp [h0, ih]
    exact (hcount_ofFn f).symm

/-- **Lemma `lem:steinitz-path` (`main.tex:420-480`)**: Given any feasible solution `x` to
Multi-Choice Integer Programming, there exists a valid path `seq` in the layered DAG of
Section 3.1 whose induced vector is `x` and whose total weight equals `cᵀ x`, with every partial
right-hand side staying within `4 * d * Δ * |P|` of `layerCenter k`. -/
theorem lemma_steinitz_path (I : MultiChoiceILP) {x : Fin I.n → ℕ}
    (hx : I.IsFeasibleEq x) :
    ∃ seq : Fin I.totalTarget → Fin I.n,
      I.IsLayeredPath seq ∧
      I.pathVector seq = x ∧
      I.pathWeight seq = I.evalObj x := by
  classical
  obtain ⟨hAx, hparts⟩ := (I.isFeasibleEq_iff x).mp hx
  have hparts' := (I.satisfiesParts_iff x).mp hparts
  let blockRHS : Fin I.numParts → Fin I.d → ℤ := fun q r =>
    ∑ j : Fin I.n with I.part j = q, I.A r j * (x j : ℤ)
  have hblockRHS_sum : ∀ r : Fin I.d, ∑ q : Fin I.numParts, blockRHS q r = I.b r := by
    intro r
    rw [← hAx r, I.evalA_eq]
    exact Finset.sum_fiberwise Finset.univ I.part (fun j => I.A r j * (x j : ℤ))
  have hblockRHS_bound : ∀ q : Fin I.numParts, ∀ r : Fin I.d,
      |(blockRHS q r : ℝ)| ≤ (I.Δ : ℝ) * (I.target q : ℝ) := by
    intro q r
    have htri : ∀ (s : Finset (Fin I.n)) (f : Fin I.n → ℤ),
        (∑ j ∈ s, f j).natAbs ≤ ∑ j ∈ s, (f j).natAbs := by
      intro s f
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
    have hnat : (blockRHS q r).natAbs ≤ I.Δ * I.target q := by
      unfold blockRHS
      calc (∑ j : Fin I.n with I.part j = q, I.A r j * (x j : ℤ)).natAbs
          ≤ ∑ j : Fin I.n with I.part j = q, (I.A r j * (x j : ℤ)).natAbs := htri _ _
        _ = ∑ j : Fin I.n with I.part j = q, (I.A r j).natAbs * x j := by
            refine Finset.sum_congr rfl fun j _ => by rw [Int.natAbs_mul, Int.natAbs_natCast]
        _ ≤ ∑ j : Fin I.n with I.part j = q, I.Δ * x j :=
            Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (I.hA r j)
        _ = I.Δ * ∑ j : Fin I.n with I.part j = q, x j := (Finset.mul_sum ..).symm
        _ = I.Δ * I.target q := by rw [hparts' q]
    have habs_cast : |(blockRHS q r : ℝ)| = ((blockRHS q r).natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      simp
    rw [habs_cast]
    exact_mod_cast hnat
  -- Step 1: Apply Steinitz Lemma in `(ℝ^d, ‖·‖_∞)` independently to each block `q`.
  have hex_block_ord : ∀ q : Fin I.numParts,
      ∃ f : Fin (I.target q) → Fin I.n,
        (∀ s : Fin (I.target q), I.part (f s) = q) ∧
        (∀ j : Fin I.n, I.part j = q →
          (Finset.univ.filter fun s : Fin (I.target q) => f s = j).card = x j) ∧
        (∀ m : ℕ, m ≤ I.target q → ∀ r : Fin I.d,
          |((∑ s : Fin (I.target q) with s.val < m, I.A r (f s) : ℤ) : ℝ) -
            ((m : ℝ) / (I.target q : ℝ)) * (blockRHS q r : ℝ)| ≤
            2 * (I.d : ℝ) * (I.Δ : ℝ)) := by
    intro q
    let Sq : Finset (Fin I.n) := Finset.univ.filter fun j => I.part j = q
    obtain ⟨f₀, hf₀_mem, hf₀_cnt⟩ := exists_multiset_family Sq x (hparts' q)
    have hf₀_part : ∀ s : Fin (I.target q), I.part (f₀ s) = q := fun s =>
      (Finset.mem_filter.mp (hf₀_mem s)).2
    have hf₀_sumA : ∀ r : Fin I.d,
        ∑ s : Fin (I.target q), I.A r (f₀ s) = blockRHS q r := by
      intro r
      unfold blockRHS
      calc ∑ s : Fin (I.target q), I.A r (f₀ s)
          = ∑ j : Fin I.n, ∑ s : Fin (I.target q) with f₀ s = j, I.A r (f₀ s) :=
            (Finset.sum_fiberwise Finset.univ f₀ (fun s => I.A r (f₀ s))).symm
        _ = ∑ j ∈ Sq, ∑ s : Fin (I.target q) with f₀ s = j, I.A r (f₀ s) := by
            refine (Finset.sum_subset (Finset.subset_univ Sq) fun j _ hjSq => ?_).symm
            refine Finset.sum_eq_zero fun s hs => ?_
            exact absurd ((Finset.mem_filter.mp hs).2 ▸ hf₀_mem s) hjSq
        _ = ∑ j ∈ Sq, I.A r j * (x j : ℤ) := by
            refine Finset.sum_congr rfl fun j hjSq => ?_
            have hconst : ∑ s : Fin (I.target q) with f₀ s = j, I.A r (f₀ s) =
                ∑ _s : Fin (I.target q) with f₀ _s = j, I.A r j :=
              Finset.sum_congr rfl fun s hs => by rw [(Finset.mem_filter.mp hs).2]
            rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm, hf₀_cnt j hjSq]
    rcases Nat.eq_zero_or_pos (I.target q) with hq0 | hq_pos
    · refine ⟨f₀, hf₀_part, fun j hj => hf₀_cnt j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩),
        fun m hm r => ?_⟩
      have hm0 : m = 0 := by omega
      subst hm0
      simp only [Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty, Int.cast_zero,
        Nat.cast_zero, zero_div, zero_mul, sub_zero, abs_zero]
      positivity
    · rcases Nat.eq_zero_or_pos I.Δ with hΔ0 | hΔ_pos
      · refine ⟨f₀, hf₀_part, fun j hj => hf₀_cnt j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩),
          fun m _ r => ?_⟩
        have hA0 : ∀ j : Fin I.n, I.A r j = 0 := fun j =>
          Int.natAbs_eq_zero.mp (Nat.le_zero.mp (hΔ0 ▸ I.hA r j))
        have hb0 : blockRHS q r = 0 := Finset.sum_eq_zero fun j _ => by simp [hA0 j]
        have hs0 : ∑ s : Fin (I.target q) with s.val < m, I.A r (f₀ s) = 0 :=
          Finset.sum_eq_zero fun s _ => hA0 (f₀ s)
        simp [hs0, hb0, hΔ0]
      · have h2Δ_pos : (0 : ℝ) < 2 * (I.Δ : ℝ) := by positivity
        have htq_pos : (0 : ℝ) < (I.target q : ℝ) := Nat.cast_pos.mpr hq_pos
        let v : Fin (I.target q) → Fin I.d → ℝ := fun s r =>
          ((I.A r (f₀ s) : ℝ) - (blockRHS q r : ℝ) / (I.target q : ℝ)) / (2 * (I.Δ : ℝ))
        have hv_sum : ∑ s : Fin (I.target q), v s = 0 := by
          ext r
          simp only [Finset.sum_apply, Pi.zero_apply, v]
          rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ htq_pos.ne']
          have hcast : ∑ s : Fin (I.target q), (I.A r (f₀ s) : ℝ) = (blockRHS q r : ℝ) := by
            rw [← Int.cast_sum, hf₀_sumA r]
          rw [hcast, sub_self, zero_div]
        have hv_norm : ∀ s r, |v s r| ≤ 1 := by
          intro s r
          dsimp only [v]
          rw [abs_div, abs_of_pos h2Δ_pos, div_le_one h2Δ_pos]
          have h1 : |(I.A r (f₀ s) : ℝ)| ≤ (I.Δ : ℝ) := by
            have habs : |(I.A r (f₀ s) : ℝ)| = ((I.A r (f₀ s)).natAbs : ℝ) := by
              rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
            rw [habs]
            exact_mod_cast I.hA r (f₀ s)
          have h2 : |(blockRHS q r : ℝ) / (I.target q : ℝ)| ≤ (I.Δ : ℝ) := by
            rw [abs_div, abs_of_pos htq_pos, div_le_iff₀ htq_pos]
            exact hblockRHS_bound q r
          calc |(I.A r (f₀ s) : ℝ) - (blockRHS q r : ℝ) / (I.target q : ℝ)|
              ≤ |(I.A r (f₀ s) : ℝ)| + |(blockRHS q r : ℝ) / (I.target q : ℝ)| := abs_sub _ _
            _ ≤ (I.Δ : ℝ) + (I.Δ : ℝ) := add_le_add h1 h2
            _ = 2 * (I.Δ : ℝ) := by ring
        obtain ⟨π, hπ⟩ := steinitz_lemma_pi_inf v hv_sum hv_norm
        refine ⟨fun s => f₀ (π s), fun s => hf₀_part (π s), fun j hj => ?_, fun m hm r => ?_⟩
        · have hbij : (Finset.univ.filter fun s : Fin (I.target q) => f₀ (π s) = j).card =
              (Finset.univ.filter fun s : Fin (I.target q) => f₀ s = j).card := by
            refine Finset.card_bij (fun s _ => π s) ?_ ?_ ?_
            · intro s hs
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩
            · intro s₁ _ s₂ _ h
              exact π.injective h
            · intro s hs
              refine ⟨π.symm s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, π.apply_symm_apply s⟩
              simpa using (Finset.mem_filter.mp hs).2
          rw [hbij]
          exact hf₀_cnt j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
        · have hbound := hπ m hm r
          have hcard_m : (Finset.univ.filter fun s : Fin (I.target q) => s.val < m).card = m := by
            have hbij : (Finset.univ.filter fun s : Fin (I.target q) => s.val < m).card =
                (Finset.range m).card := by
              refine Finset.card_bij (fun s _ => s.val) ?_ ?_ ?_
              · intro s hs; exact Finset.mem_range.mpr (Finset.mem_filter.mp hs).2
              · intro s₁ _ s₂ _ h; exact Fin.ext h
              · intro idx hidx
                have hilt : idx < m := Finset.mem_range.mp hidx
                exact ⟨⟨idx, Nat.lt_of_lt_of_le hilt hm⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hilt⟩, rfl⟩
            rw [hbij, Finset.card_range]
          have hsum_v :
              ∑ s : Fin (I.target q) with s.val < m, v (π s) r =
                (((∑ s : Fin (I.target q) with s.val < m, I.A r (f₀ (π s)) : ℤ) : ℝ) -
                  ((m : ℝ) / (I.target q : ℝ)) * (blockRHS q r : ℝ)) / (2 * (I.Δ : ℝ)) := by
            dsimp only [v]
            rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, hcard_m,
              nsmul_eq_mul]
            congr 1
            push_cast
            ring
          rw [hsum_v, abs_div, abs_of_pos h2Δ_pos, div_le_iff₀ h2Δ_pos] at hbound
          linarith
  choose σ hσ_part hσ_cnt hσ_bound using hex_block_ord
  -- Step 2: Interleave `σ q` according to `I.breakpoints`.
  have hbp_len : I.breakpoints.length = I.totalTarget := I.length_breakpoints
  let bpAt : Fin I.totalTarget → ℕ × ℕ := fun k =>
    I.breakpoints[k.val]'(Nat.lt_of_lt_of_eq k.isLt hbp_len.symm)
  have hbp_mem : ∀ k : Fin I.totalTarget, bpAt k ∈ I.breakpoints := fun k =>
    List.getElem_mem (Nat.lt_of_lt_of_eq k.isLt hbp_len.symm)
  have hbp_fst : ∀ k : Fin I.totalTarget, (bpAt k).1 < I.numParts := by
    intro k
    have h := ((mem_sortedBreakpoints_iff (List.ofFn I.target) (bpAt k)).mp (hbp_mem k)).1
    simpa using h
  have hbp_snd : ∀ k : Fin I.totalTarget,
      1 ≤ (bpAt k).2 ∧ (bpAt k).2 ≤ I.target ⟨(bpAt k).1, hbp_fst k⟩ := by
    intro k
    have h := ((mem_sortedBreakpoints_iff (List.ofFn I.target) (bpAt k)).mp (hbp_mem k)).2
    have hq_lt : (bpAt k).1 < (List.ofFn I.target).length := by simp [hbp_fst k]
    have hget : (List.ofFn I.target).getD (bpAt k).1 0 = I.target ⟨(bpAt k).1, hbp_fst k⟩ := by
      rw [list_getD_eq_getElem (List.ofFn I.target) hq_lt]
      simp
    exact ⟨h.1, hget ▸ h.2⟩
  let blockOf : Fin I.totalTarget → Fin I.numParts := fun k => ⟨(bpAt k).1, hbp_fst k⟩
  have hbp_snd' : ∀ k : Fin I.totalTarget, 1 ≤ (bpAt k).2 ∧ (bpAt k).2 ≤ I.target (blockOf k) :=
    hbp_snd
  let stepIdxOf : (k : Fin I.totalTarget) → Fin (I.target (blockOf k)) := fun k =>
    ⟨(bpAt k).2 - 1, by have := hbp_snd' k; omega⟩
  let seq : Fin I.totalTarget → Fin I.n := fun k => σ (blockOf k) (stepIdxOf k)
  have hseq_eval : ∀ (k : Fin I.totalTarget) (q : Fin I.numParts) (hq : blockOf k = q),
      seq k = σ q ⟨(bpAt k).2 - 1, by have := hbp_snd' k; rw [← hq]; omega⟩ := by
    intro k q hq
    subst hq
    rfl
  have hseq_part : ∀ k : Fin I.totalTarget, I.part (seq k) = blockOf k := fun k =>
    hσ_part (blockOf k) (stepIdxOf k)
  have hseq_block : ∀ k : Fin I.totalTarget, (I.part (seq k)).val = I.stepBlock k := by
    intro k
    rw [hseq_part k]
    unfold stepBlock
    rw [list_getD_eq_getElem I.breakpoints (Nat.lt_of_lt_of_eq k.isLt hbp_len.symm)]
  have hbp_inj : Function.Injective bpAt := by
    intro k₁ k₂ heq
    have hnd := nodup_sortedBreakpoints (List.ofFn I.target)
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq)
  have hseq_vec : I.pathVector seq = x := by
    ext j
    unfold pathVector
    let q := I.part j
    rw [← hσ_cnt q j rfl]
    refine Finset.card_bij
      (fun k hk =>
        have hbk : blockOf k = q := (hseq_part k).symm.trans (by rw [(Finset.mem_filter.mp hk).2])
        (⟨(bpAt k).2 - 1, by have := hbp_snd' k; rw [← hbk]; omega⟩ : Fin (I.target q)))
      ?_ ?_ ?_
    · intro k hk
      have heq := (Finset.mem_filter.mp hk).2
      have hbk : blockOf k = q := (hseq_part k).symm.trans (by rw [heq])
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← hseq_eval k q hbk, heq]
    · intro k₁ hk₁ k₂ hk₂ heq_idx
      have hbk1 : blockOf k₁ = q := (hseq_part k₁).symm.trans (by rw [(Finset.mem_filter.mp hk₁).2])
      have hbk2 : blockOf k₂ = q := (hseq_part k₂).symm.trans (by rw [(Finset.mem_filter.mp hk₂).2])
      have h1 := (hbp_snd' k₁).1
      have h2 := (hbp_snd' k₂).1
      have hval : (bpAt k₁).2 - 1 = (bpAt k₂).2 - 1 := congrArg Fin.val heq_idx
      have hfst : (bpAt k₁).1 = (bpAt k₂).1 :=
        (congrArg Fin.val hbk1).trans (congrArg Fin.val hbk2).symm
      exact hbp_inj (Prod.ext hfst (by omega))
    · intro s hs
      have hq_lt : q.val < (List.ofFn I.target).length := by simp
      have hts_q : (List.ofFn I.target).getD q.val 0 = I.target q := by
        rw [list_getD_eq_getElem (List.ofFn I.target) hq_lt]; simp
      have hmem : (q.val, s.val + 1) ∈ I.breakpoints := by
        unfold breakpoints
        rw [mem_sortedBreakpoints_iff]
        exact ⟨hq_lt, by omega, by rw [hts_q]; omega⟩
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hmem
      let k : Fin I.totalTarget := ⟨idx, Nat.lt_of_lt_of_eq hidx_lt hbp_len⟩
      have hbp_k : bpAt k = (q.val, s.val + 1) := hidx_eq
      have hbk : blockOf k = q := Fin.ext (by simp [blockOf, hbp_k])
      refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [hseq_eval k q hbk]
        have hs_eq : (⟨(bpAt k).2 - 1, by have := hbp_snd' k; rw [← hbk]; omega⟩ :
            Fin (I.target q)) = s := Fin.ext (by simp [hbp_k])
        rw [hs_eq]
        exact (Finset.mem_filter.mp hs).2
      · exact Fin.ext (by simp [hbp_k])
  -- Step 3: Verify the prefix window bound `|b'_r - layerCenter k r| ≤ 4 d Δ |P|` at every `k ≤ t`.
  have hin_layer : ∀ k : ℕ, k ≤ I.totalTarget → ∀ r : Fin I.d,
      (I.pathPartialRHS seq k r - I.layerCenter k r).natAbs ≤ I.layerRadius := by
    intro k hk r
    let ts := List.ofFn I.target
    have hts_sum : ts.sum = I.totalTarget := by rw [List.sum_ofFn, I.totalTarget_eq]
    have hden_pos : 0 < bpDen ts I.breakpoints k := bpDen_pos ts I.breakpoints k
    let dk : ℝ := (bpNum I.breakpoints k : ℝ) / (bpDen ts I.breakpoints k : ℝ)
    have hrhs_split :
        I.pathPartialRHS seq k r =
          ∑ q : Fin I.numParts,
            ∑ s : Fin (I.target q) with
              s.val < ((I.breakpoints.take k).filter fun p => p.1 == q.val).length,
              I.A r (σ q s) := by
      unfold pathPartialRHS
      have hfib := Finset.sum_fiberwise
        (Finset.univ.filter fun j : Fin I.totalTarget => j.val < k) blockOf
        (fun j => I.A r (seq j))
      rw [← hfib]
      refine Finset.sum_congr rfl fun q _ => ?_
      let sq := ((I.breakpoints.take k).filter fun p => p.1 == q.val).length
      have hq_lt : q.val < ts.length := by simp [ts]
      have hts_q : ts.getD q.val 0 = I.target q := by
        rw [list_getD_eq_getElem ts hq_lt]; simp [ts]
      refine Finset.sum_bij
        (fun j hj =>
          have hbk : blockOf j = q := (Finset.mem_filter.mp hj).2
          (⟨(bpAt j).2 - 1, by have := hbp_snd' j; rw [← hbk]; omega⟩ : Fin (I.target q)))
        ?_ ?_ ?_ ?_
      · intro j hj
        have hjk : j.val < k := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
        have hbk : blockOf j = q := (Finset.mem_filter.mp hj).2
        have h1 := (hbp_snd' j).1
        have h2 := (hbp_snd' j).2
        rw [hbk] at h2
        have htake_lt : j.val < (I.breakpoints.take k).length := by
          rw [List.length_take, hbp_len]; omega
        have hmem_t : (q.val, (bpAt j).2) ∈ I.breakpoints.take k := by
          have hp_eq : (q.val, (bpAt j).2) = bpAt j :=
            Prod.ext (congrArg Fin.val hbk).symm rfl
          have hget : (I.breakpoints.take k)[j.val]'htake_lt = bpAt j := by
            simp [bpAt, List.getElem_take]
          rw [hp_eq, ← hget]
          exact List.getElem_mem htake_lt
        have hle_sq : (bpAt j).2 ≤ sq :=
          (mem_take_sortedBreakpoints_iff ts k hq_lt h1 (hts_q.symm ▸ h2)).mp hmem_t
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp only
        omega
      · intro j₁ hj₁ j₂ hj₂ heq
        have hbk1 : blockOf j₁ = q := (Finset.mem_filter.mp hj₁).2
        have hbk2 : blockOf j₂ = q := (Finset.mem_filter.mp hj₂).2
        have h1 := (hbp_snd' j₁).1
        have h2 := (hbp_snd' j₂).1
        have hval : (bpAt j₁).2 - 1 = (bpAt j₂).2 - 1 := congrArg Fin.val heq
        have hfst : (bpAt j₁).1 = (bpAt j₂).1 :=
          (congrArg Fin.val hbk1).trans (congrArg Fin.val hbk2).symm
        exact hbp_inj (Prod.ext hfst (by omega))
      · intro s hs
        have hslt : s.val < sq := (Finset.mem_filter.mp hs).2
        have hmem_t : (q.val, s.val + 1) ∈ I.breakpoints.take k :=
          (mem_take_sortedBreakpoints_iff ts k hq_lt (by omega)
            (by rw [hts_q]; omega)).mpr (by dsimp only [sq, breakpoints, ts] at hslt ⊢; omega)
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hmem_t
        have hidx_k : idx < k := by have := hidx_lt; rw [List.length_take] at this; omega
        have hidx_tot : idx < I.totalTarget := Nat.lt_of_lt_of_le hidx_k hk
        let j : Fin I.totalTarget := ⟨idx, hidx_tot⟩
        have hbp_j : bpAt j = (q.val, s.val + 1) := by
          simpa [bpAt, j, List.getElem_take] using hidx_eq
        refine ⟨j, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx_k⟩,
            Fin.ext (by simp [blockOf, hbp_j])⟩,
          Fin.ext (by simp [hbp_j])⟩
      · intro j hj
        have hbk : blockOf j = q := (Finset.mem_filter.mp hj).2
        rw [hseq_eval j q hbk]
    have hdk_le1 : dk ≤ 1 := by
      rcases Nat.eq_zero_or_pos k with rfl | hkp
      · simp [dk, bpNum, bpDen]
      · have hkm1 : k - 1 < I.breakpoints.length := by omega
        have hinfo := (mem_sortedBreakpoints_iff ts (I.breakpoints[k - 1]'hkm1)).mp
          (List.getElem_mem hkm1)
        have hpos' : 0 < ts.getD (I.breakpoints[k - 1]'hkm1).1 0 := by omega
        have hnum : bpNum I.breakpoints k = (I.breakpoints[k - 1]'hkm1).2 := by
          simp only [bpNum, hkp.ne', ↓reduceIte, list_getD_eq_getElem I.breakpoints hkm1]
        have hden : bpDen ts I.breakpoints k = ts.getD (I.breakpoints[k - 1]'hkm1).1 0 := by
          simp only [bpDen, hkp.ne', ↓reduceIte, list_getD_eq_getElem I.breakpoints hkm1]
          have h10 : ts.getD (I.breakpoints[k - 1]'hkm1).1 1 =
              ts.getD (I.breakpoints[k - 1]'hkm1).1 0 :=
            (list_getD_eq_getElem ts hinfo.1 1).trans (list_getD_eq_getElem ts hinfo.1 0).symm
          rw [h10]
          exact max_eq_left hpos'
        rw [show dk = (bpNum I.breakpoints k : ℝ) / (bpDen ts I.breakpoints k : ℝ) from rfl,
          hnum, hden, div_le_one (Nat.cast_pos.mpr hpos')]
        exact_mod_cast hinfo.2.2
    have hterm_le : ∀ q : Fin I.numParts,
        let sq := ((I.breakpoints.take k).filter fun p => p.1 == q.val).length
        |((∑ s : Fin (I.target q) with s.val < sq, I.A r (σ q s) : ℤ) : ℝ) -
          dk * (blockRHS q r : ℝ)| ≤ (2 * (I.d : ℝ) + 1) * (I.Δ : ℝ) := by
      intro q sq
      rcases Nat.eq_zero_or_pos (I.target q) with hq0 | hq_pos
      · have hb0 : blockRHS q r = 0 := by
          unfold blockRHS
          refine Finset.sum_eq_zero fun j hj => ?_
          have hxj0 : x j = 0 := by
            have hle : x j ≤ ∑ j' : Fin I.n with I.part j' = q, x j' :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj
            rw [hparts' q, hq0] at hle
            omega
          simp [hxj0]
        have hs0 : ∑ s : Fin (I.target q) with s.val < sq, I.A r (σ q s) = 0 :=
          Finset.sum_eq_zero fun s _ => absurd s.isLt (by omega)
        rw [hs0, hb0]
        simp only [Int.cast_zero, mul_zero, sub_zero, abs_zero]
        positivity
      · have hq_lt : q.val < ts.length := by simp [ts]
        have hts_q : ts.getD q.val 0 = I.target q := by
          rw [list_getD_eq_getElem ts hq_lt]; simp [ts]
        have hpb := prefix_count_bounds ts (hts_sum.symm ▸ hk) hq_lt (hts_q.symm ▸ hq_pos)
        dsimp only at hpb
        rw [hts_q] at hpb
        have hposR : (0 : ℝ) < (I.target q : ℝ) := Nat.cast_pos.mpr hq_pos
        have hsq_le : sq ≤ I.target q := by
          have : (sq : ℝ) / (I.target q : ℝ) ≤ 1 := hpb.1.trans hdk_le1
          rw [div_le_one hposR] at this
          exact_mod_cast this
        have hst := hσ_bound q sq hsq_le r
        have hdiff_le : |((sq : ℝ) / (I.target q : ℝ)) - dk| ≤ 1 / (I.target q : ℝ) := by
          have h1 : (sq : ℝ) / (I.target q : ℝ) ≤ dk := hpb.1
          have h2 : dk ≤ ((sq : ℝ) + 1) / (I.target q : ℝ) := hpb.2
          have hsplit : ((sq : ℝ) + 1) / (I.target q : ℝ) =
              (sq : ℝ) / (I.target q : ℝ) + 1 / (I.target q : ℝ) := add_div _ _ _
          rw [abs_le]
          constructor <;> linarith
        have h2_le : |(((sq : ℝ) / (I.target q : ℝ)) - dk) * (blockRHS q r : ℝ)| ≤ (I.Δ : ℝ) := by
          rw [abs_mul]
          calc |((sq : ℝ) / (I.target q : ℝ)) - dk| * |(blockRHS q r : ℝ)|
              ≤ (1 / (I.target q : ℝ)) * ((I.Δ : ℝ) * (I.target q : ℝ)) :=
                mul_le_mul hdiff_le (hblockRHS_bound q r) (abs_nonneg _) (by positivity)
            _ = (I.Δ : ℝ) := by field_simp [hposR.ne']
        have hrew :
            ((∑ s : Fin (I.target q) with s.val < sq, I.A r (σ q s) : ℤ) : ℝ) -
              dk * (blockRHS q r : ℝ) =
            (((∑ s : Fin (I.target q) with s.val < sq, I.A r (σ q s) : ℤ) : ℝ) -
              ((sq : ℝ) / (I.target q : ℝ)) * (blockRHS q r : ℝ)) +
            (((sq : ℝ) / (I.target q : ℝ)) - dk) * (blockRHS q r : ℝ) := by ring
        rw [hrew]
        calc |_ + _|
            ≤ |((∑ s : Fin (I.target q) with s.val < sq, I.A r (σ q s) : ℤ) : ℝ) -
                ((sq : ℝ) / (I.target q : ℝ)) * (blockRHS q r : ℝ)| +
              |(((sq : ℝ) / (I.target q : ℝ)) - dk) * (blockRHS q r : ℝ)| := abs_add_le _ _
          _ ≤ 2 * (I.d : ℝ) * (I.Δ : ℝ) + (I.Δ : ℝ) := add_le_add hst h2_le
          _ = (2 * (I.d : ℝ) + 1) * (I.Δ : ℝ) := by ring
    have hd_ge1 : (1 : ℝ) ≤ (I.d : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (Fin.pos r).ne')
    have habs_le :
        |(I.pathPartialRHS seq k r : ℝ) -
          (((bpNum I.breakpoints k : ℤ) * I.b r : ℤ) : ℝ) / (bpDen ts I.breakpoints k : ℝ)| ≤
          (I.layerRadius : ℝ) := by
      have hcast_rhs :
          (((bpNum I.breakpoints k : ℤ) * I.b r : ℤ) : ℝ) / (bpDen ts I.breakpoints k : ℝ) =
            dk * (I.b r : ℝ) := by
        dsimp only [dk]
        push_cast
        ring
      rw [hcast_rhs, hrhs_split, ← hblockRHS_sum r]
      push_cast
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      calc |∑ q : Fin I.numParts,
              ((∑ s : Fin (I.target q) with
                  s.val < ((I.breakpoints.take k).filter fun p => p.1 == q.val).length,
                  (I.A r (σ q s) : ℝ)) - dk * (blockRHS q r : ℝ))|
          ≤ ∑ q : Fin I.numParts,
              |((∑ s : Fin (I.target q) with
                  s.val < ((I.breakpoints.take k).filter fun p => p.1 == q.val).length,
                  (I.A r (σ q s) : ℝ)) - dk * (blockRHS q r : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _q : Fin I.numParts, (2 * (I.d : ℝ) + 1) * (I.Δ : ℝ) := by
            refine Finset.sum_le_sum fun q _ => ?_
            have h := hterm_le q
            push_cast at h
            exact h
        _ = (I.numParts : ℝ) * ((2 * (I.d : ℝ) + 1) * (I.Δ : ℝ)) := by simp
        _ ≤ (I.numParts : ℝ) * (4 * (I.d : ℝ) * (I.Δ : ℝ)) := by
            have : (2 * (I.d : ℝ) + 1) * (I.Δ : ℝ) ≤ 4 * (I.d : ℝ) * (I.Δ : ℝ) := by
              nlinarith [Nat.cast_nonneg (α := ℝ) I.Δ]
            exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
        _ = (I.layerRadius : ℝ) := by
            unfold layerRadius
            push_cast
            ring
    exact natAbs_sub_truncDiv_le_of_abs_le hden_pos habs_le
  have hend_eq : ∀ r : Fin I.d, I.pathPartialRHS seq I.totalTarget r = I.b r := by
    intro r
    rw [← I.evalA_pathVector seq r, hseq_vec]
    exact hAx r
  exact ⟨seq, ⟨hseq_block, hin_layer, hend_eq⟩, hseq_vec,
    (I.evalObj_pathVector seq).symm.trans (congrArg I.evalObj hseq_vec)⟩

end MultiChoiceILP

end Papers.arxiv_2501_04859
