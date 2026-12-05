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

public import Cslib.Algorithms.Lean.MergeSort.MergeSort
public import Mathlib.Data.List.Perm.Basic
public import Papers.arxiv_2506_21175.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3.2 (Polynomial Case): Exact `O(n log n)` Algorithm for `Min-Σ|Prefixsum|`

Formalization of **Theorem 3.9** (`theorem:prefsumsumpoly`, `main.tex:509-558`) and **Algorithm 1**
(`alg:easyalg`, `main.tex:532-549`) of `arXiv:2506.21175`: when a zero-sum instance `S` of
`Min-Σ|Prefixsum|` has exactly one negative element (or dually, exactly one positive element),
an optimal ordering is computed in `≤ n * ⌈log₂ n⌉` comparisons using
`Cslib.Algorithms.Lean.TimeM.mergeSort`.

Also formalizes `algorithm1_odd_n_collision`, witnessing a minor index typo in `main.tex:536`
(`⌊n/2⌋` collides with `i = 2m - 1` and leaves slot `m + 1` unassigned for all odd `n = 2m + 1 ≥ 3`,
repaired by placing `min S` at 1-indexed `⌈n/2⌉`, i.e., 0-indexed `(n - 1) / 2`).

## Main definitions

* `Papers.arxiv_2506_21175.easyAlgOneNeg`: repaired Algorithm 1 for one negative element,
  instrumented in `Cslib.Algorithms.Lean.TimeM`.
* `Papers.arxiv_2506_21175.easyAlgOnePos`: dual algorithm for one positive element.

## Main results

* `Papers.arxiv_2506_21175.theorem_prefsumsum_poly_oneNeg` and
  `Papers.arxiv_2506_21175.theorem_prefsumsum_poly_onePos`: **Theorem 3.9**
  (`main.tex:509-511`): permutation preservation, exact optimality over all permutations of `S`,
  and `≤ n * Nat.clog 2 n` comparison complexity.
* `Papers.arxiv_2506_21175.algorithm1_odd_n_collision`: witness for the odd-`n` index collision
  in `main.tex:536`.
-/

public section

namespace Papers.arxiv_2506_21175

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.TimeM
open scoped List

/-! ### Algorithm 1 (`alg:easyalg`, repaired middle index `⌈n/2⌉`) -/

private def splitEvenOdd {α : Type*} : List α → List α × List α
  | [] => ([], [])
  | [a] => ([a], [])
  | a :: b :: rest =>
    let p := splitEvenOdd rest
    (a :: p.1, b :: p.2)

private lemma splitEvenOdd_lengths {α : Type*} (l : List α) :
    (splitEvenOdd l).1.length = (l.length + 1) / 2 ∧
    (splitEvenOdd l).2.length = l.length / 2 := by
  induction l using splitEvenOdd.induct with
  | case1 => simp [splitEvenOdd]
  | case2 a => simp [splitEvenOdd]
  | case3 a b rest ih =>
    simp only [splitEvenOdd, List.length_cons]
    omega

private lemma splitEvenOdd_perm {α : Type*} (l : List α) :
    (splitEvenOdd l).1 ++ (splitEvenOdd l).2 ~ l := by
  induction l using splitEvenOdd.induct with
  | case1 => simp [splitEvenOdd]
  | case2 a => simp [splitEvenOdd]
  | case3 a b rest ih =>
    simp only [splitEvenOdd, List.cons_append]
    exact List.Perm.cons a (List.perm_middle.trans (List.Perm.cons b ih))

private lemma splitEvenOdd_getElem {α : Type*} (l : List α) :
    (∀ j (hj : j < (splitEvenOdd l).1.length),
      (splitEvenOdd l).1[j] = l[2 * j]'(by have := (splitEvenOdd_lengths l).1; omega)) ∧
    (∀ j (hj : j < (splitEvenOdd l).2.length),
      (splitEvenOdd l).2[j] = l[2 * j + 1]'(by have := (splitEvenOdd_lengths l).2; omega)) := by
  induction l using splitEvenOdd.induct with
  | case1 => simp [splitEvenOdd]
  | case2 a =>
    refine ⟨fun j hj => ?_, fun j hj => by simp [splitEvenOdd] at hj⟩
    have hj0 : j = 0 := by simp [splitEvenOdd] at hj; omega
    subst hj0; rfl
  | case3 a b rest ih =>
    constructor
    · intro j hj
      cases j with
      | zero => rfl
      | succ j =>
        have hj' : j < (splitEvenOdd rest).1.length := by
          simp only [splitEvenOdd, List.length_cons] at hj; omega
        have h := ih.1 j hj'
        have heq : 2 * (j + 1) = 2 * j + 2 := by omega
        simp only [splitEvenOdd, heq, List.getElem_cons_succ]
        exact h
    · intro j hj
      cases j with
      | zero => rfl
      | succ j =>
        have hj' : j < (splitEvenOdd rest).2.length := by
          simp only [splitEvenOdd, List.length_cons] at hj; omega
        have h := ih.2 j hj'
        have heq : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by omega
        simp only [splitEvenOdd, heq, List.getElem_cons_succ]
        exact h

/-- **Algorithm 1** (`alg:easyalg`, `main.tex:532-549`, repaired with middle position
`⌈n/2⌉ = (n - 1)/2` in 0-based indexing): sorts `S` in `≤ n * ⌈log₂ n⌉` comparisons using
`Cslib.Algorithms.Lean.TimeM.mergeSort`, places `min S` at `(n - 1) / 2`, and arranges the
remaining elements from the outside inward (`n - 1, 0, n - 2, 1, ...`). -/
noncomputable def easyAlgOneNeg (S : List ℝ) : TimeM ℕ (List ℝ) := do
  let sorted ← mergeSort S
  match sorted with
  | [] => return []
  | x :: rest =>
    let p := splitEvenOdd rest
    return p.2 ++ [x] ++ p.1.reverse

/-- Dual of Algorithm 1 for zero-sum instances containing exactly one positive element: negates `S`,
runs `easyAlgOneNeg`, and negates the output (`main.tex:510, 550`). -/
noncomputable def easyAlgOnePos (S : List ℝ) : TimeM ℕ (List ℝ) := do
  let out ← easyAlgOneNeg (S.map (-·))
  return out.map (-·)

/-! ### Comparison complexity and permutation preservation -/

private lemma easyAlgOneNeg_time (S : List ℝ) :
    (easyAlgOneNeg S).time ≤ S.length * Nat.clog 2 S.length := by
  unfold easyAlgOneNeg
  simp only [time_bind]
  cases h : ⟪mergeSort S⟫ with
  | nil => simpa using mergeSort_time S
  | cons x rest => simpa using mergeSort_time S

private lemma easyAlgOneNeg_perm (S : List ℝ) : ⟪easyAlgOneNeg S⟫ ~ S := by
  unfold easyAlgOneNeg
  simp only [ret_bind]
  have hp := mergeSort_perm S
  cases h : ⟪mergeSort S⟫ with
  | nil => simp only [ret_pure]; rwa [h] at hp
  | cons x rest =>
    simp only [ret_pure]
    have hsp := splitEvenOdd_perm rest
    have h1 : (splitEvenOdd rest).2 ++ [x] ++ (splitEvenOdd rest).1.reverse ~
        x :: ((splitEvenOdd rest).1 ++ (splitEvenOdd rest).2) := by
      have hrev : (splitEvenOdd rest).1.reverse ~ (splitEvenOdd rest).1 := List.reverse_perm _
      have ha : (splitEvenOdd rest).2 ++ [x] ++ (splitEvenOdd rest).1.reverse ~
          (splitEvenOdd rest).2 ++ [x] ++ (splitEvenOdd rest).1 :=
        List.Perm.append_left _ hrev
      have hb : (splitEvenOdd rest).2 ++ [x] ++ (splitEvenOdd rest).1 ~
          [x] ++ ((splitEvenOdd rest).1 ++ (splitEvenOdd rest).2) := by
        rw [List.append_assoc]
        calc
          (splitEvenOdd rest).2 ++ ([x] ++ (splitEvenOdd rest).1)
              ~ ([x] ++ (splitEvenOdd rest).1) ++ (splitEvenOdd rest).2 := List.perm_append_comm
          _ = [x] ++ ((splitEvenOdd rest).1 ++ (splitEvenOdd rest).2) := List.append_assoc ..
      exact ha.trans hb
    exact (h1.trans (List.Perm.cons x hsp)).trans (h ▸ hp)

private lemma easyAlgOnePos_time (S : List ℝ) :
    (easyAlgOnePos S).time ≤ S.length * Nat.clog 2 S.length := by
  unfold easyAlgOnePos
  simp only [time_bind, time_pure, add_zero]
  simpa [List.length_map] using easyAlgOneNeg_time (S.map (-·))

private lemma easyAlgOnePos_perm (S : List ℝ) : ⟪easyAlgOnePos S⟫ ~ S := by
  unfold easyAlgOnePos
  simp only [ret_bind, ret_pure]
  have hp := (easyAlgOneNeg_perm (S.map (-·))).map (-·)
  have hmap : (S.map (-·)).map (-·) = S := by
    rw [List.map_map]
    simp
  rwa [hmap] at hp

/-! ### Weighted-sum decomposition and Abel-summation lower bound -/

private lemma list_sum_eq_fin_sum_real (l : List ℝ) :
    l.sum = ∑ i : Fin l.length, l[i.val] := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.sum_cons, ih]
    change a + ∑ i : Fin t.length, t[i.val] = ∑ i : Fin (t.length + 1), (a :: t)[i.val]
    rw [Fin.sum_univ_succ]
    rfl

/-- Weighted-sum identity (`main.tex:552-555`): if `∑ S = 0`, `S (π k) < 0`, and `0 ≤ S (π j)`
for all `j ≠ k`, then `minPrefixSumCost S π` equals the weighted sum of the nonnegative elements
with distance weights `|j - k|`. -/
private lemma minPrefixSumCost_oneNeg_eq_weighted {n : ℕ} {S : Fin n → ℝ}
    (hsum : ∑ i : Fin n, S i = 0) (π : Equiv.Perm (Fin n)) (k : Fin n)
    (hnonneg : ∀ j : Fin n, j ≠ k → 0 ≤ S (π j)) :
    minPrefixSumCost S π =
      ∑ j : Fin n,
        ((if j.val < k.val then k.val - j.val else j.val - k.val : ℕ) : ℝ) * S (π j) := by
  rw [minPrefixSumCost_eq_sum]
  have hterm : ∀ i : Fin n,
      |prefixSum S π (i.val + 1)| =
        if i.val < k.val then ∑ j : Fin n with j.val ≤ i.val, S (π j)
        else ∑ j : Fin n with i.val < j.val, S (π j) := by
    intro i
    rw [prefixSum_eq_sum]
    split_ifs with hik
    · have hnn : 0 ≤ ∑ j : Fin n with j.val < i.val + 1, S (π j) :=
        Finset.sum_nonneg fun j hj => by
          have hjlt : j.val < i.val + 1 := (Finset.mem_filter.mp hj).2
          exact hnonneg j (fun h => by rw [h] at hjlt; omega)
      rw [abs_of_nonneg hnn]
      refine Finset.sum_congr (by ext j; simp; omega) fun _ _ => rfl
    · have hcompl :
          ∑ j : Fin n with j.val < i.val + 1, S (π j) =
            -(∑ j : Fin n with i.val < j.val, S (π j)) := by
        have htot : ∑ j : Fin n, S (π j) = 0 := by rw [Equiv.sum_comp π S, hsum]
        have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
          (fun j : Fin n => j.val < i.val + 1) (fun j => S (π j))
        have hfilt : (Finset.univ.filter fun j : Fin n => ¬ j.val < i.val + 1) =
            Finset.univ.filter fun j : Fin n => i.val < j.val := by
          ext j; simp; omega
        rw [hfilt, htot] at hpart
        linarith
      have hnn : 0 ≤ ∑ j : Fin n with i.val < j.val, S (π j) :=
        Finset.sum_nonneg fun j hj => by
          have hjgt : i.val < j.val := (Finset.mem_filter.mp hj).2
          exact hnonneg j (fun h => by rw [h] at hjgt; omega)
      rw [hcompl, abs_neg, abs_of_nonneg hnn]
  simp_rw [hterm]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
    (fun i : Fin n => i.val < k.val)]
  have h1 :
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k.val),
        (if i.val < k.val then ∑ j : Fin n with j.val ≤ i.val, S (π j)
         else ∑ j : Fin n with i.val < j.val, S (π j)) =
      ∑ j : Fin n with j.val < k.val, ((k.val - j.val : ℕ) : ℝ) * S (π j) := by
    have hsimp :
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k.val),
          (if i.val < k.val then ∑ j : Fin n with j.val ≤ i.val, S (π j)
           else ∑ j : Fin n with i.val < j.val, S (π j)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k.val),
          ∑ j : Fin n, if j.val ≤ i.val then S (π j) else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i.val < k.val := (Finset.mem_filter.mp hi).2
      simp only [hik, ↓reduceIte, Finset.sum_filter]
    rw [hsimp, Finset.sum_comm]
    have hinner : ∀ j : Fin n,
        (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k.val),
          if j.val ≤ i.val then S (π j) else 0) =
        if j.val < k.val then ((k.val - j.val : ℕ) : ℝ) * S (π j) else 0 := by
      intro j
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      by_cases hjk : j.val < k.val
      · simp only [hjk, ↓reduceIte]
        congr 1
        have hcard :
            ((Finset.univ.filter (fun i : Fin n => i.val < k.val)).filter
              (fun i : Fin n => j.val ≤ i.val)).card = k.val - j.val := by
          refine (Finset.card_bij
            (fun (i : Fin n) hi =>
              (⟨i.val - j.val, by
                have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
                have h2 := (Finset.mem_filter.mp hi).2
                omega⟩ : Fin (k.val - j.val))) ?_ ?_ ?_).trans (by
                  rw [Finset.card_univ, Fintype.card_fin])
          · intro _ _; exact Finset.mem_univ _
          · intro a ha b hb h
            have ha2 := (Finset.mem_filter.mp ha).2
            have hb2 := (Finset.mem_filter.mp hb).2
            have hv : a.val - j.val = b.val - j.val := by simpa using congrArg Fin.val h
            exact Fin.ext (by omega)
          · intro r _
            refine ⟨⟨j.val + r.val, by omega⟩, Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩, ?_⟩
            ext; dsimp; omega
        rw [hcard]
      · simp only [hjk, ↓reduceIte]
        have hemp : ((Finset.univ.filter (fun i : Fin n => i.val < k.val)).filter
            (fun i : Fin n => j.val ≤ i.val)) = ∅ := by
          ext i; simp; omega
        rw [hemp]; simp
    simp_rw [hinner, ← Finset.sum_filter]
  have h2 :
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.val < k.val),
        (if i.val < k.val then ∑ j : Fin n with j.val ≤ i.val, S (π j)
         else ∑ j : Fin n with i.val < j.val, S (π j)) =
      ∑ j : Fin n with ¬ j.val < k.val, ((j.val - k.val : ℕ) : ℝ) * S (π j) := by
    have hsimp :
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.val < k.val),
          (if i.val < k.val then ∑ j : Fin n with j.val ≤ i.val, S (π j)
           else ∑ j : Fin n with i.val < j.val, S (π j)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.val < k.val),
          ∑ j : Fin n, if i.val < j.val then S (π j) else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : ¬ i.val < k.val := (Finset.mem_filter.mp hi).2
      simp only [hik, ↓reduceIte, Finset.sum_filter]
    rw [hsimp, Finset.sum_comm]
    have hinner : ∀ j : Fin n,
        (∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.val < k.val),
          if i.val < j.val then S (π j) else 0) =
        if ¬ j.val < k.val then ((j.val - k.val : ℕ) : ℝ) * S (π j) else 0 := by
      intro j
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      by_cases hjk : ¬ j.val < k.val
      · simp only [hjk]
        congr 1
        have hcard :
            ((Finset.univ.filter (fun i : Fin n => ¬ i.val < k.val)).filter
              (fun i : Fin n => i.val < j.val)).card = j.val - k.val := by
          refine (Finset.card_bij
            (fun (i : Fin n) hi =>
              (⟨i.val - k.val, by
                have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
                have h2 := (Finset.mem_filter.mp hi).2
                omega⟩ : Fin (j.val - k.val))) ?_ ?_ ?_).trans (by
                  rw [Finset.card_univ, Fintype.card_fin])
          · intro _ _; exact Finset.mem_univ _
          · intro a ha b hb h
            have ha1 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
            have hb1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
            have hv : a.val - k.val = b.val - k.val := by simpa using congrArg Fin.val h
            exact Fin.ext (by omega)
          · intro r _
            refine ⟨⟨k.val + r.val, by omega⟩, Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩, ?_⟩
            ext; dsimp; omega
        rw [hcard]
      · simp only [hjk, ↓reduceIte]
        have hemp : ((Finset.univ.filter (fun i : Fin n => ¬ i.val < k.val)).filter
            (fun i : Fin n => i.val < j.val)) = ∅ := by
          ext i; simp; omega
        rw [hemp]; simp
    simp_rw [hinner, ← Finset.sum_filter]
  rw [h1, h2]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
    (fun j : Fin n => j.val < k.val)]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_filter.mp hj).2]
  · refine Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_filter.mp hj).2]

/-- Layer-cake lower bound: if a weight vector `w : Fin m → ℕ` has at most `2 * c` entries `≤ c`
for every `c : ℕ`, then the sum of `w` over any suffix `{t ≥ s}` is at least the sum of the
optimal weights `((m + 1 - t) / 2)` over `{t ≥ s}`. -/
private lemma suffix_weight_sum_ge {m : ℕ} (w : Fin m → ℕ)
    (hcap : ∀ c : ℕ, (Finset.univ.filter fun t : Fin m => w t ≤ c).card ≤ 2 * c)
    (s : ℕ) (hs : s ≤ m) :
    ∑ t : Fin m with s ≤ t.val, ((m + 1 - t.val) / 2 : ℕ) ≤
      ∑ t : Fin m with s ≤ t.val, w t := by
  let A : Finset (Fin m) := Finset.univ.filter fun t : Fin m => s ≤ t.val
  have hAcard : A.card = m - s := by
    refine (Finset.card_bij
      (fun (t : Fin m) ht =>
        (⟨t.val - s, by have := (Finset.mem_filter.mp ht).2; omega⟩ : Fin (m - s)))
      ?_ ?_ ?_).trans (by rw [Finset.card_univ, Fintype.card_fin])
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb h
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      have hv : a.val - s = b.val - s := by simpa using congrArg Fin.val h
      exact Fin.ext (by omega)
    · intro r _
      refine ⟨⟨s + r.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
      ext; dsimp; omega
  let M := (∑ t ∈ A, w t) + m + 1
  have hlayer : ∀ (u : Fin m → ℕ), (∀ t ∈ A, u t ≤ M) →
      ∑ t ∈ A, u t = ∑ c ∈ Finset.range M, (A.filter fun t => c < u t).card := by
    intro u hu
    have hu_eq : ∀ t ∈ A, u t = ∑ c ∈ Finset.range M, if c < u t then 1 else 0 := by
      intro t ht
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      have hfilt : (Finset.range M).filter (fun c => c < u t) = Finset.range (u t) := by
        ext c; simp only [Finset.mem_filter, Finset.mem_range]; have := hu t ht; omega
      rw [hfilt, Finset.card_range]
    calc
      ∑ t ∈ A, u t = ∑ t ∈ A, ∑ c ∈ Finset.range M, if c < u t then 1 else 0 :=
        Finset.sum_congr rfl hu_eq
      _ = ∑ c ∈ Finset.range M, ∑ t ∈ A, if c < u t then 1 else 0 := Finset.sum_comm
      _ = ∑ c ∈ Finset.range M, (A.filter fun t => c < u t).card := by
        refine Finset.sum_congr rfl fun c _ => by rw [← Finset.sum_filter]; simp
  have hw_le : ∀ t ∈ A, w t ≤ M := fun t ht => by
    have : w t ≤ ∑ r ∈ A, w r := Finset.single_le_sum (fun _ _ => Nat.zero_le _) ht
    omega
  have hopt_le : ∀ t ∈ A, (m + 1 - t.val) / 2 ≤ M := fun t _ => by omega
  change ∑ t ∈ A, (m + 1 - t.val) / 2 ≤ ∑ t ∈ A, w t
  rw [hlayer _ hopt_le, hlayer w hw_le]
  refine Finset.sum_le_sum fun c _ => ?_
  have hopt_card : (A.filter fun t => c < (m + 1 - t.val) / 2).card = m - s - 2 * c := by
    have hfilt : (A.filter fun t => c < (m + 1 - t.val) / 2) =
        Finset.univ.filter fun t : Fin m => s ≤ t.val ∧ t.val + 2 * c < m := by
      ext t; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hfilt]
    refine (Finset.card_bij
      (fun (t : Fin m) ht =>
        (⟨t.val - s, by have := (Finset.mem_filter.mp ht).2; omega⟩ : Fin (m - s - 2 * c)))
      ?_ ?_ ?_).trans (by rw [Finset.card_univ, Fintype.card_fin])
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb h
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      have hv : a.val - s = b.val - s := by simpa using congrArg Fin.val h
      exact Fin.ext (by omega)
    · intro r _
      refine ⟨⟨s + r.val, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
      ext; dsimp; omega
  have hw_part := Finset.card_filter_add_card_filter_not (s := A) (p := fun t => c < w t)
  have hcompl : (A.filter fun t => ¬ c < w t).card ≤ 2 * c := by
    have hsub : (A.filter fun t => ¬ c < w t) ⊆ Finset.univ.filter fun t : Fin m => w t ≤ c := by
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      omega
    exact (Finset.card_le_card hsub).trans (hcap c)
  rw [hopt_card]
  omega

/-- Abel-summation rearrangement inequality: for any non-decreasing nonnegative vector `b` and any
weight vector `w` obeying the multiplicity cap `#{w ≤ c} ≤ 2c`, the weighted sum `∑ w_t b_t` is at
least `∑ ((m + 1 - t) / 2) b_t`. -/
private lemma weighted_sum_ge_optimal {m : ℕ} (b : Fin m → ℝ)
    (hb0 : ∀ t : Fin m, 0 ≤ b t)
    (hmono : ∀ t₁ t₂ : Fin m, t₁.val ≤ t₂.val → b t₁ ≤ b t₂)
    (w : Fin m → ℕ)
    (hcap : ∀ c : ℕ, (Finset.univ.filter fun t : Fin m => w t ≤ c).card ≤ 2 * c) :
    ∑ t : Fin m, (((m + 1 - t.val) / 2 : ℕ) : ℝ) * b t ≤ ∑ t : Fin m, (w t : ℝ) * b t := by
  cases m with
  | zero => simp
  | succ m' =>
    let Δ : Fin (m' + 1) → ℝ := fun s =>
      if h : s.val = 0 then b ⟨0, by omega⟩
      else b s - b ⟨s.val - 1, by omega⟩
    have hΔ_nn : ∀ s : Fin (m' + 1), 0 ≤ Δ s := by
      intro s; dsimp only [Δ]
      split_ifs with h0
      · exact hb0 _
      · have := hmono ⟨s.val - 1, by omega⟩ s (by dsimp; omega); linarith
    have hb_eq : ∀ t : Fin (m' + 1), b t = ∑ s : Fin (m' + 1) with s.val ≤ t.val, Δ s := by
      intro ⟨v, hv⟩
      induction v with
      | zero =>
        have hsing : (Finset.univ.filter fun s : Fin (m' + 1) => s.val ≤ 0) = {⟨0, by omega⟩} := by
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]; omega
        rw [hsing, Finset.sum_singleton]; simp [Δ]
      | succ v ih =>
        have hsplit : (Finset.univ.filter fun s : Fin (m' + 1) => s.val ≤ v + 1) =
            insert ⟨v + 1, hv⟩ (Finset.univ.filter fun s : Fin (m' + 1) => s.val ≤ v) := by
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        have hnotmem : (⟨v + 1, hv⟩ : Fin (m' + 1)) ∉
            Finset.univ.filter fun s : Fin (m' + 1) => s.val ≤ v := by simp
        rw [hsplit, Finset.sum_insert hnotmem, ← ih (by omega)]
        simp only [Δ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
        ring
    have habel : ∀ (u : Fin (m' + 1) → ℕ),
        ∑ t : Fin (m' + 1), (u t : ℝ) * b t =
          ∑ s : Fin (m' + 1), Δ s * ∑ t : Fin (m' + 1) with s.val ≤ t.val, (u t : ℝ) := by
      intro u
      calc
        ∑ t : Fin (m' + 1), (u t : ℝ) * b t
            = ∑ t : Fin (m' + 1), ∑ s : Fin (m' + 1),
                if s.val ≤ t.val then (u t : ℝ) * Δ s else 0 := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [hb_eq t, Finset.mul_sum, Finset.sum_filter]
        _ = ∑ s : Fin (m' + 1), ∑ t : Fin (m' + 1),
              if s.val ≤ t.val then (u t : ℝ) * Δ s else 0 := Finset.sum_comm
        _ = ∑ s : Fin (m' + 1), Δ s * ∑ t : Fin (m' + 1) with s.val ≤ t.val, (u t : ℝ) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
    rw [habel (fun t => (m' + 1 + 1 - t.val) / 2), habel w]
    refine Finset.sum_le_sum fun s _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (hΔ_nn s)
    have hnat := suffix_weight_sum_ge w hcap s.val s.isLt.le
    exact_mod_cast hnat

/-! ### Exactness of Algorithm 1 and Theorem 3.9 -/

private lemma perm_list_equiv {α : Type*} {l₁ l₂ : List α} (h : l₁ ~ l₂) :
    ∃ e : Fin l₁.length ≃ Fin l₂.length, ∀ i : Fin l₁.length, l₁[i.val] = l₂[(e i).val] := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i => i.elim0⟩
  | @cons a l₁ l₂ _ ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨{
      toFun := fun i => Fin.cases 0 (fun r => (e r).succ) i
      invFun := fun i => Fin.cases 0 (fun r => (e.symm r).succ) i
      left_inv := fun i => by cases i using Fin.cases <;> simp
      right_inv := fun i => by cases i using Fin.cases <;> simp }, fun i => ?_⟩
    cases i using Fin.cases with
    | zero => rfl
    | succ r => simpa using he r
  | @swap a b l =>
    refine ⟨Equiv.swap ⟨0, by simp⟩ ⟨1, by simp⟩, fun i => ?_⟩
    rcases i with ⟨_ | _ | k, hk⟩
    · simp [Equiv.swap_apply_left]
    · simp [Equiv.swap_apply_right]
    · have h0 : (⟨k + 1 + 1, hk⟩ : Fin (b :: a :: l).length) ≠ ⟨0, by simp⟩ := by
        simp [Fin.ext_iff]
      have h1 : (⟨k + 1 + 1, hk⟩ : Fin (b :: a :: l).length) ≠ ⟨1, by simp⟩ := by
        simp [Fin.ext_iff]
      have hsw : ((Equiv.swap (⟨0, by simp⟩ : Fin (b :: a :: l).length)
          (⟨1, by simp⟩ : Fin (b :: a :: l).length))
          (⟨k + 1 + 1, hk⟩ : Fin (b :: a :: l).length)).val = k + 1 + 1 :=
        congrArg Fin.val (Equiv.swap_apply_of_ne_of_ne h0 h1)
      change (b :: a :: l)[k + 1 + 1] =
        (a :: b :: l)[((Equiv.swap (⟨0, by simp⟩ : Fin (b :: a :: l).length)
          (⟨1, by simp⟩ : Fin (b :: a :: l).length)) ⟨k + 1 + 1, hk⟩).val]
      simp only [hsw]; rfl
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨e₁, he₁⟩ := ih₁
    obtain ⟨e₂, he₂⟩ := ih₂
    exact ⟨e₁.trans e₂, fun i => (he₁ i).trans (he₂ (e₁ i))⟩

private lemma cost_of_splitEvenOdd_eq {x : ℝ} {B out : List ℝ}
    (hB_nn : ∀ b ∈ B, 0 ≤ b)
    (hout_eq : out = (splitEvenOdd B).2 ++ [x] ++ (splitEvenOdd B).1.reverse)
    (hsum_out : out.sum = 0) :
    minPrefixSumCost (fun i : Fin out.length => out[i.val]) (Equiv.refl _) =
      ∑ t : Fin B.length, (((B.length + 1 - t.val) / 2 : ℕ) : ℝ) * B[t.val] := by
  set ev := (splitEvenOdd B).1
  set od := (splitEvenOdd B).2
  have hlen_ev : ev.length = (B.length + 1) / 2 := (splitEvenOdd_lengths B).1
  have hlen_od : od.length = B.length / 2 := (splitEvenOdd_lengths B).2
  have hlen_out : out.length = od.length + 1 + ev.length := by
    rw [hout_eq]; simp; omega
  have hsum_fin : ∑ i : Fin out.length, out[i.val] = 0 := by
    rw [← list_sum_eq_fin_sum_real, hsum_out]
  let k : Fin out.length := ⟨od.length, by omega⟩
  have hout_get : ∀ i : Fin out.length,
      out[i.val] =
        if h1 : i.val < od.length then od[i.val]
        else if h2 : i.val = od.length then x
        else ev[ev.length - 1 - (i.val - (od.length + 1))]'(by omega) := by
    intro i
    have hget : out[i.val] =
      (od ++ [x] ++ ev.reverse)[i.val]'(by rw [← hout_eq]; exact i.isLt) := by
      congr 1
    rw [hget]
    split_ifs with h1 h2
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left h1]
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
      simp [h2]
    · rw [List.getElem_append_right (by simp; omega), List.getElem_reverse]
      simp
  have hnn_other : ∀ j : Fin out.length, j ≠ k → 0 ≤ out[(Equiv.refl _ j).val] := by
    intro j hne
    simp only [Equiv.refl_apply]
    rw [hout_get]
    have hne_val : j.val ≠ od.length := fun h => hne (Fin.ext h)
    split_ifs with h1
    · have hmem : od[j.val] ∈ B := by
        have := (splitEvenOdd_getElem B).2 j.val h1
        rw [this]; exact List.getElem_mem _
      exact hB_nn _ hmem
    · have hj_gt : od.length < j.val := by omega
      have hidx : ev.length - 1 - (j.val - (od.length + 1)) < (splitEvenOdd B).1.length := by
        change _ < ev.length; omega
      have hmem : ev[ev.length - 1 - (j.val - (od.length + 1))]'(by omega) ∈ B := by
        have := (splitEvenOdd_getElem B).1 (ev.length - 1 - (j.val - (od.length + 1))) hidx
        rw [this]; exact List.getElem_mem _
      exact hB_nn _ hmem
  rw [minPrefixSumCost_oneNeg_eq_weighted hsum_fin (Equiv.refl _) k hnn_other]
  simp only [Equiv.refl_apply]
  let e : Fin B.length ≃ {j : Fin out.length // j ≠ k} :=
    { toFun := fun t =>
        if h : t.val % 2 = 1 then
          ⟨⟨t.val / 2, by omega⟩, fun heq => by
            have := congrArg Fin.val heq; dsimp [k] at this; omega⟩
        else
          ⟨⟨od.length + 1 + (ev.length - 1 - t.val / 2), by omega⟩, fun heq => by
            have := congrArg Fin.val heq; dsimp [k] at this; omega⟩
      invFun := fun j =>
        if h : j.val.val < od.length then ⟨2 * j.val.val + 1, by omega⟩
        else ⟨2 * (ev.length - 1 - (j.val.val - (od.length + 1))), by
          have hne : j.val.val ≠ od.length := fun hc => j.property (Fin.ext hc)
          omega⟩
      left_inv := fun t => by
        ext; dsimp only
        split_ifs with h1 h2 h2
        · dsimp; omega
        · dsimp at h2; omega
        · dsimp at h2; omega
        · dsimp; omega
      right_inv := fun j => by
        have hne : j.val.val ≠ od.length := fun hc => j.property (Fin.ext hc)
        apply Subtype.ext; ext; dsimp only
        split_ifs with h1 h2 h2
        · dsimp; omega
        · dsimp at h2; omega
        · dsimp at h2; omega
        · dsimp; omega }
  let fOut : Fin out.length → ℝ := fun j =>
    ((if j.val < k.val then k.val - j.val else j.val - k.val : ℕ) : ℝ) * out[j.val]
  have hdrop : ∑ j : Fin out.length, fOut j = ∑ j : {j : Fin out.length // j ≠ k}, fOut j.val := by
    have hsub : ∑ j ∈ Finset.univ.filter (fun j : Fin out.length => j ≠ k), fOut j =
        ∑ j : {j : Fin out.length // j ≠ k}, fOut j.val :=
      Finset.sum_subtype (Finset.univ.filter fun j : Fin out.length => j ≠ k)
        (p := fun j => j ≠ k) (fun _ => by simp) fOut
    rw [← hsub, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin out.length => j ≠ k)]
    have hsing : (Finset.univ.filter fun j : Fin out.length => ¬ j ≠ k) = {k} := by ext j; simp
    rw [hsing, Finset.sum_singleton]; simp [fOut]
  change ∑ j : Fin out.length, fOut j = _
  rw [hdrop, ← Fintype.sum_equiv e (fun t => (((B.length + 1 - t.val) / 2 : ℕ) : ℝ) * B[t.val])]
  intro t
  by_cases hp : t.val % 2 = 1
  · have het : (e t).val = ⟨t.val / 2, by omega⟩ := by
      ext; simp [e, hp]
    dsimp only [fOut]
    rw [het, hout_get]
    have hlt : t.val / 2 < od.length := by omega
    simp only [hlt, ↓reduceDIte, k, ↓reduceIte]
    have hval := (splitEvenOdd_getElem B).2 (t.val / 2) hlt
    have hidx : 2 * (t.val / 2) + 1 = t.val := by omega
    have hB : od[t.val / 2] = B[t.val] := hval.trans (by congr 1)
    have hw : (B.length + 1 - t.val) / 2 = od.length - t.val / 2 := by omega
    rw [hB, hw]
  · have het : (e t).val = ⟨od.length + 1 + (ev.length - 1 - t.val / 2), by omega⟩ := by
      ext; simp [e, hp]
    dsimp only [fOut]
    rw [het, hout_get]
    have hge1 : ¬ od.length + 1 + (ev.length - 1 - t.val / 2) < od.length := by omega
    have hne2 : od.length + 1 + (ev.length - 1 - t.val / 2) ≠ od.length := by omega
    simp only [hge1, hne2, ↓reduceDIte, k, ↓reduceIte]
    have hsub : ev.length - 1 - (od.length + 1 + (ev.length - 1 - t.val / 2) - (od.length + 1)) =
        t.val / 2 := by omega
    have hidx_ev : t.val / 2 < (splitEvenOdd B).1.length := by change _ < ev.length; omega
    have hval := (splitEvenOdd_getElem B).1 (t.val / 2) hidx_ev
    have hidx : 2 * (t.val / 2) = t.val := by omega
    have hB : ev[ev.length - 1 -
        (od.length + 1 + (ev.length - 1 - t.val / 2) - (od.length + 1))]'(by omega) =
        B[t.val] := by
      simp only [hsub]
      exact hval.trans (by congr 1)
    have hw : (B.length + 1 - t.val) / 2 =
        od.length + 1 + (ev.length - 1 - t.val / 2) - od.length := by omega
    rw [hB, hw]

private lemma easyAlgOneNeg_cost_eq {S : List ℝ} (hsum : S.sum = 0)
    (hneg : S.countP (fun v => decide (v < 0)) = 1) :
    ∃ x B, ⟪mergeSort S⟫ = x :: B ∧ x < 0 ∧
      (∀ b ∈ B, 0 ≤ b) ∧ List.Pairwise (· ≤ ·) B ∧
      minPrefixSumCost (fun i : Fin ⟪easyAlgOneNeg S⟫.length => ⟪easyAlgOneNeg S⟫[i.val])
          (Equiv.refl _) =
        ∑ t : Fin B.length, (((B.length + 1 - t.val) / 2 : ℕ) : ℝ) * B[t.val] := by
  have hcorr := mergeSort_correct S
  have hneg_sort : ⟪mergeSort S⟫.countP (fun v => decide (v < 0)) = 1 := by
    rw [hcorr.2.countP_eq]; exact hneg
  cases hs : ⟪mergeSort S⟫ with
  | nil => rw [hs] at hneg_sort; simp at hneg_sort
  | cons x B =>
    have hpair : List.Pairwise (· ≤ ·) (x :: B) := hs ▸ hcorr.1
    obtain ⟨hx_le, hB_sorted⟩ := List.pairwise_cons.mp hpair
    have hx_neg : x < 0 := by
      by_contra hge
      push Not at hge
      have h0 : (x :: B).countP (fun v => decide (v < 0)) = 0 := by
        rw [List.countP_eq_zero]
        intro v hv
        simp only [decide_eq_true_eq, not_lt]
        rcases List.mem_cons.mp hv with rfl | hvB
        · exact hge
        · exact hge.trans (hx_le v hvB)
      rw [hs] at hneg_sort; omega
    have hB_nn : ∀ b ∈ B, 0 ≤ b := by
      intro b hb
      rw [hs, List.countP_cons] at hneg_sort
      simp only [hx_neg, decide_true, ↓reduceIte] at hneg_sort
      have hB0 : B.countP (fun v => decide (v < 0)) = 0 := by omega
      have hnot := (List.countP_eq_zero.mp hB0) b hb
      simpa using hnot
    refine ⟨x, B, rfl, hx_neg, hB_nn, hB_sorted, ?_⟩
    have hout_eq : ⟪easyAlgOneNeg S⟫ = (splitEvenOdd B).2 ++ [x] ++ (splitEvenOdd B).1.reverse := by
      unfold easyAlgOneNeg
      simp only [ret_bind, hs, ret_pure]
    have hsum_out : ⟪easyAlgOneNeg S⟫.sum = 0 := by
      rw [(easyAlgOneNeg_perm S).sum_eq, hsum]
    exact cost_of_splitEvenOdd_eq hB_nn hout_eq hsum_out

/-- **Theorem 3.9 (one negative element)** (`theorem:prefsumsumpoly`, `main.tex:509-511`):
for every zero-sum `S : List ℝ` with exactly one negative element, `easyAlgOneNeg S` returns a
permutation of `S` in `≤ n * ⌈log₂ n⌉` comparisons that achieves the minimum `Min-Σ|Prefixsum|`
cost over all permutations `π : Equiv.Perm (Fin S.length)`. -/
theorem theorem_prefsumsum_poly_oneNeg (S : List ℝ) (hsum : S.sum = 0)
    (hneg : S.countP (fun v => decide (v < 0)) = 1) :
    ⟪easyAlgOneNeg S⟫ ~ S ∧
    (easyAlgOneNeg S).time ≤ S.length * Nat.clog 2 S.length ∧
    ∀ π : Equiv.Perm (Fin S.length),
      minPrefixSumCost (fun i : Fin ⟪easyAlgOneNeg S⟫.length => ⟪easyAlgOneNeg S⟫[i.val])
          (Equiv.refl _) ≤
        minPrefixSumCost (fun i : Fin S.length => S[i.val]) π := by
  refine ⟨easyAlgOneNeg_perm S, easyAlgOneNeg_time S, fun π => ?_⟩
  obtain ⟨x, B, hsort, hx_neg, hB_nn, hB_sorted, hcost_alg⟩ := easyAlgOneNeg_cost_eq hsum hneg
  rw [hcost_alg]
  have hS_sum : ∑ i : Fin S.length, S[i.val] = 0 := by rw [← list_sum_eq_fin_sum_real, hsum]
  have hperm_sort : S ~ x :: B := hsort ▸ (mergeSort_perm S).symm
  obtain ⟨eSB, heSB⟩ := perm_list_equiv hperm_sort
  let k : Fin S.length := π.symm (eSB.symm ⟨0, by simp⟩)
  have hS_other : ∀ j : Fin S.length, j ≠ k → 0 ≤ S[(π j).val] := by
    intro j hne
    have hne0 : eSB (π j) ≠ ⟨0, by simp⟩ := fun hc =>
      hne (by simp only [k]; exact π.injective (eSB.injective (by simpa using hc)))
    have hpos : 0 < (eSB (π j)).val := Nat.pos_of_ne_zero (fun h => hne0 (Fin.ext h))
    have hget := heSB (π j)
    have hmem : (x :: B)[(eSB (π j)).val] ∈ B := by
      have hlt : (eSB (π j)).val - 1 < B.length := by
        have := (eSB (π j)).isLt; simp only [List.length_cons] at this; omega
      have heq : (x :: B)[(eSB (π j)).val] = B[(eSB (π j)).val - 1] := by
        have hcons : ∀ (idx : ℕ) (h1 : 0 < idx) (h2 : idx - 1 < B.length),
            (x :: B)[idx]'(by simp; omega) = B[idx - 1] := by
          intro idx h1 h2; cases idx with | zero => omega | succ r => rfl
        exact hcons (eSB (π j)).val hpos hlt
      rw [heq]; exact List.getElem_mem hlt
    rw [hget]; exact hB_nn _ hmem
  rw [minPrefixSumCost_oneNeg_eq_weighted hS_sum π k hS_other]
  -- Biject `Fin B.length` onto `{j : Fin S.length // j ≠ k}` via `eSB` and `π`.
  let φ : Fin B.length ≃ {j : Fin S.length // j ≠ k} :=
    { toFun := fun t =>
        ⟨π.symm (eSB.symm ⟨t.val + 1, by simp⟩), fun hc => by
          have h1 : eSB (π (π.symm (eSB.symm ⟨t.val + 1, by simp⟩))) = eSB (π k) :=
            congrArg (fun z => eSB (π z)) hc
          simp only [k, Equiv.apply_symm_apply] at h1
          have := congrArg Fin.val h1; dsimp at this; omega⟩
      invFun := fun j =>
        ⟨(eSB (π j.val)).val - 1, by
          have hne0 : (eSB (π j.val)).val ≠ 0 := fun hc =>
            j.property (by
              simp only [k]
              exact π.injective (eSB.injective (Fin.ext (by simpa using hc))))
          have hlt := (eSB (π j.val)).isLt
          simp only [List.length_cons] at hlt
          omega⟩
      left_inv := fun t => by ext; simp
      right_inv := fun j => by
        apply Subtype.ext
        have hne0 : (eSB (π j.val)).val ≠ 0 := fun hc =>
          j.property (by
            simp only [k]
            exact π.injective (eSB.injective (Fin.ext (by simpa using hc))))
        have hpos : 1 ≤ (eSB (π j.val)).val := Nat.pos_of_ne_zero hne0
        have hfin : (⟨(eSB (π j.val)).val - 1 + 1, by
            have := (eSB (π j.val)).isLt; simp only [List.length_cons] at this; omega⟩ :
            Fin (x :: B).length) = eSB (π j.val) := Fin.ext (by dsimp; omega)
        simp only [hfin, Equiv.symm_apply_apply] }
  let w : Fin B.length → ℕ := fun t =>
    let j := (φ t).val
    if j.val < k.val then k.val - j.val else j.val - k.val
  let fS : Fin S.length → ℝ := fun j =>
    ((if j.val < k.val then k.val - j.val else j.val - k.val : ℕ) : ℝ) * S[(π j).val]
  have hrhs : ∑ j : Fin S.length, fS j = ∑ t : Fin B.length, (w t : ℝ) * B[t.val] := by
    have hdrop : ∑ j : Fin S.length, fS j = ∑ j : {j : Fin S.length // j ≠ k}, fS j.val := by
      have hsub : ∑ j ∈ Finset.univ.filter (fun j : Fin S.length => j ≠ k), fS j =
          ∑ j : {j : Fin S.length // j ≠ k}, fS j.val :=
        Finset.sum_subtype (Finset.univ.filter fun j : Fin S.length => j ≠ k)
          (p := fun j => j ≠ k) (fun _ => by simp) fS
      rw [← hsub, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin S.length => j ≠
        k)]
      have hsing : (Finset.univ.filter fun j : Fin S.length => ¬ j ≠ k) = {k} := by ext j; simp
      rw [hsing, Finset.sum_singleton]; simp [fS]
    rw [hdrop, ← Fintype.sum_equiv φ (fun t => (w t : ℝ) * B[t.val])]
    intro t
    have hget : S[(π (φ t).val).val] = B[t.val] := by
      have h1 : π (φ t).val = eSB.symm ⟨t.val + 1, by simp⟩ := π.apply_symm_apply _
      have h2 : eSB (π (φ t).val) = ⟨t.val + 1, by simp⟩ := by rw [h1, eSB.apply_symm_apply]
      have hval : (eSB (π (φ t).val)).val = t.val + 1 := congrArg Fin.val h2
      rw [heSB (π (φ t).val)]
      simp only [hval, List.getElem_cons_succ]
    dsimp only [fS, w]
    rw [hget]
  change _ ≤ ∑ j : Fin S.length, fS j
  rw [hrhs]
  have hcap : ∀ c : ℕ, (Finset.univ.filter fun t : Fin B.length => w t ≤ c).card ≤ 2 * c := by
    intro c
    have hinj : ∀ t₁ t₂ : Fin B.length, (φ t₁).val = (φ t₂).val → t₁ = t₂ :=
      fun _ _ h => φ.injective (Subtype.ext h)
    let leftS : Finset (Fin B.length) :=
      Finset.univ.filter fun t => (φ t).val.val < k.val ∧ k.val - (φ t).val.val ≤ c
    let rightS : Finset (Fin B.length) :=
      Finset.univ.filter fun t => k.val < (φ t).val.val ∧ (φ t).val.val - k.val ≤ c
    have hsub : (Finset.univ.filter fun t : Fin B.length => w t ≤ c) ⊆ leftS ∪ rightS := by
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, w] at ht
      have hne : (φ t).val.val ≠ k.val := fun hc => (φ t).property (Fin.ext hc)
      simp only [Finset.mem_union, leftS, rightS, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs at ht with hlt
      · exact Or.inl ⟨hlt, ht⟩
      · exact Or.inr ⟨by omega, ht⟩
    have hL : leftS.card ≤ c := by
      refine (Finset.card_le_card_of_injOn (fun t => k.val - (φ t).val.val - 1) ?_ ?_).trans
        (by simp : (Finset.range c).card ≤ c)
      · intro t ht
        simp only [Finset.mem_coe, leftS, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        simp only [Finset.mem_coe, Finset.mem_range]; omega
      · intro t₁ ht₁ t₂ ht₂ heq
        simp only [Finset.mem_coe, leftS, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
        dsimp only at heq
        exact hinj t₁ t₂ (Fin.ext (by omega))
    have hR : rightS.card ≤ c := by
      refine (Finset.card_le_card_of_injOn (fun t => (φ t).val.val - k.val - 1) ?_ ?_).trans
        (by simp : (Finset.range c).card ≤ c)
      · intro t ht
        simp only [Finset.mem_coe, rightS, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        simp only [Finset.mem_coe, Finset.mem_range]; omega
      · intro t₁ ht₁ t₂ ht₂ heq
        simp only [Finset.mem_coe, rightS, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
        dsimp only at heq
        exact hinj t₁ t₂ (Fin.ext (by omega))
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le leftS rightS)
    omega
  have hmono : ∀ t₁ t₂ : Fin B.length, t₁.val ≤ t₂.val → B[t₁.val] ≤ B[t₂.val] := by
    intro t₁ t₂ hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact List.pairwise_iff_getElem.mp hB_sorted t₁.val t₂.val t₁.isLt t₂.isLt hlt
    · have : t₁ = t₂ := Fin.ext heq; rw [this]
  exact weighted_sum_ge_optimal (fun t : Fin B.length => B[t.val])
    (fun t => hB_nn _ (List.getElem_mem t.isLt)) hmono w hcap

private lemma minPrefixSumCost_neg_aux {n : ℕ} (S : Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    minPrefixSumCost (fun i => -S i) π = minPrefixSumCost S π := by
  rw [minPrefixSumCost_eq_sum, minPrefixSumCost_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [prefixSum_eq_sum, prefixSum_eq_sum, Finset.sum_neg_distrib, abs_neg]

/-- **Theorem 3.9 (one positive element, dual)** (`theorem:prefsumsumpoly`, `main.tex:509-511`):
for every zero-sum `S : List ℝ` with exactly one positive element, `easyAlgOnePos S` returns a
permutation of `S` in `≤ n * ⌈log₂ n⌉` comparisons that achieves the minimum `Min-Σ|Prefixsum|`
cost over all permutations `π : Equiv.Perm (Fin S.length)`. -/
theorem theorem_prefsumsum_poly_onePos (S : List ℝ) (hsum : S.sum = 0)
    (hpos : S.countP (fun v => decide (0 < v)) = 1) :
    ⟪easyAlgOnePos S⟫ ~ S ∧
    (easyAlgOnePos S).time ≤ S.length * Nat.clog 2 S.length ∧
    ∀ π : Equiv.Perm (Fin S.length),
      minPrefixSumCost (fun i : Fin ⟪easyAlgOnePos S⟫.length => ⟪easyAlgOnePos S⟫[i.val])
          (Equiv.refl _) ≤
        minPrefixSumCost (fun i : Fin S.length => S[i.val]) π := by
  have hsum_neg : (S.map (-·)).sum = 0 := by
    have h : ∀ l : List ℝ, (l.map (-·)).sum = -l.sum := by
      intro l; induction l with | nil => simp | cons a t ih => simp [ih]; ring
    rw [h, hsum, neg_zero]
  have hneg_cnt : (S.map (-·)).countP (fun v => decide (v < 0)) = 1 := by
    rw [List.countP_map]
    have hcongr : S.countP ((fun v : ℝ => decide (v < 0)) ∘ (-·)) =
        S.countP (fun v : ℝ => decide (0 < v)) := by
      refine List.countP_congr fun v _ => ?_
      simp
    rwa [hcongr]
  obtain ⟨_, _, hopt⟩ := theorem_prefsumsum_poly_oneNeg (S.map (-·)) hsum_neg hneg_cnt
  refine ⟨easyAlgOnePos_perm S, easyAlgOnePos_time S, fun π => ?_⟩
  let eOut : Fin ⟪easyAlgOnePos S⟫.length ≃ Fin ⟪easyAlgOneNeg (S.map (-·))⟫.length :=
    finCongr (by unfold easyAlgOnePos; simp)
  let eIn : Fin S.length ≃ Fin (S.map (-·)).length := finCongr (by simp)
  have hlhs :
      minPrefixSumCost (fun i : Fin ⟪easyAlgOnePos S⟫.length => ⟪easyAlgOnePos S⟫[i.val])
          (Equiv.refl _) =
      minPrefixSumCost (fun i : Fin ⟪easyAlgOneNeg (S.map (-·))⟫.length =>
          ⟪easyAlgOneNeg (S.map (-·))⟫[i.val]) (Equiv.refl _) := by
    rw [← minPrefixSumCost_neg_aux]
    rw [minPrefixSumCost_eq_sum, minPrefixSumCost_eq_sum]
    refine Fintype.sum_equiv eOut _ _ fun i => ?_
    congr 1
    rw [prefixSum_eq_sum, prefixSum_eq_sum]
    refine Finset.sum_bij (fun j _ => eOut j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
    · intro j₁ _ j₂ _ h; exact eOut.injective h
    · intro j hj
      refine ⟨eOut.symm j, ?_, eOut.apply_symm_apply j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
    · intro j _
      have hget : ⟪easyAlgOnePos S⟫[j.val] = -⟪easyAlgOneNeg (S.map (-·))⟫[(eOut j).val] := by
        unfold easyAlgOnePos
        simp only [ret_bind, ret_pure, List.getElem_map]
        rfl
      simp [hget]
  have hrhs :
      minPrefixSumCost (fun i : Fin S.length => S[i.val]) π =
      minPrefixSumCost (fun i : Fin (S.map (-·)).length => (S.map (-·))[i.val])
        (eIn.symm.trans (π.trans eIn)) := by
    rw [← minPrefixSumCost_neg_aux]
    rw [minPrefixSumCost_eq_sum, minPrefixSumCost_eq_sum]
    refine Fintype.sum_equiv eIn _ _ fun i => ?_
    congr 1
    rw [prefixSum_eq_sum, prefixSum_eq_sum]
    refine Finset.sum_bij (fun j _ => eIn j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
    · intro j₁ _ j₂ _ h; exact eIn.injective h
    · intro j hj
      refine ⟨eIn.symm j, ?_, eIn.apply_symm_apply j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
    · intro j _
      simp [eIn]
  rw [hlhs, hrhs]
  exact hopt (eIn.symm.trans (π.trans eIn))

/-! ### Case-1 minor typo witness for `main.tex:536` -/

/-- Witness for a minor index typo in Algorithm 1 (`main.tex:536`): using 1-indexed
`π(⌊n/2⌋) ← min S` collides with the loop iteration `i = 2m - 1` (`π((i + 1) / 2) = π(m)`) and
leaves position `m + 1` unassigned for every odd `n = 2m + 1 ≥ 3` (e.g., `n = 3`, `S = [-5, 2, 3]`,
where `⌊3/2⌋ = 1 = (1 + 1)/2` and position `2` is never written). Placing `min S` at `⌈n/2⌉`
(0-indexed `(n - 1) / 2`, as in `easyAlgOneNeg`) fixes the indexing for all `n ≥ 1`. -/
theorem algorithm1_odd_n_collision (m : ℕ) (hm : 1 ≤ m) :
    let n := 2 * m + 1
    let i := 2 * m - 1
    i < n - 1 ∧
    i % 2 = 1 ∧
    (i + 1) / 2 = n / 2 ∧
    (∀ j < n - 1, (if j % 2 = 1 then (j + 1) / 2 else n - j / 2) ≠ m + 1) := by
  intro n i
  refine ⟨by omega, by omega, by omega, fun j hj => ?_⟩
  split_ifs with hodd <;> omega

end Papers.arxiv_2506_21175
