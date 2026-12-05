module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhonghua Li, Zhenlu Wang, "Interpolated
   multiple $t$-values of general level with fixed weight, depth and height", arXiv:2504.14599,
   https://arxiv.org/abs/2504.14599. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

/-!
# Index Combinatorics and Congruence-Class Order Isomorphisms

This module formalizes the combinatorial indices, weight/depth/height statistics, finite index
sets $I(k, n, s)$, $I_0(k, n, s)$, and $I_0(k, n)$, merging choices for interpolated multiple
$t$-values, and congruence-class order isomorphisms used throughout Zhonghua Li and Zhenlu Wang,
*Interpolated multiple $t$-values of general level with fixed weight, depth and height*
(`arXiv:2504.14599`, Sections 1–3).

## Main declarations

* `indexWeight`, `indexDepth`, `indexHeight`, `IsIndex`, `IsAdmissible`: weight, depth, height,
  positivity, and admissibility of indices.
* `positiveCompositions`, `indexSet`, `admissibleIndexSet`, `admissibleWeightDepthSet`: finite
  sets $I(k, n, s)$, $I_0(k, n, s)$, and $I_0(k, n)$, with exact nonemptiness
  `admissibleIndexSet_nonempty_iff` and height-$1$ / maximal-height descriptions.
* `mergeChoices`: list of all indices obtained from $(k_1 \Box \cdots \Box k_n)$ by replacing
  each placeholder with comma or addition.
* `natModOrderIso`, `strictAntiModEquiv`, `antitoneModEquiv`: order-preserving bijections between
  `ℕ` and positive integers congruent to `a` modulo `N` for $1 \le a \le N$.

## Source correspondence

Corresponds to `main.tex` (arXiv:2504.14599), Section 1
(lines 133–172), Section 2 (lines 191, 243), and Section 3 (lines 318, 353, 360).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_14599

open Finset

/-! ### 1. Index Statistics, Compositions, and Index Sets -/

/-- The weight $\mathrm{wt}(\mathbf{k}) = k_1 + \cdots + k_n$ of an index $\mathbf{k}$. -/
def indexWeight (k : List ℕ) : ℕ := k.sum

/-- Definitional expansion of `indexWeight`. -/
theorem indexWeight_def (k : List ℕ) : indexWeight k = k.sum := by rfl

@[simp] theorem indexWeight_nil : indexWeight [] = 0 := by rfl

@[simp] theorem indexWeight_cons (a : ℕ) (l : List ℕ) :
    indexWeight (a :: l) = a + indexWeight l := by rfl

@[simp] theorem indexWeight_append (l₁ l₂ : List ℕ) :
    indexWeight (l₁ ++ l₂) = indexWeight l₁ + indexWeight l₂ := by
  simp only [indexWeight_def, List.sum_append]

@[simp] theorem indexWeight_replicate (n a : ℕ) :
    indexWeight (List.replicate n a) = n * a := by
  simp only [indexWeight_def, List.sum_replicate, smul_eq_mul]

/-- The depth $\mathrm{dep}(\mathbf{k}) = n$ of an index $\mathbf{k} = (k_1, \dots, k_n)$. -/
def indexDepth (k : List ℕ) : ℕ := k.length

/-- Definitional expansion of `indexDepth`. -/
theorem indexDepth_def (k : List ℕ) : indexDepth k = k.length := by rfl

@[simp] theorem indexDepth_nil : indexDepth [] = 0 := by rfl

@[simp] theorem indexDepth_cons (a : ℕ) (l : List ℕ) :
    indexDepth (a :: l) = indexDepth l + 1 := by rfl

@[simp] theorem indexDepth_append (l₁ l₂ : List ℕ) :
    indexDepth (l₁ ++ l₂) = indexDepth l₁ + indexDepth l₂ := by
  simp only [indexDepth_def, List.length_append]

@[simp] theorem indexDepth_replicate (n a : ℕ) :
    indexDepth (List.replicate n a) = n := by
  simp only [indexDepth_def, List.length_replicate]

/-- The height $\mathrm{ht}(\mathbf{k}) = |\{i \mid k_i \ge 2\}|$ of an index $\mathbf{k}$. -/
def indexHeight (k : List ℕ) : ℕ := k.countP (fun c ↦ decide (2 ≤ c))

/-- Definitional expansion of `indexHeight`. -/
theorem indexHeight_def (k : List ℕ) :
    indexHeight k = k.countP (fun c ↦ decide (2 ≤ c)) := by rfl

@[simp] theorem indexHeight_nil : indexHeight [] = 0 := by rfl

@[simp] theorem indexHeight_cons (a : ℕ) (l : List ℕ) :
    indexHeight (a :: l) = (if 2 ≤ a then 1 else 0) + indexHeight l := by
  simp only [indexHeight_def, List.countP_cons, decide_eq_true_eq]
  split_ifs <;> omega

@[simp] theorem indexHeight_append (l₁ l₂ : List ℕ) :
    indexHeight (l₁ ++ l₂) = indexHeight l₁ + indexHeight l₂ := by
  simp only [indexHeight_def, List.countP_append]

@[simp] theorem indexHeight_replicate (n a : ℕ) :
    indexHeight (List.replicate n a) = if 2 ≤ a then n else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, indexHeight_cons, ih]
    split_ifs <;> omega

/-- An index consists of positive integers $k_i \ge 1$. -/
def IsIndex (k : List ℕ) : Prop := ∀ c ∈ k, 1 ≤ c

/-- Definitional expansion of `IsIndex`. -/
theorem isIndex_iff (k : List ℕ) : IsIndex k ↔ ∀ c ∈ k, 1 ≤ c := by rfl

instance instDecidablePredIsIndex : DecidablePred IsIndex :=
  fun k ↦ decidable_of_iff (∀ c ∈ k, 1 ≤ c) (isIndex_iff k).symm

@[simp] theorem isIndex_nil : IsIndex [] := by
  rw [isIndex_iff]; intro _ h; exact nomatch h

@[simp] theorem isIndex_cons {a : ℕ} {l : List ℕ} :
    IsIndex (a :: l) ↔ 1 ≤ a ∧ IsIndex l := by
  simp [isIndex_iff]

/-- An index $\mathbf{k} = (k_1, \dots, k_n)$ is admissible if $n \ge 1$, $k_1 \ge 2$, and
$k_i \ge 1$ for all $i$. -/
def IsAdmissible : List ℕ → Prop
  | [] => False
  | k₁ :: rest => 2 ≤ k₁ ∧ ∀ c ∈ rest, 1 ≤ c

@[simp] theorem isAdmissible_nil : ¬ IsAdmissible [] := by
  intro h; exact h

@[simp] theorem isAdmissible_cons {a : ℕ} {l : List ℕ} :
    IsAdmissible (a :: l) ↔ 2 ≤ a ∧ IsIndex l := by rfl

instance instDecidablePredIsAdmissible : DecidablePred IsAdmissible
  | [] => isFalse isAdmissible_nil
  | k₁ :: rest => decidable_of_iff (2 ≤ k₁ ∧ IsIndex rest) isAdmissible_cons.symm

/-- Every admissible index is a positive index. -/
theorem IsAdmissible.isIndex {k : List ℕ} (hk : IsAdmissible k) : IsIndex k := by
  cases k with
  | nil => exact (isAdmissible_nil hk).elim
  | cons a l =>
    rw [isAdmissible_cons] at hk
    rw [isIndex_cons]
    exact ⟨by omega, hk.2⟩

/-- Every admissible index is nonempty. -/
theorem IsAdmissible.ne_nil {k : List ℕ} (hk : IsAdmissible k) : k ≠ [] := by
  rintro rfl; exact isAdmissible_nil hk

/-- For any index $\mathbf{k}$, its height is at most its depth. -/
theorem indexHeight_le_indexDepth (k : List ℕ) : indexHeight k ≤ indexDepth k := by
  rw [indexHeight_def, indexDepth_def]
  exact List.countP_le_length

/-- For any positive index $\mathbf{k}$, $\mathrm{dep}(\mathbf{k}) + \mathrm{ht}(\mathbf{k}) \le
\mathrm{wt}(\mathbf{k})$. -/
theorem indexDepth_add_indexHeight_le_indexWeight {k : List ℕ} (hk : IsIndex k) :
    indexDepth k + indexHeight k ≤ indexWeight k := by
  induction k with
  | nil => simp
  | cons a l ih =>
    rw [isIndex_cons] at hk
    have h := ih hk.2
    simp only [indexDepth_cons, indexHeight_cons, indexWeight_cons]
    split_ifs <;> omega

/-- Every admissible index has height at least $1$. -/
theorem IsAdmissible.one_le_indexHeight {k : List ℕ} (hk : IsAdmissible k) :
    1 ≤ indexHeight k := by
  cases k with
  | nil => exact (isAdmissible_nil hk).elim
  | cons a l =>
    rw [isAdmissible_cons] at hk
    simp [hk.1]

/-- Finite set of all positive-integer compositions of `k` having length `n`. -/
def positiveCompositions : ℕ → ℕ → Finset (List ℕ)
  | 0, k => if k = 0 then {[]} else ∅
  | n + 1, k => (Finset.Icc 1 k).biUnion fun a ↦ (positiveCompositions n (k - a)).image (a :: ·)

/-- Membership characterization for `positiveCompositions`. -/
@[simp] theorem mem_positiveCompositions {n k : ℕ} {l : List ℕ} :
    l ∈ positiveCompositions n k ↔ IsIndex l ∧ indexWeight l = k ∧ indexDepth l = n := by
  induction n generalizing k l with
  | zero =>
    simp only [positiveCompositions]
    split_ifs with hk
    · subst hk
      simp only [mem_singleton]
      constructor
      · rintro rfl; simp
      · rintro ⟨_, _, hd⟩
        rw [indexDepth_def] at hd
        exact List.eq_nil_of_length_eq_zero hd
    · simp only [notMem_empty, false_iff, not_and]
      intro _ hw hd
      rw [indexDepth_def] at hd
      have hl : l = [] := List.eq_nil_of_length_eq_zero hd
      subst hl
      rw [indexWeight_nil] at hw
      exact hk hw.symm
  | succ n ih =>
    simp only [positiveCompositions, mem_biUnion, mem_Icc, mem_image, ih]
    constructor
    · rintro ⟨a, ⟨ha1, hak⟩, t, ⟨ht, htw, htd⟩, rfl⟩
      refine ⟨isIndex_cons.mpr ⟨ha1, ht⟩, ?_, ?_⟩
      · simp only [indexWeight_cons]; omega
      · simp [htd]
    · rintro ⟨hl, hw, hd⟩
      cases l with
      | nil => simp [indexDepth_def] at hd
      | cons a t =>
        rw [isIndex_cons] at hl
        simp only [indexWeight_cons, indexDepth_cons] at hw hd
        refine ⟨a, ⟨hl.1, by omega⟩, t, ⟨hl.2, by omega, by omega⟩, rfl⟩

/-- The finite set $I(k, n, s)$ of all positive indices of weight `k`, depth `n`, and height `s`. -/
def indexSet (k n s : ℕ) : Finset (List ℕ) :=
  (positiveCompositions n k).filter fun l ↦ indexHeight l = s

/-- Membership characterization for `indexSet`. -/
@[simp] theorem mem_indexSet {k n s : ℕ} {l : List ℕ} :
    l ∈ indexSet k n s ↔
      IsIndex l ∧ indexWeight l = k ∧ indexDepth l = n ∧ indexHeight l = s := by
  simp only [indexSet, mem_filter, mem_positiveCompositions, and_assoc]

@[simp] theorem indexSet_zero_zero_zero : indexSet 0 0 0 = {[]} := by
  ext l; simp only [mem_indexSet, mem_singleton]
  constructor
  · rintro ⟨_, _, hd, _⟩
    rw [indexDepth_def] at hd
    exact List.eq_nil_of_length_eq_zero hd
  · rintro rfl; simp

/-- The finite set $I_0(k, n, s)$ of all admissible indices of weight `k`, depth `n`, and
height `s`. -/
def admissibleIndexSet (k n s : ℕ) : Finset (List ℕ) :=
  (indexSet k n s).filter IsAdmissible

/-- Membership characterization for `admissibleIndexSet`. -/
@[simp] theorem mem_admissibleIndexSet {k n s : ℕ} {l : List ℕ} :
    l ∈ admissibleIndexSet k n s ↔
      IsAdmissible l ∧ indexWeight l = k ∧ indexDepth l = n ∧ indexHeight l = s := by
  simp only [admissibleIndexSet, mem_filter, mem_indexSet]
  exact ⟨fun ⟨⟨_, hw, hd, hh⟩, ha⟩ ↦ ⟨ha, hw, hd, hh⟩,
    fun ⟨ha, hw, hd, hh⟩ ↦ ⟨⟨ha.isIndex, hw, hd, hh⟩, ha⟩⟩

/-- $I_0(k, n, s)$ is nonempty if and only if $k \ge n + s$ and $n \ge s \ge 1$. -/
theorem admissibleIndexSet_nonempty_iff {k n s : ℕ} :
    (admissibleIndexSet k n s).Nonempty ↔ n + s ≤ k ∧ 1 ≤ s ∧ s ≤ n := by
  constructor
  · rintro ⟨l, hl⟩
    rw [mem_admissibleIndexSet] at hl
    rcases hl with ⟨ha, rfl, rfl, rfl⟩
    exact ⟨indexDepth_add_indexHeight_le_indexWeight ha.isIndex, ha.one_le_indexHeight,
      indexHeight_le_indexDepth l⟩
  · rintro ⟨hkn, hs1, hsn⟩
    refine ⟨(k - n - s + 2) :: (List.replicate (s - 1) 2 ++ List.replicate (n - s) 1), ?_⟩
    rw [mem_admissibleIndexSet]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [isAdmissible_cons]
      refine ⟨by omega, ?_⟩
      rw [isIndex_iff]
      intro c hc
      rw [List.mem_append, List.mem_replicate, List.mem_replicate] at hc
      rcases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
    · simp only [indexWeight_cons, indexWeight_append, indexWeight_replicate]; omega
    · simp only [indexDepth_cons, indexDepth_append, indexDepth_replicate]; omega
    · simp only [indexHeight_cons, indexHeight_append, indexHeight_replicate]
      split_ifs <;> omega

/-- For height $s = 1$, $I_0(k, n, 1) = \{(k - n + 1, \{1\}^{n-1})\}$ whenever $k \ge n + 1$ and
$n \ge 1$. -/
theorem admissibleIndexSet_height_one {k n : ℕ} (hkn : n + 1 ≤ k) (hn : 1 ≤ n) :
    admissibleIndexSet k n 1 = {(k - n + 1) :: List.replicate (n - 1) 1} := by
  ext l
  simp only [mem_admissibleIndexSet, mem_singleton]
  constructor
  · rintro ⟨ha, hw, hd, hh⟩
    cases l with
    | nil => exact (isAdmissible_nil ha).elim
    | cons a t =>
      rw [isAdmissible_cons] at ha
      simp only [indexWeight_cons, indexDepth_cons, indexHeight_cons, ha.1, ↓reduceIte] at hw hd hh
      have hht : indexHeight t = 0 := by omega
      have hall : ∀ c ∈ t, c = 1 := fun c hc ↦ by
        have h1 : 1 ≤ c := (isIndex_iff t).mp ha.2 c hc
        have hlt2 : ¬ 2 ≤ c := by
          intro h2
          have hpos : 0 < indexHeight t := by
            rw [indexHeight_def]
            exact List.countP_pos_iff.mpr ⟨c, hc, decide_eq_true h2⟩
          omega
        omega
      have ht_eq : t = List.replicate (n - 1) 1 := by
        apply List.ext_getElem
        · simp only [List.length_replicate]
          rw [indexDepth_def] at hd; omega
        · intro i hi₁ _
          rw [List.getElem_replicate]
          exact hall t[i] (List.getElem_mem hi₁)
      have ha_eq : a = k - n + 1 := by
        rw [ht_eq, indexWeight_replicate] at hw; omega
      rw [ha_eq, ht_eq]
  · rintro rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [isAdmissible_cons]
      refine ⟨by omega, ?_⟩
      rw [isIndex_iff]
      intro c hc
      rw [List.mem_replicate] at hc; omega
    · simp only [indexWeight_cons, indexWeight_replicate]; omega
    · simp only [indexDepth_cons, indexDepth_replicate]; omega
    · simp only [indexHeight_cons, indexHeight_replicate]
      split_ifs <;> omega

/-- For maximal height $s = n$ and weight $k = 2n$, $I_0(2n, n, n) = \{\{2\}^n\}$ for $n \ge 1$. -/
theorem admissibleIndexSet_maximal_two {n : ℕ} (hn : 1 ≤ n) :
    admissibleIndexSet (2 * n) n n = {List.replicate n 2} := by
  ext l
  simp only [mem_admissibleIndexSet, mem_singleton]
  constructor
  · rintro ⟨ha, hw, hd, hh⟩
    have hge2 : ∀ c ∈ l, 2 ≤ c := by
      have hlen : l.countP (fun c ↦ decide (2 ≤ c)) = l.length := by
        rw [← indexHeight_def, ← indexDepth_def, hh, hd]
      intro c hc
      exact of_decide_eq_true (List.countP_eq_length.mp hlen c hc)
    have hle2 : ∀ c ∈ l, c = 2 := by
      have hsum_sub : (l.map (· - 2)).sum = 0 := by
        have hsum_add : (l.map (· - 2)).sum + 2 * l.length = l.sum := by
          clear hw hd hh ha
          induction l with
          | nil => simp
          | cons a t ih =>
            have ha2 : 2 ≤ a := hge2 a (by simp)
            have ht2 : ∀ c ∈ t, 2 ≤ c := fun c hc ↦ hge2 c (by simp [hc])
            have := ih ht2
            simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
        rw [indexWeight_def] at hw
        rw [indexDepth_def] at hd
        omega
      intro c hc
      have hsub : c - 2 = 0 :=
        List.sum_eq_zero_iff.mp hsum_sub (c - 2) (List.mem_map.mpr ⟨c, hc, rfl⟩)
      have := hge2 c hc; omega
    apply List.ext_getElem
    · rw [List.length_replicate, ← indexDepth_def]; exact hd
    · intro i hi₁ _
      rw [List.getElem_replicate]
      exact hle2 l[i] (List.getElem_mem hi₁)
  · rintro rfl
    cases n with
    | zero => omega
    | succ m =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [List.replicate_succ, isAdmissible_cons]
        refine ⟨le_rfl, ?_⟩
        rw [isIndex_iff]
        intro c hc
        rw [List.mem_replicate] at hc; omega
      · simp [mul_comm]
      · simp
      · simp

/-- The finite set $I_0(k, n)$ of all admissible indices of weight `k` and depth `n`. -/
def admissibleWeightDepthSet (k n : ℕ) : Finset (List ℕ) :=
  (positiveCompositions n k).filter IsAdmissible

/-- Membership characterization for `admissibleWeightDepthSet`. -/
@[simp] theorem mem_admissibleWeightDepthSet {k n : ℕ} {l : List ℕ} :
    l ∈ admissibleWeightDepthSet k n ↔ IsAdmissible l ∧ indexWeight l = k ∧ indexDepth l = n := by
  simp only [admissibleWeightDepthSet, mem_filter, mem_positiveCompositions]
  exact ⟨fun ⟨⟨_, hw, hd⟩, ha⟩ ↦ ⟨ha, hw, hd⟩,
    fun ⟨ha, hw, hd⟩ ↦ ⟨⟨ha.isIndex, hw, hd⟩, ha⟩⟩

/-- Partition of $I_0(k, n)$ by height into $I_0(k, n, s)$ for $1 \le s \le \min(n, k - n)$. -/
theorem admissibleWeightDepthSet_eq_biUnion (k n : ℕ) :
    admissibleWeightDepthSet k n =
      (Finset.Icc 1 (min n (k - n))).biUnion fun s ↦ admissibleIndexSet k n s := by
  ext l
  simp only [mem_admissibleWeightDepthSet, mem_biUnion, mem_Icc, mem_admissibleIndexSet]
  constructor
  · rintro ⟨ha, hw, hd⟩
    refine ⟨indexHeight l, ⟨ha.one_le_indexHeight, le_min ?_ ?_⟩, ha, hw, hd, rfl⟩
    · rw [← hd]; exact indexHeight_le_indexDepth l
    · have h := indexDepth_add_indexHeight_le_indexWeight ha.isIndex; omega
  · rintro ⟨_, _, ha, hw, hd, _⟩
    exact ⟨ha, hw, hd⟩

/-! ### 2. Index Mergings for Interpolation -/

/-- All indices obtained from $(k_1 \Box k_2 \Box \cdots \Box k_n)$ by replacing each placeholder
$\Box$ with either a comma or addition. -/
def mergeChoices : List ℕ → List (List ℕ)
  | [] => [[]]
  | [a] => [[a]]
  | a :: b :: rest =>
      (mergeChoices (b :: rest)).map (a :: ·) ++ mergeChoices ((a + b) :: rest)

@[simp] theorem mergeChoices_nil : mergeChoices [] = [[]] := by
  simp [mergeChoices]

@[simp] theorem mergeChoices_singleton (a : ℕ) : mergeChoices [a] = [[a]] := by
  simp [mergeChoices]

@[simp] theorem mergeChoices_cons_cons (a b : ℕ) (rest : List ℕ) :
    mergeChoices (a :: b :: rest) =
      (mergeChoices (b :: rest)).map (a :: ·) ++ mergeChoices ((a + b) :: rest) := by
  simp [mergeChoices]

/-- Every merged index has depth at most the original depth. -/
theorem length_le_of_mem_mergeChoices {k p : List ℕ} (hp : p ∈ mergeChoices k) :
    p.length ≤ k.length := by
  cases k with
  | nil =>
    rw [mergeChoices_nil, List.mem_singleton] at hp; subst hp; simp
  | cons a rest =>
    cases rest with
    | nil =>
      rw [mergeChoices_singleton, List.mem_singleton] at hp; subst hp; simp
    | cons b tail =>
      rw [mergeChoices_cons_cons, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩ | hp
      · have h := length_le_of_mem_mergeChoices hq
        simp only [List.length_cons] at h ⊢; omega
      · have h := length_le_of_mem_mergeChoices hp
        simp only [List.length_cons] at h ⊢; omega
termination_by k.length

/-- Every merged index preserves total weight. -/
theorem sum_eq_of_mem_mergeChoices {k p : List ℕ} (hp : p ∈ mergeChoices k) :
    p.sum = k.sum := by
  cases k with
  | nil =>
    rw [mergeChoices_nil, List.mem_singleton] at hp; subst hp; simp
  | cons a rest =>
    cases rest with
    | nil =>
      rw [mergeChoices_singleton, List.mem_singleton] at hp; subst hp; simp
    | cons b tail =>
      rw [mergeChoices_cons_cons, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩ | hp
      · have h := sum_eq_of_mem_mergeChoices hq; simp [h]
      · have h := sum_eq_of_mem_mergeChoices hp
        simp only [List.sum_cons] at h ⊢; omega
termination_by k.length

/-- Every merged index of a positive index is a positive index. -/
theorem isIndex_of_mem_mergeChoices {k p : List ℕ} (hk : IsIndex k) (hp : p ∈ mergeChoices k) :
    IsIndex p := by
  cases k with
  | nil =>
    rw [mergeChoices_nil, List.mem_singleton] at hp; subst hp; exact isIndex_nil
  | cons a rest =>
    cases rest with
    | nil =>
      rw [mergeChoices_singleton, List.mem_singleton] at hp; subst hp; exact hk
    | cons b tail =>
      rw [isIndex_cons, isIndex_cons] at hk
      rw [mergeChoices_cons_cons, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩ | hp
      · exact isIndex_cons.mpr ⟨hk.1, isIndex_of_mem_mergeChoices
          (isIndex_cons.mpr ⟨hk.2.1, hk.2.2⟩) hq⟩
      · exact isIndex_of_mem_mergeChoices (isIndex_cons.mpr ⟨by omega, hk.2.2⟩) hp
termination_by k.length

/-- Every merged index of an admissible index is admissible. -/
theorem isAdmissible_of_mem_mergeChoices {k p : List ℕ} (hk : IsAdmissible k)
    (hp : p ∈ mergeChoices k) : IsAdmissible p := by
  cases k with
  | nil => exact (isAdmissible_nil hk).elim
  | cons a rest =>
    cases rest with
    | nil =>
      rw [mergeChoices_singleton, List.mem_singleton] at hp; subst hp; exact hk
    | cons b tail =>
      rw [isAdmissible_cons, isIndex_cons] at hk
      rw [mergeChoices_cons_cons, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩ | hp
      · exact isAdmissible_cons.mpr ⟨hk.1,
          isIndex_of_mem_mergeChoices (isIndex_cons.mpr hk.2) hq⟩
      · exact isAdmissible_of_mem_mergeChoices
          (isAdmissible_cons.mpr ⟨by omega, hk.2.2⟩) hp
termination_by k.length

/-- The number of merged indices in `mergeChoices k` is `2 ^ (k.length - 1)` for nonempty `k`. -/
theorem length_mergeChoices {k : List ℕ} (hk : k ≠ []) :
    (mergeChoices k).length = 2 ^ (k.length - 1) := by
  cases k with
  | nil => exact (hk rfl).elim
  | cons a rest =>
    cases rest with
    | nil => simp
    | cons b tail =>
      rw [mergeChoices_cons_cons, List.length_append, List.length_map,
        length_mergeChoices (List.cons_ne_nil b tail),
        length_mergeChoices (List.cons_ne_nil (a + b) tail)]
      simp only [List.length_cons, Nat.add_sub_cancel]
      ring
termination_by k.length

/-- Every `mergeChoices k` begins with `k` itself, and every remaining entry has strictly smaller
depth. -/
theorem exists_tail_mergeChoices (k : List ℕ) :
    ∃ tail : List (List ℕ), mergeChoices k = k :: tail ∧ ∀ p ∈ tail, p.length < k.length := by
  cases k with
  | nil => exact ⟨[], mergeChoices_nil, fun _ h ↦ nomatch h⟩
  | cons a rest =>
    cases rest with
    | nil => exact ⟨[], mergeChoices_singleton a, fun _ h ↦ nomatch h⟩
    | cons b tail =>
      rcases exists_tail_mergeChoices (b :: tail) with ⟨t₁, ht₁, hlt₁⟩
      refine ⟨t₁.map (a :: ·) ++ mergeChoices ((a + b) :: tail), ?_, ?_⟩
      · rw [mergeChoices_cons_cons, ht₁]; rfl
      · intro p hp
        rw [List.mem_append, List.mem_map] at hp
        rcases hp with ⟨q, hq, rfl⟩ | hp
        · have h := hlt₁ q hq; simp only [List.length_cons] at h ⊢; omega
        · have h := length_le_of_mem_mergeChoices hp; simp only [List.length_cons] at h ⊢; omega
termination_by k.length

/-- Merged indices of a nonempty index are nonempty. -/
theorem ne_nil_of_mem_mergeChoices {k p : List ℕ} (hk : k ≠ []) (hp : p ∈ mergeChoices k) :
    p ≠ [] := by
  cases k with
  | nil => exact (hk rfl).elim
  | cons a rest =>
    cases rest with
    | nil =>
      rw [mergeChoices_singleton, List.mem_singleton] at hp; subst hp
      exact List.cons_ne_nil a []
    | cons b tail =>
      rw [mergeChoices_cons_cons, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨q, _, rfl⟩ | hp
      · exact List.cons_ne_nil a q
      · exact ne_nil_of_mem_mergeChoices (List.cons_ne_nil (a + b) tail) hp
termination_by k.length

/-! ### 3. Congruence-Class Order Isomorphisms -/

/-- Order isomorphism `ℕ ≃o {m : ℕ // 0 < m ∧ m ≡ a [MOD N]}` given by `q ↦ q * N + a` when
$1 \le a \le N$. -/
def natModOrderIso {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) :
    ℕ ≃o {m : ℕ // 0 < m ∧ m ≡ a [MOD N]} where
  toFun q := ⟨q * N + a, by omega, by
    rw [Nat.ModEq, Nat.mul_add_mod_self_right]⟩
  invFun m := (m.1 - a) / N
  left_inv q := by
    have hN : 0 < N := by omega
    simp [Nat.mul_div_cancel _ hN]
  right_inv m := by
    apply Subtype.ext
    dsimp only
    have hmod : m.1 % N = a % N := m.2.2
    have ham : a ≤ m.1 := by
      by_contra hlt
      push Not at hlt
      have hm_lt : m.1 < N := lt_of_lt_of_le hlt haN
      rw [Nat.mod_eq_of_lt hm_lt] at hmod
      by_cases hltN : a < N
      · rw [Nat.mod_eq_of_lt hltN] at hmod; omega
      · have haeq : a = N := by omega
        subst haeq; rw [Nat.mod_self] at hmod; have := m.2.1; omega
    have hdvd : N ∣ m.1 - a := (Nat.modEq_iff_dvd' ham).mp m.2.2.symm
    rw [Nat.div_mul_cancel hdvd, Nat.sub_add_cancel ham]
  map_rel_iff' := by
    intro q₁ q₂
    have hN : 0 < N := by omega
    change q₁ * N + a ≤ q₂ * N + a ↔ q₁ ≤ q₂
    constructor
    · intro h; exact Nat.le_of_mul_le_mul_right (by omega) hN
    · intro h; exact Nat.add_le_add_right (Nat.mul_le_mul_right N h) a

@[simp] theorem natModOrderIso_apply {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) (q : ℕ) :
    (natModOrderIso ha1 haN q).1 = q * N + a := by rfl

/-- Equivalence between strictly antitone tuples in `ℕ` and strictly antitone tuples of positive
integers congruent to `a` modulo `N`, when $1 \le a \le N$. -/
def strictAntiModEquiv {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) (n : ℕ) :
    {q : Fin n → ℕ // StrictAnti q} ≃
      {m : Fin n → ℕ // StrictAnti m ∧ ∀ i, 0 < m i ∧ m i ≡ a [MOD N]} where
  toFun q := ⟨fun i ↦ (natModOrderIso ha1 haN (q.1 i)).1,
    fun _ _ hij ↦ (natModOrderIso ha1 haN).strictMono (q.2 hij),
    fun i ↦ (natModOrderIso ha1 haN (q.1 i)).2⟩
  invFun m := ⟨fun i ↦ (natModOrderIso ha1 haN).symm ⟨m.1 i, m.2.2 i⟩,
    fun _ _ hij ↦ (natModOrderIso ha1 haN).symm.strictMono (m.2.1 hij)⟩
  left_inv q := by
    ext i; exact (natModOrderIso ha1 haN).symm_apply_apply (q.1 i)
  right_inv m := by
    ext i; exact congrArg Subtype.val ((natModOrderIso ha1 haN).apply_symm_apply ⟨m.1 i, m.2.2 i⟩)

@[simp] theorem strictAntiModEquiv_apply {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) (n : ℕ)
    (q : {q : Fin n → ℕ // StrictAnti q}) (i : Fin n) :
    (strictAntiModEquiv ha1 haN n q).1 i = q.1 i * N + a := by rfl

/-- Equivalence between antitone tuples in `ℕ` and antitone tuples of positive integers congruent
to `a` modulo `N`, when $1 \le a \le N$. -/
def antitoneModEquiv {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) (n : ℕ) :
    {q : Fin n → ℕ // Antitone q} ≃
      {m : Fin n → ℕ // Antitone m ∧ ∀ i, 0 < m i ∧ m i ≡ a [MOD N]} where
  toFun q := ⟨fun i ↦ (natModOrderIso ha1 haN (q.1 i)).1,
    fun _ _ hij ↦ (natModOrderIso ha1 haN).monotone (q.2 hij),
    fun i ↦ (natModOrderIso ha1 haN (q.1 i)).2⟩
  invFun m := ⟨fun i ↦ (natModOrderIso ha1 haN).symm ⟨m.1 i, m.2.2 i⟩,
    fun _ _ hij ↦ (natModOrderIso ha1 haN).symm.monotone (m.2.1 hij)⟩
  left_inv q := by
    ext i; exact (natModOrderIso ha1 haN).symm_apply_apply (q.1 i)
  right_inv m := by
    ext i; exact congrArg Subtype.val ((natModOrderIso ha1 haN).apply_symm_apply ⟨m.1 i, m.2.2 i⟩)

@[simp] theorem antitoneModEquiv_apply {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) (n : ℕ)
    (q : {q : Fin n → ℕ // Antitone q}) (i : Fin n) :
    (antitoneModEquiv ha1 haN n q).1 i = q.1 i * N + a := by rfl

end Papers.arxiv_2504_14599
