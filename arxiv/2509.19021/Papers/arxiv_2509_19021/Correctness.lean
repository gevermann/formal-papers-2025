module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atharv Pandey, Lakshmanan Kuppusamy,
   "Optimization of Base-n Radix Sort for Skewed Datasets", arXiv:2509.19021v1,
   https://arxiv.org/abs/2509.19021v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Sorting.Counting
public import Mathlib.Data.List.Perm.Basic
public import Papers.arxiv_2509_19021.Defs
import Mathlib.Data.List.Pairwise

/-!
# Correctness, Stability, and Worked Traces of BNRS and SLPR

Proves functional correctness, stability, scatter-index equivalence, and exact worked traces for
Algorithms 1 and 2 of Pandey and Kuppusamy, *Optimization of Base-$n$ Radix Sort for Skewed
Datasets* (`arXiv:2509.19021v1`, Sections 2, 4, and Appendix):

- `countingSortByDigit_perm`, `countingSortByDigit_stable_key`, `countingSortByDigit_pairwise_mod`:
  Algorithm 2 (`Counting-Sort-by-Digit`) is a stable permutation extending sortedness modulo `div`
  to sortedness modulo `div * base`.
- `countingSortByDigit_getElem_position`: links `countingSortByDigit` directly to the canonical
  prefix-sum scatter map `Cslib.Algorithms.CountingSort.position` from
  `CslibFrontier.Algorithms.Sorting.Counting`.
- `bnrs_correct` and `bnrsNat_correct`: Base-$n$ Radix Sort (BNRS) is a stable sorting algorithm.
- `slprSort_correct`, `slprSortNat_correct`, and `slprSort_eq_bnrs`: Algorithm 1 (`SLPR-Sort`) is a
  stable sorting algorithm producing the exact same output as BNRS on every keyed input list.
- Concrete stability witness and step-by-step verification of the paper's worked demonstrations
  (Section 4.1, `main.tex:341-447`; Appendix, `main.tex:130-194, 449-563, 961-964`).
-/

public section

namespace Papers.arxiv_2509_19021

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.TimeM

section BucketHelpers

variable {α : Type*}

private theorem nat_count_congr {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q]
    {n : ℕ} (h : ∀ k < n, p k ↔ q k) :
    Nat.count p n = Nat.count q n := by
  simp only [Nat.count_eq_card_filter_range]
  congr 1
  refine Finset.filter_congr fun k hk => h k (Finset.mem_range.mp hk)

private theorem range_split_at {b d₀ : ℕ} (hd₀ : d₀ < b) :
    List.range b = List.range d₀ ++ [d₀] ++ (List.range (b - d₀ - 1)).map (d₀ + 1 + ·) := by
  have h1 : d₀ + 1 + (b - d₀ - 1) = b := by omega
  conv_lhs => rw [← h1, List.range_add, List.range_succ]

private theorem flatMap_filter_perm (f : α → ℕ) (b : ℕ) (xs : List α)
    (hbound : ∀ a ∈ xs, f a < b) :
    ((List.range b).flatMap fun d => xs.filter (fun a => decide (f a = d))).Perm xs := by
  induction b generalizing xs with
  | zero =>
    cases xs with
    | nil => simp
    | cons a _ => exact absurd (hbound a List.mem_cons_self) (Nat.not_lt_zero _)
  | succ b ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hsub :
        ((List.range b).flatMap fun d => xs.filter (fun a => decide (f a = d))) =
          ((List.range b).flatMap fun d =>
            (xs.filter (fun a => decide (f a < b))).filter (fun a => decide (f a = d))) := by
      refine List.flatMap_congr fun d hd => ?_
      have hdb : d < b := List.mem_range.mp hd
      rw [List.filter_filter]
      refine List.filter_congr fun a _ => ?_
      by_cases hfa : f a = d
      · simp [hfa, hdb]
      · simp [hfa]
    rw [hsub]
    have hperm1 :
        ((List.range b).flatMap fun d =>
          (xs.filter (fun a => decide (f a < b))).filter (fun a => decide (f a = d))).Perm
            (xs.filter (fun a => decide (f a < b))) :=
      ih _ fun a ha => by
        simp only [List.mem_filter, decide_eq_true_eq] at ha
        exact ha.2
    have hnot :
        xs.filter (fun a => decide (f a = b)) = xs.filter (fun a => !decide (f a < b)) := by
      refine List.filter_congr fun a ha => ?_
      have hlt : f a < b + 1 := hbound a ha
      by_cases h : f a < b
      · have hne : f a ≠ b := Nat.ne_of_lt h
        simp [h, hne]
      · have heq : f a = b := by omega
        simp [heq]
    refine (hperm1.append_right _).trans ?_
    rw [hnot]
    exact List.filter_append_perm (fun a => decide (f a < b)) xs

private theorem flatMap_filter_filter_of_const (f : α → ℕ) (b : ℕ) (xs : List α) (p : α → Bool)
    (d₀ : ℕ) (hd₀ : d₀ < b) (hconst : ∀ a ∈ xs, p a = true → f a = d₀) :
    (((List.range b).flatMap fun d => xs.filter (fun a => decide (f a = d))).filter p) =
      xs.filter p := by
  rw [List.filter_flatMap]
  have hzero : ∀ d, d ≠ d₀ →
      ((xs.filter (fun a => decide (f a = d))).filter p) = [] := by
    intro d hne
    rw [List.filter_eq_nil_iff]
    intro a ha
    simp only [List.mem_filter, decide_eq_true_eq] at ha
    intro hp
    exact hne (ha.2.symm.trans (hconst a ha.1 hp))
  rw [range_split_at hd₀, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
  have hleft :
      ((List.range d₀).flatMap fun d =>
        (xs.filter (fun a => decide (f a = d))).filter p) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro d hd
    exact hzero d (Nat.ne_of_lt (List.mem_range.mp hd))
  have hright :
      (((List.range (b - d₀ - 1)).map (d₀ + 1 + ·)).flatMap fun d =>
        (xs.filter (fun a => decide (f a = d))).filter p) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro d hd
    simp only [List.mem_map, List.mem_range] at hd
    rcases hd with ⟨m, _, rfl⟩
    exact hzero _ (by omega)
  rw [hleft, hright, List.nil_append, List.append_nil, List.filter_filter]
  refine List.filter_congr fun a ha => ?_
  by_cases hp : p a = true
  · simp [hp, hconst a ha hp]
  · simp [Bool.eq_false_iff.mpr hp]

private theorem flatMap_filter_pairwise (f g : α → ℕ) (b : ℕ) (xs : List α)
    (hxs : xs.Pairwise (fun x y => g x ≤ g y)) :
    ((List.range b).flatMap fun d => xs.filter (fun a => decide (f a = d))).Pairwise
      (fun x y => f x < f y ∨ (f x = f y ∧ g x ≤ g y)) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.pairwise_append]
    refine ⟨ih, ?_, ?_⟩
    · exact (hxs.filter _).imp_of_mem fun {x y} hx hy hxy => by
        simp only [List.mem_filter, decide_eq_true_eq] at hx hy
        exact Or.inr ⟨hx.2.trans hy.2.symm, hxy⟩
    · intro x hx y hy
      simp only [List.mem_flatMap, List.mem_range, List.mem_filter, decide_eq_true_eq] at hx hy
      rcases hx with ⟨d, hdb, _, hfx⟩
      exact Or.inl (by omega)

private theorem length_filter_eq_count (p : α → Bool) (xs : List α) :
    (xs.filter p).length =
      Nat.count (fun k => if hk : k < xs.length then p xs[k] = true else False) xs.length := by
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton xs a ih =>
    have hlen : (xs ++ [a]).length = xs.length + 1 := by simp
    rw [List.filter_append, List.length_append]
    conv_rhs => arg 2; rw [hlen]
    rw [Nat.count_succ]
    have hcount :
        Nat.count (fun k => if hk : k < (xs ++ [a]).length then p (xs ++ [a])[k] = true else False)
          xs.length =
        Nat.count (fun k => if hk : k < xs.length then p xs[k] = true else False) xs.length := by
      refine nat_count_congr fun k hk => ?_
      have hk1 : k < (xs ++ [a]).length := by omega
      have hget : (xs ++ [a])[k]'hk1 = xs[k] := List.getElem_append_left hk
      simp [hk, hk.le, hget]
    rw [hcount, ← ih]
    have hlast_lt : xs.length < (xs ++ [a]).length := by omega
    have hlast : (xs ++ [a])[xs.length]'hlast_lt = a := by simp
    by_cases hp : p a = true
    · simp [hp, hlast]
    · simp [Bool.eq_false_iff.mpr hp, hlast]

private theorem getElem_filter_count (p : α → Bool) (xs : List α) {i : ℕ}
    (hi : i < xs.length) (hp : p xs[i] = true) :
    ∃ hc : Nat.count (fun k => if hk : k < xs.length then p xs[k] = true else False) i <
        (xs.filter p).length,
      (xs.filter p)[Nat.count (fun k => if hk : k < xs.length then p xs[k] = true else False) i]'hc
        = xs[i] := by
  induction xs using List.reverseRecOn generalizing i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | append_singleton xs a ih =>
    have hlen : (xs ++ [a]).length = xs.length + 1 := by simp
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (hlen ▸ hi)) with hlt | rfl
    · have hget : (xs ++ [a])[i]'hi = xs[i] := List.getElem_append_left hlt
      have hp' : p xs[i] = true := hget ▸ hp
      have hcount :
          Nat.count
              (fun k => if hk : k < (xs ++ [a]).length then p (xs ++ [a])[k] = true else False) i =
            Nat.count (fun k => if hk : k < xs.length then p xs[k] = true else False) i := by
        refine nat_count_congr fun k hk => ?_
        have hk' : k < xs.length := hk.trans hlt
        have hk1 : k < (xs ++ [a]).length := by omega
        have hg : (xs ++ [a])[k]'hk1 = xs[k] := List.getElem_append_left hk'
        simp [hk', hk'.le, hg]
      obtain ⟨hc, hval⟩ := ih hlt hp'
      have hc' :
          Nat.count
              (fun k => if hk : k < (xs ++ [a]).length then p (xs ++ [a])[k] = true else False) i <
            ((xs ++ [a]).filter p).length := by
        rw [hcount, List.filter_append, List.length_append]
        exact hc.trans_le (Nat.le_add_right _ _)
      refine ⟨hc', ?_⟩
      simp only [List.filter_append]
      rw [List.getElem_append_left (hcount.symm ▸ hc)]
      simpa only [hcount, hget] using hval
    · have hget : (xs ++ [a])[xs.length]'hi = a := by simp
      have hpa : p a = true := hget ▸ hp
      have hcount :
          Nat.count
              (fun k => if hk : k < (xs ++ [a]).length then p (xs ++ [a])[k] = true else False)
              xs.length =
            (xs.filter p).length := by
        rw [length_filter_eq_count]
        refine nat_count_congr fun k hk => ?_
        have hk1 : k < (xs ++ [a]).length := by omega
        have hg : (xs ++ [a])[k]'hk1 = xs[k] := List.getElem_append_left hk
        simp [hk, hk.le, hg]
      have hc' :
          Nat.count
              (fun k => if hk : k < (xs ++ [a]).length then p (xs ++ [a])[k] = true else False)
              xs.length <
            ((xs ++ [a]).filter p).length := by
        rw [hcount, List.filter_append, List.length_append, List.filter_singleton, hpa]
        simp
      refine ⟨hc', ?_⟩
      simp only [List.filter_append, List.filter_singleton, hpa]
      rw [List.getElem_append_right (by omega)]
      simp [hget]

end BucketHelpers

section CountingSortCorrectness

variable {α : Type*}

/-- Algorithm 2 (`Counting-Sort-by-Digit`) produces a permutation of its input whenever
`0 < base`. -/
theorem countingSortByDigit_perm (key : α → ℕ) (div : ℕ) {base : ℕ} (hbase : 0 < base)
    (xs : List α) :
    (countingSortByDigit key div base xs).Perm xs := by
  by_cases hlen : xs.length ≤ 1
  · rw [countingSortByDigit_of_length_le_one key div base hlen]
  · have hlt : 1 < xs.length := by omega
    rw [countingSortByDigit_of_one_lt_length key div base hlt]
    exact flatMap_filter_perm (fun a => digitOf div base (key a)) base xs
      fun a _ => digitOf_lt div hbase (key a)

/-- Algorithm 2 preserves the length of its input whenever `0 < base`. -/
theorem length_countingSortByDigit (key : α → ℕ) (div : ℕ) {base : ℕ} (hbase : 0 < base)
    (xs : List α) :
    (countingSortByDigit key div base xs).length = xs.length :=
  (countingSortByDigit_perm key div hbase xs).length_eq

/-- Algorithm 2 is stable with respect to any predicate `p` whose truth forces a fixed digit
`d₀ < base`. -/
theorem countingSortByDigit_stable_of_const (key : α → ℕ) (div base : ℕ)
    (xs : List α) (p : α → Bool) (d₀ : ℕ) (hd₀ : d₀ < base)
    (hconst : ∀ a ∈ xs, p a = true → digitOf div base (key a) = d₀) :
    (countingSortByDigit key div base xs).filter p = xs.filter p := by
  by_cases hlen : xs.length ≤ 1
  · rw [countingSortByDigit_of_length_le_one key div base hlen]
  · have hlt : 1 < xs.length := by omega
    rw [countingSortByDigit_of_one_lt_length key div base hlt]
    exact flatMap_filter_filter_of_const (fun a => digitOf div base (key a)) base xs p d₀ hd₀ hconst

/-- Algorithm 2 preserves the exact relative order of elements sharing the same key `k`. -/
theorem countingSortByDigit_stable_key (key : α → ℕ) (div : ℕ) {base : ℕ} (hbase : 0 < base)
    (xs : List α) (k : ℕ) :
    (countingSortByDigit key div base xs).filter (fun a => decide (key a = k)) =
      xs.filter (fun a => decide (key a = k)) :=
  countingSortByDigit_stable_of_const key div base xs (fun a => decide (key a = k))
    (digitOf div base k) (digitOf_lt div hbase k) fun a _ ha => by
      simp only [decide_eq_true_eq] at ha
      rw [ha]

/-- Algorithm 2 preserves the exact relative order of elements sharing the same extracted digit
`d < base`. -/
theorem countingSortByDigit_stable_digit (key : α → ℕ) (div base : ℕ)
    (xs : List α) {d : ℕ} (hd : d < base) :
    (countingSortByDigit key div base xs).filter (fun a => decide (digitOf div base (key a) = d)) =
      xs.filter (fun a => decide (digitOf div base (key a) = d)) :=
  countingSortByDigit_stable_of_const key div base xs
    (fun a => decide (digitOf div base (key a) = d)) d hd fun _ _ ha => decide_eq_true_eq.mp ha

/-- Core radix-sort inductive step: if `xs` is already sorted modulo `div`, then
`countingSortByDigit key div base xs` is sorted modulo `div * base`. -/
theorem countingSortByDigit_pairwise_mod (key : α → ℕ) {div base : ℕ} (hdiv : 0 < div)
    {xs : List α} (hxs : xs.Pairwise (fun a b => key a % div ≤ key b % div)) :
    (countingSortByDigit key div base xs).Pairwise
      (fun a b => key a % (div * base) ≤ key b % (div * base)) := by
  by_cases hlen : xs.length ≤ 1
  · rw [countingSortByDigit_of_length_le_one key div base hlen]
    cases xs with
    | nil => simp
    | cons a tail =>
      cases tail with
      | nil => simp
      | cons _ _ => simp at hlen
  · have hlt : 1 < xs.length := by omega
    rw [countingSortByDigit_of_one_lt_length key div base hlt]
    refine (flatMap_filter_pairwise (fun a => digitOf div base (key a))
      (fun a => key a % div) base xs hxs).imp fun {a b} h => ?_
    rw [mod_mul_eq_mod_add_mul_digitOf div base (key a),
      mod_mul_eq_mod_add_mul_digitOf div base (key b)]
    rcases h with hlt' | ⟨heqd, hmod⟩
    · have hma : key a % div < div := Nat.mod_lt _ hdiv
      have hmul : div * digitOf div base (key a) + div ≤ div * digitOf div base (key b) := by
        calc div * digitOf div base (key a) + div
            = div * (digitOf div base (key a) + 1) := by rw [Nat.mul_succ]
          _ ≤ div * digitOf div base (key b) := Nat.mul_le_mul_left div hlt'
      omega
    · rw [heqd]
      omega

/-- Direct equivalence between `countingSortByDigit` and the canonical prefix-sum scatter map
`Cslib.Algorithms.CountingSort.position` from `CslibFrontier.Algorithms.Sorting.Counting`: every
input element `xs[i]` lands at exact output index `position dkey xs.length i`. -/
theorem countingSortByDigit_getElem_position (key : α → ℕ) (div : ℕ) {base : ℕ} (hbase : 0 < base)
    (xs : List α) {i : ℕ} (hi : i < xs.length) :
    let dkey : ℕ → ℕ := fun k => if hk : k < xs.length then digitOf div base (key xs[k]) else 0
    let pos := Cslib.Algorithms.CountingSort.position dkey xs.length i
    ∃ hpos : pos < (countingSortByDigit key div base xs).length,
      (countingSortByDigit key div base xs)[pos]'hpos = xs[i] := by
  intro dkey pos
  have hlen_eq : (countingSortByDigit key div base xs).length = xs.length :=
    length_countingSortByDigit key div hbase xs
  have hpos_xs : pos < xs.length := Cslib.Algorithms.CountingSort.position_lt dkey hi
  have hpos_lt : pos < (countingSortByDigit key div base xs).length := hlen_eq.symm ▸ hpos_xs
  refine ⟨hpos_lt, ?_⟩
  by_cases hlen : xs.length ≤ 1
  · have hi0 : i = 0 := by omega
    have hpos0 : pos = 0 := by omega
    subst hi0
    simp only [countingSortByDigit_of_length_le_one key div base hlen, hpos0]
  · have hlt1 : 1 < xs.length := by omega
    simp only [countingSortByDigit_of_one_lt_length key div base hlt1]
    set d := digitOf div base (key xs[i])
    have hd_eq : dkey i = d := by simp [dkey, hi, d]
    have hd_lt : d < base := digitOf_lt div hbase (key xs[i])
    set pref := (List.range d).flatMap fun b =>
      xs.filter (fun a => decide (digitOf div base (key a) = b))
    set mid := xs.filter (fun a => decide (digitOf div base (key a) = d))
    set suff := ((List.range (base - d - 1)).map (d + 1 + ·)).flatMap fun b =>
      xs.filter (fun a => decide (digitOf div base (key a) = b))
    have hflat :
        ((List.range base).flatMap fun b =>
          xs.filter (fun a => decide (digitOf div base (key a) = b))) =
        pref ++ mid ++ suff := by
      rw [range_split_at hd_lt, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
    have hpref_len : pref.length = Nat.count (fun k => dkey k < d) xs.length := by
      rw [← Cslib.Algorithms.CountingSort.sum_count_eq_count_lt dkey xs.length d]
      have hlen_range (m : ℕ) :
          ((List.range m).flatMap fun b =>
            xs.filter (fun a => decide (digitOf div base (key a) = b))).length =
          ∑ b ∈ Finset.range m, Nat.count (fun k => dkey k = b) xs.length := by
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
            ihm, Finset.sum_range_succ, length_filter_eq_count]
          congr 1
          refine nat_count_congr fun k hk => ?_
          simp [dkey, hk]
      exact hlen_range d
    have hmid_mem : decide (digitOf div base (key xs[i]) = d) = true := by simp [d]
    obtain ⟨hc, hget_mid⟩ :=
      getElem_filter_count (fun a => decide (digitOf div base (key a) = d)) xs hi hmid_mem
    have hcount_eq :
        Nat.count (fun k => if hk : k < xs.length then
            decide (digitOf div base (key xs[k]) = d) = true else False) i =
        Nat.count (fun k => dkey k = d) i := by
      refine nat_count_congr fun k hk => ?_
      have hk' : k < xs.length := hk.trans hi
      simp [dkey, hk']
    have hpos_eq : pos = pref.length + Nat.count (fun k => dkey k = d) i := by
      simp only [pos, Cslib.Algorithms.CountingSort.position, hd_eq, hpref_len]
    have hlt_pm : pos < (pref ++ mid).length := by
      rw [List.length_append, hpos_eq]
      exact Nat.add_lt_add_left (hcount_eq ▸ hc) pref.length
    have hget_all : (pref ++ mid ++ suff)[pos]'(by
        have hlen_flat :
            (pref ++ mid ++ suff).length = (countingSortByDigit key div base xs).length := by
          rw [← hflat, countingSortByDigit_of_one_lt_length key div base hlt1]
        exact hlen_flat.symm ▸ hpos_lt) = xs[i] := by
      rw [List.getElem_append_left hlt_pm]
      rw [List.getElem_append_right (by omega)]
      have hsub : pos - pref.length =
          Nat.count (fun k => if hk : k < xs.length then
            decide (digitOf div base (key xs[k]) = d) = true else False) i := by
        omega
      simpa [hsub] using hget_mid
    simpa [hflat] using hget_all

end CountingSortCorrectness

section StableUniqueness

variable {α : Type*}

/-- Any two lists that are sorted by `key` and preserve the exact subsequence for every key value
`k` are identical. -/
theorem eq_of_pairwise_of_filter_eq (key : α → ℕ) {l₁ l₂ : List α}
    (hs₁ : l₁.Pairwise (fun a b => key a ≤ key b))
    (hs₂ : l₂.Pairwise (fun a b => key a ≤ key b))
    (hfilt : ∀ k, l₁.filter (fun a => decide (key a = k)) =
      l₂.filter (fun a => decide (key a = k))) :
    l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b t₂ =>
      have h := hfilt (key b)
      simp at h
  | cons a t₁ ih =>
    cases l₂ with
    | nil =>
      have h := hfilt (key a)
      simp at h
    | cons b t₂ =>
      have ha_mem_l₂ : a ∈ b :: t₂ := by
        have h := hfilt (key a)
        have hmem : a ∈ (a :: t₁).filter (fun x => decide (key x = key a)) := by simp
        rw [h] at hmem
        exact (List.mem_filter.mp hmem).1
      have hb_mem_l₁ : b ∈ a :: t₁ := by
        have h := hfilt (key b)
        have hmem : b ∈ (b :: t₂).filter (fun x => decide (key x = key b)) := by simp
        rw [← h] at hmem
        exact (List.mem_filter.mp hmem).1
      have hka_le : key a ≤ key b := by
        rcases List.mem_cons.mp hb_mem_l₁ with rfl | hb'
        · exact le_rfl
        · exact (List.pairwise_cons.mp hs₁).1 b hb'
      have hkb_le : key b ≤ key a := by
        rcases List.mem_cons.mp ha_mem_l₂ with rfl | ha'
        · exact le_rfl
        · exact (List.pairwise_cons.mp hs₂).1 a ha'
      have hkey_eq : key a = key b := le_antisymm hka_le hkb_le
      have hhead := hfilt (key a)
      simp only [List.filter_cons, decide_true, hkey_eq.symm] at hhead
      have hab : a = b := (List.cons.inj hhead).1
      have ht_eq : t₁.filter (fun x => decide (key x = key a)) =
          t₂.filter (fun x => decide (key x = key a)) := (List.cons.inj hhead).2
      subst hab
      congr 1
      refine ih (List.pairwise_cons.mp hs₁).2 (List.pairwise_cons.mp hs₂).2 fun k => ?_
      by_cases hk : key a = k
      · subst hk
        exact ht_eq
      · have h := hfilt k
        simpa [List.filter_cons, hk] using h

end StableUniqueness

section BNRSCorrectness

variable {α : Type*}

/-- Every prefix of BNRS rounds produces a permutation of `xs` when `0 < base`. -/
theorem bnrsRounds_perm (key : α → ℕ) {base : ℕ} (hbase : 0 < base) (r : ℕ) (xs : List α) :
    ⟪bnrsRounds key base r xs⟫.Perm xs := by
  induction r with
  | zero => exact List.Perm.refl xs
  | succ r ih =>
    simp only [bnrsRounds_succ, ret_bind, ret_countingSortByDigitTimeM]
    exact (countingSortByDigit_perm key (base ^ r) hbase _).trans ih

/-- Every prefix of BNRS rounds preserves the exact relative order of equal-key elements. -/
theorem bnrsRounds_stable (key : α → ℕ) {base : ℕ} (hbase : 0 < base) (r : ℕ) (xs : List α)
    (k : ℕ) :
    ⟪bnrsRounds key base r xs⟫.filter (fun a => decide (key a = k)) =
      xs.filter (fun a => decide (key a = k)) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [bnrsRounds_succ, ret_bind, ret_countingSortByDigitTimeM]
    rw [countingSortByDigit_stable_key key (base ^ r) hbase _ k, ih]

/-- After `r` BNRS rounds with `0 < base`, the output is sorted modulo `base ^ r`. -/
theorem bnrsRounds_pairwise_mod (key : α → ℕ) {base : ℕ} (hbase : 0 < base) (r : ℕ)
    (xs : List α) :
    ⟪bnrsRounds key base r xs⟫.Pairwise
      (fun a b => key a % base ^ r ≤ key b % base ^ r) := by
  induction r with
  | zero =>
    simp only [bnrsRounds_zero, ret_pure, pow_zero, Nat.mod_one]
    exact List.pairwise_iff_getElem.mpr fun _ _ _ _ _ => le_rfl
  | succ r ih =>
    simp only [bnrsRounds_succ, ret_bind, ret_countingSortByDigitTimeM, Nat.pow_succ]
    exact countingSortByDigit_pairwise_mod key (Nat.pow_pos hbase) ih

/-- Base-$n$ Radix Sort (BNRS) returns a permutation of its input. -/
theorem bnrs_perm (key : α → ℕ) (xs : List α) : (bnrs key xs).Perm xs := by
  by_cases hlen : xs.length ≤ 1
  · rw [bnrs_of_length_le_one key hlen]
  · have h2 : 2 ≤ xs.length := by omega
    have hpos : 0 < xs.length := by omega
    rw [bnrs_of_two_le_length key h2]
    exact bnrsRounds_perm key hpos _ xs

/-- Base-$n$ Radix Sort (BNRS) preserves the relative order of equal-key elements. -/
theorem bnrs_stable (key : α → ℕ) (xs : List α) (k : ℕ) :
    (bnrs key xs).filter (fun a => decide (key a = k)) =
      xs.filter (fun a => decide (key a = k)) := by
  by_cases hlen : xs.length ≤ 1
  · rw [bnrs_of_length_le_one key hlen]
  · have h2 : 2 ≤ xs.length := by omega
    have hpos : 0 < xs.length := by omega
    rw [bnrs_of_two_le_length key h2]
    exact bnrsRounds_stable key hpos _ xs k

/-- Base-$n$ Radix Sort (BNRS) produces a list sorted in non-decreasing key order. -/
theorem bnrs_sorted (key : α → ℕ) (xs : List α) :
    (bnrs key xs).Pairwise (fun a b => key a ≤ key b) := by
  by_cases hlen : xs.length ≤ 1
  · rw [bnrs_of_length_le_one key hlen]
    cases xs with
    | nil => simp
    | cons _ t =>
      cases t with
      | nil => simp
      | cons _ _ => simp at hlen
  · have h2 : 2 ≤ xs.length := by omega
    have h1 : 1 < xs.length := by omega
    have hpos : 0 < xs.length := by omega
    rw [bnrs_of_two_le_length key h2]
    have hmod := bnrsRounds_pairwise_mod key hpos (numRounds xs.length (listMax key xs)) xs
    have hperm := bnrsRounds_perm key hpos (numRounds xs.length (listMax key xs)) xs
    refine hmod.imp_of_mem fun {a b} ha hb hab => ?_
    have hlt_a : key a < xs.length ^ numRounds xs.length (listMax key xs) :=
      (le_listMax_of_mem (hperm.mem_iff.mp ha)).trans_lt (lt_pow_numRounds h1)
    have hlt_b : key b < xs.length ^ numRounds xs.length (listMax key xs) :=
      (le_listMax_of_mem (hperm.mem_iff.mp hb)).trans_lt (lt_pow_numRounds h1)
    simpa [Nat.mod_eq_of_lt hlt_a, Nat.mod_eq_of_lt hlt_b] using hab

/-- Full functional correctness and stability of Base-$n$ Radix Sort (BNRS, Section 2). -/
theorem bnrs_correct (key : α → ℕ) (xs : List α) :
    (bnrs key xs).Perm xs ∧
      (bnrs key xs).Pairwise (fun a b => key a ≤ key b) ∧
      ∀ k, (bnrs key xs).filter (fun a => decide (key a = k)) =
        xs.filter (fun a => decide (key a = k)) :=
  ⟨bnrs_perm key xs, bnrs_sorted key xs, bnrs_stable key xs⟩

/-- Specialization of BNRS correctness to natural-number lists (`key = id`). -/
theorem bnrsNat_correct (xs : List ℕ) :
    (bnrsNat xs).Perm xs ∧ (bnrsNat xs).Pairwise (· ≤ ·) :=
  ⟨bnrs_perm id xs, bnrs_sorted id xs⟩

end BNRSCorrectness

section SLPRCorrectness

variable {α : Type*}

/-- Loop invariant for Stage 2 of Algorithm 1 (`SLPR-Sort`): `sorted ++ active` is a key-stable
permutation of `orig`, `sorted` is fully sorted, every element of `sorted` has key strictly less
than every element of `active`, and `active` is sorted modulo `base ^ (r - 1)`. -/
private structure SlprInv (key : α → ℕ) (base r : ℕ) (orig sorted active : List α) : Prop where
  perm : (sorted ++ active).Perm orig
  sorted_pw : sorted.Pairwise (fun a b => key a ≤ key b)
  sep : ∀ a ∈ sorted, ∀ b ∈ active, key a < key b
  active_mod : active.Pairwise (fun a b => key a % base ^ (r - 1) ≤ key b % base ^ (r - 1))
  stable : ∀ k, (sorted ++ active).filter (fun a => decide (key a = k)) =
    orig.filter (fun a => decide (key a = k))

private theorem partition_filter_eq (p : α → Bool) (xs : List α) :
    xs.partition p = (xs.filter p, xs.filter (fun a => !p a)) := by
  simp [Function.comp_def]

private theorem slprInv_stage1 (key : α → ℕ) {xs : List α} (hbase : 0 < xs.length) :
    SlprInv key xs.length 2 xs [] (countingSortByDigit key 1 xs.length xs) := by
  refine ⟨by simpa using countingSortByDigit_perm key 1 hbase xs, by simp,
    fun _ ha _ _ => absurd ha List.not_mem_nil, ?_, fun k => by
      simpa using countingSortByDigit_stable_key key 1 hbase xs k⟩
  have h0 : xs.Pairwise (fun a b => key a % 1 ≤ key b % 1) := by
    simp only [Nat.mod_one]
    exact List.pairwise_iff_getElem.mpr fun _ _ _ _ _ => le_rfl
  simpa using countingSortByDigit_pairwise_mod key (div := 1) (base := xs.length) Nat.one_pos h0

private theorem slprLoop_invariant (key : α → ℕ) {base : ℕ} (hbase : 0 < base) (orig : List α) :
    ∀ (count r : ℕ) (_hr : 2 ≤ r) (sorted active : List α),
      SlprInv key base r orig sorted active →
      let res := ⟪slprLoop key base r count sorted active⟫
      SlprInv key base (r + count) orig res.1 res.2 ∧
        (res.2 = [] → res.1.Perm orig ∧ res.1.Pairwise (fun a b => key a ≤ key b) ∧
          ∀ k, res.1.filter (fun a => decide (key a = k)) =
            orig.filter (fun a => decide (key a = k))) := by
  intro count
  induction count with
  | zero =>
    intro r _ sorted active hinv
    simp only [slprLoop_zero, ret_pure, Nat.add_zero]
    refine ⟨hinv, fun hempty => ?_⟩
    subst hempty
    refine ⟨by simpa using hinv.perm, hinv.sorted_pw, fun k => by simpa using hinv.stable k⟩
  | succ count ih =>
    intro r hr sorted active hinv
    set div := base ^ (r - 1)
    set p : α → Bool := fun a => decide (key a / div = 0)
    have hdiv_pos : 0 < div := Nat.pow_pos hbase
    set newlySorted := active.filter p
    set stillActive := active.filter (fun a => !p a)
    set sortedActive := countingSortByDigit key div base stillActive
    set sorted' := sorted ++ newlySorted
    have hpart_lt : ∀ a, p a = true ↔ key a < div := by
      intro a
      simp only [p, decide_eq_true_eq]
      exact Nat.div_eq_zero_iff_lt hdiv_pos
    have hpart_ge : ∀ a, (!p a) = true ↔ div ≤ key a := by
      intro a
      simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hpart_lt, Nat.not_lt]
    have hperm_act : (newlySorted ++ stillActive).Perm active :=
      List.filter_append_perm p active
    have hperm_sact : sortedActive.Perm stillActive :=
      countingSortByDigit_perm key div hbase stillActive
    have hperm' : (sorted' ++ sortedActive).Perm orig := by
      have h1 : (sorted' ++ sortedActive).Perm (sorted ++ (newlySorted ++ stillActive)) := by
        simpa [sorted', List.append_assoc] using hperm_sact.append_left (sorted ++ newlySorted)
      exact h1.trans ((hperm_act.append_left sorted).trans hinv.perm)
    have hnewly_pw : newlySorted.Pairwise (fun a b => key a ≤ key b) := by
      refine (hinv.active_mod.filter p).imp_of_mem fun {a b} ha hb hab => ?_
      have ha_lt : key a < div := (hpart_lt a).mp (List.mem_filter.mp ha).2
      have hb_lt : key b < div := (hpart_lt b).mp (List.mem_filter.mp hb).2
      simpa [div, Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] using hab
    have hsorted'_pw : sorted'.Pairwise (fun a b => key a ≤ key b) := by
      rw [List.pairwise_append]
      refine ⟨hinv.sorted_pw, hnewly_pw, fun a ha b hb => ?_⟩
      exact (hinv.sep a ha b (List.mem_filter.mp hb).1).le
    have hsep' : ∀ a ∈ sorted', ∀ b ∈ sortedActive, key a < key b := by
      intro a ha b hb
      have hb_still : b ∈ stillActive := hperm_sact.mem_iff.mp hb
      rcases List.mem_append.mp ha with ha_s | ha_n
      · exact hinv.sep a ha_s b (List.mem_filter.mp hb_still).1
      · have ha_lt : key a < div := (hpart_lt a).mp (List.mem_filter.mp ha_n).2
        have hb_ge : div ≤ key b := (hpart_ge b).mp (List.mem_filter.mp hb_still).2
        exact lt_of_lt_of_le ha_lt hb_ge
    have hact_mod' : sortedActive.Pairwise
        (fun a b => key a % base ^ (r + 1 - 1) ≤ key b % base ^ (r + 1 - 1)) := by
      have hpow : base ^ (r + 1 - 1) = div * base := by
        have hsub : r + 1 - 1 = (r - 1) + 1 := by omega
        rw [hsub, Nat.pow_succ]
      rw [hpow]
      exact countingSortByDigit_pairwise_mod key hdiv_pos (hinv.active_mod.filter _)
    have hstable' : ∀ k, (sorted' ++ sortedActive).filter (fun a => decide (key a = k)) =
        orig.filter (fun a => decide (key a = k)) := by
      intro k
      rw [List.filter_append, List.filter_append,
        countingSortByDigit_stable_key key div hbase stillActive k]
      have hact_filt :
          newlySorted.filter (fun a => decide (key a = k)) ++
            stillActive.filter (fun a => decide (key a = k)) =
          active.filter (fun a => decide (key a = k)) := by
        by_cases hk : k < div
        · have h1 : newlySorted.filter (fun a => decide (key a = k)) =
              active.filter (fun a => decide (key a = k)) := by
            rw [List.filter_filter]
            refine List.filter_congr fun a _ => ?_
            by_cases hka : key a = k
            · have hp' : p a = true := (hpart_lt a).mpr (hka ▸ hk)
              simp [hka, hp']
            · simp [hka]
          have h2 : stillActive.filter (fun a => decide (key a = k)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro a ha hka
            have hge : div ≤ key a := (hpart_ge a).mp (List.mem_filter.mp ha).2
            have heq : key a = k := decide_eq_true_eq.mp hka
            omega
          rw [h1, h2, List.append_nil]
        · have h1 : newlySorted.filter (fun a => decide (key a = k)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro a ha hka
            have hlt : key a < div := (hpart_lt a).mp (List.mem_filter.mp ha).2
            have heq : key a = k := decide_eq_true_eq.mp hka
            omega
          have h2 : stillActive.filter (fun a => decide (key a = k)) =
              active.filter (fun a => decide (key a = k)) := by
            rw [List.filter_filter]
            refine List.filter_congr fun a _ => ?_
            by_cases hka : key a = k
            · have hp' : (!p a) = true := (hpart_ge a).mpr (by omega)
              simp [hka, hp']
            · simp [hka]
          rw [h1, h2, List.nil_append]
      rw [List.append_assoc, hact_filt, ← List.filter_append]
      exact hinv.stable k
    have hstep_inv : SlprInv key base (r + 1) orig sorted' sortedActive :=
      ⟨hperm', hsorted'_pw, hsep', hact_mod', hstable'⟩
    have hret_if :
        ⟪slprLoop key base r (count + 1) sorted active⟫ =
          (if sortedActive.isEmpty = true then pure (sorted', [])
           else slprLoop key base (r + 1) count sorted' sortedActive).ret := by
      simp only [slprLoop_succ, ret_bind, ret_stablePartitionTimeM, ret_countingSortByDigitTimeM,
        partition_filter_eq, sorted', sortedActive, newlySorted, stillActive, p, div]
      rfl
    by_cases hempty : sortedActive.isEmpty = true
    · rw [hret_if]
      simp only [hempty, ite_true, ret_pure]
      have hsa_nil : sortedActive = [] := List.isEmpty_iff.mp hempty
      have hinv_nil : SlprInv key base (r + (count + 1)) orig sorted' [] :=
        ⟨by simpa [hsa_nil] using hperm', hsorted'_pw,
          fun _ _ _ hb => absurd hb List.not_mem_nil, by simp,
          fun k => by simpa [hsa_nil] using hstable' k⟩
      refine ⟨hinv_nil, fun _ => ?_⟩
      exact ⟨by simpa [hsa_nil] using hperm', hsorted'_pw,
        fun k => by simpa [hsa_nil] using hstable' k⟩
    · rw [hret_if]
      simp only [hempty, Bool.false_eq_true, ite_false]
      have hadd : r + 1 + count = r + (count + 1) := by omega
      simpa only [hadd] using ih (r + 1) (by omega) sorted' sortedActive hstep_inv

/-- Algorithm 1 (`SLPR-Sort`) produces a permutation of its input. -/
theorem slprSort_perm (key : α → ℕ) (xs : List α) : (slprSort key xs).Perm xs := by
  by_cases hlen : xs.length ≤ 1
  · rw [slprSort_of_length_le_one key hlen]
  · have h2 : 2 ≤ xs.length := by omega
    have hbase : 0 < xs.length := by omega
    by_cases hR : numRounds xs.length (listMax key xs) ≤ 1
    · rw [slprSort_of_rounds_le_one key h2 hR]
      exact countingSortByDigit_perm key 1 hbase xs
    · have hR2 : 2 ≤ numRounds xs.length (listMax key xs) := by omega
      have hloop := slprLoop_invariant key hbase xs (numRounds xs.length (listMax key xs) - 2) 2
        le_rfl [] (countingSortByDigit key 1 xs.length xs) (slprInv_stage1 key hbase)
      rw [slprSort_of_two_le_rounds key h2 hR2]
      split_ifs with he
      · exact (hloop.2 (List.isEmpty_iff.mp he)).1
      · exact ((countingSortByDigit_perm key _ hbase _).append_left _).trans hloop.1.perm

/-- Algorithm 1 (`SLPR-Sort`) preserves the exact relative order of equal-key elements. -/
theorem slprSort_stable (key : α → ℕ) (xs : List α) (k : ℕ) :
    (slprSort key xs).filter (fun a => decide (key a = k)) =
      xs.filter (fun a => decide (key a = k)) := by
  by_cases hlen : xs.length ≤ 1
  · rw [slprSort_of_length_le_one key hlen]
  · have h2 : 2 ≤ xs.length := by omega
    have hbase : 0 < xs.length := by omega
    by_cases hR : numRounds xs.length (listMax key xs) ≤ 1
    · rw [slprSort_of_rounds_le_one key h2 hR]
      exact countingSortByDigit_stable_key key 1 hbase xs k
    · have hR2 : 2 ≤ numRounds xs.length (listMax key xs) := by omega
      have hloop := slprLoop_invariant key hbase xs (numRounds xs.length (listMax key xs) - 2) 2
        le_rfl [] (countingSortByDigit key 1 xs.length xs) (slprInv_stage1 key hbase)
      rw [slprSort_of_two_le_rounds key h2 hR2]
      split_ifs with he
      · exact (hloop.2 (List.isEmpty_iff.mp he)).2.2 k
      · rw [List.filter_append, countingSortByDigit_stable_key key _ hbase _ k,
          ← List.filter_append]
        exact hloop.1.stable k

/-- Algorithm 1 (`SLPR-Sort`) outputs a list sorted in non-decreasing key order. -/
theorem slprSort_sorted (key : α → ℕ) (xs : List α) :
    (slprSort key xs).Pairwise (fun a b => key a ≤ key b) := by
  by_cases hlen : xs.length ≤ 1
  · rw [slprSort_of_length_le_one key hlen]
    cases xs with
    | nil => simp
    | cons _ t =>
      cases t with
      | nil => simp
      | cons _ _ => simp at hlen
  · have h2 : 2 ≤ xs.length := by omega
    have h1 : 1 < xs.length := by omega
    have hbase : 0 < xs.length := by omega
    by_cases hR : numRounds xs.length (listMax key xs) ≤ 1
    · rw [slprSort_of_rounds_le_one key h2 hR]
      have h0 : xs.Pairwise (fun a b => key a % 1 ≤ key b % 1) := by
        simp only [Nat.mod_one]
        exact List.pairwise_iff_getElem.mpr fun _ _ _ _ _ => le_rfl
      have hmod := countingSortByDigit_pairwise_mod key (div := 1) (base := xs.length)
        Nat.one_pos h0
      have hperm := countingSortByDigit_perm key 1 hbase xs
      have hR1 : numRounds xs.length (listMax key xs) = 1 :=
        le_antisymm hR (one_le_numRounds xs.length (listMax key xs))
      refine hmod.imp_of_mem fun {a b} ha hb hab => ?_
      have hlt_a : key a < xs.length := by
        have := (le_listMax_of_mem (key := key) (hperm.mem_iff.mp ha)).trans_lt
          (lt_pow_numRounds h1)
        simpa [hR1] using this
      have hlt_b : key b < xs.length := by
        have := (le_listMax_of_mem (key := key) (hperm.mem_iff.mp hb)).trans_lt
          (lt_pow_numRounds h1)
        simpa [hR1] using this
      simpa [Nat.mod_eq_of_lt hlt_a, Nat.mod_eq_of_lt hlt_b] using hab
    · have hR2 : 2 ≤ numRounds xs.length (listMax key xs) := by omega
      set R := numRounds xs.length (listMax key xs)
      have hloop := slprLoop_invariant key hbase xs (R - 2) 2 le_rfl []
        (countingSortByDigit key 1 xs.length xs) (slprInv_stage1 key hbase)
      set res := ⟪slprLoop key xs.length 2 (R - 2) [] (countingSortByDigit key 1 xs.length xs)⟫
      rw [slprSort_of_two_le_rounds key h2 hR2]
      split_ifs with he
      · exact (hloop.2 (List.isEmpty_iff.mp he)).2.1
      · rw [List.pairwise_append]
        have hsub : 2 + (R - 2) - 1 = R - 1 := by omega
        have hact_mod : res.2.Pairwise
            (fun a b => key a % xs.length ^ (R - 1) ≤ key b % xs.length ^ (R - 1)) := by
          simpa only [hsub] using hloop.1.active_mod
        have hfinal_mod :=
          countingSortByDigit_pairwise_mod key (base := xs.length) (Nat.pow_pos hbase) hact_mod
        have hfinal_perm := countingSortByDigit_perm key (xs.length ^ (R - 1)) hbase res.2
        have hpow_eq : xs.length ^ (R - 1) * xs.length = xs.length ^ R := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        refine ⟨hloop.1.sorted_pw, ?_, ?_⟩
        · refine hfinal_mod.imp_of_mem fun {a b} ha hb hab => ?_
          have ha_xs : a ∈ xs :=
            hloop.1.perm.mem_iff.mp (List.mem_append_right _ (hfinal_perm.mem_iff.mp ha))
          have hb_xs : b ∈ xs :=
            hloop.1.perm.mem_iff.mp (List.mem_append_right _ (hfinal_perm.mem_iff.mp hb))
          have hlt_a : key a < xs.length ^ R :=
            (le_listMax_of_mem ha_xs).trans_lt (lt_pow_numRounds h1)
          have hlt_b : key b < xs.length ^ R :=
            (le_listMax_of_mem hb_xs).trans_lt (lt_pow_numRounds h1)
          rw [hpow_eq, Nat.mod_eq_of_lt hlt_a, Nat.mod_eq_of_lt hlt_b] at hab
          exact hab
        · intro a ha b hb
          exact (hloop.1.sep a ha b (hfinal_perm.mem_iff.mp hb)).le

/-- Full functional correctness and stability of Algorithm 1 (`SLPR-Sort`, Section 4). -/
theorem slprSort_correct (key : α → ℕ) (xs : List α) :
    (slprSort key xs).Perm xs ∧
      (slprSort key xs).Pairwise (fun a b => key a ≤ key b) ∧
      ∀ k, (slprSort key xs).filter (fun a => decide (key a = k)) =
        xs.filter (fun a => decide (key a = k)) :=
  ⟨slprSort_perm key xs, slprSort_sorted key xs, slprSort_stable key xs⟩

/-- Extensional equivalence of SLPR and BNRS: for every keyed input list, Algorithm 1 (`SLPR-Sort`)
returns the exact same list as Base-$n$ Radix Sort (`BNRS`), including payload order on ties. -/
theorem slprSort_eq_bnrs (key : α → ℕ) (xs : List α) :
    slprSort key xs = bnrs key xs :=
  eq_of_pairwise_of_filter_eq key (slprSort_sorted key xs) (bnrs_sorted key xs) fun k =>
    (slprSort_stable key xs k).trans (bnrs_stable key xs k).symm

/-- Specialization of SLPR correctness to natural-number lists (`key = id`). -/
theorem slprSortNat_correct (xs : List ℕ) :
    (slprSortNat xs).Perm xs ∧ (slprSortNat xs).Pairwise (· ≤ ·) :=
  ⟨slprSort_perm id xs, slprSort_sorted id xs⟩

end SLPRCorrectness

section Demonstrations

/-- Non-degenerate stability witness on keyed `(key, payload)` records with colliding keys and
multi-round base-`n` radix passes (`n = 5`, `R = 4`). -/
theorem slprSort_stability_witness :
    slprSort Prod.fst [(4, 10), (1, 20), (620, 30), (4, 40), (1, 50)] =
      [(1, 20), (1, 50), (4, 10), (4, 40), (620, 30)] := by
  decide

/-- Section 4.1 SLPR Demonstration (`main.tex:341-447`): exact round-by-round states and final
sorted output for `A = [4, 1, 620, 124, 3]` (`n = 5`, `k = 620`, `R = 4`). -/
theorem demonstration_slpr_section4 :
    numRounds 5 (listMax id [4, 1, 620, 124, 3]) = 4 ∧
      countingSortByDigit id 1 5 [4, 1, 620, 124, 3] = [620, 1, 3, 4, 124] ∧
      ([620, 1, 3, 4, 124].partition fun x => decide (x / 5 = 0)) = ([1, 3, 4], [620, 124]) ∧
      countingSortByDigit id 5 5 [620, 124] = [620, 124] ∧
      ([620, 124].partition fun x => decide (x / 25 = 0)) = ([], [620, 124]) ∧
      countingSortByDigit id 25 5 [620, 124] = [620, 124] ∧
      countingSortByDigit id 125 5 [620, 124] = [124, 620] ∧
      slprSortNat [4, 1, 620, 124, 3] = [1, 3, 4, 124, 620] := by
  decide

/-- Appendix BNRS Demonstration (`main.tex:130-194, 961-962`): exact round-by-round states and final
sorted output for `A = [24, 125, 620, 124, 5]` (`n = 5`, `k = 620`, `R = 4`). -/
theorem demonstration_bnrs_appendix :
    numRounds 5 (listMax id [24, 125, 620, 124, 5]) = 4 ∧
      ⟪bnrsRounds id 5 1 [24, 125, 620, 124, 5]⟫ = [125, 620, 5, 24, 124] ∧
      ⟪bnrsRounds id 5 2 [24, 125, 620, 124, 5]⟫ = [125, 5, 620, 24, 124] ∧
      ⟪bnrsRounds id 5 3 [24, 125, 620, 124, 5]⟫ = [125, 5, 24, 620, 124] ∧
      ⟪bnrsRounds id 5 4 [24, 125, 620, 124, 5]⟫ = [5, 24, 124, 125, 620] ∧
      bnrsNat [24, 125, 620, 124, 5] = [5, 24, 124, 125, 620] := by
  decide

/-- Appendix SLPR Demonstration (`main.tex:449-563, 963-964`): exact round-by-round states and final
sorted output for `A = [24, 125, 620, 124, 5]` (`n = 5`, `k = 620`, `R = 4`). -/
theorem demonstration_slpr_appendix :
    countingSortByDigit id 1 5 [24, 125, 620, 124, 5] = [125, 620, 5, 24, 124] ∧
      ([125, 620, 5, 24, 124].partition fun x => decide (x / 5 = 0)) =
        ([], [125, 620, 5, 24, 124]) ∧
      countingSortByDigit id 5 5 [125, 620, 5, 24, 124] = [125, 5, 620, 24, 124] ∧
      ([125, 5, 620, 24, 124].partition fun x => decide (x / 25 = 0)) =
        ([5, 24], [125, 620, 124]) ∧
      countingSortByDigit id 25 5 [125, 620, 124] = [125, 620, 124] ∧
      countingSortByDigit id 125 5 [125, 620, 124] = [124, 125, 620] ∧
      slprSortNat [24, 125, 620, 124, 5] = [5, 24, 124, 125, 620] := by
  decide

end Demonstrations

end Papers.arxiv_2509_19021
