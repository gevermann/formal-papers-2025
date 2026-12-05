module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroto Fujimaru, Takuya Mieno, Shunsuke
   Inenaga, "On the number of MUSs crossing a position", arXiv:2508.16092,
   https://arxiv.org/abs/2508.16092. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.PeriodicityLemma
public import Mathlib.Data.Set.Card

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Infix

/-!
# Preliminaries for Minimal Unique Substrings Crossing a Position

This module formalizes Section 2 (Preliminaries) of Fujimaru, Mieno, and Inenaga,
*On the number of MUSs crossing a position* (`arXiv:2508.16092`).

Strings over an arbitrary alphabet `α : Type*` are represented as `List α` with 0-based indexing:
the half-open slice `slice T l r = (T.drop l).take (r - l)` corresponds to the paper's 1-based
closed interval `T[l+1..r]`.

## Main definitions

* `Papers.arxiv_2508_16092.slice`: half-open substring `T[l, r)` of a list `T`.
* `Papers.arxiv_2508_16092.occPositions`: set of 0-based starting positions of `w` in `T`.
* `Papers.arxiv_2508_16092.occ`: number of occurrences of `w` in `T` (`occ T [] = T.length + 1`).
* `Papers.arxiv_2508_16092.IsUnique`, `IsRepeat`, `IsMUS`: unique substrings, repeats, and
  minimal unique substrings (MUSs).
* `Papers.arxiv_2508_16092.musSet`, `musCrossing`, `maxMusCrossing`: the sets `MUS(T)`,
  `MUS(T, i)`, and the maximum number of MUSs crossing a position in a length-`n` string.
* `Papers.arxiv_2508_16092.intervalsOverlap`: predicate that two equal-length intervals overlap.

## Main results

* `Papers.arxiv_2508_16092.fact_three_overlap` (`fact:threeoverlap`, `main.tex:170-174`):
  three overlapping occurrences of a string `S` at positions `i < j < k < i + S.length` induce
  period `Nat.gcd (j - i) (k - j)` on `slice T i (k + S.length)` and `S`, and force
  `T[j - 1] = T[k - 1]`.
* `Papers.arxiv_2508_16092.isMUS_iff_proper_infix_repeat`: equivalence between the endpoint
  repeat definition of MUS and all proper substrings occurring at least twice.
* `Papers.arxiv_2508_16092.mus_no_nesting`: distinct MUSs do not nest.
-/

public section

namespace Papers.arxiv_2508_16092

universe u

variable {α : Type u}

/-! ### Slices of strings -/

/-- Half-open substring `T[l, r)` of `T`, corresponding to the 1-based closed substring
`T[l+1..r]` in the source paper (and `[]` when `r ≤ l`). -/
def slice (T : List α) (l r : ℕ) : List α :=
  (T.drop l).take (r - l)

/-- Length of `slice T l r` when `r ≤ T.length`. -/
@[simp]
theorem length_slice {T : List α} {l r : ℕ} (hr : r ≤ T.length) :
    (slice T l r).length = r - l := by
  simp only [slice, List.length_take, List.length_drop]
  omega

/-- Length of `slice T l r` in general. -/
theorem length_slice_le (T : List α) (l r : ℕ) :
    (slice T l r).length ≤ r - l := by
  simp only [slice, List.length_take]
  exact Nat.min_le_left _ _

/-- `slice T l r` is empty whenever `r ≤ l`. -/
@[simp]
theorem slice_eq_nil_of_le {T : List α} {l r : ℕ} (h : r ≤ l) :
    slice T l r = [] := by
  simp only [slice, Nat.sub_eq_zero_of_le h, List.take_zero]

/-- Element access (`getElem?`) into `slice T l r`. -/
theorem getElem?_slice {T : List α} {l r t : ℕ} (ht : t < r - l) :
    (slice T l r)[t]? = T[l + t]? := by
  simp only [slice, List.getElem?_take_of_lt ht, List.getElem?_drop]

/-- Element access (`getElem`) into `slice T l r`. -/
theorem getElem_slice {T : List α} {l r t : ℕ} (ht : t < (slice T l r).length) :
    (slice T l r)[t] = T[l + t]'(by
      have h1 : t < r - l := by
        simp only [slice, List.length_take, List.length_drop] at ht; omega
      have h2 : t < T.length - l := by
        simp only [slice, List.length_take, List.length_drop] at ht; omega
      omega) := by
  have h1 : t < r - l := by
    simp only [slice, List.length_take, List.length_drop] at ht; omega
  have h2 : l + t < T.length := by
    simp only [slice, List.length_take, List.length_drop] at ht; omega
  have hq := getElem?_slice (T := T) (l := l) (r := r) h1
  rw [List.getElem?_eq_getElem ht, List.getElem?_eq_getElem h2] at hq
  exact Option.some.inj hq

/-- Two slices of `T` with valid endpoints are equal iff they agree pointwise. -/
theorem slice_eq_iff {T : List α} {l₁ r₁ l₂ r₂ : ℕ}
    (hr₁ : r₁ ≤ T.length) (hr₂ : r₂ ≤ T.length) :
    slice T l₁ r₁ = slice T l₂ r₂ ↔
      r₁ - l₁ = r₂ - l₂ ∧ ∀ t < r₁ - l₁, T[l₁ + t]? = T[l₂ + t]? := by
  rw [List.ext_getElem?_iff]
  constructor
  · intro h
    have hlen : (slice T l₁ r₁).length = (slice T l₂ r₂).length :=
      congrArg List.length (List.ext_getElem?_iff.mpr h)
    rw [length_slice hr₁, length_slice hr₂] at hlen
    refine ⟨hlen, fun t ht ↦ ?_⟩
    have ht' := h t
    rw [getElem?_slice ht, getElem?_slice (hlen ▸ ht)] at ht'
    exact ht'
  · rintro ⟨hlen, hpt⟩ t
    by_cases ht : t < r₁ - l₁
    · rw [getElem?_slice ht, getElem?_slice (hlen ▸ ht)]
      exact hpt t ht
    · have ht₁ : (slice T l₁ r₁).length ≤ t := by rw [length_slice hr₁]; omega
      have ht₂ : (slice T l₂ r₂).length ≤ t := by rw [length_slice hr₂]; omega
      rw [List.getElem?_eq_none ht₁, List.getElem?_eq_none ht₂]

/-- Splitting a slice at an intermediate index `m`. -/
theorem slice_append_slice {T : List α} {l m r : ℕ} (hlm : l ≤ m) (hmr : m ≤ r) :
    slice T l m ++ slice T m r = slice T l r := by
  apply List.ext_getElem?_iff.mpr
  intro t
  by_cases hlm_len : m ≤ T.length
  · by_cases ht : t < m - l
    · rw [List.getElem?_append_left (by rw [length_slice hlm_len]; exact ht)]
      rw [getElem?_slice ht, getElem?_slice (by omega)]
    · rw [List.getElem?_append_right (by rw [length_slice hlm_len]; omega)]
      rw [length_slice hlm_len]
      by_cases ht2 : t < r - l
      · rw [getElem?_slice (by omega), getElem?_slice ht2]
        congr 1; omega
      · have hnone1 : (slice T m r).length ≤ t - (m - l) := by
          have := length_slice_le T m r; omega
        have hnone2 : (slice T l r).length ≤ t := by
          have := length_slice_le T l r; omega
        rw [List.getElem?_eq_none hnone1, List.getElem?_eq_none hnone2]
  · have hdrop : T.drop m = [] := List.drop_eq_nil_of_le (by omega)
    have hsr : slice T m r = [] := by simp only [slice, hdrop, List.take_nil]
    rw [hsr, List.append_nil]
    have h1 : (T.drop l).length ≤ m - l := by simp only [List.length_drop]; omega
    have h2 : (T.drop l).length ≤ r - l := by simp only [List.length_drop]; omega
    simp only [slice, List.take_of_length_le h1, List.take_of_length_le h2]

/-- A slice of `T` is a contiguous substring (infix) of `T`. -/
theorem slice_isInfix (T : List α) (l r : ℕ) : slice T l r <:+: T :=
  ((List.take_prefix (r - l) (T.drop l)).isInfix).trans (List.drop_suffix l T).isInfix

/-- Taking a subslice of a slice composes the offsets. -/
theorem slice_slice {T : List α} {l r a b : ℕ} (hb : b ≤ r - l) :
    slice (slice T l r) a b = slice T (l + a) (l + b) := by
  apply List.ext_getElem?_iff.mpr
  intro t
  by_cases ht : t < b - a
  · rw [getElem?_slice ht, getElem?_slice (by omega), getElem?_slice (by omega)]
    congr 1; omega
  · have h1 : (slice (slice T l r) a b).length ≤ t := by
      have := length_slice_le (slice T l r) a b; omega
    have h2 : (slice T (l + a) (l + b)).length ≤ t := by
      have := length_slice_le T (l + a) (l + b); omega
    rw [List.getElem?_eq_none h1, List.getElem?_eq_none h2]

/-- `dropLast` of a nonempty slice drops its final character. -/
theorem dropLast_slice {T : List α} {l r : ℕ} (hlr : l < r) (hr : r ≤ T.length) :
    (slice T l r).dropLast = slice T l (r - 1) := by
  apply List.ext_getElem?_iff.mpr
  intro t
  rw [List.getElem?_dropLast]
  by_cases ht : t < r - 1 - l
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by rw [length_slice hr]; omega))]
    rw [getElem?_slice (by omega), getElem?_slice ht]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [length_slice hr]; omega))]
    symm
    exact List.getElem?_eq_none (by rw [length_slice (by omega)]; omega)

/-- `tail` of a nonempty slice drops its initial character. -/
theorem tail_slice {T : List α} {l r : ℕ} (hlr : l < r) (hr : r ≤ T.length) :
    (slice T l r).tail = slice T (l + 1) r := by
  apply List.ext_getElem?_iff.mpr
  intro t
  rw [List.getElem?_tail]
  by_cases ht : t < r - (l + 1)
  · rw [getElem?_slice (by omega), getElem?_slice ht]
    congr 1; omega
  · have h1 : (slice T l r).length ≤ t + 1 := by rw [length_slice hr]; omega
    have h2 : (slice T (l + 1) r).length ≤ t := by rw [length_slice hr]; omega
    rw [List.getElem?_eq_none h1, List.getElem?_eq_none h2]

/-- A nonempty slice equals its first character consed onto the shifted slice. -/
theorem slice_eq_cons {T : List α} {l r : ℕ} (hlr : l < r) (hr : r ≤ T.length) :
    slice T l r = T[l]'(by omega) :: slice T (l + 1) r := by
  apply List.ext_getElem?_iff.mpr
  intro t
  cases t with
  | zero =>
    rw [getElem?_slice (by omega), List.getElem?_cons_zero, Nat.add_zero]
    exact List.getElem?_eq_getElem (by omega)
  | succ t =>
    rw [List.getElem?_cons_succ]
    by_cases ht : t < r - (l + 1)
    · rw [getElem?_slice (by omega), getElem?_slice ht]
      congr 1; omega
    · have h1 : (slice T l r).length ≤ t + 1 := by rw [length_slice hr]; omega
      have h2 : (slice T (l + 1) r).length ≤ t := by rw [length_slice hr]; omega
      rw [List.getElem?_eq_none h1, List.getElem?_eq_none h2]

/-! ### Occurrences and occurrence counts -/

/-- The set of 0-based starting positions `k` where `w` occurs in `T`.
For `w = []`, this is `{0, 1, ..., T.length}`, giving `occ T [] = T.length + 1`. -/
def occPositions (T w : List α) : Set ℕ :=
  {k : ℕ | k + w.length ≤ T.length ∧ w <+: T.drop k}

/-- Characterization of membership in `occPositions T w`. -/
theorem mem_occPositions_iff {T w : List α} {k : ℕ} :
    k ∈ occPositions T w ↔ k + w.length ≤ T.length ∧ w <+: T.drop k :=
  Iff.rfl

/-- Every occurrence position `k` of `w` in `T` satisfies `k + w.length ≤ T.length`. -/
theorem mem_occPositions_le_length {T w : List α} {k : ℕ} (hk : k ∈ occPositions T w) :
    k + w.length ≤ T.length :=
  hk.1

/-- Every occurrence position `k` of `w` in `T` satisfies `w <+: T.drop k`. -/
theorem mem_occPositions_prefix {T w : List α} {k : ℕ} (hk : k ∈ occPositions T w) :
    w <+: T.drop k :=
  hk.2

/-- Characterization of `occPositions` via `slice`. -/
theorem mem_occPositions_iff_slice {T w : List α} {k : ℕ} :
    k ∈ occPositions T w ↔ k + w.length ≤ T.length ∧ slice T k (k + w.length) = w := by
  simp only [occPositions, Set.mem_ofPred_eq, slice, Nat.add_sub_cancel_left]
  constructor
  · rintro ⟨hk, hpref⟩
    refine ⟨hk, ?_⟩
    obtain ⟨suf, hsuf⟩ := hpref
    rw [← hsuf, List.take_left]
  · rintro ⟨hk, htake⟩
    refine ⟨hk, ?_⟩
    rw [← htake]
    exact List.take_prefix w.length (T.drop k)

/-- Characterization of `occPositions` via pointwise `getElem?` equality. -/
theorem mem_occPositions_iff_getElem? {T w : List α} {k : ℕ} :
    k ∈ occPositions T w ↔
      k + w.length ≤ T.length ∧ ∀ t < w.length, T[k + t]? = w[t]? := by
  rw [mem_occPositions_iff_slice]
  constructor
  · rintro ⟨hk, hslice⟩
    refine ⟨hk, fun t ht ↦ ?_⟩
    have := congrArg (fun l ↦ l[t]?) hslice
    rwa [getElem?_slice (by omega)] at this
  · rintro ⟨hk, hpt⟩
    refine ⟨hk, List.ext_getElem?_iff.mpr fun t ↦ ?_⟩
    by_cases ht : t < w.length
    · rw [getElem?_slice (by omega)]
      exact hpt t ht
    · have h1 : (slice T k (k + w.length)).length ≤ t := by
        rw [length_slice hk]; omega
      rw [List.getElem?_eq_none h1, List.getElem?_eq_none (by omega)]

/-- Characterization of `occPositions` via `T = pre ++ w ++ suf`. -/
theorem mem_occPositions_iff_append {T w : List α} {k : ℕ} :
    k ∈ occPositions T w ↔ ∃ pre suf : List α, T = pre ++ w ++ suf ∧ pre.length = k := by
  rw [mem_occPositions_iff]
  constructor
  · rintro ⟨hk, suf, hsuf⟩
    refine ⟨T.take k, suf, ?_, by simp only [List.length_take]; omega⟩
    rw [List.append_assoc, hsuf, List.take_append_drop]
  · rintro ⟨pre, suf, rfl, rfl⟩
    refine ⟨by simp only [List.length_append]; omega, suf, ?_⟩
    rw [List.append_assoc, List.drop_left]

/-- Every slice of `T` with valid endpoints occurs at its starting index. -/
theorem mem_occPositions_slice {T : List α} {l r : ℕ} (hlr : l ≤ r) (hr : r ≤ T.length) :
    l ∈ occPositions T (slice T l r) := by
  rw [mem_occPositions_iff_slice, length_slice hr]
  exact ⟨by omega, by congr 1; omega⟩

/-- The set of occurrence positions of `w` in `T` is bounded above by `T.length`, hence finite. -/
theorem finite_occPositions (T w : List α) : (occPositions T w).Finite := by
  apply (Set.finite_Iic T.length).subset
  intro k hk
  simp only [Set.mem_Iic]
  exact Nat.le_trans (Nat.le_add_right k w.length) hk.1

/-- `w` is an infix of `T` iff it has at least one occurrence position in `T`. -/
theorem isInfix_iff_nonempty_occPositions {T w : List α} :
    w <:+: T ↔ (occPositions T w).Nonempty := by
  constructor
  · rintro ⟨pre, suf, h⟩
    exact ⟨pre.length, mem_occPositions_iff_append.mpr ⟨pre, suf, h.symm, rfl⟩⟩
  · rintro ⟨k, hk⟩
    obtain ⟨pre, suf, hT, _⟩ := mem_occPositions_iff_append.mp hk
    exact ⟨pre, suf, hT.symm⟩

/-- Number of occurrences of `w` in `T` (`occ_T(w)` in the paper; `occ T [] = T.length + 1`). -/
noncomputable def occ (T w : List α) : ℕ :=
  (occPositions T w).ncard

/-- Convention `occ_T(ε) = |T| + 1`. -/
@[simp]
theorem occ_nil (T : List α) : occ T [] = T.length + 1 := by
  have heq : occPositions T [] = (Finset.range (T.length + 1) : Set ℕ) := by
    ext k
    simp only [occPositions, List.length_nil, add_zero, List.nil_prefix, and_true,
      Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range]
    omega
  rw [occ, heq, Set.ncard_coe_finset, Finset.card_range]

/-- `occ T w = 1` iff `w` has a unique occurrence position in `T`. -/
theorem occ_eq_one_iff {T w : List α} :
    occ T w = 1 ↔ ∃! k, k ∈ occPositions T w := by
  rw [occ, Set.ncard_eq_one]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [hk]; exact Set.mem_singleton k, fun j hj ↦ by rw [hk] at hj; exact hj⟩
  · rintro ⟨k, hk, huniq⟩
    refine ⟨k, Set.eq_singleton_iff_unique_mem.mpr ⟨hk, huniq⟩⟩

/-- `2 ≤ occ T w` iff `w` occurs at two distinct positions in `T`. -/
theorem two_le_occ_iff {T w : List α} :
    2 ≤ occ T w ↔ ∃ k₁ k₂, k₁ ∈ occPositions T w ∧ k₂ ∈ occPositions T w ∧ k₁ ≠ k₂ := by
  change 1 < (occPositions T w).ncard ↔ _
  exact Set.one_lt_ncard_iff (finite_occPositions T w)

/-- If `v` is a substring of `w`, then `occ T w ≤ occ T v`. -/
theorem occ_le_of_infix {T v w : List α} (hvw : v <:+: w) :
    occ T w ≤ occ T v := by
  obtain ⟨pre, suf, rfl⟩ := hvw
  have hsub : (fun k ↦ k + pre.length) '' occPositions T (pre ++ v ++ suf) ⊆ occPositions T v := by
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨p, s, hT, hp⟩ := mem_occPositions_iff_append.mp hk
    rw [mem_occPositions_iff_append]
    refine ⟨p ++ pre, suf ++ s, ?_, by simp only [List.length_append, hp]⟩
    simpa only [List.append_assoc] using hT
  have hinj : Function.Injective (fun k : ℕ ↦ k + pre.length) := fun _ _ h ↦ Nat.add_right_cancel h
  calc occ T (pre ++ v ++ suf) = (occPositions T (pre ++ v ++ suf)).ncard := rfl
    _ = ((fun k ↦ k + pre.length) '' occPositions T (pre ++ v ++ suf)).ncard :=
      (Set.ncard_image_of_injective _ hinj).symm
    _ ≤ (occPositions T v).ncard := Set.ncard_le_ncard hsub (finite_occPositions T v)
    _ = occ T v := rfl

/-- If `w` occurs at `k` in `T`, then any subslice `slice w a b` occurs at `k + a` in `T`. -/
theorem mem_occPositions_subslice {T w : List α} {k a b : ℕ}
    (hk : k ∈ occPositions T w) (hab : a ≤ b) (hb : b ≤ w.length) :
    k + a ∈ occPositions T (slice w a b) := by
  rw [mem_occPositions_iff_getElem?] at hk ⊢
  rw [length_slice hb]
  refine ⟨by omega, fun t ht ↦ ?_⟩
  rw [getElem?_slice ht, Nat.add_assoc]
  exact hk.2 (a + t) (by omega)

/-! ### Periodicity and Fact 1 (`fact:threeoverlap`) -/

/-- Two occurrences of `S` at positions `a ≤ b` induce period `b - a` on `S`. -/
theorem hasPeriod_of_two_occ {T S : List α} {a b : ℕ}
    (ha : a ∈ occPositions T S) (hb : b ∈ occPositions T S) (hab : a ≤ b) :
    S.HasPeriod (b - a) := by
  rw [List.hasPeriod_iff_getElem?]
  intro t ht
  rw [mem_occPositions_iff_getElem?] at ha hb
  have h1 := ha.2 (t + (b - a)) (by omega)
  have h2 := hb.2 t (by omega)
  have hidx : a + (t + (b - a)) = b + t := by omega
  rw [hidx] at h1
  exact h2.symm.trans h1

/-- If `w` has period `d`, then positions congruent modulo `d` hold equal characters. -/
theorem getElem?_eq_of_hasPeriod_dvd {w : List α} {d a b : ℕ}
    (hper : w.HasPeriod d) (ha : a < w.length) (hb : b < w.length)
    (hab : a ≤ b) (hdvd : d ∣ b - a) :
    w[a]? = w[b]? := by
  rw [List.hasPeriod_iff_forall_getElem?_mod] at hper
  rw [hper a ha, hper b hb]
  congr 1
  obtain ⟨m, hm⟩ := hdvd
  have hbe : b = a + d * m := by omega
  rw [hbe, Nat.add_mul_mod_self_left]

/-- **Fact 1** (`fact:threeoverlap`, `main.tex:170-174`):
If a string `S` occurs at three positions `i < j < k < i + S.length` in `T`, then
`d = Nat.gcd (j - i) (k - j)` is a positive period of `slice T i (k + S.length)` and of `S`,
and `T[j - 1] = T[k - 1]`. -/
theorem fact_three_overlap {T S : List α} {i j k : ℕ}
    (hi : i ∈ occPositions T S) (hj : j ∈ occPositions T S) (hk : k ∈ occPositions T S)
    (hij : i < j) (hjk : j < k) (hki : k < i + S.length) :
    0 < Nat.gcd (j - i) (k - j) ∧
      (slice T i (k + S.length)).HasPeriod (Nat.gcd (j - i) (k - j)) ∧
      S.HasPeriod (Nat.gcd (j - i) (k - j)) ∧
      T[j - 1]'(by have := hk.1; omega) = T[k - 1]'(by have := hk.1; omega) := by
  set d := Nat.gcd (j - i) (k - j)
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left (k - j) (by omega)
  have hper_ij : S.HasPeriod (j - i) := hasPeriod_of_two_occ hi hj (Nat.le_of_lt hij)
  have hper_jk : S.HasPeriod (k - j) := hasPeriod_of_two_occ hj hk (Nat.le_of_lt hjk)
  have hlen_fw : (j - i) + (k - j) - d ≤ S.length := by omega
  have hdS : S.HasPeriod d := hper_ij.gcd hper_jk hlen_fw
  have hmodS : ∀ t < S.length, S[t]? = S[t % d]? :=
    List.hasPeriod_iff_forall_getElem?_mod.mp hdS
  have hd_dvd_ki : d ∣ k - i := by
    have h1 : d ∣ j - i := Nat.gcd_dvd_left (j - i) (k - j)
    have h2 : d ∣ k - j := Nat.gcd_dvd_right (j - i) (k - j)
    have hsum : k - i = (j - i) + (k - j) := by omega
    rw [hsum]
    exact Nat.dvd_add h1 h2
  have hW_len : (slice T i (k + S.length)).length = k - i + S.length := by
    rw [length_slice hk.1]
    omega
  have hW_mod : ∀ t < k - i + S.length, (slice T i (k + S.length))[t]? = S[t % d]? := by
    intro t ht
    rw [getElem?_slice (by omega)]
    by_cases htS : t < S.length
    · rw [(mem_occPositions_iff_getElem?.mp hi).2 t htS, hmodS t htS]
    · have ht' : t - (k - i) < S.length := by omega
      have hidx : i + t = k + (t - (k - i)) := by omega
      rw [hidx, (mem_occPositions_iff_getElem?.mp hk).2 (t - (k - i)) ht', hmodS _ ht']
      congr 1
      obtain ⟨m, hm⟩ := hd_dvd_ki
      have hteq : t = (t - (k - i)) + d * m := by omega
      conv_rhs => rw [hteq, Nat.add_mul_mod_self_left]
  have hdW : (slice T i (k + S.length)).HasPeriod d := by
    rw [List.hasPeriod_iff_forall_getElem?_mod]
    intro t ht
    rw [hW_len] at ht
    have htm : t % d < k - i + S.length := by
      have : t % d < d := Nat.mod_lt t hd_pos
      have : d ≤ j - i := Nat.gcd_le_left (k - j) (by omega)
      omega
    rw [hW_mod t ht, hW_mod (t % d) htm, Nat.mod_mod]
  have hchar : T[j - 1]'(by have := hk.1; omega) = T[k - 1]'(by have := hk.1; omega) := by
    have h1 : (slice T i (k + S.length))[j - 1 - i]? = T[j - 1]? := by
      rw [getElem?_slice (by omega)]
      congr 1; omega
    have h2 : (slice T i (k + S.length))[k - 1 - i]? = T[k - 1]? := by
      rw [getElem?_slice (by omega)]
      congr 1; omega
    have h3 : (slice T i (k + S.length))[j - 1 - i]? =
        (slice T i (k + S.length))[k - 1 - i]? := by
      apply getElem?_eq_of_hasPeriod_dvd hdW (by rw [hW_len]; omega) (by rw [hW_len]; omega)
        (by omega)
      have hsub : k - 1 - i - (j - 1 - i) = k - j := by omega
      rw [hsub]
      exact Nat.gcd_dvd_right (j - i) (k - j)
    rw [h1, h2] at h3
    rw [List.getElem?_eq_getElem (by have := hk.1; omega),
      List.getElem?_eq_getElem (by have := hk.1; omega)] at h3
    exact Option.some.inj h3
  exact ⟨hd_pos, hdW, hdS, hchar⟩

/-! ### Unique substrings, repeats, and MUSs -/

/-- A substring `w` is unique in `T` if `occ T w = 1`. -/
def IsUnique (T w : List α) : Prop :=
  occ T w = 1

/-- Characterization of `IsUnique`. -/
theorem isUnique_iff {T w : List α} : IsUnique T w ↔ occ T w = 1 :=
  Iff.rfl

/-- A substring `w` is a repeat in `T` if `2 ≤ occ T w`. -/
def IsRepeat (T w : List α) : Prop :=
  2 ≤ occ T w

/-- Characterization of `IsRepeat`. -/
theorem isRepeat_iff {T w : List α} : IsRepeat T w ↔ 2 ≤ occ T w :=
  Iff.rfl

/-- A unique substring cannot also be a repeat. -/
theorem IsUnique.not_isRepeat {T w : List α} (hu : IsUnique T w) (hr : IsRepeat T w) : False := by
  have h1 : occ T w = 1 := hu
  have h2 : 2 ≤ occ T w := hr
  omega

/-- A string `w` is a minimal unique substring (MUS) in `T` if it is unique in `T` and both
`w.dropLast` (`w[1..|w|-1]`) and `w.tail` (`w[2..|w|]`) are repeats in `T`. -/
def IsMUS (T w : List α) : Prop :=
  IsUnique T w ∧ IsRepeat T w.dropLast ∧ IsRepeat T w.tail

/-- Characterization of `IsMUS`. -/
theorem isMUS_iff {T w : List α} :
    IsMUS T w ↔ IsUnique T w ∧ IsRepeat T w.dropLast ∧ IsRepeat T w.tail :=
  Iff.rfl

/-- Every MUS is unique in `T`. -/
theorem IsMUS.isUnique {T w : List α} (hw : IsMUS T w) : IsUnique T w :=
  hw.1

/-- The `dropLast` prefix of every MUS is a repeat in `T`. -/
theorem IsMUS.isRepeat_dropLast {T w : List α} (hw : IsMUS T w) : IsRepeat T w.dropLast :=
  hw.2.1

/-- The `tail` suffix of every MUS is a repeat in `T`. -/
theorem IsMUS.isRepeat_tail {T w : List α} (hw : IsMUS T w) : IsRepeat T w.tail :=
  hw.2.2

/-- Every MUS is nonempty (since `occ T [] = T.length + 1`, which cannot simultaneously satisfy
`occ T [] = 1` and `2 ≤ occ T []`). -/
theorem IsMUS.ne_nil {T w : List α} (hw : IsMUS T w) : w ≠ [] := by
  intro hnil
  subst hnil
  have h1 : occ T [] = 1 := hw.1
  have h2 : 2 ≤ occ T [] := hw.2.1
  omega

/-- Every MUS has positive length. -/
theorem IsMUS.length_pos {T w : List α} (hw : IsMUS T w) : 0 < w.length :=
  List.length_pos_iff.mpr hw.ne_nil

/-- Every proper substring of a nonempty string is a substring of either `w.dropLast` or
`w.tail`. -/
theorem infix_dropLast_or_tail_of_proper_infix {v w : List α}
    (hvw : v <:+: w) (hne : v ≠ w) :
    v <:+: w.dropLast ∨ v <:+: w.tail := by
  obtain ⟨pre, suf, rfl⟩ := hvw
  cases pre with
  | nil =>
    cases suf with
    | nil => exact absurd (by simp only [List.nil_append, List.append_nil]) hne
    | cons c suf' =>
      left
      simp only [List.nil_append]
      rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil c suf')]
      exact ⟨[], (c :: suf').dropLast, by simp only [List.nil_append]⟩
  | cons a pre' =>
    right
    simp only [List.cons_append, List.tail_cons]
    exact ⟨pre', suf, rfl⟩

/-- Equivalence between the endpoint-repeat definition of `IsMUS` and the characterization that
`w` is nonempty, unique, and every proper substring of `w` occurs at least twice in `T`. -/
theorem isMUS_iff_proper_infix_repeat {T w : List α} :
    IsMUS T w ↔ w ≠ [] ∧ IsUnique T w ∧ ∀ v, v <:+: w → v ≠ w → IsRepeat T v := by
  constructor
  · intro hw
    refine ⟨hw.ne_nil, hw.1, fun v hvw hne ↦ ?_⟩
    rcases infix_dropLast_or_tail_of_proper_infix hvw hne with h1 | h2
    · exact Nat.le_trans hw.2.1 (occ_le_of_infix h1)
    · exact Nat.le_trans hw.2.2 (occ_le_of_infix h2)
  · rintro ⟨hne, huniq, hprop⟩
    have hdl_in : w.dropLast <:+: w := (List.dropLast_prefix w).isInfix
    have hdl_ne : w.dropLast ≠ w := by
      intro heq
      have hlen := congrArg List.length heq
      rw [List.length_dropLast] at hlen
      have hpos := List.length_pos_iff.mpr hne
      omega
    have htl_in : w.tail <:+: w := (List.tail_suffix w).isInfix
    have htl_ne : w.tail ≠ w := by
      intro heq
      have hlen := congrArg List.length heq
      rw [List.length_tail] at hlen
      have hpos := List.length_pos_iff.mpr hne
      omega
    exact ⟨huniq, hprop _ hdl_in hdl_ne, hprop _ htl_in htl_ne⟩

/-- The unique 0-based starting position of a unique substring `w` in `T`. -/
noncomputable def uniqueStartPos {T w : List α} (hw : IsUnique T w) : ℕ :=
  Classical.choose (occ_eq_one_iff.mp hw)

/-- Specification of `uniqueStartPos`: `w` occurs at `uniqueStartPos hw`. -/
theorem uniqueStartPos_mem {T w : List α} (hw : IsUnique T w) :
    uniqueStartPos hw ∈ occPositions T w :=
  (Classical.choose_spec (occ_eq_one_iff.mp hw)).1

/-- Uniqueness of `uniqueStartPos`: any occurrence of `w` equals `uniqueStartPos hw`. -/
theorem eq_uniqueStartPos {T w : List α} (hw : IsUnique T w) {k : ℕ}
    (hk : k ∈ occPositions T w) :
    k = uniqueStartPos hw :=
  (Classical.choose_spec (occ_eq_one_iff.mp hw)).2 k hk

/-- Non-nesting property of MUSs (`main.tex:184-186`):
if `w₁` and `w₂` are distinct MUSs of `T` occurring at `[l₁, l₁ + |w₁|)` and `[l₂, l₂ + |w₂|)`,
then neither interval is contained in the other. -/
theorem mus_no_nesting {T w₁ w₂ : List α} {l₁ l₂ : ℕ}
    (hw₁ : IsMUS T w₁) (hw₂ : IsMUS T w₂) (hne : w₁ ≠ w₂)
    (hl₁ : l₁ ∈ occPositions T w₁) (hl₂ : l₂ ∈ occPositions T w₂) :
    ¬ (l₂ ≤ l₁ ∧ l₁ + w₁.length ≤ l₂ + w₂.length) := by
  rintro ⟨hleft, hright⟩
  have hinfix : w₁ <:+: w₂ := by
    have h1 := (mem_occPositions_iff_slice.mp hl₁).2
    have h2 := (mem_occPositions_iff_slice.mp hl₂).2
    rw [← h1, ← h2]
    have hsub : slice (slice T l₂ (l₂ + w₂.length)) (l₁ - l₂) (l₁ + w₁.length - l₂) =
        slice T l₁ (l₁ + w₁.length) := by
      rw [slice_slice (by omega)]
      congr 1 <;> omega
    rw [← hsub]
    exact slice_isInfix _ _ _
  have hrep : IsRepeat T w₁ := (isMUS_iff_proper_infix_repeat.mp hw₂).2.2 w₁ hinfix hne
  have huniq : IsUnique T w₁ := hw₁.1
  unfold IsUnique at huniq
  unfold IsRepeat at hrep
  omega

/-- Distinct MUSs have strictly ordered start positions iff they have strictly ordered end
positions. -/
theorem mus_start_lt_iff_end_lt {T w₁ w₂ : List α} {l₁ l₂ : ℕ}
    (hw₁ : IsMUS T w₁) (hw₂ : IsMUS T w₂) (hne : w₁ ≠ w₂)
    (hl₁ : l₁ ∈ occPositions T w₁) (hl₂ : l₂ ∈ occPositions T w₂) :
    l₁ < l₂ ↔ l₁ + w₁.length < l₂ + w₂.length := by
  have h1 := mus_no_nesting hw₁ hw₂ hne hl₁ hl₂
  have h2 := mus_no_nesting hw₂ hw₁ hne.symm hl₂ hl₁
  omega

/-- Distinct MUSs have distinct unique starting positions. -/
theorem mus_start_ne {T w₁ w₂ : List α} {l₁ l₂ : ℕ}
    (hw₁ : IsMUS T w₁) (hw₂ : IsMUS T w₂) (hne : w₁ ≠ w₂)
    (hl₁ : l₁ ∈ occPositions T w₁) (hl₂ : l₂ ∈ occPositions T w₂) :
    l₁ ≠ l₂ := by
  intro heq
  subst heq
  have h1 := mus_no_nesting hw₁ hw₂ hne hl₁ hl₂
  have h2 := mus_no_nesting hw₂ hw₁ hne.symm hl₂ hl₁
  omega

/-- The set `MUS(T)` of all minimal unique substrings of `T`. -/
def musSet (T : List α) : Set (List α) :=
  {w : List α | IsMUS T w}

/-- Membership in `musSet T`. -/
theorem mem_musSet_iff {T w : List α} : w ∈ musSet T ↔ IsMUS T w :=
  Iff.rfl

/-- The set `MUS(T, i)` of minimal unique substrings of `T` whose unique occurrence contains
0-based position `i` (`l ≤ i < l + w.length`). -/
def musCrossing (T : List α) (i : ℕ) : Set (List α) :=
  {w : List α | IsMUS T w ∧ ∃ l ∈ occPositions T w, l ≤ i ∧ i < l + w.length}

/-- Membership in `musCrossing T i`. -/
theorem mem_musCrossing_iff {T w : List α} {i : ℕ} :
    w ∈ musCrossing T i ↔ IsMUS T w ∧ ∃ l ∈ occPositions T w, l ≤ i ∧ i < l + w.length :=
  Iff.rfl

/-- Every element of `musCrossing T i` is a MUS of `T`. -/
theorem isMUS_of_mem_musCrossing {T w : List α} {i : ℕ} (hw : w ∈ musCrossing T i) :
    IsMUS T w :=
  hw.1

/-- An element of `musCrossing T i` with occurrence `l` satisfies `l ≤ i ∧ i < l + w.length`. -/
theorem crossing_bounds_of_mem {T w : List α} {i l : ℕ}
    (hw : w ∈ musCrossing T i) (hl : l ∈ occPositions T w) :
    l ≤ i ∧ i < l + w.length := by
  obtain ⟨l', hl', hle, hlt⟩ := hw.2
  have h1 := eq_uniqueStartPos hw.1.1 hl
  have h2 := eq_uniqueStartPos hw.1.1 hl'
  omega

/-- `MUS(T, i)` is a subset of `MUS(T)`. -/
theorem musCrossing_subset_musSet (T : List α) (i : ℕ) :
    musCrossing T i ⊆ musSet T :=
  fun _ hw ↦ hw.1

/-- Every MUS is uniquely determined by its starting position (so `|MUS(T)| ≤ |T|` and `MUS(T)` is
finite). -/
theorem finite_musSet_and_card_le (T : List α) :
    (musSet T).Finite ∧ (musSet T).ncard ≤ T.length := by
  classical
  let f : List α → ℕ := fun w ↦ if h : IsMUS T w then uniqueStartPos h.1 else 0
  have hf_eq : ∀ {w : List α} (hw : IsMUS T w), f w = uniqueStartPos hw.1 := by
    intro w hw
    simp only [f, hw, ↓reduceDIte]
  have hmap : Set.MapsTo f (musSet T) (Finset.range T.length : Set ℕ) := by
    intro w hw
    simp only [Finset.mem_coe, Finset.mem_range, hf_eq hw]
    have hmem := uniqueStartPos_mem hw.1
    have hpos := hw.length_pos
    have := hmem.1
    omega
  have hinj : Set.InjOn f (musSet T) := by
    intro w₁ hw₁ w₂ hw₂ heq
    rw [hf_eq hw₁, hf_eq hw₂] at heq
    by_contra hne
    exact mus_start_ne hw₁ hw₂ hne (uniqueStartPos_mem hw₁.1) (uniqueStartPos_mem hw₂.1) heq
  have hfin : (musSet T).Finite :=
    Set.Finite.of_finite_image ((Finset.finite_toSet _).subset hmap.image_subset) hinj
  have hcard : (musSet T).ncard ≤ T.length := by
    calc (musSet T).ncard
      _ = (f '' musSet T).ncard := hinj.ncard_image.symm
      _ ≤ (Finset.range T.length : Set ℕ).ncard :=
        Set.ncard_le_ncard hmap.image_subset (Finset.finite_toSet _)
      _ = T.length := by rw [Set.ncard_coe_finset, Finset.card_range]
  exact ⟨hfin, hcard⟩

/-- `MUS(T)` is finite. -/
theorem finite_musSet (T : List α) : (musSet T).Finite :=
  (finite_musSet_and_card_le T).1

/-- `|MUS(T)| ≤ |T|` (Ilie and Smyth 2011, recalled in Section 1). -/
theorem card_musSet_le_length (T : List α) : (musSet T).ncard ≤ T.length :=
  (finite_musSet_and_card_le T).2

/-- `MUS(T, i)` is finite. -/
theorem finite_musCrossing (T : List α) (i : ℕ) : (musCrossing T i).Finite :=
  (finite_musSet T).subset (musCrossing_subset_musSet T i)

/-- `|MUS(T, i)| ≤ |T|`. -/
theorem card_musCrossing_le_length (T : List α) (i : ℕ) :
    (musCrossing T i).ncard ≤ T.length :=
  Nat.le_trans (Set.ncard_le_ncard (musCrossing_subset_musSet T i) (finite_musSet T))
    (card_musSet_le_length T)

/-- If `k = |MUS(T, i)| ≥ 1`, then `2 * k - 1 ≤ |T|` (because the `k` distinct start positions
all lie in `[0, i]` and the `k` distinct end positions all lie in `(i, |T|]`). -/
theorem two_mul_card_musCrossing_sub_one_le (T : List α) (i : ℕ)
    (hpos : 1 ≤ (musCrossing T i).ncard) :
    2 * (musCrossing T i).ncard - 1 ≤ T.length := by
  classical
  let fStart : List α → ℕ := fun w ↦ if h : IsMUS T w then uniqueStartPos h.1 else 0
  let fEnd : List α → ℕ := fun w ↦ if h : IsMUS T w then uniqueStartPos h.1 + w.length else 0
  have hfStart : ∀ {w : List α} (hw : IsMUS T w), fStart w = uniqueStartPos hw.1 := by
    intro w hw; simp only [fStart, hw, ↓reduceDIte]
  have hfEnd : ∀ {w : List α} (hw : IsMUS T w), fEnd w = uniqueStartPos hw.1 + w.length := by
    intro w hw; simp only [fEnd, hw, ↓reduceDIte]
  have hStartInj : Set.InjOn fStart (musCrossing T i) := by
    intro w₁ hw₁ w₂ hw₂ heq
    rw [hfStart hw₁.1, hfStart hw₂.1] at heq
    by_contra hne
    exact mus_start_ne hw₁.1 hw₂.1 hne (uniqueStartPos_mem hw₁.1.1)
      (uniqueStartPos_mem hw₂.1.1) heq
  have hEndInj : Set.InjOn fEnd (musCrossing T i) := by
    intro w₁ hw₁ w₂ hw₂ heq
    rw [hfEnd hw₁.1, hfEnd hw₂.1] at heq
    by_contra hne
    have hne' : w₁ ≠ w₂ := hne
    have hlt := mus_start_lt_iff_end_lt hw₁.1 hw₂.1 hne'
      (uniqueStartPos_mem hw₁.1.1) (uniqueStartPos_mem hw₂.1.1)
    have hgt := mus_start_lt_iff_end_lt hw₂.1 hw₁.1 hne'.symm
      (uniqueStartPos_mem hw₂.1.1) (uniqueStartPos_mem hw₁.1.1)
    have hne_s := mus_start_ne hw₁.1 hw₂.1 hne'
      (uniqueStartPos_mem hw₁.1.1) (uniqueStartPos_mem hw₂.1.1)
    omega
  have hStartSub : fStart '' musCrossing T i ⊆ (Finset.range (i + 1) : Set ℕ) := by
    rintro _ ⟨w, hw, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_range, hfStart hw.1]
    obtain ⟨l, hl, hli, _⟩ := hw.2
    have hlu := eq_uniqueStartPos hw.1.1 hl
    omega
  have hEndSub : fEnd '' musCrossing T i ⊆ (Finset.Ioc i T.length : Set ℕ) := by
    rintro _ ⟨w, hw, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_Ioc, hfEnd hw.1]
    obtain ⟨l, hl, _, hil⟩ := hw.2
    have hlu := eq_uniqueStartPos hw.1.1 hl
    have hlen := hl.1
    omega
  have hcard1 : (musCrossing T i).ncard ≤ i + 1 := by
    calc (musCrossing T i).ncard
      _ = (fStart '' musCrossing T i).ncard := hStartInj.ncard_image.symm
      _ ≤ (Finset.range (i + 1) : Set ℕ).ncard :=
        Set.ncard_le_ncard hStartSub (Finset.finite_toSet _)
      _ = i + 1 := by rw [Set.ncard_coe_finset, Finset.card_range]
  have hcard2 : (musCrossing T i).ncard ≤ T.length - i := by
    calc (musCrossing T i).ncard
      _ = (fEnd '' musCrossing T i).ncard := hEndInj.ncard_image.symm
      _ ≤ (Finset.Ioc i T.length : Set ℕ).ncard :=
        Set.ncard_le_ncard hEndSub (Finset.finite_toSet _)
      _ = T.length - i := by rw [Set.ncard_coe_finset, Nat.card_Ioc]
  omega

/-- The maximum number of MUSs crossing a position in a string of length `n` over alphabet `α`. -/
noncomputable def maxMusCrossing (α : Type u) (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ (T : List α) (i : ℕ), T.length = n ∧ i < n ∧ (musCrossing T i).ncard = k}

/-- Every string `T` of length `n` and position `i < n` has `|MUS(T, i)| ≤ maxMusCrossing α n`. -/
theorem card_musCrossing_le_maxMusCrossing {T : List α} {i : ℕ} (hi : i < T.length) :
    (musCrossing T i).ncard ≤ maxMusCrossing α T.length := by
  apply le_csSup
  · refine ⟨T.length, ?_⟩
    rintro k ⟨T', i', hlen, _, rfl⟩
    simpa only [hlen] using card_musCrossing_le_length T' i'
  · exact ⟨T, i, rfl, hi, rfl⟩

/-- If every string `T` of length `n` and position `i < n` satisfies `|MUS(T, i)| ≤ B`,
then `maxMusCrossing α n ≤ B`. -/
theorem maxMusCrossing_le {n B : ℕ}
    (h : ∀ (T : List α) (i : ℕ), T.length = n → i < n → (musCrossing T i).ncard ≤ B) :
    maxMusCrossing α n ≤ B := by
  by_cases hne : {k : ℕ | ∃ (T : List α) (i : ℕ),
      T.length = n ∧ i < n ∧ (musCrossing T i).ncard = k}.Nonempty
  · apply csSup_le hne
    rintro k ⟨T, i, hlen, hi, rfl⟩
    exact h T i hlen hi
  · rw [maxMusCrossing, Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
    exact Nat.zero_le B

/-! ### Interval overlap predicate -/

/-- Two half-open intervals `[a, a + len)` and `[b, b + len)` of equal length `len` overlap iff
they share a position, i.e., `a < b + len ∧ b < a + len`. -/
def intervalsOverlap (a b len : ℕ) : Prop :=
  a < b + len ∧ b < a + len

/-- Characterization of `intervalsOverlap`. -/
theorem intervalsOverlap_iff {a b len : ℕ} :
    intervalsOverlap a b len ↔ a < b + len ∧ b < a + len :=
  Iff.rfl

/-- Non-overlapping equal-length intervals are separated by at least `len`. -/
theorem not_intervalsOverlap_iff {a b len : ℕ} :
    ¬ intervalsOverlap a b len ↔ a + len ≤ b ∨ b + len ≤ a := by
  unfold intervalsOverlap
  omega

/-- Characterization of `intervalsOverlap` via existence of a common index. -/
theorem intervalsOverlap_iff_exists {a b len : ℕ} :
    intervalsOverlap a b len ↔ ∃ x, a ≤ x ∧ x < a + len ∧ b ≤ x ∧ x < b + len := by
  unfold intervalsOverlap
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨max a b, le_max_left a b, by omega, le_max_right a b, by omega⟩
  · rintro ⟨x, h1, h2, h3, h4⟩
    omega

/-- Symmetry of `intervalsOverlap`. -/
theorem intervalsOverlap_comm {a b len : ℕ} :
    intervalsOverlap a b len ↔ intervalsOverlap b a len := by
  unfold intervalsOverlap
  exact and_comm

/-- Empty intervals (`len = 0`) never overlap. -/
@[simp]
theorem not_intervalsOverlap_zero (a b : ℕ) : ¬ intervalsOverlap a b 0 := by
  unfold intervalsOverlap
  omega

/-- If `a ≤ b`, then `[a, a + len)` and `[b, b + len)` overlap iff `b < a + len`. -/
theorem intervalsOverlap_of_le {a b len : ℕ} (hab : a ≤ b) :
    intervalsOverlap a b len ↔ b < a + len := by
  unfold intervalsOverlap
  omega

end Papers.arxiv_2508_16092
