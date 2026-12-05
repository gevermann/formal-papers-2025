module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunny Atalig, Marek Chrobak, "A Refutation
   of Elmasry's $\tilde{O}(m \sqrt{n})$-Time Algorithm for Single-Source Shortest Paths",
   arXiv:2508.04872, https://arxiv.org/abs/2508.04872. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_04872.PathUpperBound
import Mathlib.Data.Nat.Log

/-!
# Logarithmic Lower Bound for Directed Paths

Formalization of Section 4.2 (`main.tex:926-960`) of Atalig and Chrobak (`arXiv:2508.04872`),
constructing recursively a family of weighted directed paths `P_s` of length `2^s` edges
(`2^s + 1` vertices) with alternating negative and positive weights on which Elmasry's algorithm
requires exactly `s` iterations (hence `Ω(log n)` iterations for paths of length `n`, matching the
`O(log n)` upper bound of Section 4.1).

## Main definitions

* `Papers.arxiv_2508_04872.IsEvenAlt`: even-length sequences of alternating strictly negative
  (at even 0-based indices / odd 1-based indices) and strictly positive (at odd 0-based indices /
  even 1-based indices) integer weights (`main.tex:939-942`).
* `Papers.arxiv_2508_04872.padZeros`: inserts two zeros before each `(a, b)` pair, mapping
  `[ℓ_1, ℓ_2, …]` to `[0, 0, ℓ_1, ℓ_2, …]` (`main.tex:947-949`).
* `Papers.arxiv_2508_04872.expandPath`: replaces each 4-tuple `[0, 0, a, b]` by
  `[a - 1, 1, -1, b + 1]` (`main.tex:951-952`).
* `Papers.arxiv_2508_04872.lowerBoundPath`: recursive path family starting from `[-1, 1]` for
  `s = 1` and applying `expandPath` at each step (`main.tex:936-960`).

## Main results

* `pathStep_expandPath`: one iteration of Elmasry's algorithm converts `expandPath P` into
  `padZeros P` (`main.tex:954-957`).
* `pathDigraph_lowerBoundPath_iterations`: for every `s ≥ 1`, `lowerBoundPath s` has `2^s` edges
  (`2^s + 1` vertices), zero-free alternating weights, and requires exactly `s` iterations of
  Elmasry's algorithm (`main.tex:930-960`).
* `exists_path_elmasry_log_lower_bound`: for every `m ≥ 2`, there exists a weighted path with `m`
  edges (`m + 1` vertices) requiring exactly `Nat.log 2 m` iterations (`Ω(log m)`).
-/

public section

namespace Papers.arxiv_2508_04872

open WeightedDigraph

/-- Even-length alternating weight sequence: negative at even 0-based indices (odd 1-based
indices) and positive at odd 0-based indices (even 1-based indices) (`main.tex:939-941`). -/
inductive IsEvenAlt : List ℤ → Prop
  | nil : IsEvenAlt []
  | cons₂ {a b : ℤ} {rest : List ℤ} (ha : a < 0) (hb : 0 < b) (hrest : IsEvenAlt rest) :
      IsEvenAlt (a :: b :: rest)

/-- Insert two zero-weight edges before each `(a, b)` pair (`main.tex:947-949`). -/
def padZeros : List ℤ → List ℤ
  | [] => []
  | [a] => [a]
  | a :: b :: rest => 0 :: 0 :: a :: b :: padZeros rest

/-- Replace each `(a, b)` pair by the 4-tuple `[a - 1, 1, -1, b + 1]` (`main.tex:951-952`). -/
def expandPath : List ℤ → List ℤ
  | [] => []
  | [a] => [a]
  | a :: b :: rest => (a - 1) :: 1 :: -1 :: (b + 1) :: expandPath rest

/-- Recursive lower-bound path family `P_s` (`main.tex:936-960`):
`P_0 = []`, `P_1 = [-1, 1]`, `P_{s+1} = expandPath P_s` for `s ≥ 1`. -/
def lowerBoundPath : ℕ → List ℤ
  | 0 => []
  | 1 => [-1, 1]
  | s + 2 => expandPath (lowerBoundPath (s + 1))

theorem isEvenAlt_expandPath {P : List ℤ} (hP : IsEvenAlt P) : IsEvenAlt (expandPath P) := by
  induction hP with
  | nil => exact .nil
  | @cons₂ a b rest ha hb _ ih =>
    exact .cons₂ (by omega) (by omega) (.cons₂ (by omega) (by omega) ih)

theorem expandPath_length_of_isEvenAlt {P : List ℤ} (hP : IsEvenAlt P) :
    (expandPath P).length = 2 * P.length := by
  induction hP with
  | nil => rfl
  | cons₂ _ _ _ ih => simp [expandPath, ih]; omega

theorem IsEvenAlt.removeZeros_eq {P : List ℤ} (hP : IsEvenAlt P) : removeZeros P = P := by
  induction hP with
  | nil => exact removeZeros_nil
  | @cons₂ a b rest ha hb _ ih =>
    rw [removeZeros_cons_ne (by omega), removeZeros_cons_ne (by omega), ih]

theorem IsEvenAlt.removeZeros_padZeros {P : List ℤ} (hP : IsEvenAlt P) :
    removeZeros (padZeros P) = P := by
  induction hP with
  | nil => exact removeZeros_nil
  | @cons₂ a b rest ha hb _ ih =>
    simp only [padZeros, removeZeros_cons_zero]
    rw [removeZeros_cons_ne (by omega), removeZeros_cons_ne (by omega), ih]

/-- **One-step conversion of `expandPath P` into `padZeros P`** (`main.tex:954-957`):
each 4-tuple `[a - 1, 1, -1, b + 1]` starting from state `(0, 0)` transforms into `[0, 0, a, b]`
and returns to state `(0, 0)`, so negative values never spill across 4-tuples. -/
theorem pathStepFrom_expandPath {P : List ℤ} (hP : IsEvenAlt P) :
    pathStepFrom (0, 0) (expandPath P) = padZeros P := by
  induction hP with
  | nil => simp [expandPath, padZeros]
  | @cons₂ a b rest ha hb _ ih =>
    have h4 : pathStepFrom (0, 0) [a - 1, 1, -1, b + 1] = [0, 0, a, b] ∧
        ([a - 1, 1, -1, b + 1] : List ℤ).foldl pathStateStep (0, 0) = (0, 0) := by
      have hp1 := pathStepFrom_alt_pair (c := 0) (a := a - 1) (b := 1) (by omega) (by omega)
      have hp2 := pathStepFrom_alt_pair (c := a) (a := -1) (b := b + 1) (by omega) (by omega)
      have hmax1 : max 0 (a - 1 + 1) = 0 := max_eq_left (by omega)
      have hmin1 : min 0 (a - 1 + 1) = a := by rw [min_eq_right (by omega)]; omega
      have hmax2 : max 0 (-1 + (b + 1)) = b := by rw [max_eq_right (by omega)]; omega
      have hmin2 : min 0 (-1 + (b + 1)) = 0 := min_eq_left (by omega)
      rw [hmax1, hmin1] at hp1
      rw [hmax2, hmin2] at hp2
      change pathStepFrom (0, 0) ([a - 1, 1] ++ [-1, b + 1]) = [0, 0] ++ [a, b] ∧
        ([a - 1, 1] ++ [-1, b + 1] : List ℤ).foldl pathStateStep (0, 0) = (0, 0)
      rw [pathStepFrom_append, hp1.1, hp1.2, hp2.1, List.foldl_append, hp1.2, hp2.2]
      exact ⟨rfl, rfl⟩
    change pathStepFrom (0, 0) ([a - 1, 1, -1, b + 1] ++ expandPath rest) =
      [0, 0, a, b] ++ padZeros rest
    rw [pathStepFrom_append, h4.1, h4.2, ih]

theorem pathStep_expandPath {P : List ℤ} (hP : IsEvenAlt P) :
    pathStep (expandPath P) = padZeros P := by
  rw [pathStep_eq]
  exact pathStepFrom_expandPath hP

/-- Zero-removal commutes with iterated `pathStep`. -/
theorem removeZeros_iterate_pathStep (P : List ℤ) (t : ℕ) :
    removeZeros (pathStep^[t] P) = removeZeros (pathStep^[t] (removeZeros P)) := by
  induction t generalizing P with
  | zero =>
    simp
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih (pathStep P),
      pathStep_zero_invariance, ← ih (pathStep (removeZeros P))]

/-- Removing zero-weight edges does not change whether all edges are non-negative. -/
theorem forall_nonneg_iff_removeZeros (P : List ℤ) :
    (∀ w ∈ P, 0 ≤ w) ↔ ∀ w ∈ removeZeros P, 0 ≤ w := by
  constructor
  · intro h w hw
    exact h w (mem_removeZeros_iff.1 hw).1
  · intro h w hw
    by_cases h0 : w = 0
    · omega
    · exact h w (mem_removeZeros_iff.2 ⟨hw, h0⟩)

/-- Two path weight sequences with the same `removeZeros` have identical neutralization status
after every `t` iterations of Elmasry's algorithm (`main.tex:944-950`). -/
theorem forall_nonneg_iterate_pathStep_iff_of_removeZeros_eq {P Q : List ℤ}
    (h : removeZeros P = removeZeros Q) (t : ℕ) :
    (∀ w ∈ pathStep^[t] P, 0 ≤ w) ↔ ∀ w ∈ pathStep^[t] Q, 0 ≤ w := by
  rw [forall_nonneg_iff_removeZeros (pathStep^[t] P),
    forall_nonneg_iff_removeZeros (pathStep^[t] Q),
    removeZeros_iterate_pathStep P t, removeZeros_iterate_pathStep Q t, h]

theorem lowerBoundPath_isEvenAlt (s : ℕ) : IsEvenAlt (lowerBoundPath s) := by
  match s with
  | 0 => exact .nil
  | 1 => exact .cons₂ (by decide) (by decide) .nil
  | s + 2 => exact isEvenAlt_expandPath (lowerBoundPath_isEvenAlt (s + 1))

theorem lowerBoundPath_length (s : ℕ) (hs : 1 ≤ s) :
    (lowerBoundPath s).length = 2 ^ s := by
  match s with
  | 0 => omega
  | 1 => rfl
  | s + 2 =>
    have hprev := lowerBoundPath_length (s + 1) (by omega)
    rw [lowerBoundPath, expandPath_length_of_isEvenAlt (lowerBoundPath_isEvenAlt (s + 1)), hprev,
      pow_succ (2 : ℕ) (s + 1)]
    omega

/-- **Main Section 4.2 Theorem: Exact `s`-iteration Lower Bound on Paths of Length `2^s`**
(`main.tex:926-960`):
For every `s ≥ 1`, `lowerBoundPath s` has length `2^s` (`2^s + 1` vertices), zero-free alternating
weights (`IsEvenAlt`), and `pathDigraph (lowerBoundPath s)` requires **exactly `s` iterations** of
Elmasry's algorithm to neutralize all negative edges. -/
theorem pathDigraph_lowerBoundPath_iterations (s : ℕ) (hs : 1 ≤ s) :
    (lowerBoundPath s).length = 2 ^ s ∧
    IsEvenAlt (lowerBoundPath s) ∧
    (∀ t < s, ¬ ((pathDigraph (lowerBoundPath s)).elmasryIter t).IsNeutralized) ∧
    ((pathDigraph (lowerBoundPath s)).elmasryIter s).IsNeutralized := by
  refine ⟨lowerBoundPath_length s hs, lowerBoundPath_isEvenAlt s, ?_⟩
  match s with
  | 0 => omega
  | 1 =>
    constructor
    · intro t ht
      have ht0 : t = 0 := by omega
      subst ht0
      rw [pathDigraph_elmasryIter_isNeutralized_iff]
      intro h
      have := h (-1) (by simp [lowerBoundPath])
      omega
    · rw [pathDigraph_elmasryIter_isNeutralized_iff]
      have h1 : pathStep [-1, 1] = [0, 0] := by
        rw [pathStep_eq]
        simpa using (pathStepFrom_alt_pair (c := 0) (a := -1) (b := 1) (by omega) (by omega)).1
      simp [lowerBoundPath, h1]
  | s + 2 =>
    have hprev := pathDigraph_lowerBoundPath_iterations (s + 1) (by omega)
    have halt : IsEvenAlt (lowerBoundPath (s + 1)) := hprev.2.1
    have hstep1 : pathStep (lowerBoundPath (s + 2)) = padZeros (lowerBoundPath (s + 1)) :=
      pathStep_expandPath halt
    have hrz : removeZeros (padZeros (lowerBoundPath (s + 1))) =
        removeZeros (lowerBoundPath (s + 1)) := by
      rw [halt.removeZeros_padZeros, halt.removeZeros_eq]
    constructor
    · intro t ht
      rw [pathDigraph_elmasryIter_isNeutralized_iff]
      cases t with
      | zero =>
        intro h
        cases hlt : lowerBoundPath (s + 1) with
        | nil =>
          have hlen := lowerBoundPath_length (s + 1) (by omega)
          rw [hlt] at hlen
          have : 0 < 2 ^ (s + 1) := Nat.pow_pos (by decide)
          simp at hlen
          omega
        | cons a rest =>
          cases rest with
          | nil =>
            have hlen := lowerBoundPath_length (s + 1) (by omega)
            rw [hlt] at hlen
            simp [pow_succ] at hlen
            have : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by decide)
            omega
          | cons b rest' =>
            have ha : a < 0 := by
              rw [hlt] at halt
              cases halt with
              | cons₂ ha _ _ => exact ha
            have hmem : a - 1 ∈ lowerBoundPath (s + 2) := by
              rw [lowerBoundPath, hlt, expandPath]
              exact List.mem_cons_self
            have hnn := h (a - 1) (by simpa using hmem)
            omega
      | succ t =>
        rw [Function.iterate_succ_apply, hstep1,
          forall_nonneg_iterate_pathStep_iff_of_removeZeros_eq hrz t]
        have hnot := hprev.2.2.1 t (by omega)
        rwa [pathDigraph_elmasryIter_isNeutralized_iff] at hnot
    · rw [pathDigraph_elmasryIter_isNeutralized_iff, Function.iterate_succ_apply, hstep1,
        forall_nonneg_iterate_pathStep_iff_of_removeZeros_eq hrz (s + 1)]
      exact (pathDigraph_elmasryIter_isNeutralized_iff _ _).1 hprev.2.2.2

/-- **Arbitrary-length `Ω(log m)` Lower Bound for Paths** (`main.tex:829-830, 930-931`):
for every `m ≥ 2`, there exists a weighted directed path `P` with exact length `m` edges
(`m + 1` vertices) on which Elmasry's algorithm requires exactly `Nat.log 2 m` iterations. -/
theorem exists_path_elmasry_log_lower_bound (m : ℕ) (hm : 2 ≤ m) :
    ∃ P : List ℤ, P.length = m ∧
      (∀ t < Nat.log 2 m, ¬ ((pathDigraph P).elmasryIter t).IsNeutralized) ∧
      ((pathDigraph P).elmasryIter (Nat.log 2 m)).IsNeutralized := by
  let s := Nat.log 2 m
  have hs : 1 ≤ s := Nat.log_pos (by decide) hm
  have hpow : 2 ^ s ≤ m := Nat.pow_log_le_self 2 (by omega)
  let P := lowerBoundPath s ++ List.replicate (m - 2 ^ s) (0 : ℤ)
  have hlen : P.length = m := by
    simp only [P, List.length_append, lowerBoundPath_length s hs, List.length_replicate]
    omega
  have hrz : removeZeros P = removeZeros (lowerBoundPath s) := by
    simp [P]
  have hmain := pathDigraph_lowerBoundPath_iterations s hs
  refine ⟨P, hlen, ?_, ?_⟩
  · intro t ht
    rw [pathDigraph_elmasryIter_isNeutralized_iff,
      forall_nonneg_iterate_pathStep_iff_of_removeZeros_eq hrz t]
    exact (pathDigraph_elmasryIter_isNeutralized_iff _ _).not.1 (hmain.2.2.1 t ht)
  · rw [pathDigraph_elmasryIter_isNeutralized_iff,
      forall_nonneg_iterate_pathStep_iff_of_removeZeros_eq hrz s]
    exact (pathDigraph_elmasryIter_isNeutralized_iff _ _).1 hmain.2.2.2

end Papers.arxiv_2508_04872
