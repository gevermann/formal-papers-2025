module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoit Cloitre, "On a Family of Nested
   Recurrences and Their Arithmetical Solutions", arXiv:2506.00093 (2025-05-30),
   https://arxiv.org/abs/2506.00093. Original paper copyright (c) 2025 Benoit Cloitre, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import PaperLib.NumberTheory.Additive.PolygonalNumber.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boundary Polygonal Indices, Appearance Sequence $h$, and Candidate Solution $a_{\mathrm{sol}}$

This module formalizes Section 2 of Benoit Cloitre,
*On a Family of Nested Recurrences and Their Arithmetical Solutions* (`arXiv:2506.00093`):

- The generalized $m$-polygonal numbers $T_k^{\mathrm{orig}} = m \binom{k}{2} + k$ realized via
  `Nat.polygonalNumber (m + 2) k`, and the shifted starting indices
  $T_k^{\star} = T_k^{\mathrm{orig}} + 1$.
- The 1-indexed $k$-appearance sequence $h(n)$ (`hSeq m n`) in which $h(1) = 0$ and each
  $k \ge 0$ appears $m k + 1$ times in non-decreasing order, together with uniqueness of any
  monotone sequence satisfying that multiplicity condition (`IsAppearanceSeq`).
- The candidate solution $a_{\mathrm{sol}}(n) = n - h(n)$ (`aSol m n`) and the explicit
  floor formulas for $h(n)$ and $a_{\mathrm{sol}}(n)$ when $m \ge 1$ and $n \ge 1$.

## Main declarations

- `Arxiv250600093.tOrig`, `Arxiv250600093.tOrig_def`, `Arxiv250600093.tOrig_eq`,
  `Arxiv250600093.tOrig_eq_choose`, `Arxiv250600093.tOrig_succ`, `Arxiv250600093.tOrig_strictMono`
- `Arxiv250600093.tStar`, `Arxiv250600093.tStar_def`, `Arxiv250600093.tStar_succ`,
  `Arxiv250600093.tStar_eq_sum`, `Arxiv250600093.tStar_strictMono`
- `Arxiv250600093.hSeq`, `Arxiv250600093.hSeq_one`, `Arxiv250600093.hSeq_eq_iff`,
  `Arxiv250600093.hSeq_tStar`, `Arxiv250600093.hSeq_tStar_succ_sub_one`,
  `Arxiv250600093.hSeq_mono`, `Arxiv250600093.hSeq_succ_eq_ite`
- `Arxiv250600093.IsAppearanceSeq`, `Arxiv250600093.hSeq_isAppearanceSeq`,
  `Arxiv250600093.eq_hSeq_of_isAppearanceSeq`
- `Arxiv250600093.aSol`, `Arxiv250600093.aSol_def`, `Arxiv250600093.aSol_one`,
  `Arxiv250600093.one_le_aSol`, `Arxiv250600093.aSol_le`
- `Arxiv250600093.hSeq_eq_natFloor`, `Arxiv250600093.hSeq_eq_intFloor`,
  `Arxiv250600093.aSol_eq_natFloor`, `Arxiv250600093.aSol_eq_intFloor`

## Source correspondence

- `nested_V4.tex`, Section 2:
  - `\label{def:h_shifted}`: `hSeq`, `IsAppearanceSeq`, `hSeq_isAppearanceSeq`,
    `eq_hSeq_of_isAppearanceSeq`.
  - `\label{def:Tk_shifted}`: `tOrig`, `tStar`, `tStar_eq_sum`, `hSeq_eq_iff`.
  - `\label{def:a_candidate}` and `\label{eq:asol_explicit}`: `aSol`, `aSol_one`,
    `hSeq_eq_natFloor`, `hSeq_eq_intFloor`, `aSol_eq_natFloor`, `aSol_eq_intFloor`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Arxiv250600093

section BoundaryIndices

/-- The $k$-th generalized $m$-polygonal number $T_k^{\mathrm{orig}} = m \binom{k}{2} + k$,
realized as `Nat.polygonalNumber (m + 2) k`. -/
def tOrig (m k : ℕ) : ℕ :=
  PaperLib.Nat.polygonalNumber (m + 2) k

/-- Defining formula for `tOrig`. -/
theorem tOrig_def (m k : ℕ) : tOrig m k = PaperLib.Nat.polygonalNumber (m + 2) k := rfl

/-- Explicit algebraic form $T_k^{\mathrm{orig}} = m \frac{k(k-1)}{2} + k$. -/
theorem tOrig_eq (m k : ℕ) : tOrig m k = m * (k * (k - 1) / 2) + k := by
  simp [tOrig_def, PaperLib.Nat.polygonalNumber_def]

/-- Binomial coefficient form $T_k^{\mathrm{orig}} = m \binom{k}{2} + k$. -/
theorem tOrig_eq_choose (m k : ℕ) : tOrig m k = m * Nat.choose k 2 + k := by
  rw [tOrig_eq, Nat.choose_two_right]

/-- Evaluation $T_0^{\mathrm{orig}} = 0$. -/
@[simp, grind =]
theorem tOrig_zero (m : ℕ) : tOrig m 0 = 0 := by
  simp [tOrig_def, PaperLib.Nat.polygonalNumber_zero]

/-- Evaluation $T_1^{\mathrm{orig}} = 1$. -/
@[simp, grind =]
theorem tOrig_one (m : ℕ) : tOrig m 1 = 1 := by
  simp [tOrig_def, PaperLib.Nat.polygonalNumber_one]

/-- Step recurrence $T_{k+1}^{\mathrm{orig}} = T_k^{\mathrm{orig}} + m k + 1$. -/
theorem tOrig_succ (m k : ℕ) : tOrig m (k + 1) = tOrig m k + m * k + 1 := by
  rw [tOrig_eq_choose, tOrig_eq_choose]
  have hk : Nat.choose (k + 1) 2 = Nat.choose k 2 + k := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  rw [hk]
  ring

/-- Lower bound $k \le T_k^{\mathrm{orig}}$. -/
theorem le_tOrig (m k : ℕ) : k ≤ tOrig m k := by
  rw [tOrig_eq]
  omega

/-- Strict monotonicity of $k \mapsto T_k^{\mathrm{orig}}$. -/
theorem tOrig_strictMono (m : ℕ) : StrictMono (tOrig m) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rw [tOrig_succ]
  omega

/-- The shifted starting index $T_k^{\star} = T_k^{\mathrm{orig}} + 1$, giving the first
1-indexed position $n \ge 1$ where $h(n) = k$. -/
def tStar (m k : ℕ) : ℕ :=
  tOrig m k + 1

/-- Defining formula for `tStar`. -/
theorem tStar_def (m k : ℕ) : tStar m k = tOrig m k + 1 := rfl

/-- Evaluation $T_0^{\star} = 1$. -/
@[simp, grind =]
theorem tStar_zero (m : ℕ) : tStar m 0 = 1 := by
  simp [tStar_def]

/-- Evaluation $T_1^{\star} = 2$. -/
@[simp, grind =]
theorem tStar_one (m : ℕ) : tStar m 1 = 2 := by
  simp [tStar_def]

/-- Step recurrence $T_{k+1}^{\star} = T_k^{\star} + m k + 1$. -/
theorem tStar_succ (m k : ℕ) : tStar m (k + 1) = tStar m k + m * k + 1 := by
  rw [tStar_def, tStar_def, tOrig_succ]
  omega

/-- Explicit formula $T_k^{\star} = 1 + m \frac{k(k-1)}{2} + k$. -/
theorem tStar_eq_formula (m k : ℕ) : tStar m k = 1 + m * (k * (k - 1) / 2) + k := by
  rw [tStar_def, tOrig_eq]
  omega

/-- Sum-of-multiplicities characterization $T_k^{\star} = 1 + \sum_{j=0}^{k-1} (m j + 1)$. -/
theorem tStar_eq_sum (m k : ℕ) : tStar m k = 1 + ∑ j ∈ Finset.range k, (m * j + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [tStar_succ, ih, Finset.sum_range_succ]
    omega

/-- Lower bound $1 \le T_k^{\star}$. -/
theorem one_le_tStar (m k : ℕ) : 1 ≤ tStar m k := by
  rw [tStar_def]
  omega

/-- Lower bound $k + 1 \le T_k^{\star}$. -/
theorem succ_le_tStar (m k : ℕ) : k + 1 ≤ tStar m k := by
  rw [tStar_def]
  have hk := le_tOrig m k
  omega

/-- Strict monotonicity of $k \mapsto T_k^{\star}$. -/
theorem tStar_strictMono (m : ℕ) : StrictMono (tStar m) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rw [tStar_succ]
  omega

/-- For any $n \in \mathbb{N}$, there exists $k$ with $n < T_k^{\star}$. -/
theorem exists_lt_tStar (m n : ℕ) : ∃ k : ℕ, n < tStar m k :=
  ⟨n, Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (succ_le_tStar m n)⟩

end BoundaryIndices

section AppearanceSequence

/-- The 1-indexed $k$-appearance sequence $h(n)$ with $h(1) = 0$ in which each integer
$k \ge 0$ appears $m k + 1$ times in non-decreasing order (totalized to $0$ at $n = 0$). -/
def hSeq (m n : ℕ) : ℕ :=
  if n = 0 then 0 else Nat.find (exists_lt_tStar m n) - 1

/-- Defining formula for `hSeq`. -/
theorem hSeq_def (m n : ℕ) :
    hSeq m n = if n = 0 then 0 else Nat.find (exists_lt_tStar m n) - 1 := rfl

/-- Totalized default value `hSeq m 0 = 0`. -/
@[simp, grind =]
theorem hSeq_zero (m : ℕ) : hSeq m 0 = 0 := by
  simp [hSeq_def]

/-- Initial value `hSeq m 1 = 0`. -/
@[simp, grind =]
theorem hSeq_one (m : ℕ) : hSeq m 1 = 0 := by
  simp only [hSeq_def, Nat.one_ne_zero, ↓reduceIte]
  have hfind : Nat.find (exists_lt_tStar m 1) = 1 := by
    refine (Nat.find_eq_iff (exists_lt_tStar m 1)).2 ⟨?_, ?_⟩
    · simp
    · intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      simp
  rw [hfind]

/-- Block characterization: for $n \ge 1$, $h(n) = k$ if and only if
$T_k^{\star} \le n < T_{k+1}^{\star}$. -/
theorem hSeq_eq_iff {m n k : ℕ} (hn : 1 ≤ n) :
    hSeq m n = k ↔ tStar m k ≤ n ∧ n < tStar m (k + 1) := by
  have hn0 : n ≠ 0 := by omega
  simp only [hSeq_def, hn0, ↓reduceIte]
  have hspec : n < tStar m (Nat.find (exists_lt_tStar m n)) :=
    Nat.find_spec (exists_lt_tStar m n)
  have hpos : 1 ≤ Nat.find (exists_lt_tStar m n) := by
    by_contra hlt
    have h0 : Nat.find (exists_lt_tStar m n) = 0 := by omega
    rw [h0, tStar_zero] at hspec
    omega
  constructor
  · intro heq
    have hfind : Nat.find (exists_lt_tStar m n) = k + 1 := by omega
    refine ⟨?_, by simpa [hfind] using hspec⟩
    by_contra hlt
    have hlt' : n < tStar m k := by omega
    have hle := Nat.find_min' (exists_lt_tStar m n) hlt'
    omega
  · rintro ⟨hle, hlt⟩
    have hfind_le : Nat.find (exists_lt_tStar m n) ≤ k + 1 :=
      Nat.find_min' (exists_lt_tStar m n) hlt
    have hk_lt_find : k < Nat.find (exists_lt_tStar m n) := by
      by_contra hge
      have hle' : Nat.find (exists_lt_tStar m n) ≤ k := by omega
      have hmono := (tStar_strictMono m).monotone hle'
      omega
    omega

/-- Lower boundary inequality $T_{h(n)}^{\star} \le n$ for $n \ge 1$. -/
theorem tStar_hSeq_le {m n : ℕ} (hn : 1 ≤ n) : tStar m (hSeq m n) ≤ n :=
  ((hSeq_eq_iff hn).1 rfl).1

/-- Upper boundary inequality $n < T_{h(n)+1}^{\star}$ for $n \ge 1$. -/
theorem lt_tStar_hSeq_succ {m n : ℕ} (hn : 1 ≤ n) : n < tStar m (hSeq m n + 1) :=
  ((hSeq_eq_iff hn).1 rfl).2

/-- Evaluation at starting indices: $h(T_k^{\star}) = k$. -/
@[simp, grind =]
theorem hSeq_tStar (m k : ℕ) : hSeq m (tStar m k) = k :=
  (hSeq_eq_iff (one_le_tStar m k)).2 ⟨le_rfl, tStar_strictMono m (Nat.lt_succ_self k)⟩

/-- Evaluation at right block endpoints: $h(T_{k+1}^{\star} - 1) = k$. -/
@[simp, grind =]
theorem hSeq_tStar_succ_sub_one (m k : ℕ) : hSeq m (tStar m (k + 1) - 1) = k := by
  have hk1 : tStar m k < tStar m (k + 1) := tStar_strictMono m (Nat.lt_succ_self k)
  have h1 : 1 ≤ tStar m (k + 1) - 1 := by
    have := one_le_tStar m k
    omega
  exact (hSeq_eq_iff h1).2 ⟨by omega, by omega⟩

/-- Strict bound $h(n) < n$ for $n \ge 1$. -/
theorem hSeq_lt {m n : ℕ} (hn : 1 ≤ n) : hSeq m n < n := by
  have h1 := succ_le_tStar m (hSeq m n)
  have h2 := tStar_hSeq_le (m := m) hn
  omega

/-- For $n \ge 1$, $h(n + 1) \ge 1$. -/
theorem one_le_hSeq_succ {m n : ℕ} (hn : 1 ≤ n) : 1 ≤ hSeq m (n + 1) := by
  by_contra h0
  have hz : hSeq m (n + 1) = 0 := by omega
  have hlt := lt_tStar_hSeq_succ (m := m) (n := n + 1) (by omega)
  rw [hz, zero_add, tStar_one] at hlt
  omega

/-- Monotonicity of $h$ on $\{n \mid 1 \le n\}$: if $1 \le n_1 \le n_2$, then
$h(n_1) \le h(n_2)$. -/
theorem hSeq_le_of_le {m n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hle : n₁ ≤ n₂) : hSeq m n₁ ≤ hSeq m n₂ := by
  have hn₂ : 1 ≤ n₂ := le_trans hn₁ hle
  by_contra hlt
  have hlt' : hSeq m n₂ + 1 ≤ hSeq m n₁ := by omega
  have h1 := lt_tStar_hSeq_succ (m := m) hn₂
  have h2 := (tStar_strictMono m).monotone hlt'
  have h3 := tStar_hSeq_le (m := m) hn₁
  omega

/-- `MonotoneOn` form of `hSeq_le_of_le`. -/
theorem hSeq_mono (m : ℕ) : MonotoneOn (hSeq m) {n : ℕ | 1 ≤ n} :=
  fun _ hn₁ _ _ hle ↦ hSeq_le_of_le hn₁ hle

/-- Step increment characterization: for $n \ge 1$, $h(n+1)$ equals $h(n) + 1$ when
$n + 1 = T_{h(n)+1}^{\star}$ and equals $h(n)$ otherwise. -/
theorem hSeq_succ_eq_ite {m n : ℕ} (hn : 1 ≤ n) :
    hSeq m (n + 1) = if n + 1 = tStar m (hSeq m n + 1) then hSeq m n + 1 else hSeq m n := by
  have hlo : tStar m (hSeq m n) ≤ n := tStar_hSeq_le hn
  have hhi : n < tStar m (hSeq m n + 1) := lt_tStar_hSeq_succ hn
  split_ifs with heq
  · rw [heq, hSeq_tStar]
  · refine (hSeq_eq_iff (by omega)).2 ⟨by omega, by omega⟩

/-- Unit-step upper bound $h(n+1) \le h(n) + 1$ for $n \ge 1$. -/
theorem hSeq_succ_le {m n : ℕ} (hn : 1 ≤ n) : hSeq m (n + 1) ≤ hSeq m n + 1 := by
  rw [hSeq_succ_eq_ite hn]
  split_ifs <;> omega

/-- Predicate capturing Definition 2.1: $h : \mathbb{N} \to \mathbb{N}$ starts at $h(1) = 0$,
is non-decreasing on $n \ge 1$, and each $k \ge 0$ appears exactly $m k + 1$ times among
indices $n \ge 1$. -/
def IsAppearanceSeq (m : ℕ) (h : ℕ → ℕ) : Prop :=
  h 1 = 0 ∧ MonotoneOn h {n : ℕ | 1 ≤ n} ∧
    ∀ k : ℕ, ({n : ℕ | 1 ≤ n ∧ h n = k} : Set ℕ).encard = (m * k + 1 : ℕ∞)

/-- Defining formula for `IsAppearanceSeq`. -/
theorem isAppearanceSeq_def (m : ℕ) (h : ℕ → ℕ) :
    IsAppearanceSeq m h =
      (h 1 = 0 ∧ MonotoneOn h {n : ℕ | 1 ≤ n} ∧
        ∀ k : ℕ, ({n : ℕ | 1 ≤ n ∧ h n = k} : Set ℕ).encard = (m * k + 1 : ℕ∞)) := rfl

/-- Unfolding characterization of `IsAppearanceSeq`. -/
@[simp, grind =]
theorem isAppearanceSeq_iff (m : ℕ) (h : ℕ → ℕ) :
    IsAppearanceSeq m h ↔
      h 1 = 0 ∧ MonotoneOn h {n : ℕ | 1 ≤ n} ∧
        ∀ k : ℕ, ({n : ℕ | 1 ≤ n ∧ h n = k} : Set ℕ).encard = (m * k + 1 : ℕ∞) := Iff.rfl

private lemma encard_Ico_nat (a b : ℕ) : (Set.Ico a b).encard = ((b - a : ℕ) : ℕ∞) := by
  rw [← Finset.coe_Ico, Set.encard_coe_eq_coe_finsetCard, Nat.card_Ico]

private lemma fiber_hSeq_eq_Ico (m k : ℕ) :
    ({n : ℕ | 1 ≤ n ∧ hSeq m n = k} : Set ℕ) = Set.Ico (tStar m k) (tStar m (k + 1)) := by
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_Ico]
  constructor
  · rintro ⟨hn, hnk⟩
    exact (hSeq_eq_iff hn).1 hnk
  · rintro ⟨hle, hlt⟩
    have hn : 1 ≤ n := le_trans (one_le_tStar m k) hle
    exact ⟨hn, (hSeq_eq_iff hn).2 ⟨hle, hlt⟩⟩

/-- Existence: `hSeq m` satisfies `IsAppearanceSeq m`. -/
theorem hSeq_isAppearanceSeq (m : ℕ) : IsAppearanceSeq m (hSeq m) := by
  refine ⟨hSeq_one m, hSeq_mono m, fun k ↦ ?_⟩
  rw [fiber_hSeq_eq_Ico m k, encard_Ico_nat, tStar_succ]
  have hsub : tStar m k + m * k + 1 - tStar m k = m * k + 1 := by omega
  rw [hsub]
  push_cast
  ring

/-- Uniqueness: any sequence satisfying `IsAppearanceSeq m` agrees with `hSeq m` on $n \ge 1$. -/
theorem eq_hSeq_of_isAppearanceSeq {m : ℕ} {h : ℕ → ℕ} (hh : IsAppearanceSeq m h) :
    ∀ n : ℕ, 1 ≤ n → h n = hSeq m n := by
  rcases hh with ⟨h1, hmono, hcard⟩
  have hblock : ∀ k : ℕ,
      ({n : ℕ | 1 ≤ n ∧ h n = k} : Set ℕ) = Set.Ico (tStar m k) (tStar m (k + 1)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have hlt_iff : ∀ n : ℕ, 1 ≤ n → (h n < k ↔ n < tStar m k) := by
        intro n hn
        constructor
        · intro hlt
          have hmem : n ∈ ({x : ℕ | 1 ≤ x ∧ h x = h n} : Set ℕ) := ⟨hn, rfl⟩
          rw [ih (h n) hlt] at hmem
          exact lt_of_lt_of_le hmem.2 ((tStar_strictMono m).monotone hlt)
        · intro hnlt
          rcases k with _ | k'
          · simp only [tStar_zero] at hnlt
            omega
          · by_contra hge
            have hk_le : k' + 1 ≤ h n := by omega
            have hlt_star : tStar m k' < tStar m (k' + 1) :=
              tStar_strictMono m (Nat.lt_succ_self k')
            have h1k : 1 ≤ tStar m k' := one_le_tStar m k'
            have hmax_mem : tStar m (k' + 1) - 1 ∈ Set.Ico (tStar m k') (tStar m (k' + 1)) :=
              ⟨by omega, by omega⟩
            rw [← ih k' (Nat.lt_succ_self k')] at hmax_mem
            rcases hmax_mem with ⟨hmax1, hmax_eq⟩
            have hnle : n ≤ tStar m (k' + 1) - 1 := by
              change n < tStar m (k' + 1) at hnlt
              omega
            have hmono_le := hmono hn hmax1 hnle
            omega
      have hstart : h (tStar m k) = k := by
        have hge : k ≤ h (tStar m k) := by
          by_contra hlt
          have := (hlt_iff (tStar m k) (one_le_tStar m k)).1 (by omega)
          omega
        by_contra hne_k
        have hgt : k < h (tStar m k) := by omega
        have hmem_ne : ({x : ℕ | 1 ≤ x ∧ h x = k} : Set ℕ).Nonempty := by
          rw [← Set.encard_ne_zero, hcard k]
          simp
        rcases hmem_ne with ⟨x, hx1, hxk⟩
        have hx_lt : x < tStar m k := by
          by_contra hx_ge
          have hle_x : tStar m k ≤ x := by omega
          have := hmono (one_le_tStar m k) hx1 hle_x
          omega
        have := (hlt_iff x hx1).2 hx_lt
        omega
      have hsub : Set.Ico (tStar m k) (tStar m (k + 1)) ⊆ {n : ℕ | 1 ≤ n ∧ h n = k} := by
        intro x hx
        have hx1 : 1 ≤ x := le_trans (one_le_tStar m k) hx.1
        refine ⟨hx1, ?_⟩
        have hge_k : k ≤ h x := by
          by_contra hlt
          have := (hlt_iff x hx1).1 (by omega)
          exact absurd hx.1 (not_le_of_gt this)
        by_contra hne_k
        have hgt_k : k < h x := by omega
        have hsubset : {n : ℕ | 1 ≤ n ∧ h n = k} ⊆ Set.Ico (tStar m k) x := by
          intro y hy
          rcases hy with ⟨hy1, hyk⟩
          have hy_ge : tStar m k ≤ y := by
            by_contra hlt
            have hlt_y := (hlt_iff y hy1).2 (by omega)
            omega
          have hy_lt : y < x := by
            by_contra hy_ge_x
            have hmono_y := hmono hx1 hy1 (by omega)
            omega
          exact ⟨hy_ge, hy_lt⟩
        have henc := Set.encard_le_encard hsubset
        rw [hcard k, encard_Ico_nat] at henc
        have hx_lt_star : x < tStar m (k + 1) := hx.2
        have hdiff : x - tStar m k < m * k + 1 := by
          rw [tStar_succ] at hx_lt_star
          omega
        have hle_nat : m * k + 1 ≤ x - tStar m k := by exact_mod_cast henc
        omega
      have henc_eq :
          ({n : ℕ | 1 ≤ n ∧ h n = k} : Set ℕ).encard =
            (Set.Ico (tStar m k) (tStar m (k + 1))).encard := by
        rw [hcard k, encard_Ico_nat, tStar_succ]
        have hdiff : tStar m k + m * k + 1 - tStar m k = m * k + 1 := by omega
        rw [hdiff]
        push_cast
        ring
      have hdiff_add := Set.encard_sdiff_add_encard_of_subset hsub
      rw [← henc_eq, hcard k] at hdiff_add
      have hdiff_zero :
          ({n : ℕ | 1 ≤ n ∧ h n = k} \ Set.Ico (tStar m k) (tStar m (k + 1))).encard = 0 := by
        cases hd :
            ({n : ℕ | 1 ≤ n ∧ h n = k} \ Set.Ico (tStar m k) (tStar m (k + 1))).encard with
        | top =>
          exfalso
          have htop : (⊤ : ℕ∞) = ((m * k + 1 : ℕ) : ℕ∞) := by
            simpa [hd] using hdiff_add
          exact absurd htop WithTop.top_ne_coe
        | coe d =>
          rw [hd] at hdiff_add
          have hd_nat : d + (m * k + 1) = m * k + 1 := by exact_mod_cast hdiff_add
          have hd0 : d = 0 := by omega
          simp [hd0]
      have hdiff_empty :
          {n : ℕ | 1 ≤ n ∧ h n = k} \ Set.Ico (tStar m k) (tStar m (k + 1)) = ∅ :=
        Set.encard_eq_zero.mp hdiff_zero
      exact (Set.Subset.antisymm hsub (Set.sdiff_eq_empty.mp hdiff_empty)).symm
  intro n hn
  have hmem : n ∈ ({x : ℕ | 1 ≤ x ∧ h x = h n} : Set ℕ) := ⟨hn, rfl⟩
  rw [hblock (h n)] at hmem
  exact ((hSeq_eq_iff hn).2 hmem).symm

end AppearanceSequence

section CandidateSolution

/-- The candidate solution $a_{\mathrm{sol}}(n) = n - h(n)$ for the nested recurrence. -/
def aSol (m n : ℕ) : ℕ :=
  n - hSeq m n

/-- Defining formula for `aSol`. -/
theorem aSol_def (m n : ℕ) : aSol m n = n - hSeq m n := rfl

/-- Initial condition $a_{\mathrm{sol}}(1) = 1$. -/
@[simp, grind =]
theorem aSol_one (m : ℕ) : aSol m 1 = 1 := by
  simp [aSol_def]

/-- Upper bound $a_{\mathrm{sol}}(n) \le n$. -/
theorem aSol_le (m n : ℕ) : aSol m n ≤ n := by
  rw [aSol_def]
  exact Nat.sub_le n (hSeq m n)

/-- Positivity $1 \le a_{\mathrm{sol}}(n)$ for $n \ge 1$. -/
theorem one_le_aSol {m n : ℕ} (hn : 1 ≤ n) : 1 ≤ aSol m n := by
  rw [aSol_def]
  have hlt := hSeq_lt (m := m) hn
  omega

/-- Additive relation $a_{\mathrm{sol}}(n) + h(n) = n$ for $n \ge 1$. -/
theorem aSol_add_hSeq {m n : ℕ} (hn : 1 ≤ n) : aSol m n + hSeq m n = n := by
  rw [aSol_def]
  have hlt := hSeq_lt (m := m) hn
  omega

/-- Positivity of iterates: $1 \le a_{\mathrm{sol}}^{(j)}(n)$ for $n \ge 1$. -/
theorem one_le_iterate_aSol (m j : ℕ) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ (aSol m)^[j] n := by
  induction j with
  | zero => simpa using hn
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact one_le_aSol ih

/-- Upper bound on iterates: $a_{\mathrm{sol}}^{(j)}(n) \le n$. -/
theorem iterate_aSol_le (m j n : ℕ) : (aSol m)^[j] n ≤ n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact le_trans (aSol_le m _) ih

end CandidateSolution

section ExplicitFloorFormulas

private lemma two_mul_m_sub_add_sq_eq (m k : ℕ) :
    ((2 * (m : ℝ) * (k : ℝ) - ((m : ℝ) - 2)) ^ 2) =
      ((m : ℝ) - 2) ^ 2 + 8 * (m : ℝ) * (tOrig m k : ℝ) := by
  have heven : 2 ∣ k * (k - 1) := by
    cases k with
    | zero => exact dvd_zero 2
    | succ k' =>
      simpa [Nat.add_sub_cancel, mul_comm] using (Nat.even_mul_succ_self k').two_dvd
  have h2t : 2 * (tOrig m k : ℝ) = (m : ℝ) * ((k : ℝ) * ((k : ℝ) - 1)) + 2 * (k : ℝ) := by
    have hnat : 2 * tOrig m k = m * (k * (k - 1)) + 2 * k := by
      rw [tOrig_eq, mul_add, mul_left_comm, Nat.mul_div_cancel' heven]
    have hcast : 2 * (tOrig m k : ℝ) =
        ((m : ℝ) * ((k * (k - 1) : ℕ) : ℝ) + 2 * (k : ℝ)) := by
      exact_mod_cast hnat
    cases k with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero] at hcast ⊢
      exact hcast
    | succ k' =>
      have hsub : ((k' + 1 - 1 : ℕ) : ℝ) = ((k' + 1 : ℕ) : ℝ) - 1 := by
        simp [Nat.cast_add]
      rw [Nat.cast_mul, hsub] at hcast
      exact hcast
  nlinarith

private lemma explicit_floor_interval {m n k : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ((k : ℝ) ≤ ((m : ℝ) - 2 + Real.sqrt (((m : ℝ) - 2) ^ 2 + 8 * (m : ℝ) * ((n : ℝ) - 1))) /
        (2 * (m : ℝ)) ∧
      ((m : ℝ) - 2 + Real.sqrt (((m : ℝ) - 2) ^ 2 + 8 * (m : ℝ) * ((n : ℝ) - 1))) /
        (2 * (m : ℝ)) < (k : ℝ) + 1) ↔
      tStar m k ≤ n ∧ n < tStar m (k + 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  set D : ℝ := ((m : ℝ) - 2) ^ 2 + 8 * (m : ℝ) * ((n : ℝ) - 1)
  have hD_nonneg : 0 ≤ D := by positivity
  have h_upper_pos : 0 < 2 * (m : ℝ) * ((k : ℝ) + 1) - ((m : ℝ) - 2) := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  have h_lower_iff :
      2 * (m : ℝ) * (k : ℝ) - ((m : ℝ) - 2) ≤ Real.sqrt D ↔ tStar m k ≤ n := by
    rcases k with _ | k'
    · simp only [Nat.cast_zero, mul_zero, zero_sub, tStar_zero]
      have hsq_le : ((m : ℝ) - 2) ^ 2 ≤ D := by
        dsimp [D]
        have : 0 ≤ 8 * (m : ℝ) * ((n : ℝ) - 1) := by positivity
        linarith
      have habs : -((m : ℝ) - 2) ≤ Real.sqrt D := by
        calc -((m : ℝ) - 2) ≤ |((m : ℝ) - 2)| := neg_le_abs _
          _ = Real.sqrt (((m : ℝ) - 2) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
          _ ≤ Real.sqrt D := Real.sqrt_le_sqrt hsq_le
      exact ⟨fun _ ↦ hn, fun _ ↦ habs⟩
    · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hk1 : (1 : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k'
      have hL_nonneg : 0 ≤ 2 * (m : ℝ) * ((k' + 1 : ℕ) : ℝ) - ((m : ℝ) - 2) := by nlinarith
      constructor
      · intro hle
        have hsq : (2 * (m : ℝ) * ((k' + 1 : ℕ) : ℝ) - ((m : ℝ) - 2)) ^ 2 ≤ D := by
          calc (2 * (m : ℝ) * ((k' + 1 : ℕ) : ℝ) - ((m : ℝ) - 2)) ^ 2
              ≤ (Real.sqrt D) ^ 2 := pow_le_pow_left₀ hL_nonneg hle 2
            _ = D := Real.sq_sqrt hD_nonneg
        rw [two_mul_m_sub_add_sq_eq] at hsq
        dsimp [D] at hsq
        have hle_real : (tOrig m (k' + 1) : ℝ) ≤ (n : ℝ) - 1 := by nlinarith
        have hle_nat : tOrig m (k' + 1) ≤ n - 1 := by exact_mod_cast hle_real
        rw [tStar_def]
        omega
      · intro hle
        have hle_orig : tOrig m (k' + 1) ≤ n - 1 := by
          rw [tStar_def] at hle
          omega
        have hle_real : (tOrig m (k' + 1) : ℝ) ≤ (n : ℝ) - 1 := by
          have : ((tOrig m (k' + 1) : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hle_orig
          have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            rw [Nat.cast_sub hn, Nat.cast_one]
          linarith
        have hsq : (2 * (m : ℝ) * ((k' + 1 : ℕ) : ℝ) - ((m : ℝ) - 2)) ^ 2 ≤ D := by
          rw [two_mul_m_sub_add_sq_eq]
          dsimp [D]
          nlinarith
        exact (Real.le_sqrt_of_sq_le hsq)
  have h_upper_iff :
      Real.sqrt D < 2 * (m : ℝ) * ((k : ℝ) + 1) - ((m : ℝ) - 2) ↔ n < tStar m (k + 1) := by
    constructor
    · intro hlt
      have hsq : D < (2 * (m : ℝ) * ((k : ℝ) + 1) - ((m : ℝ) - 2)) ^ 2 := by
        calc D = (Real.sqrt D) ^ 2 := (Real.sq_sqrt hD_nonneg).symm
          _ < (2 * (m : ℝ) * ((k : ℝ) + 1) - ((m : ℝ) - 2)) ^ 2 := by
            nlinarith [Real.sqrt_nonneg D]
      have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [← hcast, two_mul_m_sub_add_sq_eq] at hsq
      dsimp [D] at hsq
      have hlt_real : (n : ℝ) - 1 < (tOrig m (k + 1) : ℝ) := by nlinarith
      have hlt_sub : (n : ℝ) < (tOrig m (k + 1) : ℝ) + 1 := by linarith
      have hlt_nat : n < tOrig m (k + 1) + 1 := by exact_mod_cast hlt_sub
      simpa [tStar_def] using hlt_nat
    · intro hlt
      have hlt_sub : (n : ℝ) - 1 < (tOrig m (k + 1) : ℝ) := by
        rw [tStar_def] at hlt
        have : ((n : ℕ) : ℝ) < ((tOrig m (k + 1) + 1 : ℕ) : ℝ) := by exact_mod_cast hlt
        push_cast at this
        linarith
      have hsq : D < (2 * (m : ℝ) * ((k : ℝ) + 1) - ((m : ℝ) - 2)) ^ 2 := by
        have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        rw [← hcast, two_mul_m_sub_add_sq_eq]
        dsimp [D]
        nlinarith
      exact Real.sqrt_lt' (by linarith) |>.mpr hsq
  constructor
  · rintro ⟨hle, hlt⟩
    have h1 : 2 * (m : ℝ) * (k : ℝ) - ((m : ℝ) - 2) ≤ Real.sqrt D := by
      have := (le_div_iff₀ h2m_pos).1 hle
      linarith
    have h2 : Real.sqrt D < 2 * (m : ℝ) * ((k : ℝ) + 1) - ((m : ℝ) - 2) := by
      have := (div_lt_iff₀ h2m_pos).1 hlt
      linarith
    exact ⟨h_lower_iff.1 h1, h_upper_iff.1 h2⟩
  · rintro ⟨hle, hlt⟩
    have h1 := h_lower_iff.2 hle
    have h2 := h_upper_iff.2 hlt
    exact ⟨(le_div_iff₀ h2m_pos).2 (by linarith), (div_lt_iff₀ h2m_pos).2 (by linarith)⟩

/-- Explicit natural-number floor formula for $h(n)$ when $m \ge 1$ and $n \ge 1$:
$h(n) = \left\lfloor \frac{m - 2 + \sqrt{(m - 2)^2 + 8 m (n - 1)}}{2m} \right\rfloor$. -/
theorem hSeq_eq_natFloor {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    hSeq m n =
      Nat.floor (((m : ℝ) - 2 +
        Real.sqrt (((m : ℝ) - 2) ^ 2 + 8 * (m : ℝ) * ((n : ℝ) - 1))) / (2 * (m : ℝ))) := by
  set r : ℝ :=
    ((m : ℝ) - 2 + Real.sqrt (((m : ℝ) - 2) ^ 2 + 8 * (m : ℝ) * ((n : ℝ) - 1))) / (2 * (m : ℝ))
  have hr_bounds : (hSeq m n : ℝ) ≤ r ∧ r < (hSeq m n : ℝ) + 1 :=
    (explicit_floor_interval hm hn).2 ⟨tStar_hSeq_le hn, lt_tStar_hSeq_succ hn⟩
  exact (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) hr_bounds.1)).2 hr_bounds |>.symm

/-- Explicit integer floor formula for $h(n)$ when $m \ge 1$ and $n \ge 1$. -/
theorem hSeq_eq_intFloor {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (hSeq m n : ℤ) =
      Int.floor (((m : ℝ) - 2 +
        Real.sqrt (((m : ℝ) - 2) ^ 2 + 8 * (m : ℝ) * ((n : ℝ) - 1))) / (2 * (m : ℝ))) := by
  set r : ℝ :=
    ((m : ℝ) - 2 + Real.sqrt (((m : ℝ) - 2) ^ 2 + 8 * (m : ℝ) * ((n : ℝ) - 1))) / (2 * (m : ℝ))
  have hr_bounds : (hSeq m n : ℝ) ≤ r ∧ r < (hSeq m n : ℝ) + 1 :=
    (explicit_floor_interval hm hn).2 ⟨tStar_hSeq_le hn, lt_tStar_hSeq_succ hn⟩
  symm
  exact Int.floor_eq_iff.2 ⟨by exact_mod_cast hr_bounds.1, by exact_mod_cast hr_bounds.2⟩

/-- Explicit natural-number floor formula for $a_{\mathrm{sol}}(n)$ when $m \ge 1$ and $n \ge 1$. -/
theorem aSol_eq_natFloor {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    aSol m n =
      n - Nat.floor (((m : ℝ) - 2 +
        Real.sqrt (((m : ℝ) - 2) ^ 2 + 8 * (m : ℝ) * ((n : ℝ) - 1))) / (2 * (m : ℝ))) := by
  rw [aSol_def, hSeq_eq_natFloor hm hn]

/-- Explicit integer floor formula for $a_{\mathrm{sol}}(n)$ when $m \ge 1$ and $n \ge 1$. -/
theorem aSol_eq_intFloor {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (aSol m n : ℤ) =
      (n : ℤ) - Int.floor (((m : ℝ) - 2 +
        Real.sqrt (((m : ℝ) - 2) ^ 2 + 8 * (m : ℝ) * ((n : ℝ) - 1))) / (2 * (m : ℝ))) := by
  have hle : hSeq m n ≤ n := le_of_lt (hSeq_lt hn)
  rw [aSol_def, Nat.cast_sub hle, hSeq_eq_intFloor hm hn]

end ExplicitFloorFormulas

end Arxiv250600093
