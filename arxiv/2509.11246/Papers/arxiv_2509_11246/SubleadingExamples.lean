module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krystian Gajdzica, Bernhard Heim, Markus
   Neuhauser, "Log-Concavity and Log-Convexity of Restricted Infinite Products",
   arXiv:2509.11246, https://arxiv.org/abs/2509.11246v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11246.Basic
public import Papers.arxiv_2509_11246.Examples

import Mathlib.Tactic.IntervalCases

/-!
# Tail Generating-Series Convolution, Exponential Bounds, and $\tilde{M}_E(n)$ for Example 3

Generating-series factorization over $S = \{1, 3\} \sqcup (S \setminus \{1, 3\})$, tail partition
counts $h_\ell(j)$ and remainder bounds, and exact formulas for the second-largest support
product $\tilde{M}_E(n)$ in Example 3 (2) and (3), under standard Lean axioms.

## Main declarations

- `tailPartitionCount`, `tailPartitionCount_def`, `tailPartitionCount_zero`: tail partition counts
  $h_\ell(j)$ on parts in $S \setminus \{1, 3\}$.
- `restrictedPartitionCount_eq_sum_choose_mul_tail`: binomial convolution expansion of
  $p_{E, \ell}(n)$ for $1, 3 \notin E$ and $f_\ell(1) = 1$.
- `tailPartitionCount_eq_of_seven`, `tailPartitionCount_eq_of_eight`: exact small-$j$ evaluations
  of $h_\ell(j)$ under $7 \notin E$ ($2, 4, 5, 6, 8, 9 \in E$) and $8 \notin E$
  ($2, 4, 5, 6, 7, 9, 10 \in E$).
- `tail_sum_exampleThreePartTwo_mod_zero_bound`,
  `tail_sum_exampleThreePartTwo_subleading_bound`,
  `tail_sum_exampleThreePartThree_mod_zero_bound`,
  `tail_sum_exampleThreePartThree_subleading_bound`: polynomial-exponential upper bounds on tail
  convolution remainders.
- `secondMaxSupportProduct_exampleThreePartTwo`,
  `secondMaxSupportProduct_exampleThreePartThree`: exact evaluations of $\tilde{M}_E(n)$ for
  $n \ge 6$ in Example 3 (2) and (3).

## Source correspondence (`GHN14092025.tex`)

- Section 2.3, Example 3 (2)--(3) (`\label{example13}`, lines 516--670): second-largest support
  products $\tilde{M}_E(n)$ (lines 534--547, 613--620) and generating-series remainder bounds.

## Formalization Notes

None in this module (see `Papers/arxiv_2509_11246/ExampleThree.lean` and
`README.md#formalization-notes` for the subleading and discriminant discrepancies in Example 3).
-/

@[expose] public section

open Filter
open scoped Asymptotics BigOperators Finset Nat PowerSeries Topology

namespace Papers.arxiv_2509_11246

/-! ### 1. Integer cube-vs-exponential bounds -/

private lemma nat_cube_mul_le_three_pow {d M : ℕ} (hd : 7 ≤ d)
    (hbase : d ^ 3 * M ≤ 3 ^ d) : ∀ m, d ≤ m → m ^ 3 * M ≤ 3 ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact hbase
  | @succ m hm ih =>
    have hm7 : 7 ≤ m := hd.trans hm
    have h49 : 49 ≤ m ^ 2 := by nlinarith
    have hcub : 7 * m ^ 2 ≤ m ^ 3 := by nlinarith
    have hstep : (m + 1) ^ 3 ≤ 3 * m ^ 3 := by nlinarith
    calc (m + 1) ^ 3 * M ≤ 3 * (m ^ 3 * M) := by nlinarith
      _ ≤ 3 * 3 ^ m := Nat.mul_le_mul_left 3 ih
      _ = 3 ^ (m + 1) := (pow_succ' 3 m).symm

private lemma nat_cube_mul_six_le_three_pow {d : ℕ} (hd : 7 ≤ d) : d ^ 3 * 6 ≤ 3 ^ d :=
  nat_cube_mul_le_three_pow (by decide) (by decide) d hd

private lemma nat_cube_mul_twelve_le_three_pow {d : ℕ} (hd : 8 ≤ d) : d ^ 3 * 12 ≤ 3 ^ d :=
  nat_cube_mul_le_three_pow (by decide) (by decide) d hd

private lemma nat_cube_mul_twentyEight_le_three_pow {d : ℕ} (hd : 10 ≤ d) :
    d ^ 3 * 28 ≤ 3 ^ d :=
  nat_cube_mul_le_three_pow (by decide) (by decide) d hd

private lemma nat_cube_mul_eightyTwo_le_three_pow {d : ℕ} (hd : 11 ≤ d) :
    d ^ 3 * 82 ≤ 3 ^ d :=
  nat_cube_mul_le_three_pow (by decide) (by decide) d hd

private lemma list_prod_cube_mul_pow_le_three_pow {M k_min : ℕ}
    (hk : 7 ≤ k_min) (hbase : k_min ^ 3 * M ≤ 3 ^ k_min)
    {D : List ℕ} (hD : ∀ d ∈ D, k_min ≤ d) :
    D.prod ^ 3 * M ^ D.length ≤ 3 ^ D.sum := by
  induction D with
  | nil => simp
  | cons d D ih =>
    simp only [List.prod_cons, List.length_cons, List.sum_cons]
    have hd := nat_cube_mul_le_three_pow hk hbase d (hD d List.mem_cons_self)
    have htail := ih fun x hx ↦ hD x (List.mem_cons_of_mem d hx)
    calc (d * D.prod) ^ 3 * M ^ (D.length + 1)
        = (d ^ 3 * M) * (D.prod ^ 3 * M ^ D.length) := by rw [mul_pow, pow_succ]; ring
      _ ≤ 3 ^ d * 3 ^ D.sum := Nat.mul_le_mul hd htail
      _ = 3 ^ (d + D.sum) := (pow_add 3 d D.sum).symm

private lemma nat_lt_of_mul_cube_lt {a b K : ℕ} (hlt : K * a ^ 3 < K * b ^ 3) :
    a < b :=
  (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp (Nat.lt_of_mul_lt_mul_left hlt)

private lemma nat_base_lt_of_singleton_large {m j k_min M L d : ℕ} (hk : 7 ≤ k_min)
    (hbase : k_min ^ 3 * M ≤ 3 ^ k_min) (hjm : j ≤ m)
    (hd : k_min ≤ d) (hdj : d ≤ j) (hL : 3 ^ m < M * L ^ 3) :
    3 ^ ((m - j) / 3) * d < L := by
  refine nat_lt_of_mul_cube_lt (K := M) ?_
  have hpow : 3 * ((m - j) / 3) ≤ m - d := by omega
  calc M * (3 ^ ((m - j) / 3) * d) ^ 3
      = 3 ^ (3 * ((m - j) / 3)) * (d ^ 3 * M) := by rw [mul_pow, ← pow_mul]; ring
    _ ≤ 3 ^ (m - d) * 3 ^ d :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hpow)
          (nat_cube_mul_le_three_pow hk hbase d hd)
    _ = 3 ^ m := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    _ < M * L ^ 3 := hL

private lemma nat_base_lt_of_len_two {m j k_min M L : ℕ} (hk : 7 ≤ k_min)
    (hbase : k_min ^ 3 * M ≤ 3 ^ k_min) (hM : 1 ≤ M) (hjm : j ≤ m)
    {D : List ℕ} (hlen : 2 ≤ D.length) (hD : ∀ d ∈ D, k_min ≤ d) (hsum : D.sum ≤ j)
    (hL : 3 ^ m < M ^ 2 * L ^ 3) :
    3 ^ ((m - j) / 3) * D.prod < L := by
  refine nat_lt_of_mul_cube_lt (K := M ^ 2) ?_
  have hMlen : M ^ 2 ≤ M ^ D.length := Nat.pow_le_pow_right hM hlen
  have hcube := list_prod_cube_mul_pow_le_three_pow hk hbase hD
  have hpow : 3 * ((m - j) / 3) ≤ m - j := by omega
  calc M ^ 2 * (3 ^ ((m - j) / 3) * D.prod) ^ 3
      = 3 ^ (3 * ((m - j) / 3)) * (D.prod ^ 3 * M ^ 2) := by rw [mul_pow, ← pow_mul]; ring
    _ ≤ 3 ^ (m - j) * (D.prod ^ 3 * M ^ D.length) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hpow) (Nat.mul_le_mul_left _ hMlen)
    _ ≤ 3 ^ (m - j) * 3 ^ j :=
        Nat.mul_le_mul_left _ (hcube.trans (Nat.pow_le_pow_right (by decide) hsum))
    _ = 3 ^ m := by rw [← pow_add, Nat.sub_add_cancel hjm]
    _ < M ^ 2 * L ^ 3 := hL

private lemma nat_mul_lt_three_pow_le {a d k L : ℕ} (hd : d < 9) (hk : a + 2 ≤ k)
    (hL : 3 ^ k ≤ L) : 3 ^ a * d < L :=
  (calc 3 ^ a * d < 3 ^ a * 3 ^ 2 := Nat.mul_lt_mul_of_pos_left hd (pow_pos (by decide) _)
    _ = 3 ^ (a + 2) := (pow_add 3 _ _).symm
    _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk).trans_le hL

private lemma nat_base_lt_subleading_seven {q m j : ℕ} (hq : 2 ≤ q) (hj : 10 ≤ j)
    (hjm : j ≤ m) (hm : m ≤ 3 * q + 2) {D : List ℕ} (hne : D ≠ [])
    (hD : ∀ d ∈ D, d = 7 ∨ 10 ≤ d) (hsum : D.sum ≤ j) :
    3 ^ ((m - j) / 3) * D.prod < 3 ^ (q - 2) * 7 := by
  have h3m : 3 ^ m ≤ 6561 * (3 ^ (q - 2)) ^ 3 := by
    have hm_le : m ≤ 3 * (q - 2) + 8 := by omega
    calc 3 ^ m ≤ 3 ^ (3 * (q - 2) + 8) := Nat.pow_le_pow_right (by decide) hm_le
      _ = 6561 * (3 ^ (q - 2)) ^ 3 := by rw [pow_add, mul_comm 3 _, pow_mul]; ring
  rcases D with _ | ⟨d, D'⟩
  · exact absurd rfl hne
  rcases D' with _ | ⟨d₂, D''⟩
  · simp only [List.prod_cons, List.prod_nil, mul_one, List.sum_cons, List.sum_nil, add_zero] at *
    rcases hD d List.mem_cons_self with rfl | hd10
    · exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide) (by omega)) (by decide)
    · refine nat_base_lt_of_singleton_large (M := 28) (by decide)
        (nat_cube_mul_twentyEight_le_three_pow le_rfl) hjm hd10 hsum ?_
      rw [mul_pow, show 28 * ((3 ^ (q - 2)) ^ 3 * 7 ^ 3) = 9604 * (3 ^ (q - 2)) ^ 3 by ring]
      exact h3m.trans_lt (Nat.mul_lt_mul_of_pos_right (by decide) (by positivity))
  · refine nat_base_lt_of_len_two (M := 6) le_rfl (nat_cube_mul_six_le_three_pow le_rfl)
      (by decide) hjm (by simp) (fun x hx ↦ by rcases hD x hx with rfl | hx10 <;> omega)
      hsum ?_
    rw [mul_pow, show 6 ^ 2 * ((3 ^ (q - 2)) ^ 3 * 7 ^ 3) = 12348 * (3 ^ (q - 2)) ^ 3 by ring]
    exact h3m.trans_lt (Nat.mul_lt_mul_of_pos_right (by decide) (by positivity))

private lemma nat_base_lt_subleading_eight {q m j : ℕ} (hq : 2 ≤ q) (hj : 11 ≤ j)
    (hjm : j ≤ m) (hm : m ≤ 3 * q + 2) {D : List ℕ} (hne : D ≠ [])
    (hD : ∀ d ∈ D, d = 8 ∨ 11 ≤ d) (hsum : D.sum ≤ j) :
    3 ^ ((m - j) / 3) * D.prod < 3 ^ (q - 2) * 8 := by
  have h3m : 3 ^ m ≤ 6561 * (3 ^ (q - 2)) ^ 3 := by
    have hm_le : m ≤ 3 * (q - 2) + 8 := by omega
    calc 3 ^ m ≤ 3 ^ (3 * (q - 2) + 8) := Nat.pow_le_pow_right (by decide) hm_le
      _ = 6561 * (3 ^ (q - 2)) ^ 3 := by rw [pow_add, mul_comm 3 _, pow_mul]; ring
  rcases D with _ | ⟨d, D'⟩
  · exact absurd rfl hne
  rcases D' with _ | ⟨d₂, D''⟩
  · simp only [List.prod_cons, List.prod_nil, mul_one, List.sum_cons, List.sum_nil, add_zero] at *
    rcases hD d List.mem_cons_self with rfl | hd11
    · exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide) (by omega)) (by decide)
    · refine nat_base_lt_of_singleton_large (M := 28) (by decide)
        (nat_cube_mul_twentyEight_le_three_pow le_rfl) hjm (by omega) hsum ?_
      rw [mul_pow, show 28 * ((3 ^ (q - 2)) ^ 3 * 8 ^ 3) = 14336 * (3 ^ (q - 2)) ^ 3 by ring]
      exact h3m.trans_lt (Nat.mul_lt_mul_of_pos_right (by decide) (by positivity))
  · refine nat_base_lt_of_len_two (M := 6) le_rfl (nat_cube_mul_six_le_three_pow le_rfl)
      (by decide) hjm (by simp) (fun x hx ↦ by rcases hD x hx with rfl | hx11 <;> omega)
      hsum ?_
    rw [mul_pow, show 6 ^ 2 * ((3 ^ (q - 2)) ^ 3 * 8 ^ 3) = 18432 * (3 ^ (q - 2)) ^ 3 by ring]
    exact h3m.trans_lt (Nat.mul_lt_mul_of_pos_right (by decide) (by positivity))

private lemma nat_base_lt_three_pow_pred_of_mod_zero {q j : ℕ} (hq : 2 ≤ q) (hj : 7 ≤ j)
    (hjn : j ≤ 3 * q) {D : List ℕ} (hne : D ≠ []) (hD : ∀ d ∈ D, d = 7 ∨ d = 8 ∨ 10 ≤ d)
    (hsum : D.sum ≤ j) :
    3 ^ ((3 * q - j) / 3) * D.prod < 3 ^ (q - 1) := by
  have h3q : 3 ^ (3 * q) = 27 * (3 ^ (q - 1)) ^ 3 := by
    have h : 3 * q = 3 * (q - 1) + 3 := by omega
    rw [h, pow_add, mul_comm 3 _, pow_mul]; ring
  rcases D with _ | ⟨d, D'⟩
  · exact absurd rfl hne
  rcases D' with _ | ⟨d₂, D''⟩
  · simp only [List.prod_cons, List.prod_nil, mul_one, List.sum_cons, List.sum_nil, add_zero] at *
    rcases hD d List.mem_cons_self with rfl | rfl | hd10
    · exact nat_mul_lt_three_pow_le (by decide) (by omega) le_rfl
    · exact nat_mul_lt_three_pow_le (by decide) (by omega) le_rfl
    · exact nat_base_lt_of_singleton_large (M := 28) (by decide)
        (nat_cube_mul_twentyEight_le_three_pow le_rfl) hjn hd10 hsum
        (by rw [h3q]; exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity))
  · exact nat_base_lt_of_len_two (M := 6) le_rfl (nat_cube_mul_six_le_three_pow le_rfl)
      (by decide) hjn (by simp) (fun x hx ↦ by rcases hD x hx with rfl | rfl | hx10 <;> omega)
      hsum (by rw [h3q]; exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity))

private lemma nat_base_lt_three_pow_pred_of_mod_one {q j : ℕ} (hq : 2 ≤ q) (hj : 8 ≤ j)
    (hjn : j ≤ 3 * q + 1) {D : List ℕ} (hne : D ≠ []) (hD : ∀ d ∈ D, d = 8 ∨ 11 ≤ d)
    (hsum : D.sum ≤ j) :
    3 ^ ((3 * q + 1 - j) / 3) * D.prod < 3 ^ (q - 1) := by
  have h3q : 3 ^ (3 * q + 1) = 81 * (3 ^ (q - 1)) ^ 3 := by
    have h : 3 * q + 1 = 3 * (q - 1) + 4 := by omega
    rw [h, pow_add, mul_comm 3 _, pow_mul]; ring
  rcases D with _ | ⟨d, D'⟩
  · exact absurd rfl hne
  rcases D' with _ | ⟨d₂, D''⟩
  · simp only [List.prod_cons, List.prod_nil, mul_one, List.sum_cons, List.sum_nil, add_zero] at *
    rcases hD d List.mem_cons_self with rfl | hd11
    · exact nat_mul_lt_three_pow_le (by decide) (by omega) le_rfl
    · exact nat_base_lt_of_singleton_large (M := 82) (by decide)
        (nat_cube_mul_eightyTwo_le_three_pow le_rfl) hjn hd11 hsum
        (by rw [h3q]; exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity))
  · exact nat_base_lt_of_len_two (M := 12) (by decide)
      (nat_cube_mul_twelve_le_three_pow le_rfl) (by decide) hjn (by simp)
      (fun x hx ↦ by rcases hD x hx with rfl | hx11 <;> omega)
      hsum (by rw [h3q]; exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity))

/-! ### 2. Generating-series factorization over $\{1, 3\} \sqcup (S \setminus \{1, 3\})$ -/

/-- Tail partition count $h_\ell(j)$ counting colored partitions of $j$ into allowed parts in
$S \setminus \{1, 3\}$ with color weights $f_\ell$. -/
noncomputable def tailPartitionCount (E : Set ℕ) (f : ℕ → ℕ → ℕ) (ℓ j : ℕ) : ℕ :=
  Combinatorics.weightedPartitionCount ((partSupport E \ {1, 3}).indicator (f ℓ)) j

/-- Definitional unfolding of `tailPartitionCount`. -/
theorem tailPartitionCount_def (E : Set ℕ) (f : ℕ → ℕ → ℕ) (ℓ j : ℕ) :
    tailPartitionCount E f ℓ j =
      Combinatorics.weightedPartitionCount ((partSupport E \ {1, 3}).indicator (f ℓ)) j := rfl

@[simp, grind =]
theorem tailPartitionCount_zero (E : Set ℕ) (f : ℕ → ℕ → ℕ) (ℓ : ℕ) :
    tailPartitionCount E f ℓ 0 = 1 :=
  Combinatorics.weightedPartitionCount_zero _

/-- Convolution expansion when $1, 3 \notin E$ and $f_\ell(1) = 1$:
$p_{E, \ell}(n) = \sum_{j = 0}^n
  \binom{\lfloor (n - j) / 3 \rfloor + f_\ell(3)}{\lfloor (n - j) / 3 \rfloor}\, h_\ell(j)$. -/
theorem restrictedPartitionCount_eq_sum_choose_mul_tail {E : Set ℕ} (h1 : 1 ∉ E) (h3 : 3 ∉ E)
    (f : ℕ → ℕ → ℕ) (ℓ : ℕ) (hf1 : f ℓ 1 = 1) (n : ℕ) :
    restrictedPartitionCount E f ℓ n =
      ∑ j ∈ Finset.range (n + 1),
        Nat.choose ((n - j) / 3 + f ℓ 3) ((n - j) / 3) * tailPartitionCount E f ℓ j := by
  have hind : ∀ m, 1 ≤ m → m ≤ n →
      (partSupport E).indicator (f ℓ) m =
        ({1, 3} : Set ℕ).indicator (f ℓ) m + (partSupport E \ {1, 3}).indicator (f ℓ) m := by
    intro m hm _
    by_cases hm13 : m ∈ ({1, 3} : Set ℕ)
    · have hmE : m ∉ E := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm13
        rcases hm13 with rfl | rfl <;> assumption
      have hmS : m ∈ partSupport E := ⟨hm, hmE⟩
      have hmnot : m ∉ partSupport E \ {1, 3} := fun h ↦ h.2 hm13
      rw [Set.indicator_of_mem hmS, Set.indicator_of_mem hm13,
        Set.indicator_of_notMem hmnot, add_zero]
    · by_cases hmS : m ∈ partSupport E
      · have hmd : m ∈ partSupport E \ {1, 3} := ⟨hmS, hm13⟩
        rw [Set.indicator_of_mem hmS, Set.indicator_of_notMem hm13,
          Set.indicator_of_mem hmd, zero_add]
      · have hmnot : m ∉ partSupport E \ {1, 3} := fun h ↦ hmS h.1
        rw [Set.indicator_of_notMem hmS, Set.indicator_of_notMem hm13,
          Set.indicator_of_notMem hmnot, add_zero]
  rw [restrictedPartitionCount_def, Combinatorics.weightedPartitionCountOn_def,
    Combinatorics.weightedPartitionCount_congr hind, Combinatorics.weightedPartitionCount_add]
  refine Finset.sum_bij (fun ij _ ↦ ij.2)
    (fun ij hij ↦ Finset.mem_range.mpr (by have := Finset.mem_antidiagonal.mp hij; omega))
    (fun ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq ↦ by
      have s₁ := Finset.mem_antidiagonal.mp h₁
      have s₂ := Finset.mem_antidiagonal.mp h₂
      ext <;> simp at heq <;> omega)
    (fun j hj ↦ ⟨(n - j, j), Finset.mem_antidiagonal.mpr (by
      rw [Finset.mem_range] at hj; omega), rfl⟩)
    fun ij hij ↦ ?_
  have hsum : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
  have hij1 : ij.1 = n - ij.2 := by omega
  have h13 : Combinatorics.weightedPartitionCount (({1, 3} : Set ℕ).indicator (f ℓ)) ij.1 =
      Nat.choose (ij.1 / 3 + f ℓ 3) (ij.1 / 3) := by
    rw [← partSupport_oneThreeCompl, ← Combinatorics.weightedPartitionCountOn_def,
      ← restrictedPartitionCount_def,
      restrictedPartitionCount_eq_choose_of_partSupport_eq_one_three partSupport_oneThreeCompl
        f ℓ hf1 ij.1]
  rw [h13, hij1]; rfl

private lemma tailPartitionCount_eq_of_singleton_below {E : Set ℕ} {a N : ℕ}
    (ha2 : 2 ≤ a) (ha3 : a ≠ 3) (haE : a ∉ E) (hN : N < 2 * a) (haN : a ≤ N)
    (hgap : ∀ m, 1 ≤ m → m ≤ N → m ≠ 1 → m ≠ 3 → m ≠ a → m ∈ E)
    (f : ℕ → ℕ → ℕ) (ℓ j : ℕ) (hj : j ≤ N) :
    tailPartitionCount E f ℓ j = if j = 0 then 1 else if j = a then f ℓ a else 0 := by
  have ha0 : a ≠ 0 := by omega
  refine Nat.cast_injective (R := ℤ) ?_
  rw [tailPartitionCount_def]
  have hcoeff := PowerSeries.coeff_weightedPartitionSeries_eq_coeff_prod (R := ℤ)
    ((partSupport E \ {1, 3}).indicator (f ℓ)) (hj.trans (le_refl N))
  rw [PowerSeries.coeff_weightedPartitionSeries] at hcoeff
  have hprod :
      (∏ m ∈ Finset.range N,
          (((PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero)⁻¹ ^
            ((partSupport E \ {1, 3}).indicator (f ℓ) (m + 1)) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)) =
        (((PowerSeries.oneSubXPowUnit ℤ a ha0)⁻¹ ^ f ℓ a : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
    rw [Finset.prod_eq_single (a - 1)]
    · have hsub : a - 1 + 1 = a := Nat.sub_add_cancel (by omega)
      have haS : a ∈ partSupport E \ {1, 3} := ⟨⟨by omega, haE⟩, by simp [ha3, show a ≠ 1 by omega]⟩
      simp only [hsub, Set.indicator_of_mem haS]
    · intro m hm hmne
      have hmN : m < N := Finset.mem_range.mp hm
      have hma : m + 1 ≠ a := by omega
      have hnot : m + 1 ∉ partSupport E \ {1, 3} := by
        rintro ⟨⟨hm1, hmE⟩, hm13⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hm13
        exact hmE (hgap (m + 1) hm1 (by omega) hm13.1 hm13.2 hma)
      rw [Set.indicator_of_notMem hnot, pow_zero, Units.val_one]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  rw [hcoeff, hprod]
  rcases Nat.eq_zero_or_pos (f ℓ a) with hfa | hfa
  · rw [hfa, pow_zero, Units.val_one, PowerSeries.coeff_one]
    by_cases hj0 : j = 0 <;> by_cases hja : j = a <;> simp [hj0, hja, ha0]
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hfa
    have hd_eq : f ℓ a = d + 1 := hd
    rw [hd_eq, Units.val_pow_eq_pow_val, PowerSeries.val_inv_oneSubXPowUnit, ← map_pow,
      PowerSeries.mk_one_pow_eq_mk_choose_add, PowerSeries.coeff_expand]
    by_cases hj0 : j = 0
    · rw [hj0, ite_eq_left (dvd_zero a), PowerSeries.coeff_mk, Nat.zero_div]; simp
    · by_cases hja : j = a
      · rw [hja, ite_eq_left (dvd_refl a), PowerSeries.coeff_mk, Nat.div_self (by omega),
          ite_eq_right ha0, ite_eq_left rfl, Nat.choose_succ_self_right]
      · have hndvd : ¬ a ∣ j := by
          rintro ⟨k, hjk⟩
          rcases k with _ | _ | k
          · simp [hj0] at hjk
          · simp [hja] at hjk
          · nlinarith
        rw [ite_eq_right hndvd, ite_eq_right hj0, ite_eq_right hja]; rfl

/-- Exact tail partition counts for $j \le 9$ under $7 \notin E$ and $2, 4, 5, 6, 8, 9 \in E$. -/
theorem tailPartitionCount_eq_of_seven {E : Set ℕ} (h7 : 7 ∉ E)
    (h2 : 2 ∈ E) (h4 : 4 ∈ E) (h5 : 5 ∈ E) (h6 : 6 ∈ E) (h8 : 8 ∈ E) (h9 : 9 ∈ E)
    (f : ℕ → ℕ → ℕ) (ℓ j : ℕ) (hj : j ≤ 9) :
    tailPartitionCount E f ℓ j = if j = 0 then 1 else if j = 7 then f ℓ 7 else 0 :=
  tailPartitionCount_eq_of_singleton_below (a := 7) (N := 9) (by decide) (by decide) h7 (by decide)
    (by decide) (fun m hm1 hm9 hne1 hne3 hne7 ↦ by interval_cases m <;> simp_all)
    f ℓ j hj

/-- Exact tail partition counts for $j \le 10$ under $8 \notin E$ and
$2, 4, 5, 6, 7, 9, 10 \in E$. -/
theorem tailPartitionCount_eq_of_eight {E : Set ℕ} (h8 : 8 ∉ E)
    (h2 : 2 ∈ E) (h4 : 4 ∈ E) (h5 : 5 ∈ E) (h6 : 6 ∈ E) (h7 : 7 ∈ E) (h9 : 9 ∈ E) (h10 : 10 ∈ E)
    (f : ℕ → ℕ → ℕ) (ℓ j : ℕ) (hj : j ≤ 10) :
    tailPartitionCount E f ℓ j = if j = 0 then 1 else if j = 8 then f ℓ 8 else 0 :=
  tailPartitionCount_eq_of_singleton_below (a := 8) (N := 10) (by decide) (by decide) h8 (by decide)
    (by decide) (fun m hm1 hm10 hne1 hne3 hne8 ↦ by interval_cases m <;> simp_all)
    f ℓ j hj

private lemma list_prod_rpow_natCast_local (L : List ℕ) (x : ℝ) :
    (L.map fun m : ℕ ↦ (m : ℝ) ^ x).prod = ((L.prod : ℕ) : ℝ) ^ x := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons, ih, Nat.cast_mul]
    exact (Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg L.prod)).symm

private lemma choose_add_le_pow_div_factorial_local (q m : ℕ) :
    (Nat.choose (q + m) q : ℝ) ≤ ((m : ℝ) + (q : ℝ)) ^ q / (q.factorial : ℝ) := by
  have hnat : q.factorial * Nat.choose (q + m) q ≤ (q + m) ^ q := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow (q + m) q
  have hr : (q.factorial : ℝ) * (Nat.choose (q + m) q : ℝ) ≤ ((m : ℝ) + (q : ℝ)) ^ q := by
    have hr' : ((q.factorial * Nat.choose (q + m) q : ℕ) : ℝ) ≤ (((q + m) ^ q : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa [add_comm] using hr'
  exact (le_div_iff₀ (by positivity)).mpr (by linarith)

private lemma tail_sum_choose_mul_bound {E : Set ℕ} {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ) {m j₀ L : ℕ} (hj₀ : 1 ≤ j₀) (hL : 2 ≤ L)
    (hbound : ∀ j ∈ Finset.Icc j₀ m, ∀ D : List ℕ, D ≠ [] →
      (∀ d ∈ D, d ∈ partSupport E \ {1, 3}) → D.sum ≤ j →
      3 ^ ((m - j) / 3) * D.prod < L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ℓ, 1 ≤ ℓ →
      (∑ j ∈ Finset.Icc j₀ m,
        (Nat.choose ((m - j) / 3 + f ℓ 3) ((m - j) / 3) : ℝ) *
          (tailPartitionCount E f ℓ j : ℝ)) ≤ C * ((L - 1 : ℕ) : ℝ) ^ Ψ ℓ := by
  classical
  let s : ℕ → Finset ℕ := fun u ↦ u.divisors.filter (· ∈ partSupport E \ {1, 3})
  let coeffK : List ℕ → ℝ := fun K ↦
    if ∀ u ∈ K, (s u).Nonempty then
      (K.map fun u ↦ ((∑ d ∈ s u, d : ℕ) : ℝ) / (u : ℝ)).prod
    else 0
  let Cj : ℕ → ℝ := fun j ↦
    ((1 + (((m - j) / 3 : ℕ) : ℝ)) ^ ((m - j) / 3) / (((m - j) / 3).factorial : ℝ)) *
      ∑ k ∈ Finset.Icc 1 j, (1 / (k.factorial : ℝ)) *
        ∑ K ∈ Combinatorics.posCompositionsOfLength k j, coeffK K
  have hcoeffK_nonneg : ∀ K, 0 ≤ coeffK K := fun K ↦ by
    dsimp only [coeffK]
    split_ifs
    · exact List.prod_nonneg fun x hx ↦ by obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx; positivity
    · exact le_rfl
  have hCj_nonneg : ∀ j, 0 ≤ Cj j := fun j ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (by positivity) (Finset.sum_nonneg fun K _ ↦ hcoeffK_nonneg K))
  refine ⟨∑ j ∈ Finset.Icc j₀ m, Cj j, Finset.sum_nonneg fun j _ ↦ hCj_nonneg j, fun ℓ hℓ ↦ ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hj1 : 1 ≤ j := hj₀.trans (Finset.mem_Icc.mp hj).1
  have hψ : 0 ≤ Ψ ℓ := hf.psi_nonneg hℓ
  have hL1 : (1 : ℝ) ≤ ((L - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ L - 1)
  have hch_bd : (Nat.choose ((m - j) / 3 + f ℓ 3) ((m - j) / 3) : ℝ) ≤
      ((1 + (((m - j) / 3 : ℕ) : ℝ)) ^ ((m - j) / 3) / (((m - j) / 3).factorial : ℝ)) *
        ((3 ^ ((m - j) / 3) : ℕ) : ℝ) ^ Ψ ℓ := by
    have h3_1 : (1 : ℝ) ≤ (3 : ℝ) ^ Ψ ℓ := Real.one_le_rpow (by norm_num) hψ
    have hf3 : (f ℓ 3 : ℝ) ≤ (3 : ℝ) ^ Ψ ℓ := hf.le_rpow hℓ (by decide)
    have hsum : (f ℓ 3 : ℝ) + (((m - j) / 3 : ℕ) : ℝ) ≤
        (1 + (((m - j) / 3 : ℕ) : ℝ)) * (3 : ℝ) ^ Ψ ℓ := by
      have hkm : (((m - j) / 3 : ℕ) : ℝ) ≤ (((m - j) / 3 : ℕ) : ℝ) * (3 : ℝ) ^ Ψ ℓ :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) h3_1
      linarith
    have hr3 : ((3 : ℝ) ^ Ψ ℓ) ^ ((m - j) / 3) = ((3 ^ ((m - j) / 3) : ℕ) : ℝ) ^ Ψ ℓ := by
      rw [← Real.rpow_natCast ((3 : ℝ) ^ Ψ ℓ), ← Real.rpow_mul (by norm_num),
        mul_comm (Ψ ℓ), Real.rpow_mul (by norm_num), Real.rpow_natCast]
      norm_cast
    calc (Nat.choose ((m - j) / 3 + f ℓ 3) ((m - j) / 3) : ℝ)
        ≤ ((f ℓ 3 : ℝ) + (((m - j) / 3 : ℕ) : ℝ)) ^ ((m - j) / 3) /
            (((m - j) / 3).factorial : ℝ) :=
          choose_add_le_pow_div_factorial_local ((m - j) / 3) (f ℓ 3)
      _ ≤ ((1 + (((m - j) / 3 : ℕ) : ℝ)) * (3 : ℝ) ^ Ψ ℓ) ^ ((m - j) / 3) /
            (((m - j) / 3).factorial : ℝ) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hsum _) (by positivity)
      _ = ((1 + (((m - j) / 3 : ℕ) : ℝ)) ^ ((m - j) / 3) / (((m - j) / 3).factorial : ℝ)) *
            ((3 ^ ((m - j) / 3) : ℕ) : ℝ) ^ Ψ ℓ := by
          rw [mul_pow, hr3]; ring
  have htail_eq := Combinatorics.weightedPartitionCount_eq_sum_Icc (K := ℝ)
    ((partSupport E \ {1, 3}).indicator (f ℓ)) hj1
  change (Nat.choose ((m - j) / 3 + f ℓ 3) ((m - j) / 3) : ℝ) *
      (tailPartitionCount E f ℓ j : ℝ) ≤ Cj j * ((L - 1 : ℕ) : ℝ) ^ Ψ ℓ
  rw [tailPartitionCount_def, htail_eq]
  have hu_bd : ∀ u,
      (Combinatorics.weightedDivisorSum ((partSupport E \ {1, 3}).indicator (f ℓ)) u : ℝ) =
        ((∑ d ∈ s u, d * f ℓ d : ℕ) : ℝ) := fun u ↦ by
    rw [Combinatorics.weightedDivisorSum_def,
      Finset.sum_filter (p := fun d ↦ d ∈ partSupport E \ {1, 3})]
    congr 1; refine Finset.sum_congr rfl fun d _ ↦ ?_
    by_cases hdS : d ∈ partSupport E \ {1, 3}
    · rw [ite_eq_left hdS, Set.indicator_of_mem hdS]
    · rw [ite_eq_right hdS, Set.indicator_of_notMem hdS, mul_zero]
  have hsu_bd : ∀ u, (s u).Nonempty →
      (Combinatorics.weightedDivisorSum ((partSupport E \ {1, 3}).indicator (f ℓ)) u : ℝ) /
          (u : ℝ) ≤
        (((∑ d ∈ s u, d : ℕ) : ℝ) / (u : ℝ)) * (((s u).sup id : ℕ) : ℝ) ^ Ψ ℓ := by
    intro u hne
    rw [hu_bd u, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg u)
    rw [Nat.cast_sum, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun d hd ↦ ?_
    have hd_mem := Finset.mem_filter.mp hd
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd_mem.1
    have hd_le : d ≤ (s u).sup id := Finset.le_sup (f := id) hd
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left ((hf.le_rpow hℓ hd1).trans
      (Real.rpow_le_rpow (Nat.cast_nonneg d) (by exact_mod_cast hd_le) hψ)) (Nat.cast_nonneg d)
  have hK_bd : ∀ k ∈ Finset.Icc 1 j, ∀ K ∈ Combinatorics.posCompositionsOfLength k j,
      ((3 ^ ((m - j) / 3) : ℕ) : ℝ) ^ Ψ ℓ *
        (K.map fun u ↦ (Combinatorics.weightedDivisorSum
          ((partSupport E \ {1, 3}).indicator (f ℓ)) u : ℝ) / (u : ℝ)).prod ≤
        coeffK K * ((L - 1 : ℕ) : ℝ) ^ Ψ ℓ := by
    intro k hk K hK
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hK_spec := Combinatorics.mem_posCompositionsOfLength_iff.mp hK
    by_cases hall : ∀ u ∈ K, (s u).Nonempty
    · have hprod_le : (K.map fun u ↦ (Combinatorics.weightedDivisorSum
          ((partSupport E \ {1, 3}).indicator (f ℓ)) u : ℝ) / (u : ℝ)).prod ≤
          (K.map fun u ↦ (((∑ d ∈ s u, d : ℕ) : ℝ) / (u : ℝ)) *
            (((s u).sup id : ℕ) : ℝ) ^ Ψ ℓ).prod := by
        clear hK_spec hK hk hk1
        induction K with
        | nil => simp
        | cons u K' ih =>
          simp only [List.map_cons, List.prod_cons]
          exact mul_le_mul (hsu_bd u (hall u List.mem_cons_self))
            (ih fun x hx ↦ hall x (List.mem_cons_of_mem u hx))
            (List.prod_nonneg fun x hx ↦ by
              obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; positivity)
            (mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      have hsplit : (K.map fun u ↦ (((∑ d ∈ s u, d : ℕ) : ℝ) / (u : ℝ)) *
            (((s u).sup id : ℕ) : ℝ) ^ Ψ ℓ).prod =
          coeffK K * (((K.map fun u ↦ (s u).sup id).prod : ℕ) : ℝ) ^ Ψ ℓ := by
        dsimp only [coeffK]; rw [ite_eq_left hall]
        have hmul : ∀ L : List ℕ, (L.map fun u ↦ ((((∑ d ∈ s u, d : ℕ) : ℝ) / (u : ℝ)) *
              (((s u).sup id : ℕ) : ℝ) ^ Ψ ℓ)).prod =
            (L.map fun u ↦ ((∑ d ∈ s u, d : ℕ) : ℝ) / (u : ℝ)).prod *
              (L.map fun u ↦ (((s u).sup id : ℕ) : ℝ) ^ Ψ ℓ).prod := fun L ↦ by
          induction L with
          | nil => simp
          | cons a L ihL => simp only [List.map_cons, List.prod_cons, ihL]; ring
        have hmap : (K.map fun u ↦ (((s u).sup id : ℕ) : ℝ) ^ Ψ ℓ) =
            (K.map fun u ↦ (s u).sup id).map (fun d : ℕ ↦ (d : ℝ) ^ Ψ ℓ) := by
          simp [List.map_map]
        rw [hmul, hmap, list_prod_rpow_natCast_local]
      let D := K.map fun u ↦ (s u).sup id
      have hDne : D ≠ [] := by
        intro hemp
        have hlen := congrArg List.length hemp
        simp [D, hK_spec.1] at hlen; omega
      have hDmem : ∀ d ∈ D, d ∈ partSupport E \ {1, 3} := fun d hd ↦ by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hd
        obtain ⟨d₀, hd₀, heq⟩ := Finset.exists_mem_eq_sup (s u) (hall u hu) id
        have : (s u).sup id ∈ s u := heq ▸ hd₀
        exact (Finset.mem_filter.mp this).2
      have hDsum : D.sum ≤ j := by
        rw [← hK_spec.2.2]
        dsimp only [D]
        clear hprod_le hsplit hDne hDmem hK_spec hall hk1 hk hK
        induction K with
        | nil => simp
        | cons u K' ih =>
          simp only [List.map_cons, List.sum_cons]
          have hsup_le : (s u).sup id ≤ u := by
            rcases Nat.eq_zero_or_pos u with rfl | hpos
            · simp [s]
            · exact Finset.sup_le fun d hd ↦
                Nat.le_of_dvd hpos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1)
          exact Nat.add_le_add hsup_le ih
      have hlt := hbound j hj D hDne hDmem hDsum
      have hle_nat : 3 ^ ((m - j) / 3) * D.prod ≤ L - 1 := by omega
      have hrpow_le : ((3 ^ ((m - j) / 3) : ℕ) : ℝ) ^ Ψ ℓ * ((D.prod : ℕ) : ℝ) ^ Ψ ℓ ≤
          ((L - 1 : ℕ) : ℝ) ^ Ψ ℓ := by
        rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← Nat.cast_mul]
        exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hle_nat) hψ
      calc ((3 ^ ((m - j) / 3) : ℕ) : ℝ) ^ Ψ ℓ *
            (K.map fun u ↦ (Combinatorics.weightedDivisorSum
              ((partSupport E \ {1, 3}).indicator (f ℓ)) u : ℝ) / (u : ℝ)).prod
          ≤ ((3 ^ ((m - j) / 3) : ℕ) : ℝ) ^ Ψ ℓ *
              (coeffK K * ((D.prod : ℕ) : ℝ) ^ Ψ ℓ) :=
            mul_le_mul_of_nonneg_left (hprod_le.trans_eq hsplit) (by positivity)
        _ = coeffK K * (((3 ^ ((m - j) / 3) : ℕ) : ℝ) ^ Ψ ℓ * ((D.prod : ℕ) : ℝ) ^ Ψ ℓ) := by ring
        _ ≤ coeffK K * ((L - 1 : ℕ) : ℝ) ^ Ψ ℓ :=
            mul_le_mul_of_nonneg_left hrpow_le (hcoeffK_nonneg K)
    · push Not at hall
      obtain ⟨u, hu, hu_empty⟩ := hall
      have h0 : (Combinatorics.weightedDivisorSum
          ((partSupport E \ {1, 3}).indicator (f ℓ)) u : ℝ) / (u : ℝ) = 0 := by
        rw [hu_bd, hu_empty, Finset.sum_empty, Nat.cast_zero, zero_div]
      have hprod0 : (K.map fun v ↦ (Combinatorics.weightedDivisorSum
          ((partSupport E \ {1, 3}).indicator (f ℓ)) v : ℝ) / (v : ℝ)).prod = 0 :=
        List.prod_eq_zero (List.mem_map.mpr ⟨u, hu, h0⟩)
      rw [hprod0, mul_zero]
      exact mul_nonneg (hcoeffK_nonneg K) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  let T : List ℕ → ℝ := fun K ↦
    (K.map fun u ↦ (Combinatorics.weightedDivisorSum
      ((partSupport E \ {1, 3}).indicator (f ℓ)) u : ℝ) / (u : ℝ)).prod
  have hT_nonneg : ∀ K, 0 ≤ T K := fun K ↦
    List.prod_nonneg fun x hx ↦ by obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx; positivity
  let c3 : ℝ := ((3 ^ ((m - j) / 3) : ℕ) : ℝ) ^ Ψ ℓ
  let cL : ℝ := ((L - 1 : ℕ) : ℝ) ^ Ψ ℓ
  let pre : ℝ := (1 + (((m - j) / 3 : ℕ) : ℝ)) ^ ((m - j) / 3) / (((m - j) / 3).factorial : ℝ)
  have hpre : 0 ≤ pre := by dsimp only [pre]; positivity
  calc (Nat.choose ((m - j) / 3 + f ℓ 3) ((m - j) / 3) : ℝ) *
        ∑ k ∈ Finset.Icc 1 j, (1 / (k.factorial : ℝ)) *
          ∑ K ∈ Combinatorics.posCompositionsOfLength k j, T K
      ≤ (pre * c3) *
          ∑ k ∈ Finset.Icc 1 j, (1 / (k.factorial : ℝ)) *
            ∑ K ∈ Combinatorics.posCompositionsOfLength k j, T K :=
        mul_le_mul_of_nonneg_right hch_bd (Finset.sum_nonneg fun _ _ ↦
          mul_nonneg (by positivity) (Finset.sum_nonneg fun K _ ↦ hT_nonneg K))
    _ = pre * ∑ k ∈ Finset.Icc 1 j, (1 / (k.factorial : ℝ)) *
          ∑ K ∈ Combinatorics.posCompositionsOfLength k j, (c3 * T K) := by
        rw [mul_assoc, Finset.mul_sum]
        refine congrArg (pre * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
        rw [mul_left_comm, Finset.mul_sum]
    _ ≤ pre * ∑ k ∈ Finset.Icc 1 j, (1 / (k.factorial : ℝ)) *
          ∑ K ∈ Combinatorics.posCompositionsOfLength k j, (coeffK K * cL) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun K hK ↦ hK_bd k hk K hK) (by positivity))
          hpre
    _ = Cj j * cL := by
        have hpull :
            (∑ k ∈ Finset.Icc 1 j, (1 / (k.factorial : ℝ)) *
              ∑ K ∈ Combinatorics.posCompositionsOfLength k j, coeffK K * cL) =
            (∑ k ∈ Finset.Icc 1 j, (1 / (k.factorial : ℝ)) *
              ∑ K ∈ Combinatorics.posCompositionsOfLength k j, coeffK K) * cL := by
          simp_rw [← Finset.sum_mul, ← mul_assoc]; rw [← Finset.sum_mul]
        rw [hpull, ← mul_assoc]

private lemma list_sum_ge_of_ne_single {a b : ℕ} (ha : a ≤ b) (hb2 : b ≤ 2 * a) {D : List ℕ}
    (hne0 : D ≠ []) (hnea : D ≠ [a]) (hD : ∀ d ∈ D, d = a ∨ b ≤ d) : b ≤ D.sum := by
  rcases D with _ | ⟨d, D'⟩
  · exact absurd rfl hne0
  rcases D' with _ | ⟨d₂, D''⟩
  · simp only [List.sum_cons, List.sum_nil, add_zero]
    exact (hD d List.mem_cons_self).elim (fun h ↦ absurd (by subst h; rfl) hnea) id
  · have hd₁ : a ≤ d := (hD d List.mem_cons_self).elim (fun h ↦ h.symm.le) (fun h ↦ ha.trans h)
    have hd₂ : a ≤ d₂ :=
      (hD d₂ (List.mem_cons_of_mem d List.mem_cons_self)).elim
        (fun h ↦ h.symm.le) (fun h ↦ ha.trans h)
    simp only [List.sum_cons]; omega

/-- Tail remainder bound for Example 3 (2) when $m \ge 6$ and $m \equiv 0 \pmod 3$. -/
theorem tail_sum_exampleThreePartTwo_mod_zero_bound {E : Set ℕ} {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ)
    (h2 : 2 ∈ E) (h4 : 4 ∈ E) (h5 : 5 ∈ E) (h6 : 6 ∈ E) (h8 : 8 ∈ E) (h9 : 9 ∈ E)
    {m : ℕ} (hm : 6 ≤ m) (hmod : m % 3 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ℓ, 1 ≤ ℓ →
      (∑ j ∈ Finset.Icc 7 m,
        (Nat.choose ((m - j) / 3 + f ℓ 3) ((m - j) / 3) : ℝ) *
          (tailPartitionCount E f ℓ j : ℝ)) ≤
        C * ((3 ^ (m / 3 - 1) - 1 : ℕ) : ℝ) ^ Ψ ℓ := by
  refine tail_sum_choose_mul_bound hf (m := m) (j₀ := 7) (L := 3 ^ (m / 3 - 1)) (by decide)
    (le_trans (by decide) (Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ m / 3 - 1)))
    fun j hj D hne hD hsum ↦ ?_
  have hj7 : 7 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
  have hDpart : ∀ d ∈ D, d = 7 ∨ d = 8 ∨ 10 ≤ d := fun d hd ↦ by
    obtain ⟨⟨hd1, hdE⟩, hd13⟩ := hD d hd
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hd13
    rcases lt_or_ge d 10 with hd10 | hd10
    · interval_cases d <;> simp_all
    · exact Or.inr (Or.inr hd10)
  have hmq : m = 3 * (m / 3) := by omega
  have hlt := nat_base_lt_three_pow_pred_of_mod_zero (q := m / 3) (j := j)
    (by omega) hj7 (by omega) hne hDpart hsum
  rwa [← hmq] at hlt

/-- Subleading tail remainder bound for Example 3 (2) relative to base $7 \cdot 3^{q - 2}$. -/
theorem tail_sum_exampleThreePartTwo_subleading_bound {E : Set ℕ} {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ)
    (h2 : 2 ∈ E) (h4 : 4 ∈ E) (h5 : 5 ∈ E) (h6 : 6 ∈ E) (h8 : 8 ∈ E) (h9 : 9 ∈ E)
    {q m j₀ : ℕ} (hq : 2 ≤ q) (hm : m ≤ 3 * q + 2)
    (hj₀ : 10 ≤ j₀ ∨ (j₀ = 7 ∧ m = 3 * q)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ℓ, 1 ≤ ℓ →
      (∑ j ∈ Finset.Icc j₀ m,
        (Nat.choose ((m - j) / 3 + f ℓ 3) ((m - j) / 3) : ℝ) *
          (tailPartitionCount E f ℓ j : ℝ)) ≤
        C * ((7 * 3 ^ (q - 2) - 1 : ℕ) : ℝ) ^ Ψ ℓ := by
  refine tail_sum_choose_mul_bound hf (m := m) (j₀ := j₀) (L := 7 * 3 ^ (q - 2))
    (by rcases hj₀ with h | ⟨rfl, _⟩ <;> omega)
    (le_trans (by decide) (Nat.le_mul_of_pos_right 7 (pow_pos (by decide) _)))
    fun j hj D hne hD hsum ↦ ?_
  have hj_lo : j₀ ≤ j := (Finset.mem_Icc.mp hj).1
  have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
  have hDpart : ∀ d ∈ D, d = 7 ∨ 10 ≤ d := fun d hd ↦ by
    obtain ⟨⟨hd1, hdE⟩, hd13⟩ := hD d hd
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hd13
    rcases lt_or_ge d 10 with hd10 | hd10
    · interval_cases d <;> simp_all
    · exact Or.inr hd10
  rw [mul_comm 7 (3 ^ (q - 2))]
  by_cases hD7 : D = [7]
  · have hmj : (m - j) / 3 ≤ q - 3 := by
      rcases hj₀ with h10 | ⟨rfl, rfl⟩
      · omega
      · have hq3 : 3 ≤ q := by omega
        omega
    have hq3 : 1 ≤ q - 2 := by
      rcases hj₀ with h10 | ⟨rfl, rfl⟩ <;> omega
    calc 3 ^ ((m - j) / 3) * D.prod = 3 ^ ((m - j) / 3) * 7 := by rw [hD7]; simp
      _ ≤ 3 ^ (q - 3) * 7 := Nat.mul_le_mul_right 7 (Nat.pow_le_pow_right (by decide) hmj)
      _ < 3 ^ (q - 2) * 7 :=
          Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide) (by omega)) (by decide)
  · have hD10 : 10 ≤ D.sum :=
      list_sum_ge_of_ne_single (by decide) (by decide) hne hD7 hDpart
    have hlt := nat_base_lt_subleading_seven hq hD10 (hsum.trans hjm) hm hne hDpart le_rfl
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))) hlt

/-- Tail remainder bound for Example 3 (3) when $m \ge 6$ and $m \not\equiv 2 \pmod 3$. -/
theorem tail_sum_exampleThreePartThree_mod_zero_bound {E : Set ℕ} {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ)
    (h2 : 2 ∈ E) (h4 : 4 ∈ E) (h5 : 5 ∈ E) (h6 : 6 ∈ E) (h7 : 7 ∈ E) (h9 : 9 ∈ E) (h10 : 10 ∈ E)
    {m : ℕ} (hm : 6 ≤ m) (hmod : m % 3 = 0 ∨ m % 3 = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ℓ, 1 ≤ ℓ →
      (∑ j ∈ Finset.Icc 8 m,
        (Nat.choose ((m - j) / 3 + f ℓ 3) ((m - j) / 3) : ℝ) *
          (tailPartitionCount E f ℓ j : ℝ)) ≤
        C * ((3 ^ (m / 3 - 1) - 1 : ℕ) : ℝ) ^ Ψ ℓ := by
  refine tail_sum_choose_mul_bound hf (m := m) (j₀ := 8) (L := 3 ^ (m / 3 - 1)) (by decide)
    (le_trans (by decide) (Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ m / 3 - 1)))
    fun j hj D hne hD hsum ↦ ?_
  have hj8 : 8 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
  have hDpart : ∀ d ∈ D, d = 8 ∨ 11 ≤ d := fun d hd ↦ by
    obtain ⟨⟨hd1, hdE⟩, hd13⟩ := hD d hd
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hd13
    rcases lt_or_ge d 11 with hd11 | hd11
    · interval_cases d <;> simp_all
    · exact Or.inr hd11
  rcases hmod with h0 | h1'
  · have hmq : m = 3 * (m / 3) := by omega
    have hlt := nat_base_lt_three_pow_pred_of_mod_zero (q := m / 3) (j := j)
      (by omega) (by omega) (by omega) hne (fun d hd ↦ by
        rcases hDpart d hd with rfl | h11
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (by omega))) hsum
    rwa [← hmq] at hlt
  · have hmq : m = 3 * (m / 3) + 1 := by omega
    have hlt := nat_base_lt_three_pow_pred_of_mod_one (q := m / 3) (j := j)
      (by omega) hj8 (by omega) hne hDpart hsum
    rwa [← hmq] at hlt

/-- Subleading tail remainder bound for Example 3 (3) relative to base $8 \cdot 3^{q - 2}$. -/
theorem tail_sum_exampleThreePartThree_subleading_bound {E : Set ℕ} {f : ℕ → ℕ → ℕ} {Φ Ψ : ℕ → ℝ}
    (hf : IsNormalizedWeightFamily f Φ Ψ)
    (h2 : 2 ∈ E) (h4 : 4 ∈ E) (h5 : 5 ∈ E) (h6 : 6 ∈ E) (h7 : 7 ∈ E) (h9 : 9 ∈ E) (h10 : 10 ∈ E)
    {q m j₀ : ℕ} (hq : 2 ≤ q) (hm : m ≤ 3 * q + 2)
    (hj₀ : 11 ≤ j₀ ∨ (j₀ = 8 ∧ m ≤ 3 * q + 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ℓ, 1 ≤ ℓ →
      (∑ j ∈ Finset.Icc j₀ m,
        (Nat.choose ((m - j) / 3 + f ℓ 3) ((m - j) / 3) : ℝ) *
          (tailPartitionCount E f ℓ j : ℝ)) ≤
        C * ((8 * 3 ^ (q - 2) - 1 : ℕ) : ℝ) ^ Ψ ℓ := by
  refine tail_sum_choose_mul_bound hf (m := m) (j₀ := j₀) (L := 8 * 3 ^ (q - 2))
    (by rcases hj₀ with h | ⟨rfl, _⟩ <;> omega)
    (le_trans (by decide) (Nat.le_mul_of_pos_right 8 (pow_pos (by decide) _)))
    fun j hj D hne hD hsum ↦ ?_
  have hj_lo : j₀ ≤ j := (Finset.mem_Icc.mp hj).1
  have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
  have hDpart : ∀ d ∈ D, d = 8 ∨ 11 ≤ d := fun d hd ↦ by
    obtain ⟨⟨hd1, hdE⟩, hd13⟩ := hD d hd
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hd13
    rcases lt_or_ge d 11 with hd11 | hd11
    · interval_cases d <;> simp_all
    · exact Or.inr hd11
  rw [mul_comm 8 (3 ^ (q - 2))]
  by_cases hD8 : D = [8]
  · have hmj : (m - j) / 3 ≤ q - 3 := by
      rcases hj₀ with h11 | ⟨rfl, hm1⟩ <;> omega
    have hq3 : 1 ≤ q - 2 := by
      rcases hj₀ with h11 | ⟨rfl, hm1⟩ <;> omega
    calc 3 ^ ((m - j) / 3) * D.prod = 3 ^ ((m - j) / 3) * 8 := by rw [hD8]; simp
      _ ≤ 3 ^ (q - 3) * 8 := Nat.mul_le_mul_right 8 (Nat.pow_le_pow_right (by decide) hmj)
      _ < 3 ^ (q - 2) * 8 :=
          Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide) (by omega)) (by decide)
  · have hD11 : 11 ≤ D.sum :=
      list_sum_ge_of_ne_single (by decide) (by decide) hne hD8 hDpart
    have hlt := nat_base_lt_subleading_eight hq hD11 (hsum.trans hjm) hm hne hDpart le_rfl
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))) hlt

/-! ### 3. Second-largest support products for Example 3 (2)--(3) -/

private lemma prod_filter_split_one_three (K : List ℕ) :
    K.prod = 3 ^ K.count 3 * (K.filter fun d ↦ decide (d ≠ 1 ∧ d ≠ 3)).prod ∧
      K.count 1 + 3 * K.count 3 + (K.filter fun d ↦ decide (d ≠ 1 ∧ d ≠ 3)).sum = K.sum := by
  induction K with
  | nil => simp
  | cons a K ih =>
    rcases eq_or_ne a 1 with rfl | ha1
    · rw [List.filter_cons, List.prod_cons, List.sum_cons, List.count_cons, List.count_cons]
      have hp : decide ((1 : ℕ) ≠ 1 ∧ (1 : ℕ) ≠ 3) = false := by decide
      have hb3 : ((1 : ℕ) == 3) = false := by decide
      simp only [hp, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hb3, Nat.add_zero, one_mul,
        ih.1]
      exact ⟨trivial, by omega⟩
    · rcases eq_or_ne a 3 with rfl | ha3
      · rw [List.filter_cons, List.prod_cons, List.sum_cons, List.count_cons, List.count_cons]
        have hp : decide ((3 : ℕ) ≠ 1 ∧ (3 : ℕ) ≠ 3) = false := by decide
        have hb1 : ((3 : ℕ) == 1) = false := by decide
        simp only [hp, Bool.false_eq_true, ↓reduceIte, hb1, beq_self_eq_true, Nat.add_zero,
          pow_succ', ih.1]
        exact ⟨by ring, by omega⟩
      · rw [List.filter_cons, List.prod_cons, List.sum_cons, List.count_cons, List.count_cons]
        have hp : decide (a ≠ 1 ∧ a ≠ 3) = true := decide_eq_true ⟨ha1, ha3⟩
        have hb1 : (a == 1) = false := beq_false_of_ne ha1
        have hb3 : (a == 3) = false := beq_false_of_ne ha3
        simp only [hp, ↓reduceIte, hb1, hb3, Bool.false_eq_true, Nat.add_zero, List.prod_cons,
          List.sum_cons, ih.1]
        exact ⟨by ring, by omega⟩

private lemma supportComposition_filter_bound {E : Set ℕ} (h1 : 1 ∉ E) (h3 : 3 ∉ E)
    (h2 : 2 ∈ E) (h4 : 4 ∈ E) (h5 : 5 ∈ E) {n : ℕ} {K : List ℕ}
    (hK : K ∈ supportCompositions E n) :
    let D := K.filter fun d ↦ decide (d ≠ 1 ∧ d ≠ 3)
    (∀ d ∈ D, d ∈ partSupport E \ {1, 3}) ∧ D.sum ≤ n ∧
      K.prod ≤ 3 ^ ((n - D.sum) / 3) * D.prod ∧
      (D = [] → K.prod ≠ maxSupportProduct E n → K.prod ≤ 3 ^ (n / 3 - 1)) := by
  intro D
  obtain ⟨hsplit_p, hsplit_s⟩ := prod_filter_split_one_three K
  have hK_mem := mem_supportCompositions_iff.mp hK
  have hsum : K.count 1 + 3 * K.count 3 + D.sum = n := hsplit_s.trans hK_mem.1
  have hD : ∀ d ∈ D, d ∈ partSupport E \ {1, 3} := fun d hd ↦ by
    obtain ⟨hdK, hdp⟩ := List.mem_filter.mp hd
    rw [decide_eq_true_iff] at hdp
    exact ⟨hK_mem.2 d hdK, by simp [hdp.1, hdp.2]⟩
  have hprod_le : K.prod ≤ 3 ^ ((n - D.sum) / 3) * D.prod := by
    rw [hsplit_p]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨hD, by omega, hprod_le, fun hD0 hne ↦ ?_⟩
  have hD0' : K.filter (fun d ↦ decide (d ≠ 1 ∧ d ≠ 3)) = [] := hD0
  rw [hD0', List.prod_nil, mul_one] at hsplit_p
  rw [maxSupportProduct_eq_three_pow_of_mem_two_four_five h1 h3 h2 h4 h5] at hne
  have hc3_le : K.count 3 ≤ n / 3 := by rw [hD0, List.sum_nil, add_zero] at hsum; omega
  have hc3_ne : K.count 3 ≠ n / 3 := fun hc ↦ hne (by rw [hsplit_p, hc])
  rw [hsplit_p]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private lemma mem_supportCompositions_of_mem {E : Set ℕ} {n : ℕ} {K : List ℕ}
    (hsum : K.sum = n) (hmem : ∀ m ∈ K, m ∈ partSupport E) : K ∈ supportCompositions E n :=
  mem_supportCompositions_iff.mpr ⟨hsum, hmem⟩

private lemma secondMaxSupportProduct_eq_three_pow_pred_of_mod_zero {E : Set ℕ}
    (h1 : 1 ∉ E) (h3 : 3 ∉ E) (h2 : 2 ∈ E) (h4 : 4 ∈ E) (h5 : 5 ∈ E) (h6 : 6 ∈ E) (h9 : 9 ∈ E)
    {n : ℕ} (hn : 6 ≤ n) (hmod : n % 3 = 0) :
    secondMaxSupportProduct E n = 3 ^ (n / 3 - 1) := by
  have hM : maxSupportProduct E n = 3 ^ (n / 3) :=
    maxSupportProduct_eq_three_pow_of_mem_two_four_five h1 h3 h2 h4 h5 n
  refine le_antisymm ?_ ?_
  · rw [secondMaxSupportProduct_def]
    refine Finset.sup_le fun K hK ↦ ?_
    obtain ⟨hKS, hne⟩ := Finset.mem_filter.mp hK
    obtain ⟨hD, _, hprod_le, hnil⟩ := supportComposition_filter_bound h1 h3 h2 h4 h5 hKS
    set D := K.filter fun d ↦ decide (d ≠ 1 ∧ d ≠ 3)
    by_cases hD0 : D = []
    · exact hnil hD0 hne
    · have hDpart : ∀ d ∈ D, d = 7 ∨ d = 8 ∨ 10 ≤ d := fun d hd ↦ by
        obtain ⟨⟨hd1, hdE⟩, hd13⟩ := hD d hd
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hd13
        rcases lt_or_ge d 10 with hd10 | hd10
        · interval_cases d <;> simp_all
        · exact Or.inr (Or.inr hd10)
      obtain ⟨d₀, hd₀⟩ := List.exists_mem_of_ne_nil D hD0
      have hd₀7 : 7 ≤ D.sum := by
        have h7 : 7 ≤ d₀ := by rcases hDpart d₀ hd₀ with rfl | rfl | hd10 <;> omega
        exact h7.trans (List.single_le_sum (fun _ _ ↦ Nat.zero_le _) d₀ hd₀)
      set q := n / 3
      have hnq : n = 3 * q := by omega
      have hlt := nat_base_lt_three_pow_pred_of_mod_zero (q := q) (j := D.sum)
        (by omega) hd₀7 (by omega) hD0 hDpart le_rfl
      rw [← hnq] at hlt
      exact (hprod_le.trans_lt hlt).le
  · let K₀ := [1, 1, 1] ++ List.replicate (n / 3 - 1) 3
    have hK₀ : K₀ ∈ supportCompositions E n :=
      mem_supportCompositions_of_mem (by simp [K₀]; omega) fun x hx ↦ by
        rcases List.mem_append.mp hx with hx1 | hx3
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1
          rcases hx1 with rfl | rfl | rfl <;> exact one_mem_partSupport h1
        · rw [List.eq_of_mem_replicate hx3]; exact ⟨by decide, h3⟩
    have hprod₀ : K₀.prod = 3 ^ (n / 3 - 1) := by simp [K₀]
    have hne₀ : K₀.prod ≠ maxSupportProduct E n := by
      rw [hprod₀, hM]; exact ne_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
    exact hprod₀ ▸ prod_le_secondMaxSupportProduct_of_ne hK₀ hne₀

/-- Exact value of $\tilde{M}_E(n)$ for $n \ge 6$ in Example 3 (2) ($1, 3, 7 \notin E$ and
$2, 4, 5, 6, 8, 9 \in E$). -/
theorem secondMaxSupportProduct_exampleThreePartTwo {E : Set ℕ}
    (h1 : 1 ∉ E) (h3 : 3 ∉ E) (h7 : 7 ∉ E)
    (h2 : 2 ∈ E) (h4 : 4 ∈ E) (h5 : 5 ∈ E) (h6 : 6 ∈ E) (h8 : 8 ∈ E) (h9 : 9 ∈ E)
    {n : ℕ} (hn : 6 ≤ n) :
    secondMaxSupportProduct E n =
      if n % 3 = 0 then 3 ^ (n / 3 - 1)
      else if n % 3 = 1 then 7 * 3 ^ ((n - 7) / 3)
      else 7 * 3 ^ ((n - 8) / 3) := by
  have hM : maxSupportProduct E n = 3 ^ (n / 3) :=
    maxSupportProduct_eq_three_pow_of_mem_two_four_five h1 h3 h2 h4 h5 n
  have h7S : 7 ∈ partSupport E := ⟨by decide, h7⟩
  have h3S : 3 ∈ partSupport E := ⟨by decide, h3⟩
  have h1S : 1 ∈ partSupport E := one_mem_partSupport h1
  have h_upper : ∀ {K : List ℕ}, K ∈ supportCompositions E n → K.prod ≠ maxSupportProduct E n →
      K.filter (fun d ↦ decide (d ≠ 1 ∧ d ≠ 3)) ≠ [7] →
      K.prod ≤ 7 * 3 ^ (n / 3 - 2) := fun {K} hKS hne hD7 ↦ by
    obtain ⟨hD, hDsum, hprod_le, hnil⟩ := supportComposition_filter_bound h1 h3 h2 h4 h5 hKS
    set D := K.filter fun d ↦ decide (d ≠ 1 ∧ d ≠ 3)
    by_cases hD0 : D = []
    · calc K.prod ≤ 3 ^ (n / 3 - 1) := hnil hD0 hne
        _ = 3 * 3 ^ (n / 3 - 2) := by
            rw [show n / 3 - 1 = (n / 3 - 2) + 1 by omega, pow_succ']
        _ ≤ 7 * 3 ^ (n / 3 - 2) := Nat.mul_le_mul_right _ (by decide)
    · have hDpart : ∀ d ∈ D, d = 7 ∨ 10 ≤ d := fun d hd ↦ by
        obtain ⟨⟨hd1, hdE⟩, hd13⟩ := hD d hd
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hd13
        rcases lt_or_ge d 10 with hd10 | hd10
        · interval_cases d <;> simp_all
        · exact Or.inr hd10
      have hD10 : 10 ≤ D.sum := list_sum_ge_of_ne_single (by decide) (by decide) hD0 hD7 hDpart
      have hlt := nat_base_lt_subleading_seven (q := n / 3) (m := n) (j := D.sum)
        (by omega) hD10 hDsum (by omega) hD0 hDpart le_rfl
      rw [mul_comm (3 ^ (n / 3 - 2)) 7] at hlt
      exact (hprod_le.trans_lt hlt).le
  have hmod3 : n % 3 < 3 := Nat.mod_lt n (by decide)
  interval_cases hmod : n % 3
  · rw [ite_eq_left rfl]
    exact secondMaxSupportProduct_eq_three_pow_pred_of_mod_zero h1 h3 h2 h4 h5 h6 h9 hn hmod
  · rw [ite_eq_right (by omega), ite_eq_left rfl]
    refine le_antisymm ?_ ?_
    · rw [secondMaxSupportProduct_def]
      refine Finset.sup_le fun K hK ↦ ?_
      obtain ⟨hKS, hne⟩ := Finset.mem_filter.mp hK
      by_cases hD7 : K.filter (fun d ↦ decide (d ≠ 1 ∧ d ≠ 3)) = [7]
      · obtain ⟨_, _, hprod_le, _⟩ := supportComposition_filter_bound h1 h3 h2 h4 h5 hKS
        rw [hD7] at hprod_le
        simpa [mul_comm] using hprod_le
      · rw [show (n - 7) / 3 = n / 3 - 2 by omega]
        exact h_upper hKS hne hD7
    · let K₀ := 7 :: List.replicate ((n - 7) / 3) 3
      have hK₀ : K₀ ∈ supportCompositions E n :=
        mem_supportCompositions_of_mem (by simp [K₀]; omega) fun x hx ↦ by
          rcases List.mem_cons.mp hx with rfl | hx3
          · exact h7S
          · rw [List.eq_of_mem_replicate hx3]; exact h3S
      have hprod₀ : K₀.prod = 7 * 3 ^ ((n - 7) / 3) := by simp [K₀]
      have hne₀ : K₀.prod ≠ maxSupportProduct E n := by
        rw [hprod₀, hM, show n / 3 = 2 + (n - 7) / 3 by omega, pow_add]
        exact ne_of_lt (Nat.mul_lt_mul_of_pos_right (by decide : 7 < 3 ^ 2) (by positivity))
      exact hprod₀ ▸ prod_le_secondMaxSupportProduct_of_ne hK₀ hne₀
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    refine le_antisymm ?_ ?_
    · rw [secondMaxSupportProduct_def]
      refine Finset.sup_le fun K hK ↦ ?_
      obtain ⟨hKS, hne⟩ := Finset.mem_filter.mp hK
      by_cases hD7 : K.filter (fun d ↦ decide (d ≠ 1 ∧ d ≠ 3)) = [7]
      · obtain ⟨hsp, hss⟩ := prod_filter_split_one_three K
        have hsum_eq : K.count 1 + 3 * K.count 3 +
            (K.filter fun d ↦ decide (d ≠ 1 ∧ d ≠ 3)).sum = n :=
          hss.trans (mem_supportCompositions_iff.mp hKS).1
        rw [hD7] at hsum_eq hsp
        simp only [List.sum_cons, List.sum_nil, add_zero, List.prod_cons, List.prod_nil,
          mul_one] at hsum_eq hsp
        have hc1_pos : 1 ≤ K.count 1 := by omega
        have hc3_le : K.count 3 ≤ (n - 8) / 3 := by omega
        calc K.prod = 7 * 3 ^ K.count 3 := by rw [hsp, mul_comm]
          _ ≤ 7 * 3 ^ ((n - 8) / 3) :=
              Nat.mul_le_mul_left 7 (Nat.pow_le_pow_right (by decide) hc3_le)
      · rw [show (n - 8) / 3 = n / 3 - 2 by omega]
        exact h_upper hKS hne hD7
    · let K₀ := 7 :: 1 :: List.replicate ((n - 8) / 3) 3
      have hK₀ : K₀ ∈ supportCompositions E n :=
        mem_supportCompositions_of_mem (by simp [K₀]; omega) fun x hx ↦ by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact h7S
          · rcases List.mem_cons.mp hx1 with rfl | hx3
            · exact h1S
            · rw [List.eq_of_mem_replicate hx3]; exact h3S
      have hprod₀ : K₀.prod = 7 * 3 ^ ((n - 8) / 3) := by simp [K₀]
      have hne₀ : K₀.prod ≠ maxSupportProduct E n := by
        rw [hprod₀, hM, show n / 3 = 2 + (n - 8) / 3 by omega, pow_add]
        exact ne_of_lt (Nat.mul_lt_mul_of_pos_right (by decide : 7 < 3 ^ 2) (by positivity))
      exact hprod₀ ▸ prod_le_secondMaxSupportProduct_of_ne hK₀ hne₀

/-- Exact value of $\tilde{M}_E(n)$ for $n \ge 6$ in Example 3 (3) ($1, 3, 8 \notin E$ and
$2, 4, 5, 6, 7, 9, 10 \in E$). -/
theorem secondMaxSupportProduct_exampleThreePartThree {E : Set ℕ}
    (h1 : 1 ∉ E) (h3 : 3 ∉ E) (h8 : 8 ∉ E)
    (h2 : 2 ∈ E) (h4 : 4 ∈ E) (h5 : 5 ∈ E) (h6 : 6 ∈ E) (h7 : 7 ∈ E) (h9 : 9 ∈ E) (h10 : 10 ∈ E)
    {n : ℕ} (hn : 6 ≤ n) :
    secondMaxSupportProduct E n =
      if n % 3 = 0 then 3 ^ (n / 3 - 1)
      else if n % 3 = 1 then 3 ^ ((n - 4) / 3)
      else 8 * 3 ^ ((n - 8) / 3) := by
  have hM : maxSupportProduct E n = 3 ^ (n / 3) :=
    maxSupportProduct_eq_three_pow_of_mem_two_four_five h1 h3 h2 h4 h5 n
  have h8S : 8 ∈ partSupport E := ⟨by decide, h8⟩
  have h3S : 3 ∈ partSupport E := ⟨by decide, h3⟩
  have h1S : 1 ∈ partSupport E := one_mem_partSupport h1
  have hmod3 : n % 3 < 3 := Nat.mod_lt n (by decide)
  interval_cases hmod : n % 3
  · rw [ite_eq_left rfl]
    exact secondMaxSupportProduct_eq_three_pow_pred_of_mod_zero h1 h3 h2 h4 h5 h6 h9 hn hmod
  · rw [ite_eq_right (by omega), ite_eq_left rfl]
    refine le_antisymm ?_ ?_
    · rw [secondMaxSupportProduct_def]
      refine Finset.sup_le fun K hK ↦ ?_
      obtain ⟨hKS, hne⟩ := Finset.mem_filter.mp hK
      obtain ⟨hD, hDsum, hprod_le, hnil⟩ := supportComposition_filter_bound h1 h3 h2 h4 h5 hKS
      set D := K.filter fun d ↦ decide (d ≠ 1 ∧ d ≠ 3)
      by_cases hD0 : D = []
      · simpa [show n / 3 - 1 = (n - 4) / 3 by omega] using hnil hD0 hne
      · have hDpart : ∀ d ∈ D, d = 8 ∨ 11 ≤ d := fun d hd ↦ by
          obtain ⟨⟨hd1, hdE⟩, hd13⟩ := hD d hd
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hd13
          rcases lt_or_ge d 11 with hd11 | hd11
          · interval_cases d <;> simp_all
          · exact Or.inr hd11
        obtain ⟨d₀, hd₀⟩ := List.exists_mem_of_ne_nil D hD0
        have hd₀8 : 8 ≤ D.sum := by
          have h8' : 8 ≤ d₀ := by rcases hDpart d₀ hd₀ with rfl | hd11 <;> omega
          exact h8'.trans (List.single_le_sum (fun _ _ ↦ Nat.zero_le _) d₀ hd₀)
        have hnq : n = 3 * (n / 3) + 1 := by omega
        have hlt := nat_base_lt_three_pow_pred_of_mod_one (q := n / 3) (j := D.sum)
          (by omega) hd₀8 (by omega) hD0 hDpart le_rfl
        rw [← hnq, show n / 3 - 1 = (n - 4) / 3 by omega] at hlt
        exact (hprod_le.trans_lt hlt).le
    · let K₀ := [1, 1, 1, 1] ++ List.replicate ((n - 4) / 3) 3
      have hK₀ : K₀ ∈ supportCompositions E n :=
        mem_supportCompositions_of_mem (by simp [K₀]; omega) fun x hx ↦ by
          rcases List.mem_append.mp hx with hx1 | hx3
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1
            rcases hx1 with rfl | rfl | rfl | rfl <;> exact h1S
          · rw [List.eq_of_mem_replicate hx3]; exact h3S
      have hprod₀ : K₀.prod = 3 ^ ((n - 4) / 3) := by simp [K₀]
      have hne₀ : K₀.prod ≠ maxSupportProduct E n := by
        rw [hprod₀, hM]; exact ne_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
      exact hprod₀ ▸ prod_le_secondMaxSupportProduct_of_ne hK₀ hne₀
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    refine le_antisymm ?_ ?_
    · rw [secondMaxSupportProduct_def]
      refine Finset.sup_le fun K hK ↦ ?_
      obtain ⟨hKS, hne⟩ := Finset.mem_filter.mp hK
      obtain ⟨hD, hDsum, hprod_le, hnil⟩ := supportComposition_filter_bound h1 h3 h2 h4 h5 hKS
      set D := K.filter fun d ↦ decide (d ≠ 1 ∧ d ≠ 3)
      have hDpart : ∀ d ∈ D, d = 8 ∨ 11 ≤ d := fun d hd ↦ by
        obtain ⟨⟨hd1, hdE⟩, hd13⟩ := hD d hd
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hd13
        rcases lt_or_ge d 11 with hd11 | hd11
        · interval_cases d <;> simp_all
        · exact Or.inr hd11
      by_cases hD0 : D = []
      · calc K.prod ≤ 3 ^ (n / 3 - 1) := hnil hD0 hne
          _ = 3 * 3 ^ ((n - 8) / 3) := by
              rw [show n / 3 - 1 = (n - 8) / 3 + 1 by omega, pow_succ']
          _ ≤ 8 * 3 ^ ((n - 8) / 3) := Nat.mul_le_mul_right _ (by decide)
      · by_cases hD8 : D = [8]
        · rw [hD8] at hprod_le
          simpa [mul_comm] using hprod_le
        · have hD11 : 11 ≤ D.sum :=
            list_sum_ge_of_ne_single (by decide) (by decide) hD0 hD8 hDpart
          have hlt := nat_base_lt_subleading_eight (q := n / 3) (m := n) (j := D.sum)
            (by omega) hD11 hDsum (by omega) hD0 hDpart le_rfl
          rw [show n / 3 - 2 = (n - 8) / 3 by omega, mul_comm (3 ^ ((n - 8) / 3)) 8] at hlt
          exact (hprod_le.trans_lt hlt).le
    · let K₀ := 8 :: List.replicate ((n - 8) / 3) 3
      have hK₀ : K₀ ∈ supportCompositions E n :=
        mem_supportCompositions_of_mem (by simp [K₀]; omega) fun x hx ↦ by
          rcases List.mem_cons.mp hx with rfl | hx3
          · exact h8S
          · rw [List.eq_of_mem_replicate hx3]; exact h3S
      have hprod₀ : K₀.prod = 8 * 3 ^ ((n - 8) / 3) := by simp [K₀]
      have hne₀ : K₀.prod ≠ maxSupportProduct E n := by
        rw [hprod₀, hM, show n / 3 = 2 + (n - 8) / 3 by omega, pow_add]
        exact ne_of_lt (Nat.mul_lt_mul_of_pos_right (by decide : 8 < 3 ^ 2) (by positivity))
      exact hprod₀ ▸ prod_le_secondMaxSupportProduct_of_ne hK₀ hne₀

end Papers.arxiv_2509_11246
