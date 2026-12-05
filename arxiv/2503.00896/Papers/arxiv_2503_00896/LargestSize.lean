

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Xiong, Lihong Yang, "A Self-Conjugate
   Partition Analog of $(t,t+1)$-Core Partitions with Distinct Parts", arXiv:2503.00896,
   https://arxiv.org/abs/2503.00896. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_00896.LargestHookSets

/-!
# Largest-Size Self-Conjugate $(t, t+1)$-Core Partitions in $\mathcal{DS}(t)$ (`arXiv:2503.00896`)

Lean 4 formalization of `Theorem \ref{largest}`, `Table \ref{table:lar}` ($3 \le t \le 26$), the
Section 3 worked examples (`Fig. \ref{fig:lar1}`–`\ref{fig:lar3}` at $t = 24, 26, 28$), and
concrete `Nat.Partition` witnesses from Huan Xiong and Lihong Yang, *A Self-Conjugate Partition
Analog of $(t, t+1)$-Core Partitions with Distinct Parts*
(`main.tex`, lines 238–354 and 840–1183):

1. **Main theorem (`Theorem \ref{largest}`)**: Exact formulas for `Nat.Partition.dsLargestSize t`
   when $3 \le t \le 5$ and $t \ge 6$ (Cases (1)–(3) over $\mathbb{Q}$ and $\mathbb{N}$, avoiding
   $\mathbb{N}$-subtraction underflow at the Case (2) boundary $t \in \{8, 12\}$), together with
   Part (4) uniqueness for all $t \ge 1$.
2. **Table and partition witnesses**: Verification of all 24 rows of `Table \ref{table:lar}`
   ($3 \le t \le 26$) and concrete `Nat.Partition` witnesses at $t = 6, 7, 8, 24, 26, 28$.

## Main declarations

- `Nat.Partition.dsLargestSize_of_three_le_le_five`,
  `Nat.Partition.mainDiagHooks_of_largest_three_le_le_five`,
  `Nat.Partition.dsLargestSize_eq_sum_optimalMaxHooks`,
  `Nat.Partition.mainDiagHooks_eq_optimalMaxHooks_of_largest`.
- `Nat.Partition.dsLargestSize_case_one`, `Nat.Partition.dsLargestSize_case_two`,
  `Nat.Partition.dsLargestSize_case_three`,
  `Nat.Partition.card_filter_dsLargestSize_eq_one`,
  `Nat.Partition.existsUnique_dsLargestSize`,
  `Nat.Partition.existsUnique_partition_isDS_dsLargestSize`,
  `Nat.Partition.largestSize_theorem`.
- `Nat.Partition.tableLar_three_to_twentySix`, `Nat.Partition.witness_largest_six`,
  `Nat.Partition.witness_largest_seven`, `Nat.Partition.witness_largest_eight`,
  `Nat.Partition.figLar1_witness`, `Nat.Partition.figLar2_witness`,
  `Nat.Partition.figLar3_witness`.

## Source correspondence

- `main.tex`:
  - `Theorem \ref{largest}` (lines 238–257, 840–1183):
    `Nat.Partition.dsLargestSize_of_three_le_le_five`, `Nat.Partition.dsLargestSize_case_one`,
    `Nat.Partition.dsLargestSize_case_two`, `Nat.Partition.dsLargestSize_case_three`,
    `Nat.Partition.card_filter_dsLargestSize_eq_one`,
    `Nat.Partition.existsUnique_dsLargestSize`, `Nat.Partition.largestSize_theorem`.
  - `Table \ref{table:lar}` (lines 274–354): `Nat.Partition.tableLar_three_to_twentySix`.
  - Section 3 examples and `Fig. \ref{fig:lar1}`–`\ref{fig:lar3}` (lines 872–875, 982–983,
    1083–1084): `Nat.Partition.witness_largest_six`, `Nat.Partition.witness_largest_seven`,
    `Nat.Partition.witness_largest_eight`, `Nat.Partition.figLar1_witness`,
    `Nat.Partition.figLar2_witness`, `Nat.Partition.figLar3_witness`.
-/

@[expose] public section

open scoped BigOperators Finset

namespace Papers.arxiv_2503_00896

private theorem two_mul_add_one_div_twelve (t : ℕ) : (2 * t + 1) / 12 = t / 6 := by omega

private theorem floor_two_mul_add_one_div_twelve (t : ℕ) :
    Int.floor (((2 * t + 1 : ℕ) : ℚ) / 12) = ((t / 6 : ℕ) : ℤ) := by
  rw [Int.floor_eq_iff, Int.cast_natCast]
  have h1 : (12 : ℚ) * ((t / 6 : ℕ) : ℚ) ≤ ((2 * t + 1 : ℕ) : ℚ) := by
    exact_mod_cast (by omega : 12 * (t / 6) ≤ 2 * t + 1)
  have h2 : ((2 * t + 1 : ℕ) : ℚ) < (12 : ℚ) * (((t / 6 : ℕ) : ℚ) + 1) := by
    exact_mod_cast (by omega : 2 * t + 1 < 12 * (t / 6 + 1))
  exact ⟨(le_div_iff₀ (by norm_num)).mpr (by linarith),
    (div_lt_iff₀ (by norm_num)).mpr (by linarith)⟩

private theorem cond_iff_sub_div_six_mod (t : ℕ) {re ro : ℤ} {rt : ℕ}
    (hre : 0 ≤ re ∧ re < 3) (hro : 0 ≤ ro ∧ ro < 3) (hrt : rt < 3)
    (he : (2 * (re + 1) - (rt : ℤ)) % 3 = 0) (ho : (2 * ro + 1 - (rt : ℤ)) % 3 = 0) :
    ((Even t ∧ ((t : ℤ) / 2 - 1 - 2 * Int.floor (((2 * t + 1 : ℕ) : ℚ) / 12)) % 3 = re) ∨
      (Odd t ∧ (((t : ℤ) - 1) / 2 - 2 * Int.floor (((2 * t + 1 : ℕ) : ℚ) / 12)) % 3 = ro)) ↔
      (t - t / 6) % 3 = rt := by
  rw [floor_two_mul_add_one_div_twelve]
  constructor
  · rintro (⟨⟨k, hk⟩, hmod⟩ | ⟨⟨k, hk⟩, hmod⟩)
    · have hk2 : (t : ℤ) / 2 = (k : ℤ) := by omega
      have hq : t / 6 = k / 3 := by omega
      rw [hk2, hq] at hmod; omega
    · have hk2 : ((t : ℤ) - 1) / 2 = (k : ℤ) := by omega
      have hq : t / 6 = k / 3 := by omega
      rw [hk2, hq] at hmod; omega
  · intro hmod
    rcases Nat.even_or_odd t with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine Or.inl ⟨⟨k, hk⟩, ?_⟩
      have hk2 : (t : ℤ) / 2 = (k : ℤ) := by omega
      have hq : t / 6 = k / 3 := by omega
      rw [hk2, hq]; omega
    · refine Or.inr ⟨⟨k, hk⟩, ?_⟩
      have hk2 : ((t : ℤ) - 1) / 2 = (k : ℤ) := by omega
      have hq : t / 6 = k / 3 := by omega
      rw [hk2, hq]; omega

private theorem nat_eq_of_rat_mul_three {lhs a b c d : ℕ} (hdvd : 3 ∣ a * b)
    (hrat : ((lhs : ℕ) : ℚ) = (1 / 3 : ℚ) * ((a * b : ℕ) : ℚ) + ((c * d : ℕ) : ℚ)) :
    lhs = a * b / 3 + c * d := by
  have hmul : 3 * (a * b / 3) = a * b := Nat.mul_div_cancel' hdvd
  have hmulQ : (3 : ℚ) * (((a * b / 3 : ℕ) : ℚ)) = ((a * b : ℕ) : ℚ) := by
    exact_mod_cast hmul
  have hQ : (lhs : ℚ) = ((a * b / 3 + c * d : ℕ) : ℚ) := by
    rw [hrat, ← hmulQ]; push_cast; ring
  exact_mod_cast hQ

namespace Nat.Partition
open _root_.Nat.Partition

private theorem sigma_partition_eq_of_mainDiagHooks_eq {t : ℕ} {x y : Σ n : ℕ, n.Partition}
    (hx : x ∈ dsPartitionSet t) (hy : y ∈ dsPartitionSet t)
    (heq : (YoungDiagram.ofPartition x.2).mainDiagHooks =
      (YoungDiagram.ofPartition y.2).mainDiagHooks) :
    x = y := by
  rcases x with ⟨nx, px⟩; rcases y with ⟨ny, py⟩
  have hx_sc : (YoungDiagram.ofPartition px).IsSelfConjugate :=
    (YoungDiagram.isDS_iff.mp (isDS_iff_ofPartition.mp (mem_dsPartitionSet_iff.mp hx))).1
  have hy_sc : (YoungDiagram.ofPartition py).IsSelfConjugate :=
    (YoungDiagram.isDS_iff.mp (isDS_iff_ofPartition.mp (mem_dsPartitionSet_iff.mp hy))).1
  have hμ : YoungDiagram.ofPartition px = YoungDiagram.ofPartition py :=
    YoungDiagram.eq_of_mainDiagHooks_eq hx_sc hy_sc heq
  have hn : nx = ny := by
    rw [← YoungDiagram.card_ofPartition px, ← YoungDiagram.card_ofPartition py, hμ]
  subst hn
  exact congrArg (fun q ↦ (⟨nx, q⟩ : Σ k : ℕ, k.Partition))
    (YoungDiagram.ofPartition_injective hμ)

/-- For `3 ≤ t ≤ 5`, the largest size of a partition in $\mathcal{DS}(t)$ is `2 * t - 1`. -/
theorem dsLargestSize_of_three_le_le_five {t : ℕ} (ht3 : 3 ≤ t) (ht5 : t ≤ 5) :
    dsLargestSize t = 2 * t - 1 := by
  rw [dsLargestSize_eq_max'_dsHookSets]
  rcases (by omega : t = 3 ∨ t = 4 ∨ t = 5) with rfl | rfl | rfl
  · have himg : ((YoungDiagram.dsHookSets 3).image fun S ↦ ∑ h ∈ S, h) = {0, 1, 5} := by
      rw [YoungDiagram.dsHookSets_three]; decide
    refine le_antisymm (Finset.max'_le _ _ _ fun y hy ↦ ?_) (Finset.le_max' _ _ ?_)
    · rw [himg] at hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy; omega
    · rw [himg]; decide
  · have himg : ((YoungDiagram.dsHookSets 4).image fun S ↦ ∑ h ∈ S, h) = {0, 1, 3, 7} := by
      rw [YoungDiagram.dsHookSets_four]; decide
    refine le_antisymm (Finset.max'_le _ _ _ fun y hy ↦ ?_) (Finset.le_max' _ _ ?_)
    · rw [himg] at hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy; omega
    · rw [himg]; decide
  · have himg :
        ((YoungDiagram.dsHookSets 5).image fun S ↦ ∑ h ∈ S, h) = {0, 1, 3, 7, 8, 9} := by
      rw [YoungDiagram.dsHookSets_five]; decide
    refine le_antisymm (Finset.max'_le _ _ _ fun y hy ↦ ?_) (Finset.le_max' _ _ ?_)
    · rw [himg] at hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy; omega
    · rw [himg]; decide

/-- For `3 ≤ t ≤ 5`, any largest-size partition in $\mathcal{DS}(t)$ has main diagonal hook
set `{2 * t - 1}`. -/
theorem mainDiagHooks_of_largest_three_le_le_five {t : ℕ} (ht3 : 3 ≤ t) (ht5 : t ≤ 5)
    {x : Σ n : ℕ, n.Partition} (hx : x ∈ dsPartitionSet t) (hmax : x.1 = dsLargestSize t) :
    (YoungDiagram.ofPartition x.2).mainDiagHooks = {2 * t - 1} := by
  have hS := mainDiagHooks_mem_dsHookSets hx
  have hsum : ∑ y ∈ (YoungDiagram.ofPartition x.2).mainDiagHooks, y = 2 * t - 1 := by
    rw [sum_mainDiagHooks_eq_fst, hmax, dsLargestSize_of_three_le_le_five ht3 ht5]
  rcases (by omega : t = 3 ∨ t = 4 ∨ t = 5) with rfl | rfl | rfl
  · rw [YoungDiagram.dsHookSets_three] at hS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with h | h | h <;> rw [h] at hsum ⊢ <;> simp_all
  · rw [YoungDiagram.dsHookSets_four] at hS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with h | h | h | h <;> rw [h] at hsum ⊢ <;> simp_all
  · rw [YoungDiagram.dsHookSets_five] at hS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with h | h | h | h | h | h <;> rw [h] at hsum ⊢ <;> simp_all

/-- For `6 ≤ t`, `dsLargestSize t` equals the sum of `YoungDiagram.optimalMaxHooks t`. -/
theorem dsLargestSize_eq_sum_optimalMaxHooks {t : ℕ} (ht : 6 ≤ t) :
    dsLargestSize t = ∑ h ∈ YoungDiagram.optimalMaxHooks t, h := by
  obtain ⟨x, hx, hmax⟩ := exists_mem_dsPartitionSet_card_eq_dsLargestSize t
  have hS := mainDiagHooks_mem_dsHookSets hx
  have hforall := forall_sum_le_of_dsLargestSize hx hmax
  have heq := YoungDiagram.eq_optimalMaxHooks_of_largest_dsHookSets ht hS hforall
  rw [← hmax, ← sum_mainDiagHooks_eq_fst x, heq]

/-- For `6 ≤ t`, every largest-size partition in $\mathcal{DS}(t)$ has main diagonal hook set
equal to `YoungDiagram.optimalMaxHooks t`. -/
theorem mainDiagHooks_eq_optimalMaxHooks_of_largest {t : ℕ} (ht : 6 ≤ t)
    {x : Σ n : ℕ, n.Partition} (hx : x ∈ dsPartitionSet t) (hmax : x.1 = dsLargestSize t) :
    (YoungDiagram.ofPartition x.2).mainDiagHooks = YoungDiagram.optimalMaxHooks t :=
  YoungDiagram.eq_optimalMaxHooks_of_largest_dsHookSets ht (mainDiagHooks_mem_dsHookSets hx)
    (forall_sum_le_of_dsLargestSize hx hmax)

/-- Rational formula for `dsLargestSize t` when `6 ≤ t` and `(t - t / 6) % 3 = 2`. -/
theorem dsLargestSize_rat_of_sub_div_six_mod_eq_two {t : ℕ} (ht : 6 ≤ t)
    (hmod : (t - t / 6) % 3 = 2) :
    ((dsLargestSize t : ℕ) : ℚ) =
      (1 / 3 : ℚ) * ((t : ℚ) - 1) *
          ((t : ℚ) + 1 - 4 * (Int.floor (((2 * t + 1 : ℕ) : ℚ) / 12) : ℚ)) +
        (Int.floor (((2 * t + 1 : ℕ) : ℚ) / 12) : ℚ) *
          (2 * (t : ℚ) + 1 - 2 * (Int.floor (((2 * t + 1 : ℕ) : ℚ) / 12) : ℚ)) := by
  rw [dsLargestSize_eq_sum_optimalMaxHooks ht, Nat.cast_sum]
  exact YoungDiagram.sum_optimalMaxHooks_caseOne ht hmod

/-- Rational formula for `dsLargestSize t` when `6 ≤ t` and `(t - t / 6) % 3 = 1`. -/
theorem dsLargestSize_rat_of_sub_div_six_mod_eq_one {t : ℕ} (ht : 6 ≤ t)
    (hmod : (t - t / 6) % 3 = 1) :
    ((dsLargestSize t : ℕ) : ℚ) =
      (1 / 3 : ℚ) * ((t : ℚ) - 1) *
          ((t : ℚ) - 7 - 4 * (Int.floor (((2 * t + 1 : ℕ) : ℚ) / 12) : ℚ)) +
        ((Int.floor (((2 * t + 1 : ℕ) : ℚ) / 12) : ℚ) + 2) *
          (2 * (t : ℚ) - 3 - 2 * (Int.floor (((2 * t + 1 : ℕ) : ℚ) / 12) : ℚ)) := by
  rw [dsLargestSize_eq_sum_optimalMaxHooks ht, Nat.cast_sum]
  exact YoungDiagram.sum_optimalMaxHooks_caseTwo ht hmod

/-- Rational formula for `dsLargestSize t` when `6 ≤ t` and `(t - t / 6) % 3 = 0`. -/
theorem dsLargestSize_rat_of_sub_div_six_mod_eq_zero {t : ℕ} (ht : 6 ≤ t)
    (hmod : (t - t / 6) % 3 = 0) :
    ((dsLargestSize t : ℕ) : ℚ) =
      (1 / 3 : ℚ) * ((t : ℚ) - 1) *
          ((t : ℚ) - 3 - 4 * (Int.floor (((2 * t + 1 : ℕ) : ℚ) / 12) : ℚ)) +
        ((Int.floor (((2 * t + 1 : ℕ) : ℚ) / 12) : ℚ) + 1) *
          (2 * (t : ℚ) - 1 - 2 * (Int.floor (((2 * t + 1 : ℕ) : ℚ) / 12) : ℚ)) := by
  rw [dsLargestSize_eq_sum_optimalMaxHooks ht, Nat.cast_sum]
  exact YoungDiagram.sum_optimalMaxHooks_caseThree ht hmod

/-- Case (1) of the largest-size formula over $\mathbb{Q}$ (`6 ≤ t`): if either `t` is even with
$\frac{t}{2} - 1 - 2\lfloor\frac{2t+1}{12}\rfloor \equiv 0 \pmod{3}$ or `t` is odd with
$\frac{t-1}{2} - 2\lfloor\frac{2t+1}{12}\rfloor \equiv 2 \pmod{3}$, then `dsLargestSize t`
equals the Case (1) floor expression. -/
theorem dsLargestSize_case_one {t : ℕ} (ht : 6 ≤ t)
    (hcond :
      (Even t ∧ ((t : ℤ) / 2 - 1 - 2 * Int.floor (((2 * t + 1 : ℕ) : ℚ) / 12)) % 3 = 0) ∨
      (Odd t ∧ (((t : ℤ) - 1) / 2 - 2 * Int.floor (((2 * t + 1 : ℕ) : ℚ) / 12)) % 3 = 2)) :
    ((dsLargestSize t : ℕ) : ℚ) =
      (1 / 3 : ℚ) * ((t : ℚ) - 1) *
          ((t : ℚ) + 1 - 4 * (Int.floor (((2 * t + 1 : ℕ) : ℚ) / 12) : ℚ)) +
        (Int.floor (((2 * t + 1 : ℕ) : ℚ) / 12) : ℚ) *
          (2 * (t : ℚ) + 1 - 2 * (Int.floor (((2 * t + 1 : ℕ) : ℚ) / 12) : ℚ)) :=
  dsLargestSize_rat_of_sub_div_six_mod_eq_two ht
    ((cond_iff_sub_div_six_mod t (re := 0) (ro := 2) (rt := 2)
      (by omega) (by omega) (by omega) (by omega) (by omega)).mp hcond)

/-- Case (2) of the largest-size formula over $\mathbb{Q}$ (`6 ≤ t`): if either `t` is even with
$\frac{t}{2} - 1 - 2\lfloor\frac{2t+1}{12}\rfloor \equiv 1 \pmod{3}$ or `t` is odd with
$\frac{t-1}{2} - 2\lfloor\frac{2t+1}{12}\rfloor \equiv 0 \pmod{3}$, then `dsLargestSize t`
equals the Case (2) floor expression. -/
theorem dsLargestSize_case_two {t : ℕ} (ht : 6 ≤ t)
    (hcond :
      (Even t ∧ ((t : ℤ) / 2 - 1 - 2 * Int.floor (((2 * t + 1 : ℕ) : ℚ) / 12)) % 3 = 1) ∨
      (Odd t ∧ (((t : ℤ) - 1) / 2 - 2 * Int.floor (((2 * t + 1 : ℕ) : ℚ) / 12)) % 3 = 0)) :
    ((dsLargestSize t : ℕ) : ℚ) =
      (1 / 3 : ℚ) * ((t : ℚ) - 1) *
          ((t : ℚ) - 7 - 4 * (Int.floor (((2 * t + 1 : ℕ) : ℚ) / 12) : ℚ)) +
        ((Int.floor (((2 * t + 1 : ℕ) : ℚ) / 12) : ℚ) + 2) *
          (2 * (t : ℚ) - 3 - 2 * (Int.floor (((2 * t + 1 : ℕ) : ℚ) / 12) : ℚ)) :=
  dsLargestSize_rat_of_sub_div_six_mod_eq_one ht
    ((cond_iff_sub_div_six_mod t (re := 1) (ro := 0) (rt := 1)
      (by omega) (by omega) (by omega) (by omega) (by omega)).mp hcond)

/-- Case (3) of the largest-size formula over $\mathbb{Q}$ (`6 ≤ t`): if either `t` is even with
$\frac{t}{2} - 1 - 2\lfloor\frac{2t+1}{12}\rfloor \equiv 2 \pmod{3}$ or `t` is odd with
$\frac{t-1}{2} - 2\lfloor\frac{2t+1}{12}\rfloor \equiv 1 \pmod{3}$, then `dsLargestSize t`
equals the Case (3) floor expression. -/
theorem dsLargestSize_case_three {t : ℕ} (ht : 6 ≤ t)
    (hcond :
      (Even t ∧ ((t : ℤ) / 2 - 1 - 2 * Int.floor (((2 * t + 1 : ℕ) : ℚ) / 12)) % 3 = 2) ∨
      (Odd t ∧ (((t : ℤ) - 1) / 2 - 2 * Int.floor (((2 * t + 1 : ℕ) : ℚ) / 12)) % 3 = 1)) :
    ((dsLargestSize t : ℕ) : ℚ) =
      (1 / 3 : ℚ) * ((t : ℚ) - 1) *
          ((t : ℚ) - 3 - 4 * (Int.floor (((2 * t + 1 : ℕ) : ℚ) / 12) : ℚ)) +
        ((Int.floor (((2 * t + 1 : ℕ) : ℚ) / 12) : ℚ) + 1) *
          (2 * (t : ℚ) - 1 - 2 * (Int.floor (((2 * t + 1 : ℕ) : ℚ) / 12) : ℚ)) :=
  dsLargestSize_rat_of_sub_div_six_mod_eq_zero ht
    ((cond_iff_sub_div_six_mod t (re := 2) (ro := 1) (rt := 0)
      (by omega) (by omega) (by omega) (by omega) (by omega)).mp hcond)

/-- Exact natural-number closed form for `dsLargestSize t` in Case (1) (`6 ≤ t`,
`(t - t / 6) % 3 = 2`). -/
theorem dsLargestSize_nat_of_sub_div_six_mod_eq_two {t : ℕ} (ht : 6 ≤ t)
    (hmod : (t - t / 6) % 3 = 2) :
    dsLargestSize t =
      (t - 1) * (t + 1 - 4 * ((2 * t + 1) / 12)) / 3 +
        ((2 * t + 1) / 12) * (2 * t + 1 - 2 * ((2 * t + 1) / 12)) := by
  have hrat := dsLargestSize_rat_of_sub_div_six_mod_eq_two ht hmod
  simp only [floor_two_mul_add_one_div_twelve, Int.cast_natCast] at hrat
  rw [two_mul_add_one_div_twelve]
  have hdvd : 3 ∣ (t - 1) * (t + 1 - 4 * (t / 6)) := dvd_mul_of_dvd_right (by omega) _
  have hab : (((t - 1) * (t + 1 - 4 * (t / 6)) : ℕ) : ℚ) =
      ((t : ℚ) - 1) * ((t : ℚ) + 1 - 4 * ((t / 6 : ℕ) : ℚ)) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have hcd : (((t / 6) * (2 * t + 1 - 2 * (t / 6)) : ℕ) : ℚ) =
      ((t / 6 : ℕ) : ℚ) * (2 * (t : ℚ) + 1 - 2 * ((t / 6 : ℕ) : ℚ)) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
  exact nat_eq_of_rat_mul_three hdvd (by rw [hrat, hab, hcd]; ring)

/-- Exact natural-number closed form for `dsLargestSize t` in Case (2) when `t ≠ 8` and `t ≠ 12`
(`6 ≤ t`, `(t - t / 6) % 3 = 1`). -/
theorem dsLargestSize_nat_of_sub_div_six_mod_eq_one_of_ne {t : ℕ} (ht : 6 ≤ t)
    (hmod : (t - t / 6) % 3 = 1) (h8 : t ≠ 8) (h12 : t ≠ 12) :
    dsLargestSize t =
      (t - 1) * (t - 7 - 4 * ((2 * t + 1) / 12)) / 3 +
        ((2 * t + 1) / 12 + 2) * (2 * t - 3 - 2 * ((2 * t + 1) / 12)) := by
  have hrat := dsLargestSize_rat_of_sub_div_six_mod_eq_one ht hmod
  simp only [floor_two_mul_add_one_div_twelve, Int.cast_natCast] at hrat
  rw [two_mul_add_one_div_twelve]
  have h4q7 : 4 * (t / 6) + 7 ≤ t := by omega
  have h2q3 : 2 * (t / 6) + 3 ≤ 2 * t := by omega
  have hdvd : 3 ∣ (t - 1) * (t - 7 - 4 * (t / 6)) := dvd_mul_of_dvd_right (by omega) _
  have hab : (((t - 1) * (t - 7 - 4 * (t / 6)) : ℕ) : ℚ) =
      ((t : ℚ) - 1) * ((t : ℚ) - 7 - 4 * ((t / 6 : ℕ) : ℚ)) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  have hcd : (((t / 6 + 2) * (2 * t - 3 - 2 * (t / 6)) : ℕ) : ℚ) =
      (((t / 6 : ℕ) : ℚ) + 2) * (2 * (t : ℚ) - 3 - 2 * ((t / 6 : ℕ) : ℚ)) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  exact nat_eq_of_rat_mul_three hdvd (by rw [hrat, hab, hcd]; ring)

/-- Guarded natural-number closed form for `dsLargestSize t` in Case (2) (`6 ≤ t`,
`(t - t / 6) % 3 = 1`), avoiding subtraction underflow at the boundary `t ∈ {8, 12}`. -/
theorem dsLargestSize_nat_of_sub_div_six_mod_eq_one {t : ℕ} (ht : 6 ≤ t)
    (hmod : (t - t / 6) % 3 = 1) :
    dsLargestSize t =
      if t = 8 ∨ t = 12 then ((2 * t + 1) / 12 + 1) * (2 * t - 1 - 2 * ((2 * t + 1) / 12))
      else (t - 1) * (t - 7 - 4 * ((2 * t + 1) / 12)) / 3 +
        ((2 * t + 1) / 12 + 2) * (2 * t - 3 - 2 * ((2 * t + 1) / 12)) := by
  by_cases h812 : t = 8 ∨ t = 12
  · rw [ite_eq_left h812]
    rcases h812 with rfl | rfl
    · rw [dsLargestSize_eq_sum_optimalMaxHooks (by decide)]; decide
    · rw [dsLargestSize_eq_sum_optimalMaxHooks (by decide)]; decide
  · rw [ite_eq_right h812]
    exact dsLargestSize_nat_of_sub_div_six_mod_eq_one_of_ne ht hmod
      (fun h ↦ h812 (Or.inl h)) (fun h ↦ h812 (Or.inr h))

/-- Exact natural-number closed form for `dsLargestSize t` in Case (3) (`6 ≤ t`,
`(t - t / 6) % 3 = 0`). -/
theorem dsLargestSize_nat_of_sub_div_six_mod_eq_zero {t : ℕ} (ht : 6 ≤ t)
    (hmod : (t - t / 6) % 3 = 0) :
    dsLargestSize t =
      (t - 1) * (t - 3 - 4 * ((2 * t + 1) / 12)) / 3 +
        ((2 * t + 1) / 12 + 1) * (2 * t - 1 - 2 * ((2 * t + 1) / 12)) := by
  have hrat := dsLargestSize_rat_of_sub_div_six_mod_eq_zero ht hmod
  simp only [floor_two_mul_add_one_div_twelve, Int.cast_natCast] at hrat
  rw [two_mul_add_one_div_twelve]
  have h4q3 : 4 * (t / 6) + 3 ≤ t := by omega
  have h2q1 : 2 * (t / 6) + 1 ≤ 2 * t := by omega
  have hdvd : 3 ∣ (t - 1) * (t - 3 - 4 * (t / 6)) := dvd_mul_of_dvd_right (by omega) _
  have hab : (((t - 1) * (t - 3 - 4 * (t / 6)) : ℕ) : ℚ) =
      ((t : ℚ) - 1) * ((t : ℚ) - 3 - 4 * ((t / 6 : ℕ) : ℚ)) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  have hcd : (((t / 6 + 1) * (2 * t - 1 - 2 * (t / 6)) : ℕ) : ℚ) =
      (((t / 6 : ℕ) : ℚ) + 1) * (2 * (t : ℚ) - 1 - 2 * ((t / 6 : ℕ) : ℚ)) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  exact nat_eq_of_rat_mul_three hdvd (by rw [hrat, hab, hcd]; ring)

/-- For every `1 ≤ t`, there exists a unique partition in `dsPartitionSet t` attaining size
`dsLargestSize t`. -/
theorem existsUnique_dsLargestSize {t : ℕ} (ht : 1 ≤ t) :
    ∃! x : Σ n : ℕ, n.Partition, x ∈ dsPartitionSet t ∧ x.1 = dsLargestSize t := by
  obtain ⟨x₀, hx₀, hmax₀⟩ := exists_mem_dsPartitionSet_card_eq_dsLargestSize t
  refine ⟨x₀, ⟨hx₀, hmax₀⟩, fun x ⟨hx, hmax⟩ ↦ ?_⟩
  refine sigma_partition_eq_of_mainDiagHooks_eq hx hx₀ ?_
  rcases (by omega : t = 1 ∨ t = 2 ∨ (3 ≤ t ∧ t ≤ 5) ∨ 6 ≤ t) with
    rfl | rfl | ⟨ht3, ht5⟩ | ht6
  · have hS := mainDiagHooks_mem_dsHookSets hx
    have hS₀ := mainDiagHooks_mem_dsHookSets hx₀
    rw [YoungDiagram.dsHookSets_one, Finset.mem_singleton] at hS hS₀
    rw [hS, hS₀]
  · have hS := mainDiagHooks_mem_dsHookSets hx
    have hS₀ := mainDiagHooks_mem_dsHookSets hx₀
    have hs : ∑ h ∈ (YoungDiagram.ofPartition x.2).mainDiagHooks, h = 1 := by
      rw [sum_mainDiagHooks_eq_fst, hmax, dsLargestSize_two]
    have hs₀ : ∑ h ∈ (YoungDiagram.ofPartition x₀.2).mainDiagHooks, h = 1 := by
      rw [sum_mainDiagHooks_eq_fst, hmax₀, dsLargestSize_two]
    rw [YoungDiagram.dsHookSets_two] at hS hS₀
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS hS₀
    rcases hS with hS | hS <;> rcases hS₀ with hS₀ | hS₀ <;>
      rw [hS] at hs <;> rw [hS₀] at hs₀ <;> simp_all
  · rw [mainDiagHooks_of_largest_three_le_le_five ht3 ht5 hx hmax,
      mainDiagHooks_of_largest_three_le_le_five ht3 ht5 hx₀ hmax₀]
  · rw [mainDiagHooks_eq_optimalMaxHooks_of_largest ht6 hx hmax,
      mainDiagHooks_eq_optimalMaxHooks_of_largest ht6 hx₀ hmax₀]

/-- For every `1 ≤ t`, there exists a unique graded integer partition `(n, p)` with `IsDS t p`
and `n = dsLargestSize t`. -/
theorem existsUnique_partition_isDS_dsLargestSize {t : ℕ} (ht : 1 ≤ t) :
    ∃! x : Σ n : ℕ, n.Partition, IsDS t x.2 ∧ x.1 = dsLargestSize t := by
  simpa only [mem_dsPartitionSet_iff] using existsUnique_dsLargestSize ht

/-- For every `1 ≤ t`, the number of largest-size partitions in `dsPartitionSet t` is `1`. -/
theorem card_filter_dsLargestSize_eq_one {t : ℕ} (ht : 1 ≤ t) :
    ((dsPartitionSet t).filter fun x ↦ x.1 = dsLargestSize t).card = 1 := by
  obtain ⟨x₀, ⟨hx₀, hmax₀⟩, huniq⟩ := existsUnique_dsLargestSize ht
  have hfilt : ((dsPartitionSet t).filter fun x ↦ x.1 = dsLargestSize t) = {x₀} := by
    ext x
    rw [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hx, hmax⟩ ↦ huniq x ⟨hx, hmax⟩, fun h ↦ h ▸ ⟨hx₀, hmax₀⟩⟩
  rw [hfilt, Finset.card_singleton]

/-- Complete classification of the largest size $m(t)$ and uniqueness of the largest-size
partition in $\mathcal{DS}(t)$ for all $t \ge 1$. -/
theorem largestSize_theorem :
    dsLargestSize 1 = 0 ∧
      dsLargestSize 2 = 1 ∧
      (∀ t : ℕ, 3 ≤ t → t ≤ 5 → dsLargestSize t = 2 * t - 1) ∧
      (∀ t : ℕ, 6 ≤ t →
        (((Even t ∧ ((t : ℤ) / 2 - 1 - 2 * Int.floor (((2 * t + 1 : ℕ) : ℚ) / 12)) % 3 = 0) ∨
          (Odd t ∧ (((t : ℤ) - 1) / 2 - 2 * Int.floor (((2 * t + 1 : ℕ) : ℚ) / 12)) % 3 = 2)) →
          ((dsLargestSize t : ℕ) : ℚ) =
            (1 / 3 : ℚ) * ((t : ℚ) - 1) *
                ((t : ℚ) + 1 - 4 * (Int.floor (((2 * t + 1 : ℕ) : ℚ) / 12) : ℚ)) +
              (Int.floor (((2 * t + 1 : ℕ) : ℚ) / 12) : ℚ) *
                (2 * (t : ℚ) + 1 - 2 * (Int.floor (((2 * t + 1 : ℕ) : ℚ) / 12) : ℚ))) ∧
        (((Even t ∧ ((t : ℤ) / 2 - 1 - 2 * Int.floor (((2 * t + 1 : ℕ) : ℚ) / 12)) % 3 = 1) ∨
          (Odd t ∧ (((t : ℤ) - 1) / 2 - 2 * Int.floor (((2 * t + 1 : ℕ) : ℚ) / 12)) % 3 = 0)) →
          ((dsLargestSize t : ℕ) : ℚ) =
            (1 / 3 : ℚ) * ((t : ℚ) - 1) *
                ((t : ℚ) - 7 - 4 * (Int.floor (((2 * t + 1 : ℕ) : ℚ) / 12) : ℚ)) +
              ((Int.floor (((2 * t + 1 : ℕ) : ℚ) / 12) : ℚ) + 2) *
                (2 * (t : ℚ) - 3 - 2 * (Int.floor (((2 * t + 1 : ℕ) : ℚ) / 12) : ℚ))) ∧
        (((Even t ∧ ((t : ℤ) / 2 - 1 - 2 * Int.floor (((2 * t + 1 : ℕ) : ℚ) / 12)) % 3 = 2) ∨
          (Odd t ∧ (((t : ℤ) - 1) / 2 - 2 * Int.floor (((2 * t + 1 : ℕ) : ℚ) / 12)) % 3 = 1)) →
          ((dsLargestSize t : ℕ) : ℚ) =
            (1 / 3 : ℚ) * ((t : ℚ) - 1) *
                ((t : ℚ) - 3 - 4 * (Int.floor (((2 * t + 1 : ℕ) : ℚ) / 12) : ℚ)) +
              ((Int.floor (((2 * t + 1 : ℕ) : ℚ) / 12) : ℚ) + 1) *
                (2 * (t : ℚ) - 1 - 2 * (Int.floor (((2 * t + 1 : ℕ) : ℚ) / 12) : ℚ)))) ∧
      (∀ t : ℕ, 1 ≤ t →
        ((dsPartitionSet t).filter fun x ↦ x.1 = dsLargestSize t).card = 1 ∧
          ∃! x : Σ n : ℕ, n.Partition, x ∈ dsPartitionSet t ∧ x.1 = dsLargestSize t) :=
  ⟨dsLargestSize_one, dsLargestSize_two, fun _ ht3 ht5 ↦ dsLargestSize_of_three_le_le_five ht3 ht5,
    fun _ ht ↦ ⟨dsLargestSize_case_one ht, dsLargestSize_case_two ht, dsLargestSize_case_three ht⟩,
    fun _ ht ↦ ⟨card_filter_dsLargestSize_eq_one ht, existsUnique_dsLargestSize ht⟩⟩

/-! ### Table Verification (`3 ≤ t ≤ 26`) and Concrete Partition Witnesses -/

private theorem table_row_small {t v : ℕ} (ht3 : 3 ≤ t) (ht5 : t ≤ 5) (hv : 2 * t - 1 = v) :
    dsLargestSize t = v ∧
      ∀ x ∈ dsPartitionSet t, x.1 = dsLargestSize t →
        (YoungDiagram.ofPartition x.2).mainDiagHooks = {v} := by
  refine ⟨by rw [dsLargestSize_of_three_le_le_five ht3 ht5, hv], fun x hx hm ↦ ?_⟩
  rw [mainDiagHooks_of_largest_three_le_le_five ht3 ht5 hx hm, hv]

private theorem table_row_large {t v : ℕ} {S : Finset ℕ} (ht : 6 ≤ t)
    (hS : YoungDiagram.optimalMaxHooks t = S) (hv : ∑ h ∈ S, h = v) :
    dsLargestSize t = v ∧
      ∀ x ∈ dsPartitionSet t, x.1 = dsLargestSize t →
        (YoungDiagram.ofPartition x.2).mainDiagHooks = S :=
  ⟨by rw [dsLargestSize_eq_sum_optimalMaxHooks ht, hS, hv],
    fun x hx hm ↦ by rw [mainDiagHooks_eq_optimalMaxHooks_of_largest ht hx hm, hS]⟩

/-- Verification of every row of the largest-size table for `3 ≤ t ≤ 26`: exact values of
`dsLargestSize t` and exact maximizing main diagonal hook sets `mainDiagHooks`. -/
theorem tableLar_three_to_twentySix :
    (dsLargestSize 3 = 5 ∧ ∀ x ∈ dsPartitionSet 3, x.1 = dsLargestSize 3 →
      (YoungDiagram.ofPartition x.2).mainDiagHooks = {5}) ∧
    (dsLargestSize 4 = 7 ∧ ∀ x ∈ dsPartitionSet 4, x.1 = dsLargestSize 4 →
      (YoungDiagram.ofPartition x.2).mainDiagHooks = {7}) ∧
    (dsLargestSize 5 = 9 ∧ ∀ x ∈ dsPartitionSet 5, x.1 = dsLargestSize 5 →
      (YoungDiagram.ofPartition x.2).mainDiagHooks = {9}) ∧
    (dsLargestSize 6 = 16 ∧ ∀ x ∈ dsPartitionSet 6, x.1 = dsLargestSize 6 →
      (YoungDiagram.ofPartition x.2).mainDiagHooks = {11, 5}) ∧
    (dsLargestSize 7 = 22 ∧ ∀ x ∈ dsPartitionSet 7, x.1 = dsLargestSize 7 →
      (YoungDiagram.ofPartition x.2).mainDiagHooks = {13, 9}) ∧
    (dsLargestSize 8 = 26 ∧ ∀ x ∈ dsPartitionSet 8, x.1 = dsLargestSize 8 →
      (YoungDiagram.ofPartition x.2).mainDiagHooks = {15, 11}) ∧
    (dsLargestSize 9 = 33 ∧ ∀ x ∈ dsPartitionSet 9, x.1 = dsLargestSize 9 →
      (YoungDiagram.ofPartition x.2).mainDiagHooks = {17, 11, 5}) ∧
    (dsLargestSize 10 = 43 ∧ ∀ x ∈ dsPartitionSet 10, x.1 = dsLargestSize 10 →
      (YoungDiagram.ofPartition x.2).mainDiagHooks = {19, 15, 9}) ∧
    (dsLargestSize 11 = 51 ∧ ∀ x ∈ dsPartitionSet 11, x.1 = dsLargestSize 11 →
      (YoungDiagram.ofPartition x.2).mainDiagHooks = {21, 17, 13}) ∧
    (dsLargestSize 12 = 57 ∧ ∀ x ∈ dsPartitionSet 12, x.1 = dsLargestSize 12 →
      (YoungDiagram.ofPartition x.2).mainDiagHooks = {23, 19, 15}) ∧
    (dsLargestSize 13 = 70 ∧ ∀ x ∈ dsPartitionSet 13, x.1 = dsLargestSize 13 →
      (YoungDiagram.ofPartition x.2).mainDiagHooks = {25, 21, 15, 9}) ∧
    (dsLargestSize 14 = 82 ∧ ∀ x ∈ dsPartitionSet 14, x.1 = dsLargestSize 14 →
      (YoungDiagram.ofPartition x.2).mainDiagHooks = {27, 23, 19, 13}) ∧
    (dsLargestSize 15 = 92 ∧ ∀ x ∈ dsPartitionSet 15, x.1 = dsLargestSize 15 →
      (YoungDiagram.ofPartition x.2).mainDiagHooks = {29, 25, 21, 17}) ∧
    (dsLargestSize 16 = 103 ∧ ∀ x ∈ dsPartitionSet 16, x.1 = dsLargestSize 16 →
      (YoungDiagram.ofPartition x.2).mainDiagHooks = {31, 27, 21, 15, 9}) ∧
    (dsLargestSize 17 = 119 ∧ ∀ x ∈ dsPartitionSet 17, x.1 = dsLargestSize 17 →
      (YoungDiagram.ofPartition x.2).mainDiagHooks = {33, 29, 25, 19, 13}) ∧
    (dsLargestSize 18 = 133 ∧ ∀ x ∈ dsPartitionSet 18, x.1 = dsLargestSize 18 →
      (YoungDiagram.ofPartition x.2).mainDiagHooks = {35, 31, 27, 23, 17}) ∧
    (dsLargestSize 19 = 145 ∧ ∀ x ∈ dsPartitionSet 19, x.1 = dsLargestSize 19 →
      (YoungDiagram.ofPartition x.2).mainDiagHooks = {37, 33, 29, 25, 21}) ∧
    (dsLargestSize 20 = 162 ∧ ∀ x ∈ dsPartitionSet 20, x.1 = dsLargestSize 20 →
      (YoungDiagram.ofPartition x.2).mainDiagHooks = {39, 35, 31, 25, 19, 13}) ∧
    (dsLargestSize 21 = 180 ∧ ∀ x ∈ dsPartitionSet 21, x.1 = dsLargestSize 21 →
      (YoungDiagram.ofPartition x.2).mainDiagHooks = {41, 37, 33, 29, 23, 17}) ∧
    (dsLargestSize 22 = 196 ∧ ∀ x ∈ dsPartitionSet 22, x.1 = dsLargestSize 22 →
      (YoungDiagram.ofPartition x.2).mainDiagHooks = {43, 39, 35, 31, 27, 21}) ∧
    (dsLargestSize 23 = 211 ∧ ∀ x ∈ dsPartitionSet 23, x.1 = dsLargestSize 23 →
      (YoungDiagram.ofPartition x.2).mainDiagHooks = {45, 41, 37, 31, 25, 19, 13}) ∧
    (dsLargestSize 24 = 233 ∧ ∀ x ∈ dsPartitionSet 24, x.1 = dsLargestSize 24 →
      (YoungDiagram.ofPartition x.2).mainDiagHooks = {47, 43, 39, 35, 29, 23, 17}) ∧
    (dsLargestSize 25 = 253 ∧ ∀ x ∈ dsPartitionSet 25, x.1 = dsLargestSize 25 →
      (YoungDiagram.ofPartition x.2).mainDiagHooks = {49, 45, 41, 37, 33, 27, 21}) ∧
    (dsLargestSize 26 = 271 ∧ ∀ x ∈ dsPartitionSet 26, x.1 = dsLargestSize 26 →
      (YoungDiagram.ofPartition x.2).mainDiagHooks = {51, 47, 43, 39, 35, 31, 25}) :=
  ⟨table_row_small (by decide) (by decide) (by decide),
   table_row_small (by decide) (by decide) (by decide),
   table_row_small (by decide) (by decide) (by decide),
   table_row_large (by decide) (by decide) (by decide),
   table_row_large (by decide) (by decide) (by decide),
   table_row_large (by decide) (by decide) (by decide),
   table_row_large (by decide) (by decide) (by decide),
   table_row_large (by decide) (by decide) (by decide),
   table_row_large (by decide) (by decide) (by decide),
   table_row_large (by decide) (by decide) (by decide),
   table_row_large (by decide) (by decide) (by decide),
   table_row_large (by decide) (by decide) (by decide),
   table_row_large (by decide) (by decide) (by decide),
   table_row_large (by decide) (by decide) (by decide),
   table_row_large (by decide) (by decide) (by decide),
   table_row_large (by decide) (by decide) (by decide),
   table_row_large (by decide) (by decide) (by decide),
   table_row_large (by decide) (by decide) (by decide),
   table_row_large (by decide) (by decide) (by decide),
   table_row_large (by decide) (by decide) (by decide),
   table_row_large (by decide) (by decide) (by decide),
   table_row_large (by decide) (by decide) (by decide),
   table_row_large (by decide) (by decide) (by decide),
   table_row_large (by decide) (by decide) (by decide)⟩

private theorem rowLens_ofMainDiagHooks_pair {h₀ h₁ : ℕ} (hodd₀ : Odd h₀) (hodd₁ : Odd h₁)
    (h3 : 3 ≤ h₁) (h4 : h₁ + 4 ≤ h₀) :
    (YoungDiagram.ofMainDiagHooks {h₀, h₁}).rowLens =
      [(h₀ + 1) / 2, (h₁ + 3) / 2] ++
        List.replicate ((h₁ + 3) / 2 - 2) 2 ++
        List.replicate ((h₀ + 1) / 2 - (h₁ + 3) / 2) 1 := by
  have hodd : ∀ h ∈ ({h₀, h₁} : Finset ℕ), Odd h := fun h hh ↦ by
    rcases Finset.mem_insert.mp hh with rfl | hh'
    · exact hodd₀
    · rw [Finset.mem_singleton] at hh'; exact hh' ▸ hodd₁
  set μ := YoungDiagram.ofMainDiagHooks {h₀, h₁}
  have hsc := YoungDiagram.isSelfConjugate_ofMainDiagHooks {h₀, h₁}
  have hmd := YoungDiagram.mainDiagHooks_ofMainDiagHooks hodd
  have hdur : μ.durfee = 2 := by
    rw [YoungDiagram.durfee_ofMainDiagHooks hodd, Finset.card_pair (by omega)]
  have hm0 : μ.mainDiagHook 0 ∈ ({h₀, h₁} : Finset ℕ) :=
    hmd ▸ YoungDiagram.mem_mainDiagHooks_iff.mpr ⟨0, by rw [hdur]; decide, rfl⟩
  have hm1 : μ.mainDiagHook 1 ∈ ({h₀, h₁} : Finset ℕ) :=
    hmd ▸ YoungDiagram.mem_mainDiagHooks_iff.mpr ⟨1, by rw [hdur]; decide, rfl⟩
  have hanti : μ.mainDiagHook 1 < μ.mainDiagHook 0 :=
    μ.strictAntiOn_mainDiagHook (by rw [hdur]; decide) (by rw [hdur]; decide) zero_lt_one
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1
  have h0_eq : μ.mainDiagHook 0 = h₀ := by omega
  have h1_eq : μ.mainDiagHook 1 = h₁ := by omega
  have hr0 := hsc.mainDiagHook_add_two_mul_add_one (i := 0) (by rw [hdur]; decide)
  have hr1 := hsc.mainDiagHook_add_two_mul_add_one (i := 1) (by rw [hdur]; decide)
  rw [h0_eq, mul_zero, add_zero] at hr0
  rw [h1_eq] at hr1
  change h₀ + 1 = 2 * μ.rowLen 0 at hr0
  change h₁ + 2 * 1 + 1 = 2 * μ.rowLen 1 at hr1
  obtain ⟨k₀, hk₀⟩ := hodd₀; obtain ⟨k₁, hk₁⟩ := hodd₁
  set c₀ := (h₀ + 1) / 2
  set c₁ := (h₁ + 3) / 2
  have hc_lt : 2 ≤ c₁ ∧ c₁ < c₀ := by dsimp only [c₀, c₁]; omega
  have er0 : μ.rowLen 0 = c₀ := by dsimp only [c₀]; omega
  have er1 : μ.rowLen 1 = c₁ := by dsimp only [c₁]; omega
  have ec0 : μ.colLen 0 = c₀ := by rw [hsc.colLen_eq_rowLen, er0]
  have ec1 : μ.colLen 1 = c₁ := by rw [hsc.colLen_eq_rowLen, er1]
  have er_two : ∀ i, 2 ≤ i → i < c₁ → μ.rowLen i = 2 := fun i hi2 hic ↦ by
    have hge := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr (ec1 ▸ hic))
    have h2 : μ.rowLen 2 ≤ 2 := by
      by_contra! hgt
      have := YoungDiagram.lt_durfee_iff.mpr (YoungDiagram.mem_iff_lt_rowLen.mpr hgt); omega
    exact le_antisymm ((μ.rowLen_anti 2 i hi2).trans h2) hge
  have er_one : ∀ i, c₁ ≤ i → i < c₀ → μ.rowLen i = 1 := fun i hic1 hic0 ↦ by
    have hge := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr (ec0 ▸ hic0))
    have hle : μ.rowLen i ≤ 1 := by
      by_contra! hgt
      have := YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hgt); omega
    exact le_antisymm hle hge
  refine List.ext_getElem ?_ fun i hi _ ↦ ?_
  · rw [YoungDiagram.length_rowLens, ec0]
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]
    omega
  · rw [YoungDiagram.get_rowLens]
    rw [YoungDiagram.length_rowLens, ec0] at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ (2 ≤ i ∧ i < c₁) ∨ (c₁ ≤ i ∧ i < c₀)) with
      rfl | rfl | ⟨hi2, hic1⟩ | ⟨hic1, hic0⟩
    · simp [er0]
    · simp [er1]
    · rw [er_two i hi2 hic1]
      simp only [List.getElem_append, List.length_append, List.length_cons, List.length_nil,
        List.length_replicate]
      rw [dite_eq_left (by omega), dite_eq_right (by omega), List.getElem_replicate]
    · rw [er_one i hic1 hic0]
      simp only [List.getElem_append, List.length_append, List.length_cons, List.length_nil,
        List.length_replicate]
      rw [dite_eq_right (by omega), List.getElem_replicate]

private theorem witness_two_hooks_largest {t h₀ h₁ n : ℕ} (ht : 6 ≤ t) (hodd₀ : Odd h₀)
    (hodd₁ : Odd h₁) (h3 : 3 ≤ h₁) (h4 : h₁ + 4 ≤ h₀)
    (hopt : YoungDiagram.optimalMaxHooks t = {h₀, h₁}) (hsum : h₀ + h₁ = n) :
    ∃ p : Nat.Partition n,
      p.parts = (([(h₀ + 1) / 2, (h₁ + 3) / 2] ++
        List.replicate ((h₁ + 3) / 2 - 2) 2 ++
        List.replicate ((h₀ + 1) / 2 - (h₁ + 3) / 2) 1 : List ℕ) : Multiset ℕ) ∧
      IsDS t p ∧ n = dsLargestSize t ∧
        (YoungDiagram.ofPartition p).mainDiagHooks = {h₀, h₁} ∧
        (⟨n, p⟩ : Σ k : ℕ, k.Partition) ∈ dsPartitionSet t := by
  have hodd : ∀ h ∈ ({h₀, h₁} : Finset ℕ), Odd h := fun h hh ↦ by
    rcases Finset.mem_insert.mp hh with rfl | hh'
    · exact hodd₀
    · rw [Finset.mem_singleton] at hh'; exact hh' ▸ hodd₁
  set μ := YoungDiagram.ofMainDiagHooks {h₀, h₁}
  have hmd := YoungDiagram.mainDiagHooks_ofMainDiagHooks hodd
  have hcard : μ.card = n := by
    rw [YoungDiagram.card_eq_sum_mainDiagHooks, hmd, Finset.sum_pair (by omega), hsum]
  let p : Nat.Partition n := μ.toPartition hcard
  have hof : YoungDiagram.ofPartition p = μ := YoungDiagram.ofPartition_toPartition hcard
  have hds : IsDS t p := by
    rw [isDS_iff_ofPartition, hof, YoungDiagram.isDS_ofMainDiagHooks_iff (by omega) hodd,
      ← YoungDiagram.mem_dsHookSets_iff, ← hopt]
    exact YoungDiagram.optimalMaxHooks_mem_dsHookSets ht
  have hlrg : n = dsLargestSize t := by
    rw [dsLargestSize_eq_sum_optimalMaxHooks ht, hopt, Finset.sum_pair (by omega), hsum]
  exact ⟨p, by rw [YoungDiagram.toPartition_parts, rowLens_ofMainDiagHooks_pair hodd₀ hodd₁ h3 h4],
    hds, hlrg, by rw [hof, hmd], mem_dsPartitionSet_iff.mpr hds⟩

private theorem witness_fig_largest {t n : ℕ} {S : Finset ℕ} (ht : 6 ≤ t)
    (hopt : YoungDiagram.optimalMaxHooks t = S) (hsum : ∑ h ∈ S, h = n) :
    ∃ p : Nat.Partition n,
      IsDS t p ∧ n = dsLargestSize t ∧ (YoungDiagram.ofPartition p).mainDiagHooks = S ∧
        (⟨n, p⟩ : Σ k : ℕ, k.Partition) ∈ dsPartitionSet t := by
  have hS : S ∈ YoungDiagram.dsHookSets t := hopt ▸ YoungDiagram.optimalMaxHooks_mem_dsHookSets ht
  have hodd : ∀ h ∈ S, Odd h := fun _ ↦ YoungDiagram.odd_of_mem_dsHookSets hS
  set μ := YoungDiagram.ofMainDiagHooks S
  have hmd := YoungDiagram.mainDiagHooks_ofMainDiagHooks hodd
  have hcard : μ.card = n := by rw [YoungDiagram.card_eq_sum_mainDiagHooks, hmd, hsum]
  let p : Nat.Partition n := μ.toPartition hcard
  have hof : YoungDiagram.ofPartition p = μ := YoungDiagram.ofPartition_toPartition hcard
  have hds : IsDS t p := by
    rw [isDS_iff_ofPartition, hof, YoungDiagram.isDS_ofMainDiagHooks_iff (by omega) hodd,
      ← YoungDiagram.mem_dsHookSets_iff]
    exact hS
  have hlrg : n = dsLargestSize t := by rw [dsLargestSize_eq_sum_optimalMaxHooks ht, hopt, hsum]
  exact ⟨p, hds, hlrg, by rw [hof, hmd], mem_dsPartitionSet_iff.mpr hds⟩

/-- Concrete Section 3 partition witness at `t = 6` (Case (1)): `(6, 4, 2, 2, 1, 1) ⊢ 16` is the
unique largest-size partition in $\mathcal{DS}(6)$ with `mainDiagHooks = {11, 5}`. -/
theorem witness_largest_six :
    ∃ p : Nat.Partition 16,
      p.parts = {6, 4, 2, 2, 1, 1} ∧ IsDS 6 p ∧ 16 = dsLargestSize 6 ∧
        (YoungDiagram.ofPartition p).mainDiagHooks = {11, 5} ∧
        (⟨16, p⟩ : Σ n : ℕ, n.Partition) ∈ dsPartitionSet 6 := by
  obtain ⟨p, hp, hds, hlrg, hmd, hmem⟩ := witness_two_hooks_largest (t := 6) (h₀ := 11) (h₁ := 5)
    (n := 16) (by decide) ⟨5, rfl⟩ ⟨2, rfl⟩ (by decide) (by decide) (by decide) (by decide)
  exact ⟨p, by rw [hp]; decide, hds, hlrg, hmd, hmem⟩

/-- Concrete Section 3 partition witness at `t = 7` (Case (3)): `(7, 6, 2, 2, 2, 2, 1) ⊢ 22` is
the unique largest-size partition in $\mathcal{DS}(7)$ with `mainDiagHooks = {13, 9}`. -/
theorem witness_largest_seven :
    ∃ p : Nat.Partition 22,
      p.parts = {7, 6, 2, 2, 2, 2, 1} ∧ IsDS 7 p ∧ 22 = dsLargestSize 7 ∧
        (YoungDiagram.ofPartition p).mainDiagHooks = {13, 9} ∧
        (⟨22, p⟩ : Σ n : ℕ, n.Partition) ∈ dsPartitionSet 7 := by
  obtain ⟨p, hp, hds, hlrg, hmd, hmem⟩ := witness_two_hooks_largest (t := 7) (h₀ := 13) (h₁ := 9)
    (n := 22) (by decide) ⟨6, rfl⟩ ⟨4, rfl⟩ (by decide) (by decide) (by decide) (by decide)
  exact ⟨p, by rw [hp]; decide, hds, hlrg, hmd, hmem⟩

/-- Concrete Section 3 boundary witness at `t = 8` (Case (2)): `(8, 7, 2, 2, 2, 2, 2, 1) ⊢ 26` is
the unique largest-size partition in $\mathcal{DS}(8)$ with `mainDiagHooks = {15, 11}`. -/
theorem witness_largest_eight :
    ∃ p : Nat.Partition 26,
      p.parts = {8, 7, 2, 2, 2, 2, 2, 1} ∧ IsDS 8 p ∧ 26 = dsLargestSize 8 ∧
        (YoungDiagram.ofPartition p).mainDiagHooks = {15, 11} ∧
        (⟨26, p⟩ : Σ n : ℕ, n.Partition) ∈ dsPartitionSet 8 := by
  obtain ⟨p, hp, hds, hlrg, hmd, hmem⟩ := witness_two_hooks_largest (t := 8) (h₀ := 15) (h₁ := 11)
    (n := 26) (by decide) ⟨7, rfl⟩ ⟨5, rfl⟩ (by decide) (by decide) (by decide) (by decide)
  exact ⟨p, by rw [hp]; decide, hds, hlrg, hmd, hmem⟩

/-- Worked example at `t = 24` (Case (1)): there exists `p : Nat.Partition 233` in
$\mathcal{DS}(24)$ attaining `dsLargestSize 24 = 233` with `mainDiagHooks = {47, 43, ..., 17}`. -/
theorem figLar1_witness :
    ∃ p : Nat.Partition 233,
      IsDS 24 p ∧ 233 = dsLargestSize 24 ∧
        (YoungDiagram.ofPartition p).mainDiagHooks = {47, 43, 39, 35, 29, 23, 17} ∧
        (⟨233, p⟩ : Σ n : ℕ, n.Partition) ∈ dsPartitionSet 24 :=
  witness_fig_largest (t := 24) (n := 233) (S := {47, 43, 39, 35, 29, 23, 17})
    (by decide) (by decide) (by decide)

/-- Worked example at `t = 26` (Case (2)): there exists `p : Nat.Partition 271` in
$\mathcal{DS}(26)$ attaining `dsLargestSize 26 = 271` with `mainDiagHooks = {51, 47, ..., 25}`. -/
theorem figLar2_witness :
    ∃ p : Nat.Partition 271,
      IsDS 26 p ∧ 271 = dsLargestSize 26 ∧
        (YoungDiagram.ofPartition p).mainDiagHooks = {51, 47, 43, 39, 35, 31, 25} ∧
        (⟨271, p⟩ : Σ n : ℕ, n.Partition) ∈ dsPartitionSet 26 :=
  witness_fig_largest (t := 26) (n := 271) (S := {51, 47, 43, 39, 35, 31, 25})
    (by decide) (by decide) (by decide)

/-- Worked example at `t = 28` (Case (3)): there exists `p : Nat.Partition 316` in
$\mathcal{DS}(28)$ attaining `dsLargestSize 28 = 316` with `mainDiagHooks = {55, 51, ..., 21}`. -/
theorem figLar3_witness :
    ∃ p : Nat.Partition 316,
      IsDS 28 p ∧ 316 = dsLargestSize 28 ∧
        (YoungDiagram.ofPartition p).mainDiagHooks = {55, 51, 47, 43, 39, 33, 27, 21} ∧
        (⟨316, p⟩ : Σ n : ℕ, n.Partition) ∈ dsPartitionSet 28 :=
  witness_fig_largest (t := 28) (n := 316) (S := {55, 51, 47, 43, 39, 33, 27, 21})
    (by decide) (by decide) (by decide)

end Nat.Partition

end Papers.arxiv_2503_00896

end
