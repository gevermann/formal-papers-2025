module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Shakov,
   "A 2-Regular Sequence That Counts The Divisors of n^2 + 1", arXiv:2510.22805 (v1),
   https://arxiv.org/abs/2510.22805v1 (Journal of Integer Sequences 28 (2025), Article 25.6.2).
   Original paper copyright (c) 2025 Anton Shakov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Papers.arxiv_2510_22805.PairTree

import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Data.Set.Card
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# The $2$-Regular Sequence $s(n)$ and Divisor Counts of $m^2 + 1$

This module formalizes the $2$-regular integer sequence $s(n)$ (OEIS A383066) and the main result
(Theorem 4) of Anton Shakov, *"A $2$-Regular Sequence That Counts The Divisors of $n^2 + 1$"*
(`arXiv:2510.22805v1`):

- **Recursive definition of $s(n)$ (`Papers.arxiv_2510_22805.shakovSeq`)**:
  $s(1) = 0$, $s(2) = 1$, $s(3) = 1$, and for all $k \ge 1$,
  \[
    \begin{cases}
      s(4k) = 2 s(2k) - s(k), \\
      s(4k + 1) = 2 s(2k) + s(2k + 1), \\
      s(4k + 2) = 2 s(2k + 1) + s(2k), \\
      s(4k + 3) = 2 s(2k + 1) - s(k),
    \end{cases}
  \]
  extended by $s(0) = 0$ on $\mathbb{N}$.
- **$2$-regularity of $s(n)$ (`Papers.arxiv_2510_22805.isKRegular_two_shakovSeq`,
  `Papers.arxiv_2510_22805.isKRegular_two_shakovSeq_succ`)**: proof that $s$ and its $1$-indexed
  shift $k \mapsto s(k + 1)$ are $(\mathbb{Z}, 2)$-regular.
- **Agreement with the second-component tree
  (`Papers.arxiv_2510_22805.shakovSeq_eq_treeNode_snd`)**: for every $n \ge 1$, $s(n)$ equals the
  second component of the $n$-th breadth-first node `shakovTreeNode n` of the integer pair tree, so
  $s(n) \ge 0$ for all $n \in \mathbb{N}$ (`Papers.arxiv_2510_22805.shakovSeq_nonneg` and
  natural-valued lift `Papers.arxiv_2510_22805.shakovSeqNat`).
- **Row-palindrome symmetry (`Papers.arxiv_2510_22805.shakovSeq_row_symm`)**: on every row
  $n \ge 0$ ($2^n \le t < 2^{n+1}$), reading $s(t)$ left-to-right agrees with reading
  right-to-left: $s(2^n + 2^{n+1} - 1 - t) = s(t)$.
- **Fiber bijection and cardinality (`Papers.arxiv_2510_22805.shakovSeqFiberEquivDivisors`,
  `Papers.arxiv_2510_22805.ncard_shakovSeq_eq_sigma_zero`,
  `Papers.arxiv_2510_22805.ncard_shakovSeq_eq_card_divisors`)**: for every integer $m \ge 0$, the
  fiber $\{n \ge 1 \mid s(n) = m\}$ bijects with `(m ^ 2 + 1).divisors`
  (`Papers.arxiv_2510_22805.coe_shakovSeqFiberEquivDivisors_apply`,
  `Papers.arxiv_2510_22805.shakovTreeNode_coe_shakovSeqFiberEquivDivisors_symm`), is finite, and
  has cardinality $\tau(m^2 + 1) = \sigma_0(m^2 + 1) = \#(m^2 + 1).\mathrm{divisors}$.
- **Formal generating function (`Papers.arxiv_2510_22805.hasSum_shakovSeq_X_pow`,
  `Papers.arxiv_2510_22805.summable_sigma_zero_X_pow`,
  `Papers.arxiv_2510_22805.tsum_sigma_zero_eq_tsum_shakovSeq`,
  `Papers.arxiv_2510_22805.tsum_sigma_zero_eq_tsum_shakovSeq_int`)**: in the formal power series
  ring $\mathbb{Z}\llbracket X \rrbracket$ equipped with its coefficientwise product topology
  (`PowerSeries.WithPiTopology` over discrete $\mathbb{Z}$), both sides are summable and satisfy
  \[
    \sum_{m \ge 0} \tau(m^2 + 1)\, X^m = \sum_{n \ge 1} X^{s(n)}.
  \]

## Main declarations

- `Papers.arxiv_2510_22805.shakovSeq`, `Papers.arxiv_2510_22805.shakovSeq_one`,
  `Papers.arxiv_2510_22805.shakovSeq_two`, `Papers.arxiv_2510_22805.shakovSeq_three`,
  `Papers.arxiv_2510_22805.shakovSeq_four_mul`,
  `Papers.arxiv_2510_22805.shakovSeq_four_mul_add_one`,
  `Papers.arxiv_2510_22805.shakovSeq_four_mul_add_two`,
  `Papers.arxiv_2510_22805.shakovSeq_four_mul_add_three`
- `Papers.arxiv_2510_22805.isKRegular_two_shakovSeq`,
  `Papers.arxiv_2510_22805.isKRegular_two_shakovSeq_succ`
- `Papers.arxiv_2510_22805.shakovSeq_eq_treeNode_snd`,
  `Papers.arxiv_2510_22805.shakovSeq_nonneg`, `Papers.arxiv_2510_22805.shakovSeqNat`,
  `Papers.arxiv_2510_22805.shakovSeqNat_eq_treeNode_snd`,
  `Papers.arxiv_2510_22805.shakovSeq_row_symm`
- `Papers.arxiv_2510_22805.shakovSeqFiberEquivDivisors`,
  `Papers.arxiv_2510_22805.coe_shakovSeqFiberEquivDivisors_apply`,
  `Papers.arxiv_2510_22805.shakovTreeNode_coe_shakovSeqFiberEquivDivisors_symm`,
  `Papers.arxiv_2510_22805.finite_shakovSeq_fiber`,
  `Papers.arxiv_2510_22805.ncard_shakovSeq_eq_sigma_zero`,
  `Papers.arxiv_2510_22805.ncard_shakovSeq_int_eq_sigma_zero`,
  `Papers.arxiv_2510_22805.ncard_shakovSeq_eq_card_divisors`,
  `Papers.arxiv_2510_22805.shakovSeqFiberFinset`,
  `Papers.arxiv_2510_22805.card_shakovSeqFiberFinset_eq_sigma_zero`
- `Papers.arxiv_2510_22805.summable_sigma_zero_X_pow`,
  `Papers.arxiv_2510_22805.summable_shakovSeq_X_pow`,
  `Papers.arxiv_2510_22805.hasSum_shakovSeq_X_pow`,
  `Papers.arxiv_2510_22805.tsum_sigma_zero_eq_tsum_shakovSeq`,
  `Papers.arxiv_2510_22805.tsum_sigma_zero_eq_tsum_shakovSeq_int`,
  `Papers.arxiv_2510_22805.tsum_sigma_zero_eq_tsum_shakovSeq_succ`

## Source correspondence

- `main.tex` (`arXiv:2510.22805v1`, Section 1):
  - Theorem 4 (`\label{main}`, `lines 117–135`, proof `lines 136–304`):
    `Papers.arxiv_2510_22805.shakovSeq`, `Papers.arxiv_2510_22805.isKRegular_two_shakovSeq`,
    `Papers.arxiv_2510_22805.shakovSeq_eq_treeNode_snd`,
    `Papers.arxiv_2510_22805.shakovSeq_row_symm` (`line 290`),
    `Papers.arxiv_2510_22805.shakovSeqFiberEquivDivisors`,
    `Papers.arxiv_2510_22805.coe_shakovSeqFiberEquivDivisors_apply`,
    `Papers.arxiv_2510_22805.shakovTreeNode_coe_shakovSeqFiberEquivDivisors_symm`,
    `Papers.arxiv_2510_22805.ncard_shakovSeq_eq_sigma_zero`,
    `Papers.arxiv_2510_22805.ncard_shakovSeq_int_eq_sigma_zero`,
    `Papers.arxiv_2510_22805.summable_sigma_zero_X_pow`,
    `Papers.arxiv_2510_22805.summable_shakovSeq_X_pow`,
    `Papers.arxiv_2510_22805.hasSum_shakovSeq_X_pow`,
    `Papers.arxiv_2510_22805.tsum_sigma_zero_eq_tsum_shakovSeq`,
    `Papers.arxiv_2510_22805.tsum_sigma_zero_eq_tsum_shakovSeq_int`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_22805

open TauCeti PaperLib.Computability
open scoped ArithmeticFunction.sigma PowerSeries PowerSeries.WithPiTopology

/-! ### Recursive definition and $2$-regularity of $s(n)$ -/

section SequenceDefinition

/-- The $2$-regular integer sequence $s : \mathbb{N} \to \mathbb{Z}$ (OEIS A383066), defined
recursively for $n \ge 1$ with $s(1) = 0$, $s(2) = 1$, $s(3) = 1$, and extended by $s(0) = 0$. -/
def shakovSeq : ℕ → ℤ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 1
  | n + 4 =>
    let k := (n + 4) / 4
    match (n + 4) % 4 with
    | 0 => 2 * shakovSeq (2 * k) - shakovSeq k
    | 1 => 2 * shakovSeq (2 * k) + shakovSeq (2 * k + 1)
    | 2 => 2 * shakovSeq (2 * k + 1) + shakovSeq (2 * k)
    | _ => 2 * shakovSeq (2 * k + 1) - shakovSeq k
termination_by n => n

@[simp, grind =]
theorem shakovSeq_zero : shakovSeq 0 = 0 := by
  simp [shakovSeq]

/-- Initial condition $s(1) = 0$. -/
@[simp, grind =]
theorem shakovSeq_one : shakovSeq 1 = 0 := by
  simp [shakovSeq]

/-- Initial condition $s(2) = 1$. -/
@[simp, grind =]
theorem shakovSeq_two : shakovSeq 2 = 1 := by
  simp [shakovSeq]

/-- Initial condition $s(3) = 1$. -/
@[simp, grind =]
theorem shakovSeq_three : shakovSeq 3 = 1 := by
  simp [shakovSeq]

/-- First recurrence $s(4k) = 2 s(2k) - s(k)$, holding for all $k \in \mathbb{N}$. -/
@[simp, grind =]
theorem shakovSeq_four_mul (k : ℕ) :
    shakovSeq (4 * k) = 2 * shakovSeq (2 * k) - shakovSeq k := by
  cases k with
  | zero => simp
  | succ m =>
    have h1 : 4 * (m + 1) = (4 * m) + 4 := by omega
    rw [h1, shakovSeq]
    have hdiv : (4 * m + 4) / 4 = m + 1 := by omega
    have hmod : (4 * m + 4) % 4 = 0 := by omega
    simp [hdiv, hmod]

/-- Second recurrence $s(4k + 1) = 2 s(2k) + s(2k + 1)$ for all $k \ge 1$. -/
theorem shakovSeq_four_mul_add_one {k : ℕ} (hk : 1 ≤ k) :
    shakovSeq (4 * k + 1) = 2 * shakovSeq (2 * k) + shakovSeq (2 * k + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h1 : 4 * (1 + m) + 1 = (4 * m + 1) + 4 := by omega
  rw [h1, shakovSeq]
  have hdiv : (4 * m + 1 + 4) / 4 = 1 + m := by omega
  have hmod : (4 * m + 1 + 4) % 4 = 1 := by omega
  simp [hdiv, hmod]

/-- Third recurrence $s(4k + 2) = 2 s(2k + 1) + s(2k)$ for all $k \ge 1$. -/
theorem shakovSeq_four_mul_add_two {k : ℕ} (hk : 1 ≤ k) :
    shakovSeq (4 * k + 2) = 2 * shakovSeq (2 * k + 1) + shakovSeq (2 * k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h1 : 4 * (1 + m) + 2 = (4 * m + 2) + 4 := by omega
  rw [h1, shakovSeq]
  have hdiv : (4 * m + 2 + 4) / 4 = 1 + m := by omega
  have hmod : (4 * m + 2 + 4) % 4 = 2 := by omega
  simp [hdiv, hmod]

/-- Fourth recurrence $s(4k + 3) = 2 s(2k + 1) - s(k)$ for all $k \ge 1$. -/
theorem shakovSeq_four_mul_add_three {k : ℕ} (hk : 1 ≤ k) :
    shakovSeq (4 * k + 3) = 2 * shakovSeq (2 * k + 1) - shakovSeq k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h1 : 4 * (1 + m) + 3 = (4 * m + 3) + 4 := by omega
  rw [h1, shakovSeq]
  have hdiv : (4 * m + 3 + 4) / 4 = 1 + m := by omega
  have hmod : (4 * m + 3 + 4) % 4 = 3 := by omega
  simp [hdiv, hmod]

/-- Initial terms $s(1) = 0$, $s(2) = 1$, $s(3) = 1$, $s(4) = 2$, $s(5) = 3$, $s(6) = 3$,
$s(7) = 2$. -/
theorem shakovSeq_initial_seven :
    (shakovSeq 1, shakovSeq 2, shakovSeq 3, shakovSeq 4, shakovSeq 5, shakovSeq 6, shakovSeq 7) =
      (0, 1, 1, 2, 3, 3, 2) := by
  have h4 : shakovSeq 4 = 2 := by simpa using shakovSeq_four_mul 1
  have h5 : shakovSeq 5 = 3 := by simpa using shakovSeq_four_mul_add_one (le_rfl : 1 ≤ 1)
  have h6 : shakovSeq 6 = 3 := by simpa using shakovSeq_four_mul_add_two (le_rfl : 1 ≤ 1)
  have h7 : shakovSeq 7 = 2 := by simpa using shakovSeq_four_mul_add_three (le_rfl : 1 ≤ 1)
  simp [h4, h5, h6, h7]

/-- The sequence `shakovSeq` is $(\mathbb{Z}, 2)$-regular. -/
theorem isKRegular_two_shakovSeq : IsKRegular ℤ 2 shakovSeq := by
  refine isKRegular_of_dyadic_recurrence (E := 2) (N := 1) (by omega) fun r hr ↦ ?_
  have hs0 : shakovSeq ∈ Submodule.span ℤ (boundedKernel 2 1 shakovSeq) :=
    Submodule.subset_span (self_mem_boundedKernel 2 1 shakovSeq)
  have hs20 : (fun k ↦ shakovSeq (2 * k)) ∈ Submodule.span ℤ (boundedKernel 2 1 shakovSeq) :=
    Submodule.subset_span (mem_boundedKernel.mpr ⟨1, le_rfl, 0, by omega, by simp⟩)
  have hs21 : (fun k ↦ shakovSeq (2 * k + 1)) ∈ Submodule.span ℤ (boundedKernel 2 1 shakovSeq) :=
    Submodule.subset_span (mem_boundedKernel.mpr ⟨1, le_rfl, 1, by omega, by simp⟩)
  have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hr_cases with rfl | rfl | rfl | rfl
  · refine ⟨2 • (fun k ↦ shakovSeq (2 * k)) - shakovSeq,
      Submodule.sub_mem _ (Submodule.smul_mem _ _ hs20) hs0, fun k _ ↦ ?_⟩
    simp [zsmul_eq_mul]
  · refine ⟨2 • (fun k ↦ shakovSeq (2 * k)) + (fun k ↦ shakovSeq (2 * k + 1)),
      Submodule.add_mem _ (Submodule.smul_mem _ _ hs20) hs21, fun k hk ↦ ?_⟩
    simpa [zsmul_eq_mul] using shakovSeq_four_mul_add_one hk
  · refine ⟨2 • (fun k ↦ shakovSeq (2 * k + 1)) + (fun k ↦ shakovSeq (2 * k)),
      Submodule.add_mem _ (Submodule.smul_mem _ _ hs21) hs20, fun k hk ↦ ?_⟩
    simpa [zsmul_eq_mul] using shakovSeq_four_mul_add_two hk
  · refine ⟨2 • (fun k ↦ shakovSeq (2 * k + 1)) - shakovSeq,
      Submodule.sub_mem _ (Submodule.smul_mem _ _ hs21) hs0, fun k hk ↦ ?_⟩
    simpa [zsmul_eq_mul] using shakovSeq_four_mul_add_three hk

/-- The $1$-indexed shift $k \mapsto s(k + 1)$ of `shakovSeq` is $(\mathbb{Z}, 2)$-regular. -/
theorem isKRegular_two_shakovSeq_succ : IsKRegular ℤ 2 (fun k ↦ shakovSeq (k + 1)) :=
  isKRegular_two_shakovSeq.comp_add_one

end SequenceDefinition

/-! ### Identification with the second-component tree -/

section TreeIdentification

/-- Linear dependency identities between three generations of second pair components for any
$(d, m)$ with $d \ge 1$ and $d \mid m^2 + 1$:
- $m_{L^2} = 2 m_L - m$,
- $m_{RL} = 2 m_L + m_R$,
- $m_{LR} = 2 m_R + m_L$,
- $m_{R^2} = 2 m_R - m$. -/
theorem shakovTree_generation_relations {d m : ℕ} (hd1 : 1 ≤ d) (hd : d ∣ m ^ 2 + 1) :
    ((shakovLeft (shakovLeft (d, m))).2 : ℤ) =
        2 * ((shakovLeft (d, m)).2 : ℤ) - (m : ℤ) ∧
      ((shakovRight (shakovLeft (d, m))).2 : ℤ) =
        2 * ((shakovLeft (d, m)).2 : ℤ) + ((shakovRight (d, m)).2 : ℤ) ∧
      ((shakovLeft (shakovRight (d, m))).2 : ℤ) =
        2 * ((shakovRight (d, m)).2 : ℤ) + ((shakovLeft (d, m)).2 : ℤ) ∧
      ((shakovRight (shakovRight (d, m))).2 : ℤ) =
        2 * ((shakovRight (d, m)).2 : ℤ) - (m : ℤ) := by
  obtain ⟨q, hq⟩ := hd
  have hdiv_q : (m ^ 2 + 1) / d = q := by rw [hq, Nat.mul_div_right q hd1]
  have hq1 : 1 ≤ q := by
    by_contra h0
    have hz : q = 0 := by omega
    rw [hz, mul_zero] at hq
    omega
  have hdiv_md : ((m + d) ^ 2 + 1) / d = q + 2 * m + d := by
    have hnum : (m + d) ^ 2 + 1 = d * (q + 2 * m + d) := by
      calc
        (m + d) ^ 2 + 1 = (m ^ 2 + 1) + d * (2 * m + d) := by ring
        _ = d * q + d * (2 * m + d) := by rw [hq]
        _ = d * (q + 2 * m + d) := by ring
    rw [hnum, Nat.mul_div_right _ hd1]
  have hdiv_mq : ((m + q) ^ 2 + 1) / (q + 2 * m + d) = q := by
    have hnum : (m + q) ^ 2 + 1 = (q + 2 * m + d) * q := by
      calc
        (m + q) ^ 2 + 1 = (m ^ 2 + 1) + q * (2 * m + q) := by ring
        _ = d * q + q * (2 * m + q) := by rw [hq]
        _ = (q + 2 * m + d) * q := by ring
    rw [hnum, Nat.mul_div_right _ (by omega)]
  simp only [shakovLeft_apply, shakovRight_apply, hdiv_q, hdiv_md, hdiv_mq]
  refine ⟨by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring⟩

/-- For every $n \ge 1$, $s(n)$ equals the second component `(shakovTreeNode n).2` of the $n$-th
node of the integer pair tree. -/
theorem shakovSeq_eq_treeNode_snd {n : ℕ} (hn : 1 ≤ n) :
    shakovSeq n = ((shakovTreeNode n).2 : ℤ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn3 : n ≤ 3
    · have hcases : n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases hcases with rfl | rfl | rfl
      · simp
      · have h2 : shakovTreeNode 2 = (1, 1) := by
          simpa using shakovTreeNode_two_mul (le_rfl : 1 ≤ 1)
        simp [h2]
      · have h3 : shakovTreeNode 3 = (2, 1) := by
          simpa using shakovTreeNode_two_mul_add_one (le_rfl : 1 ≤ 1)
        simp [h3]
    · have hk1 : 1 ≤ n / 4 := by omega
      let k := n / 4
      obtain ⟨hdk1, hdk⟩ := shakovTreeNode_div_pair k
      have hrel := shakovTree_generation_relations hdk1 hdk
      rw [Prod.eta (shakovTreeNode k)] at hrel
      obtain ⟨hLL, hRL, hLR, hRR⟩ := hrel
      have ih_k : shakovSeq k = ((shakovTreeNode k).2 : ℤ) := ih k (by omega) hk1
      have ih_2k : shakovSeq (2 * k) = ((shakovTreeNode (2 * k)).2 : ℤ) :=
        ih (2 * k) (by omega) (by omega)
      have ih_2k1 : shakovSeq (2 * k + 1) = ((shakovTreeNode (2 * k + 1)).2 : ℤ) :=
        ih (2 * k + 1) (by omega) (by omega)
      rw [shakovTreeNode_two_mul hk1] at ih_2k
      rw [shakovTreeNode_two_mul_add_one hk1] at ih_2k1
      have hmod : n = 4 * k ∨ n = 4 * k + 1 ∨ n = 4 * k + 2 ∨ n = 4 * k + 3 := by omega
      rcases hmod with h0 | h1 | h2 | h3
      · rw [h0, shakovSeq_four_mul, ih_2k, ih_k]
        have hnode : shakovTreeNode (4 * k) = shakovLeft (shakovLeft (shakovTreeNode k)) := by
          have h4 : 4 * k = 2 * (2 * k) := by ring
          rw [h4, shakovTreeNode_two_mul (by omega), shakovTreeNode_two_mul hk1]
        rw [hnode, hLL]
      · rw [h1, shakovSeq_four_mul_add_one hk1, ih_2k, ih_2k1]
        have hnode : shakovTreeNode (4 * k + 1) = shakovRight (shakovLeft (shakovTreeNode k)) := by
          have h4 : 4 * k + 1 = 2 * (2 * k) + 1 := by ring
          rw [h4, shakovTreeNode_two_mul_add_one (by omega), shakovTreeNode_two_mul hk1]
        rw [hnode, hRL]
      · rw [h2, shakovSeq_four_mul_add_two hk1, ih_2k1, ih_2k]
        have hnode : shakovTreeNode (4 * k + 2) = shakovLeft (shakovRight (shakovTreeNode k)) := by
          have h4 : 4 * k + 2 = 2 * (2 * k + 1) := by ring
          rw [h4, shakovTreeNode_two_mul (by omega), shakovTreeNode_two_mul_add_one hk1]
        rw [hnode, hLR]
      · rw [h3, shakovSeq_four_mul_add_three hk1, ih_2k1, ih_k]
        have hnode : shakovTreeNode (4 * k + 3) =
            shakovRight (shakovRight (shakovTreeNode k)) := by
          have h4 : 4 * k + 3 = 2 * (2 * k + 1) + 1 := by ring
          rw [h4, shakovTreeNode_two_mul_add_one (by omega), shakovTreeNode_two_mul_add_one hk1]
        rw [hnode, hRR]

/-- Every value $s(n)$ ($n \in \mathbb{N}$) is nonnegative. -/
theorem shakovSeq_nonneg (n : ℕ) : 0 ≤ shakovSeq n := by
  cases n with
  | zero => simp
  | succ m =>
    rw [shakovSeq_eq_treeNode_snd (Nat.succ_pos m)]
    exact Int.natCast_nonneg _

/-- Natural-valued version of $s(n)$: `(shakovTreeNode n).2` for $n \ge 1$ and $0$ at $n = 0$,
satisfying `(shakovSeqNat n : ℤ) = shakovSeq n` everywhere. -/
def shakovSeqNat (n : ℕ) : ℕ :=
  (shakovSeq n).toNat

/-- Definitional unfolding of `Papers.arxiv_2510_22805.shakovSeqNat`. -/
theorem shakovSeqNat_def (n : ℕ) : shakovSeqNat n = (shakovSeq n).toNat := by
  rfl

@[simp, grind =]
theorem coe_shakovSeqNat (n : ℕ) : (shakovSeqNat n : ℤ) = shakovSeq n :=
  Int.toNat_of_nonneg (shakovSeq_nonneg n)

@[simp]
theorem shakovSeqNat_zero : shakovSeqNat 0 = 0 := by
  simp [shakovSeqNat_def]

@[simp]
theorem shakovSeqNat_one : shakovSeqNat 1 = 0 := by
  simp [shakovSeqNat_def]

@[simp]
theorem shakovSeqNat_two : shakovSeqNat 2 = 1 := by
  simp [shakovSeqNat_def]

@[simp]
theorem shakovSeqNat_three : shakovSeqNat 3 = 1 := by
  simp [shakovSeqNat_def]

/-- For every $n \ge 1$, `shakovSeqNat n` equals `(shakovTreeNode n).2`. -/
theorem shakovSeqNat_eq_treeNode_snd {n : ℕ} (hn : 1 ≤ n) :
    shakovSeqNat n = (shakovTreeNode n).2 := by
  exact_mod_cast (coe_shakovSeqNat n).trans (shakovSeq_eq_treeNode_snd hn)

/-- Row-palindrome symmetry of `shakovSeq`: on every row $n \ge 0$ ($2^n \le t < 2^{n+1}$),
reading the row right-to-left agrees with reading left-to-right:
$s(2^n + 2^{n+1} - 1 - t) = s(t)$. -/
theorem shakovSeq_row_symm {n t : ℕ} (hlo : 2 ^ n ≤ t) (hhi : t < 2 ^ (n + 1)) :
    shakovSeq (2 ^ n + 2 ^ (n + 1) - 1 - t) = shakovSeq t := by
  induction n using Nat.strong_induction_on generalizing t with
  | ind n ih =>
    cases n with
    | zero =>
      have ht : t = 1 := by simp at hlo hhi; omega
      subst ht
      rfl
    | succ m =>
      cases m with
      | zero =>
        have ht : t = 2 ∨ t = 3 := by norm_num at hlo hhi; omega
        rcases ht with rfl | rfl <;> simp
      | succ r =>
        have hpow_lo : 2 ^ (r + 1 + 1) = 4 * 2 ^ r := by ring
        have hpow_hi : 2 ^ (r + 1 + 1 + 1) = 4 * 2 ^ (r + 1) := by ring
        have hpow1 : 2 ^ (r + 1) = 2 * 2 ^ r := pow_succ' 2 r
        have hpow2 : 2 ^ (r + 1 + 1) = 2 * 2 ^ (r + 1) := pow_succ' 2 (r + 1)
        let k := t / 4
        have hk_lo : 2 ^ r ≤ k := by rw [hpow_lo] at hlo; omega
        have hk_hi : k < 2 ^ (r + 1) := by rw [hpow_hi] at hhi; omega
        have hk1 : 1 ≤ k := le_trans Nat.one_le_two_pow hk_lo
        let k' := 2 ^ r + 2 ^ (r + 1) - 1 - k
        have hk'_lo : 2 ^ r ≤ k' := by omega
        have hk'_hi : k' < 2 ^ (r + 1) := by omega
        have hk'1 : 1 ≤ k' := le_trans Nat.one_le_two_pow hk'_lo
        have h2k_lo : 2 ^ (r + 1) ≤ 2 * k := by rw [hpow1]; omega
        have h2k_hi : 2 * k < 2 ^ (r + 1 + 1) := by rw [hpow2]; omega
        have h2k1_lo : 2 ^ (r + 1) ≤ 2 * k + 1 := by rw [hpow1]; omega
        have h2k1_hi : 2 * k + 1 < 2 ^ (r + 1 + 1) := by rw [hpow2]; omega
        have ih_k : shakovSeq k' = shakovSeq k := ih r (by omega) hk_lo hk_hi
        have ih_2k : shakovSeq (2 * k' + 1) = shakovSeq (2 * k) := by
          have hsym := ih (r + 1) (by omega) h2k_lo h2k_hi
          have hidx : 2 ^ (r + 1) + 2 ^ (r + 1 + 1) - 1 - 2 * k = 2 * k' + 1 := by
            rw [hpow1, hpow2]
            omega
          rwa [hidx] at hsym
        have ih_2k1 : shakovSeq (2 * k') = shakovSeq (2 * k + 1) := by
          have hsym := ih (r + 1) (by omega) h2k1_lo h2k1_hi
          have hidx : 2 ^ (r + 1) + 2 ^ (r + 1 + 1) - 1 - (2 * k + 1) = 2 * k' := by
            rw [hpow1, hpow2]
            omega
          rwa [hidx] at hsym
        have hmod : t = 4 * k ∨ t = 4 * k + 1 ∨ t = 4 * k + 2 ∨ t = 4 * k + 3 := by omega
        rcases hmod with ht | ht | ht | ht <;> rw [ht]
        · have hidx : 2 ^ (r + 1 + 1) + 2 ^ (r + 1 + 1 + 1) - 1 - 4 * k = 4 * k' + 3 := by
            rw [hpow_lo, hpow_hi]
            omega
          rw [hidx, shakovSeq_four_mul_add_three hk'1, shakovSeq_four_mul, ih_2k, ih_k]
        · have hidx : 2 ^ (r + 1 + 1) + 2 ^ (r + 1 + 1 + 1) - 1 - (4 * k + 1) = 4 * k' + 2 := by
            rw [hpow_lo, hpow_hi]
            omega
          rw [hidx, shakovSeq_four_mul_add_two hk'1, shakovSeq_four_mul_add_one hk1,
            ih_2k, ih_2k1]
        · have hidx : 2 ^ (r + 1 + 1) + 2 ^ (r + 1 + 1 + 1) - 1 - (4 * k + 2) = 4 * k' + 1 := by
            rw [hpow_lo, hpow_hi]
            omega
          rw [hidx, shakovSeq_four_mul_add_one hk'1, shakovSeq_four_mul_add_two hk1,
            ih_2k1, ih_2k]
        · have hidx : 2 ^ (r + 1 + 1) + 2 ^ (r + 1 + 1 + 1) - 1 - (4 * k + 3) = 4 * k' := by
            rw [hpow_lo, hpow_hi]
            omega
          rw [hidx, shakovSeq_four_mul, shakovSeq_four_mul_add_three hk1, ih_2k1, ih_k]

end TreeIdentification

/-! ### Main Theorem: Fiber Cardinalities and Generating Function -/

section MainTheorem

/-- Along any binary tree path `w` from $(1, 0)$, the second component is at least `w.length`. -/
theorem length_le_shakovTreeWalk_snd (w : List Bool) :
    w.length ≤ (shakovTreeWalk w).2 := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton u b ih =>
    obtain ⟨hdu1, hdu⟩ := shakovTreeWalk_div_pair u
    have hlt : (shakovTreeWalk u).2 < (shakovTreeWalk (u ++ [b])).2 := by
      have heq : shakovTreeWalk (u ++ [b]) = shakovStep b (shakovTreeWalk u) := by
        cases b <;> simp
      rw [heq]
      simpa only [Prod.eta] using snd_lt_shakovStep hdu1 hdu b
    simp only [List.length_append, List.length_singleton]
    omega

/-- Upper bound on positive indices realizing a given value $m$: if $n \ge 1$ and $s(n) = m$,
then $n < 2^{m + 1}$. -/
theorem lt_two_pow_succ_of_shakovSeq_eq {n m : ℕ} (hn : 1 ≤ n) (hsn : shakovSeq n = (m : ℤ)) :
    n < 2 ^ (m + 1) := by
  have hm : (shakovTreeNode n).2 = m := by
    have h1 := shakovSeq_eq_treeNode_snd hn
    omega
  rw [shakovTreeNode_def] at hm
  have hlen : (posToTreePath n).length ≤ m := by
    rw [← hm]
    exact length_le_shakovTreeWalk_snd (posToTreePath n)
  have hb := (treePathToPos_bounds (posToTreePath n)).2
  rw [treePathToPos_posToTreePath hn] at hb
  exact lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ hlen))

/-- Strict positivity $s(n) \ge 1$ for all $n \ge 2$ (`n = 1` is the unique positive index with
$s(n) = 0$). -/
theorem one_le_shakovSeq_of_two_le {n : ℕ} (hn : 2 ≤ n) : 1 ≤ shakovSeq n := by
  by_contra hlt
  have h0 : shakovSeq n = 0 := by
    have hnn := shakovSeq_nonneg n
    omega
  have hbound : n < 2 ^ (0 + 1) := lt_two_pow_succ_of_shakovSeq_eq (by omega) (by simpa using h0)
  omega

/-- Explicit bijection between the fiber $\{n \in \mathbb{N} \mid 1 \le n \wedge s(n) = m\}$ and
the finite set of divisors `(m ^ 2 + 1).divisors`. -/
noncomputable def shakovSeqFiberEquivDivisors (m : ℕ) :
    {n : ℕ // 1 ≤ n ∧ shakovSeq n = (m : ℤ)} ≃ (m ^ 2 + 1).divisors where
  toFun x :=
    ⟨(shakovTreeNode x.1).1, by
      obtain ⟨hd1, hd⟩ := shakovTreeNode_div_pair x.1
      have hm : (shakovTreeNode x.1).2 = m := by
        have h1 := shakovSeq_eq_treeNode_snd x.2.1
        have h2 := x.2.2
        omega
      rw [hm] at hd
      exact Nat.mem_divisors.mpr ⟨hd, by positivity⟩⟩
  invFun d :=
    ⟨treePathToPos (existsUnique_shakovTreeWalk
        (Nat.pos_of_mem_divisors d.2) (Nat.dvd_of_mem_divisors d.2)).choose,
      by
        let hex := existsUnique_shakovTreeWalk
          (Nat.pos_of_mem_divisors d.2) (Nat.dvd_of_mem_divisors d.2)
        refine ⟨one_le_treePathToPos hex.choose, ?_⟩
        rw [shakovSeq_eq_treeNode_snd (one_le_treePathToPos hex.choose),
          shakovTreeNode_def, posToTreePath_treePathToPos, hex.choose_spec.1]⟩
  left_inv x := by
    ext
    dsimp only
    let hex := existsUnique_shakovTreeWalk
      (shakovTreeNode_div_pair x.1).1
      (by
        obtain ⟨_, hd⟩ := shakovTreeNode_div_pair x.1
        have hm : (shakovTreeNode x.1).2 = m := by
          have h1 := shakovSeq_eq_treeNode_snd x.2.1
          have h2 := x.2.2
          omega
        rwa [hm] at hd)
    have hwalk : shakovTreeWalk (posToTreePath x.1) = ((shakovTreeNode x.1).1, m) := by
      rw [← shakovTreeNode_def]
      refine Prod.ext rfl ?_
      have h1 := shakovSeq_eq_treeNode_snd x.2.1
      have h2 := x.2.2
      omega
    have heq_w : posToTreePath x.1 = hex.choose := hex.choose_spec.2 (posToTreePath x.1) hwalk
    rw [← heq_w, treePathToPos_posToTreePath x.2.1]
  right_inv d := by
    ext
    dsimp only
    let hex := existsUnique_shakovTreeWalk
      (Nat.pos_of_mem_divisors d.2) (Nat.dvd_of_mem_divisors d.2)
    rw [shakovTreeNode_def, posToTreePath_treePathToPos, hex.choose_spec.1]

/-- Forward evaluation of `Papers.arxiv_2510_22805.shakovSeqFiberEquivDivisors`: an index `x`
in the fiber over `m` maps to the first component `(shakovTreeNode x.1).1` of its pair-tree node. -/
@[simp, grind =]
theorem coe_shakovSeqFiberEquivDivisors_apply (m : ℕ)
    (x : {n : ℕ // 1 ≤ n ∧ shakovSeq n = (m : ℤ)}) :
    ((shakovSeqFiberEquivDivisors m x : (m ^ 2 + 1).divisors) : ℕ) =
      (shakovTreeNode x.1).1 := by
  rfl

/-- Inverse characterization of `Papers.arxiv_2510_22805.shakovSeqFiberEquivDivisors`: the
breadth-first index assigned to a divisor `d` of `m ^ 2 + 1` has pair-tree node `(d.1, m)`. -/
@[simp, grind =]
theorem shakovTreeNode_coe_shakovSeqFiberEquivDivisors_symm (m : ℕ)
    (d : (m ^ 2 + 1).divisors) :
    shakovTreeNode ((shakovSeqFiberEquivDivisors m).symm d).1 = (d.1, m) := by
  let x := (shakovSeqFiberEquivDivisors m).symm d
  have h1 : (shakovTreeNode x.1).1 = d.1 := by
    rw [← coe_shakovSeqFiberEquivDivisors_apply m x]
    exact congrArg Subtype.val ((shakovSeqFiberEquivDivisors m).apply_symm_apply d)
  have h2 : (shakovTreeNode x.1).2 = m := by
    have hs := shakovSeq_eq_treeNode_snd x.2.1
    have hx := x.2.2
    omega
  exact Prod.ext h1 h2

/-- For every integer $m \ge 0$, the fiber $\{n \in \mathbb{N} \mid 1 \le n \wedge s(n) = m\}$ is
finite. -/
theorem finite_shakovSeq_fiber (m : ℕ) :
    {n : ℕ | 1 ≤ n ∧ shakovSeq n = (m : ℤ)}.Finite := by
  refine (Set.finite_Iio (2 ^ (m + 1))).subset fun n hn ↦ ?_
  exact lt_two_pow_succ_of_shakovSeq_eq hn.1 hn.2

/-- Counting form of the divisor-occurrence identity: for every integer $m \ge 0$, the number of
occurrences of $m$ in $(s(n))_{n \ge 1}$ equals $\tau(m^2 + 1) = \sigma_0(m^2 + 1)$. -/
theorem ncard_shakovSeq_eq_sigma_zero (m : ℕ) :
    {n : ℕ | 1 ≤ n ∧ shakovSeq n = (m : ℤ)}.ncard = σ 0 (m ^ 2 + 1) := by
  have heqv : ↑{n : ℕ | 1 ≤ n ∧ shakovSeq n = (m : ℤ)} ≃ (m ^ 2 + 1).divisors :=
    (Equiv.subtypeEquivRight fun _ ↦ Iff.rfl).trans (shakovSeqFiberEquivDivisors m)
  rw [ArithmeticFunction.sigma_zero_apply, ← Nat.card_coe_set_eq, Nat.card_congr heqv,
    Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Integer-binder version of the divisor-occurrence identity: for every integer $m \ge 0$,
$\#\{n \ge 1 \mid s(n) = m\} = \tau(m^2 + 1)$. -/
theorem ncard_shakovSeq_int_eq_sigma_zero {m : ℤ} (hm : 0 ≤ m) :
    {n : ℕ | 1 ≤ n ∧ shakovSeq n = m}.ncard = σ 0 (m.toNat ^ 2 + 1) := by
  conv_lhs => rw [← Int.toNat_of_nonneg hm]
  exact ncard_shakovSeq_eq_sigma_zero m.toNat

/-- Divisor-finset cardinality version of the divisor-occurrence identity:
$\#\{n \ge 1 \mid s(n) = m\} = \#(m^2 + 1).\mathrm{divisors}$. -/
theorem ncard_shakovSeq_eq_card_divisors (m : ℕ) :
    {n : ℕ | 1 ≤ n ∧ shakovSeq n = (m : ℤ)}.ncard = (m ^ 2 + 1).divisors.card := by
  rw [ncard_shakovSeq_eq_sigma_zero, ArithmeticFunction.sigma_zero_apply]

/-- Canonical `Finset` representing the fiber $\{n \ge 1 \mid s(n) = m\}$ via the explicit upper
bound $n < 2^{m + 1}$. -/
def shakovSeqFiberFinset (m : ℕ) : Finset ℕ :=
  (Finset.Ico 1 (2 ^ (m + 1))).filter fun n ↦ shakovSeq n = (m : ℤ)

/-- Membership in `shakovSeqFiberFinset m` iff $1 \le n$ and $s(n) = m$. -/
@[simp, grind =]
theorem mem_shakovSeqFiberFinset {m n : ℕ} :
    n ∈ shakovSeqFiberFinset m ↔ 1 ≤ n ∧ shakovSeq n = (m : ℤ) := by
  simp only [shakovSeqFiberFinset, Finset.mem_filter, Finset.mem_Ico]
  exact ⟨fun ⟨⟨h1, _⟩, hs⟩ ↦ ⟨h1, hs⟩,
    fun ⟨h1, hs⟩ ↦ ⟨⟨h1, lt_two_pow_succ_of_shakovSeq_eq h1 hs⟩, hs⟩⟩

/-- Set coercion of `shakovSeqFiberFinset m`. -/
@[simp]
theorem coe_shakovSeqFiberFinset (m : ℕ) :
    (shakovSeqFiberFinset m : Set ℕ) = {n : ℕ | 1 ≤ n ∧ shakovSeq n = (m : ℤ)} := by
  ext n
  simp

/-- `Finset.card` form of the divisor-occurrence identity:
`(shakovSeqFiberFinset m).card = σ 0 (m ^ 2 + 1)`. -/
theorem card_shakovSeqFiberFinset_eq_sigma_zero (m : ℕ) :
    (shakovSeqFiberFinset m).card = σ 0 (m ^ 2 + 1) := by
  rw [← Set.ncard_coe_finset, coe_shakovSeqFiberFinset, ncard_shakovSeq_eq_sigma_zero]

/-! ### Formal Power Series Generating Function Identity -/

section GeneratingFunction

/-- Over any commutative ring $R$ equipped with a topology, the monomial family
$n \mapsto X^{s(n)}$ ($n \ge 1$) is summable in `PowerSeries.WithPiTopology` and has sum
$\sum_{m \ge 0} \tau(m^2 + 1) X^m$. -/
theorem hasSum_shakovSeq_X_pow (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun n : {n : ℕ // 1 ≤ n} ↦ (PowerSeries.X : R⟦X⟧) ^ shakovSeqNat n.1)
      (PowerSeries.mk fun m ↦ (σ 0 (m ^ 2 + 1) : R)) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro m
  rw [PowerSeries.coeff_mk]
  let emb : {x : ℕ // x ∈ shakovSeqFiberFinset m} ↪ {n : ℕ // 1 ≤ n} :=
    { toFun := fun x ↦ ⟨x.1, (mem_shakovSeqFiberFinset.mp x.2).1⟩
      inj' := fun a b h ↦ Subtype.ext (Subtype.mk.inj h) }
  let S : Finset {n : ℕ // 1 ≤ n} := (shakovSeqFiberFinset m).attach.map emb
  have hcard : S.card = σ 0 (m ^ 2 + 1) := by
    simp [S, card_shakovSeqFiberFinset_eq_sigma_zero]
  have hmem : ∀ n : {n : ℕ // 1 ≤ n}, n ∈ S ↔ m = shakovSeqNat n.1 := by
    intro n
    simp only [S, Finset.mem_map, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨⟨a, ha⟩, heq⟩
      have ha_eq : a = n.1 := Subtype.mk.inj heq
      have hs := (mem_shakovSeqFiberFinset.mp ha).2
      have hc := coe_shakovSeqNat a
      rw [← ha_eq]
      omega
    · intro hm
      have ha : n.1 ∈ shakovSeqFiberFinset m := by
        rw [mem_shakovSeqFiberFinset]
        exact ⟨n.2, by rw [← coe_shakovSeqNat n.1, ← hm]⟩
      exact ⟨⟨n.1, ha⟩, rfl⟩
  let fCoeff : {n : ℕ // 1 ≤ n} → R := fun i ↦
    PowerSeries.coeff m ((PowerSeries.X : R⟦X⟧) ^ shakovSeqNat i.1)
  have hsum : ∑ i ∈ S, fCoeff i = (σ 0 (m ^ 2 + 1) : R) := by
    have h1 : ∀ i ∈ S, fCoeff i = (1 : R) := by
      intro i hi
      simp only [fCoeff, PowerSeries.coeff_X_pow]
      rw [ite_eq_left_iff]
      exact fun hne ↦ absurd ((hmem i).mp hi) hne
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_one, hcard]
  rw [← hsum]
  refine hasSum_sum_of_ne_finset_zero fun i hi ↦ ?_
  simp only [PowerSeries.coeff_X_pow]
  rw [ite_eq_right_iff]
  intro hm
  exact absurd ((hmem i).mpr hm) hi

/-- Summability of $m \mapsto \tau(m^2 + 1) X^m$ in `PowerSeries.WithPiTopology` over any
topological commutative ring $R$. -/
theorem summable_sigma_zero_X_pow (R : Type*) [CommRing R] [TopologicalSpace R] :
    Summable (fun m : ℕ ↦ PowerSeries.C (σ 0 (m ^ 2 + 1) : R) * (PowerSeries.X : R⟦X⟧) ^ m) := by
  let F : R⟦X⟧ := PowerSeries.mk fun m ↦ (σ 0 (m ^ 2 + 1) : R)
  refine (PowerSeries.hasSum_of_monomials_self F |>.congr_fun fun m ↦ ?_).summable
  rw [PowerSeries.coeff_mk, PowerSeries.monomial_eq_C_mul_X_pow]

/-- Summability of $(n \ge 1) \mapsto X^{s(n)}$ in `PowerSeries.WithPiTopology` over any
topological commutative ring $R$. -/
theorem summable_shakovSeq_X_pow (R : Type*) [CommRing R] [TopologicalSpace R] :
    Summable (fun n : {n : ℕ // 1 ≤ n} ↦ (PowerSeries.X : R⟦X⟧) ^ shakovSeqNat n.1) :=
  (hasSum_shakovSeq_X_pow R).summable

/-- Formal power series generating function identity: in the formal power series ring
$R\llbracket X \rrbracket$ equipped with its coefficientwise product topology over any $T_2$
commutative ring $R$,
\[
  \sum_{m \ge 0} \tau(m^2 + 1)\, X^m = \sum_{n \ge 1} X^{s(n)}.
\] -/
theorem tsum_sigma_zero_eq_tsum_shakovSeq (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    (∑' m : ℕ, PowerSeries.C (σ 0 (m ^ 2 + 1) : R) * (PowerSeries.X : R⟦X⟧) ^ m) =
      ∑' n : {n : ℕ // 1 ≤ n}, (PowerSeries.X : R⟦X⟧) ^ shakovSeqNat n.1 := by
  let F : R⟦X⟧ := PowerSeries.mk fun m ↦ (σ 0 (m ^ 2 + 1) : R)
  have hLHS : HasSum (fun m : ℕ ↦ PowerSeries.C (σ 0 (m ^ 2 + 1) : R) *
      (PowerSeries.X : R⟦X⟧) ^ m) F := by
    have hmon := PowerSeries.hasSum_of_monomials_self F
    refine hmon.congr_fun fun m ↦ ?_
    rw [PowerSeries.coeff_mk, PowerSeries.monomial_eq_C_mul_X_pow]
  have hRHS := hasSum_shakovSeq_X_pow R
  rw [hLHS.tsum_eq, hRHS.tsum_eq]

/-- Concrete $\mathbb{Z}\llbracket X \rrbracket$ specialization of the formal generating function
identity $\sum_{m \ge 0} \tau(m^2 + 1)\, X^m = \sum_{n \ge 1} X^{s(n)}$. -/
theorem tsum_sigma_zero_eq_tsum_shakovSeq_int :
    (∑' m : ℕ, PowerSeries.C (σ 0 (m ^ 2 + 1) : ℤ) * (PowerSeries.X : ℤ⟦X⟧) ^ m) =
      ∑' n : {n : ℕ // 1 ≤ n}, (PowerSeries.X : ℤ⟦X⟧) ^ shakovSeqNat n.1 :=
  tsum_sigma_zero_eq_tsum_shakovSeq ℤ

/-- Shifted-index version of the formal generating function identity:
$\sum_{m = 0}^{\infty} \tau(m^2 + 1) X^m = \sum_{k = 0}^{\infty} X^{s(k + 1)}$ in
$R\llbracket X \rrbracket$ over any $T_2$ commutative ring $R$. -/
theorem tsum_sigma_zero_eq_tsum_shakovSeq_succ (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    (∑' m : ℕ, PowerSeries.C (σ 0 (m ^ 2 + 1) : R) * (PowerSeries.X : R⟦X⟧) ^ m) =
      ∑' k : ℕ, (PowerSeries.X : R⟦X⟧) ^ shakovSeqNat (k + 1) := by
  rw [tsum_sigma_zero_eq_tsum_shakovSeq R]
  let eqv : ℕ ≃ {n : ℕ // 1 ≤ n} :=
    { toFun := fun k ↦ ⟨k + 1, Nat.succ_pos k⟩
      invFun := fun n ↦ n.1 - 1
      left_inv := fun k ↦ Nat.add_sub_cancel k 1
      right_inv := fun n ↦ Subtype.ext (Nat.sub_add_cancel n.2) }
  exact (Equiv.tsum_eq eqv fun n ↦ (PowerSeries.X : R⟦X⟧) ^ shakovSeqNat n.1).symm

end GeneratingFunction

end MainTheorem

end Papers.arxiv_2510_22805
