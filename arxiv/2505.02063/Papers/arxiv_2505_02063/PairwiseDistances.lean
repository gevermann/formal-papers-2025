module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emirhan Hacioğlu, "Generalizations of
   Certain Classes of Single-Valued Mappings to Multivalued Cases", arXiv:2505.02063,
   https://arxiv.org/abs/2505.02063. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02063.Preliminaries

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Sort

/-!
# Multivalued Mappings Contracting Total Pairwise Distances

This module formalizes Section 3 (`main.tex` lines 216–405, excluding Corollaries 2 and 4 in
`Papers/arxiv_2505_02063/Preliminaries.lean`) of Emirhan Hacioğlu, *Generalizations of Certain
Classes of Single-Valued Mappings to Multivalued Cases* (`arXiv:2505.02063v1`), in Lean with
standard axioms.

## Main declarations

- `Papers.arxiv_2505_02063.totalPairwiseDist`,
  `Papers.arxiv_2505_02063.totalPairwiseSupDist`: total pairwise distance
  $S(x_1, \dots, x_n) = \sum_{1 \le i < j \le n} d(x_i, x_j)$ on $X$ and total pairwise
  $\delta$-distance $S(A_1, \dots, A_n) = \sum_{1 \le i < j \le n} \delta(A_i, A_j)$ on
  $\mathrm{CB}(X)$, together with nonnegativity, pairwise bounds, permutation invariance,
  `Fin.cons` / `Fin.append` block decompositions, and singleton-embedding identities.
- `Papers.arxiv_2505_02063.ContractsTotalPairwiseDistWith`,
  `Papers.arxiv_2505_02063.ContractsTotalPairwiseDist`: single-valued mappings contracting total
  pairwise distances between $n$ points (`main.tex` lines 227–234).
- `Papers.arxiv_2505_02063.MultivaluedContractsTotalPairwiseDistWith`,
  `Papers.arxiv_2505_02063.MultivaluedContractsTotalPairwiseDist`: multivalued mappings
  $T : X \to \mathrm{CB}(X)$ contracting total pairwise distances between $n$ points
  (`main.tex` lines 242–250).
- `Papers.arxiv_2505_02063.MultivaluedContractsTrianglePerimetersWith`,
  `Papers.arxiv_2505_02063.MultivaluedContractsTrianglePerimeters`,
  `Papers.arxiv_2505_02063.multivaluedContractsTrianglePerimeters_iff_totalPairwise_three`:
  multivalued mappings contracting perimeters of triangles (`main.tex` lines 375–383) and their
  equivalence with the $n = 3$ total pairwise distance contraction condition.
- `Papers.arxiv_2505_02063.multivaluedContractsTotalPairwiseDist_of_card_range_eq`: Proposition 2
  (`main.tex` lines 252–299), descending from $n$-tuples of range cardinality $k$ ($2 \le k \le
  n - 1$) to $k$-point total pairwise distance contractions.
- `Papers.arxiv_2505_02063.multivaluedContractsTotalPairwiseDist_of_lt`: Proposition 3
  (`main.tex` lines 301–309), ascending from $m$-point to $n$-point total pairwise distance
  contractions for $2 \le m < n$.
- `Papers.arxiv_2505_02063.exists_isMultivaluedPrimePeriodicPt_of_totalPairwiseDist`: Theorem 2
  (`main.tex` lines 311–374), existence of a periodic point of prime period $k \in \{1, \dots,
  n - 1\}$ on a complete metric space with $|X| \ge n$.
- `Papers.arxiv_2505_02063.exists_minimalPeriod_lt_of_contractsTotalPairwiseDist`: Corollary 1
  (`main.tex` lines 385–390), single-valued prime periodic point existence via `singletonMap`.
- `Papers.arxiv_2505_02063.exists_isMultivaluedFixedPoint_of_forall_not_primePeriod_two`,
  `Papers.arxiv_2505_02063` /
    `.exists_fixedPoint_and_primePeriod_two_of_multivaluedContractsTrianglePerimeters`,
  `Papers.arxiv_2505_02063.exists_isMultivaluedFixedPoint_iff_of_singleton_at_fixed`: Corollary 3
  (`main.tex` lines 397–400), its valid ($\Leftarrow$) fixed-point existence implication, a
  $4$-point complete metric space counterexample to the ($\Rightarrow$) implication, and the
  repaired equivalence when $Tz = \{z\}$ at fixed points.

## Source correspondence

- Section 3, total pairwise distance on $X$ (`main.tex` lines 221–225): `totalPairwiseDist`.
- Section 3, Definition 3 (`main.tex` lines 227–234): `ContractsTotalPairwiseDistWith`,
  `ContractsTotalPairwiseDist`.
- Section 3, total pairwise $\delta$-distance on $\mathrm{CB}(X)$ (`main.tex` lines 236–240):
  `totalPairwiseSupDist`.
- Section 3, Definition 4 (`main.tex` lines 242–250):
  `MultivaluedContractsTotalPairwiseDistWith`, `MultivaluedContractsTotalPairwiseDist`.
- Section 3, Proposition 2 (`main.tex` lines 252–299):
  `multivaluedContractsTotalPairwiseDist_of_card_range_eq`.
- Section 3, Proposition 3 (`main.tex` lines 301–309):
  `multivaluedContractsTotalPairwiseDist_of_lt`.
- Section 3, Theorem 2 (`main.tex` lines 311–374):
  `exists_isMultivaluedPrimePeriodicPt_of_totalPairwiseDist`.
- Section 3, Definition 5 (`main.tex` lines 375–383):
  `MultivaluedContractsTrianglePerimetersWith`, `MultivaluedContractsTrianglePerimeters`,
  `multivaluedContractsTrianglePerimeters_iff_totalPairwise_three`.
- Section 3, Corollary 1 (`main.tex` lines 385–390):
  `exists_minimalPeriod_lt_of_contractsTotalPairwiseDist`.
- Section 3, Corollary 3 (`main.tex` lines 397–400):
  `exists_isMultivaluedFixedPoint_of_forall_not_primePeriod_two`,
  `exists_fixedPoint_and_primePeriod_two_of_multivaluedContractsTrianglePerimeters`,
  `exists_isMultivaluedFixedPoint_iff_of_singleton_at_fixed`.

## Formalization Notes

1. **Proposition 2 diagonal $\delta$-distance (`main.tex` line 278)**: The text writes
   $S(Tx_i, \dots, Tx_i) = 0$. For multivalued $T : X \to \mathrm{CB}(X)$,
   $\delta(Tx_i, Tx_i) = \mathrm{diam}(Tx_i) \ge 0$ need not vanish; because
   $S(Tx_i, \dots, Tx_i) \ge 0$ appears on the left-hand side of the contraction inequality,
   dropping these nonnegative terms preserves the inequality and Proposition 2 holds verbatim.
2. **Theorem 2 limit closure (`main.tex` lines 365–372)**: The text applies the $n$-point
   contraction inequality to $(n + 2)$-tuples $(x_*, x_{n-1}, x_{n-2}, \dots, x_{2n-1})$, which
   have length $n + 2 \ne n$ and fail pairwise distinctness whenever $x_m = x_*$ infinitely often.
   Splitting into whether $\{m \mid x_m = x_*\}$ is infinite (direct closure) or finite (applying
   the $n$-point inequality to $(x_*, x_m, \dots, x_{m+n-2})$ for large $m$) yields $x_* \in Tx_*$
   under the exact hypotheses of Theorem 2.
3. **Corollary 3 forward direction (`main.tex` lines 397–400)**: For a multivalued mapping
   $T : X \to \mathrm{CB}(X)$ contracting perimeters of triangles, admitting a fixed point
   $z \in Tz$ does not imply the absence of periodic points of prime period $2$, because
   $\delta(Tz, Tz) = \mathrm{diam}(Tz)$ can be strictly positive. On `EquilateralFourPoint`,
   $T(a) = \{a, b\}$ and $T(b) = T(c) = T(d) = \{a\}$ contracts triangle perimeters with constant
   $2/3$ and has both the fixed point $a$ and the prime-period-$2$ point $b$. The ($\Leftarrow$)
   existence implication holds on complete spaces with $|X| \ge 3$, and the full equivalence is
   restored when $Tz = \{z\}$ at every fixed point $z$.
-/

public section

open Filter Function Set
open scoped ENNReal Topology

namespace Papers.arxiv_2505_02063

/-! ### Private Double-Sum Utilities over Ordered Pairs `i < j` -/

section OrderedPairSums

private lemma finSumLt_nonneg {n : ℕ} {f : Fin n → Fin n → ℝ}
    (hf : ∀ i j : Fin n, i < j → 0 ≤ f i j) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n with i < j, f i j :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j hj ↦ hf i j (Finset.mem_filter.mp hj).2

private lemma le_finSumLt_of_lt {n : ℕ} {f : Fin n → Fin n → ℝ}
    (hf : ∀ a b : Fin n, a < b → 0 ≤ f a b) {i j : Fin n} (hij : i < j) :
    f i j ≤ ∑ a : Fin n, ∑ b : Fin n with a < b, f a b := by
  calc f i j
      ≤ ∑ b : Fin n with i < b, f i b :=
        Finset.single_le_sum (fun b hb ↦ hf i b (Finset.mem_filter.mp hb).2)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩)
    _ ≤ ∑ a : Fin n, ∑ b : Fin n with a < b, f a b :=
        Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b hb ↦
          hf a b (Finset.mem_filter.mp hb).2) (Finset.mem_univ i)

private lemma sum_sum_ne_eq_two_mul_finSumLt {n : ℕ} {f : Fin n → Fin n → ℝ}
    (hsym : ∀ i j : Fin n, f i j = f j i) :
    (∑ i : Fin n, ∑ j : Fin n with i ≠ j, f i j) =
      2 * ∑ i : Fin n, ∑ j : Fin n with i < j, f i j := by
  have hsplit : ∀ i : Fin n,
      (∑ j : Fin n with i ≠ j, f i j) =
        (∑ j : Fin n with i < j, f i j) + (∑ j : Fin n with j < i, f i j) := by
    intro i
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun j : Fin n ↦ i ≠ j)
      (fun j : Fin n ↦ i < j)]
    congr 1 <;> refine Finset.sum_congr ?_ (fun _ _ ↦ rfl) <;> ext j <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    · exact ⟨fun h ↦ h.2, fun h ↦ ⟨ne_of_lt h, h⟩⟩
    · exact ⟨fun h ↦ lt_of_le_of_ne h.2 (Ne.symm h.1), fun h ↦ ⟨ne_of_gt h, le_of_lt h⟩⟩
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap :
      (∑ i : Fin n, ∑ j : Fin n with j < i, f i j) =
        ∑ i : Fin n, ∑ j : Fin n with i < j, f i j := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    simp_rw [hsym]
  rw [hswap, ← two_mul]

private lemma finSumLt_comp_equiv {m n : ℕ} {α : Type*} (x : Fin n → α) (e : Fin m ≃ Fin n)
    (f : α → α → ℝ) (hsym : ∀ a b : α, f a b = f b a) :
    (∑ i : Fin m, ∑ j : Fin m with i < j, f (x (e i)) (x (e j))) =
      ∑ i : Fin n, ∑ j : Fin n with i < j, f (x i) (x j) := by
  have h2 :
      2 * (∑ i : Fin m, ∑ j : Fin m with i < j, f (x (e i)) (x (e j))) =
        2 * ∑ i : Fin n, ∑ j : Fin n with i < j, f (x i) (x j) := by
    rw [← sum_sum_ne_eq_two_mul_finSumLt (fun _ _ ↦ hsym _ _),
      ← sum_sum_ne_eq_two_mul_finSumLt (fun _ _ ↦ hsym _ _)]
    simp only [Finset.sum_filter]
    exact Fintype.sum_equiv e
      (fun i : Fin m ↦ ∑ j : Fin m, if i ≠ j then f (x (e i)) (x (e j)) else 0)
      (fun i : Fin n ↦ ∑ j : Fin n, if i ≠ j then f (x i) (x j) else 0)
      fun i ↦ Fintype.sum_equiv e _ _ fun j ↦ by simp [e.injective.ne_iff]
  linarith

private lemma finSumLt_append {k r : ℕ} {α : Type*} (x : Fin k → α) (y : Fin r → α)
    (f : α → α → ℝ) :
    (∑ i : Fin (k + r), ∑ j : Fin (k + r) with i < j,
        f (Fin.append x y i) (Fin.append x y j)) =
      (∑ i : Fin k, ∑ j : Fin k with i < j, f (x i) (x j)) +
        (∑ i : Fin k, ∑ u : Fin r, f (x i) (y u)) +
        (∑ u : Fin r, ∑ v : Fin r with u < v, f (y u) (y v)) := by
  simp only [Fin.sum_univ_add]
  have h1 :
      (∑ i : Fin k, ∑ j : Fin (k + r) with Fin.castAdd r i < j,
          f (Fin.append x y (Fin.castAdd r i)) (Fin.append x y j)) =
        (∑ i : Fin k, ∑ j : Fin k with i < j, f (x i) (x j)) +
          ∑ i : Fin k, ∑ u : Fin r, f (x i) (y u) := by
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) Finset.sum_add_distrib
    rw [Finset.sum_filter, Fin.sum_univ_add]
    congr 1
    · simp only [Fin.append_left, Fin.lt_def, Fin.val_castAdd, Finset.sum_filter]
    · simp only [Fin.append_left, Fin.append_right]
      refine Finset.sum_congr rfl fun u _ ↦ ite_eq_left_iff.mpr fun h ↦ ?_
      simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at h
      omega
  have h2 :
      (∑ u : Fin r, ∑ j : Fin (k + r) with Fin.natAdd k u < j,
          f (Fin.append x y (Fin.natAdd k u)) (Fin.append x y j)) =
        ∑ u : Fin r, ∑ v : Fin r with u < v, f (y u) (y v) := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_filter, Fin.sum_univ_add]
    have hzero :
        (∑ j : Fin k,
            if Fin.natAdd k u < Fin.castAdd r j then
              f (Fin.append x y (Fin.natAdd k u)) (Fin.append x y (Fin.castAdd r j))
            else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ ?_
      simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at h
      omega
    rw [hzero, zero_add]
    simp only [Fin.append_right, Fin.lt_def, Fin.val_natAdd, Nat.add_lt_add_iff_left,
      Finset.sum_filter]
  rw [h1, h2]

private lemma finSumLt_three {α : Type*} (x : Fin 3 → α) (f : α → α → ℝ) :
    (∑ i : Fin 3, ∑ j : Fin 3 with i < j, f (x i) (x j)) =
      f (x 0) (x 1) + f (x 0) (x 2) + f (x 1) (x 2) := by
  simp only [Finset.sum_filter, Fin.sum_univ_three, Fin.isValue]
  simp only [show ¬ ((0 : Fin 3) < 0) by decide, show (0 : Fin 3) < 1 by decide,
    show (0 : Fin 3) < 2 by decide, show ¬ ((1 : Fin 3) < 0) by decide,
    show ¬ ((1 : Fin 3) < 1) by decide, show (1 : Fin 3) < 2 by decide,
    show ¬ ((2 : Fin 3) < 0) by decide, show ¬ ((2 : Fin 3) < 1) by decide,
    show ¬ ((2 : Fin 3) < 2) by decide, ↓reduceIte, zero_add, add_zero, add_assoc]

end OrderedPairSums

/-! ### Total Pairwise Distances on $X$ and on $\mathrm{CB}(X)$ -/

section TotalPairwiseDist

variable {X : Type*} [PseudoMetricSpace X]

/-- Total pairwise distance $S(x_1, \dots, x_n) = \sum_{1 \le i < j \le n} d(x_i, x_j)$ of an
$n$-tuple $x : \mathrm{Fin}\,n \to X$ in a pseudometric space. -/
@[expose] def totalPairwiseDist {n : ℕ} (x : Fin n → X) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n with i < j, dist (x i) (x j)

/-- Definitional unfolding of `totalPairwiseDist`. -/
lemma totalPairwiseDist_def {n : ℕ} (x : Fin n → X) :
    totalPairwiseDist x = ∑ i : Fin n, ∑ j : Fin n with i < j, dist (x i) (x j) :=
  rfl

/-- Nonnegativity of `totalPairwiseDist`: $0 \le S(x_1, \dots, x_n)$. -/
theorem totalPairwiseDist_nonneg {n : ℕ} (x : Fin n → X) : 0 ≤ totalPairwiseDist x :=
  finSumLt_nonneg fun _ _ _ ↦ dist_nonneg

/-- For $i < j$, $d(x_i, x_j) \le S(x_1, \dots, x_n)$. -/
theorem dist_le_totalPairwiseDist_of_lt {n : ℕ} (x : Fin n → X) {i j : Fin n} (hij : i < j) :
    dist (x i) (x j) ≤ totalPairwiseDist x :=
  le_finSumLt_of_lt (f := fun a b ↦ dist (x a) (x b)) (fun _ _ _ ↦ dist_nonneg) hij

/-- For distinct indices $i \ne j$, $d(x_i, x_j) \le S(x_1, \dots, x_n)$. -/
theorem dist_le_totalPairwiseDist {n : ℕ} (x : Fin n → X) {i j : Fin n} (hij : i ≠ j) :
    dist (x i) (x j) ≤ totalPairwiseDist x := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact dist_le_totalPairwiseDist_of_lt x hlt
  · rw [dist_comm]
    exact dist_le_totalPairwiseDist_of_lt x hgt

/-- Total pairwise distance of a constant tuple vanishes: $S(a, \dots, a) = 0$. -/
@[simp]
theorem totalPairwiseDist_const_eq_zero (n : ℕ) (a : X) :
    totalPairwiseDist (fun _ : Fin n ↦ a) = 0 := by
  simp [totalPairwiseDist_def]

/-- Total pairwise distance of a $3$-tuple expands as $d(x_0, x_1) + d(x_0, x_2) + d(x_1, x_2)$. -/
theorem totalPairwiseDist_three (x : Fin 3 → X) :
    totalPairwiseDist x = dist (x 0) (x 1) + dist (x 0) (x 2) + dist (x 1) (x 2) :=
  finSumLt_three x dist

/-- Double-sum identity for `totalPairwiseDist`:
$\sum_{i, j} d(x_i, x_j) = 2 \, S(x_1, \dots, x_n)$. -/
theorem sum_sum_dist_eq_two_mul_totalPairwiseDist {n : ℕ} (x : Fin n → X) :
    ∑ i : Fin n, ∑ j : Fin n, dist (x i) (x j) = 2 * totalPairwiseDist x := by
  have hdiag : ∀ i : Fin n,
      ∑ j : Fin n, dist (x i) (x j) = ∑ j : Fin n with i ≠ j, dist (x i) (x j) := by
    intro i
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  simp_rw [hdiag]
  exact sum_sum_ne_eq_two_mul_finSumLt fun i j ↦ dist_comm (x i) (x j)

/-- Reindexing an $n$-tuple along any equivalence $e : \mathrm{Fin}\,m \simeq \mathrm{Fin}\,n$
preserves `totalPairwiseDist`. -/
theorem totalPairwiseDist_comp_equiv {m n : ℕ} (x : Fin n → X) (e : Fin m ≃ Fin n) :
    totalPairwiseDist (x ∘ e) = totalPairwiseDist x :=
  finSumLt_comp_equiv x e dist dist_comm

/-- Block decomposition of `totalPairwiseDist` for `Fin.append x y`. -/
theorem totalPairwiseDist_append {k r : ℕ} (x : Fin k → X) (y : Fin r → X) :
    totalPairwiseDist (Fin.append x y) =
      totalPairwiseDist x + (∑ i : Fin k, ∑ u : Fin r, dist (x i) (y u)) +
        totalPairwiseDist y :=
  finSumLt_append x y dist

/-- Prepending a head element `x₀` via `Fin.cons` splits `totalPairwiseDist` into the sum of
distances from `x₀` plus `totalPairwiseDist y`. -/
theorem totalPairwiseDist_cons {m : ℕ} (x₀ : X) (y : Fin m → X) :
    totalPairwiseDist (Fin.cons x₀ y) =
      (∑ j : Fin m, dist x₀ (y j)) + totalPairwiseDist y := by
  simp only [totalPairwiseDist_def, Finset.sum_filter, Fin.sum_univ_succ,
    ↓reduceIte, zero_add, Fin.cons_zero, Fin.cons_succ, Fin.succ_pos, Fin.not_lt_zero,
    Fin.succ_lt_succ_iff]

/-- Total pairwise $\delta$-distance
$S(A_1, \dots, A_n) = \sum_{1 \le i < j \le n} \delta(A_i, A_j)$ of an $n$-tuple
$A : \mathrm{Fin}\,n \to \mathrm{CB}(X)$. -/
@[expose] noncomputable def totalPairwiseSupDist {n : ℕ} (A : Fin n → Metric.ClosedBoundeds X) :
    ℝ :=
  ∑ i : Fin n, ∑ j : Fin n with i < j, supDist (A i) (A j)

/-- Definitional unfolding of `totalPairwiseSupDist`. -/
lemma totalPairwiseSupDist_def {n : ℕ} (A : Fin n → Metric.ClosedBoundeds X) :
    totalPairwiseSupDist A = ∑ i : Fin n, ∑ j : Fin n with i < j, supDist (A i) (A j) :=
  rfl

/-- Nonnegativity of `totalPairwiseSupDist`: $0 \le S(A_1, \dots, A_n)$. -/
theorem totalPairwiseSupDist_nonneg {n : ℕ} (A : Fin n → Metric.ClosedBoundeds X) :
    0 ≤ totalPairwiseSupDist A :=
  finSumLt_nonneg fun _ _ _ ↦ supDist_nonneg _ _

/-- For $i < j$, $\delta(A_i, A_j) \le S(A_1, \dots, A_n)$. -/
theorem supDist_le_totalPairwiseSupDist_of_lt {n : ℕ} (A : Fin n → Metric.ClosedBoundeds X)
    {i j : Fin n} (hij : i < j) :
    supDist (A i) (A j) ≤ totalPairwiseSupDist A :=
  le_finSumLt_of_lt (f := fun a b ↦ supDist (A a) (A b)) (fun _ _ _ ↦ supDist_nonneg _ _) hij

/-- For distinct indices $i \ne j$, $\delta(A_i, A_j) \le S(A_1, \dots, A_n)$. -/
theorem supDist_le_totalPairwiseSupDist {n : ℕ} (A : Fin n → Metric.ClosedBoundeds X)
    {i j : Fin n} (hij : i ≠ j) :
    supDist (A i) (A j) ≤ totalPairwiseSupDist A := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact supDist_le_totalPairwiseSupDist_of_lt A hlt
  · rw [supDist_comm]
    exact supDist_le_totalPairwiseSupDist_of_lt A hgt

/-- Total pairwise $\delta$-distance of a $3$-tuple expands as
$\delta(A_0, A_1) + \delta(A_0, A_2) + \delta(A_1, A_2)$. -/
theorem totalPairwiseSupDist_three (A : Fin 3 → Metric.ClosedBoundeds X) :
    totalPairwiseSupDist A =
      supDist (A 0) (A 1) + supDist (A 0) (A 2) + supDist (A 1) (A 2) :=
  finSumLt_three A supDist

/-- Off-diagonal double-sum identity for `totalPairwiseSupDist`:
$\sum_{i \ne j} \delta(A_i, A_j) = 2 \, S(A_1, \dots, A_n)$. -/
theorem sum_sum_ne_supDist_eq_two_mul {n : ℕ} (A : Fin n → Metric.ClosedBoundeds X) :
    ∑ i : Fin n, ∑ j : Fin n with i ≠ j, supDist (A i) (A j) = 2 * totalPairwiseSupDist A :=
  sum_sum_ne_eq_two_mul_finSumLt fun i j ↦ supDist_comm (A i) (A j)

/-- Reindexing an $n$-tuple along any equivalence $e : \mathrm{Fin}\,m \simeq \mathrm{Fin}\,n$
preserves `totalPairwiseSupDist`. -/
theorem totalPairwiseSupDist_comp_equiv {m n : ℕ} (A : Fin n → Metric.ClosedBoundeds X)
    (e : Fin m ≃ Fin n) :
    totalPairwiseSupDist (A ∘ e) = totalPairwiseSupDist A :=
  finSumLt_comp_equiv A e supDist supDist_comm

/-- Block decomposition of `totalPairwiseSupDist` for `Fin.append A B`. -/
theorem totalPairwiseSupDist_append {k r : ℕ} (A : Fin k → Metric.ClosedBoundeds X)
    (B : Fin r → Metric.ClosedBoundeds X) :
    totalPairwiseSupDist (Fin.append A B) =
      totalPairwiseSupDist A + (∑ i : Fin k, ∑ u : Fin r, supDist (A i) (B u)) +
        totalPairwiseSupDist B :=
  finSumLt_append A B supDist

/-- Pointwise membership $x_i \in A_i$ implies $S(x_1, \dots, x_n) \le S(A_1, \dots, A_n)$. -/
theorem totalPairwiseDist_le_totalPairwiseSupDist_of_mem {n : ℕ} {x : Fin n → X}
    {A : Fin n → Metric.ClosedBoundeds X} (hmem : ∀ i : Fin n, x i ∈ A i) :
    totalPairwiseDist x ≤ totalPairwiseSupDist A :=
  Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ dist_le_supDist (hmem i) (hmem j)

/-- On singleton tuples in $\mathrm{CB}(X)$, `totalPairwiseSupDist` reduces to
`totalPairwiseDist`. -/
@[simp]
theorem totalPairwiseSupDist_singleton [T1Space X] {n : ℕ} (y : Fin n → X) :
    totalPairwiseSupDist (fun i ↦ Metric.ClosedBoundeds.singleton (y i)) =
      totalPairwiseDist y := by
  simp only [totalPairwiseSupDist_def, totalPairwiseDist_def, supDist_singleton]

/-- On singleton-valued maps, `totalPairwiseSupDist` reduces to `totalPairwiseDist`. -/
theorem totalPairwiseSupDist_singletonMap [T1Space X] {n : ℕ} (f : X → X) (x : Fin n → X) :
    totalPairwiseSupDist (fun i ↦ singletonMap f (x i)) =
      totalPairwiseDist (fun i ↦ f (x i)) := by
  simp

end TotalPairwiseDist

/-! ### Definitions 3, 4, and 5: Total Pairwise Distance and Triangle-Perimeter Contractions -/

section ContractionDefinitions

variable {X : Type*} [PseudoMetricSpace X]

/-- A single-valued mapping $T : X \to X$ *contracts total pairwise distances between $n$ points
with constant $\alpha$* if $\alpha \in [0, 1)$ and
$S(Tx_1, \dots, Tx_n) \le \alpha \, S(x_1, \dots, x_n)$ for all pairwise distinct
$x_1, \dots, x_n \in X$. -/
@[expose] def ContractsTotalPairwiseDistWith (n : ℕ) (α : ℝ) (T : X → X) : Prop :=
  0 ≤ α ∧ α < 1 ∧
    ∀ x : Fin n → X, Function.Injective x →
      totalPairwiseDist (fun i ↦ T (x i)) ≤ α * totalPairwiseDist x

/-- Definitional unfolding of `ContractsTotalPairwiseDistWith`. -/
lemma contractsTotalPairwiseDistWith_def (n : ℕ) (α : ℝ) (T : X → X) :
    ContractsTotalPairwiseDistWith n α T =
      (0 ≤ α ∧ α < 1 ∧
        ∀ x : Fin n → X, Function.Injective x →
          totalPairwiseDist (fun i ↦ T (x i)) ≤ α * totalPairwiseDist x) :=
  rfl

/-- Characterization of `ContractsTotalPairwiseDistWith`. -/
@[grind =]
lemma contractsTotalPairwiseDistWith_iff {n : ℕ} {α : ℝ} {T : X → X} :
    ContractsTotalPairwiseDistWith n α T ↔
      0 ≤ α ∧ α < 1 ∧
        ∀ x : Fin n → X, Function.Injective x →
          totalPairwiseDist (fun i ↦ T (x i)) ≤ α * totalPairwiseDist x :=
  Iff.rfl

/-- A single-valued mapping $T : X \to X$ *contracts total pairwise distances between $n$ points*
if there exists $\alpha \in [0, 1)$ satisfying `ContractsTotalPairwiseDistWith n α T`. -/
@[expose] def ContractsTotalPairwiseDist (n : ℕ) (T : X → X) : Prop :=
  ∃ α : ℝ, ContractsTotalPairwiseDistWith n α T

/-- Definitional unfolding of `ContractsTotalPairwiseDist`. -/
lemma contractsTotalPairwiseDist_def (n : ℕ) (T : X → X) :
    ContractsTotalPairwiseDist n T = (∃ α : ℝ, ContractsTotalPairwiseDistWith n α T) :=
  rfl

/-- Characterization of `ContractsTotalPairwiseDist`. -/
@[grind =]
lemma contractsTotalPairwiseDist_iff {n : ℕ} {T : X → X} :
    ContractsTotalPairwiseDist n T ↔ ∃ α : ℝ, ContractsTotalPairwiseDistWith n α T :=
  Iff.rfl

/-- A multivalued mapping $T : X \to \mathrm{CB}(X)$ *contracts total pairwise distances between
$n$ points with constant $\alpha$* if $\alpha \in [0, 1)$ and
$S(Tx_1, \dots, Tx_n) \le \alpha \, S(x_1, \dots, x_n)$ for all pairwise distinct
$x_1, \dots, x_n \in X$. -/
@[expose] def MultivaluedContractsTotalPairwiseDistWith (n : ℕ) (α : ℝ)
    (T : X → Metric.ClosedBoundeds X) : Prop :=
  0 ≤ α ∧ α < 1 ∧
    ∀ x : Fin n → X, Function.Injective x →
      totalPairwiseSupDist (fun i ↦ T (x i)) ≤ α * totalPairwiseDist x

/-- Definitional unfolding of `MultivaluedContractsTotalPairwiseDistWith`. -/
lemma multivaluedContractsTotalPairwiseDistWith_def (n : ℕ) (α : ℝ)
    (T : X → Metric.ClosedBoundeds X) :
    MultivaluedContractsTotalPairwiseDistWith n α T =
      (0 ≤ α ∧ α < 1 ∧
        ∀ x : Fin n → X, Function.Injective x →
          totalPairwiseSupDist (fun i ↦ T (x i)) ≤ α * totalPairwiseDist x) :=
  rfl

/-- Characterization of `MultivaluedContractsTotalPairwiseDistWith`. -/
@[grind =]
lemma multivaluedContractsTotalPairwiseDistWith_iff {n : ℕ} {α : ℝ}
    {T : X → Metric.ClosedBoundeds X} :
    MultivaluedContractsTotalPairwiseDistWith n α T ↔
      0 ≤ α ∧ α < 1 ∧
        ∀ x : Fin n → X, Function.Injective x →
          totalPairwiseSupDist (fun i ↦ T (x i)) ≤ α * totalPairwiseDist x :=
  Iff.rfl

/-- A multivalued mapping $T : X \to \mathrm{CB}(X)$ *contracts total pairwise distances between
$n$ points* if there exists $\alpha \in [0, 1)$ satisfying
`MultivaluedContractsTotalPairwiseDistWith n α T`. -/
@[expose] def MultivaluedContractsTotalPairwiseDist (n : ℕ)
    (T : X → Metric.ClosedBoundeds X) : Prop :=
  ∃ α : ℝ, MultivaluedContractsTotalPairwiseDistWith n α T

/-- Definitional unfolding of `MultivaluedContractsTotalPairwiseDist`. -/
lemma multivaluedContractsTotalPairwiseDist_def (n : ℕ) (T : X → Metric.ClosedBoundeds X) :
    MultivaluedContractsTotalPairwiseDist n T =
      (∃ α : ℝ, MultivaluedContractsTotalPairwiseDistWith n α T) :=
  rfl

/-- Characterization of `MultivaluedContractsTotalPairwiseDist`. -/
@[grind =]
lemma multivaluedContractsTotalPairwiseDist_iff {n : ℕ} {T : X → Metric.ClosedBoundeds X} :
    MultivaluedContractsTotalPairwiseDist n T ↔
      ∃ α : ℝ, MultivaluedContractsTotalPairwiseDistWith n α T :=
  Iff.rfl

/-- Compatibility between single-valued `ContractsTotalPairwiseDistWith` and multivalued
`MultivaluedContractsTotalPairwiseDistWith` under `singletonMap`. -/
theorem contractsTotalPairwiseDistWith_iff_multivalued [T1Space X] {n : ℕ} {α : ℝ} {T : X → X} :
    ContractsTotalPairwiseDistWith n α T ↔
      MultivaluedContractsTotalPairwiseDistWith n α (singletonMap T) := by
  simp only [contractsTotalPairwiseDistWith_iff, multivaluedContractsTotalPairwiseDistWith_iff,
    totalPairwiseSupDist_singletonMap]

/-- Compatibility between single-valued `ContractsTotalPairwiseDist` and multivalued
`MultivaluedContractsTotalPairwiseDist` under `singletonMap`. -/
theorem contractsTotalPairwiseDist_iff_multivalued [T1Space X] {n : ℕ} {T : X → X} :
    ContractsTotalPairwiseDist n T ↔
      MultivaluedContractsTotalPairwiseDist n (singletonMap T) :=
  exists_congr fun _ ↦ contractsTotalPairwiseDistWith_iff_multivalued

/-- A multivalued mapping $T : X \to \mathrm{CB}(X)$ *contracts perimeters of triangles with
constant $\alpha$* if $\alpha \in [0, 1)$ and
$\delta(Tx, Ty) + \delta(Ty, Tz) + \delta(Tx, Tz) \le \alpha (d(x, y) + d(y, z) + d(x, z))$
for all pairwise distinct $x, y, z \in X$. -/
@[expose] def MultivaluedContractsTrianglePerimetersWith (α : ℝ)
    (T : X → Metric.ClosedBoundeds X) : Prop :=
  0 ≤ α ∧ α < 1 ∧
    ∀ ⦃x y z : X⦄, x ≠ y → y ≠ z → x ≠ z →
      supDist (T x) (T y) + supDist (T y) (T z) + supDist (T x) (T z) ≤
        α * (dist x y + dist y z + dist x z)

/-- Definitional unfolding of `MultivaluedContractsTrianglePerimetersWith`. -/
lemma multivaluedContractsTrianglePerimetersWith_def (α : ℝ) (T : X → Metric.ClosedBoundeds X) :
    MultivaluedContractsTrianglePerimetersWith α T =
      (0 ≤ α ∧ α < 1 ∧
        ∀ ⦃x y z : X⦄, x ≠ y → y ≠ z → x ≠ z →
          supDist (T x) (T y) + supDist (T y) (T z) + supDist (T x) (T z) ≤
            α * (dist x y + dist y z + dist x z)) :=
  rfl

/-- Characterization of `MultivaluedContractsTrianglePerimetersWith`. -/
@[grind =]
lemma multivaluedContractsTrianglePerimetersWith_iff {α : ℝ}
    {T : X → Metric.ClosedBoundeds X} :
    MultivaluedContractsTrianglePerimetersWith α T ↔
      0 ≤ α ∧ α < 1 ∧
        ∀ ⦃x y z : X⦄, x ≠ y → y ≠ z → x ≠ z →
          supDist (T x) (T y) + supDist (T y) (T z) + supDist (T x) (T z) ≤
            α * (dist x y + dist y z + dist x z) :=
  Iff.rfl

/-- A multivalued mapping $T : X \to \mathrm{CB}(X)$ *contracts perimeters of triangles* if there
exists $\alpha \in [0, 1)$ satisfying `MultivaluedContractsTrianglePerimetersWith α T`. -/
@[expose] def MultivaluedContractsTrianglePerimeters (T : X → Metric.ClosedBoundeds X) : Prop :=
  ∃ α : ℝ, MultivaluedContractsTrianglePerimetersWith α T

/-- Definitional unfolding of `MultivaluedContractsTrianglePerimeters`. -/
lemma multivaluedContractsTrianglePerimeters_def (T : X → Metric.ClosedBoundeds X) :
    MultivaluedContractsTrianglePerimeters T =
      (∃ α : ℝ, MultivaluedContractsTrianglePerimetersWith α T) :=
  rfl

/-- Characterization of `MultivaluedContractsTrianglePerimeters`. -/
@[grind =]
lemma multivaluedContractsTrianglePerimeters_iff {T : X → Metric.ClosedBoundeds X} :
    MultivaluedContractsTrianglePerimeters T ↔
      ∃ α : ℝ, MultivaluedContractsTrianglePerimetersWith α T :=
  Iff.rfl

/-- Contracting perimeters of triangles with constant $\alpha$ is equivalent to contracting total
pairwise distances between $3$ points with constant $\alpha$. -/
theorem multivaluedContractsTrianglePerimetersWith_iff_totalPairwise_three {α : ℝ}
    {T : X → Metric.ClosedBoundeds X} :
    MultivaluedContractsTrianglePerimetersWith α T ↔
      MultivaluedContractsTotalPairwiseDistWith 3 α T := by
  rw [multivaluedContractsTrianglePerimetersWith_iff, multivaluedContractsTotalPairwiseDistWith_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h u hu ↦ ?_, fun h x y z hxy hyz hxz ↦ ?_⟩
  · rw [totalPairwiseSupDist_three, totalPairwiseDist_three]
    have hb := h (hu.ne (by decide : (0 : Fin 3) ≠ 1)) (hu.ne (by decide : (1 : Fin 3) ≠ 2))
      (hu.ne (by decide : (0 : Fin 3) ≠ 2))
    linarith
  · let u : Fin 3 → X := ![x, y, z]
    have hu : Function.Injective u := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [u]
    have hb := h u hu
    rw [totalPairwiseSupDist_three, totalPairwiseDist_three] at hb
    change supDist (T x) (T y) + supDist (T x) (T z) + supDist (T y) (T z) ≤
      α * (dist x y + dist x z + dist y z) at hb
    linarith

/-- Contracting perimeters of triangles is equivalent to contracting total pairwise distances
between $3$ points. -/
theorem multivaluedContractsTrianglePerimeters_iff_totalPairwise_three
    {T : X → Metric.ClosedBoundeds X} :
    MultivaluedContractsTrianglePerimeters T ↔ MultivaluedContractsTotalPairwiseDist 3 T :=
  exists_congr fun _ ↦ multivaluedContractsTrianglePerimetersWith_iff_totalPairwise_three

end ContractionDefinitions

/-! ### Propositions 2 and 3: Monotonicity in the Number of Points -/

section Monotonicity

variable {X : Type*} [PseudoMetricSpace X]

/-- **Downward monotonicity from $n$-tuples with $k$ distinct values**: if $2 \le k \le n - 1$ and
$T : X \to \mathrm{CB}(X)$ satisfies the $n$-point total pairwise distance contraction inequality
with constant $\alpha \in [0, 1)$ for every tuple $x : \mathrm{Fin}\,n \to X$ whose image has
cardinality $k$, then $T$ contracts total pairwise distances between $k$ points with constant
$\alpha$. -/
theorem multivaluedContractsTotalPairwiseDist_of_card_range_eq [DecidableEq X]
    {k n : ℕ} {α : ℝ} {T : X → Metric.ClosedBoundeds X}
    (hk2 : 2 ≤ k) (hkn : k ≤ n - 1) (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (h : ∀ x : Fin n → X, (Finset.univ.image x).card = k →
      totalPairwiseSupDist (fun i ↦ T (x i)) ≤ α * totalPairwiseDist x) :
    MultivaluedContractsTotalPairwiseDistWith k α T := by
  refine ⟨hα₀, hα₁, fun x hx ↦ ?_⟩
  let r : ℕ := n - k
  have hkr : k + r = n := by omega
  have hr1 : 1 ≤ r := by omega
  let e : Fin n ≃ Fin (k + r) := finCongr hkr.symm
  let ext : Fin k → Fin n → X := fun i₀ a ↦ Fin.append x (fun _ : Fin r ↦ x i₀) (e a)
  have hcard : ∀ i₀ : Fin k, (Finset.univ.image (ext i₀)).card = k := by
    intro i₀
    have himg : Finset.univ.image (ext i₀) = Finset.univ.image x := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, ext]
      refine ⟨?_, ?_⟩
      · rintro ⟨a, rfl⟩
        refine Fin.addCases (fun j ↦ ⟨j, by simp⟩) (fun _ ↦ ⟨i₀, by simp⟩) (e a)
      · rintro ⟨j, rfl⟩
        exact ⟨e.symm (Fin.castAdd r j), by simp⟩
    rw [himg, Finset.card_image_of_injective _ hx, Finset.card_univ, Fintype.card_fin]
  have hsum :
      (∑ i₀ : Fin k, totalPairwiseSupDist (fun a ↦ T (ext i₀ a))) ≤
        α * ∑ i₀ : Fin k, totalPairwiseDist (ext i₀) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i₀ _ ↦ h (ext i₀) (hcard i₀)
  have hlhs_term : ∀ i₀ : Fin k,
      totalPairwiseSupDist (fun j ↦ T (x j)) +
          (r : ℝ) * ∑ j : Fin k, supDist (T (x j)) (T (x i₀)) ≤
        totalPairwiseSupDist (fun a ↦ T (ext i₀ a)) := by
    intro i₀
    have hcomp :
        (fun a ↦ T (ext i₀ a)) =
          Fin.append (fun j ↦ T (x j)) (fun _ : Fin r ↦ T (x i₀)) ∘ e := by
      ext a
      simp only [Function.comp_apply, ext]
      refine Fin.addCases (fun j ↦ by simp) (fun u ↦ by simp) (e a)
    rw [hcomp, totalPairwiseSupDist_comp_equiv, totalPairwiseSupDist_append]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.mul_sum]
    linarith [totalPairwiseSupDist_nonneg (fun _ : Fin r ↦ T (x i₀))]
  have hlhs :
      ((k : ℝ) + 2 * (r : ℝ)) * totalPairwiseSupDist (fun j ↦ T (x j)) ≤
        ∑ i₀ : Fin k, totalPairwiseSupDist (fun a ↦ T (ext i₀ a)) := by
    have h1 := Finset.sum_le_sum fun i₀ (_ : i₀ ∈ Finset.univ) ↦ hlhs_term i₀
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum] at h1
    have hdiag :
        2 * totalPairwiseSupDist (fun j ↦ T (x j)) ≤
          ∑ i₀ : Fin k, ∑ j : Fin k, supDist (T (x j)) (T (x i₀)) := by
      rw [← sum_sum_ne_supDist_eq_two_mul (fun j ↦ T (x j)), Finset.sum_comm]
      refine Finset.sum_le_sum fun i₀ _ ↦ ?_
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      split_ifs
      · exact le_rfl
      · exact supDist_nonneg _ _
    have hrnonneg : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    nlinarith
  have hrhs_term : ∀ i₀ : Fin k,
      totalPairwiseDist (ext i₀) =
        totalPairwiseDist x + (r : ℝ) * ∑ j : Fin k, dist (x j) (x i₀) := by
    intro i₀
    have hcomp : ext i₀ = Fin.append x (fun _ : Fin r ↦ x i₀) ∘ e := rfl
    rw [hcomp, totalPairwiseDist_comp_equiv, totalPairwiseDist_append,
      totalPairwiseDist_const_eq_zero, add_zero]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.mul_sum]
  have hrhs :
      (∑ i₀ : Fin k, totalPairwiseDist (ext i₀)) =
        ((k : ℝ) + 2 * (r : ℝ)) * totalPairwiseDist x := by
    simp_rw [hrhs_term]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, Finset.sum_comm, sum_sum_dist_eq_two_mul_totalPairwiseDist]
    ring
  rw [hrhs] at hsum
  have hpos : (0 : ℝ) < (k : ℝ) + 2 * (r : ℝ) := by positivity
  nlinarith

/-- **Upward monotonicity from $m$ to $n > m$ points**: if $2 \le m < n$ and
$T : X \to \mathrm{CB}(X)$ contracts total pairwise distances between $m$ points with constant
$\alpha$, then $T$ contracts total pairwise distances between $n$ points with the same constant
$\alpha$. -/
theorem multivaluedContractsTotalPairwiseDist_of_lt {m n : ℕ} {α : ℝ}
    {T : X → Metric.ClosedBoundeds X} (hm2 : 2 ≤ m) (hmn : m < n)
    (hT : MultivaluedContractsTotalPairwiseDistWith m α T) :
    MultivaluedContractsTotalPairwiseDistWith n α T := by
  obtain ⟨hα₀, hα₁, hbound⟩ := hT
  refine ⟨hα₀, hα₁, fun x hx ↦ ?_⟩
  let P : Finset (Finset (Fin n)) := Finset.powersetCard m Finset.univ
  have hsub : ∀ s ∈ P,
      (∑ i ∈ s, ∑ j ∈ s with i < j, supDist (T (x i)) (T (x j))) ≤
        α * ∑ i ∈ s, ∑ j ∈ s with i < j, dist (x i) (x j) := by
    intro s hs
    have hcard : s.card = m := (Finset.mem_powersetCard.mp hs).2
    let e : Fin m ≃o s := s.orderIsoOfFin hcard
    let xs : Fin m → X := fun a ↦ x (e a).1
    have hxs_inj : Function.Injective xs := hx.comp (Subtype.val_injective.comp e.injective)
    have hb := hbound xs hxs_inj
    have hrewrite : ∀ f : Fin n → Fin n → ℝ,
        (∑ a : Fin m, ∑ b : Fin m with a < b, f (e a).1 (e b).1) =
          ∑ i ∈ s, ∑ j ∈ s with i < j, f i j := by
      intro f
      simp_rw [Finset.sum_filter]
      rw [← Finset.sum_coe_sort s, ← Equiv.sum_comp e.toEquiv]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_coe_sort s, ← Equiv.sum_comp e.toEquiv]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hlt : a < b ↔ (e a).1 < (e b).1 := by rw [← e.lt_iff_lt, Subtype.coe_lt_coe]
      change (if a < b then f (e a).1 (e b).1 else 0) =
        if (e a).1 < (e b).1 then f (e a).1 (e b).1 else 0
      simp only [hlt]
    rw [totalPairwiseSupDist_def, totalPairwiseDist_def,
      hrewrite fun i j ↦ supDist (T (x i)) (T (x j)),
      hrewrite fun i j ↦ dist (x i) (x j)] at hb
    exact hb
  have hcount : ∀ {i j : Fin n}, i < j →
      (P.filter fun s ↦ i ∈ s ∧ j ∈ s).card = (n - 2).choose (m - 2) := by
    intro i j hij
    have hne : i ≠ j := ne_of_lt hij
    let U : Finset (Fin n) := (Finset.univ.erase i).erase j
    have hUcard : U.card = n - 2 := by
      have hi : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
      have hj : j ∈ (Finset.univ.erase i : Finset (Fin n)) :=
        Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩
      rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem hi, Finset.card_univ,
        Fintype.card_fin]
      omega
    symm
    rw [← hUcard, ← Finset.card_powersetCard (m - 2) U]
    refine Finset.card_bij (fun t _ ↦ insert i (insert j t))
      (fun t ht ↦ ?_) (fun t₁ ht₁ t₂ ht₂ heq ↦ ?_) (fun s hs ↦ ?_)
    · obtain ⟨htU, htcard⟩ := Finset.mem_powersetCard.mp ht
      have hjt : j ∉ t := fun hmem ↦ (Finset.mem_erase.mp (htU hmem)).1 rfl
      have hit : i ∉ insert j t := by
        simp only [Finset.mem_insert, hne, false_or]
        exact fun hmem ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp (htU hmem)).2).1 rfl
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
        Finset.mem_insert_self i _, Finset.mem_insert_of_mem (Finset.mem_insert_self j _)⟩
      rw [Finset.card_insert_of_notMem hit, Finset.card_insert_of_notMem hjt, htcard]
      omega
    · have herase : ∀ t ∈ Finset.powersetCard (m - 2) U,
          ((insert i (insert j t)).erase i).erase j = t := by
        intro t ht
        obtain ⟨htU, _⟩ := Finset.mem_powersetCard.mp ht
        have hit : i ∉ insert j t := by
          simp only [Finset.mem_insert, hne, false_or]
          exact fun hmem ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp (htU hmem)).2).1 rfl
        have hjt : j ∉ t := fun hmem ↦ (Finset.mem_erase.mp (htU hmem)).1 rfl
        rw [Finset.erase_insert hit, Finset.erase_insert hjt]
      rw [← herase t₁ ht₁, heq, herase t₂ ht₂]
    · obtain ⟨hsP, his, hjs⟩ := Finset.mem_filter.mp hs
      obtain ⟨_, hscard⟩ := Finset.mem_powersetCard.mp hsP
      have hjs' : j ∈ s.erase i := Finset.mem_erase.mpr ⟨hne.symm, hjs⟩
      refine ⟨(s.erase i).erase j, Finset.mem_powersetCard.mpr ⟨fun u hu ↦ ?_, ?_⟩, ?_⟩
      · obtain ⟨huj, hui, _⟩ := by simpa only [Finset.mem_erase] using hu
        exact Finset.mem_erase.mpr ⟨huj, Finset.mem_erase.mpr ⟨hui, Finset.mem_univ u⟩⟩
      · rw [Finset.card_erase_of_mem hjs', Finset.card_erase_of_mem his, hscard]
        omega
      · rw [Finset.insert_erase hjs', Finset.insert_erase his]
  have hdouble : ∀ f : Fin n → Fin n → ℝ,
      (∑ s ∈ P, ∑ i ∈ s, ∑ j ∈ s with i < j, f i j) =
        ((n - 2).choose (m - 2) : ℝ) * ∑ i : Fin n, ∑ j : Fin n with i < j, f i j := by
    intro f
    have hinner : ∀ s : Finset (Fin n),
        (∑ i ∈ s, ∑ j ∈ s with i < j, f i j) =
          ∑ i : Fin n, ∑ j : Fin n with i < j, if i ∈ s ∧ j ∈ s then f i j else 0 := by
      intro s
      simp_rw [Finset.sum_filter]
      rw [← Finset.sum_subset (Finset.subset_univ s) fun i _ his ↦ by simp [his]]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← Finset.sum_subset (Finset.subset_univ s) fun j _ hjs ↦ by simp [hjs]]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [hi, hj]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := P)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_univ, and_self, ↓reduceIte]
    rw [← Finset.sum_filter (p := fun s ↦ i ∈ s ∧ j ∈ s), Finset.sum_const, nsmul_eq_mul,
      hcount (Finset.mem_filter.mp hj).2]
  have hsum_all := Finset.sum_le_sum hsub
  rw [← Finset.mul_sum, hdouble, hdouble, ← totalPairwiseSupDist_def,
    ← totalPairwiseDist_def] at hsum_all
  have hchoose_pos : (0 : ℝ) < ((n - 2).choose (m - 2) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  nlinarith

end Monotonicity

/-! ### Theorem 2 and Corollaries 1 and 3: Prime Periodic Points and Fixed Points -/

section PrimePeriodicPoints

/-- **Existence of a periodic point of prime period $k \in \{1, \dots, n - 1\}$**: on a complete
metric space $(X, d)$ with $|X| \ge n$ ($n \ge 2$), every multivalued mapping
$T : X \to \mathrm{CB}(X)$ contracting total pairwise distances between $n$ points admits a
periodic point of prime period $k$ for some $1 \le k \le n - 1$. -/
theorem exists_isMultivaluedPrimePeriodicPt_of_totalPairwiseDist {X : Type*}
    [MetricSpace X] [CompleteSpace X] {n : ℕ} (hn2 : 2 ≤ n)
    (hcard : (n : ℕ∞) ≤ ENat.card X) {T : X → Metric.ClosedBoundeds X}
    (hT : MultivaluedContractsTotalPairwiseDist n T) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n - 1 ∧ ∃ x : X, IsMultivaluedPrimePeriodicPt T k x := by
  by_contra hcontra
  have hno : ∀ k : ℕ, 1 ≤ k → k < n → ∀ z : X, ¬ IsMultivaluedPrimePeriodicPt T k z :=
    fun k hk1 hkn z hz ↦ hcontra ⟨k, hk1, by omega, z, hz⟩
  obtain ⟨α, hα₀, hα₁, hbound⟩ := hT
  have hne : Nonempty X := by
    refine (ENat.card_pos_iff_nonempty X).mp ?_
    have hn_pos : (0 : ℕ∞) < (n : ℕ∞) := by exact_mod_cast (by omega : 0 < n)
    exact lt_of_lt_of_le hn_pos hcard
  let x₀ : X := Classical.arbitrary X
  let x : ℕ → X := Nat.rec x₀ fun _ prev ↦ (T prev).nonempty.some
  have horb : ∀ m : ℕ, x (m + 1) ∈ T (x m) := fun m ↦ (T (x m)).nonempty.some_mem
  have hinj : ∀ m : ℕ, Function.Injective (fun j : Fin n ↦ x (m + j)) :=
    injective_orbit_window horb hno
  let S : ℕ → ℝ := fun m ↦ totalPairwiseDist (fun j : Fin n ↦ x (m + j))
  have hS_step : ∀ m : ℕ, S (m + 1) ≤ α * S m := by
    intro m
    calc S (m + 1)
        = totalPairwiseDist (fun j : Fin n ↦ x (m + 1 + j)) := rfl
      _ ≤ totalPairwiseSupDist (fun j : Fin n ↦ T (x (m + j))) := by
          refine totalPairwiseDist_le_totalPairwiseSupDist_of_mem fun j ↦ ?_
          have heq : m + 1 + (j : ℕ) = (m + (j : ℕ)) + 1 := by omega
          rw [heq]
          exact horb (m + (j : ℕ))
      _ ≤ α * S m := hbound (fun j : Fin n ↦ x (m + j)) (hinj m)
  have hS_pow : ∀ m : ℕ, S m ≤ S 0 * α ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc S (m + 1) ≤ α * S m := hS_step m
        _ ≤ α * (S 0 * α ^ m) := mul_le_mul_of_nonneg_left ih hα₀
        _ = S 0 * α ^ (m + 1) := by ring
  have hdist_step : ∀ m : ℕ, dist (x m) (x (m + 1)) ≤ S 0 * α ^ m := by
    intro m
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have h01 : i0 < i1 := by simp [i0, i1]
    have hxm : x m = x (m + (i0 : ℕ)) := by simp [i0]
    have hxm1 : x (m + 1) = x (m + (i1 : ℕ)) := by simp [i1]
    rw [hxm, hxm1]
    exact (dist_le_totalPairwiseDist_of_lt (fun j : Fin n ↦ x (m + j)) h01).trans (hS_pow m)
  have hcauchy : CauchySeq x := cauchySeq_of_le_geometric α (S 0) hα₁ hdist_step
  obtain ⟨xStar, hlim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hxStar : xStar ∈ T xStar := by
    rw [mem_iff_ptDist_eq_zero]
    refine le_antisymm ?_ (ptDist_nonneg xStar (T xStar))
    by_cases hfreq : ∃ᶠ m in atTop, x m = xStar
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      have hev : ∀ᶠ m in atTop, dist (x (m + 1)) xStar < ε :=
        Metric.tendsto_nhds.mp ((tendsto_add_atTop_iff_nat 1).mpr hlim) ε hε
      obtain ⟨m, hxm_eq, hdist_lt⟩ := (hfreq.and_eventually hev).exists
      have hmem : x (m + 1) ∈ T xStar := hxm_eq ▸ horb m
      calc ptDist xStar (T xStar)
          ≤ dist xStar (x (m + 1)) := ptDist_le_dist_of_mem hmem
        _ = dist (x (m + 1)) xStar := dist_comm _ _
        _ ≤ ε := hdist_lt.le
    · rw [Filter.not_frequently, Filter.eventually_atTop] at hfreq
      obtain ⟨N, hN⟩ := hfreq
      let r : ℕ := n - 1
      have hrn : r + 1 = n := by omega
      let e : Fin n ≃ Fin (r + 1) := finCongr hrn.symm
      have hbound_m : ∀ m ≥ N,
          ptDist xStar (T xStar) ≤
            dist xStar (x (m + 1)) +
              α * ((∑ j : Fin r, dist xStar (x (m + j))) +
                totalPairwiseDist (fun j : Fin r ↦ x (m + j))) := by
        intro m hm
        let y : Fin r → X := fun j ↦ x (m + j)
        let w : Fin (r + 1) → X := Fin.cons xStar y
        have hw_inj : Function.Injective w := by
          intro a b hab
          cases a using Fin.cases with
          | zero =>
            cases b using Fin.cases with
            | zero => rfl
            | succ jb =>
              exfalso
              have heq : x (m + (jb : ℕ)) = xStar := hab.symm
              exact hN (m + (jb : ℕ)) (by omega) heq
          | succ ja =>
            cases b using Fin.cases with
            | zero =>
              exfalso
              have heq : x (m + (ja : ℕ)) = xStar := hab
              exact hN (m + (ja : ℕ)) (by omega) heq
            | succ jb =>
              have heq : (fun j : Fin n ↦ x (m + j)) ⟨(ja : ℕ), by omega⟩ =
                  (fun j : Fin n ↦ x (m + j)) ⟨(jb : ℕ), by omega⟩ := hab
              have hval : (ja : ℕ) = (jb : ℕ) := congrArg (Fin.val (n := n)) (hinj m heq)
              exact congrArg Fin.succ (Fin.ext hval)
        have hwe_inj : Function.Injective (w ∘ e) := hw_inj.comp e.injective
        have hsup_le : supDist (T (x m)) (T xStar) ≤ α * totalPairwiseDist w := by
          let j0 : Fin (r + 1) := 0
          let j1 : Fin (r + 1) := Fin.succ ⟨0, by omega⟩
          have hj01 : j1 ≠ j0 := Fin.succ_ne_zero _
          have h0 : w j0 = xStar := rfl
          have h1 : w j1 = x m := by simp only [w, y, j1, Fin.cons_succ, Nat.add_zero]
          calc supDist (T (x m)) (T xStar)
              = supDist (T (w (e (e.symm j1)))) (T (w (e (e.symm j0)))) := by simp [h0, h1]
            _ ≤ totalPairwiseSupDist (fun a : Fin n ↦ T (w (e a))) :=
                supDist_le_totalPairwiseSupDist (fun a : Fin n ↦ T (w (e a)))
                  (e.symm.injective.ne hj01)
            _ ≤ α * totalPairwiseDist (w ∘ e) := hbound (w ∘ e) hwe_inj
            _ = α * totalPairwiseDist w := by rw [totalPairwiseDist_comp_equiv]
        rw [totalPairwiseDist_cons] at hsup_le
        calc ptDist xStar (T xStar)
            ≤ dist xStar (x (m + 1)) + supDist (T (x m)) (T xStar) :=
              ptDist_le_dist_add_supDist_of_mem (horb m)
          _ ≤ dist xStar (x (m + 1)) +
                α * ((∑ j : Fin r, dist xStar (x (m + j))) +
                  totalPairwiseDist (fun j : Fin r ↦ x (m + j))) := by
              linarith
      have hsum_zero : ∀ {k : ℕ} (s : Finset (Fin k)) (f : ℕ → Fin k → ℝ),
          (∀ i ∈ s, Tendsto (fun m ↦ f m i) atTop (𝓝 0)) →
          Tendsto (fun m ↦ ∑ i ∈ s, f m i) atTop (𝓝 0) := by
        intro k s f hf
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          simpa using (hf a (Finset.mem_insert_self a s)).add
            (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      have htend_rhs :
          Tendsto
            (fun m ↦
              dist xStar (x (m + 1)) +
                α * ((∑ j : Fin r, dist xStar (x (m + j))) +
                  totalPairwiseDist (fun j : Fin r ↦ x (m + j))))
            atTop (𝓝 0) := by
        have h1 : Tendsto (fun m ↦ dist xStar (x (m + 1))) atTop (𝓝 0) := by
          simpa using
            (tendsto_const_nhds (x := xStar)).dist ((tendsto_add_atTop_iff_nat 1).mpr hlim)
        have h2 : Tendsto (fun m ↦ ∑ j : Fin r, dist xStar (x (m + j))) atTop (𝓝 0) :=
          hsum_zero Finset.univ (fun m j ↦ dist xStar (x (m + (j : ℕ)))) fun j _ ↦ by
            simpa using (tendsto_const_nhds (x := xStar)).dist
              ((tendsto_add_atTop_iff_nat (j : ℕ)).mpr hlim)
        have h3 :
            Tendsto (fun m ↦ totalPairwiseDist (fun j : Fin r ↦ x (m + j))) atTop (𝓝 0) := by
          simp only [totalPairwiseDist_def]
          exact hsum_zero Finset.univ
            (fun m i ↦ ∑ j : Fin r with i < j, dist (x (m + (i : ℕ))) (x (m + (j : ℕ))))
            fun i _ ↦ hsum_zero (Finset.univ.filter fun j : Fin r ↦ i < j)
              (fun m j ↦ dist (x (m + (i : ℕ))) (x (m + (j : ℕ)))) fun j _ ↦ by
                simpa using ((tendsto_add_atTop_iff_nat (i : ℕ)).mpr hlim).dist
                  ((tendsto_add_atTop_iff_nat (j : ℕ)).mpr hlim)
        simpa using h1.add (tendsto_const_nhds.mul (h2.add h3))
      exact ge_of_tendsto htend_rhs (Filter.eventually_atTop.mpr ⟨N, hbound_m⟩)
  exact hno 1 le_rfl (by omega) xStar (isMultivaluedPrimePeriodicPt_one_iff.mpr hxStar)

/-- **Single-valued total pairwise distance contraction theorem**: on a complete metric space
$(X, d)$ with $|X| \ge n$ ($n \ge 2$), every mapping $T : X \to X$ contracting total pairwise
distances between $n$ points admits a periodic point $x$ of prime period
$k = \mathrm{minimalPeriod}\,T\,x \in \{1, \dots, n - 1\}$. -/
theorem exists_minimalPeriod_lt_of_contractsTotalPairwiseDist {X : Type*}
    [MetricSpace X] [CompleteSpace X] {n : ℕ} (hn2 : 2 ≤ n)
    (hcard : (n : ℕ∞) ≤ ENat.card X) {T : X → X}
    (hT : ContractsTotalPairwiseDist n T) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n - 1 ∧ ∃ x : X, Function.minimalPeriod T x = k := by
  obtain ⟨k, hk1, hkn, x, hx⟩ :=
    exists_isMultivaluedPrimePeriodicPt_of_totalPairwiseDist hn2 hcard
      (contractsTotalPairwiseDist_iff_multivalued.mp hT)
  exact ⟨k, hk1, hkn, x, (isMultivaluedPrimePeriodicPt_singletonMap_iff.mp hx).2⟩

/-- **Fixed-point existence for multivalued triangle-perimeter contractions without prime period-$2$
points**: on a complete metric space $(X, d)$ with $|X| \ge 3$, if $T : X \to \mathrm{CB}(X)$
contracts perimeters of triangles and admits no periodic points of prime period $2$, then $T$ has
a multivalued fixed point. -/
theorem exists_isMultivaluedFixedPoint_of_forall_not_primePeriod_two {X : Type*}
    [MetricSpace X] [CompleteSpace X] (hcard : 3 ≤ ENat.card X)
    {T : X → Metric.ClosedBoundeds X}
    (hT : MultivaluedContractsTrianglePerimeters T)
    (hno2 : ∀ x : X, ¬ IsMultivaluedPrimePeriodicPt T 2 x) :
    ∃ z : X, IsMultivaluedFixedPoint T z := by
  obtain ⟨k, hk1, hk2, z, hz⟩ :=
    exists_isMultivaluedPrimePeriodicPt_of_totalPairwiseDist (by norm_num : 2 ≤ 3) hcard
      (multivaluedContractsTrianglePerimeters_iff_totalPairwise_three.mp hT)
  have hk_cases : k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl
  · exact ⟨z, isMultivaluedPrimePeriodicPt_one_iff.mp hz⟩
  · exact absurd hz (hno2 z)

/-- Closed-bounded two-point set $\{a, b\} \in \mathrm{CB}(\mathrm{EquilateralFourPoint})$. -/
@[expose] def equilateralFourPairAB : Metric.ClosedBoundeds EquilateralFourPoint :=
  ⟨{.a, .b}, Metric.isClosedBounded_iff.mpr
    ⟨⟨.a, Set.mem_insert _ _⟩,
      (Set.toFinite ({EquilateralFourPoint.a, EquilateralFourPoint.b} :
        Set EquilateralFourPoint)).isClosed,
      (Set.toFinite ({EquilateralFourPoint.a, EquilateralFourPoint.b} :
        Set EquilateralFourPoint)).isBounded⟩⟩

/-- Definitional unfolding of `equilateralFourPairAB`. -/
lemma equilateralFourPairAB_def :
    equilateralFourPairAB =
      ⟨{.a, .b}, Metric.isClosedBounded_iff.mpr
        ⟨⟨.a, Set.mem_insert _ _⟩,
          (Set.toFinite ({EquilateralFourPoint.a, EquilateralFourPoint.b} :
            Set EquilateralFourPoint)).isClosed,
          (Set.toFinite ({EquilateralFourPoint.a, EquilateralFourPoint.b} :
            Set EquilateralFourPoint)).isBounded⟩⟩ :=
  rfl

/-- Multivalued mapping on `EquilateralFourPoint` sending $a \mapsto \{a, b\}$ and
$b, c, d \mapsto \{a\}$. -/
@[expose] def equilateralFourMultivaluedMap :
    EquilateralFourPoint → Metric.ClosedBoundeds EquilateralFourPoint
  | .a => equilateralFourPairAB
  | .b => .singleton .a
  | .c => .singleton .a
  | .d => .singleton .a

/-- Definitional unfolding of `equilateralFourMultivaluedMap`. -/
lemma equilateralFourMultivaluedMap_def (x : EquilateralFourPoint) :
    equilateralFourMultivaluedMap x =
      match x with
      | .a => equilateralFourPairAB
      | .b => .singleton .a
      | .c => .singleton .a
      | .d => .singleton .a := by
  cases x <;> rfl

/-- **Counterexample to the ($\Rightarrow$) implication of Corollary 3**: on the $4$-point
complete metric space `EquilateralFourPoint`, `equilateralFourMultivaluedMap` contracts perimeters
of triangles with constant $2/3$ and has a multivalued fixed point $a \in T(a)$, yet $b$ is a
periodic point of prime period $2$. -/
theorem exists_fixedPoint_and_primePeriod_two_of_multivaluedContractsTrianglePerimeters :
    ∃ (X : Type) (m : MetricSpace X) (_ : @CompleteSpace X m.toUniformSpace)
      (T : X → @Metric.ClosedBoundeds X m.toPseudoMetricSpace),
      3 ≤ ENat.card X ∧
      @MultivaluedContractsTrianglePerimeters X m.toPseudoMetricSpace T ∧
      (∃ z : X, @IsMultivaluedFixedPoint X m.toPseudoMetricSpace T z) ∧
      (∃ x : X, @IsMultivaluedPrimePeriodicPt X m.toPseudoMetricSpace T 2 x) := by
  refine ⟨EquilateralFourPoint, inferInstance, inferInstance, equilateralFourMultivaluedMap,
    le_of_lt three_lt_card_equilateralFourPoint, ?_, ?_, ?_⟩
  · have hsup_ab :
        supDist equilateralFourPairAB (.singleton EquilateralFourPoint.a) = 1 := by
      refine le_antisymm ?_ ?_
      · rw [supDist_le_iff]
        intro u hu v hv
        rw [Metric.ClosedBoundeds.mem_singleton] at hv
        subst hv
        rw [← Metric.ClosedBoundeds.mem_coe, equilateralFourPairAB,
          Metric.ClosedBoundeds.coe_mk] at hu
        cases u <;> simp at hu ⊢
      · have hb : EquilateralFourPoint.b ∈ equilateralFourPairAB := by
          rw [← Metric.ClosedBoundeds.mem_coe, equilateralFourPairAB, Metric.ClosedBoundeds.coe_mk]
          simp
        have ha : EquilateralFourPoint.a ∈
            (.singleton EquilateralFourPoint.a : Metric.ClosedBoundeds EquilateralFourPoint) :=
          Metric.ClosedBoundeds.mem_singleton.mpr rfl
        simpa using dist_le_supDist hb ha
    have hsup_ba :
        supDist (.singleton EquilateralFourPoint.a) equilateralFourPairAB = 1 := by
      rw [supDist_comm, hsup_ab]
    refine ⟨2 / 3, by norm_num, by norm_num, fun x y z hxy hyz hxz ↦ ?_⟩
    cases x <;> cases y <;> cases z <;>
      simp only [ne_eq, not_true_eq_false] at hxy hyz hxz <;>
      simp only [equilateralFourMultivaluedMap, hsup_ab, hsup_ba, supDist_singleton,
        dist_equilateralFourPoint, ↓reduceIte, reduceCtorEq] <;>
      norm_num
  · refine ⟨.a, ?_⟩
    rw [isMultivaluedFixedPoint_iff, equilateralFourMultivaluedMap, ← Metric.ClosedBoundeds.mem_coe,
      equilateralFourPairAB, Metric.ClosedBoundeds.coe_mk]
    simp
  · refine ⟨.b, isMultivaluedPrimePeriodicPt_two_iff.mpr ⟨⟨.a, ?_, ?_⟩, ?_⟩⟩
    · exact Metric.ClosedBoundeds.mem_singleton.mpr rfl
    · rw [equilateralFourMultivaluedMap, ← Metric.ClosedBoundeds.mem_coe, equilateralFourPairAB,
        Metric.ClosedBoundeds.coe_mk]
      simp
    · simp [equilateralFourMultivaluedMap, Metric.ClosedBoundeds.mem_singleton]

/-- **Repaired equivalence for multivalued triangle-perimeter contractions**: on a complete
metric space $(X, d)$ with $|X| \ge 3$, if $T : X \to \mathrm{CB}(X)$ contracts perimeters of
triangles and satisfies $Tz = \{z\}$ at every fixed point $z$, then $T$ has a multivalued fixed
point if and only if $T$ has no periodic points of prime period $2$. -/
theorem exists_isMultivaluedFixedPoint_iff_of_singleton_at_fixed {X : Type*}
    [MetricSpace X] [CompleteSpace X] (hcard : 3 ≤ ENat.card X)
    {T : X → Metric.ClosedBoundeds X}
    (hT : MultivaluedContractsTrianglePerimeters T)
    (hsing : ∀ z : X, IsMultivaluedFixedPoint T z → (T z : Set X) = {z}) :
    (∃ z : X, IsMultivaluedFixedPoint T z) ↔
      ∀ x : X, ¬ IsMultivaluedPrimePeriodicPt T 2 x := by
  refine ⟨?_, exists_isMultivaluedFixedPoint_of_forall_not_primePeriod_two hcard hT⟩
  rintro ⟨z, hz⟩ x hx2
  obtain ⟨⟨y, hyx, hxy⟩, hxx⟩ := isMultivaluedPrimePeriodicPt_two_iff.mp hx2
  have hxy_ne : x ≠ y := fun heq ↦ hxx (heq ▸ hyx)
  have hxz_ne : x ≠ z := fun heq ↦ hxx (heq ▸ hz)
  have hyz_ne : y ≠ z := by
    intro heq
    have hxz_mem : x ∈ (T z : Set X) := by
      rw [← Metric.ClosedBoundeds.mem_coe] at hxy
      exact heq ▸ hxy
    rw [hsing z hz, Set.mem_singleton_iff] at hxz_mem
    exact hxz_ne hxz_mem
  obtain ⟨α, _, hα₁, hbound⟩ := hT
  have hb := hbound hxy_ne hyz_ne hxz_ne
  have h1 : dist x y ≤ supDist (T x) (T y) := by
    rw [dist_comm]
    exact dist_le_supDist hyx hxy
  have h2 : dist x z ≤ supDist (T y) (T z) := dist_le_supDist hxy hz
  have h3 : dist y z ≤ supDist (T x) (T z) := dist_le_supDist hyx hz
  have hpos : 0 < dist x y + dist y z + dist x z :=
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (dist_pos.mpr hxy_ne) dist_nonneg)
      dist_nonneg
  nlinarith

end PrimePeriodicPoints

end Papers.arxiv_2505_02063
