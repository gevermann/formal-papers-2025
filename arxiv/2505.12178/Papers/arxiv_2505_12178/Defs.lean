module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Khaitan, Ishan Mata, Bhargav
   Narayanan, "Elementary symmetric polynomials under the fixed point measure",
   arXiv:2505.12178, https://arxiv.org/abs/2505.12178. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Derangements.Rencontre
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Preliminary Identities for Elementary Symmetric Polynomials

Foundational definitions and preliminary identities for
*Elementary symmetric polynomials under the fixed point measure* (`arXiv:2505.12178`):
elementary symmetric polynomials `elemSymm` ($e_k$) and `normElemSymm` ($s_k$), expectations
`fixedPointExpectation` ($L_n$), `sqrtPairExpectation` ($R_n$), difference `diffFn` ($f_n$),
rencontre and `diagOnesMatrix` permanent reformulations, equal-entries bounds, derangement bounds
$k!/3 \le c_k \le k!/2$ and $c_k < k!$, and compactness/interior/frontier of `compactDomain`.

## Main declarations

- `Papers.arxiv_2505_12178.elemSymm`, `Papers.arxiv_2505_12178.normElemSymm`: elementary
  symmetric polynomials and normalized averages on `Fin n → ℝ`.
- `Papers.arxiv_2505_12178.fixedPointExpectation`,
  `Papers.arxiv_2505_12178.sqrtPairExpectation`, `Papers.arxiv_2505_12178.diffFn`:
  fixed-point expectation $L_n$, pair square-root expectation $R_n$, and difference $f_n$.
- `Papers.arxiv_2505_12178.diagOnesMatrix`,
  `Papers.arxiv_2505_12178.fixedPointExpectation_eq_permanent_div_factorial`: matrix permanent
  interpretation of $L_n$.
- `Papers.arxiv_2505_12178.fixedPointExpectation_eq_sum_derangement_elemSymm`,
  `Papers.arxiv_2505_12178.fixedPointExpectation_eq_sum_rencontre_normElemSymm`: rencontre and
  subfactorial expansions of $L_n$.
- `Papers.arxiv_2505_12178.fixedPointExpectation_const_ge`,
  `Papers.arxiv_2505_12178.diffFn_const_nonneg`: equal-entries inequalities for $a \ge 0$.
- `Papers.arxiv_2505_12178.factorial_div_three_le_numDerangements`,
  `Papers.arxiv_2505_12178.numDerangements_le_factorial_div_two`,
  `Papers.arxiv_2505_12178.numDerangements_lt_factorial`: derangement bounds.
- `Papers.arxiv_2505_12178.compactDomain`, `Papers.arxiv_2505_12178.isCompact_compactDomain`,
  `Papers.arxiv_2505_12178.interior_compactDomain`,
  `Papers.arxiv_2505_12178.frontier_compactDomain`: compact domain $\mathfrak{C}_n$ and its
  topological properties.

## Source correspondence

- `fixed_point_measures.tex`:
  - Section 1 (Introduction): $e_k$, $s_k$, $L_n$, $R_n$, rencontre and permanent identities, and
    equal-entries case.
  - Section 2: $L_n$, $R_n$, $f_n$, subfactorial bounds
    $k!/3 \le c_k \le k!/2$, and `\label{lem:compact}` ($\mathfrak{C}_n$) and its boundary.

## Formalization Notes

None in the content formalized in this module.
-/

@[expose] public section

namespace Papers.arxiv_2505_12178

open Finset Equiv
open scoped Topology

noncomputable section

/-! ### Elementary symmetric polynomials and normalizations -/

/-- The $k$-th elementary symmetric polynomial $e_k(\mathbf{x})$ in $n$ real variables
$\mathbf{x} : \mathrm{Fin}\,n \to \mathbb{R}$, defined as
$\sum_{S \in \binom{[n]}{k}} \prod_{i \in S} x_i$. -/
def elemSymm (n k : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∑ S ∈ Finset.powersetCard k Finset.univ, ∏ i ∈ S, x i

/-- Definitional unfolding of `elemSymm`. -/
theorem elemSymm_def (n k : ℕ) (x : Fin n → ℝ) :
    elemSymm n k x = ∑ S ∈ Finset.powersetCard k Finset.univ, ∏ i ∈ S, x i := rfl

/-- The normalized $k$-th elementary symmetric polynomial
$s_k(\mathbf{x}) = e_k(\mathbf{x}) / \binom{n}{k}$. -/
def normElemSymm (n k : ℕ) (x : Fin n → ℝ) : ℝ :=
  elemSymm n k x / (n.choose k : ℝ)

/-- Definitional unfolding of `normElemSymm`. -/
theorem normElemSymm_def (n k : ℕ) (x : Fin n → ℝ) :
    normElemSymm n k x = elemSymm n k x / (n.choose k : ℝ) := rfl

/-- The $0$-th elementary symmetric polynomial equals $1$. -/
@[simp, grind =]
theorem elemSymm_zero (n : ℕ) (x : Fin n → ℝ) : elemSymm n 0 x = 1 := by
  simp [elemSymm_def]

/-- The $0$-th normalized elementary symmetric polynomial equals $1$. -/
@[simp, grind =]
theorem normElemSymm_zero (n : ℕ) (x : Fin n → ℝ) : normElemSymm n 0 x = 1 := by
  simp [normElemSymm_def]

/-- For $k > n$, the $k$-th elementary symmetric polynomial in $n$ variables vanishes. -/
theorem elemSymm_eq_zero_of_lt {n k : ℕ} (hk : n < k) (x : Fin n → ℝ) :
    elemSymm n k x = 0 := by
  rw [elemSymm_def, Finset.powersetCard_eq_empty.mpr (by simpa using hk), Finset.sum_empty]

/-- For $k > n$, the $k$-th normalized elementary symmetric polynomial vanishes. -/
theorem normElemSymm_eq_zero_of_lt {n k : ℕ} (hk : n < k) (x : Fin n → ℝ) :
    normElemSymm n k x = 0 := by
  rw [normElemSymm_def, elemSymm_eq_zero_of_lt hk, zero_div]

/-- `elemSymm n k x` coincides with `Multiset.esymm` on the multiset of coordinates of `x`. -/
theorem elemSymm_eq_multiset_esymm (n k : ℕ) (x : Fin n → ℝ) :
    elemSymm n k x = (Finset.univ.val.map x).esymm k := by
  rw [elemSymm_def, Finset.esymm_map_val]

/-- `elemSymm n k x` coincides with evaluating `MvPolynomial.esymm (Fin n) ℝ k` at `x`. -/
theorem elemSymm_eq_aeval_esymm (n k : ℕ) (x : Fin n → ℝ) :
    elemSymm n k x = MvPolynomial.aeval x (MvPolynomial.esymm (Fin n) ℝ k) := by
  rw [elemSymm_eq_multiset_esymm, MvPolynomial.aeval_esymm_eq_multiset_esymm]

/-- The $1$-st elementary symmetric polynomial equals $\sum_i x_i$. -/
@[simp, grind =]
theorem elemSymm_one (n : ℕ) (x : Fin n → ℝ) : elemSymm n 1 x = ∑ i, x i := by
  simp [elemSymm_def, Finset.powersetCard_one]

/-- The $1$-st normalized elementary symmetric polynomial equals $(\sum_i x_i) / n$. -/
theorem normElemSymm_one (n : ℕ) (x : Fin n → ℝ) :
    normElemSymm n 1 x = (∑ i, x i) / (n : ℝ) := by
  rw [normElemSymm_def, elemSymm_one, Nat.choose_one_right]

/-- The $2$-nd elementary symmetric polynomial expressed as a sum over pairs $i < j$. -/
theorem elemSymm_two (n : ℕ) (x : Fin n → ℝ) :
    elemSymm n 2 x = ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, x i * x j := by
  rw [elemSymm_def]
  have hfilter :
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, x i * x j =
        ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2),
          x p.1 * x p.2 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter]; congr 1; ext j; simp
  rw [hfilter]
  symm
  refine Finset.sum_bij (fun p _ ↦ ({p.1, p.2} : Finset (Fin n))) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hp.2.ne⟩
  · intro p hp q hq heq
    rw [Finset.mem_filter] at hp hq
    have hp1 : p.1 ∈ ({q.1, q.2} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self p.1 {p.2}
    have hp2 : p.2 ∈ ({q.1, q.2} : Finset (Fin n)) := heq ▸ by simp
    have hq1 : q.1 ∈ ({p.1, p.2} : Finset (Fin n)) := heq.symm ▸ Finset.mem_insert_self q.1 {q.2}
    have hq2 : q.2 ∈ ({p.1, p.2} : Finset (Fin n)) := heq.symm ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hp2 hq1 hq2
    ext <;> omega
  · intro S hS
    rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS).2 with ⟨i, j, hij, rfl⟩
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
    · exact ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, Finset.pair_comm j i⟩
  · intro p hp
    rw [Finset.mem_filter] at hp
    exact (Finset.prod_pair hp.2.ne).symm

/-- The $2$-nd elementary symmetric polynomial expressed as a filtered sum over `Fin n × Fin n`. -/
theorem elemSymm_two_eq_sum_filter_lt (n : ℕ) (x : Fin n → ℝ) :
    elemSymm n 2 x =
      ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2), x p.1 * x p.2 := by
  rw [elemSymm_two, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_filter]; congr 1; ext j; simp

/-- Twice the $2$-nd elementary symmetric polynomial equals the sum of $x_i x_j$ over all ordered
pairs $i \neq j$. -/
theorem two_mul_elemSymm_two (n : ℕ) (x : Fin n → ℝ) :
    2 * elemSymm n 2 x = ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, x i * x j := by
  rw [elemSymm_two]
  have hhalf :
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, x i * x j =
        ∑ i : Fin n, ∑ j : Fin n, if i < j then x i * x j else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter]; congr 1; ext j; simp
  have hother :
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, x i * x j =
        ∑ i : Fin n, ∑ j : Fin n, if j < i then x i * x j else 0 := by
    rw [hhalf, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp [mul_comm]
  have hsum :
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, x i * x j =
        (∑ i : Fin n, ∑ j : Fin n, if i < j then x i * x j else 0) +
          ∑ i : Fin n, ∑ j : Fin n, if j < i then x i * x j else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have herase :
        ∑ j ∈ Finset.univ.erase i, x i * x j = ∑ j : Fin n, if j ≠ i then x i * x j else 0 := by
      rw [← Finset.sum_filter]; congr 1; ext j; simp
    rw [herase, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · simp [hlt, hlt.ne', not_lt_of_gt hlt]
    · simp
    · simp [hgt, hgt.ne, not_lt_of_gt hgt]
  linarith [hhalf, hother, hsum]

/-- The $n$-th elementary symmetric polynomial in $n$ variables equals $\prod_i x_i$. -/
@[simp, grind =]
theorem elemSymm_self (n : ℕ) (x : Fin n → ℝ) : elemSymm n n x = ∏ i, x i := by
  rw [elemSymm_def]
  have huniv : Finset.powersetCard n (Finset.univ : Finset (Fin n)) = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
  rw [huniv, Finset.sum_singleton]

/-- The $n$-th normalized elementary symmetric polynomial in $n$ variables equals $\prod_i x_i$. -/
@[simp, grind =]
theorem normElemSymm_self (n : ℕ) (x : Fin n → ℝ) : normElemSymm n n x = ∏ i, x i := by
  simp [normElemSymm_def]

/-- Nonnegativity of `elemSymm` for nonnegative coordinate vectors. -/
theorem elemSymm_nonneg {n k : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ elemSymm n k x := by
  rw [elemSymm_def]
  exact Finset.sum_nonneg fun S _ ↦ Finset.prod_nonneg fun i _ ↦ hx i

/-- Nonnegativity of `normElemSymm` for nonnegative coordinate vectors. -/
theorem normElemSymm_nonneg {n k : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ normElemSymm n k x :=
  div_nonneg (elemSymm_nonneg hx) (Nat.cast_nonneg _)

/-- Monotonicity of `elemSymm` on nonnegative coordinate vectors. -/
theorem elemSymm_mono {n k : ℕ} {x y : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (hxy : ∀ i, x i ≤ y i) :
    elemSymm n k x ≤ elemSymm n k y := by
  rw [elemSymm_def, elemSymm_def]
  exact Finset.sum_le_sum fun S _ ↦ Finset.prod_le_prod₀ (fun i _ ↦ hx i) fun i _ ↦ hxy i

/-- Monotonicity of `normElemSymm` on nonnegative coordinate vectors. -/
theorem normElemSymm_mono {n k : ℕ} {x y : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hxy : ∀ i, x i ≤ y i) : normElemSymm n k x ≤ normElemSymm n k y :=
  div_le_div_of_nonneg_right (elemSymm_mono hx hxy) (Nat.cast_nonneg _)

/-- Symmetry of `elemSymm` under coordinate permutations. -/
@[simp]
theorem elemSymm_perm (n k : ℕ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    elemSymm n k (x ∘ σ) = elemSymm n k x := by
  rw [elemSymm_eq_multiset_esymm, elemSymm_eq_multiset_esymm, ← Multiset.map_map]
  have hmap : Finset.univ.val.map σ = (Finset.univ : Finset (Fin n)).val :=
    congrArg Finset.val (Finset.map_univ_equiv σ)
  rw [hmap]

/-- Symmetry of `normElemSymm` under coordinate permutations. -/
@[simp]
theorem normElemSymm_perm (n k : ℕ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    normElemSymm n k (x ∘ σ) = normElemSymm n k x := by
  rw [normElemSymm_def, elemSymm_perm, ← normElemSymm_def]

/-- Evaluation of `elemSymm` on a constant vector. -/
theorem elemSymm_const (n k : ℕ) (a : ℝ) :
    elemSymm n k (fun _ ↦ a) = (n.choose k : ℝ) * a ^ k := by
  rw [elemSymm_def]
  have hterm :
      ∀ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), (∏ _i ∈ S, a) = a ^ k :=
    fun S hS ↦ by rw [Finset.prod_const, (Finset.mem_powersetCard.mp hS).2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-- Evaluation of `normElemSymm` on a constant vector for $k \le n$. -/
theorem normElemSymm_const {n k : ℕ} (hk : k ≤ n) (a : ℝ) :
    normElemSymm n k (fun _ ↦ a) = a ^ k := by
  rw [normElemSymm_def, elemSymm_const]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne')

/-- Evaluation of `elemSymm` at the all-ones vector. -/
@[simp]
theorem elemSymm_ones (n k : ℕ) : elemSymm n k (fun _ ↦ 1) = (n.choose k : ℝ) := by
  simpa using elemSymm_const n k 1

/-- Evaluation of `normElemSymm` at the all-ones vector for $k \le n$. -/
@[simp]
theorem normElemSymm_ones {n k : ℕ} (hk : k ≤ n) : normElemSymm n k (fun _ ↦ 1) = 1 := by
  simpa using normElemSymm_const hk 1

/-- Continuity of `elemSymm n k`. -/
@[fun_prop, continuity]
theorem continuous_elemSymm (n k : ℕ) : Continuous (elemSymm n k) := by
  have heq :
      elemSymm n k =
        fun x : Fin n → ℝ ↦ ∑ S ∈ Finset.powersetCard k Finset.univ, ∏ i ∈ S, x i :=
    funext (elemSymm_def n k)
  rw [heq]
  exact continuous_finsetSum _ fun S _ ↦ continuous_finsetProd S fun i _ ↦ continuous_apply i

/-- Continuity of `normElemSymm n k`. -/
@[fun_prop, continuity]
theorem continuous_normElemSymm (n k : ℕ) : Continuous (normElemSymm n k) := by
  have heq : normElemSymm n k = fun x : Fin n → ℝ ↦ elemSymm n k x / (n.choose k : ℝ) :=
    funext (normElemSymm_def n k)
  rw [heq]
  exact (continuous_elemSymm n k).div_const _

/-! ### Fixed-point expectation, pair square-root expectation, and difference function -/

/-- The fixed-point expectation $L_n(\mathbf{x}) = \frac{1}{n!} \sum_{\pi \in S_n}
\prod_{i \in \mathrm{fix}(\pi)} x_i$. -/
def fixedPointExpectation (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  (∑ π : Equiv.Perm (Fin n), ∏ i ∈ π.fixedPointFinset, x i) / (n.factorial : ℝ)

/-- Definitional unfolding of `fixedPointExpectation`. -/
theorem fixedPointExpectation_def (n : ℕ) (x : Fin n → ℝ) :
    fixedPointExpectation n x =
      (∑ π : Equiv.Perm (Fin n), ∏ i ∈ π.fixedPointFinset, x i) / (n.factorial : ℝ) := rfl

/-- The pair square-root expectation $R_n(\mathbf{x}) = s_2(\sqrt{\mathbf{x}})$. -/
def sqrtPairExpectation (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  normElemSymm n 2 (fun i ↦ Real.sqrt (x i))

/-- Definitional unfolding of `sqrtPairExpectation`. -/
theorem sqrtPairExpectation_def (n : ℕ) (x : Fin n → ℝ) :
    sqrtPairExpectation n x = normElemSymm n 2 (fun i ↦ Real.sqrt (x i)) := rfl

/-- The difference function $f_n(\mathbf{x}) = L_n(\mathbf{x}) - R_n(\mathbf{x})$. -/
def diffFn (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  fixedPointExpectation n x - sqrtPairExpectation n x

/-- Definitional unfolding of `diffFn`. -/
theorem diffFn_def (n : ℕ) (x : Fin n → ℝ) :
    diffFn n x = fixedPointExpectation n x - sqrtPairExpectation n x := rfl

/-- For nonnegative coordinates, $R_n(\mathbf{x})$ equals the normalized sum of
$\sqrt{\prod_{i \in S} x_i}$ over $2$-element subsets $S$. -/
theorem sqrtPairExpectation_eq_sum_powersetCard {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    sqrtPairExpectation n x =
      (∑ S ∈ Finset.powersetCard 2 Finset.univ, Real.sqrt (∏ i ∈ S, x i)) /
        (n.choose 2 : ℝ) := by
  rw [sqrtPairExpectation_def, normElemSymm_def, elemSymm_def]
  congr 1
  exact Finset.sum_congr rfl fun S _ ↦ (Real.sqrt_prod S fun i _ ↦ hx i).symm

/-- For nonnegative coordinates, $R_n(\mathbf{x})$ equals the normalized sum of
$\sqrt{x_i x_j}$ over $i < j$. -/
theorem sqrtPairExpectation_eq_sum_lt {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    sqrtPairExpectation n x =
      (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, Real.sqrt (x i * x j)) / (n.choose 2 : ℝ) := by
  rw [sqrtPairExpectation_def, normElemSymm_def, elemSymm_two]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ (Real.sqrt_mul (hx i) (x j)).symm

/-- For nonnegative coordinates, $R_n(\mathbf{x})$ expressed over $\{(i, j) \mid i < j\}$. -/
theorem sqrtPairExpectation_eq_sum_filter_lt {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    sqrtPairExpectation n x =
      (∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2),
        Real.sqrt (x p.1 * x p.2)) / (n.choose 2 : ℝ) := by
  rw [sqrtPairExpectation_def, normElemSymm_def, elemSymm_two_eq_sum_filter_lt]
  congr 1
  exact Finset.sum_congr rfl fun p _ ↦ (Real.sqrt_mul (hx p.1) (x p.2)).symm

/-- For nonnegative coordinates, $R_n(\mathbf{x})$ equals
$\frac{1}{n(n - 1)} \sum_{i} \sum_{j \neq i} \sqrt{x_i x_j}$. -/
theorem sqrtPairExpectation_eq_sum_erase {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    sqrtPairExpectation n x =
      (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, Real.sqrt (x i * x j)) /
        ((n * (n - 1) : ℕ) : ℝ) := by
  rw [sqrtPairExpectation_def, normElemSymm_def]
  have h2 : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
  have hsum :
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, Real.sqrt (x i * x j) =
        2 * elemSymm n 2 (fun i ↦ Real.sqrt (x i)) := by
    rw [two_mul_elemSymm_two]
    exact Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ Real.sqrt_mul (hx i) (x j)
  rw [hsum, ← h2]
  push_cast; ring

/-- At $\mathbf{1} = (1, \dots, 1)$, $L_n(\mathbf{1}) = 1$. -/
@[simp]
theorem fixedPointExpectation_ones (n : ℕ) :
    fixedPointExpectation n (fun _ ↦ 1) = 1 := by
  simp [fixedPointExpectation_def, Fintype.card_perm, Fintype.card_fin, Nat.factorial_ne_zero]

/-- For $n \ge 2$, $R_n(\mathbf{1}) = 1$. -/
@[simp]
theorem sqrtPairExpectation_ones {n : ℕ} (hn : 2 ≤ n) :
    sqrtPairExpectation n (fun _ ↦ 1) = 1 := by
  rw [sqrtPairExpectation_def]
  simpa using normElemSymm_ones hn

/-- For $n \ge 2$, $f_n(\mathbf{1}) = 0$. -/
@[simp]
theorem diffFn_ones {n : ℕ} (hn : 2 ≤ n) :
    diffFn n (fun _ ↦ 1) = 0 := by
  rw [diffFn_def, fixedPointExpectation_ones, sqrtPairExpectation_ones hn, sub_self]

/-- Symmetry of $L_n$ under coordinate permutations. -/
@[simp]
theorem fixedPointExpectation_perm (n : ℕ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    fixedPointExpectation n (x ∘ σ) = fixedPointExpectation n x := by
  rw [fixedPointExpectation_def, fixedPointExpectation_def]
  congr 1
  refine Fintype.sum_equiv (MulAut.conj σ).toEquiv _ _ fun π ↦ ?_
  have hconj :
      ((MulAut.conj σ).toEquiv π).fixedPointFinset = π.fixedPointFinset.map σ.toEmbedding := by
    simpa [MulAut.conj_apply] using Equiv.Perm.fixedPointFinset_conj σ π
  rw [hconj, Finset.prod_map]
  rfl

/-- Symmetry of $R_n$ under coordinate permutations. -/
@[simp]
theorem sqrtPairExpectation_perm (n : ℕ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    sqrtPairExpectation n (x ∘ σ) = sqrtPairExpectation n x :=
  normElemSymm_perm n 2 (fun i ↦ Real.sqrt (x i)) σ

/-- Symmetry of $f_n$ under coordinate permutations. -/
@[simp]
theorem diffFn_perm (n : ℕ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    diffFn n (x ∘ σ) = diffFn n x := by
  rw [diffFn_def, fixedPointExpectation_perm, sqrtPairExpectation_perm, ← diffFn_def]

/-- Nonnegativity of $L_n(\mathbf{x})$ for $\mathbf{x} \ge 0$. -/
theorem fixedPointExpectation_nonneg {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ fixedPointExpectation n x :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun i _ ↦ hx i) (Nat.cast_nonneg _)

/-- Nonnegativity of $R_n(\mathbf{x})$ everywhere on $\mathbb{R}^n$. -/
theorem sqrtPairExpectation_nonneg (n : ℕ) (x : Fin n → ℝ) :
    0 ≤ sqrtPairExpectation n x :=
  normElemSymm_nonneg fun i ↦ Real.sqrt_nonneg (x i)

/-- Monotonicity of $L_n$ on nonnegative coordinate vectors. -/
theorem fixedPointExpectation_mono {n : ℕ} {x y : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hxy : ∀ i, x i ≤ y i) : fixedPointExpectation n x ≤ fixedPointExpectation n y := by
  rw [fixedPointExpectation_def, fixedPointExpectation_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum fun _ _ ↦ Finset.prod_le_prod₀ (fun i _ ↦ hx i) fun i _ ↦ hxy i

/-- If every coordinate satisfies $1 \le x_i$, then $1 \le L_n(\mathbf{x})$. -/
theorem fixedPointExpectation_ge_one_of_one_le {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 1 ≤ x i) :
    1 ≤ fixedPointExpectation n x := by
  rw [fixedPointExpectation_def, one_le_div (Nat.cast_pos.mpr (Nat.factorial_pos n))]
  have hcard : ∑ _π : Equiv.Perm (Fin n), (1 : ℝ) = (n.factorial : ℝ) := by
    simp [Fintype.card_perm, Fintype.card_fin]
  rw [← hcard]
  exact Finset.sum_le_sum fun _ _ ↦ Finset.one_le_prod₀ fun i _ ↦ hx i

/-- For $n \ge 1$, if every coordinate satisfies $0 \le x_i < 1$, then $L_n(\mathbf{x}) < 1$. -/
theorem fixedPointExpectation_lt_one_of_mem_Ioo {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i ∧ x i < 1) : fixedPointExpectation n x < 1 := by
  rw [fixedPointExpectation_def, div_lt_one (Nat.cast_pos.mpr (Nat.factorial_pos n))]
  have hle : ∀ π : Equiv.Perm (Fin n), ∏ i ∈ π.fixedPointFinset, x i ≤ 1 := fun π ↦
    Finset.prod_le_one₀ (fun i _ ↦ (hx i).1) fun i _ ↦ (hx i).2.le
  let i0 : Fin n := ⟨0, hn⟩
  have hlt1 : ∏ i ∈ (1 : Equiv.Perm (Fin n)).fixedPointFinset, x i < 1 := by
    rw [Equiv.Perm.fixedPointFinset_one,
      ← Finset.mul_prod_erase Finset.univ x (Finset.mem_univ i0)]
    have hr0 : 0 ≤ ∏ i ∈ Finset.univ.erase i0, x i :=
      Finset.prod_nonneg fun i _ ↦ (hx i).1
    have hr1 : ∏ i ∈ Finset.univ.erase i0, x i ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ ↦ (hx i).1) fun i _ ↦ (hx i).2.le
    nlinarith [(hx i0).1, (hx i0).2]
  have hcard : ∑ _π : Equiv.Perm (Fin n), (1 : ℝ) = (n.factorial : ℝ) := by
    simp [Fintype.card_perm, Fintype.card_fin]
  rw [← hcard]
  exact Finset.sum_lt_sum (fun π _ ↦ hle π) ⟨1, Finset.mem_univ _, hlt1⟩

/-- For $n \ge 1$, if every coordinate satisfies $1 < x_i$, then $1 < L_n(\mathbf{x})$. -/
theorem fixedPointExpectation_gt_one_of_one_lt {n : ℕ} (hn : 1 ≤ n) {x : Fin n → ℝ}
    (hx : ∀ i, 1 < x i) : 1 < fixedPointExpectation n x := by
  rw [fixedPointExpectation_def, one_lt_div (Nat.cast_pos.mpr (Nat.factorial_pos n))]
  have hge : ∀ π : Equiv.Perm (Fin n), (1 : ℝ) ≤ ∏ i ∈ π.fixedPointFinset, x i := fun π ↦
    Finset.one_le_prod₀ fun i _ ↦ (hx i).le
  let i0 : Fin n := ⟨0, hn⟩
  have hgt1 : (1 : ℝ) < ∏ i ∈ (1 : Equiv.Perm (Fin n)).fixedPointFinset, x i := by
    rw [Equiv.Perm.fixedPointFinset_one,
      ← Finset.mul_prod_erase Finset.univ x (Finset.mem_univ i0)]
    have hr1 : 1 ≤ ∏ i ∈ Finset.univ.erase i0, x i :=
      Finset.one_le_prod₀ fun i _ ↦ (hx i).le
    nlinarith [hx i0]
  have hcard : ∑ _π : Equiv.Perm (Fin n), (1 : ℝ) = (n.factorial : ℝ) := by
    simp [Fintype.card_perm, Fintype.card_fin]
  rw [← hcard]
  exact Finset.sum_lt_sum (fun π _ ↦ hge π) ⟨1, Finset.mem_univ _, hgt1⟩

/-! ### Rencontre reformulations and matrix permanent identity -/

/-- Expansion of $L_n(\mathbf{x})$ in terms of derangement numbers $c_{n-k}$ and
$e_k(\mathbf{x})$. -/
theorem fixedPointExpectation_eq_sum_derangement_elemSymm (n : ℕ) (x : Fin n → ℝ) :
    fixedPointExpectation n x =
      (∑ k ∈ Finset.range (n + 1), (numDerangements (n - k) : ℝ) * elemSymm n k x) /
        (n.factorial : ℝ) := by
  rw [fixedPointExpectation_def]
  congr 1
  have hmaps :
      Set.MapsTo (fun π : Equiv.Perm (Fin n) ↦ π.fixedPointFinset)
        (Finset.univ : Finset (Equiv.Perm (Fin n)))
        ((Finset.univ : Finset (Fin n)).powerset) :=
    fun _ _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ _)
  have hfib :=
    (Finset.sum_fiberwise_of_maps_to
      (f := fun π : Equiv.Perm (Fin n) ↦ ∏ i ∈ π.fixedPointFinset, x i) hmaps).symm
  have hfib_eval :
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
          ∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
            (fun π ↦ π.fixedPointFinset = S), ∏ i ∈ π.fixedPointFinset, x i =
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
          (numDerangements (n - S.card) : ℝ) * ∏ i ∈ S, x i := by
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hconst :
        ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦ π.fixedPointFinset = S),
            ∏ i ∈ π.fixedPointFinset, x i =
          ∑ _π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦ π.fixedPointFinset = S),
            ∏ i ∈ S, x i :=
      Finset.sum_congr rfl fun π hπ ↦ by rw [(Finset.mem_filter.mp hπ).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, Equiv.Perm.card_filter_fixedPointFinset_eq,
      Fintype.card_fin]
  have hdisj := (Finset.univ : Finset (Fin n)).pairwise_disjoint_powersetCard.set_pairwise
  rw [hfib, hfib_eval, Finset.powerset_card_biUnion,
    Finset.sum_biUnion (hdisj _), Finset.card_univ, Fintype.card_fin]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [elemSymm_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2]

/-- Expansion of $L_n(\mathbf{x})$ in terms of rencontre proportions $d(n, k) = D(n, k) / n!$ and
normalized elementary symmetric polynomials $s_k(\mathbf{x})$. -/
theorem fixedPointExpectation_eq_sum_rencontre_normElemSymm (n : ℕ) (x : Fin n → ℝ) :
    fixedPointExpectation n x =
      ∑ k ∈ Finset.range (n + 1),
        ((n.rencontreNumber k : ℝ) / (n.factorial : ℝ)) * normElemSymm n k x := by
  rw [fixedPointExpectation_eq_sum_derangement_elemSymm, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hc : (n.choose k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Finset.mem_range_succ_iff.mp hk)).ne'
  rw [Nat.rencontreNumber_eq_choose_mul_numDerangements, normElemSymm_def, Nat.cast_mul]
  field_simp

/-- The $n \times n$ matrix $M(\mathbf{a})$ with diagonal entries $a_i$ and all off-diagonal
entries equal to $1$. -/
def diagOnesMatrix (n : ℕ) (a : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = j then a i else 1

/-- Definitional unfolding of `diagOnesMatrix`. -/
theorem diagOnesMatrix_def (n : ℕ) (a : Fin n → ℝ) :
    diagOnesMatrix n a = Matrix.of fun i j ↦ if i = j then a i else 1 := rfl

/-- Entry formula for `diagOnesMatrix`. -/
theorem diagOnesMatrix_apply (n : ℕ) (a : Fin n → ℝ) (i j : Fin n) :
    diagOnesMatrix n a i j = if i = j then a i else 1 := rfl

/-- Diagonal entries of `diagOnesMatrix`. -/
@[simp, grind =]
theorem diagOnesMatrix_apply_same (n : ℕ) (a : Fin n → ℝ) (i : Fin n) :
    diagOnesMatrix n a i i = a i := by
  simp [diagOnesMatrix_apply]

/-- Off-diagonal entries of `diagOnesMatrix`. -/
@[simp, grind =]
theorem diagOnesMatrix_apply_ne (n : ℕ) (a : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    diagOnesMatrix n a i j = 1 := by
  simp [diagOnesMatrix_apply, hij]

/-- The fixed-point expectation $L_n(\mathbf{a})$ equals $\mathrm{per}(M(\mathbf{a})) / n!$. -/
theorem fixedPointExpectation_eq_permanent_div_factorial (n : ℕ) (a : Fin n → ℝ) :
    fixedPointExpectation n a = (diagOnesMatrix n a).permanent / (n.factorial : ℝ) := by
  rw [fixedPointExpectation_def, Matrix.permanent]
  congr 1
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [Equiv.Perm.fixedPointFinset_def, Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [diagOnesMatrix_apply]
  split_ifs with h
  · rw [h]
  · rfl

/-! ### Equal-entries special case -/

/-- Evaluation of $L_n$ at a constant vector $(a, \dots, a)$ via rencontre numbers. -/
theorem fixedPointExpectation_const_eq (n : ℕ) (a : ℝ) :
    fixedPointExpectation n (fun _ ↦ a) =
      (∑ k ∈ Finset.range (n + 1), (n.rencontreNumber k : ℝ) * a ^ k) / (n.factorial : ℝ) := by
  rw [fixedPointExpectation_eq_sum_rencontre_normElemSymm, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [normElemSymm_const (Finset.mem_range_succ_iff.mp hk)]
  ring

/-- Double-counting identity: $\sum_{\pi \in S_n} |\mathrm{fix}(\pi)| = n!$ for $n \ge 1$. -/
theorem sum_perm_fixedPointCount_eq_factorial {n : ℕ} (hn : 1 ≤ n) :
    ∑ π : Equiv.Perm (Fin n), π.fixedPointCount = n.factorial := by
  have hcount :
      ∑ π : Equiv.Perm (Fin n), π.fixedPointCount =
        ∑ π : Equiv.Perm (Fin n), ∑ i : Fin n, if π i = i then 1 else 0 :=
    Finset.sum_congr rfl fun π _ ↦ by
      rw [Equiv.Perm.fixedPointCount_eq_card_filter, Finset.card_filter]
  rw [hcount, Finset.sum_comm]
  have hinner :
      ∀ i : Fin n, ∑ π : Equiv.Perm (Fin n), (if π i = i then 1 else 0) = (n - 1).factorial := by
    intro i
    rw [← Finset.card_filter]
    have hcard :
        ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π ↦ π i = i)).card =
          Fintype.card {π : Equiv.Perm (Fin n) // π i = i} := (Fintype.card_subtype _).symm
    have heqv1 :
        {π : Equiv.Perm (Fin n) // π i = i} ≃
          {π : Equiv.Perm (Fin n) // ∀ a : Fin n, ¬(a ≠ i) → π a = a} :=
      Equiv.subtypeEquivRight fun π ↦
        ⟨fun h a ha ↦ by rw [not_not.mp ha]; exact h, fun h ↦ h i (not_not.mpr rfl)⟩
    have heqv2 := Equiv.Perm.subtypeEquivSubtypePerm (fun a : Fin n ↦ a ≠ i)
    have hsub : Fintype.card {a : Fin n // a ≠ i} = n - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
    rw [hcard, Fintype.card_congr heqv1, Fintype.card_congr heqv2.symm, Fintype.card_perm, hsub]
  rw [Finset.sum_congr rfl fun i _ ↦ hinner i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  exact Nat.mul_factorial_pred (by omega)

/-- Weighted rencontre sum $\sum_{k=0}^n k \, D(n, k) = n!$ for $n \ge 1$. -/
theorem sum_rencontre_mul_eq_factorial {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), n.rencontreNumber k * k = n.factorial := by
  have hmaps :
      Set.MapsTo (fun π : Equiv.Perm (Fin n) ↦ π.fixedPointCount)
        (Finset.univ : Finset (Equiv.Perm (Fin n))) (Finset.range (n + 1)) := fun π _ ↦
    Finset.mem_range_succ_iff.mpr
      (by simpa [Fintype.card_fin] using Equiv.Perm.fixedPointCount_le_card π)
  have hfib :=
    (Finset.sum_fiberwise_of_maps_to (f := fun π : Equiv.Perm (Fin n) ↦ π.fixedPointCount)
      hmaps).symm
  rw [sum_perm_fixedPointCount_eq_factorial hn] at hfib
  rw [hfib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hconst :
      ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦ π.fixedPointCount = k),
          π.fixedPointCount =
        ∑ _π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦ π.fixedPointCount = k), k :=
    Finset.sum_congr rfl fun π hπ ↦ (Finset.mem_filter.mp hπ).2
  rw [hconst, Finset.sum_const, smul_eq_mul, ← Equiv.Perm.rencontres_def,
    Nat.card_rencontres_fin]

/-- Real-valued weighted rencontre sum $\sum_{k=0}^n k \, D(n, k) = n!$ for $n \ge 1$. -/
theorem sum_rencontre_mul_self_eq_factorial {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (n.rencontreNumber k : ℝ) * (k : ℝ) = (n.factorial : ℝ) := by
  exact_mod_cast sum_rencontre_mul_eq_factorial hn

/-- Total fixed-point count over $S_n$ in $\mathbb{R}$ equals $n!$ for $n \ge 1$. -/
theorem expected_fixedPointCount_eq_one {n : ℕ} (hn : 1 ≤ n) :
    ∑ π : Equiv.Perm (Fin n), (π.fixedPointCount : ℝ) = (n.factorial : ℝ) := by
  exact_mod_cast sum_perm_fixedPointCount_eq_factorial hn

/-- Expected number of fixed points of a uniformly random permutation in $S_n$ is $1$ for
$n \ge 1$. -/
theorem expected_fixedPointCount_div_factorial_eq_one {n : ℕ} (hn : 1 ≤ n) :
    (∑ π : Equiv.Perm (Fin n), (π.fixedPointCount : ℝ)) / (n.factorial : ℝ) = 1 := by
  rw [expected_fixedPointCount_eq_one hn, div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

private lemma one_add_mul_sub_one_le_pow {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    1 + (k : ℝ) * (a - 1) ≤ a ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : a * (1 + (k : ℝ) * (a - 1)) ≤ a * a ^ k := mul_le_mul_of_nonneg_left ih ha
    have hsq : 0 ≤ (k : ℝ) * (a - 1) ^ 2 := mul_nonneg (Nat.cast_nonneg k) (sq_nonneg _)
    have hid :
        a * (1 + (k : ℝ) * (a - 1)) =
          1 + ((k + 1 : ℕ) : ℝ) * (a - 1) + (k : ℝ) * (a - 1) ^ 2 := by
      push_cast; ring
    rw [pow_succ']
    linarith

/-- For $n \ge 1$ and $a \ge 0$, $L_n(a, \dots, a) \ge a$. -/
theorem fixedPointExpectation_const_ge {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 ≤ a) :
    a ≤ fixedPointExpectation n (fun _ ↦ a) := by
  rw [fixedPointExpectation_const_eq, le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))]
  have hsum :
      ∑ k ∈ Finset.range (n + 1), (n.rencontreNumber k : ℝ) * (1 + (k : ℝ) * (a - 1)) ≤
        ∑ k ∈ Finset.range (n + 1), (n.rencontreNumber k : ℝ) * a ^ k :=
    Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left (one_add_mul_sub_one_le_pow ha k) (Nat.cast_nonneg _)
  have hlin :
      ∑ k ∈ Finset.range (n + 1), (n.rencontreNumber k : ℝ) * (1 + (k : ℝ) * (a - 1)) =
        (∑ k ∈ Finset.range (n + 1), (n.rencontreNumber k : ℝ)) +
          (a - 1) * ∑ k ∈ Finset.range (n + 1), (n.rencontreNumber k : ℝ) * (k : ℝ) := by
    have hexp :
        ∀ k : ℕ, (n.rencontreNumber k : ℝ) * (1 + (k : ℝ) * (a - 1)) =
          (n.rencontreNumber k : ℝ) + (a - 1) * ((n.rencontreNumber k : ℝ) * (k : ℝ)) :=
      fun k ↦ by ring
    rw [Finset.sum_congr rfl fun k _ ↦ hexp k, Finset.sum_add_distrib, Finset.mul_sum]
  have htot : ∑ k ∈ Finset.range (n + 1), (n.rencontreNumber k : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast Nat.sum_rencontreNumber n
  rw [hlin, htot, sum_rencontre_mul_self_eq_factorial hn] at hsum
  linarith

/-- For $n \ge 2$ and $a \ge 0$, $R_n(a, \dots, a) = a$. -/
theorem sqrtPairExpectation_const {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : 0 ≤ a) :
    sqrtPairExpectation n (fun _ ↦ a) = a := by
  rw [sqrtPairExpectation_def, normElemSymm_const hn, Real.sq_sqrt ha]

/-- For $a \ge 0$, the equal-entries difference $f_n(a, \dots, a)$ is nonnegative. -/
theorem diffFn_const_nonneg {n : ℕ} {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ diffFn n (fun _ ↦ a) := by
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · obtain rfl : n = 0 := Nat.lt_one_iff.mp hn0
    rw [diffFn_def, fixedPointExpectation_def, sqrtPairExpectation_def, normElemSymm_def]
    simp
  · rw [diffFn_def]
    have hl : 0 ≤ fixedPointExpectation 1 (fun _ ↦ a) :=
      fixedPointExpectation_nonneg fun _ ↦ ha
    have hr : sqrtPairExpectation 1 (fun _ ↦ a) = 0 := by
      rw [sqrtPairExpectation_def, normElemSymm_eq_zero_of_lt (by decide)]
    linarith
  · rw [diffFn_def, sqrtPairExpectation_const hn2 ha]
    exact sub_nonneg.mpr (fixedPointExpectation_const_ge (by omega) ha)

/-! ### Derangement bounds -/

private noncomputable def derangAltSum (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j / (j.factorial : ℝ)

private lemma derangAltSum_succ (k : ℕ) :
    derangAltSum (k + 1) = derangAltSum k + (-1 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  simp [derangAltSum, Finset.sum_range_succ]

private lemma derangAltSum_two : derangAltSum 2 = 1 / 2 := by
  simp [derangAltSum, Finset.sum_range_succ, Nat.factorial]

private lemma derangAltSum_three : derangAltSum 3 = 1 / 3 := by
  simp [derangAltSum, Finset.sum_range_succ, Nat.factorial]
  norm_num

private lemma derangAltSum_odd_le_even (m : ℕ) :
    derangAltSum (2 * m + 1) ≤ derangAltSum (2 * m) := by
  rw [derangAltSum_succ]
  have hneg : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  have hpos : (0 : ℝ) < ((2 * m + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [hneg, neg_div]
  linarith [div_pos one_pos hpos]

private lemma derangAltSum_two_step (k : ℕ) :
    derangAltSum (k + 2) = derangAltSum k +
      (-1 : ℝ) ^ (k + 1) * (1 / ((k + 1).factorial : ℝ) - 1 / ((k + 2).factorial : ℝ)) := by
  rw [derangAltSum_succ (k + 1), derangAltSum_succ k, pow_succ (-1 : ℝ) (k + 1)]
  ring

private lemma derangAltSum_step_nonneg (k : ℕ) :
    0 ≤ 1 / ((k + 1).factorial : ℝ) - 1 / ((k + 2).factorial : ℝ) := by
  have hpos : (0 : ℝ) < ((k + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hfac : ((k + 1).factorial : ℝ) ≤ ((k + 2).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  linarith [one_div_le_one_div_of_le hpos hfac]

private lemma derangAltSum_bounds {k : ℕ} (hk : 2 ≤ k) :
    (1 : ℝ) / 3 ≤ derangAltSum k ∧ derangAltSum k ≤ (1 : ℝ) / 2 := by
  have hodd : ∀ m : ℕ, 1 ≤ m → (1 : ℝ) / 3 ≤ derangAltSum (2 * m + 1) := fun m hm ↦ by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
    clear hm
    induction r with
    | zero => simp [derangAltSum_three]
    | succ r ih =>
      have hstep := derangAltSum_two_step (2 * (r + 1) + 1)
      have hp : (-1 : ℝ) ^ (2 * (r + 1) + 1 + 1) = 1 := by
        rw [show 2 * (r + 1) + 1 + 1 = 2 * (r + 2) by omega, pow_mul]; norm_num
      rw [hp, one_mul] at hstep
      rw [show 2 * (r + 1 + 1) + 1 = (2 * (r + 1) + 1) + 2 by omega, hstep]
      linarith [derangAltSum_step_nonneg (2 * (r + 1) + 1)]
  have heven : ∀ m : ℕ, 1 ≤ m → derangAltSum (2 * m) ≤ (1 : ℝ) / 2 := fun m hm ↦ by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
    clear hm
    induction r with
    | zero => simp [derangAltSum_two]
    | succ r ih =>
      have hstep := derangAltSum_two_step (2 * (r + 1))
      have hp : (-1 : ℝ) ^ (2 * (r + 1) + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      rw [hp, neg_one_mul] at hstep
      rw [show 2 * (r + 1 + 1) = 2 * (r + 1) + 2 by omega, hstep]
      linarith [derangAltSum_step_nonneg (2 * (r + 1))]
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · exact ⟨le_trans (hodd m (by omega)) (derangAltSum_odd_le_even m), heven m (by omega)⟩
  · exact ⟨hodd m (by omega), le_trans (derangAltSum_odd_le_even m) (heven m (by omega))⟩

/-- For $k \ge 1$, the number of derangements satisfies $c_k < k!$ in $\mathbb{N}$. -/
theorem numDerangements_lt_factorial_nat {k : ℕ} (hk : 1 ≤ k) :
    numDerangements k < k.factorial := by
  have hsum := Nat.sum_choose_mul_numDerangements k
  have hkpos : 0 < k := hk
  have hpair :
      k.choose 0 * numDerangements 0 + k.choose k * numDerangements k ≤
        ∑ p ∈ Finset.range (k + 1), k.choose p * numDerangements p :=
    Finset.add_le_sum (f := fun p ↦ k.choose p * numDerangements p) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.zero_lt_succ k))
      (Finset.mem_range.mpr (Nat.lt_succ_self k)) hkpos.ne
  rw [hsum, Nat.choose_zero_right, numDerangements_zero, Nat.choose_self] at hpair
  omega

/-- For $k \ge 1$, the number of derangements satisfies $c_k < k!$ in $\mathbb{R}$. -/
theorem numDerangements_lt_factorial {k : ℕ} (hk : 1 ≤ k) :
    (numDerangements k : ℝ) < (k.factorial : ℝ) := by
  exact_mod_cast numDerangements_lt_factorial_nat hk

/-- For $k \ge 2$, the number of derangements satisfies $k! / 3 \le c_k$. -/
theorem factorial_div_three_le_numDerangements {k : ℕ} (hk : 2 ≤ k) :
    (k.factorial : ℝ) / 3 ≤ (numDerangements k : ℝ) := by
  rw [Nat.numDerangements_eq_factorial_mul_altSum_real]
  change (k.factorial : ℝ) / 3 ≤ (k.factorial : ℝ) * derangAltSum k
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (derangAltSum_bounds hk).1 (Nat.cast_nonneg _)

/-- For $k \ge 2$, the number of derangements satisfies $c_k \le k! / 2$. -/
theorem numDerangements_le_factorial_div_two {k : ℕ} (hk : 2 ≤ k) :
    (numDerangements k : ℝ) ≤ (k.factorial : ℝ) / 2 := by
  rw [Nat.numDerangements_eq_factorial_mul_altSum_real]
  change (k.factorial : ℝ) * derangAltSum k ≤ (k.factorial : ℝ) / 2
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (derangAltSum_bounds hk).2 (Nat.cast_nonneg _)

/-! ### Compact domain and topological properties -/

/-- The compact simplex-like domain $\mathfrak{C}_n = \{\mathbf{x} \in \mathbb{R}_{\ge 0}^n \mid
\sum_i x_i \le 6n\}$. -/
def compactDomain (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 6 * (n : ℝ)}

/-- Definitional unfolding of `compactDomain`. -/
theorem compactDomain_def (n : ℕ) :
    compactDomain n = {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 6 * (n : ℝ)} := rfl

/-- Membership characterization for `compactDomain`. -/
@[simp, grind =]
theorem mem_compactDomain_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ compactDomain n ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 6 * (n : ℝ) := Iff.rfl

/-- The all-ones vector belongs to `compactDomain n`. -/
theorem ones_mem_compactDomain (n : ℕ) : (fun _ : Fin n ↦ (1 : ℝ)) ∈ compactDomain n := by
  rw [mem_compactDomain_iff]
  refine ⟨fun _ ↦ zero_le_one, ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- The zero vector belongs to `compactDomain n`. -/
theorem zero_mem_compactDomain (n : ℕ) : (0 : Fin n → ℝ) ∈ compactDomain n := by
  rw [mem_compactDomain_iff]
  refine ⟨fun _ ↦ le_rfl, ?_⟩
  simp only [Pi.zero_apply, Finset.sum_const_zero]
  exact mul_nonneg (by norm_num) (Nat.cast_nonneg n)

/-- Continuity of `fixedPointExpectation n`. -/
@[fun_prop, continuity]
theorem continuous_fixedPointExpectation (n : ℕ) : Continuous (fixedPointExpectation n) := by
  have heq :
      fixedPointExpectation n =
        fun x : Fin n → ℝ ↦
          (∑ π : Equiv.Perm (Fin n), ∏ i ∈ π.fixedPointFinset, x i) / (n.factorial : ℝ) :=
    funext (fixedPointExpectation_def n)
  rw [heq]
  refine Continuous.div_const ?_ _
  exact continuous_finsetSum _ fun π _ ↦
    continuous_finsetProd π.fixedPointFinset fun i _ ↦ continuous_apply i

/-- Continuity of `sqrtPairExpectation n`. -/
@[fun_prop, continuity]
theorem continuous_sqrtPairExpectation (n : ℕ) : Continuous (sqrtPairExpectation n) := by
  have heq :
      sqrtPairExpectation n =
        fun x : Fin n → ℝ ↦ normElemSymm n 2 (fun i ↦ Real.sqrt (x i)) :=
    funext (sqrtPairExpectation_def n)
  rw [heq]
  exact (continuous_normElemSymm n 2).comp (continuous_pi fun i ↦ (continuous_apply i).sqrt)

/-- Continuity of `diffFn n`. -/
@[fun_prop, continuity]
theorem continuous_diffFn (n : ℕ) : Continuous (diffFn n) := by
  have heq :
      diffFn n = fun x : Fin n → ℝ ↦ fixedPointExpectation n x - sqrtPairExpectation n x :=
    funext (diffFn_def n)
  rw [heq]
  exact (continuous_fixedPointExpectation n).sub (continuous_sqrtPairExpectation n)

/-- `compactDomain n` is closed in `Fin n → ℝ`. -/
theorem isClosed_compactDomain (n : ℕ) : IsClosed (compactDomain n) := by
  have hset :
      compactDomain n =
        (⋂ i : Fin n, (fun x : Fin n → ℝ ↦ x i) ⁻¹' Set.Ici 0) ∩
          ((fun x : Fin n → ℝ ↦ ∑ i, x i) ⁻¹' Set.Iic (6 * (n : ℝ))) := by
    ext x; simp [mem_compactDomain_iff]
  rw [hset]
  refine IsClosed.inter (isClosed_iInter fun i ↦ isClosed_Ici.preimage (continuous_apply i)) ?_
  exact isClosed_Iic.preimage (continuous_finsetSum _ fun i _ ↦ continuous_apply i)

/-- `compactDomain n` is compact in `Fin n → ℝ`. -/
theorem isCompact_compactDomain (n : ℕ) : IsCompact (compactDomain n) := by
  have hsub : compactDomain n ⊆ Set.Icc (fun _ : Fin n ↦ (0 : ℝ)) (fun _ ↦ 6 * (n : ℝ)) := by
    intro x hx
    rw [mem_compactDomain_iff] at hx
    exact ⟨hx.1, fun i ↦ (Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)).trans hx.2⟩
  exact isCompact_Icc.of_isClosed_subset (isClosed_compactDomain n) hsub

/-- Characterization of the topological interior of `compactDomain n` for $n \ge 1$. -/
theorem interior_compactDomain {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    x ∈ interior (compactDomain n) ↔ (∀ i, 0 < x i) ∧ ∑ i, x i < 6 * (n : ℝ) := by
  constructor
  · intro hx
    have hnhds : compactDomain n ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hx
    have hupd_mem :
        ∀ i : Fin n, (fun t : ℝ ↦ Function.update x i t) ⁻¹' compactDomain n ∈ 𝓝 (x i) := by
      intro i
      have hcont : Continuous (fun t : ℝ ↦ Function.update x i t) := by
        refine continuous_pi fun j ↦ ?_
        by_cases hji : j = i
        · subst hji
          simpa using continuous_id'
        · simpa [Function.update_of_ne hji] using continuous_const
      exact hcont.continuousAt.preimage_mem_nhds (by simpa using hnhds)
    have hpos : ∀ i : Fin n, 0 < x i := by
      intro i
      obtain ⟨a, b, ⟨ha, hb⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hupd_mem i)
      have ht_dom : Function.update x i ((a + x i) / 2) ∈ compactDomain n :=
        hab ⟨by linarith, by linarith⟩
      have hti := (mem_compactDomain_iff.mp ht_dom).1 i
      rw [Function.update_self] at hti
      linarith
    have hsum : ∑ i, x i < 6 * (n : ℝ) := by
      let i0 : Fin n := ⟨0, hn⟩
      obtain ⟨a, b, ⟨ha, hb⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hupd_mem i0)
      have ht_dom : Function.update x i0 ((x i0 + b) / 2) ∈ compactDomain n :=
        hab ⟨by linarith, by linarith⟩
      have hts := (mem_compactDomain_iff.mp ht_dom).2
      have hsum_upd :
          ∑ j : Fin n, Function.update x i0 ((x i0 + b) / 2) j =
            (∑ j : Fin n, x j) - x i0 + (x i0 + b) / 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
          ← Finset.add_sum_erase _ x (Finset.mem_univ i0), Function.update_self]
        have hrest :
            ∑ j ∈ Finset.univ.erase i0, Function.update x i0 ((x i0 + b) / 2) j =
              ∑ j ∈ Finset.univ.erase i0, x j :=
          Finset.sum_congr rfl fun j hj ↦
            Function.update_of_ne (Finset.ne_of_mem_erase hj) ((x i0 + b) / 2) x
        rw [hrest]; ring
      rw [hsum_upd] at hts
      linarith
    exact ⟨hpos, hsum⟩
  · rintro ⟨hpos, hsum⟩
    let U : Set (Fin n → ℝ) := {y | (∀ i, 0 < y i) ∧ ∑ i, y i < 6 * (n : ℝ)}
    have hU_open : IsOpen U := by
      have heq :
          U =
            (⋂ i : Fin n, (fun y : Fin n → ℝ ↦ y i) ⁻¹' Set.Ioi 0) ∩
              ((fun y : Fin n → ℝ ↦ ∑ i, y i) ⁻¹' Set.Iio (6 * (n : ℝ))) := by
        ext y; simp [U]
      rw [heq]
      exact IsOpen.inter
        (isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (continuous_apply i))
        (isOpen_Iio.preimage (continuous_finsetSum _ fun i _ ↦ continuous_apply i))
    have hU_sub : U ⊆ compactDomain n := fun y hy ↦ by
      obtain ⟨h1, h2⟩ := hy
      exact ⟨fun i ↦ (h1 i).le, h2.le⟩
    exact interior_maximal hU_sub hU_open ⟨hpos, hsum⟩

/-- For $n \ge 1$, the all-ones vector belongs to the interior of `compactDomain n`. -/
theorem ones_mem_interior_compactDomain {n : ℕ} (hn : 1 ≤ n) :
    (fun _ : Fin n ↦ (1 : ℝ)) ∈ interior (compactDomain n) := by
  rw [interior_compactDomain hn]
  refine ⟨fun _ ↦ zero_lt_one, ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  linarith [Nat.cast_pos (α := ℝ) |>.mpr hn]

/-- Characterization of the topological frontier of `compactDomain n` for $n \ge 1$. -/
theorem frontier_compactDomain {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    x ∈ frontier (compactDomain n) ↔
      x ∈ compactDomain n ∧ (∑ i, x i = 6 * (n : ℝ) ∨ ∃ i, x i = 0) := by
  rw [frontier, (isClosed_compactDomain n).closure_eq, Set.mem_sdiff, interior_compactDomain hn]
  constructor
  · rintro ⟨hx, hnot⟩
    refine ⟨hx, ?_⟩
    rw [mem_compactDomain_iff] at hx
    rw [not_and_or] at hnot
    rcases hnot with hnotpos | hnotlt
    · right
      push Not at hnotpos
      obtain ⟨i, hi⟩ := hnotpos
      exact ⟨i, le_antisymm hi (hx.1 i)⟩
    · left
      linarith [hx.2]
  · rintro ⟨hx, hbd⟩
    refine ⟨hx, ?_⟩
    rintro ⟨hpos, hsum⟩
    rcases hbd with hsum_eq | ⟨i, hi_eq⟩
    · linarith
    · exact (hpos i).ne' hi_eq

end

end Papers.arxiv_2505_12178
