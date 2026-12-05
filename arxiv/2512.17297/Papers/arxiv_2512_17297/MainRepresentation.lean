module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Abel, Ana Maria Acu, Margareta
   Heilmann, Ioan Rasa, "A representation for the integral kernel of the composition of
   multivariate Bernstein-Durrmeyer operators", arXiv:2512.17297v1,
   https://arxiv.org/abs/2512.17297v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_17297.CompositionKernel

import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Main Diagonal Kernel Representation, Operator Commutativity, and Dimension-2 Witness

This module completes the proof of the main theorem of Ulrich Abel, Ana Maria Acu, Margareta
Heilmann, and Ioan Rașa (`arXiv:2512.17297`, Section 3) and derives its structural corollaries:

- **Diagonal Bernstein basis representation of $K_{m,n}(x, y)$**: explicit finite-support,
  `Summable`, and `HasSum` guards for the series over $\ell \in \mathbb{N}_0^{d+1}$, establishing
  the `Ring.choose` series representation, the `Nat.choose` series representation, and the finite
  sum over $0 \le k \le \min(m, n)$ and $|\ell| = k$ for all $d, m, n \in \mathbb{N}$ and all
  $x, y \in \mathbb{R}^d$.
- **Commutativity, linear-combination decomposition, and $d = 2$ intended-domain witness**:
  degree-index symmetry $K_{m,n} = K_{n,m}$, spatial symmetry $K_{m,n}(x, y) = K_{m,n}(y, x)$,
  operator commutativity $M_m \circ M_n = M_n \circ M_m$ on $L^1(\mathbb{S}^d)$, expansion of
  $M_m \circ M_n$ as an explicit linear combination of $M_0, \dots, M_{\min(m, n)}$, and a concrete
  non-degenerate 2-dimensional witness on $\mathbb{S}^2$.

## Main declarations

- `Papers.«arxiv-2512.17297».finite_support_compKernelTerm`,
  `Papers.«arxiv-2512.17297».summable_simplexDurrmeyerCompKernel_term`,
  `Papers.«arxiv-2512.17297».summable_simplexDurrmeyerCompKernel_ringChoose_term`,
  `Papers.«arxiv-2512.17297».hasSum_simplexDurrmeyerCompKernel`,
  `Papers.«arxiv-2512.17297».simplexDurrmeyerCompKernel_eq_sum`,
  `Papers.«arxiv-2512.17297».simplexDurrmeyerCompKernel_eq_tsum`,
  `Papers.«arxiv-2512.17297».simplexDurrmeyerCompKernel_eq_tsum_ringChoose`.
- `Papers.«arxiv-2512.17297».simplexDurrmeyerCompKernel_comm`,
  `Papers.«arxiv-2512.17297».simplexDurrmeyerCompKernel_symm`,
  `Papers.«arxiv-2512.17297».simplexDurrmeyerOp_comp_comm`,
  `Papers.«arxiv-2512.17297».simplexDurrmeyerOp_comp_eq_sum`,
  `Papers.«arxiv-2512.17297».simplexDurrmeyerCompKernel_zero`,
  `Papers.«arxiv-2512.17297».witnessPoint2D`,
  `Papers.«arxiv-2512.17297».witnessPoint2D_def`,
  `Papers.«arxiv-2512.17297».witnessPoint2D_zero`,
  `Papers.«arxiv-2512.17297».witnessPoint2D_one`,
  `Papers.«arxiv-2512.17297».witnessPoint2D_mem_fullSimplex`,
  `Papers.«arxiv-2512.17297».barycentricCoords_witnessPoint2D_pos`,
  `Papers.«arxiv-2512.17297».witnessFunc2D`,
  `Papers.«arxiv-2512.17297».witnessFunc2D_def`,
  `Papers.«arxiv-2512.17297».witnessFunc2D_apply`,
  `Papers.«arxiv-2512.17297».witnessFunc2D_ne_const`,
  `Papers.«arxiv-2512.17297».integrableOn_witnessFunc2D`,
  `Papers.«arxiv-2512.17297».simplexDurrmeyerCompKernel_two_two_one_witnessPoint2D_pos`,
  `Papers.«arxiv-2512.17297».simplexDurrmeyerCompKernel_two_two_one_zero`,
  `Papers.«arxiv-2512.17297».simplexDurrmeyerOp_comp_comm_witness2D`.

## Source correspondence

- `AAHR-Kernel-representations-multivariate-arXiv.tex`
  (`arXiv:2512.17297`), Section 3 (`The main result and its proof`, lines 288–297 & 387–396):
  - Main Theorem (lines 288–297) and final steps (lines 387–396):
    `simplexDurrmeyerCompKernel_eq_tsum_ringChoose`, `simplexDurrmeyerCompKernel_eq_tsum`, and
    `simplexDurrmeyerCompKernel_eq_sum`.
  - Structural consequences (Section 1, lines 167–176): commutativity
    `simplexDurrmeyerCompKernel_comm` and `simplexDurrmeyerOp_comp_comm`, and linear-combination
    representation `simplexDurrmeyerOp_comp_eq_sum`.
-/

@[expose] public section

namespace Papers.arxiv_2512_17297

open MeasureTheory Set WithLp
open scoped BigOperators ENNReal

/-! ### Part 1: Main diagonal representation of $K_{m,n}(x, y)$ -/

private lemma pairwiseDisjoint_simplexIndex (d : ℕ) (s : Set ℕ) :
    s.PairwiseDisjoint (MvPolynomial.simplexIndex d) := by
  intro k₁ _ k₂ _ hk
  rw [Function.onFun, Finset.disjoint_left]
  intro l hl₁ hl₂
  exact hk ((MvPolynomial.mem_simplexIndex_iff.mp hl₁).symm.trans
    (MvPolynomial.mem_simplexIndex_iff.mp hl₂))

private lemma mem_biUnion_range_simplexIndex_iff {d N : ℕ} {l : Fin (d + 1) → ℕ} :
    l ∈ (Finset.range (N + 1)).biUnion (MvPolynomial.simplexIndex d) ↔ ∑ i, l i ≤ N := by
  simp only [Finset.mem_biUnion, Finset.mem_range, MvPolynomial.mem_simplexIndex_iff]
  constructor
  · rintro ⟨k, hk, rfl⟩; omega
  · intro hl; exact ⟨∑ i, l i, by omega, rfl⟩

private lemma compKernelTerm_eq_zero_of_notMem_biUnion {d m n : ℕ}
    (x y : EuclideanSpace ℝ (Fin d)) {l : Fin (d + 1) → ℕ}
    (hl : l ∉ (Finset.range (min m n + 1)).biUnion (MvPolynomial.simplexIndex d)) :
    (m.choose (∑ i, l i) * n.choose (∑ i, l i) : ℝ) *
      simplexBernsteinEval d l x * simplexBernsteinEval d l y = 0 := by
  rw [mem_biUnion_range_simplexIndex_iff, not_le] at hl
  by_cases hml : m < ∑ i, l i
  · simp [Nat.choose_eq_zero_of_lt hml]
  · have hnl : n < ∑ i, l i := by omega
    simp [Nat.choose_eq_zero_of_lt hnl]

/-- The support of $\ell \mapsto \binom{m}{|\ell|}\binom{n}{|\ell|} B_\ell(x) B_\ell(y)$ on
$\mathbb{N}_0^{d+1}$ is finite, contained in $\{ \ell \mid |\ell| \le \min(m, n) \}$. -/
theorem finite_support_compKernelTerm (d m n : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    (Function.support fun l : Fin (d + 1) → ℕ ↦
      (m.choose (∑ i, l i) * n.choose (∑ i, l i) : ℝ) *
        simplexBernsteinEval d l x * simplexBernsteinEval d l y).Finite := by
  refine ((Finset.range (min m n + 1)).biUnion
    (MvPolynomial.simplexIndex d)).finite_toSet.subset ?_
  intro l hl
  by_contra hnot
  exact Function.mem_support.mp hl
    (compKernelTerm_eq_zero_of_notMem_biUnion x y (Finset.mem_coe.not.mp hnot))

/-- Summability of $\ell \mapsto \binom{m}{|\ell|}\binom{n}{|\ell|} B_\ell(x) B_\ell(y)$ over all
$\ell \in \mathbb{N}_0^{d+1}$. -/
theorem summable_simplexDurrmeyerCompKernel_term (d m n : ℕ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    Summable fun l : Fin (d + 1) → ℕ ↦
      (m.choose (∑ i, l i) * n.choose (∑ i, l i) : ℝ) *
        simplexBernsteinEval d l x * simplexBernsteinEval d l y :=
  summable_of_ne_finset_zero fun _ hl ↦ compKernelTerm_eq_zero_of_notMem_biUnion x y hl

/-- Summability of $\ell \mapsto \binom{m}{|\ell|}_{\mathbb{R}} \binom{n}{|\ell|}_{\mathbb{R}}
B_\ell(x) B_\ell(y)$ over all $\ell \in \mathbb{N}_0^{d+1}$ using `Ring.choose`. -/
theorem summable_simplexDurrmeyerCompKernel_ringChoose_term (d m n : ℕ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    Summable fun l : Fin (d + 1) → ℕ ↦
      Ring.choose (m : ℝ) (∑ i, l i) * Ring.choose (n : ℝ) (∑ i, l i) *
        simplexBernsteinEval d l x * simplexBernsteinEval d l y := by
  have heq : (fun l : Fin (d + 1) → ℕ ↦
        Ring.choose (m : ℝ) (∑ i, l i) * Ring.choose (n : ℝ) (∑ i, l i) *
          simplexBernsteinEval d l x * simplexBernsteinEval d l y) =
      fun l : Fin (d + 1) → ℕ ↦
        (m.choose (∑ i, l i) * n.choose (∑ i, l i) : ℝ) *
          simplexBernsteinEval d l x * simplexBernsteinEval d l y := by
    ext l
    rw [ringChoose_natCast, ringChoose_natCast]
  rw [heq]
  exact summable_simplexDurrmeyerCompKernel_term d m n x y

/-- Exact `HasSum` evaluation of the diagonal Bernstein series over $\ell \in \mathbb{N}_0^{d+1}$
to the finite sum over $0 \le k \le \min(m, n)$ and $\ell \in \Lambda_k^d$. -/
theorem hasSum_simplexDurrmeyerCompKernel (d m n : ℕ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    HasSum (fun l : Fin (d + 1) → ℕ ↦
        (m.choose (∑ i, l i) * n.choose (∑ i, l i) : ℝ) *
          simplexBernsteinEval d l x * simplexBernsteinEval d l y)
      (∑ k ∈ Finset.range (min m n + 1), (m.choose k * n.choose k : ℝ) *
        ∑ l ∈ MvPolynomial.simplexIndex d k,
          simplexBernsteinEval d l x * simplexBernsteinEval d l y) := by
  have hfin :
      HasSum (fun l : Fin (d + 1) → ℕ ↦
          (m.choose (∑ i, l i) * n.choose (∑ i, l i) : ℝ) *
            simplexBernsteinEval d l x * simplexBernsteinEval d l y)
        (∑ l ∈ (Finset.range (min m n + 1)).biUnion (MvPolynomial.simplexIndex d),
          (m.choose (∑ i, l i) * n.choose (∑ i, l i) : ℝ) *
            simplexBernsteinEval d l x * simplexBernsteinEval d l y) :=
    hasSum_sum_of_ne_finset_zero fun l hl ↦
      compKernelTerm_eq_zero_of_notMem_biUnion (m := m) (n := n) x y hl
  have hbi :
      ∑ l ∈ (Finset.range (min m n + 1)).biUnion (MvPolynomial.simplexIndex d),
          (m.choose (∑ i, l i) * n.choose (∑ i, l i) : ℝ) *
            simplexBernsteinEval d l x * simplexBernsteinEval d l y =
        ∑ k ∈ Finset.range (min m n + 1), (m.choose k * n.choose k : ℝ) *
          ∑ l ∈ MvPolynomial.simplexIndex d k,
            simplexBernsteinEval d l x * simplexBernsteinEval d l y := by
    rw [Finset.sum_biUnion ((pairwiseDisjoint_simplexIndex d Set.univ).subset (Set.subset_univ _))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [MvPolynomial.mem_simplexIndex_iff.mp hl, mul_assoc]
  rwa [hbi] at hfin

/-- **Finite-sum diagonal representation of the multivariate composition kernel.**
For all $d, m, n \in \mathbb{N}$ and all $x, y \in \mathbb{R}^d$,
$$K_{m,n}(x, y) = \frac{(m + d)!(n + d)!}{(m + n + d)!}
  \sum_{k=0}^{\min(m, n)} \binom{m}{k}\binom{n}{k}
  \sum_{|\ell| = k} B_\ell(x) B_\ell(y).$$ -/
theorem simplexDurrmeyerCompKernel_eq_sum (d m n : ℕ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    simplexDurrmeyerCompKernel d m n x y =
      (((m + d).factorial * (n + d).factorial : ℝ) / ((m + n + d).factorial : ℝ)) *
        ∑ k ∈ Finset.range (min m n + 1), (m.choose k * n.choose k : ℝ) *
          ∑ l ∈ MvPolynomial.simplexIndex d k,
            simplexBernsteinEval d l x * simplexBernsteinEval d l y := by
  rw [simplexDurrmeyerCompKernel_eq_double_sum_factorial]
  congr 1
  let U : Finset (Fin (d + 1) → ℕ) :=
    (Finset.range (m + 1)).biUnion (MvPolynomial.simplexIndex d)
  have hstep1 :
      ∑ β ∈ MvPolynomial.simplexIndex d m,
          (1 / (∏ i, (β i).factorial : ℝ)) * simplexBernsteinEval d β x *
            ∑ α ∈ MvPolynomial.simplexIndex d n,
              simplexBernsteinEval d α y *
                ((∏ i, (α i + β i).factorial : ℝ) / (∏ i, (α i).factorial : ℝ)) =
        ∑ β ∈ MvPolynomial.simplexIndex d m,
          ∑ l ∈ U,
            (n.choose (∑ i, l i) : ℝ) * simplexBernsteinEval d l y *
              (simplexBernsteinEval d β x * ∏ i, ((β i).choose (l i) : ℝ)) := by
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    have hβsum := MvPolynomial.mem_simplexIndex_iff.mp hβ
    have hpβ_ne : (∏ i, (β i).factorial : ℝ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [sum_simplexBernsteinEval_mul_factorial_div, Finset.mul_sum]
    have hexpand :
        ∑ l ∈ Fintype.piFinset (fun i ↦ Finset.range (β i + 1)),
            (1 / (∏ i, (β i).factorial : ℝ)) * simplexBernsteinEval d β x *
              ((n.descFactorial (∑ i, l i) : ℝ) * (1 / ((∑ i, l i).factorial : ℝ)) *
                simplexBernsteinEval d l y * (∏ i, (β i).factorial : ℝ) *
                ∏ i, ((β i).choose (l i) : ℝ)) =
          ∑ l ∈ Fintype.piFinset (fun i ↦ Finset.range (β i + 1)),
            (n.choose (∑ i, l i) : ℝ) * simplexBernsteinEval d l y *
              (simplexBernsteinEval d β x * ∏ i, ((β i).choose (l i) : ℝ)) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hfac_ne : ((∑ i, l i).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      push_cast
      field_simp [hpβ_ne, hfac_ne]
    rw [hexpand]
    refine Finset.sum_subset (fun l hl ↦ ?_) (fun l _ hnot ↦ ?_)
    · rw [mem_biUnion_range_simplexIndex_iff]
      have hle : ∀ i, l i ≤ β i := fun i ↦
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hl i))
      exact hβsum ▸ Finset.sum_le_sum fun i _ ↦ hle i
    · simp only [Fintype.mem_piFinset, Finset.mem_range, not_forall, not_lt] at hnot
      rcases hnot with ⟨i, hi⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero, mul_zero]
      exact Nat.cast_eq_zero.mpr (Nat.choose_eq_zero_of_lt (Nat.lt_of_succ_le hi))
  rw [hstep1, Finset.sum_comm]
  have hstep2 :
      ∑ l ∈ U,
          ∑ β ∈ MvPolynomial.simplexIndex d m,
            (n.choose (∑ i, l i) : ℝ) * simplexBernsteinEval d l y *
              (simplexBernsteinEval d β x * ∏ i, ((β i).choose (l i) : ℝ)) =
        ∑ l ∈ U,
          (m.choose (∑ i, l i) * n.choose (∑ i, l i) : ℝ) *
            simplexBernsteinEval d l x * simplexBernsteinEval d l y := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.mul_sum, sum_simplexBernsteinEval_mul_prod_choose]
    ring
  rw [hstep2]
  dsimp only [U]
  rw [Finset.sum_biUnion ((pairwiseDisjoint_simplexIndex d Set.univ).subset (Set.subset_univ _))]
  have hstep3 :
      ∑ k ∈ Finset.range (m + 1),
          ∑ l ∈ MvPolynomial.simplexIndex d k,
            (m.choose (∑ i, l i) * n.choose (∑ i, l i) : ℝ) *
              simplexBernsteinEval d l x * simplexBernsteinEval d l y =
        ∑ k ∈ Finset.range (m + 1), (m.choose k * n.choose k : ℝ) *
          ∑ l ∈ MvPolynomial.simplexIndex d k,
            simplexBernsteinEval d l x * simplexBernsteinEval d l y := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [MvPolynomial.mem_simplexIndex_iff.mp hl, mul_assoc]
  rw [hstep3]
  symm
  refine Finset.sum_subset
    (Finset.range_mono (Nat.succ_le_succ (Nat.min_le_left m n))) fun k hk hnot ↦ ?_
  rw [Finset.mem_range] at hk hnot
  have hnk : n < k := by omega
  simp [Nat.choose_eq_zero_of_lt hnk]

/-- **Series representation of the multivariate composition kernel (`Nat.choose` form).**
For all $d, m, n \in \mathbb{N}$ and all $x, y \in \mathbb{R}^d$,
$$K_{m,n}(x, y) = \frac{(m + d)!(n + d)!}{(m + n + d)!}
  \sum_{\ell \ge 0} \binom{m}{|\ell|}\binom{n}{|\ell|} B_\ell(x) B_\ell(y).$$ -/
theorem simplexDurrmeyerCompKernel_eq_tsum (d m n : ℕ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    simplexDurrmeyerCompKernel d m n x y =
      (((m + d).factorial * (n + d).factorial : ℝ) / ((m + n + d).factorial : ℝ)) *
        ∑' l : Fin (d + 1) → ℕ,
          (m.choose (∑ i, l i) * n.choose (∑ i, l i) : ℝ) *
            simplexBernsteinEval d l x * simplexBernsteinEval d l y := by
  rw [simplexDurrmeyerCompKernel_eq_sum, (hasSum_simplexDurrmeyerCompKernel d m n x y).tsum_eq]

/-- **Series representation of the multivariate composition kernel (`Ring.choose` form).**
For all $d, m, n \in \mathbb{N}$ and all $x, y \in \mathbb{R}^d$,
$$K_{m,n}(x, y) = \frac{(m + d)!(n + d)!}{(m + n + d)!}
  \sum_{\ell \ge 0} \binom{m}{|\ell|}_{\mathbb{R}} \binom{n}{|\ell|}_{\mathbb{R}}
  B_\ell(x) B_\ell(y).$$ -/
theorem simplexDurrmeyerCompKernel_eq_tsum_ringChoose (d m n : ℕ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    simplexDurrmeyerCompKernel d m n x y =
      (((m + d).factorial * (n + d).factorial : ℝ) / ((m + n + d).factorial : ℝ)) *
        ∑' l : Fin (d + 1) → ℕ,
          Ring.choose (m : ℝ) (∑ i, l i) * Ring.choose (n : ℝ) (∑ i, l i) *
            simplexBernsteinEval d l x * simplexBernsteinEval d l y := by
  rw [simplexDurrmeyerCompKernel_eq_tsum]
  congr 2
  ext l
  rw [ringChoose_natCast, ringChoose_natCast]

/-! ### Part 2: Operator commutativity, linear-combination expansion, and $d = 2$ witness -/

/-- Degree-index symmetry $K_{m,n}(x, y) = K_{n,m}(x, y)$ for all $x, y \in \mathbb{R}^d$. -/
theorem simplexDurrmeyerCompKernel_comm (d m n : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    simplexDurrmeyerCompKernel d m n x y = simplexDurrmeyerCompKernel d n m x y := by
  rw [simplexDurrmeyerCompKernel_eq_sum, simplexDurrmeyerCompKernel_eq_sum, Nat.min_comm m n,
    add_comm m n]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring

/-- Spatial argument symmetry $K_{m,n}(x, y) = K_{m,n}(y, x)$ for all $x, y \in \mathbb{R}^d$. -/
theorem simplexDurrmeyerCompKernel_symm (d m n : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    simplexDurrmeyerCompKernel d m n x y = simplexDurrmeyerCompKernel d m n y x := by
  rw [simplexDurrmeyerCompKernel_eq_sum, simplexDurrmeyerCompKernel_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _

/-- Commutativity $(M_m \circ M_n) f = (M_n \circ M_m) f$ on $\mathbb{R}^d$ for every
$f \in L^1(\mathbb{S}^d)$. -/
theorem simplexDurrmeyerOp_comp_comm {d m n : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IntegrableOn f (TauCeti.fullSimplex d) volume)
    (x : EuclideanSpace ℝ (Fin d)) :
    simplexDurrmeyerOp d m (simplexDurrmeyerOp d n f) x =
      simplexDurrmeyerOp d n (simplexDurrmeyerOp d m f) x := by
  rw [simplexDurrmeyerOp_comp_apply hf, simplexDurrmeyerOp_comp_apply hf]
  simp_rw [simplexDurrmeyerCompKernel_comm]

/-- Decomposition of $M_m \circ M_n$ on $L^1(\mathbb{S}^d)$ as an explicit linear combination of
the operators $M_0, \dots, M_{\min(m, n)}$ themselves. -/
theorem simplexDurrmeyerOp_comp_eq_sum {d m n : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IntegrableOn f (TauCeti.fullSimplex d) volume)
    (x : EuclideanSpace ℝ (Fin d)) :
    simplexDurrmeyerOp d m (simplexDurrmeyerOp d n f) x =
      (((m + d).factorial * (n + d).factorial : ℝ) / ((m + n + d).factorial : ℝ)) *
        ∑ k ∈ Finset.range (min m n + 1),
          ((m.choose k * n.choose k : ℝ) *
            ((k.factorial : ℝ) / ((k + d).factorial : ℝ))) *
            simplexDurrmeyerOp d k f x := by
  have hK : IsCompact (TauCeti.fullSimplex d) := TauCeti.isCompact_fullSimplex d
  rw [simplexDurrmeyerOp_comp_apply hf]
  have hker : ∀ y : EuclideanSpace ℝ (Fin d),
      f y * simplexDurrmeyerCompKernel d m n x y =
        (((m + d).factorial * (n + d).factorial : ℝ) / ((m + n + d).factorial : ℝ)) *
          ∑ k ∈ Finset.range (min m n + 1),
            ((m.choose k * n.choose k : ℝ) *
              ((k.factorial : ℝ) / ((k + d).factorial : ℝ))) *
              (f y * simplexDurrmeyerKernel d k x y) := by
    intro y
    rw [simplexDurrmeyerCompKernel_eq_sum, mul_left_comm (f y), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hkd_ne : ((k + d).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hk_ne : (k.factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hsum_k :
        ∑ l ∈ MvPolynomial.simplexIndex d k,
            simplexBernsteinEval d l x * simplexBernsteinEval d l y =
          ((k.factorial : ℝ) / ((k + d).factorial : ℝ)) * simplexDurrmeyerKernel d k x y := by
      rw [simplexDurrmeyerKernel_eq_factorial]
      field_simp [hk_ne, hkd_ne]
    rw [hsum_k]
    ring
  simp_rw [hker]
  rw [integral_const_mul]
  congr 1
  have hint : ∀ k ∈ Finset.range (min m n + 1),
      IntegrableOn (fun y ↦
        ((m.choose k * n.choose k : ℝ) *
          ((k.factorial : ℝ) / ((k + d).factorial : ℝ))) *
          (f y * simplexDurrmeyerKernel d k x y))
        (TauCeti.fullSimplex d) volume := fun k _ ↦ by
    have heq : (fun y ↦
        ((m.choose k * n.choose k : ℝ) *
          ((k.factorial : ℝ) / ((k + d).factorial : ℝ))) *
          (f y * simplexDurrmeyerKernel d k x y)) =
        fun y ↦ f y * (((m.choose k * n.choose k : ℝ) *
          ((k.factorial : ℝ) / ((k + d).factorial : ℝ))) *
          simplexDurrmeyerKernel d k x y) := by
      ext y; ring
    rw [heq]
    exact hf.mul_continuousOn
      (continuous_const.mul (continuous_simplexDurrmeyerKernel_right d k x)).continuousOn hK
  rw [integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, ← simplexDurrmeyerOp_eq_setIntegral hf]

private lemma simplexBernsteinEval_at_zero (d : ℕ) (l : Fin (d + 1) → ℕ) :
    simplexBernsteinEval d l 0 = if ∀ i : Fin d, l i.succ = 0 then 1 else 0 := by
  split_ifs with hall
  · have hl : l = Pi.single 0 (l 0) := by
      ext j
      cases j using Fin.cases with
      | zero => simp
      | succ i => simp [hall i]
    rw [simplexBernsteinEval_def, hl, Nat.multinomial_single, Nat.cast_one, one_mul,
      Fin.prod_univ_succ]
    simp
  · push Not at hall
    rcases hall with ⟨i, hi⟩
    rw [simplexBernsteinEval_def, Finset.prod_eq_zero (Finset.mem_univ i.succ), mul_zero]
    rw [barycentricCoords_succ]
    exact zero_pow hi

/-- Exact value of the composition kernel at the origin $0 \in \mathbb{R}^d$:
$K_{m,n}(0, 0) = \frac{(m + d)!(n + d)!}{(m + n + d)!}
\sum_{k=0}^{\min(m, n)} \binom{m}{k}\binom{n}{k}$. -/
theorem simplexDurrmeyerCompKernel_zero (d m n : ℕ) :
    simplexDurrmeyerCompKernel d m n 0 0 =
      (((m + d).factorial * (n + d).factorial : ℝ) / ((m + n + d).factorial : ℝ)) *
        ∑ k ∈ Finset.range (min m n + 1), (m.choose k * n.choose k : ℝ) := by
  rw [simplexDurrmeyerCompKernel_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsq : ∑ l ∈ MvPolynomial.simplexIndex d k,
      simplexBernsteinEval d l 0 * simplexBernsteinEval d l 0 = 1 := by
    have hidem : ∀ l ∈ MvPolynomial.simplexIndex d k,
        simplexBernsteinEval d l 0 * simplexBernsteinEval d l 0 =
          simplexBernsteinEval d l 0 := fun l _ ↦ by
      rw [simplexBernsteinEval_at_zero]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hidem, sum_simplexBernsteinEval]
  rw [hsq, mul_one]

/-- Explicit interior point $(1/4, 1/3) \in \mathbb{S}^2$ on the 2-dimensional standard simplex. -/
noncomputable def witnessPoint2D : EuclideanSpace ℝ (Fin 2) :=
  toLp 2 (Fin.cons (1 / 4 : ℝ) (Fin.cons (1 / 3 : ℝ) Fin.elim0))

/-- Definitional formula for `witnessPoint2D`. -/
theorem witnessPoint2D_def :
    witnessPoint2D = toLp 2 (Fin.cons (1 / 4 : ℝ) (Fin.cons (1 / 3 : ℝ) Fin.elim0)) := rfl

/-- First coordinate of `witnessPoint2D`. -/
@[simp, grind =]
theorem witnessPoint2D_zero : witnessPoint2D 0 = 1 / 4 := rfl

/-- Second coordinate of `witnessPoint2D`. -/
@[simp, grind =]
theorem witnessPoint2D_one : witnessPoint2D 1 = 1 / 3 := rfl

/-- `witnessPoint2D` belongs to the 2-dimensional simplex `TauCeti.fullSimplex 2`. -/
theorem witnessPoint2D_mem_fullSimplex : witnessPoint2D ∈ TauCeti.fullSimplex 2 := by
  rw [TauCeti.mem_fullSimplex_iff, Fin.forall_fin_two, Fin.sum_univ_two, witnessPoint2D_zero,
    witnessPoint2D_one]
  norm_num

/-- All three barycentric coordinates $(5/12, 1/4, 1/3)$ of `witnessPoint2D` are strictly
positive, placing it in the strict interior of $\mathbb{S}^2$. -/
theorem barycentricCoords_witnessPoint2D_pos (i : Fin 3) :
    0 < barycentricCoords witnessPoint2D i := by
  cases i using Fin.cases with
  | zero =>
    rw [barycentricCoords_zero, Fin.sum_univ_two, witnessPoint2D_zero, witnessPoint2D_one]
    norm_num
  | succ j =>
    rw [barycentricCoords_succ]
    fin_cases j <;> simp

/-- Non-constant affine test function $f(x_1, x_2) = x_1 + 2 x_2$ on $\mathbb{R}^2$. -/
def witnessFunc2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x 0 + 2 * x 1

/-- Definitional formula for `witnessFunc2D`. -/
theorem witnessFunc2D_def (x : EuclideanSpace ℝ (Fin 2)) :
    witnessFunc2D x = x 0 + 2 * x 1 := rfl

/-- Pointwise evaluation of `witnessFunc2D`. -/
@[simp, grind =]
theorem witnessFunc2D_apply (x : EuclideanSpace ℝ (Fin 2)) :
    witnessFunc2D x = x 0 + 2 * x 1 := rfl

/-- Non-constancy witness for `witnessFunc2D` on `TauCeti.fullSimplex 2`. -/
theorem witnessFunc2D_ne_const : witnessFunc2D 0 ≠ witnessFunc2D witnessPoint2D := by
  norm_num [witnessFunc2D_apply]

/-- Integrability of `witnessFunc2D` on `TauCeti.fullSimplex 2`. -/
theorem integrableOn_witnessFunc2D :
    IntegrableOn witnessFunc2D (TauCeti.fullSimplex 2) volume := by
  have hcont : Continuous witnessFunc2D :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.add
      (continuous_const.mul
        (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous)
  exact integrableOn_fullSimplex_of_continuousOn hcont.continuousOn

/-- Strict positivity $K_{2, 1}(p, p) > 0$ of the 2-dimensional composition kernel at the interior
point `witnessPoint2D`. -/
theorem simplexDurrmeyerCompKernel_two_two_one_witnessPoint2D_pos :
    0 < simplexDurrmeyerCompKernel 2 2 1 witnessPoint2D witnessPoint2D := by
  rw [simplexDurrmeyerCompKernel_eq_sum]
  refine mul_pos (by norm_num [Nat.factorial]) ?_
  refine Finset.sum_pos' (fun k _ ↦ mul_nonneg (by positivity)
    (Finset.sum_nonneg fun l _ ↦ mul_nonneg
      (simplexBernsteinEval_nonneg l witnessPoint2D_mem_fullSimplex)
      (simplexBernsteinEval_nonneg l witnessPoint2D_mem_fullSimplex))) ?_
  refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
  have h0 : (0 : Fin 3 → ℕ) ∈ MvPolynomial.simplexIndex 2 0 := by
    rw [MvPolynomial.mem_simplexIndex_iff]; simp
  refine mul_pos (by norm_num) (Finset.sum_pos' (fun l _ ↦ mul_nonneg
    (simplexBernsteinEval_nonneg l witnessPoint2D_mem_fullSimplex)
    (simplexBernsteinEval_nonneg l witnessPoint2D_mem_fullSimplex)) ⟨0, h0, ?_⟩)
  simp

/-- Exact rational benchmark $K_{2, 1}(0, 0) = \frac{18}{5}$ in dimension $d = 2$ for degrees
$m = 2, n = 1$. -/
theorem simplexDurrmeyerCompKernel_two_two_one_zero :
    simplexDurrmeyerCompKernel 2 2 1 0 0 = 18 / 5 := by
  rw [simplexDurrmeyerCompKernel_zero]
  norm_num [Finset.sum_range_succ, Nat.factorial, Nat.choose]

/-- Non-degenerate $d = 2$ instantiation of operator commutativity
$(M_2 \circ M_1) f(p) = (M_1 \circ M_2) f(p)$ on `witnessFunc2D` at `witnessPoint2D`. -/
theorem simplexDurrmeyerOp_comp_comm_witness2D :
    simplexDurrmeyerOp 2 2 (simplexDurrmeyerOp 2 1 witnessFunc2D) witnessPoint2D =
      simplexDurrmeyerOp 2 1 (simplexDurrmeyerOp 2 2 witnessFunc2D) witnessPoint2D :=
  simplexDurrmeyerOp_comp_comm integrableOn_witnessFunc2D witnessPoint2D

end Papers.arxiv_2512_17297
