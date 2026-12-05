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

public import PaperLib.Analysis.Approximation.SimplexBernstein.SimplexOperator
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.RingTheory.Binomial
public import TauCeti.Geometry.Convex.FullSimplex

import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Standard Simplex Barycentric Coordinates, Multinomials, and Multivariate Bernstein Basis

This module formalizes the geometric and combinatorial primitives on the standard simplex
$\mathbb{S}^d \subset \mathbb{R}^d$ (`TauCeti.fullSimplex d`) from Section 2 of Abel, Acu,
Heilmann, and Rașa (`arXiv:2512.17297`):

- **Simplex characterization and barycentric coordinates**: coordinatewise bounds
  $0 \le x_1, \dots, x_d \le 1$, $\sum_{i=1}^d x_i \le 1$ characterizing `TauCeti.fullSimplex d`,
  the barycentric map $\mathbf{x} = (1 - \sum_{i=1}^d x_i, x_1, \dots, x_d)$, unit-sum identity
  across all of $\mathbb{R}^d$, continuity, and bridges to `MvPolynomial.simplexDomain` and
  `TauCeti.fullSimplexEquivStdSimplex`.
- **Integer-indexed multinomials and real binomial coefficients**: extension of multinomial
  coefficients to $\mathbb{Z}^k$ vanishing when any component is negative (`intMultinomial`), and
  real falling-product and natural-cast specializations for `Ring.choose`.
- **Multivariate Bernstein basis polynomials**: evaluation $B_\alpha(x) = \binom{|\alpha|}{\alpha}
  \mathbf{x}^\alpha$ on $\mathbb{R}^d$, factorial identities, nonnegativity on $\mathbb{S}^d$,
  partition of unity $\sum_{|\alpha| = n} B_\alpha(x) = 1$ on all of $\mathbb{R}^d$, and the basis
  product formula.

## Main declarations

- `Papers.«arxiv-2512.17297».mem_fullSimplex_iff_bounds`,
  `Papers.«arxiv-2512.17297».barycentricCoords`,
  `Papers.«arxiv-2512.17297».barycentricCoords_def`,
  `Papers.«arxiv-2512.17297».barycentricCoords_zero`,
  `Papers.«arxiv-2512.17297».barycentricCoords_succ`,
  `Papers.«arxiv-2512.17297».sum_barycentricCoords`,
  `Papers.«arxiv-2512.17297».continuous_barycentricCoords`,
  `Papers.«arxiv-2512.17297».barycentricCoords_mem_simplexDomain_iff`,
  `Papers.«arxiv-2512.17297».fullSimplexEquivStdSimplex_weights_eq_barycentricCoords`,
  `Papers.«arxiv-2512.17297».coe_weights_fullSimplexEquivStdSimplex`.
- `Papers.«arxiv-2512.17297».intMultinomial`,
  `Papers.«arxiv-2512.17297».intMultinomial_def`,
  `Papers.«arxiv-2512.17297».intMultinomial_natCast`,
  `Papers.«arxiv-2512.17297».intMultinomial_of_exists_neg`,
  `Papers.«arxiv-2512.17297».intMultinomial_eq_zero_iff`,
  `Papers.«arxiv-2512.17297».intMultinomial_pos_iff`,
  `Papers.«arxiv-2512.17297».intMultinomial_sub_of_le`,
  `Papers.«arxiv-2512.17297».intMultinomial_mul_prod_factorial`,
  `Papers.«arxiv-2512.17297».ringChoose_real_zero`,
  `Papers.«arxiv-2512.17297».ringChoose_real_eq_prod_div_factorial`,
  `Papers.«arxiv-2512.17297».ringChoose_natCast`.
- `Papers.«arxiv-2512.17297».simplexBernsteinEval`,
  `Papers.«arxiv-2512.17297».simplexBernsteinEval_def`,
  `Papers.«arxiv-2512.17297».simplexBernsteinEval_zero`,
  `Papers.«arxiv-2512.17297».simplexBernsteinEval_eq_eval_simplexBernsteinBasis`,
  `Papers.«arxiv-2512.17297».factorial_prod_mul_simplexBernsteinEval`,
  `Papers.«arxiv-2512.17297».simplexBernsteinEval_eq_factorial_div`,
  `Papers.«arxiv-2512.17297».continuous_simplexBernsteinEval`,
  `Papers.«arxiv-2512.17297».integrableOn_simplexBernsteinEval`,
  `Papers.«arxiv-2512.17297».simplexBernsteinEval_nonneg`,
  `Papers.«arxiv-2512.17297».sum_simplexBernsteinEval`,
  `Papers.«arxiv-2512.17297».simplexBernsteinEval_mul`.

## Source correspondence

- `AAHR-Kernel-representations-multivariate-arXiv.tex`
  (`arXiv:2512.17297`), Section 2 (`Notation`, lines 207–244): standard simplex $\mathbb{S}^d$,
  barycentric coordinates $\mathbf{x} = (x_0, x_1, \dots, x_d)$, integer-indexed multinomial
  coefficients $\binom{|\beta|}{\beta}$, real binomial coefficients $\binom{s}{m}$, and
  $d$-variate Bernstein basis polynomials $B_\alpha(x)$.
-/

@[expose] public section

namespace Papers.arxiv_2512_17297

open MeasureTheory Set WithLp
open scoped BigOperators Polynomial

/-! ### Part 1: Standard simplex characterization and barycentric coordinates -/

/-- A point $x \in \mathbb{R}^d$ lies in `TauCeti.fullSimplex d` if and only if every coordinate
lies in $[0, 1]$ and $\sum_{i=1}^d x_i \le 1$. -/
theorem mem_fullSimplex_iff_bounds {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ TauCeti.fullSimplex d ↔ (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∑ i, x i ≤ 1 := by
  rw [TauCeti.mem_fullSimplex_iff]
  constructor
  · rintro ⟨hx0, hsum⟩
    refine ⟨fun i ↦ ⟨hx0 i, ?_⟩, hsum⟩
    exact (Finset.single_le_sum (fun j _ ↦ hx0 j) (Finset.mem_univ i)).trans hsum
  · rintro ⟨hx, hsum⟩
    exact ⟨fun i ↦ (hx i).1, hsum⟩

/-- Barycentric coordinate vector $\mathbf{x} = (1 - \sum_i x_i, x_1, \dots, x_d) \in
\mathbb{R}^{d+1}$ associated with $x \in \mathbb{R}^d$. -/
noncomputable def barycentricCoords {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : Fin (d + 1) → ℝ :=
  Fin.cons (1 - ∑ i, x i) fun i ↦ x i

/-- Definitional formula for `barycentricCoords`. -/
theorem barycentricCoords_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    barycentricCoords x = Fin.cons (1 - ∑ i, x i) fun i ↦ x i := rfl

/-- Zeroth barycentric coordinate $x_0 = 1 - \sum_{i=1}^d x_i$. -/
@[simp, grind =]
theorem barycentricCoords_zero {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    barycentricCoords x 0 = 1 - ∑ i, x i := rfl

/-- Positive-index barycentric coordinate $x_{i+1} = x_i$. -/
@[simp, grind =]
theorem barycentricCoords_succ {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    barycentricCoords x i.succ = x i := rfl

/-- The barycentric coordinates of every $x \in \mathbb{R}^d$ sum to $1$. -/
@[simp]
theorem sum_barycentricCoords {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ∑ i, barycentricCoords x i = 1 := by
  rw [Fin.sum_univ_succ, barycentricCoords_zero]
  simp

/-- Continuity of `barycentricCoords` on $\mathbb{R}^d$. -/
@[fun_prop]
theorem continuous_barycentricCoords {d : ℕ} :
    Continuous (barycentricCoords (d := d)) := by
  refine continuous_pi fun i ↦ ?_
  cases i using Fin.cases with
  | zero =>
    simp only [barycentricCoords_zero]
    exact continuous_const.sub (continuous_finsetSum _ fun j _ ↦
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous)
  | succ j =>
    simp only [barycentricCoords_succ]
    exact (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous

/-- `barycentricCoords x` belongs to `MvPolynomial.simplexDomain d` if and only if
$x \in \mathrm{fullSimplex}(d)$. -/
@[grind =]
theorem barycentricCoords_mem_simplexDomain_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    barycentricCoords x ∈ MvPolynomial.simplexDomain d ↔ x ∈ TauCeti.fullSimplex d := by
  rw [MvPolynomial.mem_simplexDomain_iff, TauCeti.mem_fullSimplex_iff, sum_barycentricCoords,
    Fin.forall_fin_succ, barycentricCoords_zero, sub_nonneg]
  simp [and_comm]

/-- Pointwise agreement between the barycentric weights of `TauCeti.fullSimplexEquivStdSimplex`
and `barycentricCoords`. -/
theorem fullSimplexEquivStdSimplex_weights_eq_barycentricCoords {d : ℕ}
    (x : TauCeti.fullSimplex d) (i : Fin (d + 1)) :
    (TauCeti.fullSimplexEquivStdSimplex d x).weights i = barycentricCoords x.val i := by
  cases i using Fin.cases <;> simp

/-- Function-level agreement between the barycentric weight map of
`TauCeti.fullSimplexEquivStdSimplex` and `barycentricCoords`. -/
theorem coe_weights_fullSimplexEquivStdSimplex {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ TauCeti.fullSimplex d) :
    ((TauCeti.fullSimplexEquivStdSimplex d ⟨x, hx⟩).weights : Fin (d + 1) → ℝ) =
      barycentricCoords x := by
  ext i
  exact fullSimplexEquivStdSimplex_weights_eq_barycentricCoords ⟨x, hx⟩ i

/-! ### Part 2: Integer-indexed multinomials and real binomial coefficients -/

/-- Integer-indexed multinomial coefficient $\binom{|\beta|}{\beta}$, equal to $|\beta|! / \beta!$
when $\beta \in \mathbb{N}_0^k$ and $0$ when at least one entry $\beta_i < 0$. -/
def intMultinomial {k : ℕ} (β : Fin k → ℤ) : ℕ :=
  if ∀ i, 0 ≤ β i then Nat.multinomial Finset.univ (fun i ↦ (β i).toNat) else 0

/-- Definitional formula for `intMultinomial`. -/
theorem intMultinomial_def {k : ℕ} (β : Fin k → ℤ) :
    intMultinomial β =
      if ∀ i, 0 ≤ β i then Nat.multinomial Finset.univ (fun i ↦ (β i).toNat) else 0 := rfl

/-- On nonnegative integer multi-indices, `intMultinomial` agrees with `Nat.multinomial`. -/
@[simp]
theorem intMultinomial_natCast {k : ℕ} (α : Fin k → ℕ) :
    intMultinomial (fun i ↦ (α i : ℤ)) = Nat.multinomial Finset.univ α := by
  simp [intMultinomial_def]

/-- `intMultinomial β` vanishes whenever at least one component of $\beta$ is negative. -/
theorem intMultinomial_of_exists_neg {k : ℕ} {β : Fin k → ℤ} (h : ∃ i, β i < 0) :
    intMultinomial β = 0 := by
  rcases h with ⟨i, hi⟩
  have hnot : ¬ ∀ j, 0 ≤ β j := fun hall ↦ hi.not_ge (hall i)
  simp [intMultinomial_def, hnot]

/-- `intMultinomial β` equals zero if and only if some component of $\beta$ is negative. -/
@[simp, grind =]
theorem intMultinomial_eq_zero_iff {k : ℕ} {β : Fin k → ℤ} :
    intMultinomial β = 0 ↔ ∃ i, β i < 0 := by
  constructor
  · intro h0
    by_contra hneg
    push Not at hneg
    rw [intMultinomial_def, ite_eq_left hneg] at h0
    exact (Nat.multinomial_pos Finset.univ _).ne' h0
  · exact intMultinomial_of_exists_neg

/-- `intMultinomial β` is strictly positive if and only if all components of $\beta$ are
nonnegative. -/
@[simp, grind =]
theorem intMultinomial_pos_iff {k : ℕ} {β : Fin k → ℤ} :
    0 < intMultinomial β ↔ ∀ i, 0 ≤ β i := by
  rw [Nat.pos_iff_ne_zero, ne_eq, intMultinomial_eq_zero_iff]
  push Not
  rfl

/-- For natural multi-indices with $\ell \le \beta$ coordinatewise, `intMultinomial` on the
integer difference agrees with `Nat.multinomial Finset.univ (β - ℓ)`. -/
theorem intMultinomial_sub_of_le {k : ℕ} {β ℓ : Fin k → ℕ} (h : ∀ i, ℓ i ≤ β i) :
    intMultinomial (fun i ↦ (β i : ℤ) - (ℓ i : ℤ)) = Nat.multinomial Finset.univ (β - ℓ) := by
  have hcast : (fun i ↦ (β i : ℤ) - (ℓ i : ℤ)) = fun i ↦ (((β - ℓ) i : ℕ) : ℤ) := by
    ext i
    simp [Pi.sub_apply, Int.ofNat_sub (h i)]
  rw [hcast, intMultinomial_natCast]

/-- Factorial clearing identity $\binom{|\alpha|}{\alpha} \prod_i \alpha_i! = (|\alpha|)!$. -/
theorem intMultinomial_mul_prod_factorial {k : ℕ} (α : Fin k → ℕ) :
    intMultinomial (fun i ↦ (α i : ℤ)) * ∏ i, (α i).factorial = (∑ i, α i).factorial := by
  rw [intMultinomial_natCast, mul_comm, Nat.multinomial_spec]

private lemma descPochhammer_int_smeval_real (s : ℝ) (m : ℕ) :
    (descPochhammer ℤ m).smeval s = ∏ j ∈ Finset.range m, (s - (j : ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, Polynomial.smeval_sub,
      Polynomial.smeval_X, Polynomial.smeval_natCast, pow_one, pow_zero, nsmul_one,
      Finset.prod_range_succ]

/-- Real binomial coefficient at lower index $0$: $\binom{s}{0} = 1$ for every $s \in \mathbb{R}$.
-/
theorem ringChoose_real_zero (s : ℝ) : Ring.choose s 0 = 1 :=
  Ring.choose_zero_right s

/-- Falling-product representation $\binom{s}{m} = \frac{\prod_{j=0}^{m-1} (s - j)}{m!}$ for
$s \in \mathbb{R}$ and $m \in \mathbb{N}$. -/
theorem ringChoose_real_eq_prod_div_factorial (s : ℝ) (m : ℕ) :
    Ring.choose s m = (∏ j ∈ Finset.range m, (s - (j : ℝ))) / (m.factorial : ℝ) := by
  rw [Ring.choose_eq_smul, descPochhammer_int_smeval_real, smul_eq_mul, inv_mul_eq_div]

/-- Compatibility of `Ring.choose` on $\mathbb{R}$ with `Nat.choose` on natural upper arguments. -/
theorem ringChoose_natCast (n m : ℕ) : Ring.choose (n : ℝ) m = (n.choose m : ℝ) :=
  Ring.choose_natCast n m

/-! ### Part 3: Multivariate Bernstein basis polynomials on $\mathbb{R}^d$ -/

/-- The $d$-variate Bernstein basis polynomial $B_\alpha(x) = \binom{|\alpha|}{\alpha}
\mathbf{x}^\alpha$ evaluated at $x \in \mathbb{R}^d$ via barycentric coordinates. -/
noncomputable def simplexBernsteinEval (d : ℕ) (α : Fin (d + 1) → ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Nat.multinomial Finset.univ α : ℝ) * ∏ i, barycentricCoords x i ^ α i

/-- Definitional formula for `simplexBernsteinEval`. -/
theorem simplexBernsteinEval_def (d : ℕ) (α : Fin (d + 1) → ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    simplexBernsteinEval d α x =
      (Nat.multinomial Finset.univ α : ℝ) * ∏ i, barycentricCoords x i ^ α i := rfl

/-- At the zero multi-index, $B_0(x) = 1$ for every $x \in \mathbb{R}^d$. -/
@[simp, grind =]
theorem simplexBernsteinEval_zero (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    simplexBernsteinEval d 0 x = 1 := by
  rw [simplexBernsteinEval_def]
  simp [Nat.multinomial]

/-- Bridge between `simplexBernsteinEval` and `MvPolynomial.simplexBernsteinBasis` evaluated at
`barycentricCoords x`. -/
theorem simplexBernsteinEval_eq_eval_simplexBernsteinBasis (d n : ℕ) (α : Fin (d + 1) → ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    simplexBernsteinEval d α x =
      MvPolynomial.eval (barycentricCoords x) (MvPolynomial.simplexBernsteinBasis d n α) := by
  rw [simplexBernsteinEval_def, MvPolynomial.eval_simplexBernsteinBasis]

/-- Factorial clearing identity $(\prod_i \alpha_i!) B_\alpha(x) = (|\alpha|)! \mathbf{x}^\alpha$.
-/
theorem factorial_prod_mul_simplexBernsteinEval (d : ℕ) (α : Fin (d + 1) → ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (∏ i, (α i).factorial : ℝ) * simplexBernsteinEval d α x =
      ((∑ i, α i).factorial : ℝ) * ∏ i, barycentricCoords x i ^ α i := by
  rw [simplexBernsteinEval_def, ← mul_assoc]
  congr 1
  exact_mod_cast Nat.multinomial_spec Finset.univ α

/-- Factorial quotient formula $B_\alpha(x) = \frac{(|\alpha|)!}{\prod_i \alpha_i!}
\mathbf{x}^\alpha$. -/
theorem simplexBernsteinEval_eq_factorial_div (d : ℕ) (α : Fin (d + 1) → ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    simplexBernsteinEval d α x =
      (((∑ i, α i).factorial : ℝ) / (∏ i, (α i).factorial : ℝ)) *
        ∏ i, barycentricCoords x i ^ α i := by
  have hpos : (∏ i, (α i).factorial : ℝ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [div_mul_eq_mul_div, eq_div_iff hpos, mul_comm, factorial_prod_mul_simplexBernsteinEval]

/-- Continuity of `simplexBernsteinEval d α` on $\mathbb{R}^d$. -/
@[fun_prop]
theorem continuous_simplexBernsteinEval (d : ℕ) (α : Fin (d + 1) → ℕ) :
    Continuous (simplexBernsteinEval d α) :=
  continuous_const.mul (continuous_finsetProd _ fun i _ ↦
    ((continuous_apply i).comp continuous_barycentricCoords).pow (α i))

/-- Integrability of `simplexBernsteinEval d α` on `TauCeti.fullSimplex d`. -/
theorem integrableOn_simplexBernsteinEval (d : ℕ) (α : Fin (d + 1) → ℕ) :
    IntegrableOn (simplexBernsteinEval d α) (TauCeti.fullSimplex d) volume :=
  (continuous_simplexBernsteinEval d α).continuousOn.integrableOn_compact
    (TauCeti.isCompact_fullSimplex d)

/-- Nonnegativity of $B_\alpha(x)$ for $x \in \mathrm{fullSimplex}(d)$. -/
theorem simplexBernsteinEval_nonneg {d : ℕ} (α : Fin (d + 1) → ℕ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ TauCeti.fullSimplex d) :
    0 ≤ simplexBernsteinEval d α x := by
  rw [simplexBernsteinEval_eq_eval_simplexBernsteinBasis d 0]
  exact MvPolynomial.eval_simplexBernsteinBasis_nonneg α
    (barycentricCoords_mem_simplexDomain_iff.mpr hx)

/-- Partition of unity $\sum_{|\alpha| = n} B_\alpha(x) = 1$ on all of $\mathbb{R}^d$. -/
@[simp]
theorem sum_simplexBernsteinEval (d n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ∑ α ∈ MvPolynomial.simplexIndex d n, simplexBernsteinEval d α x = 1 := by
  simp_rw [simplexBernsteinEval_def]
  rw [MvPolynomial.simplexIndex_eq_piAntidiag, ← Finset.sum_pow_eq_sum_piAntidiag,
    sum_barycentricCoords, one_pow]

/-- Pointwise product identity for multivariate Bernstein basis polynomials on $\mathbb{R}^d$. -/
theorem simplexBernsteinEval_mul (d : ℕ) (α β : Fin (d + 1) → ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    simplexBernsteinEval d α x * simplexBernsteinEval d β x =
      ((Nat.multinomial Finset.univ α * Nat.multinomial Finset.univ β : ℝ) /
        (Nat.multinomial Finset.univ (α + β) : ℝ)) * simplexBernsteinEval d (α + β) x := by
  have hne : (Nat.multinomial Finset.univ (α + β) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.multinomial_pos Finset.univ (α + β)).ne'
  have hpow : (∏ i, barycentricCoords x i ^ α i) * (∏ i, barycentricCoords x i ^ β i) =
      ∏ i, barycentricCoords x i ^ (α + β) i := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ (pow_add _ (α i) (β i)).symm
  rw [simplexBernsteinEval_def, simplexBernsteinEval_def, simplexBernsteinEval_def,
    mul_mul_mul_comm, hpow]
  field_simp [hne]

end Papers.arxiv_2512_17297
