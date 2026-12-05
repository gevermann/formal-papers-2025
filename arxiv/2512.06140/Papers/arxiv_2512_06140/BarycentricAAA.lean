module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobin A. Driscoll,
   "RationalFunctionApproximation.jl: Rational Approximation On Discrete and Continuous
   Domains", arXiv:2512.06140, https://arxiv.org/abs/2512.06140. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.BarycentricRational
public import PaperLib.NumericalAnalysis.Approximation.BarycentricLagrange
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Order.Filter.Finite
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Barycentric Rational Interpolation and the AAA Algorithm

This module formalizes under standard Lean axioms the mathematical foundations of barycentric
rational interpolation and the Adaptive Antoulas--Anderson (AAA) algorithm from Tobin A. Driscoll,
*RationalFunctionApproximation.jl: Rational Approximation On Discrete and Continuous Domains*
(`arXiv:2512.06140v1`).

## Main declarations

* `Papers.arxiv_2512_06140.barycentricRatFunc`, `barycentricClearedNum`, `barycentricClearedDen`,
  `barycentricRatFunc_eq_algebraMap_div`: barycentric rational function and cleared polynomials.
* `Papers.arxiv_2512_06140.barycentricRatFunc_smul`, `barycentricEval_smul`,
  `barycentricEval_eq_ratFunc_eval`, `barycentricEval_node_and_removable_singularity`:
  weight-scaling invariance, bridge to `Complex.barycentricEval`, and removable-singularity limit.
* `Papers.arxiv_2512_06140.degree_num_barycentricRatFunc_le`,
  `degree_denom_barycentricRatFunc_le`, `degree_num_denom_barycentricRatFunc_eq`,
  `barycentric_degree_two_nodes_counterexample`: sharp `(n - 1, n - 1)` degree bounds, generic
  exact rational type, and 2-node complex counterexample to degree `n`.
* `Papers.arxiv_2512_06140.barycentricRatFunc_lagrangeWeight_smul`,
  `barycentricEval_lagrangeWeight_smul`: reduction to `Lagrange.interpolate Finset.univ z y` under
  nonzero scalar multiples of `Lagrange.barycentricWeight`.
* `Papers.arxiv_2512_06140.aaaLinearizedResidual`, `aaaLoewnerMatrix`, `aaaLoewnerMatrix_mulVec`,
  `exists_unit_least_singularValue_matrix`, `isLeast_norm_toEuclideanLin_iff`,
  `aaaLoewnerMatrix_least_singularVector_iff`: linearized residual, Loewner matrix, and
  least-significant right singular vector characterization.
* `Papers.arxiv_2512_06140.isRoot_denom_barycentricRatFunc_iff_det_arrowheadMatrix`,
  `isRoot_denom_barycentricRatFunc_iff_of_notMem_range`,
  `isRoot_num_barycentricRatFunc_iff_det_arrowheadMatrix`,
  `isRoot_num_barycentricRatFunc_iff_of_notMem_range`,
  `tendsto_sub_mul_barycentricEval_of_simple_pole`: generalized arrowhead eigenvalue pole and root
  characterizations, and simple-pole residue formula.
* `Papers.arxiv_2512_06140.differentiableOn_barycentricEval_of_poles_disjoint`,
  `aaaResidualNorm`, `exists_aaaGreedyPoint`, `aaaResidualNorm_snoc_new_node`,
  `aaaGreedy_lt_tol_iff`, `aaa_intended_domain_rational_witness`: pole-free domain analyticity,
  greedy worst-point selection, node promotion, tolerance stopping criterion, and intended-domain
  rational witness on `ℂ`.

## Source correspondence

In `paper.tex` (`arXiv:2512.06140v1`):
* Subsection 2.1, Equation (1) (`\label{eq:barycentric}`, lines 62--66):
  `barycentricRatFunc`, `barycentricClearedNum`, `barycentricClearedDen`,
  `barycentricRatFunc_eq_algebraMap_div`, `barycentricEval_eq_ratFunc_eval`,
  `barycentricEval_node_and_removable_singularity`.
* Subsection 2.1, line 67 (numerator/denominator degrees and Berrut--Trefethen Lagrange special
  case): `degree_barycentricClearedNum_le`, `degree_barycentricClearedDen_le`,
  `degree_num_barycentricRatFunc_le`, `degree_denom_barycentricRatFunc_le`,
  `degree_num_denom_barycentricRatFunc_eq`, `barycentric_degree_two_nodes_counterexample`,
  `barycentricClearedDen_lagrangeWeight`, `barycentricClearedNum_lagrangeWeight`,
  `barycentricRatFunc_lagrangeWeight_smul`, `barycentricEval_lagrangeWeight_smul`.
* Subsection 2.1, Equations (2)--(4) (`\label{eq:residual}`, lines 69--84):
  `aaaLinearizedResidual`, `aaaLoewnerMatrix`,
  `aaaLoewnerMatrix_mulVec`, `aaaLoewnerMatrix_eq_neg_loewnerMatrix`,
  `aaaLinearizedResidual_eq_sub_mul_barycentricDen`.
* Subsection 2.1, lines 85--86 (weight-scaling invariance, least-significant right singular vector
  least-squares equivalence, and greedy maximum-residual node selection):
  `barycentricRatFunc_smul`, `barycentricEval_smul`, `exists_unit_least_singularValue_matrix`,
  `isLeast_norm_toEuclideanLin_iff`, `aaaLoewnerMatrix_least_singularVector_iff`,
  `aaaResidualNorm`, `exists_aaaGreedyPoint`.
* Subsection 3.3 (`\label{tab:ratfun_methods}`, lines 178--180), Subsection 3.3.1 (`Barycentric`
  generalized eigenvalue pole/root and residue methods, line 203), and Subsection 3.4
  (`Approximation` allowed-pole domain analyticity, greedy node promotion, and tolerance check,
  lines 218--226): `isRoot_denom_barycentricRatFunc_iff_det_arrowheadMatrix`,
  `isRoot_denom_barycentricRatFunc_iff_of_notMem_range`,
  `isRoot_num_barycentricRatFunc_iff_det_arrowheadMatrix`,
  `isRoot_num_barycentricRatFunc_iff_of_notMem_range`,
  `tendsto_sub_mul_barycentricEval_of_simple_pole`,
  `differentiableOn_barycentricEval_of_poles_disjoint`, `aaaResidualNorm_snoc_new_node`,
  `aaaResidualNorm_snoc_old_node`, `aaaGreedy_lt_tol_iff`.

## Formalization Notes

* **Subsection 2.1, line 67 (`arXiv:2512.06140v1`)**: Following Equation (1),
  the prose states that for $n$ distinct interpolation nodes $z_1, \ldots, z_n$, *"Generically,
  the function $r$ is of degree $n$ in both the numerator and denominator."* Clearing the $n$-fold
  nodal product $\prod_{j=1}^n (z - z_j)$ cancels one linear factor per summand, leaving sums of
  $(n - 1)$-fold products of degree at most $n - 1$ (generically of exact type $(n - 1, n - 1)$).
  See `barycentric_degree_two_nodes_counterexample` ($n = 2$ on $\mathbb{C}$) and the sharp
  general theorem `degree_num_denom_barycentricRatFunc_eq`.
-/

public section

open Filter Matrix Polynomial Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2512_06140

/-! ### Barycentric Rational Representation and Polynomial Clearing -/

section BarycentricRepresentation

variable {K : Type*} [Field K]

/-- Algebraic barycentric rational function `(∑ j, y_j * w_j / (X - z_j)) / (∑ j, w_j / (X - z_j))`
over a field `K`. -/
noncomputable def barycentricRatFunc {n : ℕ} (z y w : Fin n → K) : RatFunc K :=
  (∑ j, RatFunc.C (y j * w j) / (RatFunc.X - RatFunc.C (z j))) /
    (∑ j, RatFunc.C (w j) / (RatFunc.X - RatFunc.C (z j)))

/-- Definitional unfolding of `barycentricRatFunc`. -/
theorem barycentricRatFunc_def {n : ℕ} (z y w : Fin n → K) :
    barycentricRatFunc z y w =
      (∑ j, RatFunc.C (y j * w j) / (RatFunc.X - RatFunc.C (z j))) /
        (∑ j, RatFunc.C (w j) / (RatFunc.X - RatFunc.C (z j))) := by rfl

/-- Cleared numerator polynomial `∑ j, (y_j * w_j) * ∏ k ≠ j, (X - z_k)`. -/
noncomputable def barycentricClearedNum {n : ℕ} (z y w : Fin n → K) : K[X] :=
  ∑ j, Polynomial.C (y j * w j) * ∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (z k))

/-- Definitional unfolding of `barycentricClearedNum`. -/
theorem barycentricClearedNum_def {n : ℕ} (z y w : Fin n → K) :
    barycentricClearedNum z y w =
      ∑ j, Polynomial.C (y j * w j) *
        ∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (z k)) := by rfl

/-- Cleared denominator polynomial `∑ j, w_j * ∏ k ≠ j, (X - z_k)`. -/
noncomputable def barycentricClearedDen {n : ℕ} (z w : Fin n → K) : K[X] :=
  ∑ j, Polynomial.C (w j) * ∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (z k))

/-- Definitional unfolding of `barycentricClearedDen`. -/
theorem barycentricClearedDen_def {n : ℕ} (z w : Fin n → K) :
    barycentricClearedDen z w =
      ∑ j, Polynomial.C (w j) *
        ∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (z k)) := by rfl

private lemma ratFunc_X_sub_C_ne_zero (a : K) : (RatFunc.X - RatFunc.C a : RatFunc K) ≠ 0 := by
  rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
  exact RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero a)

private lemma algebraMap_nodalPoly_ne_zero {n : ℕ} (z : Fin n → K) :
    algebraMap K[X] (RatFunc K) (Lagrange.nodalPoly Finset.univ z) ≠ 0 :=
  RatFunc.algebraMap_ne_zero (Lagrange.monic_nodalPoly Finset.univ z).ne_zero

private lemma sum_ratFunc_div_eq_cleared_div_nodalPoly {n : ℕ} (z g : Fin n → K) :
    (∑ j, RatFunc.C (g j) / (RatFunc.X - RatFunc.C (z j))) =
      algebraMap K[X] (RatFunc K)
        (∑ j, Polynomial.C (g j) *
          ∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (z k))) /
        algebraMap K[X] (RatFunc K) (Lagrange.nodalPoly Finset.univ z) := by
  rw [eq_div_iff (algebraMap_nodalPoly_ne_zero z), Finset.sum_mul, Lagrange.nodalPoly_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ
    (fun k ↦ Polynomial.X - Polynomial.C (z k)) (Finset.mem_univ j)]
  simp only [map_mul, map_prod, map_sub, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  rw [← mul_assoc, div_mul_cancel₀ _ (ratFunc_X_sub_C_ne_zero (z j))]

/-- Unconditional algebraic clearing identity: `barycentricRatFunc z y w` equals the quotient of
`barycentricClearedNum z y w` by `barycentricClearedDen z w` in `RatFunc K`. -/
theorem barycentricRatFunc_eq_algebraMap_div {n : ℕ} (z y w : Fin n → K) :
    barycentricRatFunc z y w =
      algebraMap K[X] (RatFunc K) (barycentricClearedNum z y w) /
        algebraMap K[X] (RatFunc K) (barycentricClearedDen z w) := by
  rw [barycentricRatFunc_def, sum_ratFunc_div_eq_cleared_div_nodalPoly z (fun j ↦ y j * w j),
    sum_ratFunc_div_eq_cleared_div_nodalPoly z w, ← barycentricClearedNum_def,
    ← barycentricClearedDen_def]
  have hL := algebraMap_nodalPoly_ne_zero z
  by_cases hQ : algebraMap K[X] (RatFunc K) (barycentricClearedDen z w) = 0
  · simp [hQ]
  · field_simp [hL, hQ]

/-- Scaling the weight vector by `c` scales `barycentricClearedNum` by `C c`. -/
@[simp]
theorem barycentricClearedNum_smul {n : ℕ} (z y w : Fin n → K) (c : K) :
    barycentricClearedNum z y (c • w) = Polynomial.C c * barycentricClearedNum z y w := by
  rw [barycentricClearedNum_def, barycentricClearedNum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Polynomial.C_mul]; ring_nf

/-- Scaling the weight vector by `c` scales `barycentricClearedDen` by `C c`. -/
@[simp]
theorem barycentricClearedDen_smul {n : ℕ} (z w : Fin n → K) (c : K) :
    barycentricClearedDen z (c • w) = Polynomial.C c * barycentricClearedDen z w := by
  rw [barycentricClearedDen_def, barycentricClearedDen_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Polynomial.C_mul]

/-- Weight-scaling invariance in `RatFunc K`: scaling `w` by any nonzero scalar `c ≠ 0` leaves
`barycentricRatFunc z y w` unchanged. -/
theorem barycentricRatFunc_smul {n : ℕ} (z y w : Fin n → K) {c : K} (hc : c ≠ 0) :
    barycentricRatFunc z y (c • w) = barycentricRatFunc z y w := by
  have hc_map : algebraMap K[X] (RatFunc K) (Polynomial.C c) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.mpr hc)
  rw [barycentricRatFunc_eq_algebraMap_div, barycentricRatFunc_eq_algebraMap_div,
    barycentricClearedNum_smul, barycentricClearedDen_smul, map_mul, map_mul,
    mul_div_mul_left _ _ hc_map]

/-- Wherever `barycentricClearedDen z w` does not vanish, `RatFunc.eval` of
`barycentricRatFunc z y w` equals the quotient of evaluations of the cleared polynomials. -/
theorem ratFunc_eval_barycentricRatFunc_eq_div {n : ℕ} (z y w : Fin n → K) {ζ : K}
    (hden : (barycentricClearedDen z w).eval ζ ≠ 0) :
    RatFunc.eval (RingHom.id K) ζ (barycentricRatFunc z y w) =
      (barycentricClearedNum z y w).eval ζ / (barycentricClearedDen z w).eval ζ := by
  set P := barycentricClearedNum z y w
  set Q := barycentricClearedDen z w
  set r := barycentricRatFunc z y w
  have hQ : Q ≠ 0 := fun h0 ↦ hden (by simp [h0])
  have hr_eq : r = algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q :=
    barycentricRatFunc_eq_algebraMap_div z y w
  have hdvd : r.denom ∣ Q := hr_eq ▸ RatFunc.denom_div_dvd P Q
  have hrden_ne : r.denom.eval ζ ≠ 0 := fun h0 ↦
    hden (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd h0)
  have hmul : r.num * Q = P * r.denom := (RatFunc.num_mul_eq_mul_denom_iff hQ).mpr hr_eq
  have heval_mul : r.num.eval ζ * Q.eval ζ = P.eval ζ * r.denom.eval ζ := by
    simpa only [Polynomial.eval_mul] using congrArg (Polynomial.eval ζ) hmul
  change r.num.eval ζ / r.denom.eval ζ = P.eval ζ / Q.eval ζ
  exact (div_eq_div_iff hrden_ne hden).mpr heval_mul

private lemma eval_barycentricClearedPoly_node {n : ℕ} (z g : Fin n → K) (j : Fin n) :
    (∑ m, Polynomial.C (g m) *
      ∏ k ∈ Finset.univ.erase m, (Polynomial.X - Polynomial.C (z k))).eval (z j) =
      g j * ∏ k ∈ Finset.univ.erase j, (z j - z k) := by
  rw [← Polynomial.coe_evalRingHom, map_sum, Finset.sum_eq_single j]
  · simp [Polynomial.eval_prod]
  · intro m _ hmj
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod]
    have hmem : j ∈ Finset.univ.erase m := Finset.mem_erase.mpr ⟨hmj.symm, Finset.mem_univ j⟩
    rw [Finset.prod_eq_zero hmem (by simp), mul_zero]
  · exact fun hj ↦ (hj (Finset.mem_univ j)).elim

/-- Exact algebraic interpolation at any support node `z j` with nonzero weight `w j ≠ 0` when
the nodes `z` are pairwise distinct. -/
theorem ratFunc_eval_barycentricRatFunc_node {n : ℕ} {z y w : Fin n → K}
    (hz : Function.Injective z) {j : Fin n} (hw : w j ≠ 0) :
    RatFunc.eval (RingHom.id K) (z j) (barycentricRatFunc z y w) = y j := by
  have hprod : ∏ k ∈ Finset.univ.erase j, (z j - z k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk ↦
      sub_ne_zero.mpr (hz.ne (Finset.ne_of_mem_erase hk)).symm
  have hden_eval : (barycentricClearedDen z w).eval (z j) =
      w j * ∏ k ∈ Finset.univ.erase j, (z j - z k) := by
    rw [barycentricClearedDen_def, eval_barycentricClearedPoly_node]
  have hnum_eval : (barycentricClearedNum z y w).eval (z j) =
      (y j * w j) * ∏ k ∈ Finset.univ.erase j, (z j - z k) := by
    rw [barycentricClearedNum_def, eval_barycentricClearedPoly_node]
  have hden_ne : (barycentricClearedDen z w).eval (z j) ≠ 0 :=
    hden_eval ▸ mul_ne_zero hw hprod
  rw [ratFunc_eval_barycentricRatFunc_eq_div z y w hden_ne, hnum_eval, hden_eval]
  field_simp [hw, hprod]

/-- Over `ℂ` for `n + 1` nodes, `barycentricClearedNum` agrees with `Complex.barycentricNumPoly`. -/
@[simp, grind =]
theorem barycentricClearedNum_eq_barycentricNumPoly {n : ℕ} (z y w : Fin (n + 1) → ℂ) :
    barycentricClearedNum z y w = Complex.barycentricNumPoly z y w := by
  rw [barycentricClearedNum_def, Complex.barycentricNumPoly_def]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm (y j) (w j)]

/-- Over `ℂ` for `n + 1` nodes, `barycentricClearedDen` agrees with `Complex.barycentricDenPoly`. -/
@[simp, grind =]
theorem barycentricClearedDen_eq_barycentricDenPoly {n : ℕ} (z w : Fin (n + 1) → ℂ) :
    barycentricClearedDen z w = Complex.barycentricDenPoly z w := by
  rw [barycentricClearedDen_def, Complex.barycentricDenPoly_def]

/-- Over `ℂ`, `Complex.barycentricNum` matches `∑ j, y j * w j / (ζ - z j)`. -/
theorem barycentricNum_eq_sum {n : ℕ} (z y w : Fin (n + 1) → ℂ) (ζ : ℂ) :
    Complex.barycentricNum z y w ζ = ∑ j, y j * w j / (ζ - z j) := by
  rw [Complex.barycentricNum_def]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm (w j) (y j)]

/-- Scaling the weight vector by `c` scales `Complex.barycentricNum` by `c`. -/
@[simp]
theorem barycentricNum_smul {n : ℕ} (z y w : Fin (n + 1) → ℂ) (c ζ : ℂ) :
    Complex.barycentricNum z y (c • w) ζ = c * Complex.barycentricNum z y w ζ := by
  rw [Complex.barycentricNum_def, Complex.barycentricNum_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Scaling the weight vector by `c` scales `Complex.barycentricDen` by `c`. -/
@[simp]
theorem barycentricDen_smul {n : ℕ} (z w : Fin (n + 1) → ℂ) (c ζ : ℂ) :
    Complex.barycentricDen z (c • w) ζ = c * Complex.barycentricDen z w ζ := by
  rw [Complex.barycentricDen_def, Complex.barycentricDen_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Weight-scaling invariance of `Complex.barycentricEval` for any `c ≠ 0` and `ζ : ℂ`. -/
theorem barycentricEval_smul {n : ℕ} (z y w : Fin (n + 1) → ℂ) {c : ℂ} (hc : c ≠ 0) (ζ : ℂ) :
    Complex.barycentricEval z y (c • w) ζ = Complex.barycentricEval z y w ζ := by
  have hne : ∀ k, (c • w) k ≠ 0 ↔ w k ≠ 0 := fun k ↦ by simp [Pi.smul_apply, hc]
  rw [Complex.barycentricEval_def, Complex.barycentricEval_def]
  simp_rw [hne]
  split_ifs with h
  · rfl
  · rw [barycentricNum_smul, barycentricDen_smul, mul_div_mul_left _ _ hc]

/-- Wherever `barycentricClearedDen z w` does not vanish (and `z` is injective),
`Complex.barycentricEval` agrees with `RatFunc.eval` of `barycentricRatFunc`. -/
theorem barycentricEval_eq_ratFunc_eval {n : ℕ} {z y w : Fin (n + 1) → ℂ}
    (hz : Function.Injective z) {ζ : ℂ} (hden : (barycentricClearedDen z w).eval ζ ≠ 0) :
    Complex.barycentricEval z y w ζ =
      RatFunc.eval (RingHom.id ℂ) ζ (barycentricRatFunc z y w) := by
  rw [ratFunc_eval_barycentricRatFunc_eq_div z y w hden,
    barycentricClearedNum_eq_barycentricNumPoly, barycentricClearedDen_eq_barycentricDenPoly]
  rw [barycentricClearedDen_eq_barycentricDenPoly] at hden
  exact Complex.barycentricEval_eq_poly_div_of_denPoly_ne_zero hz hden

/-- Exact node interpolation, punctured removable-singularity limit of the barycentric sum
quotient, and continuity of `Complex.barycentricEval` at any support node `z j` with `w j ≠ 0`. -/
theorem barycentricEval_node_and_removable_singularity {n : ℕ} {z y w : Fin (n + 1) → ℂ}
    (hz : Function.Injective z) {j : Fin (n + 1)} (hw : w j ≠ 0) :
    Complex.barycentricEval z y w (z j) = y j ∧
      Tendsto (fun ζ ↦ (∑ k, y k * w k / (ζ - z k)) / (∑ k, w k / (ζ - z k)))
        (𝓝[≠] (z j)) (𝓝 (y j)) ∧
      ContinuousAt (Complex.barycentricEval z y w) (z j) := by
  refine ⟨Complex.barycentricEval_support hz hw, ?_,
    Complex.continuousAt_barycentricEval_support hz hw⟩
  refine (Complex.tendsto_barycentricEval_support (f := y) hz hw).congr fun ζ ↦ ?_
  rw [barycentricNum_eq_sum, Complex.barycentricDen_def]

end BarycentricRepresentation

/-! ### Degrees, Source Counterexample, and Lagrange Polynomial Reduction -/

section DegreesAndLagrange

variable {K : Type*} [Field K]

private lemma monic_prod_erase_X_sub_C {n : ℕ} (z : Fin n → K) (j : Fin n) :
    (∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (z k))).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun k _ ↦ Polynomial.monic_X_sub_C (z k)

private lemma natDegree_prod_erase_X_sub_C {m : ℕ} (z : Fin (m + 1) → K) (j : Fin (m + 1)) :
    (∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (z k))).natDegree = m := by
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun k _ ↦ Polynomial.monic_X_sub_C (z k))]
  simp [Finset.card_erase_of_mem]

private lemma degree_prod_erase_X_sub_C {m : ℕ} (z : Fin (m + 1) → K) (j : Fin (m + 1)) :
    (∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (z k))).degree =
      ((m : ℕ) : WithBot ℕ) := by
  rw [Polynomial.degree_eq_natDegree (monic_prod_erase_X_sub_C z j).ne_zero,
    natDegree_prod_erase_X_sub_C]

private lemma degree_barycentricClearedPoly_le {m : ℕ} (z g : Fin (m + 1) → K) :
    (∑ j, Polynomial.C (g j) *
      ∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (z k))).degree ≤
      ((m : ℕ) : WithBot ℕ) := by
  refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun j _ ↦ ?_)
  refine (Polynomial.degree_mul_le _ _).trans ?_
  rw [degree_prod_erase_X_sub_C]
  simpa only [zero_add] using add_le_add Polynomial.degree_C_le (le_refl ((m : ℕ) : WithBot ℕ))

private lemma coeff_barycentricClearedPoly {m : ℕ} (z g : Fin (m + 1) → K) :
    (∑ j, Polynomial.C (g j) *
      ∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (z k))).coeff m = ∑ j, g j := by
  rw [← Polynomial.lcoeff_apply (R := K), map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcoeff :
      (∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (z k))).coeff m = 1 := by
    simpa only [natDegree_prod_erase_X_sub_C] using
      (monic_prod_erase_X_sub_C z j).coeff_natDegree
  rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, hcoeff, mul_one]

/-- For `n > 0` nodes, `(barycentricClearedNum z y w).degree ≤ n - 1`. -/
theorem degree_barycentricClearedNum_le {n : ℕ} (hn : 0 < n) (z y w : Fin n → K) :
    (barycentricClearedNum z y w).degree ≤ ((n - 1 : ℕ) : WithBot ℕ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact degree_barycentricClearedPoly_le z (fun j ↦ y j * w j)

/-- For `n > 0` nodes, `(barycentricClearedDen z w).degree ≤ n - 1`. -/
theorem degree_barycentricClearedDen_le {n : ℕ} (hn : 0 < n) (z w : Fin n → K) :
    (barycentricClearedDen z w).degree ≤ ((n - 1 : ℕ) : WithBot ℕ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact degree_barycentricClearedPoly_le z w

/-- The `(n - 1)`-st coefficient of `barycentricClearedNum z y w` equals `∑ j, y j * w j`. -/
@[simp]
theorem coeff_barycentricClearedNum {n : ℕ} (hn : 0 < n) (z y w : Fin n → K) :
    (barycentricClearedNum z y w).coeff (n - 1) = ∑ j, y j * w j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact coeff_barycentricClearedPoly z (fun j ↦ y j * w j)

/-- The `(n - 1)`-st coefficient of `barycentricClearedDen z w` equals `∑ j, w j`. -/
@[simp]
theorem coeff_barycentricClearedDen {n : ℕ} (hn : 0 < n) (z w : Fin n → K) :
    (barycentricClearedDen z w).coeff (n - 1) = ∑ j, w j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact coeff_barycentricClearedPoly z w

/-- Exact degree of `barycentricClearedNum` when `∑ j, y j * w j ≠ 0` and `n > 0`. -/
theorem degree_barycentricClearedNum_eq {n : ℕ} (hn : 0 < n) {z y w : Fin n → K}
    (hyw : ∑ j, y j * w j ≠ 0) :
    (barycentricClearedNum z y w).degree = ((n - 1 : ℕ) : WithBot ℕ) :=
  le_antisymm (degree_barycentricClearedNum_le hn z y w)
    (Polynomial.le_degree_of_ne_zero (by rwa [coeff_barycentricClearedNum hn]))

/-- Exact degree of `barycentricClearedDen` when `∑ j, w j ≠ 0` and `n > 0`. -/
theorem degree_barycentricClearedDen_eq {n : ℕ} (hn : 0 < n) {z w : Fin n → K}
    (hw : ∑ j, w j ≠ 0) :
    (barycentricClearedDen z w).degree = ((n - 1 : ℕ) : WithBot ℕ) :=
  le_antisymm (degree_barycentricClearedDen_le hn z w)
    (Polynomial.le_degree_of_ne_zero (by rwa [coeff_barycentricClearedDen hn]))

/-- Unconditional reduced numerator degree bound `(barycentricRatFunc z y w).num.degree ≤ n - 1`
for `n > 0` nodes. -/
theorem degree_num_barycentricRatFunc_le {n : ℕ} (hn : 0 < n) (z y w : Fin n → K) :
    (barycentricRatFunc z y w).num.degree ≤ ((n - 1 : ℕ) : WithBot ℕ) := by
  rw [barycentricRatFunc_eq_algebraMap_div]
  by_cases hP : barycentricClearedNum z y w = 0
  · simp [hP]
  · by_cases hQ : barycentricClearedDen z w = 0
    · simp [hQ]
    · exact (Polynomial.degree_le_of_dvd (RatFunc.num_div_dvd _ hQ) hP).trans
        (degree_barycentricClearedNum_le hn z y w)

/-- Unconditional reduced denominator degree bound
`(barycentricRatFunc z y w).denom.degree ≤ n - 1` for `n > 0` nodes. -/
theorem degree_denom_barycentricRatFunc_le {n : ℕ} (hn : 0 < n) (z y w : Fin n → K) :
    (barycentricRatFunc z y w).denom.degree ≤ ((n - 1 : ℕ) : WithBot ℕ) := by
  rw [barycentricRatFunc_eq_algebraMap_div]
  by_cases hQ : barycentricClearedDen z w = 0
  · simp [hQ]
  · exact (Polynomial.degree_le_of_dvd (RatFunc.denom_div_dvd _ _) hQ).trans
      (degree_barycentricClearedDen_le hn z w)

/-- When `barycentricClearedDen z w ≠ 0` and the cleared polynomials are coprime, the reduced
numerator and denominator of `barycentricRatFunc z y w` are associated to the cleared polynomials.
-/
theorem associated_num_and_denom_barycentricRatFunc {n : ℕ} {z y w : Fin n → K}
    (hQ : barycentricClearedDen z w ≠ 0)
    (hcop : IsCoprime (barycentricClearedNum z y w) (barycentricClearedDen z w)) :
    Associated (barycentricRatFunc z y w).num (barycentricClearedNum z y w) ∧
      Associated (barycentricRatFunc z y w).denom (barycentricClearedDen z w) := by
  set P := barycentricClearedNum z y w
  set Q := barycentricClearedDen z w
  set r := barycentricRatFunc z y w
  have hr_eq : r = algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q :=
    barycentricRatFunc_eq_algebraMap_div z y w
  have hmul : r.num * Q = P * r.denom := (RatFunc.num_mul_eq_mul_denom_iff hQ).mpr hr_eq
  have hdvd_num : P ∣ r.num := hcop.dvd_of_dvd_mul_right ⟨r.denom, hmul⟩
  have hdvd_denom : Q ∣ r.denom :=
    hcop.symm.dvd_of_dvd_mul_left ⟨r.num, by rw [← hmul, mul_comm]⟩
  exact ⟨associated_of_dvd_dvd (hr_eq ▸ RatFunc.num_div_dvd P hQ) hdvd_num,
    associated_of_dvd_dvd (hr_eq ▸ RatFunc.denom_div_dvd P Q) hdvd_denom⟩

private lemma degree_eq_of_associated {p q : K[X]} (h : Associated p q) :
    p.degree = q.degree := by
  by_cases hp : p = 0
  · rcases h.dvd with ⟨c, rfl⟩; simp [hp]
  · have hq : q ≠ 0 := by rintro rfl; rcases h.symm.dvd with ⟨c, hc⟩; simp [hp] at hc
    exact le_antisymm (Polynomial.degree_le_of_dvd h.dvd hq)
      (Polynomial.degree_le_of_dvd h.symm.dvd hp)

/-- Sharp generic rational type `(n - 1, n - 1)` theorem: for `n > 0` nodes, if
`∑ j, y j * w j ≠ 0`, `∑ j, w j ≠ 0`, and `barycentricClearedNum z y w` is coprime to
`barycentricClearedDen z w`, then both `(barycentricRatFunc z y w).num` and
`(barycentricRatFunc z y w).denom` have exact degree `n - 1`. -/
theorem degree_num_denom_barycentricRatFunc_eq {n : ℕ} (hn : 0 < n) {z y w : Fin n → K}
    (hyw : ∑ j, y j * w j ≠ 0) (hw : ∑ j, w j ≠ 0)
    (hcop : IsCoprime (barycentricClearedNum z y w) (barycentricClearedDen z w)) :
    (barycentricRatFunc z y w).num.degree = ((n - 1 : ℕ) : WithBot ℕ) ∧
      (barycentricRatFunc z y w).denom.degree = ((n - 1 : ℕ) : WithBot ℕ) := by
  have hdegP := degree_barycentricClearedNum_eq hn (z := z) hyw
  have hdegQ := degree_barycentricClearedDen_eq hn (z := z) hw
  have hQ : barycentricClearedDen z w ≠ 0 := fun h0 ↦
    WithBot.bot_ne_coe (Polynomial.degree_zero (R := K) ▸ h0 ▸ hdegQ)
  obtain ⟨hass_num, hass_den⟩ := associated_num_and_denom_barycentricRatFunc hQ hcop
  exact ⟨(degree_eq_of_associated hass_num).trans hdegP,
    (degree_eq_of_associated hass_den).trans hdegQ⟩

/-- Concrete 2-node counterexample on `ℂ` (`z = ![0, 1]`, `y = ![1, 2]`, `w = ![1, 1]`): all
standing and generic hypotheses hold, while `barycentricRatFunc z y w` has numerator and
denominator degree `1 = 2 - 1` (`≠ 2`). -/
theorem barycentric_degree_two_nodes_counterexample :
    let z : Fin 2 → ℂ := ![0, 1]
    let y : Fin 2 → ℂ := ![1, 2]
    let w : Fin 2 → ℂ := ![1, 1]
    Function.Injective z ∧ (∀ j, w j ≠ 0) ∧ (∑ j, y j * w j ≠ 0) ∧ (∑ j, w j ≠ 0) ∧
      IsCoprime (barycentricClearedNum z y w) (barycentricClearedDen z w) ∧
      (barycentricRatFunc z y w).num.degree = (1 : WithBot ℕ) ∧
      (barycentricRatFunc z y w).num.degree ≠ (2 : WithBot ℕ) ∧
      (barycentricRatFunc z y w).denom.degree = (1 : WithBot ℕ) ∧
      (barycentricRatFunc z y w).denom.degree ≠ (2 : WithBot ℕ) := by
  intro z y w
  have hz : Function.Injective z := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [z] at hij
  have hw_ne : ∀ j, w j ≠ 0 := fun j ↦ by fin_cases j <;> norm_num [w]
  have hyw : ∑ j, y j * w j ≠ 0 := by norm_num [Fin.sum_univ_two, y, w]
  have hw_sum : ∑ j, w j ≠ 0 := by norm_num [Fin.sum_univ_two, w]
  have herase0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have herase1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  have hP : barycentricClearedNum z y w = 3 * Polynomial.X - 1 := by
    rw [barycentricClearedNum_def, Fin.sum_univ_two, herase0, herase1]
    simp only [Finset.prod_singleton, z, y, w, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one, map_zero, map_one, map_ofNat]; ring
  have hQ : barycentricClearedDen z w = 2 * Polynomial.X - 1 := by
    rw [barycentricClearedDen_def, Fin.sum_univ_two, herase0, herase1]
    simp only [Finset.prod_singleton, z, w, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_zero, map_one]; ring
  have hcop : IsCoprime (barycentricClearedNum z y w) (barycentricClearedDen z w) :=
    hP ▸ hQ ▸ ⟨2, -3, by ring⟩
  obtain ⟨hdeg_num, hdeg_den⟩ :=
    degree_num_denom_barycentricRatFunc_eq (by decide : 0 < 2) hyw hw_sum hcop
  exact ⟨hz, hw_ne, hyw, hw_sum, hcop, hdeg_num, hdeg_num ▸ by decide,
    hdeg_den, hdeg_den ▸ by decide⟩

private lemma lagrange_basis_eq_barycentricWeight_mul_prod {n : ℕ} (z : Fin n → K) (j : Fin n) :
    Lagrange.basis Finset.univ z j =
      Polynomial.C (Lagrange.barycentricWeight Finset.univ z j) *
        ∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (z k)) := by
  rw [Lagrange.basis, Lagrange.barycentricWeight_def, ← Finset.prod_inv_distrib, map_prod]
  simp only [Lagrange.basisDivisor, Finset.prod_mul_distrib]

/-- With `Lagrange.barycentricWeight Finset.univ z` on `n > 0` distinct nodes, the cleared
denominator polynomial equals `1`. -/
@[simp]
theorem barycentricClearedDen_lagrangeWeight {n : ℕ} (hn : 0 < n) {z : Fin n → K}
    (hz : Function.Injective z) :
    barycentricClearedDen z (Lagrange.barycentricWeight Finset.univ z) = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [barycentricClearedDen_def]
  simp_rw [← lagrange_basis_eq_barycentricWeight_mul_prod]
  exact Lagrange.sum_basis hz.injOn Finset.univ_nonempty

/-- With `Lagrange.barycentricWeight Finset.univ z`, the cleared numerator polynomial equals
`Lagrange.interpolate Finset.univ z y`. -/
@[simp]
theorem barycentricClearedNum_lagrangeWeight {n : ℕ} (z y : Fin n → K) :
    barycentricClearedNum z y (Lagrange.barycentricWeight Finset.univ z) =
      Lagrange.interpolate Finset.univ z y := by
  rw [barycentricClearedNum_def, Lagrange.interpolate_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Polynomial.C_mul, mul_assoc, ← lagrange_basis_eq_barycentricWeight_mul_prod]

/-- Lagrange polynomial reduction in `RatFunc K` for `n > 0` distinct nodes `z` and any nonzero
scalar multiple `c • Lagrange.barycentricWeight Finset.univ z` (`c ≠ 0`). -/
theorem barycentricRatFunc_lagrangeWeight_smul {n : ℕ} (hn : 0 < n) {z : Fin n → K}
    (hz : Function.Injective z) (y : Fin n → K) {c : K} (hc : c ≠ 0) :
    let w := c • Lagrange.barycentricWeight Finset.univ z
    barycentricRatFunc z y w =
        algebraMap K[X] (RatFunc K) (Lagrange.interpolate Finset.univ z y) ∧
      (barycentricRatFunc z y w).denom = 1 ∧
      (barycentricRatFunc z y w).num = Lagrange.interpolate Finset.univ z y ∧
      (barycentricRatFunc z y w).num.degree ≤ ((n - 1 : ℕ) : WithBot ℕ) := by
  intro w
  have hr : barycentricRatFunc z y w =
      algebraMap K[X] (RatFunc K) (Lagrange.interpolate Finset.univ z y) := by
    rw [barycentricRatFunc_smul z y _ hc, barycentricRatFunc_eq_algebraMap_div,
      barycentricClearedNum_lagrangeWeight, barycentricClearedDen_lagrangeWeight hn hz,
      map_one, div_one]
  refine ⟨hr, by rw [hr, RatFunc.denom_algebraMap], by rw [hr, RatFunc.num_algebraMap], ?_⟩
  rw [hr, RatFunc.num_algebraMap]
  simpa [Finset.card_univ, Fintype.card_fin] using
    Lagrange.degree_interpolate_le (s := Finset.univ) y hz.injOn

/-- Lagrange polynomial reduction for `Complex.barycentricEval` across **every** `ζ : ℂ`. -/
theorem barycentricEval_lagrangeWeight_smul {n : ℕ} {z : Fin (n + 1) → ℂ}
    (hz : Function.Injective z) (y : Fin (n + 1) → ℂ) {c : ℂ} (hc : c ≠ 0) (ζ : ℂ) :
    Complex.barycentricEval z y (c • Lagrange.barycentricWeight Finset.univ z) ζ =
      (Lagrange.interpolate Finset.univ z y).eval ζ := by
  rw [barycentricEval_smul z y _ hc]
  have hden1 : Complex.barycentricDenPoly z (Lagrange.barycentricWeight Finset.univ z) = 1 := by
    rw [← barycentricClearedDen_eq_barycentricDenPoly]
    exact barycentricClearedDen_lagrangeWeight (Nat.succ_pos n) hz
  have hden_ne :
      (Complex.barycentricDenPoly z (Lagrange.barycentricWeight Finset.univ z)).eval ζ ≠ 0 := by
    rw [hden1, Polynomial.eval_one]; exact one_ne_zero
  rw [Complex.barycentricEval_eq_poly_div_of_denPoly_ne_zero hz hden_ne, hden1,
    ← barycentricClearedNum_eq_barycentricNumPoly, barycentricClearedNum_lagrangeWeight,
    Polynomial.eval_one, div_one]

end DegreesAndLagrange

/-! ### Linearized Residual, Loewner Matrix, and Right-Singular-Vector Least Squares -/

section LoewnerAndSVD

/-- Linearized AAA residual `(∑ j, y_j * w_j / (ζ - z_j)) - f(ζ) * (∑ j, w_j / (ζ - z_j))`. -/
noncomputable def aaaLinearizedResidual {K : Type*} [Field K] {n : ℕ}
    (f : K → K) (z y w : Fin n → K) (ζ : K) : K :=
  (∑ j, y j * w j / (ζ - z j)) - f ζ * (∑ j, w j / (ζ - z j))

/-- Definitional unfolding of `aaaLinearizedResidual`. -/
theorem aaaLinearizedResidual_def {K : Type*} [Field K] {n : ℕ}
    (f : K → K) (z y w : Fin n → K) (ζ : K) :
    aaaLinearizedResidual f z y w ζ =
      (∑ j, y j * w j / (ζ - z j)) - f ζ * (∑ j, w j / (ζ - z j)) := by rfl

/-- Scaling the weight vector by `c` scales `aaaLinearizedResidual` by `c`. -/
@[simp]
theorem aaaLinearizedResidual_smul {K : Type*} [Field K] {n : ℕ}
    (f : K → K) (z y w : Fin n → K) (c ζ : K) :
    aaaLinearizedResidual f z y (c • w) ζ = c * aaaLinearizedResidual f z y w ζ := by
  have h1 : (∑ j, y j * (c • w) j / (ζ - z j)) = c * ∑ j, y j * w j / (ζ - z j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
  have h2 : (∑ j, (c • w) j / (ζ - z j)) = c * ∑ j, w j / (ζ - z j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [aaaLinearizedResidual_def, aaaLinearizedResidual_def, h1, h2]; ring

/-- The `m × n` AAA Loewner matrix with entries `L_{i j} = -(f(t_i) - y_j) / (t_i - z_j)`. -/
noncomputable def aaaLoewnerMatrix {K : Type*} [Field K] {m n : ℕ}
    (f : K → K) (t : Fin m → K) (z y : Fin n → K) : Matrix (Fin m) (Fin n) K :=
  Matrix.of fun i j ↦ -(f (t i) - y j) / (t i - z j)

/-- Definitional unfolding of `aaaLoewnerMatrix`. -/
theorem aaaLoewnerMatrix_def {K : Type*} [Field K] {m n : ℕ}
    (f : K → K) (t : Fin m → K) (z y : Fin n → K) :
    aaaLoewnerMatrix f t z y = Matrix.of fun i j ↦ -(f (t i) - y j) / (t i - z j) := by rfl

/-- Entrywise evaluation of `aaaLoewnerMatrix`. -/
@[simp, grind =]
theorem aaaLoewnerMatrix_apply {K : Type*} [Field K] {m n : ℕ}
    (f : K → K) (t : Fin m → K) (z y : Fin n → K) (i : Fin m) (j : Fin n) :
    aaaLoewnerMatrix f t z y i j = -(f (t i) - y j) / (t i - z j) := by rfl

/-- Matrix-vector residual identity `(aaaLoewnerMatrix f t z y).mulVec w = δ ∘ t`. -/
theorem aaaLoewnerMatrix_mulVec {K : Type*} [Field K] {m n : ℕ}
    (f : K → K) (t : Fin m → K) (z y w : Fin n → K) :
    (aaaLoewnerMatrix f t z y).mulVec w = fun i ↦ aaaLinearizedResidual f z y w (t i) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, aaaLoewnerMatrix_apply, aaaLinearizedResidual_def,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Pointwise form of `aaaLoewnerMatrix_mulVec`. -/
@[simp]
theorem aaaLoewnerMatrix_mulVec_apply {K : Type*} [Field K] {m n : ℕ}
    (f : K → K) (t : Fin m → K) (z y w : Fin n → K) (i : Fin m) :
    (aaaLoewnerMatrix f t z y).mulVec w i = aaaLinearizedResidual f z y w (t i) :=
  congrFun (aaaLoewnerMatrix_mulVec f t z y w) i

/-- Over `ℂ`, `aaaLoewnerMatrix f t z y` equals `-Complex.loewnerMatrix t (f ∘ t) z y`. -/
theorem aaaLoewnerMatrix_eq_neg_loewnerMatrix {m n : ℕ}
    (f : ℂ → ℂ) (t : Fin m → ℂ) (z y : Fin n → ℂ) :
    aaaLoewnerMatrix f t z y = -Complex.loewnerMatrix t (f ∘ t) z y := by
  ext i j
  simp only [aaaLoewnerMatrix_apply, Matrix.neg_apply, Complex.loewnerMatrix_apply,
    Function.comp_apply]; ring

/-- Over `ℂ`, `aaaLinearizedResidual` equals `barycentricNum - f(ζ) * barycentricDen`. -/
theorem aaaLinearizedResidual_eq_barycentric {n : ℕ}
    (f : ℂ → ℂ) (z y w : Fin (n + 1) → ℂ) (ζ : ℂ) :
    aaaLinearizedResidual f z y w ζ =
      Complex.barycentricNum z y w ζ - f ζ * Complex.barycentricDen z w ζ := by
  rw [aaaLinearizedResidual_def, barycentricNum_eq_sum, Complex.barycentricDen_def]

/-- Off the support nodes where `Complex.barycentricDen z w ζ ≠ 0`, `aaaLinearizedResidual`
factors as `(Complex.barycentricEval z y w ζ - f ζ) * Complex.barycentricDen z w ζ`. -/
theorem aaaLinearizedResidual_eq_sub_mul_barycentricDen {n : ℕ}
    (f : ℂ → ℂ) {z y w : Fin (n + 1) → ℂ} {ζ : ℂ}
    (hζ : ζ ∉ Set.range z) (hden : Complex.barycentricDen z w ζ ≠ 0) :
    aaaLinearizedResidual f z y w ζ =
      (Complex.barycentricEval z y w ζ - f ζ) * Complex.barycentricDen z w ζ := by
  rw [aaaLinearizedResidual_eq_barycentric,
    Complex.barycentricEval_of_forall_ne (fun j hj ↦ hζ ⟨j, hj.symm⟩),
    sub_mul, div_mul_cancel₀ _ hden]

private lemma toEuclideanLin_conjTranspose_mul_self {𝕜 : Type*} [RCLike 𝕜] {m k : ℕ}
    (L : Matrix (Fin m) (Fin k) 𝕜) :
    Matrix.toEuclideanLin (Lᴴ * L) =
      LinearMap.adjoint (Matrix.toEuclideanLin L) ∘ₗ Matrix.toEuclideanLin L := by
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, ← Matrix.toEuclideanLin,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint]

private noncomputable def rightSingularEuclideanBasis {𝕜 : Type*} [RCLike 𝕜] {m k : ℕ}
    (L : Matrix (Fin m) (Fin k) 𝕜) :
    OrthonormalBasis (Fin k) 𝕜 (EuclideanSpace 𝕜 (Fin k)) :=
  (Matrix.toEuclideanLin L).rightSingularBasis.reindex (finCongr finrank_euclideanSpace_fin)

private lemma rightSingularEuclideanBasis_eig {𝕜 : Type*} [RCLike 𝕜] {m k : ℕ}
    (L : Matrix (Fin m) (Fin k) 𝕜) (i : Fin k) :
    (LinearMap.adjoint (Matrix.toEuclideanLin L) ∘ₗ Matrix.toEuclideanLin L)
        (rightSingularEuclideanBasis L i) =
      (((Matrix.toEuclideanLin L).singularValues i ^ 2 : ℝ) : 𝕜) •
        rightSingularEuclideanBasis L i := by
  dsimp only [rightSingularEuclideanBasis]
  rw [OrthonormalBasis.reindex_apply,
    (Matrix.toEuclideanLin L).adjoint_comp_self_rightSingularBasis]; simp

private lemma norm_rightSingularEuclideanBasis {𝕜 : Type*} [RCLike 𝕜] {m k : ℕ}
    (L : Matrix (Fin m) (Fin k) 𝕜) (i : Fin k) :
    ‖Matrix.toEuclideanLin L (rightSingularEuclideanBasis L i)‖ =
      (Matrix.toEuclideanLin L).singularValues i := by
  dsimp only [rightSingularEuclideanBasis]
  rw [OrthonormalBasis.reindex_apply,
    (Matrix.toEuclideanLin L).norm_apply_rightSingularBasis]; simp

private lemma norm_sq_toEuclideanLin_eq_sum {𝕜 : Type*} [RCLike 𝕜] {m k : ℕ}
    (L : Matrix (Fin m) (Fin k) 𝕜) (x : EuclideanSpace 𝕜 (Fin k)) :
    ‖Matrix.toEuclideanLin L x‖ ^ 2 =
      ∑ i : Fin k, (Matrix.toEuclideanLin L).singularValues i ^ 2 *
        ‖(rightSingularEuclideanBasis L).repr x i‖ ^ 2 := by
  have hre := LinearMap.re_inner_apply_self_eq_sum_of_eigenbasis
    (LinearMap.adjoint (Matrix.toEuclideanLin L) ∘ₗ Matrix.toEuclideanLin L)
    (rightSingularEuclideanBasis L) (rightSingularEuclideanBasis_eig L) x
  rwa [LinearMap.comp_apply, LinearMap.adjoint_inner_left, inner_self_eq_norm_sq] at hre

/-- Lower bound `(Matrix.toEuclideanLin L).singularValues n * ‖x‖ ≤ ‖Matrix.toEuclideanLin L x‖`. -/
theorem singularValues_last_mul_norm_le {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (L : Matrix (Fin m) (Fin (n + 1)) 𝕜) (x : EuclideanSpace 𝕜 (Fin (n + 1))) :
    (Matrix.toEuclideanLin L).singularValues n * ‖x‖ ≤ ‖Matrix.toEuclideanLin L x‖ := by
  set T := Matrix.toEuclideanLin L
  set e := rightSingularEuclideanBasis L
  have hparseval : ∑ i : Fin (n + 1), ‖e.repr x i‖ ^ 2 = ‖x‖ ^ 2 := by
    simp_rw [e.repr_apply_apply]; exact e.sum_sq_norm_inner_right x
  have hsq : (T.singularValues n * ‖x‖) ^ 2 ≤ ‖T x‖ ^ 2 := by
    rw [mul_pow, ← hparseval, Finset.mul_sum, norm_sq_toEuclideanLin_eq_sum L x]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
      (T.sq_singularValues_antitone (Nat.lt_succ_iff.mp i.2)) (sq_nonneg _)
  exact (pow_le_pow_iff_left₀
    (mul_nonneg (T.singularValues_nonneg n) (norm_nonneg x)) (norm_nonneg _) two_ne_zero).mp hsq

/-- Existence of a unit right singular vector attaining the smallest singular value `σ_n` as the
global minimum of `‖Matrix.toEuclideanLin L u‖` on the unit sphere `{u | ‖u‖ = 1}`. -/
theorem exists_unit_least_singularValue_matrix {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (L : Matrix (Fin m) (Fin (n + 1)) 𝕜) :
    (∃ w : EuclideanSpace 𝕜 (Fin (n + 1)),
      ‖w‖ = 1 ∧ ‖Matrix.toEuclideanLin L w‖ = (Matrix.toEuclideanLin L).singularValues n) ∧
    IsLeast ((fun u ↦ ‖Matrix.toEuclideanLin L u‖) '' {u | ‖u‖ = 1})
      ((Matrix.toEuclideanLin L).singularValues n) := by
  let w₀ := rightSingularEuclideanBasis L (Fin.last n)
  have hw₀_norm : ‖w₀‖ = 1 := (rightSingularEuclideanBasis L).norm_eq_one (Fin.last n)
  have hw₀_val : ‖Matrix.toEuclideanLin L w₀‖ = (Matrix.toEuclideanLin L).singularValues n := by
    simpa [w₀, Fin.val_last] using norm_rightSingularEuclideanBasis L (Fin.last n)
  refine ⟨⟨w₀, hw₀_norm, hw₀_val⟩, ⟨⟨w₀, hw₀_norm, hw₀_val⟩, ?_⟩⟩
  rintro _ ⟨u, hu : ‖u‖ = 1, rfl⟩
  simpa [hu] using singularValues_last_mul_norm_le L u

/-- Right-singular-vector characterization of unit-sphere least-squares minimization: for any
`L : Matrix (Fin m) (Fin (n + 1)) 𝕜` and unit vector `w` (`‖w‖ = 1`), minimizing
`‖Matrix.toEuclideanLin L u‖` on `{u | ‖u‖ = 1}`, attaining the smallest singular value `σ_n`,
and satisfying `Matrix.toEuclideanLin (Lᴴ * L) w = σ_n^2 • w` are mutually equivalent. -/
theorem isLeast_norm_toEuclideanLin_iff {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (L : Matrix (Fin m) (Fin (n + 1)) 𝕜) {w : EuclideanSpace 𝕜 (Fin (n + 1))} (hw : ‖w‖ = 1) :
    (IsLeast ((fun u ↦ ‖Matrix.toEuclideanLin L u‖) '' {u | ‖u‖ = 1})
        ‖Matrix.toEuclideanLin L w‖ ↔
      ‖Matrix.toEuclideanLin L w‖ = (Matrix.toEuclideanLin L).singularValues n) ∧
    (‖Matrix.toEuclideanLin L w‖ = (Matrix.toEuclideanLin L).singularValues n ↔
      Matrix.toEuclideanLin (Lᴴ * L) w =
        (((Matrix.toEuclideanLin L).singularValues n : ℝ) ^ 2 : 𝕜) • w) := by
  set T := Matrix.toEuclideanLin L
  set e := rightSingularEuclideanBasis L
  have hleast_σ := (exists_unit_least_singularValue_matrix L).2
  refine ⟨⟨fun h ↦ h.unique hleast_σ, fun h ↦ h ▸ hleast_σ⟩, ?_⟩
  rw [toEuclideanLin_conjTranspose_mul_self]
  have hparseval : ∑ i : Fin (n + 1), ‖e.repr w i‖ ^ 2 = 1 := by
    calc ∑ i : Fin (n + 1), ‖e.repr w i‖ ^ 2
        = ‖w‖ ^ 2 := by simp_rw [e.repr_apply_apply]; exact e.sum_sq_norm_inner_right w
      _ = 1 := by rw [hw, one_pow]
  constructor
  · intro hnorm
    have hdiff_zero :
        ∑ i : Fin (n + 1), (T.singularValues i ^ 2 - T.singularValues n ^ 2) *
          ‖e.repr w i‖ ^ 2 = 0 := by
      calc ∑ i : Fin (n + 1), (T.singularValues i ^ 2 - T.singularValues n ^ 2) * ‖e.repr w i‖ ^ 2
          = (∑ i : Fin (n + 1), T.singularValues i ^ 2 * ‖e.repr w i‖ ^ 2) -
              T.singularValues n ^ 2 * ∑ i : Fin (n + 1), ‖e.repr w i‖ ^ 2 := by
            simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ = ‖T w‖ ^ 2 - T.singularValues n ^ 2 * 1 := by
            rw [← norm_sq_toEuclideanLin_eq_sum L w, hparseval]
        _ = 0 := by rw [hnorm, mul_one, sub_self]
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))),
        0 ≤ (T.singularValues i ^ 2 - T.singularValues n ^ 2) * ‖e.repr w i‖ ^ 2 := fun i _ ↦
      mul_nonneg (sub_nonneg.mpr (T.sq_singularValues_antitone (Nat.lt_succ_iff.mp i.2)))
        (sq_nonneg _)
    have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff_zero
    apply e.repr.injective
    ext i
    rw [e.repr_apply_of_eigenbasis (LinearMap.adjoint T ∘ₗ T)
      (μ := fun k ↦ ((T.singularValues k ^ 2 : ℝ) : 𝕜)) (rightSingularEuclideanBasis_eig L) w i,
      map_smul, PiLp.smul_apply, smul_eq_mul]
    rcases mul_eq_zero.mp (hterm_zero i (Finset.mem_univ i)) with hσ | hcoord
    · rw [sub_eq_zero.mp hσ]; push_cast; rfl
    · simp [norm_eq_zero.mp (sq_eq_zero_iff.mp hcoord)]
  · intro heig
    have hinner :
        RCLike.re ⟪(LinearMap.adjoint T ∘ₗ T) w, w⟫_𝕜 =
          RCLike.re ⟪(((T.singularValues n : ℝ) ^ 2 : 𝕜) • w), w⟫_𝕜 := by rw [heig]
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, inner_self_eq_norm_sq,
      ← RCLike.ofReal_pow, inner_smul_real_left, RCLike.smul_re, inner_self_eq_norm_sq,
      hw, one_pow, mul_one] at hinner
    exact (sq_eq_sq₀ (norm_nonneg _) (T.singularValues_nonneg n)).mp hinner

/-- Specialization of the right-singular-vector least-squares equivalence to the complex AAA
Loewner matrix `aaaLoewnerMatrix f t z y` and the Euclidean linearized residual vector. -/
theorem aaaLoewnerMatrix_least_singularVector_iff {m n : ℕ}
    (f : ℂ → ℂ) (t : Fin m → ℂ) (z y : Fin (n + 1) → ℂ)
    {w : EuclideanSpace ℂ (Fin (n + 1))} (hw : ‖w‖ = 1) :
    let L := aaaLoewnerMatrix f t z y
    (IsLeast ((fun u : EuclideanSpace ℂ (Fin (n + 1)) ↦
        ‖WithLp.toLp 2 (fun i ↦ aaaLinearizedResidual f z y u.ofLp (t i))‖) '' {u | ‖u‖ = 1})
        ‖WithLp.toLp 2 (fun i ↦ aaaLinearizedResidual f z y w.ofLp (t i))‖ ↔
      ‖Matrix.toEuclideanLin L w‖ = (Matrix.toEuclideanLin L).singularValues n) ∧
    (‖Matrix.toEuclideanLin L w‖ = (Matrix.toEuclideanLin L).singularValues n ↔
      Matrix.toEuclideanLin (Lᴴ * L) w =
        (((Matrix.toEuclideanLin L).singularValues n : ℝ) ^ 2 : ℂ) • w) := by
  intro L
  have hvec : ∀ u : EuclideanSpace ℂ (Fin (n + 1)),
      WithLp.toLp 2 (fun i ↦ aaaLinearizedResidual f z y u.ofLp (t i)) =
        Matrix.toEuclideanLin L u := fun u ↦ by
    rw [← aaaLoewnerMatrix_mulVec f t z y u.ofLp]; rfl
  simp_rw [hvec]
  exact isLeast_norm_toEuclideanLin_iff L hw

end LoewnerAndSVD

/-! ### Arrowhead Generalized Eigenvalue Pole Pencil and Greedy AAA Step -/

section PolesAndGreedyStep

/-- Under distinct support nodes `z : Fin (n + 1) → K` and coprime cleared polynomials, every
barycentric weight `w j` is nonzero and `barycentricClearedDen z w` is nonzero. -/
theorem weight_ne_zero_and_clearedDen_ne_zero_of_isCoprime {K : Type*} [Field K] {n : ℕ}
    {z y w : Fin (n + 1) → K} (hz : Function.Injective z)
    (hcop : IsCoprime (barycentricClearedNum z y w) (barycentricClearedDen z w)) :
    (∀ j, w j ≠ 0) ∧ barycentricClearedDen z w ≠ 0 := by
  have hw : ∀ j, w j ≠ 0 := by
    intro j hj0
    have hnum_root : (barycentricClearedNum z y w).IsRoot (z j) := by
      rw [Polynomial.IsRoot.def, barycentricClearedNum_def,
        eval_barycentricClearedPoly_node, hj0, mul_zero, zero_mul]
    have hden_root : (barycentricClearedDen z w).IsRoot (z j) := by
      rw [Polynomial.IsRoot.def, barycentricClearedDen_def,
        eval_barycentricClearedPoly_node, hj0, zero_mul]
    exact Polynomial.not_isUnit_X_sub_C (z j)
      (hcop.isUnit_of_dvd' (Polynomial.dvd_iff_isRoot.mpr hnum_root)
        (Polynomial.dvd_iff_isRoot.mpr hden_root))
  refine ⟨hw, fun hQ0 ↦ ?_⟩
  have heval0 : (barycentricClearedDen z w).eval (z 0) = 0 := by simp [hQ0]
  rw [barycentricClearedDen_def, eval_barycentricClearedPoly_node] at heval0
  have hprod : ∏ k ∈ Finset.univ.erase (0 : Fin (n + 1)), (z 0 - z k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk ↦
      sub_ne_zero.mpr (hz.ne (Finset.ne_of_mem_erase hk)).symm
  exact mul_ne_zero (hw 0) hprod heval0

/-- Generalized arrowhead eigenvalue characterization of poles across all `μ : ℂ`: when `z` is
injective and the cleared polynomials are coprime, `μ` is a root of
`(barycentricRatFunc z y w).denom` (equivalently `μ ∈ (barycentricRatFunc z y w).denom.roots`) if
and only if `(Complex.arrowheadMatrix z w - μ • Complex.arrowheadMassMatrix n).det = 0`. -/
theorem isRoot_denom_barycentricRatFunc_iff_det_arrowheadMatrix {n : ℕ}
    {z y w : Fin (n + 1) → ℂ} (hz : Function.Injective z)
    (hcop : IsCoprime (barycentricClearedNum z y w) (barycentricClearedDen z w)) (μ : ℂ) :
    ((barycentricRatFunc z y w).denom.IsRoot μ ↔
        μ ∈ (barycentricRatFunc z y w).denom.roots) ∧
      ((barycentricRatFunc z y w).denom.IsRoot μ ↔
        (Complex.arrowheadMatrix z w - μ • Complex.arrowheadMassMatrix n).det = 0) := by
  have hroots :
      (barycentricRatFunc z y w).denom.IsRoot μ ↔ μ ∈ (barycentricRatFunc z y w).denom.roots :=
    (Polynomial.mem_roots (RatFunc.denom_ne_zero (barycentricRatFunc z y w))).symm
  obtain ⟨_, hQ⟩ := weight_ne_zero_and_clearedDen_ne_zero_of_isCoprime hz hcop
  obtain ⟨_, hass_den⟩ := associated_num_and_denom_barycentricRatFunc hQ hcop
  have hisRoot_iff :
      (barycentricRatFunc z y w).denom.IsRoot μ ↔ (barycentricClearedDen z w).IsRoot μ := by
    simp only [Polynomial.IsRoot.def]
    exact ⟨fun h ↦ Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hass_den.dvd h,
      fun h ↦ Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hass_den.symm.dvd h⟩
  refine ⟨hroots, hisRoot_iff.trans ?_⟩
  rw [Polynomial.IsRoot.def, barycentricClearedDen_eq_barycentricDenPoly,
    Complex.det_arrowheadMatrix_sub_smul]
  simp [pow_ne_zero (n + 1) (neg_ne_zero.mpr (one_ne_zero' ℂ))]

/-- Spectral pole characterization off the support nodes (`μ ∉ Set.range z`): under distinct
support nodes and coprime cleared polynomials, `μ` is a pole of `barycentricRatFunc z y w` if and
only if `Complex.barycentricDen z w μ = 0`, if and only if `μ` is a generalized eigenvalue of
`(Complex.arrowheadMatrix z w, Complex.arrowheadMassMatrix n)`. -/
theorem isRoot_denom_barycentricRatFunc_iff_of_notMem_range {n : ℕ}
    {z y w : Fin (n + 1) → ℂ} (hz : Function.Injective z)
    (hcop : IsCoprime (barycentricClearedNum z y w) (barycentricClearedDen z w))
    {μ : ℂ} (hμ : μ ∉ Set.range z) :
    ((barycentricRatFunc z y w).denom.IsRoot μ ↔ Complex.barycentricDen z w μ = 0) ∧
      ((barycentricRatFunc z y w).denom.IsRoot μ ↔
        (Complex.arrowheadMatrix z w - μ • Complex.arrowheadMassMatrix n).det = 0) := by
  have hdet := (isRoot_denom_barycentricRatFunc_iff_det_arrowheadMatrix hz hcop μ).2
  exact ⟨hdet.trans (Complex.det_arrowheadMatrix_sub_smul_eq_zero_iff hμ), hdet⟩

/-- Generalized arrowhead eigenvalue characterization of roots across all `μ : ℂ`: when `z` is
injective and the cleared polynomials are coprime, `μ` is a root of
`(barycentricRatFunc z y w).num` if and only if
`(Complex.arrowheadMatrix z (fun k ↦ y k * w k) - μ • Complex.arrowheadMassMatrix n).det = 0`. -/
theorem isRoot_num_barycentricRatFunc_iff_det_arrowheadMatrix {n : ℕ}
    {z y w : Fin (n + 1) → ℂ} (hz : Function.Injective z)
    (hcop : IsCoprime (barycentricClearedNum z y w) (barycentricClearedDen z w)) (μ : ℂ) :
    (barycentricRatFunc z y w).num.IsRoot μ ↔
      (Complex.arrowheadMatrix z (fun k ↦ y k * w k) -
        μ • Complex.arrowheadMassMatrix n).det = 0 := by
  obtain ⟨_, hQ⟩ := weight_ne_zero_and_clearedDen_ne_zero_of_isCoprime hz hcop
  obtain ⟨hass_num, _⟩ := associated_num_and_denom_barycentricRatFunc hQ hcop
  have hisRoot_iff :
      (barycentricRatFunc z y w).num.IsRoot μ ↔ (barycentricClearedNum z y w).IsRoot μ := by
    simp only [Polynomial.IsRoot.def]
    exact ⟨fun h ↦ Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hass_num.dvd h,
      fun h ↦ Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hass_num.symm.dvd h⟩
  refine hisRoot_iff.trans ?_
  rw [Polynomial.IsRoot.def, barycentricClearedNum_def, ← barycentricClearedDen_def,
    barycentricClearedDen_eq_barycentricDenPoly,
    Complex.det_arrowheadMatrix_sub_smul z (fun k ↦ y k * w k) μ]
  simp [pow_ne_zero (n + 1) (neg_ne_zero.mpr (one_ne_zero' ℂ))]

/-- Spectral root characterization off the support nodes (`μ ∉ Set.range z`): under distinct
support nodes and coprime cleared polynomials, `μ` is a root of `(barycentricRatFunc z y w).num` if
and only if `Complex.barycentricNum z y w μ = 0`, if and only if `μ` is a generalized eigenvalue of
`(Complex.arrowheadMatrix z (fun k ↦ y k * w k), Complex.arrowheadMassMatrix n)`. -/
theorem isRoot_num_barycentricRatFunc_iff_of_notMem_range {n : ℕ}
    {z y w : Fin (n + 1) → ℂ} (hz : Function.Injective z)
    (hcop : IsCoprime (barycentricClearedNum z y w) (barycentricClearedDen z w))
    {μ : ℂ} (hμ : μ ∉ Set.range z) :
    ((barycentricRatFunc z y w).num.IsRoot μ ↔ Complex.barycentricNum z y w μ = 0) ∧
      ((barycentricRatFunc z y w).num.IsRoot μ ↔
        (Complex.arrowheadMatrix z (fun k ↦ y k * w k) -
          μ • Complex.arrowheadMassMatrix n).det = 0) := by
  have hdet := isRoot_num_barycentricRatFunc_iff_det_arrowheadMatrix hz hcop μ
  exact ⟨hdet.trans (Complex.det_arrowheadMatrix_mul_sub_smul_eq_zero_iff hμ), hdet⟩

private lemma hasDerivAt_sum_div_sub {n : ℕ} (z g : Fin (n + 1) → ℂ) {μ : ℂ}
    (hμ : ∀ k, μ ≠ z k) :
    HasDerivAt (fun ζ ↦ ∑ k, g k / (ζ - z k)) (-(∑ k, g k / (μ - z k) ^ 2)) μ := by
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin (n + 1))),
      HasDerivAt (fun ζ ↦ g k / (ζ - z k)) (-g k / (μ - z k) ^ 2) μ := fun k _ ↦ by
    have hsub : HasDerivAt (fun ζ : ℂ ↦ ζ - z k) 1 μ := by
      simpa only [id_eq, sub_zero] using (hasDerivAt_id μ).sub_const (z k)
    convert (hasDerivAt_const μ (g k)).fun_div hsub (sub_ne_zero.mpr (hμ k)) using 1
    simp only [zero_mul, mul_one, zero_sub]
  simpa [Finset.sum_neg_distrib, neg_div] using HasDerivAt.fun_sum hterm

/-- Simple-pole residue limit formula for `Complex.barycentricEval`: at any point `μ ∉ Set.range z`
where `Complex.barycentricDen z w μ = 0` and `∑ k, w k / (μ - z k) ^ 2 ≠ 0`, the punctured product
`(ζ - μ) * Complex.barycentricEval z y w ζ` tends to
`-Complex.barycentricNum z y w μ / ∑ k, w k / (μ - z k) ^ 2` along `𝓝[≠] μ`. -/
theorem tendsto_sub_mul_barycentricEval_of_simple_pole {n : ℕ}
    {z y w : Fin (n + 1) → ℂ} {μ : ℂ} (hμ : μ ∉ Set.range z)
    (hden0 : Complex.barycentricDen z w μ = 0)
    (hderiv : ∑ k, w k / (μ - z k) ^ 2 ≠ 0) :
    Tendsto (fun ζ ↦ (ζ - μ) * Complex.barycentricEval z y w ζ) (𝓝[≠] μ)
      (𝓝 (-Complex.barycentricNum z y w μ / ∑ k, w k / (μ - z k) ^ 2)) := by
  have hμ_ne : ∀ k, μ ≠ z k := fun k hk ↦ hμ ⟨k, hk.symm⟩
  have hN_tend :
      Tendsto (Complex.barycentricNum z y w) (𝓝[≠] μ) (𝓝 (Complex.barycentricNum z y w μ)) :=
    (hasDerivAt_sum_div_sub z (fun k ↦ w k * y k) hμ_ne).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hD_deriv : HasDerivAt (Complex.barycentricDen z w) (-(∑ k, w k / (μ - z k) ^ 2)) μ :=
    hasDerivAt_sum_div_sub z w hμ_ne
  have hslope :
      Tendsto (fun ζ ↦ (ζ - μ)⁻¹ * Complex.barycentricDen z w ζ) (𝓝[≠] μ)
        (𝓝 (-(∑ k, w k / (μ - z k) ^ 2))) :=
    hD_deriv.tendsto_slope.congr fun ζ ↦ by simp [slope_def_module, hden0]
  have hneg_ne : -(∑ k, w k / (μ - z k) ^ 2) ≠ 0 := neg_ne_zero.mpr hderiv
  have hdiv :
      Tendsto
        (fun ζ ↦ Complex.barycentricNum z y w ζ / ((ζ - μ)⁻¹ * Complex.barycentricDen z w ζ))
        (𝓝[≠] μ) (𝓝 (-Complex.barycentricNum z y w μ / ∑ k, w k / (μ - z k) ^ 2)) := by
    simpa only [Pi.div_def, div_neg, neg_div] using hN_tend.div hslope hneg_ne
  have hne_nodes : ∀ᶠ ζ in 𝓝[≠] μ, ∀ k, ζ ≠ z k :=
    nhdsWithin_le_nhds (eventually_all.mpr fun k ↦ isOpen_ne.mem_nhds (hμ_ne k))
  have hslope_ne : ∀ᶠ ζ in 𝓝[≠] μ, (ζ - μ)⁻¹ * Complex.barycentricDen z w ζ ≠ 0 :=
    hslope.eventually (isOpen_ne.mem_nhds hneg_ne)
  refine hdiv.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin, hne_nodes, hslope_ne] with ζ hζμ hζz hζs
  have hsub_ne : ζ - μ ≠ 0 := sub_ne_zero.mpr hζμ
  have hden_ne : Complex.barycentricDen z w ζ ≠ 0 := right_ne_zero_of_mul hζs
  rw [Complex.barycentricEval_of_forall_ne hζz]
  field_simp [hsub_ne, hden_ne]

/-- Complex differentiability of `Complex.barycentricEval z y w` across any domain `D : Set ℂ`
containing no poles of `barycentricRatFunc z y w` (including across support nodes `z j ∈ D`),
when `z` is injective and the cleared polynomials are coprime. -/
theorem differentiableOn_barycentricEval_of_poles_disjoint {n : ℕ}
    {z y w : Fin (n + 1) → ℂ} (hz : Function.Injective z)
    (hcop : IsCoprime (barycentricClearedNum z y w) (barycentricClearedDen z w))
    {D : Set ℂ} (hpoles : ∀ μ ∈ D, ¬ (barycentricRatFunc z y w).denom.IsRoot μ) :
    DifferentiableOn ℂ (Complex.barycentricEval z y w) D := by
  obtain ⟨hw, _⟩ := weight_ne_zero_and_clearedDen_ne_zero_of_isCoprime hz hcop
  intro ζ hζD
  by_cases hζ : ζ ∈ Set.range z
  · obtain ⟨j, rfl⟩ := hζ
    exact (Complex.hasDerivAt_barycentricEval_support hz (hw j)).differentiableAt
      |>.differentiableWithinAt
  · have hden : Complex.barycentricDen z w ζ ≠ 0 := fun h0 ↦
      hpoles ζ hζD ((isRoot_denom_barycentricRatFunc_iff_of_notMem_range hz hcop hζ).1.mpr h0)
    exact (Complex.hasDerivAt_barycentricEval_of_ne hζ hden).differentiableAt
      |>.differentiableWithinAt

/-- Magnitude of the true AAA approximation residual `‖f(ζ) - r(ζ)‖` on `ℂ`. -/
noncomputable def aaaResidualNorm (f : ℂ → ℂ) {n : ℕ} (z y w : Fin (n + 1) → ℂ) (ζ : ℂ) : ℝ :=
  ‖f ζ - Complex.barycentricEval z y w ζ‖

/-- Definitional unfolding of `aaaResidualNorm`. -/
theorem aaaResidualNorm_def (f : ℂ → ℂ) {n : ℕ} (z y w : Fin (n + 1) → ℂ) (ζ : ℂ) :
    aaaResidualNorm f z y w ζ = ‖f ζ - Complex.barycentricEval z y w ζ‖ := by rfl

/-- Greedy worst-point selection: on any nonempty finite set `T` of remaining test points, there
exists `t_star ∈ T` maximizing `aaaResidualNorm f z y w` (`IsGreatest`). -/
theorem exists_aaaGreedyPoint (f : ℂ → ℂ) {n : ℕ} (z y w : Fin (n + 1) → ℂ)
    {T : Finset ℂ} (hT : T.Nonempty) :
    ∃ t_star ∈ T,
      IsGreatest (aaaResidualNorm f z y w '' (T : Set ℂ)) (aaaResidualNorm f z y w t_star) := by
  obtain ⟨t_star, ht_mem, ht_max⟩ := T.exists_max_image (aaaResidualNorm f z y w) hT
  exact ⟨t_star, ht_mem, ⟨⟨t_star, ht_mem, rfl⟩, fun _ ⟨t, ht, h⟩ ↦ h ▸ ht_max t ht⟩⟩

/-- Appending a new node `t_star ∉ Set.range z` via `Fin.snoc` preserves injectivity. -/
theorem injective_snoc_of_notMem_range {K : Type*} {k : ℕ} {z : Fin k → K}
    (hz : Function.Injective z) {t_star : K} (ht : t_star ∉ Set.range z) :
    Function.Injective (Fin.snoc z t_star) := by
  intro i j hij
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => rfl
    | cast j' =>
      simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
      exact absurd ⟨j', hij.symm⟩ ht
  | cast i' =>
    induction j using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
      exact absurd ⟨i', hij⟩ ht
    | cast j' =>
      simp only [Fin.snoc_castSucc] at hij
      exact congrArg Fin.castSucc (hz hij)

/-- Promoting `t_star ∉ Set.range z` with value `f t_star` and nonzero last weight
`w' (Fin.last (n + 1)) ≠ 0` yields zero residual at `t_star`. -/
@[simp]
theorem aaaResidualNorm_snoc_new_node (f : ℂ → ℂ) {n : ℕ}
    {z y : Fin (n + 1) → ℂ} (hz : Function.Injective z)
    {t_star : ℂ} (ht : t_star ∉ Set.range z)
    {w' : Fin (n + 2) → ℂ} (hw' : w' (Fin.last (n + 1)) ≠ 0) :
    aaaResidualNorm f (Fin.snoc z t_star) (Fin.snoc y (f t_star)) w' t_star = 0 := by
  have heval := Complex.barycentricEval_support (f := Fin.snoc y (f t_star))
    (injective_snoc_of_notMem_range hz ht) hw'
  simp only [Fin.snoc_last] at heval
  rw [aaaResidualNorm_def, heval, sub_self, norm_zero]

/-- Promoting `t_star` preserves zero residual at every prior node `z j` with `y j = f (z j)` and
`w' j.castSucc ≠ 0`. -/
theorem aaaResidualNorm_snoc_old_node (f : ℂ → ℂ) {n : ℕ}
    {z y : Fin (n + 1) → ℂ} (hz : Function.Injective z)
    {t_star : ℂ} (ht : t_star ∉ Set.range z)
    {w' : Fin (n + 2) → ℂ} {j : Fin (n + 1)} (hy : y j = f (z j)) (hw' : w' j.castSucc ≠ 0) :
    aaaResidualNorm f (Fin.snoc z t_star) (Fin.snoc y (f t_star)) w' (z j) = 0 := by
  have heval := Complex.barycentricEval_support (f := Fin.snoc y (f t_star))
    (injective_snoc_of_notMem_range hz ht) hw'
  simp only [Fin.snoc_castSucc] at heval
  rw [aaaResidualNorm_def, heval, hy, sub_self, norm_zero]

/-- Tolerance stopping criterion equivalence for a greedy maximizer `t_star ∈ T`. -/
theorem aaaGreedy_lt_tol_iff (f : ℂ → ℂ) {n : ℕ} (z y w : Fin (n + 1) → ℂ)
    {T : Finset ℂ} {t_star : ℂ} (ht_mem : t_star ∈ T)
    (hmax : IsGreatest (aaaResidualNorm f z y w '' (T : Set ℂ)) (aaaResidualNorm f z y w t_star))
    (tol : ℝ) :
    (∀ t ∈ T, aaaResidualNorm f z y w t < tol) ↔ aaaResidualNorm f z y w t_star < tol :=
  ⟨fun h ↦ h t_star ht_mem, fun htol t ht ↦ (hmax.2 ⟨t, ht, rfl⟩).trans_lt htol⟩

end PolesAndGreedyStep

/-! ### Non-Degenerate Intended-Domain Witness on `ℂ` -/

section IntendedDomainWitness

/-- Non-degenerate intended-domain sanity check on `ℂ` for `f(ζ) = (ζ - 2)⁻¹` with `3` distinct
nodes `z = ![-1, 0, 1]` and `3` disjoint test points `t = ![3, 4, 5]`: `u = (√26)⁻¹ • ![3, -4, 1]`
is a unit least-significant right singular vector of `aaaLoewnerMatrix f t z y`, the cleared
polynomials are coprime with pole `μ = 2` detected by `Complex.arrowheadMatrix`, and
`Complex.barycentricEval z y u.ofLp ζ = (ζ - 2)⁻¹` for every `ζ ≠ 2`. -/
theorem aaa_intended_domain_rational_witness :
    let f : ℂ → ℂ := fun ζ ↦ (ζ - 2)⁻¹
    let z : Fin 3 → ℂ := ![-1, 0, 1]
    let y : Fin 3 → ℂ := f ∘ z
    let t : Fin 3 → ℂ := ![3, 4, 5]
    let w : Fin 3 → ℂ := ![3, -4, 1]
    let u : EuclideanSpace ℂ (Fin 3) := ((Real.sqrt 26)⁻¹ : ℂ) • WithLp.toLp 2 w
    Function.Injective z ∧ Function.Injective t ∧ Disjoint (Set.range z) (Set.range t) ∧
      (∀ j, w j ≠ 0) ∧ ‖u‖ = 1 ∧
      IsLeast ((fun v ↦ ‖Matrix.toEuclideanLin (aaaLoewnerMatrix f t z y) v‖) '' {v | ‖v‖ = 1})
        ‖Matrix.toEuclideanLin (aaaLoewnerMatrix f t z y) u‖ ∧
      Matrix.toEuclideanLin
        ((aaaLoewnerMatrix f t z y)ᴴ * aaaLoewnerMatrix f t z y) u = 0 ∧
      IsCoprime (barycentricClearedNum z y w) (barycentricClearedDen z w) ∧
      (barycentricRatFunc z y w).denom.IsRoot 2 ∧
      (Complex.arrowheadMatrix z w - (2 : ℂ) • Complex.arrowheadMassMatrix 2).det = 0 ∧
      (∀ ζ : ℂ, ζ ≠ 2 → Complex.barycentricEval z y u.ofLp ζ = f ζ) := by
  intro f z y t w u
  have hz : Function.Injective z := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [z] at hij
  have ht : Function.Injective t := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [t] at hij
  have hdisj : Disjoint (Set.range z) (Set.range t) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩; fin_cases i <;> fin_cases j <;> norm_num [z, t] at hj
  have hw_ne : ∀ j, w j ≠ 0 := fun j ↦ by fin_cases j <;> norm_num [w]
  have hw_norm : ‖WithLp.toLp 2 w‖ = Real.sqrt 26 := by
    rw [← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 w)), EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three]
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h2 : (![(3 : ℂ), -4, 1] : Fin 3 → ℂ) 2 = 1 := rfl
    rw [h2]; norm_num
  have hc_ne : ((Real.sqrt 26)⁻¹ : ℂ) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, ← Complex.ofReal_inv, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ (Real.sqrt 26)⁻¹), hw_norm,
      inv_mul_cancel₀ (by positivity)]
  have hmulVec_w : (aaaLoewnerMatrix f t z y).mulVec w = 0 := by
    ext i; fin_cases i <;>
      · simp only [aaaLoewnerMatrix_mulVec_apply, aaaLinearizedResidual_def, Fin.sum_univ_three,
          f, z, y, t, w, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Pi.zero_apply]
        change ((-1 - 2)⁻¹ * 3 / (_ - -1) + (0 - 2)⁻¹ * -4 / (_ - 0) +
          (1 - 2)⁻¹ * 1 / (_ - 1)) - (_ - 2)⁻¹ * (3 / (_ - -1) + -4 / (_ - 0) + 1 / (_ - 1)) = 0
        norm_num
  have hLu : Matrix.toEuclideanLin (aaaLoewnerMatrix f t z y) u = 0 := by
    dsimp only [u]
    rw [map_smul, show Matrix.toEuclideanLin (aaaLoewnerMatrix f t z y) (WithLp.toLp 2 w) = 0 from
      by ext i; simpa using congrFun hmulVec_w i, smul_zero]
  have hσ2 : (Matrix.toEuclideanLin (aaaLoewnerMatrix f t z y)).singularValues 2 = 0 := by
    have hle := singularValues_last_mul_norm_le (aaaLoewnerMatrix f t z y) u
    rw [hu_norm, mul_one, hLu, norm_zero] at hle
    exact le_antisymm hle
      ((Matrix.toEuclideanLin (aaaLoewnerMatrix f t z y)).singularValues_nonneg 2)
  have hleast :
      IsLeast ((fun v ↦ ‖Matrix.toEuclideanLin (aaaLoewnerMatrix f t z y) v‖) '' {v | ‖v‖ = 1})
        ‖Matrix.toEuclideanLin (aaaLoewnerMatrix f t z y) u‖ :=
    (isLeast_norm_toEuclideanLin_iff (aaaLoewnerMatrix f t z y) hu_norm).1.mpr
      (by rw [hLu, norm_zero, hσ2])
  have hgram :
      Matrix.toEuclideanLin
        ((aaaLoewnerMatrix f t z y)ᴴ * aaaLoewnerMatrix f t z y) u = 0 := by
    simpa [hσ2] using (isLeast_norm_toEuclideanLin_iff (aaaLoewnerMatrix f t z y) hu_norm).2.mp
      (by rw [hLu, norm_zero, hσ2])
  have herase0 : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
  have herase1 : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
  have herase2 : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
  have hz2 : z 2 = 1 := rfl
  have hw2 : w 2 = 1 := rfl
  have hyw0 : y 0 * w 0 = -1 := by norm_num [y, f, z, w]
  have hyw1 : y 1 * w 1 = 2 := by norm_num [y, f, z, w]
  have hyw2 : y 2 * w 2 = -1 := by change (z 2 - 2)⁻¹ * w 2 = -1; rw [hz2, hw2]; norm_num
  have hP : barycentricClearedNum z y w = Polynomial.C (-2) := by
    rw [barycentricClearedNum_def, Fin.sum_univ_three, herase0, herase1, herase2,
      Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1), hyw0, hyw1, hyw2, hz2]
    simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, map_zero, map_one, map_ofNat]
    ring
  have hQ : barycentricClearedDen z w = -2 * Polynomial.X + Polynomial.C 4 := by
    rw [barycentricClearedDen_def, Fin.sum_univ_three, herase0, herase1, herase2,
      Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1), hz2, hw2]
    simp only [z, w, Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, map_zero, map_one,
      map_ofNat]
    ring
  have hcop : IsCoprime (barycentricClearedNum z y w) (barycentricClearedDen z w) :=
    hP ▸ ⟨Polynomial.C ((-2 : ℂ)⁻¹), 0, by
      rw [zero_mul, add_zero, ← Polynomial.C_mul, inv_mul_cancel₀ (by norm_num), map_one]⟩
  have hQ_root2 : (barycentricClearedDen z w).IsRoot 2 := by
    rw [Polynomial.IsRoot.def, hQ]; simp; ring
  have h2_not_range : (2 : ℂ) ∉ Set.range z := by
    rintro ⟨j, hj⟩; fin_cases j <;> norm_num [z] at hj
  have hden_root2 : (barycentricRatFunc z y w).denom.IsRoot 2 := by
    obtain ⟨_, hQ_ne⟩ := weight_ne_zero_and_clearedDen_ne_zero_of_isCoprime hz hcop
    obtain ⟨_, hass_den⟩ := associated_num_and_denom_barycentricRatFunc hQ_ne hcop
    exact Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hass_den.symm.dvd hQ_root2
  have hdet2 : (Complex.arrowheadMatrix z w - (2 : ℂ) • Complex.arrowheadMassMatrix 2).det = 0 :=
    (isRoot_denom_barycentricRatFunc_iff_of_notMem_range hz hcop h2_not_range).2.mp hden_root2
  have heval : ∀ ζ : ℂ, ζ ≠ 2 → Complex.barycentricEval z y u.ofLp ζ = f ζ := by
    intro ζ hζ
    have hu_ofLp : u.ofLp = ((Real.sqrt 26)⁻¹ : ℂ) • w := rfl
    rw [hu_ofLp, barycentricEval_smul z y w hc_ne ζ]
    have hden_ζ : (Complex.barycentricDenPoly z w).eval ζ ≠ 0 := by
      rw [← barycentricClearedDen_eq_barycentricDenPoly, hQ]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg,
        Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_C]
      exact fun h0 ↦ hζ (by linear_combination (-1 / 2 : ℂ) * h0)
    rw [Complex.barycentricEval_eq_poly_div_of_denPoly_ne_zero hz hden_ζ,
      ← barycentricClearedNum_eq_barycentricNumPoly,
      ← barycentricClearedDen_eq_barycentricDenPoly, hP, hQ]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg,
      Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_C, f]
    have hsub : ζ - 2 ≠ 0 := sub_ne_zero.mpr hζ
    rw [show -2 * ζ + 4 = -2 * (ζ - 2) by ring]
    field_simp [hsub]
  exact ⟨hz, ht, hdisj, hw_ne, hu_norm, hleast, hgram, hcop, hden_root2, hdet2, heval⟩

end IntendedDomainWitness

end Papers.arxiv_2512_06140
