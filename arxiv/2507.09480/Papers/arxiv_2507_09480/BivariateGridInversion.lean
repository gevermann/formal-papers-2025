module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guoyou Wang, Yihua Tan, Shiqi Liu,
   "Discrete Differential Principle for Continuous Smooth Function Representation",
   arXiv:2507.09480 (v1), https://arxiv.org/abs/2507.09480. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2507.09480/README.md.
-/

public import Papers.arxiv_2507_09480.BivariateOperator
public import Papers.arxiv_2507_09480.VandermondeInverse
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Bivariate Design Matrix, Kronecker-Vandermonde Invertibility, and Partial Derivative Recovery

This module formalizes Parts 3 and 4 of Appendix A ("The differential operator for multivariate
functions") of Wang, Tan, and Liu, *Discrete Differential Principle for Continuous Smooth Function
Representation* (`arXiv:2507.09480v1`), building on the bivariate Taylor carriers in
`Papers.«arxiv-2507.09480».BivariateOperator` and the univariate equidistant Vandermonde theory in
`Papers.«arxiv-2507.09480».VandermondeInverse`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2507.09480».bivariateDesignMatrix`,
  `Papers.«arxiv-2507.09480».bivariateDesignMatrix_mulVec`,
  `Papers.«arxiv-2507.09480».isUnit_bivariateDesignMatrix_iff_forall_existsUnique`, and
  `Papers.«arxiv-2507.09480».inv_bivariateDesignMatrix_mulVec_eval`: the $m \times m$ bivariate
  design matrix $A_{m \times m}$, matrix-vector evaluation $F_m = A_{m \times m} G_m$, full-rank
  uniqueness equivalence, and exact coefficient recovery $G_m = A_{m \times m}^{-1} F_m$.
* `Papers.«arxiv-2507.09480».bivariateSampleVec`,
  `Papers.«arxiv-2507.09480».estimatedBivariateCoeff`,
  `Papers.«arxiv-2507.09480».estimatedBivariatePartialDeriv`,
  `Papers.«arxiv-2507.09480».estimatedBivariatePartialDeriv_eq_factorial_mul`, and
  `Papers.«arxiv-2507.09480».estimatedBivariatePartialDeriv_eq_partialDeriv2D_of_poly`: sample
  vector $F_m^r$, estimated Taylor coefficient vector $G_m^e(p_0) = A_{m \times m}^{-1} F_m^r$,
  repaired partial derivative estimator $p_l! \, q_l! \, g_l^e(p_0)$, and exact polynomial
  partial derivative recovery.
* `Papers.«arxiv-2507.09480».exactBivariateTaylorVec`,
  `Papers.«arxiv-2507.09480».exactBivariatePartialDeriv_eq`,
  `Papers.«arxiv-2507.09480».bivariateSampleVec_triangular_eq`, and
  `Papers.«arxiv-2507.09480».estimatedBivariateCoeff_triangular_eq_add_inv_mulVec_remainder`:
  exact bivariate Taylor coefficient vector $G_m(p_0)$ and triangular residual decompositions
  $F_m^r = A_{m \times m} G_m(p_0) + R_N$ and $G_m^e(p_0) = G_m(p_0) + A_{m \times m}^{-1} R_N$.
* `Papers.«arxiv-2507.09480».det_kronecker_vandermonde`,
  `Papers.«arxiv-2507.09480».isUnit_kronecker_vandermonde`,
  `Papers.«arxiv-2507.09480».bivariateDesignMatrix_eq_submatrix_kronecker_vandermonde`,
  `Papers.«arxiv-2507.09480».det_bivariateDesignMatrix_of_tensorGrid_same_equiv`, and
  `Papers.«arxiv-2507.09480».isUnit_bivariateDesignMatrix_of_tensorGrid`: general Kronecker
  product factorization $V(u) \otimes V(v)$ and invertibility on Cartesian grids.
* `Papers.«arxiv-2507.09480».tensorEquidistantGrid` and
  `Papers.«arxiv-2507.09480».isUnit_bivariateDesignMatrix_tensorEquidistant`: invertibility of the
  $(n + 1)^2 \times (n + 1)^2$ design matrix on uniform tensor-product grids for $h, k \ne 0$.
* `Papers.«arxiv-2507.09480».phi9Exps`, `Papers.«arxiv-2507.09480».phi9Equiv`,
  `Papers.«arxiv-2507.09480».phi9SymmetricGrid`,
  `Papers.«arxiv-2507.09480».det_bivariateDesignMatrix_phi9`,
  `Papers.«arxiv-2507.09480».isUnit_bivariateDesignMatrix_phi9`, and
  `Papers.«arxiv-2507.09480».inv_bivariateDesignMatrix_phi9_mulVec`: explicit $3 \times 3$
  9-point neighborhood grid, closed-form determinant $\det(A_{9 \times 9}) = 64 h^9 k^9$, and
  invertibility for $h, k \ne 0$.
* `Papers.«arxiv-2507.09480».bivariateExp_satisfies_remainder_bounds` and
  `Papers.«arxiv-2507.09480».phi9_partialDeriv2D_recovery_witness`: concrete non-vacuity witnesses
  for the polar/Euclidean remainder bounds on $f(x, y) = e^{x + 2y}$ and exact derivative recovery
  on the symmetric $3 \times 3$ stencil.

## Source correspondence

* Appendix A (`sn-article.tex`, lines 1050–1099, Equations (25)–(30)): bivariate design matrix
  $A_{m \times m}$, $3 \times 3$ neighborhood system $F_9 = A_{9 \times 9} G_9$, uniform
  $(n + 1) \times (n + 1)$ grid invertibility, exact Taylor vector $G_m(p_0)$, and residual
  decomposition $G_m^e(p_0) = G_m(p_0) + A_{m \times m}^{-1} R_N$.
-/

@[expose] public section

namespace Papers.arxiv_2507_09480

open scoped BigOperators Matrix Kronecker

/-! ### Part 3: Bivariate Design Matrix, Kronecker-Vandermonde Invertibility, and Recovery -/

/-- The $m \times m$ bivariate design matrix
$A_{m \times m} = [\Phi_m(h_1, k_1)^T; \dots; \Phi_m(h_m, k_m)^T]$ evaluated at $m$ sample
displacements `pts : Fin m → ℝ × ℝ`. -/
def bivariateDesignMatrix {m : ℕ} (exps : Fin m → ℕ × ℕ) (pts : Fin m → ℝ × ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun r l ↦ bivariateBasisVec exps (pts r).1 (pts r).2 l

theorem bivariateDesignMatrix_def {m : ℕ} (exps : Fin m → ℕ × ℕ) (pts : Fin m → ℝ × ℝ) :
    bivariateDesignMatrix exps pts =
      Matrix.of fun r l ↦ bivariateBasisVec exps (pts r).1 (pts r).2 l := rfl

@[simp, grind =]
theorem bivariateDesignMatrix_apply {m : ℕ} (exps : Fin m → ℕ × ℕ) (pts : Fin m → ℝ × ℝ)
    (r l : Fin m) :
    bivariateDesignMatrix exps pts r l = (pts r).1 ^ (exps l).1 * (pts r).2 ^ (exps l).2 := rfl

/-- Matrix-vector evaluation across all $m$ sample nodes: $F_m = A_{m \times m} G_m$. -/
theorem bivariateDesignMatrix_mulVec {m : ℕ} (exps : Fin m → ℕ × ℕ) (pts : Fin m → ℝ × ℝ)
    (G : Fin m → ℝ) :
    bivariateDesignMatrix exps pts *ᵥ G =
      fun r ↦ bivariatePolyEval exps G (pts r).1 (pts r).2 := by
  ext r
  simp [Matrix.mulVec, dotProduct, bivariatePolyEval_eq_sum]

/-- Full-rank uniqueness equivalence: the design matrix $A_{m \times m}$ is invertible if and only
if for every right-hand side $F_m \in \mathbb{R}^m$, $A_{m \times m} G_m = F_m$ has a unique
solution $G_m \in \mathbb{R}^m$. -/
theorem isUnit_bivariateDesignMatrix_iff_forall_existsUnique {m : ℕ}
    (exps : Fin m → ℕ × ℕ) (pts : Fin m → ℝ × ℝ) :
    IsUnit (bivariateDesignMatrix exps pts) ↔
      ∀ F : Fin m → ℝ, ∃! G : Fin m → ℝ, bivariateDesignMatrix exps pts *ᵥ G = F := by
  let A := bivariateDesignMatrix exps pts
  constructor
  · intro hA F
    have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
    refine ⟨A⁻¹ *ᵥ F, ?_, ?_⟩
    · dsimp only
      change A *ᵥ (A⁻¹ *ᵥ F) = F
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    · intro G hG
      change A *ᵥ G = F at hG
      rw [← hG, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  · intro huniq
    classical
    let col : Fin m → Fin m → ℝ := fun j ↦ (huniq (Pi.single j 1)).choose
    have hcol : ∀ j : Fin m, A *ᵥ col j = Pi.single j 1 :=
      fun j ↦ (huniq (Pi.single j 1)).choose_spec.1
    let B : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun k j ↦ col j k
    have hAB : A * B = 1 := by
      ext i j
      change (A *ᵥ col j) i = (1 : Matrix (Fin m) (Fin m) ℝ) i j
      rw [hcol j, Matrix.one_apply, Pi.single_apply]
    have hdet : A.det * B.det = 1 := by
      rw [← Matrix.det_mul, hAB, Matrix.det_one]
    exact (Matrix.isUnit_iff_isUnit_det A).mpr (IsUnit.of_mul_eq_one B.det hdet)

/-- Exact coefficient recovery $G_m = A_{m \times m}^{-1} F_m$ when $A_{m \times m}$ is
invertible. -/
theorem inv_bivariateDesignMatrix_mulVec_eval {m : ℕ} {exps : Fin m → ℕ × ℕ}
    {pts : Fin m → ℝ × ℝ} (hA : IsUnit (bivariateDesignMatrix exps pts)) (G : Fin m → ℝ) :
    (bivariateDesignMatrix exps pts)⁻¹ *ᵥ
        (fun r ↦ bivariatePolyEval exps G (pts r).1 (pts r).2) = G := by
  have hdet : IsUnit (bivariateDesignMatrix exps pts).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hA
  rw [← bivariateDesignMatrix_mulVec, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- The sample vector $F_m^r = (f(p_0 + (h_r, k_r)))_{r=0}^{m-1}$ of $f : \mathbb{R} \times
\mathbb{R} \to \mathbb{R}$ centered at $p_0$. -/
def bivariateSampleVec (f : ℝ × ℝ → ℝ) (p₀ : ℝ × ℝ) {m : ℕ}
    (pts : Fin m → ℝ × ℝ) : Fin m → ℝ :=
  fun r ↦ f (p₀.1 + (pts r).1, p₀.2 + (pts r).2)

theorem bivariateSampleVec_def (f : ℝ × ℝ → ℝ) (p₀ : ℝ × ℝ) {m : ℕ}
    (pts : Fin m → ℝ × ℝ) :
    bivariateSampleVec f p₀ pts = fun r ↦ f (p₀.1 + (pts r).1, p₀.2 + (pts r).2) := rfl

@[simp, grind =]
theorem bivariateSampleVec_apply (f : ℝ × ℝ → ℝ) (p₀ : ℝ × ℝ) {m : ℕ}
    (pts : Fin m → ℝ × ℝ) (r : Fin m) :
    bivariateSampleVec f p₀ pts r = f (p₀.1 + (pts r).1, p₀.2 + (pts r).2) := rfl

/-- The estimated bivariate Taylor coefficient vector
$G_m^e(p_0) = A_{m \times m}^{-1} F_m^r$. -/
noncomputable def estimatedBivariateCoeff (f : ℝ × ℝ → ℝ) (p₀ : ℝ × ℝ) {m : ℕ}
    (exps : Fin m → ℕ × ℕ) (pts : Fin m → ℝ × ℝ) : Fin m → ℝ :=
  (bivariateDesignMatrix exps pts)⁻¹ *ᵥ bivariateSampleVec f p₀ pts

theorem estimatedBivariateCoeff_def (f : ℝ × ℝ → ℝ) (p₀ : ℝ × ℝ) {m : ℕ}
    (exps : Fin m → ℕ × ℕ) (pts : Fin m → ℝ × ℝ) :
    estimatedBivariateCoeff f p₀ exps pts =
      (bivariateDesignMatrix exps pts)⁻¹ *ᵥ bivariateSampleVec f p₀ pts := rfl

/-- The repaired bivariate partial derivative estimator
$\frac{(p_l + q_l)!}{\binom{p_l + q_l}{p_l}} g_l^e(p_0) = p_l! \, q_l! \, g_l^e(p_0)$
corresponding to the $l$-th monomial $h^{p_l} k^{q_l}$. -/
noncomputable def estimatedBivariatePartialDeriv (f : ℝ × ℝ → ℝ) (p₀ : ℝ × ℝ) {m : ℕ}
    (exps : Fin m → ℕ × ℕ) (pts : Fin m → ℝ × ℝ) (l : Fin m) : ℝ :=
  (((exps l).1 + (exps l).2).factorial : ℝ) /
    (Nat.choose ((exps l).1 + (exps l).2) (exps l).1 : ℝ) *
    estimatedBivariateCoeff f p₀ exps pts l

theorem estimatedBivariatePartialDeriv_def (f : ℝ × ℝ → ℝ) (p₀ : ℝ × ℝ) {m : ℕ}
    (exps : Fin m → ℕ × ℕ) (pts : Fin m → ℝ × ℝ) (l : Fin m) :
    estimatedBivariatePartialDeriv f p₀ exps pts l =
      (((exps l).1 + (exps l).2).factorial : ℝ) /
        (Nat.choose ((exps l).1 + (exps l).2) (exps l).1 : ℝ) *
        estimatedBivariateCoeff f p₀ exps pts l := rfl

/-- Product-factorial simplification:
`estimatedBivariatePartialDeriv f p₀ exps pts l = (p_l)! * (q_l)! * g_l^e(p_0)`. -/
theorem estimatedBivariatePartialDeriv_eq_factorial_mul (f : ℝ × ℝ → ℝ) (p₀ : ℝ × ℝ) {m : ℕ}
    (exps : Fin m → ℕ × ℕ) (pts : Fin m → ℝ × ℝ) (l : Fin m) :
    estimatedBivariatePartialDeriv f p₀ exps pts l =
      ((exps l).1.factorial : ℝ) * ((exps l).2.factorial : ℝ) *
        estimatedBivariateCoeff f p₀ exps pts l := by
  rw [estimatedBivariatePartialDeriv_def]
  have hcomb : (Nat.choose ((exps l).1 + (exps l).2) (exps l).1 : ℝ) *
      ((exps l).1.factorial : ℝ) * ((exps l).2.factorial : ℝ) =
      (((exps l).1 + (exps l).2).factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (exps l).1 (exps l).2)
    rw [Nat.add_sub_cancel_left] at h
    exact_mod_cast h
  have hc : (Nat.choose ((exps l).1 + (exps l).2) (exps l).1 : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right (exps l).1 (exps l).2)).ne'
  rw [← hcomb]
  field_simp

/-- When $f(p_0 + (h_r, k_r)) = \Phi_m(h_r, k_r)^T G$ on the sample stencil and $A_{m \times m}$
is invertible, `estimatedBivariateCoeff` recovers $G$ exactly. -/
theorem estimatedBivariateCoeff_of_eq_bivariatePolyEval (f : ℝ × ℝ → ℝ) (p₀ : ℝ × ℝ) {m : ℕ}
    {exps : Fin m → ℕ × ℕ} {pts : Fin m → ℝ × ℝ}
    (hA : IsUnit (bivariateDesignMatrix exps pts)) (G : Fin m → ℝ)
    (hf : ∀ r : Fin m,
      f (p₀.1 + (pts r).1, p₀.2 + (pts r).2) = bivariatePolyEval exps G (pts r).1 (pts r).2) :
    estimatedBivariateCoeff f p₀ exps pts = G := by
  have hsample : bivariateSampleVec f p₀ pts =
      fun r ↦ bivariatePolyEval exps G (pts r).1 (pts r).2 := by
    ext r
    exact hf r
  rw [estimatedBivariateCoeff_def, hsample]
  exact inv_bivariateDesignMatrix_mulVec_eval hA G

/-- Exact bivariate Taylor coefficient vector
$G_m(p_0) = (a_{p_0 + q_0, p_0}, \dots, a_{p_0 + q_{m-1}, p_0})^T$
corresponding to an exponent sequence `exps : Fin m → ℕ × ℕ` (Appendix A, Eq. (28)). -/
noncomputable def exactBivariateTaylorVec (f : ℝ × ℝ → ℝ) (p₀ : ℝ × ℝ) {m : ℕ}
    (exps : Fin m → ℕ × ℕ) : Fin m → ℝ :=
  fun l ↦ bivariateTaylorCoeff f p₀ ((exps l).1 + (exps l).2) (exps l).1

theorem exactBivariateTaylorVec_def (f : ℝ × ℝ → ℝ) (p₀ : ℝ × ℝ) {m : ℕ}
    (exps : Fin m → ℕ × ℕ) :
    exactBivariateTaylorVec f p₀ exps =
      fun l ↦ bivariateTaylorCoeff f p₀ ((exps l).1 + (exps l).2) (exps l).1 := rfl

@[simp, grind =]
theorem exactBivariateTaylorVec_apply (f : ℝ × ℝ → ℝ) (p₀ : ℝ × ℝ) {m : ℕ}
    (exps : Fin m → ℕ × ℕ) (l : Fin m) :
    exactBivariateTaylorVec f p₀ exps l =
      bivariateTaylorCoeff f p₀ ((exps l).1 + (exps l).2) (exps l).1 := rfl

/-- Exact partial derivative relation: for any exponent pair `(p_l, q_l) = exps l`,
$\frac{(p_l + q_l)!}{\binom{p_l + q_l}{p_l}} (G_m(p_0))_l =
\frac{\partial^{p_l + q_l} f}{\partial x^{p_l} \partial y^{q_l}}(p_0)$
(Appendix A, Eq. (28), line 1085). -/
theorem exactBivariatePartialDeriv_eq (f : ℝ × ℝ → ℝ) (p₀ : ℝ × ℝ) {m : ℕ}
    (exps : Fin m → ℕ × ℕ) (l : Fin m) :
    (((exps l).1 + (exps l).2).factorial : ℝ) /
        (Nat.choose ((exps l).1 + (exps l).2) (exps l).1 : ℝ) *
        exactBivariateTaylorVec f p₀ exps l =
      NumericalAnalysis.partialDeriv2D (exps l).1 (exps l).2 f p₀ := by
  rw [exactBivariateTaylorVec_apply, bivariateTaylorCoeff_def, Nat.add_sub_cancel_left]
  have hfac : (((exps l).1 + (exps l).2).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hc : (Nat.choose ((exps l).1 + (exps l).2) (exps l).1 : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right (exps l).1 (exps l).2)).ne'
  field_simp

/-- Sample-vector remainder decomposition on the triangular ZigZag basis:
$F_m^r = A_{m \times m} G_m(p_0) + R_N$ (Appendix A, Eq. (29)). -/
theorem bivariateSampleVec_triangular_eq (f : ℝ × ℝ → ℝ) (p₀ : ℝ × ℝ) (N : ℕ)
    (pts : Fin (triangularCount N) → ℝ × ℝ) :
    bivariateSampleVec f p₀ pts =
      bivariateDesignMatrix (triangularExps N) pts *ᵥ
          exactBivariateTaylorVec f p₀ (triangularExps N) +
        fun r ↦ bivariateRemainder f p₀ N (pts r).1 (pts r).2 := by
  ext r
  simp only [bivariateSampleVec_apply, Pi.add_apply, bivariateDesignMatrix_mulVec,
    exactBivariateTaylorVec_def, ← bivariateTruncatedTaylor_eq_bivariatePolyEval_triangular]
  exact eq_bivariateTruncatedTaylor_add_bivariateRemainder f p₀ N (pts r).1 (pts r).2

/-- Residual decomposition of the estimated bivariate Taylor coefficient vector:
$G_m^e(p_0) = G_m(p_0) + A_{m \times m}^{-1} R_N$ when $A_{m \times m}$ is invertible
(Appendix A, Eq. (30)). -/
theorem estimatedBivariateCoeff_triangular_eq_add_inv_mulVec_remainder
    (f : ℝ × ℝ → ℝ) (p₀ : ℝ × ℝ) (N : ℕ)
    {pts : Fin (triangularCount N) → ℝ × ℝ}
    (hA : IsUnit (bivariateDesignMatrix (triangularExps N) pts)) :
    estimatedBivariateCoeff f p₀ (triangularExps N) pts =
      exactBivariateTaylorVec f p₀ (triangularExps N) +
        (bivariateDesignMatrix (triangularExps N) pts)⁻¹ *ᵥ
          fun r ↦ bivariateRemainder f p₀ N (pts r).1 (pts r).2 := by
  have hdet : IsUnit (bivariateDesignMatrix (triangularExps N) pts).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hA
  rw [estimatedBivariateCoeff_def, bivariateSampleVec_triangular_eq, Matrix.mulVec_add,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

private lemma iteratedDeriv_sub_const_pow_at (m n : ℕ) (c : ℝ) :
    iteratedDeriv n (fun x : ℝ ↦ (x - c) ^ m) c =
      if n = m then (m.factorial : ℝ) else 0 := by
  rw [congrFun (iteratedDeriv_comp_sub_const n (fun y : ℝ ↦ y ^ m) c) c,
    sub_self, iteratedDeriv_pow]
  rcases lt_trichotomy n m with hlt | rfl | hgt
  · have hne : m - n ≠ 0 := by omega
    rw [zero_pow hne, mul_zero]; simp [hlt.ne]
  · rw [Nat.sub_self, pow_zero, mul_one, Nat.descFactorial_self]; simp
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hgt, Nat.cast_zero, zero_mul]; simp [hgt.ne']

private lemma partialDeriv2D_sum {ι : Type*} (s : Finset ι) (a b : ℕ)
    (g : ι → ℝ × ℝ → ℝ) (hg : ∀ k ∈ s, ContDiff ℝ (a + b : ℕ) (g k)) (p : ℝ × ℝ) :
    NumericalAnalysis.partialDeriv2D a b (fun q ↦ ∑ k ∈ s, g k q) p =
      ∑ k ∈ s, NumericalAnalysis.partialDeriv2D a b (g k) p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 := NumericalAnalysis.partialDeriv2D_const_mul a b 0 (fun _ ↦ 0) p
    simpa using h0
  | @insert k s hk ih =>
    have hg_k : ContDiff ℝ (a + b : ℕ) (g k) := hg k (Finset.mem_insert_self k s)
    have hg_s : ContDiff ℝ (a + b : ℕ) (fun q ↦ ∑ i ∈ s, g i q) :=
      ContDiff.sum fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hsum_fn : (fun q ↦ ∑ i ∈ insert k s, g i q) =
        fun q ↦ g k q + ∑ i ∈ s, g i q := by
      ext q
      exact Finset.sum_insert hk
    rw [hsum_fn, Finset.sum_insert hk,
      NumericalAnalysis.partialDeriv2D_add le_rfl isOpen_univ
        hg_k.contDiffOn hg_s.contDiffOn (Set.mem_univ p),
      ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))]

/-- Exact partial derivative recovery theorem: when `exps` is injective, $A_{m \times m}$ is
invertible, and $f(p) = \Phi_m(p.1 - p_0.1, p.2 - p_0.2)^T G$, `estimatedBivariatePartialDeriv`
recovers `NumericalAnalysis.partialDeriv2D (exps l).1 (exps l).2 f p₀` exactly. -/
theorem estimatedBivariatePartialDeriv_eq_partialDeriv2D_of_poly {f : ℝ × ℝ → ℝ}
    {p₀ : ℝ × ℝ} {m : ℕ} {exps : Fin m → ℕ × ℕ} {pts : Fin m → ℝ × ℝ} {G : Fin m → ℝ}
    (hexps : Function.Injective exps) (hA : IsUnit (bivariateDesignMatrix exps pts))
    (hf : f = fun p : ℝ × ℝ ↦ bivariatePolyEval exps G (p.1 - p₀.1) (p.2 - p₀.2))
    (l : Fin m) :
    estimatedBivariatePartialDeriv f p₀ exps pts l =
      NumericalAnalysis.partialDeriv2D (exps l).1 (exps l).2 f p₀ := by
  have hcoeff : estimatedBivariateCoeff f p₀ exps pts = G := by
    refine estimatedBivariateCoeff_of_eq_bivariatePolyEval f p₀ hA G fun r ↦ ?_
    rw [hf]
    dsimp only
    rw [add_sub_cancel_left, add_sub_cancel_left]
  rw [estimatedBivariatePartialDeriv_eq_factorial_mul, hcoeff]
  have hf_sum : f = fun q : ℝ × ℝ ↦
      ∑ k : Fin m, G k * ((q.1 - p₀.1) ^ (exps k).1 * (q.2 - p₀.2) ^ (exps k).2) := by
    ext q
    rw [hf]
    dsimp only
    rw [bivariatePolyEval_eq_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hf_sum, partialDeriv2D_sum Finset.univ (exps l).1 (exps l).2 _ (fun k _ ↦
    contDiff_const.mul (((contDiff_fst.sub contDiff_const).pow (exps k).1).mul
      ((contDiff_snd.sub contDiff_const).pow (exps k).2))) p₀]
  rw [Finset.sum_eq_single l]
  · rw [NumericalAnalysis.partialDeriv2D_const_mul,
      NumericalAnalysis.partialDeriv2D_mul_sep (exps l).1 (exps l).2
        (fun x ↦ (x - p₀.1) ^ (exps l).1) (fun y ↦ (y - p₀.2) ^ (exps l).2) p₀,
      iteratedDeriv_sub_const_pow_at (exps l).1 (exps l).1 p₀.1,
      iteratedDeriv_sub_const_pow_at (exps l).2 (exps l).2 p₀.2]
    simp only [↓reduceIte]
    ring
  · intro k _ hkl
    rw [NumericalAnalysis.partialDeriv2D_const_mul,
      NumericalAnalysis.partialDeriv2D_mul_sep (exps l).1 (exps l).2
        (fun x ↦ (x - p₀.1) ^ (exps k).1) (fun y ↦ (y - p₀.2) ^ (exps k).2) p₀,
      iteratedDeriv_sub_const_pow_at (exps k).1 (exps l).1 p₀.1,
      iteratedDeriv_sub_const_pow_at (exps k).2 (exps l).2 p₀.2]
    by_cases h1 : (exps l).1 = (exps k).1
    · have h2 : (exps l).2 ≠ (exps k).2 := by
        intro h2eq
        exact hkl (hexps (Prod.ext h1 h2eq)).symm
      simp [h1, h2]
    · simp [h1]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ l))

/-- Determinant of the Kronecker product of two $N \times N$ Vandermonde matrices:
$\det(V(u) \otimes V(v)) = \det(V(u))^N \det(V(v))^N$. -/
theorem det_kronecker_vandermonde {N : ℕ} (u v : Fin N → ℝ) :
    (Matrix.kroneckerMap (· * ·) (Matrix.vandermonde u) (Matrix.vandermonde v)).det =
      (Matrix.vandermonde u).det ^ N * (Matrix.vandermonde v).det ^ N := by
  simpa using Matrix.det_kronecker (Matrix.vandermonde u) (Matrix.vandermonde v)

/-- The Kronecker product of two $N \times N$ Vandermonde matrices on distinct horizontal offsets
$u$ and distinct vertical offsets $v$ has nonzero determinant. -/
theorem det_kronecker_vandermonde_ne_zero {N : ℕ} {u v : Fin N → ℝ}
    (hu : Function.Injective u) (hv : Function.Injective v) :
    (Matrix.kroneckerMap (· * ·) (Matrix.vandermonde u) (Matrix.vandermonde v)).det ≠ 0 := by
  rw [det_kronecker_vandermonde]
  exact mul_ne_zero (pow_ne_zero N (Matrix.det_vandermonde_ne_zero_iff.mpr hu))
    (pow_ne_zero N (Matrix.det_vandermonde_ne_zero_iff.mpr hv))

/-- The Kronecker product of two $N \times N$ Vandermonde matrices on distinct offsets $u$ and $v$
is invertible. -/
theorem isUnit_kronecker_vandermonde {N : ℕ} {u v : Fin N → ℝ}
    (hu : Function.Injective u) (hv : Function.Injective v) :
    IsUnit (Matrix.kroneckerMap (· * ·) (Matrix.vandermonde u) (Matrix.vandermonde v)) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact det_kronecker_vandermonde_ne_zero hu hv

private theorem isUnit_submatrix_equiv {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {M : Matrix α α ℝ} (hM : IsUnit M)
    (e₁ e₂ : β ≃ α) :
    IsUnit (M.submatrix e₁ e₂) := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  let B : Matrix β β ℝ := M⁻¹.submatrix e₂ e₁
  have hMB : M.submatrix e₁ e₂ * B = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, B]
    have hsum : (∑ k : β, M (e₁ i) (e₂ k) * M⁻¹ (e₂ k) (e₁ j)) =
        ∑ a : α, M (e₁ i) a * M⁻¹ a (e₁ j) :=
      e₂.sum_comp (fun a ↦ M (e₁ i) a * M⁻¹ a (e₁ j))
    rw [hsum]
    change (M * M⁻¹) (e₁ i) (e₁ j) = (1 : Matrix β β ℝ) i j
    rw [Matrix.mul_nonsing_inv _ hdet]
    simp [Matrix.one_apply, e₁.injective.eq_iff]
  have hdet_mul : (M.submatrix e₁ e₂).det * B.det = 1 := by
    rw [← Matrix.det_mul, hMB, Matrix.det_one]
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (IsUnit.of_mul_eq_one B.det hdet_mul)

/-- Reindexed Kronecker factorization of the bivariate design matrix $A_{m \times m}$ on a
tensor-product grid $\{(u_a, v_b)\}$ and tensor-product monomial basis $\{h^a k^b\}$. -/
theorem bivariateDesignMatrix_eq_submatrix_kronecker_vandermonde {m N : ℕ}
    (exps : Fin m → ℕ × ℕ) (pts : Fin m → ℝ × ℝ)
    (u v : Fin N → ℝ) (rowEquiv colEquiv : Fin m ≃ Fin N × Fin N)
    (hpts : ∀ r : Fin m, pts r = (u (rowEquiv r).1, v (rowEquiv r).2))
    (hexps : ∀ l : Fin m, exps l = (((colEquiv l).1 : ℕ), ((colEquiv l).2 : ℕ))) :
    bivariateDesignMatrix exps pts =
      (Matrix.kroneckerMap (· * ·) (Matrix.vandermonde u) (Matrix.vandermonde v)).submatrix
        rowEquiv colEquiv := by
  ext r l
  simp [bivariateDesignMatrix_apply, hpts r, hexps l]

/-- When `rowEquiv = colEquiv`, the determinant of the bivariate design matrix on an $N \times N$
Cartesian grid equals $\det(V(u))^N \det(V(v))^N$. -/
theorem det_bivariateDesignMatrix_of_tensorGrid_same_equiv {m N : ℕ}
    (exps : Fin m → ℕ × ℕ) (pts : Fin m → ℝ × ℝ)
    (u v : Fin N → ℝ) (e : Fin m ≃ Fin N × Fin N)
    (hpts : ∀ r : Fin m, pts r = (u (e r).1, v (e r).2))
    (hexps : ∀ l : Fin m, exps l = (((e l).1 : ℕ), ((e l).2 : ℕ))) :
    (bivariateDesignMatrix exps pts).det =
      (Matrix.vandermonde u).det ^ N * (Matrix.vandermonde v).det ^ N := by
  rw [bivariateDesignMatrix_eq_submatrix_kronecker_vandermonde exps pts u v e e hpts hexps]
  change (Matrix.reindex e.symm e.symm
    (Matrix.kroneckerMap (· * ·) (Matrix.vandermonde u) (Matrix.vandermonde v))).det = _
  rw [Matrix.det_reindex_self, det_kronecker_vandermonde]

/-- For any $N \times N$ tensor-product grid of sample displacements $(u_a, v_b)$ with distinct
horizontal and vertical offsets, the bivariate design matrix $A_{m \times m}$ is invertible. -/
theorem isUnit_bivariateDesignMatrix_of_tensorGrid {m N : ℕ}
    (exps : Fin m → ℕ × ℕ) (pts : Fin m → ℝ × ℝ)
    {u v : Fin N → ℝ} (hu : Function.Injective u) (hv : Function.Injective v)
    (rowEquiv colEquiv : Fin m ≃ Fin N × Fin N)
    (hpts : ∀ r : Fin m, pts r = (u (rowEquiv r).1, v (rowEquiv r).2))
    (hexps : ∀ l : Fin m, exps l = (((colEquiv l).1 : ℕ), ((colEquiv l).2 : ℕ))) :
    IsUnit (bivariateDesignMatrix exps pts) := by
  rw [bivariateDesignMatrix_eq_submatrix_kronecker_vandermonde
    exps pts u v rowEquiv colEquiv hpts hexps]
  exact isUnit_submatrix_equiv (isUnit_kronecker_vandermonde hu hv) rowEquiv colEquiv

/-- The $(n + 1) \times (n + 1)$ uniform tensor-product displacement grid
$\{(x_a, y_b)\}_{0 \le a, b \le n}$ centered at $(0, 0)$ with steps $h$ and $k$, ordered via
`finProdFinEquiv.symm` (`sn-article.tex`, Appendix A, line 1080). -/
noncomputable def tensorEquidistantGrid (n : ℕ) (h k : ℝ) :
    Fin ((n + 1) * (n + 1)) → ℝ × ℝ :=
  fun r ↦
    let p := finProdFinEquiv.symm r
    (equidistantNodes 0 h n p.1, equidistantNodes 0 k n p.2)

theorem tensorEquidistantGrid_def (n : ℕ) (h k : ℝ) :
    tensorEquidistantGrid n h k =
      fun r ↦
        let p := finProdFinEquiv.symm r
        (equidistantNodes 0 h n p.1, equidistantNodes 0 k n p.2) := rfl

@[simp, grind =]
theorem tensorEquidistantGrid_apply (n : ℕ) (h k : ℝ) (r : Fin ((n + 1) * (n + 1))) :
    tensorEquidistantGrid n h k r =
      (equidistantNodes 0 h n (finProdFinEquiv.symm r).1,
        equidistantNodes 0 k n (finProdFinEquiv.symm r).2) := rfl

/-- Invertibility of the $(n + 1)^2 \times (n + 1)^2$ bivariate design matrix on the uniform
tensor-product grid `tensorEquidistantGrid n h k` with tensor-product monomial basis
$\{h^a k^b\}_{0 \le a, b \le n}$ whenever $h \ne 0$ and $k \ne 0$ (`sn-article.tex`,
Appendix A, line 1080). -/
theorem isUnit_bivariateDesignMatrix_tensorEquidistant (n : ℕ) {h k : ℝ}
    (hh : h ≠ 0) (hk : k ≠ 0) :
    IsUnit (bivariateDesignMatrix
      (fun l : Fin ((n + 1) * (n + 1)) ↦
        (((finProdFinEquiv.symm l).1 : ℕ), ((finProdFinEquiv.symm l).2 : ℕ)))
      (tensorEquidistantGrid n h k)) :=
  isUnit_bivariateDesignMatrix_of_tensorGrid _ _
    (injective_equidistantNodes 0 hh n) (injective_equidistantNodes 0 hk n)
    finProdFinEquiv.symm finProdFinEquiv.symm
    (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- The explicit 9-element ZigZag exponent sequence for the $3 \times 3$ neighborhood basis
$\Phi_9(h, k) = [1, h, k, h^2, hk, k^2, h^2 k, h k^2, h^2 k^2]$. -/
def phi9Exps : Fin 9 → ℕ × ℕ :=
  ![(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2), (2, 1), (1, 2), (2, 2)]

theorem phi9Exps_def :
    phi9Exps = ![(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2), (2, 1), (1, 2), (2, 2)] := rfl

/-- The explicit equivalence `Fin 9 ≃ Fin 3 × Fin 3` enumerating $\{0, 1, 2\}^2$ in the order of
`phi9Exps`. -/
def phi9Equiv : Fin 9 ≃ Fin 3 × Fin 3 where
  toFun := ![(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2), (2, 1), (1, 2), (2, 2)]
  invFun p := ![![0, 2, 5], ![1, 4, 7], ![3, 6, 8]] p.1 p.2
  left_inv l := by fin_cases l <;> rfl
  right_inv := by rintro ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl

theorem phi9Exps_eq_phi9Equiv (l : Fin 9) :
    phi9Exps l = (((phi9Equiv l).1 : ℕ), ((phi9Equiv l).2 : ℕ)) := by
  fin_cases l <;> rfl

theorem phi9Exps_injective : Function.Injective phi9Exps := by
  intro l₁ l₂ h
  apply phi9Equiv.injective
  have h1 := (phi9Exps_eq_phi9Equiv l₁).symm.trans (h.trans (phi9Exps_eq_phi9Equiv l₂))
  ext <;> simp only [Prod.mk.injEq] at h1
  · exact h1.1
  · exact h1.2

/-- Any $3 \times 3$ Cartesian grid of distinct horizontal and vertical offsets makes the
$9 \times 9$ design matrix $A_{9 \times 9}$ for $\Phi_9(h, k)$ invertible. -/
theorem isUnit_bivariateDesignMatrix_phi9_of_injective
    {u v : Fin 3 → ℝ} (hu : Function.Injective u) (hv : Function.Injective v)
    (rowEquiv : Fin 9 ≃ Fin 3 × Fin 3) :
    IsUnit (bivariateDesignMatrix phi9Exps
      (fun r ↦ (u (rowEquiv r).1, v (rowEquiv r).2))) :=
  isUnit_bivariateDesignMatrix_of_tensorGrid phi9Exps _ hu hv rowEquiv phi9Equiv
    (fun _ ↦ rfl) phi9Exps_eq_phi9Equiv

/-- The symmetric $3 \times 3$ neighborhood displacement grid around $(x_0, y_0)$ with steps
$h, k$, ordered by `phi9Equiv`. -/
def phi9SymmetricGrid (h k : ℝ) : Fin 9 → ℝ × ℝ :=
  fun r ↦ (![-h, 0, h] (phi9Equiv r).1, ![-k, 0, k] (phi9Equiv r).2)

theorem phi9SymmetricGrid_def (h k : ℝ) :
    phi9SymmetricGrid h k =
      fun r ↦ (![-h, 0, h] (phi9Equiv r).1, ![-k, 0, k] (phi9Equiv r).2) := rfl

@[simp, grind =]
theorem phi9SymmetricGrid_apply (h k : ℝ) (r : Fin 9) :
    phi9SymmetricGrid h k r = (![-h, 0, h] (phi9Equiv r).1, ![-k, 0, k] (phi9Equiv r).2) := rfl

private theorem sym3_eq_equidistantNodes (h : ℝ) :
    ![-h, 0, h] = equidistantNodes 0 h 2 := by
  ext i
  fin_cases i <;> simp; ring

private theorem injective_sym3 {h : ℝ} (hh : h ≠ 0) :
    Function.Injective ![-h, 0, h] := by
  rw [sym3_eq_equidistantNodes]
  exact injective_equidistantNodes 0 hh 2

/-- Closed-form determinant of $A_{9 \times 9}$ on the symmetric $3 \times 3$ grid:
$\det(A_{9 \times 9}) = 64 h^9 k^9$. -/
theorem det_bivariateDesignMatrix_phi9 (h k : ℝ) :
    (bivariateDesignMatrix phi9Exps (phi9SymmetricGrid h k)).det = 64 * h ^ 9 * k ^ 9 := by
  rw [det_bivariateDesignMatrix_of_tensorGrid_same_equiv phi9Exps (phi9SymmetricGrid h k)
    ![-h, 0, h] ![-k, 0, k] phi9Equiv (fun _ ↦ rfl) phi9Exps_eq_phi9Equiv]
  have hdet : ∀ s : ℝ, (Matrix.vandermonde ![-s, 0, s]).det = 2 * s ^ 3 := by
    intro s
    rw [sym3_eq_equidistantNodes s, ← vandermondeMatrix_zero,
      det_vandermondeMatrix_equidistantNodes]
    norm_num [Nat.superFactorial]
    ring
  rw [hdet h, hdet k]
  ring

/-- Invertibility of $A_{9 \times 9}$ on the symmetric $3 \times 3$ neighborhood grid whenever
$h \ne 0$ and $k \ne 0$. -/
theorem isUnit_bivariateDesignMatrix_phi9 {h k : ℝ} (hh : h ≠ 0) (hk : k ≠ 0) :
    IsUnit (bivariateDesignMatrix phi9Exps (phi9SymmetricGrid h k)) :=
  isUnit_bivariateDesignMatrix_phi9_of_injective (injective_sym3 hh) (injective_sym3 hk) phi9Equiv

/-- Explicit recovery $G_9 = A_{9 \times 9}^{-1} F_9$ on the symmetric $3 \times 3$ grid
whenever $h \ne 0$ and $k \ne 0$. -/
theorem inv_bivariateDesignMatrix_phi9_mulVec {h k : ℝ} (hh : h ≠ 0) (hk : k ≠ 0)
    (G : Fin 9 → ℝ) :
    (bivariateDesignMatrix phi9Exps (phi9SymmetricGrid h k))⁻¹ *ᵥ
      (bivariateDesignMatrix phi9Exps (phi9SymmetricGrid h k) *ᵥ G) = G := by
  rw [bivariateDesignMatrix_mulVec]
  exact inv_bivariateDesignMatrix_mulVec_eval (isUnit_bivariateDesignMatrix_phi9 hh hk) G

/-! ### Part 4: Concrete Bivariate Intended-Domain Non-Vacuity Witnesses -/

private lemma iteratedDeriv_exp_const_mul (c : ℝ) :
    ∀ (n : ℕ) (x : ℝ), iteratedDeriv n (fun t : ℝ ↦ Real.exp (c * t)) x =
      c ^ n * Real.exp (c * x)
  | 0, x => by simp
  | n + 1, x => by
    have hd : deriv (fun t : ℝ ↦ Real.exp (c * t)) =
        fun t : ℝ ↦ c * Real.exp (c * t) := by
      ext t
      have hhas := ((hasDerivAt_id t).const_mul c).exp
      have hderiv : deriv (fun t : ℝ ↦ Real.exp (c * t)) t =
          Real.exp (c * t) * (c * 1) := hhas.deriv
      rw [hderiv]
      ring
    have hcd : ContDiffAt ℝ n (fun t : ℝ ↦ Real.exp (c * t)) x :=
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt
    rw [iteratedDeriv_succ', hd, iteratedDeriv_const_mul _ hcd,
      iteratedDeriv_exp_const_mul c n x, pow_succ']
    ring

/-- Concrete non-vacuity witness on the smooth non-polynomial exponential function
$f(x, y) = e^{x + 2y}$ at $(0, 0)$ with $N = 2$ and $\rho = 1/2$, instantiating both the polar
and Euclidean bivariate remainder bounds. -/
theorem bivariateExp_satisfies_remainder_bounds :
    let f : ℝ × ℝ → ℝ := fun p ↦ Real.exp (p.1 + 2 * p.2)
    let M : ℝ := 8 * Real.exp (3 / 2)
    ContDiff ℝ ⊤ f ∧
      (∀ a b : ℕ, ∀ p : ℝ × ℝ, NumericalAnalysis.partialDeriv2D a b f p = 2 ^ b * f p) ∧
      (∀ α : ℝ,
        |bivariateRemainder f (0, 0) 2 ((1 / 2) * Real.cos α) ((1 / 2) * Real.sin α)| ≤
          M * (1 / 2 : ℝ) ^ 3 / ((2 + 1).factorial : ℝ) *
            (|Real.cos α| + |Real.sin α|) ^ 3 ∧
        M * (1 / 2 : ℝ) ^ 3 / ((2 + 1).factorial : ℝ) * (|Real.cos α| + |Real.sin α|) ^ 3 ≤
          (2 : ℝ) ^ (((2 : ℝ) + 1) / 2) / ((2 + 1).factorial : ℝ) * M * (1 / 2 : ℝ) ^ 3) ∧
      (∀ h k : ℝ, Real.sqrt (h ^ 2 + k ^ 2) ≤ 1 / 2 →
        |bivariateRemainder f (0, 0) 2 h k| ≤
          (2 : ℝ) ^ (((2 : ℝ) + 1) / 2) / ((2 + 1).factorial : ℝ) *
            M * (Real.sqrt (h ^ 2 + k ^ 2)) ^ 3) := by
  intro f M
  have hcd : ContDiff ℝ ⊤ f :=
    Real.contDiff_exp.comp (contDiff_fst.add (contDiff_const.mul contDiff_snd))
  have hpd : ∀ a b : ℕ, ∀ p : ℝ × ℝ,
      NumericalAnalysis.partialDeriv2D a b f p = 2 ^ b * f p := by
    intro a b p
    have hsep : f = fun q : ℝ × ℝ ↦ Real.exp (1 * q.1) * Real.exp (2 * q.2) := by
      ext q
      simp [f, Real.exp_add]
    rw [hsep, NumericalAnalysis.partialDeriv2D_mul_sep a b
      (fun x ↦ Real.exp (1 * x)) (fun y ↦ Real.exp (2 * y)) p,
      iteratedDeriv_exp_const_mul 1 a p.1, iteratedDeriv_exp_const_mul 2 b p.2]
    simp only [one_pow, one_mul]
    ring
  have hbound : ∀ h k : ℝ, |h| ≤ 1 / 2 → |k| ≤ 1 / 2 →
      ∀ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ j ≤ 2 + 1,
        |NumericalAnalysis.partialDeriv2D j (2 + 1 - j) f
          (0 + θ * h, 0 + θ * k)| ≤ M := by
    intro h k hh hk θ hθ j hj
    rw [hpd, abs_mul, abs_of_nonneg (by positivity), abs_of_pos (Real.exp_pos _)]
    have hpow : (2 : ℝ) ^ (2 + 1 - j) ≤ 8 := by
      calc (2 : ℝ) ^ (2 + 1 - j)
          ≤ (2 : ℝ) ^ 3 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 8 := by norm_num
    have hlin : 0 + θ * h + 2 * (0 + θ * k) ≤ 3 / 2 := by
      have hh' : h ≤ 1 / 2 := (abs_le.mp hh).2
      have hk' : k ≤ 1 / 2 := (abs_le.mp hk).2
      have hneg_h : -(1 / 2) ≤ h := (abs_le.mp hh).1
      have hneg_k : -(1 / 2) ≤ k := (abs_le.mp hk).1
      nlinarith [hθ.1, hθ.2]
    exact mul_le_mul hpow (Real.exp_le_exp.mpr hlin) (Real.exp_pos _).le (by norm_num)
  refine ⟨hcd, hpd, ?_, ?_⟩
  · intro α
    refine abs_bivariateRemainder_polar_le α (hcd.of_le le_top) (by norm_num) ?_
    refine hbound ((1 / 2) * Real.cos α) ((1 / 2) * Real.sin α) ?_ ?_
    · rw [abs_mul, abs_of_nonneg (by norm_num)]
      exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one α)
    · rw [abs_mul, abs_of_nonneg (by norm_num)]
      exact mul_le_of_le_one_right (by norm_num) (Real.abs_sin_le_one α)
  · intro h k hhk
    have hsq_le : h ^ 2 + k ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      simpa [Real.sq_sqrt (by positivity : 0 ≤ h ^ 2 + k ^ 2)] using
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hhk 2
    have hh : |h| ≤ 1 / 2 := by
      rw [← Real.sqrt_sq_eq_abs]
      simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)] using
        Real.sqrt_le_sqrt (show h ^ 2 ≤ (1 / 2 : ℝ) ^ 2 by nlinarith [sq_nonneg k])
    have hk : |k| ≤ 1 / 2 := by
      rw [← Real.sqrt_sq_eq_abs]
      simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)] using
        Real.sqrt_le_sqrt (show k ^ 2 ≤ (1 / 2 : ℝ) ^ 2 by nlinarith [sq_nonneg h])
    exact abs_bivariateRemainder_le_sqrt_sq_add_sq (hcd.of_le le_top) (hbound h k hh hk)

/-- Concrete non-vacuity witness on the symmetric $3 \times 3$ neighborhood grid
`phi9SymmetricGrid (1 / 2) (1 / 2)` for a degree-4 mixed polynomial, recovering all 9 partial
derivatives exactly and verifying $\partial_{x}\partial_{y} f(0, 0) = 5$ and
$\partial_{x}^2 \partial_{y}^2 f(0, 0) = 12$. -/
theorem phi9_partialDeriv2D_recovery_witness :
    let f : ℝ × ℝ → ℝ := fun p ↦
      1 + 2 * p.1 + 3 * p.2 + p.1 ^ 2 + 5 * p.1 * p.2 + 4 * p.2 ^ 2 +
        p.1 ^ 2 * p.2 + 2 * p.1 * p.2 ^ 2 + 3 * p.1 ^ 2 * p.2 ^ 2
    let pts := phi9SymmetricGrid (1 / 2) (1 / 2)
    (∀ l : Fin 9,
      estimatedBivariatePartialDeriv f (0, 0) phi9Exps pts l =
        NumericalAnalysis.partialDeriv2D (phi9Exps l).1 (phi9Exps l).2 f (0, 0)) ∧
      estimatedBivariatePartialDeriv f (0, 0) phi9Exps pts 4 = 5 ∧
      NumericalAnalysis.partialDeriv2D 1 1 f (0, 0) = 5 ∧
      estimatedBivariatePartialDeriv f (0, 0) phi9Exps pts 8 = 12 ∧
      NumericalAnalysis.partialDeriv2D 2 2 f (0, 0) = 12 := by
  intro f pts
  let G : Fin 9 → ℝ := ![1, 2, 3, 1, 5, 4, 1, 2, 3]
  have hf : f = fun p : ℝ × ℝ ↦ bivariatePolyEval phi9Exps G (p.1 - 0) (p.2 - 0) := by
    ext p
    simp only [bivariatePolyEval_eq_sum, Fin.sum_univ_succ, Fin.sum_univ_zero,
      sub_zero, phi9Exps_def, G, f, Matrix.cons_val_zero, Matrix.cons_val_succ]
    ring
  have hA : IsUnit (bivariateDesignMatrix phi9Exps pts) :=
    isUnit_bivariateDesignMatrix_phi9 (by norm_num) (by norm_num)
  have hrec : ∀ l : Fin 9,
      estimatedBivariatePartialDeriv f (0, 0) phi9Exps pts l =
        NumericalAnalysis.partialDeriv2D (phi9Exps l).1 (phi9Exps l).2 f (0, 0) :=
    estimatedBivariatePartialDeriv_eq_partialDeriv2D_of_poly phi9Exps_injective hA hf
  have hcoeff : estimatedBivariateCoeff f (0, 0) phi9Exps pts = G := by
    refine estimatedBivariateCoeff_of_eq_bivariatePolyEval f (0, 0) hA G fun r ↦ ?_
    rw [hf]
    simp
  have h4 : estimatedBivariatePartialDeriv f (0, 0) phi9Exps pts 4 = 5 := by
    rw [estimatedBivariatePartialDeriv_eq_factorial_mul, hcoeff]
    norm_num [phi9Exps_def, G]
  have h8 : estimatedBivariatePartialDeriv f (0, 0) phi9Exps pts 8 = 12 := by
    rw [estimatedBivariatePartialDeriv_eq_factorial_mul, hcoeff]
    norm_num [phi9Exps_def, G]
  have h11 : NumericalAnalysis.partialDeriv2D 1 1 f (0, 0) = 5 := by
    have hr4 := hrec 4
    change estimatedBivariatePartialDeriv f (0, 0) phi9Exps pts 4 =
      NumericalAnalysis.partialDeriv2D 1 1 f (0, 0) at hr4
    linarith
  have h22 : NumericalAnalysis.partialDeriv2D 2 2 f (0, 0) = 12 := by
    have hr8 := hrec 8
    change estimatedBivariatePartialDeriv f (0, 0) phi9Exps pts 8 =
      NumericalAnalysis.partialDeriv2D 2 2 f (0, 0) at hr8
    linarith
  exact ⟨hrec, h4, h11, h8, h22⟩

end Papers.arxiv_2507_09480
