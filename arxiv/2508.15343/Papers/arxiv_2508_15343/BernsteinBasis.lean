/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rishi Mishra, Smriti, Ganapathy
   Krishnamurthi, Balaji Srinivasan, Sundararajan Natarajan, "Eig-PIELM: A Mesh-Free Approach
   for Efficient Eigen-Analysis with Physics-Informed Extreme Learning Machines",
   arXiv:2508.15343 (v1), https://arxiv.org/abs/2508.15343, DOI:
   https://doi.org/10.1016/j.cma.2025.118674. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Polynomial.Bernstein
public import PaperLib.Analysis.Polynomial.MultivariateBernstein
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.RingTheory.Polynomial.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.RingTheory.Polynomial.DegreeLT
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Scaled 1D and 2D Bernstein Polynomial Bases for Eig-PIELM

This module develops the one- and two-dimensional rescaled Bernstein polynomial bases employed as
extreme learning machine feature maps in `arXiv:2508.15343v1` (*Eig-PIELM: A Mesh-Free Approach
for Efficient Eigen-Analysis with Physics-Informed Extreme Learning Machines*, Sections 3.2 and 4).

## Main declarations

- Scaled 1D Bernstein basis on `[0, L]`:
  `Papers.arxiv_2508_15343.scaledBernsteinPoly`,
  `Papers.arxiv_2508_15343.eval_scaledBernsteinPoly_eq_intervalBernstein`,
  `Papers.arxiv_2508_15343.natDegree_scaledBernsteinPoly_le`,
  `Papers.arxiv_2508_15343.scaledBernsteinPoly_mem_degreeLE`,
  `Papers.arxiv_2508_15343.sum_scaledBernsteinPoly`,
  `Papers.arxiv_2508_15343.sum_eval_scaledBernsteinPoly`,
  `Papers.arxiv_2508_15343.eval_scaledBernsteinPoly_nonneg`,
  `Papers.arxiv_2508_15343.eval_scaledBernsteinPoly_pos`.
- Real linear independence and basis of `Polynomial.degreeLE ℝ n`:
  `Papers.arxiv_2508_15343.linearIndependent_bernsteinPolynomial_real`,
  `Papers.arxiv_2508_15343.linearIndependent_scaledBernsteinPoly`,
  `Papers.arxiv_2508_15343.finrank_degreeLE_real`,
  `Papers.arxiv_2508_15343.scaledBernsteinBasis`,
  `Papers.arxiv_2508_15343.existsUnique_sum_scaledBernsteinPoly`.
- Iterated derivatives and endpoint values on `[0, L]`:
  `Papers.arxiv_2508_15343.iteratedDeriv_eval_scaledBernsteinPoly`,
  `Papers.arxiv_2508_15343.eval_scaledBernsteinPoly_zero`,
  `Papers.arxiv_2508_15343.eval_scaledBernsteinPoly_right`,
  `Papers.arxiv_2508_15343.deriv_eval_scaledBernsteinPoly_zero`,
  `Papers.arxiv_2508_15343.deriv_eval_scaledBernsteinPoly_right`,
  `Papers.arxiv_2508_15343.iteratedDeriv_two_eval_scaledBernsteinPoly_zero`,
  `Papers.arxiv_2508_15343.iteratedDeriv_two_eval_scaledBernsteinPoly_right`.
- Boundary-admissible subspaces and 1D collocation unisolvence:
  `Papers.arxiv_2508_15343.dirichlet_scaledBernstein_iff`,
  `Papers.arxiv_2508_15343.dirichletBernsteinNullMatrix`,
  `Papers.arxiv_2508_15343.injective_dirichletBernsteinNullMatrix_mulVec`,
  `Papers.arxiv_2508_15343.exists_dirichletBernsteinNullMatrix_mulVec_iff`,
  `Papers.arxiv_2508_15343.clamped_scaledBernstein_iff`,
  `Papers.arxiv_2508_15343.clampedBernsteinNullMatrix`,
  `Papers.arxiv_2508_15343.injective_clampedBernsteinNullMatrix_mulVec`,
  `Papers.arxiv_2508_15343.exists_clampedBernsteinNullMatrix_mulVec_iff`,
  `Papers.arxiv_2508_15343.simplySupported_scaledBernstein_iff`,
  `Papers.arxiv_2508_15343.bernsteinCollocationMatrix`,
  `Papers.arxiv_2508_15343.injective_bernsteinCollocationMatrix_mulVec`,
  `Papers.arxiv_2508_15343.posDef_bernsteinGram`,
  `Papers.arxiv_2508_15343.posDef_bernsteinReducedGram`.
- 2D tensor-product Bernstein basis on `[0, L] × [0, H]`, Euclidean Laplacian, and 2D unisolvence:
  `Papers.arxiv_2508_15343.rectBernsteinBasis`,
  `Papers.arxiv_2508_15343.rectBernsteinBasis_eq_mvBernsteinBasis`,
  `Papers.arxiv_2508_15343.mvBernsteinBasis_eq_rectBernsteinBasis`,
  `Papers.arxiv_2508_15343.contDiff_rectBernsteinBasis`,
  `Papers.arxiv_2508_15343.sum_rectBernsteinBasis`,
  `Papers.arxiv_2508_15343.rectBernsteinBasis_nonneg`,
  `Papers.arxiv_2508_15343.rectBernsteinBasis_pos`,
  `Papers.arxiv_2508_15343.rectBernstein_card_thirteen`,
  `Papers.arxiv_2508_15343.laplacian_rectBernsteinBasis`,
  `Papers.arxiv_2508_15343.rectBernsteinCollocationMatrix`,
  `Papers.arxiv_2508_15343.injective_rectBernsteinCollocationMatrix_mulVec`,
  `Papers.arxiv_2508_15343.posDef_rectBernsteinGram`,
  `Papers.arxiv_2508_15343.posDef_rectBernsteinReducedGram`.

## Source correspondence

From `main.tex` (`arXiv:2508.15343v1`):
- `\label{sec:eig-pielm}`:
  boundary-admissible null-space projection `Tb`, reduced collocation Gram matrix
  `Tbᵀ * Φᵀ * Φ * Tb`, and its symmetry and positive definiteness under collocation unisolvence.
- `\label{sec:numex}` (Section 4, p. 11, l. 807): degree-`n` scaled 1D Bernstein polynomial basis
  of `n + 1` neurons on `[0, L]`, partition of unity, nonnegativity, endpoint interpolation, and
  exact representation of polynomials of degree at most `n`.
- `\label{sec:fixed_fixed_transverse}` (Section 4.1): endpoint characterizations for homogeneous
  Dirichlet, simply supported, and fixed-fixed clamped boundary conditions on `[0, L]`.
- Section 4.2 (p. 16, l. 1226–1245): 2D tensor-product Bernstein basis on `[0, L] × [0, H]`,
  `14 × 14 = 196` basis dimension at `nx = ny = 13`, action of the Euclidean Laplacian `Δ`, and
  Kronecker-grid collocation unisolvence.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_15343

open scoped Polynomial
open Laplacian Matrix Polynomial

/-! ### 1. Scaled 1D Bernstein Basis Polynomials on `[0, L]` -/

section Scaled1D

/-- Degree-$n$ Bernstein basis polynomial rescaled to $[0, L]$, defined algebraically as
$B_{n, k}^{[0, L]}(X) = b_{n, k}(L^{-1} X) \in \mathbb{R}[X]$. -/
noncomputable def scaledBernsteinPoly (L : ℝ) (n k : ℕ) : ℝ[X] :=
  (bernsteinPolynomial ℝ n k).comp (C L⁻¹ * X)

/-- Definitional unfolding of `scaledBernsteinPoly`. -/
theorem scaledBernsteinPoly_def (L : ℝ) (n k : ℕ) :
    scaledBernsteinPoly L n k = (bernsteinPolynomial ℝ n k).comp (C L⁻¹ * X) := by
  rfl

/-- Out-of-range vanishing of `scaledBernsteinPoly L n k` when $n < k$. -/
@[simp]
theorem scaledBernsteinPoly_of_lt {L : ℝ} {n k : ℕ} (h : n < k) :
    scaledBernsteinPoly L n k = 0 := by
  simp [scaledBernsteinPoly_def, bernsteinPolynomial.eq_zero_of_lt ℝ h]

/-- Pointwise evaluation of `scaledBernsteinPoly L n k` via `bernsteinPolynomial ℝ n k`. -/
theorem eval_scaledBernsteinPoly (L : ℝ) (n k : ℕ) (x : ℝ) :
    (scaledBernsteinPoly L n k).eval x = (bernsteinPolynomial ℝ n k).eval (L⁻¹ * x) := by
  simp [scaledBernsteinPoly_def, eval_comp]

/-- Pointwise agreement between `scaledBernsteinPoly L n k` and `Polynomial.intervalBernstein 0 L`.
-/
theorem eval_scaledBernsteinPoly_eq_intervalBernstein (L : ℝ) (n k : ℕ) (x : ℝ) :
    (scaledBernsteinPoly L n k).eval x = Polynomial.intervalBernstein 0 L n k x := by
  rw [eval_scaledBernsteinPoly, Polynomial.intervalBernstein_def]
  congr 1
  rw [sub_zero, sub_zero, div_eq_inv_mul]

/-- Closed-form binomial evaluation of `scaledBernsteinPoly L n k` when $0 < L$. -/
theorem eval_scaledBernsteinPoly_apply {L : ℝ} (hL : 0 < L) (n k : ℕ) (x : ℝ) :
    (scaledBernsteinPoly L n k).eval x =
      (n.choose k : ℝ) * x ^ k * (L - x) ^ (n - k) / L ^ n := by
  rw [eval_scaledBernsteinPoly_eq_intervalBernstein, Polynomial.intervalBernstein_apply hL]
  simp

private lemma natDegree_bernsteinPolynomial_le (n k : ℕ) :
    (bernsteinPolynomial ℝ n k).natDegree ≤ n := by
  by_cases hk : k ≤ n
  · rw [bernsteinPolynomial]
    have h1 : ((n.choose k : ℝ[X]) * X ^ k).natDegree ≤ k :=
      (natDegree_mul_le ..).trans (by simp [natDegree_natCast])
    have h2 : ((1 - X : ℝ[X]) ^ (n - k)).natDegree ≤ n - k := by
      refine (natDegree_pow_le ..).trans ?_
      have h1X : (1 - X : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le 1 X).trans (by simp)
      exact (Nat.mul_le_mul_left (n - k) h1X).trans (by omega)
    exact (natDegree_mul_le ..).trans ((add_le_add h1 h2).trans (by omega))
  · rw [bernsteinPolynomial.eq_zero_of_lt ℝ (Nat.lt_of_not_ge hk), natDegree_zero]
    exact Nat.zero_le n

/-- Every `scaledBernsteinPoly L n k` has `natDegree` at most $n$. -/
theorem natDegree_scaledBernsteinPoly_le (L : ℝ) (n k : ℕ) :
    (scaledBernsteinPoly L n k).natDegree ≤ n := by
  rw [scaledBernsteinPoly_def]
  have hlin : (C L⁻¹ * X : ℝ[X]).natDegree ≤ 1 :=
    (natDegree_mul_le ..).trans (by simp [natDegree_C])
  exact (natDegree_comp_le ..).trans
    ((Nat.mul_le_mul (natDegree_bernsteinPolynomial_le n k) hlin).trans (by omega))

/-- Every `scaledBernsteinPoly L n k` lies in the submodule `Polynomial.degreeLE ℝ n`. -/
theorem scaledBernsteinPoly_mem_degreeLE (L : ℝ) (n k : ℕ) :
    scaledBernsteinPoly L n k ∈ Polynomial.degreeLE ℝ n :=
  mem_degreeLE.mpr (degree_le_of_natDegree_le (natDegree_scaledBernsteinPoly_le L n k))

/-- Polynomial partition-of-unity identity $\sum_{k=0}^n B_{n, k}^{[0, L]}(X) = 1$ in
$\mathbb{R}[X]$. -/
theorem sum_scaledBernsteinPoly (L : ℝ) (n : ℕ) :
    (∑ k : Fin (n + 1), scaledBernsteinPoly L n k) = 1 := by
  simp_rw [scaledBernsteinPoly_def]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (bernsteinPolynomial ℝ n k).comp (C L⁻¹ * X)),
    ← Polynomial.sum_comp, bernsteinPolynomial.sum ℝ n, one_comp]

/-- Pointwise partition-of-unity identity $\sum_{k=0}^n B_{n, k}^{[0, L]}(x) = 1$ on $\mathbb{R}$.
-/
theorem sum_eval_scaledBernsteinPoly (L : ℝ) (n : ℕ) (x : ℝ) :
    (∑ k : Fin (n + 1), (scaledBernsteinPoly L n k).eval x) = 1 := by
  rw [← eval_finsetSum, sum_scaledBernsteinPoly, eval_one]

/-- Nonnegativity of `scaledBernsteinPoly L n k` on $[0, L]$ when $0 < L$. -/
theorem eval_scaledBernsteinPoly_nonneg {L : ℝ} (hL : 0 < L) (n k : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc 0 L) : 0 ≤ (scaledBernsteinPoly L n k).eval x := by
  rw [eval_scaledBernsteinPoly_eq_intervalBernstein]
  exact Polynomial.intervalBernstein_nonneg hL n k hx

/-- Strict interior positivity of `scaledBernsteinPoly L n k` on $(0, L)$ for $0 < L$ and
$k \le n$. -/
theorem eval_scaledBernsteinPoly_pos {L : ℝ} (hL : 0 < L) {n k : ℕ} (hk : k ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 L) : 0 < (scaledBernsteinPoly L n k).eval x := by
  rw [eval_scaledBernsteinPoly_eq_intervalBernstein]
  exact Polynomial.intervalBernstein_pos hL hk hx

/-- Linear independence of the degree-$n$ Bernstein basis polynomials over $\mathbb{R}$. -/
theorem linearIndependent_bernsteinPolynomial_real (n : ℕ) :
    LinearIndependent ℝ (fun k : Fin (n + 1) ↦ bernsteinPolynomial ℝ n k) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  suffices ∀ m (hm : m < n + 1), c ⟨m, hm⟩ = 0 from this j.val j.isLt
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    have h0 : (Polynomial.derivative^[m]
        (∑ k : Fin (n + 1), c k • bernsteinPolynomial ℝ n k)).eval 0 = 0 := by
      rw [hc, iterate_derivative_zero, eval_zero]
    rw [iterate_derivative_sum, eval_finsetSum] at h0
    have hsingle : (∑ k : Fin (n + 1),
        (Polynomial.derivative^[m] (c k • bernsteinPolynomial ℝ n k)).eval 0) =
        c ⟨m, hm⟩ * (Polynomial.derivative^[m] (bernsteinPolynomial ℝ n m)).eval 0 := by
      rw [Finset.sum_eq_single ⟨m, hm⟩]
      · simp [iterate_derivative_smul]
      · intro k _ hkm
        simp only [iterate_derivative_smul, eval_smul, smul_eq_mul]
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hkm) with hlt | hgt
        · rw [ih k.val hlt k.isLt, zero_mul]
        · rw [bernsteinPolynomial.iterate_derivative_at_0_eq_zero_of_lt ℝ n hgt, mul_zero]
      · intro habs
        exact absurd (Finset.mem_univ _) habs
    rw [hsingle] at h0
    exact (mul_eq_zero.mp h0).resolve_right
      (bernsteinPolynomial.iterate_derivative_at_0_ne_zero ℝ n m (Nat.lt_succ_iff.mp hm))

/-- Linear independence of `scaledBernsteinPoly L n` over $\mathbb{R}$ when $L \ne 0$. -/
theorem linearIndependent_scaledBernsteinPoly {L : ℝ} (hL : L ≠ 0) (n : ℕ) :
    LinearIndependent ℝ (fun k : Fin (n + 1) ↦ scaledBernsteinPoly L n k) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hcomp : (∑ k : Fin (n + 1), c k • scaledBernsteinPoly L n k).comp (C L * X) = 0 := by
    rw [hc, zero_comp]
  have hterm : ∀ k : Fin (n + 1),
      (c k • scaledBernsteinPoly L n k).comp (C L * X) = c k • bernsteinPolynomial ℝ n k := by
    intro k
    rw [smul_comp, scaledBernsteinPoly_def, comp_assoc]
    have hX : (C L⁻¹ * X : ℝ[X]).comp (C L * X) = X := by
      rw [mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hL, C_1, one_mul]
    rw [hX, comp_X]
  rw [Polynomial.sum_comp] at hcomp
  simp_rw [hterm] at hcomp
  exact Fintype.linearIndependent_iff.mp (linearIndependent_bernsteinPolynomial_real n) c hcomp

/-- Dimension formula $\dim_{\mathbb{R}} \mathbb{R}[X]_{\le n} = n + 1$. -/
theorem finrank_degreeLE_real (n : ℕ) :
    Module.finrank ℝ (Polynomial.degreeLE ℝ n) = n + 1 := by
  rw [← Polynomial.degreeLT_succ_eq_degreeLE,
    Module.finrank_eq_card_basis (Polynomial.degreeLT.basis ℝ (n + 1)), Fintype.card_fin]

/-- The rescaled Bernstein polynomials form a `Module.Basis` of `Polynomial.degreeLE ℝ n` for
$L \ne 0$. -/
noncomputable def scaledBernsteinBasis {L : ℝ} (hL : L ≠ 0) (n : ℕ) :
    Module.Basis (Fin (n + 1)) ℝ (Polynomial.degreeLE ℝ n) :=
  basisOfLinearIndependentOfCardEqFinrank
    (b := fun k : Fin (n + 1) ↦
      ⟨scaledBernsteinPoly L n k, scaledBernsteinPoly_mem_degreeLE L n k⟩)
    (by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      exact Fintype.linearIndependent_iff.mp (linearIndependent_scaledBernsteinPoly hL n) c
        (by simpa using congrArg Subtype.val hc))
    (by rw [Fintype.card_fin, finrank_degreeLE_real])

/-- Underlying polynomial of the $k$-th element of `scaledBernsteinBasis hL n`. -/
@[simp]
theorem coe_scaledBernsteinBasis_apply {L : ℝ} (hL : L ≠ 0) (n : ℕ) (k : Fin (n + 1)) :
    ((scaledBernsteinBasis hL n k : Polynomial.degreeLE ℝ n) : ℝ[X]) =
      scaledBernsteinPoly L n k := by
  rw [scaledBernsteinBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

/-- Exact and unique representation of every real polynomial of degree at most $n$ in the scaled
Bernstein basis on $[0, L]$ ($L \ne 0$). -/
theorem existsUnique_sum_scaledBernsteinPoly {L : ℝ} (hL : L ≠ 0) {n : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ n) :
    ∃! β : Fin (n + 1) → ℝ, ∑ k : Fin (n + 1), β k • scaledBernsteinPoly L n k = p := by
  let b := scaledBernsteinBasis hL n
  let pSub : Polynomial.degreeLE ℝ n := ⟨p, mem_degreeLE.mpr (degree_le_of_natDegree_le hp)⟩
  refine ⟨fun k ↦ b.repr pSub k, ?_, fun β hβ ↦ ?_⟩
  · have hsum := congrArg Subtype.val (b.sum_repr pSub)
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, b,
      coe_scaledBernsteinBasis_apply, pSub] at hsum
    exact hsum
  · have hsum := congrArg Subtype.val (b.sum_repr pSub)
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, b,
      coe_scaledBernsteinBasis_apply, pSub] at hsum
    have hdiff : ∑ k : Fin (n + 1),
        (β k - b.repr pSub k) • scaledBernsteinPoly L n k = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib]
      rw [hβ, hsum, sub_self]
    ext k
    exact sub_eq_zero.mp
      (Fintype.linearIndependent_iff.mp (linearIndependent_scaledBernsteinPoly hL n) _ hdiff k)

/-! ### 1b. Iterated Derivatives and Endpoint Formulas -/

private lemma contDiff_pow_real (k : ℕ) (m : WithTop ℕ∞) :
    ContDiff ℝ m (fun u : ℝ ↦ u ^ k) := by
  induction k with
  | zero =>
    simp only [pow_zero]
    exact contDiff_const
  | succ k ih =>
    have hsmul : (fun u : ℝ ↦ u ^ (k + 1)) = fun u : ℝ ↦ u • u ^ k := by
      ext u; simp [pow_succ', smul_eq_mul]
    rw [hsmul]
    exact contDiff_id.smul ih

private lemma contDiff_eval_polynomial (p : ℝ[X]) (m : WithTop ℕ∞) :
    ContDiff ℝ m (fun u : ℝ ↦ p.eval u) := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
    have hadd : (fun u : ℝ ↦ (f + g).eval u) = fun u : ℝ ↦ f.eval u + g.eval u :=
      funext fun u ↦ eval_add
    rw [hadd]
    exact hf.add hg
  | monomial k a =>
    have hmon : (fun u : ℝ ↦ (monomial k a).eval u) = fun u : ℝ ↦ a • u ^ k := by
      ext u; simp [eval_monomial, smul_eq_mul]
    rw [hmon]
    exact (contDiff_const (c := a)).smul (contDiff_pow_real k m)

private lemma iteratedDeriv_eval_polynomial (p : ℝ[X]) (m : ℕ) :
    iteratedDeriv m (fun t : ℝ ↦ p.eval t) = fun t : ℝ ↦ (Polynomial.derivative^[m] p).eval t := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih =>
    ext x
    rw [iteratedDeriv_succ', show deriv (fun t : ℝ ↦ p.eval t) = fun t ↦ p.derivative.eval t from
      funext fun t ↦ p.deriv, ih p.derivative, Function.iterate_succ_apply]

/-- Scaling of the $m$-th iterated derivative of `scaledBernsteinPoly L n k`. -/
theorem iteratedDeriv_eval_scaledBernsteinPoly (L : ℝ) (n k m : ℕ) (x : ℝ) :
    iteratedDeriv m (fun t ↦ (scaledBernsteinPoly L n k).eval t) x =
      L⁻¹ ^ m * (Polynomial.derivative^[m] (bernsteinPolynomial ℝ n k)).eval (L⁻¹ * x) := by
  have heq : (fun t : ℝ ↦ (scaledBernsteinPoly L n k).eval t) =
      fun t : ℝ ↦ (bernsteinPolynomial ℝ n k).eval (L⁻¹ * t) :=
    funext (eval_scaledBernsteinPoly L n k)
  rw [heq, congrFun (iteratedDeriv_comp_const_mul
      (contDiff_eval_polynomial (bernsteinPolynomial ℝ n k) m) L⁻¹) x,
    iteratedDeriv_eval_polynomial]

private lemma eval_bernsteinInt_zero (m : ℕ) (j : ℤ) :
    (Polynomial.bernsteinInt ℝ m j).eval 0 = if j = 0 then 1 else 0 := by
  rcases lt_trichotomy j 0 with hj | rfl | hj
  · simp [hj, hj.ne]
  · simp [bernsteinPolynomial.eval_at_0]
  · rw [Polynomial.bernsteinInt_apply ℝ m hj.le, bernsteinPolynomial.eval_at_0]
    split_ifs <;> first | omega | rfl

private lemma eval_bernsteinInt_one (m : ℕ) (j : ℤ) :
    (Polynomial.bernsteinInt ℝ m j).eval 1 = if j = (m : ℤ) then 1 else 0 := by
  by_cases hj : 0 ≤ j
  · rw [Polynomial.bernsteinInt_apply ℝ m hj, bernsteinPolynomial.eval_at_1]
    split_ifs <;> first | omega | rfl
  · push Not at hj
    rw [Polynomial.bernsteinInt_of_neg ℝ m hj, eval_zero]
    split_ifs <;> first | omega | rfl

private lemma iterate_derivative_two_bernsteinInt (n : ℕ) (k : ℤ) :
    Polynomial.derivative^[2] (Polynomial.bernsteinInt ℝ n k) =
      (n : ℝ[X]) * ((n - 1 : ℕ) : ℝ[X]) *
        (Polynomial.bernsteinInt ℝ (n - 2) (k - 2) -
          2 * Polynomial.bernsteinInt ℝ (n - 2) (k - 1) +
          Polynomial.bernsteinInt ℝ (n - 2) k) := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
  rw [Polynomial.derivative_bernsteinInt, ← C_eq_natCast, derivative_C_mul, derivative_sub,
    Polynomial.derivative_bernsteinInt, Polynomial.derivative_bernsteinInt, C_eq_natCast]
  rw [show n - 1 - 1 = n - 2 by omega, show k - 1 - 1 = k - 2 by omega]
  ring

/-- Left-endpoint value of `scaledBernsteinPoly L n k` at $x = 0$. -/
@[simp]
theorem eval_scaledBernsteinPoly_zero (L : ℝ) (n k : ℕ) :
    (scaledBernsteinPoly L n k).eval 0 = if k = 0 then 1 else 0 := by
  simp [eval_scaledBernsteinPoly, bernsteinPolynomial.eval_at_0]

/-- Right-endpoint value of `scaledBernsteinPoly L n k` at $x = L$ when $L \ne 0$. -/
theorem eval_scaledBernsteinPoly_right {L : ℝ} (hL : L ≠ 0) (n k : ℕ) :
    (scaledBernsteinPoly L n k).eval L = if k = n then 1 else 0 := by
  simp [eval_scaledBernsteinPoly, inv_mul_cancel₀ hL, bernsteinPolynomial.eval_at_1]

/-- First derivative of `scaledBernsteinPoly L n k` at the left endpoint $x = 0$. -/
theorem deriv_eval_scaledBernsteinPoly_zero (L : ℝ) (n k : ℕ) :
    deriv (fun t ↦ (scaledBernsteinPoly L n k).eval t) 0 =
      (n : ℝ) * L⁻¹ * if k = 0 then -1 else if k = 1 then 1 else 0 := by
  rw [← iteratedDeriv_one, iteratedDeriv_eval_scaledBernsteinPoly]
  simp only [pow_one, mul_zero, Function.iterate_one, ← Polynomial.bernsteinInt_natCast ℝ n k,
    Polynomial.derivative_bernsteinInt, eval_mul, eval_natCast, eval_sub, eval_bernsteinInt_zero]
  split_ifs <;> first | omega | ring

/-- First derivative of `scaledBernsteinPoly L n k` at the right endpoint $x = L$ ($L \ne 0$). -/
theorem deriv_eval_scaledBernsteinPoly_right {L : ℝ} (hL : L ≠ 0) (n k : ℕ) :
    deriv (fun t ↦ (scaledBernsteinPoly L n k).eval t) L =
      (n : ℝ) * L⁻¹ * if k = n then 1 else if k + 1 = n then -1 else 0 := by
  rw [← iteratedDeriv_one, iteratedDeriv_eval_scaledBernsteinPoly]
  simp only [pow_one, inv_mul_cancel₀ hL, Function.iterate_one,
    ← Polynomial.bernsteinInt_natCast ℝ n k, Polynomial.derivative_bernsteinInt, eval_mul,
    eval_natCast, eval_sub, eval_bernsteinInt_one]
  rcases n with _ | m
  · simp
  · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    split_ifs <;> first | omega | ring

/-- Second derivative of `scaledBernsteinPoly L n k` at the left endpoint $x = 0$. -/
theorem iteratedDeriv_two_eval_scaledBernsteinPoly_zero (L : ℝ) (n k : ℕ) :
    iteratedDeriv 2 (fun t ↦ (scaledBernsteinPoly L n k).eval t) 0 =
      (n : ℝ) * ((n - 1 : ℕ) : ℝ) * L⁻¹ ^ 2 *
        if k = 0 then 1 else if k = 1 then -2 else if k = 2 then 1 else 0 := by
  rw [iteratedDeriv_eval_scaledBernsteinPoly]
  simp only [mul_zero, ← Polynomial.bernsteinInt_natCast ℝ n k, iterate_derivative_two_bernsteinInt,
    eval_mul, eval_natCast, eval_add, eval_sub, eval_ofNat, eval_bernsteinInt_zero]
  split_ifs <;> first | omega | ring

/-- Second derivative of `scaledBernsteinPoly L n k` at the right endpoint $x = L$ ($L \ne 0$). -/
theorem iteratedDeriv_two_eval_scaledBernsteinPoly_right {L : ℝ} (hL : L ≠ 0) (n k : ℕ) :
    iteratedDeriv 2 (fun t ↦ (scaledBernsteinPoly L n k).eval t) L =
      (n : ℝ) * ((n - 1 : ℕ) : ℝ) * L⁻¹ ^ 2 *
        if k = n then 1 else if k + 1 = n then -2 else if k + 2 = n then 1 else 0 := by
  rw [iteratedDeriv_eval_scaledBernsteinPoly]
  simp only [inv_mul_cancel₀ hL, ← Polynomial.bernsteinInt_natCast ℝ n k,
    iterate_derivative_two_bernsteinInt, eval_mul, eval_natCast, eval_add, eval_sub, eval_ofNat,
    eval_bernsteinInt_one]
  rcases n with _ | _ | m
  · simp
  · simp
  · simp only [show m + 2 - 2 = m by omega, Nat.cast_add]
    split_ifs <;> first | omega | ring

end Scaled1D

/-! ### 2. Boundary-Admissible Bernstein Subspaces & 1D Collocation Unisolvence -/

section BoundaryAndCollocation1D

/-- Left-endpoint value of a Bernstein expansion $\sum_{k=0}^n \beta_k B_{n, k}^{[0, L]}(x)$ at $0$.
-/
theorem sum_eval_scaledBernsteinPoly_zero (L : ℝ) (n : ℕ) (β : Fin (n + 1) → ℝ) :
    (∑ k : Fin (n + 1), β k * (scaledBernsteinPoly L n k).eval 0) = β 0 := by
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0
    have hval : (k : ℕ) ≠ 0 := Fin.val_ne_of_ne hk0
    rw [eval_scaledBernsteinPoly_zero]
    split_ifs <;> first | contradiction | ring
  · intro habs; exact absurd (Finset.mem_univ _) habs

/-- Right-endpoint value of a Bernstein expansion $\sum_{k=0}^n \beta_k B_{n, k}^{[0, L]}(x)$ at
$L$ ($L \ne 0$). -/
theorem sum_eval_scaledBernsteinPoly_right {L : ℝ} (hL : L ≠ 0) (n : ℕ) (β : Fin (n + 1) → ℝ) :
    (∑ k : Fin (n + 1), β k * (scaledBernsteinPoly L n k).eval L) = β (Fin.last n) := by
  rw [Finset.sum_eq_single (Fin.last n)]
  · simp [eval_scaledBernsteinPoly_right hL]
  · intro k _ hkn
    have hval : (k : ℕ) ≠ n := fun h ↦ hkn (Fin.ext h)
    rw [eval_scaledBernsteinPoly_right hL]
    split_ifs <;> first | contradiction | ring
  · intro habs; exact absurd (Finset.mem_univ _) habs

private lemma deriv_sum_scaledBernsteinPoly (L : ℝ) (n : ℕ) (β : Fin (n + 1) → ℝ) (x : ℝ) :
    deriv (fun t ↦ ∑ k : Fin (n + 1), β k * (scaledBernsteinPoly L n k).eval t) x =
      ∑ k : Fin (n + 1), β k * deriv (fun t ↦ (scaledBernsteinPoly L n k).eval t) x := by
  let p : ℝ[X] := ∑ k : Fin (n + 1), β k • scaledBernsteinPoly L n k
  have hp : (fun t : ℝ ↦ ∑ k : Fin (n + 1), β k * (scaledBernsteinPoly L n k).eval t) =
      fun t ↦ p.eval t := by
    ext t; simp [p, eval_finsetSum]
  rw [hp, p.deriv]
  simp only [p, derivative_sum, derivative_smul, eval_finsetSum, eval_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [(scaledBernsteinPoly L n k).deriv]

/-- Left-endpoint derivative of a Bernstein expansion at $x = 0$ for $1 \le n$. -/
theorem deriv_sum_eval_scaledBernsteinPoly_zero (L : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (β : Fin (n + 1) → ℝ) :
    deriv (fun x ↦ ∑ k : Fin (n + 1), β k * (scaledBernsteinPoly L n k).eval x) 0 =
      (n : ℝ) * L⁻¹ * (β ⟨1, by omega⟩ - β ⟨0, by omega⟩) := by
  rw [deriv_sum_scaledBernsteinPoly]
  let i0 : Fin (n + 1) := ⟨0, by omega⟩
  let i1 : Fin (n + 1) := ⟨1, by omega⟩
  have hsub : (∑ k : Fin (n + 1), β k * deriv (fun t ↦ (scaledBernsteinPoly L n k).eval t) 0) =
      ∑ k ∈ ({i0, i1} : Finset (Fin (n + 1))),
        β k * deriv (fun t ↦ (scaledBernsteinPoly L n k).eval t) 0 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have hk0 : (k : ℕ) ≠ 0 := fun h ↦ hk.1 (Fin.ext h)
    have hk1 : (k : ℕ) ≠ 1 := fun h ↦ hk.2 (Fin.ext h)
    rw [deriv_eval_scaledBernsteinPoly_zero]
    split_ifs <;> first | contradiction | ring
  rw [hsub, Finset.sum_pair (by simp [i0, i1, Fin.ext_iff])]
  dsimp only [i0, i1]
  rw [deriv_eval_scaledBernsteinPoly_zero, deriv_eval_scaledBernsteinPoly_zero]
  norm_num
  ring

/-- Right-endpoint derivative of a Bernstein expansion at $x = L$ for $1 \le n$ and $L \ne 0$. -/
theorem deriv_sum_eval_scaledBernsteinPoly_right {L : ℝ} (hL : L ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (β : Fin (n + 1) → ℝ) :
    deriv (fun x ↦ ∑ k : Fin (n + 1), β k * (scaledBernsteinPoly L n k).eval x) L =
      (n : ℝ) * L⁻¹ * (β ⟨n, by omega⟩ - β ⟨n - 1, by omega⟩) := by
  rw [deriv_sum_scaledBernsteinPoly]
  let i0 : Fin (n + 1) := ⟨n - 1, by omega⟩
  let i1 : Fin (n + 1) := ⟨n, by omega⟩
  have hsub : (∑ k : Fin (n + 1), β k * deriv (fun t ↦ (scaledBernsteinPoly L n k).eval t) L) =
      ∑ k ∈ ({i0, i1} : Finset (Fin (n + 1))),
        β k * deriv (fun t ↦ (scaledBernsteinPoly L n k).eval t) L := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have hkn : (k : ℕ) ≠ n := fun h ↦ hk.2 (Fin.ext (by dsimp [i1]; exact h))
    have hkn1 : (k : ℕ) + 1 ≠ n := fun h ↦ hk.1 (Fin.ext (by dsimp [i0]; omega))
    rw [deriv_eval_scaledBernsteinPoly_right hL]
    split_ifs <;> first | contradiction | ring
  have hne : i0 ≠ i1 := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [i0, i1] at hv
    omega
  rw [hsub, Finset.sum_pair hne]
  dsimp only [i0, i1]
  rw [deriv_eval_scaledBernsteinPoly_right hL, deriv_eval_scaledBernsteinPoly_right hL]
  split_ifs <;> first | omega | ring

/-- Homogeneous Dirichlet endpoint characterization ($u(0) = 0 \land u(L) = 0$) for a degree-$n$
Bernstein expansion on $[0, L]$ ($L \ne 0$). -/
theorem dirichlet_scaledBernstein_iff {L : ℝ} (hL : L ≠ 0) (n : ℕ) (β : Fin (n + 1) → ℝ) :
    ((∑ k : Fin (n + 1), β k * (scaledBernsteinPoly L n k).eval 0) = 0 ∧
      (∑ k : Fin (n + 1), β k * (scaledBernsteinPoly L n k).eval L) = 0) ↔
      β 0 = 0 ∧ β (Fin.last n) = 0 := by
  rw [sum_eval_scaledBernsteinPoly_zero, sum_eval_scaledBernsteinPoly_right hL]

/-- Boundary-nullspace basis matrix $T_b \in \mathbb{R}^{(n+1) \times (n-1)}$ enforcing homogeneous
Dirichlet boundary conditions $u(0) = u(L) = 0$ by zeroing $\beta_0$ and $\beta_n$. -/
def dirichletBernsteinNullMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n - 1)) ℝ :=
  Matrix.of fun i j ↦ if i.val = j.val + 1 then 1 else 0

/-- Definitional unfolding of `dirichletBernsteinNullMatrix`. -/
theorem dirichletBernsteinNullMatrix_def (n : ℕ) :
    dirichletBernsteinNullMatrix n =
      Matrix.of fun i j ↦ if i.val = j.val + 1 then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `dirichletBernsteinNullMatrix n`. -/
@[simp]
theorem dirichletBernsteinNullMatrix_apply (n : ℕ) (i : Fin (n + 1)) (j : Fin (n - 1)) :
    dirichletBernsteinNullMatrix n i j = if i.val = j.val + 1 then 1 else 0 := by
  rfl

/-- Full column rank (`Function.Injective mulVec`) of `dirichletBernsteinNullMatrix n`. -/
theorem injective_dirichletBernsteinNullMatrix_mulVec (n : ℕ) :
    Function.Injective (dirichletBernsteinNullMatrix n).mulVec := by
  intro y₁ y₂ hy
  ext j
  have hrow := congrFun hy ⟨j.val + 1, by omega⟩
  have heval : ∀ y : Fin (n - 1) → ℝ,
      (dirichletBernsteinNullMatrix n *ᵥ y) ⟨j.val + 1, by omega⟩ = y j := fun y ↦ by
    simp only [mulVec, dotProduct, dirichletBernsteinNullMatrix_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      have hne : j.val + 1 ≠ k.val + 1 := by have := Fin.val_ne_of_ne hkj; omega
      split_ifs <;> first | contradiction | ring
    · intro habs; exact absurd (Finset.mem_univ _) habs
  rwa [heval y₁, heval y₂] at hrow

/-- Zero-th entry vanishing `(dirichletBernsteinNullMatrix n *ᵥ y) 0 = 0`. -/
@[simp]
theorem dirichletBernsteinNullMatrix_mulVec_zero (n : ℕ) (y : Fin (n - 1) → ℝ) :
    (dirichletBernsteinNullMatrix n *ᵥ y) 0 = 0 := by
  simp [mulVec, dotProduct]

/-- Exact left-endpoint vanishing $u(0) = 0$ for every `dirichletBernsteinNullMatrix n` mode. -/
theorem dirichletBernsteinNullMatrix_eval_zero (L : ℝ) (n : ℕ) (y : Fin (n - 1) → ℝ) :
    (∑ k : Fin (n + 1),
      (dirichletBernsteinNullMatrix n *ᵥ y) k * (scaledBernsteinPoly L n k).eval 0) = 0 := by
  rw [sum_eval_scaledBernsteinPoly_zero, dirichletBernsteinNullMatrix_mulVec_zero]

/-- Exact right-endpoint vanishing $u(L) = 0$ ($L \ne 0$) for every
`dirichletBernsteinNullMatrix n` mode. -/
theorem dirichletBernsteinNullMatrix_eval_right {L : ℝ} (hL : L ≠ 0) (n : ℕ)
    (y : Fin (n - 1) → ℝ) :
    (∑ k : Fin (n + 1),
      (dirichletBernsteinNullMatrix n *ᵥ y) k * (scaledBernsteinPoly L n k).eval L) = 0 := by
  rw [sum_eval_scaledBernsteinPoly_right hL]
  simp only [mulVec, dotProduct, dirichletBernsteinNullMatrix_apply, Fin.val_last]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hj := j.isLt
  split_ifs <;> first | omega | ring

/-- Exact range characterization: `dirichletBernsteinNullMatrix n` parameterizes precisely the
coefficient vectors satisfying homogeneous Dirichlet conditions at $0$ and $L$ ($L \ne 0$). -/
theorem exists_dirichletBernsteinNullMatrix_mulVec_iff {L : ℝ} (hL : L ≠ 0) (n : ℕ)
    (β : Fin (n + 1) → ℝ) :
    (∃ y : Fin (n - 1) → ℝ, dirichletBernsteinNullMatrix n *ᵥ y = β) ↔
      (∑ k : Fin (n + 1), β k * (scaledBernsteinPoly L n k).eval 0) = 0 ∧
        (∑ k : Fin (n + 1), β k * (scaledBernsteinPoly L n k).eval L) = 0 := by
  rw [dirichlet_scaledBernstein_iff hL]
  constructor
  · rintro ⟨y, rfl⟩
    have h0 := dirichletBernsteinNullMatrix_eval_zero L n y
    have hR := dirichletBernsteinNullMatrix_eval_right hL n y
    rw [sum_eval_scaledBernsteinPoly_zero] at h0
    rw [sum_eval_scaledBernsteinPoly_right hL] at hR
    exact ⟨h0, hR⟩
  · rintro ⟨h0, hn⟩
    refine ⟨fun j ↦ β ⟨j.val + 1, by omega⟩, ?_⟩
    ext i
    simp only [mulVec, dotProduct, dirichletBernsteinNullMatrix_apply]
    by_cases hi0 : i.val = 0
    · rw [show i = 0 from Fin.ext hi0, h0]
      exact Finset.sum_eq_zero fun j _ ↦ by simp
    · by_cases hin : i.val = n
      · rw [show i = Fin.last n from Fin.ext hin, hn]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [Fin.val_last]
        have hj := j.isLt
        split_ifs <;> first | omega | ring
      · have hi_lt := i.isLt
        let j0 : Fin (n - 1) := ⟨i.val - 1, by omega⟩
        rw [Finset.sum_eq_single j0]
        · have hj0_eq : i.val = j0.val + 1 := by dsimp [j0]; omega
          split_ifs
          rw [one_mul]
          congr 1
          ext
          dsimp [j0]
          omega
        · intro j _ hjj0
          have hne : i.val ≠ j.val + 1 := by
            intro heq; apply hjj0; ext; dsimp [j0]; omega
          split_ifs <;> first | contradiction | ring
        · intro habs; exact absurd (Finset.mem_univ _) habs

/-- Fixed-fixed clamped endpoint characterization ($u(0) = u'(0) = u(L) = u'(L) = 0$) for a
degree-$n$ Bernstein expansion on $[0, L]$ ($4 \le n$, $L \ne 0$). -/
theorem clamped_scaledBernstein_iff {L : ℝ} (hL : L ≠ 0) {n : ℕ} (hn : 4 ≤ n)
    (β : Fin (n + 1) → ℝ) :
    ((∑ k : Fin (n + 1), β k * (scaledBernsteinPoly L n k).eval 0) = 0 ∧
      deriv (fun x ↦ ∑ k : Fin (n + 1), β k * (scaledBernsteinPoly L n k).eval x) 0 = 0 ∧
      (∑ k : Fin (n + 1), β k * (scaledBernsteinPoly L n k).eval L) = 0 ∧
      deriv (fun x ↦ ∑ k : Fin (n + 1), β k * (scaledBernsteinPoly L n k).eval x) L = 0) ↔
      β ⟨0, by omega⟩ = 0 ∧ β ⟨1, by omega⟩ = 0 ∧
        β ⟨n - 1, by omega⟩ = 0 ∧ β ⟨n, by omega⟩ = 0 := by
  have hn1 : 1 ≤ n := by omega
  have hscale : (n : ℝ) * L⁻¹ ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (inv_ne_zero hL)
  rw [sum_eval_scaledBernsteinPoly_zero, deriv_sum_eval_scaledBernsteinPoly_zero L hn1,
    sum_eval_scaledBernsteinPoly_right hL, deriv_sum_eval_scaledBernsteinPoly_right hL hn1]
  change (β ⟨0, by omega⟩ = 0 ∧ (n : ℝ) * L⁻¹ * (β ⟨1, by omega⟩ - β ⟨0, by omega⟩) = 0 ∧
      β ⟨n, by omega⟩ = 0 ∧ (n : ℝ) * L⁻¹ * (β ⟨n, by omega⟩ - β ⟨n - 1, by omega⟩) = 0) ↔ _
  simp only [mul_eq_zero, hscale, false_or, sub_eq_zero]
  constructor
  · rintro ⟨h0, h1, hn0, hn1'⟩
    exact ⟨h0, h1.trans h0, hn1'.symm.trans hn0, hn0⟩
  · rintro ⟨h0, h1, hn1', hn0⟩
    exact ⟨h0, h1.trans h0.symm, hn0, hn0.trans hn1'.symm⟩

/-- Boundary-nullspace basis matrix $T_b \in \mathbb{R}^{(n+1) \times (n-3)}$ enforcing fixed-fixed
clamped boundary conditions $u(0) = u'(0) = u(L) = u'(L) = 0$ by zeroing
$\beta_0, \beta_1, \beta_{n-1}, \beta_n$. -/
def clampedBernsteinNullMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n - 3)) ℝ :=
  Matrix.of fun i j ↦ if i.val = j.val + 2 then 1 else 0

/-- Definitional unfolding of `clampedBernsteinNullMatrix`. -/
theorem clampedBernsteinNullMatrix_def (n : ℕ) :
    clampedBernsteinNullMatrix n =
      Matrix.of fun i j ↦ if i.val = j.val + 2 then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `clampedBernsteinNullMatrix n`. -/
@[simp]
theorem clampedBernsteinNullMatrix_apply (n : ℕ) (i : Fin (n + 1)) (j : Fin (n - 3)) :
    clampedBernsteinNullMatrix n i j = if i.val = j.val + 2 then 1 else 0 := by
  rfl

/-- Full column rank (`Function.Injective mulVec`) of `clampedBernsteinNullMatrix n`. -/
theorem injective_clampedBernsteinNullMatrix_mulVec (n : ℕ) :
    Function.Injective (clampedBernsteinNullMatrix n).mulVec := by
  intro y₁ y₂ hy
  ext j
  have hrow := congrFun hy ⟨j.val + 2, by omega⟩
  have heval : ∀ y : Fin (n - 3) → ℝ,
      (clampedBernsteinNullMatrix n *ᵥ y) ⟨j.val + 2, by omega⟩ = y j := fun y ↦ by
    simp only [mulVec, dotProduct, clampedBernsteinNullMatrix_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      have hne : j.val + 2 ≠ k.val + 2 := by have := Fin.val_ne_of_ne hkj; omega
      split_ifs <;> first | contradiction | ring
    · intro habs; exact absurd (Finset.mem_univ _) habs
  rwa [heval y₁, heval y₂] at hrow

/-- Exact clamped endpoint vanishing ($u(0) = u'(0) = u(L) = u'(L) = 0$) for every mode generated
by `clampedBernsteinNullMatrix n` ($4 \le n$, $L \ne 0$). -/
theorem clampedBernsteinNullMatrix_endpoints {L : ℝ} (hL : L ≠ 0) {n : ℕ} (hn : 4 ≤ n)
    (y : Fin (n - 3) → ℝ) :
    let β := clampedBernsteinNullMatrix n *ᵥ y
    (∑ k : Fin (n + 1), β k * (scaledBernsteinPoly L n k).eval 0) = 0 ∧
      deriv (fun x ↦ ∑ k : Fin (n + 1), β k * (scaledBernsteinPoly L n k).eval x) 0 = 0 ∧
      (∑ k : Fin (n + 1), β k * (scaledBernsteinPoly L n k).eval L) = 0 ∧
      deriv (fun x ↦ ∑ k : Fin (n + 1), β k * (scaledBernsteinPoly L n k).eval x) L = 0 := by
  dsimp only
  rw [clamped_scaledBernstein_iff hL hn]
  have hrow : ∀ (i : Fin (n + 1)), (∀ j : Fin (n - 3), i.val ≠ j.val + 2) →
      (clampedBernsteinNullMatrix n *ᵥ y) i = 0 := fun i hi ↦ by
    simp only [mulVec, dotProduct, clampedBernsteinNullMatrix_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hij := hi j
    split_ifs <;> first | contradiction | ring
  exact ⟨hrow _ (fun j ↦ by dsimp; omega), hrow _ (fun j ↦ by dsimp; omega),
    hrow _ (fun j ↦ by have := j.isLt; dsimp; omega),
    hrow _ (fun j ↦ by have := j.isLt; dsimp; omega)⟩

/-- Exact range characterization: `clampedBernsteinNullMatrix n` parameterizes precisely the
coefficient vectors satisfying fixed-fixed clamped boundary conditions at $0$ and $L$ ($4 \le n$,
$L \ne 0$). -/
theorem exists_clampedBernsteinNullMatrix_mulVec_iff {L : ℝ} (hL : L ≠ 0) {n : ℕ} (hn : 4 ≤ n)
    (β : Fin (n + 1) → ℝ) :
    (∃ y : Fin (n - 3) → ℝ, clampedBernsteinNullMatrix n *ᵥ y = β) ↔
      (∑ k : Fin (n + 1), β k * (scaledBernsteinPoly L n k).eval 0) = 0 ∧
        deriv (fun x ↦ ∑ k : Fin (n + 1), β k * (scaledBernsteinPoly L n k).eval x) 0 = 0 ∧
        (∑ k : Fin (n + 1), β k * (scaledBernsteinPoly L n k).eval L) = 0 ∧
        deriv (fun x ↦ ∑ k : Fin (n + 1), β k * (scaledBernsteinPoly L n k).eval x) L = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    exact clampedBernsteinNullMatrix_endpoints hL hn y
  · intro hbc
    obtain ⟨h0, h1, hn1, hn0⟩ := (clamped_scaledBernstein_iff hL hn β).mp hbc
    refine ⟨fun j ↦ β ⟨j.val + 2, by omega⟩, ?_⟩
    have hzero : ∀ i : Fin (n + 1), (∀ j : Fin (n - 3), i.val ≠ j.val + 2) →
        (clampedBernsteinNullMatrix n *ᵥ fun j : Fin (n - 3) ↦
          β ⟨j.val + 2, by omega⟩) i = 0 := fun i hi ↦ by
      simp only [mulVec, dotProduct, clampedBernsteinNullMatrix_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hij := hi j
      split_ifs <;> first | contradiction | ring
    ext i
    by_cases hi0 : i.val = 0
    · rw [hzero i (fun j ↦ by omega), show i = ⟨0, by omega⟩ from Fin.ext hi0, h0]
    · by_cases hi1 : i.val = 1
      · rw [hzero i (fun j ↦ by omega), show i = ⟨1, by omega⟩ from Fin.ext hi1, h1]
      · by_cases hin1 : i.val = n - 1
        · rw [hzero i (fun j ↦ by have := j.isLt; omega),
            show i = ⟨n - 1, by omega⟩ from Fin.ext hin1, hn1]
        · by_cases hin : i.val = n
          · rw [hzero i (fun j ↦ by have := j.isLt; omega),
              show i = ⟨n, by omega⟩ from Fin.ext hin, hn0]
          · have hi_lt := i.isLt
            let j0 : Fin (n - 3) := ⟨i.val - 2, by omega⟩
            simp only [mulVec, dotProduct, clampedBernsteinNullMatrix_apply]
            rw [Finset.sum_eq_single j0]
            · have hj0_eq : i.val = j0.val + 2 := by dsimp [j0]; omega
              split_ifs
              rw [one_mul]
              congr 1
              ext
              dsimp [j0]
              omega
            · intro j _ hjj0
              have hne : i.val ≠ j.val + 2 := by
                intro heq; apply hjj0; ext; dsimp [j0]; omega
              split_ifs <;> first | contradiction | ring
            · intro habs; exact absurd (Finset.mem_univ _) habs

private lemma iteratedDeriv_two_sum_scaledBernsteinPoly (L : ℝ) (n : ℕ) (β : Fin (n + 1) → ℝ)
    (x : ℝ) :
    iteratedDeriv 2 (fun t ↦ ∑ k : Fin (n + 1), β k * (scaledBernsteinPoly L n k).eval t) x =
      ∑ k : Fin (n + 1), β k * iteratedDeriv 2 (fun t ↦ (scaledBernsteinPoly L n k).eval t) x := by
  let p : ℝ[X] := ∑ k : Fin (n + 1), β k • scaledBernsteinPoly L n k
  have hp : (fun t : ℝ ↦ ∑ k : Fin (n + 1), β k * (scaledBernsteinPoly L n k).eval t) =
      fun t ↦ p.eval t := by
    ext t; simp [p, eval_finsetSum]
  rw [hp, congrFun (iteratedDeriv_eval_polynomial p 2) x]
  simp only [p, iterate_derivative_sum, iterate_derivative_smul, eval_finsetSum, eval_smul,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [congrFun (iteratedDeriv_eval_polynomial (scaledBernsteinPoly L n k) 2) x]

/-- Simply supported Euler-Bernoulli endpoint characterization
($u(0) = u''(0) = u(L) = u''(L) = 0$) for a degree-$n$ Bernstein expansion ($4 \le n$, $L \ne 0$).
-/
theorem simplySupported_scaledBernstein_iff {L : ℝ} (hL : L ≠ 0) {n : ℕ} (hn : 4 ≤ n)
    (β : Fin (n + 1) → ℝ) :
    ((∑ k : Fin (n + 1), β k * (scaledBernsteinPoly L n k).eval 0) = 0 ∧
      iteratedDeriv 2 (fun x ↦ ∑ k : Fin (n + 1), β k * (scaledBernsteinPoly L n k).eval x) 0 =
        0 ∧
      (∑ k : Fin (n + 1), β k * (scaledBernsteinPoly L n k).eval L) = 0 ∧
      iteratedDeriv 2 (fun x ↦ ∑ k : Fin (n + 1), β k * (scaledBernsteinPoly L n k).eval x) L =
        0) ↔
      β ⟨0, by omega⟩ = 0 ∧ β ⟨2, by omega⟩ = 2 * β ⟨1, by omega⟩ ∧
        β ⟨n - 2, by omega⟩ = 2 * β ⟨n - 1, by omega⟩ ∧ β ⟨n, by omega⟩ = 0 := by
  have hscale : (n : ℝ) * ((n - 1 : ℕ) : ℝ) * L⁻¹ ^ 2 ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) (pow_ne_zero 2 (inv_ne_zero hL)) <;>
      exact Nat.cast_ne_zero.mpr (by omega)
  have hd2_zero :
      iteratedDeriv 2 (fun x ↦ ∑ k : Fin (n + 1), β k * (scaledBernsteinPoly L n k).eval x) 0 =
        (n : ℝ) * ((n - 1 : ℕ) : ℝ) * L⁻¹ ^ 2 *
          (β ⟨0, by omega⟩ - 2 * β ⟨1, by omega⟩ + β ⟨2, by omega⟩) := by
    rw [iteratedDeriv_two_sum_scaledBernsteinPoly]
    let i0 : Fin (n + 1) := ⟨0, by omega⟩
    let i1 : Fin (n + 1) := ⟨1, by omega⟩
    let i2 : Fin (n + 1) := ⟨2, by omega⟩
    have hsub : (∑ k : Fin (n + 1),
          β k * iteratedDeriv 2 (fun t ↦ (scaledBernsteinPoly L n k).eval t) 0) =
        ∑ k ∈ ({i0, i1, i2} : Finset (Fin (n + 1))),
          β k * iteratedDeriv 2 (fun t ↦ (scaledBernsteinPoly L n k).eval t) 0 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have hk0 : (k : ℕ) ≠ 0 := fun h ↦ hk.1 (Fin.ext h)
      have hk1 : (k : ℕ) ≠ 1 := fun h ↦ hk.2.1 (Fin.ext h)
      have hk2 : (k : ℕ) ≠ 2 := fun h ↦ hk.2.2 (Fin.ext h)
      rw [iteratedDeriv_two_eval_scaledBernsteinPoly_zero]
      split_ifs <;> first | contradiction | ring
    rw [hsub, Finset.sum_insert (by simp [i0, i1, i2, Fin.ext_iff]),
      Finset.sum_pair (by simp [i1, i2, Fin.ext_iff])]
    dsimp only [i0, i1, i2]
    rw [iteratedDeriv_two_eval_scaledBernsteinPoly_zero,
      iteratedDeriv_two_eval_scaledBernsteinPoly_zero,
      iteratedDeriv_two_eval_scaledBernsteinPoly_zero]
    norm_num
    ring
  have hd2_right :
      iteratedDeriv 2 (fun x ↦ ∑ k : Fin (n + 1), β k * (scaledBernsteinPoly L n k).eval x) L =
        (n : ℝ) * ((n - 1 : ℕ) : ℝ) * L⁻¹ ^ 2 *
          (β ⟨n, by omega⟩ - 2 * β ⟨n - 1, by omega⟩ + β ⟨n - 2, by omega⟩) := by
    rw [iteratedDeriv_two_sum_scaledBernsteinPoly]
    let j0 : Fin (n + 1) := ⟨n - 2, by omega⟩
    let j1 : Fin (n + 1) := ⟨n - 1, by omega⟩
    let j2 : Fin (n + 1) := ⟨n, by omega⟩
    have hsub : (∑ k : Fin (n + 1),
          β k * iteratedDeriv 2 (fun t ↦ (scaledBernsteinPoly L n k).eval t) L) =
        ∑ k ∈ ({j0, j1, j2} : Finset (Fin (n + 1))),
          β k * iteratedDeriv 2 (fun t ↦ (scaledBernsteinPoly L n k).eval t) L := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have hkn : (k : ℕ) ≠ n := fun h ↦ hk.2.2 (Fin.ext (by dsimp [j2]; exact h))
      have hkn1 : (k : ℕ) + 1 ≠ n := fun h ↦ hk.2.1 (Fin.ext (by dsimp [j1]; omega))
      have hkn2 : (k : ℕ) + 2 ≠ n := fun h ↦ hk.1 (Fin.ext (by dsimp [j0]; omega))
      rw [iteratedDeriv_two_eval_scaledBernsteinPoly_right hL]
      split_ifs <;> first | contradiction | ring
    have hj0 : j0 ∉ ({j1, j2} : Finset (Fin (n + 1))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [j0, j1] at this; omega,
        fun h ↦ by have := congrArg Fin.val h; dsimp [j0, j2] at this; omega⟩
    have hj12 : j1 ≠ j2 := fun h ↦ by have := congrArg Fin.val h; dsimp [j1, j2] at this; omega
    rw [hsub, Finset.sum_insert hj0, Finset.sum_pair hj12]
    dsimp only [j0, j1, j2]
    rw [iteratedDeriv_two_eval_scaledBernsteinPoly_right hL,
      iteratedDeriv_two_eval_scaledBernsteinPoly_right hL,
      iteratedDeriv_two_eval_scaledBernsteinPoly_right hL]
    split_ifs <;> first | omega | ring
  rw [sum_eval_scaledBernsteinPoly_zero, sum_eval_scaledBernsteinPoly_right hL, hd2_zero,
    hd2_right]
  change (β ⟨0, by omega⟩ = 0 ∧ _ = 0 ∧ β ⟨n, by omega⟩ = 0 ∧ _ = 0) ↔ _
  simp only [mul_eq_zero, hscale, false_or]
  constructor
  · rintro ⟨h0, h12, hn0, hn12⟩
    exact ⟨h0, by linarith, by linarith, hn0⟩
  · rintro ⟨h0, h12, hn12, hn0⟩
    exact ⟨h0, by linarith, hn0, by linarith⟩

/-- 1D interior collocation evaluation matrix $\Phi \in \mathbb{R}^{N_x \times (n+1)}$ with entries
$\Phi_{i, k} = B_{n, k}^{[0, L]}(x_i)$. -/
noncomputable def bernsteinCollocationMatrix (L : ℝ) (n : ℕ) {Nx : ℕ} (xInt : Fin Nx → ℝ) :
    Matrix (Fin Nx) (Fin (n + 1)) ℝ :=
  Matrix.of fun (i : Fin Nx) (k : Fin (n + 1)) ↦ (scaledBernsteinPoly L n k).eval (xInt i)

/-- Definitional unfolding of `bernsteinCollocationMatrix`. -/
theorem bernsteinCollocationMatrix_def (L : ℝ) (n : ℕ) {Nx : ℕ} (xInt : Fin Nx → ℝ) :
    bernsteinCollocationMatrix L n xInt =
      Matrix.of fun (i : Fin Nx) (k : Fin (n + 1)) ↦
        (scaledBernsteinPoly L n k).eval (xInt i) := by
  rfl

/-- Entrywise evaluation of `bernsteinCollocationMatrix L n xInt`. -/
@[simp]
theorem bernsteinCollocationMatrix_apply (L : ℝ) (n : ℕ) {Nx : ℕ} (xInt : Fin Nx → ℝ)
    (i : Fin Nx) (k : Fin (n + 1)) :
    bernsteinCollocationMatrix L n xInt i k = (scaledBernsteinPoly L n k).eval (xInt i) := by
  rfl

/-- Unisolvence of 1D Bernstein collocation: on $N_x > n$ distinct points and $L \ne 0$,
`bernsteinCollocationMatrix L n xInt` has trivial nullspace (`Function.Injective mulVec`). -/
theorem injective_bernsteinCollocationMatrix_mulVec {L : ℝ} (hL : L ≠ 0) {n Nx : ℕ}
    (hNx : n < Nx) {xInt : Fin Nx → ℝ} (hx : Function.Injective xInt) :
    Function.Injective (bernsteinCollocationMatrix L n xInt).mulVec := by
  rw [← Matrix.coe_mulVecLin, injective_iff_map_eq_zero]
  intro β hβ
  let p : ℝ[X] := ∑ k : Fin (n + 1), β k • scaledBernsteinPoly L n k
  have hp_mem : p ∈ Polynomial.degreeLE ℝ n :=
    Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (scaledBernsteinPoly_mem_degreeLE L n k)
  have hp_deg : p.natDegree ≤ n := natDegree_le_of_degree_le (mem_degreeLE.mp hp_mem)
  have heval : ∀ i : Fin Nx, p.eval (xInt i) = 0 := fun i ↦ by
    have hi := congrFun hβ i
    simp only [Matrix.mulVecLin_apply, mulVec, dotProduct, bernsteinCollocationMatrix_apply,
      Pi.zero_apply] at hi
    simpa [p, eval_finsetSum, mul_comm] using hi
  have hp0 : p = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hx heval
    (by simpa [Fintype.card_fin] using hp_deg.trans_lt hNx)
  exact Fintype.linearIndependent_iff.mp (linearIndependent_scaledBernsteinPoly hL n) β hp0 |>
    funext

private lemma posDef_transpose_mul_self_of_injective {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (hM : Function.Injective M.mulVec) : (Mᵀ * M).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose]
  · have hMx : M *ᵥ x ≠ 0 := fun h0 ↦ hx (hM (by rwa [mulVec_zero]))
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hMx
    have hdot : star x ⬝ᵥ ((Mᵀ * M) *ᵥ x) = ∑ k : α, (M *ᵥ x) k * (M *ᵥ x) k := by
      rw [star_trivial, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      rfl
    rw [hdot]
    exact Finset.sum_pos' (fun k _ ↦ mul_self_nonneg _)
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

/-- Positive definiteness of the unprojected 1D Bernstein collocation Gram matrix $\Phi^\top \Phi$
on $N_x > n$ distinct collocation nodes ($L \ne 0$). -/
theorem posDef_bernsteinGram {L : ℝ} (hL : L ≠ 0) {n Nx : ℕ} (hNx : n < Nx)
    {xInt : Fin Nx → ℝ} (hx : Function.Injective xInt) :
    ((bernsteinCollocationMatrix L n xInt)ᵀ * bernsteinCollocationMatrix L n xInt).PosDef :=
  posDef_transpose_mul_self_of_injective _ (injective_bernsteinCollocationMatrix_mulVec hL hNx hx)

/-- Positive definiteness of the boundary-reduced 1D Bernstein Gram matrix
$\mathcal{G}_{\mathrm{red}} = T_b^\top \Phi^\top \Phi T_b$ for any full-column-rank boundary
projection $T_b$ ($L \ne 0$, $N_x > n$, injective `xInt`). -/
theorem posDef_bernsteinReducedGram {L : ℝ} (hL : L ≠ 0) {n Nx r : ℕ} (hNx : n < Nx)
    {xInt : Fin Nx → ℝ} (hx : Function.Injective xInt) {Tb : Matrix (Fin (n + 1)) (Fin r) ℝ}
    (hTb : Function.Injective Tb.mulVec) :
    (Tbᵀ * (bernsteinCollocationMatrix L n xInt)ᵀ *
      bernsteinCollocationMatrix L n xInt * Tb).PosDef := by
  let Φ := bernsteinCollocationMatrix L n xInt
  have hinj : Function.Injective (Φ * Tb).mulVec := fun y₁ y₂ hy ↦ by
    rw [← mulVec_mulVec, ← mulVec_mulVec] at hy
    exact hTb (injective_bernsteinCollocationMatrix_mulVec hL hNx hx hy)
  simpa only [Φ, transpose_mul, Matrix.mul_assoc] using
    posDef_transpose_mul_self_of_injective (Φ * Tb) hinj

/-- Positive definiteness of the homogeneous-Dirichlet reduced Gram matrix on $N_x > n$ distinct
collocation points ($L \ne 0$). -/
theorem posDef_dirichletBernsteinReducedGram {L : ℝ} (hL : L ≠ 0) {n Nx : ℕ} (hNx : n < Nx)
    {xInt : Fin Nx → ℝ} (hx : Function.Injective xInt) :
    ((dirichletBernsteinNullMatrix n)ᵀ * (bernsteinCollocationMatrix L n xInt)ᵀ *
      bernsteinCollocationMatrix L n xInt * dirichletBernsteinNullMatrix n).PosDef :=
  posDef_bernsteinReducedGram hL hNx hx (injective_dirichletBernsteinNullMatrix_mulVec n)

/-- Positive definiteness of the fixed-fixed clamped reduced Gram matrix on $N_x > n$ distinct
collocation points ($L \ne 0$). -/
theorem posDef_clampedBernsteinReducedGram {L : ℝ} (hL : L ≠ 0) {n Nx : ℕ} (hNx : n < Nx)
    {xInt : Fin Nx → ℝ} (hx : Function.Injective xInt) :
    ((clampedBernsteinNullMatrix n)ᵀ * (bernsteinCollocationMatrix L n xInt)ᵀ *
      bernsteinCollocationMatrix L n xInt * clampedBernsteinNullMatrix n).PosDef :=
  posDef_bernsteinReducedGram hL hNx hx (injective_clampedBernsteinNullMatrix_mulVec n)

end BoundaryAndCollocation1D

/-! ### 3. 2D Tensor-Product Bernstein Basis on `[0, L] × [0, H]` -/

section Tensor2D

/-- 2D tensor-product scaled Bernstein basis function
$B_{n_x, k_x}^{[0, L]}(x_0)\, B_{n_y, k_y}^{[0, H]}(x_1)$ on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def rectBernsteinBasis (L H : ℝ) (nx ny : ℕ)
    (idx : Fin (nx + 1) × Fin (ny + 1)) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (scaledBernsteinPoly L nx idx.1).eval (x 0) * (scaledBernsteinPoly H ny idx.2).eval (x 1)

/-- Definitional unfolding of `rectBernsteinBasis`. -/
theorem rectBernsteinBasis_def (L H : ℝ) (nx ny : ℕ)
    (idx : Fin (nx + 1) × Fin (ny + 1)) (x : EuclideanSpace ℝ (Fin 2)) :
    rectBernsteinBasis L H nx ny idx x =
      (scaledBernsteinPoly L nx idx.1).eval (x 0) *
        (scaledBernsteinPoly H ny idx.2).eval (x 1) := by
  rfl

/-- Conversion from a pair index `(kx, ky) : Fin (nx + 1) × Fin (ny + 1)` to a dependent
multi-index `(j : Fin 2) → Fin (![nx, ny] j + 1)` for `Polynomial.mvBernsteinBasis`. -/
def rectMultiIndex {nx ny : ℕ} (idx : Fin (nx + 1) × Fin (ny + 1)) :
    (j : Fin 2) → Fin (![nx, ny] j + 1)
  | 0 => idx.1
  | 1 => idx.2

/-- Definitional unfolding of `rectMultiIndex`. -/
theorem rectMultiIndex_def {nx ny : ℕ} (idx : Fin (nx + 1) × Fin (ny + 1)) :
    rectMultiIndex idx = fun j : Fin 2 ↦ match j with
      | 0 => idx.1
      | 1 => idx.2 := by
  ext j
  fin_cases j <;> rfl

/-- Coordinatewise evaluation of `rectMultiIndex`. -/
theorem rectMultiIndex_apply {nx ny : ℕ} (idx : Fin (nx + 1) × Fin (ny + 1)) (j : Fin 2) :
    rectMultiIndex idx j = match j with
      | 0 => idx.1
      | 1 => idx.2 := by
  fin_cases j <;> rfl

/-- First coordinate (`j = 0`) of `rectMultiIndex idx`. -/
@[simp]
theorem rectMultiIndex_zero {nx ny : ℕ} (idx : Fin (nx + 1) × Fin (ny + 1)) :
    rectMultiIndex idx 0 = idx.1 := by
  rfl

/-- Second coordinate (`j = 1`) of `rectMultiIndex idx`. -/
@[simp]
theorem rectMultiIndex_one {nx ny : ℕ} (idx : Fin (nx + 1) × Fin (ny + 1)) :
    rectMultiIndex idx 1 = idx.2 := by
  rfl

/-- Bridge from `rectBernsteinBasis` on $[0, L] \times [0, H]$ to `Polynomial.mvBernsteinBasis`
evaluated at the rescaled coordinates `![L⁻¹ * x 0, H⁻¹ * x 1]`. -/
theorem rectBernsteinBasis_eq_mvBernsteinBasis (L H : ℝ) (nx ny : ℕ)
    (idx : Fin (nx + 1) × Fin (ny + 1)) (x : EuclideanSpace ℝ (Fin 2)) :
    rectBernsteinBasis L H nx ny idx x =
      Polynomial.mvBernsteinBasis ![nx, ny] (rectMultiIndex idx) ![L⁻¹ * x 0, H⁻¹ * x 1] := by
  rw [rectBernsteinBasis_def, Polynomial.mvBernsteinBasis_def, Fin.prod_univ_two]
  simp [eval_scaledBernsteinPoly, bernsteinPolynomial]

/-- Inverse bridge expressing `Polynomial.mvBernsteinBasis ![nx, ny]` on $[0, 1]^2$ via
`rectBernsteinBasis L H nx ny` when $L \ne 0$ and $H \ne 0$. -/
theorem mvBernsteinBasis_eq_rectBernsteinBasis {L H : ℝ} (hL : L ≠ 0) (hH : H ≠ 0) (nx ny : ℕ)
    (i : (j : Fin 2) → Fin (![nx, ny] j + 1)) (ζ : Fin 2 → ℝ) :
    Polynomial.mvBernsteinBasis ![nx, ny] i ζ =
      rectBernsteinBasis L H nx ny (i 0, i 1) (WithLp.toLp 2 ![L * ζ 0, H * ζ 1]) := by
  rw [rectBernsteinBasis_eq_mvBernsteinBasis]
  congr 1
  · ext j; fin_cases j <;> rfl
  · ext j; fin_cases j <;> simp [inv_mul_cancel_left₀, hL, hH]

private lemma contDiff_eval_coord (p : ℝ[X]) (i : Fin 2) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ p.eval (x i)) :=
  (contDiff_eval_polynomial p ⊤).comp
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).contDiff

/-- Every 2D Bernstein basis function `rectBernsteinBasis L H nx ny idx` is $C^\infty$-smooth on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_rectBernsteinBasis (L H : ℝ) (nx ny : ℕ)
    (idx : Fin (nx + 1) × Fin (ny + 1)) :
    ContDiff ℝ ⊤ (rectBernsteinBasis L H nx ny idx) :=
  (contDiff_eval_coord (scaledBernsteinPoly L nx idx.1) 0).mul
    (contDiff_eval_coord (scaledBernsteinPoly H ny idx.2) 1)

/-- Partition of unity
$\sum_{k_x, k_y} B_{n_x, k_x}^{[0, L]}(x_0)\, B_{n_y, k_y}^{[0, H]}(x_1) = 1$ on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem sum_rectBernsteinBasis (L H : ℝ) (nx ny : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    (∑ idx : Fin (nx + 1) × Fin (ny + 1), rectBernsteinBasis L H nx ny idx x) = 1 := by
  simp_rw [rectBernsteinBasis_def]
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, sum_eval_scaledBernsteinPoly H ny (x 1), mul_one,
    sum_eval_scaledBernsteinPoly L nx (x 0)]

/-- Nonnegativity of `rectBernsteinBasis L H nx ny idx` on $[0, L] \times [0, H]$ ($0 < L$,
$0 < H$). -/
theorem rectBernsteinBasis_nonneg {L H : ℝ} (hL : 0 < L) (hH : 0 < H) (nx ny : ℕ)
    (idx : Fin (nx + 1) × Fin (ny + 1)) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x 0 ∈ Set.Icc 0 L) (hy : x 1 ∈ Set.Icc 0 H) :
    0 ≤ rectBernsteinBasis L H nx ny idx x :=
  mul_nonneg (eval_scaledBernsteinPoly_nonneg hL nx idx.1 hx)
    (eval_scaledBernsteinPoly_nonneg hH ny idx.2 hy)

/-- Strict interior positivity of `rectBernsteinBasis L H nx ny idx` on $(0, L) \times (0, H)$
($0 < L$, $0 < H$). -/
theorem rectBernsteinBasis_pos {L H : ℝ} (hL : 0 < L) (hH : 0 < H) {nx ny : ℕ}
    (idx : Fin (nx + 1) × Fin (ny + 1)) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x 0 ∈ Set.Ioo 0 L) (hy : x 1 ∈ Set.Ioo 0 H) :
    0 < rectBernsteinBasis L H nx ny idx x :=
  mul_pos (eval_scaledBernsteinPoly_pos hL (Nat.lt_succ_iff.mp idx.1.isLt) hx)
    (eval_scaledBernsteinPoly_pos hH (Nat.lt_succ_iff.mp idx.2.isLt) hy)

/-- Basis dimension $(13 + 1)(13 + 1) = 196$ for the degree-$(13, 13)$ 2D Bernstein basis. -/
theorem rectBernstein_card_thirteen : Fintype.card (Fin (13 + 1) × Fin (13 + 1)) = 196 := by
  simp

private lemma hasFDerivAt_eval_proj (p : ℝ[X]) (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ p.eval (y i))
      (p.derivative.eval (x i) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i) x := by
  let π := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i
  have h := (p.hasDerivAt (x i)).comp_hasFDerivAt x π.hasFDerivAt
  convert h using 1
  ext v
  simp [π]

private lemma fderiv_eval_mul_coord (p q : ℝ[X]) (y : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ p.eval (z 0) * q.eval (z 1)) y =
      (p.derivative.eval (y 0) * q.eval (y 1)) •
          EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 +
        (p.eval (y 0) * q.derivative.eval (y 1)) •
          EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1 := by
  have hd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ p.eval (z 0) * q.eval (z 1))
      (p.eval (y 0) • (q.derivative.eval (y 1) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) +
        q.eval (y 1) • (p.derivative.eval (y 0) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0))
      y :=
    (hasFDerivAt_eval_proj p 0 y).mul (hasFDerivAt_eval_proj q 1 y)
  rw [hd.fderiv]
  ext v
  simp only [add_apply, smul_apply, EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul]
  ring

private lemma laplacian_eval_mul_coord (p q : ℝ[X]) (x : EuclideanSpace ℝ (Fin 2)) :
    Laplacian.laplacian (fun y : EuclideanSpace ℝ (Fin 2) ↦ p.eval (y 0) * q.eval (y 1)) x =
      iteratedDeriv 2 (fun t ↦ p.eval t) (x 0) * q.eval (x 1) +
        p.eval (x 0) * iteratedDeriv 2 (fun t ↦ q.eval t) (x 1) := by
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ p.eval (y 0) * q.eval (y 1)
  have hcont : ContDiff ℝ ⊤ F := (contDiff_eval_coord p 0).mul (contDiff_eval_coord q 1)
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hdiff2 : DifferentiableAt ℝ (fderiv ℝ F) x :=
    ((hcont.contDiffAt (x := x)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdiff2, Fin.sum_univ_two]
  have hb00 : b 0 0 = 1 := by simp [b]
  have hb01 : b 0 1 = 0 := by simp [b]
  have hb10 : b 1 0 = 0 := by simp [b]
  have hb11 : b 1 1 = 1 := by simp [b]
  have hdir0 : (fun y ↦ fderiv ℝ F y (b 0)) = fun y ↦ p.derivative.eval (y 0) * q.eval (y 1) := by
    ext y; simp [F, fderiv_eval_mul_coord p q y, hb00, hb01]
  have hdir1 : (fun y ↦ fderiv ℝ F y (b 1)) = fun y ↦ p.eval (y 0) * q.derivative.eval (y 1) := by
    ext y; simp [F, fderiv_eval_mul_coord p q y, hb10, hb11]
  rw [hdir0, hdir1, fderiv_eval_mul_coord p.derivative q x, fderiv_eval_mul_coord p q.derivative x]
  simp only [add_apply, smul_apply, EuclideanSpace.proj,
    PiLp.proj_apply, hb00, hb01, hb10, hb11, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
  rw [iteratedDeriv_eval_polynomial p 2, iteratedDeriv_eval_polynomial q 2]
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]

/-- Exact Euclidean Laplacian formula for `rectBernsteinBasis L H nx ny idx` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem laplacian_rectBernsteinBasis (L H : ℝ) (nx ny : ℕ)
    (idx : Fin (nx + 1) × Fin (ny + 1)) (x : EuclideanSpace ℝ (Fin 2)) :
    Laplacian.laplacian (rectBernsteinBasis L H nx ny idx) x =
      iteratedDeriv 2 (fun t ↦ (scaledBernsteinPoly L nx idx.1).eval t) (x 0) *
          (scaledBernsteinPoly H ny idx.2).eval (x 1) +
        (scaledBernsteinPoly L nx idx.1).eval (x 0) *
          iteratedDeriv 2 (fun t ↦ (scaledBernsteinPoly H ny idx.2).eval t) (x 1) :=
  laplacian_eval_mul_coord (scaledBernsteinPoly L nx idx.1) (scaledBernsteinPoly H ny idx.2) x

/-- Tensor-product 2D Bernstein collocation evaluation matrix on `Fin Mx × Fin My` at grid nodes
`WithLp.toLp 2 ![xGrid i, yGrid j]`. -/
noncomputable def rectBernsteinCollocationMatrix (L H : ℝ) (nx ny : ℕ) {Mx My : ℕ}
    (xGrid : Fin Mx → ℝ) (yGrid : Fin My → ℝ) :
    Matrix (Fin Mx × Fin My) (Fin (nx + 1) × Fin (ny + 1)) ℝ :=
  Matrix.of fun p idx ↦
    rectBernsteinBasis L H nx ny idx (WithLp.toLp 2 ![xGrid p.1, yGrid p.2])

/-- Definitional unfolding of `rectBernsteinCollocationMatrix`. -/
theorem rectBernsteinCollocationMatrix_def (L H : ℝ) (nx ny : ℕ) {Mx My : ℕ}
    (xGrid : Fin Mx → ℝ) (yGrid : Fin My → ℝ) :
    rectBernsteinCollocationMatrix L H nx ny xGrid yGrid =
      Matrix.of fun p idx ↦
        rectBernsteinBasis L H nx ny idx (WithLp.toLp 2 ![xGrid p.1, yGrid p.2]) := by
  rfl

/-- Entrywise evaluation of `rectBernsteinCollocationMatrix L H nx ny xGrid yGrid`. -/
@[simp]
theorem rectBernsteinCollocationMatrix_apply (L H : ℝ) (nx ny : ℕ) {Mx My : ℕ}
    (xGrid : Fin Mx → ℝ) (yGrid : Fin My → ℝ) (p : Fin Mx × Fin My)
    (idx : Fin (nx + 1) × Fin (ny + 1)) :
    rectBernsteinCollocationMatrix L H nx ny xGrid yGrid p idx =
      (scaledBernsteinPoly L nx idx.1).eval (xGrid p.1) *
        (scaledBernsteinPoly H ny idx.2).eval (yGrid p.2) := by
  simp [rectBernsteinCollocationMatrix_def, rectBernsteinBasis_def]

/-- Unisolvence of 2D tensor-product Bernstein collocation on a Cartesian grid of $M_x > n_x$ by
$M_y > n_y$ distinct nodes ($L \ne 0$, $H \ne 0$). -/
theorem injective_rectBernsteinCollocationMatrix_mulVec {L H : ℝ} (hL : L ≠ 0) (hH : H ≠ 0)
    {nx ny Mx My : ℕ} (hMx : nx < Mx) (hMy : ny < My) {xGrid : Fin Mx → ℝ} {yGrid : Fin My → ℝ}
    (hx : Function.Injective xGrid) (hy : Function.Injective yGrid) :
    Function.Injective (rectBernsteinCollocationMatrix L H nx ny xGrid yGrid).mulVec := by
  rw [← Matrix.coe_mulVecLin, injective_iff_map_eq_zero]
  intro c hc
  have hinjX := injective_bernsteinCollocationMatrix_mulVec hL hMx hx
  have hinjY := injective_bernsteinCollocationMatrix_mulVec hH hMy hy
  have hvZero : ∀ j : Fin My,
      (fun kx : Fin (nx + 1) ↦
        (bernsteinCollocationMatrix H ny yGrid *ᵥ fun ky ↦ c (kx, ky)) j) = 0 := by
    intro j
    apply hinjX
    rw [mulVec_zero]
    ext i
    have hij := congrFun hc (i, j)
    simp only [Matrix.mulVecLin_apply, mulVec, dotProduct, rectBernsteinCollocationMatrix_apply,
      bernsteinCollocationMatrix_apply, Pi.zero_apply] at hij ⊢
    rw [← hij, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun kx _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ky _ ↦ by ring
  ext ⟨kx, ky⟩
  have hwZero : (fun ky' : Fin (ny + 1) ↦ c (kx, ky')) = 0 := by
    apply hinjY
    rw [mulVec_zero]
    ext j
    exact congrFun (hvZero j) kx
  exact congrFun hwZero ky

/-- Positive definiteness of the 2D Bernstein collocation Gram matrix $\Phi_{2\mathrm{D}}^\top
\Phi_{2\mathrm{D}}$ on an oversampled Cartesian grid ($L \ne 0$, $H \ne 0$, $n_x < M_x$,
$n_y < M_y$). -/
theorem posDef_rectBernsteinGram {L H : ℝ} (hL : L ≠ 0) (hH : H ≠ 0)
    {nx ny Mx My : ℕ} (hMx : nx < Mx) (hMy : ny < My) {xGrid : Fin Mx → ℝ} {yGrid : Fin My → ℝ}
    (hx : Function.Injective xGrid) (hy : Function.Injective yGrid) :
    ((rectBernsteinCollocationMatrix L H nx ny xGrid yGrid)ᵀ *
      rectBernsteinCollocationMatrix L H nx ny xGrid yGrid).PosDef :=
  posDef_transpose_mul_self_of_injective _
    (injective_rectBernsteinCollocationMatrix_mulVec hL hH hMx hMy hx hy)

/-- Positive definiteness of any full-column-rank boundary reduction
$T_b^\top \Phi_{2\mathrm{D}}^\top \Phi_{2\mathrm{D}} T_b$ of the 2D Bernstein collocation Gram
matrix ($L \ne 0$, $H \ne 0$, $n_x < M_x$, $n_y < M_y$). -/
theorem posDef_rectBernsteinReducedGram {L H : ℝ} (hL : L ≠ 0) (hH : H ≠ 0)
    {nx ny Mx My r : ℕ} (hMx : nx < Mx) (hMy : ny < My) {xGrid : Fin Mx → ℝ} {yGrid : Fin My → ℝ}
    (hx : Function.Injective xGrid) (hy : Function.Injective yGrid)
    {Tb : Matrix (Fin (nx + 1) × Fin (ny + 1)) (Fin r) ℝ} (hTb : Function.Injective Tb.mulVec) :
    (Tbᵀ * (rectBernsteinCollocationMatrix L H nx ny xGrid yGrid)ᵀ *
      rectBernsteinCollocationMatrix L H nx ny xGrid yGrid * Tb).PosDef := by
  let Φ := rectBernsteinCollocationMatrix L H nx ny xGrid yGrid
  have hinj : Function.Injective (Φ * Tb).mulVec := fun y₁ y₂ hy' ↦ by
    rw [← mulVec_mulVec, ← mulVec_mulVec] at hy'
    exact hTb (injective_rectBernsteinCollocationMatrix_mulVec hL hH hMx hMy hx hy hy')
  simpa only [Φ, transpose_mul, Matrix.mul_assoc] using
    posDef_transpose_mul_self_of_injective (Φ * Tb) hinj

end Tensor2D

end Papers.arxiv_2508_15343
