module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zbigniew Palmowski, Lewis Ramsden,
   Apostolos D. Papaioannou, "Finite-Time Ruin for the Compound Markov Binomial Risk Model",
   arXiv:2507.16448, https://arxiv.org/abs/2507.16448. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Substitution

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Linarith

/-!
# Formal Multivariate Good–Lagrange Inversion Theorem

This module develops, under standard Lean axioms, the formal multivariate Good–Lagrange
inversion theorem over real formal power series `MvPowerSeries σ ℝ` and `PowerSeries ℝ` via
Jacobi's formal Laurent determinant divergence identity.

## Main declarations

- `Papers.arxiv_2507_16448.sigmaMultiIndices`,
  `Papers.arxiv_2507_16448.mem_sigmaMultiIndices`: finite set of multi-indices
  $x : \sigma \to \mathbb{N}$ of total degree $n$.
- `Papers.arxiv_2507_16448.invPhi`, `Papers.arxiv_2507_16448.formalGamma`: multiplicative
  inverse series $\varphi_u^{-1}$ and formal logarithmic Jacobian matrix
  $\Gamma_{u,v}(\varphi) = X_u (\partial_v \varphi_u) \varphi_u^{-1}$.
- `Papers.arxiv_2507_16448.formalGoodLagrangeMV`,
  `Papers.arxiv_2507_16448.existsUnique_formalGoodLagrangeMV`: unique formal multivariate
  series solving $G_u = X_u \cdot \varphi_u(G)$ with zero constant coefficients.
- `Papers.arxiv_2507_16448.formalGoodLagrange`,
  `Papers.arxiv_2507_16448.existsUnique_formalGoodLagrange`: unique univariate formal series
  solving $G_u(X) = X \cdot \varphi_u(G(X))$ with $G_u(0) = 0$.
- `Papers.arxiv_2507_16448.formal_good_lagrange_mv_coeff`,
  `Papers.arxiv_2507_16448.formal_good_lagrange_coeff`: exact multivariate and diagonal
  univariate Good–Lagrange coefficient inversion formulas.

## Source correspondence

Section 4.1 (`Multivariate Lagrangian inversion`) of `arXiv:2507.16448v1`
(`BallotV5-Submitted.tex`): formal multivariate Good–Lagrange coefficient extraction for
implicit systems $\mathbf{G}_v = v \boldsymbol{\Phi}(\mathbf{G}_v)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_16448

/-- Multi-indices $x : \sigma \to \mathbb{N}$ on a finite index set $\sigma$ whose coordinates sum
to $n$. -/
def sigmaMultiIndices (σ : Type*) [Fintype σ] [DecidableEq σ] (n : ℕ) : Finset (σ → ℕ) :=
  (Fintype.piFinset fun _ : σ ↦ Finset.range (n + 1)).filter fun x ↦ ∑ u : σ, x u = n

/-- Explicit unfolding lemma for `sigmaMultiIndices`. -/
theorem sigmaMultiIndices_def (σ : Type*) [Fintype σ] [DecidableEq σ] (n : ℕ) :
    sigmaMultiIndices σ n =
      (Fintype.piFinset fun _ : σ ↦ Finset.range (n + 1)).filter fun x ↦ ∑ u : σ, x u = n := by
  rfl

/-- Membership in `sigmaMultiIndices σ n` is equivalent to having coordinate sum equal to $n$. -/
@[simp, grind =]
theorem mem_sigmaMultiIndices {σ : Type*} [Fintype σ] [DecidableEq σ] {n : ℕ} {x : σ → ℕ} :
    x ∈ sigmaMultiIndices σ n ↔ ∑ u : σ, x u = n := by
  simp only [sigmaMultiIndices, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hx u
  have hle : x u ≤ ∑ v : σ, x v :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u)
  omega

/-- Multiplicative inverse $(\varphi_u)^{-1}$ in `MvPowerSeries σ ℝ` of $\varphi_u$. -/
noncomputable def invPhi {σ : Type*} (φ : σ → MvPowerSeries σ ℝ) (u : σ) : MvPowerSeries σ ℝ :=
  (φ u)⁻¹

/-- Explicit unfolding lemma for `invPhi`. -/
theorem invPhi_def {σ : Type*} (φ : σ → MvPowerSeries σ ℝ) (u : σ) : invPhi φ u = (φ u)⁻¹ := by
  rfl

/-- Right inverse cancellation $\varphi_u \cdot \mathrm{invPhi}\,\varphi\,u = 1$. -/
@[simp]
theorem mul_invPhi_cancel {σ : Type*} {φ : σ → MvPowerSeries σ ℝ}
    (hφ : ∀ u : σ, MvPowerSeries.constantCoeff (φ u) ≠ 0) (u : σ) : φ u * invPhi φ u = 1 :=
  MvPowerSeries.mul_inv_cancel (φ u) (hφ u)

/-- Left inverse cancellation $\mathrm{invPhi}\,\varphi\,u \cdot \varphi_u = 1$. -/
@[simp]
theorem invPhi_mul_cancel {σ : Type*} {φ : σ → MvPowerSeries σ ℝ}
    (hφ : ∀ u : σ, MvPowerSeries.constantCoeff (φ u) ≠ 0) (u : σ) : invPhi φ u * φ u = 1 :=
  MvPowerSeries.inv_mul_cancel (φ u) (hφ u)

/-- Formal logarithmic Jacobian matrix $\Gamma_{u,v}(\varphi) = X_u (\partial_v \varphi_u)
\varphi_u^{-1}$ over `MvPowerSeries σ ℝ`. -/
noncomputable def formalGamma {σ : Type*} (φ : σ → MvPowerSeries σ ℝ) :
    Matrix σ σ (MvPowerSeries σ ℝ) :=
  fun u v ↦ MvPowerSeries.X u * MvPowerSeries.pderiv v (φ u) * invPhi φ u

/-- Explicit unfolding lemma for `formalGamma`. -/
theorem formalGamma_def {σ : Type*} (φ : σ → MvPowerSeries σ ℝ) :
    formalGamma φ = fun u v ↦ MvPowerSeries.X u * MvPowerSeries.pderiv v (φ u) * invPhi φ u := by
  rfl

/-- Entry formula for `formalGamma`. -/
@[simp, grind =]
theorem formalGamma_apply {σ : Type*} (φ : σ → MvPowerSeries σ ℝ) (u v : σ) :
    formalGamma φ u v = MvPowerSeries.X u * MvPowerSeries.pderiv v (φ u) * invPhi φ u := by rfl

/-- Every entry of `formalGamma φ` has zero constant coefficient because of the factor $X_u$. -/
theorem constantCoeff_formalGamma {σ : Type*} (φ : σ → MvPowerSeries σ ℝ) (u v : σ) :
    MvPowerSeries.constantCoeff (formalGamma φ u v) = 0 := by simp [formalGamma_apply]

/-- The determinant of $I - \Gamma(\varphi)$ has constant coefficient $1$. -/
@[simp]
theorem constantCoeff_det_one_sub_formalGamma {σ : Type*} [Fintype σ] [DecidableEq σ]
    (φ : σ → MvPowerSeries σ ℝ) :
    MvPowerSeries.constantCoeff (1 - formalGamma φ).det = 1 := by
  rw [RingHom.map_det (MvPowerSeries.constantCoeff (σ := σ) (R := ℝ)) (1 - formalGamma φ)]
  have hmat : RingHom.mapMatrix (MvPowerSeries.constantCoeff (σ := σ) (R := ℝ))
      (1 - formalGamma φ) = 1 := by
    ext u v; by_cases huv : u = v <;> simp [Matrix.one_apply, huv]
  rw [hmat, Matrix.det_one]

private noncomputable def lagrangeCoord {σ : Type*} (φ : σ → MvPowerSeries σ ℝ) (u : σ) :
    MvPowerSeries σ ℝ := MvPowerSeries.X u * invPhi φ u

private theorem constantCoeff_lagrangeCoord {σ : Type*} (φ : σ → MvPowerSeries σ ℝ) (u : σ) :
    MvPowerSeries.constantCoeff (lagrangeCoord φ u) = 0 := by simp [lagrangeCoord]

private theorem hasSubst_lagrangeCoord {σ : Type*} [Finite σ] (φ : σ → MvPowerSeries σ ℝ) :
    MvPowerSeries.HasSubst (lagrangeCoord φ) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero (constantCoeff_lagrangeCoord φ)

private theorem lagrangeCoord_mul_phi {σ : Type*} {φ : σ → MvPowerSeries σ ℝ}
    (hφ : ∀ u : σ, MvPowerSeries.constantCoeff (φ u) ≠ 0) (u : σ) :
    lagrangeCoord φ u * φ u = MvPowerSeries.X u := by
  rw [lagrangeCoord, mul_assoc, invPhi_mul_cancel hφ, mul_one]

private theorem pderiv_lagrangeCoord {σ : Type*} [DecidableEq σ]
    (φ : σ → MvPowerSeries σ ℝ) (u v : σ) :
    MvPowerSeries.pderiv v (lagrangeCoord φ u) = invPhi φ u * (1 - formalGamma φ) u v := by
  rw [lagrangeCoord, invPhi_def, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    MvPowerSeries.pderiv_inv']
  by_cases huv : v = u
  · subst huv
    simp only [MvPowerSeries.pderiv_X_self, mul_one, Matrix.sub_apply, Matrix.one_apply_eq,
      formalGamma_apply, invPhi_def]; ring
  · have hne : u ≠ v := Ne.symm huv
    simp only [MvPowerSeries.pderiv_X_of_ne hne, mul_zero, add_zero, Matrix.sub_apply,
      Matrix.one_apply_ne hne, zero_sub, formalGamma_apply, invPhi_def]; ring

private theorem prod_phi_mul_det_pderiv_lagrangeCoord {σ : Type*} [Fintype σ] [DecidableEq σ]
    {φ : σ → MvPowerSeries σ ℝ} (hφ : ∀ u : σ, MvPowerSeries.constantCoeff (φ u) ≠ 0) :
    (∏ u : σ, φ u) *
        (Matrix.of fun u v : σ ↦ MvPowerSeries.pderiv v (lagrangeCoord φ u)).det =
      (1 - formalGamma φ).det := by
  have hmat : (Matrix.of fun u v : σ ↦ MvPowerSeries.pderiv v (lagrangeCoord φ u)) =
      Matrix.diagonal (invPhi φ) * (1 - formalGamma φ) := by
    ext u v; simp [pderiv_lagrangeCoord, Matrix.diagonal_mul]
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal, ← mul_assoc, ← Finset.prod_mul_distrib]
  simp [mul_invPhi_cancel hφ]

/-! ### Construction and uniqueness of `formalGoodLagrangeMV` and `formalGoodLagrange` -/

private noncomputable def formalGoodLagrangeMVApprox {σ : Type*}
    (φ : σ → MvPowerSeries σ ℝ) : ℕ → σ → MvPowerSeries σ ℝ
  | 0 => 0
  | k + 1 => fun u ↦ MvPowerSeries.X u * MvPowerSeries.subst (formalGoodLagrangeMVApprox φ k) (φ u)

private theorem constantCoeff_formalGoodLagrangeMVApprox {σ : Type*}
    (φ : σ → MvPowerSeries σ ℝ) :
    ∀ k u, MvPowerSeries.constantCoeff (formalGoodLagrangeMVApprox φ k u) = 0
  | 0, _ => rfl
  | k + 1, u => by simp [formalGoodLagrangeMVApprox]

private theorem truncTotal_succ_mul_subst_eq {σ τ : Type*} [Finite σ] [Finite τ]
    {P A B : σ → MvPowerSeries τ ℝ}
    (hP : ∀ u, MvPowerSeries.constantCoeff (P u) = 0)
    (hA : ∀ u, MvPowerSeries.constantCoeff (A u) = 0)
    (hB : ∀ u, MvPowerSeries.constantCoeff (B u) = 0)
    (φ : σ → MvPowerSeries σ ℝ) (k : ℕ)
    (hAB : ∀ v, (A v).truncTotal k = (B v).truncTotal k) (u : σ) :
    (P u * MvPowerSeries.subst A (φ u)).truncTotal (k + 1) =
      (P u * MvPowerSeries.subst B (φ u)).truncTotal (k + 1) := by
  classical
  ext d
  by_cases hd : d.degree < k + 1
  · rw [MvPowerSeries.coeff_truncTotal _ hd, MvPowerSeries.coeff_truncTotal _ hd,
      MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun pq hpq ↦ ?_
    rcases pq with ⟨p, q⟩
    rw [Finset.mem_antidiagonal] at hpq
    by_cases hp0 : p = 0
    · subst hp0; simp [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hP u]
    · have hp_pos : 0 < p.degree := by
        obtain ⟨w, hw⟩ := Finsupp.ne_iff.mp hp0
        have hw0 : p w ≠ 0 := by simpa using hw
        have hw_pos : 0 < p w := Nat.pos_of_ne_zero hw0
        have hle : p w ≤ p.degree :=
          Finset.single_le_sum (f := fun z ↦ p z) (fun _ _ ↦ Nat.zero_le _)
            (Finsupp.mem_support_iff.mpr hw0)
        omega
      have hq_lt : q.degree < k := by
        have hdeg : p.degree + q.degree = d.degree := by rw [← hpq, map_add]
        omega
      have hsub : ((φ u).subst A).truncTotal k = ((φ u).subst B).truncTotal k := by
        rw [MvPowerSeries.truncTotal_subst hA, MvPowerSeries.truncTotal_subst hB]; simp only [hAB]
      rw [← MvPowerSeries.coeff_truncTotal ((φ u).subst A) hq_lt, hsub,
        MvPowerSeries.coeff_truncTotal _ hq_lt]
  · rw [MvPowerSeries.coeff_truncTotal_eq_zero _ (not_lt.mp hd),
      MvPowerSeries.coeff_truncTotal_eq_zero _ (not_lt.mp hd)]

private theorem eq_of_mul_subst_fixed_point {σ τ : Type*} [Finite σ] [Finite τ]
    {P A B : σ → MvPowerSeries τ ℝ}
    (hP : ∀ u, MvPowerSeries.constantCoeff (P u) = 0)
    (hA0 : ∀ u, MvPowerSeries.constantCoeff (A u) = 0)
    (hB0 : ∀ u, MvPowerSeries.constantCoeff (B u) = 0)
    (φ : σ → MvPowerSeries σ ℝ)
    (hA : ∀ u, A u = P u * MvPowerSeries.subst A (φ u))
    (hB : ∀ u, B u = P u * MvPowerSeries.subst B (φ u)) : A = B := by
  have htr : ∀ k u, (A u).truncTotal k = (B u).truncTotal k := fun k ↦ by
    induction k with
    | zero => intro u; ext d; simp [MvPowerSeries.coeff_truncTotal_eq_zero _ (Nat.zero_le _)]
    | succ k ih => intro u; rw [hA u, hB u]; exact truncTotal_succ_mul_subst_eq hP hA0 hB0 φ k ih u
  funext u; ext d
  have hd : d.degree < d.degree + 1 := Nat.lt_succ_self _
  rw [← MvPowerSeries.coeff_truncTotal _ hd, htr (d.degree + 1) u,
    MvPowerSeries.coeff_truncTotal _ hd]

private theorem truncTotal_formalGoodLagrangeMVApprox_succ {σ : Type*} [Finite σ]
    (φ : σ → MvPowerSeries σ ℝ) :
    ∀ k u, (formalGoodLagrangeMVApprox φ (k + 1) u).truncTotal (k + 1) =
      (formalGoodLagrangeMVApprox φ k u).truncTotal (k + 1)
  | 0, u => by
    ext d
    by_cases hd : d.degree < 1
    · have hd0 : d = 0 := by
        ext v; by_contra hv
        have hv0 : d v ≠ 0 := by simpa using hv
        have hv_pos : 0 < d v := Nat.pos_of_ne_zero hv0
        have hle : d v ≤ d.degree :=
          Finset.single_le_sum (f := fun z ↦ d z) (fun _ _ ↦ Nat.zero_le _)
            (Finsupp.mem_support_iff.mpr hv0)
        omega
      subst hd0
      rw [MvPowerSeries.coeff_truncTotal _ hd, MvPowerSeries.coeff_truncTotal _ hd]
      simp [MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
        constantCoeff_formalGoodLagrangeMVApprox]
    · rw [MvPowerSeries.coeff_truncTotal_eq_zero _ (not_lt.mp hd),
        MvPowerSeries.coeff_truncTotal_eq_zero _ (not_lt.mp hd)]
  | k + 1, u => by
    simpa [formalGoodLagrangeMVApprox] using
      truncTotal_succ_mul_subst_eq (P := MvPowerSeries.X) (fun _ ↦ MvPowerSeries.constantCoeff_X _)
        (constantCoeff_formalGoodLagrangeMVApprox φ (k + 1))
        (constantCoeff_formalGoodLagrangeMVApprox φ k) φ (k + 1)
        (truncTotal_formalGoodLagrangeMVApprox_succ φ k) u

private theorem coeff_formalGoodLagrangeMVApprox_eq_of_lt {σ : Type*} [Finite σ]
    (φ : σ → MvPowerSeries σ ℝ) {d : σ →₀ ℕ} {k m : ℕ} (hd : d.degree < k) (hkm : k ≤ m) (u : σ) :
    MvPowerSeries.coeff d (formalGoodLagrangeMVApprox φ m u) =
      MvPowerSeries.coeff d (formalGoodLagrangeMVApprox φ k u) := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ m hkm ih =>
    have hd' : d.degree < m + 1 := lt_of_lt_of_le hd (Nat.le_succ_of_le hkm)
    rw [← MvPowerSeries.coeff_truncTotal _ hd', truncTotal_formalGoodLagrangeMVApprox_succ,
      MvPowerSeries.coeff_truncTotal _ hd', ih]

/-- The formal multivariate Good–Lagrange series
$G : \sigma \to \mathrm{MvPowerSeries}\,\sigma\,\mathbb{R}$, uniquely solving
$G_u = X_u \cdot \varphi_u(G)$ with zero constant coefficients. -/
noncomputable def formalGoodLagrangeMV {σ : Type*} (φ : σ → MvPowerSeries σ ℝ) (u : σ) :
    MvPowerSeries σ ℝ :=
  fun d ↦ MvPowerSeries.coeff d (formalGoodLagrangeMVApprox φ (d.degree + 1) u)

private theorem coeff_formalGoodLagrangeMV_eq_approx {σ : Type*} (φ : σ → MvPowerSeries σ ℝ)
    (u : σ) (d : σ →₀ ℕ) :
    MvPowerSeries.coeff d (formalGoodLagrangeMV φ u) =
      MvPowerSeries.coeff d (formalGoodLagrangeMVApprox φ (d.degree + 1) u) := by
  rw [MvPowerSeries.coeff_apply]; rfl

private theorem truncTotal_formalGoodLagrangeMV_eq_approx {σ : Type*} [Finite σ]
    (φ : σ → MvPowerSeries σ ℝ) (k : ℕ) (u : σ) :
    (formalGoodLagrangeMV φ u).truncTotal k =
      (formalGoodLagrangeMVApprox φ k u).truncTotal k := by
  ext d
  by_cases hd : d.degree < k
  · rw [MvPowerSeries.coeff_truncTotal _ hd, MvPowerSeries.coeff_truncTotal _ hd,
      coeff_formalGoodLagrangeMV_eq_approx]
    exact (coeff_formalGoodLagrangeMVApprox_eq_of_lt φ (Nat.lt_succ_self _) hd u).symm
  · rw [MvPowerSeries.coeff_truncTotal_eq_zero _ (not_lt.mp hd),
      MvPowerSeries.coeff_truncTotal_eq_zero _ (not_lt.mp hd)]

/-- Every component of `formalGoodLagrangeMV φ` has constant coefficient $0$. -/
@[simp, grind =]
theorem constantCoeff_formalGoodLagrangeMV {σ : Type*} (φ : σ → MvPowerSeries σ ℝ) (u : σ) :
    MvPowerSeries.constantCoeff (formalGoodLagrangeMV φ u) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_formalGoodLagrangeMV_eq_approx]
  simpa [MvPowerSeries.coeff_zero_eq_constantCoeff_apply] using
    constantCoeff_formalGoodLagrangeMVApprox φ 1 u

/-- `formalGoodLagrangeMV φ` satisfies `MvPowerSeries.HasSubst`. -/
theorem hasSubst_formalGoodLagrangeMV {σ : Type*} [Finite σ] (φ : σ → MvPowerSeries σ ℝ) :
    MvPowerSeries.HasSubst (formalGoodLagrangeMV φ) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero (constantCoeff_formalGoodLagrangeMV φ)

/-- The formal multivariate Good–Lagrange series satisfies $G_u = X_u \cdot \varphi_u(G)$. -/
theorem formalGoodLagrangeMV_eq {σ : Type*} [Finite σ] (φ : σ → MvPowerSeries σ ℝ) (u : σ) :
    formalGoodLagrangeMV φ u =
      MvPowerSeries.X u * MvPowerSeries.subst (formalGoodLagrangeMV φ) (φ u) := by
  ext d
  have hd : d.degree < d.degree + 1 := Nat.lt_succ_self _
  have hd2 : d.degree < d.degree + 2 := by omega
  have htr := truncTotal_succ_mul_subst_eq (P := MvPowerSeries.X)
    (fun _ ↦ MvPowerSeries.constantCoeff_X _) (constantCoeff_formalGoodLagrangeMV φ)
    (constantCoeff_formalGoodLagrangeMVApprox φ (d.degree + 1)) φ (d.degree + 1)
    (truncTotal_formalGoodLagrangeMV_eq_approx φ (d.degree + 1)) u
  have hcoeff := congrArg (fun q ↦ q.coeff d) htr
  rw [MvPowerSeries.coeff_truncTotal _ hd2, MvPowerSeries.coeff_truncTotal _ hd2] at hcoeff
  rw [coeff_formalGoodLagrangeMV_eq_approx, ← coeff_formalGoodLagrangeMVApprox_eq_of_lt φ hd
    (Nat.le_succ _) u]
  simpa [formalGoodLagrangeMVApprox] using hcoeff.symm

/-- Existence and uniqueness of the multivariate Good–Lagrange series solving
$G_u = X_u \cdot \varphi_u(G)$ with zero constant coefficients. -/
theorem existsUnique_formalGoodLagrangeMV {σ : Type*} [Finite σ]
    (φ : σ → MvPowerSeries σ ℝ) :
    ∃! G : σ → MvPowerSeries σ ℝ,
      (∀ u, MvPowerSeries.constantCoeff (G u) = 0) ∧
        ∀ u, G u = MvPowerSeries.X u * MvPowerSeries.subst G (φ u) := by
  refine ⟨formalGoodLagrangeMV φ, ⟨constantCoeff_formalGoodLagrangeMV φ,
    formalGoodLagrangeMV_eq φ⟩, ?_⟩
  rintro G' ⟨hG'0, hG'⟩
  exact eq_of_mul_subst_fixed_point (fun _ ↦ MvPowerSeries.constantCoeff_X _) hG'0
    (constantCoeff_formalGoodLagrangeMV φ) φ hG' (formalGoodLagrangeMV_eq φ)

private theorem subst_lagrangeCoord_formalGoodLagrangeMV {σ : Type*} [Finite σ]
    {φ : σ → MvPowerSeries σ ℝ} (hφ : ∀ u : σ, MvPowerSeries.constantCoeff (φ u) ≠ 0) :
    (fun u ↦ MvPowerSeries.subst (lagrangeCoord φ) (formalGoodLagrangeMV φ u)) =
      MvPowerSeries.X := by
  have hG := hasSubst_formalGoodLagrangeMV φ
  have hW := hasSubst_lagrangeCoord φ
  let H : σ → MvPowerSeries σ ℝ :=
    fun u ↦ MvPowerSeries.subst (lagrangeCoord φ) (formalGoodLagrangeMV φ u)
  have hH0 : ∀ u, MvPowerSeries.constantCoeff (H u) = 0 := fun u ↦
    MvPowerSeries.constantCoeff_subst_eq_zero hW (constantCoeff_lagrangeCoord φ)
      (constantCoeff_formalGoodLagrangeMV φ u)
  have hH_eq : ∀ u, H u = lagrangeCoord φ u * MvPowerSeries.subst H (φ u) := fun u ↦ by
    change MvPowerSeries.subst (lagrangeCoord φ) (formalGoodLagrangeMV φ u) = _
    rw [formalGoodLagrangeMV_eq φ u, MvPowerSeries.subst_mul hW, MvPowerSeries.subst_X hW,
      MvPowerSeries.subst_comp_subst_apply hG hW]
  have hX_eq : ∀ u, (MvPowerSeries.X u : MvPowerSeries σ ℝ) =
      lagrangeCoord φ u * MvPowerSeries.subst MvPowerSeries.X (φ u) := fun u ↦ by
    rw [MvPowerSeries.subst_self, id_eq, lagrangeCoord_mul_phi hφ]
  exact eq_of_mul_subst_fixed_point (constantCoeff_lagrangeCoord φ) hH0
    (fun _ ↦ MvPowerSeries.constantCoeff_X _) φ hH_eq hX_eq

private theorem subst_lagrangeCoord_subst_formalGoodLagrangeMV {σ : Type*} [Finite σ]
    {φ : σ → MvPowerSeries σ ℝ}
    (hφ : ∀ u : σ, MvPowerSeries.constantCoeff (φ u) ≠ 0) (f : MvPowerSeries σ ℝ) :
    MvPowerSeries.subst (lagrangeCoord φ)
      (MvPowerSeries.subst (formalGoodLagrangeMV φ) f) = f := by
  rw [MvPowerSeries.subst_comp_subst_apply (hasSubst_formalGoodLagrangeMV φ)
    (hasSubst_lagrangeCoord φ), subst_lagrangeCoord_formalGoodLagrangeMV hφ,
    MvPowerSeries.subst_self, id_eq]

/-- Diagonal univariate specialization $X_u \mapsto X \in \mathbb{R}\llbracket X \rrbracket$. -/
noncomputable def diagSubstFamily (σ : Type*) : σ → PowerSeries ℝ := fun _ ↦ PowerSeries.X

/-- Explicit unfolding lemma for `diagSubstFamily`. -/
theorem diagSubstFamily_def (σ : Type*) : diagSubstFamily σ = fun _ ↦ PowerSeries.X := by rfl

/-- `diagSubstFamily σ` satisfies `MvPowerSeries.HasSubst` for finite $\sigma$. -/
theorem hasSubst_diagSubstFamily {σ : Type*} [Finite σ] :
    MvPowerSeries.HasSubst (diagSubstFamily σ) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ PowerSeries.constantCoeff_X

private lemma finsupp_degree_eq_univ_sum {σ : Type*} [Fintype σ] (d : σ →₀ ℕ) :
    d.degree = ∑ u : σ, d u := by
  change ∑ u ∈ d.support, d u = ∑ u : σ, d u
  exact Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ Finsupp.notMem_support_iff.mp hu

/-- Coefficient extraction along the diagonal specialization $X_u \mapsto X$: the coefficient of
$X^n$ in $P(X, \ldots, X)$ sums `coeff d P` over all multi-indices of total degree $n$. -/
theorem coeff_subst_diagSubstFamily {σ : Type*} [Fintype σ] [DecidableEq σ]
    (P : MvPowerSeries σ ℝ) (n : ℕ) :
    PowerSeries.coeff n (MvPowerSeries.subst (diagSubstFamily σ) P) =
      ∑ x ∈ sigmaMultiIndices σ n,
        MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm x) P := by
  rw [PowerSeries.coeff, MvPowerSeries.coeff_subst hasSubst_diagSubstFamily]
  have hprod : ∀ d : σ →₀ ℕ,
      (d.prod fun _ e ↦ (PowerSeries.X : PowerSeries ℝ) ^ e) = PowerSeries.X ^ d.degree := by
    intro d
    change (∏ u ∈ d.support, (PowerSeries.X : PowerSeries ℝ) ^ d u) =
      PowerSeries.X ^ (∑ u ∈ d.support, d u)
    induction d.support using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add, ih]
  have hterm : ∀ d : σ →₀ ℕ,
      MvPowerSeries.coeff (Finsupp.single () n)
        (d.prod fun s e ↦ diagSubstFamily σ s ^ e) = if d.degree = n then 1 else 0 := by
    intro d
    rw [diagSubstFamily_def, hprod d, PowerSeries.coeff_coeToMvPowerSeries, PowerSeries.coeff_X_pow]
    by_cases hdn : d.degree = n
    · subst hdn; simp
    · have hnd : n ≠ d.degree := Ne.symm hdn; simp [hdn, hnd]
  simp_rw [smul_eq_mul, hterm, mul_boole]
  let emb : (σ → ℕ) ↪ (σ →₀ ℕ) := Finsupp.equivFunOnFinite.symm.toEmbedding
  rw [finsum_eq_sum_of_support_subset _ (s := (sigmaMultiIndices σ n).map emb)]
  · rw [Finset.sum_map]; refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [mem_sigmaMultiIndices] at hx
    have hdeg : (emb x).degree = n := by rw [finsupp_degree_eq_univ_sum]; simpa [emb] using hx
    rw [ite_eq_left hdeg]; rfl
  · intro d hd; rw [Function.mem_support] at hd
    have hdeg : d.degree = n := by by_contra hne; simp [hne] at hd
    refine Finset.mem_map.mpr ⟨Finsupp.equivFunOnFinite d, ?_, by simp [emb]⟩
    rw [mem_sigmaMultiIndices, ← hdeg, finsupp_degree_eq_univ_sum]; rfl

/-- Univariate formal Good–Lagrange solution $G_u(X) \in \mathbb{R}\llbracket X \rrbracket$ to
$G_u(X) = X \cdot \varphi_u(G(X))$ with $G_u(0) = 0$. -/
noncomputable def formalGoodLagrange {σ : Type*}
    (φ : σ → MvPowerSeries σ ℝ) (u : σ) : PowerSeries ℝ :=
  MvPowerSeries.subst (diagSubstFamily σ) (formalGoodLagrangeMV φ u)

/-- Explicit unfolding lemma for `formalGoodLagrange`. -/
theorem formalGoodLagrange_def {σ : Type*}
    (φ : σ → MvPowerSeries σ ℝ) (u : σ) :
    formalGoodLagrange φ u =
      MvPowerSeries.subst (diagSubstFamily σ) (formalGoodLagrangeMV φ u) := by rfl

/-- Every component of `formalGoodLagrange φ` has zero constant coefficient. -/
@[simp, grind =]
theorem constantCoeff_formalGoodLagrange {σ : Type*} [Finite σ]
    (φ : σ → MvPowerSeries σ ℝ) (u : σ) :
    PowerSeries.constantCoeff (formalGoodLagrange φ u) = 0 :=
  MvPowerSeries.constantCoeff_subst_eq_zero hasSubst_diagSubstFamily
    (fun _ ↦ PowerSeries.constantCoeff_X) (constantCoeff_formalGoodLagrangeMV φ u)

/-- `formalGoodLagrange φ` satisfies `MvPowerSeries.HasSubst`. -/
theorem hasSubst_formalGoodLagrange {σ : Type*} [Finite σ] (φ : σ → MvPowerSeries σ ℝ) :
    MvPowerSeries.HasSubst (formalGoodLagrange φ) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero (constantCoeff_formalGoodLagrange φ)

/-- Substituting `formalGoodLagrange φ` into any multivariate series $F$ equals substituting the
diagonal specialization into $F(\mathrm{formalGoodLagrangeMV}\,\varphi)$. -/
theorem subst_formalGoodLagrange_eq_subst_diag {σ : Type*} [Finite σ]
    (φ : σ → MvPowerSeries σ ℝ) (F : MvPowerSeries σ ℝ) :
    MvPowerSeries.subst (formalGoodLagrange φ) F =
      MvPowerSeries.subst (diagSubstFamily σ)
        (MvPowerSeries.subst (formalGoodLagrangeMV φ) F) :=
  (MvPowerSeries.subst_comp_subst_apply (hasSubst_formalGoodLagrangeMV φ)
    hasSubst_diagSubstFamily F).symm

/-- `formalGoodLagrange φ` solves $G_u = X \cdot \varphi_u(G)$. -/
theorem formalGoodLagrange_eq {σ : Type*} [Finite σ] (φ : σ → MvPowerSeries σ ℝ) (u : σ) :
    formalGoodLagrange φ u =
      PowerSeries.X * MvPowerSeries.subst (formalGoodLagrange φ) (φ u) := by
  rw [formalGoodLagrange_def, formalGoodLagrangeMV_eq φ u,
    MvPowerSeries.subst_mul hasSubst_diagSubstFamily,
    MvPowerSeries.subst_X hasSubst_diagSubstFamily,
    subst_formalGoodLagrange_eq_subst_diag]
  congr 1

/-- Existence and uniqueness of the univariate formal Good–Lagrange series solving
$G_u(X) = X \cdot \varphi_u(G(X))$ with $G_u(0) = 0$. -/
theorem existsUnique_formalGoodLagrange {σ : Type*} [Finite σ]
    (φ : σ → MvPowerSeries σ ℝ) :
    ∃! G : σ → PowerSeries ℝ,
      (∀ u, PowerSeries.constantCoeff (G u) = 0) ∧
        ∀ u, G u = PowerSeries.X * MvPowerSeries.subst G (φ u) := by
  refine ⟨formalGoodLagrange φ, ⟨constantCoeff_formalGoodLagrange φ, formalGoodLagrange_eq φ⟩, ?_⟩
  rintro G' ⟨hG'0, hG'⟩
  exact eq_of_mul_subst_fixed_point (P := fun _ ↦ PowerSeries.X)
    (fun _ ↦ PowerSeries.constantCoeff_X) hG'0 (constantCoeff_formalGoodLagrange φ)
    φ hG' (formalGoodLagrange_eq φ)

/-! ### Jacobi's formal Laurent grid and cofactor divergence proof -/

private structure LaurentGrid (σ : Type*) where
  toFun : (σ → ℤ) → ℝ
  bdd_below' : ∃ B : ℤ, ∀ m : σ → ℤ, (∃ u : σ, m u < B) → toFun m = 0

private instance {σ : Type*} : CoeFun (LaurentGrid σ) (fun _ ↦ (σ → ℤ) → ℝ) :=
  ⟨LaurentGrid.toFun⟩

@[ext]
private theorem LaurentGrid.ext {σ : Type*} {F G : LaurentGrid σ} (h : ∀ m, F m = G m) :
    F = G := by cases F; cases G; simp only [mk.injEq]; exact funext h

private lemma laurentConv_finite {σ : Type*} [Finite σ] {F G : LaurentGrid σ} (m : σ → ℤ) :
    (fun m₁ : σ → ℤ ↦ F m₁ * G (m - m₁)).HasFiniteSupport := by
  obtain ⟨B₁, hB₁⟩ := F.bdd_below'
  obtain ⟨B₂, hB₂⟩ := G.bdd_below'
  let box : Set (σ → ℤ) := Set.pi Set.univ fun u ↦ Set.Icc B₁ (m u - B₂)
  refine (Set.Finite.pi fun _ ↦ Set.finite_Icc _ _).subset (s := box) fun m₁ hm₁ u _ ↦ ?_
  rw [Function.mem_support] at hm₁
  exact ⟨by by_contra hlt; exact hm₁ (by rw [hB₁ m₁ ⟨u, not_le.mp hlt⟩, zero_mul]),
    by by_contra hgt
       exact hm₁ (by rw [hB₂ (m - m₁) ⟨u, by simp only [Pi.sub_apply]; omega⟩, mul_zero])⟩

private noncomputable instance {σ : Type*} [Fintype σ] [DecidableEq σ] :
    CommRing (LaurentGrid σ) where
  zero := ⟨0, ⟨0, fun _ _ ↦ rfl⟩⟩
  one := ⟨fun m ↦ if m = 0 then 1 else 0, ⟨0, fun m ⟨u, hu⟩ ↦ by
    have hne : m ≠ 0 := fun hm ↦ by simp [hm] at hu
    simp [hne]⟩⟩
  add F G := ⟨fun m ↦ F m + G m, by
    obtain ⟨B₁, hB₁⟩ := F.bdd_below'; obtain ⟨B₂, hB₂⟩ := G.bdd_below'
    exact ⟨min B₁ B₂, fun m ⟨u, hu⟩ ↦ by
      rw [lt_min_iff] at hu; rw [hB₁ m ⟨u, hu.1⟩, hB₂ m ⟨u, hu.2⟩, add_zero]⟩⟩
  neg F := ⟨fun m ↦ -F m, by
    obtain ⟨B, hB⟩ := F.bdd_below'; exact ⟨B, fun m hm ↦ by simp [hB m hm]⟩⟩
  sub F G := ⟨fun m ↦ F m - G m, by
    obtain ⟨B₁, hB₁⟩ := F.bdd_below'; obtain ⟨B₂, hB₂⟩ := G.bdd_below'
    exact ⟨min B₁ B₂, fun m ⟨u, hu⟩ ↦ by
      rw [lt_min_iff] at hu; rw [hB₁ m ⟨u, hu.1⟩, hB₂ m ⟨u, hu.2⟩, sub_zero]⟩⟩
  mul F G := ⟨fun m ↦ ∑ᶠ m₁ : σ → ℤ, F m₁ * G (m - m₁), by
    obtain ⟨B₁, hB₁⟩ := F.bdd_below'; obtain ⟨B₂, hB₂⟩ := G.bdd_below'
    refine ⟨B₁ + B₂, fun m ⟨u, hu⟩ ↦ finsum_eq_zero_of_forall_eq_zero fun m₁ ↦ ?_⟩
    by_cases h1 : m₁ u < B₁
    · rw [hB₁ m₁ ⟨u, h1⟩, zero_mul]
    · rw [hB₂ (m - m₁) ⟨u, by simp only [Pi.sub_apply]; omega⟩, mul_zero]⟩
  nsmul n F := ⟨fun m ↦ n • F m, by
    obtain ⟨B, hB⟩ := F.bdd_below'; exact ⟨B, fun m hm ↦ by simp [hB m hm]⟩⟩
  zsmul n F := ⟨fun m ↦ n • F m, by
    obtain ⟨B, hB⟩ := F.bdd_below'; exact ⟨B, fun m hm ↦ by simp [hB m hm]⟩⟩
  add_assoc _ _ _ := LaurentGrid.ext fun _ ↦ add_assoc _ _ _
  zero_add _ := LaurentGrid.ext fun _ ↦ zero_add _
  add_zero _ := LaurentGrid.ext fun _ ↦ add_zero _
  nsmul_zero _ := LaurentGrid.ext fun _ ↦ zero_smul ℕ _
  nsmul_succ _ _ := LaurentGrid.ext fun _ ↦ succ_nsmul _ _
  zsmul_zero' _ := LaurentGrid.ext fun _ ↦ zero_smul ℤ _
  zsmul_succ' _ _ := LaurentGrid.ext fun _ ↦ SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := LaurentGrid.ext fun _ ↦ SubNegMonoid.zsmul_neg' _ _
  neg_add_cancel _ := LaurentGrid.ext fun _ ↦ neg_add_cancel _
  sub_eq_add_neg _ _ := LaurentGrid.ext fun _ ↦ sub_eq_add_neg _ _
  add_comm _ _ := LaurentGrid.ext fun _ ↦ add_comm _ _
  left_distrib F G H := LaurentGrid.ext fun m ↦ by
    change (∑ᶠ m₁, F m₁ * (G (m - m₁) + H (m - m₁))) =
      (∑ᶠ m₁, F m₁ * G (m - m₁)) + (∑ᶠ m₁, F m₁ * H (m - m₁))
    simp_rw [mul_add]; exact finsum_add_distrib (laurentConv_finite m) (laurentConv_finite m)
  right_distrib F G H := LaurentGrid.ext fun m ↦ by
    change (∑ᶠ m₁, (F m₁ + G m₁) * H (m - m₁)) =
      (∑ᶠ m₁, F m₁ * H (m - m₁)) + (∑ᶠ m₁, G m₁ * H (m - m₁))
    simp_rw [add_mul]; exact finsum_add_distrib (laurentConv_finite m) (laurentConv_finite m)
  zero_mul F := LaurentGrid.ext fun m ↦ by change (∑ᶠ m₁, (0 : ℝ) * F (m - m₁)) = 0; simp
  mul_zero F := LaurentGrid.ext fun m ↦ by change (∑ᶠ m₁, F m₁ * (0 : ℝ)) = 0; simp
  one_mul F := LaurentGrid.ext fun m ↦ by
    change (∑ᶠ m₁ : σ → ℤ, (if m₁ = 0 then (1 : ℝ) else 0) * F (m - m₁)) = F m
    rw [finsum_eq_single _ 0]; · simp
    · intro m₁ hm₁; simp [hm₁]
  mul_one F := LaurentGrid.ext fun m ↦ by
    change (∑ᶠ m₁ : σ → ℤ, F m₁ * (if m - m₁ = 0 then (1 : ℝ) else 0)) = F m
    rw [finsum_eq_single _ m]; · simp
    · intro m₁ hm₁; simp [sub_ne_zero.mpr (Ne.symm hm₁)]
  mul_comm F G := LaurentGrid.ext fun m ↦ by
    change (∑ᶠ m₁, F m₁ * G (m - m₁)) = ∑ᶠ m₂, G m₂ * F (m - m₂)
    rw [← finsum_comp_equiv (Equiv.subLeft m)]
    exact finsum_congr fun m₂ ↦ by simp [Equiv.subLeft_apply, mul_comm]
  mul_assoc F G H := LaurentGrid.ext fun m ↦ by
    change (∑ᶠ m₁₂, (∑ᶠ m₁, F m₁ * G (m₁₂ - m₁)) * H (m - m₁₂)) =
      ∑ᶠ m₁, F m₁ * (∑ᶠ m₂, G m₂ * H (m - m₁ - m₂))
    obtain ⟨B₁, hB₁⟩ := F.bdd_below'; obtain ⟨B₂, hB₂⟩ := G.bdd_below'
    obtain ⟨B₃, hB₃⟩ := H.bdd_below'
    let B := min 0 (min B₁ (min B₂ B₃))
    have hB0 : B ≤ 0 := min_le_left _ _
    let S : Finset (σ → ℤ) := Fintype.piFinset fun u ↦ Finset.Icc (2 * B) (m u - 2 * B)
    have hmemS : ∀ {a b c : σ → ℤ}, a + b + c = m →
        F a * G b * H c ≠ 0 → a ∈ S ∧ b ∈ S ∧ (a + b) ∈ S := by
      intro a b c habc hne
      have hBa : ∀ u, B ≤ a u := fun u ↦ le_trans (min_le_of_right_le (min_le_left _ _))
        (by by_contra hlt; exact hne (by rw [hB₁ a ⟨u, not_le.mp hlt⟩]; ring))
      have hBb : ∀ u, B ≤ b u := fun u ↦
        le_trans (min_le_of_right_le (min_le_of_right_le (min_le_left _ _)))
          (by by_contra hlt; exact hne (by rw [hB₂ b ⟨u, not_le.mp hlt⟩]; ring))
      have hBc : ∀ u, B ≤ c u := fun u ↦
        le_trans (min_le_of_right_le (min_le_of_right_le (min_le_right _ _)))
          (by by_contra hlt; exact hne (by rw [hB₃ c ⟨u, not_le.mp hlt⟩]; ring))
      have hsum : ∀ u, a u + b u + c u = m u := fun u ↦ congrFun habc u
      refine ⟨Fintype.mem_piFinset.mpr fun u ↦ Finset.mem_Icc.mpr ⟨?_, ?_⟩,
        Fintype.mem_piFinset.mpr fun u ↦ Finset.mem_Icc.mpr ⟨?_, ?_⟩,
        Fintype.mem_piFinset.mpr fun u ↦ Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
      · have := hBa u; omega
      · have := hBb u; have := hBc u; have := hsum u; omega
      · have := hBb u; omega
      · have := hBa u; have := hBc u; have := hsum u; omega
      · simp only [Pi.add_apply]; have := hBa u; have := hBb u; omega
      · simp only [Pi.add_apply]; have := hBc u; have := hsum u; omega
    have hL1 : (∑ᶠ m₁₂, (∑ᶠ m₁, F m₁ * G (m₁₂ - m₁)) * H (m - m₁₂)) =
        ∑ m₁₂ ∈ S, (∑ m₁ ∈ S, F m₁ * G (m₁₂ - m₁)) * H (m - m₁₂) := by
      rw [finsum_eq_sum_of_support_subset _ (s := S)]
      · refine Finset.sum_congr rfl fun m₁₂ _ ↦ ?_
        by_cases hH0 : H (m - m₁₂) = 0
        · simp [hH0]
        · congr 1; refine finsum_eq_sum_of_support_subset _ fun m₁ hm₁ ↦ ?_
          exact (hmemS (b := m₁₂ - m₁) (c := m - m₁₂) (by abel) (mul_ne_zero hm₁ hH0)).1
      · intro m₁₂ hm₁₂
        have hHne := right_ne_zero_of_mul hm₁₂
        obtain ⟨m₁, hm₁⟩ : ∃ m₁, F m₁ * G (m₁₂ - m₁) ≠ 0 := by
          by_contra! hall; exact left_ne_zero_of_mul hm₁₂ (by simp [hall])
        have hmem := (hmemS (a := m₁) (b := m₁₂ - m₁) (c := m - m₁₂) (by abel)
          (mul_ne_zero hm₁ hHne)).2.2
        have heq : m₁ + (m₁₂ - m₁) = m₁₂ := by abel
        rwa [heq] at hmem
    have hR1 : (∑ᶠ m₁, F m₁ * (∑ᶠ m₂, G m₂ * H (m - m₁ - m₂))) =
        ∑ m₁ ∈ S, F m₁ * (∑ m₂ ∈ S, G m₂ * H (m - m₁ - m₂)) := by
      rw [finsum_eq_sum_of_support_subset _ (s := S)]
      · refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
        by_cases hF0 : F m₁ = 0
        · simp [hF0]
        · congr 1; refine finsum_eq_sum_of_support_subset _ fun m₂ hm₂ ↦ ?_
          exact (hmemS (a := m₁) (b := m₂) (c := m - m₁ - m₂) (by abel)
            (by simpa [mul_assoc] using mul_ne_zero hF0 hm₂)).2.1
      · intro m₁ hm₁
        have hFne := left_ne_zero_of_mul hm₁
        obtain ⟨m₂, hm₂⟩ : ∃ m₂, G m₂ * H (m - m₁ - m₂) ≠ 0 := by
          by_contra! hall; exact right_ne_zero_of_mul hm₁ (by simp [hall])
        exact (hmemS (a := m₁) (b := m₂) (c := m - m₁ - m₂) (by abel)
          (by simpa [mul_assoc] using mul_ne_zero hFne hm₂)).1
    rw [hL1, hR1]; simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    have hL2 : (∑ m₁₂ ∈ S, F m₁ * G (m₁₂ - m₁) * H (m - m₁₂)) =
        ∑ᶠ m₁₂, F m₁ * G (m₁₂ - m₁) * H (m - m₁₂) := by
      symm; refine finsum_eq_sum_of_support_subset _ fun m₁₂ hm₁₂ ↦ ?_
      have hmem := (hmemS (a := m₁) (b := m₁₂ - m₁) (c := m - m₁₂) (by abel) hm₁₂).2.2
      have heq : m₁ + (m₁₂ - m₁) = m₁₂ := by abel
      rwa [heq] at hmem
    have hR2 : (∑ m₂ ∈ S, F m₁ * (G m₂ * H (m - m₁ - m₂))) =
        ∑ᶠ m₂, F m₁ * (G m₂ * H (m - m₁ - m₂)) := by
      symm; refine finsum_eq_sum_of_support_subset _ fun m₂ hm₂ ↦ ?_
      exact (hmemS (a := m₁) (b := m₂) (c := m - m₁ - m₂) (by abel)
        (by simpa [mul_assoc] using hm₂)).2.1
    rw [hL2, hR2, ← finsum_comp_equiv (Equiv.addLeft m₁)]
    refine finsum_congr fun m₂ ↦ ?_
    have hsub : m - (m₁ + m₂) = m - m₁ - m₂ := by abel
    have hadd : (m₁ + m₂) - m₁ = m₂ := by abel
    change F m₁ * G ((m₁ + m₂) - m₁) * H (m - (m₁ + m₂)) = _
    rw [hadd, hsub, mul_assoc]

@[simp]
private lemma LaurentGrid.zero_apply {σ : Type*} [Fintype σ] [DecidableEq σ] (m : σ → ℤ) :
    (0 : LaurentGrid σ) m = 0 := rfl

@[simp]
private lemma LaurentGrid.one_apply {σ : Type*} [Fintype σ] [DecidableEq σ] (m : σ → ℤ) :
    (1 : LaurentGrid σ) m = if m = 0 then 1 else 0 := rfl

@[simp]
private lemma LaurentGrid.add_apply {σ : Type*} [Fintype σ] [DecidableEq σ]
    (F G : LaurentGrid σ) (m : σ → ℤ) : (F + G) m = F m + G m := rfl

@[simp]
private lemma LaurentGrid.sub_apply {σ : Type*} [Fintype σ] [DecidableEq σ]
    (F G : LaurentGrid σ) (m : σ → ℤ) : (F - G) m = F m - G m := rfl

@[simp]
private lemma LaurentGrid.neg_apply {σ : Type*} [Fintype σ] [DecidableEq σ]
    (F : LaurentGrid σ) (m : σ → ℤ) : (-F) m = -F m := rfl

@[simp]
private lemma LaurentGrid.zsmul_apply {σ : Type*} [Fintype σ] [DecidableEq σ]
    (k : ℤ) (F : LaurentGrid σ) (m : σ → ℤ) : (k • F) m = k • F m := rfl

private lemma LaurentGrid.sum_apply {ι σ : Type*} [Fintype σ] [DecidableEq σ]
    (s : Finset ι) (f : ι → LaurentGrid σ) (m : σ → ℤ) :
    (∑ i ∈ s, f i) m = ∑ i ∈ s, f i m := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert _ _ ha ih => simp [Finset.sum_insert ha, ih]

private def lsmul {σ : Type*} (c : ℝ) (F : LaurentGrid σ) : LaurentGrid σ :=
  ⟨fun m ↦ c * F m, by obtain ⟨B, hB⟩ := F.bdd_below'; exact ⟨B, fun m hm ↦ by simp [hB m hm]⟩⟩

@[simp]
private lemma lsmul_apply {σ : Type*} (c : ℝ) (F : LaurentGrid σ) (m : σ → ℤ) :
    lsmul c F m = c * F m := rfl

private lemma lsmul_zero_left {σ : Type*} [Fintype σ] [DecidableEq σ] (F : LaurentGrid σ) :
    lsmul 0 F = 0 := LaurentGrid.ext fun _ ↦ zero_mul _

private lemma lsmul_mul_left {σ : Type*} [Fintype σ] [DecidableEq σ]
    (c : ℝ) (F G : LaurentGrid σ) : lsmul c F * G = lsmul c (F * G) := by
  ext m
  change (∑ᶠ m₁, (c * F m₁) * G (m - m₁)) = c * ∑ᶠ m₁, F m₁ * G (m - m₁)
  simp_rw [mul_assoc]
  exact ((AddMonoidHom.mulLeft c).map_finsum (laurentConv_finite m)).symm

private lemma mul_lsmul_right {σ : Type*} [Fintype σ] [DecidableEq σ]
    (c : ℝ) (F G : LaurentGrid σ) : F * lsmul c G = lsmul c (F * G) := by
  rw [mul_comm, lsmul_mul_left, mul_comm]

private def laurentMonomial {σ : Type*} [Fintype σ] (e : σ → ℤ) :
    LaurentGrid σ :=
  ⟨fun m ↦ if m = e then 1 else 0, ⟨-∑ u : σ, |e u|, fun m ⟨u, hu⟩ ↦ by
    have hle := Finset.single_le_sum (f := fun v ↦ |e v|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ u)
    have heu : -|e u| ≤ e u := neg_abs_le (e u)
    have hne : m ≠ e := fun hme ↦ by subst hme; omega
    simp [hne]⟩⟩

private lemma laurentMonomial_zero {σ : Type*} [Fintype σ] [DecidableEq σ] :
    laurentMonomial (0 : σ → ℤ) = 1 := rfl

private lemma laurentMonomial_mul_apply {σ : Type*} [Fintype σ] [DecidableEq σ]
    (e : σ → ℤ) (F : LaurentGrid σ) (m : σ → ℤ) :
    (laurentMonomial e * F) m = F (m - e) := by
  change (∑ᶠ m₁ : σ → ℤ, (if m₁ = e then (1 : ℝ) else 0) * F (m - m₁)) = F (m - e)
  rw [finsum_eq_single _ e]; · simp
  · intro m₁ hm₁; simp [hm₁]

private lemma laurentMonomial_add {σ : Type*} [Fintype σ] [DecidableEq σ] (e₁ e₂ : σ → ℤ) :
    laurentMonomial (e₁ + e₂) = laurentMonomial e₁ * laurentMonomial e₂ := by
  ext m; rw [laurentMonomial_mul_apply]
  change (if m = e₁ + e₂ then (1 : ℝ) else 0) = if m - e₁ = e₂ then 1 else 0
  have heq : (m = e₁ + e₂) ↔ (m - e₁ = e₂) :=
    ⟨fun h ↦ by rw [h]; abel, fun h ↦ by rw [← h]; abel⟩
  simp [heq]

private lemma laurentMonomial_finset_sum {ι σ : Type*} [Fintype σ] [DecidableEq σ]
    (s : Finset ι) (f : ι → σ → ℤ) :
    laurentMonomial (∑ i ∈ s, f i) = ∏ i ∈ s, laurentMonomial (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [laurentMonomial_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, laurentMonomial_add, ih]

private noncomputable def embedMvPowerSeries {σ : Type*} [Fintype σ] [DecidableEq σ] :
    MvPowerSeries σ ℝ →+* LaurentGrid σ where
  toFun P := ⟨fun m ↦ if ∀ u, 0 ≤ m u then
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun u ↦ (m u).toNat) P else 0,
    ⟨0, fun m ⟨u, hu⟩ ↦ by
      have hnot : ¬ ∀ v, 0 ≤ m v := fun hall ↦ not_le.mpr hu (hall u)
      simp [hnot]⟩⟩
  map_zero' := LaurentGrid.ext fun m ↦ by
    change (if ∀ u, 0 ≤ m u then
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun u ↦ (m u).toNat)
        (0 : MvPowerSeries σ ℝ) else 0) = 0
    split_ifs <;> simp
  map_one' := LaurentGrid.ext fun m ↦ by
    change (if ∀ u, 0 ≤ m u then
        MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun u ↦ (m u).toNat)
          (1 : MvPowerSeries σ ℝ) else 0) = if m = 0 then 1 else 0
    by_cases hm0 : m = 0
    · subst hm0
      have hz : (Finsupp.equivFunOnFinite.symm fun _ : σ ↦ (0 : ℕ)) = 0 := by ext; simp
      simp [hz]
    · split_ifs with hnn
      · rw [MvPowerSeries.coeff_one, ite_eq_right_iff]; intro hd0; exfalso; apply hm0
        funext u
        have hdu : (m u).toNat = 0 := by
          have := congrFun (congrArg Finsupp.equivFunOnFinite hd0) u; simpa using this
        have hmu : 0 ≤ m u := hnn u
        exact show m u = 0 by omega
      · rfl
  map_add' P Q := LaurentGrid.ext fun m ↦ by
    change (if ∀ u, 0 ≤ m u then _ else 0) =
      (if ∀ u, 0 ≤ m u then _ else 0) + (if ∀ u, 0 ≤ m u then _ else 0)
    split_ifs <;> simp
  map_mul' P Q := LaurentGrid.ext fun m ↦ by
    change (if ∀ u, 0 ≤ m u then
        MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun u ↦ (m u).toNat) (P * Q) else 0) =
      ∑ᶠ m₁ : σ → ℤ,
        (if ∀ u, 0 ≤ m₁ u then
          MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun u ↦ (m₁ u).toNat) P else 0) *
        (if ∀ u, 0 ≤ (m - m₁) u then
          MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun u ↦ ((m - m₁) u).toNat) Q else 0)
    by_cases hm : ∀ u, 0 ≤ m u
    · rw [ite_eq_left hm, MvPowerSeries.coeff_mul]
      let d : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun u ↦ (m u).toNat
      have hd : ∀ u, (d u : ℤ) = m u := fun u ↦ by
        have hdu : d u = (m u).toNat := by simp [d]
        rw [hdu, Int.toNat_of_nonneg (hm u)]
      let emb : (σ →₀ ℕ) × (σ →₀ ℕ) → (σ → ℤ) := fun pq u ↦ (pq.1 u : ℤ)
      rw [finsum_eq_sum_of_support_subset _ (s := (Finset.antidiagonal d).image emb)]
      · rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun pq hpq ↦ ?_
          rw [Finset.mem_antidiagonal] at hpq
          have h1 : ∀ u, 0 ≤ emb pq u := fun u ↦ Nat.cast_nonneg _
          have h2 : ∀ u, 0 ≤ (m - emb pq) u := fun u ↦ by
            have hdu := hd u
            have hpqu : pq.1 u + pq.2 u = d u := congrArg (fun f : σ →₀ ℕ ↦ f u) hpq
            simp only [Pi.sub_apply, emb]; omega
          rw [ite_eq_left h1, ite_eq_left h2]
          have he1 : (Finsupp.equivFunOnFinite.symm fun u ↦ (emb pq u).toNat) = pq.1 := by
            ext u; simp [emb]
          have he2 : (Finsupp.equivFunOnFinite.symm fun u ↦ ((m - emb pq) u).toNat) = pq.2 := by
            ext u; have hdu := hd u
            have hpqu : pq.1 u + pq.2 u = d u := congrArg (fun f : σ →₀ ℕ ↦ f u) hpq
            have hval : (m - emb pq) u = (pq.2 u : ℤ) := by simp only [Pi.sub_apply, emb]; omega
            change ((m - emb pq) u).toNat = pq.2 u; rw [hval, Int.toNat_natCast]
          rw [he1, he2]
        · intro pq₁ hpq₁ pq₂ hpq₂ heq
          rw [Finset.mem_coe, Finset.mem_antidiagonal] at hpq₁ hpq₂
          have hfst : pq₁.1 = pq₂.1 := by ext u; exact Int.ofNat.inj (congrFun heq u)
          ext1; · exact hfst
          · have : pq₁.1 + pq₁.2 = pq₂.1 + pq₂.2 := hpq₁.trans hpq₂.symm
            rw [hfst] at this; exact add_left_cancel this
      · intro m₁ hm₁; rw [Function.mem_support] at hm₁
        have h1 : ∀ u, 0 ≤ m₁ u := by
          by_contra h; rw [ite_eq_right h, zero_mul] at hm₁; exact hm₁ rfl
        have h2 : ∀ u, 0 ≤ (m - m₁) u := by
          by_contra h; rw [ite_eq_right h, mul_zero] at hm₁; exact hm₁ rfl
        let p : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun u ↦ (m₁ u).toNat
        let q : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun u ↦ ((m - m₁) u).toNat
        refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_antidiagonal.mpr ?_, ?_⟩
        · ext u
          have hp : (p u : ℤ) = m₁ u := by
            have hpu : p u = (m₁ u).toNat := by simp [p]
            rw [hpu, Int.toNat_of_nonneg (h1 u)]
          have hq : (q u : ℤ) = m u - m₁ u := by
            have hqu : q u = ((m - m₁) u).toNat := by simp [q]
            rw [hqu, Int.toNat_of_nonneg (h2 u), Pi.sub_apply]
          have hdu := hd u; simp only [Finsupp.add_apply]; omega
        · funext u; have hpu : p u = (m₁ u).toNat := by simp [p]
          simp [emb, hpu, Int.toNat_of_nonneg (h1 u)]
    · rw [ite_eq_right hm]; symm; refine finsum_eq_zero_of_forall_eq_zero fun m₁ ↦ ?_
      obtain ⟨u, hu⟩ := not_forall.mp hm
      by_cases h1 : ∀ v, 0 ≤ m₁ v
      · have h2 : ¬ ∀ v, 0 ≤ (m - m₁) v := fun hall ↦ by
          have := h1 u; have := hall u; simp only [Pi.sub_apply] at this; omega
        rw [ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]

private lemma embedMvPowerSeries_X {σ : Type*} [Fintype σ] [DecidableEq σ] (u : σ) :
    embedMvPowerSeries (MvPowerSeries.X u : MvPowerSeries σ ℝ) =
      laurentMonomial (Pi.single u (1 : ℤ)) := by
  ext m
  change (if ∀ v, 0 ≤ m v then
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun v ↦ (m v).toNat)
        (MvPowerSeries.X u : MvPowerSeries σ ℝ) else 0) =
    if m = Pi.single u (1 : ℤ) then 1 else 0
  by_cases hm : m = Pi.single u (1 : ℤ)
  · subst hm
    have hnn : ∀ v, 0 ≤ (Pi.single u (1 : ℤ) : σ → ℤ) v := fun v ↦ by
      by_cases hvu : v = u
      · subst hvu; simp
      · rw [Pi.single_eq_of_ne hvu]
    have hsingle :
        (Finsupp.equivFunOnFinite.symm fun v ↦ ((Pi.single u (1 : ℤ) : σ → ℤ) v).toNat) =
        Finsupp.single u 1 := by
      ext v; by_cases hvu : v = u
      · subst hvu; simp
      · simp [Pi.single_eq_of_ne hvu, Finsupp.single_eq_of_ne hvu]
    rw [ite_eq_left hnn, ite_eq_left rfl, hsingle, MvPowerSeries.coeff_index_single_self_X]
  · rw [ite_eq_right hm]; split_ifs with hnn
    · rw [MvPowerSeries.coeff_X, ite_eq_right]; intro hd; apply hm; funext v
      have hdv : (m v).toNat = Finsupp.single u 1 v := by
        have := congrFun (congrArg Finsupp.equivFunOnFinite hd) v; simpa using this
      have hv := hnn v
      by_cases hvu : v = u
      · subst hvu; simp at hdv ⊢; omega
      · simp [Pi.single_eq_of_ne hvu, Finsupp.single_eq_of_ne hvu] at hdv ⊢; omega
    · rfl

private lemma coeff_eq_laurentMonomial_mul_embed {σ : Type*} [Fintype σ] [DecidableEq σ]
    (x : σ →₀ ℕ) (P : MvPowerSeries σ ℝ) :
    MvPowerSeries.coeff x P =
      (laurentMonomial (fun u ↦ -(x u : ℤ) - 1) * embedMvPowerSeries P) (fun _ ↦ -1) := by
  rw [laurentMonomial_mul_apply]
  change MvPowerSeries.coeff x P =
    if ∀ u, 0 ≤ ((fun _ : σ ↦ (-1 : ℤ)) - fun u ↦ -(x u : ℤ) - 1) u then
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun u ↦
        (((fun _ : σ ↦ (-1 : ℤ)) - fun u ↦ -(x u : ℤ) - 1) u).toNat) P else 0
  have hsub : ((fun _ : σ ↦ (-1 : ℤ)) - fun u ↦ -(x u : ℤ) - 1) = fun u ↦ (x u : ℤ) := by
    funext u; simp only [Pi.sub_apply]; omega
  rw [hsub, ite_eq_left (fun u ↦ Nat.cast_nonneg _)]
  have hx : (Finsupp.equivFunOnFinite.symm fun u ↦ ((x u : ℤ)).toNat) = x := by ext u; simp
  rw [hx]

private def laurentPDeriv {σ : Type*} [DecidableEq σ] (v : σ) (F : LaurentGrid σ) :
    LaurentGrid σ :=
  ⟨fun m ↦ ((m v + 1 : ℤ) : ℝ) * F (Function.update m v (m v + 1)), by
    obtain ⟨B, hB⟩ := F.bdd_below'
    refine ⟨B - 1, fun m ⟨u, hu⟩ ↦ ?_⟩
    have hlt : Function.update m v (m v + 1) u < B := by
      by_cases huv : u = v
      · subst huv; simp; omega
      · simp [huv]; omega
    rw [hB _ ⟨u, hlt⟩, mul_zero]⟩

@[simp]
private lemma laurentPDeriv_apply {σ : Type*} [DecidableEq σ] (v : σ) (F : LaurentGrid σ)
    (m : σ → ℤ) : laurentPDeriv v F m = ((m v + 1 : ℤ) : ℝ) * F (Function.update m v (m v + 1)) :=
  rfl

private lemma laurentPDeriv_apply_neg_one {σ : Type*} [DecidableEq σ]
    (v : σ) (F : LaurentGrid σ) : laurentPDeriv v F (fun _ ↦ -1) = 0 := by
  simp [laurentPDeriv_apply]

private lemma laurentPDeriv_one {σ : Type*} [Fintype σ] [DecidableEq σ] (v : σ) :
    laurentPDeriv v (1 : LaurentGrid σ) = 0 := by
  ext m; simp only [laurentPDeriv_apply, LaurentGrid.one_apply, LaurentGrid.zero_apply]
  split_ifs with h
  · have hv : Function.update m v (m v + 1) v = 0 := congrFun h v
    simp only [Function.update_self] at hv; simp [hv]
  · simp

private lemma laurentPDeriv_mul {σ : Type*} [Fintype σ] [DecidableEq σ]
    (v : σ) (F G : LaurentGrid σ) :
    laurentPDeriv v (F * G) = laurentPDeriv v F * G + F * laurentPDeriv v G := by
  ext m
  let m' : σ → ℤ := Function.update m v (m v + 1)
  change ((m v + 1 : ℤ) : ℝ) * (∑ᶠ m₁ : σ → ℤ, F m₁ * G (m' - m₁)) =
    (∑ᶠ n₁ : σ → ℤ, (((n₁ v + 1 : ℤ) : ℝ) * F (Function.update n₁ v (n₁ v + 1))) * G (m - n₁)) +
    (∑ᶠ m₁ : σ → ℤ, F m₁ * ((((m - m₁) v + 1 : ℤ) : ℝ) *
      G (Function.update (m - m₁) v ((m - m₁) v + 1))))
  let sh : (σ → ℤ) ≃ (σ → ℤ) :=
    { toFun := fun m₁ ↦ Function.update m₁ v (m₁ v - 1)
      invFun := fun n₁ ↦ Function.update n₁ v (n₁ v + 1)
      left_inv := fun m₁ ↦ by ext u; by_cases huv : u = v <;> simp [huv]
      right_inv := fun n₁ ↦ by ext u; by_cases huv : u = v <;> simp [huv] }
  have h1 : (∑ᶠ n₁ : σ → ℤ, (((n₁ v + 1 : ℤ) : ℝ) *
      F (Function.update n₁ v (n₁ v + 1))) * G (m - n₁)) =
      ∑ᶠ m₁ : σ → ℤ, (m₁ v : ℝ) * (F m₁ * G (m' - m₁)) := by
    rw [← finsum_comp_equiv sh]; refine finsum_congr fun m₁ ↦ ?_
    have hupd1 : Function.update (sh m₁) v (sh m₁ v + 1) = m₁ := by
      ext u; by_cases huv : u = v <;> simp [sh, huv]
    have hupd2 : m - sh m₁ = m' - m₁ := by
      funext u; by_cases huv : u = v
      · subst huv; simp [sh, m']; omega
      · simp [sh, m', huv]
    have hv1 : (sh m₁ v + 1 : ℤ) = m₁ v := by simp [sh]
    rw [hupd1, hupd2, hv1, mul_assoc]
  have h2 : (∑ᶠ m₁ : σ → ℤ, F m₁ * ((((m - m₁) v + 1 : ℤ) : ℝ) *
      G (Function.update (m - m₁) v ((m - m₁) v + 1)))) =
      ∑ᶠ m₁ : σ → ℤ, ((m v - m₁ v + 1 : ℤ) : ℝ) * (F m₁ * G (m' - m₁)) := by
    refine finsum_congr fun m₁ ↦ ?_
    have hupd : Function.update (m - m₁) v ((m - m₁) v + 1) = m' - m₁ := by
      funext u; by_cases huv : u = v
      · subst huv; simp [m']; omega
      · simp [m', huv]
    rw [hupd]; simp only [Pi.sub_apply]; ring
  rw [h1, h2]
  have hfin1 : (fun m₁ : σ → ℤ ↦ (m₁ v : ℝ) * (F m₁ * G (m' - m₁))).HasFiniteSupport :=
    (laurentConv_finite (F := F) (G := G) m').subset fun m₁ hm₁ ↦ right_ne_zero_of_mul hm₁
  have hfin2 : (fun m₁ : σ → ℤ ↦ ((m v - m₁ v + 1 : ℤ) : ℝ) *
      (F m₁ * G (m' - m₁))).HasFiniteSupport :=
    (laurentConv_finite (F := F) (G := G) m').subset fun m₁ hm₁ ↦ right_ne_zero_of_mul hm₁
  rw [← finsum_add_distrib hfin1 hfin2]
  have hmul_sum : ((m v + 1 : ℤ) : ℝ) * (∑ᶠ m₁ : σ → ℤ, F m₁ * G (m' - m₁)) =
      ∑ᶠ m₁ : σ → ℤ, ((m v + 1 : ℤ) : ℝ) * (F m₁ * G (m' - m₁)) :=
    (AddMonoidHom.mulLeft ((m v + 1 : ℤ) : ℝ)).map_finsum (laurentConv_finite (F := F) (G := G) m')
  rw [hmul_sum]
  exact finsum_congr fun m₁ ↦ by push_cast; ring

private lemma laurentPDeriv_finset_prod {ι σ : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq ι]
    (v : σ) (s : Finset ι) (f : ι → LaurentGrid σ) :
    laurentPDeriv v (∏ i ∈ s, f i) =
      ∑ i ∈ s, laurentPDeriv v (f i) * ∏ j ∈ s.erase i, f j := by
  induction s using Finset.induction_on with
  | empty => simp [laurentPDeriv_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, laurentPDeriv_mul, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hai : i ≠ a := fun h ↦ ha (h ▸ hi)
    have hnotmem : a ∉ s.erase i := fun h ↦ ha (Finset.mem_of_mem_erase h)
    rw [Finset.erase_insert_of_ne hai.symm, Finset.prod_insert hnotmem]; ring

private lemma laurentPDeriv_comm {σ : Type*} [DecidableEq σ]
    (a b : σ) (F : LaurentGrid σ) :
    laurentPDeriv a (laurentPDeriv b F) = laurentPDeriv b (laurentPDeriv a F) := by
  ext m; by_cases hab : a = b
  · subst hab; rfl
  · simp only [laurentPDeriv_apply, Function.update_of_ne (Ne.symm hab), Function.update_of_ne hab]
    rw [Function.update_comm hab]; ring

private lemma embedMvPowerSeries_pderiv {σ : Type*} [Fintype σ] [DecidableEq σ]
    (v : σ) (P : MvPowerSeries σ ℝ) :
    embedMvPowerSeries (MvPowerSeries.pderiv v P) = laurentPDeriv v (embedMvPowerSeries P) := by
  ext m
  change (if ∀ u, 0 ≤ m u then
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun u ↦ (m u).toNat)
        (MvPowerSeries.pderiv v P) else 0) =
    ((m v + 1 : ℤ) : ℝ) *
      (if ∀ u, 0 ≤ Function.update m v (m v + 1) u then
        MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun u ↦
          (Function.update m v (m v + 1) u).toNat) P else 0)
  by_cases hm : ∀ u, 0 ≤ m u
  · have hm' : ∀ u, 0 ≤ Function.update m v (m v + 1) u := fun u ↦ by
      by_cases huv : u = v
      · subst huv; have := hm u; simp; omega
      · simp [huv, hm u]
    rw [ite_eq_left hm, ite_eq_left hm', MvPowerSeries.coeff_pderiv]
    have hshift : (Finsupp.equivFunOnFinite.symm fun u ↦
        (Function.update m v (m v + 1) u).toNat) =
        (Finsupp.equivFunOnFinite.symm fun u ↦ (m u).toNat) + Finsupp.single v 1 := by
      ext u; by_cases huv : u = v
      · subst huv; have := hm u
        change (Function.update m u (m u + 1) u).toNat = (m u).toNat + (Finsupp.single u 1) u
        simp only [Function.update_self, Finsupp.single_eq_same]; omega
      · change (Function.update m v (m v + 1) u).toNat = (m u).toNat + (Finsupp.single v 1) u
        simp [huv, Finsupp.single_eq_of_ne huv]
    have hcoef : (((Finsupp.equivFunOnFinite.symm fun u ↦ (m u).toNat) v : ℝ) + 1) =
        ((m v + 1 : ℤ) : ℝ) := by
      have := hm v
      have hv_eq : (Finsupp.equivFunOnFinite.symm fun u ↦ (m u).toNat) v = (m v).toNat := by simp
      rw [hv_eq]; simp only [Int.cast_add, Int.cast_one]; congr 1
      exact mod_cast Int.toNat_of_nonneg this
    rw [hshift, hcoef, mul_comm]
  · rw [ite_eq_right hm]
    by_cases hm' : ∀ u, 0 ≤ Function.update m v (m v + 1) u
    · have hmv : m v = -1 := by
        obtain ⟨u, hu⟩ := not_forall.mp hm
        by_cases huv : u = v
        · subst huv; have h1 := hm' u; simp only [Function.update_self] at h1; omega
        · exfalso; have h1 := hm' u; simp only [Function.update_of_ne huv] at h1; omega
      simp [hmv]
    · simp [hm']

private lemma laurentPDeriv_zpow {σ : Type*} [Fintype σ] [DecidableEq σ]
    (v : σ) (U : (LaurentGrid σ)ˣ) :
    ∀ k : ℤ, laurentPDeriv v ((U ^ k : (LaurentGrid σ)ˣ) : LaurentGrid σ) =
      lsmul (k : ℝ) (((U ^ (k - 1) : (LaurentGrid σ)ˣ) : LaurentGrid σ) *
        laurentPDeriv v (U : LaurentGrid σ)) := by
  have hnat : ∀ n : ℕ, laurentPDeriv v ((U ^ (n : ℤ) : (LaurentGrid σ)ˣ) : LaurentGrid σ) =
      lsmul (n : ℝ) (((U ^ ((n : ℤ) - 1) : (LaurentGrid σ)ˣ) : LaurentGrid σ) *
        laurentPDeriv v (U : LaurentGrid σ)) := fun n ↦ by
    induction n with
    | zero => simp [laurentPDeriv_one, lsmul_zero_left]
    | succ n ih =>
      have hsucc : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
      have hmul : ((U ^ ((n + 1 : ℕ) : ℤ) : (LaurentGrid σ)ˣ) : LaurentGrid σ) =
          ((U ^ (n : ℤ) : (LaurentGrid σ)ˣ) : LaurentGrid σ) * (U : LaurentGrid σ) := by
        rw [hsucc, zpow_add, zpow_one, Units.val_mul]
      have hcancel : ((U ^ ((n : ℤ) - 1) : (LaurentGrid σ)ˣ) : LaurentGrid σ) *
          (U : LaurentGrid σ) = ((U ^ (n : ℤ) : (LaurentGrid σ)ˣ) : LaurentGrid σ) := by
        calc ((U ^ ((n : ℤ) - 1) : (LaurentGrid σ)ˣ) : LaurentGrid σ) * (U : LaurentGrid σ)
            = (((U ^ ((n : ℤ) - 1) * U ^ (1 : ℤ) : (LaurentGrid σ)ˣ)) : LaurentGrid σ) := by
                rw [zpow_one, Units.val_mul]
          _ = ((U ^ (n : ℤ) : (LaurentGrid σ)ˣ) : LaurentGrid σ) := by rw [← zpow_add]; simp
      rw [hmul, laurentPDeriv_mul, ih, show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega]
      have hc : lsmul (n : ℝ) (((U ^ ((n : ℤ) - 1) : (LaurentGrid σ)ˣ) : LaurentGrid σ) *
          laurentPDeriv v (U : LaurentGrid σ)) * (U : LaurentGrid σ) =
          lsmul (n : ℝ) (((U ^ (n : ℤ) : (LaurentGrid σ)ˣ) : LaurentGrid σ) *
            laurentPDeriv v (U : LaurentGrid σ)) := by
        rw [lsmul_mul_left]; congr 1
        calc (((U ^ ((n : ℤ) - 1) : (LaurentGrid σ)ˣ) : LaurentGrid σ) *
              laurentPDeriv v (U : LaurentGrid σ)) * (U : LaurentGrid σ)
            = (((U ^ ((n : ℤ) - 1) : (LaurentGrid σ)ˣ) : LaurentGrid σ) *
                (U : LaurentGrid σ)) * laurentPDeriv v (U : LaurentGrid σ) := by ring
          _ = ((U ^ (n : ℤ) : (LaurentGrid σ)ˣ) : LaurentGrid σ) *
                laurentPDeriv v (U : LaurentGrid σ) := by rw [hcancel]
      rw [hc]; ext m; simp only [LaurentGrid.add_apply, lsmul_apply]; push_cast; ring
  intro k; rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · exact hnat n
  · have hinv : ((U ^ (-(n : ℤ)) : (LaurentGrid σ)ˣ) : LaurentGrid σ) *
        ((U ^ (n : ℤ) : (LaurentGrid σ)ˣ) : LaurentGrid σ) = 1 := by
      rw [← Units.val_mul, ← zpow_add]; simp
    have h0 := congrArg (laurentPDeriv v) hinv
    rw [laurentPDeriv_mul, laurentPDeriv_one, hnat n] at h0
    have hmul0 := congrArg
      (fun F : LaurentGrid σ ↦ F * ((U ^ (-(n : ℤ)) : (LaurentGrid σ)ˣ) : LaurentGrid σ)) h0
    simp only [add_mul, zero_mul] at hmul0
    have hleft : laurentPDeriv v ((U ^ (-(n : ℤ)) : (LaurentGrid σ)ˣ) : LaurentGrid σ) *
        ((U ^ (n : ℤ) : (LaurentGrid σ)ˣ) : LaurentGrid σ) *
        ((U ^ (-(n : ℤ)) : (LaurentGrid σ)ˣ) : LaurentGrid σ) =
        laurentPDeriv v ((U ^ (-(n : ℤ)) : (LaurentGrid σ)ˣ) : LaurentGrid σ) := by
      rw [mul_assoc, ← Units.val_mul, ← zpow_add]; simp
    have hpow_comb : ((U ^ (-(n : ℤ)) : (LaurentGrid σ)ˣ) : LaurentGrid σ) *
        ((U ^ ((n : ℤ) - 1) : (LaurentGrid σ)ˣ) : LaurentGrid σ) *
        ((U ^ (-(n : ℤ)) : (LaurentGrid σ)ˣ) : LaurentGrid σ) =
        ((U ^ (-(n : ℤ) - 1) : (LaurentGrid σ)ˣ) : LaurentGrid σ) := by
      rw [← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]; congr 2; ring
    have hright : ((U ^ (-(n : ℤ)) : (LaurentGrid σ)ˣ) : LaurentGrid σ) *
        lsmul (n : ℝ) (((U ^ ((n : ℤ) - 1) : (LaurentGrid σ)ˣ) : LaurentGrid σ) *
          laurentPDeriv v (U : LaurentGrid σ)) *
        ((U ^ (-(n : ℤ)) : (LaurentGrid σ)ˣ) : LaurentGrid σ) =
        lsmul (n : ℝ) (((U ^ (-(n : ℤ) - 1) : (LaurentGrid σ)ˣ) : LaurentGrid σ) *
          laurentPDeriv v (U : LaurentGrid σ)) := by
      rw [mul_lsmul_right, lsmul_mul_left]; congr 1
      calc (((U ^ (-(n : ℤ)) : (LaurentGrid σ)ˣ) : LaurentGrid σ) *
            (((U ^ ((n : ℤ) - 1) : (LaurentGrid σ)ˣ) : LaurentGrid σ) *
              laurentPDeriv v (U : LaurentGrid σ))) *
            ((U ^ (-(n : ℤ)) : (LaurentGrid σ)ˣ) : LaurentGrid σ)
          = (((U ^ (-(n : ℤ)) : (LaurentGrid σ)ˣ) : LaurentGrid σ) *
              ((U ^ ((n : ℤ) - 1) : (LaurentGrid σ)ˣ) : LaurentGrid σ) *
              ((U ^ (-(n : ℤ)) : (LaurentGrid σ)ˣ) : LaurentGrid σ)) *
              laurentPDeriv v (U : LaurentGrid σ) := by ring
        _ = ((U ^ (-(n : ℤ) - 1) : (LaurentGrid σ)ˣ) : LaurentGrid σ) *
              laurentPDeriv v (U : LaurentGrid σ) := by rw [hpow_comb]
    rw [hleft, hright] at hmul0; ext x
    have hx := congrArg (fun F : LaurentGrid σ ↦ F x) hmul0
    simp only [LaurentGrid.add_apply, LaurentGrid.zero_apply, lsmul_apply, Int.cast_neg,
      Int.cast_natCast] at hx ⊢
    linarith

private lemma laurentPDeriv_unit_zpow_mul_comm {σ : Type*} [Fintype σ] [DecidableEq σ]
    (a b : σ) (U : (LaurentGrid σ)ˣ) (k : ℤ) :
    laurentPDeriv a (((U ^ k : (LaurentGrid σ)ˣ) : LaurentGrid σ) *
      laurentPDeriv b (U : LaurentGrid σ)) =
      laurentPDeriv b (((U ^ k : (LaurentGrid σ)ˣ) : LaurentGrid σ) *
        laurentPDeriv a (U : LaurentGrid σ)) := by
  rw [laurentPDeriv_mul, laurentPDeriv_mul, laurentPDeriv_zpow, laurentPDeriv_zpow,
    laurentPDeriv_comm a b, lsmul_mul_left, lsmul_mul_left]; congr 2; ring

private theorem laurent_jacobi_det_eq_zero {σ : Type*} [Fintype σ] [DecidableEq σ]
    (U : σ → (LaurentGrid σ)ˣ) (k : σ → ℤ) {u₀ : σ} (hk₀ : k u₀ ≠ -1) :
    (((∏ u : σ, ((U u ^ k u : (LaurentGrid σ)ˣ) : LaurentGrid σ)) *
      (Matrix.of fun u v : σ ↦ laurentPDeriv v (U u : LaurentGrid σ)).det) (fun _ ↦ -1)) = 0 := by
  let M : Matrix σ σ (LaurentGrid σ) :=
    fun u v ↦ ((U u ^ k u : (LaurentGrid σ)ˣ) : LaurentGrid σ) *
      laurentPDeriv v (U u : LaurentGrid σ)
  have hMdet : (∏ u : σ, ((U u ^ k u : (LaurentGrid σ)ˣ) : LaurentGrid σ)) *
      (Matrix.of fun u v : σ ↦ laurentPDeriv v (U u : LaurentGrid σ)).det = M.det := by
    have hdiag : M = Matrix.diagonal (fun u ↦ ((U u ^ k u : (LaurentGrid σ)ˣ) : LaurentGrid σ)) *
        Matrix.of (fun u v : σ ↦ laurentPDeriv v (U u : LaurentGrid σ)) := by
      ext u v; simp [M, Matrix.diagonal_mul]
    rw [hdiag, Matrix.det_mul, Matrix.det_diagonal]
  rw [hMdet, ← Matrix.det_transpose, Matrix.det_apply]
  have hc_ne : ((k u₀ + 1 : ℤ) : ℝ) ≠ 0 := mod_cast (show k u₀ + 1 ≠ 0 by omega)
  let c₀ : ℝ := ((k u₀ + 1 : ℤ) : ℝ)⁻¹
  let W₀ : LaurentGrid σ := ((U u₀ ^ (k u₀ + 1) : (LaurentGrid σ)ˣ) : LaurentGrid σ)
  have hMu₀ : ∀ v : σ, M u₀ v = lsmul c₀ (laurentPDeriv v W₀) := fun v ↦ by
    have h := laurentPDeriv_zpow v (U u₀) (k u₀ + 1)
    rw [show k u₀ + 1 - 1 = k u₀ by omega] at h
    ext m; simp only [W₀, h, lsmul_apply, M, c₀]; rw [← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
  have hterm : ∀ π : Equiv.Perm σ,
      (∏ u : σ, M.transpose (π u) u) =
        lsmul c₀ (laurentPDeriv (π u₀) (W₀ * ∏ u ∈ Finset.univ.erase u₀, M u (π u)) -
          W₀ * laurentPDeriv (π u₀) (∏ u ∈ Finset.univ.erase u₀, M u (π u))) := fun π ↦ by
    simp only [Matrix.transpose_apply]
    rw [← Finset.mul_prod_erase Finset.univ (fun u ↦ M u (π u)) (Finset.mem_univ u₀),
      hMu₀ (π u₀), lsmul_mul_left]; congr 1; rw [laurentPDeriv_mul]; abel
  have hdiv_zero : (∑ π : Equiv.Perm σ,
      (Equiv.Perm.sign π : ℤ) •
        laurentPDeriv (π u₀) (∏ u ∈ Finset.univ.erase u₀, M u (π u))) = 0 := by
    simp_rw [laurentPDeriv_finset_prod, Finset.smul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun u₁ hu₁ ↦ ?_
    have hu₁_ne : u₁ ≠ u₀ := (Finset.mem_erase.mp hu₁).1
    have hu₀_ne : u₀ ≠ u₁ := hu₁_ne.symm
    let τ : Equiv.Perm σ := Equiv.swap u₀ u₁
    ext m; rw [LaurentGrid.zero_apply, LaurentGrid.sum_apply]
    let g : Equiv.Perm σ → ℝ := fun π ↦
      ((Equiv.Perm.sign π : ℤ) • (laurentPDeriv (π u₀) (M u₁ (π u₁)) *
        ∏ j ∈ (Finset.univ.erase u₀).erase u₁, M j (π j))) m
    change ∑ π : Equiv.Perm σ, g π = 0
    have hanti : ∀ π : Equiv.Perm σ, g (π * τ) = -g π := fun π ↦ by
      have hsign : (Equiv.Perm.sign (π * τ) : ℤ) = -(Equiv.Perm.sign π : ℤ) := by
        rw [map_mul, Equiv.Perm.sign_swap hu₀_ne]; simp
      have hπ0 : (π * τ) u₀ = π u₁ := by simp [τ]
      have hπ1 : (π * τ) u₁ = π u₀ := by simp [τ]
      have hprod : (∏ j ∈ (Finset.univ.erase u₀).erase u₁, M j ((π * τ) j)) =
          ∏ j ∈ (Finset.univ.erase u₀).erase u₁, M j (π j) :=
        Finset.prod_congr rfl fun j hj ↦ by
          have hj₁ : j ≠ u₁ := (Finset.mem_erase.mp hj).1
          have hj₀ : j ≠ u₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          simp [τ, Equiv.swap_apply_of_ne_of_ne hj₀ hj₁]
      have hsymm : laurentPDeriv (π u₁) (M u₁ (π u₀)) = laurentPDeriv (π u₀) (M u₁ (π u₁)) :=
        laurentPDeriv_unit_zpow_mul_comm (π u₁) (π u₀) (U u₁) (k u₁)
      dsimp only [g]
      rw [hsign, hπ0, hπ1, hprod, hsymm, neg_zsmul, LaurentGrid.neg_apply]
    have hsum_eq : (∑ π : Equiv.Perm σ, g π) = -(∑ π : Equiv.Perm σ, g π) := by
      conv_lhs => rw [← Equiv.sum_comp (Equiv.mulRight τ)]
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun π _ ↦ hanti π
    linarith
  have hlsmul_sub : ∀ A B : LaurentGrid σ, lsmul c₀ (A - B) = lsmul c₀ A - lsmul c₀ B :=
    fun A B ↦ LaurentGrid.ext fun _ ↦ mul_sub _ _ _
  have hlsmul_sum : ∀ (f : Equiv.Perm σ → LaurentGrid σ),
      lsmul c₀ (∑ π : Equiv.Perm σ, f π) = ∑ π : Equiv.Perm σ, lsmul c₀ (f π) :=
    fun f ↦ LaurentGrid.ext fun m ↦ by
      simp only [lsmul_apply, LaurentGrid.sum_apply, Finset.mul_sum]
  have hlsmul_zsmul : ∀ (s : ℤ) (A : LaurentGrid σ), s • lsmul c₀ A = lsmul c₀ (s • A) :=
    fun s A ↦ LaurentGrid.ext fun m ↦ by
      change s • (c₀ * A m) = c₀ * (s • A m); rw [zsmul_eq_mul, zsmul_eq_mul]; ring
  simp_rw [Units.smul_def]
  have hdet_eq : (∑ π : Equiv.Perm σ, (Equiv.Perm.sign π : ℤ) • ∏ u : σ, M.transpose (π u) u) =
      ∑ π : Equiv.Perm σ, (Equiv.Perm.sign π : ℤ) •
        lsmul c₀ (laurentPDeriv (π u₀) (W₀ * ∏ u ∈ Finset.univ.erase u₀, M u (π u))) -
      lsmul c₀ (W₀ * ∑ π : Equiv.Perm σ, (Equiv.Perm.sign π : ℤ) •
        laurentPDeriv (π u₀) (∏ u ∈ Finset.univ.erase u₀, M u (π u))) := by
    simp_rw [hterm, hlsmul_sub, zsmul_sub, Finset.sum_sub_distrib]; congr 1
    rw [Finset.mul_sum, hlsmul_sum]; refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [hlsmul_zsmul, mul_smul_comm]
  have hlsmul_zero_right : lsmul c₀ (0 : LaurentGrid σ) = 0 := LaurentGrid.ext fun _ ↦ mul_zero _
  rw [hdet_eq, hdiv_zero, mul_zero, hlsmul_zero_right, sub_zero, LaurentGrid.sum_apply]
  refine Finset.sum_eq_zero fun π _ ↦ ?_
  simp only [LaurentGrid.zsmul_apply, lsmul_apply, laurentPDeriv_apply_neg_one, mul_zero, smul_zero]

/-- Multivariate formal Good–Lagrange coefficient inversion theorem: for any formal power series
$F \in \mathrm{MvPowerSeries}\,\sigma\,\mathbb{R}$, Lagrange family
$\varphi : \sigma \to \mathrm{MvPowerSeries}\,\sigma\,\mathbb{R}$ with
$\varphi_u(0) \neq 0$, and multi-index $x : \sigma \to₀ \mathbb{N}$,
$$[X^x]\, F(G_\varphi(X)) =
  [X^x]\!\left(F(X) \cdot \det(I - \Gamma(\varphi)) \cdot
    \prod_{u \in \sigma} \varphi_u(X)^{x_u}\right).$$ -/
theorem formal_good_lagrange_mv_coeff {σ : Type*} [Fintype σ] [DecidableEq σ]
    (F : MvPowerSeries σ ℝ) (φ : σ → MvPowerSeries σ ℝ)
    (hφ : ∀ u : σ, MvPowerSeries.constantCoeff (φ u) ≠ 0) (x : σ →₀ ℕ) :
    MvPowerSeries.coeff x (MvPowerSeries.subst (formalGoodLagrangeMV φ) F) =
      MvPowerSeries.coeff x
        (F * (1 - formalGamma φ).det * ∏ u : σ, φ u ^ x u) := by
  let H : MvPowerSeries σ ℝ := MvPowerSeries.subst (formalGoodLagrangeMV φ) F
  have hHW : MvPowerSeries.subst (lagrangeCoord φ) H = F :=
    subst_lagrangeCoord_subst_formalGoodLagrangeMV hφ F
  let U_X : σ → (LaurentGrid σ)ˣ := fun u ↦
    ⟨laurentMonomial (Pi.single u 1), laurentMonomial (Pi.single u (-1)),
      by rw [← laurentMonomial_add, ← Pi.single_add]; simp [laurentMonomial_zero],
      by rw [← laurentMonomial_add, ← Pi.single_add]; simp [laurentMonomial_zero]⟩
  have hPhi_unit : ∀ u, IsUnit (embedMvPowerSeries (invPhi φ u)) := fun u ↦
    isUnit_iff_exists_inv.mpr ⟨embedMvPowerSeries (φ u),
      by rw [← map_mul, invPhi_mul_cancel hφ, map_one]⟩
  let U_W : σ → (LaurentGrid σ)ˣ := fun u ↦ U_X u * (hPhi_unit u).unit
  have hUW_val : ∀ u, (U_W u : LaurentGrid σ) = embedMvPowerSeries (lagrangeCoord φ u) := fun u ↦ by
    simp only [U_W, Units.val_mul, IsUnit.unit_spec, lagrangeCoord, map_mul, embedMvPowerSeries_X]
    rfl
  have hdetUW : (Matrix.of fun u v : σ ↦ laurentPDeriv v (U_W u : LaurentGrid σ)).det =
      embedMvPowerSeries
        ((Matrix.of fun u v : σ ↦ MvPowerSeries.pderiv v (lagrangeCoord φ u)).det) := by
    rw [RingHom.map_det]; congr 1; ext u v; simp [hUW_val, embedMvPowerSeries_pderiv]
  have hzpow_UX : ∀ (u : σ) (k : ℤ),
      ((U_X u ^ k : (LaurentGrid σ)ˣ) : LaurentGrid σ) = laurentMonomial (Pi.single u k) := by
    have hnat : ∀ (u : σ) (n : ℕ),
        ((U_X u ^ (n : ℤ) : (LaurentGrid σ)ˣ) : LaurentGrid σ) =
          laurentMonomial (Pi.single u (n : ℤ)) := fun u n ↦ by
      induction n with
      | zero => simp [laurentMonomial_zero]
      | succ n ih =>
        rw [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring, zpow_add, zpow_one,
          Units.val_mul, ih]
        change laurentMonomial (Pi.single u (n : ℤ)) * laurentMonomial (Pi.single u 1) = _
        rw [← laurentMonomial_add, Pi.single_add]
    intro u k; rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · exact hnat u n
    · have hmul1 : ((U_X u ^ (-(n : ℤ)) : (LaurentGrid σ)ˣ) : LaurentGrid σ) *
          laurentMonomial (Pi.single u (n : ℤ)) = 1 := by
        rw [← hnat u n, ← Units.val_mul, ← zpow_add]; simp
      have hmul2 : laurentMonomial (Pi.single u (-(n : ℤ))) *
          laurentMonomial (Pi.single u (n : ℤ)) = 1 := by
        rw [← laurentMonomial_add, ← Pi.single_add]; simp [laurentMonomial_zero]
      calc ((U_X u ^ (-(n : ℤ)) : (LaurentGrid σ)ˣ) : LaurentGrid σ)
          = ((U_X u ^ (-(n : ℤ)) : (LaurentGrid σ)ˣ) : LaurentGrid σ) *
              (laurentMonomial (Pi.single u (n : ℤ)) *
                laurentMonomial (Pi.single u (-(n : ℤ)))) := by
                rw [mul_comm (laurentMonomial (Pi.single u (n : ℤ))), hmul2, mul_one]
        _ = (((U_X u ^ (-(n : ℤ)) : (LaurentGrid σ)ˣ) : LaurentGrid σ) *
              laurentMonomial (Pi.single u (n : ℤ))) *
                laurentMonomial (Pi.single u (-(n : ℤ))) := by ring
        _ = laurentMonomial (Pi.single u (-(n : ℤ))) := by rw [hmul1, one_mul]
  have hzpow_Phi : ∀ (u : σ) (a : ℕ),
      (((hPhi_unit u).unit ^ ((a : ℤ) - (x u : ℤ) - 1) : (LaurentGrid σ)ˣ) : LaurentGrid σ) =
        embedMvPowerSeries (invPhi φ u ^ a * φ u ^ (x u + 1)) := by
    intro u a
    have hpow_inv : (((hPhi_unit u).unit ^ (a : ℤ) : (LaurentGrid σ)ˣ) : LaurentGrid σ) =
        embedMvPowerSeries (invPhi φ u ^ a) := by
      rw [zpow_natCast, Units.val_pow_eq_pow_val, IsUnit.unit_spec, map_pow]
    have hpow_phi : (((hPhi_unit u).unit ^ (-((x u + 1 : ℕ) : ℤ)) : (LaurentGrid σ)ˣ) :
        LaurentGrid σ) = embedMvPowerSeries (φ u ^ (x u + 1)) := by
      have h1 : (((hPhi_unit u).unit ^ ((x u + 1 : ℕ) : ℤ) : (LaurentGrid σ)ˣ) : LaurentGrid σ) *
          embedMvPowerSeries (φ u ^ (x u + 1)) = 1 := by
        rw [zpow_natCast, Units.val_pow_eq_pow_val, IsUnit.unit_spec, ← map_pow, ← map_mul,
          ← mul_pow, invPhi_mul_cancel hφ, one_pow, map_one]
      have h2 : (((hPhi_unit u).unit ^ (-((x u + 1 : ℕ) : ℤ)) : (LaurentGrid σ)ˣ) :
          LaurentGrid σ) *
          (((hPhi_unit u).unit ^ ((x u + 1 : ℕ) : ℤ) : (LaurentGrid σ)ˣ) : LaurentGrid σ) = 1 := by
        rw [← Units.val_mul, ← zpow_add]; simp
      calc (((hPhi_unit u).unit ^ (-((x u + 1 : ℕ) : ℤ)) : (LaurentGrid σ)ˣ) : LaurentGrid σ)
          = (((hPhi_unit u).unit ^ (-((x u + 1 : ℕ) : ℤ)) : (LaurentGrid σ)ˣ) : LaurentGrid σ) *
              ((((hPhi_unit u).unit ^ ((x u + 1 : ℕ) : ℤ) : (LaurentGrid σ)ˣ) : LaurentGrid σ) *
                embedMvPowerSeries (φ u ^ (x u + 1))) := by rw [h1, mul_one]
        _ = ((((hPhi_unit u).unit ^ (-((x u + 1 : ℕ) : ℤ)) : (LaurentGrid σ)ˣ) : LaurentGrid σ) *
              (((hPhi_unit u).unit ^ ((x u + 1 : ℕ) : ℤ) : (LaurentGrid σ)ˣ) : LaurentGrid σ)) *
              embedMvPowerSeries (φ u ^ (x u + 1)) := by ring
        _ = embedMvPowerSeries (φ u ^ (x u + 1)) := by rw [h2, one_mul]
    rw [show (a : ℤ) - (x u : ℤ) - 1 = (a : ℤ) + -((x u + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_add, Units.val_mul, hpow_inv, hpow_phi, map_mul]
  have hterm_eq : ∀ d : σ →₀ ℕ,
      (((∏ u : σ, ((U_W u ^ ((d u : ℤ) - (x u : ℤ) - 1) : (LaurentGrid σ)ˣ) : LaurentGrid σ)) *
        (Matrix.of fun u v : σ ↦ laurentPDeriv v (U_W u : LaurentGrid σ)).det) (fun _ ↦ -1)) =
      MvPowerSeries.coeff x
        ((d.prod fun u e ↦ lagrangeCoord φ u ^ e) *
          (1 - formalGamma φ).det * ∏ u : σ, φ u ^ x u) := by
    intro d; rw [coeff_eq_laurentMonomial_mul_embed, hdetUW]; congr 1
    have huw_pow : ∀ u : σ,
        ((U_W u ^ ((d u : ℤ) - (x u : ℤ) - 1) : (LaurentGrid σ)ˣ) : LaurentGrid σ) =
          laurentMonomial (Pi.single u ((d u : ℤ) - (x u : ℤ) - 1)) *
            embedMvPowerSeries (invPhi φ u ^ d u * φ u ^ (x u + 1)) := fun u ↦ by
      rw [(Commute.all (U_X u) (hPhi_unit u).unit).mul_zpow, Units.val_mul, hzpow_UX, hzpow_Phi]
    simp_rw [huw_pow]
    rw [Finset.prod_mul_distrib, ← laurentMonomial_finset_sum]
    have hsum_single : (∑ u : σ, Pi.single u ((d u : ℤ) - (x u : ℤ) - 1)) =
        (fun u ↦ -(x u : ℤ) - 1) + ∑ u : σ, Pi.single u (d u : ℤ) := by
      funext v
      have hs1 : (∑ u : σ, Pi.single u ((d u : ℤ) - (x u : ℤ) - 1)) v =
          (d v : ℤ) - (x v : ℤ) - 1 := by simp [Pi.single_apply]
      have hs2 : (∑ u : σ, Pi.single u (d u : ℤ)) v = (d v : ℤ) := by simp [Pi.single_apply]
      simp only [Pi.add_apply, hs1, hs2]; ring
    rw [hsum_single, laurentMonomial_add, laurentMonomial_finset_sum]
    have hX_pow : (∏ u : σ, laurentMonomial (Pi.single u (d u : ℤ))) =
        embedMvPowerSeries (∏ u : σ, MvPowerSeries.X u ^ d u) := by
      rw [map_prod]; refine Finset.prod_congr rfl fun u _ ↦ ?_
      rw [← hzpow_UX u (d u : ℤ), zpow_natCast, Units.val_pow_eq_pow_val, map_pow,
        embedMvPowerSeries_X]
    rw [hX_pow]
    have hassoc : laurentMonomial (fun u ↦ -(x u : ℤ) - 1) *
        embedMvPowerSeries (∏ u : σ, MvPowerSeries.X u ^ d u) *
        (∏ u : σ, embedMvPowerSeries (invPhi φ u ^ d u * φ u ^ (x u + 1))) *
        embedMvPowerSeries
          ((Matrix.of fun u v : σ ↦ MvPowerSeries.pderiv v (lagrangeCoord φ u)).det) =
      laurentMonomial (fun u ↦ -(x u : ℤ) - 1) *
        (embedMvPowerSeries (∏ u : σ, MvPowerSeries.X u ^ d u) *
          (∏ u : σ, embedMvPowerSeries (invPhi φ u ^ d u * φ u ^ (x u + 1))) *
          embedMvPowerSeries
            ((Matrix.of fun u v : σ ↦ MvPowerSeries.pderiv v (lagrangeCoord φ u)).det)) := by ring
    rw [hassoc]; congr 1
    rw [← map_prod, ← map_mul, ← map_mul]; congr 1
    have hdprod : (d.prod fun u e ↦ lagrangeCoord φ u ^ e) =
        (∏ u : σ, MvPowerSeries.X u ^ d u) * ∏ u : σ, invPhi φ u ^ d u := by
      rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun u _ ↦ by simp only [lagrangeCoord, mul_pow]
    have hphi_split : (∏ u : σ, (invPhi φ u ^ d u * φ u ^ (x u + 1))) =
        (∏ u : σ, invPhi φ u ^ d u) * (∏ u : σ, φ u) * (∏ u : σ, φ u ^ x u) := by
      simp_rw [pow_succ', Finset.prod_mul_distrib]; ring
    rw [hdprod, hphi_split, ← prod_phi_mul_det_pderiv_lagrangeCoord hφ]; ring
  have hx_rhs : MvPowerSeries.coeff x
      ((x.prod fun u e ↦ lagrangeCoord φ u ^ e) *
        (1 - formalGamma φ).det * ∏ u : σ, φ u ^ x u) = 1 := by
    have hcancel_W : (x.prod fun u e ↦ lagrangeCoord φ u ^ e) * (∏ u : σ, φ u ^ x u) =
        ∏ u : σ, MvPowerSeries.X u ^ x u := by
      rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun u _ ↦ by rw [← mul_pow, lagrangeCoord_mul_phi hφ]
    rw [show (x.prod fun u e ↦ lagrangeCoord φ u ^ e) * (1 - formalGamma φ).det *
        (∏ u : σ, φ u ^ x u) = ((x.prod fun u e ↦ lagrangeCoord φ u ^ e) *
          (∏ u : σ, φ u ^ x u)) * (1 - formalGamma φ).det by ring, hcancel_W]
    have hmon : (∏ u : σ, (MvPowerSeries.X u : MvPowerSeries σ ℝ) ^ x u) =
        MvPowerSeries.monomial x 1 := by
      simp_rw [MvPowerSeries.X_def, MvPowerSeries.monomial_pow, one_pow]
      rw [MvPowerSeries.prod_monomial]
      congr 1
      · ext v; simp
      · exact Finset.prod_eq_one fun _ _ ↦ rfl
    rw [hmon, MvPowerSeries.coeff_monomial_mul]; simp [constantCoeff_det_one_sub_formalGamma]
  have hvanish : ∀ d : σ →₀ ℕ, d ≠ x →
      MvPowerSeries.coeff x
        ((d.prod fun u e ↦ lagrangeCoord φ u ^ e) *
          (1 - formalGamma φ).det * ∏ u : σ, φ u ^ x u) = 0 := by
    intro d hdx; rw [← hterm_eq d]
    obtain ⟨u₀, hu₀⟩ := Finsupp.ne_iff.mp hdx
    exact laurent_jacobi_det_eq_zero U_W (fun u ↦ (d u : ℤ) - (x u : ℤ) - 1) (u₀ := u₀) (by omega)
  symm
  calc
    MvPowerSeries.coeff x (F * (1 - formalGamma φ).det * ∏ u : σ, φ u ^ x u)
      = MvPowerSeries.coeff x
          (MvPowerSeries.subst (lagrangeCoord φ) H *
            ((1 - formalGamma φ).det * ∏ u : σ, φ u ^ x u)) := by rw [hHW, mul_assoc]
    _ = ∑ᶠ d : σ →₀ ℕ, MvPowerSeries.coeff d H *
          MvPowerSeries.coeff x
            ((d.prod fun u e ↦ lagrangeCoord φ u ^ e) *
              (1 - formalGamma φ).det * ∏ u : σ, φ u ^ x u) := by
          have hW := hasSubst_lagrangeCoord φ
          let K : MvPowerSeries σ ℝ := (1 - formalGamma φ).det * ∏ u : σ, φ u ^ x u
          rw [MvPowerSeries.coeff_mul]
          simp_rw [MvPowerSeries.coeff_subst hW, smul_eq_mul]
          have hfin_union : (⋃ pq ∈ Finset.antidiagonal x,
              Function.support fun d : σ →₀ ℕ ↦
                MvPowerSeries.coeff d H *
                  MvPowerSeries.coeff pq.1 (d.prod fun u e ↦ lagrangeCoord φ u ^ e)).Finite :=
            Finset.finite_toSet _ |>.biUnion fun pq _ ↦
              MvPowerSeries.coeff_subst_finite hW H pq.1
          let S : Finset (σ →₀ ℕ) := insert x hfin_union.toFinset
          have hsub_term : ∀ pq ∈ Finset.antidiagonal x,
              (∑ᶠ d : σ →₀ ℕ, MvPowerSeries.coeff d H *
                MvPowerSeries.coeff pq.1 (d.prod fun u e ↦ lagrangeCoord φ u ^ e)) *
                MvPowerSeries.coeff pq.2 K =
              ∑ d ∈ S, MvPowerSeries.coeff d H *
                (MvPowerSeries.coeff pq.1 (d.prod fun u e ↦ lagrangeCoord φ u ^ e) *
                  MvPowerSeries.coeff pq.2 K) := fun pq hpq ↦ by
            rw [finsum_eq_sum_of_support_subset _ (s := S), Finset.sum_mul]
            · exact Finset.sum_congr rfl fun d _ ↦ mul_assoc _ _ _
            · exact fun d hd ↦ Finset.mem_insert_of_mem
                (hfin_union.mem_toFinset.mpr (Set.mem_biUnion hpq hd))
          rw [Finset.sum_congr rfl hsub_term, Finset.sum_comm]
          have hinner : ∀ d : σ →₀ ℕ,
              (∑ pq ∈ Finset.antidiagonal x, MvPowerSeries.coeff d H *
                (MvPowerSeries.coeff pq.1 (d.prod fun u e ↦ lagrangeCoord φ u ^ e) *
                  MvPowerSeries.coeff pq.2 K)) =
              MvPowerSeries.coeff d H *
                MvPowerSeries.coeff x
                  ((d.prod fun u e ↦ lagrangeCoord φ u ^ e) *
                    (1 - formalGamma φ).det * ∏ u : σ, φ u ^ x u) := fun d ↦ by
            rw [← Finset.mul_sum, ← MvPowerSeries.coeff_mul]
            simp only [K, mul_assoc]
          simp_rw [hinner]
          symm; refine finsum_eq_sum_of_support_subset _ fun d hd ↦ ?_
          rw [Function.mem_support] at hd
          by_cases hdx : d = x
          · subst hdx; exact Finset.mem_insert_self _ _
          · exfalso; exact hd (by rw [hvanish d hdx, mul_zero])
    _ = MvPowerSeries.coeff x H := by
          rw [finsum_eq_single _ x]
          · rw [hx_rhs, mul_one]
          · intro d hdx; rw [hvanish d hdx, mul_zero]

/-- Univariate formal Good–Lagrange coefficient inversion theorem: for any formal multivariate
power series $F \in \mathrm{MvPowerSeries}\,\sigma\,\mathbb{R}$ and family
$\varphi : \sigma \to \mathrm{MvPowerSeries}\,\sigma\,\mathbb{R}$ with $\varphi_u(0) \neq 0$,
$$[X^n]\, F(G_\varphi(X)) =
  \sum_{x \in \mathrm{sigmaMultiIndices}\,\sigma\,n}
    [X^x]\!\left(F(X) \cdot \det(I - \Gamma(\varphi)) \cdot
      \prod_{u \in \sigma} \varphi_u(X)^{x_u}\right).$$ -/
theorem formal_good_lagrange_coeff {σ : Type*} [Fintype σ] [DecidableEq σ]
    (F : MvPowerSeries σ ℝ) (φ : σ → MvPowerSeries σ ℝ)
    (hφ : ∀ u : σ, MvPowerSeries.constantCoeff (φ u) ≠ 0) (n : ℕ) :
    PowerSeries.coeff n (MvPowerSeries.subst (formalGoodLagrange φ) F) =
      ∑ x ∈ sigmaMultiIndices σ n,
        MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm x)
          (F * (1 - formalGamma φ).det * ∏ u : σ, φ u ^ x u) := by
  rw [subst_formalGoodLagrange_eq_subst_diag, coeff_subst_diagSubstFamily]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [formal_good_lagrange_mv_coeff F φ hφ (Finsupp.equivFunOnFinite.symm x)]
  have hpow : (∏ u : σ, φ u ^ (Finsupp.equivFunOnFinite.symm x) u) = ∏ u : σ, φ u ^ x u :=
    Finset.prod_congr rfl fun u _ ↦ by simp
  rw [hpow]

end Papers.arxiv_2507_16448
