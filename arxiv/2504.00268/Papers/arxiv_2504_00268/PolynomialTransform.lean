module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Ernesto Alvarez, Mariano Rodriguez
   Ricard, "The Krylov-Bogoliuvob-Mitropolsky averaging method for polynomial dynamical
   systems", arXiv:2504.00268, https://arxiv.org/abs/2504.00268. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2504_00268.MonomialOperators

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Polynomial Coordinate Transformations and Reduction to Second-Order Form

Formalizes planar polynomial dynamical systems, polynomial coordinate transformations
$\mathcal{H}(X) = \Gamma X + \mathcal{G}(X)$, the concordance condition \eqref{34}, the
second-order reduction condition \eqref{33}, the homogeneous linear system \eqref{mpn}, and the
existence of polynomial changes of variables (`corollary_corommin`, `proposition_polyH`) from
Section 1 and Section 1.1 of `arXiv:2504.00268`. The exact-degree counterexample for Corollary
`\ref{corommin}` and the inverse power series expansion (`theorem_psinvH`) live in
`Papers/arxiv_2504_00268/InverseExpansion.lean`.

## Main declarations

* `Papers.arxiv_2504_00268.polyNonlinearity`, `Papers.arxiv_2504_00268.polyVectorField`:
  polynomial nonlinearity $\Psi(X)$ and planar polynomial vector field
  $\mathcal{F}(X) = J X + \Psi(X)$.
* `Papers.arxiv_2504_00268.polyNonlinearPart`, `Papers.arxiv_2504_00268.polyCoordMap`:
  polynomial coordinate map $\mathcal{H}(X) = \Gamma X + \mathcal{G}(X)$, smoothness,
  analyticity, and Fréchet derivative formulas (`fderiv_polyNonlinearPart_apply`,
  `fderiv_polyCoordMap_apply`, `fderiv_polyCoordMap_zero`, `hasStrictFDerivAt_polyCoordMap_zero`).
* `Papers.arxiv_2504_00268.IsConcordant`, `Papers.arxiv_2504_00268.concordantBasis1`,
  `Papers.arxiv_2504_00268.concordantBasis2`,
  `Papers.arxiv_2504_00268.concordant_conj_eq_companion`: concordance condition \eqref{34}
  and companion-form conjugation $\Gamma J \Gamma^{-1}$.
* `Papers.arxiv_2504_00268.SatisfiesSecondOrderCond`,
  `Papers.arxiv_2504_00268.polyCoordMap_secondOrderCond_psi_eq`: second-order reduction
  condition \eqref{33} and identity \eqref{PsiPhi}.
* `Papers.arxiv_2504_00268.shiftCompMat`, `Papers.arxiv_2504_00268.PolyCoeffSpace`,
  `Papers.arxiv_2504_00268.ReductionEqSpace`,
  `Papers.arxiv_2504_00268.reductionLinearMap`: shift-composition matrices $T_{i,j,k}$ and
  the homogeneous linear system \eqref{mpn}.
* `Papers.arxiv_2504_00268.corollary_corommin`,
  `Papers.arxiv_2504_00268.proposition_polyH`: existence of a nontrivial concordant
  polynomial change of variables satisfying \eqref{33}.

## Source correspondence

- `Template.tex` (`arXiv:2504.00268`):
  - Section 1 (`\label{ODE1}`, `\label{ODEMform}`, `\label{25}`, `\label{26}`, `\label{33}`,
    `\label{34}`, `\label{PsiPhi}`): `polyNonlinearity`, `polyVectorField`, `polyNonlinearPart`,
    `polyCoordMap`, `IsConcordant`, `concordantBasis1`, `concordantBasis2`,
    `concordant_conj_eq_companion`, `SatisfiesSecondOrderCond`,
    `hasDerivAt_comp_zero_of_secondOrderCond`, `polyCoordMap_secondOrderCond_psi_eq`.
  - Section 1.1 (`\label{mpn}`, `\label{PolyH}`, `\label{mmin}`, `\label{corommin}`):
    `shiftCompMat`, `flowCoeff`, `PolyCoeffSpace`, `ReductionEqSpace`, `reductionLinearMap`,
    `corollary_corommin`, `proposition_polyH`.
-/

public section

open Filter Matrix Topology

namespace Papers.arxiv_2504_00268

/-! ### Basic Monomial and Vector Helpers -/

/-- For every degree $k \ge 1$, the homogeneous monomial vector vanishes at the origin. -/
theorem monomialVec_zero_zero {k : ℕ} (hk : 1 ≤ k) :
    monomialVec k 0 0 = 0 := by
  ext r
  simp only [monomialVec_apply, Pi.zero_apply]
  by_cases hr : r.val = 0
  · rw [hr, Nat.sub_zero, zero_pow (by omega), zero_mul]
  · rw [zero_pow hr, mul_zero]

/-- Reindex a finite real vector along a dimension equality `a = b`. -/
def reindexVec {a b : ℕ} (h : a = b) (x : Fin a → ℝ) : Fin b → ℝ :=
  fun r ↦ x (Fin.cast h.symm r)

theorem reindexVec_def {a b : ℕ} (h : a = b) (x : Fin a → ℝ) :
    reindexVec h x = fun r ↦ x (Fin.cast h.symm r) := by rfl

@[simp] theorem reindexVec_apply {a b : ℕ} (h : a = b) (x : Fin a → ℝ) (r : Fin b) :
    reindexVec h x r = x (Fin.cast h.symm r) := by rfl

private lemma analyticAt_monomialVec (k : ℕ) (X : Fin 2 → ℝ) :
    AnalyticAt ℝ (fun Y : Fin 2 → ℝ ↦ monomialVec k (Y 0) (Y 1)) X := by
  rw [analyticAt_pi_iff]
  intro r
  have h0 : AnalyticAt ℝ (fun Y : Fin 2 → ℝ ↦ Y 0) X :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).analyticAt X
  have h1 : AnalyticAt ℝ (fun Y : Fin 2 → ℝ ↦ Y 1) X :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).analyticAt X
  exact (h0.pow (k - r.val)).mul (h1.pow r.val)

private noncomputable def mulVecCLM {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    (Fin q → ℝ) →L[ℝ] (Fin p → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' M)

private lemma mulVecCLM_apply {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (x : Fin q → ℝ) :
    mulVecCLM M x = M.mulVec x := rfl

private lemma analyticAt_mulVec_monomialVec {p : ℕ} (k : ℕ)
    (M : Matrix (Fin p) (Fin (k + 1)) ℝ) (X : Fin 2 → ℝ) :
    AnalyticAt ℝ (fun Y : Fin 2 → ℝ ↦ M.mulVec (monomialVec k (Y 0) (Y 1))) X :=
  ((mulVecCLM M).analyticAt _).comp (analyticAt_monomialVec k X)

private lemma contDiff_mulVec_monomialVec {p : ℕ} (k : ℕ)
    (M : Matrix (Fin p) (Fin (k + 1)) ℝ) :
    ContDiff ℝ ⊤ (fun Y : Fin 2 → ℝ ↦ M.mulVec (monomialVec k (Y 0) (Y 1))) :=
  (mulVecCLM M).contDiff.comp (contDiff_monomialVec k)

private lemma reindexVec_add {a b : ℕ} (h : a = b) (x y : Fin a → ℝ) :
    reindexVec h (x + y) = reindexVec h x + reindexVec h y := by
  ext r; rfl

private lemma reindexVec_smul {a b : ℕ} (h : a = b) (c : ℝ) (x : Fin a → ℝ) :
    reindexVec h (c • x) = c • reindexVec h x := by
  ext r; rfl

private lemma dotProduct_reindexVec {a b : ℕ} (h : a = b) (x : Fin a → ℝ) (y : Fin b → ℝ) :
    dotProduct (reindexVec h x) y = dotProduct x (reindexVec h.symm y) := by
  subst h
  rfl

private lemma reindexVec_monomialVec {a b : ℕ} (h : a = b) (U V : ℝ) :
    reindexVec (congrArg (· + 1) h) (monomialVec a U V) = monomialVec b U V := by
  subst h
  rfl

/-! ### 1. Planar Polynomial Dynamical System -/

/-- Homogeneous-degree polynomial nonlinearity
$\Psi(X) = \sum_{k=2}^{n} \varphi_k \Lambda_k(U, V)$ (`\label{ODEMform}`). -/
def polyNonlinearity (n : ℕ) (φ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ)
    (X : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ∑ k ∈ Finset.Icc 2 n, (φ k).mulVec (monomialVec k (X 0) (X 1))

theorem polyNonlinearity_def (n : ℕ) (φ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ) :
    polyNonlinearity n φ =
      fun X ↦ ∑ k ∈ Finset.Icc 2 n, (φ k).mulVec (monomialVec k (X 0) (X 1)) := by rfl

@[simp] theorem polyNonlinearity_apply (n : ℕ)
    (φ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ) (X : Fin 2 → ℝ) :
    polyNonlinearity n φ X =
      ∑ k ∈ Finset.Icc 2 n, (φ k).mulVec (monomialVec k (X 0) (X 1)) := by rfl

/-- The polynomial nonlinearity vanishes at the origin: $\Psi(0) = 0$. -/
theorem polyNonlinearity_zero (n : ℕ) (φ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ) :
    polyNonlinearity n φ 0 = 0 := by
  rw [polyNonlinearity_apply]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk1 : 1 ≤ k := by
    have := (Finset.mem_Icc.mp hk).1
    omega
  simp [monomialVec_zero_zero hk1]

/-- Smoothness of the polynomial nonlinearity $\Psi$ of class $C^\infty$. -/
theorem contDiff_polyNonlinearity (n : ℕ)
    (φ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ) :
    ContDiff ℝ ⊤ (polyNonlinearity n φ) := by
  rw [polyNonlinearity_def]
  exact ContDiff.sum fun k _ ↦ contDiff_mulVec_monomialVec k (φ k)

/-- Real-analyticity of the polynomial nonlinearity $\Psi$ at every point. -/
theorem analyticAt_polyNonlinearity (n : ℕ)
    (φ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ) (X : Fin 2 → ℝ) :
    AnalyticAt ℝ (polyNonlinearity n φ) X := by
  have heq : polyNonlinearity n φ =
      ∑ k ∈ Finset.Icc 2 n, fun Y : Fin 2 → ℝ ↦ (φ k).mulVec (monomialVec k (Y 0) (Y 1)) := by
    ext Y i; simp [polyNonlinearity_apply]
  rw [heq]
  exact Finset.analyticAt_sum _ fun k _ ↦ analyticAt_mulVec_monomialVec k (φ k) X

/-- Planar polynomial vector field $\mathcal{F}(X) = J X + \Psi(X)$
(`\label{ODE1}`, `\label{ODEMform}`). -/
def polyVectorField (J : Matrix (Fin 2) (Fin 2) ℝ) (n : ℕ)
    (φ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ) (X : Fin 2 → ℝ) : Fin 2 → ℝ :=
  J.mulVec X + polyNonlinearity n φ X

theorem polyVectorField_def (J : Matrix (Fin 2) (Fin 2) ℝ) (n : ℕ)
    (φ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ) :
    polyVectorField J n φ = fun X ↦ J.mulVec X + polyNonlinearity n φ X := by rfl

@[simp] theorem polyVectorField_apply (J : Matrix (Fin 2) (Fin 2) ℝ) (n : ℕ)
    (φ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ) (X : Fin 2 → ℝ) :
    polyVectorField J n φ X = J.mulVec X + polyNonlinearity n φ X := by rfl

/-- The origin is a steady state of the planar polynomial vector field: $\mathcal{F}(0) = 0$. -/
theorem polyVectorField_zero (J : Matrix (Fin 2) (Fin 2) ℝ) (n : ℕ)
    (φ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ) :
    polyVectorField J n φ 0 = 0 := by
  rw [polyVectorField_apply, polyNonlinearity_zero, mulVec_zero, add_zero]

/-- Smoothness of the planar polynomial vector field $\mathcal{F}$ of class $C^\infty$. -/
theorem contDiff_polyVectorField (J : Matrix (Fin 2) (Fin 2) ℝ) (n : ℕ)
    (φ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ) :
    ContDiff ℝ ⊤ (polyVectorField J n φ) := by
  rw [polyVectorField_def]
  exact (mulVecCLM J).contDiff.add (contDiff_polyNonlinearity n φ)

/-- Real-analyticity of the planar polynomial vector field $\mathcal{F}$ at every point. -/
theorem analyticAt_polyVectorField (J : Matrix (Fin 2) (Fin 2) ℝ) (n : ℕ)
    (φ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ) (X : Fin 2 → ℝ) :
    AnalyticAt ℝ (polyVectorField J n φ) X := by
  rw [polyVectorField_def]
  exact ((mulVecCLM J).analyticAt X).add (analyticAt_polyNonlinearity n φ X)

/-! ### 2. Polynomial Coordinate Transformation -/

/-- Nonlinear polynomial part $\mathcal{G}(X) = \sum_{k=2}^{m} \Theta_k \Lambda_k(U, V)$
of a polynomial coordinate transformation (`\label{26}`). -/
def polyNonlinearPart (m : ℕ) (Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ)
    (X : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ∑ k ∈ Finset.Icc 2 m, (Θ k).mulVec (monomialVec k (X 0) (X 1))

theorem polyNonlinearPart_def (m : ℕ) (Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ) :
    polyNonlinearPart m Θ =
      fun X ↦ ∑ k ∈ Finset.Icc 2 m, (Θ k).mulVec (monomialVec k (X 0) (X 1)) := by rfl

@[simp] theorem polyNonlinearPart_apply (m : ℕ)
    (Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ) (X : Fin 2 → ℝ) :
    polyNonlinearPart m Θ X =
      ∑ k ∈ Finset.Icc 2 m, (Θ k).mulVec (monomialVec k (X 0) (X 1)) := by rfl

/-- The nonlinear part of the coordinate transformation vanishes at the origin. -/
theorem polyNonlinearPart_zero (m : ℕ) (Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ) :
    polyNonlinearPart m Θ 0 = 0 :=
  polyNonlinearity_zero m Θ

/-- Smoothness of $\mathcal{G}$ of class $C^\infty$. -/
theorem contDiff_polyNonlinearPart (m : ℕ)
    (Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ) :
    ContDiff ℝ ⊤ (polyNonlinearPart m Θ) :=
  contDiff_polyNonlinearity m Θ

/-- Real-analyticity of $\mathcal{G}$ at every point. -/
theorem analyticAt_polyNonlinearPart (m : ℕ)
    (Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ) (X : Fin 2 → ℝ) :
    AnalyticAt ℝ (polyNonlinearPart m Θ) X :=
  analyticAt_polyNonlinearity m Θ X

/-- Polynomial coordinate transformation $\mathcal{H}(X) = \Gamma X + \mathcal{G}(X)$
(`\label{25}`). -/
def polyCoordMap (Γ : Matrix (Fin 2) (Fin 2) ℝ) (m : ℕ)
    (Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ) (X : Fin 2 → ℝ) : Fin 2 → ℝ :=
  Γ.mulVec X + polyNonlinearPart m Θ X

theorem polyCoordMap_def (Γ : Matrix (Fin 2) (Fin 2) ℝ) (m : ℕ)
    (Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ) :
    polyCoordMap Γ m Θ = fun X ↦ Γ.mulVec X + polyNonlinearPart m Θ X := by rfl

@[simp] theorem polyCoordMap_apply (Γ : Matrix (Fin 2) (Fin 2) ℝ) (m : ℕ)
    (Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ) (X : Fin 2 → ℝ) :
    polyCoordMap Γ m Θ X = Γ.mulVec X + polyNonlinearPart m Θ X := by rfl

/-- The polynomial coordinate map fixes the origin: $\mathcal{H}(0) = 0$. -/
theorem polyCoordMap_zero (Γ : Matrix (Fin 2) (Fin 2) ℝ) (m : ℕ)
    (Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ) :
    polyCoordMap Γ m Θ 0 = 0 :=
  polyVectorField_zero Γ m Θ

/-- Smoothness of $\mathcal{H}$ of class $C^\infty$. -/
theorem contDiff_polyCoordMap (Γ : Matrix (Fin 2) (Fin 2) ℝ) (m : ℕ)
    (Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ) :
    ContDiff ℝ ⊤ (polyCoordMap Γ m Θ) :=
  contDiff_polyVectorField Γ m Θ

/-- Real-analyticity of $\mathcal{H}$ at every point. -/
theorem analyticAt_polyCoordMap (Γ : Matrix (Fin 2) (Fin 2) ℝ) (m : ℕ)
    (Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ) (X : Fin 2 → ℝ) :
    AnalyticAt ℝ (polyCoordMap Γ m Θ) X :=
  analyticAt_polyVectorField Γ m Θ X

/-- Explicit Fréchet derivative action of the polynomial nonlinear part $\mathcal{G}(X)$
on a tangent vector `w : Fin 2 → ℝ`. -/
theorem fderiv_polyNonlinearPart_apply (m : ℕ)
    (Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ) (X w : Fin 2 → ℝ) :
    fderiv ℝ (polyNonlinearPart m Θ) X w =
      ∑ k ∈ Finset.Ico 1 m,
        (Θ (k + 1)).mulVec
          (w 0 • (diffMatU (k + 1)).mulVec (monomialVec k (X 0) (X 1)) +
            w 1 • (diffMatV (k + 1)).mulVec (monomialVec k (X 0) (X 1))) := by
  have hsum : HasFDerivAt (polyNonlinearPart m Θ)
      (∑ k ∈ Finset.Icc 2 m,
        (mulVecCLM (Θ k)).comp
          (fderiv ℝ (fun p : Fin 2 → ℝ ↦ monomialVec k (p 0) (p 1)) X)) X := by
    have heq : polyNonlinearPart m Θ =
        fun p ↦ ∑ k ∈ Finset.Icc 2 m, (mulVecCLM (Θ k)) (monomialVec k (p 0) (p 1)) := by
      ext p i; simp [polyNonlinearPart_apply, mulVecCLM_apply]
    rw [heq]
    refine HasFDerivAt.fun_sum fun k _ ↦ ?_
    have hd : DifferentiableAt ℝ (fun p : Fin 2 → ℝ ↦ monomialVec k (p 0) (p 1)) X :=
      (contDiff_monomialVec k).differentiable (by simp) X
    exact (mulVecCLM (Θ k)).hasFDerivAt.comp X hd.hasFDerivAt
  rw [hsum.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply, mulVecCLM_apply]
  refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    simp only [Finset.mem_Ico]
    omega
  · intro k₁ hk₁ k₂ hk₂ h
    simp only [Finset.mem_Icc] at hk₁ hk₂
    omega
  · intro k hk
    simp only [Finset.mem_Ico] at hk
    exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel, fderiv_monomialVec_apply k' X w]

/-- Fréchet derivative action of $\mathcal{H}(X) = \Gamma X + \mathcal{G}(X)$ at any point `X`. -/
theorem fderiv_polyCoordMap_apply (Γ : Matrix (Fin 2) (Fin 2) ℝ) (m : ℕ)
    (Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ) (X w : Fin 2 → ℝ) :
    fderiv ℝ (polyCoordMap Γ m Θ) X w =
      Γ.mulVec w + fderiv ℝ (polyNonlinearPart m Θ) X w := by
  have h1 : HasFDerivAt (fun p : Fin 2 → ℝ ↦ Γ.mulVec p) (mulVecCLM Γ) X :=
    (mulVecCLM Γ).hasFDerivAt
  have h2 : HasFDerivAt (polyNonlinearPart m Θ) (fderiv ℝ (polyNonlinearPart m Θ) X) X :=
    ((contDiff_polyNonlinearPart m Θ).differentiable (by simp) X).hasFDerivAt
  have htot : HasFDerivAt (polyCoordMap Γ m Θ)
      (mulVecCLM Γ + fderiv ℝ (polyNonlinearPart m Θ) X) X := by
    rw [polyCoordMap_def]
    exact h1.add h2
  rw [htot.fderiv, add_apply, mulVecCLM_apply]

/-- Fréchet derivative of $\mathcal{H}(X) = \Gamma X + \mathcal{G}(X)$ at the origin equals
multiplication by $\Gamma$. -/
theorem fderiv_polyCoordMap_zero (Γ : Matrix (Fin 2) (Fin 2) ℝ) (m : ℕ)
    (Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ) :
    fderiv ℝ (polyCoordMap Γ m Θ) 0 = LinearMap.toContinuousLinearMap (Matrix.toLin' Γ) := by
  ext w i
  rw [fderiv_polyCoordMap_apply, fderiv_polyNonlinearPart_apply]
  have hsum0 :
      ∑ k ∈ Finset.Ico 1 m,
        (Θ (k + 1)).mulVec
          (w 0 • (diffMatU (k + 1)).mulVec (monomialVec k 0 0) +
            w 1 • (diffMatV (k + 1)).mulVec (monomialVec k 0 0)) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    simp [monomialVec_zero_zero hk1]
  simp only [Pi.zero_apply]
  rw [hsum0, add_zero]
  rfl

/-- Strict Fréchet differentiability of $\mathcal{H}(X) = \Gamma X + \mathcal{G}(X)$ at the
origin, with derivative given by the linear map $X \mapsto \Gamma X$. -/
theorem hasStrictFDerivAt_polyCoordMap_zero (Γ : Matrix (Fin 2) (Fin 2) ℝ) (m : ℕ)
    (Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ) :
    HasStrictFDerivAt (polyCoordMap Γ m Θ)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' Γ)) 0 := by
  have hs := (analyticAt_polyCoordMap Γ m Θ 0).hasStrictFDerivAt
  rwa [fderiv_polyCoordMap_zero] at hs

/-! ### 3. Concordance Condition -/

/-- Concordance condition $J^T (\Gamma_0) = \Gamma_1$ between the linear part $\Gamma$ of
$\mathcal{H}$ and the Jacobian $J$ (`\label{34}`). -/
def IsConcordant (J Γ : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  Jᵀ.mulVec (Γ 0) = Γ 1

@[simp] theorem isConcordant_iff (J Γ : Matrix (Fin 2) (Fin 2) ℝ) :
    IsConcordant J Γ ↔ Jᵀ.mulVec (Γ 0) = Γ 1 := Iff.rfl

/-- First basis matrix $\Gamma_1$ for the two-dimensional space of concordant matrices. -/
def concordantBasis1 (J : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![J 0 0, J 0 1]]

theorem concordantBasis1_def (J : Matrix (Fin 2) (Fin 2) ℝ) :
    concordantBasis1 J = Matrix.of ![![1, 0], ![J 0 0, J 0 1]] := by rfl

@[simp] theorem concordantBasis1_apply (J : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    concordantBasis1 J i j = ![![1, 0], ![J 0 0, J 0 1]] i j := by rfl

/-- Second basis matrix $\Gamma_2$ for the two-dimensional space of concordant matrices. -/
def concordantBasis2 (J : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![J 1 0, J 1 1]]

theorem concordantBasis2_def (J : Matrix (Fin 2) (Fin 2) ℝ) :
    concordantBasis2 J = Matrix.of ![![0, 1], ![J 1 0, J 1 1]] := by rfl

@[simp] theorem concordantBasis2_apply (J : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    concordantBasis2 J i j = ![![0, 1], ![J 1 0, J 1 1]] i j := by rfl

/-- A $2 \times 2$ matrix $\Gamma$ is concordant with $J$ if and only if it is the linear
combination $\Gamma = \Gamma_{00} \Gamma_1 + \Gamma_{01} \Gamma_2$. -/
theorem isConcordant_iff_eq_linComb (J Γ : Matrix (Fin 2) (Fin 2) ℝ) :
    IsConcordant J Γ ↔ Γ = Γ 0 0 • concordantBasis1 J + Γ 0 1 • concordantBasis2 J := by
  rw [isConcordant_iff]
  constructor
  · intro h
    ext i j
    have h0 := congrFun h 0; have h1 := congrFun h 1
    simp only [mulVec, dotProduct, transpose_apply, Fin.sum_univ_two] at h0 h1
    fin_cases i <;> fin_cases j <;> simp [h0.symm, h1.symm] <;> ring
  · intro h
    rw [h]
    ext j
    fin_cases j <;>
      simp [mulVec, dotProduct, transpose_apply, Fin.sum_univ_two, concordantBasis1_apply,
        concordantBasis2_apply] <;>
      ring

/-- Concordance is equivalent to the first-row compatibility identity
$\Pi_1(\Gamma J X) = \Pi_2(\Gamma X)$ for all $X \in \mathbb{R}^2$. -/
theorem isConcordant_iff_mul_row_zero (J Γ : Matrix (Fin 2) (Fin 2) ℝ) :
    IsConcordant J Γ ↔ ∀ X : Fin 2 → ℝ, ((Γ * J).mulVec X) 0 = (Γ.mulVec X) 1 := by
  rw [isConcordant_iff]
  constructor
  · intro h X
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [mulVec, dotProduct, transpose_apply, Fin.sum_univ_two] at h0 h1
    simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply]
    linear_combination X 0 * h0 + X 1 * h1
  · intro h
    ext j
    fin_cases j
    · have hx := h ![1, 0]
      simp only [Fin.zero_eta, mulVec, dotProduct, transpose_apply, Fin.sum_univ_two,
        Matrix.mul_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hx ⊢
      linarith
    · have hx := h ![0, 1]
      simp only [Fin.mk_one, mulVec, dotProduct, transpose_apply, Fin.sum_univ_two,
        Matrix.mul_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hx ⊢
      linarith

/-- If $\Gamma$ is concordant with $J$ and nonsingular, then $\Gamma J \Gamma^{-1}$ is the
companion matrix $\begin{pmatrix} 0 & 1 \\ -\det J & \mathrm{tr}\, J \end{pmatrix}$. -/
theorem concordant_conj_eq_companion {J Γ : Matrix (Fin 2) (Fin 2) ℝ}
    (hconc : IsConcordant J Γ) (hΓ : Γ.det ≠ 0) :
    Γ * J * Γ⁻¹ = Matrix.of ![![0, 1], ![-J.det, J.trace]] := by
  have hmul : Γ * J = Matrix.of ![![0, 1], ![-J.det, J.trace]] * Γ := by
    rw [isConcordant_iff] at hconc
    have h0 := congrFun hconc 0
    have h1 := congrFun hconc 1
    simp only [mulVec, dotProduct, transpose_apply, Fin.sum_univ_two] at h0 h1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, det_fin_two, trace_fin_two]
    · linarith
    · linarith
    · rw [← h0, ← h1]; ring
    · rw [← h0, ← h1]; ring
  calc Γ * J * Γ⁻¹
      = Matrix.of ![![0, 1], ![-J.det, J.trace]] * Γ * Γ⁻¹ := by rw [hmul]
    _ = Matrix.of ![![0, 1], ![-J.det, J.trace]] * (Γ * Γ⁻¹) := Matrix.mul_assoc _ _ _
    _ = Matrix.of ![![0, 1], ![-J.det, J.trace]] * 1 := by
        rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hΓ)]
    _ = Matrix.of ![![0, 1], ![-J.det, J.trace]] := Matrix.mul_one _

/-- Second-row linear term $\Pi_2(\Gamma J \Gamma^{-1} Y) = \tau Y_1 - \delta Y_0$ in
\eqref{zdotdot}. -/
theorem concordant_conj_mulVec_one {J Γ : Matrix (Fin 2) (Fin 2) ℝ}
    (hconc : IsConcordant J Γ) (hΓ : Γ.det ≠ 0) (Y : Fin 2 → ℝ) :
    ((Γ * J * Γ⁻¹).mulVec Y) 1 = J.trace * Y 1 - J.det * Y 0 := by
  rw [concordant_conj_eq_companion hconc hΓ]
  simp only [mulVec, dotProduct, Fin.sum_univ_two, of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

/-! ### 4. Second-Order Reduction Condition -/

/-- Second-order reduction condition \eqref{33}: the directional derivative of the first
component $\Pi_1 \mathcal{H}$ along $\mathcal{F}$ equals $\Pi_2 \mathcal{H}$. -/
def SatisfiesSecondOrderCond (F H : (Fin 2 → ℝ) → (Fin 2 → ℝ)) : Prop :=
  ∀ X : Fin 2 → ℝ, fderiv ℝ (fun p ↦ H p 0) X (F X) = H X 1

@[simp] theorem satisfiesSecondOrderCond_iff (F H : (Fin 2 → ℝ) → (Fin 2 → ℝ)) :
    SatisfiesSecondOrderCond F H ↔
      ∀ X : Fin 2 → ℝ, fderiv ℝ (fun p ↦ H p 0) X (F X) = H X 1 := Iff.rfl

/-- Along any differentiable trajectory $\dot{X} = \mathcal{F}(X)$, the reduction condition
\eqref{33} gives $\frac{d}{dt}(\Pi_1 \mathcal{H}(X(t))) = \Pi_2 \mathcal{H}(X(t))$. -/
theorem hasDerivAt_comp_zero_of_secondOrderCond {F H : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {X : ℝ → Fin 2 → ℝ} {t : ℝ} (hX : HasDerivAt X (F (X t)) t)
    (hH : DifferentiableAt ℝ H (X t)) (hcond : SatisfiesSecondOrderCond F H) :
    HasDerivAt (fun s ↦ H (X s) 0) (H (X t) 1) t := by
  have hH0 : DifferentiableAt ℝ (fun p ↦ H p 0) (X t) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).differentiableAt).comp
      (X t) hH
  have hcomp : HasDerivAt (fun s ↦ H (X s) 0)
      (fderiv ℝ (fun p ↦ H p 0) (X t) (F (X t))) t :=
    hH0.hasFDerivAt.comp_hasDerivAt t hX
  rwa [hcond (X t)] at hcomp

private lemma fderiv_polyCoordMap_zero_coord (Γ : Matrix (Fin 2) (Fin 2) ℝ) (m : ℕ)
    (Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ) (X w : Fin 2 → ℝ) :
    fderiv ℝ (fun p ↦ polyCoordMap Γ m Θ p 0) X w =
      (Γ.mulVec w) 0 + fderiv ℝ (fun p ↦ polyNonlinearPart m Θ p 0) X w := by
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  have h1 : HasFDerivAt (fun p : Fin 2 → ℝ ↦ (Γ.mulVec p) 0) (p0.comp (mulVecCLM Γ)) X :=
    (p0.comp (mulVecCLM Γ)).hasFDerivAt
  have h2 : HasFDerivAt (fun p ↦ polyNonlinearPart m Θ p 0)
      (fderiv ℝ (fun p ↦ polyNonlinearPart m Θ p 0) X) X :=
    (p0.differentiableAt.comp X
      ((contDiff_polyNonlinearPart m Θ).differentiable (by simp) X)).hasFDerivAt
  have hsum : HasFDerivAt (fun p ↦ polyCoordMap Γ m Θ p 0)
      (p0.comp (mulVecCLM Γ) + fderiv ℝ (fun p ↦ polyNonlinearPart m Θ p 0) X) X := by
    have heq : (fun p ↦ polyCoordMap Γ m Θ p 0) =
        fun p ↦ (Γ.mulVec p) 0 + polyNonlinearPart m Θ p 0 := by
      ext p; simp [polyCoordMap_apply]
    rw [heq]
    exact h1.add h2
  rw [hsum.fderiv]
  rfl

/-- Equivalent formulation \eqref{PsiPhi} of the second-order reduction condition \eqref{33}
under concordance \eqref{34}:
$\overline{\psi}(X) = \Pi_1(\Gamma \Psi(X)) + \nabla \overline{\varphi}(X) \cdot \mathcal{F}(X)$.
-/
theorem polyCoordMap_secondOrderCond_psi_eq {J Γ : Matrix (Fin 2) (Fin 2) ℝ}
    {n m : ℕ} {φ Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ}
    (hconc : IsConcordant J Γ)
    (hcond : SatisfiesSecondOrderCond (polyVectorField J n φ) (polyCoordMap Γ m Θ))
    (X : Fin 2 → ℝ) :
    polyNonlinearPart m Θ X 1 =
      (Γ.mulVec (polyNonlinearity n φ X)) 0 +
        fderiv ℝ (fun p ↦ polyNonlinearPart m Θ p 0) X (polyVectorField J n φ X) := by
  have hX := hcond X
  rw [fderiv_polyCoordMap_zero_coord, polyVectorField_apply, mulVec_add, Pi.add_apply,
    mulVec_mulVec, (isConcordant_iff_mul_row_zero J Γ).mp hconc X,
    polyCoordMap_apply, Pi.add_apply] at hX
  rw [polyVectorField_apply]
  linarith

/-! ### 5. Shift-Composition Matrices and Homogeneous Linear System -/

/-- Shift-composition matrix
$T_{i, j, k+1} = \sum_{l=0}^{j} M_{i, l} \widecheck{S}_{k, l} \widehat{S}_{k+l, j-l}
\in \mathcal{M}_{(k+1) \times (j+k+1)}(\mathbb{R})$ (`\label{TermA}`, `\label{TermB}`). -/
def shiftCompMat {j : ℕ} (M : Matrix (Fin 2) (Fin (j + 1)) ℝ) (i : Fin 2) (k : ℕ) :
    Matrix (Fin (k + 1)) (Fin (j + k + 1)) ℝ :=
  ∑ l : Fin (j + 1),
    M i l •
      ((shiftDown k l.val * shiftUp (k + l.val) (j - l.val)).submatrix id
        (Fin.cast (by omega)))

theorem shiftCompMat_def {j : ℕ} (M : Matrix (Fin 2) (Fin (j + 1)) ℝ) (i : Fin 2) (k : ℕ) :
    shiftCompMat M i k =
      ∑ l : Fin (j + 1),
        M i l •
          ((shiftDown k l.val * shiftUp (k + l.val) (j - l.val)).submatrix id
            (Fin.cast (by omega))) := by rfl

private lemma shiftDown_mul_shiftUp_apply (k j : ℕ) (l : Fin (j + 1))
    (r : Fin (k + 1)) (c : Fin (j + k + 1)) :
    (shiftDown k l.val * shiftUp (k + l.val) (j - l.val)) r (Fin.cast (by omega) c) =
      if c.val = l.val + r.val then 1 else 0 := by
  simp only [Matrix.mul_apply, shiftDown_apply, shiftUp_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single ⟨l.val + r.val, by omega⟩]
  · simp
  · intro s _ hs
    have hne : s.val ≠ l.val + r.val := fun h ↦ hs (Fin.ext h)
    simp [hne]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

@[simp] theorem shiftCompMat_apply {j : ℕ} (M : Matrix (Fin 2) (Fin (j + 1)) ℝ) (i : Fin 2)
    (k : ℕ) (r : Fin (k + 1)) (c : Fin (j + k + 1)) :
    shiftCompMat M i k r c =
      ∑ l : Fin (j + 1), if c.val = l.val + r.val then M i l else 0 := by
  rw [shiftCompMat_def, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.smul_apply, Matrix.submatrix_apply, id_eq, smul_eq_mul, shiftDown_mul_shiftUp_apply]
  split_ifs <;> ring

/-- Fundamental multiplication identity for $T_{i,j,k+1}$:
$(M \Lambda_j(U, V))_i \Lambda_k(U, V) = T_{i, j, k+1} \Lambda_{j+k}(U, V)$. -/
theorem shiftCompMat_mulVec_monomialVec {j : ℕ} (M : Matrix (Fin 2) (Fin (j + 1)) ℝ)
    (i : Fin 2) (k : ℕ) (U V : ℝ) :
    (M.mulVec (monomialVec j U V)) i • monomialVec k U V =
      (shiftCompMat M i k).mulVec (monomialVec (j + k) U V) := by
  ext r
  simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, shiftCompMat_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_eq_single ⟨l.val + r.val, by omega⟩]
  · simp only [↓reduceIte, monomialVec_apply]
    have hsub : j + k - (l.val + r.val) = (j - l.val) + (k - r.val) := by omega
    rw [hsub, pow_add, pow_add]
    ring
  · intro c _ hc
    have hne : c.val ≠ l.val + r.val := fun h ↦ hc (Fin.ext h)
    simp [hne]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Extended vector-field coefficient matrix $\varphi_j$ with $\varphi_1 = J$
(Section 1.1, proof of Proposition `\ref{PolyH}`). -/
def flowCoeff (J : Matrix (Fin 2) (Fin 2) ℝ)
    (φ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ) (j : ℕ) :
    Matrix (Fin 2) (Fin (j + 1)) ℝ :=
  if h : j = 1 then J.submatrix id (Fin.cast (by omega)) else φ j

theorem flowCoeff_def (J : Matrix (Fin 2) (Fin 2) ℝ)
    (φ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ) (j : ℕ) :
    flowCoeff J φ j =
      if h : j = 1 then J.submatrix id (Fin.cast (by omega)) else φ j := by rfl

@[simp] theorem flowCoeff_one (J : Matrix (Fin 2) (Fin 2) ℝ)
    (φ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ) :
    flowCoeff J φ 1 = J := by
  rw [flowCoeff_def]
  ext i r
  simp

@[simp] theorem flowCoeff_of_ne_one (J : Matrix (Fin 2) (Fin 2) ℝ)
    (φ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ) {j : ℕ} (hj : j ≠ 1) :
    flowCoeff J φ j = φ j := by
  simp [flowCoeff_def, hj]

/-- Unknown coefficient space for a concordant degree-$m$ polynomial coordinate transformation
$\mathcal{H}(X) = (a \Gamma_1 + b \Gamma_2) X + \sum_{l=2}^m \Theta_l \Lambda_l(U, V)$. -/
abbrev PolyCoeffSpace (m : ℕ) :=
  (Fin 2 → ℝ) × ((l : Finset.Icc 2 m) → Fin 2 → Fin (l.val + 1) → ℝ)

/-- Codomain space of equations \eqref{mpn} indexed by homogeneous degrees
$2 \le k \le m + n - 1$. -/
abbrev ReductionEqSpace (n m : ℕ) :=
  (k : Finset.Icc 2 (m + n - 1)) → Fin (k.val + 1) → ℝ

private lemma sum_Icc_two_polyCoeff {m : ℕ} (hm : 1 ≤ m) :
    2 + ∑ l ∈ Finset.Icc 2 m, 2 * (l + 1) = m ^ 2 + 3 * m - 2 := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hge : 2 ≤ m ^ 2 + 3 * m := by nlinarith
    have hge' : 2 ≤ (m + 1) ^ 2 + 3 * (m + 1) := by nlinarith
    zify [hge, hge'] at ih ⊢; linarith

/-- Dimension of the unknown space `PolyCoeffSpace m`: $m^2 + 3m - 2$ for $m \ge 1$. -/
theorem finrank_polyCoeffSpace {m : ℕ} (hm : 1 ≤ m) :
    Module.finrank ℝ (PolyCoeffSpace m) = m ^ 2 + 3 * m - 2 := by
  rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype]
  simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one, Module.finrank_pi_fintype]
  rw [Finset.sum_coe_sort (Finset.Icc 2 m) (fun l ↦ 2 * (l + 1))]
  exact sum_Icc_two_polyCoeff hm

private lemma two_mul_sum_Icc_two {N : ℕ} (hN : 2 ≤ N) :
    2 * ∑ k ∈ Finset.Icc 2 N, (k + 1) = (N + 1) * (N + 2) - 6 := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    have hIcc : Finset.Icc 2 (N + 1) = insert (N + 1) (Finset.Icc 2 N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), mul_add, ih]
    have hge : 6 ≤ (N + 1) * (N + 2) := by nlinarith
    have hge' : 6 ≤ (N + 1 + 1) * (N + 1 + 2) := by nlinarith
    zify [hge, hge']; ring

/-- Dimension of the equation space `ReductionEqSpace n m`:
$\frac{m^2 + (2n + 1)m + n(n + 1) - 6}{2}$ for $n \ge 2$ and $m \ge 1$. -/
theorem finrank_reductionEqSpace {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    Module.finrank ℝ (ReductionEqSpace n m) =
      (m ^ 2 + (2 * n + 1) * m + n * (n + 1) - 6) / 2 := by
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]
  rw [Finset.sum_coe_sort (Finset.Icc 2 (m + n - 1)) (fun k ↦ k + 1)]
  have h2 := two_mul_sum_Icc_two (N := m + n - 1) (by omega)
  have hprod :
      (m + n - 1 + 1) * (m + n - 1 + 2) = m ^ 2 + (2 * n + 1) * m + n * (n + 1) := by
    rw [show m + n - 1 + 1 = m + n by omega, show m + n - 1 + 2 = m + n + 1 by omega]; ring
  rw [hprod] at h2; omega

/-- Linear matrix $\Gamma = a \Gamma_1 + b \Gamma_2$ associated with `v : PolyCoeffSpace m`. -/
def polyCoordGammaOfCoeff (J : Matrix (Fin 2) (Fin 2) ℝ) {m : ℕ} (v : PolyCoeffSpace m) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  v.1 0 • concordantBasis1 J + v.1 1 • concordantBasis2 J

theorem polyCoordGammaOfCoeff_def (J : Matrix (Fin 2) (Fin 2) ℝ) {m : ℕ}
    (v : PolyCoeffSpace m) :
    polyCoordGammaOfCoeff J v = v.1 0 • concordantBasis1 J + v.1 1 • concordantBasis2 J := by rfl

/-- The first row of `polyCoordGammaOfCoeff J v` equals `v.1`. -/
@[simp] theorem polyCoordGammaOfCoeff_row_zero (J : Matrix (Fin 2) (Fin 2) ℝ) {m : ℕ}
    (v : PolyCoeffSpace m) :
    polyCoordGammaOfCoeff J v 0 = v.1 := by
  ext j; fin_cases j <;> simp [polyCoordGammaOfCoeff_def]

/-- `polyCoordGammaOfCoeff J v` automatically satisfies the concordance condition \eqref{34}. -/
theorem isConcordant_polyCoordGammaOfCoeff (J : Matrix (Fin 2) (Fin 2) ℝ) {m : ℕ}
    (v : PolyCoeffSpace m) :
    IsConcordant J (polyCoordGammaOfCoeff J v) := by
  rw [isConcordant_iff_eq_linComb]; simp [polyCoordGammaOfCoeff_def]

/-- Nonlinear coefficient family $\Theta_k$ associated with `v : PolyCoeffSpace m`. -/
def polyCoordThetaOfCoeff {m : ℕ} (v : PolyCoeffSpace m) (k : ℕ) :
    Matrix (Fin 2) (Fin (k + 1)) ℝ :=
  if hk : k ∈ Finset.Icc 2 m then Matrix.of (v.2 ⟨k, hk⟩) else 0

theorem polyCoordThetaOfCoeff_def {m : ℕ} (v : PolyCoeffSpace m) :
    polyCoordThetaOfCoeff v =
      fun k ↦ if hk : k ∈ Finset.Icc 2 m then Matrix.of (v.2 ⟨k, hk⟩) else 0 := by rfl

@[simp] theorem polyCoordThetaOfCoeff_apply {m : ℕ} (v : PolyCoeffSpace m) (k : ℕ) :
    polyCoordThetaOfCoeff v k =
      if hk : k ∈ Finset.Icc 2 m then Matrix.of (v.2 ⟨k, hk⟩) else 0 := by rfl

private lemma flowCoeff_one_mulVec (J : Matrix (Fin 2) (Fin 2) ℝ)
    (φ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ) (X : Fin 2 → ℝ) :
    (flowCoeff J φ 1).mulVec (monomialVec 1 (X 0) (X 1)) = J.mulVec X := by
  rw [flowCoeff_one]; ext i
  simp only [mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one,
    monomialVec_apply, Fin.val_zero, Fin.val_one, Nat.sub_zero, Nat.sub_self, pow_one, pow_zero,
    mul_one, one_mul, add_zero]

private lemma sum_flowCoeff_eq_polyVectorField (J : Matrix (Fin 2) (Fin 2) ℝ) {n : ℕ}
    (hn : 2 ≤ n) (φ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ) (X : Fin 2 → ℝ) :
    ∑ j ∈ Finset.Icc 1 n, (flowCoeff J φ j).mulVec (monomialVec j (X 0) (X 1)) =
      polyVectorField J n φ X := by
  have hIcc : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp), flowCoeff_one_mulVec, polyVectorField_apply,
    polyNonlinearity_apply]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 : j ≠ 1 := by have := (Finset.mem_Icc.mp hj).1; omega
  rw [flowCoeff_of_ne_one J φ hj1]

private def reductionDerivSummand (J : Matrix (Fin 2) (Fin 2) ℝ)
    (φ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ) {n m : ℕ}
    (k : Finset.Icc 2 (m + n - 1)) (l : Finset.Icc 2 m) (j : ℕ)
    (w : Fin (l.val + 1) → ℝ) : Fin (k.val + 1) → ℝ :=
  if h : j + (l.val - 1) = k.val then
    reindexVec (congrArg (· + 1) h)
      ((shiftCompMat (flowCoeff J φ j) 0 (l.val - 1))ᵀ.mulVec
        (reindexVec (by have := (Finset.mem_Icc.mp l.property).1; omega)
          ((diffMatU l.val)ᵀ.mulVec w)) +
      (shiftCompMat (flowCoeff J φ j) 1 (l.val - 1))ᵀ.mulVec
        (reindexVec (by have := (Finset.mem_Icc.mp l.property).1; omega)
          ((diffMatV l.val)ᵀ.mulVec w)))
  else 0

private lemma reductionDerivSummand_add (J : Matrix (Fin 2) (Fin 2) ℝ)
    (φ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ) {n m : ℕ}
    (k : Finset.Icc 2 (m + n - 1)) (l : Finset.Icc 2 m) (j : ℕ)
    (w₁ w₂ : Fin (l.val + 1) → ℝ) :
    reductionDerivSummand J φ k l j (w₁ + w₂) =
      reductionDerivSummand J φ k l j w₁ + reductionDerivSummand J φ k l j w₂ := by
  ext r; simp only [reductionDerivSummand, Pi.add_apply]
  split_ifs
  · simp only [mulVec_add, reindexVec_add, Pi.add_apply]; ring
  · simp

private lemma reductionDerivSummand_smul (J : Matrix (Fin 2) (Fin 2) ℝ)
    (φ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ) {n m : ℕ}
    (k : Finset.Icc 2 (m + n - 1)) (l : Finset.Icc 2 m) (j : ℕ)
    (c : ℝ) (w : Fin (l.val + 1) → ℝ) :
    reductionDerivSummand J φ k l j (c • w) =
      c • reductionDerivSummand J φ k l j w := by
  ext r; simp only [reductionDerivSummand, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · simp only [mulVec_smul, reindexVec_smul, ← smul_add, Pi.smul_apply, smul_eq_mul]
  · simp

private def reductionTerm (J : Matrix (Fin 2) (Fin 2) ℝ) (n : ℕ)
    (φ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ) (m : ℕ)
    (v : PolyCoeffSpace m) (k : Finset.Icc 2 (m + n - 1)) : Fin (k.val + 1) → ℝ :=
  (if k.val ≤ n then (φ k.val)ᵀ.mulVec v.1 else 0) +
    (∑ l : Finset.Icc 2 m, ∑ j ∈ Finset.Icc 1 n, reductionDerivSummand J φ k l j (v.2 l 0)) -
    (if hkm : k.val ∈ Finset.Icc 2 m then v.2 ⟨k.val, hkm⟩ 1 else 0)

/-- Homogeneous linear map encoding equation \eqref{mpn} from `PolyCoeffSpace m` into
`ReductionEqSpace n m`. -/
def reductionLinearMap (J : Matrix (Fin 2) (Fin 2) ℝ) (n : ℕ)
    (φ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ) (m : ℕ) :
    PolyCoeffSpace m →ₗ[ℝ] ReductionEqSpace n m where
  toFun := reductionTerm J n φ m
  map_add' v₁ v₂ := by
    ext k r
    simp only [reductionTerm, Pi.add_apply, Pi.sub_apply, Prod.fst_add, Prod.snd_add]
    have h1 :
        (if k.val ≤ n then (φ k.val)ᵀ.mulVec (v₁.1 + v₂.1) else 0) r =
          (if k.val ≤ n then (φ k.val)ᵀ.mulVec v₁.1 else 0) r +
            (if k.val ≤ n then (φ k.val)ᵀ.mulVec v₂.1 else 0) r := by
      split_ifs <;> simp [mulVec_add]
    have h2 :
        (∑ l : Finset.Icc 2 m, ∑ j ∈ Finset.Icc 1 n,
            reductionDerivSummand J φ k l j (v₁.2 l 0 + v₂.2 l 0)) r =
          (∑ l : Finset.Icc 2 m, ∑ j ∈ Finset.Icc 1 n,
            reductionDerivSummand J φ k l j (v₁.2 l 0)) r +
          (∑ l : Finset.Icc 2 m, ∑ j ∈ Finset.Icc 1 n,
            reductionDerivSummand J φ k l j (v₂.2 l 0)) r := by
      simp only [Finset.sum_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [reductionDerivSummand_add, Pi.add_apply]
    have h3 :
        (if hkm : k.val ∈ Finset.Icc 2 m then v₁.2 ⟨k.val, hkm⟩ 1 + v₂.2 ⟨k.val, hkm⟩ 1
          else (0 : Fin (k.val + 1) → ℝ)) r =
          (if hkm : k.val ∈ Finset.Icc 2 m then v₁.2 ⟨k.val, hkm⟩ 1
            else (0 : Fin (k.val + 1) → ℝ)) r +
          (if hkm : k.val ∈ Finset.Icc 2 m then v₂.2 ⟨k.val, hkm⟩ 1
            else (0 : Fin (k.val + 1) → ℝ)) r := by
      split_ifs <;> simp
    linarith
  map_smul' c v := by
    ext k r
    simp only [reductionTerm, RingHom.id_apply, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have h1 :
        (if k.val ≤ n then (φ k.val)ᵀ.mulVec (c • v.1) else 0) r =
          c * (if k.val ≤ n then (φ k.val)ᵀ.mulVec v.1 else 0) r := by
      split_ifs <;> simp [mulVec_smul]
    have h2 :
        (∑ l : Finset.Icc 2 m, ∑ j ∈ Finset.Icc 1 n,
            reductionDerivSummand J φ k l j (c • v.2 l 0)) r =
          c * (∑ l : Finset.Icc 2 m, ∑ j ∈ Finset.Icc 1 n,
            reductionDerivSummand J φ k l j (v.2 l 0)) r := by
      simp only [Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [reductionDerivSummand_smul, Pi.smul_apply, smul_eq_mul]
    have h3 :
        (if hkm : k.val ∈ Finset.Icc 2 m then c • v.2 ⟨k.val, hkm⟩ 1
          else (0 : Fin (k.val + 1) → ℝ)) r =
          c * (if hkm : k.val ∈ Finset.Icc 2 m then v.2 ⟨k.val, hkm⟩ 1
            else (0 : Fin (k.val + 1) → ℝ)) r := by
      split_ifs <;> simp
    linarith

theorem reductionLinearMap_apply (J : Matrix (Fin 2) (Fin 2) ℝ) (n : ℕ)
    (φ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ) (m : ℕ)
    (v : PolyCoeffSpace m) (k : Finset.Icc 2 (m + n - 1)) :
    reductionLinearMap J n φ m v k =
      (if k.val ≤ n then (φ k.val)ᵀ.mulVec v.1 else 0) +
        (∑ l : Finset.Icc 2 m, ∑ j ∈ Finset.Icc 1 n,
          if h : j + (l.val - 1) = k.val then
            reindexVec (congrArg (· + 1) h)
              ((shiftCompMat (flowCoeff J φ j) 0 (l.val - 1))ᵀ.mulVec
                (reindexVec (by have := (Finset.mem_Icc.mp l.property).1; omega)
                  ((diffMatU l.val)ᵀ.mulVec (v.2 l 0))) +
              (shiftCompMat (flowCoeff J φ j) 1 (l.val - 1))ᵀ.mulVec
                (reindexVec (by have := (Finset.mem_Icc.mp l.property).1; omega)
                  ((diffMatV l.val)ᵀ.mulVec (v.2 l 0))))
          else 0) -
        (if hkm : k.val ∈ Finset.Icc 2 m then v.2 ⟨k.val, hkm⟩ 1 else 0) := by rfl

private lemma dotProduct_transpose_mulVec {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (x : Fin p → ℝ) (y : Fin q → ℝ) :
    dotProduct (Mᵀ.mulVec x) y = dotProduct x (M.mulVec y) := by
  simp only [dotProduct, mulVec, transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma sum_dotProduct_reductionLinearMap (J : Matrix (Fin 2) (Fin 2) ℝ) {n m : ℕ}
    (hn : 2 ≤ n) (hm : 1 ≤ m) (φ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ)
    (v : PolyCoeffSpace m) (X : Fin 2 → ℝ) :
    ∑ k : Finset.Icc 2 (m + n - 1),
      dotProduct (reductionLinearMap J n φ m v k) (monomialVec k.val (X 0) (X 1)) =
      (polyCoordGammaOfCoeff J v).mulVec (polyNonlinearity n φ X) 0 +
        fderiv ℝ (fun p ↦ polyNonlinearPart m (polyCoordThetaOfCoeff v) p 0) X
          (polyVectorField J n φ X) -
        polyNonlinearPart m (polyCoordThetaOfCoeff v) X 1 := by
  let Γ := polyCoordGammaOfCoeff J v
  let Θ := polyCoordThetaOfCoeff v
  let F := polyVectorField J n φ
  -- Split the sum into the three terms of equation \eqref{mpn}.
  have hsplit :
      ∑ k : Finset.Icc 2 (m + n - 1),
        dotProduct (reductionLinearMap J n φ m v k) (monomialVec k.val (X 0) (X 1)) =
      (∑ k : Finset.Icc 2 (m + n - 1),
        dotProduct (if k.val ≤ n then (φ k.val)ᵀ.mulVec v.1 else 0)
          (monomialVec k.val (X 0) (X 1))) +
      (∑ k : Finset.Icc 2 (m + n - 1),
        dotProduct
          (∑ l : Finset.Icc 2 m, ∑ j ∈ Finset.Icc 1 n, reductionDerivSummand J φ k l j (v.2 l 0))
          (monomialVec k.val (X 0) (X 1))) -
      (∑ k : Finset.Icc 2 (m + n - 1),
        dotProduct (if hkm : k.val ∈ Finset.Icc 2 m then v.2 ⟨k.val, hkm⟩ 1 else 0)
          (monomialVec k.val (X 0) (X 1))) := by
    simp only [reductionLinearMap_apply, reductionDerivSummand, sub_dotProduct, add_dotProduct,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hsplit]
  -- Term 1: linear part Γ applied to Ψ(X), row 0.
  have hT1 :
      ∑ k : Finset.Icc 2 (m + n - 1),
        dotProduct (if k.val ≤ n then (φ k.val)ᵀ.mulVec v.1 else 0)
          (monomialVec k.val (X 0) (X 1)) =
      (Γ.mulVec (polyNonlinearity n φ X)) 0 := by
    have hcoe := Finset.sum_coe_sort (Finset.Icc 2 (m + n - 1))
      (fun k ↦ dotProduct (if k ≤ n then (φ k)ᵀ.mulVec v.1 else 0)
        (monomialVec k (X 0) (X 1)))
    rw [hcoe]
    have hsub : Finset.Icc 2 n ⊆ Finset.Icc 2 (m + n - 1) :=
      Finset.Icc_subset_Icc_right (by omega)
    rw [← Finset.sum_subset hsub]
    · simp only [polyNonlinearity_apply, mulVec_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
      simp only [hkn, ↓reduceIte]
      rw [dotProduct_transpose_mulVec]
      change dotProduct v.1 ((φ k).mulVec (monomialVec k (X 0) (X 1))) =
        dotProduct (Γ 0) ((φ k).mulVec (monomialVec k (X 0) (X 1)))
      rw [show Γ 0 = v.1 from polyCoordGammaOfCoeff_row_zero J v]
    · intro k hk hnot
      have hgt : ¬ k ≤ n := fun hle ↦
        hnot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, hle⟩)
      simp [hgt]
  -- Term 3: nonlinear part G(X), row 1.
  have hT3 :
      ∑ k : Finset.Icc 2 (m + n - 1),
        dotProduct (if hkm : k.val ∈ Finset.Icc 2 m then v.2 ⟨k.val, hkm⟩ 1 else 0)
          (monomialVec k.val (X 0) (X 1)) =
      polyNonlinearPart m Θ X 1 := by
    have hcoe := Finset.sum_coe_sort (Finset.Icc 2 (m + n - 1))
      (fun k ↦ dotProduct (if hkm : k ∈ Finset.Icc 2 m then v.2 ⟨k, hkm⟩ 1 else 0)
        (monomialVec k (X 0) (X 1)))
    rw [hcoe]
    have hsub : Finset.Icc 2 m ⊆ Finset.Icc 2 (m + n - 1) :=
      Finset.Icc_subset_Icc_right (by omega)
    rw [← Finset.sum_subset hsub]
    · simp only [polyNonlinearPart_apply, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp [Θ, polyCoordThetaOfCoeff_apply, hk, mulVec]
    · intro k _ hnot
      simp [hnot]
  -- Term 2: directional derivative of G_0 along F(X).
  have hT2 :
      ∑ k : Finset.Icc 2 (m + n - 1),
        dotProduct
          (∑ l : Finset.Icc 2 m, ∑ j ∈ Finset.Icc 1 n, reductionDerivSummand J φ k l j (v.2 l 0))
          (monomialVec k.val (X 0) (X 1)) =
      fderiv ℝ (fun p ↦ polyNonlinearPart m Θ p 0) X (F X) := by
    simp only [sum_dotProduct]
    rw [Finset.sum_comm]
    have hswap :
        ∑ l : Finset.Icc 2 m, ∑ k : Finset.Icc 2 (m + n - 1), ∑ j ∈ Finset.Icc 1 n,
          dotProduct (reductionDerivSummand J φ k l j (v.2 l 0))
            (monomialVec k.val (X 0) (X 1)) =
        ∑ l : Finset.Icc 2 m, ∑ j ∈ Finset.Icc 1 n,
          (((flowCoeff J φ j).mulVec (monomialVec j (X 0) (X 1))) 0 *
              dotProduct (v.2 l 0) ((diffMatU l.val).mulVec
                (reindexVec (by have := (Finset.mem_Icc.mp l.property).1; omega)
                  (monomialVec (l.val - 1) (X 0) (X 1)))) +
            ((flowCoeff J φ j).mulVec (monomialVec j (X 0) (X 1))) 1 *
              dotProduct (v.2 l 0) ((diffMatV l.val).mulVec
                (reindexVec (by have := (Finset.mem_Icc.mp l.property).1; omega)
                  (monomialVec (l.val - 1) (X 0) (X 1))))) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hl_mem := Finset.mem_Icc.mp l.property
      have hj_mem := Finset.mem_Icc.mp hj
      have hk_mem : j + (l.val - 1) ∈ Finset.Icc 2 (m + n - 1) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [Finset.sum_eq_single ⟨j + (l.val - 1), hk_mem⟩]
      · simp only [reductionDerivSummand, ↓reduceDIte, dotProduct_reindexVec,
          reindexVec_monomialVec, add_dotProduct, dotProduct_transpose_mulVec]
        rw [← shiftCompMat_mulVec_monomialVec (flowCoeff J φ j) 0 (l.val - 1) (X 0) (X 1),
          ← shiftCompMat_mulVec_monomialVec (flowCoeff J φ j) 1 (l.val - 1) (X 0) (X 1),
          reindexVec_smul, reindexVec_smul, mulVec_smul, mulVec_smul,
          dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      · intro k _ hk_ne
        have hne : j + (l.val - 1) ≠ k.val := fun h ↦ hk_ne (Subtype.ext h.symm)
        simp [reductionDerivSummand, hne]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    rw [hswap]
    have hF0 :
        ∑ j ∈ Finset.Icc 1 n,
          ((flowCoeff J φ j).mulVec (monomialVec j (X 0) (X 1))) 0 = F X 0 := by
      rw [← Finset.sum_apply, sum_flowCoeff_eq_polyVectorField J hn φ X]
    have hF1 :
        ∑ j ∈ Finset.Icc 1 n,
          ((flowCoeff J φ j).mulVec (monomialVec j (X 0) (X 1))) 1 = F X 1 := by
      rw [← Finset.sum_apply, sum_flowCoeff_eq_polyVectorField J hn φ X]
    have hfactor :
        ∑ l : Finset.Icc 2 m, ∑ j ∈ Finset.Icc 1 n,
          (((flowCoeff J φ j).mulVec (monomialVec j (X 0) (X 1))) 0 *
              dotProduct (v.2 l 0) ((diffMatU l.val).mulVec
                (reindexVec (by have := (Finset.mem_Icc.mp l.property).1; omega)
                  (monomialVec (l.val - 1) (X 0) (X 1)))) +
            ((flowCoeff J φ j).mulVec (monomialVec j (X 0) (X 1))) 1 *
              dotProduct (v.2 l 0) ((diffMatV l.val).mulVec
                (reindexVec (by have := (Finset.mem_Icc.mp l.property).1; omega)
                  (monomialVec (l.val - 1) (X 0) (X 1))))) =
        ∑ k ∈ Finset.Ico 1 m,
          ((Θ (k + 1)).mulVec
            (F X 0 • (diffMatU (k + 1)).mulVec (monomialVec k (X 0) (X 1)) +
              F X 1 • (diffMatV (k + 1)).mulVec (monomialVec k (X 0) (X 1)))) 0 := by
      refine Finset.sum_bij (fun l _ ↦ l.val - 1) ?_ ?_ ?_ ?_
      · intro l _
        have := Finset.mem_Icc.mp l.property
        simp only [Finset.mem_Ico]; omega
      · intro l₁ _ l₂ _ h
        have h1 := Finset.mem_Icc.mp l₁.property
        have h2 := Finset.mem_Icc.mp l₂.property
        exact Subtype.ext (by omega)
      · intro k hk
        simp only [Finset.mem_Ico] at hk
        refine ⟨⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, Finset.mem_univ _, ?_⟩
        dsimp only; omega
      · intro l _
        rcases l with ⟨lval, hl_mem⟩
        have hl2 : 2 ≤ lval := (Finset.mem_Icc.mp hl_mem).1
        obtain ⟨k, rfl⟩ : ∃ k, lval = k + 1 := ⟨lval - 1, by omega⟩
        dsimp only
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hF0, hF1]
        change F X 0 * dotProduct (v.2 ⟨k + 1, hl_mem⟩ 0)
            ((diffMatU (k + 1)).mulVec (monomialVec k (X 0) (X 1))) +
          F X 1 * dotProduct (v.2 ⟨k + 1, hl_mem⟩ 0)
            ((diffMatV (k + 1)).mulVec (monomialVec k (X 0) (X 1))) =
          ((Θ (k + 1)).mulVec
            (F X 0 • (diffMatU (k + 1)).mulVec (monomialVec k (X 0) (X 1)) +
              F X 1 • (diffMatV (k + 1)).mulVec (monomialVec k (X 0) (X 1)))) 0
        simp only [Θ, polyCoordThetaOfCoeff_apply, hl_mem, ↓reduceDIte, mulVec, of_apply,
          dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [hfactor]
    let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
    have hcomp : HasFDerivAt (fun p ↦ polyNonlinearPart m Θ p 0)
        (p0.comp (fderiv ℝ (polyNonlinearPart m Θ) X)) X :=
      p0.hasFDerivAt.comp X
        ((contDiff_polyNonlinearPart m Θ).differentiable (by simp) X).hasFDerivAt
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
    change _ = (fderiv ℝ (polyNonlinearPart m Θ) X (F X)) 0
    rw [fderiv_polyNonlinearPart_apply]
    simp [Finset.sum_apply]
  rw [hT1, hT2, hT3]

/-- Every element of the kernel of `reductionLinearMap J n φ m` yields a polynomial coordinate
transformation satisfying the second-order reduction condition \eqref{33}. -/
theorem satisfiesSecondOrderCond_of_mem_ker_reductionLinearMap
    (J : Matrix (Fin 2) (Fin 2) ℝ) {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    (φ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ) {v : PolyCoeffSpace m}
    (hv : v ∈ LinearMap.ker (reductionLinearMap J n φ m)) :
    SatisfiesSecondOrderCond (polyVectorField J n φ)
      (polyCoordMap (polyCoordGammaOfCoeff J v) m (polyCoordThetaOfCoeff v)) := by
  intro X
  have hker : reductionLinearMap J n φ m v = 0 := LinearMap.mem_ker.mp hv
  have hzero :
      (polyCoordGammaOfCoeff J v).mulVec (polyNonlinearity n φ X) 0 +
        fderiv ℝ (fun p ↦ polyNonlinearPart m (polyCoordThetaOfCoeff v) p 0) X
          (polyVectorField J n φ X) -
        polyNonlinearPart m (polyCoordThetaOfCoeff v) X 1 = 0 := by
    rw [← sum_dotProduct_reductionLinearMap J hn hm φ v X]; simp [hker]
  rw [fderiv_polyCoordMap_zero_coord, polyVectorField_apply, mulVec_add, Pi.add_apply,
    mulVec_mulVec,
    (isConcordant_iff_mul_row_zero J (polyCoordGammaOfCoeff J v)).mp
      (isConcordant_polyCoordGammaOfCoeff J v) X,
    polyCoordMap_apply, Pi.add_apply]
  rw [polyVectorField_apply] at hzero
  linarith

private lemma coeff_eq_zero_of_sum_pow_eq_zero {d : ℕ} (c : Fin (d + 1) → ℝ)
    (h : ∀ x : ℝ, ∑ r : Fin (d + 1), c r * x ^ r.val = 0) :
    ∀ r : Fin (d + 1), c r = 0 := by
  let P : Polynomial ℝ := ∑ r : Fin (d + 1), Polynomial.C (c r) * Polynomial.X ^ r.val
  have hP0 : P = 0 := by
    apply Polynomial.funext; intro x
    have hev : Polynomial.eval x P = ∑ r : Fin (d + 1), c r * x ^ r.val := by
      change Polynomial.evalRingHom x P = _
      simp only [P, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
        Polynomial.eval_C, Polynomial.eval_X]
    rw [hev, Polynomial.eval_zero]; exact h x
  intro r
  have hcoeff := congrArg (Polynomial.lcoeff ℝ r.val) hP0
  simp only [P, map_sum, map_zero, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow] at hcoeff
  rw [Finset.sum_eq_single r] at hcoeff
  · simpa using hcoeff
  · intro s _ hs
    have hne : r.val ≠ s.val := fun heq ↦ hs (Fin.ext heq.symm)
    simp [hne]
  · intro hnot; exact (hnot (Finset.mem_univ _)).elim

/-- A nonzero coefficient vector `v : PolyCoeffSpace m` defines a non-identically-zero
polynomial map $\mathcal{H}$. -/
theorem polyCoordMap_of_coeff_ne_zero_of_ne_zero (J : Matrix (Fin 2) (Fin 2) ℝ) {m : ℕ}
    (hm : 1 ≤ m) {v : PolyCoeffSpace m} (hv : v ≠ 0) :
    ∃ X : Fin 2 → ℝ,
      polyCoordMap (polyCoordGammaOfCoeff J v) m (polyCoordThetaOfCoeff v) X ≠ 0 := by
  by_contra hall; push Not at hall; apply hv
  let Γ := polyCoordGammaOfCoeff J v
  let Θ := polyCoordThetaOfCoeff v
  have hdeg : ∀ (i : Fin 2) (s : ℝ),
      (Γ.mulVec ![1, s]) i = 0 ∧
        ∀ k ∈ Finset.Icc 2 m, ((Θ k).mulVec (monomialVec k 1 s)) i = 0 := by
    intro i s
    let c : Fin (m + 1) → ℝ := fun r ↦
      if r.val = 1 then (Γ.mulVec ![1, s]) i
      else if r.val ∈ Finset.Icc 2 m then ((Θ r.val).mulVec (monomialVec r.val 1 s)) i
      else 0
    have hsum : ∀ t : ℝ, ∑ r : Fin (m + 1), c r * t ^ r.val = 0 := by
      intro t
      have ht := congrFun (hall ![t, t * s]) i
      rw [polyCoordMap_apply, polyNonlinearPart_apply] at ht
      simp only [Pi.add_apply, Pi.zero_apply, Finset.sum_apply] at ht
      have hlin : (Γ.mulVec ![t, t * s]) i = (Γ.mulVec ![1, s]) i * t := by
        simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one]; ring
      have hnonlin :
          ∑ k ∈ Finset.Icc 2 m, ((Θ k).mulVec (monomialVec k t (t * s))) i =
            ∑ k ∈ Finset.Icc 2 m, ((Θ k).mulVec (monomialVec k 1 s)) i * t ^ k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hsm : monomialVec k t (t * s) = t ^ k • monomialVec k 1 s := by
          simpa using monomialVec_smul k t 1 s
        rw [hsm, mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
      have hreidx :
          ∑ r : Fin (m + 1), c r * t ^ r.val =
            (Γ.mulVec ![1, s]) i * t +
              ∑ k ∈ Finset.Icc 2 m, ((Θ k).mulVec (monomialVec k 1 s)) i * t ^ k := by
        rw [Fin.sum_univ_eq_sum_range (fun k ↦ (if k = 1 then (Γ.mulVec ![1, s]) i
          else if k ∈ Finset.Icc 2 m then ((Θ k).mulVec (monomialVec k 1 s)) i
          else 0) * t ^ k) (m + 1)]
        have hsplit : Finset.range (m + 1) = insert 0 (insert 1 (Finset.Icc 2 m)) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        have h0not : (0 : ℕ) ∉ Finset.Icc 2 m := by simp
        simp only [show (0 : ℕ) ≠ 1 by decide, ↓reduceIte, h0not, zero_mul, zero_add, pow_one]
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk1 : k ≠ 1 := by have := (Finset.mem_Icc.mp hk).1; omega
        simp [hk1, hk]
      rw [hreidx, ← hlin, ← hnonlin]; exact ht
    have hc0 := coeff_eq_zero_of_sum_pow_eq_zero c hsum
    refine ⟨by simpa [c] using hc0 ⟨1, by omega⟩, fun k hk ↦ ?_⟩
    have hk_lt : k < m + 1 := Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2
    have hk1 : k ≠ 1 := by have := (Finset.mem_Icc.mp hk).1; omega
    simpa only [c, hk1, ↓reduceIte, hk] using hc0 ⟨k, hk_lt⟩
  have hv1 : v.1 = 0 := by
    have h0 := (hdeg 0 0).1; have h1 := (hdeg 0 1).1
    simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 h1
    have hrow : Γ 0 = v.1 := polyCoordGammaOfCoeff_row_zero J v
    have hg0 : Γ 0 0 = v.1 0 := congrFun hrow 0
    have hg1 : Γ 0 1 = v.1 1 := congrFun hrow 1
    ext j; fin_cases j
    · simp only [Fin.zero_eta, Pi.zero_apply]; linarith
    · simp only [Fin.mk_one, Pi.zero_apply]; linarith
  have hv2 : v.2 = 0 := by
    ext l i r
    have hall_s : ∀ s : ℝ, ∑ j : Fin (l.val + 1), v.2 l i j * s ^ j.val = 0 := fun s ↦ by
      simpa [Θ, polyCoordThetaOfCoeff_apply, l.property, mulVec, dotProduct, monomialVec_apply]
        using (hdeg i s).2 l.val l.property
    exact coeff_eq_zero_of_sum_pow_eq_zero (fun j ↦ v.2 l i j) hall_s r
  exact Prod.ext hv1 hv2

private lemma exists_exact_degree_of_ker {J : Matrix (Fin 2) (Fin 2) ℝ} {n m : ℕ}
    (hn : 2 ≤ n) (hm : 1 ≤ m) {φ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ}
    {v : PolyCoeffSpace m} (hv_ker : v ∈ LinearMap.ker (reductionLinearMap J n φ m))
    (hv_ne : v ≠ 0) :
    ∃ (m' : ℕ) (Γ : Matrix (Fin 2) (Fin 2) ℝ)
      (Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ),
      1 ≤ m' ∧ m' ≤ m ∧
      IsConcordant J Γ ∧
      SatisfiesSecondOrderCond (polyVectorField J n φ) (polyCoordMap Γ m' Θ) ∧
      (if m' = 1 then Γ ≠ 0 else Θ m' ≠ 0) ∧
      ∃ X : Fin 2 → ℝ, polyCoordMap Γ m' Θ X ≠ 0 := by
  classical
  let Γ := polyCoordGammaOfCoeff J v
  let Θ := polyCoordThetaOfCoeff v
  have hconc : IsConcordant J Γ := isConcordant_polyCoordGammaOfCoeff J v
  have hcond : SatisfiesSecondOrderCond (polyVectorField J n φ) (polyCoordMap Γ m Θ) :=
    satisfiesSecondOrderCond_of_mem_ker_reductionLinearMap J hn hm φ hv_ker
  have hne : ∃ X : Fin 2 → ℝ, polyCoordMap Γ m Θ X ≠ 0 :=
    polyCoordMap_of_coeff_ne_zero_of_ne_zero J hm hv_ne
  let S : Finset ℕ := (Finset.Icc 2 m).filter (fun k ↦ Θ k ≠ 0)
  by_cases hS : S.Nonempty
  · let m' := S.max' hS
    have hm'_mem : m' ∈ S := Finset.max'_mem S hS
    have hm'_Icc : m' ∈ Finset.Icc 2 m := (Finset.mem_filter.mp hm'_mem).1
    have hm'_ne : Θ m' ≠ 0 := (Finset.mem_filter.mp hm'_mem).2
    have hm'_ge2 : 2 ≤ m' := (Finset.mem_Icc.mp hm'_Icc).1
    have hm'_le : m' ≤ m := (Finset.mem_Icc.mp hm'_Icc).2
    have hmap_eq : polyCoordMap Γ m' Θ = polyCoordMap Γ m Θ := by
      ext X i
      simp only [polyCoordMap_apply, polyNonlinearPart_apply, Pi.add_apply, Finset.sum_apply]
      congr 1
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right hm'_le) fun k hk hnot ↦ ?_
      have hk_gt : m' < k := by
        have := Finset.mem_Icc.mp hk; simp only [Finset.mem_Icc] at hnot; omega
      have hk_zero : Θ k = 0 := by
        by_contra hknz
        have hle := Finset.le_max' S k (Finset.mem_filter.mpr ⟨hk, hknz⟩); omega
      simp [hk_zero]
    refine ⟨m', Γ, Θ, by omega, hm'_le, hconc, ?_, ?_, ?_⟩
    · rwa [hmap_eq]
    · simp [show m' ≠ 1 by omega, hm'_ne]
    · rwa [hmap_eq]
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hΘ0 : ∀ k ∈ Finset.Icc 2 m, Θ k = 0 := fun k hk ↦ by
      by_contra hknz
      have : k ∈ S := Finset.mem_filter.mpr ⟨hk, hknz⟩
      rw [hS] at this; exact Finset.notMem_empty k this
    have hv2_zero : v.2 = 0 := by
      ext l i r
      have he := congrArg (fun M : Matrix (Fin 2) (Fin (l.val + 1)) ℝ ↦ M i r)
        (hΘ0 l.val l.property)
      simpa [Θ, polyCoordThetaOfCoeff_apply, l.property] using he
    have hv1_ne : v.1 ≠ 0 := fun hv1 ↦ hv_ne (Prod.ext hv1 hv2_zero)
    have hΓ_ne : Γ ≠ 0 := fun hΓ0 ↦ by
      apply hv1_ne
      have hrow : Γ 0 = v.1 := polyCoordGammaOfCoeff_row_zero J v
      rw [← hrow, hΓ0]; rfl
    have hmap_eq : polyCoordMap Γ 1 Θ = polyCoordMap Γ m Θ := by
      ext X i
      simp only [polyCoordMap_apply, polyNonlinearPart_apply, Pi.add_apply, Finset.sum_apply]
      congr 1
      rw [show Finset.Icc 2 1 = ∅ by simp, Finset.sum_empty]
      exact (Finset.sum_eq_zero fun k hk ↦ by simp [hΘ0 k hk]).symm
    refine ⟨1, Γ, Θ, le_rfl, hm, hconc, ?_, ?_, ?_⟩
    · rwa [hmap_eq]
    · simpa using hΓ_ne
    · rwa [hmap_eq]

/-- Corollary `\ref{corommin}` (sharp form): if the rank of the homogeneous linear system
\eqref{mpn} is strictly smaller than $m^2 + 3m - 2$, then there exists a nontrivial concordant
polynomial change of variables of exact degree $m'$ with $1 \le m' \le m$ satisfying
\eqref{33}. -/
theorem corollary_corommin (J : Matrix (Fin 2) (Fin 2) ℝ) {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    (φ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ)
    (hrank : Module.finrank ℝ (LinearMap.range (reductionLinearMap J n φ m)) <
      m ^ 2 + 3 * m - 2) :
    ∃ (m' : ℕ) (Γ : Matrix (Fin 2) (Fin 2) ℝ)
      (Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ),
      1 ≤ m' ∧ m' ≤ m ∧
      IsConcordant J Γ ∧
      SatisfiesSecondOrderCond (polyVectorField J n φ) (polyCoordMap Γ m' Θ) ∧
      (if m' = 1 then Γ ≠ 0 else Θ m' ≠ 0) ∧
      ∃ X : Fin 2 → ℝ, polyCoordMap Γ m' Θ X ≠ 0 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (reductionLinearMap J n φ m)
  rw [finrank_polyCoeffSpace hm] at hrn
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker (reductionLinearMap J n φ m)) := by omega
  obtain ⟨⟨v, hv_ker⟩, hv_ne⟩ :=
    (Module.finrank_pos_iff_exists_ne_zero (R := ℝ)).mp hker_pos
  exact exists_exact_degree_of_ker hn hm hv_ker (fun h ↦ hv_ne (Subtype.ext h))

/-- Proposition `\ref{PolyH}` (`\label{mmin}`): for any planar polynomial nonlinearity of
degree $n \ge 2$, there exists a nontrivial concordant polynomial change of variables
$\mathcal{H}$ of exact degree $m$ satisfying
$1 \le m \le \left\lceil \frac{2n - 5 + \sqrt{8n^2 - 16n + 25}}{2} \right\rceil$
and the second-order reduction condition \eqref{33}. -/
theorem proposition_polyH (J : Matrix (Fin 2) (Fin 2) ℝ) {n : ℕ} (hn : 2 ≤ n)
    (φ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ) :
    ∃ (m : ℕ) (Γ : Matrix (Fin 2) (Fin 2) ℝ)
      (Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ),
      1 ≤ m ∧
      (m : ℤ) ≤ ⌈(2 * (n : ℝ) - 5 + Real.sqrt (8 * (n : ℝ) ^ 2 - 16 * n + 25)) / 2⌉ ∧
      IsConcordant J Γ ∧
      SatisfiesSecondOrderCond (polyVectorField J n φ) (polyCoordMap Γ m Θ) ∧
      (if m = 1 then Γ ≠ 0 else Θ m ≠ 0) ∧
      ∃ X : Fin 2 → ℝ, polyCoordMap Γ m Θ X ≠ 0 := by
  let r : ℝ := (2 * (n : ℝ) - 5 + Real.sqrt (8 * (n : ℝ) ^ 2 - 16 * n + 25)) / 2
  let Mz : ℤ := ⌈r⌉
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hdisc_nonneg : 0 ≤ 8 * (n : ℝ) ^ 2 - 16 * (n : ℝ) + 25 := by nlinarith
  have hr_ge2 : (2 : ℝ) ≤ r := by
    have hsq : 9 - 2 * (n : ℝ) ≤ Real.sqrt (8 * (n : ℝ) ^ 2 - 16 * (n : ℝ) + 25) := by
      by_cases h9 : 9 - 2 * (n : ℝ) ≤ 0
      · exact h9.trans (Real.sqrt_nonneg _)
      · push Not at h9
        rw [← Real.sqrt_sq h9.le]
        exact Real.sqrt_le_sqrt (by nlinarith)
    dsimp only [r]; linarith
  have hMz_ge2 : (2 : ℤ) ≤ Mz := Int.le_ceil_iff.mpr (by push_cast; linarith)
  let M : ℕ := Mz.toNat
  have hM_cast : (M : ℤ) = Mz := Int.toNat_of_nonneg (by omega)
  have hM_ge1 : 1 ≤ M := by omega
  have hM_ge_r : r ≤ (M : ℝ) := by
    have h1 : r ≤ (Mz : ℝ) := Int.le_ceil r
    have h2 : (Mz : ℝ) = (M : ℝ) := by exact_mod_cast hM_cast.symm
    linarith
  have hlt_real :
      (M : ℝ) ^ 2 + (2 * (n : ℝ) + 1) * (M : ℝ) + (n : ℝ) * ((n : ℝ) + 1) - 6 <
        2 * ((M : ℝ) ^ 2 + 3 * (M : ℝ) - 2) := by
    have hdiff :
        Real.sqrt (8 * (n : ℝ) ^ 2 - 16 * (n : ℝ) + 25) ≤ 2 * (M : ℝ) - (2 * (n : ℝ) - 5) := by
      dsimp only [r] at hM_ge_r; linarith
    have hsq_le :
        8 * (n : ℝ) ^ 2 - 16 * (n : ℝ) + 25 ≤ (2 * (M : ℝ) - (2 * (n : ℝ) - 5)) ^ 2 :=
      (Real.sq_sqrt hdisc_nonneg).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) hdiff 2)
    nlinarith
  have hlt_nat :
      (M ^ 2 + (2 * n + 1) * M + n * (n + 1) - 6) / 2 < M ^ 2 + 3 * M - 2 := by
    have hge1 : 6 ≤ M ^ 2 + (2 * n + 1) * M + n * (n + 1) := by nlinarith
    have hge2 : 2 ≤ M ^ 2 + 3 * M := by nlinarith
    have h2 : M ^ 2 + (2 * n + 1) * M + n * (n + 1) - 6 < 2 * (M ^ 2 + 3 * M - 2) := by
      have hcast :
          ((M ^ 2 + (2 * n + 1) * M + n * (n + 1) - 6 : ℕ) : ℝ) <
            ((2 * (M ^ 2 + 3 * M - 2) : ℕ) : ℝ) := by
        rw [Nat.cast_sub hge1, Nat.cast_mul, Nat.cast_sub hge2]; push_cast; linarith
      exact_mod_cast hcast
    omega
  have hrank :
      Module.finrank ℝ (LinearMap.range (reductionLinearMap J n φ M)) < M ^ 2 + 3 * M - 2 :=
    (Submodule.finrank_le _).trans_lt (by rw [finrank_reductionEqSpace hn hM_ge1]; exact hlt_nat)
  obtain ⟨m', Γ, Θ, hm'1, hm'le, hconc, hcond, hdeg, hne⟩ :=
    corollary_corommin J hn hM_ge1 φ hrank
  refine ⟨m', Γ, Θ, hm'1, ?_, hconc, hcond, hdeg, hne⟩
  have hleZ : (m' : ℤ) ≤ (M : ℤ) := Int.ofNat_le.mpr hm'le
  rwa [hM_cast] at hleZ

end Papers.arxiv_2504_00268
