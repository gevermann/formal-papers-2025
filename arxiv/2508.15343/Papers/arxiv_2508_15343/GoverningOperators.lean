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

public import PaperLib.Analysis.Matrix.GeneralizedSpectrum
public import PaperLib.Analysis.PDE.RectangleSpectrum

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Governing Differential Operators and Spectral Formulations for Eig-PIELM

This module formalizes the algebraic and continuous differential eigenvalue formulations and the
physical governing equations studied in Sections 1 and 2 of `arXiv:2508.15343v1` (*Eig-PIELM: A
Mesh-Free Approach for Efficient Eigen-Analysis with Physics-Informed Extreme Learning Machines*).

## Main declarations

- **Matrix and continuous eigenproblems**: `Papers.arxiv_2508_15343.IsMatrixEigenpair`,
  `Papers.arxiv_2508_15343.isMatrixEigenpair_iff_isPencilEigenpair`,
  `Papers.arxiv_2508_15343.exists_isMatrixEigenpair_iff_det_sub_smul_eq_zero`,
  `Papers.arxiv_2508_15343.IsContinuousEigenpair`,
  `Papers.arxiv_2508_15343.interval_eigenfunction_orthogonal_of_symm`,
  `Papers.arxiv_2508_15343.nonneg_eigenvalue_of_nonneg_quadratic`.
- **Functionally graded Euler–Bernoulli beam**:
  `Papers.arxiv_2508_15343.eulerBernoulliSpatialOp`,
  `Papers.arxiv_2508_15343.eulerBernoulliSpatialOp_const`,
  `Papers.arxiv_2508_15343.eulerBernoulliPDE`,
  `Papers.arxiv_2508_15343.IsBeamDirichletBC`, `Papers.arxiv_2508_15343.IsBeamNeumannBC`,
  `Papers.arxiv_2508_15343.timeHarmonicBeam`,
  `Papers.arxiv_2508_15343.eulerBernoulliPDE_timeHarmonicBeam_iff`,
  `Papers.arxiv_2508_15343.IsSimplySupportedBC`, `Papers.arxiv_2508_15343.IsFixedFixedBC`,
  `Papers.arxiv_2508_15343.IsFixedFreeGradedBC`, `Papers.arxiv_2508_15343.IsFixedFreeBC`,
  `Papers.arxiv_2508_15343.isFixedFreeGradedBC_const_iff`,
  `Papers.arxiv_2508_15343.eulerBernoulliSpatialOp_ibp`,
  `Papers.arxiv_2508_15343.eulerBernoulliSpatialOp_symm_of_simplySupported`,
  `Papers.arxiv_2508_15343.eulerBernoulliSpatialOp_symm_of_fixedFixed`,
  `Papers.arxiv_2508_15343.eulerBernoulliSpatialOp_symm_of_fixedFreeGraded`,
  `Papers.arxiv_2508_15343.eulerBernoulliSpatialOp_quad_nonneg_of_simplySupported`,
  `Papers.arxiv_2508_15343.eulerBernoulliSpatialOp_quad_nonneg_of_fixedFixed`,
  `Papers.arxiv_2508_15343.eulerBernoulliSpatialOp_quad_nonneg_of_fixedFreeGraded`,
  `Papers.arxiv_2508_15343.isFixedFreeGradedBC_graded_witness`.
- **Planar acoustic wave and Helmholtz equations**: `Papers.arxiv_2508_15343.planarBasisX`,
  `Papers.arxiv_2508_15343.planarBasisY`,
  `Papers.arxiv_2508_15343.laplacian_planar_eq_add_directional`,
  `Papers.arxiv_2508_15343.acousticWavePDE`,
  `Papers.arxiv_2508_15343.IsAcousticDirichletBC`,
  `Papers.arxiv_2508_15343.IsAcousticNeumannBC`,
  `Papers.arxiv_2508_15343.timeHarmonicPressure`,
  `Papers.arxiv_2508_15343.acousticWavePDE_timeHarmonicPressure_iff`,
  `Papers.arxiv_2508_15343.acousticWavePDE_timeHarmonicPressure_ofReal_iff`,
  `Papers.arxiv_2508_15343.helmholtz_sign_discrepancy_counterexample`.

## Source correspondence

- `\label{sec:intro}` (lines 413–422): `Papers.arxiv_2508_15343.IsMatrixEigenpair`,
  `Papers.arxiv_2508_15343.exists_isMatrixEigenpair_iff_det_sub_smul_eq_zero`,
  `Papers.arxiv_2508_15343.IsContinuousEigenpair`,
  `Papers.arxiv_2508_15343.interval_eigenfunction_orthogonal_of_symm`,
  `Papers.arxiv_2508_15343.nonneg_eigenvalue_of_nonneg_quadratic`.
- `\label{sec:goveq}`, `\label{eqn:ebt_beam_freq}`
  (lines 568–615): `Papers.arxiv_2508_15343.eulerBernoulliSpatialOp`,
  `Papers.arxiv_2508_15343.eulerBernoulliPDE`,
  `Papers.arxiv_2508_15343.IsBeamDirichletBC`, `Papers.arxiv_2508_15343.IsBeamNeumannBC`,
  `Papers.arxiv_2508_15343.timeHarmonicBeam`,
  `Papers.arxiv_2508_15343.eulerBernoulliPDE_timeHarmonicBeam_iff`,
  `Papers.arxiv_2508_15343.IsSimplySupportedBC`, `Papers.arxiv_2508_15343.IsFixedFixedBC`,
  `Papers.arxiv_2508_15343.IsFixedFreeGradedBC`, `Papers.arxiv_2508_15343.IsFixedFreeBC`,
  `Papers.arxiv_2508_15343.eulerBernoulliSpatialOp_ibp`.
- `\label{eqn:helmholtz}`, `\label{eqn:helm_freq}` (lines 617–643):
  `Papers.arxiv_2508_15343.laplacian_planar_eq_add_directional`,
  `Papers.arxiv_2508_15343.acousticWavePDE`,
  `Papers.arxiv_2508_15343.timeHarmonicPressure`,
  `Papers.arxiv_2508_15343.acousticWavePDE_timeHarmonicPressure_iff`,
  `Papers.arxiv_2508_15343.helmholtz_sign_discrepancy_counterexample`.

## Formalization Notes

- **Sign typo in the frequency-domain Helmholtz equation (`arXiv:2508.15343v1`, Section 2.2,
  line 627)**: Substituting $p(x, y, t) = P(x, y) e^{-i\omega t}$ into
  $\frac{1}{c^2}\frac{\partial^2 p}{\partial t^2} = \nabla^2 p$ with
  $k = \omega / c$ gives $-\frac{\omega^2}{c^2} P = \nabla^2 P$, i.e., $\nabla^2 P + k^2 P = 0$
  (matching the positive cosine-mode eigenvalues in Section 4.2), whereas line 627 displays
  $\nabla^2 P - k^2 P = 0$. `Papers.arxiv_2508_15343.acousticWavePDE_timeHarmonicPressure_iff`
  proves the sharp repaired equivalence with $\Delta P + k^2 P = 0$, and
  `Papers.arxiv_2508_15343.helmholtz_sign_discrepancy_counterexample` exhibits a smooth Neumann
  standing-wave mode on $(0, L) \times (0, H)$ solving the acoustic wave equation for which
  $\Delta P - k^2 P \neq 0$.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_15343

open Filter Laplacian MeasureTheory PaperLib Set
open scoped InnerProductSpace Matrix Real Topology

/-! ### 1. Matrix and Continuous Differential Eigenproblems -/

section MatrixEigenproblem

/-- `IsMatrixEigenpair A lam v` states that `v` is a nonzero right eigenvector of `A` with
eigenvalue `lam`, satisfying `A *ᵥ v = lam • v`. -/
def IsMatrixEigenpair {n R : Type*} [Fintype n] [Semiring R] (A : Matrix n n R) (lam : R)
    (v : n → R) : Prop := v ≠ 0 ∧ A *ᵥ v = lam • v

/-- Definitional expansion of `Papers.arxiv_2508_15343.IsMatrixEigenpair`. -/
theorem isMatrixEigenpair_def {n R : Type*} [Fintype n] [Semiring R] (A : Matrix n n R) (lam : R)
    (v : n → R) : IsMatrixEigenpair A lam v = (v ≠ 0 ∧ A *ᵥ v = lam • v) := by rfl

/-- Characterization of `Papers.arxiv_2508_15343.IsMatrixEigenpair`. -/
@[simp, grind =]
theorem isMatrixEigenpair_iff {n R : Type*} [Fintype n] [Semiring R] {A : Matrix n n R} {lam : R}
    {v : n → R} : IsMatrixEigenpair A lam v ↔ v ≠ 0 ∧ A *ᵥ v = lam • v := by rfl

/-- The eigenvector of `Papers.arxiv_2508_15343.IsMatrixEigenpair` is nonzero. -/
theorem IsMatrixEigenpair.ne_zero {n R : Type*} [Fintype n] [Semiring R] {A : Matrix n n R}
    {lam : R} {v : n → R} (h : IsMatrixEigenpair A lam v) : v ≠ 0 := h.1

/-- Matrix-vector eigenvalue identity of `Papers.arxiv_2508_15343.IsMatrixEigenpair`. -/
theorem IsMatrixEigenpair.mulVec_eq {n R : Type*} [Fintype n] [Semiring R] {A : Matrix n n R}
    {lam : R} {v : n → R} (h : IsMatrixEigenpair A lam v) : A *ᵥ v = lam • v := h.2

/-- A standard matrix eigenpair `(lam, v)` of `A` is equivalently a generalized eigenpair of the
pencil `(A, 1)`. -/
theorem isMatrixEigenpair_iff_isPencilEigenpair {n R : Type*} [Fintype n] [DecidableEq n]
    [Semiring R] {A : Matrix n n R} {lam : R} {v : n → R} :
    IsMatrixEigenpair A lam v ↔ Matrix.IsPencilEigenpair A 1 lam v := by
  rw [isMatrixEigenpair_iff, Matrix.isPencilEigenpair_iff, Matrix.one_mulVec]

/-- Over a field, `lam` admits a nonzero right eigenvector `v` of `A` if and only if
`(A - lam • 1).det = 0`. -/
theorem exists_isMatrixEigenpair_iff_det_sub_smul_eq_zero {n K : Type*} [Fintype n] [DecidableEq n]
    [Field K] {A : Matrix n n K} {lam : K} :
    (∃ v : n → K, IsMatrixEigenpair A lam v) ↔ (A - lam • 1).det = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  exact exists_congr fun v ↦ and_congr_right fun _ ↦ by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]

end MatrixEigenproblem

section ContinuousEigenproblem

/-- `IsContinuousEigenpair L B Ω dΩ lam v` states that `v : X → V` is nontrivial on `Ω`,
satisfies the interior eigenvalue equation `L v x = lam • v x` for all `x ∈ Ω`, and satisfies the
homogeneous boundary condition `B v x = 0` for all `x ∈ dΩ`. -/
def IsContinuousEigenpair {X 𝕜 V : Type*} [Zero V] [SMul 𝕜 V]
    (L B : (X → V) → (X → V)) (Ω dΩ : Set X) (lam : 𝕜) (v : X → V) : Prop :=
  (∃ x ∈ Ω, v x ≠ 0) ∧ (∀ x ∈ Ω, L v x = lam • v x) ∧ (∀ x ∈ dΩ, B v x = 0)

/-- Definitional expansion of `Papers.arxiv_2508_15343.IsContinuousEigenpair`. -/
theorem isContinuousEigenpair_def {X 𝕜 V : Type*} [Zero V] [SMul 𝕜 V]
    (L B : (X → V) → (X → V)) (Ω dΩ : Set X) (lam : 𝕜) (v : X → V) :
    IsContinuousEigenpair L B Ω dΩ lam v =
      ((∃ x ∈ Ω, v x ≠ 0) ∧ (∀ x ∈ Ω, L v x = lam • v x) ∧ (∀ x ∈ dΩ, B v x = 0)) := by rfl

/-- Characterization of `Papers.arxiv_2508_15343.IsContinuousEigenpair`. -/
@[simp, grind =]
theorem isContinuousEigenpair_iff {X 𝕜 V : Type*} [Zero V] [SMul 𝕜 V]
    {L B : (X → V) → (X → V)} {Ω dΩ : Set X} {lam : 𝕜} {v : X → V} :
    IsContinuousEigenpair L B Ω dΩ lam v ↔
      (∃ x ∈ Ω, v x ≠ 0) ∧ (∀ x ∈ Ω, L v x = lam • v x) ∧ (∀ x ∈ dΩ, B v x = 0) := by rfl

/-- Interior nontriviality projection of `Papers.arxiv_2508_15343.IsContinuousEigenpair`. -/
theorem IsContinuousEigenpair.exists_ne_zero {X 𝕜 V : Type*} [Zero V] [SMul 𝕜 V]
    {L B : (X → V) → (X → V)} {Ω dΩ : Set X} {lam : 𝕜} {v : X → V}
    (h : IsContinuousEigenpair L B Ω dΩ lam v) : ∃ x ∈ Ω, v x ≠ 0 := h.1

/-- Interior operator equation projection of `Papers.arxiv_2508_15343.IsContinuousEigenpair`. -/
theorem IsContinuousEigenpair.op_eq {X 𝕜 V : Type*} [Zero V] [SMul 𝕜 V] {L B : (X → V) → (X → V)}
    {Ω dΩ : Set X} {lam : 𝕜} {v : X → V} (h : IsContinuousEigenpair L B Ω dΩ lam v) :
    ∀ x ∈ Ω, L v x = lam • v x := h.2.1

/-- Homogeneous boundary condition projection of `Papers.arxiv_2508_15343.IsContinuousEigenpair`.
-/
theorem IsContinuousEigenpair.bc_eq {X 𝕜 V : Type*} [Zero V] [SMul 𝕜 V] {L B : (X → V) → (X → V)}
    {Ω dΩ : Set X} {lam : 𝕜} {v : X → V} (h : IsContinuousEigenpair L B Ω dΩ lam v) :
    ∀ x ∈ dΩ, B v x = 0 := h.2.2

/-- **Orthogonality of eigenfunctions for a symmetric operator on `[a, b]`.** If `L` is symmetric
with respect to the `L²(a, b)` pairing on `u` and `v`, and `u`, `v` are eigenfunctions on
`Set.Icc a b` corresponding to distinct eigenvalues `lam₁ ≠ lam₂`, then
`∫ x in a..b, u x * v x = 0`. -/
theorem interval_eigenfunction_orthogonal_of_symm {L : (ℝ → ℝ) → (ℝ → ℝ)}
    {a b lam₁ lam₂ : ℝ} {u v : ℝ → ℝ} (hab : a ≤ b)
    (hsymm : ∫ x in a..b, L u x * v x = ∫ x in a..b, u x * L v x)
    (hu : ∀ x ∈ Set.Icc a b, L u x = lam₁ * u x)
    (hv : ∀ x ∈ Set.Icc a b, L v x = lam₂ * v x) (hne : lam₁ ≠ lam₂) :
    ∫ x in a..b, u x * v x = 0 := by
  have hL : ∫ x in a..b, L u x * v x = lam₁ * ∫ x in a..b, u x * v x := by
    rw [intervalIntegral.integral_congr (g := fun x ↦ lam₁ * (u x * v x)) (fun x hx ↦ by
      rw [Set.uIcc_of_le hab] at hx; dsimp only; rw [hu x hx, mul_assoc]),
      intervalIntegral.integral_const_mul]
  have hR : ∫ x in a..b, u x * L v x = lam₂ * ∫ x in a..b, u x * v x := by
    rw [intervalIntegral.integral_congr (g := fun x ↦ lam₂ * (u x * v x)) (fun x hx ↦ by
      rw [Set.uIcc_of_le hab] at hx; dsimp only; rw [hv x hx]; ring),
      intervalIntegral.integral_const_mul]
  rw [hL, hR] at hsymm
  exact (mul_eq_zero.mp (by linear_combination hsymm :
    (lam₁ - lam₂) * ∫ x in a..b, u x * v x = 0)).resolve_left (sub_ne_zero.mpr hne)

/-- **Non-negativity of eigenvalues from quadratic non-negativity on `[a, b]`.** If `a < b`,
`0 ≤ ∫ x in a..b, L u x * u x`, `u` is continuous and nontrivial on `Set.Icc a b`, and
`L u x = lam * u x` on `Set.Icc a b`, then `0 ≤ lam`. -/
theorem nonneg_eigenvalue_of_nonneg_quadratic {L : (ℝ → ℝ) → (ℝ → ℝ)} {a b lam : ℝ} {u : ℝ → ℝ}
    (hab : a < b) (hquad : 0 ≤ ∫ x in a..b, L u x * u x)
    (hu : ∀ x ∈ Set.Icc a b, L u x = lam * u x)
    (hcont : ContinuousOn u (Set.Icc a b)) (hnz : ∃ x ∈ Set.Icc a b, u x ≠ 0) : 0 ≤ lam := by
  obtain ⟨c, hc, huc⟩ := hnz
  have hpos : 0 < ∫ x in a..b, u x * u x := by
    rw [show (0 : ℝ) = ∫ _ in a..b, (0 : ℝ) from intervalIntegral.integral_zero.symm]
    exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab
      continuousOn_const (hcont.mul hcont) (fun x _ ↦ mul_self_nonneg (u x))
      ⟨c, hc, mul_self_pos.mpr huc⟩
  have heq : ∫ x in a..b, L u x * u x = lam * ∫ x in a..b, u x * u x := by
    rw [intervalIntegral.integral_congr (g := fun x ↦ lam * (u x * u x)) (fun x hx ↦ by
      rw [Set.uIcc_of_le hab.le] at hx; dsimp only; rw [hu x hx, mul_assoc]),
      intervalIntegral.integral_const_mul]
  exact nonneg_of_mul_nonneg_left (heq ▸ hquad) hpos

end ContinuousEigenproblem

/-! ### 2. Axially Functionally Graded Euler–Bernoulli Beam -/

private lemma contDiffAt_iteratedDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m k : ℕ} {n : WithTop ℕ∞} {f : ℝ → E} {x : ℝ} (hf : ContDiffAt ℝ n f x)
    (hmk : (m + k : WithTop ℕ∞) ≤ n) : ContDiffAt ℝ m (iteratedDeriv k f) x := by
  rw [iteratedDeriv_eq_equiv_comp]
  exact ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) E).symm.contDiff.contDiffAt).comp x
    (hf.iteratedFDeriv_right hmk)

private lemma contDiff_iteratedDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m k : ℕ} {n : WithTop ℕ∞} {f : ℝ → E} (hf : ContDiff ℝ n f)
    (hmk : (m + k : WithTop ℕ∞) ≤ n) : ContDiff ℝ m (iteratedDeriv k f) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_iteratedDeriv hf.contDiffAt hmk

private lemma deriv_ofReal_comp (f : ℝ → ℝ) (x : ℝ) :
    deriv (fun y ↦ (f y : ℂ)) x = ((deriv f x : ℝ) : ℂ) := by
  by_cases hf : DifferentiableAt ℝ f x
  · exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hf.hasDerivAt).deriv
  · have hnc : ¬ DifferentiableAt ℝ (fun y ↦ (f y : ℂ)) x := fun hc ↦ hf (by
      simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using
        Complex.reCLM.differentiableAt.comp x hc)
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hnc,
      Complex.ofReal_zero]

private lemma iteratedDeriv_ofReal_comp (n : ℕ) (f : ℝ → ℝ) :
    iteratedDeriv n (fun y ↦ (f y : ℂ)) = fun x ↦ ((iteratedDeriv n f x : ℝ) : ℂ) := by
  induction n with
  | zero => ext x; simp only [iteratedDeriv_zero]
  | succ k ih => ext x; rw [iteratedDeriv_succ, iteratedDeriv_succ, ih]; exact deriv_ofReal_comp _ x

private lemma iteratedDeriv_two_timeHarmonicExp (ω t : ℝ) :
    iteratedDeriv 2 (fun s : ℝ ↦ Complex.exp (-Complex.I * (ω : ℂ) * (s : ℂ))) t =
      -((ω : ℂ) ^ 2) * Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) := by
  let α : ℂ := -Complex.I * (ω : ℂ)
  have hd1 : ∀ s : ℝ, HasDerivAt (fun τ : ℝ ↦ Complex.exp (α * (τ : ℂ)))
      (α * Complex.exp (α * (s : ℂ))) s := fun s ↦ by
    have hlin : HasDerivAt (fun τ : ℝ ↦ α * (τ : ℂ)) α s := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
        (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul α
    simpa only [mul_comm (Complex.exp _)] using hlin.cexp
  have hf1 : deriv (fun τ : ℝ ↦ Complex.exp (α * (τ : ℂ))) =
      fun s : ℝ ↦ α * Complex.exp (α * (s : ℂ)) := funext fun s ↦ (hd1 s).deriv
  rw [show (fun s : ℝ ↦ Complex.exp (-Complex.I * (ω : ℂ) * (s : ℂ))) =
      fun s : ℝ ↦ Complex.exp (α * (s : ℂ)) from rfl,
    show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hf1,
    ((hd1 t).const_mul α).deriv, ← mul_assoc]
  congr 1; dsimp only [α]; rw [show (-Complex.I * (ω : ℂ)) * (-Complex.I * (ω : ℂ)) =
    Complex.I ^ 2 * (ω : ℂ) ^ 2 by ring, Complex.I_sq]; ring

section BeamSpatialOp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The fourth-order spatial differential operator `x ↦ (d²/dx²)(EI(x) • d²w/dx²(x))` of an axially
functionally graded Euler–Bernoulli beam with flexural rigidity `EI : ℝ → ℝ`. -/
def eulerBernoulliSpatialOp (EI : ℝ → ℝ) (w : ℝ → E) (x : ℝ) : E :=
  iteratedDeriv 2 (fun y ↦ EI y • iteratedDeriv 2 w y) x

/-- Definitional expansion of `Papers.arxiv_2508_15343.eulerBernoulliSpatialOp`. -/
theorem eulerBernoulliSpatialOp_def (EI : ℝ → ℝ) (w : ℝ → E) (x : ℝ) :
    eulerBernoulliSpatialOp EI w x = iteratedDeriv 2 (fun y ↦ EI y • iteratedDeriv 2 w y) x :=
  by rfl

/-- Scalar-valued formula for `Papers.arxiv_2508_15343.eulerBernoulliSpatialOp` over `ℝ`. -/
theorem eulerBernoulliSpatialOp_real (EI w : ℝ → ℝ) (x : ℝ) :
    eulerBernoulliSpatialOp EI w x = iteratedDeriv 2 (fun y ↦ EI y * iteratedDeriv 2 w y) x :=
  by rfl

/-- Scalar-valued formula for `Papers.arxiv_2508_15343.eulerBernoulliSpatialOp` over `ℂ`. -/
theorem eulerBernoulliSpatialOp_complex (EI : ℝ → ℝ) (w : ℝ → ℂ) (x : ℝ) :
    eulerBernoulliSpatialOp EI w x =
      iteratedDeriv 2 (fun y ↦ (EI y : ℂ) * iteratedDeriv 2 w y) x := by
  simp only [eulerBernoulliSpatialOp_def, Complex.real_smul]

/-- Compatibility of `Papers.arxiv_2508_15343.eulerBernoulliSpatialOp` with `ℝ → ℂ` coercion.
-/
theorem eulerBernoulliSpatialOp_ofReal (EI w : ℝ → ℝ) (x : ℝ) :
    eulerBernoulliSpatialOp EI (fun y ↦ (w y : ℂ)) x =
      ((eulerBernoulliSpatialOp EI w x : ℝ) : ℂ) := by
  rw [eulerBernoulliSpatialOp_complex, eulerBernoulliSpatialOp_real, iteratedDeriv_ofReal_comp 2 w]
  have hfun : (fun y : ℝ ↦ (EI y : ℂ) * ((iteratedDeriv 2 w y : ℝ) : ℂ)) =
      fun y : ℝ ↦ ((EI y * iteratedDeriv 2 w y : ℝ) : ℂ) :=
    funext fun y ↦ (Complex.ofReal_mul (EI y) (iteratedDeriv 2 w y)).symm
  rw [hfun, iteratedDeriv_ofReal_comp 2]

/-- Action of `Papers.arxiv_2508_15343.eulerBernoulliSpatialOp` on the zero displacement field.
-/
@[simp, grind =]
theorem eulerBernoulliSpatialOp_zero (EI : ℝ → ℝ) (x : ℝ) :
    eulerBernoulliSpatialOp EI (0 : ℝ → E) x = 0 := by
  simp only [eulerBernoulliSpatialOp_def, show (0 : ℝ → E) = fun _ ↦ 0 from rfl,
    iteratedDeriv_fun_const_zero, smul_zero]

/-- Real scalar homogeneity of `Papers.arxiv_2508_15343.eulerBernoulliSpatialOp`. -/
@[simp]
theorem eulerBernoulliSpatialOp_smul (c : ℝ) (EI : ℝ → ℝ) (w : ℝ → E) (x : ℝ) :
    eulerBernoulliSpatialOp EI (c • w) x = c • eulerBernoulliSpatialOp EI w x := by
  have hinner : (fun y ↦ EI y • iteratedDeriv 2 (c • w) y) =
      fun y ↦ c • (EI y • iteratedDeriv 2 w y) := by
    ext y; rw [iteratedDeriv_const_smul_field, smul_comm]
  rw [eulerBernoulliSpatialOp_def, eulerBernoulliSpatialOp_def, hinner,
    iteratedDeriv_fun_const_smul_field]

/-- Complex right-scalar homogeneity of `Papers.arxiv_2508_15343.eulerBernoulliSpatialOp` on
`ℂ`-valued beams. -/
theorem eulerBernoulliSpatialOp_mul_const (EI : ℝ → ℝ) (w : ℝ → ℂ) (z : ℂ) (x : ℝ) :
    eulerBernoulliSpatialOp EI (fun y ↦ w y * z) x = eulerBernoulliSpatialOp EI w x * z := by
  have hinner : (fun y ↦ (EI y : ℂ) * iteratedDeriv 2 (fun s ↦ w s * z) y) =
      fun y ↦ ((EI y : ℂ) * iteratedDeriv 2 w y) * z := by
    ext y; rw [iteratedDeriv_mul_const_field, mul_assoc]
  rw [eulerBernoulliSpatialOp_complex, eulerBernoulliSpatialOp_complex, hinner,
    iteratedDeriv_mul_const_field]

/-- Additivity of `Papers.arxiv_2508_15343.eulerBernoulliSpatialOp` at `x` for `C²` rigidity
and `C⁴` displacements. -/
theorem eulerBernoulliSpatialOp_add {EI : ℝ → ℝ} {u v : ℝ → E} {x : ℝ}
    (hEI : ContDiffAt ℝ 2 EI x) (hu : ContDiffAt ℝ 4 u x) (hv : ContDiffAt ℝ 4 v x) :
    eulerBernoulliSpatialOp EI (u + v) x =
      eulerBernoulliSpatialOp EI u x + eulerBernoulliSpatialOp EI v x := by
  have hu2 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 u y :=
    (hu.eventually (by simp)).mono fun _ h ↦ h.of_le (by norm_num)
  have hv2 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 v y :=
    (hv.eventually (by simp)).mono fun _ h ↦ h.of_le (by norm_num)
  let fu : ℝ → E := fun y ↦ EI y • iteratedDeriv 2 u y
  let fv : ℝ → E := fun y ↦ EI y • iteratedDeriv 2 v y
  have hev : (fun y ↦ EI y • iteratedDeriv 2 (u + v) y) =ᶠ[𝓝 x] fu + fv := by
    filter_upwards [hu2, hv2] with y hyu hyv
    simp only [fu, fv, Pi.add_apply, iteratedDeriv_add hyu hyv, smul_add]
  have hu_d2 : ContDiffAt ℝ 2 fu x := hEI.smul (contDiffAt_iteratedDeriv hu (by norm_num))
  have hv_d2 : ContDiffAt ℝ 2 fv x := hEI.smul (contDiffAt_iteratedDeriv hv (by norm_num))
  rw [eulerBernoulliSpatialOp_def, hev.iteratedDeriv_eq 2, iteratedDeriv_add hu_d2 hv_d2,
    ← eulerBernoulliSpatialOp_def, ← eulerBernoulliSpatialOp_def]

/-- Subtraction linearity of `Papers.arxiv_2508_15343.eulerBernoulliSpatialOp` at `x` for `C²`
rigidity and `C⁴` displacements. -/
theorem eulerBernoulliSpatialOp_sub {EI : ℝ → ℝ} {u v : ℝ → E} {x : ℝ}
    (hEI : ContDiffAt ℝ 2 EI x) (hu : ContDiffAt ℝ 4 u x) (hv : ContDiffAt ℝ 4 v x) :
    eulerBernoulliSpatialOp EI (u - v) x =
      eulerBernoulliSpatialOp EI u x - eulerBernoulliSpatialOp EI v x := by
  have hneg : ContDiffAt ℝ 4 (-v) x := hv.neg
  have hvn : eulerBernoulliSpatialOp EI (-v) x = -eulerBernoulliSpatialOp EI v x := by
    simpa only [neg_one_smul] using eulerBernoulliSpatialOp_smul (-1 : ℝ) EI v x
  rw [sub_eq_add_neg, eulerBernoulliSpatialOp_add hEI hu hneg, hvn, ← sub_eq_add_neg]

/-- For a uniform beam with constant flexural rigidity `c`, `eulerBernoulliSpatialOp` reduces to
`c • iteratedDeriv 4 w x`. -/
theorem eulerBernoulliSpatialOp_const (c : ℝ) (w : ℝ → E) (x : ℝ) :
    eulerBernoulliSpatialOp (fun _ ↦ c) w x = c • iteratedDeriv 4 w x := by
  rw [eulerBernoulliSpatialOp_def, iteratedDeriv_fun_const_smul_field]
  congr 1
  rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
    ← Function.iterate_add_apply]

/-- The time-dependent governing PDE `(d²/dx²)(EI(x) ∂²W/∂x²) + ρA(x) ∂²W/∂t² = 0` of an axially
functionally graded Euler–Bernoulli beam. -/
def eulerBernoulliPDE (EI ρA : ℝ → ℝ) (W : ℝ → ℝ → E) (x t : ℝ) : Prop :=
  eulerBernoulliSpatialOp EI (fun y ↦ W y t) x + ρA x • iteratedDeriv 2 (W x) t = 0

/-- Definitional expansion of `Papers.arxiv_2508_15343.eulerBernoulliPDE`. -/
theorem eulerBernoulliPDE_def (EI ρA : ℝ → ℝ) (W : ℝ → ℝ → E) (x t : ℝ) :
    eulerBernoulliPDE EI ρA W x t =
      (eulerBernoulliSpatialOp EI (fun y ↦ W y t) x + ρA x • iteratedDeriv 2 (W x) t = 0) := by
  rfl

/-- Characterization of `Papers.arxiv_2508_15343.eulerBernoulliPDE`. -/
@[simp, grind =]
theorem eulerBernoulliPDE_iff {EI ρA : ℝ → ℝ} {W : ℝ → ℝ → E} {x t : ℝ} :
    eulerBernoulliPDE EI ρA W x t ↔
      eulerBernoulliSpatialOp EI (fun y ↦ W y t) x + ρA x • iteratedDeriv 2 (W x) t = 0 := by
  rfl

/-- Inhomogeneous Euler–Bernoulli Dirichlet boundary condition prescribing deflection and slope. -/
def IsBeamDirichletBC (w gDw gDθ : ℝ → E) (x : ℝ) : Prop := w x = gDw x ∧ deriv w x = gDθ x

/-- Definitional expansion of `Papers.arxiv_2508_15343.IsBeamDirichletBC`. -/
theorem isBeamDirichletBC_def (w gDw gDθ : ℝ → E) (x : ℝ) :
    IsBeamDirichletBC w gDw gDθ x = (w x = gDw x ∧ deriv w x = gDθ x) := by rfl

/-- Characterization of `Papers.arxiv_2508_15343.IsBeamDirichletBC`. -/
@[simp, grind =]
theorem isBeamDirichletBC_iff {w gDw gDθ : ℝ → E} {x : ℝ} :
    IsBeamDirichletBC w gDw gDθ x ↔ w x = gDw x ∧ deriv w x = gDθ x := by rfl

/-- Inhomogeneous Euler–Bernoulli Neumann boundary condition on second and third derivatives. -/
def IsBeamNeumannBC (w gM gv : ℝ → E) (x : ℝ) : Prop :=
  iteratedDeriv 2 w x = gM x ∧ iteratedDeriv 3 w x = gv x

/-- Definitional expansion of `Papers.arxiv_2508_15343.IsBeamNeumannBC`. -/
theorem isBeamNeumannBC_def (w gM gv : ℝ → E) (x : ℝ) :
    IsBeamNeumannBC w gM gv x = (iteratedDeriv 2 w x = gM x ∧ iteratedDeriv 3 w x = gv x) :=
  by rfl

/-- Characterization of `Papers.arxiv_2508_15343.IsBeamNeumannBC`. -/
@[simp, grind =]
theorem isBeamNeumannBC_iff {w gM gv : ℝ → E} {x : ℝ} :
    IsBeamNeumannBC w gM gv x ↔ iteratedDeriv 2 w x = gM x ∧ iteratedDeriv 3 w x = gv x :=
  by rfl

end BeamSpatialOp

section BeamTimeHarmonic

/-- Separable time-harmonic Euler–Bernoulli displacement field `W(x, t) = w(x) exp(-i ω t)`. -/
def timeHarmonicBeam (w : ℝ → ℂ) (ω : ℝ) (x t : ℝ) : ℂ :=
  w x * Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))

/-- Definitional expansion of `Papers.arxiv_2508_15343.timeHarmonicBeam`. -/
theorem timeHarmonicBeam_def (w : ℝ → ℂ) (ω : ℝ) (x t : ℝ) :
    timeHarmonicBeam w ω x t = w x * Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2508_15343.timeHarmonicBeam`. -/
@[simp, grind =]
theorem timeHarmonicBeam_apply (w : ℝ → ℂ) (ω : ℝ) (x t : ℝ) :
    timeHarmonicBeam w ω x t = w x * Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) := by rfl

/-- Single-time equivalence between `eulerBernoulliPDE` on `timeHarmonicBeam w ω` at `(x, t)` and
the frequency-domain spatial eigen-equation `(d²/dx²)(EI w'') - ρA ω² w = 0`. -/
theorem eulerBernoulliPDE_timeHarmonicBeam_at_iff {EI ρA : ℝ → ℝ} {w : ℝ → ℂ} {ω x t : ℝ} :
    eulerBernoulliPDE EI ρA (timeHarmonicBeam w ω) x t ↔
      eulerBernoulliSpatialOp EI w x - (ρA x * ω ^ 2) • w x = 0 := by
  let Et : ℂ := Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))
  have htm : iteratedDeriv 2 (timeHarmonicBeam w ω x) t = w x * (-((ω : ℂ) ^ 2) * Et) := by
    change iteratedDeriv 2 (fun s : ℝ ↦ w x * Complex.exp (-Complex.I * (ω : ℂ) * (s : ℂ))) t = _
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_two_timeHarmonicExp]
  rw [eulerBernoulliPDE_iff,
    show (fun y ↦ timeHarmonicBeam w ω y t) = fun y ↦ w y * Et from rfl,
    eulerBernoulliSpatialOp_mul_const EI w Et x, htm]
  have hfactor : eulerBernoulliSpatialOp EI w x * Et + ρA x • (w x * (-((ω : ℂ) ^ 2) * Et)) =
      (eulerBernoulliSpatialOp EI w x - (ρA x * ω ^ 2) • w x) * Et := by
    simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_pow]; ring
  rw [hfactor, mul_eq_zero]
  exact or_iff_left (Complex.exp_ne_zero _)

/-- **Time-harmonic separation for the functionally graded Euler–Bernoulli beam.**
`timeHarmonicBeam w ω` satisfies `eulerBernoulliPDE` at `x` for all times `t : ℝ` if and only if
`eulerBernoulliSpatialOp EI w x - (ρA x * ω ^ 2) • w x = 0`. -/
theorem eulerBernoulliPDE_timeHarmonicBeam_iff {EI ρA : ℝ → ℝ} {w : ℝ → ℂ} {ω x : ℝ} :
    (∀ t : ℝ, eulerBernoulliPDE EI ρA (timeHarmonicBeam w ω) x t) ↔
      eulerBernoulliSpatialOp EI w x - (ρA x * ω ^ 2) • w x = 0 := by
  simp only [eulerBernoulliPDE_timeHarmonicBeam_at_iff, forall_const]

/-- Real-mode specialization of `Papers.arxiv_2508_15343.eulerBernoulliPDE_timeHarmonicBeam_iff`.
-/
theorem eulerBernoulliPDE_timeHarmonicBeam_ofReal_iff {EI ρA w : ℝ → ℝ} {ω x : ℝ} :
    (∀ t : ℝ, eulerBernoulliPDE EI ρA (timeHarmonicBeam (fun y ↦ (w y : ℂ)) ω) x t) ↔
      eulerBernoulliSpatialOp EI w x - ρA x * ω ^ 2 * w x = 0 := by
  rw [eulerBernoulliPDE_timeHarmonicBeam_iff, eulerBernoulliSpatialOp_ofReal, Complex.real_smul,
    ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_eq_zero]

end BeamTimeHarmonic

/-! ### 3. Homogeneous Beam Boundary Conditions, Weak Form, and `L²(0, L)` Symmetry -/

section BeamBoundaryConditions

/-- Homogeneous simply supported boundary conditions `u(0) = u''(0) = u(L) = u''(L) = 0`. -/
def IsSimplySupportedBC (L : ℝ) (u : ℝ → ℝ) : Prop :=
  u 0 = 0 ∧ iteratedDeriv 2 u 0 = 0 ∧ u L = 0 ∧ iteratedDeriv 2 u L = 0

/-- Definitional expansion of `Papers.arxiv_2508_15343.IsSimplySupportedBC`. -/
theorem isSimplySupportedBC_def (L : ℝ) (u : ℝ → ℝ) : IsSimplySupportedBC L u =
    (u 0 = 0 ∧ iteratedDeriv 2 u 0 = 0 ∧ u L = 0 ∧ iteratedDeriv 2 u L = 0) := by rfl

/-- Characterization of `Papers.arxiv_2508_15343.IsSimplySupportedBC`. -/
@[simp, grind =]
theorem isSimplySupportedBC_iff {L : ℝ} {u : ℝ → ℝ} : IsSimplySupportedBC L u ↔
    u 0 = 0 ∧ iteratedDeriv 2 u 0 = 0 ∧ u L = 0 ∧ iteratedDeriv 2 u L = 0 := by rfl

/-- Homogeneous clamped (fixed–fixed) boundary conditions `u(0) = u'(0) = u(L) = u'(L) = 0`. -/
def IsFixedFixedBC (L : ℝ) (u : ℝ → ℝ) : Prop := u 0 = 0 ∧ deriv u 0 = 0 ∧ u L = 0 ∧ deriv u L = 0

/-- Definitional expansion of `Papers.arxiv_2508_15343.IsFixedFixedBC`. -/
theorem isFixedFixedBC_def (L : ℝ) (u : ℝ → ℝ) :
    IsFixedFixedBC L u = (u 0 = 0 ∧ deriv u 0 = 0 ∧ u L = 0 ∧ deriv u L = 0) := by rfl

/-- Characterization of `Papers.arxiv_2508_15343.IsFixedFixedBC`. -/
@[simp, grind =]
theorem isFixedFixedBC_iff {L : ℝ} {u : ℝ → ℝ} :
    IsFixedFixedBC L u ↔ u 0 = 0 ∧ deriv u 0 = 0 ∧ u L = 0 ∧ deriv u L = 0 := by rfl

/-- Clamped boundary conditions coincide with homogeneous Dirichlet conditions at `0` and `L`. -/
theorem isFixedFixedBC_iff_isBeamDirichletBC {L : ℝ} {u : ℝ → ℝ} :
    IsFixedFixedBC L u ↔ IsBeamDirichletBC u 0 0 0 ∧ IsBeamDirichletBC u 0 0 L := by
  simp only [isFixedFixedBC_iff, isBeamDirichletBC_iff, Pi.zero_apply, and_assoc]

/-- Homogeneous cantilever boundary conditions for an axially functionally graded beam on `[0, L]`:
`u(0) = u'(0) = 0`, `u''(L) = 0`, and `(EI u'')'(L) = 0`. -/
def IsFixedFreeGradedBC (EI : ℝ → ℝ) (L : ℝ) (u : ℝ → ℝ) : Prop :=
  u 0 = 0 ∧ deriv u 0 = 0 ∧ iteratedDeriv 2 u L = 0 ∧
    deriv (fun x ↦ EI x * iteratedDeriv 2 u x) L = 0

/-- Definitional expansion of `Papers.arxiv_2508_15343.IsFixedFreeGradedBC`. -/
theorem isFixedFreeGradedBC_def (EI : ℝ → ℝ) (L : ℝ) (u : ℝ → ℝ) :
    IsFixedFreeGradedBC EI L u = (u 0 = 0 ∧ deriv u 0 = 0 ∧ iteratedDeriv 2 u L = 0 ∧
      deriv (fun x ↦ EI x * iteratedDeriv 2 u x) L = 0) := by rfl

/-- Characterization of `Papers.arxiv_2508_15343.IsFixedFreeGradedBC`. -/
@[simp, grind =]
theorem isFixedFreeGradedBC_iff {EI : ℝ → ℝ} {L : ℝ} {u : ℝ → ℝ} :
    IsFixedFreeGradedBC EI L u ↔ u 0 = 0 ∧ deriv u 0 = 0 ∧ iteratedDeriv 2 u L = 0 ∧
      deriv (fun x ↦ EI x * iteratedDeriv 2 u x) L = 0 := by rfl

/-- Homogeneous cantilever boundary conditions `u(0) = u'(0) = u''(L) = u'''(L) = 0`. -/
def IsFixedFreeBC (L : ℝ) (u : ℝ → ℝ) : Prop :=
  u 0 = 0 ∧ deriv u 0 = 0 ∧ iteratedDeriv 2 u L = 0 ∧ iteratedDeriv 3 u L = 0

/-- Definitional expansion of `Papers.arxiv_2508_15343.IsFixedFreeBC`. -/
theorem isFixedFreeBC_def (L : ℝ) (u : ℝ → ℝ) : IsFixedFreeBC L u =
    (u 0 = 0 ∧ deriv u 0 = 0 ∧ iteratedDeriv 2 u L = 0 ∧ iteratedDeriv 3 u L = 0) := by rfl

/-- Characterization of `Papers.arxiv_2508_15343.IsFixedFreeBC`. -/
@[simp, grind =]
theorem isFixedFreeBC_iff {L : ℝ} {u : ℝ → ℝ} : IsFixedFreeBC L u ↔
    u 0 = 0 ∧ deriv u 0 = 0 ∧ iteratedDeriv 2 u L = 0 ∧ iteratedDeriv 3 u L = 0 := by rfl

/-- Uniform cantilever boundary conditions coincide with homogeneous Dirichlet at `0` and Neumann at
`L`. -/
theorem isFixedFreeBC_iff_dirichlet_neumann {L : ℝ} {u : ℝ → ℝ} :
    IsFixedFreeBC L u ↔ IsBeamDirichletBC u 0 0 0 ∧ IsBeamNeumannBC u 0 0 L := by
  simp only [isFixedFreeBC_iff, isBeamDirichletBC_iff, isBeamNeumannBC_iff,
    Pi.zero_apply, and_assoc]

/-- For nonzero constant flexural rigidity `c ≠ 0` and `u` of class `C³` at `L`, the graded
cantilever condition `IsFixedFreeGradedBC (fun _ ↦ c) L u` reduces to `IsFixedFreeBC L u`. -/
theorem isFixedFreeGradedBC_const_iff {c L : ℝ} {u : ℝ → ℝ} (hc : c ≠ 0)
    (hu : ContDiffAt ℝ 3 u L) :
    IsFixedFreeGradedBC (fun _ ↦ c) L u ↔ IsFixedFreeBC L u := by
  have hd2 : DifferentiableAt ℝ (iteratedDeriv 2 u) L :=
    (contDiffAt_iteratedDeriv (m := 1) (k := 2) hu (by norm_num)).differentiableAt one_ne_zero
  have hshear : deriv (fun x ↦ c * iteratedDeriv 2 u x) L = c * iteratedDeriv 3 u L := by
    rw [deriv_const_mul c hd2, ← iteratedDeriv_succ]
  rw [isFixedFreeGradedBC_iff, isFixedFreeBC_iff, hshear, mul_eq_zero, or_iff_right hc]

private lemma interval_ibp_one {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (L : ℝ) :
    ∫ x in (0 : ℝ)..L, deriv f x * g x =
      (f L * g L - f 0 * g 0) - ∫ x in (0 : ℝ)..L, f x * deriv g x := by
  have hfg : ∫ x in (0 : ℝ)..L, (deriv f x * g x + f x * deriv g x) = f L * g L - f 0 * g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ f x * g x)
      (fun x _ ↦ (hf.differentiable one_ne_zero x).hasDerivAt.mul
        (hg.differentiable one_ne_zero x).hasDerivAt)
      ((by fun_prop : Continuous fun x ↦ deriv f x * g x +
        f x * deriv g x).intervalIntegrable 0 L)
  rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun x ↦ deriv f x * g x).intervalIntegrable 0 L)
      ((by fun_prop : Continuous fun x ↦ f x * deriv g x).intervalIntegrable 0 L)] at hfg
  linarith

/-- **Exact weak-form integration-by-parts identity for the functionally graded Euler–Bernoulli
spatial operator on `[0, L]`.** For `EI` of class `C²` and `u, v` of class `C⁴`, integrating
`eulerBernoulliSpatialOp EI u x * v x` twice by parts yields the bending-energy bilinear form
`∫ x in 0..L, EI x * u''(x) * v''(x)` plus explicit shear-deflection and moment-slope boundary
terms at `0` and `L`. -/
theorem eulerBernoulliSpatialOp_ibp {EI u v : ℝ → ℝ} (hEI : ContDiff ℝ 2 EI)
    (hu : ContDiff ℝ 4 u) (hv : ContDiff ℝ 4 v) (L : ℝ) :
    ∫ x in (0 : ℝ)..L, eulerBernoulliSpatialOp EI u x * v x =
      (∫ x in (0 : ℝ)..L, EI x * iteratedDeriv 2 u x * iteratedDeriv 2 v x) +
        (deriv (fun x ↦ EI x * iteratedDeriv 2 u x) L * v L -
          deriv (fun x ↦ EI x * iteratedDeriv 2 u x) 0 * v 0) -
        (EI L * iteratedDeriv 2 u L * deriv v L -
          EI 0 * iteratedDeriv 2 u 0 * deriv v 0) := by
  let M : ℝ → ℝ := fun x ↦ EI x * iteratedDeriv 2 u x
  have hM : ContDiff ℝ 2 M := hEI.mul (contDiff_iteratedDeriv hu (by norm_num))
  have hM1 : ContDiff ℝ 1 (deriv M) := by
    simpa only [iteratedDeriv_one, Nat.cast_one] using
      contDiff_iteratedDeriv (m := 1) (k := 1) hM (by norm_num)
  have hvd1 : ContDiff ℝ 1 (deriv v) := by
    simpa only [iteratedDeriv_one, Nat.cast_one] using
      contDiff_iteratedDeriv (m := 1) (k := 1) hv (by norm_num)
  have h1 := interval_ibp_one hM1 (hv.of_le (by norm_num)) L
  have h2 := interval_ibp_one (hM.of_le (by norm_num)) hvd1 L
  have hM2 : deriv (deriv M) = iteratedDeriv 2 M := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hv2 : deriv (deriv v) = iteratedDeriv 2 v := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rw [hM2] at h1; rw [hv2] at h2
  change ∫ x in (0 : ℝ)..L, iteratedDeriv 2 M x * v x = _
  dsimp only [M] at h1 h2 ⊢; linarith

private lemma eulerBernoulliSpatialOp_weakForm_of_bdry_vanish {EI u v : ℝ → ℝ} {L : ℝ}
    (hEI : ContDiff ℝ 2 EI) (hu : ContDiff ℝ 4 u) (hv : ContDiff ℝ 4 v)
    (hshear : deriv (fun x ↦ EI x * iteratedDeriv 2 u x) L * v L -
      deriv (fun x ↦ EI x * iteratedDeriv 2 u x) 0 * v 0 = 0)
    (hmom : EI L * iteratedDeriv 2 u L * deriv v L -
      EI 0 * iteratedDeriv 2 u 0 * deriv v 0 = 0) :
    ∫ x in (0 : ℝ)..L, eulerBernoulliSpatialOp EI u x * v x =
      ∫ x in (0 : ℝ)..L, EI x * iteratedDeriv 2 u x * iteratedDeriv 2 v x := by
  rw [eulerBernoulliSpatialOp_ibp hEI hu hv L, hshear, hmom, add_zero, sub_zero]

private lemma eulerBernoulliSpatialOp_symm_of_weakForm {EI u v : ℝ → ℝ} {L : ℝ}
    (hw1 : ∫ x in (0 : ℝ)..L, eulerBernoulliSpatialOp EI u x * v x =
      ∫ x in (0 : ℝ)..L, EI x * iteratedDeriv 2 u x * iteratedDeriv 2 v x)
    (hw2 : ∫ x in (0 : ℝ)..L, eulerBernoulliSpatialOp EI v x * u x =
      ∫ x in (0 : ℝ)..L, EI x * iteratedDeriv 2 v x * iteratedDeriv 2 u x) :
    ∫ x in (0 : ℝ)..L, eulerBernoulliSpatialOp EI u x * v x =
      ∫ x in (0 : ℝ)..L, u x * eulerBernoulliSpatialOp EI v x := by
  rw [hw1, intervalIntegral.integral_congr fun x _ ↦ mul_comm (u x) _, hw2]
  exact intervalIntegral.integral_congr fun x _ ↦ by ring

private lemma bending_energy_nonneg {EI u : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hEI_nonneg : ∀ x ∈ Set.Icc 0 L, 0 ≤ EI x) :
    0 ≤ ∫ x in (0 : ℝ)..L, EI x * iteratedDeriv 2 u x * iteratedDeriv 2 u x :=
  intervalIntegral.integral_nonneg hL fun x hx ↦ by
    rw [mul_assoc]; exact mul_nonneg (hEI_nonneg x hx) (mul_self_nonneg _)

/-- Weak-form bending-energy identity under homogeneous simply supported boundary conditions. -/
theorem eulerBernoulliSpatialOp_weakForm_of_simplySupported {EI u v : ℝ → ℝ} {L : ℝ}
    (hEI : ContDiff ℝ 2 EI) (hu : ContDiff ℝ 4 u) (hv : ContDiff ℝ 4 v)
    (hu_bc : IsSimplySupportedBC L u) (hv_bc : IsSimplySupportedBC L v) :
    ∫ x in (0 : ℝ)..L, eulerBernoulliSpatialOp EI u x * v x =
      ∫ x in (0 : ℝ)..L, EI x * iteratedDeriv 2 u x * iteratedDeriv 2 v x :=
  eulerBernoulliSpatialOp_weakForm_of_bdry_vanish hEI hu hv
    (by simp only [hv_bc.1, hv_bc.2.2.1, mul_zero, sub_self])
    (by simp only [hu_bc.2.1, hu_bc.2.2.2, mul_zero, zero_mul, sub_self])

/-- Weak-form bending-energy identity when `v` satisfies homogeneous clamped boundary conditions. -/
theorem eulerBernoulliSpatialOp_weakForm_of_fixedFixed {EI u v : ℝ → ℝ} {L : ℝ}
    (hEI : ContDiff ℝ 2 EI) (hu : ContDiff ℝ 4 u) (hv : ContDiff ℝ 4 v)
    (hv_bc : IsFixedFixedBC L v) :
    ∫ x in (0 : ℝ)..L, eulerBernoulliSpatialOp EI u x * v x =
      ∫ x in (0 : ℝ)..L, EI x * iteratedDeriv 2 u x * iteratedDeriv 2 v x :=
  eulerBernoulliSpatialOp_weakForm_of_bdry_vanish hEI hu hv
    (by simp only [hv_bc.1, hv_bc.2.2.1, mul_zero, sub_self])
    (by simp only [hv_bc.2.1, hv_bc.2.2.2, mul_zero, sub_self])

/-- Weak-form bending-energy identity under homogeneous graded cantilever boundary conditions. -/
theorem eulerBernoulliSpatialOp_weakForm_of_fixedFreeGraded {EI u v : ℝ → ℝ} {L : ℝ}
    (hEI : ContDiff ℝ 2 EI) (hu : ContDiff ℝ 4 u) (hv : ContDiff ℝ 4 v)
    (hu_bc : IsFixedFreeGradedBC EI L u) (hv_bc : IsFixedFreeGradedBC EI L v) :
    ∫ x in (0 : ℝ)..L, eulerBernoulliSpatialOp EI u x * v x =
      ∫ x in (0 : ℝ)..L, EI x * iteratedDeriv 2 u x * iteratedDeriv 2 v x :=
  eulerBernoulliSpatialOp_weakForm_of_bdry_vanish hEI hu hv
    (by simp only [hu_bc.2.2.2, hv_bc.1, zero_mul, mul_zero, sub_self])
    (by simp only [hu_bc.2.2.1, hv_bc.2.1, mul_zero, zero_mul, sub_self])

/-- **`L²(0, L)` symmetry of `eulerBernoulliSpatialOp`** under simply supported BCs. -/
theorem eulerBernoulliSpatialOp_symm_of_simplySupported {EI u v : ℝ → ℝ} {L : ℝ}
    (hEI : ContDiff ℝ 2 EI) (hu : ContDiff ℝ 4 u) (hv : ContDiff ℝ 4 v)
    (hu_bc : IsSimplySupportedBC L u) (hv_bc : IsSimplySupportedBC L v) :
    ∫ x in (0 : ℝ)..L, eulerBernoulliSpatialOp EI u x * v x =
      ∫ x in (0 : ℝ)..L, u x * eulerBernoulliSpatialOp EI v x :=
  eulerBernoulliSpatialOp_symm_of_weakForm
    (eulerBernoulliSpatialOp_weakForm_of_simplySupported hEI hu hv hu_bc hv_bc)
    (eulerBernoulliSpatialOp_weakForm_of_simplySupported hEI hv hu hv_bc hu_bc)

/-- **`L²(0, L)` symmetry of `eulerBernoulliSpatialOp`** under clamped (`IsFixedFixedBC`) BCs. -/
theorem eulerBernoulliSpatialOp_symm_of_fixedFixed {EI u v : ℝ → ℝ} {L : ℝ}
    (hEI : ContDiff ℝ 2 EI) (hu : ContDiff ℝ 4 u) (hv : ContDiff ℝ 4 v)
    (hu_bc : IsFixedFixedBC L u) (hv_bc : IsFixedFixedBC L v) :
    ∫ x in (0 : ℝ)..L, eulerBernoulliSpatialOp EI u x * v x =
      ∫ x in (0 : ℝ)..L, u x * eulerBernoulliSpatialOp EI v x :=
  eulerBernoulliSpatialOp_symm_of_weakForm
    (eulerBernoulliSpatialOp_weakForm_of_fixedFixed hEI hu hv hv_bc)
    (eulerBernoulliSpatialOp_weakForm_of_fixedFixed hEI hv hu hu_bc)

/-- **`L²(0, L)` symmetry of `eulerBernoulliSpatialOp`** under graded cantilever BCs. -/
theorem eulerBernoulliSpatialOp_symm_of_fixedFreeGraded {EI u v : ℝ → ℝ} {L : ℝ}
    (hEI : ContDiff ℝ 2 EI) (hu : ContDiff ℝ 4 u) (hv : ContDiff ℝ 4 v)
    (hu_bc : IsFixedFreeGradedBC EI L u) (hv_bc : IsFixedFreeGradedBC EI L v) :
    ∫ x in (0 : ℝ)..L, eulerBernoulliSpatialOp EI u x * v x =
      ∫ x in (0 : ℝ)..L, u x * eulerBernoulliSpatialOp EI v x :=
  eulerBernoulliSpatialOp_symm_of_weakForm
    (eulerBernoulliSpatialOp_weakForm_of_fixedFreeGraded hEI hu hv hu_bc hv_bc)
    (eulerBernoulliSpatialOp_weakForm_of_fixedFreeGraded hEI hv hu hv_bc hu_bc)

/-- **Quadratic non-negativity of `eulerBernoulliSpatialOp`** under simply supported BCs. -/
theorem eulerBernoulliSpatialOp_quad_nonneg_of_simplySupported {EI u : ℝ → ℝ} {L : ℝ}
    (hEI : ContDiff ℝ 2 EI) (hu : ContDiff ℝ 4 u) (hu_bc : IsSimplySupportedBC L u) (hL : 0 ≤ L)
    (hEI_nonneg : ∀ x ∈ Set.Icc 0 L, 0 ≤ EI x) :
    0 ≤ ∫ x in (0 : ℝ)..L, eulerBernoulliSpatialOp EI u x * u x :=
  (eulerBernoulliSpatialOp_weakForm_of_simplySupported hEI hu hu hu_bc hu_bc).symm ▸
    bending_energy_nonneg hL hEI_nonneg

/-- **Quadratic non-negativity of `eulerBernoulliSpatialOp`** under clamped BCs. -/
theorem eulerBernoulliSpatialOp_quad_nonneg_of_fixedFixed {EI u : ℝ → ℝ} {L : ℝ}
    (hEI : ContDiff ℝ 2 EI) (hu : ContDiff ℝ 4 u) (hu_bc : IsFixedFixedBC L u) (hL : 0 ≤ L)
    (hEI_nonneg : ∀ x ∈ Set.Icc 0 L, 0 ≤ EI x) :
    0 ≤ ∫ x in (0 : ℝ)..L, eulerBernoulliSpatialOp EI u x * u x :=
  (eulerBernoulliSpatialOp_weakForm_of_fixedFixed hEI hu hu hu_bc).symm ▸
    bending_energy_nonneg hL hEI_nonneg

/-- **Quadratic non-negativity of `eulerBernoulliSpatialOp`** under graded cantilever BCs. -/
theorem eulerBernoulliSpatialOp_quad_nonneg_of_fixedFreeGraded {EI u : ℝ → ℝ} {L : ℝ}
    (hEI : ContDiff ℝ 2 EI) (hu : ContDiff ℝ 4 u) (hu_bc : IsFixedFreeGradedBC EI L u) (hL : 0 ≤ L)
    (hEI_nonneg : ∀ x ∈ Set.Icc 0 L, 0 ≤ EI x) :
    0 ≤ ∫ x in (0 : ℝ)..L, eulerBernoulliSpatialOp EI u x * u x :=
  (eulerBernoulliSpatialOp_weakForm_of_fixedFreeGraded hEI hu hu hu_bc hu_bc).symm ▸
    bending_energy_nonneg hL hEI_nonneg

/-- **Canonical benchmark sanity check (simply supported uniform Euler–Bernoulli beam).** For any
`0 < L`, `c : ℝ`, and `1 ≤ m`, `x ↦ sin(m π x / L)` satisfies `IsSimplySupportedBC L` and is a
continuous eigenfunction `IsContinuousEigenpair` of `eulerBernoulliSpatialOp (fun _ ↦ c)` on
`(0, L)` with eigenvalue `c * (m π / L) ^ 4`. -/
theorem isSimplySupportedBC_and_eigenpair_sin {L : ℝ} (hL : 0 < L) (c : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    let u : ℝ → ℝ := fun x ↦ Real.sin ((m : ℝ) * π * x / L)
    IsSimplySupportedBC L u ∧ IsContinuousEigenpair (eulerBernoulliSpatialOp (fun _ ↦ c))
      (fun v x ↦ v x ^ 2 + iteratedDeriv 2 v x ^ 2) (Set.Ioo 0 L) {0, L}
      (c * ((m : ℝ) * π / L) ^ 4) u := by
  intro u; let q : ℝ := (m : ℝ) * π / L
  have hrew : u = fun x ↦ Real.sin (q * x) := by ext x; dsimp only [u, q]; ring_nf
  have hd2 : iteratedDeriv 2 u = fun x ↦ -(q ^ 2) * Real.sin (q * x) := by
    rw [hrew, iteratedDeriv_comp_const_mul Real.contDiff_sin q]; ext x
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_sin,
      Real.deriv_cos]; ring
  have hd4 : iteratedDeriv 4 u = fun x ↦ q ^ 4 * u x := by
    have hu4 : iteratedDeriv 4 u = iteratedDeriv 2 (iteratedDeriv 2 u) := by
      rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
        ← Function.iterate_add_apply]
    rw [hu4, hd2]; ext x
    rw [iteratedDeriv_const_mul_field, ← hrew, congr_fun hd2 x, congr_fun hrew x]; ring
  have h0 : u 0 = 0 := by dsimp only [u]; simp
  have hL0 : u L = 0 := by
    dsimp only [u]; rw [mul_div_assoc, div_self hL.ne', mul_one]; exact Real.sin_nat_mul_pi m
  have hd2_0 : iteratedDeriv 2 u 0 = 0 := by rw [congr_fun hd2 0]; simp
  have hd2_L : iteratedDeriv 2 u L = 0 := by
    rw [congr_fun hd2 L, show q * L = (m : ℝ) * π by dsimp only [q]; field_simp [hL.ne'],
      Real.sin_nat_mul_pi m, mul_zero]
  refine ⟨⟨h0, hd2_0, hL0, hd2_L⟩, ⟨⟨L / (2 * (m : ℝ)), ?_, ?_⟩, fun x _ ↦ ?_, fun x hx ↦ ?_⟩⟩
  · have hm_pos : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    exact ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr (by nlinarith)⟩
  · dsimp only [u]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show (m : ℝ) * π * (L / (2 * (m : ℝ))) / L = π / 2 by field_simp [hL.ne', hm_ne],
      Real.sin_pi_div_two]
    exact one_ne_zero
  · rw [eulerBernoulliSpatialOp_const, congr_fun hd4 x, smul_eq_mul, smul_eq_mul, mul_assoc]
  · rcases hx with rfl | rfl <;> simp [h0, hd2_0, hL0, hd2_L]

/-- **Non-vacuity witness for graded cantilever boundary conditions.** For any `0 < L`, the
strictly varying positive flexural rigidity `EI(x) = 1 + x²` and smooth nontrivial displacement
`u(x) = x² (x - L)⁴` satisfy `ContDiff ℝ 2 EI`, `ContDiff ℝ 4 u`, positivity `0 < EI x`,
non-constancy `EI 0 ≠ EI L`, interior nontriviality on `(0, L)`, `IsFixedFreeGradedBC EI L u`, and
non-negative bending quadratic form. -/
theorem isFixedFreeGradedBC_graded_witness {L : ℝ} (hL : 0 < L) :
    let EI : ℝ → ℝ := fun x ↦ 1 + x ^ 2
    let u : ℝ → ℝ := fun x ↦ x ^ 2 * (x - L) ^ 4
    ContDiff ℝ 2 EI ∧ ContDiff ℝ 4 u ∧ (∀ x, 0 < EI x) ∧ EI 0 ≠ EI L ∧
      (∃ x ∈ Set.Ioo 0 L, u x ≠ 0) ∧ IsFixedFreeGradedBC EI L u ∧
      0 ≤ ∫ x in (0 : ℝ)..L, eulerBernoulliSpatialOp EI u x * u x := by
  intro EI u
  have hEI : ContDiff ℝ 2 EI := by dsimp only [EI]; fun_prop
  have hu : ContDiff ℝ 4 u := by dsimp only [u]; fun_prop
  have hEI_pos : ∀ x, 0 < EI x := fun x ↦ by dsimp only [EI]; positivity
  have hEI_ne : EI 0 ≠ EI L := by
    dsimp only [EI]; norm_num; exact hL.ne'
  have hnz : ∃ x ∈ Set.Ioo 0 L, u x ≠ 0 := by
    refine ⟨L / 2, ⟨by positivity, half_lt_self hL⟩, ?_⟩
    dsimp only [u]
    have h1 : (L / 2) ^ 2 ≠ 0 := pow_ne_zero 2 (by positivity)
    have h2 : (L / 2 - L) ^ 4 ≠ 0 := pow_ne_zero 4 (by linarith)
    exact mul_ne_zero h1 h2
  let Q : ℝ → ℝ := fun x ↦ 2 * (x - L) ^ 2 + 16 * x * (x - L) + 12 * x ^ 2
  have hu1 : ∀ x : ℝ, HasDerivAt u (2 * x * (x - L) ^ 4 + 4 * x ^ 2 * (x - L) ^ 3) x := fun x ↦ by
    have hx2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x :=
      (hasDerivAt_pow 2 x).congr_deriv (by norm_num)
    have hxL4 : HasDerivAt (fun t : ℝ ↦ (t - L) ^ 4) (4 * (x - L) ^ 3) x :=
      (((hasDerivAt_id x).sub_const L).pow 4).congr_deriv (by norm_num)
    exact (hx2.mul hxL4).congr_deriv (by ring)
  have hdu : deriv u = fun x ↦ 2 * x * (x - L) ^ 4 + 4 * x ^ 2 * (x - L) ^ 3 :=
    funext fun x ↦ (hu1 x).deriv
  have hu2 : ∀ x : ℝ, HasDerivAt (deriv u) ((x - L) ^ 2 * Q x) x := fun x ↦ by
    rw [hdu]
    have ht1 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
      simpa using (hasDerivAt_id x).const_mul 2
    have ht2 : HasDerivAt (fun t : ℝ ↦ (t - L) ^ 4) (4 * (x - L) ^ 3) x :=
      (((hasDerivAt_id x).sub_const L).pow 4).congr_deriv (by norm_num)
    have ht3 : HasDerivAt (fun t : ℝ ↦ 4 * t ^ 2) (8 * x) x :=
      ((hasDerivAt_pow 2 x).const_mul 4).congr_deriv (by norm_num; ring)
    have ht4 : HasDerivAt (fun t : ℝ ↦ (t - L) ^ 3) (3 * (x - L) ^ 2) x :=
      (((hasDerivAt_id x).sub_const L).pow 3).congr_deriv (by norm_num)
    exact ((ht1.mul ht2).add (ht3.mul ht4)).congr_deriv (by dsimp only [Q]; ring)
  have hd2u : iteratedDeriv 2 u = fun x ↦ (x - L) ^ 2 * Q x := by
    ext x
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    exact (hu2 x).deriv
  have hbc : IsFixedFreeGradedBC EI L u := by
    rw [isFixedFreeGradedBC_iff]
    refine ⟨by dsimp only [u]; simp, by rw [hdu]; simp, by rw [hd2u]; simp, ?_⟩
    have hfun : (fun x ↦ EI x * iteratedDeriv 2 u x) = fun x ↦ (x - L) ^ 2 * (EI x * Q x) := by
      ext x; rw [hd2u]; ring
    have hsq : HasDerivAt (fun x : ℝ ↦ (x - L) ^ 2) 0 L :=
      (((hasDerivAt_id L).sub_const L).pow 2).congr_deriv (by simp)
    have hPQ : DifferentiableAt ℝ (fun x ↦ EI x * Q x) L := by
      dsimp only [EI, Q]; fun_prop
    have hmul : HasDerivAt (fun x ↦ (x - L) ^ 2 * (EI x * Q x))
        (0 * (EI L * Q L) + (L - L) ^ 2 * deriv (fun x ↦ EI x * Q x) L) L :=
      hsq.mul hPQ.hasDerivAt
    rw [hfun, hmul.deriv]; ring
  exact ⟨hEI, hu, hEI_pos, hEI_ne, hnz, hbc,
    eulerBernoulliSpatialOp_quad_nonneg_of_fixedFreeGraded hEI hu hbc hL.le
      fun x _ ↦ (hEI_pos x).le⟩

end BeamBoundaryConditions

/-! ### 4. Planar Scalar Acoustic Wave Equation, Helmholtz Equation, and Sign Discrepancy -/

section AcousticHelmholtz

/-- First standard unit basis vector `(1, 0)` of `EuclideanSpace ℝ (Fin 2)`. -/
def planarBasisX : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

/-- Definitional expansion of `Papers.arxiv_2508_15343.planarBasisX`. -/
theorem planarBasisX_def : planarBasisX = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by rfl

/-- Coordinate evaluation of `Papers.arxiv_2508_15343.planarBasisX`. -/
@[simp, grind =]
theorem planarBasisX_apply (i : Fin 2) : planarBasisX i = if i = 0 then 1 else 0 := by
  simp [planarBasisX_def]

/-- Second standard unit basis vector `(0, 1)` of `EuclideanSpace ℝ (Fin 2)`. -/
def planarBasisY : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

/-- Definitional expansion of `Papers.arxiv_2508_15343.planarBasisY`. -/
theorem planarBasisY_def : planarBasisY = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by rfl

/-- Coordinate evaluation of `Papers.arxiv_2508_15343.planarBasisY`. -/
@[simp, grind =]
theorem planarBasisY_apply (i : Fin 2) : planarBasisY i = if i = 1 then 1 else 0 := by
  simp [planarBasisY_def]

/-- **Cartesian directional-derivative formula for the planar Laplacian.** When `fderiv ℝ P` is
differentiable at `x`, `Δ P x` equals the sum of second directional derivatives along
`planarBasisX` and `planarBasisY`. -/
theorem laplacian_planar_eq_add_directional {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : EuclideanSpace ℝ (Fin 2) → F} {x : EuclideanSpace ℝ (Fin 2)}
    (hP : DifferentiableAt ℝ (fderiv ℝ P) x) :
    Δ P x = fderiv ℝ (fun y ↦ fderiv ℝ P y planarBasisX) x planarBasisX +
      fderiv ℝ (fun y ↦ fderiv ℝ P y planarBasisY) x planarBasisY := by
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ) hP,
    Fin.sum_univ_two]
  simp only [EuclideanSpace.basisFun_apply, planarBasisX_def, planarBasisY_def]

/-- The 2D scalar acoustic wave equation `(1 / c²) ∂²p/∂t² = Δ p`. -/
def acousticWavePDE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (p : EuclideanSpace ℝ (Fin 2) → ℝ → E) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : Prop :=
  (1 / c ^ 2) • iteratedDeriv 2 (p x) t = Δ (fun y ↦ p y t) x

/-- Definitional expansion of `Papers.arxiv_2508_15343.acousticWavePDE`. -/
theorem acousticWavePDE_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (p : EuclideanSpace ℝ (Fin 2) → ℝ → E) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    acousticWavePDE c p x t = ((1 / c ^ 2) • iteratedDeriv 2 (p x) t = Δ (fun y ↦ p y t) x) := by
  rfl

/-- Characterization of `Papers.arxiv_2508_15343.acousticWavePDE`. -/
@[simp, grind =]
theorem acousticWavePDE_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℝ}
    {p : EuclideanSpace ℝ (Fin 2) → ℝ → E} {x : EuclideanSpace ℝ (Fin 2)} {t : ℝ} :
    acousticWavePDE c p x t ↔ (1 / c ^ 2) • iteratedDeriv 2 (p x) t = Δ (fun y ↦ p y t) x := by
  rfl

/-- Acoustic Dirichlet boundary condition `P x = gD x`. -/
def IsAcousticDirichletBC {E : Type*} (P gD : EuclideanSpace ℝ (Fin 2) → E)
    (x : EuclideanSpace ℝ (Fin 2)) : Prop := P x = gD x

/-- Definitional expansion of `Papers.arxiv_2508_15343.IsAcousticDirichletBC`. -/
theorem isAcousticDirichletBC_def {E : Type*} (P gD : EuclideanSpace ℝ (Fin 2) → E)
    (x : EuclideanSpace ℝ (Fin 2)) : IsAcousticDirichletBC P gD x = (P x = gD x) := by rfl

/-- Characterization of `Papers.arxiv_2508_15343.IsAcousticDirichletBC`. -/
@[simp, grind =]
theorem isAcousticDirichletBC_iff {E : Type*} {P gD : EuclideanSpace ℝ (Fin 2) → E}
    {x : EuclideanSpace ℝ (Fin 2)} : IsAcousticDirichletBC P gD x ↔ P x = gD x := by rfl

/-- Acoustic Neumann boundary condition `fderiv ℝ P x (nVec x) = gN x`. -/
def IsAcousticNeumannBC {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P gN : EuclideanSpace ℝ (Fin 2) → E)
    (nVec : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : Prop := fderiv ℝ P x (nVec x) = gN x

/-- Definitional expansion of `Papers.arxiv_2508_15343.IsAcousticNeumannBC`. -/
theorem isAcousticNeumannBC_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P gN : EuclideanSpace ℝ (Fin 2) → E)
    (nVec : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    IsAcousticNeumannBC P gN nVec x = (fderiv ℝ P x (nVec x) = gN x) := by rfl

/-- Characterization of `Papers.arxiv_2508_15343.IsAcousticNeumannBC`. -/
@[simp, grind =]
theorem isAcousticNeumannBC_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P gN : EuclideanSpace ℝ (Fin 2) → E}
    {nVec : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} :
    IsAcousticNeumannBC P gN nVec x ↔ fderiv ℝ P x (nVec x) = gN x := by rfl

/-- Separable time-harmonic acoustic pressure field `p(x, t) = P(x) exp(-i ω t)`. -/
def timeHarmonicPressure (P : EuclideanSpace ℝ (Fin 2) → ℂ) (ω : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℂ :=
  P x * Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))

/-- Definitional expansion of `Papers.arxiv_2508_15343.timeHarmonicPressure`. -/
theorem timeHarmonicPressure_def (P : EuclideanSpace ℝ (Fin 2) → ℂ) (ω : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    timeHarmonicPressure P ω x t = P x * Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2508_15343.timeHarmonicPressure`. -/
@[simp, grind =]
theorem timeHarmonicPressure_apply (P : EuclideanSpace ℝ (Fin 2) → ℂ) (ω : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    timeHarmonicPressure P ω x t = P x * Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) := by rfl

private lemma laplacian_mul_const_ne_zero (P : EuclideanSpace ℝ (Fin 2) → ℂ) {z : ℂ}
    (hz : z ≠ 0) (x : EuclideanSpace ℝ (Fin 2)) : Δ (fun y ↦ P y * z) x = Δ P x * z := by
  let l : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.mul ℝ ℂ).flip z) ((ContinuousLinearMap.mul ℝ ℂ).flip z⁻¹)
    (fun w ↦ mul_inv_cancel_right₀ hz w) (fun w ↦ inv_mul_cancel_right₀ hz w)
  rw [show (fun y ↦ P y * z) = l ∘ P from funext fun _ ↦ rfl,
    InnerProductSpace.laplacian_CLE_comp_left]; rfl

private lemma fderiv_ofReal_comp_planar {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : G → ℝ) (x : G) :
    fderiv ℝ (fun y ↦ (f y : ℂ)) x = Complex.ofRealCLM.comp (fderiv ℝ f x) := by
  by_cases hf : DifferentiableAt ℝ f x
  · exact (Complex.ofRealCLM.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  · have hnc : ¬ DifferentiableAt ℝ (fun y ↦ (f y : ℂ)) x := fun hc ↦ hf (by
      simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using
        Complex.reCLM.differentiableAt.comp x hc)
    rw [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hnc,
      ContinuousLinearMap.comp_zero]

private lemma laplacian_ofReal_planar (P : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : Δ (fun y ↦ (P y : ℂ)) x = (Δ P x : ℂ) := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let Φ : (E2 →L[ℝ] ℝ) →L[ℝ] (E2 →L[ℝ] ℂ) := Complex.ofRealCLM.postcomp E2
  let Ψ : (E2 →L[ℝ] ℂ) →L[ℝ] (E2 →L[ℝ] ℝ) := Complex.reCLM.postcomp E2
  have hfst : fderiv ℝ (fun y : E2 ↦ (P y : ℂ)) = Φ ∘ fderiv ℝ P := by
    ext y v; rw [fderiv_ofReal_comp_planar P y]; rfl
  have hsnd : fderiv ℝ (Φ ∘ fderiv ℝ P) x = Φ.comp (fderiv ℝ (fderiv ℝ P) x) := by
    by_cases hd : DifferentiableAt ℝ (fderiv ℝ P) x
    · exact (Φ.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
    · have hnd : ¬ DifferentiableAt ℝ (Φ ∘ fderiv ℝ P) x := fun hc ↦ hd (by
        have hretr : Ψ ∘ (Φ ∘ fderiv ℝ P) = fderiv ℝ P := by ext y v; simp [Φ, Ψ]
        rw [← hretr]; exact Ψ.differentiableAt.comp x hc)
      rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnd,
        ContinuousLinearMap.comp_zero]
  rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, hfst, hsnd,
    TauCeti.traceL_apply, TauCeti.traceL_apply, Complex.ofReal_sum]; rfl

/-- Single-time equivalence between the 2D acoustic wave equation on `timeHarmonicPressure P ω` at
`(x, t)` and the Helmholtz equation `Δ P x + k² • P x = 0` for `c ≠ 0` and `k = ω / c`. -/
theorem acousticWavePDE_timeHarmonicPressure_at_iff {P : EuclideanSpace ℝ (Fin 2) → ℂ}
    {c ω k : ℝ} (hc : c ≠ 0) (hk : k = ω / c) {x : EuclideanSpace ℝ (Fin 2)} {t : ℝ} :
    acousticWavePDE c (timeHarmonicPressure P ω) x t ↔ Δ P x + (k ^ 2) • P x = 0 := by
  let Et : ℂ := Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))
  have hEt : Et ≠ 0 := Complex.exp_ne_zero _
  have htm : iteratedDeriv 2 (timeHarmonicPressure P ω x) t = P x * (-((ω : ℂ) ^ 2) * Et) := by
    change iteratedDeriv 2 (fun s : ℝ ↦ P x * Complex.exp (-Complex.I * (ω : ℂ) * (s : ℂ))) t = _
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_two_timeHarmonicExp]
  have hkc : 1 / c ^ 2 * ω ^ 2 = k ^ 2 := by
    rw [show ω = k * c by rw [hk, div_mul_cancel₀ _ hc], mul_pow, mul_comm (k ^ 2) (c ^ 2),
      ← mul_assoc, one_div_mul_cancel (pow_ne_zero 2 hc), one_mul]
  rw [acousticWavePDE_iff,
    show (fun y ↦ timeHarmonicPressure P ω y t) = fun y ↦ P y * Et from rfl,
    laplacian_mul_const_ne_zero P hEt x, htm, ← sub_eq_zero]
  have hdiff : (1 / c ^ 2 : ℝ) • (P x * (-((ω : ℂ) ^ 2) * Et)) - Δ P x * Et =
      -((Δ P x + (k ^ 2) • P x) * Et) := by
    have hkcC : ((1 / c ^ 2 : ℝ) : ℂ) * (ω : ℂ) ^ 2 = ((k ^ 2 : ℝ) : ℂ) := by exact_mod_cast hkc
    simp only [Complex.real_smul]; linear_combination -(P x * Et) * hkcC
  rw [hdiff, neg_eq_zero, mul_eq_zero, or_iff_left hEt]

/-- **Time-harmonic Helmholtz reduction.** For nonzero sound speed `c ≠ 0` and wavenumber
`k = ω / c`, `timeHarmonicPressure P ω` satisfies `acousticWavePDE` at `x` for all `t : ℝ` if and
only if `Δ P x + (k ^ 2) • P x = 0`. -/
theorem acousticWavePDE_timeHarmonicPressure_iff {P : EuclideanSpace ℝ (Fin 2) → ℂ}
    {c ω k : ℝ} (hc : c ≠ 0) (hk : k = ω / c) {x : EuclideanSpace ℝ (Fin 2)} :
    (∀ t : ℝ, acousticWavePDE c (timeHarmonicPressure P ω) x t) ↔ Δ P x + (k ^ 2) • P x = 0 := by
  simp only [acousticWavePDE_timeHarmonicPressure_at_iff hc hk, forall_const]

/-- Real-amplitude corollary of
`Papers.arxiv_2508_15343.acousticWavePDE_timeHarmonicPressure_iff`. -/
theorem acousticWavePDE_timeHarmonicPressure_ofReal_iff {P : EuclideanSpace ℝ (Fin 2) → ℝ}
    {c ω k : ℝ} (hc : c ≠ 0) (hk : k = ω / c) {x : EuclideanSpace ℝ (Fin 2)} :
    (∀ t : ℝ, acousticWavePDE c (timeHarmonicPressure (fun y ↦ (P y : ℂ)) ω) x t) ↔
      Δ P x + k ^ 2 * P x = 0 := by
  rw [acousticWavePDE_timeHarmonicPressure_iff hc hk, laplacian_ofReal_planar, Complex.real_smul,
    ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_eq_zero]

/-- **Standing-wave Helmholtz sign counterexample.** On `Ω = (0, L) × (0, H)` (`0 < L`, `0 < H`)
with `0 < c`, `P(x) = cos(π x₀ / L)` at `ω = c (π / L)` and `k = ω / c` is `C^∞`, satisfies
`acousticWavePDE` on `Ω × ℝ`, satisfies homogeneous `IsAcousticNeumannBC` on all four walls,
satisfies `Δ P x + k² P x = 0`, yet satisfies `Δ P x - k² P x ≠ 0` at `(L / 4, H / 2) ∈ Ω`. -/
theorem helmholtz_sign_discrepancy_counterexample {L H c : ℝ} (hL : 0 < L) (hH : 0 < H)
    (hc : 0 < c) :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) :=
      (TauCeti.PDE.openBox ![0, 0] ![L, H] : Set (EuclideanSpace ℝ (Fin 2)))
    let P : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Real.cos (π * x 0 / L)
    let ω : ℝ := c * (π / L)
    let k : ℝ := ω / c
    ContDiff ℝ ⊤ P ∧
      (∀ x ∈ Ω, ∀ t : ℝ, acousticWavePDE c (timeHarmonicPressure (fun y ↦ (P y : ℂ)) ω) x t) ∧
      ((∀ x, x 0 = 0 → IsAcousticNeumannBC P 0 (fun _ ↦ planarBasisX) x) ∧
        (∀ x, x 0 = L → IsAcousticNeumannBC P 0 (fun _ ↦ planarBasisX) x) ∧
        (∀ x, x 1 = 0 → IsAcousticNeumannBC P 0 (fun _ ↦ planarBasisY) x) ∧
        (∀ x, x 1 = H → IsAcousticNeumannBC P 0 (fun _ ↦ planarBasisY) x)) ∧
      (∀ x, Δ P x + k ^ 2 * P x = 0) ∧ (∃ x ∈ Ω, Δ P x - k ^ 2 * P x ≠ 0) := by
  intro Ω P ω k
  let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  have hP_smooth : ContDiff ℝ ⊤ P := by
    have hc0 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := π₀.contDiff
    dsimp only [P]; fun_prop
  have hfderiv : ∀ x : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ P x = (-Real.sin (π * x 0 / L) * (π / L)) • π₀ := fun x ↦ by
    have hg : HasDerivAt (fun s : ℝ ↦ Real.cos (π * s / L))
        (-Real.sin (π * x 0 / L) * (π / L)) (x 0) := by
      convert (((hasDerivAt_id' (x 0)).const_mul π).div_const L).cos using 1; ring
    exact (hg.comp_hasFDerivAt x π₀.hasFDerivAt).fderiv
  have hfX : ∀ y : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ P y planarBasisX = -Real.sin (π * y 0 / L) * (π / L) := fun y ↦ by
    rw [hfderiv y]; simp [π₀, smul_eq_mul]
  have hfY : ∀ y : EuclideanSpace ℝ (Fin 2), fderiv ℝ P y planarBasisY = 0 := fun y ↦ by
    rw [hfderiv y]; simp [π₀, smul_eq_mul]
  have hk_eq : k = π / L := by dsimp only [k, ω]; exact mul_div_cancel_left₀ _ hc.ne'
  have hlap : ∀ x : EuclideanSpace ℝ (Fin 2), Δ P x = -(k ^ 2) * P x := fun x ↦ by
    have hdf2 : DifferentiableAt ℝ (fderiv ℝ P) x :=
      ((hP_smooth.of_le le_top : ContDiff ℝ 2 P).fderiv_right (m := 1) (by norm_num)).differentiable
        one_ne_zero x
    rw [laplacian_planar_eq_add_directional hdf2,
      show (fun y ↦ fderiv ℝ P y planarBasisX) = fun y ↦ -Real.sin (π * y 0 / L) * (π / L) from
        funext hfX,
      show (fun y ↦ fderiv ℝ P y planarBasisY) = fun _ ↦ (0 : ℝ) from funext hfY,
      fderiv_const_apply (0 : ℝ), zero_apply, add_zero]
    have hg2 : HasDerivAt (fun s : ℝ ↦ -Real.sin (π * s / L) * (π / L))
        (-(π / L) ^ 2 * Real.cos (π * x 0 / L)) (x 0) := by
      convert (((((hasDerivAt_id' (x 0)).const_mul π).div_const L).sin).neg).mul_const (π / L)
        using 1; ring
    have hfun2 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ -Real.sin (π * y 0 / L) * (π / L)) =
        (fun s ↦ -Real.sin (π * s / L) * (π / L)) ∘ π₀ := rfl
    rw [hfun2, (hg2.comp_hasFDerivAt x π₀.hasFDerivAt).fderiv]; simp [π₀, smul_eq_mul, hk_eq, P]
  have hhelm : ∀ x : EuclideanSpace ℝ (Fin 2), Δ P x + k ^ 2 * P x = 0 := fun x ↦ by
    rw [hlap x]; ring
  refine ⟨hP_smooth, fun x _ t ↦
      (acousticWavePDE_timeHarmonicPressure_ofReal_iff hc.ne' rfl).mpr (hhelm x) t,
    ⟨fun x hx0 ↦ by rw [isAcousticNeumannBC_iff, hfX x, hx0]; simp,
     fun x hxL ↦ by
       rw [isAcousticNeumannBC_iff, hfX x, hxL, mul_div_assoc, div_self hL.ne', mul_one,
         Real.sin_pi, neg_zero, zero_mul, Pi.zero_apply],
     fun x _ ↦ by rw [isAcousticNeumannBC_iff, hfY x, Pi.zero_apply],
     fun x _ ↦ by rw [isAcousticNeumannBC_iff, hfY x, Pi.zero_apply]⟩, hhelm, ?_⟩
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![L / 4, H / 2]
  refine ⟨x₀, ?_, ?_⟩
  · change x₀ ∈ TauCeti.PDE.openBox ![0, 0] ![L, H]
    rw [TauCeti.PDE.mem_openBox_iff]
    intro i; fin_cases i <;> exact ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
  · rw [hlap x₀]
    have hPx₀ : 0 < P x₀ := by
      dsimp only [P]
      rw [show x₀ 0 = L / 4 from rfl, show π * (L / 4) / L = π / 4 by field_simp [hL.ne'],
        Real.cos_pi_div_four]
      positivity
    linarith [mul_pos (sq_pos_of_pos (by rw [hk_eq]; positivity : 0 < k)) hPx₀]

end AcousticHelmholtz
end Papers.arxiv_2508_15343
