module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Charles, Deep Ray, Yue Yu, Joost
   Prins, Hugo Melchers, Michael R. A. Abdelmalik, Jeffrey Cochran, Assad A. Oberai, Thomas J.
   R. Hughes, Mats G. Larson, "An optimal Petrov-Galerkin framework for operator networks",
   arXiv:2503.04024, https://arxiv.org/abs/2503.04024. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.BoundaryTrace
public import PaperLib.Analysis.EllipticBoundarySystems.MixedPoincareTrace
public import PaperLib.NumericalAnalysis.FiniteElement.Galerkin
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram
public import TauCeti.Analysis.PDE.DirichletProblem

import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# Variational Formulation and Optimal Petrov–Galerkin Framework

This module formalizes Section 2 of Charles et al.,
*An optimal Petrov-Galerkin framework for operator networks* (`arXiv:2503.04024v1`) under standard
Lean axioms:

1. **Advection–Diffusion Bilinear Form** (`\eqref{eqn:pde}`, `\eqref{eqn:bilinear_form}`):
   defines the isotropic diffusion matrix `advectionDiffusionMatrix`, the continuous bilinear forms
   `advectionDiffusionForm` on $H^1(\Omega)$, `advectionDiffusionFormDirichlet` on $H^1_0(\Omega)$,
   and `advectionDiffusionFormMixed` on the mixed-Dirichlet subspace $H^1(\Omega, \Gamma_D)$,
   proving the integral evaluation formula and coercivity on $H^1_0(\Omega)$ both under Poincaré
   drift smallness and for divergence-free advection fields (via $C_c^\infty(\Omega)$ integration by
   parts).
2. **Weak Formulation and Lax–Milgram** (`\eqref{eqn:weak}`):
   constructs `pdeForcingFunctional` and `pdeForcingFunctionalMixed`, defines `IsWeakSolution`, and
   establishes unique solvability via `weakSolution` and `existsUnique_weakSolution`.
3. **Symmetrization, Optimal Norm, and Adjoint Problem** (`\eqref{eqn:riesz}`,
   `\eqref{eqn:weak2}`, `\eqref{eqn:weakform_for_psi}`, Assumption `\ref{as:phi_psi}`):
   constructs the adjoint weighting map `adjointWeighting` and, when $(V, \langle \iota\cdot,
   \iota\cdot \rangle)$ is Hilbert, the Riesz symmetrization operator `rieszSymm`.
4. **Optimal Approximation and Petrov–Galerkin Lemma** (`\eqref{eqn:opt_soln1}`,
   `\eqref{eqn:opt_cond1}`, `\eqref{eqn:pgform1}`, `\eqref{eqn:pgform2}`):
   proves the variational optimality equivalence `isBestApprox_iff_isOrthogonalCondition`,
   Petrov–Galerkin optimality (`pg_optimality_of_adjoint`, `pg_optimality_of_riesz`), the
   symmetrized Petrov–Galerkin equivalence `symmetrized_pg_iff_pg`, and unique Gram-mass matrix
   solvability (`pgSolution`, `existsUnique_pgSolution`, `existsUnique_bestApprox`).

## Main declarations

* `Papers.arxiv_2503_04024.advectionDiffusionMatrix`,
  `Papers.arxiv_2503_04024.advectionDiffusionForm`,
  `Papers.arxiv_2503_04024.advectionDiffusionFormDirichlet`,
  `Papers.arxiv_2503_04024.advectionDiffusionFormMixed`,
  `Papers.arxiv_2503_04024.isCoercive_advectionDiffusionFormDirichlet_of_poincare`,
  `Papers.arxiv_2503_04024.isCoercive_advectionDiffusionFormDirichlet_of_divFree`,
  `Papers.arxiv_2503_04024.isCoercive_advectionDiffusionFormDirichlet_of_contDiff_divFree`.
* `Papers.arxiv_2503_04024.pdeForcingFunctional`,
  `Papers.arxiv_2503_04024.pdeForcingFunctionalMixed`,
  `Papers.arxiv_2503_04024.IsWeakSolution`, `Papers.arxiv_2503_04024.weakSolution`,
  `Papers.arxiv_2503_04024.existsUnique_weakSolution`.
* `Papers.arxiv_2503_04024.adjointWeighting`,
  `Papers.arxiv_2503_04024.existsUnique_adjointWeighting`,
  `Papers.arxiv_2503_04024.rieszSymm`, `Papers.arxiv_2503_04024.symmetrized_weakForm_iff`.
* `Papers.arxiv_2503_04024.IsBestApprox`, `Papers.arxiv_2503_04024.IsOrthogonalCondition`,
  `Papers.arxiv_2503_04024.isBestApprox_iff_isOrthogonalCondition`,
  `Papers.arxiv_2503_04024.pg_optimality_of_adjoint`,
  `Papers.arxiv_2503_04024.pg_optimality_of_riesz`,
  `Papers.arxiv_2503_04024.symmetrized_pg_iff_pg`, `Papers.arxiv_2503_04024.pgSolution`,
  `Papers.arxiv_2503_04024.existsUnique_pgSolution`,
  `Papers.arxiv_2503_04024.existsUnique_bestApprox`,
  `Papers.arxiv_2503_04024.valueL_w1p0_injective`.

## Source correspondence

From `manuscript_arxiv_v1.tex` (`arXiv:2503.04024v1`):

* `\label{sec:problem_form}`, `\eqref{eqn:gen_pde}`, `\eqref{eqn:pde}`,
  `\eqref{eqn:bilinear_form}`: `advectionDiffusionMatrix`, `advectionDiffusionForm`,
  `advectionDiffusionFormDirichlet`, `advectionDiffusionFormMixed`,
  `isCoercive_advectionDiffusionFormDirichlet_of_poincare`,
  `isCoercive_advectionDiffusionFormDirichlet_of_divFree`,
  `isCoercive_advectionDiffusionFormDirichlet_of_contDiff_divFree`.
* `\eqref{eqn:weak}`: `pdeForcingFunctional`, `pdeForcingFunctionalMixed`, `IsWeakSolution`,
  `weakSolution`, `existsUnique_weakSolution`.
* `\eqref{eqn:riesz}`, `\eqref{eqn:weak2}`, `\eqref{eqn:weakform_for_psi}`, `\label{as:phi_psi}`:
  `adjointWeighting`, `existsUnique_adjointWeighting`, `rieszSymm`, `apply_eq_inner_rieszSymm`,
  `symmetrized_weakForm_iff`, `rieszSymm_adjointWeighting`, `adjointWeighting_rieszSymm`.
* `\eqref{eqn:opt_soln1}`, `\eqref{eqn:opt_cond1}`, `\eqref{eqn:pgform1}`, `\eqref{eqn:pgform2}`,
  Lemma 2.1 (Optimality of $\overline{u}$): `IsBestApprox`, `IsOrthogonalCondition`,
  `isBestApprox_iff_isOrthogonalCondition`, `pg_optimality_of_adjoint`, `pg_optimality_of_riesz`,
  `symmetrized_pg_iff_pg`, `pgSolutionCoeff`, `pgSolution`, `existsUnique_pgSolution`,
  `pgSolution_isBestApprox`, `existsUnique_bestApprox`.

## Formalization Notes

* In `\eqref{eqn:riesz}` (`a(u, w; g) = (u, R(w))_†`) and Assumption `\ref{as:phi_psi}` (`φ_i =
  R(ψ_i)`), the Riesz representation theorem on `(V, (·, ·)_†)` requires `(V, (·, ·)_†)` to be a
  complete Hilbert space (`hι : V ≃L[ℝ] H_dag` in `rieszSymm`). When `‖·‖_† = ‖·‖_{L²(Ω)}` on the
  infinite-dimensional Sobolev space `V = H¹_0(Ω)`, `(V, (·, ·)_{L²})` is incomplete; however, the
  adjoint formulation `\eqref{eqn:weakform_for_psi}` (`a(w, ψ_i; g) = (w, φ_i)_†`) holds for every
  continuous inner-product map `ι : V →L[ℝ] H_dag` via Lax–Milgram (`adjointWeighting`), and Lemma
  2.1 holds in full generality (`pg_optimality_of_adjoint`). Moreover, coercivity of the
  advection–diffusion form under `∇ · c = 0` on mixed-boundary spaces `H¹_D(Ω)` requires zero
  outflow on `Γ_η` (`c · n ≥ 0`); on `H¹_0(Ω)` (`Γ_η = ∅`) it holds unconditionally. See
  `README.md#formalization-notes` and `Papers.arxiv_2503_04024.Errata` for complete details
  and counterexamples.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_04024

open MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace Matrix

/-! ### Section 1: Advection–Diffusion Bilinear Form -/

section AdvectionDiffusion

/-- The isotropic diffusion matrix field `x ↦ κ(x) • I` on `EuclideanSpace ℝ (Fin d)`. -/
def advectionDiffusionMatrix {d : ℕ} (κ : EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
  fun x ↦ κ x • (1 : Matrix (Fin d) (Fin d) ℝ)

/-- Definitional unfolding of `advectionDiffusionMatrix`. -/
theorem advectionDiffusionMatrix_def {d : ℕ} (κ : EuclideanSpace ℝ (Fin d) → ℝ) :
    advectionDiffusionMatrix κ = fun x ↦ κ x • (1 : Matrix (Fin d) (Fin d) ℝ) := by rfl

/-- Pointwise evaluation of `advectionDiffusionMatrix`. -/
@[simp, grind =]
theorem advectionDiffusionMatrix_apply {d : ℕ} (κ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    advectionDiffusionMatrix κ x = κ x • (1 : Matrix (Fin d) (Fin d) ℝ) := by rfl

/-- Essentially bounded measurable diffusion and drift coefficients induce an essentially bounded
energy integrand field on `Ω`. -/
theorem memLp_advectionDiffusionIntegrand_of_bounds {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {κ : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {κ_max β : ℝ}
    (hκ_max : 0 ≤ κ_max)
    (hκ_meas : AEStronglyMeasurable κ
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hc_meas : AEStronglyMeasurable c
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hκ_bound : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), |κ x| ≤ κ_max)
    (hc_bound : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖c x‖ ≤ β) :
    MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (advectionDiffusionMatrix κ x) (c x) 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  refine TauCeti.PDE.memLp_energyIntegrand_of_bounds (gamma := 0) hκ_max
    (hκ_meas.smul aestronglyMeasurable_const) hc_meas aestronglyMeasurable_const
    (fun x hx η ξ ↦ ?_) hc_bound (fun _ _ ↦ by simp)
  simpa [advectionDiffusionMatrix_apply, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using
    TauCeti.PDE.abs_dotProduct_smul_one_mulVec_le_of_abs_le (hκ_bound x hx) η ξ

/-- The advection–diffusion continuous bilinear form on `W^{1,2}(Ω)`, defined by
`a(u, w) = ∫_Ω (κ ⟪∇u, ∇w⟫ + ⟪c, ∇u⟫ w)`. -/
def advectionDiffusionForm {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {κ : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hcoeff : MemLp
      (fun x ↦ TauCeti.PDE.energyIntegrand (advectionDiffusionMatrix κ x) (c x) 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    TauCeti.W1p volume Ω 2 →L[ℝ] TauCeti.W1p volume Ω 2 →L[ℝ] ℝ :=
  TauCeti.PDE.energyFormH1L hcoeff

/-- Definitional unfolding of `advectionDiffusionForm`. -/
theorem advectionDiffusionForm_def {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {κ : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hcoeff : MemLp
      (fun x ↦ TauCeti.PDE.energyIntegrand (advectionDiffusionMatrix κ x) (c x) 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    advectionDiffusionForm hcoeff = TauCeti.PDE.energyFormH1L hcoeff := by rfl

/-- Evaluation formula for `advectionDiffusionForm` on `W^{1,2}(Ω)`. -/
@[simp, grind =]
theorem advectionDiffusionForm_apply {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {κ : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hcoeff : MemLp
      (fun x ↦ TauCeti.PDE.energyIntegrand (advectionDiffusionMatrix κ x) (c x) 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u w : TauCeti.W1p volume Ω 2) :
    advectionDiffusionForm hcoeff u w =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (κ x * ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient w x⟫_ℝ +
          ⟪c x, TauCeti.W1p.gradient u x⟫_ℝ * TauCeti.W1p.value w x) := by
  rw [advectionDiffusionForm_def, TauCeti.PDE.energyFormH1L_apply, TauCeti.PDE.energyFormH1_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [TauCeti.PDE.energyIntegrand_apply, TauCeti.PDE.jetField_apply,
    TauCeti.PDE.matrixBilinearForm_apply, TauCeti.PDE.driftForm_apply,
    TauCeti.PDE.massForm_apply, advectionDiffusionMatrix_apply, Matrix.smul_mulVec,
    Matrix.one_mulVec, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

/-- The advection–diffusion continuous bilinear form restricted to the homogeneous Dirichlet space
`W^{1,2}_0(Ω)`. -/
def advectionDiffusionFormDirichlet {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {κ : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hcoeff : MemLp
      (fun x ↦ TauCeti.PDE.energyIntegrand (advectionDiffusionMatrix κ x) (c x) 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    TauCeti.W1p0 volume Ω 2 →L[ℝ] TauCeti.W1p0 volume Ω 2 →L[ℝ] ℝ :=
  TauCeti.PDE.energyFormH1L0 hcoeff

/-- Definitional unfolding of `advectionDiffusionFormDirichlet`. -/
theorem advectionDiffusionFormDirichlet_def {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {κ : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hcoeff : MemLp
      (fun x ↦ TauCeti.PDE.energyIntegrand (advectionDiffusionMatrix κ x) (c x) 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    advectionDiffusionFormDirichlet hcoeff = TauCeti.PDE.energyFormH1L0 hcoeff := by rfl

/-- Evaluation of `advectionDiffusionFormDirichlet` agrees with `advectionDiffusionForm` on the
underlying `W^{1,2}(Ω)` functions. -/
@[simp, grind =]
theorem advectionDiffusionFormDirichlet_apply {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {κ : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hcoeff : MemLp
      (fun x ↦ TauCeti.PDE.energyIntegrand (advectionDiffusionMatrix κ x) (c x) 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u w : TauCeti.W1p0 volume Ω 2) :
    advectionDiffusionFormDirichlet hcoeff u w =
      advectionDiffusionForm hcoeff (u : TauCeti.W1p volume Ω 2) (w : TauCeti.W1p volume Ω 2) := by
  change TauCeti.PDE.energyFormH1L0 hcoeff u w =
    TauCeti.PDE.energyFormH1L hcoeff (u : TauCeti.W1p volume Ω 2) (w : TauCeti.W1p volume Ω 2)
  exact (TauCeti.PDE.energyFormH1L0_apply hcoeff u w).trans
    (TauCeti.PDE.energyFormH1L_apply hcoeff _ _).symm

/-- Integral evaluation formula for `advectionDiffusionFormDirichlet`. -/
theorem advectionDiffusionFormDirichlet_eq_integral {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {κ : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hcoeff : MemLp
      (fun x ↦ TauCeti.PDE.energyIntegrand (advectionDiffusionMatrix κ x) (c x) 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u w : TauCeti.W1p0 volume Ω 2) :
    advectionDiffusionFormDirichlet hcoeff u w =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (κ x * ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x,
            TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x⟫_ℝ +
          ⟪c x, TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x⟫_ℝ *
            TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x) := by
  rw [advectionDiffusionFormDirichlet_apply, advectionDiffusionForm_apply]

/-- The advection–diffusion continuous bilinear form restricted to the mixed-Dirichlet Sobolev
subspace `H^1(Ω, Γ_D)`. -/
def advectionDiffusionFormMixed {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d)))
    {κ : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hcoeff : MemLp
      (fun x ↦ TauCeti.PDE.energyIntegrand (advectionDiffusionMatrix κ x) (c x) 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    TauCeti.PDE.scalarMixedDirichletSubmodule hd hΩ ΓD →L[ℝ]
      TauCeti.PDE.scalarMixedDirichletSubmodule hd hΩ ΓD →L[ℝ] ℝ :=
  (advectionDiffusionForm hcoeff).bilinearComp
    (TauCeti.PDE.scalarMixedDirichletSubmodule hd hΩ ΓD).subtypeL
    (TauCeti.PDE.scalarMixedDirichletSubmodule hd hΩ ΓD).subtypeL

/-- Definitional unfolding of `advectionDiffusionFormMixed`. -/
theorem advectionDiffusionFormMixed_def {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d)))
    {κ : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hcoeff : MemLp
      (fun x ↦ TauCeti.PDE.energyIntegrand (advectionDiffusionMatrix κ x) (c x) 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    advectionDiffusionFormMixed hd hΩ ΓD hcoeff =
      (advectionDiffusionForm hcoeff).bilinearComp
        (TauCeti.PDE.scalarMixedDirichletSubmodule hd hΩ ΓD).subtypeL
        (TauCeti.PDE.scalarMixedDirichletSubmodule hd hΩ ΓD).subtypeL := by rfl

/-- Evaluation of `advectionDiffusionFormMixed` agrees with `advectionDiffusionForm` on the
underlying `W^{1,2}(Ω)` functions. -/
@[simp, grind =]
theorem advectionDiffusionFormMixed_apply {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d)))
    {κ : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hcoeff : MemLp
      (fun x ↦ TauCeti.PDE.energyIntegrand (advectionDiffusionMatrix κ x) (c x) 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u w : TauCeti.PDE.scalarMixedDirichletSubmodule hd hΩ ΓD) :
    advectionDiffusionFormMixed hd hΩ ΓD hcoeff u w =
      advectionDiffusionForm hcoeff (u : TauCeti.W1p volume Ω 2) (w : TauCeti.W1p volume Ω 2) := by
  rfl

private lemma memLp_comp_clm {α F G : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : α → F} {p : ENNReal} (L : F →L[ℝ] G) (hf : MemLp f p μ) :
    MemLp (fun x ↦ L (f x)) p μ :=
  MemLp.mono' (hf.norm.const_mul ‖L‖)
    (L.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ L.le_opNorm (f x))

private def restrictJetBilin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P Q : (ℝ × E) →L[ℝ] (ℝ × E)) :
    ((ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ) →L[ℝ] ((ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ T.bilinearComp P Q
      map_add' := fun T₁ T₂ ↦ by
        apply ContinuousLinearMap.ext
        intro U
        apply ContinuousLinearMap.ext
        intro V
        simp
      map_smul' := fun r T ↦ by
        apply ContinuousLinearMap.ext
        intro U
        apply ContinuousLinearMap.ext
        intro V
        simp }
    (‖P‖ * ‖Q‖)
    fun T ↦ ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun U V ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.bilinearComp_apply]
      calc ‖T (P U) (Q V)‖
          ≤ ‖T‖ * ‖P U‖ * ‖Q V‖ := T.le_opNorm₂ (P U) (Q V)
        _ ≤ ‖T‖ * (‖P‖ * ‖U‖) * (‖Q‖ * ‖V‖) := by
          gcongr
          · exact P.le_opNorm U
          · exact Q.le_opNorm V
        _ = (‖P‖ * ‖Q‖ * ‖T‖) * ‖U‖ * ‖V‖ := by ring

private def jetProjSnd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (ℝ × E) →L[ℝ] (ℝ × E) :=
  (0 : (ℝ × E) →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ E)

private def jetProjFst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (ℝ × E) →L[ℝ] (ℝ × E) :=
  (ContinuousLinearMap.fst ℝ ℝ E).prod (0 : (ℝ × E) →L[ℝ] E)

private lemma memLp_principal_of_memLp_advectionDiffusion {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {κ : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hcoeff : MemLp
      (fun x ↦ TauCeti.PDE.energyIntegrand (advectionDiffusionMatrix κ x) (c x) 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (advectionDiffusionMatrix κ x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have hmap := memLp_comp_clm (restrictJetBilin jetProjSnd jetProjSnd) hcoeff
  refine hmap.ae_eq (Filter.Eventually.of_forall fun x ↦ ?_)
  apply ContinuousLinearMap.ext
  intro U
  apply ContinuousLinearMap.ext
  intro V
  simp [restrictJetBilin, jetProjSnd]

private lemma memLp_drift_of_memLp_advectionDiffusion {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {κ : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hcoeff : MemLp
      (fun x ↦ TauCeti.PDE.energyIntegrand (advectionDiffusionMatrix κ x) (c x) 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (0 : Matrix (Fin d) (Fin d) ℝ) (c x) 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have hmap := memLp_comp_clm (restrictJetBilin jetProjSnd jetProjFst) hcoeff
  refine hmap.ae_eq (Filter.Eventually.of_forall fun x ↦ ?_)
  apply ContinuousLinearMap.ext
  intro U
  apply ContinuousLinearMap.ext
  intro V
  simp [restrictJetBilin, jetProjSnd, jetProjFst]

private lemma memLp_drift_coe_of_memLp_advectionDiffusion {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {κ : EuclideanSpace ℝ (Fin d) → ℝ}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hcoeff : MemLp
      (fun x ↦ TauCeti.PDE.energyIntegrand (advectionDiffusionMatrix κ x) (c x) 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    MemLp c ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  let L : ((ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) →L[ℝ]
      EuclideanSpace ℝ (Fin d) :=
    LinearMap.mkContinuous
      { toFun := fun T ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
          ((T.flip ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))).comp
            (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))))
        map_add' := fun T₁ T₂ ↦ by
          apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective
          ext ξ
          simp
        map_smul' := fun r T ↦ by
          apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective
          ext ξ
          simp }
      1
      fun T ↦ by
        rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, LinearIsometryEquiv.norm_map]
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun ξ ↦ ?_
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
          ContinuousLinearMap.flip_apply]
        have h1 : ‖((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))‖ = 1 := by simp [Prod.norm_def]
        have h2 : ‖((0 : ℝ), ξ)‖ = ‖ξ‖ := by simp [Prod.norm_def]
        simpa [h1, h2] using T.le_opNorm₂ ((0 : ℝ), ξ) ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))
  have hmap := memLp_comp_clm L hcoeff
  refine hmap.ae_eq (Filter.Eventually.of_forall fun x ↦ ?_)
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective
  ext ξ
  simp [L]

private lemma memLp_drift_integrand_of_memLp_drift {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hc_bdd : MemLp c ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (0 : Matrix (Fin d) (Fin d) ℝ) (c x) 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ]
      ((ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) :=
    LinearMap.mkContinuous
      { toFun := fun b ↦ TauCeti.PDE.energyIntegrand (0 : Matrix (Fin d) (Fin d) ℝ) b 0
        map_add' := fun b₁ b₂ ↦ by
          apply ContinuousLinearMap.ext
          intro U
          apply ContinuousLinearMap.ext
          intro V
          simp [inner_add_left, add_mul]
        map_smul' := fun r b ↦ by
          apply ContinuousLinearMap.ext
          intro U
          apply ContinuousLinearMap.ext
          intro V
          simp [real_inner_smul_left]
          ring }
      1
      fun b ↦ TauCeti.PDE.opNorm_energyIntegrand_le_of_bounds (n := Fin d)
        (Lam := 0) (beta := ‖b‖) (gamma := 0) le_rfl (fun _ _ ↦ by simp) le_rfl (by simp)
        |>.trans_eq (by ring)
  simpa [L] using memLp_comp_clm L hc_bdd

private lemma mul_norm_sq_le_of_gradient_sub_value_bound {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {A B P q : ℝ} {u : TauCeti.W1p volume Ω 2}
    (hAB : 0 ≤ A + B)
    (hlower : A * ‖TauCeti.W1p.gradient u‖ ^ 2 - B * ‖TauCeti.W1p.value u‖ ^ 2 ≤ q)
    (hu : ‖TauCeti.W1p.value u‖ ≤ P * ‖TauCeti.W1p.gradient u‖) :
    (A - B * P ^ 2) / (P ^ 2 + 1) * ‖u‖ ^ 2 ≤ q := by
  have hP : 0 < P ^ 2 + 1 := by positivity
  have hnorm := TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u
  have hsq : ‖TauCeti.W1p.value u‖ ^ 2 ≤ P ^ 2 * ‖TauCeti.W1p.gradient u‖ ^ 2 := by
    nlinarith [mul_self_le_mul_self (norm_nonneg (TauCeti.W1p.value u)) hu]
  refine le_trans ?_ hlower
  rw [div_mul_eq_mul_div, div_le_iff₀ hP, hnorm]
  nlinarith [mul_nonneg hAB (sub_nonneg.2 hsq)]

/-- Coercivity of `advectionDiffusionFormDirichlet` on a slab-contained domain when the drift bound
`β` satisfies `β * max (b - a) 0 < κ_min`. -/
theorem isCoercive_advectionDiffusionFormDirichlet_of_poincare {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    {κ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {c : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    (hcoeff : MemLp
      (fun x ↦ TauCeti.PDE.energyIntegrand (advectionDiffusionMatrix κ x) (c x) 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    {κ_min β : ℝ} (hκ_pos : 0 < κ_min)
    (hκ_lower : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))), κ_min ≤ κ x)
    (hc_bound : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))), ‖c x‖ ≤ β)
    {i : Fin (d + 1)} {a b : ℝ}
    (hslab : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))), x i ∈ Set.Icc a b)
    (hsmall : β * max (b - a) 0 < κ_min) :
    IsCoercive (advectionDiffusionFormDirichlet hcoeff) := by
  let β' : ℝ := max β 0
  let P : ℝ := max (b - a) 0
  have hβ'_nonneg : 0 ≤ β' := le_max_right β 0
  have hP_nonneg : 0 ≤ P := le_max_right (b - a) 0
  have hsmall' : β' * P < κ_min := by
    have hlt := TauCeti.PDE.max_mul_max_lt_of_mul_lt hκ_pos hsmall
    rwa [show max (max (b - a) 0) 0 = P from max_eq_left hP_nonneg] at hlt
  have hCpos : 0 < (κ_min ^ 2 - β' ^ 2 * P ^ 2) / (2 * κ_min * (P ^ 2 + 1)) :=
    TauCeti.PDE.energyFormH1_poincare_constant_pos hβ'_nonneg hP_nonneg hsmall'
  refine TauCeti.PDE.isCoercive_energyFormH1L0 (c := 0) hcoeff hCpos fun w ↦ ?_
  have hgrad_int := TauCeti.PDE.integrable_norm_jetField_snd_sq (w : TauCeti.W1p volume Ω 2)
  have hval_int := TauCeti.PDE.integrable_jetField_fst_sq (w : TauCeti.W1p volume Ω 2)
  have hgard := TauCeti.PDE.garding_energyFormIntegral_self_of_bounds
    (μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (a := advectionDiffusionMatrix κ) (b := c) (c := 0)
    (U := TauCeti.PDE.jetField (w : TauCeti.W1p volume Ω 2)) hκ_pos
    (hκ_lower.mono fun x hx ξ ↦ by
      rw [advectionDiffusionMatrix_apply, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul, EuclideanSpace.real_norm_sq_eq]
      simp only [dotProduct, ← sq]
      exact mul_le_mul_of_nonneg_right hx (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (hc_bound.mono fun x hx ↦ hx.trans (le_max_left β 0))
    (Filter.Eventually.of_forall fun _ ↦ le_rfl)
    ((hgrad_int.const_mul (κ_min / 2)).sub (hval_int.const_mul (β' ^ 2 / (2 * κ_min))))
    (TauCeti.PDE.integrable_energyIntegrand_jetField hcoeff _ _)
  have hgard' :
      (κ_min / 2) * ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)‖ ^ 2 -
        (β' ^ 2 / (2 * κ_min)) * ‖TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2)‖ ^ 2 ≤
      TauCeti.PDE.energyFormH1 (advectionDiffusionMatrix κ) c 0
        (w : TauCeti.W1p volume Ω 2) (w : TauCeti.W1p volume Ω 2) := by
    have hsub := integral_sub (hgrad_int.const_mul (κ_min / 2))
      (hval_int.const_mul (β' ^ 2 / (2 * κ_min)))
    have hc1 := integral_const_mul (κ_min / 2)
      (fun x ↦ ‖(TauCeti.PDE.jetField (w : TauCeti.W1p volume Ω 2) x).2‖ ^ 2)
      (μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    have hc2 := integral_const_mul (β' ^ 2 / (2 * κ_min))
      (fun x ↦ (TauCeti.PDE.jetField (w : TauCeti.W1p volume Ω 2) x).1 ^ 2)
      (μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    have h1 := TauCeti.PDE.integral_norm_jetField_snd_sq_eq_norm_gradient_sq
      (w : TauCeti.W1p volume Ω 2)
    have h2 := TauCeti.PDE.integral_jetField_fst_sq_eq_norm_value_sq (w : TauCeti.W1p volume Ω 2)
    have hEq := hsub.trans (congrArg₂ (· - ·) (hc1.trans (congrArg _ h1))
      (hc2.trans (congrArg _ h2)))
    have hgard1 : TauCeti.PDE.energyFormIntegral
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))
          (advectionDiffusionMatrix κ) c 0
          (TauCeti.PDE.jetField (w : TauCeti.W1p volume Ω 2))
          (TauCeti.PDE.jetField (w : TauCeti.W1p volume Ω 2)) =
        TauCeti.PDE.energyFormH1 (advectionDiffusionMatrix κ) c 0
          (w : TauCeti.W1p volume Ω 2) (w : TauCeti.W1p volume Ω 2) :=
      (TauCeti.PDE.energyFormIntegral_def _ _ _ _ _ _).trans
        (TauCeti.PDE.energyFormH1_def _ _ _ _ _).symm
    exact hEq.symm.trans_le (hgard.trans_eq hgard1)
  have hslab' : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))), x i ∈ Set.Icc a (max a b) :=
    fun x hx ↦ Set.Icc_subset_Icc_right (le_max_right a b) (hslab x hx)
  have hpoinc : ‖TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2)‖ ≤
      P * ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)‖ := by
    have hPeq : max a b - a = P := by
      rcases le_total a b with hab | hba
      · rw [max_eq_right hab]; simp [P, sub_nonneg.2 hab]
      · rw [max_eq_left hba, sub_self, eq_comm]; simp [P, sub_nonpos.2 hba]
    rw [← hPeq]
    exact TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_slab hslab' w.2
  have hmul := mul_norm_sq_le_of_gradient_sub_value_bound
    (by positivity : 0 ≤ κ_min / 2 + β' ^ 2 / (2 * κ_min)) hgard' hpoinc
  have hconst : (κ_min / 2 - β' ^ 2 / (2 * κ_min) * P ^ 2) / (P ^ 2 + 1) =
      (κ_min ^ 2 - β' ^ 2 * P ^ 2) / (2 * κ_min * (P ^ 2 + 1)) := by field_simp
  rw [hconst] at hmul
  have hnw : ‖w‖ = ‖(w : TauCeti.W1p volume Ω 2)‖ := (Submodule.norm_coe w).symm
  have hnorm_eq : (κ_min ^ 2 - β' ^ 2 * P ^ 2) / (2 * κ_min * (P ^ 2 + 1)) * ‖w‖ ^ 2 =
      (κ_min ^ 2 - β' ^ 2 * P ^ 2) / (2 * κ_min * (P ^ 2 + 1)) *
        ‖(w : TauCeti.W1p volume Ω 2)‖ ^ 2 :=
    congrArg (fun t : ℝ ↦ (κ_min ^ 2 - β' ^ 2 * P ^ 2) / (2 * κ_min * (P ^ 2 + 1)) * t ^ 2) hnw
  exact hnorm_eq.trans_le hmul

private lemma pointwise_kappa_le_energyIntegrand {d : ℕ} {κ_min k : ℝ} (hk : κ_min ≤ k)
    (v : ℝ × EuclideanSpace ℝ (Fin d)) :
    κ_min * ‖v.2‖ ^ 2 ≤
      TauCeti.PDE.energyIntegrand (k • (1 : Matrix (Fin d) (Fin d) ℝ)) 0 0 v v := by
  rw [TauCeti.PDE.energyIntegrand_self]
  simp only [inner_zero_left, zero_mul, add_zero]
  have key : κ_min * ‖v.2‖ ^ 2 ≤ (k • (1 : Matrix (Fin d) (Fin d) ℝ)).toQuadraticForm' v.2 := by
    rw [Matrix.toQuadraticForm'_apply, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, EuclideanSpace.real_norm_sq_eq]
    simp only [dotProduct, ← sq]
    exact mul_le_mul_of_nonneg_right hk (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  convert key

/-- Coercivity of `advectionDiffusionFormDirichlet` on a slab-contained domain when `0 < κ_min ≤ κ`
a.e. and the advection pairing vanishes on `W^{1,2}_0(Ω)`. -/
theorem isCoercive_advectionDiffusionFormDirichlet_of_divFree {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    {κ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {c : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    (hcoeff : MemLp
      (fun x ↦ TauCeti.PDE.energyIntegrand (advectionDiffusionMatrix κ x) (c x) 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    {κ_min : ℝ} (hκ_pos : 0 < κ_min)
    (hκ_lower : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))), κ_min ≤ κ x)
    {i : Fin (d + 1)} {a b : ℝ}
    (hslab : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))), x i ∈ Set.Icc a b)
    (hdiv : ∀ u : TauCeti.W1p0 volume Ω 2,
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))),
        ⟪c x, TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x⟫_ℝ *
          TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x = 0) :
    IsCoercive (advectionDiffusionFormDirichlet hcoeff) := by
  let P : ℝ := max (b - a) 0
  have hP_nonneg : 0 ≤ P := le_max_right (b - a) 0
  have hCpos : 0 < κ_min / (P ^ 2 + 1) := by positivity
  have hprin : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (advectionDiffusionMatrix κ x) 0 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) :=
    memLp_principal_of_memLp_advectionDiffusion hcoeff
  have hdrift : MemLp
      (fun x ↦ TauCeti.PDE.energyIntegrand (0 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (c x) 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) :=
    memLp_drift_of_memLp_advectionDiffusion hcoeff
  refine TauCeti.PDE.isCoercive_energyFormH1L0 (c := 0) hcoeff hCpos fun w ↦ ?_
  have hsplit : TauCeti.PDE.energyFormH1 (advectionDiffusionMatrix κ) c 0
        (w : TauCeti.W1p volume Ω 2) (w : TauCeti.W1p volume Ω 2) =
      TauCeti.PDE.energyFormH1 (advectionDiffusionMatrix κ) 0 0
        (w : TauCeti.W1p volume Ω 2) (w : TauCeti.W1p volume Ω 2) +
      TauCeti.PDE.energyFormH1 0 c 0
        (w : TauCeti.W1p volume Ω 2) (w : TauCeti.W1p volume Ω 2) := by
    have h1 := TauCeti.PDE.integrable_energyIntegrand_jetField hprin
      (w : TauCeti.W1p volume Ω 2) (w : TauCeti.W1p volume Ω 2)
    have h2 := TauCeti.PDE.integrable_energyIntegrand_jetField hdrift
      (w : TauCeti.W1p volume Ω 2) (w : TauCeti.W1p volume Ω 2)
    have hsum := integral_add h1 h2
    have hcongr : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))),
          TauCeti.PDE.energyIntegrand (advectionDiffusionMatrix κ x) (c x) 0
            (TauCeti.PDE.jetField (w : TauCeti.W1p volume Ω 2) x)
            (TauCeti.PDE.jetField (w : TauCeti.W1p volume Ω 2) x) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))),
          (TauCeti.PDE.energyIntegrand (advectionDiffusionMatrix κ x) 0 0
            (TauCeti.PDE.jetField (w : TauCeti.W1p volume Ω 2) x)
            (TauCeti.PDE.jetField (w : TauCeti.W1p volume Ω 2) x) +
          TauCeti.PDE.energyIntegrand 0 (c x) 0
            (TauCeti.PDE.jetField (w : TauCeti.W1p volume Ω 2) x)
            (TauCeti.PDE.jetField (w : TauCeti.W1p volume Ω 2) x)) :=
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        simp [TauCeti.PDE.energyIntegrand_apply])
    exact (TauCeti.PDE.energyFormH1_def _ _ _ _ _).trans (hcongr.trans (hsum.trans
      (congrArg₂ (· + ·) (TauCeti.PDE.energyFormH1_def _ _ _ _ _).symm
        (TauCeti.PDE.energyFormH1_def _ _ _ _ _).symm)))
  have hdrift_zero : TauCeti.PDE.energyFormH1 0 c 0
      (w : TauCeti.W1p volume Ω 2) (w : TauCeti.W1p volume Ω 2) = 0 :=
    (TauCeti.PDE.energyFormH1_def _ _ _ _ _).trans <|
      (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        simp [TauCeti.PDE.energyIntegrand_apply, TauCeti.PDE.jetField_apply,
          TauCeti.PDE.driftForm_apply])).trans (hdiv w)
  have hprin_lb : κ_min * ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)‖ ^ 2 ≤
      TauCeti.PDE.energyFormH1 (advectionDiffusionMatrix κ) 0 0
        (w : TauCeti.W1p volume Ω 2) (w : TauCeti.W1p volume Ω 2) := by
    have hgrad_int := TauCeti.PDE.integrable_norm_jetField_snd_sq (w : TauCeti.W1p volume Ω 2)
    have hint := integral_mono_ae (hgrad_int.const_mul κ_min)
      (TauCeti.PDE.integrable_energyIntegrand_jetField hprin
        (w : TauCeti.W1p volume Ω 2) (w : TauCeti.W1p volume Ω 2))
      (hκ_lower.mono fun x hx ↦ pointwise_kappa_le_energyIntegrand hx _)
    have hc1 := integral_const_mul κ_min
      (fun x ↦ ‖(TauCeti.PDE.jetField (w : TauCeti.W1p volume Ω 2) x).2‖ ^ 2)
      (μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    have h1 := TauCeti.PDE.integral_norm_jetField_snd_sq_eq_norm_gradient_sq
      (w : TauCeti.W1p volume Ω 2)
    have hlhs := hc1.trans (congrArg _ h1)
    have hint' : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))),
          κ_min * ‖(TauCeti.PDE.jetField (w : TauCeti.W1p volume Ω 2) x).2‖ ^ 2 ≤
        TauCeti.PDE.energyFormH1 (advectionDiffusionMatrix κ) 0 0
          (w : TauCeti.W1p volume Ω 2) (w : TauCeti.W1p volume Ω 2) :=
      hint.trans_eq (TauCeti.PDE.energyFormH1_def _ _ _ _ _).symm
    exact hlhs.symm.trans_le hint'
  have hslab' : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))), x i ∈ Set.Icc a (max a b) :=
    fun x hx ↦ Set.Icc_subset_Icc_right (le_max_right a b) (hslab x hx)
  have hpoinc : ‖TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2)‖ ≤
      P * ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)‖ := by
    have hPeq : max a b - a = P := by
      rcases le_total a b with hab | hba
      · rw [max_eq_right hab]; simp [P, sub_nonneg.2 hab]
      · rw [max_eq_left hba, sub_self, eq_comm]; simp [P, sub_nonpos.2 hba]
    rw [← hPeq]
    exact TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_slab hslab' w.2
  have hmul := mul_norm_sq_le_of_gradient_sub_value_bound (by positivity : 0 ≤ κ_min + 0)
    (show κ_min * ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)‖ ^ 2 -
        0 * ‖TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2)‖ ^ 2 ≤
      TauCeti.PDE.energyFormH1 (advectionDiffusionMatrix κ) 0 0
        (w : TauCeti.W1p volume Ω 2) (w : TauCeti.W1p volume Ω 2) by
      simpa only [zero_mul, sub_zero] using hprin_lb) hpoinc
  have hcoeff_eq : κ_min / (P ^ 2 + 1) * ‖w‖ ^ 2 =
      (κ_min - 0 * P ^ 2) / (P ^ 2 + 1) * ‖(w : TauCeti.W1p volume Ω 2)‖ ^ 2 := by
    rw [zero_mul, sub_zero]
    exact congrArg (fun t : ℝ ↦ κ_min / (P ^ 2 + 1) * t ^ 2) (Submodule.norm_coe w).symm
  have hsplit' := (hsplit.trans (by rw [hdrift_zero, add_zero])).symm
  exact hcoeff_eq.trans_le (hmul.trans_eq hsplit')

private lemma hasFDerivAt_half_sq {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (φ : 𝓓(Ω, ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y ↦ (φ y) ^ 2 / 2)
      ((φ x) • fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x) x := by
  have hφ : HasFDerivAt (φ : EuclideanSpace ℝ (Fin d) → ℝ)
      (fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x) x :=
    (φ.contDiff.differentiable (by simp) x).hasFDerivAt
  have hsq : HasFDerivAt (fun y ↦ (φ y) ^ 2)
      (((2 : ℝ) * φ x) • fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x) x := by
    simpa [pow_one, smul_smul] using hφ.pow 2
  have hdiv2 : HasFDerivAt (fun y ↦ (2⁻¹ : ℝ) * (φ y) ^ 2)
      ((2⁻¹ : ℝ) • (((2 : ℝ) * φ x) • fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x)) x :=
    hsq.const_smul (2⁻¹ : ℝ)
  convert hdiv2 using 1
  · funext y
    ring
  · ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring

private lemma continuous_testHalfSq_mul_coord {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hc : ContDiffOn ℝ 1 c (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (φ : 𝓓(Ω, ℝ)) (i : Fin d) :
    Continuous (fun x ↦ ((φ x) ^ 2 / 2) *
      fderiv ℝ (fun y ↦ c y i) x (EuclideanSpace.single i 1)) := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (φ x) ^ 2 / 2
  have hgt : tsupport g ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    (closure_mono (Function.support_subset_iff.2 fun x hx hφ0 ↦ hx (by simp [g, hφ0]))).trans
      φ.tsupport_subset
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))
  · have hφc : ContinuousAt g x :=
      ((φ.contDiff.continuous.pow 2).div_const 2).continuousAt
    have hci : ContDiffOn ℝ 1 (fun y ↦ c y i) (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hc
    have hfc : ContinuousOn (fun y ↦ fderiv ℝ (fun z ↦ c z i) y (EuclideanSpace.single i 1))
        (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
      (hci.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).clm_apply continuousOn_const
    exact hφc.mul (hfc.continuousAt (Ω.isOpen.mem_nhds hx))
  · have hxcomp : x ∈ (tsupport g)ᶜ := fun hmem ↦ hx (hgt hmem)
    have hev : (fun y ↦ g y * fderiv ℝ (fun z ↦ c z i) y (EuclideanSpace.single i 1)) =ᶠ[nhds x]
        fun _ ↦ 0 := by
      filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hxcomp] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
    exact continuousAt_const.congr hev.symm

/-- For an essentially bounded `C¹` divergence-free velocity field `c` on `Ω`, the advection
diagonal pairing `∫_Ω ⟪c, ∇u⟫ u` vanishes for every `u ∈ W^{1,2}_0(Ω)`. -/
theorem integral_inner_gradient_mul_value_eq_zero_of_contDiff {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hc : ContDiffOn ℝ 1 c (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hc_bdd : MemLp c ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hdiv : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∑ i : Fin d, fderiv ℝ c x (EuclideanSpace.single i 1) i = 0)
    (u : TauCeti.W1p0 volume Ω 2) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ⟪c x, TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x⟫_ℝ *
        TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x = 0 := by
  have hdrift : MemLp
      (fun x ↦ TauCeti.PDE.energyIntegrand (0 : Matrix (Fin d) (Fin d) ℝ) (c x) 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    memLp_drift_integrand_of_memLp_drift hc_bdd
  let B : TauCeti.W1p volume Ω 2 →L[ℝ] TauCeti.W1p volume Ω 2 →L[ℝ] ℝ :=
    TauCeti.PDE.energyFormH1L hdrift
  have hB_eq : ∀ v : TauCeti.W1p volume Ω 2,
      B v v = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ⟪c x, TauCeti.W1p.gradient v x⟫_ℝ * TauCeti.W1p.value v x := fun v ↦ by
    rw [show B v v = TauCeti.PDE.energyFormH1L hdrift v v from rfl,
      TauCeti.PDE.energyFormH1L_apply, TauCeti.PDE.energyFormH1_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [TauCeti.PDE.energyIntegrand_apply, TauCeti.PDE.jetField_apply]
  have hclosed : IsClosed {v : TauCeti.W1p volume Ω 2 | B v v = 0} := by
    have hcont : Continuous fun v : TauCeti.W1p volume Ω 2 ↦ B v v :=
      B.isBoundedBilinearMap.continuous.comp (continuous_id.prodMk continuous_id)
    exact isClosed_eq hcont continuous_const
  have hmem := TauCeti.w1p0Submodule_subset_of_isClosed hclosed (fun φ ↦ ?_) u.2
  · rw [← hB_eq (u : TauCeti.W1p volume Ω 2)]
    exact hmem
  · rw [mem_ofPred_eq, hB_eq]
    have hval_ae := TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) φ
    have hgrad_ae : TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) := by
      rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
      exact TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 φ
    have hint_ae : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ⟪c x, TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) x⟫_ℝ *
          TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) x =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ⟪c x, ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ * φ x := by
      refine integral_congr_ae ?_
      filter_upwards [hgrad_ae, hval_ae] with x hgx hvx
      rw [hgx, hvx]
    rw [hint_ae]
    have hout : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ⟪c x, ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ * φ x =
        ∫ x, ⟪c x, ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ * φ x := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
      have hnot : x ∉ tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ) :=
        fun hmem' ↦ hx (φ.tsupport_subset hmem')
      simp [image_eq_zero_of_notMem_tsupport hnot]
    rw [hout]
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (φ x) ^ 2 / 2
    have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g := ((φ.contDiff.pow 2).div_const 2)
    have hg_supp : HasCompactSupport g :=
      φ.hasCompactSupport.mono fun x hx hφ0 ↦ hx (by simp [g, hφ0])
    have hg_tsupp : tsupport g ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
      (closure_mono (Function.support_subset_iff.2 fun x hx hφ0 ↦ hx (by simp [g, hφ0]))).trans
        φ.tsupport_subset
    obtain ⟨L, hg_lip⟩ :=
      (hg_cd.of_le (by simp)).lipschitzWith_of_hasCompactSupport hg_supp one_ne_zero
    have hld_eq : ∀ (i : Fin d) (x : EuclideanSpace ℝ (Fin d)),
        lineDeriv ℝ g x (EuclideanSpace.single i 1) =
          φ x * ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x i := fun i x ↦ by
      rw [(hg_cd.differentiable (by simp) x).lineDeriv_eq_fderiv,
        (hasFDerivAt_half_sq φ x).fderiv, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, ← inner_gradient_left, EuclideanSpace.inner_single_right]
      simp only [one_mul, starRingEnd_apply, star_trivial]
    have hpoint : ∀ x : EuclideanSpace ℝ (Fin d),
        ⟪c x, ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ * φ x =
          ∑ i : Fin d, lineDeriv ℝ g x (EuclideanSpace.single i 1) * c x i := fun x ↦ by
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hld_eq i x]
      ring
    have hint_sum : ∀ i : Fin d,
        Integrable (fun x ↦ lineDeriv ℝ g x (EuclideanSpace.single i 1) * c x i) volume := by
      intro i
      have hld_fderiv : (fun x ↦ lineDeriv ℝ g x (EuclideanSpace.single i 1) * c x i) =
          fun x ↦ fderiv ℝ g x (EuclideanSpace.single i 1) * c x i := by
        funext x
        rw [(hg_cd.differentiable (by simp) x).lineDeriv_eq_fderiv]
      rw [hld_fderiv]
      refine Continuous.integrable_of_hasCompactSupport ?_
        ((hg_supp.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)).mul_right)
      have hld_eq' : (fun x ↦ fderiv ℝ g x (EuclideanSpace.single i 1) * c x i) =
          fun x ↦ (φ x * ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x i) * c x i := by
        funext x
        rw [← (hg_cd.differentiable (by simp) x).lineDeriv_eq_fderiv, hld_eq i x]
      rw [hld_eq']
      refine continuous_iff_continuousAt.mpr fun x ↦ ?_
      by_cases hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))
      · have hc_at : ContinuousAt (fun y ↦ c y i) x :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.comp
            (hc.continuousOn.continuousAt (Ω.isOpen.mem_nhds hxΩ))
        have hφ_at : ContinuousAt (fun y ↦ φ y * ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) y i) x :=
          (φ.contDiff.continuous.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
            (φ.contDiff.continuous_gradient (by simp)))).continuousAt
        exact hφ_at.mul hc_at
      · have hxcomp : x ∈ (tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ))ᶜ :=
          fun hmem' ↦ hxΩ (φ.tsupport_subset hmem')
        have hev : (fun y ↦ (φ y * ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) y i) * c y i) =ᶠ[nhds x]
            fun _ ↦ 0 := by
          filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hxcomp] with y hy
          simp [image_eq_zero_of_notMem_tsupport hy]
        exact continuousAt_const.congr hev.symm
    have hdiv_int : ∀ i : Fin d,
        Integrable (fun x ↦ g x * fderiv ℝ (fun y ↦ c y i) x (EuclideanSpace.single i 1))
          volume := fun i ↦
      (continuous_testHalfSq_mul_coord hc φ i).integrable_of_hasCompactSupport hg_supp.mul_right
    have hibp : ∀ i : Fin d,
        ∫ x, lineDeriv ℝ g x (EuclideanSpace.single i 1) * c x i =
          -∫ x, g x * fderiv ℝ (fun y ↦ c y i) x (EuclideanSpace.single i 1) := fun i ↦ by
      have hci : ContDiffOn ℝ 1 (fun y ↦ c y i) (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hc
      exact TauCeti.integral_lineDeriv_mul_eq_neg_of_contDiffOn Ω.isOpen hci hg_lip hg_supp
        hg_tsupp (EuclideanSpace.single i 1)
    have hsum_zero : (fun x ↦
        ∑ i : Fin d, g x * fderiv ℝ (fun y ↦ c y i) x (EuclideanSpace.single i 1)) = 0 := by
      funext x
      by_cases hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))
      · have hcdiff : DifferentiableAt ℝ c x :=
          (hc.differentiableOn one_ne_zero x hxΩ).differentiableAt (Ω.isOpen.mem_nhds hxΩ)
        have hcoord : ∀ i : Fin d,
            fderiv ℝ (fun y ↦ c y i) x (EuclideanSpace.single i 1) =
              fderiv ℝ c x (EuclideanSpace.single i 1) i := fun i ↦ by
          have hcomp := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hcdiff.hasFDerivAt
          change fderiv ℝ ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ c) x (EuclideanSpace.single i 1) = _
          simpa using DFunLike.congr_fun hcomp.fderiv (EuclideanSpace.single i 1)
        simp_rw [← Finset.mul_sum, hcoord, hdiv x hxΩ, mul_zero, Pi.zero_apply]
      · have hnot : x ∉ tsupport g := fun hmem' ↦ hxΩ (hg_tsupp hmem')
        simp [g, image_eq_zero_of_notMem_tsupport hnot]
    simp_rw [hpoint]
    rw [integral_finsetSum _ (fun i _ ↦ hint_sum i),
      Finset.sum_congr rfl (fun i _ ↦ hibp i), Finset.sum_neg_distrib,
      ← integral_finsetSum _ (fun i _ ↦ hdiv_int i), hsum_zero]
    simp only [Pi.zero_def, integral_zero, neg_zero]

/-- On a bounded open domain `Ω`, any globally `C¹` divergence-free velocity field `c` has
vanishing advection diagonal pairing `∫_Ω ⟪c, ∇u⟫ u = 0` for all `u ∈ W^{1,2}_0(Ω)`. -/
theorem integral_inner_gradient_mul_value_eq_zero_of_contDiff_of_isBounded {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hc : ContDiff ℝ 1 c)
    (hdiv : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∑ i : Fin d, fderiv ℝ c x (EuclideanSpace.single i 1) i = 0)
    (u : TauCeti.W1p0 volume Ω 2) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ⟪c x, TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x⟫_ℝ *
        TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) x = 0 :=
  integral_inner_gradient_mul_value_eq_zero_of_contDiff hc.contDiffOn
    (ContinuousOn.memLp_top_restrict_of_subset_isCompact (f := c) hc.continuous.continuousOn
      hΩ.isCompact_closure Ω.isOpen.measurableSet subset_closure) hdiv u

/-- Coercivity of `advectionDiffusionFormDirichlet` on a slab-contained domain for any `C¹`
divergence-free velocity field `c` when `0 < κ_min ≤ κ` a.e. -/
theorem isCoercive_advectionDiffusionFormDirichlet_of_contDiff_divFree {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    {κ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {c : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    (hcoeff : MemLp
      (fun x ↦ TauCeti.PDE.energyIntegrand (advectionDiffusionMatrix κ x) (c x) 0) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    {κ_min : ℝ} (hκ_pos : 0 < κ_min)
    (hκ_lower : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))), κ_min ≤ κ x)
    {i : Fin (d + 1)} {a b : ℝ}
    (hslab : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))), x i ∈ Set.Icc a b)
    (hc_diff : ContDiffOn ℝ 1 c (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hdiv : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      ∑ j : Fin (d + 1), fderiv ℝ c x (EuclideanSpace.single j 1) j = 0) :
    IsCoercive (advectionDiffusionFormDirichlet hcoeff) :=
  isCoercive_advectionDiffusionFormDirichlet_of_divFree hcoeff hκ_pos hκ_lower hslab
    (integral_inner_gradient_mul_value_eq_zero_of_contDiff hc_diff
      (memLp_drift_coe_of_memLp_advectionDiffusion hcoeff) hdiv)

end AdvectionDiffusion

/-! ### Section 2: Weak Formulation and Lax–Milgram Solvability -/

section WeakFormulation

/-- The continuous linear PDE forcing functional `w ↦ ⟪f, w⟫_{L²(Ω)} + ⟪η, γ_{Γ_η} w⟫_{L²(Γ_η)}`
on `W^{1,2}(Ω)` for bulk source `f ∈ L²(Ω)` and Neumann flux `η ∈ L²(Γ_η)`. -/
def pdeForcingFunctional {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γη : Set (EuclideanSpace ℝ (Fin d)))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (η : Lp ℝ 2 ((TauCeti.PDE.euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γη)) :
    StrongDual ℝ (TauCeti.W1p volume Ω 2) :=
  (innerSL ℝ f).comp TauCeti.W1p.valueL +
    (innerSL ℝ η).comp (TauCeti.PDE.partialBoundaryTraceL hd hΩ Γη)

/-- Definitional unfolding of `pdeForcingFunctional`. -/
theorem pdeForcingFunctional_def {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γη : Set (EuclideanSpace ℝ (Fin d)))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (η : Lp ℝ 2 ((TauCeti.PDE.euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γη)) :
    pdeForcingFunctional hd hΩ Γη f η =
      (innerSL ℝ f).comp TauCeti.W1p.valueL +
        (innerSL ℝ η).comp (TauCeti.PDE.partialBoundaryTraceL hd hΩ Γη) := by rfl

/-- Pointwise evaluation of `pdeForcingFunctional`. -/
@[simp, grind =]
theorem pdeForcingFunctional_apply {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γη : Set (EuclideanSpace ℝ (Fin d)))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (η : Lp ℝ 2 ((TauCeti.PDE.euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γη))
    (w : TauCeti.W1p volume Ω 2) :
    pdeForcingFunctional hd hΩ Γη f η w =
      ⟪f, TauCeti.W1p.valueL w⟫_ℝ +
        ⟪η, TauCeti.PDE.partialBoundaryTraceL hd hΩ Γη w⟫_ℝ := by rfl

/-- Restriction of `pdeForcingFunctional` to the mixed-Dirichlet subspace `H^1(Ω, Γ_D)`. -/
def pdeForcingFunctionalMixed {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD Γη : Set (EuclideanSpace ℝ (Fin d)))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (η : Lp ℝ 2 ((TauCeti.PDE.euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γη)) :
    StrongDual ℝ (TauCeti.PDE.scalarMixedDirichletSubmodule hd hΩ ΓD) :=
  (pdeForcingFunctional hd hΩ Γη f η).comp
    (TauCeti.PDE.scalarMixedDirichletSubmodule hd hΩ ΓD).subtypeL

/-- Pointwise evaluation of `pdeForcingFunctionalMixed`. -/
@[simp, grind =]
theorem pdeForcingFunctionalMixed_apply {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD Γη : Set (EuclideanSpace ℝ (Fin d)))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (η : Lp ℝ 2 ((TauCeti.PDE.euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γη))
    (w : TauCeti.PDE.scalarMixedDirichletSubmodule hd hΩ ΓD) :
    pdeForcingFunctionalMixed hd hΩ ΓD Γη f η w =
      ⟪f, TauCeti.W1p.valueL (w : TauCeti.W1p volume Ω 2)⟫_ℝ +
        ⟪η, TauCeti.PDE.partialBoundaryTraceL hd hΩ Γη (w : TauCeti.W1p volume Ω 2)⟫_ℝ := by rfl

section AbstractWeak

variable {V : Type*}

/-- Abstract variational weak solution predicate: `u ∈ V` satisfies `a u w = ℓ w` for all test
vectors `w ∈ V`. -/
def IsWeakSolution [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (a : V →L[ℝ] V →L[ℝ] ℝ) (ℓ : StrongDual ℝ V) (u : V) : Prop :=
  ∀ w : V, a u w = ℓ w

/-- Definitional unfolding of `IsWeakSolution`. -/
theorem isWeakSolution_def [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (a : V →L[ℝ] V →L[ℝ] ℝ) (ℓ : StrongDual ℝ V) (u : V) :
    IsWeakSolution a ℓ u ↔ ∀ w : V, a u w = ℓ w := by rfl

/-- Characterization of `IsWeakSolution`. -/
@[simp, grind =]
theorem isWeakSolution_iff [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (a : V →L[ℝ] V →L[ℝ] ℝ) (ℓ : StrongDual ℝ V) (u : V) :
    IsWeakSolution a ℓ u ↔ ∀ w : V, a u w = ℓ w := by rfl

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The unique Lax–Milgram weak solution `u ∈ V` satisfying `a u w = ℓ w` for all `w ∈ V`. -/
def weakSolution {a : V →L[ℝ] V →L[ℝ] ℝ} (ha : IsCoercive a) (ℓ : StrongDual ℝ V) : V :=
  ha.solutionOfFunctional ℓ

/-- Definitional unfolding of `weakSolution`. -/
theorem weakSolution_def {a : V →L[ℝ] V →L[ℝ] ℝ} (ha : IsCoercive a) (ℓ : StrongDual ℝ V) :
    weakSolution ha ℓ = ha.solutionOfFunctional ℓ := by rfl

/-- Pointwise evaluation `a (weakSolution ha ℓ) w = ℓ w`. -/
@[simp, grind =]
theorem apply_weakSolution_eq {a : V →L[ℝ] V →L[ℝ] ℝ} (ha : IsCoercive a)
    (ℓ : StrongDual ℝ V) (w : V) : a (weakSolution ha ℓ) w = ℓ w := by
  exact ha.apply_solutionOfFunctional_eq ℓ w

/-- `weakSolution ha ℓ` satisfies the variational equation `IsWeakSolution a ℓ`. -/
theorem isWeakSolution_weakSolution {a : V →L[ℝ] V →L[ℝ] ℝ} (ha : IsCoercive a)
    (ℓ : StrongDual ℝ V) : IsWeakSolution a ℓ (weakSolution ha ℓ) := by
  exact fun w ↦ apply_weakSolution_eq ha ℓ w

/-- Uniqueness of weak solutions: any weak solution equals `weakSolution ha ℓ`. -/
theorem eq_weakSolution {a : V →L[ℝ] V →L[ℝ] ℝ} (ha : IsCoercive a)
    {ℓ : StrongDual ℝ V} {u : V} (hu : IsWeakSolution a ℓ u) : u = weakSolution ha ℓ := by
  exact ha.eq_solutionOfFunctional hu

/-- Equivalence between `IsWeakSolution a ℓ u` and `u = weakSolution ha ℓ`. -/
theorem isWeakSolution_iff_eq_weakSolution {a : V →L[ℝ] V →L[ℝ] ℝ} (ha : IsCoercive a)
    {ℓ : StrongDual ℝ V} {u : V} : IsWeakSolution a ℓ u ↔ u = weakSolution ha ℓ :=
  ⟨eq_weakSolution ha, fun h ↦ h ▸ isWeakSolution_weakSolution ha ℓ⟩

/-- Existence and uniqueness of a weak solution for any coercive continuous bilinear form on a real
Hilbert space (Lax–Milgram theorem). -/
theorem existsUnique_weakSolution {a : V →L[ℝ] V →L[ℝ] ℝ} (ha : IsCoercive a)
    (ℓ : StrongDual ℝ V) : ∃! u : V, IsWeakSolution a ℓ u := by
  exact ha.existsUnique_forall_eq ℓ

end AbstractWeak

end WeakFormulation

/-! ### Section 3: Symmetrization, Optimal Norm, and Adjoint Problem -/

section SymmetrizationAndAdjoint

section Adjoint

variable {V H_dag : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H_dag] [InnerProductSpace ℝ H_dag]

/-- The **adjoint weighting operator** `V →L[ℝ] V` associated with a coercive bilinear form `a` and
an inner-product embedding `ι : V →L[ℝ] H_dag`: it sends `φ : V` to the unique solution `ψ : V`
of the adjoint variational problem `∀ w : V, a w ψ = ⟪ι w, ι φ⟫_ℝ`. -/
def adjointWeighting {a : V →L[ℝ] V →L[ℝ] ℝ} (ha : IsCoercive a) (ι : V →L[ℝ] H_dag) :
    V →L[ℝ] V :=
  (ha.adjointDualSolution ι).comp ι

/-- Definitional unfolding of `adjointWeighting`. -/
theorem adjointWeighting_def {a : V →L[ℝ] V →L[ℝ] ℝ} (ha : IsCoercive a) (ι : V →L[ℝ] H_dag)
    (φ : V) : adjointWeighting ha ι φ = ha.adjointDualSolution ι (ι φ) := by rfl

/-- Adjoint variational identity `a w (adjointWeighting ha ι φ) = ⟪ι w, ι φ⟫_ℝ` for all `w`. -/
@[simp, grind =]
theorem apply_adjointWeighting_eq {a : V →L[ℝ] V →L[ℝ] ℝ} (ha : IsCoercive a)
    (ι : V →L[ℝ] H_dag) (w φ : V) : a w (adjointWeighting ha ι φ) = ⟪ι w, ι φ⟫_ℝ := by
  rw [adjointWeighting_def, ha.apply_adjointDualSolution_eq ι (ι φ) w, real_inner_comm]

/-- Uniqueness of the adjoint weighting function solving `∀ w : V, a w ψ = ⟪ι w, ι φ⟫_ℝ`. -/
theorem eq_adjointWeighting {a : V →L[ℝ] V →L[ℝ] ℝ} (ha : IsCoercive a)
    (ι : V →L[ℝ] H_dag) {φ ψ : V} (hψ : ∀ w : V, a w ψ = ⟪ι w, ι φ⟫_ℝ) :
    ψ = adjointWeighting ha ι φ := by
  exact ha.eq_adjointDualSolution ι fun w ↦ (hψ w).trans (real_inner_comm _ _)

/-- Existence and uniqueness of the adjoint weighting function `ψ : V` solving
`∀ w : V, a w ψ = ⟪ι w, ι φ⟫_ℝ`. -/
theorem existsUnique_adjointWeighting {a : V →L[ℝ] V →L[ℝ] ℝ} (ha : IsCoercive a)
    (ι : V →L[ℝ] H_dag) (φ : V) : ∃! ψ : V, ∀ w : V, a w ψ = ⟪ι w, ι φ⟫_ℝ :=
  ⟨adjointWeighting ha ι φ, fun w ↦ apply_adjointWeighting_eq ha ι w φ,
    fun _ hψ ↦ eq_adjointWeighting ha ι hψ⟩

end Adjoint

section RieszSymmetrization

variable {V H_dag : Type*}
  [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H_dag] [InnerProductSpace ℝ H_dag] [CompleteSpace H_dag]

/-- The **Riesz symmetrization operator** `R : V →L[ℝ] V` induced by a continuous bilinear form `a`
and a topological linear isomorphism `hι : V ≃L[ℝ] H_dag` onto a Hilbert space `H_dag`,
characterized by `a u w = ⟪hι u, hι (R w)⟫_ℝ` for all `u, w : V`. -/
def rieszSymm (a : V →L[ℝ] V →L[ℝ] ℝ) (hι : V ≃L[ℝ] H_dag) : V →L[ℝ] V :=
  hι.symm.toContinuousLinearMap.comp
    ((InnerProductSpace.toDual ℝ H_dag).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (((ContinuousLinearMap.compL ℝ H_dag V ℝ).flip hι.symm.toContinuousLinearMap).comp a.flip))

/-- Definitional unfolding of `rieszSymm`. -/
theorem rieszSymm_def (a : V →L[ℝ] V →L[ℝ] ℝ) (hι : V ≃L[ℝ] H_dag) (w : V) :
    rieszSymm a hι w =
      hι.symm ((InnerProductSpace.toDual ℝ H_dag).symm
        ((a.flip w).comp hι.symm.toContinuousLinearMap)) := by rfl

/-- Symmetrization identity `a u w = ⟪hι u, hι (rieszSymm a hι w)⟫_ℝ` for all `u, w : V`. -/
theorem apply_eq_inner_rieszSymm (a : V →L[ℝ] V →L[ℝ] ℝ) (hι : V ≃L[ℝ] H_dag) (u w : V) :
    a u w = ⟪hι u, hι (rieszSymm a hι w)⟫_ℝ := by
  rw [rieszSymm_def, hι.apply_symm_apply, real_inner_comm, InnerProductSpace.toDual_symm_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hι.symm_apply_apply,
    ContinuousLinearMap.flip_apply]

/-- Reversed symmetrization identity `⟪hι u, hι (rieszSymm a hι w)⟫_ℝ = a u w`
for `simp` and `grind`. -/
@[simp, grind =]
theorem inner_rieszSymm_eq (a : V →L[ℝ] V →L[ℝ] ℝ) (hι : V ≃L[ℝ] H_dag) (u w : V) :
    ⟪hι u, hι (rieszSymm a hι w)⟫_ℝ = a u w :=
  (apply_eq_inner_rieszSymm a hι u w).symm

/-- Equivalence between `rieszSymm a hι ψ = φ` and the adjoint variational problem
`∀ w : V, a w ψ = ⟪hι w, hι φ⟫_ℝ`. -/
theorem rieszSymm_eq_iff (a : V →L[ℝ] V →L[ℝ] ℝ) (hι : V ≃L[ℝ] H_dag) (ψ φ : V) :
    rieszSymm a hι ψ = φ ↔ ∀ w : V, a w ψ = ⟪hι w, hι φ⟫_ℝ := by
  constructor
  · intro h w; rw [apply_eq_inner_rieszSymm a hι w ψ, h]
  · intro h
    apply hι.injective
    have horth : ⟪hι (rieszSymm a hι ψ) - hι φ, hι (rieszSymm a hι ψ) - hι φ⟫_ℝ = 0 := by
      rw [inner_sub_right, inner_sub_left, inner_sub_left]
      have h1 := h (rieszSymm a hι ψ)
      have h2 := h φ
      rw [apply_eq_inner_rieszSymm a hι (rieszSymm a hι ψ) ψ, real_inner_comm] at h1
      rw [apply_eq_inner_rieszSymm a hι φ ψ] at h2
      linarith [real_inner_comm (hι (rieszSymm a hι ψ)) (hι φ)]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp horth)

/-- Alternate symmetrized weak formulation: `u` is a weak solution of `a u w = ℓ w` iff
`⟪hι u, hι (rieszSymm a hι w)⟫_ℝ = ℓ w` for all `w : V`. -/
theorem symmetrized_weakForm_iff (a : V →L[ℝ] V →L[ℝ] ℝ) (hι : V ≃L[ℝ] H_dag)
    (ℓ : StrongDual ℝ V) (u : V) :
    IsWeakSolution a ℓ u ↔ ∀ w : V, ⟪hι u, hι (rieszSymm a hι w)⟫_ℝ = ℓ w := by
  rw [isWeakSolution_iff]
  exact forall_congr' fun w ↦ by rw [apply_eq_inner_rieszSymm a hι]

/-- For a coercive form `a` on a Hilbert space `V`, `adjointWeighting` is a right inverse of
`rieszSymm`. -/
@[simp]
theorem rieszSymm_adjointWeighting {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
    [CompleteSpace V'] {a : V' →L[ℝ] V' →L[ℝ] ℝ} (ha : IsCoercive a)
    (hι : V' ≃L[ℝ] H_dag) (φ : V') :
    rieszSymm a hι (adjointWeighting ha hι.toContinuousLinearMap φ) = φ :=
  (rieszSymm_eq_iff a hι _ φ).mpr fun w ↦ apply_adjointWeighting_eq ha hι.toContinuousLinearMap w φ

/-- For a coercive form `a` on a Hilbert space `V`, `adjointWeighting` is a left inverse of
`rieszSymm`. -/
@[simp]
theorem adjointWeighting_rieszSymm {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
    [CompleteSpace V'] {a : V' →L[ℝ] V' →L[ℝ] ℝ} (ha : IsCoercive a)
    (hι : V' ≃L[ℝ] H_dag) (ψ : V') :
    adjointWeighting ha hι.toContinuousLinearMap (rieszSymm a hι ψ) = ψ :=
  (eq_adjointWeighting ha hι.toContinuousLinearMap fun w ↦ apply_eq_inner_rieszSymm a hι w ψ).symm

end RieszSymmetrization

end SymmetrizationAndAdjoint

/-! ### Section 4: Optimal Approximation and Petrov–Galerkin Optimality -/

section OptimalPetrovGalerkin

section OptimalityEquivalence

variable {V H_dag : Type*}
  [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H_dag] [InnerProductSpace ℝ H_dag]

/-- Best-approximation optimality predicate in the `‖ι ·‖` seminorm on a subspace `V_bar ⊆ V`:
`u_bar ∈ V_bar` minimizes `‖ι (u - w_bar)‖ ^ 2` over all `w_bar ∈ V_bar`. -/
def IsBestApprox (ι : V →L[ℝ] H_dag) (V_bar : Submodule ℝ V) (u u_bar : V) : Prop :=
  u_bar ∈ V_bar ∧ ∀ w_bar ∈ V_bar, ‖ι (u - u_bar)‖ ^ 2 ≤ ‖ι (u - w_bar)‖ ^ 2

/-- Definitional unfolding of `IsBestApprox`. -/
theorem isBestApprox_def (ι : V →L[ℝ] H_dag) (V_bar : Submodule ℝ V) (u u_bar : V) :
    IsBestApprox ι V_bar u u_bar ↔
      u_bar ∈ V_bar ∧ ∀ w_bar ∈ V_bar, ‖ι (u - u_bar)‖ ^ 2 ≤ ‖ι (u - w_bar)‖ ^ 2 := by rfl

/-- Characterization of `IsBestApprox`. -/
@[simp, grind =]
theorem isBestApprox_iff (ι : V →L[ℝ] H_dag) (V_bar : Submodule ℝ V) (u u_bar : V) :
    IsBestApprox ι V_bar u u_bar ↔
      u_bar ∈ V_bar ∧ ∀ w_bar ∈ V_bar, ‖ι (u - u_bar)‖ ^ 2 ≤ ‖ι (u - w_bar)‖ ^ 2 := by rfl

/-- Galerkin orthogonality optimality predicate in the `⟪ι ·, ι ·⟫` semi-inner product:
`u_bar ∈ V_bar` and the error `u - u_bar` is `ι`-orthogonal to `V_bar`. -/
def IsOrthogonalCondition (ι : V →L[ℝ] H_dag) (V_bar : Submodule ℝ V) (u u_bar : V) : Prop :=
  u_bar ∈ V_bar ∧ ∀ w_bar ∈ V_bar, ⟪ι (u - u_bar), ι w_bar⟫_ℝ = 0

/-- Definitional unfolding of `IsOrthogonalCondition`. -/
theorem isOrthogonalCondition_def (ι : V →L[ℝ] H_dag) (V_bar : Submodule ℝ V) (u u_bar : V) :
    IsOrthogonalCondition ι V_bar u u_bar ↔
      u_bar ∈ V_bar ∧ ∀ w_bar ∈ V_bar, ⟪ι (u - u_bar), ι w_bar⟫_ℝ = 0 := by rfl

/-- Characterization of `IsOrthogonalCondition`. -/
@[simp, grind =]
theorem isOrthogonalCondition_iff (ι : V →L[ℝ] H_dag) (V_bar : Submodule ℝ V) (u u_bar : V) :
    IsOrthogonalCondition ι V_bar u u_bar ↔
      u_bar ∈ V_bar ∧ ∀ w_bar ∈ V_bar, ⟪ι (u - u_bar), ι w_bar⟫_ℝ = 0 := by rfl

/-- Variational characterization of best approximation: `u_bar` minimizes `‖ι (u - w_bar)‖ ^ 2`
over `V_bar` if and only if `⟪ι (u - u_bar), ι w_bar⟫_ℝ = 0` for all `w_bar ∈ V_bar`. -/
theorem isBestApprox_iff_isOrthogonalCondition (ι : V →L[ℝ] H_dag) (V_bar : Submodule ℝ V)
    (u u_bar : V) : IsBestApprox ι V_bar u u_bar ↔ IsOrthogonalCondition ι V_bar u u_bar := by
  rw [isBestApprox_iff, isOrthogonalCondition_iff]
  refine and_congr_right fun hu_bar ↦ ⟨fun hbest w_bar hw_bar ↦ ?_, fun horth w_bar hw_bar ↦ ?_⟩
  · by_cases hnw : ‖ι w_bar‖ = 0
    · have habs : |⟪ι (u - u_bar), ι w_bar⟫_ℝ| ≤ 0 := by
        simpa [hnw] using abs_real_inner_le_norm (ι (u - u_bar)) (ι w_bar)
      exact abs_eq_zero.mp (le_antisymm habs (abs_nonneg _))
    · have hnw_pos : 0 < ‖ι w_bar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hnw)
      have hs_pos : 0 < ‖ι w_bar‖ ^ 2 := sq_pos_of_pos hnw_pos
      let r : ℝ := ⟪ι (u - u_bar), ι w_bar⟫_ℝ
      let s : ℝ := ‖ι w_bar‖ ^ 2
      let t : ℝ := r / s
      have hmem : u_bar + t • w_bar ∈ V_bar := V_bar.add_mem hu_bar (V_bar.smul_mem t hw_bar)
      have hle := hbest (u_bar + t • w_bar) hmem
      have hdiff : ι (u - (u_bar + t • w_bar)) = ι (u - u_bar) - t • ι w_bar := by
        rw [show u - (u_bar + t • w_bar) = u - u_bar - t • w_bar by abel, map_sub, map_smul]
      rw [hdiff, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_right] at hle
      have hquad : 0 ≤ t ^ 2 * s - 2 * t * r := by linarith
      have hr2 : r ^ 2 / s ≤ 0 := by
        have hid : t ^ 2 * s - 2 * t * r = -(r ^ 2 / s) := by
          dsimp only [t]; field_simp [hs_pos.ne']; ring
        linarith
      have hsq_nonpos : r ^ 2 ≤ 0 := by
        have := mul_le_mul_of_nonneg_right hr2 hs_pos.le
        rwa [div_mul_cancel₀ _ hs_pos.ne', zero_mul] at this
      exact sq_eq_zero_iff.mp (le_antisymm hsq_nonpos (sq_nonneg r))
  · have hsum : ι (u - w_bar) = ι (u - u_bar) + ι (u_bar - w_bar) := by
      rw [← map_add]; congr 1; abel
    have hdiff_mem : u_bar - w_bar ∈ V_bar := V_bar.sub_mem hu_bar hw_bar
    rw [hsum, norm_add_sq_real, horth (u_bar - w_bar) hdiff_mem, mul_zero, add_zero]
    linarith [sq_nonneg ‖ι (u_bar - w_bar)‖]

/-- **Petrov–Galerkin optimality via the adjoint problem**: if `u` solves `IsWeakSolution a ℓ u`,
`u_bar ∈ span Φ` solves the Petrov–Galerkin problem `a u_bar w = ℓ w` for all `w ∈ span Ψ`, and
`a w (Ψ i) = ⟪ι w, ι (Φ i)⟫_ℝ`, then `u_bar` satisfies both the orthogonality condition and the
best-approximation optimality in `span Φ`. -/
theorem pg_optimality_of_adjoint {N : ℕ} (a : V →L[ℝ] V →L[ℝ] ℝ) (ι : V →L[ℝ] H_dag)
    (ℓ : StrongDual ℝ V) (Φ Ψ : Fin N → V) {u u_bar : V}
    (hu : IsWeakSolution a ℓ u) (hu_bar_mem : u_bar ∈ Submodule.span ℝ (Set.range Φ))
    (hu_bar_pg : ∀ w ∈ Submodule.span ℝ (Set.range Ψ), a u_bar w = ℓ w)
    (hadj : ∀ (i : Fin N) (w : V), a w (Ψ i) = ⟪ι w, ι (Φ i)⟫_ℝ) :
    IsOrthogonalCondition ι (Submodule.span ℝ (Set.range Φ)) u u_bar ∧
      IsBestApprox ι (Submodule.span ℝ (Set.range Φ)) u u_bar := by
  have horth : IsOrthogonalCondition ι (Submodule.span ℝ (Set.range Φ)) u u_bar := by
    rw [isOrthogonalCondition_iff]
    refine ⟨hu_bar_mem, fun w_bar hw_bar ↦ ?_⟩
    refine Submodule.span_induction (p := fun w _ ↦ ⟪ι (u - u_bar), ι w⟫_ℝ = 0)
      ?_ (by simp) (fun x y _ _ hx hy ↦ by rw [map_add, inner_add_right, hx, hy, add_zero])
      (fun r x _ hx ↦ by rw [map_smul, real_inner_smul_right, hx, mul_zero]) hw_bar
    rintro _ ⟨i, rfl⟩
    have hΨ_mem : Ψ i ∈ Submodule.span ℝ (Set.range Ψ) := Submodule.subset_span ⟨i, rfl⟩
    rw [map_sub, inner_sub_left, ← hadj i u, ← hadj i u_bar,
      (isWeakSolution_iff a ℓ u).mp hu (Ψ i), hu_bar_pg (Ψ i) hΨ_mem, sub_self]
  exact ⟨horth, (isBestApprox_iff_isOrthogonalCondition ι _ u u_bar).mpr horth⟩

/-- **Symmetrized Petrov–Galerkin equivalence**: when `∀ i w, a w (Ψ i) = ⟪ι w, ι (Φ i)⟫_ℝ`,
the discrete Petrov–Galerkin equation `∀ w ∈ span Ψ, a u_bar w = ℓ w` is equivalent to the
symmetrized condition `∀ i, ⟪ι u_bar, ι (Φ i)⟫_ℝ = ℓ (Ψ i)`. -/
theorem forall_mem_span_eq_iff_forall_inner_eq {N : ℕ} (a : V →L[ℝ] V →L[ℝ] ℝ)
    (ι : V →L[ℝ] H_dag) (ℓ : StrongDual ℝ V) (Φ Ψ : Fin N → V)
    (hadj : ∀ (i : Fin N) (w : V), a w (Ψ i) = ⟪ι w, ι (Φ i)⟫_ℝ) (u_bar : V) :
    (∀ w ∈ Submodule.span ℝ (Set.range Ψ), a u_bar w = ℓ w) ↔
      ∀ i : Fin N, ⟪ι u_bar, ι (Φ i)⟫_ℝ = ℓ (Ψ i) := by
  constructor
  · intro h i; rw [← hadj i u_bar]; exact h (Ψ i) (Submodule.subset_span ⟨i, rfl⟩)
  · intro h w hw
    refine Submodule.span_induction (p := fun v _ ↦ a u_bar v = ℓ v)
      ?_ (by simp) (fun x y _ _ hx hy ↦ by simp only [map_add, hx, hy])
      (fun r x _ hx ↦ by simp only [map_smul, hx]) hw
    rintro _ ⟨i, rfl⟩
    rw [hadj i u_bar, h i]

/-- Symmetrized Petrov–Galerkin equivalence on the trial space `V_bar = span Φ`. -/
theorem symmetrized_pg_iff_pg {N : ℕ} (a : V →L[ℝ] V →L[ℝ] ℝ) (ι : V →L[ℝ] H_dag)
    (ℓ : StrongDual ℝ V) (Φ Ψ : Fin N → V)
    (hadj : ∀ (i : Fin N) (w : V), a w (Ψ i) = ⟪ι w, ι (Φ i)⟫_ℝ) (u_bar : V) :
    (u_bar ∈ Submodule.span ℝ (Set.range Φ) ∧
        ∀ w ∈ Submodule.span ℝ (Set.range Ψ), a u_bar w = ℓ w) ↔
      (u_bar ∈ Submodule.span ℝ (Set.range Φ) ∧
        ∀ i : Fin N, ⟪ι u_bar, ι (Φ i)⟫_ℝ = ℓ (Ψ i)) :=
  and_congr_right fun _ ↦ forall_mem_span_eq_iff_forall_inner_eq a ι ℓ Φ Ψ hadj u_bar

end OptimalityEquivalence

section RieszOptimality

variable {V H_dag : Type*}
  [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H_dag] [InnerProductSpace ℝ H_dag] [CompleteSpace H_dag]

/-- **Petrov–Galerkin optimality via the Riesz operator**: under the Riesz relation
`∀ i, rieszSymm a hι (Ψ i) = Φ i`, any `u_bar ∈ span Φ` solving the Petrov–Galerkin problem on
`span Ψ` satisfies both the orthogonality condition and best-approximation optimality relative to
`hι`. -/
theorem pg_optimality_of_riesz {N : ℕ} (a : V →L[ℝ] V →L[ℝ] ℝ) (hι : V ≃L[ℝ] H_dag)
    (ℓ : StrongDual ℝ V) (Φ Ψ : Fin N → V) {u u_bar : V}
    (hu : IsWeakSolution a ℓ u)
    (hu_bar_mem : u_bar ∈ Submodule.span ℝ (Set.range Φ))
    (hu_bar_pg : ∀ w ∈ Submodule.span ℝ (Set.range Ψ), a u_bar w = ℓ w)
    (hriesz : ∀ i : Fin N, rieszSymm a hι (Ψ i) = Φ i) :
    IsOrthogonalCondition hι.toContinuousLinearMap (Submodule.span ℝ (Set.range Φ)) u u_bar ∧
      IsBestApprox hι.toContinuousLinearMap (Submodule.span ℝ (Set.range Φ)) u u_bar :=
  pg_optimality_of_adjoint a hι.toContinuousLinearMap ℓ Φ Ψ hu hu_bar_mem hu_bar_pg
    fun i w ↦ (rieszSymm_eq_iff a hι (Ψ i) (Φ i)).mp (hriesz i) w

end RieszOptimality

section GramMassSolution

variable {V H_dag : Type*}
  [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H_dag] [InnerProductSpace ℝ H_dag]

/-- Coefficient vector `M⁻¹ *ᵥ (fun i ↦ ℓ (Ψ i))` of the optimal Petrov–Galerkin solution with
respect to the trial basis `Φ` and Gram mass matrix `M = Matrix.gramMass ι.toLinearMap Φ`. -/
def pgSolutionCoeff {N : ℕ} (ι : V →L[ℝ] H_dag) (Φ Ψ : Fin N → V) (ℓ : StrongDual ℝ V) :
    Fin N → ℝ :=
  (Matrix.gramMass ι.toLinearMap Φ)⁻¹ *ᵥ (fun i ↦ ℓ (Ψ i))

/-- Definitional unfolding of `pgSolutionCoeff`. -/
theorem pgSolutionCoeff_def {N : ℕ} (ι : V →L[ℝ] H_dag) (Φ Ψ : Fin N → V)
    (ℓ : StrongDual ℝ V) :
    pgSolutionCoeff ι Φ Ψ ℓ = (Matrix.gramMass ι.toLinearMap Φ)⁻¹ *ᵥ (fun i ↦ ℓ (Ψ i)) := by rfl

/-- The optimal Petrov–Galerkin approximation `∑ i, pgSolutionCoeff ι Φ Ψ ℓ i • Φ i` in the trial
subspace `span Φ`. -/
def pgSolution {N : ℕ} (ι : V →L[ℝ] H_dag) (Φ Ψ : Fin N → V) (ℓ : StrongDual ℝ V) : V :=
  ∑ i : Fin N, pgSolutionCoeff ι Φ Ψ ℓ i • Φ i

/-- Definitional unfolding of `pgSolution`. -/
theorem pgSolution_def {N : ℕ} (ι : V →L[ℝ] H_dag) (Φ Ψ : Fin N → V) (ℓ : StrongDual ℝ V) :
    pgSolution ι Φ Ψ ℓ = ∑ i : Fin N, pgSolutionCoeff ι Φ Ψ ℓ i • Φ i := by rfl

/-- `pgSolution ι Φ Ψ ℓ` lies in the finite-dimensional trial space
`Submodule.span ℝ (Set.range Φ)`. -/
theorem pgSolution_mem_span {N : ℕ} (ι : V →L[ℝ] H_dag) (Φ Ψ : Fin N → V)
    (ℓ : StrongDual ℝ V) :
    pgSolution ι Φ Ψ ℓ ∈ Submodule.span ℝ (Set.range Φ) := by
  rw [pgSolution_def]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Matrix-vector product identity for the Gram mass matrix:
`(Matrix.gramMass ι.toLinearMap Φ *ᵥ d) i = ⟪ι (∑ j, d j • Φ j), ι (Φ i)⟫_ℝ`. -/
theorem mulVec_gramMass_eq {N : ℕ} (ι : V →L[ℝ] H_dag) (Φ : Fin N → V) (d : Fin N → ℝ)
    (i : Fin N) :
    (Matrix.gramMass ι.toLinearMap Φ *ᵥ d) i = ⟪ι (∑ j : Fin N, d j • Φ j), ι (Φ i)⟫_ℝ := by
  simp only [Matrix.mulVec, dotProduct, Matrix.gramMass_apply, ContinuousLinearMap.coe_coe,
    map_sum, map_smul, sum_inner, real_inner_smul_left]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- When `Φ` is linearly independent and `ι` is injective on `span Φ`, `pgSolution ι Φ Ψ ℓ`
satisfies the symmetrized Petrov–Galerkin equations `⟪ι u_bar, ι (Φ i)⟫_ℝ = ℓ (Ψ i)`. -/
theorem inner_pgSolution_eq {N : ℕ} (ι : V →L[ℝ] H_dag) (Φ Ψ : Fin N → V)
    (ℓ : StrongDual ℝ V) (hli : LinearIndependent ℝ Φ)
    (hinj : Function.Injective (ι.toLinearMap.domRestrict (Submodule.span ℝ (Set.range Φ))))
    (i : Fin N) :
    ⟪ι (pgSolution ι Φ Ψ ℓ), ι (Φ i)⟫_ℝ = ℓ (Ψ i) := by
  have hM : (Matrix.gramMass ι.toLinearMap Φ).PosDef := Matrix.posDef_gramMass hli hinj
  have hdet : IsUnit (Matrix.gramMass ι.toLinearMap Φ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit
  have hmul : Matrix.gramMass ι.toLinearMap Φ * (Matrix.gramMass ι.toLinearMap Φ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hdet
  rw [pgSolution_def, ← mulVec_gramMass_eq, pgSolutionCoeff_def, Matrix.mulVec_mulVec, hmul,
    Matrix.one_mulVec]

/-- Uniqueness of solutions to the symmetrized Petrov–Galerkin equations in `span Φ`. -/
theorem eq_pgSolution_of_mem_span {N : ℕ} (ι : V →L[ℝ] H_dag) (Φ Ψ : Fin N → V)
    (ℓ : StrongDual ℝ V) (hli : LinearIndependent ℝ Φ)
    (hinj : Function.Injective (ι.toLinearMap.domRestrict (Submodule.span ℝ (Set.range Φ))))
    {u_bar : V} (hu_mem : u_bar ∈ Submodule.span ℝ (Set.range Φ))
    (hu_eq : ∀ i : Fin N, ⟪ι u_bar, ι (Φ i)⟫_ℝ = ℓ (Ψ i)) :
    u_bar = pgSolution ι Φ Ψ ℓ := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hu_mem
  obtain ⟨d, rfl⟩ := hu_mem
  have hM : (Matrix.gramMass ι.toLinearMap Φ).PosDef := Matrix.posDef_gramMass hli hinj
  have hlhs : Matrix.gramMass ι.toLinearMap Φ *ᵥ d = fun i ↦ ℓ (Ψ i) := by
    ext i
    rw [mulVec_gramMass_eq, hu_eq i]
  have hrhs : Matrix.gramMass ι.toLinearMap Φ *ᵥ pgSolutionCoeff ι Φ Ψ ℓ = fun i ↦ ℓ (Ψ i) := by
    ext i
    rw [mulVec_gramMass_eq, ← pgSolution_def, inner_pgSolution_eq ι Φ Ψ ℓ hli hinj i]
  have hd : d = pgSolutionCoeff ι Φ Ψ ℓ := hM.mulVec_injective (hlhs.trans hrhs.symm)
  rw [pgSolution_def, hd]

/-- Existence and uniqueness of `u_bar ∈ span Φ` solving the symmetrized Petrov–Galerkin
equations `⟪ι u_bar, ι (Φ i)⟫_ℝ = ℓ (Ψ i)`. -/
theorem existsUnique_symmetrized_pgSolution {N : ℕ} (ι : V →L[ℝ] H_dag) (Φ Ψ : Fin N → V)
    (ℓ : StrongDual ℝ V) (hli : LinearIndependent ℝ Φ)
    (hinj : Function.Injective (ι.toLinearMap.domRestrict (Submodule.span ℝ (Set.range Φ)))) :
    ∃! u_bar : V, u_bar ∈ Submodule.span ℝ (Set.range Φ) ∧
      ∀ i : Fin N, ⟪ι u_bar, ι (Φ i)⟫_ℝ = ℓ (Ψ i) :=
  ⟨pgSolution ι Φ Ψ ℓ, ⟨pgSolution_mem_span ι Φ Ψ ℓ, inner_pgSolution_eq ι Φ Ψ ℓ hli hinj⟩,
    fun _ ⟨hmem, heq⟩ ↦ eq_pgSolution_of_mem_span ι Φ Ψ ℓ hli hinj hmem heq⟩

/-- **Existence and uniqueness of the Petrov–Galerkin solution**: when `Φ` is linearly independent,
`ι` is injective on `span Φ`, and `∀ i w, a w (Ψ i) = ⟪ι w, ι (Φ i)⟫_ℝ`, `pgSolution ι Φ Ψ ℓ` is
the unique `u_bar ∈ span Φ` solving `∀ w ∈ span Ψ, a u_bar w = ℓ w`. -/
theorem existsUnique_pgSolution {N : ℕ} (a : V →L[ℝ] V →L[ℝ] ℝ) (ι : V →L[ℝ] H_dag)
    (ℓ : StrongDual ℝ V) (Φ Ψ : Fin N → V) (hli : LinearIndependent ℝ Φ)
    (hinj : Function.Injective (ι.toLinearMap.domRestrict (Submodule.span ℝ (Set.range Φ))))
    (hadj : ∀ (i : Fin N) (w : V), a w (Ψ i) = ⟪ι w, ι (Φ i)⟫_ℝ) :
    ∃! u_bar : V, u_bar ∈ Submodule.span ℝ (Set.range Φ) ∧
      ∀ w ∈ Submodule.span ℝ (Set.range Ψ), a u_bar w = ℓ w := by
  simpa only [symmetrized_pg_iff_pg a ι ℓ Φ Ψ hadj] using
    existsUnique_symmetrized_pgSolution ι Φ Ψ ℓ hli hinj

/-- When `u` solves `IsWeakSolution a ℓ u`, `pgSolution ι Φ Ψ ℓ` satisfies the orthogonality
condition and is a best approximation to `u` in `span Φ` with respect to `‖ι ·‖`. -/
theorem pgSolution_isBestApprox {N : ℕ} (a : V →L[ℝ] V →L[ℝ] ℝ) (ι : V →L[ℝ] H_dag)
    (ℓ : StrongDual ℝ V) (Φ Ψ : Fin N → V) {u : V} (hu : IsWeakSolution a ℓ u)
    (hli : LinearIndependent ℝ Φ)
    (hinj : Function.Injective (ι.toLinearMap.domRestrict (Submodule.span ℝ (Set.range Φ))))
    (hadj : ∀ (i : Fin N) (w : V), a w (Ψ i) = ⟪ι w, ι (Φ i)⟫_ℝ) :
    IsOrthogonalCondition ι (Submodule.span ℝ (Set.range Φ)) u (pgSolution ι Φ Ψ ℓ) ∧
      IsBestApprox ι (Submodule.span ℝ (Set.range Φ)) u (pgSolution ι Φ Ψ ℓ) := by
  have hpg : ∀ w ∈ Submodule.span ℝ (Set.range Ψ), a (pgSolution ι Φ Ψ ℓ) w = ℓ w :=
    (forall_mem_span_eq_iff_forall_inner_eq a ι ℓ Φ Ψ hadj _).mpr
      (inner_pgSolution_eq ι Φ Ψ ℓ hli hinj)
  exact pg_optimality_of_adjoint a ι ℓ Φ Ψ hu (pgSolution_mem_span ι Φ Ψ ℓ) hpg hadj

/-- **Existence and uniqueness of the best approximation**: under `hli`, `hinj`, and the adjoint
weighting condition `hadj`, `pgSolution ι Φ Ψ ℓ` is the unique best approximation to the weak
solution `u` in `span Φ` with respect to `‖ι ·‖`. -/
theorem existsUnique_bestApprox {N : ℕ} (a : V →L[ℝ] V →L[ℝ] ℝ) (ι : V →L[ℝ] H_dag)
    (ℓ : StrongDual ℝ V) (Φ Ψ : Fin N → V) {u : V} (hu : IsWeakSolution a ℓ u)
    (hli : LinearIndependent ℝ Φ)
    (hinj : Function.Injective (ι.toLinearMap.domRestrict (Submodule.span ℝ (Set.range Φ))))
    (hadj : ∀ (i : Fin N) (w : V), a w (Ψ i) = ⟪ι w, ι (Φ i)⟫_ℝ) :
    ∃! u_bar : V, IsBestApprox ι (Submodule.span ℝ (Set.range Φ)) u u_bar := by
  refine ⟨pgSolution ι Φ Ψ ℓ, (pgSolution_isBestApprox a ι ℓ Φ Ψ hu hli hinj hadj).2,
    fun v hv ↦ ?_⟩
  have horth := (isBestApprox_iff_isOrthogonalCondition ι _ u v).mp hv
  rw [isOrthogonalCondition_iff] at horth
  refine eq_pgSolution_of_mem_span ι Φ Ψ ℓ hli hinj horth.1 fun i ↦ ?_
  have hi := horth.2 (Φ i) (Submodule.subset_span ⟨i, rfl⟩)
  rw [map_sub, inner_sub_left, sub_eq_zero] at hi
  rw [← hi, ← hadj i u, (isWeakSolution_iff a ℓ u).mp hu (Ψ i)]

end GramMassSolution

end OptimalPetrovGalerkin

/-! ### Section 5: Concrete Advection–Diffusion Utilities -/

section ConcreteUtilities

/-- The `L²` value projection `TauCeti.W1p0.valueL` on `W^{1,2}_0(Ω)` is globally injective. -/
theorem valueL_w1p0_injective {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} :
    Function.Injective (TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)) := by
  intro u v huv
  exact Subtype.ext (TauCeti.W1p.ext_value (by simpa only [TauCeti.W1p0.valueL_apply] using huv))

end ConcreteUtilities

end Papers.arxiv_2503_04024
