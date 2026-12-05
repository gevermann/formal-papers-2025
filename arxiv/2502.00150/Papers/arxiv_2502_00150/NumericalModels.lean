module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alen Alexanderian, Hugo Díaz, Vishwas Rao,
   Arvind K. Saibaba, "Optimal sensor placement under model uncertainty in the weak-constraint
   4D-Var framework", arXiv:2502.00150, https://arxiv.org/abs/2502.00150. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import PaperLib.NumericalAnalysis.SaddlePoint.Inertia
public import Papers.arxiv_2502_00150.StrongConstraintComparison
public import Papers.arxiv_2502_00150.TraceEstimation

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Numerical Models, Finite Element Discretizations, and Source Discrepancy Witnesses

This module formalizes Section 6 of Alexanderian, Díaz, Rao,
and Saibaba (`arXiv:2502.00150`) together with compiling, standard-Lean-axioms counterexamples for
the verified Case-1 source discrepancies across the paper:

1. **1D heat equation FEM and WC4D-Var assimilation (`6numerical.tex:10-103`)**:
   microstructural diffusivity `diffusivityTrue1D`, homogenized diffusivity `diffusivityHomog1D`,
   initial conditions `initTrue1D` and `initBg1D`, abstract Galerkin FEM mass/stiffness pairs
   `GalerkinFEMPair` built on `Matrix.gramMass` and `Matrix.galerkinStiffness`, backward-Euler
   propagator `backwardEulerStep`, elliptic prior covariance
   `ellipticPriorCov`, sample covariance `sampleCov` with nugget regularization `nuggetCov`, and
   the linear-Gaussian model `heat1DAssimilation` plus an explicit non-vacuous `P_1` witness
   `heat1DWitness : LinearGaussianAssimilation 10 401 28` satisfying `IsHomoscedasticDiagNoise`.
2. **2D advection-diffusion FEM and vanishing-model-error limit (`6numerical.tex:258-451`)**:
   non-symmetric discrete system `advectionDiffusionMatrix`,
   unconditional invertibility under skew-symmetric advection `Bvᵀ = -Bv`, multi-step propagator
   `advectionDiffusionStep`, isotropic model-error covariance `isotropicModelCov`,
   `advectionDiffusion2DAssimilation`, an explicit `Q_1` tensor-product Neumann witness
   `advectionDiffusion2DWitness : LinearGaussianAssimilation 10 121 81`, and convergence
   `\phi_{\mathrm{EIG}} \to \phi_{\mathrm{EIG}}^{\mathrm{SC}}` as error magnitude `\alpha \to 0⁺`.
3. **Case-1 source discrepancy counterexamples**:
   - `erratum_vershynin_sandwich_empty` and `erratum_vershynin_sandwich_matrix_counterexample`
     (`5subset.tex:100,102`): empty sandwich `[\sigma/(1-\varepsilon), (1+\varepsilon)\sigma]`.
   - `erratum_2d_cavity_velocity_not_div_free` (`6numerical.tex:269`): non-divergence-free printed
     cavity flow vs. divergence-free repaired flow with zero normal flux on `[-1, 1]^2`.
   - `matrixInertia_saddleMatrixI` (in `TraceEstimation.lean`) and `erratum_saddleI_inertia`
     (`4eval.tex:21`): exact inertia `(N_d + N_m, N_d, 0)` of `W_I` vs. printed `(2 N_d, N_m, 0)`.
   - `erratum_saddleI_sign` (`3eig.tex:148`, `4eval.tex:21`): sign `- C_I` vs. `+ C_I`.
   - `erratum_sc4dvar_missing_zero_index` (`2back.tex:59-67`): `\ell = 0` term in `scPostPrecision`.

## Source correspondence

- `6numerical.tex`:
  - Lines 29–35: `diffusivityTrue1D`, `diffusivityHomog1D`, `initTrue1D`, `initBg1D`.
  - Lines 48–64: `GalerkinFEMPair`, `backwardEulerStep`.
  - Lines 80–91: `ellipticPriorCov`, `sampleCov`, `nuggetCov`, `heat1DAssimilation`,
    `heat1DWitness`.
  - Lines 258–347:
    `advectionDiffusionMatrix`, `advectionDiffusionStep`, `isotropicModelCov`, `modelErrorScale2D`,
    `advectionDiffusion2DAssimilation`, `advectionDiffusion2DWitness`.
  - Lines 423–436: `tendsto_advectionDiffusion2DWitness_wcCriterion_sub_scCriterion`.
- Source discrepancy witnesses:
  - `5subset.tex:100,102`: `erratum_vershynin_sandwich_empty`,
    `erratum_vershynin_sandwich_matrix_counterexample`.
  - `6numerical.tex:269`: `cavityVelocityPrinted`, `cavityVelocityRepaired`, `vecFieldDiv2D`,
    `erratum_2d_cavity_velocity_not_div_free`.
  - `4eval.tex:21`: `erratum_saddleI_inertia`.
  - `3eig.tex:148`, `4eval.tex:21`: `erratum_saddleI_sign`.
  - `2back.tex:59-67`: `erratum_sc4dvar_missing_zero_index`.

## Formalization Notes

All five Case-1 discrepancies listed above are proved false in the printed text and repaired via
explicit counterexamples and exact statements using standard Lean axioms.
-/

public section

noncomputable section

open Filter Topology
open scoped Kronecker Matrix MatrixOrder RealInnerProductSpace
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2502_00150

/-! ### 1. 1D Heat Equation FEM and Weak-Constraint 4D-Var Model -/

/-- True microstructural thermal diffusivity `\kappa^\epsilon(x) = 2 + \sin(2\pi x / \epsilon)`
for the 1D heat equation (`6numerical.tex:29`). -/
def diffusivityTrue1D (ε x : ℝ) : ℝ :=
  2 + Real.sin (2 * Real.pi * (x / ε))

theorem diffusivityTrue1D_def :
    diffusivityTrue1D = fun ε x ↦ 2 + Real.sin (2 * Real.pi * (x / ε)) := by
  rfl

@[simp]
theorem diffusivityTrue1D_apply (ε x : ℝ) :
    diffusivityTrue1D ε x = 2 + Real.sin (2 * Real.pi * (x / ε)) := by
  rfl

theorem one_le_diffusivityTrue1D (ε x : ℝ) : 1 ≤ diffusivityTrue1D ε x := by
  rw [diffusivityTrue1D_apply]
  linarith [Real.neg_one_le_sin (2 * Real.pi * (x / ε))]

theorem diffusivityTrue1D_le_three (ε x : ℝ) : diffusivityTrue1D ε x ≤ 3 := by
  rw [diffusivityTrue1D_apply]
  linarith [Real.sin_le_one (2 * Real.pi * (x / ε))]

theorem diffusivityTrue1D_pos (ε x : ℝ) : 0 < diffusivityTrue1D ε x :=
  lt_of_lt_of_le one_pos (one_le_diffusivityTrue1D ε x)

/-- Homogenized thermal diffusivity `\kappa^0 \equiv \sqrt{3}` (`6numerical.tex:31`). -/
def diffusivityHomog1D : ℝ :=
  Real.sqrt 3

theorem diffusivityHomog1D_def : diffusivityHomog1D = Real.sqrt 3 := by rfl

theorem diffusivityHomog1D_pos : 0 < diffusivityHomog1D := by
  rw [diffusivityHomog1D_def]
  positivity

theorem diffusivityHomog1D_sq : diffusivityHomog1D ^ 2 = 3 := by
  rw [diffusivityHomog1D_def, Real.sq_sqrt (by norm_num)]

/-- True initial temperature profile `u_0^{\mathrm{true}}(x)` (`6numerical.tex:34`). -/
def initTrue1D (x : ℝ) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * ((x - 0.7) / 0.08) ^ 2)

theorem initTrue1D_def :
    initTrue1D = fun x ↦ Real.exp (-(1 / 2 : ℝ) * ((x - 0.7) / 0.08) ^ 2) := by
  rfl

@[simp]
theorem initTrue1D_apply (x : ℝ) :
    initTrue1D x = Real.exp (-(1 / 2 : ℝ) * ((x - 0.7) / 0.08) ^ 2) := by
  rfl

theorem initTrue1D_pos (x : ℝ) : 0 < initTrue1D x := by
  rw [initTrue1D_apply]
  exact Real.exp_pos _

/-- Background initial temperature profile `u_0^b(x)` (`6numerical.tex:35`). -/
def initBg1D (x : ℝ) : ℝ :=
  initTrue1D x + 0.2 * Real.exp (-(1 / 2 : ℝ) * ((x - 0.2) / 0.08) ^ 2)

theorem initBg1D_def :
    initBg1D = fun x ↦ initTrue1D x + 0.2 * Real.exp (-(1 / 2 : ℝ) * ((x - 0.2) / 0.08) ^ 2) := by
  rfl

@[simp]
theorem initBg1D_apply (x : ℝ) :
    initBg1D x = initTrue1D x + 0.2 * Real.exp (-(1 / 2 : ℝ) * ((x - 0.2) / 0.08) ^ 2) := by
  rfl

theorem initBg1D_pos (x : ℝ) : 0 < initBg1D x := by
  rw [initBg1D_apply]
  have h1 := initTrue1D_pos x
  have h2 : 0 < 0.2 * Real.exp (-(1 / 2 : ℝ) * ((x - 0.2) / 0.08) ^ 2) := by positivity
  linarith

/-- Positive definiteness of `Matrix.gramMass ι Φ` for any linearly independent family `Φ` and
globally injective linear embedding `ι : V →ₗ[ℝ] H`. -/
theorem posDef_gramMass_of_injective {I V H : Type*} [Finite I] [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : V →ₗ[ℝ] H} {Φ : I → V}
    (hli : LinearIndependent ℝ Φ) (hinj : Function.Injective ι) :
    (Matrix.gramMass ι Φ).PosDef :=
  Matrix.posDef_gramMass hli fun x y hxy ↦
    Subtype.ext (hinj (by simpa using hxy))

/-- Positive definiteness of `Matrix.galerkinStiffness a Φ` for any linearly independent family `Φ`
and globally symmetric coercive bilinear form `a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ`. -/
theorem posDef_galerkinStiffness_of_coercive {I V : Type*} [Finite I] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {Φ : I → V} (hli : LinearIndependent ℝ Φ)
    (hsym : ∀ u v, a u v = a v u) {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ w, α * ‖w‖ ^ 2 ≤ a w w) :
    (Matrix.galerkinStiffness a Φ).PosDef :=
  Matrix.posDef_galerkinStiffness hli (fun u _ v _ ↦ hsym u v) hα (fun w _ ↦ hcoer w)

/-- Galerkin finite element spatial discretization pair `(N, K)` built from a linearly independent
basis `Φ : Fin dS → V`, an injective linear embedding `embed : V →ₗ[ℝ] H`, and a symmetric
coercive bilinear form `bilinearForm : V →ₗ[ℝ] V →ₗ[ℝ] ℝ` (`6numerical.tex:48-56`). -/
structure GalerkinFEMPair (dS : ℕ) (V H : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  /-- Embedding of the finite element space `V` into the ambient `L^2` space `H`. -/
  embed : V →ₗ[ℝ] H
  /-- Injectivity of `embed`. -/
  embed_injective : Function.Injective embed
  /-- Symmetric coercive elliptic bilinear form `a(u, v)` on `V`. -/
  bilinearForm : V →ₗ[ℝ] V →ₗ[ℝ] ℝ
  /-- Symmetry of `bilinearForm`. -/
  bilinearForm_symm : ∀ u v, bilinearForm u v = bilinearForm v u
  /-- Coercivity constant `α > 0`. -/
  coercivityConst : ℝ
  /-- Positivity of `coercivityConst`. -/
  coercivityConst_pos : 0 < coercivityConst
  /-- Coercivity bound `α ‖w‖^2 ≤ a(w, w)` for all `w ∈ V`. -/
  bilinearForm_coercive : ∀ w, coercivityConst * ‖w‖ ^ 2 ≤ bilinearForm w w
  /-- Finite element basis `{φ_k}_{k=1}^{d_S}`. -/
  basis : Fin dS → V
  /-- Linear independence of `basis`. -/
  basis_linearIndependent : LinearIndependent ℝ basis

namespace GalerkinFEMPair

variable {dS : ℕ} {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] (P : GalerkinFEMPair dS V H)

/-- Finite element Gram mass matrix `N_{ij} = ⟪ι(φ_j), ι(φ_i)⟫` (`6numerical.tex:50`). -/
def massMatrix : Matrix (Fin dS) (Fin dS) ℝ :=
  Matrix.gramMass P.embed P.basis

theorem massMatrix_def : P.massMatrix = Matrix.gramMass P.embed P.basis := by rfl

@[simp]
theorem massMatrix_apply (i j : Fin dS) :
    P.massMatrix i j = ⟪P.embed (P.basis j), P.embed (P.basis i)⟫ := by
  rfl

/-- Positive definiteness of `P.massMatrix`. -/
theorem posDef_massMatrix : P.massMatrix.PosDef :=
  posDef_gramMass_of_injective P.basis_linearIndependent P.embed_injective

/-- Finite element Galerkin stiffness matrix `K_{ij} = a(φ_j, φ_i)` (`6numerical.tex:51-54`). -/
def stiffnessMatrix : Matrix (Fin dS) (Fin dS) ℝ :=
  Matrix.galerkinStiffness P.bilinearForm P.basis

theorem stiffnessMatrix_def :
    P.stiffnessMatrix = Matrix.galerkinStiffness P.bilinearForm P.basis := by rfl

@[simp]
theorem stiffnessMatrix_apply (i j : Fin dS) :
    P.stiffnessMatrix i j = P.bilinearForm (P.basis j) (P.basis i) := by
  rfl

/-- Positive definiteness of `P.stiffnessMatrix`. -/
theorem posDef_stiffnessMatrix : P.stiffnessMatrix.PosDef :=
  posDef_galerkinStiffness_of_coercive P.basis_linearIndependent P.bilinearForm_symm
    P.coercivityConst_pos P.bilinearForm_coercive

end GalerkinFEMPair

/-- Backward-Euler one-step evolution operator `(N + Δt K)⁻¹ N` (`\label{eq:evolution}`,
`6numerical.tex:61`). -/
def backwardEulerStep {dS : ℕ} (N K : Matrix (Fin dS) (Fin dS) ℝ) (dt : ℝ) :
    Matrix (Fin dS) (Fin dS) ℝ :=
  (N + dt • K)⁻¹ * N

theorem backwardEulerStep_def {dS : ℕ} (N K : Matrix (Fin dS) (Fin dS) ℝ) (dt : ℝ) :
    backwardEulerStep N K dt = (N + dt • K)⁻¹ * N := by rfl

/-- Positive definiteness of the backward-Euler system matrix `N + Δt K` for `N > 0`, `K > 0`,
and `Δt ≥ 0`. -/
theorem posDef_mass_add_smul_stiffness {dS : ℕ} {N K : Matrix (Fin dS) (Fin dS) ℝ}
    (hN : N.PosDef) (hK : K.PosDef) {dt : ℝ} (hdt : 0 ≤ dt) :
    (N + dt • K).PosDef :=
  hN.add_posSemidef (hK.posSemidef.smul hdt)

/-- Invertibility (`IsUnit`) of the backward-Euler system matrix `N + Δt K`. -/
theorem isUnit_mass_add_smul_stiffness {dS : ℕ} {N K : Matrix (Fin dS) (Fin dS) ℝ}
    (hN : N.PosDef) (hK : K.PosDef) {dt : ℝ} (hdt : 0 ≤ dt) :
    IsUnit (N + dt • K) :=
  (posDef_mass_add_smul_stiffness hN hK hdt).isUnit

/-- Invertibility of the backward-Euler propagator `backwardEulerStep N K dt`. -/
theorem isUnit_backwardEulerStep {dS : ℕ} {N K : Matrix (Fin dS) (Fin dS) ℝ}
    (hN : N.PosDef) (hK : K.PosDef) {dt : ℝ} (hdt : 0 ≤ dt) :
    IsUnit (backwardEulerStep N K dt) := by
  rw [backwardEulerStep_def]
  exact (posDef_mass_add_smul_stiffness hN hK hdt).inv.isUnit.mul hN.isUnit

/-- Elliptic-operator prior covariance `B = (γ K + δ N)⁻¹ N (γ K + δ N)⁻¹`
(`6numerical.tex:84` with `δ = 1, γ = 10⁻¹` and `\label{eq:prior_2d}` with `γ = 2.70, δ = 2.5`). -/
def ellipticPriorCov {dS : ℕ} (N K : Matrix (Fin dS) (Fin dS) ℝ) (γ δ : ℝ) :
    Matrix (Fin dS) (Fin dS) ℝ :=
  (γ • K + δ • N)⁻¹ * N * (γ • K + δ • N)⁻¹

theorem ellipticPriorCov_def {dS : ℕ} (N K : Matrix (Fin dS) (Fin dS) ℝ) (γ δ : ℝ) :
    ellipticPriorCov N K γ δ = (γ • K + δ • N)⁻¹ * N * (γ • K + δ • N)⁻¹ := by rfl

/-- Positive definiteness of `ellipticPriorCov N K γ δ` via `Matrix.posDef_transpose_mul_mul` when
`N > 0`, `K ≥ 0`, `γ ≥ 0`, and `δ > 0` (covering both Dirichlet and Neumann boundary conditions). -/
theorem posDef_ellipticPriorCov_of_posSemidef {dS : ℕ} {N K : Matrix (Fin dS) (Fin dS) ℝ}
    (hN : N.PosDef) (hK : K.PosSemidef) {γ δ : ℝ} (hγ : 0 ≤ γ) (hδ : 0 < δ) :
    (ellipticPriorCov N K γ δ).PosDef := by
  let A : Matrix (Fin dS) (Fin dS) ℝ := γ • K + δ • N
  have hA_pd : A.PosDef := by
    rw [show A = δ • N + γ • K from add_comm (γ • K) (δ • N)]
    exact (hN.smul hδ).add_posSemidef (hK.smul hγ)
  have hAinv_symm : (A⁻¹)ᵀ = A⁻¹ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hA_pd.inv.isHermitian.eq
  rw [ellipticPriorCov_def]
  change (A⁻¹ * N * A⁻¹).PosDef
  rw [show A⁻¹ * N * A⁻¹ = (A⁻¹)ᵀ * N * A⁻¹ by rw [hAinv_symm]]
  by_cases hd : dS = 0
  · subst hd
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr ?_) fun x hx ↦ ?_
    · rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hN.isHermitian.isSymm.eq, Matrix.mul_assoc]
    · exact False.elim (hx (Subsingleton.elim x 0))
  · have : Nonempty (Fin dS) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
    have hlam_pos : 0 < hN.isHermitian.isSymm.minEigenvalue :=
      Matrix.PosDef.isSymm_minEigenvalue_pos hN
    let γ_min : ℝ := hN.isHermitian.isSymm.minEigenvalue / (1 + ‖A‖) ^ 2
    have hγ_min : 0 < γ_min := by positivity
    refine Matrix.posDef_transpose_mul_mul hN.isHermitian.isSymm hγ_min fun y ↦ ?_
    let z : Fin dS → ℝ := A⁻¹ *ᵥ y
    have hAz : A *ᵥ z = y := by
      dsimp only [z]
      rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA_pd.det_pos.ne'), Matrix.one_mulVec]
    have hnorm_y : ‖WithLp.toLp 2 y‖ ≤ (1 + ‖A‖) * ‖WithLp.toLp 2 z‖ := by
      have hop := A.l2_opNorm_mulVec (WithLp.toLp 2 z)
      have hy_eq : (EuclideanSpace.equiv (Fin dS) ℝ).symm (A *ᵥ (WithLp.toLp 2 z).ofLp) =
          WithLp.toLp 2 y := by
        ext i
        simp [hAz]
      rw [hy_eq] at hop
      have h1 : ‖A‖ * ‖WithLp.toLp 2 z‖ ≤ (1 + ‖A‖) * ‖WithLp.toLp 2 z‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      exact hop.trans h1
    have hdot_le : y ⬝ᵥ y ≤ (1 + ‖A‖) ^ 2 * (z ⬝ᵥ z) := by
      have hy_sq : y ⬝ᵥ y = ‖WithLp.toLp 2 y‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp [dotProduct, sq]
      have hz_sq : z ⬝ᵥ z = ‖WithLp.toLp 2 z‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp [dotProduct, sq]
      rw [hy_sq, hz_sq, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm_y 2
    have hden_pos : (0 : ℝ) < (1 + ‖A‖) ^ 2 := by positivity
    have hdiv_le : y ⬝ᵥ y / (1 + ‖A‖) ^ 2 ≤ z ⬝ᵥ z := (div_le_iff₀' hden_pos).mpr hdot_le
    have hray := hN.isHermitian.isSymm.minEigenvalue_mul_dotProduct_le z
    calc γ_min * (y ⬝ᵥ y)
        = hN.isHermitian.isSymm.minEigenvalue * (y ⬝ᵥ y / (1 + ‖A‖) ^ 2) := by
          dsimp only [γ_min]
          ring
      _ ≤ hN.isHermitian.isSymm.minEigenvalue * (z ⬝ᵥ z) :=
          mul_le_mul_of_nonneg_left hdiv_le hlam_pos.le
      _ ≤ z ⬝ᵥ (N *ᵥ z) := hray

/-- Positive definiteness of `ellipticPriorCov N K γ δ` via `Matrix.posDef_transpose_mul_mul`
whenever `N > 0`, `K > 0`, `γ ≥ 0`, and `δ > 0`. -/
theorem posDef_ellipticPriorCov {dS : ℕ} {N K : Matrix (Fin dS) (Fin dS) ℝ}
    (hN : N.PosDef) (hK : K.PosDef) {γ δ : ℝ} (hγ : 0 ≤ γ) (hδ : 0 < δ) :
    (ellipticPriorCov N K γ δ).PosDef :=
  posDef_ellipticPriorCov_of_posSemidef hN hK.posSemidef hγ hδ

/-- Nugget-regularized model-error covariance `Q_\ell = \widetilde{\Gamma}_\ell +
(10^{-12} + 10^{-6} \|\widetilde{\Gamma}_\ell\|_2) I` (`6numerical.tex:89-91`). -/
def nuggetCov {dS : ℕ} (Gtilde : Matrix (Fin dS) (Fin dS) ℝ) : Matrix (Fin dS) (Fin dS) ℝ :=
  Gtilde + ((1e-12 : ℝ) + 1e-6 * ‖Gtilde‖) • (1 : Matrix (Fin dS) (Fin dS) ℝ)

theorem nuggetCov_def {dS : ℕ} (Gtilde : Matrix (Fin dS) (Fin dS) ℝ) :
    nuggetCov Gtilde =
      Gtilde + ((1e-12 : ℝ) + 1e-6 * ‖Gtilde‖) • (1 : Matrix (Fin dS) (Fin dS) ℝ) := by
  rfl

/-- Positive definiteness of `nuggetCov Gtilde` whenever `Gtilde` is positive semidefinite. -/
theorem posDef_nuggetCov {dS : ℕ} {Gtilde : Matrix (Fin dS) (Fin dS) ℝ}
    (hG : Gtilde.PosSemidef) :
    (nuggetCov Gtilde).PosDef := by
  have hδ : (0 : ℝ) < (1e-12 : ℝ) + 1e-6 * ‖Gtilde‖ := by positivity
  rw [nuggetCov_def, add_comm]
  exact ((Matrix.PosDef.one (n := Fin dS) (R := ℝ)).smul hδ).add_posSemidef hG

/-- Sample covariance matrix `\frac{1}{N - 1} \sum_{k=1}^N (e_k - \bar{e})(e_k - \bar{e})^\top`
(using denominator `max (N - 1) 1`) for sample-based estimation of `\widetilde{\Gamma}_\ell`
(`6numerical.tex:86`). -/
def sampleCov {dS N : ℕ} (samples : Fin N → Fin dS → ℝ) (mean : Fin dS → ℝ) :
    Matrix (Fin dS) (Fin dS) ℝ :=
  (1 / ((max (N - 1) 1 : ℕ) : ℝ)) •
    ∑ k : Fin N, Matrix.vecMulVec (samples k - mean) (samples k - mean)

theorem sampleCov_def {dS N : ℕ} (samples : Fin N → Fin dS → ℝ) (mean : Fin dS → ℝ) :
    sampleCov samples mean =
      (1 / ((max (N - 1) 1 : ℕ) : ℝ)) •
        ∑ k : Fin N, Matrix.vecMulVec (samples k - mean) (samples k - mean) := by
  rfl

/-- Every `sampleCov` matrix is positive semidefinite. -/
theorem posSemidef_sampleCov {dS N : ℕ} (samples : Fin N → Fin dS → ℝ) (mean : Fin dS → ℝ) :
    (sampleCov samples mean).PosSemidef := by
  rw [sampleCov_def]
  refine Matrix.PosSemidef.smul ?_ (by positivity)
  refine Finset.sum_induction _ (fun A : Matrix (Fin dS) (Fin dS) ℝ ↦ A.PosSemidef)
    (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun k _ ↦ ?_
  simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (samples k - mean)

/-- Linear-Gaussian WC4D-Var assimilation model for the 1D heat equation
(`6numerical.tex:43-92`). -/
def heat1DAssimilation {nT dS ns : ℕ} (N K : Matrix (Fin dS) (Fin dS) ℝ)
    (hN : N.PosDef) (hK : K.PosDef) {dt : ℝ} (_hdt : 0 ≤ dt) (stepsPerObs : ℕ)
    (H : Matrix (Fin ns) (Fin dS) ℝ) (u0b : Fin dS → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (Gtilde : Fin nT → Matrix (Fin dS) (Fin dS) ℝ) (hGtilde : ∀ l, (Gtilde l).PosSemidef)
    {σ : ℝ} (hσ : 0 < σ) :
    LinearGaussianAssimilation nT dS ns where
  forwardOp := fun _ ↦ (backwardEulerStep N K dt) ^ stepsPerObs
  obsOpStep := fun _ ↦ H
  backgroundMean := u0b
  backgroundCov := ellipticPriorCov N K γ 1
  backgroundCov_posDef := posDef_ellipticPriorCov hN hK hγ zero_lt_one
  modelCovStep := fun l ↦ nuggetCov (Gtilde l)
  modelCovStep_posDef := fun l ↦ posDef_nuggetCov (hGtilde l)
  measCovStep := fun _ ↦ (σ ^ 2) • (1 : Matrix (Fin ns) (Fin ns) ℝ)
  measCovStep_posDef := fun _ ↦ (Matrix.PosDef.one (n := Fin ns) (R := ℝ)).smul (sq_pos_of_pos hσ)

/-- The 1D heat model satisfies the homoscedastic diagonal noise assumption. -/
theorem heat1DAssimilation_isHomoscedastic {nT dS ns : ℕ} (N K : Matrix (Fin dS) (Fin dS) ℝ)
    (hN : N.PosDef) (hK : K.PosDef) {dt : ℝ} (hdt : 0 ≤ dt) (stepsPerObs : ℕ)
    (H : Matrix (Fin ns) (Fin dS) ℝ) (u0b : Fin dS → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (Gtilde : Fin nT → Matrix (Fin dS) (Fin dS) ℝ) (hGtilde : ∀ l, (Gtilde l).PosSemidef)
    {σ : ℝ} (hσ : 0 < σ) :
    (heat1DAssimilation N K hN hK hdt stepsPerObs H u0b hγ Gtilde hGtilde
      hσ).IsHomoscedasticDiagNoise (fun _ ↦ σ) := by
  rw [LinearGaussianAssimilation.isHomoscedasticDiagNoise_iff]
  exact ⟨fun _ ↦ hσ, fun _ ↦ rfl⟩

/-! #### Concrete `P_1` Finite Element Discretization and `(10, 401, 28)` Witness -/

/-- Auxiliary zero-boundary extension of nodal coefficients `u : EuclideanSpace ℝ (Fin dS)` onto
all `dS + 2` nodes `0, ..., dS + 1` of a uniform partition of `[0, 1]`. -/
private def padZeroVec {dS : ℕ} (u : EuclideanSpace ℝ (Fin dS)) (k : Fin (dS + 2)) : ℝ :=
  if h0 : k.1 = 0 then 0
  else if hk : k.1 ≤ dS then u.ofLp ⟨k.1 - 1, by omega⟩
  else 0

private def padZeroLM (dS : ℕ) : EuclideanSpace ℝ (Fin dS) →ₗ[ℝ] (Fin (dS + 2) → ℝ) where
  toFun := padZeroVec
  map_add' u v := by
    ext k
    simp only [padZeroVec, Pi.add_apply, WithLp.ofLp_add]
    split_ifs <;> simp
  map_smul' r u := by
    ext k
    simp only [padZeroVec, RingHom.id_apply, Pi.smul_apply, WithLp.ofLp_smul, smul_eq_mul]
    split_ifs <;> simp

private lemma padZeroLM_zero (dS : ℕ) (u : EuclideanSpace ℝ (Fin dS)) :
    padZeroLM dS u 0 = 0 := by
  simp [padZeroLM, padZeroVec]

private lemma padZeroLM_succ_interior {dS : ℕ} (u : EuclideanSpace ℝ (Fin dS)) (i : Fin dS) :
    padZeroLM dS u ⟨i.1 + 1, by omega⟩ = u.ofLp i := by
  simp [padZeroLM, padZeroVec, i.isLt]

private def p1MassEmbed (dS : ℕ) :
    EuclideanSpace ℝ (Fin dS) →ₗ[ℝ] EuclideanSpace ℝ (Fin (dS + 1) × Fin 3) where
  toFun u := WithLp.toLp 2 fun p ↦
    Real.sqrt (1 / (6 * (dS + 1 : ℝ))) *
      (if p.2 = 0 then padZeroLM dS u p.1.castSucc
       else if p.2 = 1 then padZeroLM dS u p.1.castSucc + padZeroLM dS u p.1.succ
       else padZeroLM dS u p.1.succ)
  map_add' u v := by
    ext ⟨e, t⟩
    simp only [WithLp.ofLp_add, Pi.add_apply, map_add]
    fin_cases t <;> simp <;> ring
  map_smul' r u := by
    ext ⟨e, t⟩
    simp only [RingHom.id_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, map_smul]
    fin_cases t <;> simp <;> ring

private lemma p1MassEmbed_injective (dS : ℕ) : Function.Injective (p1MassEmbed dS) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  ext i
  have hc := congrArg (fun v : EuclideanSpace ℝ (Fin (dS + 1) × Fin 3) ↦
    v.ofLp (i.castSucc, 2)) hu
  have hsqrt_ne : Real.sqrt (1 / (6 * (dS + 1 : ℝ))) ≠ 0 := by positivity
  simp only [p1MassEmbed, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
    WithLp.ofLp_zero, Pi.zero_apply] at hc
  have hzero : padZeroLM dS u (i.castSucc.succ) = 0 := by
    have hmul : Real.sqrt (1 / (6 * (dS + 1 : ℝ))) * padZeroLM dS u i.castSucc.succ = 0 := by
      simpa using hc
    exact (mul_eq_zero.mp hmul).resolve_left hsqrt_ne
  have heq : (i.castSucc.succ : Fin (dS + 2)) = ⟨i.1 + 1, by omega⟩ := by
    ext; simp
  rw [heq, padZeroLM_succ_interior] at hzero
  exact hzero

private def p1StiffnessForm (dS : ℕ) (κ_elem : Fin (dS + 1) → ℝ) :
    EuclideanSpace ℝ (Fin dS) →ₗ[ℝ] EuclideanSpace ℝ (Fin dS) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ (dS + 1 : ℝ) * ∑ e : Fin (dS + 1),
      κ_elem e *
        (padZeroLM dS u e.succ - padZeroLM dS u e.castSucc) *
        (padZeroLM dS v e.succ - padZeroLM dS v e.castSucc))
    (fun u₁ u₂ v ↦ by
      simp only [map_add, Pi.add_apply, ← Finset.sum_add_distrib, ← mul_add]
      refine congrArg ((dS + 1 : ℝ) * ·) (Finset.sum_congr rfl fun e _ ↦ ?_)
      ring)
    (fun r u v ↦ by
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      ring)
    (fun u v₁ v₂ ↦ by
      simp only [map_add, Pi.add_apply, ← Finset.sum_add_distrib, ← mul_add]
      refine congrArg ((dS + 1 : ℝ) * ·) (Finset.sum_congr rfl fun e _ ↦ ?_)
      ring)
    (fun r u v ↦ by
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      ring)

private lemma p1StiffnessForm_symm (dS : ℕ) (κ_elem : Fin (dS + 1) → ℝ)
    (u v : EuclideanSpace ℝ (Fin dS)) :
    p1StiffnessForm dS κ_elem u v = p1StiffnessForm dS κ_elem v u := by
  simp only [p1StiffnessForm, LinearMap.mk₂_apply]
  refine congrArg ((dS + 1 : ℝ) * ·) (Finset.sum_congr rfl fun e _ ↦ ?_)
  ring

private lemma p1StiffnessForm_coercive (dS : ℕ) (κ_elem : Fin (dS + 1) → ℝ)
    {κ_min : ℝ} (hκ_min : 0 < κ_min) (hκ : ∀ e, κ_min ≤ κ_elem e)
    (w : EuclideanSpace ℝ (Fin dS)) :
    (κ_min / max (dS : ℝ) 1) * ‖w‖ ^ 2 ≤ p1StiffnessForm dS κ_elem w w := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rcases Nat.eq_zero_or_pos dS with rfl | hd
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, p1StiffnessForm,
      LinearMap.mk₂_apply]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun e _ ↦ ?_)
    have hκe : 0 ≤ κ_elem e := le_trans hκ_min.le (hκ e)
    nlinarith [sq_nonneg (padZeroLM 0 w e.succ - padZeroLM 0 w e.castSucc)]
  · have hcoord : ∀ i : Fin dS,
        (w.ofLp i) ^ 2 ≤ (dS + 1 : ℝ) *
          ∑ e : Fin (dS + 1), (padZeroLM dS w e.succ - padZeroLM dS w e.castSucc) ^ 2 := by
      intro i
      let g : ℕ → ℝ := fun k ↦ if hk : k < dS + 2 then padZeroLM dS w ⟨k, hk⟩ else 0
      have htel : ∑ k ∈ Finset.range (i.1 + 1), (g (k + 1) - g k) = g (i.1 + 1) - g 0 :=
        Finset.sum_range_sub g (i.1 + 1)
      have hg0 : g 0 = 0 := by
        simp [g, padZeroLM_zero]
      have hgi : g (i.1 + 1) = w.ofLp i := by
        have hlt : i.1 + 1 < dS + 2 := by omega
        simp [g, hlt, padZeroLM_succ_interior]
      rw [hg0, hgi, sub_zero] at htel
      have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range (i.1 + 1))
        (f := fun k ↦ g (k + 1) - g k)
      rw [htel, Finset.card_range] at hcs
      have hsub_sum :
          ∑ k ∈ Finset.range (i.1 + 1), (g (k + 1) - g k) ^ 2 ≤
            ∑ e : Fin (dS + 1), (padZeroLM dS w e.succ - padZeroLM dS w e.castSucc) ^ 2 := by
        have hrange_le : Finset.range (i.1 + 1) ⊆ Finset.range (dS + 1) :=
          Finset.range_mono (by omega)
        calc ∑ k ∈ Finset.range (i.1 + 1), (g (k + 1) - g k) ^ 2
            ≤ ∑ k ∈ Finset.range (dS + 1), (g (k + 1) - g k) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hrange_le fun _ _ _ ↦ sq_nonneg _
          _ = ∑ e : Fin (dS + 1), (padZeroLM dS w e.succ - padZeroLM dS w e.castSucc) ^ 2 := by
              rw [← Fin.sum_univ_eq_sum_range]
              refine Finset.sum_congr rfl fun e _ ↦ ?_
              have h1 : e.1 < dS + 2 := by omega
              have h2 : e.1 + 1 < dS + 2 := by omega
              simp [g, h1, h2, Fin.castSucc, Fin.succ]
              rfl
      have hcard_le : ((i.1 + 1 : ℕ) : ℝ) ≤ (dS + 1 : ℝ) := by
        exact_mod_cast show i.1 + 1 ≤ dS + 1 by omega
      calc (w.ofLp i) ^ 2
          ≤ ((i.1 + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range (i.1 + 1), (g (k + 1) - g k) ^ 2 := hcs
        _ ≤ (dS + 1 : ℝ) *
              ∑ e : Fin (dS + 1), (padZeroLM dS w e.succ - padZeroLM dS w e.castSucc) ^ 2 :=
            mul_le_mul hcard_le hsub_sum (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
              (by positivity)
    have hsum_w : ∑ i : Fin dS, (w.ofLp i) ^ 2 ≤
        (dS : ℝ) * (dS + 1 : ℝ) *
          ∑ e : Fin (dS + 1), (padZeroLM dS w e.succ - padZeroLM dS w e.castSucc) ^ 2 := by
      calc ∑ i : Fin dS, (w.ofLp i) ^ 2
          ≤ ∑ _i : Fin dS, (dS + 1 : ℝ) *
              ∑ e : Fin (dS + 1), (padZeroLM dS w e.succ - padZeroLM dS w e.castSucc) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ hcoord i
        _ = (dS : ℝ) * (dS + 1 : ℝ) *
              ∑ e : Fin (dS + 1), (padZeroLM dS w e.succ - padZeroLM dS w e.castSucc) ^ 2 := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_assoc]
    have hmax : max (dS : ℝ) 1 = (dS : ℝ) := max_eq_left (by exact_mod_cast hd)
    have hd_pos : (0 : ℝ) < dS := by exact_mod_cast hd
    have hform_lo :
        κ_min * (dS + 1 : ℝ) *
          ∑ e : Fin (dS + 1), (padZeroLM dS w e.succ - padZeroLM dS w e.castSucc) ^ 2 ≤
          p1StiffnessForm dS κ_elem w w := by
      simp only [p1StiffnessForm, LinearMap.mk₂_apply, Finset.mul_sum]
      refine Finset.sum_le_sum fun e _ ↦ ?_
      calc κ_min * (dS + 1 : ℝ) *
            (padZeroLM dS w e.succ - padZeroLM dS w e.castSucc) ^ 2
          = (dS + 1 : ℝ) *
              (κ_min * (padZeroLM dS w e.succ - padZeroLM dS w e.castSucc) ^ 2) := by ring
        _ ≤ (dS + 1 : ℝ) *
              (κ_elem e * (padZeroLM dS w e.succ - padZeroLM dS w e.castSucc) ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hκ e) (sq_nonneg _))
              (by positivity)
        _ = (dS + 1 : ℝ) * (κ_elem e *
              (padZeroLM dS w e.succ - padZeroLM dS w e.castSucc) *
              (padZeroLM dS w e.succ - padZeroLM dS w e.castSucc)) := by ring
    calc (κ_min / max (dS : ℝ) 1) * ∑ i : Fin dS, (w.ofLp i) ^ 2
        = (κ_min / (dS : ℝ)) * ∑ i : Fin dS, (w.ofLp i) ^ 2 := by rw [hmax]
      _ ≤ (κ_min / (dS : ℝ)) * ((dS : ℝ) * (dS + 1 : ℝ) *
            ∑ e : Fin (dS + 1), (padZeroLM dS w e.succ - padZeroLM dS w e.castSucc) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_w (by positivity)
      _ = κ_min * (dS + 1 : ℝ) *
            ∑ e : Fin (dS + 1), (padZeroLM dS w e.succ - padZeroLM dS w e.castSucc) ^ 2 := by
          field_simp [hd_pos.ne']
      _ ≤ p1StiffnessForm dS κ_elem w w := hform_lo

private lemma euclideanSingle_linearIndependent (dS : ℕ) :
    LinearIndependent ℝ (fun i : Fin dS ↦ EuclideanSpace.single i (1 : ℝ)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hi := congrFun (congrArg (WithLp.ofLp (p := 2)) hc) i
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, PiLp.single_apply, WithLp.ofLp_zero, Pi.zero_apply] at hi
  rw [Finset.sum_eq_single i] at hi
  · simpa using hi
  · intro j _ hji
    simp [hji.symm]
  · intro hmem
    exact absurd (Finset.mem_univ i) hmem

/-- `P_1` Dirichlet finite element discretization pair on `(0, 1)` with `dS` interior hat-function
basis elements and element diffusivities `κ_elem` bounded below by `κ_min > 0`
(`6numerical.tex:46-56`). -/
def p1DirichletFEMPair (dS : ℕ) (κ_elem : Fin (dS + 1) → ℝ) (κ_min : ℝ) (hκ_min : 0 < κ_min)
    (hκ : ∀ e, κ_min ≤ κ_elem e) :
    GalerkinFEMPair dS (EuclideanSpace ℝ (Fin dS))
      (EuclideanSpace ℝ (Fin (dS + 1) × Fin 3)) where
  embed := p1MassEmbed dS
  embed_injective := p1MassEmbed_injective dS
  bilinearForm := p1StiffnessForm dS κ_elem
  bilinearForm_symm := p1StiffnessForm_symm dS κ_elem
  coercivityConst := κ_min / max (dS : ℝ) 1
  coercivityConst_pos := by positivity
  bilinearForm_coercive := p1StiffnessForm_coercive dS κ_elem hκ_min hκ
  basis := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  basis_linearIndependent := euclideanSingle_linearIndependent dS

/-- Point-evaluation observation matrix `H_{j, i} = \max(0, 1 - |s_j - x_i| / h)` for `28`
candidate sensors uniformly placed in `[0.025, 0.975]` (`6numerical.tex:76`). -/
def heat1DObsOp : Matrix (Fin 28) (Fin 401) ℝ :=
  Matrix.of fun j i ↦
    let s : ℝ := 0.025 + (j.1 : ℝ) * (0.95 / 27)
    let x : ℝ := (i.1 + 1 : ℝ) / 402
    max 0 (1 - |s - x| * 402)

private def heat1DHomogFEM :
    GalerkinFEMPair 401 (EuclideanSpace ℝ (Fin 401))
      (EuclideanSpace ℝ (Fin 402 × Fin 3)) :=
  p1DirichletFEMPair 401 (fun _ ↦ diffusivityHomog1D) diffusivityHomog1D diffusivityHomog1D_pos
    (fun _ ↦ le_rfl)

private def heat1DTrueFEM :
    GalerkinFEMPair 401 (EuclideanSpace ℝ (Fin 401))
      (EuclideanSpace ℝ (Fin 402 × Fin 3)) :=
  p1DirichletFEMPair 401
    (fun e ↦ diffusivityTrue1D ((2 : ℝ) ^ (-4 : ℤ)) (((e.1 : ℝ) + 1 / 2) / 402))
    1 one_pos (fun _ ↦ one_le_diffusivityTrue1D _ _)

private def heat1DBackgroundNodes : Fin 401 → ℝ :=
  fun i ↦ initBg1D ((i.1 + 1 : ℝ) / 402)

private def heat1DErrorSamples (l : Fin 10) : Fin 40 → Fin 401 → ℝ :=
  fun k ↦
    let u0k : Fin 401 → ℝ := fun i ↦
      heat1DBackgroundNodes i + ((k.1 : ℝ) - 19.5) / 40 * (0.05 : ℝ)
    let dt : ℝ := 4e-2 / 2560
    let Mtrue : Matrix (Fin 401) (Fin 401) ℝ :=
      (backwardEulerStep heat1DTrueFEM.massMatrix heat1DTrueFEM.stiffnessMatrix dt) ^
        (256 * (l.1 + 1))
    let Mhomog : Matrix (Fin 401) (Fin 401) ℝ :=
      (backwardEulerStep heat1DHomogFEM.massMatrix heat1DHomogFEM.stiffnessMatrix dt) ^
        (256 * (l.1 + 1))
    Mtrue *ᵥ u0k - Mhomog *ᵥ u0k

private def heat1DSampleErrorCov (l : Fin 10) : Matrix (Fin 401) (Fin 401) ℝ :=
  let samples := heat1DErrorSamples l
  let mean : Fin 401 → ℝ := fun i ↦ ((1 : ℝ) / 40) * ∑ k : Fin 40, samples k i
  sampleCov samples mean

/-- Concrete non-vacuous intended-domain witness of the 1D heat equation WC4D-Var problem
`(n_T = 10, d_S = 401, n_s = 28)` (`6numerical.tex:28-92`). -/
def heat1DWitness : LinearGaussianAssimilation 10 401 28 :=
  heat1DAssimilation heat1DHomogFEM.massMatrix heat1DHomogFEM.stiffnessMatrix
    heat1DHomogFEM.posDef_massMatrix heat1DHomogFEM.posDef_stiffnessMatrix
    (dt := 4e-2 / 2560) (by norm_num) 256 heat1DObsOp heat1DBackgroundNodes
    (γ := 1e-1) (by norm_num) heat1DSampleErrorCov
    (fun l ↦ posSemidef_sampleCov _ _) (σ := 0.02) (by norm_num)

theorem heat1DWitness_isHomoscedastic :
    heat1DWitness.IsHomoscedasticDiagNoise (fun _ ↦ 0.02) :=
  heat1DAssimilation_isHomoscedastic _ _ _ _ _ _ _ _ _ _ _ _

theorem heat1DWitness_scCriterion_le_wcCriterion :
    heat1DWitness.scCriterion ≤ heat1DWitness.wcCriterion :=
  sub_nonneg.mp heat1DWitness.wcCriterion_sub_scCriterion_bounds.1

/-! ### 2. 2D Advection-Diffusion FEM and Vanishing-Model-Error Limit -/

/-- Discrete backward-Euler advection-diffusion system matrix `N + \Delta t B_{v_h} + \Delta t K`
(`\label{eq:formulation1AD_discrete}`, `6numerical.tex:308`). -/
def advectionDiffusionMatrix {dS : ℕ} (N Bv K : Matrix (Fin dS) (Fin dS) ℝ) (dt : ℝ) :
    Matrix (Fin dS) (Fin dS) ℝ :=
  N + dt • Bv + dt • K

theorem advectionDiffusionMatrix_def {dS : ℕ} (N Bv K : Matrix (Fin dS) (Fin dS) ℝ) (dt : ℝ) :
    advectionDiffusionMatrix N Bv K dt = N + dt • Bv + dt • K := by rfl

/-- Any real square matrix whose quadratic form is strictly positive on nonzero vectors is
invertible (`IsUnit`). -/
theorem isUnit_of_dotProduct_mulVec_pos {dS : ℕ} {A : Matrix (Fin dS) (Fin dS) ℝ}
    (hpos : ∀ c : Fin dS → ℝ, c ≠ 0 → 0 < c ⬝ᵥ (A *ᵥ c)) :
    IsUnit A := by
  refine Matrix.mulVec_injective_iff_isUnit.mp fun c d hcd ↦ ?_
  by_contra hne
  have hlt := hpos (c - d) (sub_ne_zero.mpr hne)
  rw [Matrix.mulVec_sub, hcd, sub_self, dotProduct_zero] at hlt
  exact lt_irrefl 0 hlt

/-- Nonsingularity (`IsUnit`) of `advectionDiffusionMatrix N Bv K dt` whenever its quadratic form
is strictly positive on nonzero vectors (`6numerical.tex:308-316`). -/
theorem isUnit_advectionDiffusionMatrix_of_pos {dS : ℕ} {N Bv K : Matrix (Fin dS) (Fin dS) ℝ}
    {dt : ℝ}
    (hpos : ∀ c : Fin dS → ℝ, c ≠ 0 → 0 < c ⬝ᵥ (advectionDiffusionMatrix N Bv K dt *ᵥ c)) :
    IsUnit (advectionDiffusionMatrix N Bv K dt) :=
  isUnit_of_dotProduct_mulVec_pos hpos

/-- Every real skew-symmetric matrix `Bvᵀ = -Bv` has identically zero quadratic form. -/
theorem dotProduct_mulVec_skew_eq_zero {dS : ℕ} {Bv : Matrix (Fin dS) (Fin dS) ℝ}
    (hskew : Bvᵀ = -Bv) (c : Fin dS → ℝ) :
    c ⬝ᵥ (Bv *ᵥ c) = 0 := by
  have hcomm : c ⬝ᵥ (Bv *ᵥ c) = -(c ⬝ᵥ (Bv *ᵥ c)) := by
    calc c ⬝ᵥ (Bv *ᵥ c)
        = (c ᵥ* Bv) ⬝ᵥ c := by rw [Matrix.dotProduct_mulVec]
      _ = (Bvᵀ *ᵥ c) ⬝ᵥ c := by rw [Matrix.mulVec_transpose]
      _ = ((-Bv) *ᵥ c) ⬝ᵥ c := by rw [hskew]
      _ = -(c ⬝ᵥ (Bv *ᵥ c)) := by
          rw [Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
  linarith

/-- Strict positivity of the quadratic form of `advectionDiffusionMatrix N Bv K dt` when `N > 0`,
`K ≥ 0` (covering homogeneous Neumann boundary conditions), `Δt ≥ 0`, and `Bv` is skew-symmetric
(`Bvᵀ = -Bv`, modeling divergence-free velocity with zero boundary flux). -/
theorem dotProduct_mulVec_advectionDiffusionMatrix_pos_of_posSemidef {dS : ℕ}
    {N Bv K : Matrix (Fin dS) (Fin dS) ℝ} (hN : N.PosDef) (hK : K.PosSemidef)
    (hskew : Bvᵀ = -Bv) {dt : ℝ} (hdt : 0 ≤ dt) {c : Fin dS → ℝ} (hc : c ≠ 0) :
    0 < c ⬝ᵥ (advectionDiffusionMatrix N Bv K dt *ᵥ c) := by
  have hN_pos : 0 < c ⬝ᵥ (N *ᵥ c) := by
    simpa [star_trivial] using hN.dotProduct_mulVec_pos hc
  have hK_nn : 0 ≤ c ⬝ᵥ (K *ᵥ c) := by
    simpa [star_trivial] using hK.dotProduct_mulVec_nonneg c
  have hBv0 : c ⬝ᵥ (Bv *ᵥ c) = 0 := dotProduct_mulVec_skew_eq_zero hskew c
  rw [advectionDiffusionMatrix_def, Matrix.add_mulVec, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_add,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hBv0, mul_zero, add_zero]
  exact lt_of_lt_of_le hN_pos (le_add_of_nonneg_right (mul_nonneg hdt hK_nn))

/-- Strict positivity of the quadratic form of `advectionDiffusionMatrix N Bv K dt` when `N > 0`,
`K > 0`, `Δt ≥ 0`, and `Bvᵀ = -Bv`. -/
theorem dotProduct_mulVec_advectionDiffusionMatrix_pos {dS : ℕ}
    {N Bv K : Matrix (Fin dS) (Fin dS) ℝ} (hN : N.PosDef) (hK : K.PosDef)
    (hskew : Bvᵀ = -Bv) {dt : ℝ} (hdt : 0 ≤ dt) {c : Fin dS → ℝ} (hc : c ≠ 0) :
    0 < c ⬝ᵥ (advectionDiffusionMatrix N Bv K dt *ᵥ c) :=
  dotProduct_mulVec_advectionDiffusionMatrix_pos_of_posSemidef hN hK.posSemidef hskew hdt hc

/-- Unconditional nonsingularity (`IsUnit`) of `advectionDiffusionMatrix N Bv K dt` for `N > 0`,
`K ≥ 0`, `Δt ≥ 0`, and skew-symmetric advection `Bvᵀ = -Bv`. -/
theorem isUnit_advectionDiffusionMatrix_of_skew {dS : ℕ}
    {N Bv K : Matrix (Fin dS) (Fin dS) ℝ} (hN : N.PosDef) (hK : K.PosSemidef)
    (hskew : Bvᵀ = -Bv) {dt : ℝ} (hdt : 0 ≤ dt) :
    IsUnit (advectionDiffusionMatrix N Bv K dt) :=
  isUnit_advectionDiffusionMatrix_of_pos fun _ hc ↦
    dotProduct_mulVec_advectionDiffusionMatrix_pos_of_posSemidef hN hK hskew hdt hc

/-- Multi-step advection-diffusion forward propagator `((N + Δt B_v + Δt K)⁻¹ N)^{stepsPerObs}`
(`6numerical.tex:308,337`). -/
def advectionDiffusionStep {dS : ℕ} (N Bv K : Matrix (Fin dS) (Fin dS) ℝ) (dt : ℝ)
    (stepsPerObs : ℕ) : Matrix (Fin dS) (Fin dS) ℝ :=
  ((advectionDiffusionMatrix N Bv K dt)⁻¹ * N) ^ stepsPerObs

theorem advectionDiffusionStep_def {dS : ℕ} (N Bv K : Matrix (Fin dS) (Fin dS) ℝ) (dt : ℝ)
    (stepsPerObs : ℕ) :
    advectionDiffusionStep N Bv K dt stepsPerObs =
      ((advectionDiffusionMatrix N Bv K dt)⁻¹ * N) ^ stepsPerObs := by
  rfl

/-- Invertibility of the multi-step advection-diffusion propagator `advectionDiffusionStep`. -/
theorem isUnit_advectionDiffusionStep {dS : ℕ} {N Bv K : Matrix (Fin dS) (Fin dS) ℝ}
    (hN : N.PosDef) (hK : K.PosSemidef) (hskew : Bvᵀ = -Bv) {dt : ℝ} (hdt : 0 ≤ dt)
    (stepsPerObs : ℕ) :
    IsUnit (advectionDiffusionStep N Bv K dt stepsPerObs) := by
  rw [advectionDiffusionStep_def]
  exact ((Matrix.isUnit_nonsing_inv_iff.mpr
    (isUnit_advectionDiffusionMatrix_of_skew hN hK hskew hdt)).mul hN.isUnit).pow stepsPerObs

/-- Isotropic model-error covariance `Q_\ell = q_\ell^2 I` (`6numerical.tex:346,426`). -/
def isotropicModelCov {dS : ℕ} (q : ℝ) : Matrix (Fin dS) (Fin dS) ℝ :=
  (q ^ 2) • (1 : Matrix (Fin dS) (Fin dS) ℝ)

theorem isotropicModelCov_def {dS : ℕ} (q : ℝ) :
    isotropicModelCov (dS := dS) q = (q ^ 2) • (1 : Matrix (Fin dS) (Fin dS) ℝ) := by
  rfl

theorem posDef_isotropicModelCov {dS : ℕ} {q : ℝ} (hq : q ≠ 0) :
    (isotropicModelCov (dS := dS) q).PosDef := by
  rw [isotropicModelCov_def]
  exact (Matrix.PosDef.one (n := Fin dS) (R := ℝ)).smul (sq_pos_of_ne_zero hq)

/-- Scalar model-error magnitude `q_\ell = \alpha \frac{1}{\sqrt{n_s}} \|M_{0 \mapsto \ell}
c_0^{\mathrm{true}}\|_2` (`6numerical.tex:346,427`). -/
def modelErrorScale2D {dS : ℕ} (α : ℝ) (ns : ℕ) (state : Fin dS → ℝ) : ℝ :=
  α * (1 / Real.sqrt (ns : ℝ)) * ‖WithLp.toLp 2 state‖

theorem modelErrorScale2D_def {dS : ℕ} (α : ℝ) (ns : ℕ) (state : Fin dS → ℝ) :
    modelErrorScale2D α ns state = α * (1 / Real.sqrt (ns : ℝ)) * ‖WithLp.toLp 2 state‖ := by
  rfl

theorem modelErrorScale2D_pos {dS : ℕ} {α : ℝ} (hα : 0 < α) {ns : ℕ} (hns : 0 < ns)
    {state : Fin dS → ℝ} (hstate : state ≠ 0) :
    0 < modelErrorScale2D α ns state := by
  rw [modelErrorScale2D_def]
  have hns_pos : (0 : ℝ) < Real.sqrt (ns : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hns)
  have hlp_ne : WithLp.toLp 2 state ≠ 0 := fun h0 ↦
    hstate (congrArg (WithLp.ofLp (p := 2)) h0)
  have hnorm_pos : 0 < ‖WithLp.toLp 2 state‖ := norm_pos_iff.mpr hlp_ne
  positivity

private lemma isUnit_mulVec_ne_zero {dS : ℕ} {A : Matrix (Fin dS) (Fin dS) ℝ}
    (hA : IsUnit A) {v : Fin dS → ℝ} (hv : v ≠ 0) :
    A *ᵥ v ≠ 0 := by
  intro h0
  apply hv
  exact Matrix.mulVec_injective_iff_isUnit.mpr hA (h0.trans (Matrix.mulVec_zero A).symm)

/-- Linear-Gaussian WC4D-Var assimilation model for the 2D advection-diffusion problem
(`6numerical.tex:294-347`). -/
def advectionDiffusion2DAssimilation {nT dS ns : ℕ}
    (N Bv K : Matrix (Fin dS) (Fin dS) ℝ) (hN : N.PosDef) (hK : K.PosSemidef)
    (hskew : Bvᵀ = -Bv) {dt : ℝ} (hdt : 0 ≤ dt) (stepsPerObs : ℕ)
    (H : Matrix (Fin ns) (Fin dS) ℝ) (cbar c0true : Fin dS → ℝ) (hc0 : c0true ≠ 0)
    {γ δ : ℝ} (hγ : 0 ≤ γ) (hδ : 0 < δ) {α : ℝ} (hα : 0 < α) (hns : 0 < ns)
    {σ : ℝ} (hσ : 0 < σ) :
    LinearGaussianAssimilation nT dS ns where
  forwardOp := fun _ ↦ advectionDiffusionStep N Bv K dt stepsPerObs
  obsOpStep := fun _ ↦ H
  backgroundMean := cbar
  backgroundCov := ellipticPriorCov N K γ δ
  backgroundCov_posDef := posDef_ellipticPriorCov_of_posSemidef hN hK hγ hδ
  modelCovStep := fun l ↦
    let Mstep := advectionDiffusionStep N Bv K dt stepsPerObs
    let state := (Mstep ^ (l.1 + 1)) *ᵥ c0true
    isotropicModelCov (modelErrorScale2D α ns state)
  modelCovStep_posDef := fun l ↦ by
    have hstep := isUnit_advectionDiffusionStep hN hK hskew hdt stepsPerObs
    have hpow : IsUnit ((advectionDiffusionStep N Bv K dt stepsPerObs) ^ (l.1 + 1)) :=
      hstep.pow (l.1 + 1)
    have hne : ((advectionDiffusionStep N Bv K dt stepsPerObs) ^ (l.1 + 1)) *ᵥ c0true ≠ 0 :=
      isUnit_mulVec_ne_zero hpow hc0
    exact posDef_isotropicModelCov (modelErrorScale2D_pos hα hns hne).ne'
  measCovStep := fun _ ↦ (σ ^ 2) • (1 : Matrix (Fin ns) (Fin ns) ℝ)
  measCovStep_posDef := fun _ ↦ (Matrix.PosDef.one (n := Fin ns) (R := ℝ)).smul (sq_pos_of_pos hσ)

theorem advectionDiffusion2DAssimilation_isHomoscedastic {nT dS ns : ℕ}
    (N Bv K : Matrix (Fin dS) (Fin dS) ℝ) (hN : N.PosDef) (hK : K.PosSemidef)
    (hskew : Bvᵀ = -Bv) {dt : ℝ} (hdt : 0 ≤ dt) (stepsPerObs : ℕ)
    (H : Matrix (Fin ns) (Fin dS) ℝ) (cbar c0true : Fin dS → ℝ) (hc0 : c0true ≠ 0)
    {γ δ : ℝ} (hγ : 0 ≤ γ) (hδ : 0 < δ) {α : ℝ} (hα : 0 < α) (hns : 0 < ns)
    {σ : ℝ} (hσ : 0 < σ) :
    (advectionDiffusion2DAssimilation (nT := nT) N Bv K hN hK hskew hdt stepsPerObs H cbar
      c0true hc0 hγ hδ hα hns hσ).IsHomoscedasticDiagNoise (fun _ ↦ σ) := by
  rw [LinearGaussianAssimilation.isHomoscedasticDiagNoise_iff]
  exact ⟨fun _ ↦ hσ, fun _ ↦ rfl⟩

/-! #### Concrete `Q_1` Tensor-Product Neumann Witness `(10, 121, 81)` and `\alpha \to 0^+` Limit -/

private def p1NeumannMassEmbed (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin n × Fin 3) where
  toFun u := WithLp.toLp 2 fun p ↦
    Real.sqrt (2 / (6 * (max (n : ℝ) 1))) *
      (if p.2 = 0 then u.ofLp p.1.castSucc
       else if p.2 = 1 then u.ofLp p.1.castSucc + u.ofLp p.1.succ
       else u.ofLp p.1.succ)
  map_add' u v := by
    ext ⟨e, t⟩
    simp only [WithLp.ofLp_add, Pi.add_apply]
    fin_cases t <;> simp <;> ring
  map_smul' r u := by
    ext ⟨e, t⟩
    simp only [RingHom.id_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    fin_cases t <;> simp <;> ring

private lemma p1NeumannMassEmbed_injective {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (p1NeumannMassEmbed n) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  ext i
  have hsqrt_ne : Real.sqrt (2 / (6 * (max (n : ℝ) 1))) ≠ 0 := by positivity
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hi_pos
  · let e0 : Fin n := ⟨0, by omega⟩
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin n × Fin 3) ↦ v.ofLp (e0, 0)) hu
    simp only [p1NeumannMassEmbed, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
      WithLp.ofLp_zero, Pi.zero_apply, ↓reduceIte] at hc
    have hmul := (mul_eq_zero.mp hc).resolve_left hsqrt_ne
    have hi_eq : i = e0.castSucc := by ext; simp [e0, hi0]
    rwa [hi_eq]
  · let ep : Fin n := ⟨i.1 - 1, by omega⟩
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin n × Fin 3) ↦ v.ofLp (ep, 2)) hu
    simp only [p1NeumannMassEmbed, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
      WithLp.ofLp_zero, Pi.zero_apply] at hc
    have hmul : Real.sqrt (2 / (6 * (max (n : ℝ) 1))) * u.ofLp ep.succ = 0 := by
      simpa using hc
    have hzero := (mul_eq_zero.mp hmul).resolve_left hsqrt_ne
    have hi_eq : i = ep.succ := by ext; simp [ep]; omega
    rwa [hi_eq]

private def p1NeumannMass1D (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.gramMass (p1NeumannMassEmbed n) (fun i ↦ EuclideanSpace.single i (1 : ℝ))

private lemma posDef_p1NeumannMass1D {n : ℕ} (hn : 1 ≤ n) : (p1NeumannMass1D n).PosDef :=
  posDef_gramMass_of_injective (euclideanSingle_linearIndependent (n + 1))
    (p1NeumannMassEmbed_injective hn)

private def p1NeumannStiffnessForm1D (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ (max (n : ℝ) 1 / 2) * ∑ e : Fin n,
      (u.ofLp e.succ - u.ofLp e.castSucc) * (v.ofLp e.succ - v.ofLp e.castSucc))
    (fun u₁ u₂ v ↦ by
      simp only [WithLp.ofLp_add, Pi.add_apply, ← Finset.sum_add_distrib, ← mul_add]
      refine congrArg ((max (n : ℝ) 1 / 2) * ·) (Finset.sum_congr rfl fun e _ ↦ ?_)
      ring)
    (fun r u v ↦ by
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      ring)
    (fun u v₁ v₂ ↦ by
      simp only [WithLp.ofLp_add, Pi.add_apply, ← Finset.sum_add_distrib, ← mul_add]
      refine congrArg ((max (n : ℝ) 1 / 2) * ·) (Finset.sum_congr rfl fun e _ ↦ ?_)
      ring)
    (fun r u v ↦ by
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      ring)

private def p1NeumannStiffness1D (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.galerkinStiffness (p1NeumannStiffnessForm1D n)
    (fun i ↦ EuclideanSpace.single i (1 : ℝ))

private lemma posSemidef_p1NeumannStiffness1D (n : ℕ) : (p1NeumannStiffness1D n).PosSemidef := by
  have hsym : (p1NeumannStiffness1D n).IsSymm := by
    refine Matrix.isSymm_galerkinStiffness _ fun u v ↦ ?_
    simp only [p1NeumannStiffnessForm1D, LinearMap.mk₂_apply]
    refine congrArg ((max (n : ℝ) 1 / 2) * ·) (Finset.sum_congr rfl fun e _ ↦ ?_)
    ring
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hsym) fun c ↦ ?_
  rw [star_trivial, p1NeumannStiffness1D, Matrix.dotProduct_mulVec_galerkinStiffness]
  have hsum_eq :
      (∑ i : Fin (n + 1), c i • EuclideanSpace.single i (1 : ℝ)) = WithLp.toLp 2 c := by
    ext j
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, PiLp.single_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hij.symm]
    · intro hmem
      exact absurd (Finset.mem_univ j) hmem
  rw [hsum_eq]
  simp only [p1NeumannStiffnessForm1D, LinearMap.mk₂_apply]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun e _ ↦ ?_)
  rw [← sq]
  exact sq_nonneg _

private def skewAdvect1D (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦
    if i.1 + 1 = j.1 then 1 else if j.1 + 1 = i.1 then -1 else 0

private lemma skewAdvect1D_skew (n : ℕ) : (skewAdvect1D n)ᵀ = -skewAdvect1D n := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, skewAdvect1D, Matrix.of_apply]
  by_cases h1 : j.1 + 1 = i.1
  · have h2 : ¬ i.1 + 1 = j.1 := by omega
    simp [h1, h2]
  · by_cases h2 : i.1 + 1 = j.1
    · simp [h1, h2]
    · simp [h1, h2]

/-- Tensor-product `Q_1` Neumann mass matrix `N_x ⊗ N_y` on the `11 × 11` grid
(`6numerical.tex:295`). -/
def q1Mass2D : Matrix (Fin 121) (Fin 121) ℝ :=
  Matrix.reindex (finProdFinEquiv (m := 11) (n := 11)) (finProdFinEquiv (m := 11) (n := 11))
    (p1NeumannMass1D 10 ⊗ₖ p1NeumannMass1D 10)

private lemma posDef_q1Mass2D : q1Mass2D.PosDef := by
  rw [q1Mass2D, Matrix.reindex_apply]
  exact ((posDef_p1NeumannMass1D (n := 10) (by decide)).kronecker
    (posDef_p1NeumannMass1D (n := 10) (by decide))).submatrix
    (finProdFinEquiv (m := 11) (n := 11)).symm.injective

/-- Tensor-product `Q_1` Neumann stiffness matrix on the `11 × 11` grid (`6numerical.tex:295`). -/
def q1Stiffness2D : Matrix (Fin 121) (Fin 121) ℝ :=
  Matrix.reindex (finProdFinEquiv (m := 11) (n := 11)) (finProdFinEquiv (m := 11) (n := 11))
    (p1NeumannStiffness1D 10 ⊗ₖ p1NeumannMass1D 10 +
      p1NeumannMass1D 10 ⊗ₖ p1NeumannStiffness1D 10)

private lemma posSemidef_q1Stiffness2D : q1Stiffness2D.PosSemidef := by
  rw [q1Stiffness2D, Matrix.reindex_apply]
  have hN := (posDef_p1NeumannMass1D (n := 10) (by decide)).posSemidef
  have hK := posSemidef_p1NeumannStiffness1D 10
  exact ((hK.kronecker hN).add (hN.kronecker hK)).submatrix
    (finProdFinEquiv (m := 11) (n := 11)).symm

/-- Skew-symmetric discrete 2D advection operator on the `11 × 11` grid (`6numerical.tex:295`). -/
def q1Advection2D : Matrix (Fin 121) (Fin 121) ℝ :=
  Matrix.reindex (finProdFinEquiv (m := 11) (n := 11)) (finProdFinEquiv (m := 11) (n := 11))
    (skewAdvect1D 10 ⊗ₖ p1NeumannMass1D 10 - p1NeumannMass1D 10 ⊗ₖ skewAdvect1D 10)

private lemma q1Advection2D_skew : q1Advection2Dᵀ = -q1Advection2D := by
  have hN_sym : (p1NeumannMass1D 10)ᵀ = p1NeumannMass1D 10 :=
    (posDef_p1NeumannMass1D (n := 10) (by decide)).isHermitian.isSymm.eq
  have hS := skewAdvect1D_skew 10
  ext i j
  obtain ⟨⟨i1, i2⟩, rfl⟩ := (finProdFinEquiv (m := 11) (n := 11)).surjective i
  obtain ⟨⟨j1, j2⟩, rfl⟩ := (finProdFinEquiv (m := 11) (n := 11)).surjective j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, q1Advection2D, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.sub_apply, Matrix.kronecker_apply]
  have h1 : p1NeumannMass1D 10 j2 i2 = p1NeumannMass1D 10 i2 j2 := by
    simpa only [Matrix.transpose_apply] using congrFun (congrFun hN_sym i2) j2
  have h2 : p1NeumannMass1D 10 j1 i1 = p1NeumannMass1D 10 i1 j1 := by
    simpa only [Matrix.transpose_apply] using congrFun (congrFun hN_sym i1) j1
  have h3 : skewAdvect1D 10 j1 i1 = -skewAdvect1D 10 i1 j1 := by
    simpa only [Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun hS i1) j1
  have h4 : skewAdvect1D 10 j2 i2 = -skewAdvect1D 10 i2 j2 := by
    simpa only [Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun hS i2) j2
  rw [h1, h2, h3, h4]
  ring

/-- Observation operator selecting the `81 = 9 × 9` interior grid sensors away from the boundary
of `(-1, 1)^2` on an `11 × 11` tensor-product mesh (`6numerical.tex:287,393`,
`images/2D_sensors.png`). -/
def advectionDiffusion2DObsOp : Matrix (Fin 81) (Fin 121) ℝ :=
  Matrix.of fun s dof ↦
    let sxy := (finProdFinEquiv (m := 9) (n := 9)).symm s
    let dxy := (finProdFinEquiv (m := 11) (n := 11)).symm dof
    if sxy.1.1 + 1 = dxy.1.1 ∧ sxy.2.1 + 1 = dxy.2.1 then 1 else 0

/-- True initial concentration vector `c_0^{\mathrm{true}}` on the `11 × 11` grid
(`6numerical.tex:276`). -/
def advectionDiffusion2DInitTrue : Fin 121 → ℝ :=
  fun dof ↦
    let xy := (finProdFinEquiv (m := 11) (n := 11)).symm dof
    let x : ℝ := -1 + (xy.1.1 : ℝ) * 0.2
    let y : ℝ := -1 + (xy.2.1 : ℝ) * 0.2
    Real.exp (-((x - 0.5) ^ 2 + (y + 0.5) ^ 2) / 0.05) +
      0.5 * Real.exp (-((x + 0.3) ^ 2 + (y + 0.2) ^ 2) / 0.15)

private lemma advectionDiffusion2DInitTrue_ne_zero : advectionDiffusion2DInitTrue ≠ 0 := by
  intro h0
  have hval := congrFun h0 0
  have hpos : 0 < advectionDiffusion2DInitTrue 0 := by
    dsimp [advectionDiffusion2DInitTrue]
    positivity
  rw [hval] at hpos
  exact lt_irrefl 0 hpos

/-- Parametrized 2D advection-diffusion WC4D-Var model `(n_T = 10, d_S = 121, n_s = 81)` as a
function of the model-error amplitude `α > 0` (`6numerical.tex:258-347,423-436`). -/
def advectionDiffusion2DWitnessOf {α : ℝ} (hα : 0 < α) :
    LinearGaussianAssimilation 10 121 81 :=
  advectionDiffusion2DAssimilation q1Mass2D q1Advection2D q1Stiffness2D
    posDef_q1Mass2D posSemidef_q1Stiffness2D q1Advection2D_skew
    (dt := 0.01) (by norm_num) 20 advectionDiffusion2DObsOp
    0 advectionDiffusion2DInitTrue advectionDiffusion2DInitTrue_ne_zero
    (γ := 2.70) (by norm_num) (δ := 2.5) (by norm_num) hα (by decide) (σ := 0.02) (by norm_num)

/-- Concrete non-vacuous intended-domain witness of the 2D advection-diffusion WC4D-Var problem
at `α = 0.05` (`6numerical.tex:346,393`). -/
def advectionDiffusion2DWitness : LinearGaussianAssimilation 10 121 81 :=
  advectionDiffusion2DWitnessOf (α := 0.05) (by norm_num)

theorem advectionDiffusion2DWitness_isHomoscedastic :
    advectionDiffusion2DWitness.IsHomoscedasticDiagNoise (fun _ ↦ 0.02) :=
  advectionDiffusion2DAssimilation_isHomoscedastic (nT := 10) q1Mass2D q1Advection2D q1Stiffness2D
    posDef_q1Mass2D posSemidef_q1Stiffness2D q1Advection2D_skew (dt := 0.01) (by norm_num) 20
    advectionDiffusion2DObsOp 0 advectionDiffusion2DInitTrue advectionDiffusion2DInitTrue_ne_zero
    (γ := 2.70) (by norm_num) (δ := 2.5) (by norm_num) (α := 0.05) (by norm_num) (by decide)
    (σ := 0.02) (by norm_num)

/-- Vanishing-model-error convergence `\phi_{\mathrm{EIG}} \to \phi_{\mathrm{EIG}}^{\mathrm{SC}}`
as `α → 0⁺` for the 2D advection-diffusion experiment (`6numerical.tex:423-436`). -/
theorem tendsto_advectionDiffusion2DWitness_wcCriterion_sub_scCriterion :
    Tendsto
      (fun α : ℝ ↦
        let Mstep := advectionDiffusionStep q1Mass2D q1Advection2D q1Stiffness2D 0.01 20
        let Q : Fin 10 → Matrix (Fin 121) (Fin 121) ℝ := fun l ↦
          isotropicModelCov (modelErrorScale2D α 81 ((Mstep ^ (l.1 + 1)) *ᵥ
            advectionDiffusion2DInitTrue))
        let _ : Decidable (∀ l, (Q l).PosDef) := Classical.propDecidable _
        if h : ∀ l, (Q l).PosDef then
          ({ advectionDiffusion2DWitness with
            modelCovStep := Q, modelCovStep_posDef := h } :
            LinearGaussianAssimilation 10 121 81).wcCriterion
        else advectionDiffusion2DWitness.scCriterion)
      (𝓝[>] 0) (𝓝 advectionDiffusion2DWitness.scCriterion) := by
  let Mstep := advectionDiffusionStep q1Mass2D q1Advection2D q1Stiffness2D 0.01 20
  let Q : ℝ → Fin 10 → Matrix (Fin 121) (Fin 121) ℝ := fun α l ↦
    isotropicModelCov (modelErrorScale2D α 81 ((Mstep ^ (l.1 + 1)) *ᵥ
      advectionDiffusion2DInitTrue))
  have hQ_pos : ∀ α : {a : ℝ // 0 < a}, ∀ l : Fin 10, (Q α.1 l).PosDef := fun α l ↦ by
    have hstep := isUnit_advectionDiffusionStep posDef_q1Mass2D posSemidef_q1Stiffness2D
      q1Advection2D_skew (dt := 0.01) (by norm_num) 20
    have hne := isUnit_mulVec_ne_zero (hstep.pow (l.1 + 1))
      advectionDiffusion2DInitTrue_ne_zero
    exact posDef_isotropicModelCov (modelErrorScale2D_pos α.2 (by decide) hne).ne'
  have hQ_tendsto : ∀ l : Fin 10,
      Tendsto (fun α : {a : ℝ // 0 < a} ↦ Q α.1 l)
        (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) := by
    intro l
    let c : ℝ := (1 / Real.sqrt (81 : ℝ)) *
      ‖WithLp.toLp 2 ((Mstep ^ (l.1 + 1)) *ᵥ advectionDiffusion2DInitTrue)‖
    have hval : (fun α : {a : ℝ // 0 < a} ↦ Q α.1 l) =
        fun α ↦ ((α.1 * c) ^ 2) • (1 : Matrix (Fin 121) (Fin 121) ℝ) := by
      funext α
      simp only [Q, isotropicModelCov_def, modelErrorScale2D_def, c, mul_assoc]
      norm_num
    rw [hval]
    have hcont : Continuous (fun a : ℝ ↦ ((a * c) ^ 2) • (1 : Matrix (Fin 121) (Fin 121) ℝ)) :=
      ((continuous_id.mul continuous_const).pow 2).smul continuous_const
    have h0 : (((0 : ℝ) * c) ^ 2) • (1 : Matrix (Fin 121) (Fin 121) ℝ) = 0 := by simp
    have ht := (hcont.continuousAt (x := 0)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) tendsto_id)
    rw [h0] at ht
    exact ht.comp Filter.tendsto_comap
  have hsub := advectionDiffusion2DWitness.tendsto_wcCriterion_sub_scCriterion_zero
    (fun α : {a : ℝ // 0 < a} ↦ Q α.1) hQ_pos hQ_tendsto
  have hmap :
      Filter.map (Subtype.val : {a : ℝ // 0 < a} → ℝ)
        (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) = 𝓝[>] (0 : ℝ) :=
    Filter.map_comap_of_mem (by
      rw [Subtype.range_coe_subtype]
      exact self_mem_nhdsWithin)
  rw [← hmap, Filter.tendsto_map'_iff]
  refine hsub.congr fun α ↦ ?_
  have hpos : ∀ l, (Q α.1 l).PosDef := hQ_pos α
  simp only [Function.comp_def, Q, Mstep, dite_eq_left hpos]

/-! ### 3. Compiling Counterexamples for Verified Case-1 Source Discrepancies -/

/-- **Source erratum (`5subset.tex:100,102`)**: the printed Vershynin singular-value sandwich
`\sigma / (1 - \varepsilon) \le s \le (1 + \varepsilon) \sigma` defines an empty interval for every
`\sigma > 0` and `0 < \varepsilon < 1`, because `(1 - \varepsilon)(1 + \varepsilon) =
1 - \varepsilon^2 < 1` implies `(1 + \varepsilon)\sigma < \sigma / (1 - \varepsilon)`. -/
theorem erratum_vershynin_sandwich_empty (σ ε : ℝ) (hσ : 0 < σ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ¬ ∃ s : ℝ, σ / (1 - ε) ≤ s ∧ s ≤ (1 + ε) * σ := by
  rintro ⟨s, hlo, hhi⟩
  have h1m : 0 < 1 - ε := sub_pos.mpr hε1
  have hprod : (1 + ε) * (1 - ε) < 1 := by nlinarith [sq_pos_of_pos hε0]
  have hlt : (1 + ε) * σ < σ / (1 - ε) := by
    rw [lt_div_iff₀ h1m]
    nlinarith
  linarith

/-- Explicit `Fin 2 × Fin 1` / `Fin 1 × Fin 2` matrix counterexample to the printed singular-value
sandwich in `5subset.tex:100,102`: for `ε = 1/2`, the sketch satisfies the Vershynin bounds
`1 - ε ≤ (Ω * U_C).minSingularValue` and `‖Ω * U_C‖ ≤ 1 + ε` as well as the repaired sandwich
`(1 - ε) * σ ≤ (Ω * C).singularValue 0 ≤ (1 + ε) * σ`, yet violates the printed lower bound
`σ / (1 - ε) ≤ (Ω * C).singularValue 0`. -/
theorem erratum_vershynin_sandwich_matrix_counterexample :
    ∃ (C U_C : Matrix (Fin 2) (Fin 1) ℝ) (Ω : Matrix (Fin 1) (Fin 2) ℝ),
      let ε : ℝ := 1 / 2
      let σ : ℝ := C.singularValue 0
      U_Cᵀ * U_C = 1 ∧
      C = U_C * Matrix.diagonal ![σ] ∧
      0 < σ ∧
      1 - ε ≤ (Ω * U_C).minSingularValue ∧
      ‖Ω * U_C‖ ≤ 1 + ε ∧
      (1 - ε) * σ ≤ (Ω * C).singularValue 0 ∧
      (Ω * C).singularValue 0 ≤ (1 + ε) * σ ∧
      ¬ (σ / (1 - ε) ≤ (Ω * C).singularValue 0) := by
  let U_C : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)], ![0]]
  let C : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(2 : ℝ)], ![0]]
  let Ω : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(3 / 4 : ℝ), 0]]
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have hfin1 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := by
    simp [finrank_euclideanSpace]
  have hC_norm : ‖C.toEuclideanLin e0‖ = 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq]
    simp [C, e0, Matrix.toLpLin_apply, Fin.sum_univ_two]
  have hC_sv : C.singularValue 0 = 2 := by
    rw [Matrix.singularValue_def,
      C.toEuclideanLin.singularValues_eq_single_of_finrank_eq_one hfin1 he0_norm,
      Finsupp.single_eq_same, hC_norm]
  have hΩU_eq : Ω * U_C = Matrix.of ![![(3 / 4 : ℝ)]] := by
    ext i j
    fin_cases i; fin_cases j
    simp [Ω, U_C, Matrix.mul_apply, Fin.sum_univ_two]
  have hΩU_norm : ‖(Ω * U_C).toEuclideanLin e0‖ = 3 / 4 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq, hΩU_eq]
    simp [e0, Matrix.toLpLin_apply]
  have hΩU_sv : (Ω * U_C).toEuclideanLin.singularValues 0 = 3 / 4 := by
    rw [(Ω * U_C).toEuclideanLin.singularValues_eq_single_of_finrank_eq_one hfin1 he0_norm,
      Finsupp.single_eq_same, hΩU_norm]
  have hΩU_min : (Ω * U_C).minSingularValue = 3 / 4 := by
    rw [Matrix.minSingularValue_def, Fintype.card_fin]
    exact hΩU_sv
  have hΩU_op : ‖Ω * U_C‖ = 3 / 4 := by
    rw [Matrix.l2_opNorm_eq_singularValues_zero]
    exact hΩU_sv
  have hΩC_eq : Ω * C = Matrix.of ![![(3 / 2 : ℝ)]] := by
    ext i j
    fin_cases i; fin_cases j
    simp [Ω, C, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hΩC_norm : ‖(Ω * C).toEuclideanLin e0‖ = 3 / 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq, hΩC_eq]
    simp [e0, Matrix.toLpLin_apply]
  have hΩC_sv : (Ω * C).singularValue 0 = 3 / 2 := by
    rw [Matrix.singularValue_def,
      (Ω * C).toEuclideanLin.singularValues_eq_single_of_finrank_eq_one hfin1 he0_norm,
      Finsupp.single_eq_same, hΩC_norm]
  have hUU : U_Cᵀ * U_C = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [U_C, Matrix.mul_apply, Fin.sum_univ_two]
  have hC_fac : C = U_C * Matrix.diagonal ![C.singularValue 0] := by
    rw [hC_sv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [C, U_C, Matrix.mul_apply]
  refine ⟨C, U_C, Ω, hUU, hC_fac, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hC_sv]; norm_num
  · rw [hΩU_min]; norm_num
  · rw [hΩU_op]; norm_num
  · rw [hC_sv, hΩC_sv]; norm_num
  · rw [hC_sv, hΩC_sv]; norm_num
  · rw [hC_sv, hΩC_sv]; norm_num

/-- Printed 2D cavity velocity field `v(x, y) = (2y(1 - x^2), -2x(1 - y)^2)`
(`6numerical.tex:269`). -/
def cavityVelocityPrinted (p : ℝ × ℝ) : ℝ × ℝ :=
  (2 * p.2 * (1 - p.1 ^ 2), -2 * p.1 * (1 - p.2) ^ 2)

theorem cavityVelocityPrinted_def :
    cavityVelocityPrinted = fun p ↦ (2 * p.2 * (1 - p.1 ^ 2), -2 * p.1 * (1 - p.2) ^ 2) := by
  rfl

@[simp]
theorem cavityVelocityPrinted_apply (p : ℝ × ℝ) :
    cavityVelocityPrinted p = (2 * p.2 * (1 - p.1 ^ 2), -2 * p.1 * (1 - p.2) ^ 2) := by
  rfl

/-- Repaired divergence-free 2D cavity velocity field `v(x, y) = (2y(1 - x^2), -2x(1 - y^2))`
with zero normal flux across the boundary of `[-1, 1]^2`. -/
def cavityVelocityRepaired (p : ℝ × ℝ) : ℝ × ℝ :=
  (2 * p.2 * (1 - p.1 ^ 2), -2 * p.1 * (1 - p.2 ^ 2))

theorem cavityVelocityRepaired_def :
    cavityVelocityRepaired = fun p ↦ (2 * p.2 * (1 - p.1 ^ 2), -2 * p.1 * (1 - p.2 ^ 2)) := by
  rfl

@[simp]
theorem cavityVelocityRepaired_apply (p : ℝ × ℝ) :
    cavityVelocityRepaired p = (2 * p.2 * (1 - p.1 ^ 2), -2 * p.1 * (1 - p.2 ^ 2)) := by
  rfl

/-- Two-dimensional divergence `\partial_x v_1 + \partial_y v_2` of a planar vector field. -/
def vecFieldDiv2D (v : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun x ↦ (v (x, p.2)).1) p.1 + deriv (fun y ↦ (v (p.1, y)).2) p.2

theorem vecFieldDiv2D_def :
    vecFieldDiv2D = fun v p ↦
      deriv (fun x ↦ (v (x, p.2)).1) p.1 + deriv (fun y ↦ (v (p.1, y)).2) p.2 := by
  rfl

@[simp]
theorem vecFieldDiv2D_apply (v : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) :
    vecFieldDiv2D v p =
      deriv (fun x ↦ (v (x, p.2)).1) p.1 + deriv (fun y ↦ (v (p.1, y)).2) p.2 := by
  rfl

/-- **Source erratum (`6numerical.tex:269`)**: the printed cavity velocity field has divergence
`4 x (1 - 2 y)` (evaluating to `4 ≠ 0` at `(1, 0)`), whereas the repaired velocity field
`cavityVelocityRepaired` is identically divergence-free (`0` everywhere) and has zero normal
components on all four sides `x = ±1` and `y = ±1` of `[-1, 1]^2`. -/
theorem erratum_2d_cavity_velocity_not_div_free :
    (∀ x y : ℝ, vecFieldDiv2D cavityVelocityPrinted (x, y) = 4 * x * (1 - 2 * y)) ∧
    vecFieldDiv2D cavityVelocityPrinted (1, 0) = 4 ∧
    vecFieldDiv2D cavityVelocityPrinted (1, 0) ≠ 0 ∧
    (∀ x y : ℝ, vecFieldDiv2D cavityVelocityRepaired (x, y) = 0) ∧
    (∀ y : ℝ, (cavityVelocityRepaired (1, y)).1 = 0 ∧
      (cavityVelocityRepaired (-1, y)).1 = 0) ∧
    (∀ x : ℝ, (cavityVelocityRepaired (x, 1)).2 = 0 ∧
      (cavityVelocityRepaired (x, -1)).2 = 0) := by
  have hprinted : ∀ x y : ℝ, vecFieldDiv2D cavityVelocityPrinted (x, y) = 4 * x * (1 - 2 * y) := by
    intro x y
    have h1 : HasDerivAt (fun t : ℝ ↦ (cavityVelocityPrinted (t, y)).1) (-4 * x * y) x := by
      have hx2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-(2 * x)) x :=
        (hasDerivAt_const x (1 : ℝ)).sub hx2 |>.congr_deriv (by ring)
      exact (hsub.const_mul (2 * y)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ (cavityVelocityPrinted (x, t)).2) (4 * x * (1 - y)) y := by
      have h1m : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) y :=
        (hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y) |>.congr_deriv (by ring)
      have hsq : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2) (2 * (1 - y) * (-1)) y := by
        simpa [Function.comp_def] using (hasDerivAt_pow 2 (1 - y)).comp y h1m
      exact (hsq.const_mul (-2 * x)).congr_deriv (by ring)
    rw [vecFieldDiv2D_apply, h1.deriv, h2.deriv]
    ring
  have hrepaired : ∀ x y : ℝ, vecFieldDiv2D cavityVelocityRepaired (x, y) = 0 := by
    intro x y
    have h1 : HasDerivAt (fun t : ℝ ↦ (cavityVelocityRepaired (t, y)).1) (-4 * x * y) x := by
      have hx2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-(2 * x)) x :=
        (hasDerivAt_const x (1 : ℝ)).sub hx2 |>.congr_deriv (by ring)
      exact (hsub.const_mul (2 * y)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ (cavityVelocityRepaired (x, t)).2) (4 * x * y) y := by
      have hy2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y) y := by
        simpa using hasDerivAt_pow 2 y
      have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-(2 * y)) y :=
        (hasDerivAt_const y (1 : ℝ)).sub hy2 |>.congr_deriv (by ring)
      exact (hsub.const_mul (-2 * x)).congr_deriv (by ring)
    rw [vecFieldDiv2D_apply, h1.deriv, h2.deriv]
    ring
  refine ⟨hprinted, ?_, ?_, hrepaired, fun y ↦ ?_, fun x ↦ ?_⟩
  · rw [hprinted 1 0]; norm_num
  · rw [hprinted 1 0]; norm_num
  · constructor <;> simp
  · constructor <;> simp

/-- **Source erratum (`4eval.tex:21`)**: on a concrete model with `N_d = 2` and `N_m = 1`
(`n_T = 0, d_S = 2, n_s = 1`), `W_I` has `3` positive eigenvalues (`N_d + N_m ≠ 2 N_d = 4`)
and `2` negative eigenvalues (`N_d ≠ N_m = 1`). -/
theorem erratum_saddleI_inertia :
    ∃ M : LinearGaussianAssimilation 0 2 1,
      Matrix.posEigCount M.isHermitian_saddleMatrixI = 3 ∧ 3 ≠ 2 * 2 ∧
      Matrix.negEigCount M.isHermitian_saddleMatrixI = 2 ∧ 2 ≠ 1 := by
  let M : LinearGaussianAssimilation 0 2 1 :=
    { forwardOp := Fin.elim0
      obsOpStep := fun _ ↦ Matrix.of ![![(1 : ℝ), 0]]
      backgroundMean := 0
      backgroundCov := 1
      backgroundCov_posDef := Matrix.PosDef.one
      modelCovStep := Fin.elim0
      modelCovStep_posDef := fun l ↦ l.elim0
      measCovStep := fun _ ↦ 1
      measCovStep_posDef := fun _ ↦ Matrix.PosDef.one }
  have hInert := M.matrixInertia_saddleMatrixI
  norm_num at hInert
  rw [Matrix.matrixInertia_eq_iff] at hInert
  exact ⟨M, hInert.1, by decide, hInert.2.1, by decide⟩

/-- **Source erratum (`3eig.tex:148`, `4eval.tex:21`)**: on a concrete model with
`R_0 = 2 I_1` (`C_I = \log 2 ≠ 0`), `\phi_{\mathrm{EIG}} = \log|\det W_I| - C_I`, so the
printed formula `\log|\det W_I| + C_I` is strictly false. -/
theorem erratum_saddleI_sign :
    ∃ M : LinearGaussianAssimilation 0 1 1,
      M.measCovStep 0 = (2 : ℝ) • 1 ∧
      M.saddleConstI = Real.log 2 ∧
      M.saddleConstI ≠ 0 ∧
      M.wcCriterion = Real.log |M.saddleMatrixI.det| - M.saddleConstI ∧
      M.wcCriterion ≠ Real.log |M.saddleMatrixI.det| + M.saddleConstI := by
  let M : LinearGaussianAssimilation 0 1 1 :=
    { forwardOp := Fin.elim0
      obsOpStep := fun _ ↦ 1
      backgroundMean := 0
      backgroundCov := 1
      backgroundCov_posDef := Matrix.PosDef.one
      modelCovStep := Fin.elim0
      modelCovStep_posDef := fun l ↦ l.elim0
      measCovStep := fun _ ↦ (2 : ℝ) • 1
      measCovStep_posDef := fun _ ↦ (Matrix.PosDef.one (n := Fin 1) (R := ℝ)).smul two_pos }
  have hmeas : M.measCov = (2 : ℝ) • 1 := by
    ext ⟨i, a⟩ ⟨j, b⟩
    fin_cases i; fin_cases j; fin_cases a; fin_cases b
    simp [M, LinearGaussianAssimilation.measCov_def, blockDiagSteps_apply_same]
  have hconst : M.saddleConstI = Real.log 2 := by
    rw [M.saddleConstI_def, hmeas, Matrix.det_smul, Matrix.det_one, mul_one,
      Fintype.card_prod, Fintype.card_fin]
    norm_num
  have hconst_ne : M.saddleConstI ≠ 0 := by
    rw [hconst]
    exact (Real.log_pos one_lt_two).ne'
  have heq := M.wcCriterion_eq_saddleI
  refine ⟨M, rfl, hconst, hconst_ne, heq, fun hbad ↦ ?_⟩
  have hzero : M.saddleConstI = 0 := by linarith
  exact hconst_ne hzero

/-- **Source erratum (`2back.tex:59-67`)**: the printed SC4D-Var posterior precision sum starts at
`\ell = 1`, omitting the `\ell = 0` observation term `(H_0 M_{0\mapsto 0})^\top R_0^{-1}
(H_0 M_{0\mapsto 0}) = H_0^\top R_0^{-1} H_0` present in `\mathcal{J}_{\mathrm{SC}}` and
`\phi_{\mathrm{EIG}}^{\mathrm{SC}}`. -/
theorem erratum_sc4dvar_missing_zero_index :
    ∃ M : LinearGaussianAssimilation 1 1 1,
      M.obsOpStep 0 = 1 ∧
      M.scPostPrecision ≠
        M.backgroundCov⁻¹ +
          (M.obsOpStep 1 * M.evolutionOp 0 1)ᵀ * (M.measCovStep 1)⁻¹ *
            (M.obsOpStep 1 * M.evolutionOp 0 1) := by
  let M : LinearGaussianAssimilation 1 1 1 :=
    { forwardOp := fun _ ↦ 1
      obsOpStep := fun _ ↦ 1
      backgroundMean := 0
      backgroundCov := 1
      backgroundCov_posDef := Matrix.PosDef.one
      modelCovStep := fun _ ↦ 1
      modelCovStep_posDef := fun _ ↦ Matrix.PosDef.one
      measCovStep := fun _ ↦ 1
      measCovStep_posDef := fun _ ↦ Matrix.PosDef.one }
  refine ⟨M, rfl, fun hbad ↦ ?_⟩
  have hentry := congrFun (congrFun hbad 0) 0
  have hevol : M.evolutionOp 0 1 = 1 := by
    have h0 : (0 : Fin 2) ≤ (0 : Fin 1).castSucc := le_rfl
    simpa [M] using M.evolutionOp_succ_right h0
  simp only [LinearGaussianAssimilation.scPostPrecision_def, Fin.isValue,
    Matrix.add_apply] at hentry
  simp [M, hevol] at hentry

end Papers.arxiv_2502_00150
