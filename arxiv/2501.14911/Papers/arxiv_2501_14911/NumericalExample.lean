module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Henneking, Sreeram Venkat, Omar
   Ghattas, "Goal-Oriented Real-Time Bayesian Inference for Linear Autonomous Dynamical Systems
   With Application to Digital Twins for Tsunami Early Warning", arXiv:2501.14911,
   https://arxiv.org/abs/2501.14911, DOI: https://doi.org/10.1016/j.jcp.2026.114682. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.NumericalAnalysis.FiniteDifference.NeumannLaplacian
public import PaperLib.NumericalAnalysis.FiniteElement.BilinearQ1.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2501_14911.AcousticGravityWaveWitness
public import Papers.arxiv_2501_14911.OfflineOnlineFramework
public import TauCeti.LinearAlgebra.Matrix.PosDef.Kronecker

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Section 5 Numerical Test Configuration, Elliptic Robin Prior, and Source Discrepancy
Counterexample

Formalizes the mathematical components of the 3D test configuration in
`5_numerical.tex` alongside an end-to-end joint non-vacuity witness
and the concrete counterexample for `README.md#formalization-notes`:

1. **Bi-Laplacian / Matérn-type inverse elliptic prior covariance (`\label{eq:prior-cov}`)**:
   abstract shifted elliptic precision `(α₁ • 1 + α₂ • Lh) ^ 2` and positive-definite covariance
   `((α₁ • 1 + α₂ • Lh) ^ 2)⁻¹` for any symmetric positive semidefinite discrete negative Laplacian
   `Lh`, instantiated on the 1D Robin negative Laplacian `robinLaplacian1D` (connecting to
   `Matrix.neumannLaplacian1D` at `β = 0` and `Matrix.poissonTridiag` / `Matrix.poissonP1Stiffness`
   at `β = 1`), the 2D Kronecker-sum Robin Laplacian `robinLaplacian2D`, and the spatiotemporal
   block-diagonal prior `1 ⊗ₖ ellipticPriorCov α₁ α₂ Lh`.
2. **3D seafloor sensor / sea-surface QoI geometry and dimension identities (`fig:domain`)**:
   the `7 × 7 = 49` seafloor sensor array `testSensorLoc`, the `4 × 4 = 16` sea-surface QoI array
   `testQoILoc`, proofs that every sensor lies in `testOceanDomain.bottom` (`z = 0`, unit normal
   `(0, 0, -1)`), every QoI location lies in `testOceanDomain.surface` (`z = 4`, unit normal
   `(0, 0, 1)`), injectivity of both coordinate maps, and exact spatiotemporal dimension identities
   (`513^2 = 263169`, `513^2 * 500 = 131584500`, `49 * 500 = 24500`, `16 * 50 = 800`).
3. **Synthetic 3-Gaussian seafloor deformation (`\label{eq:source-example}`,
   `\label{eq:source-example-Gaussians}`, `\label{tab:seafloor-gaussians}`)**:
   exact piecewise Gaussian-sine source modes, Table 1 parameters, and closed-form time-integrated
   total seafloor displacement `∑_i A^{(i)} exp(...)` over `[0, T]` for `T ≥ 20`.
4. **End-to-end joint non-vacuity witness**: links `AcousticGravityParams`,
   `isClassicalFwdAcousticGravity_sphericalWave`, `rk4LtiTransition`/`rk4LtiInput`, `p2oMatrix`,
   `p2qMatrix`, `stridedP2QMatrix`, the 1D Robin elliptic prior `1 ⊗ₖ ellipticPriorCov`,
   `dataCovarianceCholesky`, `onlineMapPoint`, `onlineQoIPredict`, and
   `condDistrib_qoi_linearGaussian` on a multi-step (`N_t = 2`), multi-state (`N_w = 2`),
   two-node (`N_m = 2`) system.
5. **Block-Toeplitz prior counterexample (`README.md#formalization-notes`)**: proves that on
   `N_t = 2` with scalar LTI
   system `(A, B, C) = (1, 1, 1)` and positive-definite symmetric block-Toeplitz prior covariance
   `[[2, 1], [1, 2]]`, the prior-weighted adjoint `priorAdjMap Γprior F = Γprior * Fᵀ` equals
   `[[2, 3], [1, 3]]` and is **not** block Toeplitz, demonstrating sharpness of the spatial-only
   hypothesis `Γprior = 1 ⊗ₖ Γspatial`.

## Main declarations

* **Elliptic Robin prior**: `Papers.arxiv_2501_14911.ellipticShiftedOp`,
  `Papers.arxiv_2501_14911.ellipticPrecision`, `Papers.arxiv_2501_14911.ellipticPriorCov`,
  `Papers.arxiv_2501_14911.posDef_ellipticShiftedOp`,
  `Papers.arxiv_2501_14911.posDef_ellipticPrecision`,
  `Papers.arxiv_2501_14911.posDef_ellipticPriorCov`, `Papers.arxiv_2501_14911.robinLaplacian1D`,
  `Papers.arxiv_2501_14911.robinLaplacian1D_zero_eq_neumann`,
  `Papers.arxiv_2501_14911.robinLaplacian1D_one_eq_poissonTridiag`,
  `Papers.arxiv_2501_14911.robinLaplacian1D_one_unitMesh_eq_poissonP1Stiffness`,
  `Papers.arxiv_2501_14911.posSemidef_robinLaplacian1D`,
  `Papers.arxiv_2501_14911.robinLaplacian2D`,
  `Papers.arxiv_2501_14911.posSemidef_robinLaplacian2D`,
  `Papers.arxiv_2501_14911.posDef_spatialRobinPrior2D`,
  `Papers.arxiv_2501_14911.posDef_spatiotemporalRobinPrior2D`.
* **Test geometry & dimensions**: `Papers.arxiv_2501_14911.testSensorFrac`,
  `Papers.arxiv_2501_14911.testQoIFrac`, `Papers.arxiv_2501_14911.testSensorLoc`,
  `Papers.arxiv_2501_14911.testQoILoc`, `Papers.arxiv_2501_14911.testSensorLoc_mem_bottom`,
  `Papers.arxiv_2501_14911.testQoILoc_mem_surface`,
  `Papers.arxiv_2501_14911.injective_testSensorLoc`,
  `Papers.arxiv_2501_14911.injective_testQoILoc`,
  `Papers.arxiv_2501_14911.testConfig_dimensions`.
* **3-Gaussian seafloor source**: `Papers.arxiv_2501_14911.SeafloorGaussianParams`,
  `Papers.arxiv_2501_14911.seafloorGaussianParams`,
  `Papers.arxiv_2501_14911.seafloorGaussianSpatial`,
  `Papers.arxiv_2501_14911.seafloorGaussianMode`,
  `Papers.arxiv_2501_14911.seafloorDeformationRate`,
  `Papers.arxiv_2501_14911.integral_seafloorGaussianMode`,
  `Papers.arxiv_2501_14911.integral_seafloorDeformationRate`.
* **Witness & counterexample**: `Papers.arxiv_2501_14911.endToEnd_tsunamiDigitalTwin_witness`,
  `Papers.arxiv_2501_14911.temporalPriorCounterexampleCov`,
  `Papers.arxiv_2501_14911.not_isBlockToeplitz_temporalPrior_mul_p2o_transpose`.

## Source correspondence

* `JCP-tsunami-paper.tex` (Section 5):
  * `\label{eq:prior-cov}`: `ellipticShiftedOp`, `ellipticPrecision`,
    `ellipticPriorCov`, `robinLaplacian1D`, `robinLaplacian2D`, `posDef_spatialRobinPrior2D`,
    `posDef_spatiotemporalRobinPrior2D`.
  * Test configuration & `\label{fig:domain}`: `testSensorLoc`, `testQoILoc`,
    `testSensorLoc_mem_bottom`, `testQoILoc_mem_surface`, `testConfig_dimensions`.
  * `\label{eq:source-example}`, `\label{eq:source-example-Gaussians}`,
    `\label{tab:seafloor-gaussians}`: `SeafloorGaussianParams`,
    `seafloorGaussianParams`, `seafloorGaussianMode`, `seafloorDeformationRate`,
    `integral_seafloorGaussianMode`, `integral_seafloorDeformationRate`.
* `JCP-tsunami-paper.tex` (Section 4, Phases 2–3, and Section 5, fn. 8):
  `not_isBlockToeplitz_temporalPrior_mul_p2o_transpose` (see `README.md#formalization-notes`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped Kronecker Matrix

namespace Papers.arxiv_2501_14911

/-! ### 1. Bi-Laplacian / Matérn-type inverse elliptic Robin prior covariance -/

section EllipticRobinPrior

section AbstractElliptic

/-- Discretized shifted elliptic differential operator `A_h = α₁ I_h + α₂ L_h`, where `L_h` is a
discrete negative Laplacian `(-Δ_h)`. -/
def ellipticShiftedOp {ι : Type*} [DecidableEq ι] (α₁ α₂ : ℝ) (Lh : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  α₁ • 1 + α₂ • Lh

/-- Definitional unfolding of `ellipticShiftedOp`. -/
theorem ellipticShiftedOp_def {ι : Type*} [DecidableEq ι] (α₁ α₂ : ℝ) (Lh : Matrix ι ι ℝ) :
    ellipticShiftedOp α₁ α₂ Lh = α₁ • 1 + α₂ • Lh := rfl

@[simp, grind =]
theorem ellipticShiftedOp_apply {ι : Type*} [DecidableEq ι] (α₁ α₂ : ℝ) (Lh : Matrix ι ι ℝ)
    (i j : ι) :
    ellipticShiftedOp α₁ α₂ Lh i j = α₁ * (1 : Matrix ι ι ℝ) i j + α₂ * Lh i j := rfl

/-- Bi-Laplacian precision matrix `(α₁ I_h + α₂ L_h)^2` corresponding to `(α₁ I_h - α₂ Δ_h)^2`. -/
def ellipticPrecision {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α₁ α₂ : ℝ) (Lh : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (ellipticShiftedOp α₁ α₂ Lh) ^ 2

/-- Definitional unfolding of `ellipticPrecision`. -/
theorem ellipticPrecision_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α₁ α₂ : ℝ) (Lh : Matrix ι ι ℝ) :
    ellipticPrecision α₁ α₂ Lh = (ellipticShiftedOp α₁ α₂ Lh) ^ 2 := rfl

/-- Inverse bi-Laplacian Gaussian prior covariance `((α₁ I_h + α₂ L_h)^2)⁻¹`. -/
noncomputable def ellipticPriorCov {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α₁ α₂ : ℝ) (Lh : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (ellipticPrecision α₁ α₂ Lh)⁻¹

/-- Definitional unfolding of `ellipticPriorCov`. -/
theorem ellipticPriorCov_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α₁ α₂ : ℝ) (Lh : Matrix ι ι ℝ) :
    ellipticPriorCov α₁ α₂ Lh = (ellipticPrecision α₁ α₂ Lh)⁻¹ := rfl

/-- For `α₁ > 0`, `α₂ ≥ 0`, and any positive semidefinite `Lh`, `ellipticShiftedOp α₁ α₂ Lh` is
symmetric positive definite. -/
theorem posDef_ellipticShiftedOp {ι : Type*} [DecidableEq ι]
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 ≤ α₂)
    {Lh : Matrix ι ι ℝ} (hLh : Lh.PosSemidef) :
    (ellipticShiftedOp α₁ α₂ Lh).PosDef := by
  rw [ellipticShiftedOp_def]
  have h1 : (α₁ • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul hα₁
  have h2 : (α₂ • Lh).PosSemidef := hLh.smul hα₂
  exact h1.add_posSemidef h2

/-- For `α₁ > 0`, `α₂ ≥ 0`, and any positive semidefinite `Lh`, the squared precision matrix
`ellipticPrecision α₁ α₂ Lh` is symmetric positive definite. -/
theorem posDef_ellipticPrecision {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 ≤ α₂)
    {Lh : Matrix ι ι ℝ} (hLh : Lh.PosSemidef) :
    (ellipticPrecision α₁ α₂ Lh).PosDef := by
  have hA := posDef_ellipticShiftedOp hα₁ hα₂ hLh
  have hAt : (ellipticShiftedOp α₁ α₂ Lh)ᴴ = ellipticShiftedOp α₁ α₂ Lh := hA.isHermitian.eq
  rw [ellipticPrecision_def, sq]
  nth_rw 1 [← hAt]
  exact Matrix.PosDef.conjTranspose_mul_self _
    (Matrix.mulVec_injective_of_isUnit hA.isUnit)

/-- **Positive definiteness of the inverse elliptic prior covariance**: for `α₁ > 0`, `α₂ ≥ 0`, and
any positive semidefinite discrete negative Laplacian `Lh`, `ellipticPriorCov α₁ α₂ Lh` is
symmetric positive definite. -/
theorem posDef_ellipticPriorCov {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 ≤ α₂)
    {Lh : Matrix ι ι ℝ} (hLh : Lh.PosSemidef) :
    (ellipticPriorCov α₁ α₂ Lh).PosDef :=
  (posDef_ellipticPrecision hα₁ hα₂ hLh).inv

/-- Exact inverse relation `ellipticPrecision α₁ α₂ Lh * ellipticPriorCov α₁ α₂ Lh = 1`. -/
theorem ellipticPrecision_mul_ellipticPriorCov {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 ≤ α₂)
    {Lh : Matrix ι ι ℝ} (hLh : Lh.PosSemidef) :
    ellipticPrecision α₁ α₂ Lh * ellipticPriorCov α₁ α₂ Lh = 1 := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
    (posDef_ellipticPrecision hα₁ hα₂ hLh).isUnit
  exact Matrix.mul_nonsing_inv _ hdet

end AbstractElliptic

section ConcreteRobinLaplacian

/-- 1D boundary indicator diagonal `diag(1, 0, ..., 0, 1)` on `Fin N` (`diag(2)` when `N = 1`, so
that adding `β` at both endpoints matches `poissonTridiag 1` at `β = 1`). -/
def robinBoundaryDiag1D (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun i : Fin N ↦
    (if i.1 = 0 then (1 : ℝ) else 0) + (if i.1 + 1 = N then 1 else 0)

@[simp, grind =]
theorem robinBoundaryDiag1D_apply (N : ℕ) (i j : Fin N) :
    robinBoundaryDiag1D N i j =
      if i = j then (if i.1 = 0 then (1 : ℝ) else 0) + (if i.1 + 1 = N then 1 else 0) else 0 :=
  Matrix.diagonal_apply _ i j

/-- `robinBoundaryDiag1D N` is symmetric positive semidefinite. -/
theorem posSemidef_robinBoundaryDiag1D (N : ℕ) : (robinBoundaryDiag1D N).PosSemidef :=
  Matrix.PosSemidef.diagonal fun i ↦ add_nonneg (by split_ifs <;> norm_num)
    (by split_ifs <;> norm_num)

/-- 1D discrete negative Laplacian on `Fin N` with mesh spacing `h` and Robin boundary penalty
parameter `β ≥ 0`: `h⁻² • (neumannLaplacian1D N + β • robinBoundaryDiag1D N)`. -/
noncomputable def robinLaplacian1D (N : ℕ) (h β : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (h ^ 2)⁻¹ • (Matrix.neumannLaplacian1D N + β • robinBoundaryDiag1D N)

/-- Definitional unfolding of `robinLaplacian1D`. -/
theorem robinLaplacian1D_def (N : ℕ) (h β : ℝ) :
    robinLaplacian1D N h β =
      (h ^ 2)⁻¹ • (Matrix.neumannLaplacian1D N + β • robinBoundaryDiag1D N) := rfl

/-- At `β = 0` and unit spacing `h = 1`, `robinLaplacian1D N 1 0` recovers
`Matrix.neumannLaplacian1D N`. -/
theorem robinLaplacian1D_zero_eq_neumann (N : ℕ) :
    robinLaplacian1D N 1 0 = Matrix.neumannLaplacian1D N := by
  simp [robinLaplacian1D_def]

/-- At `β = 1` and unit spacing `h = 1`, `robinLaplacian1D N 1 1` equals the 1D Dirichlet stencil
`Matrix.poissonTridiag N` for every `N : ℕ`. -/
theorem robinLaplacian1D_one_eq_poissonTridiag (N : ℕ) :
    robinLaplacian1D N 1 1 = Matrix.poissonTridiag N := by
  ext i j
  simp only [robinLaplacian1D_def, one_pow, inv_one, one_smul, Matrix.add_apply,
    Matrix.neumannLaplacian1D_apply, robinBoundaryDiag1D_apply, Matrix.poissonTridiag_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    split_ifs <;> norm_num <;> omega
  · have hval : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    simp [hij, hval]

/-- Connection to `Matrix.poissonP1Stiffness`: on `h = 1 / (N + 1)` with `β = 1`, multiplying
`robinLaplacian1D N h 1` by `h` recovers `Matrix.poissonP1Stiffness N`. -/
theorem robinLaplacian1D_one_unitMesh_eq_poissonP1Stiffness (N : ℕ) :
    let h : ℝ := 1 / ((N : ℝ) + 1)
    h • robinLaplacian1D N h 1 = Matrix.poissonP1Stiffness N := by
  intro h
  have hh_ne : h ≠ 0 := one_div_ne_zero (by positivity)
  have h1 : robinLaplacian1D N 1 1 = Matrix.poissonTridiag N :=
    robinLaplacian1D_one_eq_poissonTridiag N
  simp only [robinLaplacian1D_def, one_pow, inv_one, one_smul] at h1
  rw [robinLaplacian1D_def, one_smul, h1, smul_smul, Matrix.poissonP1Stiffness_def]
  congr 1
  dsimp only [h]
  field_simp

/-- `robinLaplacian1D N h β` is symmetric positive semidefinite for every `N`, `h`, and `β ≥ 0`. -/
theorem posSemidef_robinLaplacian1D (N : ℕ) (h : ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    (robinLaplacian1D N h β).PosSemidef := by
  rw [robinLaplacian1D_def]
  exact ((Matrix.posSemidef_neumannLaplacian1D N).add
    ((posSemidef_robinBoundaryDiag1D N).smul hβ)).smul (inv_nonneg.mpr (sq_nonneg h))

/-- 2D discrete negative Laplacian on `Fin Nx × Fin Ny` with isotropic Robin boundary conditions,
built as the Kronecker sum `(L_{x} ⊗ₖ 1) + (1 ⊗ₖ L_{y})`. -/
noncomputable def robinLaplacian2D (Nx Ny : ℕ) (hx hy βx βy : ℝ) :
    Matrix (Fin Nx × Fin Ny) (Fin Nx × Fin Ny) ℝ :=
  Matrix.kroneckerSum (robinLaplacian1D Nx hx βx) (robinLaplacian1D Ny hy βy)

/-- Definitional unfolding of `robinLaplacian2D`. -/
theorem robinLaplacian2D_def (Nx Ny : ℕ) (hx hy βx βy : ℝ) :
    robinLaplacian2D Nx Ny hx hy βx βy =
      Matrix.kroneckerSum (robinLaplacian1D Nx hx βx) (robinLaplacian1D Ny hy βy) := rfl

private lemma posSemidef_one_kronecker {m n : Type*} [Finite m] [DecidableEq m]
    [Finite n] {B : Matrix n n ℝ} (hB : B.PosSemidef) :
    ((1 : Matrix m m ℝ) ⊗ₖ B).PosSemidef := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · exact Matrix.IsHermitian.kronecker Matrix.isHermitian_one hB.isHermitian
  · rw [Matrix.star_dotProduct_one_kronecker_mulVec]
    exact Finset.sum_nonneg fun i _ ↦ hB.dotProduct_mulVec_nonneg _

private lemma posSemidef_kronecker_one {m n : Type*} [Finite m]
    [Finite n] [DecidableEq n] {A : Matrix m m ℝ} (hA : A.PosSemidef) :
    (A ⊗ₖ (1 : Matrix n n ℝ)).PosSemidef := by
  let e : m × n ≃ n × m := Equiv.prodComm m n
  have hre : A ⊗ₖ (1 : Matrix n n ℝ) =
      Matrix.submatrix ((1 : Matrix n n ℝ) ⊗ₖ A) e e := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp [e, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_comm]
  rw [hre]
  exact Matrix.PosSemidef.submatrix (posSemidef_one_kronecker hA) e

/-- `robinLaplacian2D Nx Ny hx hy βx βy` is symmetric positive semidefinite for `βx, βy ≥ 0`. -/
theorem posSemidef_robinLaplacian2D (Nx Ny : ℕ) (hx hy : ℝ) {βx βy : ℝ}
    (hβx : 0 ≤ βx) (hβy : 0 ≤ βy) :
    (robinLaplacian2D Nx Ny hx hy βx βy).PosSemidef := by
  rw [robinLaplacian2D_def, Matrix.kroneckerSum_def]
  exact (posSemidef_kronecker_one (posSemidef_robinLaplacian1D Nx hx hβx)).add
    (posSemidef_one_kronecker (posSemidef_robinLaplacian1D Ny hy hβy))

/-- The 2D spatial Robin bi-Laplacian prior covariance
`ellipticPriorCov α₁ α₂ (robinLaplacian2D Nx Ny hx hy βx βy)` is positive definite whenever
`α₁ > 0`, `α₂ ≥ 0`, and `βx, βy ≥ 0` (e.g. for `Nx = Ny = 513`, `hx = hy = 0.25`). -/
theorem posDef_spatialRobinPrior2D (Nx Ny : ℕ) (hx hy : ℝ) {α₁ α₂ βx βy : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 ≤ α₂) (hβx : 0 ≤ βx) (hβy : 0 ≤ βy) :
    (ellipticPriorCov α₁ α₂ (robinLaplacian2D Nx Ny hx hy βx βy)).PosDef :=
  posDef_ellipticPriorCov hα₁ hα₂ (posSemidef_robinLaplacian2D Nx Ny hx hy hβx hβy)

/-- The spatiotemporal block-diagonal Robin prior covariance
`(1 : Matrix (Fin Nt) (Fin Nt) ℝ) ⊗ₖ ellipticPriorCov α₁ α₂ (robinLaplacian2D Nx Ny hx hy βx βy)`
is symmetric positive definite and preserves the block-Toeplitz structure of `priorAdjMap` for
every `p2oMatrix` and `p2qMatrix`. -/
theorem posDef_spatiotemporalRobinPrior2D (Nt Nx Ny : ℕ) (hx hy : ℝ) {α₁ α₂ βx βy : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 ≤ α₂) (hβx : 0 ≤ βx) (hβy : 0 ≤ βy) :
    ((1 : Matrix (Fin Nt) (Fin Nt) ℝ) ⊗ₖ
      ellipticPriorCov α₁ α₂ (robinLaplacian2D Nx Ny hx hy βx βy)).PosDef :=
  Matrix.PosDef.one_kronecker (posDef_spatialRobinPrior2D Nx Ny hx hy hα₁ hα₂ hβx hβy)

end ConcreteRobinLaplacian

end EllipticRobinPrior

/-! ### 2. 3D test configuration sensor/QoI coordinates and dimension identities -/

section TestConfigurationGeometry

/-- Relative fractional coordinates `{0.125, 0.25, 0.375, 0.5, 0.625, 0.75, 0.875}` of the
uniform `7 × 7` seafloor pressure sensor grid (`(k + 1) / 8` for `k : Fin 7`). -/
noncomputable def testSensorFrac (k : Fin 7) : ℝ :=
  ((k : ℝ) + 1) / 8

/-- Relative fractional coordinates `{0.5, 0.625, 0.75, 0.875}` of the uniform `4 × 4`
sea-surface QoI grid (`(k + 4) / 8` for `k : Fin 4`). -/
noncomputable def testQoIFrac (k : Fin 4) : ℝ :=
  ((k : ℝ) + 4) / 8

/-- Seafloor pressure sensor coordinates `(x_d, y_d, 0) ∈ ℝ³` for `(i, j) : Fin 7 × Fin 7` on the
3D test domain `(0, 128) × (0, 128) × (0, 4)` (giving `{16, 32, 48, 64, 80, 96, 112}² × {0}`). -/
noncomputable def testSensorLoc (p : Fin 7 × Fin 7) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![128 * testSensorFrac p.1, 128 * testSensorFrac p.2, 0]

/-- Sea-surface QoI coordinates `(x_q, y_q, 4) ∈ ℝ³` for `(i, j) : Fin 4 × Fin 4` on the 3D test
domain `(0, 128) × (0, 128) × (0, 4)` (giving `{64, 80, 96, 112}² × {4}`). -/
noncomputable def testQoILoc (p : Fin 4 × Fin 4) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![128 * testQoIFrac p.1, 128 * testQoIFrac p.2, 4]

/-- Every one of the `49` seafloor sensor locations lies in `testOceanDomain.bottom` and carries
outward unit normal `(0, 0, -1)`. -/
theorem testSensorLoc_mem_bottom (p : Fin 7 × Fin 7) :
    testSensorLoc p ∈ testOceanDomain.bottom ∧
      testOceanDomain.outwardNormal (testSensorLoc p) = EuclideanSpace.single 2 (-1) := by
  have hi : 0 < 128 * testSensorFrac p.1 ∧ 128 * testSensorFrac p.1 < 128 := by
    have hlt : (p.1 : ℝ) < 7 := by exact_mod_cast p.1.isLt
    have hge : (0 : ℝ) ≤ p.1 := Nat.cast_nonneg _
    dsimp [testSensorFrac]; constructor <;> linarith
  have hj : 0 < 128 * testSensorFrac p.2 ∧ 128 * testSensorFrac p.2 < 128 := by
    have hlt : (p.2 : ℝ) < 7 := by exact_mod_cast p.2.isLt
    have hge : (0 : ℝ) ≤ p.2 := Nat.cast_nonneg _
    dsimp [testSensorFrac]; constructor <;> linarith
  refine ⟨?_, ?_⟩
  · simp [testSensorLoc, mem_testOceanDomain_bottom, hi.1, hi.2, hj.1, hj.2]
  · exact outwardNormal_testOceanDomain_of_eq_zero rfl

/-- Every one of the `16` sea-surface QoI locations lies in `testOceanDomain.surface` and carries
outward unit normal `(0, 0, 1)`. -/
theorem testQoILoc_mem_surface (p : Fin 4 × Fin 4) :
    testQoILoc p ∈ testOceanDomain.surface ∧
      testOceanDomain.outwardNormal (testQoILoc p) = EuclideanSpace.single 2 1 := by
  have hi : 0 < 128 * testQoIFrac p.1 ∧ 128 * testQoIFrac p.1 < 128 := by
    have hlt : (p.1 : ℝ) < 4 := by exact_mod_cast p.1.isLt
    have hge : (0 : ℝ) ≤ p.1 := Nat.cast_nonneg _
    dsimp [testQoIFrac]; constructor <;> linarith
  have hj : 0 < 128 * testQoIFrac p.2 ∧ 128 * testQoIFrac p.2 < 128 := by
    have hlt : (p.2 : ℝ) < 4 := by exact_mod_cast p.2.isLt
    have hge : (0 : ℝ) ≤ p.2 := Nat.cast_nonneg _
    dsimp [testQoIFrac]; constructor <;> linarith
  refine ⟨?_, ?_⟩
  · simp [testQoILoc, mem_testOceanDomain_surface, hi.1, hi.2, hj.1, hj.2]
  · exact outwardNormal_testOceanDomain_of_eq_four rfl

/-- All `49` seafloor sensor locations are pairwise distinct. -/
theorem injective_testSensorLoc : Function.Injective testSensorLoc := by
  intro p₁ p₂ h
  have h0 : testSensorLoc p₁ 0 = testSensorLoc p₂ 0 := congrArg (fun v ↦ v 0) h
  have h1 : testSensorLoc p₁ 1 = testSensorLoc p₂ 1 := congrArg (fun v ↦ v 1) h
  dsimp [testSensorLoc, testSensorFrac] at h0 h1
  have hp1 : (p₁.1 : ℝ) = (p₂.1 : ℝ) := by linarith
  have hp2 : (p₁.2 : ℝ) = (p₂.2 : ℝ) := by linarith
  exact Prod.ext (Fin.ext (Nat.cast_injective hp1)) (Fin.ext (Nat.cast_injective hp2))

/-- All `16` sea-surface QoI locations are pairwise distinct. -/
theorem injective_testQoILoc : Function.Injective testQoILoc := by
  intro p₁ p₂ h
  have h0 : testQoILoc p₁ 0 = testQoILoc p₂ 0 := congrArg (fun v ↦ v 0) h
  have h1 : testQoILoc p₁ 1 = testQoILoc p₂ 1 := congrArg (fun v ↦ v 1) h
  dsimp [testQoILoc, testQoIFrac] at h0 h1
  have hp1 : (p₁.1 : ℝ) = (p₂.1 : ℝ) := by linarith
  have hp2 : (p₁.2 : ℝ) = (p₂.2 : ℝ) := by linarith
  exact Prod.ext (Fin.ext (Nat.cast_injective hp1)) (Fin.ext (Nat.cast_injective hp2))

/-- Exact spatial and spatiotemporal dimension identities for the 3D ocean test configuration
(`128 / 0.25 + 1 = 513` seafloor nodes per horizontal axis, `N_m = 263169`, `N_d = 49`,
`N_q = 16`, `N_t = 500`, `N_t^q = 50`, stride `10`). -/
theorem testConfig_dimensions :
    (128 / (1 / 4 : ℝ) + 1 = 513) ∧
    (4 / (1 / 8 : ℝ) + 1 = 33) ∧
    Fintype.card (Fin 513 × Fin 513) = 263169 ∧
    Fintype.card (Fin 7 × Fin 7) = 49 ∧
    Fintype.card (Fin 4 × Fin 4) = 16 ∧
    263169 * 500 = 131584500 ∧
    49 * 500 = 24500 ∧
    16 * 50 = 800 ∧
    500 = 10 * 50 := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  norm_num

end TestConfigurationGeometry

/-! ### 3. Synthetic 3-Gaussian seafloor deformation source and exact time integral -/

section SeafloorGaussians

/-- Parameter record `(A, Tr, Xr, Yr, Xc, Yc)` for one spatiotemporal Gaussian seafloor
deformation component. -/
@[ext]
structure SeafloorGaussianParams where
  /-- Peak vertical displacement amplitude $A^{(i)}$ (m). -/
  amp : ℝ
  /-- Rise time $T_{\mathrm r}^{(i)} > 0$ (s). -/
  riseTime : ℝ
  /-- Characteristic $x$-width $X_{\mathrm r}^{(i)} > 0$ (km). -/
  widthX : ℝ
  /-- Characteristic $y$-width $Y_{\mathrm r}^{(i)} > 0$ (km). -/
  widthY : ℝ
  /-- Spatial $x$-center $X_{\mathrm c}^{(i)}$ (km). -/
  centerX : ℝ
  /-- Spatial $y$-center $Y_{\mathrm c}^{(i)}$ (km). -/
  centerY : ℝ
  /-- Positivity of rise time $T_{\mathrm r}^{(i)} > 0$. -/
  riseTime_pos : 0 < riseTime
  /-- Positivity of $x$-width $X_{\mathrm r}^{(i)} > 0$. -/
  widthX_pos : 0 < widthX
  /-- Positivity of $y$-width $Y_{\mathrm r}^{(i)} > 0$. -/
  widthY_pos : 0 < widthY

/-- Three mixed Gaussian seafloor deformation parameter tuples `i ∈ Fin 3` with amplitudes
`(4, 1, -1/2)`, rise times `(20, 10, 10)`, widths `(16, 32)`, `(4, 4)`, `(4, 8)`, and centers
`(64, 64)`, `(64, 88)`, `(70, 56)`. -/
noncomputable def seafloorGaussianParams : Fin 3 → SeafloorGaussianParams
  | 0 => ⟨4, 20, 16, 32, 64, 64, by norm_num, by norm_num, by norm_num⟩
  | 1 => ⟨1, 10, 4, 4, 64, 88, by norm_num, by norm_num, by norm_num⟩
  | 2 => ⟨-1 / 2, 10, 4, 8, 70, 56, by norm_num, by norm_num, by norm_num⟩

/-- Spatial Gaussian envelope
$A^{(i)} \exp\big(-((x - X_{\mathrm c}^{(i)}) / X_{\mathrm r}^{(i)})^2
  - ((y - Y_{\mathrm c}^{(i)}) / Y_{\mathrm r}^{(i)})^2\big)$. -/
noncomputable def seafloorGaussianSpatial (g : SeafloorGaussianParams) (x y : ℝ) : ℝ :=
  g.amp * Real.exp (-((x - g.centerX) / g.widthX) ^ 2 - ((y - g.centerY) / g.widthY) ^ 2)

/-- Single spatiotemporal Gaussian seafloor velocity mode
$G(x, y, t) = A e^{-((x - X_{\mathrm c})/X_{\mathrm r})^2 - ((y - Y_{\mathrm c})/Y_{\mathrm r})^2}
  \frac{\pi}{2 T_{\mathrm r}} \sin(\pi t / T_{\mathrm r})$ for $t \le T_{\mathrm r}$ and $0$ for
$t > T_{\mathrm r}$. -/
noncomputable def seafloorGaussianMode (g : SeafloorGaussianParams) (x y t : ℝ) : ℝ :=
  if t ≤ g.riseTime then
    seafloorGaussianSpatial g x y * (Real.pi / (2 * g.riseTime)) *
      Real.sin (Real.pi * t / g.riseTime)
  else 0

/-- Three-Gaussian synthetic seafloor deformation rate
$\frac{\partial b}{\partial t}(x, y, t) = \sum_{i=1}^3 G^{(i)}(x, y, t)$. -/
noncomputable def seafloorDeformationRate (x y t : ℝ) : ℝ :=
  ∑ i : Fin 3, seafloorGaussianMode (seafloorGaussianParams i) x y t

private lemma intervalIntegrable_seafloorGaussianMode_aux (g : SeafloorGaussianParams) (x y : ℝ)
    {T : ℝ} (hT : g.riseTime ≤ T) :
    IntervalIntegrable (fun t ↦ seafloorGaussianMode g x y t) volume 0 g.riseTime ∧
      IntervalIntegrable (fun t ↦ seafloorGaussianMode g x y t) volume g.riseTime T := by
  let Tr := g.riseTime
  have hTr : 0 < Tr := g.riseTime_pos
  let c : ℝ := seafloorGaussianSpatial g x y * (Real.pi / (2 * Tr))
  let φ : ℝ → ℝ := fun t ↦ c * Real.sin ((Real.pi / Tr) * t)
  have hφ_cont : Continuous φ :=
    continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  refine ⟨?_, ?_⟩
  · refine (hφ_cont.intervalIntegrable 0 Tr).congr fun t ht ↦ ?_
    rw [uIoc_of_le hTr.le] at ht
    simp only [seafloorGaussianMode, show t ≤ g.riseTime from ht.2, ↓reduceIte, φ, c, Tr]
    rw [div_mul_eq_mul_div, mul_assoc]
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    refine (integrableOn_zero (μ := volume) (s := Ioc Tr T)).congr_fun (fun t ht ↦ ?_)
      measurableSet_Ioc
    simp only [seafloorGaussianMode]
    exact (ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr ht.1)).symm

/-- **Exact time-integrated displacement of one Gaussian seafloor mode**: because
$\int_0^{T_{\mathrm r}} \frac{\pi}{2 T_{\mathrm r}} \sin(\pi t / T_{\mathrm r}) \, dt = 1$ and the
mode vanishes for $t > T_{\mathrm r}$, integrating `seafloorGaussianMode g x y` over `[0, T]` for
any $T \ge T_{\mathrm r}$ recovers the exact total spatial displacement
`seafloorGaussianSpatial g x y`. -/
theorem integral_seafloorGaussianMode (g : SeafloorGaussianParams) (x y : ℝ) {T : ℝ}
    (hT : g.riseTime ≤ T) :
    (∫ t in (0 : ℝ)..T, seafloorGaussianMode g x y t) = seafloorGaussianSpatial g x y := by
  let Tr := g.riseTime
  have hTr : 0 < Tr := g.riseTime_pos
  let c : ℝ := seafloorGaussianSpatial g x y * (Real.pi / (2 * Tr))
  let φ : ℝ → ℝ := fun t ↦ c * Real.sin ((Real.pi / Tr) * t)
  obtain ⟨hInt1, hInt2⟩ := intervalIntegrable_seafloorGaussianMode_aux g x y hT
  rw [← intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2]
  have h2_zero : (∫ t in Tr..T, seafloorGaussianMode g x y t) = 0 := by
    rw [intervalIntegral.integral_of_le hT]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    simp only [seafloorGaussianMode]
    exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr ht.1)
  have h1_eq : (∫ t in (0 : ℝ)..Tr, seafloorGaussianMode g x y t) = ∫ t in (0 : ℝ)..Tr, φ t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hTr.le] at ht
    simp only [seafloorGaussianMode, show t ≤ g.riseTime from ht.2, ↓reduceIte, φ, c, Tr]
    rw [div_mul_eq_mul_div, mul_assoc]
  rw [h2_zero, add_zero, h1_eq]
  have hω : Real.pi / Tr ≠ 0 := div_ne_zero Real.pi_ne_zero hTr.ne'
  dsimp only [φ]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left Real.sin hω, smul_eq_mul,
    mul_zero, div_mul_cancel₀ _ hTr.ne', integral_sin, Real.cos_zero, Real.cos_pi]
  dsimp only [c]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hTr_ne : Tr ≠ 0 := hTr.ne'
  field_simp
  norm_num

/-- **Exact total seafloor displacement for the 3-Gaussian seafloor deformation source**:
for any time horizon $T \ge 20$ (including $T = 50$), the time integral of
`seafloorDeformationRate x y` over `[0, T]` equals the sum of the three spatial Gaussian
displacement fields $\sum_{i=1}^3 A^{(i)} \exp(\cdots)$. -/
theorem integral_seafloorDeformationRate (x y : ℝ) {T : ℝ} (hT : 20 ≤ T) :
    (∫ t in (0 : ℝ)..T, seafloorDeformationRate x y t) =
      ∑ i : Fin 3, seafloorGaussianSpatial (seafloorGaussianParams i) x y := by
  have hrise : ∀ i : Fin 3, (seafloorGaussianParams i).riseTime ≤ T := fun i ↦ by
    fin_cases i <;> dsimp [seafloorGaussianParams] <;> linarith
  have hi : ∀ i : Fin 3, IntervalIntegrable
      (fun t ↦ seafloorGaussianMode (seafloorGaussianParams i) x y t) volume 0 T := fun i ↦ by
    obtain ⟨h1, h2⟩ :=
      intervalIntegrable_seafloorGaussianMode_aux (seafloorGaussianParams i) x y (hrise i)
    exact h1.trans h2
  have hsum : (fun t ↦ seafloorDeformationRate x y t) = fun t ↦
      (seafloorGaussianMode (seafloorGaussianParams 0) x y t +
        seafloorGaussianMode (seafloorGaussianParams 1) x y t) +
      seafloorGaussianMode (seafloorGaussianParams 2) x y t := by
    ext t; simp [seafloorDeformationRate, Fin.sum_univ_three]
  rw [hsum, intervalIntegral.integral_add ((hi 0).add (hi 1)) (hi 2),
    intervalIntegral.integral_add (hi 0) (hi 1), Fin.sum_univ_three,
    integral_seafloorGaussianMode _ x y (hrise 0),
    integral_seafloorGaussianMode _ x y (hrise 1),
    integral_seafloorGaussianMode _ x y (hrise 2)]

end SeafloorGaussians

/-! ### 4. End-to-end joint non-vacuity witness across PDE, RK4 LTI, Robin prior, and Phase 1–4 -/

section EndToEndWitness

/-- End-to-end joint non-vacuity witness connecting:
1. physical seawater parameters `P` (`ρ = 1025`, `K = 2.3e9`, `g = 9.81`) and the classical 3D
   coupled acoustic-gravity PDE solution `isClassicalFwdAcousticGravity_sphericalWave P` on
   `testOceanDomain` with non-vanishing bottom pressure and seafloor forcing;
2. a multi-state (`N_w = 2`), two-parameter-node (`N_m = 2`), multi-step (`N_t = 2`) RK4-discretized
   LTI system with `p2oMatrix`, `p2qMatrix`, and multi-rate `stridedP2QMatrix 2`;
3. the spatial Robin bi-Laplacian prior `Γspatial = ellipticPriorCov 1 1 (robinLaplacian1D 2 1 1)`
   and spatiotemporal prior `Γprior = 1 ⊗ₖ Γspatial`, preserving `IsBlockToeplitz` of `Gᵀ` and
   `Gqᵀ`;
4. exact Phase 4 equivalence `onlineMapPoint = mapPoint` and `onlineQoIPredict = qoiMapPoint`, and
   regular conditional Gaussian law `condDistrib_qoi_linearGaussian` on the product probability
   space. -/
theorem endToEnd_tsunamiDigitalTwin_witness :
    let P : AcousticGravityParams := ⟨1025, 2.3e9, 9.81, by norm_num, by norm_num, by norm_num⟩
    let Ah : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => -1 | 1, 1 => 0
    let Ch : Matrix (Fin 2) (Fin 2) ℝ := 1
    let A := rk4LtiTransition 1 Ah
    let C := rk4LtiInput 1 Ah Ch
    let B : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun | 0, 0 => 1 | 0, 1 => 0
    let Bq : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun | 0, 0 => 0 | 0, 1 => 1
    let F := p2oMatrix (Nt := 2) A B C
    let Fq := p2qMatrix (Nt := 2) A Bq C
    let FqSub := stridedP2QMatrix (Ntm := 2) (Ntq := 1) 2 A Bq C
    let Γspatial := ellipticPriorCov 1 1 (robinLaplacian1D 2 1 1)
    let Γprior : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
      (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ Γspatial
    let Γnoise : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ := 1
    let mprior : Fin 2 × Fin 2 → ℝ := 0
    let dobs : Fin 2 × Fin 1 → ℝ := fun | (0, 0) => 1 | (1, 0) => 2
    let μ := (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2 × Fin 2)) Γprior).prod
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2 × Fin 1)) Γnoise)
    IsWellPosedOceanDomain testOceanDomain ∧
    IsClassicalFwdAcousticGravity P testOceanDomain (2 / P.soundSpeed)
      (sphericalWaveVel P) (sphericalWavePress P) 0 (sphericalWaveBottomSrc P) ∧
    sphericalWavePress P (1 / P.soundSpeed) (WithLp.toLp 2 ![64, 64, 0]) ≠ 0 ∧
    sphericalWaveBottomSrc P (1 / P.soundSpeed) (WithLp.toLp 2 ![64, 64, 0]) ≠ 0 ∧
    F ≠ 0 ∧ Fq ≠ 0 ∧ FqSub ≠ 0 ∧
    Γspatial.PosDef ∧ Γprior.PosDef ∧ Γnoise.PosDef ∧
    (dataCovariance F Γprior Γnoise).PosDef ∧
    Matrix.IsBlockToeplitz (priorAdjMap Γprior F) ∧
    Matrix.IsBlockToeplitz (priorAdjMap Γprior Fq) ∧
    onlineMapPoint F Γprior Γnoise mprior dobs = mapPoint F Γprior Γnoise mprior dobs ∧
    onlineQoIPredict F Fq Γprior Γnoise mprior dobs =
      qoiMapPoint F Fq Γprior Γnoise mprior dobs ∧
    onlineQoIPredict F FqSub Γprior Γnoise mprior dobs =
      qoiMapPoint F FqSub Γprior Γnoise mprior dobs ∧
    (condDistrib (FqSub.toEuclideanLin ∘ Prod.fst)
      (fun ω ↦ F.toEuclideanLin ω.1 + ω.2) μ =ᵐ[μ.map fun ω ↦ F.toEuclideanLin ω.1 + ω.2]
      fun d ↦ multivariateGaussian
        (WithLp.toLp 2 (onlineQoIPredict F FqSub Γprior Γnoise 0 d.ofLp))
        (qoiPostCov F FqSub Γprior Γnoise)) := by
  intro P Ah Ch A C B Bq F Fq FqSub Γspatial Γprior Γnoise mprior dobs μ
  have hAh2 : Ah ^ 2 = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pow_two, Ah, Matrix.mul_apply, Fin.sum_univ_two]
  have hAh3 : Ah ^ 3 = -Ah := by rw [pow_succ, hAh2, neg_one_mul]
  have hC_eq : C = (5 / 6 : ℝ) • 1 + (11 / 24 : ℝ) • Ah := by
    simp only [C, Ch, rk4LtiInput_def, Matrix.mul_one, hAh2, hAh3]; module
  have hC00 : C 0 0 = 5 / 6 := by simp [hC_eq, Ah]
  have hC11 : C 1 1 = 5 / 6 := by simp [hC_eq, Ah]
  have hFne : F ≠ 0 := fun h0 ↦ by
    have h := congrFun₂ h0 (0, 0) (0, 0)
    simp [F, B, Matrix.mul_apply, Fin.sum_univ_two, hC00] at h
  have hFqne : Fq ≠ 0 := fun h0 ↦ by
    have h := congrFun₂ h0 (0, 0) (0, 1)
    simp [Fq, Bq, Matrix.mul_apply, Fin.sum_univ_two, hC11] at h
  have hFqSubne : FqSub ≠ 0 := fun h0 ↦ by
    have h := congrFun₂ h0 (0, 0) (1, 1)
    simp [FqSub, Bq, Matrix.mul_apply, Fin.sum_univ_two, hC11] at h
  have hΓsp : Γspatial.PosDef :=
    posDef_ellipticPriorCov one_pos zero_le_one (posSemidef_robinLaplacian1D 2 1 zero_le_one)
  have hΓp : Γprior.PosDef := Matrix.PosDef.one_kronecker hΓsp
  have hΓn : Γnoise.PosDef := Matrix.PosDef.one
  have hm : HasLaw Prod.fst (multivariateGaussian 0 Γprior) μ := ⟨by fun_prop, by simp [μ]⟩
  have hν : HasLaw Prod.snd (multivariateGaussian 0 Γnoise) μ := ⟨by fun_prop, by simp [μ]⟩
  have hcond := condDistrib_qoi_linearGaussian F FqSub 0 hΓp hΓn hm hν
    ((indepFun_iff_hasLaw_prodMk_prod hm hν).mpr HasLaw.id)
  have hcond' : condDistrib (FqSub.toEuclideanLin ∘ Prod.fst)
      (fun ω ↦ F.toEuclideanLin ω.1 + ω.2) μ =ᵐ[μ.map fun ω ↦ F.toEuclideanLin ω.1 + ω.2]
      fun d ↦ multivariateGaussian
        (WithLp.toLp 2 (onlineQoIPredict F FqSub Γprior Γnoise 0 d.ofLp))
        (qoiPostCov F FqSub Γprior Γnoise) := by
    filter_upwards [hcond] with d hd
    rw [hd, onlineQoIPredict_eq_qoiMapPoint]; rfl
  exact ⟨isWellPosedOceanDomain_testOceanDomain,
    isClassicalFwdAcousticGravity_sphericalWave P,
    sphericalWavePress_active P,
    sphericalWaveBottomSrc_active P,
    hFne, hFqne, hFqSubne,
    hΓsp, hΓp, hΓn,
    posDef_dataCovariance F hΓp hΓn,
    isBlockToeplitz_spatialPrior_mul_p2o_transpose Γspatial A B C,
    isBlockToeplitz_spatialPrior_mul_transpose Γspatial (isBlockToeplitz_p2qMatrix A Bq C),
    onlineMapPoint_eq_mapPoint F hΓp hΓn mprior dobs,
    onlineQoIPredict_eq_qoiMapPoint F Fq Γprior Γnoise mprior dobs,
    onlineQoIPredict_eq_qoiMapPoint F FqSub Γprior Γnoise mprior dobs,
    hcond'⟩

end EndToEndWitness

/-! ### 5. Counterexample to block-Toeplitz preservation under temporally correlated priors -/

section ErrataCounterexample

/-- Concrete `2 × 2` symmetric positive-definite block-Toeplitz prior covariance matrix
`[[2, 1], [1, 2]]` on `Fin 2 × Fin 1` exhibiting stationary lag-1 temporal correlation. -/
def temporalPriorCounterexampleCov : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then 2 else 1

@[simp, grind =]
theorem temporalPriorCounterexampleCov_apply (p q : Fin 2 × Fin 1) :
    temporalPriorCounterexampleCov p q = if p.1 = q.1 then 2 else 1 := rfl

/-- **Disproof of `IsBlockToeplitz (Γprior * Fᵀ)` for general stationary (block-Toeplitz) priors**:
on `N_t = 2` time steps with scalar autonomous LTI system `A = B = C = 1` (so `F = p2oMatrix A B C`
is lower-triangular Toeplitz `[[1, 0], [1, 1]]` and `Fᵀ = [[1, 1], [0, 1]]`) and positive-definite
symmetric block-Toeplitz prior `Γprior = [[2, 1], [1, 2]]`:
1. `Γprior` is symmetric positive definite (`PosDef`);
2. `Γprior` is time-shift invariant (`Matrix.IsBlockToeplitz Γprior`);
3. `F = p2oMatrix (Nt := 2) 1 1 1` is nonzero, block Toeplitz, and block lower-triangular;
4. Yet `Gᵀ = priorAdjMap Γprior F = Γprior * Fᵀ = [[2, 3], [1, 3]]` satisfies
   `(Gᵀ)_{0,0} = 2 ≠ 3 = (Gᵀ)_{1,1}`, so `¬ Matrix.IsBlockToeplitz (priorAdjMap Γprior F)`. -/
theorem not_isBlockToeplitz_temporalPrior_mul_p2o_transpose :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let C : Matrix (Fin 1) (Fin 1) ℝ := 1
    let F := p2oMatrix (Nt := 2) A B C
    let Γprior := temporalPriorCounterexampleCov
    Γprior.PosDef ∧
      Matrix.IsBlockToeplitz Γprior ∧
      Matrix.IsBlockToeplitz F ∧
      Matrix.IsBlockLowerTriangular F ∧
      priorAdjMap Γprior F (0, 0) (0, 0) = 2 ∧
      priorAdjMap Γprior F (1, 0) (1, 0) = 3 ∧
      ¬ Matrix.IsBlockToeplitz (priorAdjMap Γprior F) := by
  intro A B C F Γprior
  have hSymm : Γprior.IsHermitian := by
    ext ⟨i, u⟩ ⟨j, v⟩
    fin_cases u; fin_cases v; fin_cases i <;> fin_cases j <;> simp [Γprior]
  have hPD : Γprior.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hSymm fun x hx ↦ ?_
    have hsum : star x ⬝ᵥ (Γprior *ᵥ x) =
        (x (0, 0)) ^ 2 + (x (1, 0)) ^ 2 + (x (0, 0) + x (1, 0)) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
        Fin.sum_univ_one, Pi.star_apply, star_trivial, Γprior,
        temporalPriorCounterexampleCov_apply]
      norm_num
      ring
    rw [hsum]
    by_cases h0 : x (0, 0) = 0
    · have h1 : x (1, 0) ≠ 0 := fun h1 ↦ hx (by
        ext ⟨i, u⟩; fin_cases u; fin_cases i <;> simp [h0, h1])
      have hsq : 0 < (x (1, 0)) ^ 2 := sq_pos_of_ne_zero h1
      positivity
    · have hsq : 0 < (x (0, 0)) ^ 2 := sq_pos_of_ne_zero h0
      positivity
  have hBT_prior : Matrix.IsBlockToeplitz Γprior := by
    intro i₁ j₁ i₂ j₂ a b hshift
    fin_cases a; fin_cases b
    fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
      simp_all [Γprior]
  have hG00 : priorAdjMap Γprior F (0, 0) (0, 0) = 2 := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Γprior, F, A, B, C]
  have hG11 : priorAdjMap Γprior F (1, 0) (1, 0) = 3 := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Γprior, F, A, B, C]
    norm_num
  have hNotBT : ¬ Matrix.IsBlockToeplitz (priorAdjMap Γprior F) := by
    intro hBT
    have heq := hBT 0 0 1 1 0 0 rfl
    rw [hG00, hG11] at heq
    norm_num at heq
  exact ⟨hPD, hBT_prior, isBlockToeplitz_p2oMatrix A B C, isBlockLowerTriangular_p2oMatrix A B C,
    hG00, hG11, hNotBT⟩

end ErrataCounterexample

end Papers.arxiv_2501_14911
