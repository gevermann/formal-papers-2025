module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karen Habermann, Emmanuel Hartman,
   "Brownian motion on spaces of discrete regular curves", arXiv:2510.24593,
   https://arxiv.org/abs/2510.24593v1, DOI: https://doi.org/10.1214/26-ECP768. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Cholesky
public import PaperLib.Probability.Diffusion.RiemannianBrownian
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2510_24593.Defs
public import Papers.arxiv_2510_24593.EdgeRational

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Divergence
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# Coordinate Brownian Drift, Cholesky Diffusion, and Euler–Maruyama Scheme

This module formalizes the local coordinate stochastic differential equation coefficients and the
Euler–Maruyama discretization scheme for Riemannian Brownian motion on spaces of discrete regular
curves from Habermann and Hartman, *Brownian motion on spaces of discrete regular curves*
(`arXiv:2510.24593v1`, DOI `10.1214/26-ECP768`). All declarations in this module are proved under
standard Lean axioms.

## Main declarations

- `sobolevInvMetricMatrix`: the inverse coordinate metric matrix $(\mathbf{G}^m(v))^{-1}$, its
  symmetry, positive-definiteness, positive-semidefiniteness, and $C^\infty$ smoothness on
  `discreteRegularCurvesOpens d n`.
- `sobolevCholeskyDiffusion`, `sobolevDiffusionMap`, and `sobolevDiffusionCLM`: the Cholesky
  diffusion factor $\sigma(v)$ satisfying $\sigma(v)\sigma(v)^\top = (\mathbf{G}^m)^{-1}(v)$ with
  lower-triangularity and strictly positive diagonal on `DiscreteRegularCurves d n`, together with
  the induced ambient linear diffusion operator.
- `coordPartial`, `sobolevBrownianDriftCoord`, and `sobolevBrownianDrift`: the Riemannian Brownian
  drift vector $b(v)$, its logarithmic-determinant automatic-differentiation identities, and the
  coordinate expansion `halfLaplaceBeltrami_sobolevCurveSpace_eq_drift_add_diffusion` of the
  generator $\frac{1}{2}\Delta^{d \times n, m}$.
- `eulerMaruyamaStep`, `eulerMaruyamaTrajectory`, and `eulerMaruyamaFiniteTrajectory`: the
  Euler–Maruyama recurrence, its finite $N$-step output $\{v^k\}_{k=0}^N$, and its one-step drift
  and diffusion-covariance consistency for centered isotropic noise.

## Source correspondence

Informal source: `main.tex` (`arXiv:2510.24593v1`):

- Section 3 (`main.tex:320-334`) and Algorithm 1 (`main.tex:335-356`):
  `sobolevInvMetricMatrix`, `sobolevCholeskyDiffusion`,
  `sobolevCholeskyDiffusion_mul_transpose`, `sobolevBrownianDriftCoord`, `sobolevBrownianDrift`,
  `sobolevBrownianDriftCoord_eq_sum_add_log_sqrt_det`,
  `sobolevBrownianDriftCoord_eq_sum_add_log_det`,
  `halfLaplaceBeltrami_sobolevCurveSpace_eq_drift_add_diffusion`, `eulerMaruyamaStep`,
  `eulerMaruyamaTrajectory`, `eulerMaruyamaFiniteTrajectory`, `integral_eulerMaruyamaStep_sub`,
  `integral_inner_eulerMaruyamaStep_sub_drift`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_24593

open Bundle ContinuousLinearMap Manifold MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix Topology

noncomputable section

/-! ### 1. Inverse Metric Matrix and Cholesky Diffusion Factor -/

/-- Inverse coordinate metric matrix $(\mathbf{G}^m(v))^{-1}$ on `CurveAmbient d n` in the
canonical standard orthonormal basis. -/
@[nolint defsWithUnderscore]
def sobolevInvMetricMatrix {d n : ℕ} (m : ℕ) (v : CurveAmbient d n) :
    Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ :=
  (sobolevMetricMatrix m v)⁻¹

theorem sobolevInvMetricMatrix_def {d n : ℕ} (m : ℕ) (v : CurveAmbient d n) :
    sobolevInvMetricMatrix m v = (sobolevMetricMatrix m v)⁻¹ := by rfl

theorem isSymm_sobolevInvMetricMatrix {d n : ℕ} (m : ℕ) (v : CurveAmbient d n) :
    (sobolevInvMetricMatrix m v).IsSymm := by
  rw [Matrix.IsSymm, sobolevInvMetricMatrix_def, Matrix.transpose_nonsing_inv,
    (isSymm_sobolevMetricMatrix m v).eq]

theorem isHermitian_sobolevInvMetricMatrix {d n : ℕ} (m : ℕ) (v : CurveAmbient d n) :
    (sobolevInvMetricMatrix m v).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_sobolevInvMetricMatrix m v

@[simp]
theorem sobolevMetricMatrix_mul_inv {d n : ℕ} (m : ℕ) (v : DiscreteRegularCurves d n) :
    sobolevMetricMatrix m (v : CurveAmbient d n) *
      sobolevInvMetricMatrix m (v : CurveAmbient d n) = 1 :=
  Matrix.mul_nonsing_inv _ (det_sobolevMetricMatrix_pos m v).ne'.isUnit

@[simp]
theorem sobolevInvMetricMatrix_mul_self {d n : ℕ} (m : ℕ) (v : DiscreteRegularCurves d n) :
    sobolevInvMetricMatrix m (v : CurveAmbient d n) *
      sobolevMetricMatrix m (v : CurveAmbient d n) = 1 :=
  Matrix.nonsing_inv_mul _ (det_sobolevMetricMatrix_pos m v).ne'.isUnit

theorem posDef_sobolevInvMetricMatrix {d n : ℕ} (m : ℕ) (v : DiscreteRegularCurves d n) :
    (sobolevInvMetricMatrix m (v : CurveAmbient d n)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_sobolevInvMetricMatrix m (v : CurveAmbient d n)) fun x hx ↦ ?_
  let y : Fin n × Fin d → ℝ := sobolevInvMetricMatrix m (v : CurveAmbient d n) *ᵥ x
  have hGy : sobolevMetricMatrix m (v : CurveAmbient d n) *ᵥ y = x := by
    dsimp only [y]
    rw [Matrix.mulVec_mulVec, sobolevMetricMatrix_mul_inv, Matrix.one_mulVec]
  have hy : y ≠ 0 := by
    intro hy0
    apply hx
    rw [← hGy, hy0, Matrix.mulVec_zero]
  have hpos := (posDef_sobolevMetricMatrix m v).dotProduct_mulVec_pos hy
  rw [star_trivial] at hpos ⊢
  calc x ⬝ᵥ y = (sobolevMetricMatrix m (v : CurveAmbient d n) *ᵥ y) ⬝ᵥ y := by rw [hGy]
    _ = y ⬝ᵥ (sobolevMetricMatrix m (v : CurveAmbient d n) *ᵥ y) := dotProduct_comm _ _
    _ > 0 := hpos

theorem posSemidef_sobolevInvMetricMatrix {d n : ℕ} (m : ℕ) (v : CurveAmbient d n) :
    (sobolevInvMetricMatrix m v).PosSemidef := by
  by_cases hdet : (sobolevMetricMatrix m v).det = 0
  · have hnu : ¬IsUnit (sobolevMetricMatrix m v).det := by simp [hdet]
    rw [sobolevInvMetricMatrix_def, Matrix.nonsing_inv_apply_not_isUnit _ hnu]
    exact Matrix.PosSemidef.zero
  · have hunit : IsUnit (sobolevMetricMatrix m v).det := isUnit_iff_ne_zero.mpr hdet
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_sobolevInvMetricMatrix m v) fun x ↦ ?_
    let y : Fin n × Fin d → ℝ := sobolevInvMetricMatrix m v *ᵥ x
    have hGy : sobolevMetricMatrix m v *ᵥ y = x := by
      dsimp only [y, sobolevInvMetricMatrix]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    have hnn := (posSemidef_sobolevMetricMatrix m v).dotProduct_mulVec_nonneg y
    rw [star_trivial] at hnn ⊢
    calc x ⬝ᵥ y = (sobolevMetricMatrix m v *ᵥ y) ⬝ᵥ y := by rw [hGy]
      _ = y ⬝ᵥ (sobolevMetricMatrix m v *ᵥ y) := dotProduct_comm _ _
      _ ≥ 0 := hnn

theorem det_sobolevInvMetricMatrix_pos {d n : ℕ} (m : ℕ) (v : DiscreteRegularCurves d n) :
    0 < (sobolevInvMetricMatrix m (v : CurveAmbient d n)).det :=
  (posDef_sobolevInvMetricMatrix m v).det_pos

private theorem contDiffAt_matrix_det {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [DecidableEq ι] {k : ℕ∞ω} {A : E → Matrix ι ι ℝ} {x : E}
    (hA : ∀ i j : ι, ContDiffAt ℝ k (fun w ↦ A w i j) x) :
    ContDiffAt ℝ k (fun w ↦ (A w).det) x := by
  have hexp : (fun w ↦ (A w).det) =
      fun w ↦ ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) * ∏ i : ι, A w (σ i) i := by
    ext w
    rw [Matrix.det_apply]
    simp [Units.smul_def]
  have hprod : ∀ (σ : Equiv.Perm ι) (s : Finset ι),
      ContDiffAt ℝ k (fun w ↦ ∏ i ∈ s, A w (σ i) i) x := by
    intro σ s
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using contDiffAt_const
    | insert a s ha ih =>
      have hfn : (fun w ↦ ∏ i ∈ insert a s, A w (σ i) i) =
          fun w ↦ A w (σ a) a * ∏ i ∈ s, A w (σ i) i :=
        funext fun w ↦ Finset.prod_insert ha
      rw [hfn]
      exact (hA (σ a) a).mul ih
  rw [hexp]
  exact ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul (hprod σ Finset.univ)

theorem contDiffAt_sobolevMetricMatrix {d n : ℕ} {k : ℕ∞ω} (m : ℕ) {v : CurveAmbient d n}
    (hv : v ∈ discreteRegularCurvesOpens d n) (p q : Fin n × Fin d) :
    ContDiffAt ℝ k (fun w : CurveAmbient d n ↦ sobolevMetricMatrix m w p q) v := by
  have hv' : ∀ i : Fin n, v i ≠ v (cyclicNext i) := mem_discreteRegularCurvesOpens.mp hv
  have hfn : (fun w : CurveAmbient d n ↦ sobolevMetricMatrix m w p q) =
      fun w ↦ sobolevFormCLM m w
        (curveStdOrthonormalBasis d n p) (curveStdOrthonormalBasis d n q) := by
    ext w
    simp [sobolevMetricMatrix_apply]
  rw [hfn]
  exact ((contDiffAt_sobolevFormCLM (k := k) m hv').clm_apply contDiffAt_const).clm_apply
    contDiffAt_const

theorem contDiffAt_det_sobolevMetricMatrix {d n : ℕ} {k : ℕ∞ω} (m : ℕ) {v : CurveAmbient d n}
    (hv : v ∈ discreteRegularCurvesOpens d n) :
    ContDiffAt ℝ k (fun w : CurveAmbient d n ↦ (sobolevMetricMatrix m w).det) v :=
  contDiffAt_matrix_det fun p q ↦ contDiffAt_sobolevMetricMatrix m hv p q

theorem contDiffAt_sobolevInvMetricMatrix {d n : ℕ} {k : ℕ∞ω} (m : ℕ) {v : CurveAmbient d n}
    (hv : v ∈ discreteRegularCurvesOpens d n) (p q : Fin n × Fin d) :
    ContDiffAt ℝ k (fun w : CurveAmbient d n ↦ sobolevInvMetricMatrix m w p q) v := by
  have hv' : ∀ i : Fin n, v i ≠ v (cyclicNext i) := mem_discreteRegularCurvesOpens.mp hv
  have hexp : (fun w : CurveAmbient d n ↦ sobolevInvMetricMatrix m w p q) =
      fun w ↦ ((sobolevMetricMatrix m w).det)⁻¹ *
        ((sobolevMetricMatrix m w).updateRow q (Pi.single p (1 : ℝ))).det := by
    ext w
    rw [sobolevInvMetricMatrix_def, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
      Ring.inverse_eq_inv, Matrix.adjugate_apply]
  rw [hexp]
  have hdet_pos : 0 < (sobolevMetricMatrix m v).det := by
    simpa only [DiscreteRegularCurves.coe_mk] using
      det_sobolevMetricMatrix_pos m (DiscreteRegularCurves.mk v hv')
  refine ((contDiffAt_det_sobolevMetricMatrix (k := k) m hv).inv hdet_pos.ne').mul ?_
  refine contDiffAt_matrix_det fun r s ↦ ?_
  by_cases hrq : r = q
  · subst hrq
    simp only [Matrix.updateRow_self]
    exact contDiffAt_const
  · simp only [Matrix.updateRow_ne hrq]
    exact contDiffAt_sobolevMetricMatrix m hv r s

/-- Cholesky diffusion matrix $\sigma(v)$ obtained from the inverse metric $(\mathbf{G}^m(v))^{-1}$
via `Matrix.PosSemidef.choleskyLower` conjugated by `finProdFinEquiv` and `Fin.revPerm`. -/
@[nolint defsWithUnderscore]
def sobolevCholeskyDiffusion {d n : ℕ} (m : ℕ) (v : CurveAmbient d n) :
    Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ :=
  (Matrix.PosSemidef.choleskyLower
      ((posSemidef_sobolevInvMetricMatrix m v).submatrix
        ⇑(finProdFinEquiv.trans Fin.revPerm).symm))ᵀ.submatrix
    ⇑(finProdFinEquiv.trans Fin.revPerm) ⇑(finProdFinEquiv.trans Fin.revPerm)

theorem sobolevCholeskyDiffusion_def {d n : ℕ} (m : ℕ) (v : CurveAmbient d n) :
    sobolevCholeskyDiffusion m v =
      (Matrix.PosSemidef.choleskyLower
          ((posSemidef_sobolevInvMetricMatrix m v).submatrix
            ⇑(finProdFinEquiv.trans Fin.revPerm).symm))ᵀ.submatrix
        ⇑(finProdFinEquiv.trans Fin.revPerm) ⇑(finProdFinEquiv.trans Fin.revPerm) := by rfl

theorem sobolevCholeskyDiffusion_mul_transpose_ambient {d n : ℕ} (m : ℕ)
    (v : CurveAmbient d n) :
    sobolevCholeskyDiffusion m v * (sobolevCholeskyDiffusion m v)ᵀ =
      sobolevInvMetricMatrix m v := by
  let ψ : Fin n × Fin d ≃ Fin (n * d) := finProdFinEquiv.trans Fin.revPerm
  let hM' : ((sobolevInvMetricMatrix m v).submatrix ⇑ψ.symm ⇑ψ.symm).PosSemidef :=
    (posSemidef_sobolevInvMetricMatrix m v).submatrix ⇑ψ.symm
  let L := Matrix.PosSemidef.choleskyLower hM'
  change (Lᵀ.submatrix ⇑ψ ⇑ψ) * (Lᵀ.submatrix ⇑ψ ⇑ψ)ᵀ = sobolevInvMetricMatrix m v
  have htr : (Lᵀ.submatrix ⇑ψ ⇑ψ)ᵀ = L.submatrix ⇑ψ ⇑ψ := by ext p q; rfl
  rw [htr, Matrix.submatrix_mul_equiv Lᵀ L ⇑ψ ψ ⇑ψ,
    Matrix.PosSemidef.transpose_choleskyLower_mul_self hM']
  ext p q
  simp [Matrix.submatrix_apply]

@[simp]
theorem sobolevCholeskyDiffusion_mul_transpose {d n : ℕ} (m : ℕ)
    (v : DiscreteRegularCurves d n) :
    sobolevCholeskyDiffusion m (v : CurveAmbient d n) *
        (sobolevCholeskyDiffusion m (v : CurveAmbient d n))ᵀ =
      sobolevInvMetricMatrix m (v : CurveAmbient d n) :=
  sobolevCholeskyDiffusion_mul_transpose_ambient m (v : CurveAmbient d n)

theorem sobolevCholeskyDiffusion_eq_zero_of_lt {d n : ℕ} (m : ℕ) (v : CurveAmbient d n)
    {p q : Fin n × Fin d} (hpq : finProdFinEquiv p < finProdFinEquiv q) :
    sobolevCholeskyDiffusion m v p q = 0 := by
  let ψ : Fin n × Fin d ≃ Fin (n * d) := finProdFinEquiv.trans Fin.revPerm
  let hM' : ((sobolevInvMetricMatrix m v).submatrix ⇑ψ.symm ⇑ψ.symm).PosSemidef :=
    (posSemidef_sobolevInvMetricMatrix m v).submatrix ⇑ψ.symm
  exact Matrix.PosSemidef.isLowerTriangular_choleskyLower hM' (Fin.rev_lt_rev.mpr hpq)

theorem isLowerTriangular_sobolevCholeskyDiffusion_submatrix {d n : ℕ} (m : ℕ)
    (v : CurveAmbient d n) :
    ((sobolevCholeskyDiffusion m v).submatrix
      finProdFinEquiv.symm finProdFinEquiv.symm).IsLowerTriangular := by
  intro i j hij
  simp only [Matrix.submatrix_apply]
  apply sobolevCholeskyDiffusion_eq_zero_of_lt
  rwa [finProdFinEquiv.apply_symm_apply, finProdFinEquiv.apply_symm_apply]

theorem sobolevCholeskyDiffusion_diag_nonneg {d n : ℕ} (m : ℕ) (v : CurveAmbient d n)
    (p : Fin n × Fin d) :
    0 ≤ sobolevCholeskyDiffusion m v p p := by
  let ψ : Fin n × Fin d ≃ Fin (n * d) := finProdFinEquiv.trans Fin.revPerm
  let hM' : ((sobolevInvMetricMatrix m v).submatrix ⇑ψ.symm ⇑ψ.symm).PosSemidef :=
    (posSemidef_sobolevInvMetricMatrix m v).submatrix ⇑ψ.symm
  exact Matrix.PosSemidef.choleskyLower_diag_nonneg hM' (ψ p)

theorem sobolevCholeskyDiffusion_diag_pos {d n : ℕ} (m : ℕ) (v : DiscreteRegularCurves d n)
    (p : Fin n × Fin d) :
    0 < sobolevCholeskyDiffusion m (v : CurveAmbient d n) p p := by
  let ψ : Fin n × Fin d ≃ Fin (n * d) := finProdFinEquiv.trans Fin.revPerm
  let hM' : ((sobolevInvMetricMatrix m (v : CurveAmbient d n)).submatrix
      ⇑ψ.symm ⇑ψ.symm).PosSemidef :=
    (posSemidef_sobolevInvMetricMatrix m (v : CurveAmbient d n)).submatrix ⇑ψ.symm
  let L := Matrix.PosSemidef.choleskyLower hM'
  have hdet_eq : ((sobolevInvMetricMatrix m (v : CurveAmbient d n)).submatrix
      ψ.symm ψ.symm).det = (sobolevInvMetricMatrix m (v : CurveAmbient d n)).det :=
    Matrix.det_submatrix_equiv_self ψ.symm _
  have hsq : (∏ k : Fin (n * d), L k k) ^ 2 =
      (sobolevInvMetricMatrix m (v : CurveAmbient d n)).det := by
    rw [← hdet_eq, Matrix.PosSemidef.det_eq_prod_choleskyLower_diag_sq hM']
  have hprod_ne : (∏ k : Fin (n * d), L k k) ≠ 0 := by
    intro h0
    have hdet_pos := det_sobolevInvMetricMatrix_pos m v
    rw [← hsq, h0, zero_pow (by decide)] at hdet_pos
    exact lt_irrefl 0 hdet_pos
  have hentry_ne : L (ψ p) (ψ p) ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp hprod_ne) (ψ p) (Finset.mem_univ _)
  exact lt_of_le_of_ne (sobolevCholeskyDiffusion_diag_nonneg m (v : CurveAmbient d n) p)
    hentry_ne.symm

/-- Ambient diffusion map $\xi \mapsto \sigma(v)\,\xi$ on `CurveAmbient d n` induced by
`sobolevCholeskyDiffusion m v` in the canonical standard orthonormal basis. -/
@[nolint defsWithUnderscore]
def sobolevDiffusionMap {d n : ℕ} (m : ℕ) (v : CurveAmbient d n) (ξ : CurveAmbient d n) :
    CurveAmbient d n :=
  ∑ p : Fin n × Fin d,
    (sobolevCholeskyDiffusion m v *ᵥ (curveStdOrthonormalBasis d n).repr ξ) p •
      curveStdOrthonormalBasis d n p

theorem sobolevDiffusionMap_def {d n : ℕ} (m : ℕ) (v : CurveAmbient d n) :
    sobolevDiffusionMap m v = fun ξ ↦
      ∑ p : Fin n × Fin d,
        (sobolevCholeskyDiffusion m v *ᵥ (curveStdOrthonormalBasis d n).repr ξ) p •
          curveStdOrthonormalBasis d n p := by rfl

@[simp]
theorem sobolevDiffusionMap_apply_coord {d n : ℕ} (m : ℕ) (v ξ : CurveAmbient d n)
    (i : Fin n) (j : Fin d) :
    sobolevDiffusionMap m v ξ i j =
      (sobolevCholeskyDiffusion m v *ᵥ (curveStdOrthonormalBasis d n).repr ξ) (i, j) := by
  simp only [sobolevDiffusionMap, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul, curveStdOrthonormalBasis_apply]
  rw [Finset.sum_eq_single (i, j)]
  · simp
  · intro q _ hq
    have hne : ¬(i = q.1 ∧ j = q.2) := fun ⟨h1, h2⟩ ↦ hq (Prod.ext h1.symm h2.symm)
    simp [hne]
  · intro hij
    exact absurd (Finset.mem_univ (i, j)) hij

theorem repr_sobolevDiffusionMap_apply {d n : ℕ} (m : ℕ) (v ξ : CurveAmbient d n)
    (p : Fin n × Fin d) :
    (curveStdOrthonormalBasis d n).repr (sobolevDiffusionMap m v ξ) p =
      (sobolevCholeskyDiffusion m v *ᵥ (curveStdOrthonormalBasis d n).repr ξ) p := by
  rw [curveStdOrthonormalBasis_repr_apply, sobolevDiffusionMap_apply_coord]

/-- Continuous linear map bundling `sobolevDiffusionMap m v` on `CurveAmbient d n`. -/
@[nolint defsWithUnderscore]
def sobolevDiffusionCLM {d n : ℕ} (m : ℕ) (v : CurveAmbient d n) :
    CurveAmbient d n →L[ℝ] CurveAmbient d n :=
  LinearMap.toContinuousLinearMap
    { toFun := sobolevDiffusionMap m v
      map_add' := fun x y ↦ by
        ext i j
        simp only [PiLp.add_apply, sobolevDiffusionMap_apply_coord, map_add,
          WithLp.ofLp_add, Matrix.mulVec_add, Pi.add_apply]
      map_smul' := fun c x ↦ by
        ext i j
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
          sobolevDiffusionMap_apply_coord, map_smul, WithLp.ofLp_smul, Matrix.mulVec_smul,
          Pi.smul_apply] }

theorem sobolevDiffusionCLM_def {d n : ℕ} (m : ℕ) (v : CurveAmbient d n) :
    ⇑(sobolevDiffusionCLM m v) = sobolevDiffusionMap m v := by rfl

@[simp]
theorem sobolevDiffusionCLM_apply {d n : ℕ} (m : ℕ) (v ξ : CurveAmbient d n) :
    sobolevDiffusionCLM m v ξ = sobolevDiffusionMap m v ξ := by rfl

theorem repr_adjoint_sobolevDiffusionCLM_apply {d n : ℕ} (m : ℕ) (v u : CurveAmbient d n)
    (q : Fin n × Fin d) :
    (curveStdOrthonormalBasis d n).repr ((sobolevDiffusionCLM m v).adjoint u) q =
      ((sobolevCholeskyDiffusion m v)ᵀ *ᵥ (curveStdOrthonormalBasis d n).repr u) q := by
  let b := curveStdOrthonormalBasis d n
  have hadj : ⟪(sobolevDiffusionCLM m v).adjoint u, b q⟫_ℝ =
      ⟪u, sobolevDiffusionMap m v (b q)⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_inner_left, sobolevDiffusionCLM_apply]
  have hlhs : ⟪(sobolevDiffusionCLM m v).adjoint u, b q⟫_ℝ =
      b.repr ((sobolevDiffusionCLM m v).adjoint u) q := by
    rw [real_inner_comm]
    exact (b.repr_apply_apply _ q).symm
  have hrhs : ⟪u, sobolevDiffusionMap m v (b q)⟫_ℝ =
      ((sobolevCholeskyDiffusion m v)ᵀ *ᵥ b.repr u) q := by
    rw [← b.repr.inner_map_map, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hbp : (b.repr (sobolevDiffusionMap m v (b q))).ofLp p =
        sobolevCholeskyDiffusion m v p q := by
      rw [repr_sobolevDiffusionMap_apply]
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single q]
      · have h1 : (b.repr (b q)).ofLp q = 1 := by
          simp [b]
        rw [h1, mul_one]
      · intro r _ hrq
        have h0 : (b.repr (b q)).ofLp r = 0 := by
          have hne : ¬(r.1 = q.1 ∧ r.2 = q.2) := fun ⟨h1, h2⟩ ↦ hrq (Prod.ext h1 h2)
          rw [curveStdOrthonormalBasis_repr_apply, curveStdOrthonormalBasis_apply,
            ite_eq_right_iff.mpr fun h ↦ absurd h hne]
        rw [h0, mul_zero]
      · intro hq
        exact absurd (Finset.mem_univ q) hq
    rw [hbp]
  exact hlhs.symm.trans (hadj.trans hrhs)

theorem inner_adjoint_sobolevDiffusionCLM {d n : ℕ} (m : ℕ) (v u w : CurveAmbient d n) :
    ⟪(sobolevDiffusionCLM m v).adjoint u, (sobolevDiffusionCLM m v).adjoint w⟫_ℝ =
      (curveStdOrthonormalBasis d n).repr u ⬝ᵥ
        (sobolevInvMetricMatrix m v *ᵥ (curveStdOrthonormalBasis d n).repr w) := by
  let b := curveStdOrthonormalBasis d n
  let σ := sobolevCholeskyDiffusion m v
  have hsum : ⟪(sobolevDiffusionCLM m v).adjoint u, (sobolevDiffusionCLM m v).adjoint w⟫_ℝ =
      (σᵀ *ᵥ b.repr w) ⬝ᵥ (σᵀ *ᵥ b.repr u) := by
    rw [← b.repr.inner_map_map, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, dotProduct]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hu : (b.repr ((sobolevDiffusionCLM m v).adjoint u)).ofLp q = (σᵀ *ᵥ b.repr u) q :=
      repr_adjoint_sobolevDiffusionCLM_apply m v u q
    have hw : (b.repr ((sobolevDiffusionCLM m v).adjoint w)).ofLp q = (σᵀ *ᵥ b.repr w) q :=
      repr_adjoint_sobolevDiffusionCLM_apply m v w q
    rw [hu, hw]
  rw [hsum, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
    sobolevCholeskyDiffusion_mul_transpose_ambient, dotProduct_comm]

theorem inner_sobolevDiffusionMap_adjoint {d n : ℕ} (m : ℕ) (v u w : CurveAmbient d n) :
    ⟪u, sobolevDiffusionMap m v ((sobolevDiffusionCLM m v).adjoint w)⟫_ℝ =
      (curveStdOrthonormalBasis d n).repr u ⬝ᵥ
        (sobolevInvMetricMatrix m v *ᵥ (curveStdOrthonormalBasis d n).repr w) := by
  rw [← sobolevDiffusionCLM_apply, ← ContinuousLinearMap.adjoint_inner_left]
  exact inner_adjoint_sobolevDiffusionCLM m v u w

/-! ### 2. Coordinate Riemannian Brownian Drift and Generator Identity -/

/-- Directional partial derivative $\frac{\partial \varphi}{\partial x^p}(v)$ along the $p$-th
standard orthonormal basis vector of `CurveAmbient d n`. -/
@[nolint defsWithUnderscore]
def coordPartial {d n : ℕ} (p : Fin n × Fin d) (φ : CurveAmbient d n → ℝ)
    (v : CurveAmbient d n) : ℝ :=
  fderiv ℝ φ v (curveStdOrthonormalBasis d n p)

theorem coordPartial_def {d n : ℕ} (p : Fin n × Fin d) (φ : CurveAmbient d n → ℝ) :
    coordPartial p φ = fun v ↦ fderiv ℝ φ v (curveStdOrthonormalBasis d n p) := by rfl

@[simp]
theorem coordPartial_apply {d n : ℕ} (p : Fin n × Fin d) (φ : CurveAmbient d n → ℝ)
    (v : CurveAmbient d n) :
    coordPartial p φ v = fderiv ℝ φ v (curveStdOrthonormalBasis d n p) := by rfl

/-- Coordinate Riemannian Brownian drift component
$b^q(v) = \frac{1}{2\sqrt{\det \mathbf{G}^m(v)}} \sum_p \partial_p (\sqrt{\det \mathbf{G}^m}
((\mathbf{G}^m)^{-1})^{pq})(v)$. -/
@[nolint defsWithUnderscore]
def sobolevBrownianDriftCoord {d n : ℕ} (m : ℕ) (v : CurveAmbient d n)
    (q : Fin n × Fin d) : ℝ :=
  (1 / (2 * Real.sqrt (sobolevMetricMatrix m v).det)) *
    ∑ p : Fin n × Fin d,
      coordPartial p
        (fun z ↦ Real.sqrt (sobolevMetricMatrix m z).det * sobolevInvMetricMatrix m z p q) v

theorem sobolevBrownianDriftCoord_def {d n : ℕ} (m : ℕ) (v : CurveAmbient d n)
    (q : Fin n × Fin d) :
    sobolevBrownianDriftCoord m v q =
      (1 / (2 * Real.sqrt (sobolevMetricMatrix m v).det)) *
        ∑ p : Fin n × Fin d,
          coordPartial p
            (fun z ↦ Real.sqrt (sobolevMetricMatrix m z).det * sobolevInvMetricMatrix m z p q)
            v := by rfl

/-- Ambient Riemannian Brownian drift vector $b(v) \in \mathbb{R}^{d \times n}$. -/
@[nolint defsWithUnderscore]
def sobolevBrownianDrift {d n : ℕ} (m : ℕ) (v : CurveAmbient d n) : CurveAmbient d n :=
  ∑ q : Fin n × Fin d, sobolevBrownianDriftCoord m v q • curveStdOrthonormalBasis d n q

theorem sobolevBrownianDrift_def {d n : ℕ} (m : ℕ) (v : CurveAmbient d n) :
    sobolevBrownianDrift m v =
      ∑ q : Fin n × Fin d, sobolevBrownianDriftCoord m v q • curveStdOrthonormalBasis d n q := by
  rfl

@[simp]
theorem sobolevBrownianDrift_apply_coord {d n : ℕ} (m : ℕ) (v : CurveAmbient d n)
    (i : Fin n) (j : Fin d) :
    sobolevBrownianDrift m v i j = sobolevBrownianDriftCoord m v (i, j) := by
  simp only [sobolevBrownianDrift, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul, curveStdOrthonormalBasis_apply]
  rw [Finset.sum_eq_single (i, j)]
  · simp
  · intro q _ hq
    have hne : ¬(i = q.1 ∧ j = q.2) := fun ⟨h1, h2⟩ ↦ hq (Prod.ext h1.symm h2.symm)
    simp [hne]
  · intro hij
    exact absurd (Finset.mem_univ (i, j)) hij

theorem repr_sobolevBrownianDrift_apply {d n : ℕ} (m : ℕ) (v : CurveAmbient d n)
    (q : Fin n × Fin d) :
    (curveStdOrthonormalBasis d n).repr (sobolevBrownianDrift m v) q =
      sobolevBrownianDriftCoord m v q := by
  rw [curveStdOrthonormalBasis_repr_apply, sobolevBrownianDrift_apply_coord]

/-- Logarithmic-derivative decomposition of the Riemannian Brownian drift:
$b^q = \frac{1}{2}\sum_p \partial_p (g^m)^{pq} + \frac{1}{2}\sum_p (g^m)^{pq} \partial_p \log
\sqrt{\det \mathbf{G}^m}$. -/
theorem sobolevBrownianDriftCoord_eq_sum_add_log_sqrt_det {d n : ℕ} (m : ℕ)
    (v : DiscreteRegularCurves d n) (q : Fin n × Fin d) :
    sobolevBrownianDriftCoord m (v : CurveAmbient d n) q =
      (1 / 2 : ℝ) * (∑ p : Fin n × Fin d,
          coordPartial p (fun z ↦ sobolevInvMetricMatrix m z p q) (v : CurveAmbient d n)) +
        (1 / 2 : ℝ) * ∑ p : Fin n × Fin d,
          sobolevInvMetricMatrix m (v : CurveAmbient d n) p q *
            coordPartial p (fun z ↦ Real.log (Real.sqrt (sobolevMetricMatrix m z).det))
              (v : CurveAmbient d n) := by
  let x : CurveAmbient d n := (v : CurveAmbient d n)
  have hx : x ∈ discreteRegularCurvesOpens d n :=
    mem_discreteRegularCurvesOpens.mpr v.vertex_ne_next
  have hdet_pos : 0 < (sobolevMetricMatrix m x).det := det_sobolevMetricMatrix_pos m v
  have hρ_pos : 0 < Real.sqrt (sobolevMetricMatrix m x).det := Real.sqrt_pos.mpr hdet_pos
  have hdet_diff : DifferentiableAt ℝ (fun z : CurveAmbient d n ↦ (sobolevMetricMatrix m z).det)
      x := (contDiffAt_det_sobolevMetricMatrix (k := 1) m hx).differentiableAt one_ne_zero
  have hρ_diff : DifferentiableAt ℝ
      (fun z : CurveAmbient d n ↦ Real.sqrt (sobolevMetricMatrix m z).det) x :=
    (hdet_diff.hasFDerivAt.sqrt hdet_pos.ne').differentiableAt
  have hterm : ∀ p : Fin n × Fin d,
      coordPartial p
          (fun z ↦ Real.sqrt (sobolevMetricMatrix m z).det * sobolevInvMetricMatrix m z p q) x =
        Real.sqrt (sobolevMetricMatrix m x).det *
          (coordPartial p (fun z ↦ sobolevInvMetricMatrix m z p q) x +
            sobolevInvMetricMatrix m x p q *
              coordPartial p (fun z ↦ Real.log (Real.sqrt (sobolevMetricMatrix m z).det)) x) := by
    intro p
    have hg_diff : DifferentiableAt ℝ (fun z ↦ sobolevInvMetricMatrix m z p q) x :=
      (contDiffAt_sobolevInvMetricMatrix (k := 1) m hx p q).differentiableAt one_ne_zero
    simp only [coordPartial_apply]
    rw [fderiv_fun_mul hρ_diff hg_diff, fderiv.log hρ_diff hρ_pos.ne']
    simp only [add_apply, smul_apply, smul_eq_mul]
    have hρ_ne : Real.sqrt (sobolevMetricMatrix m x).det ≠ 0 := hρ_pos.ne'
    field_simp [hρ_ne]
  rw [sobolevBrownianDriftCoord_def]
  change (1 / (2 * Real.sqrt (sobolevMetricMatrix m x).det)) *
      ∑ p : Fin n × Fin d, coordPartial p
        (fun z ↦ Real.sqrt (sobolevMetricMatrix m z).det * sobolevInvMetricMatrix m z p q) x = _
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hρ_ne : Real.sqrt (sobolevMetricMatrix m x).det ≠ 0 := hρ_pos.ne'
  field_simp [hρ_ne]
  rfl

/-- Automatic-differentiation form of the Riemannian Brownian drift in terms of $\log \det
\mathbf{G}^m$. -/
theorem sobolevBrownianDriftCoord_eq_sum_add_log_det {d n : ℕ} (m : ℕ)
    (v : DiscreteRegularCurves d n) (q : Fin n × Fin d) :
    sobolevBrownianDriftCoord m (v : CurveAmbient d n) q =
      (1 / 2 : ℝ) * (∑ p : Fin n × Fin d,
          coordPartial p (fun z ↦ sobolevInvMetricMatrix m z p q) (v : CurveAmbient d n)) +
        (1 / 4 : ℝ) * ∑ p : Fin n × Fin d,
          sobolevInvMetricMatrix m (v : CurveAmbient d n) p q *
            coordPartial p (fun z ↦ Real.log (sobolevMetricMatrix m z).det)
              (v : CurveAmbient d n) := by
  let x : CurveAmbient d n := (v : CurveAmbient d n)
  have hx : x ∈ discreteRegularCurvesOpens d n :=
    mem_discreteRegularCurvesOpens.mpr v.vertex_ne_next
  have hdet_pos : 0 < (sobolevMetricMatrix m x).det := det_sobolevMetricMatrix_pos m v
  have hρ_pos : 0 < Real.sqrt (sobolevMetricMatrix m x).det := Real.sqrt_pos.mpr hdet_pos
  have hdet_diff : DifferentiableAt ℝ (fun z : CurveAmbient d n ↦ (sobolevMetricMatrix m z).det)
      x := (contDiffAt_det_sobolevMetricMatrix (k := 1) m hx).differentiableAt one_ne_zero
  have hρ_diff : DifferentiableAt ℝ
      (fun z : CurveAmbient d n ↦ Real.sqrt (sobolevMetricMatrix m z).det) x :=
    (hdet_diff.hasFDerivAt.sqrt hdet_pos.ne').differentiableAt
  rw [sobolevBrownianDriftCoord_eq_sum_add_log_sqrt_det]
  have hlog : ∀ p : Fin n × Fin d,
      coordPartial p (fun z ↦ Real.log (Real.sqrt (sobolevMetricMatrix m z).det)) x =
        (1 / 2 : ℝ) * coordPartial p (fun z ↦ Real.log (sobolevMetricMatrix m z).det) x := by
    intro p
    simp only [coordPartial_apply]
    rw [fderiv.log hρ_diff hρ_pos.ne', fderiv_sqrt hdet_diff hdet_pos.ne',
      fderiv.log hdet_diff hdet_pos.ne']
    simp only [smul_apply, smul_eq_mul]
    have hsq : Real.sqrt (sobolevMetricMatrix m x).det ^ 2 = (sobolevMetricMatrix m x).det :=
      Real.sq_sqrt hdet_pos.le
    have hdet_ne : (sobolevMetricMatrix m x).det ≠ 0 := hdet_pos.ne'
    have hρ_ne : Real.sqrt (sobolevMetricMatrix m x).det ≠ 0 := hρ_pos.ne'
    field_simp [hdet_ne, hρ_ne]
    rw [hsq]
    ring
  change (1 / 2 : ℝ) * (∑ p : Fin n × Fin d,
        coordPartial p (fun z ↦ sobolevInvMetricMatrix m z p q) x) +
      (1 / 2 : ℝ) * ∑ p : Fin n × Fin d, sobolevInvMetricMatrix m x p q *
        coordPartial p (fun z ↦ Real.log (Real.sqrt (sobolevMetricMatrix m z).det)) x = _
  simp_rw [hlog, ← mul_assoc, mul_comm _ (1 / 2 : ℝ), mul_assoc, ← Finset.mul_sum]
  ring

private theorem extChartAt_sobolevCurveSpace_source {d n m : ℕ}
    (α : SobolevCurveSpace d n m) :
    (chartAt (CurveAmbient d n) α).source = Set.univ := by
  ext z
  exact (TauCeti.WithMetric.mem_chartAt_source_iff α z).trans (by simp)

private theorem extChartAt_sobolevCurveSpace_apply {d n m : ℕ}
    (α z : SobolevCurveSpace d n m) :
    extChartAt 𝓘(ℝ, CurveAmbient d n) α z = (z.ofWithMetric : CurveAmbient d n) :=
  (TauCeti.WithMetric.extChartAt_apply α z).trans
    (DiscreteRegularCurves.chartAt_apply α.ofWithMetric z.ofWithMetric)

private theorem extChartAt_sobolevCurveSpace_symm_coe {d n m : ℕ}
    (α : SobolevCurveSpace d n m) {w : CurveAmbient d n}
    (hw : w ∈ (extChartAt 𝓘(ℝ, CurveAmbient d n) α).target) :
    (((extChartAt 𝓘(ℝ, CurveAmbient d n) α).symm w).ofWithMetric : CurveAmbient d n) = w := by
  rw [← extChartAt_sobolevCurveSpace_apply α]
  exact (extChartAt 𝓘(ℝ, CurveAmbient d n) α).right_inv hw

private theorem tangentSpaceCastModel_symmL_sobolevCurveSpace {d n m : ℕ}
    (α z : SobolevCurveSpace d n m) (u : CurveAmbient d n) :
    tangentSpaceCastModel 𝓘(ℝ, CurveAmbient d n) z
        ((trivializationAt (CurveAmbient d n)
          (TangentSpace 𝓘(ℝ, CurveAmbient d n)) α).symmL ℝ z u) = u := by
  have hz_ext : z ∈ (extChartAt 𝓘(ℝ, CurveAmbient d n) α).source := by
    rw [extChartAt_source, extChartAt_sobolevCurveSpace_source]; trivial
  let w₀ : CurveAmbient d n := extChartAt 𝓘(ℝ, CurveAmbient d n) α z
  have hw₀ : w₀ ∈ (extChartAt 𝓘(ℝ, CurveAmbient d n) α).target :=
    (extChartAt 𝓘(ℝ, CurveAmbient d n) α).map_source hz_ext
  let f : CurveAmbient d n → SobolevCurveSpace d n m :=
    (extChartAt 𝓘(ℝ, CurveAmbient d n) α).symm
  have hfz : f w₀ = z := (extChartAt 𝓘(ℝ, CurveAmbient d n) α).left_inv hz_ext
  have hfw_src : f w₀ ∈ (chartAt (CurveAmbient d n) α).source := by
    rw [extChartAt_sobolevCurveSpace_source]; trivial
  have hmdiff : MDifferentiableAt 𝓘(ℝ, CurveAmbient d n) 𝓘(ℝ, CurveAmbient d n) f w₀ := by
    have hcd := contMDiffWithinAt_extChartAt_symm_range
      (I := 𝓘(ℝ, CurveAmbient d n)) (n := ∞) α hw₀
    rw [modelWithCornersSelf_coe, range_id, contMDiffWithinAt_univ] at hcd
    exact hcd.mdifferentiableAt (by simp)
  have hsymm : (trivializationAt (CurveAmbient d n)
      (TangentSpace 𝓘(ℝ, CurveAmbient d n)) α).symmL ℝ (f w₀) u =
        mfderiv 𝓘(ℝ, CurveAmbient d n) 𝓘(ℝ, CurveAmbient d n) f w₀ u := by
    rw [TangentBundle.symmL_trivializationAt hfw_src,
      ModelWithCorners.range_eq_univ 𝓘(ℝ, CurveAmbient d n), mfderivWithin_univ, hfz]
    rfl
  have hcast := hmdiff.tangentSpaceCastModel_mfderiv_apply u
  have hw : writtenInExtChartAt 𝓘(ℝ, CurveAmbient d n) 𝓘(ℝ, CurveAmbient d n) w₀ f =ᶠ[𝓝 w₀]
      (id : CurveAmbient d n → CurveAmbient d n) :=
    Filter.eventuallyEq_of_mem ((isOpen_extChartAt_target α).mem_nhds hw₀) fun w hw' ↦ by
      simp only [writtenInExtChartAt, Function.comp_apply, id_eq]
      exact (extChartAt_sobolevCurveSpace_apply (f w₀) (f w)).trans
        (extChartAt_sobolevCurveSpace_symm_coe α hw')
  have hw₀_ext : extChartAt 𝓘(ℝ, CurveAmbient d n) w₀ w₀ = w₀ := by simp
  rw [hw₀_ext, hw.fderiv_eq, fderiv_id, id_apply] at hcast
  rw [← hfz, hsymm]
  exact hcast

private theorem mvfderiv_comp_coe_ofWithMetric {d n m : ℕ}
    {H : CurveAmbient d n → ℝ} (z : SobolevCurveSpace d n m)
    (hH : DifferentiableAt ℝ H (z.ofWithMetric : CurveAmbient d n))
    (τ : TangentSpace 𝓘(ℝ, CurveAmbient d n) z) :
    mvfderiv 𝓘(ℝ, CurveAmbient d n)
        (fun p : SobolevCurveSpace d n m ↦ H (p.ofWithMetric : CurveAmbient d n)) z τ =
      fderiv ℝ H (z.ofWithMetric : CurveAmbient d n)
        (tangentSpaceCastModel 𝓘(ℝ, CurveAmbient d n) z τ) := by
  let emb : SobolevCurveSpace d n m → CurveAmbient d n :=
    fun p ↦ (p.ofWithMetric : CurveAmbient d n)
  have hemb : MDifferentiableAt 𝓘(ℝ, CurveAmbient d n) 𝓘(ℝ, CurveAmbient d n) emb z :=
    ((DiscreteRegularCurves.contMDiff_coe (k := ∞)).comp
      TauCeti.WithMetric.contMDiff_ofWithMetric).mdifferentiableAt (by simp)
  have hcomp := TauCeti.mvfderiv_comp_apply_of_differentiableAt (φ := H) (g := emb) hH hemb τ
  rw [Function.comp_def] at hcomp
  rw [hcomp]
  congr 1
  have h1 := hemb.tangentSpaceCastModel_mfderiv_apply τ
  have hw : writtenInExtChartAt 𝓘(ℝ, CurveAmbient d n) 𝓘(ℝ, CurveAmbient d n) z emb =ᶠ[
      𝓝 (extChartAt 𝓘(ℝ, CurveAmbient d n) z z)] id := by
    have hz_ext : z ∈ (extChartAt 𝓘(ℝ, CurveAmbient d n) z).source := by
      rw [extChartAt_source, extChartAt_sobolevCurveSpace_source]; trivial
    filter_upwards [(isOpen_extChartAt_target z).mem_nhds
      ((extChartAt 𝓘(ℝ, CurveAmbient d n) z).map_source hz_ext)] with w hw'
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, id_eq, emb]
    exact extChartAt_sobolevCurveSpace_symm_coe z hw'
  rw [mvfderiv_apply_eq_mfderiv_apply]
  rw [hw.fderiv_eq, fderiv_id, id_apply] at h1
  exact h1

/-- Coordinate expansion of the Riemannian Brownian generator $\frac{1}{2}\Delta^{d \times n, m}$
on `SobolevCurveSpace d n m` into first-order drift $b^q \partial_q F$ plus second-order diffusion
$\frac{1}{2} ((\mathbf{G}^m)^{-1})^{pq} \partial_p \partial_q F$. -/
theorem halfLaplaceBeltrami_sobolevCurveSpace_eq_drift_add_diffusion {d n : ℕ} (m : ℕ)
    {F : CurveAmbient d n → ℝ} (hF : ContDiff ℝ 2 F) (v : DiscreteRegularCurves d n) :
    ProbabilityTheory.halfLaplaceBeltrami 𝓘(ℝ, CurveAmbient d n)
        (fun x : SobolevCurveSpace d n m ↦ F (x.ofWithMetric : CurveAmbient d n))
        (TauCeti.WithMetric.toWithMetric (sobolevMetric d n m) v) =
      (∑ q : Fin n × Fin d,
          sobolevBrownianDriftCoord m (v : CurveAmbient d n) q *
            coordPartial q F (v : CurveAmbient d n)) +
        (1 / 2 : ℝ) * ∑ p : Fin n × Fin d, ∑ q : Fin n × Fin d,
          sobolevInvMetricMatrix m (v : CurveAmbient d n) p q *
            coordPartial p (coordPartial q F) (v : CurveAmbient d n) := by
  let y : SobolevCurveSpace d n m := TauCeti.WithMetric.toWithMetric (sobolevMetric d n m) v
  let x : CurveAmbient d n := (v : CurveAmbient d n)
  let b₀ : Module.Basis (Fin (Module.finrank ℝ (CurveAmbient d n))) ℝ (CurveAmbient d n) :=
    Module.finBasis ℝ (CurveAmbient d n)
  let b₁ := curveStdOrthonormalBasis d n
  let edim : Fin n × Fin d ≃ Fin (Module.finrank ℝ (CurveAmbient d n)) :=
    finProdFinEquiv.trans (finCongr (finrank_curveAmbient d n).symm)
  let b₁' : Module.Basis (Fin (Module.finrank ℝ (CurveAmbient d n))) ℝ (CurveAmbient d n) :=
    b₁.toBasis.reindex edim
  let f : SobolevCurveSpace d n m → ℝ := fun z ↦ F (z.ofWithMetric : CurveAmbient d n)
  have hf : ContMDiff 𝓘(ℝ, CurveAmbient d n) 𝓘(ℝ) 2 f :=
    hF.contMDiff.comp ((DiscreteRegularCurves.contMDiff_coe (k := 2)).comp
      (TauCeti.WithMetric.contMDiff_ofWithMetric (k := 2)))
  have hy_src : y ∈ (chartAt (CurveAmbient d n) y).source := by
    rw [extChartAt_sobolevCurveSpace_source]; trivial
  have hy_base : y ∈ (trivializationAt (CurveAmbient d n)
      (TangentSpace 𝓘(ℝ, CurveAmbient d n)) y).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]; exact hy_src
  have hX_diff : MDifferentiableAt 𝓘(ℝ, CurveAmbient d n) 𝓘(ℝ, CurveAmbient d n).tangent
      (fun z ↦ (⟨z, TauCeti.Manifold.mgradient 𝓘(ℝ, CurveAmbient d n) f z⟩ :
        TangentBundle 𝓘(ℝ, CurveAmbient d n) (SobolevCurveSpace d n m))) y :=
    TauCeti.Manifold.mdifferentiable_mgradient hf y
  have hframe_cast : ∀ (z : SobolevCurveSpace d n m)
      (k : Fin (Module.finrank ℝ (CurveAmbient d n))),
      tangentSpaceCastModel 𝓘(ℝ, CurveAmbient d n) z
        (Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, CurveAmbient d n)) y k z) = b₀ k := by
    intro z k
    rw [Riemannian.Tensor.chartLocalFrame_eq_symmL]
    exact tangentSpaceCastModel_symmL_sobolevCurveSpace y z (b₀ k)
  let P : Matrix (Fin (Module.finrank ℝ (CurveAmbient d n)))
      (Fin (Module.finrank ℝ (CurveAmbient d n))) ℝ := b₁'.toMatrix b₀
  let Q : Matrix (Fin (Module.finrank ℝ (CurveAmbient d n)))
      (Fin (Module.finrank ℝ (CurveAmbient d n))) ℝ := b₀.toMatrix b₁'
  have hPQ : P * Q = 1 := b₁'.toMatrix_mul_toMatrix_flip b₀
  have hP_det_ne : P.det ≠ 0 := by
    have hmul : P.det * Q.det = 1 := by rw [← Matrix.det_mul, hPQ, Matrix.det_one]
    exact left_ne_zero_of_mul_eq_one hmul
  have hc_pos : 0 < |P.det| := abs_pos.mpr hP_det_ne
  have hgram : ∀ z : SobolevCurveSpace d n m,
      Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ, CurveAmbient d n)) y z =
        Pᵀ * (sobolevMetricMatrix m (z.ofWithMetric : CurveAmbient d n)).submatrix
          edim.symm edim.symm * P := by
    intro z
    ext i j
    rw [Riemannian.Tensor.chartGramMatrix_apply, sobolevCurveSpace_inner, hframe_cast, hframe_cast]
    have hb_expand : ∀ k : Fin (Module.finrank ℝ (CurveAmbient d n)),
        b₀ k = ∑ p : Fin n × Fin d, P (edim p) k • b₁ p := fun k ↦ by
      calc b₀ k = ∑ r : Fin (Module.finrank ℝ (CurveAmbient d n)), P r k • b₁' r :=
            (b₁'.sum_toMatrix_smul_self b₀ k).symm
        _ = ∑ p : Fin n × Fin d, P (edim p) k • b₁' (edim p) :=
            (Equiv.sum_comp edim fun r ↦ P r k • b₁' r).symm
        _ = ∑ p : Fin n × Fin d, P (edim p) k • b₁ p :=
            Finset.sum_congr rfl fun p _ ↦ by simp [b₁', Module.Basis.reindex_apply]
    conv_lhs => rw [hb_expand i, hb_expand j]
    rw [← dotProduct_sobolevMetricMatrix_mulVec]
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.submatrix_apply]
    have hrhs :
        (∑ s, (∑ r, P r i *
            sobolevMetricMatrix m (z.ofWithMetric : CurveAmbient d n) (edim.symm r)
              (edim.symm s)) * P s j) =
        ∑ p : Fin n × Fin d, P (edim p) i *
          ∑ q : Fin n × Fin d,
            sobolevMetricMatrix m (z.ofWithMetric : CurveAmbient d n) p q * P (edim q) j := by
      refine (Equiv.sum_comp edim fun s ↦
        (∑ r, P r i * sobolevMetricMatrix m (z.ofWithMetric : CurveAmbient d n)
          (edim.symm r) (edim.symm s)) * P s j).symm.trans ?_
      have hinner_mul : ∀ q : Fin n × Fin d,
          (∑ r, P r i * sobolevMetricMatrix m (z.ofWithMetric : CurveAmbient d n)
              (edim.symm r) (edim.symm (edim q))) * P (edim q) j =
            ∑ p : Fin n × Fin d, P (edim p) i *
              (sobolevMetricMatrix m (z.ofWithMetric : CurveAmbient d n) p q *
                P (edim q) j) := fun q ↦ by
        rw [Finset.sum_mul]
        refine (Equiv.sum_comp edim fun r ↦
          P r i * sobolevMetricMatrix m (z.ofWithMetric : CurveAmbient d n)
            (edim.symm r) (edim.symm (edim q)) * P (edim q) j).symm.trans ?_
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp only [Equiv.symm_apply_apply]
        ring
      refine (Finset.sum_congr rfl fun q _ ↦ hinner_mul q).trans ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ ↦ (Finset.mul_sum _ _ _).symm
    exact hrhs.symm
  have hρ_eq : ∀ z : SobolevCurveSpace d n m,
      TauCeti.chartVolumeDensity (I := 𝓘(ℝ, CurveAmbient d n)) y z =
        |P.det| * Real.sqrt (sobolevMetricMatrix m (z.ofWithMetric : CurveAmbient d n)).det := by
    intro z
    rw [TauCeti.chartVolumeDensity_def, hgram z, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose, Matrix.det_submatrix_equiv_self edim.symm]
    have hsq : P.det * (sobolevMetricMatrix m (z.ofWithMetric : CurveAmbient d n)).det * P.det =
        P.det ^ 2 * (sobolevMetricMatrix m (z.ofWithMetric : CurveAmbient d n)).det := by ring
    rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  have hgrad_cast : ∀ z : SobolevCurveSpace d n m,
      tangentSpaceCastModel 𝓘(ℝ, CurveAmbient d n) z
          (TauCeti.Manifold.mgradient 𝓘(ℝ, CurveAmbient d n) f z) =
        ∑ p : Fin n × Fin d,
          (∑ q : Fin n × Fin d,
              sobolevInvMetricMatrix m (z.ofWithMetric : CurveAmbient d n) p q *
                coordPartial q F (z.ofWithMetric : CurveAmbient d n)) •
            b₁ p := by
    intro z
    let u : CurveAmbient d n := ∑ p : Fin n × Fin d,
      (∑ q : Fin n × Fin d,
          sobolevInvMetricMatrix m (z.ofWithMetric : CurveAmbient d n) p q *
            coordPartial q F (z.ofWithMetric : CurveAmbient d n)) • b₁ p
    suffices h : (tangentSpaceCastModel 𝓘(ℝ, CurveAmbient d n) z).symm u =
        TauCeti.Manifold.mgradient 𝓘(ℝ, CurveAmbient d n) f z by
      rw [← h, ContinuousLinearEquiv.apply_symm_apply]
    rw [TauCeti.Manifold.eq_mgradient_iff]
    intro τ
    rw [sobolevCurveSpace_inner, ContinuousLinearEquiv.apply_symm_apply,
      mvfderiv_comp_coe_ofWithMetric z (hF.differentiable (by decide) _) τ]
    let τv := tangentSpaceCastModel 𝓘(ℝ, CurveAmbient d n) z τ
    have hτ : τv = ∑ r : Fin n × Fin d, b₁.repr τv r • b₁ r := (b₁.sum_repr τv).symm
    conv_lhs => rw [show tangentSpaceCastModel 𝓘(ℝ, CurveAmbient d n) z τ = τv from rfl, hτ]
    dsimp only [u]
    rw [← dotProduct_sobolevMetricMatrix_mulVec]
    let dF : Fin n × Fin d → ℝ :=
      fun q ↦ coordPartial q F (z.ofWithMetric : CurveAmbient d n)
    have hvec : (fun p ↦ ∑ q,
          sobolevInvMetricMatrix m (z.ofWithMetric : CurveAmbient d n) p q * dF q) =
        sobolevInvMetricMatrix m (z.ofWithMetric : CurveAmbient d n) *ᵥ dF := rfl
    rw [hvec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (isSymm_sobolevMetricMatrix m _).eq, Matrix.mulVec_mulVec,
      sobolevMetricMatrix_mul_inv m z.ofWithMetric, Matrix.one_mulVec]
    conv_rhs => rw [show tangentSpaceCastModel 𝓘(ℝ, CurveAmbient d n) z τ = τv from rfl, hτ]
    rw [map_sum]
    simp only [dotProduct, dF, coordPartial_apply, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  have hcoeff : ∀ (z : SobolevCurveSpace d n m)
      (k : Fin (Module.finrank ℝ (CurveAmbient d n))),
      (trivializationAt (CurveAmbient d n)
          (TangentSpace 𝓘(ℝ, CurveAmbient d n)) y).localFrameCoeff
            𝓘(ℝ, CurveAmbient d n) b₀ k z
          (TauCeti.Manifold.mgradient 𝓘(ℝ, CurveAmbient d n) f z) =
        ∑ p : Fin n × Fin d, b₀.repr (b₁ p) k *
          ∑ q : Fin n × Fin d,
            sobolevInvMetricMatrix m (z.ofWithMetric : CurveAmbient d n) p q *
              coordPartial q F (z.ofWithMetric : CurveAmbient d n) := by
    intro z k
    have hz_base : z ∈ (trivializationAt (CurveAmbient d n)
        (TangentSpace 𝓘(ℝ, CurveAmbient d n)) y).baseSet := by
      rw [TangentBundle.trivializationAt_baseSet, extChartAt_sobolevCurveSpace_source]; trivial
    have hgrad_frame : TauCeti.Manifold.mgradient 𝓘(ℝ, CurveAmbient d n) f z =
        ∑ j : Fin (Module.finrank ℝ (CurveAmbient d n)),
          b₀.repr (tangentSpaceCastModel 𝓘(ℝ, CurveAmbient d n) z
            (TauCeti.Manifold.mgradient 𝓘(ℝ, CurveAmbient d n) f z)) j •
            (trivializationAt (CurveAmbient d n)
              (TangentSpace 𝓘(ℝ, CurveAmbient d n)) y).localFrame b₀ j z := by
      apply (tangentSpaceCastModel 𝓘(ℝ, CurveAmbient d n) z).injective
      rw [map_sum]
      conv_lhs => rw [← b₀.sum_repr (tangentSpaceCastModel 𝓘(ℝ, CurveAmbient d n) z
        (TauCeti.Manifold.mgradient 𝓘(ℝ, CurveAmbient d n) f z))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, ← Riemannian.Tensor.chartLocalFrame_def, hframe_cast z j]
    conv_lhs => rw [hgrad_frame]
    rw [map_sum, Finset.sum_eq_single k]
    · rw [map_smul, smul_eq_mul, TauCeti.Manifold.localFrameCoeff_localFrame b₀ hz_base,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one, hgrad_cast z,
        ← Module.Basis.coord_apply, map_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [map_smul, Module.Basis.coord_apply, smul_eq_mul, mul_comm]
    · intro j _ hjk
      rw [map_smul, smul_eq_mul, TauCeti.Manifold.localFrameCoeff_localFrame b₀ hz_base,
        ite_eq_right_iff.mpr fun hkj ↦ absurd hkj.symm hjk, mul_zero]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  have hdiv := TauCeti.chartVolumeDensity_mul_divergence
    (I := 𝓘(ℝ, CurveAmbient d n)) y hy_base hX_diff
  let Ψ : Fin n × Fin d → CurveAmbient d n → ℝ := fun p w ↦
    Real.sqrt (sobolevMetricMatrix m w).det *
      ∑ q : Fin n × Fin d, sobolevInvMetricMatrix m w p q * coordPartial q F w
  have hx_mem : x ∈ discreteRegularCurvesOpens d n :=
    mem_discreteRegularCurvesOpens.mpr v.vertex_ne_next
  have hF_c1 : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (m := 1) (by norm_num)
  have hdF_diff : ∀ q : Fin n × Fin d, DifferentiableAt ℝ (coordPartial q F) x := by
    intro q
    have hcd : ContDiff ℝ 1 (coordPartial q F) :=
      (ContinuousLinearMap.apply ℝ ℝ (b₁ q)).contDiff.comp hF_c1
    exact hcd.differentiable one_ne_zero x
  have hdet_pos : 0 < (sobolevMetricMatrix m x).det := det_sobolevMetricMatrix_pos m v
  have hρ_pos : 0 < Real.sqrt (sobolevMetricMatrix m x).det := Real.sqrt_pos.mpr hdet_pos
  have hρ_diff : DifferentiableAt ℝ
      (fun w : CurveAmbient d n ↦ Real.sqrt (sobolevMetricMatrix m w).det) x :=
    (((contDiffAt_det_sobolevMetricMatrix (k := 1) m hx_mem).differentiableAt
      one_ne_zero).hasFDerivAt.sqrt hdet_pos.ne').differentiableAt
  have hΨ_diff : ∀ p : Fin n × Fin d, DifferentiableAt ℝ (Ψ p) x := by
    intro p
    refine hρ_diff.mul (DifferentiableAt.fun_sum fun q _ ↦ ?_)
    exact ((contDiffAt_sobolevInvMetricMatrix (k := 1) m hx_mem p q).differentiableAt
      one_ne_zero).mul (hdF_diff q)
  have hsum_frame :
      (∑ k : Fin (Module.finrank ℝ (CurveAmbient d n)),
        mvfderiv 𝓘(ℝ, CurveAmbient d n) (fun z : SobolevCurveSpace d n m ↦
          TauCeti.chartVolumeDensity (I := 𝓘(ℝ, CurveAmbient d n)) y z *
            (trivializationAt (CurveAmbient d n)
              (TangentSpace 𝓘(ℝ, CurveAmbient d n)) y).localFrameCoeff
                𝓘(ℝ, CurveAmbient d n) b₀ k z
              (TauCeti.Manifold.mgradient 𝓘(ℝ, CurveAmbient d n) f z)) y
          (Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, CurveAmbient d n)) y k y)) =
      |P.det| * ∑ p : Fin n × Fin d, fderiv ℝ (Ψ p) x (b₁ p) := by
    have hfun_eq : ∀ k : Fin (Module.finrank ℝ (CurveAmbient d n)),
        (fun z : SobolevCurveSpace d n m ↦
          TauCeti.chartVolumeDensity (I := 𝓘(ℝ, CurveAmbient d n)) y z *
            (trivializationAt (CurveAmbient d n)
              (TangentSpace 𝓘(ℝ, CurveAmbient d n)) y).localFrameCoeff
                𝓘(ℝ, CurveAmbient d n) b₀ k z
              (TauCeti.Manifold.mgradient 𝓘(ℝ, CurveAmbient d n) f z)) =
          fun z : SobolevCurveSpace d n m ↦
            (fun w : CurveAmbient d n ↦ ∑ p : Fin n × Fin d,
              (|P.det| * b₀.repr (b₁ p) k) * Ψ p w) (z.ofWithMetric : CurveAmbient d n) := by
      intro k; ext z
      rw [hρ_eq z, hcoeff z k]
      dsimp only [Ψ]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    have hyx : (y.ofWithMetric : CurveAmbient d n) = x := rfl
    trans ∑ k : Fin (Module.finrank ℝ (CurveAmbient d n)),
        ∑ p : Fin n × Fin d, (|P.det| * b₀.repr (b₁ p) k) * fderiv ℝ (Ψ p) x (b₀ k)
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hfun_eq k]
      have hcomb_diff : DifferentiableAt ℝ
          (fun w : CurveAmbient d n ↦
            ∑ p : Fin n × Fin d, (|P.det| * b₀.repr (b₁ p) k) * Ψ p w) x :=
        DifferentiableAt.fun_sum fun p _ ↦ (hΨ_diff p).const_mul _
      rw [mvfderiv_comp_coe_ofWithMetric
          (H := fun w ↦ ∑ p : Fin n × Fin d, (|P.det| * b₀.repr (b₁ p) k) * Ψ p w)
          y (hyx ▸ hcomb_diff), hframe_cast y k, hyx]
      have hfsum : fderiv ℝ
          (fun w : CurveAmbient d n ↦
            ∑ p : Fin n × Fin d, (|P.det| * b₀.repr (b₁ p) k) * Ψ p w) x =
          ∑ p : Fin n × Fin d, (|P.det| * b₀.repr (b₁ p) k) • fderiv ℝ (Ψ p) x := by
        have h1 := fderiv_fun_sum (x := x) fun p (_ : p ∈ Finset.univ) ↦
          (hΨ_diff p).const_mul (|P.det| * b₀.repr (b₁ p) k)
        refine h1.trans (Finset.sum_congr rfl fun p _ ↦ ?_)
        exact fderiv_const_mul (hΨ_diff p) _
      rw [DFunLike.congr_fun hfsum (b₀ k), sum_apply]
      simp [smul_eq_mul]
    · rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hb_sum : b₁ p = ∑ k : Fin (Module.finrank ℝ (CurveAmbient d n)),
          b₀.repr (b₁ p) k • b₀ k :=
        (b₀.sum_repr (b₁ p)).symm
      conv_rhs => rw [hb_sum, map_sum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, smul_eq_mul]
      ring
  rw [hρ_eq y, hsum_frame] at hdiv
  have hdiv_eq : TauCeti.Manifold.divergence 𝓘(ℝ, CurveAmbient d n)
      (TauCeti.Manifold.mgradient 𝓘(ℝ, CurveAmbient d n) f) y =
      (1 / Real.sqrt (sobolevMetricMatrix m x).det) *
        ∑ p : Fin n × Fin d, fderiv ℝ (Ψ p) x (b₁ p) := by
    have hc_ne : |P.det| ≠ 0 := hc_pos.ne'
    have hρ_ne : Real.sqrt (sobolevMetricMatrix m x).det ≠ 0 := hρ_pos.ne'
    have hdiv' : |P.det| * Real.sqrt (sobolevMetricMatrix m x).det *
        TauCeti.Manifold.divergence 𝓘(ℝ, CurveAmbient d n)
          (TauCeti.Manifold.mgradient 𝓘(ℝ, CurveAmbient d n) f) y =
        |P.det| * ∑ p : Fin n × Fin d, fderiv ℝ (Ψ p) x (b₁ p) := hdiv
    field_simp [hc_ne, hρ_ne] at hdiv' ⊢
    linarith
  have hΨ_expand : ∀ p : Fin n × Fin d,
      fderiv ℝ (Ψ p) x (b₁ p) =
        (∑ q : Fin n × Fin d,
            coordPartial p
              (fun w ↦ Real.sqrt (sobolevMetricMatrix m w).det *
                sobolevInvMetricMatrix m w p q) x *
              coordPartial q F x) +
          ∑ q : Fin n × Fin d,
            Real.sqrt (sobolevMetricMatrix m x).det *
              sobolevInvMetricMatrix m x p q *
                coordPartial p (coordPartial q F) x := by
    intro p
    have hΨ_rew : Ψ p = fun w : CurveAmbient d n ↦ ∑ q : Fin n × Fin d,
        (Real.sqrt (sobolevMetricMatrix m w).det * sobolevInvMetricMatrix m w p q) *
          coordPartial q F w := by
      ext w; dsimp only [Ψ]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hΨ_rew, ← Finset.sum_add_distrib]
    have hprod_diff : ∀ q : Fin n × Fin d, DifferentiableAt ℝ
        (fun w : CurveAmbient d n ↦
          Real.sqrt (sobolevMetricMatrix m w).det * sobolevInvMetricMatrix m w p q)
        x := fun q ↦ hρ_diff.mul
          ((contDiffAt_sobolevInvMetricMatrix (k := 1) m hx_mem p q).differentiableAt
            one_ne_zero)
    have hfsum := fderiv_fun_sum (x := x) fun q (_ : q ∈ Finset.univ) ↦
      (hprod_diff q).fun_mul (hdF_diff q)
    rw [DFunLike.congr_fun hfsum (b₁ p), sum_apply]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [fderiv_fun_mul (hprod_diff q) (hdF_diff q)]
    simp only [add_apply, smul_apply, smul_eq_mul, coordPartial_apply, b₁]
    ring
  rw [ProbabilityTheory.halfLaplaceBeltrami_apply, TauCeti.Manifold.laplaceBeltrami_def]
  change (1 / 2 : ℝ) * TauCeti.Manifold.divergence 𝓘(ℝ, CurveAmbient d n)
    (TauCeti.Manifold.mgradient 𝓘(ℝ, CurveAmbient d n) f) y = _
  rw [hdiv_eq, Finset.sum_congr rfl fun p _ ↦ hΨ_expand p, Finset.sum_add_distrib]
  have hdrift_sum :
      (1 / 2 : ℝ) * ((1 / Real.sqrt (sobolevMetricMatrix m x).det) *
        ∑ p : Fin n × Fin d, ∑ q : Fin n × Fin d,
          coordPartial p
            (fun w ↦ Real.sqrt (sobolevMetricMatrix m w).det * sobolevInvMetricMatrix m w p q) x *
            coordPartial q F x) =
      ∑ q : Fin n × Fin d, sobolevBrownianDriftCoord m x q * coordPartial q F x := by
    rw [Finset.sum_comm]
    simp only [sobolevBrownianDriftCoord_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ by ring
  have hdiff_sum :
      (1 / 2 : ℝ) * ((1 / Real.sqrt (sobolevMetricMatrix m x).det) *
        ∑ p : Fin n × Fin d, ∑ q : Fin n × Fin d,
          Real.sqrt (sobolevMetricMatrix m x).det * sobolevInvMetricMatrix m x p q *
            coordPartial p (coordPartial q F) x) =
      (1 / 2 : ℝ) * ∑ p : Fin n × Fin d, ∑ q : Fin n × Fin d,
        sobolevInvMetricMatrix m x p q * coordPartial p (coordPartial q F) x := by
    have hρ_ne : Real.sqrt (sobolevMetricMatrix m x).det ≠ 0 := hρ_pos.ne'
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    field_simp [hρ_ne]
  rw [mul_add, mul_add, hdrift_sum, hdiff_sum]

/-! ### 3. Euler–Maruyama Discretization Scheme and One-Step Consistency -/

/-- Single Euler–Maruyama update step
$v^{k+1} = v^k + \Delta t\, b(v^k) + \sqrt{\Delta t}\, \sigma(v^k)\,\xi^k$. -/
@[nolint defsWithUnderscore]
def eulerMaruyamaStep {d n : ℕ} (m : ℕ) (dt : ℝ) (v ξ : CurveAmbient d n) : CurveAmbient d n :=
  v + dt • sobolevBrownianDrift m v + Real.sqrt dt • sobolevDiffusionMap m v ξ

theorem eulerMaruyamaStep_def {d n : ℕ} (m : ℕ) (dt : ℝ) :
    @eulerMaruyamaStep d n m dt =
      fun v ξ ↦ v + dt • sobolevBrownianDrift m v + Real.sqrt dt • sobolevDiffusionMap m v ξ := by
  rfl

@[simp]
theorem eulerMaruyamaStep_apply {d n : ℕ} (m : ℕ) (dt : ℝ) (v ξ : CurveAmbient d n) :
    eulerMaruyamaStep m dt v ξ =
      v + dt • sobolevBrownianDrift m v + Real.sqrt dt • sobolevDiffusionMap m v ξ := by rfl

theorem eulerMaruyamaStep_zero_dt {d n : ℕ} (m : ℕ) (v ξ : CurveAmbient d n) :
    eulerMaruyamaStep m 0 v ξ = v := by
  simp [eulerMaruyamaStep_apply]

/-- Discrete trajectory $(v^k)_{k \ge 0}$ generated by iterating `eulerMaruyamaStep` from $v^0$
along a sequence of innovations $(\xi^k)_{k \ge 0}$. -/
@[nolint defsWithUnderscore]
def eulerMaruyamaTrajectory {d n : ℕ} (m : ℕ) (dt : ℝ) (v₀ : CurveAmbient d n)
    (ξ : ℕ → CurveAmbient d n) : ℕ → CurveAmbient d n
  | 0 => v₀
  | k + 1 => eulerMaruyamaStep m dt (eulerMaruyamaTrajectory m dt v₀ ξ k) (ξ k)

@[simp]
theorem eulerMaruyamaTrajectory_zero {d n : ℕ} (m : ℕ) (dt : ℝ) (v₀ : CurveAmbient d n)
    (ξ : ℕ → CurveAmbient d n) :
    eulerMaruyamaTrajectory m dt v₀ ξ 0 = v₀ := by rfl

@[simp]
theorem eulerMaruyamaTrajectory_succ {d n : ℕ} (m : ℕ) (dt : ℝ) (v₀ : CurveAmbient d n)
    (ξ : ℕ → CurveAmbient d n) (k : ℕ) :
    eulerMaruyamaTrajectory m dt v₀ ξ (k + 1) =
      eulerMaruyamaStep m dt (eulerMaruyamaTrajectory m dt v₀ ξ k) (ξ k) := by rfl

/-- Finite $N$-step Euler–Maruyama trajectory $\{v^k\}_{k=0}^N$ returned by iterating
`eulerMaruyamaStep` from $v^0$ for $k = 0, \dots, N - 1$. -/
@[nolint defsWithUnderscore]
def eulerMaruyamaFiniteTrajectory {d n : ℕ} (m : ℕ) (dt : ℝ) (N : ℕ) (v₀ : CurveAmbient d n)
    (ξ : Fin N → CurveAmbient d n) : Fin (N + 1) → CurveAmbient d n :=
  Fin.induction v₀ fun k vk ↦ eulerMaruyamaStep m dt vk (ξ k)

theorem eulerMaruyamaFiniteTrajectory_def {d n : ℕ} (m : ℕ) (dt : ℝ) (N : ℕ)
    (v₀ : CurveAmbient d n) (ξ : Fin N → CurveAmbient d n) :
    eulerMaruyamaFiniteTrajectory m dt N v₀ ξ =
      Fin.induction v₀ fun k vk ↦ eulerMaruyamaStep m dt vk (ξ k) := by rfl

@[simp]
theorem eulerMaruyamaFiniteTrajectory_zero {d n : ℕ} (m : ℕ) (dt : ℝ) (N : ℕ)
    (v₀ : CurveAmbient d n) (ξ : Fin N → CurveAmbient d n) :
    eulerMaruyamaFiniteTrajectory m dt N v₀ ξ 0 = v₀ :=
  Fin.induction_zero _ _

@[simp]
theorem eulerMaruyamaFiniteTrajectory_succ {d n : ℕ} (m : ℕ) (dt : ℝ) (N : ℕ)
    (v₀ : CurveAmbient d n) (ξ : Fin N → CurveAmbient d n) (k : Fin N) :
    eulerMaruyamaFiniteTrajectory m dt N v₀ ξ k.succ =
      eulerMaruyamaStep m dt (eulerMaruyamaFiniteTrajectory m dt N v₀ ξ k.castSucc) (ξ k) :=
  Fin.induction_succ _ _ k

theorem eulerMaruyamaFiniteTrajectory_eq_trajectory {d n : ℕ} (m : ℕ) (dt : ℝ) (N : ℕ)
    (v₀ : CurveAmbient d n) (ξ : ℕ → CurveAmbient d n) (k : Fin (N + 1)) :
    eulerMaruyamaFiniteTrajectory m dt N v₀ (fun j : Fin N ↦ ξ j.val) k =
      eulerMaruyamaTrajectory m dt v₀ ξ k.val := by
  induction k using Fin.induction with
  | zero => simp
  | succ j ih => simp [ih]

/-- One-step drift consistency of `eulerMaruyamaStep`: for any integrable zero-mean innovation
$\xi$ on a probability space, $\mathbb{E}[v^{k+1} - v^k] = \Delta t\, b(v^k)$. -/
theorem integral_eulerMaruyamaStep_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d n : ℕ} (m : ℕ) (dt : ℝ) (v : DiscreteRegularCurves d n)
    {ξ : Ω → CurveAmbient d n} (hξ_int : Integrable ξ P) (hξ_mean : ∫ s, ξ s ∂P = 0) :
    ∫ s, (eulerMaruyamaStep m dt (v : CurveAmbient d n) (ξ s) - (v : CurveAmbient d n)) ∂P =
      dt • sobolevBrownianDrift m (v : CurveAmbient d n) := by
  let x : CurveAmbient d n := (v : CurveAmbient d n)
  have hinc : ∀ s : Ω, eulerMaruyamaStep m dt x (ξ s) - x =
      dt • sobolevBrownianDrift m x + Real.sqrt dt • sobolevDiffusionCLM m x (ξ s) := by
    intro s
    rw [eulerMaruyamaStep_apply, sobolevDiffusionCLM_apply]
    abel
  rw [integral_congr_ae (Filter.Eventually.of_forall hinc)]
  have hint1 : Integrable (fun _ : Ω ↦ dt • sobolevBrownianDrift m x) P := integrable_const _
  have hint2 : Integrable (fun s : Ω ↦ Real.sqrt dt • sobolevDiffusionCLM m x (ξ s)) P :=
    ((sobolevDiffusionCLM m x).integrable_comp hξ_int).smul (Real.sqrt dt)
  rw [integral_add hint1 hint2, integral_const, probReal_univ, one_smul, integral_smul,
    ContinuousLinearMap.integral_comp_comm _ hξ_int, hξ_mean, map_zero, smul_zero, add_zero]

/-- One-step diffusion-covariance consistency of `eulerMaruyamaStep`: for any isotropic unit
covariance innovation $\xi$ and $\Delta t \ge 0$, the centered increment has covariance
$\Delta t\, (\mathbf{G}^m(v))^{-1}$ in the standard orthonormal basis. -/
theorem integral_inner_eulerMaruyamaStep_sub_drift {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d n : ℕ} (m : ℕ) {dt : ℝ} (hdt : 0 ≤ dt) (v : DiscreteRegularCurves d n)
    {ξ : Ω → CurveAmbient d n}
    (hξ_cov : ∀ x y : CurveAmbient d n, ∫ s, ⟪x, ξ s⟫_ℝ * ⟪y, ξ s⟫_ℝ ∂P = ⟪x, y⟫_ℝ)
    (u w : CurveAmbient d n) :
    ∫ s, ⟪u, eulerMaruyamaStep m dt (v : CurveAmbient d n) (ξ s) - (v : CurveAmbient d n) -
          dt • sobolevBrownianDrift m (v : CurveAmbient d n)⟫_ℝ *
        ⟪w, eulerMaruyamaStep m dt (v : CurveAmbient d n) (ξ s) - (v : CurveAmbient d n) -
          dt • sobolevBrownianDrift m (v : CurveAmbient d n)⟫_ℝ ∂P =
      dt * ((curveStdOrthonormalBasis d n).repr u ⬝ᵥ
        (sobolevInvMetricMatrix m (v : CurveAmbient d n) *ᵥ
          (curveStdOrthonormalBasis d n).repr w)) := by
  let x : CurveAmbient d n := (v : CurveAmbient d n)
  let T := sobolevDiffusionCLM m x
  have hpt : ∀ s : Ω,
      ⟪u, eulerMaruyamaStep m dt x (ξ s) - x - dt • sobolevBrownianDrift m x⟫_ℝ *
        ⟪w, eulerMaruyamaStep m dt x (ξ s) - x - dt • sobolevBrownianDrift m x⟫_ℝ =
      dt * (⟪T.adjoint u, ξ s⟫_ℝ * ⟪T.adjoint w, ξ s⟫_ℝ) := by
    intro s
    have hrem : eulerMaruyamaStep m dt x (ξ s) - x - dt • sobolevBrownianDrift m x =
        Real.sqrt dt • T (ξ s) := by
      rw [eulerMaruyamaStep_apply, ← sobolevDiffusionCLM_apply]
      abel
    rw [hrem, real_inner_smul_right, real_inner_smul_right,
      ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.adjoint_inner_left]
    have hsq : Real.sqrt dt * Real.sqrt dt = dt := Real.mul_self_sqrt hdt
    calc (Real.sqrt dt * ⟪T.adjoint u, ξ s⟫_ℝ) * (Real.sqrt dt * ⟪T.adjoint w, ξ s⟫_ℝ)
        = (Real.sqrt dt * Real.sqrt dt) * (⟪T.adjoint u, ξ s⟫_ℝ * ⟪T.adjoint w, ξ s⟫_ℝ) := by ring
      _ = dt * (⟪T.adjoint u, ξ s⟫_ℝ * ⟪T.adjoint w, ξ s⟫_ℝ) := by rw [hsq]
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul,
    hξ_cov (T.adjoint u) (T.adjoint w)]
  exact congrArg (dt * ·) (inner_adjoint_sobolevDiffusionCLM m x u w)

end

end Papers.arxiv_2510_24593
