module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremiah Buenger, Weizhang Huang, Erik Van
   Vleck, "Robust Adaptive Meshing, Mesh Density Functions, and Nonlocal Observations for
   Ensemble Based Data Assimilation", arXiv:2502.09754 (v1), https://arxiv.org/abs/2502.09754.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2502_09754.MeshDensity
public import Papers.arxiv_2502_09754.NonlocalObs
public import Papers.arxiv_2502_09754.SimplexInterp

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Goal-Oriented Metric Tensor for Nonlocal Observations and Variational Optimality

This module formalizes the goal-oriented metric tensor for convolution-based nonlocal observations,
the nonlocal observation interpolation error chain, and its global variational optimality
characterization in Lean under standard Lean axioms, building on the simplicial $P^1$ Lagrange
interpolant `simplexP1Interp`, canonical element Jacobian matrix `simplexJacobianMatrix`, and
anisotropic $L^2(K)$ interpolation error bound from `Papers.arxiv_2502_09754.SimplexInterp`
together with the normalized Gaussian convolution kernel `gaussianKernel` from
`Papers.arxiv_2502_09754.NonlocalObs`.

First, we formalize the nonlocal observation interpolation error chain on a conforming simplicial
mesh, proving the elementwise triangle inequality, the observation-element sum swaps, the
quantitative Lipschitz centroid-quadrature discrepancy bound, the $L^1$--$L^2$ Cauchy--Schwarz
bound, positive definiteness of the regularized auxiliary matrix
$$A_K = I + \frac{1}{\alpha_h}|H_K|\sum_{i=1}^{N_y} |G(\hat{x}_i - x_K)|,$$
the regularized trace upper bound on the centroid-approximated nonlocal error, and positive
definiteness, symmetry, and determinant formulas for the goal-oriented metric tensor
$$\mathbb{M}_K = \det(A_K)^{-\frac{1}{d+2}} A_K.$$

Second, we establish global variational optimality of the regularized trace bound: under the
repaired exponent $\beta = 2 / d$, the sharp lower bound
$$d\,v_{\mathrm{ref}}^{-2/d}\,\frac{\sigma_h^{1 + 2/d}}{N^{2/d}} \le
  \sum_K |K|\,\mathrm{tr}\!\left((F_K')^{\mathsf{T}} A_K F_K'\right)$$
holds for every mesh of SPD matrices $A_K$, with equality if and only if the mesh satisfies both
equidistribution (`IsEquidistributed`) and dual or primal alignment (`IsElementDualAligned` /
`IsElementAligned`).

## Main declarations

* `Papers.arxiv_2502_09754.nonlocalInterpError`,
  `Papers.arxiv_2502_09754.nonlocalElementAbsError`,
  `Papers.arxiv_2502_09754.nonlocalCentroidError`,
  `Papers.arxiv_2502_09754.nonlocalKernelAbsSum`, and
  `Papers.arxiv_2502_09754.nonlocalL2ErrorSum`: nonlocal observation interpolation error chain,
  sum-swap identities, Lipschitz centroid-quadrature discrepancy bound, and Cauchy--Schwarz
  $L^2(K)$ bound.
* `Papers.arxiv_2502_09754.nonlocalAuxMatrix`,
  `Papers.arxiv_2502_09754.nonlocalGoalMetricFromAux`,
  `Papers.arxiv_2502_09754.nonlocalGoalMetricTensor`,
  `Papers.arxiv_2502_09754.det_nonlocalGoalMetricFromAux`, and
  `Papers.arxiv_2502_09754.nonlocalCentroidError_le_regularizedTraceSum`: regularized auxiliary
  matrix $A_K$, goal-oriented metric tensor $\mathbb{M}_K$, SPD preservation, exact determinant
  formula, and regularized trace error bound.
* `Papers.arxiv_2502_09754.appendixARepairedBeta`,
  `Papers.arxiv_2502_09754.appendixAPaperLiteralBeta`,
  `Papers.arxiv_2502_09754.repaired_appendixA_exponent_matching`,
  `Papers.arxiv_2502_09754.appendixAPaperLiteralBeta_eq_iff_dim_two`, and
  `Papers.arxiv_2502_09754.not_appendixA_paperBeta_matching_dim1`: exponent-matching identities
  for $\beta = 2/d$, exact characterization of $d/2 = 2/d \iff d = 2$, and genuine 1D conforming
  simplicial mesh and Gaussian-kernel counterexample refuting $\beta = d/2$ for $d = 1$.
* `Papers.arxiv_2502_09754.nonlocalTraceBound_ge_and_eq_iff` and
  `Papers.arxiv_2502_09754.nonlocalTraceBound_eq_iff_aligned`: sharp global lower bound on the
  regularized nonlocal trace functional with necessary-and-sufficient equidistribution and dual or
  primal alignment characterization.

## Source correspondence

* `main.tex` (`arXiv:2502.09754v1`), Section 4.2.1
  (`\label{sec:NonLocObs}`, lines 731–737): element goal-oriented metric tensor $\mathbb{M}_K$ and
  regularized matrix $A_K$.
* `main.tex` (`arXiv:2502.09754v1`), Appendix A
  (`\label{AppA}`, lines 1650–1699): nonlocal interpolation error chain,
  regularized trace bound, alignment and equidistribution conditions, and variational derivation of
  $\mathbb{M}_K = \det(A_K)^{-1/(d+2)} A_K$.

## Formalization Notes

* `main.tex` (`arXiv:2502.09754v1`), Appendix A, lines 1692–1693:
  equating $\sum_K |K|^{1+\beta}\det(\mathbb{M}_K)^{(1+\beta)/2}$ (line 1690) with
  $\sum_K |K|^{1+2/d}\det(A_K)^{1/d}$ (line 1686) requires $\beta = 2/d$, whereas lines 1692–1693
  write $|K|^{1+\beta} = |K|^{1+d/2}$ and $\beta = d/2$. The literal value $d/2$ agrees with $2/d$
  if and only if $d = 2$ (`appendixAPaperLiteralBeta_eq_iff_dim_two`) and fails both exponent
  relations on a genuine 1D conforming simplicial mesh with Gaussian nonlocal observations
  (`not_appendixA_paperBeta_matching_dim1`), such as the coupled 1D Kuramoto--Sivashinsky setting of
  Section 6.3. Notably, the final metric formula $\rho_K = \det(A_K)^{-1/(d+2)}$ and
  $\mathbb{M}_K = \det(A_K)^{-1/(d+2)} A_K$ stated on lines 733 and 1695 is itself derived from the
  repaired exponent $\beta = 2/d$ and satisfies $\det(\mathbb{M}_K)^{(1 + 2/d)/2} = \det(A_K)^{1/d}$
  in every dimension $d \ge 1$ (`repaired_appendixA_exponent_matching`).
-/

public section

namespace Papers.arxiv_2502_09754

open Filter MeasureTheory
open scoped Matrix NNReal

/-! ### 1. Nonlocal Observation Error Chain, Regularized Matrix $A_K$, and Metric Tensor -/

/-- Nonlocal observation interpolation error functional
$$E_h = \sum_{i=1}^{N_y} \left|\int_\Omega (u(x) - u_h(x))\,G(\hat{x}_i - x)\,dx\right|.$$ -/
noncomputable def nonlocalInterpError {d N_y : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (x_obs : Fin N_y → EuclideanSpace ℝ (Fin d))
    (u u_h : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∑ i : Fin N_y, |∫ x in Ω, (u x - u_h x) * G (x_obs i - x)|

theorem nonlocalInterpError_def {d N_y : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (x_obs : Fin N_y → EuclideanSpace ℝ (Fin d))
    (u u_h : EuclideanSpace ℝ (Fin d) → ℝ) :
    nonlocalInterpError Ω G x_obs u u_h =
      ∑ i : Fin N_y, |∫ x in Ω, (u x - u_h x) * G (x_obs i - x)| := by
  rfl

/-- Elementwise absolute nonlocal interpolation error sum
$$\sum_{i=1}^{N_y} \sum_{K \in \mathcal{T}_h} \int_K |u(x) - u_h(x)|\,|G(\hat{x}_i - x)|\,dx.$$ -/
noncomputable def nonlocalElementAbsError {d N_y : ℕ}
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (x_obs : Fin N_y → EuclideanSpace ℝ (Fin d))
    (u u_h : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∑ i : Fin N_y, ∑ K ∈ mesh,
    ∫ x in K.closedInterior, |u x - u_h x| * |G (x_obs i - x)|

theorem nonlocalElementAbsError_def {d N_y : ℕ}
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (x_obs : Fin N_y → EuclideanSpace ℝ (Fin d))
    (u u_h : EuclideanSpace ℝ (Fin d) → ℝ) :
    nonlocalElementAbsError mesh G x_obs u u_h =
      ∑ i : Fin N_y, ∑ K ∈ mesh,
        ∫ x in K.closedInterior, |u x - u_h x| * |G (x_obs i - x)| := by
  rfl

/-- Centroid-evaluated nonlocal observation error sum
$$\sum_{i=1}^{N_y} \sum_{K \in \mathcal{T}_h}
  |G(\hat{x}_i - x_K)| \int_K |u(x) - u_h(x)|\,dx,$$
where $x_K$ is the element centroid `FiniteElement.simplexBarycenter K`. -/
noncomputable def nonlocalCentroidError {d N_y : ℕ}
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (x_obs : Fin N_y → EuclideanSpace ℝ (Fin d))
    (u u_h : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∑ i : Fin N_y, ∑ K ∈ mesh,
    |G (x_obs i - FiniteElement.simplexBarycenter K)| *
      ∫ x in K.closedInterior, |u x - u_h x|

theorem nonlocalCentroidError_def {d N_y : ℕ}
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (x_obs : Fin N_y → EuclideanSpace ℝ (Fin d))
    (u u_h : EuclideanSpace ℝ (Fin d) → ℝ) :
    nonlocalCentroidError mesh G x_obs u u_h =
      ∑ i : Fin N_y, ∑ K ∈ mesh,
        |G (x_obs i - FiniteElement.simplexBarycenter K)| *
          ∫ x in K.closedInterior, |u x - u_h x| := by
  rfl

/-- Sum of kernel magnitudes $\sum_{i=1}^{N_y} |G(\hat{x}_i - x_K)|$ across all $N_y$ nonlocal
observations evaluated at an element point $x_K$. -/
noncomputable def nonlocalKernelAbsSum {d N_y : ℕ}
    (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (x_obs : Fin N_y → EuclideanSpace ℝ (Fin d))
    (x_K : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin N_y, |G (x_obs i - x_K)|

theorem nonlocalKernelAbsSum_def {d N_y : ℕ}
    (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (x_obs : Fin N_y → EuclideanSpace ℝ (Fin d))
    (x_K : EuclideanSpace ℝ (Fin d)) :
    nonlocalKernelAbsSum G x_obs x_K = ∑ i : Fin N_y, |G (x_obs i - x_K)| := by
  rfl

/-- `nonlocalKernelAbsSum` is always nonnegative. -/
theorem nonlocalKernelAbsSum_nonneg {d N_y : ℕ}
    (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (x_obs : Fin N_y → EuclideanSpace ℝ (Fin d))
    (x_K : EuclideanSpace ℝ (Fin d)) :
    0 ≤ nonlocalKernelAbsSum G x_obs x_K := by
  exact Finset.sum_nonneg fun i _ ↦ abs_nonneg (G (x_obs i - x_K))

/-- Elementwise $L^2(K)$ nonlocal error upper-bound sum
$$\sum_{K \in \mathcal{T}_h} |K|^{1/2}\,\|u - u_h\|_{L^2(K)}
  \sum_{i=1}^{N_y} |G(\hat{x}_i - x_K)|.$$ -/
noncomputable def nonlocalL2ErrorSum {d N_y : ℕ}
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (x_obs : Fin N_y → EuclideanSpace ℝ (Fin d))
    (u u_h : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∑ K ∈ mesh,
    Real.sqrt (MeasureTheory.volume K.closedInterior).toReal *
      Real.sqrt (∫ x in K.closedInterior, (u x - u_h x) ^ 2) *
      nonlocalKernelAbsSum G x_obs (FiniteElement.simplexBarycenter K)

theorem nonlocalL2ErrorSum_def {d N_y : ℕ}
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (x_obs : Fin N_y → EuclideanSpace ℝ (Fin d))
    (u u_h : EuclideanSpace ℝ (Fin d) → ℝ) :
    nonlocalL2ErrorSum mesh G x_obs u u_h =
      ∑ K ∈ mesh,
        Real.sqrt (MeasureTheory.volume K.closedInterior).toReal *
          Real.sqrt (∫ x in K.closedInterior, (u x - u_h x) ^ 2) *
          nonlocalKernelAbsSum G x_obs (FiniteElement.simplexBarycenter K) := by
  rfl

/-- Triangle-inequality decomposition of `nonlocalInterpError` over a conforming simplicial mesh:
$E_h \le \sum_i \sum_K \int_K |u - u_h|\,|G(\hat{x}_i - x)|\,dx$. -/
theorem nonlocalInterpError_le_nonlocalElementAbsError {d N_y : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    {G : EuclideanSpace ℝ (Fin d) → ℝ}
    {x_obs : Fin N_y → EuclideanSpace ℝ (Fin d)}
    {u u_h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hint : ∀ i : Fin N_y,
      IntegrableOn (fun x ↦ (u x - u_h x) * G (x_obs i - x)) Ω MeasureTheory.volume) :
    nonlocalInterpError Ω G x_obs u u_h ≤ nonlocalElementAbsError mesh G x_obs u u_h := by
  rw [nonlocalInterpError_def, nonlocalElementAbsError_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [hmesh.setIntegral_eq_sum_closedInterior (hint i)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun K _ ↦ ?_)
  simpa only [Real.norm_eq_abs, abs_mul] using
    MeasureTheory.norm_integral_le_integral_norm
      (f := fun x ↦ (u x - u_h x) * G (x_obs i - x))
      (μ := MeasureTheory.volume.restrict K.closedInterior)

/-- Sum-swap identity factoring `nonlocalCentroidError` by `nonlocalKernelAbsSum` on each element.
-/
theorem nonlocalCentroidError_eq_sum_kernelAbsSum {d N_y : ℕ}
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (x_obs : Fin N_y → EuclideanSpace ℝ (Fin d))
    (u u_h : EuclideanSpace ℝ (Fin d) → ℝ) :
    nonlocalCentroidError mesh G x_obs u u_h =
      ∑ K ∈ mesh, (∫ x in K.closedInterior, |u x - u_h x|) *
        nonlocalKernelAbsSum G x_obs (FiniteElement.simplexBarycenter K) := by
  rw [nonlocalCentroidError_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [nonlocalKernelAbsSum_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Sum-swap identity equating the observation-outer and element-outer forms of
`nonlocalL2ErrorSum`. -/
theorem sum_obs_elem_l2_eq_nonlocalL2ErrorSum {d N_y : ℕ}
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (x_obs : Fin N_y → EuclideanSpace ℝ (Fin d))
    (u u_h : EuclideanSpace ℝ (Fin d) → ℝ) :
    (∑ i : Fin N_y, ∑ K ∈ mesh,
        Real.sqrt (MeasureTheory.volume K.closedInterior).toReal *
          Real.sqrt (∫ x in K.closedInterior, (u x - u_h x) ^ 2) *
          |G (x_obs i - FiniteElement.simplexBarycenter K)|) =
      nonlocalL2ErrorSum mesh G x_obs u u_h := by
  rw [nonlocalL2ErrorSum_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [nonlocalKernelAbsSum_def, Finset.mul_sum]

/-- Quantitative Lipschitz discrepancy bound between `nonlocalElementAbsError` and its centroid
quadrature approximation `nonlocalCentroidError`: if $G$ is $L$-Lipschitz, the discrepancy is at
most $N_y L \sum_{K \in \mathcal{T}_h} \mathrm{diam}(K) \int_K |u - u_h|$. -/
theorem abs_nonlocalElementAbsError_sub_nonlocalCentroidError_le {d N_y : ℕ}
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    {L : ℝ≥0} {G : EuclideanSpace ℝ (Fin d) → ℝ} (hG : LipschitzWith L G)
    (x_obs : Fin N_y → EuclideanSpace ℝ (Fin d))
    {u u_h : EuclideanSpace ℝ (Fin d) → ℝ}
    (herr : ∀ K ∈ mesh, IntegrableOn (fun x ↦ u x - u_h x) K.closedInterior MeasureTheory.volume) :
    |nonlocalElementAbsError mesh G x_obs u u_h - nonlocalCentroidError mesh G x_obs u u_h| ≤
      (N_y : ℝ) * (L : ℝ) * ∑ K ∈ mesh,
        Metric.diam K.closedInterior * ∫ x in K.closedInterior, |u x - u_h x| := by
  rw [nonlocalElementAbsError_def, nonlocalCentroidError_def, ← Finset.sum_sub_distrib]
  have hobs : ∀ i : Fin N_y,
      abs ((∑ K ∈ mesh, ∫ x in K.closedInterior, |u x - u_h x| * |G (x_obs i - x)|) -
          ∑ K ∈ mesh, |G (x_obs i - FiniteElement.simplexBarycenter K)| *
            ∫ x in K.closedInterior, |u x - u_h x|) ≤
        (L : ℝ) * ∑ K ∈ mesh,
          Metric.diam K.closedInterior * ∫ x in K.closedInterior, |u x - u_h x| := fun i ↦ by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun K hK ↦ ?_)
    have hK_comp := FiniteElement.isCompact_closedInterior K
    have hK_meas := (FiniteElement.isClosed_closedInterior K).measurableSet
    have hbary_mem : FiniteElement.simplexBarycenter K ∈ K.closedInterior := by
      rw [FiniteElement.mem_closedInterior_iff_barycentricCoord_nonneg]
      intro j; rw [FiniteElement.barycentricCoord_apply_simplexBarycenter]; positivity
    have hG_cont : Continuous (fun x ↦ |G (x_obs i - x)|) :=
      continuous_abs.comp (hG.continuous.comp (continuous_const.sub continuous_id))
    obtain ⟨B, hB⟩ := hK_comp.exists_bound_of_continuousOn hG_cont.continuousOn
    have hf_abs : IntegrableOn (fun x ↦ |u x - u_h x|) K.closedInterior MeasureTheory.volume :=
      (herr K hK).norm
    have hprod_int : IntegrableOn (fun x ↦ |u x - u_h x| * |G (x_obs i - x)|)
        K.closedInterior MeasureTheory.volume := by
      refine (hf_abs.mul_const B).mono'
        (hf_abs.aestronglyMeasurable.mul (hG_cont.continuousOn.aestronglyMeasurable hK_meas))
        ((MeasureTheory.ae_restrict_iff' hK_meas).mpr
          (Filter.Eventually.of_forall fun x hx ↦ ?_))
      rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_abs]
      exact mul_le_mul_of_nonneg_left
        (by simpa [Real.norm_eq_abs, abs_abs] using hB x hx) (abs_nonneg _)
    have hconst_int : IntegrableOn
        (fun x ↦ |u x - u_h x| * |G (x_obs i - FiniteElement.simplexBarycenter K)|)
        K.closedInterior MeasureTheory.volume :=
      hf_abs.mul_const _
    rw [mul_comm |G (x_obs i - FiniteElement.simplexBarycenter K)|,
      ← MeasureTheory.integral_mul_const, ← MeasureTheory.integral_sub hprod_int hconst_int]
    have hdiff_int : IntegrableOn
        (fun x ↦ |u x - u_h x| * |G (x_obs i - x)| -
          |u x - u_h x| * |G (x_obs i - FiniteElement.simplexBarycenter K)|)
        K.closedInterior MeasureTheory.volume :=
      hprod_int.sub hconst_int
    refine abs_integral_le_integral_abs.trans ?_
    rw [← mul_assoc, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_mono_on hdiff_int.abs
      (hf_abs.const_mul ((L : ℝ) * Metric.diam K.closedInterior)) hK_meas fun x hx ↦ ?_
    rw [← mul_sub, abs_mul, abs_abs, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have h1 := abs_abs_sub_abs_le_abs_sub (G (x_obs i - x))
      (G (x_obs i - FiniteElement.simplexBarycenter K))
    have h2 : |G (x_obs i - x) - G (x_obs i - FiniteElement.simplexBarycenter K)| ≤
        (L : ℝ) * dist (x_obs i - x) (x_obs i - FiniteElement.simplexBarycenter K) := by
      simpa [Real.dist_eq] using hG.dist_le_mul (x_obs i - x)
        (x_obs i - FiniteElement.simplexBarycenter K)
    have h3 : dist (x_obs i - x) (x_obs i - FiniteElement.simplexBarycenter K) ≤
        Metric.diam K.closedInterior := by
      rw [dist_sub_left, dist_comm]
      exact Metric.dist_le_diam_of_mem (FiniteElement.isBounded_closedInterior K) hbary_mem hx
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 L.coe_nonneg))
  calc
    abs (∑ i : Fin N_y,
        ((∑ K ∈ mesh, ∫ x in K.closedInterior, |u x - u_h x| * |G (x_obs i - x)|) -
          ∑ K ∈ mesh, |G (x_obs i - FiniteElement.simplexBarycenter K)| *
            ∫ x in K.closedInterior, |u x - u_h x|))
      ≤ ∑ i : Fin N_y,
          abs ((∑ K ∈ mesh, ∫ x in K.closedInterior, |u x - u_h x| * |G (x_obs i - x)|) -
            ∑ K ∈ mesh, |G (x_obs i - FiniteElement.simplexBarycenter K)| *
              ∫ x in K.closedInterior, |u x - u_h x|) :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin N_y, (L : ℝ) * ∑ K ∈ mesh,
          Metric.diam K.closedInterior * ∫ x in K.closedInterior, |u x - u_h x| :=
        Finset.sum_le_sum fun i _ ↦ hobs i
    _ = (N_y : ℝ) * (L : ℝ) * ∑ K ∈ mesh,
          Metric.diam K.closedInterior * ∫ x in K.closedInterior, |u x - u_h x| := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- Elementwise $L^1$--$L^2$ Cauchy--Schwarz inequality over any finite-measure set $s$:
$$\int_s |f(x)|\,d\mu \le \mu(s)^{1/2} \left(\int_s f(x)^2\,d\mu\right)^{1/2}.$$ -/
theorem setIntegral_abs_le_sqrt_volume_mul_sqrt_sq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {s : Set X} (hμs : μ s < ⊤)
    {f : X → ℝ} (hf : MemLp f 2 (μ.restrict s)) :
    ∫ x in s, |f x| ∂μ ≤ Real.sqrt (μ s).toReal * Real.sqrt (∫ x in s, (f x) ^ 2 ∂μ) := by
  have : IsFiniteMeasure (μ.restrict s) := ⟨by simp [hμs]⟩
  have hf_abs : IntegrableOn (fun x ↦ |f x|) s μ := (hf.integrable one_le_two).norm
  have hf_sq : IntegrableOn (fun x ↦ (f x) ^ 2) s μ := hf.integrable_sq
  let V : ℝ := (μ s).toReal
  let I₁ : ℝ := ∫ x in s, |f x| ∂μ
  let I₂ : ℝ := ∫ x in s, (f x) ^ 2 ∂μ
  have hI₁_nn : 0 ≤ I₁ := MeasureTheory.integral_nonneg fun x ↦ abs_nonneg (f x)
  by_cases hV : V = 0
  · have hμ0 : μ s = 0 := by
      rcases (ENNReal.toReal_eq_zero_iff (μ s)).mp hV with h0 | htop
      · exact h0
      · exact (hμs.ne htop).elim
    have hI₁_zero : I₁ = 0 := by
      dsimp [I₁]
      rw [MeasureTheory.Measure.restrict_eq_zero.mpr hμ0, MeasureTheory.integral_zero_measure]
    change I₁ ≤ Real.sqrt V * Real.sqrt I₂
    rw [hI₁_zero, hV, Real.sqrt_zero, zero_mul]
  · have hV_pos : 0 < V := ENNReal.toReal_nonneg.lt_of_ne' hV
    let c : ℝ := I₁ / V
    have hquad_nn : 0 ≤ ∫ x in s, ((f x) ^ 2 - 2 * c * |f x| + c ^ 2) ∂μ := by
      refine MeasureTheory.integral_nonneg fun x ↦ ?_
      have heq : (f x) ^ 2 - 2 * c * |f x| + c ^ 2 = (|f x| - c) ^ 2 := by
        rw [← sq_abs (f x)]; ring
      rw [heq]; exact sq_nonneg _
    have hc_int : IntegrableOn (fun _ ↦ c ^ 2) s μ := integrableOn_const hμs.ne
    have hsub_int : IntegrableOn (fun x ↦ (f x) ^ 2 - 2 * c * |f x|) s μ :=
      hf_sq.sub (hf_abs.const_mul (2 * c))
    have hquad_eq : ∫ x in s, ((f x) ^ 2 - 2 * c * |f x| + c ^ 2) ∂μ =
        I₂ - 2 * c * I₁ + V * c ^ 2 := by
      rw [MeasureTheory.integral_add hsub_int hc_int,
        MeasureTheory.integral_sub hf_sq (hf_abs.const_mul (2 * c)),
        MeasureTheory.integral_const_mul, MeasureTheory.setIntegral_const, smul_eq_mul,
        MeasureTheory.measureReal_def]
    rw [hquad_eq] at hquad_nn
    have hsq_le : I₁ ^ 2 ≤ V * I₂ := by
      have hsub : I₂ - 2 * c * I₁ + V * c ^ 2 = I₂ - I₁ ^ 2 / V := by
        dsimp [c]; field_simp [hV_pos.ne']; ring
      rw [hsub, sub_nonneg, div_le_iff₀ hV_pos] at hquad_nn
      linarith
    change I₁ ≤ Real.sqrt V * Real.sqrt I₂
    calc
      I₁ = Real.sqrt (I₁ ^ 2) := (Real.sqrt_sq hI₁_nn).symm
      _ ≤ Real.sqrt (V * I₂) := Real.sqrt_le_sqrt hsq_le
      _ = Real.sqrt V * Real.sqrt I₂ := Real.sqrt_mul hV_pos.le I₂

/-- Cauchy--Schwarz bound along the nonlocal error chain:
`nonlocalCentroidError mesh G x_obs u u_h ≤ nonlocalL2ErrorSum mesh G x_obs u u_h`. -/
theorem nonlocalCentroidError_le_nonlocalL2ErrorSum {d N_y : ℕ}
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (x_obs : Fin N_y → EuclideanSpace ℝ (Fin d))
    {u u_h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hL2 : ∀ K ∈ mesh, MemLp (fun x ↦ u x - u_h x) 2
      (MeasureTheory.volume.restrict K.closedInterior)) :
    nonlocalCentroidError mesh G x_obs u u_h ≤ nonlocalL2ErrorSum mesh G x_obs u u_h := by
  rw [nonlocalCentroidError_eq_sum_kernelAbsSum, nonlocalL2ErrorSum_def]
  refine Finset.sum_le_sum fun K hK ↦ ?_
  refine mul_le_mul_of_nonneg_right ?_
    (nonlocalKernelAbsSum_nonneg G x_obs (FiniteElement.simplexBarycenter K))
  exact setIntegral_abs_le_sqrt_volume_mul_sqrt_sq
    (FiniteElement.isCompact_closedInterior K).measure_lt_top (hL2 K hK)

/-- Regularized nonlocal observation auxiliary matrix on element $K$:
$$A_K = I + \alpha_h^{-1} G_{\mathrm{sum}}\,|H_K|,$$
where $G_{\mathrm{sum}} = \sum_{i=1}^{N_y} |G(\hat{x}_i - x_K)|$. -/
noncomputable def nonlocalAuxMatrix {d : ℕ} (α_h : ℝ)
    (H_K : Matrix (Fin d) (Fin d) ℝ) (G_sum : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  1 + (α_h⁻¹ * G_sum) • symmMatrixAbs H_K

theorem nonlocalAuxMatrix_def {d : ℕ} (α_h : ℝ)
    (H_K : Matrix (Fin d) (Fin d) ℝ) (G_sum : ℝ) :
    nonlocalAuxMatrix α_h H_K G_sum = 1 + (α_h⁻¹ * G_sum) • symmMatrixAbs H_K := by
  rfl

@[simp, grind =]
theorem nonlocalAuxMatrix_apply {d : ℕ} (α_h : ℝ)
    (H_K : Matrix (Fin d) (Fin d) ℝ) (G_sum : ℝ) (i j : Fin d) :
    nonlocalAuxMatrix α_h H_K G_sum i j =
      (if i = j then 1 else 0) + α_h⁻¹ * G_sum * symmMatrixAbs H_K i j := by
  simp [nonlocalAuxMatrix_def, Matrix.one_apply]

/-- For $\alpha_h > 0$ and $G_{\mathrm{sum}} \ge 0$, `nonlocalAuxMatrix α_h H_K G_sum` is symmetric
positive definite. -/
theorem posDef_nonlocalAuxMatrix {d : ℕ} {α_h G_sum : ℝ} (hα : 0 < α_h) (hG : 0 ≤ G_sum)
    (H_K : Matrix (Fin d) (Fin d) ℝ) :
    (nonlocalAuxMatrix α_h H_K G_sum).PosDef := by
  rw [nonlocalAuxMatrix_def]
  exact Matrix.PosDef.one.add_posSemidef
    ((posSemidef_symmMatrixAbs H_K).smul (mul_nonneg (inv_nonneg.mpr hα.le) hG))

/-- `nonlocalAuxMatrix α_h H_K G_sum` is symmetric for all parameters $\alpha_h, G_{\mathrm{sum}}$
and matrices $H_K$. -/
theorem isSymm_nonlocalAuxMatrix {d : ℕ} (α_h : ℝ)
    (H_K : Matrix (Fin d) (Fin d) ℝ) (G_sum : ℝ) :
    (nonlocalAuxMatrix α_h H_K G_sum).IsSymm := by
  rw [nonlocalAuxMatrix_def]
  exact Matrix.isSymm_one.add ((isSymm_symmMatrixAbs H_K).smul _)

/-- For $\alpha_h > 0$ and $G_{\mathrm{sum}} \ge 0$, $\det(A_K) \ge 1$. -/
theorem one_le_det_nonlocalAuxMatrix {d : ℕ} {α_h G_sum : ℝ} (hα : 0 < α_h) (hG : 0 ≤ G_sum)
    (H_K : Matrix (Fin d) (Fin d) ℝ) :
    1 ≤ (nonlocalAuxMatrix α_h H_K G_sum).det := by
  let S : Matrix (Fin d) (Fin d) ℝ := (α_h⁻¹ * G_sum) • symmMatrixAbs H_K
  have hS : S.PosSemidef :=
    (posSemidef_symmMatrixAbs H_K).smul (mul_nonneg (inv_nonneg.mpr hα.le) hG)
  let hSh := hS.isHermitian
  let U : Matrix (Fin d) (Fin d) ℝ := (hSh.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  let lam := hSh.eigenvalues
  have hU : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hSh.eigenvectorUnitary
  have hspec : S = U * Matrix.diagonal lam * Uᵀ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using hSh.spectral_theorem
  have h1S : 1 + S = U * Matrix.diagonal (fun i ↦ 1 + lam i) * Uᵀ := by
    have hdiag : (1 : Matrix (Fin d) (Fin d) ℝ) + Matrix.diagonal lam =
        Matrix.diagonal (fun i ↦ 1 + lam i) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [← hdiag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hU, ← hspec]
  have hUdet : U.det * Uᵀ.det = 1 := by rw [← Matrix.det_mul, hU, Matrix.det_one]
  rw [nonlocalAuxMatrix_def]
  change 1 ≤ (1 + S).det
  rw [h1S, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  have hprod : (1 : ℝ) ≤ ∏ i : Fin d, (1 + lam i) :=
    Finset.one_le_prod₀ fun i _ ↦ le_add_of_nonneg_right (hS.eigenvalues_nonneg i)
  calc
    (1 : ℝ) ≤ ∏ i : Fin d, (1 + lam i) := hprod
    _ = (U.det * Uᵀ.det) * ∏ i : Fin d, (1 + lam i) := by rw [hUdet, one_mul]
    _ = U.det * (∏ i : Fin d, (1 + lam i)) * Uᵀ.det := by ring

/-- Regularized trace bound on the centroid-approximated nonlocal interpolation error: if
$u \in C^2(\mathbb{R}^d)$, $u_h$ agrees on each mesh element $K$ with `simplexP1Interp K u`, and on
each $K$ the symmetric matrix $H_K$ bounds the second derivative up to factor $C \ge 0$, then for
every $\alpha_h > 0$,
$$\mathrm{nonlocalCentroidError} \le C \alpha_h \sum_{K \in \mathcal{T}_h}
  |K|\,\mathrm{tr}\!\left((F_K')^{\mathsf{T}} A_K F_K'\right).$$ -/
theorem nonlocalCentroidError_le_regularizedTraceSum {d N_y : ℕ}
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (x_obs : Fin N_y → EuclideanSpace ℝ (Fin d))
    {u u_h : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u)
    (hu_h : ∀ K ∈ mesh, Set.EqOn u_h (simplexP1Interp K u) K.closedInterior)
    {C α_h : ℝ} (hC : 0 ≤ C) (hα : 0 < α_h)
    {H : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d → Matrix (Fin d) (Fin d) ℝ}
    (hH_symm : ∀ K ∈ mesh, (H K).IsSymm)
    (hH_bound : ∀ K ∈ mesh, ∀ y ∈ K.closedInterior, ∀ v : EuclideanSpace ℝ (Fin d),
      |fderiv ℝ (fderiv ℝ u) y v v| ≤ C * |dotProduct v.ofLp (H K *ᵥ v.ofLp)|) :
    nonlocalCentroidError mesh G x_obs u u_h ≤
      C * α_h * ∑ K ∈ mesh, (MeasureTheory.volume K.closedInterior).toReal *
        ((simplexJacobianMatrix K)ᵀ *
          nonlocalAuxMatrix α_h (H K)
            (nonlocalKernelAbsSum G x_obs (FiniteElement.simplexBarycenter K)) *
          simplexJacobianMatrix K).trace := by
  have hL2 : ∀ K ∈ mesh, MemLp (fun x ↦ u x - u_h x) 2
      (MeasureTheory.volume.restrict K.closedInterior) := fun K hK ↦ by
    have hK_comp := FiniteElement.isCompact_closedInterior K
    have hK_meas := (FiniteElement.isClosed_closedInterior K).measurableSet
    have : IsFiniteMeasure (MeasureTheory.volume.restrict K.closedInterior) :=
      ⟨by simp [hK_comp.measure_lt_top]⟩
    have hcont : Continuous (fun x ↦ u x - simplexP1Interp K u x) :=
      hu.continuous.sub (continuous_simplexP1Interp K u)
    obtain ⟨B, hB⟩ := hK_comp.exists_bound_of_continuousOn hcont.continuousOn
    have hmem_p1 : MemLp (fun x ↦ u x - simplexP1Interp K u x) 2
        (MeasureTheory.volume.restrict K.closedInterior) :=
      (memLp_top_of_bound (hcont.continuousOn.aestronglyMeasurable hK_meas) B
        ((MeasureTheory.ae_restrict_iff' hK_meas).mpr
          (Filter.Eventually.of_forall hB))).mono_exponent le_top
    refine hmem_p1.ae_eq ((MeasureTheory.ae_restrict_iff' hK_meas).mpr
      (Filter.Eventually.of_forall fun x hx ↦ ?_))
    dsimp; rw [hu_h K hK hx]
  refine (nonlocalCentroidError_le_nonlocalL2ErrorSum mesh G x_obs hL2).trans ?_
  rw [nonlocalL2ErrorSum_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun K hK ↦ ?_
  let F_K := simplexJacobianMatrix K
  let G_K := nonlocalKernelAbsSum G x_obs (FiniteElement.simplexBarycenter K)
  let vol_K := (MeasureTheory.volume K.closedInterior).toReal
  have hG_nn : 0 ≤ G_K := nonlocalKernelAbsSum_nonneg G x_obs _
  have hvol_nn : 0 ≤ vol_K := ENNReal.toReal_nonneg
  have hsq_eq : ∫ x in K.closedInterior, (u x - u_h x) ^ 2 =
      ∫ x in K.closedInterior, (u x - simplexP1Interp K u x) ^ 2 :=
    MeasureTheory.setIntegral_congr_fun (FiniteElement.isClosed_closedInterior K).measurableSet
      fun x hx ↦ by simp only [hu_h K hK hx]
  let P_K : Matrix (Fin d) (Fin d) ℝ := C • symmMatrixAbs (H K)
  have hP_psd : P_K.PosSemidef := (posSemidef_symmMatrixAbs (H K)).smul hC
  have hP_bnd : ∀ y ∈ K.closedInterior, ∀ v : EuclideanSpace ℝ (Fin d),
      |fderiv ℝ (fderiv ℝ u) y v v| ≤ dotProduct v.ofLp (P_K *ᵥ v.ofLp) := fun y hy v ↦ by
    have h1 := hH_bound K hK y hy v
    have h2 := mul_le_mul_of_nonneg_left
      (abs_dotProduct_mulVec_le_symmMatrixAbs (hH_symm K hK) v.ofLp) hC
    simpa [P_K, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using h1.trans h2
  have hinterp := sqrt_setIntegral_sub_simplexP1Interp_sq_le K hu hP_psd hP_bnd
  have hP_tr : (F_Kᵀ * P_K * F_K).trace = C * (F_Kᵀ * symmMatrixAbs (H K) * F_K).trace := by
    simp [P_K, Matrix.trace_smul, smul_eq_mul]
  rw [← hsq_eq] at hinterp
  change Real.sqrt vol_K * Real.sqrt (∫ x in K.closedInterior, (u x - u_h x) ^ 2) * G_K ≤
    C * α_h * (vol_K * (F_Kᵀ * nonlocalAuxMatrix α_h (H K) G_K * F_K).trace)
  have hlhs_le : Real.sqrt vol_K * Real.sqrt (∫ x in K.closedInterior, (u x - u_h x) ^ 2) * G_K ≤
      C * vol_K * (G_K * (F_Kᵀ * symmMatrixAbs (H K) * F_K).trace) := by
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hinterp (Real.sqrt_nonneg vol_K)) hG_nn
    change Real.sqrt vol_K * Real.sqrt (∫ x in K.closedInterior, (u x - u_h x) ^ 2) * G_K ≤
      Real.sqrt vol_K * (Real.sqrt vol_K * (F_Kᵀ * P_K * F_K).trace) * G_K at hm
    rw [hP_tr] at hm
    have hid : Real.sqrt vol_K *
        (Real.sqrt vol_K * (C * (F_Kᵀ * symmMatrixAbs (H K) * F_K).trace)) * G_K =
        C * (Real.sqrt vol_K * Real.sqrt vol_K) *
          (G_K * (F_Kᵀ * symmMatrixAbs (H K) * F_K).trace) := by ring
    rw [hid, Real.mul_self_sqrt hvol_nn] at hm
    exact hm
  have hFTF_nn : 0 ≤ (F_Kᵀ * F_K).trace := by
    have hpsd := Matrix.posSemidef_conjTranspose_mul_self F_K
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hpsd
    rw [show (F_Kᵀ * F_K).trace = ∑ i, hpsd.isHermitian.eigenvalues i by
      simpa using hpsd.isHermitian.trace_eq_sum_eigenvalues]
    exact Finset.sum_nonneg fun i _ ↦ hpsd.eigenvalues_nonneg i
  have htr_aux : (F_Kᵀ * nonlocalAuxMatrix α_h (H K) G_K * F_K).trace =
      (F_Kᵀ * F_K).trace + α_h⁻¹ * G_K * (F_Kᵀ * symmMatrixAbs (H K) * F_K).trace := by
    rw [nonlocalAuxMatrix_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  have hscale : C * vol_K * (G_K * (F_Kᵀ * symmMatrixAbs (H K) * F_K).trace) =
      C * α_h * (vol_K * (α_h⁻¹ * G_K * (F_Kᵀ * symmMatrixAbs (H K) * F_K).trace)) := by
    field_simp [hα.ne']
  refine hlhs_le.trans ?_
  rw [hscale, htr_aux]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hvol_nn) (mul_nonneg hC hα.le)
  linarith

/-- Goal-oriented metric normalization map sending an SPD auxiliary matrix $A_K$ to
$$\mathbb{M}_K = \det(A_K)^{-\frac{1}{d+2}} A_K.$$ -/
noncomputable def nonlocalGoalMetricFromAux {d : ℕ}
    (A_K : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (A_K.det ^ (-(1 : ℝ) / ((d : ℝ) + 2))) • A_K

theorem nonlocalGoalMetricFromAux_def {d : ℕ}
    (A_K : Matrix (Fin d) (Fin d) ℝ) :
    nonlocalGoalMetricFromAux A_K = (A_K.det ^ (-(1 : ℝ) / ((d : ℝ) + 2))) • A_K := by
  rfl

@[simp, grind =]
theorem nonlocalGoalMetricFromAux_apply {d : ℕ}
    (A_K : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    nonlocalGoalMetricFromAux A_K i j = (A_K.det ^ (-(1 : ℝ) / ((d : ℝ) + 2))) * A_K i j := by
  rfl

/-- Goal-oriented nonlocal observation metric tensor on element $K$:
$$\mathbb{M}_K = \det(A_K)^{-\frac{1}{d+2}} A_K, \qquad
  A_K = I + \alpha_h^{-1} G_{\mathrm{sum}}\,|H_K|.$$ -/
noncomputable def nonlocalGoalMetricTensor {d : ℕ} (α_h : ℝ)
    (H_K : Matrix (Fin d) (Fin d) ℝ) (G_sum : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  nonlocalGoalMetricFromAux (nonlocalAuxMatrix α_h H_K G_sum)

theorem nonlocalGoalMetricTensor_def {d : ℕ} (α_h : ℝ)
    (H_K : Matrix (Fin d) (Fin d) ℝ) (G_sum : ℝ) :
    nonlocalGoalMetricTensor α_h H_K G_sum =
      nonlocalGoalMetricFromAux (nonlocalAuxMatrix α_h H_K G_sum) := by
  rfl

/-- `nonlocalGoalMetricFromAux` preserves positive definiteness. -/
theorem posDef_nonlocalGoalMetricFromAux {d : ℕ} {A_K : Matrix (Fin d) (Fin d) ℝ}
    (hA : A_K.PosDef) :
    (nonlocalGoalMetricFromAux A_K).PosDef := by
  exact hA.smul (Real.rpow_pos_of_pos hA.det_pos _)

/-- `nonlocalGoalMetricFromAux` preserves symmetry. -/
theorem isSymm_nonlocalGoalMetricFromAux {d : ℕ} {A_K : Matrix (Fin d) (Fin d) ℝ}
    (hA : A_K.IsSymm) :
    (nonlocalGoalMetricFromAux A_K).IsSymm := by
  exact hA.smul _

/-- For $\alpha_h > 0$ and $G_{\mathrm{sum}} \ge 0$, `nonlocalGoalMetricTensor α_h H_K G_sum` is
symmetric positive definite. -/
theorem posDef_nonlocalGoalMetricTensor {d : ℕ} {α_h G_sum : ℝ} (hα : 0 < α_h) (hG : 0 ≤ G_sum)
    (H_K : Matrix (Fin d) (Fin d) ℝ) :
    (nonlocalGoalMetricTensor α_h H_K G_sum).PosDef := by
  exact posDef_nonlocalGoalMetricFromAux (posDef_nonlocalAuxMatrix hα hG H_K)

/-- `nonlocalGoalMetricTensor` is symmetric for all parameters $\alpha_h, G_{\mathrm{sum}}$ and
matrices $H_K$. -/
theorem isSymm_nonlocalGoalMetricTensor {d : ℕ} (α_h : ℝ)
    (H_K : Matrix (Fin d) (Fin d) ℝ) (G_sum : ℝ) :
    (nonlocalGoalMetricTensor α_h H_K G_sum).IsSymm := by
  exact isSymm_nonlocalGoalMetricFromAux (isSymm_nonlocalAuxMatrix α_h H_K G_sum)

/-- Exact determinant formula for `nonlocalGoalMetricFromAux`: for any SPD matrix $A_K$,
$\det(\mathbb{M}_K) = \det(A_K)^{\frac{2}{d+2}}$. -/
theorem det_nonlocalGoalMetricFromAux {d : ℕ} {A_K : Matrix (Fin d) (Fin d) ℝ}
    (hA : A_K.PosDef) :
    (nonlocalGoalMetricFromAux A_K).det = A_K.det ^ ((2 : ℝ) / ((d : ℝ) + 2)) := by
  have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
  rw [nonlocalGoalMetricFromAux_def, Matrix.det_smul, Fintype.card_fin,
    ← Real.rpow_natCast (A_K.det ^ (-(1 : ℝ) / ((d : ℝ) + 2))) d,
    ← Real.rpow_mul hA.det_pos.le]
  nth_rw 2 [← Real.rpow_one A_K.det]
  rw [← Real.rpow_add hA.det_pos]
  congr 1; field_simp [hd2]; ring

/-- For $\alpha_h > 0$ and $G_{\mathrm{sum}} \ge 0$, $\det(\mathbb{M}_K) \ge 1$. -/
theorem one_le_det_nonlocalGoalMetricTensor {d : ℕ} {α_h G_sum : ℝ} (hα : 0 < α_h)
    (hG : 0 ≤ G_sum) (H_K : Matrix (Fin d) (Fin d) ℝ) :
    1 ≤ (nonlocalGoalMetricTensor α_h H_K G_sum).det := by
  rw [nonlocalGoalMetricTensor_def,
    det_nonlocalGoalMetricFromAux (posDef_nonlocalAuxMatrix hα hG H_K)]
  exact Real.one_le_rpow (one_le_det_nonlocalAuxMatrix hα hG H_K) (by positivity)

/-- When the element Hessian vanishes, `nonlocalGoalMetricTensor` reduces to the identity matrix. -/
@[simp, grind =]
theorem nonlocalGoalMetricTensor_zero_hessian {d : ℕ} (α_h G_sum : ℝ) :
    nonlocalGoalMetricTensor α_h (0 : Matrix (Fin d) (Fin d) ℝ) G_sum = 1 := by
  simp [nonlocalGoalMetricTensor_def, nonlocalGoalMetricFromAux_def, nonlocalAuxMatrix_def]

/-- When the nonlocal kernel sum vanishes, `nonlocalGoalMetricTensor` reduces to the identity
matrix. -/
@[simp, grind =]
theorem nonlocalGoalMetricTensor_zero_kernel {d : ℕ} (α_h : ℝ)
    (H_K : Matrix (Fin d) (Fin d) ℝ) :
    nonlocalGoalMetricTensor α_h H_K 0 = 1 := by
  simp [nonlocalGoalMetricTensor_def, nonlocalGoalMetricFromAux_def, nonlocalAuxMatrix_def]

/-! ### 2. Repaired Exponent $\beta = 2/d$, 1D Counterexample, and Variational Optimality -/

/-- Repaired variational exponent $\beta = 2 / d$ matching $|K|^{1 + 2/d}\det(A_K)^{1/d}$ in every
spatial dimension $d \ge 1$. -/
noncomputable def appendixARepairedBeta (d : ℕ) : ℝ :=
  2 / (d : ℝ)

theorem appendixARepairedBeta_def (d : ℕ) :
    appendixARepairedBeta d = 2 / (d : ℝ) := by
  rfl

/-- Literal exponent $d / 2$ written in the intermediate algebra before the metric normalization
formula. -/
noncomputable def appendixAPaperLiteralBeta (d : ℕ) : ℝ :=
  (d : ℝ) / 2

theorem appendixAPaperLiteralBeta_def (d : ℕ) :
    appendixAPaperLiteralBeta d = (d : ℝ) / 2 := by
  rfl

/-- Under `β = appendixARepairedBeta d = 2 / d` and `M_K = nonlocalGoalMetricFromAux A_K`, all
three variational exponent-matching identities hold in every spatial dimension $d \ge 1$:
$|K|^{1+\beta} = |K|^{1+2/d}$, $\det(\mathbb{M}_K)^{(1+\beta)/2} = \det(A_K)^{1/d}$, and
$(|K|\sqrt{\det(\mathbb{M}_K)})^{1+\beta} = |K|^{1+2/d}\det(A_K)^{1/d}$. -/
theorem repaired_appendixA_exponent_matching {d : ℕ} [NeZero d]
    {vol_K : ℝ} (hvol : 0 < vol_K) {A_K : Matrix (Fin d) (Fin d) ℝ} (hA : A_K.PosDef) :
    let β := appendixARepairedBeta d
    let M_K := nonlocalGoalMetricFromAux A_K
    vol_K ^ (1 + β) = vol_K ^ (1 + 2 / (d : ℝ)) ∧
      M_K.det ^ ((1 + β) / 2) = A_K.det ^ (1 / (d : ℝ)) ∧
      (vol_K * Real.sqrt M_K.det) ^ (1 + β) =
        vol_K ^ (1 + 2 / (d : ℝ)) * A_K.det ^ (1 / (d : ℝ)) := by
  dsimp only
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hd2 : (d : ℝ) + 2 ≠ 0 := by
    have : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d); positivity
  have hdet_match : (nonlocalGoalMetricFromAux A_K).det ^ ((1 + appendixARepairedBeta d) / 2) =
      A_K.det ^ (1 / (d : ℝ)) := by
    rw [det_nonlocalGoalMetricFromAux hA, appendixARepairedBeta_def, ← Real.rpow_mul hA.det_pos.le]
    congr 1; field_simp [hd, hd2]
  have hM_pos : 0 < (nonlocalGoalMetricFromAux A_K).det :=
    (posDef_nonlocalGoalMetricFromAux hA).det_pos
  refine ⟨by rw [appendixARepairedBeta_def], hdet_match, ?_⟩
  rw [Real.mul_rpow hvol.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
    ← Real.rpow_mul hM_pos.le,
    show (1 / 2 : ℝ) * (1 + appendixARepairedBeta d) = (1 + appendixARepairedBeta d) / 2 by ring,
    hdet_match, appendixARepairedBeta_def]

/-- For $d \ge 1$, the literal value $d / 2$ coincides with the repaired exponent $2 / d$ if and
only if $d = 2$. -/
theorem appendixAPaperLiteralBeta_eq_iff_dim_two {d : ℕ} [NeZero d] :
    appendixAPaperLiteralBeta d = appendixARepairedBeta d ↔ d = 2 := by
  rw [appendixAPaperLiteralBeta_def, appendixARepairedBeta_def]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  constructor
  · intro h
    have hsq : (d : ℝ) * (d : ℝ) = 4 := by field_simp [hd_pos.ne'] at h; linarith
    have hd2 : (d : ℝ) = 2 := by nlinarith
    exact_mod_cast hd2
  · rintro rfl; norm_num

/-- Genuine 1D counterexample (`d = 1`) on the conforming singleton mesh `{K}` of `[0, 1/2]`
(`|K| = 1 / 2`), normalized 1D Gaussian kernel `gaussianKernel 1` (`δ = 1`), observation point
`x_obs = 0`, exact quadratic Hessian `H_K = [2]` of `u(x) = x_0^2`, and regularization `α_h = 1`,
showing that `appendixAPaperLiteralBeta 1` violates both volume and determinant exponent-matching
relations while satisfying every standing assumption of the paper. -/
theorem not_appendixA_paperBeta_matching_dim1 :
    let φ : EuclideanSpace ℝ (Fin 1) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 1) :=
      FiniteElement.homothetyAffineEquiv 0 (one_half_pos.ne' : (1 / 2 : ℝ) ≠ 0)
    let K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 1)) 1 :=
      (FiniteElement.refSimplex 1).map φ.toAffineMap φ.injective
    let vol_K : ℝ := (MeasureTheory.volume K.closedInterior).toReal
    let x_obs : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let G_sum : ℝ :=
      nonlocalKernelAbsSum (gaussianKernel 1) x_obs (FiniteElement.simplexBarycenter K)
    let H_K : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
    let A_K : Matrix (Fin 1) (Fin 1) ℝ := nonlocalAuxMatrix 1 H_K G_sum
    let M_K : Matrix (Fin 1) (Fin 1) ℝ := nonlocalGoalMetricTensor 1 H_K G_sum
    FiniteElement.IsConformingMesh (interior K.closedInterior) {K}
        (Metric.diam K.closedInterior / FiniteElement.simplexInradius K) 1 ∧
      A_K.PosDef ∧ M_K.PosDef ∧ 0 < vol_K ∧
      vol_K ^ (1 + appendixAPaperLiteralBeta 1) ≠ vol_K ^ (1 + 2 / (1 : ℝ)) ∧
      M_K.det ^ ((1 + appendixAPaperLiteralBeta 1) / 2) ≠ A_K.det ^ (1 / (1 : ℝ)) := by
  intro φ K vol_K x_obs G_sum H_K A_K M_K
  have hmesh := FiniteElement.isConformingMesh_singleton K
  have hG_pos : 0 < G_sum := by
    dsimp [G_sum]
    rw [nonlocalKernelAbsSum_def, Fin.sum_univ_one]
    exact abs_pos.mpr (gaussianKernel_pos zero_lt_one _).ne'
  have hA_pos : A_K.PosDef := posDef_nonlocalAuxMatrix zero_lt_one hG_pos.le H_K
  have hM_pos : M_K.PosDef := posDef_nonlocalGoalMetricTensor zero_lt_one hG_pos.le H_K
  have hK0 : K.points 0 = 0 := by
    simp [K, φ, FiniteElement.homothetyAffineEquiv_apply]
  have hK1 : K.points 1 = EuclideanSpace.single 0 (1 / 2 : ℝ) := by
    change φ ((FiniteElement.refSimplex 1).points ((0 : Fin 1).succ)) = _
    rw [FiniteElement.refSimplex_points_succ, FiniteElement.homothetyAffineEquiv_apply]
    ext r; fin_cases r; simp
  have hbary : ∀ (x : EuclideanSpace ℝ (Fin 1)) (i : Fin 2),
      FiniteElement.barycentricCoord K i x =
        (![1 - 2 * x.ofLp 0, 2 * x.ofLp 0] : Fin 2 → ℝ) i := fun x i ↦ by
    let w : Fin 2 → ℝ := ![1 - 2 * x.ofLp 0, 2 * x.ofLp 0]
    have hw : ∑ j : Fin 2, w j = 1 := by simp [Fin.sum_univ_two, w]
    have hx_aff : Finset.univ.affineCombination ℝ K.points w = x := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw, Fin.sum_univ_two]
      ext r; fin_cases r; simp [w, hK0, hK1]; ring
    have hm := Finset.univ.map_affineCombination K.points w hw (FiniteElement.barycentricCoord K i)
    rw [hx_aff, Finset.affineCombination_eq_linear_combination _ _ _ hw, Fin.sum_univ_two] at hm
    fin_cases i <;> simpa [w, FiniteElement.barycentricCoord_apply_vertex] using hm
  let e1 : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    ((MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm).trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he1_mp : MeasurePreserving e1 MeasureTheory.volume MeasureTheory.volume :=
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))
  have hset : K.closedInterior = e1 ⁻¹' Set.Icc (0 : ℝ) (1 / 2) := by
    ext x
    rw [FiniteElement.mem_closedInterior_iff_barycentricCoord_nonneg, Fin.forall_fin_two,
      hbary x 0, hbary x 1, Set.mem_preimage, Set.mem_Icc]
    have he1x : e1 x = x.ofLp 0 := rfl
    rw [he1x]
    dsimp
    constructor <;> intro h <;> constructor <;> linarith
  have hvol_eq : vol_K = 1 / 2 := by
    dsimp [vol_K]
    rw [hset, he1_mp.measure_preimage measurableSet_Icc.nullMeasurableSet, Real.volume_Icc]
    norm_num
  have hvol_pos : 0 < vol_K := by rw [hvol_eq]; norm_num
  have hvol_ne : vol_K ^ (1 + appendixAPaperLiteralBeta 1) ≠ vol_K ^ (1 + 2 / (1 : ℝ)) := by
    rw [hvol_eq, appendixAPaperLiteralBeta_def]
    have hlt := Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num : (1 : ℝ) + ((1 : ℕ) : ℝ) / 2 < 1 + 2 / (1 : ℝ))
    exact hlt.ne'
  have hH_psd : H_K.PosSemidef := by
    have hdiag : H_K = Matrix.diagonal (fun _ : Fin 1 ↦ (2 : ℝ)) := by
      ext i j; fin_cases i; fin_cases j; rfl
    rw [hdiag]
    exact Matrix.posSemidef_diagonal_iff.mpr fun _ ↦ by norm_num
  have hA_det_gt : 1 < A_K.det := by
    have hdet_eq : A_K.det = 1 + 2 * G_sum := by
      dsimp only [A_K]
      rw [Matrix.det_fin_one, nonlocalAuxMatrix_apply, symmMatrixAbs_eq_self_of_posSemidef hH_psd]
      have hH00 : H_K 0 0 = 2 := rfl
      rw [hH00]
      simp [mul_comm]
    linarith
  have hdet_ne : M_K.det ^ ((1 + appendixAPaperLiteralBeta 1) / 2) ≠ A_K.det ^ (1 / (1 : ℝ)) := by
    dsimp only [M_K]
    rw [nonlocalGoalMetricTensor_def, det_nonlocalGoalMetricFromAux hA_pos,
      appendixAPaperLiteralBeta_def, ← Real.rpow_mul hA_pos.det_pos.le]
    have hlt := Real.rpow_lt_rpow_of_exponent_lt hA_det_gt
      (by norm_num : ((2 : ℝ) / (((1 : ℕ) : ℝ) + 2)) * ((1 + ((1 : ℕ) : ℝ) / 2) / 2) <
        1 / (1 : ℝ))
    exact hlt.ne
  exact ⟨hmesh, hA_pos, hM_pos, hvol_pos, hvol_ne, hdet_ne⟩

/-- Helper: power-mean lower bound $\sigma^p / N^{p - 1} \le \sum_K w_K^p$ for $p > 1$ and positive
weights $w_K > 0$, with equality iff $w_K = \sigma / N$ for all $K$. -/
private theorem sum_rpow_ge_and_eq_iff_of_one_lt
    {ι : Type*} [Fintype ι] [Nonempty ι] {p : ℝ} (hp : 1 < p)
    {w : ι → ℝ} (hw : ∀ K, 0 < w K) :
    let σ := ∑ K : ι, w K
    let N := (Fintype.card ι : ℝ)
    σ ^ p / N ^ (p - 1) ≤ ∑ K : ι, w K ^ p ∧
      (σ ^ p / N ^ (p - 1) = ∑ K : ι, w K ^ p ↔ ∀ K : ι, w K = σ / N) := by
  dsimp only
  set σ : ℝ := ∑ K : ι, w K
  set N : ℝ := (Fintype.card ι : ℝ)
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hσ : 0 < σ := Finset.sum_pos (fun K _ ↦ hw K) Finset.univ_nonempty
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  set m : ℝ := σ / N
  have hm : 0 < m := div_pos hσ hN
  let wt : Fin 2 → ℝ := ![1 / p, 1 - 1 / p]
  have h1p_lt : 1 / p < 1 := (div_lt_one hp_pos).mpr hp
  have hwt_pos : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 < wt i := fun i _ ↦ by
    fin_cases i
    · exact div_pos one_pos hp_pos
    · exact sub_pos.mpr h1p_lt
  have hwt_sum : ∑ i ∈ (Finset.univ : Finset (Fin 2)), wt i = 1 := by
    simp [Fin.sum_univ_two, wt]
  have hterm : ∀ K : ι,
      w K * m ^ (p - 1) ≤ (1 / p) * w K ^ p + (1 - 1 / p) * m ^ p ∧
        (w K * m ^ (p - 1) = (1 / p) * w K ^ p + (1 - 1 / p) * m ^ p ↔ w K = m) := fun K ↦ by
    let z : Fin 2 → ℝ := ![w K ^ p, m ^ p]
    have hz_nn : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ z i := fun i _ ↦ by
      fin_cases i
      · exact (Real.rpow_pos_of_pos (hw K) p).le
      · exact (Real.rpow_pos_of_pos hm p).le
    have hgeom : ∏ i ∈ (Finset.univ : Finset (Fin 2)), z i ^ wt i = w K * m ^ (p - 1) := by
      rw [Fin.prod_univ_two]
      dsimp [z, wt]
      rw [← Real.rpow_mul (hw K).le, ← Real.rpow_mul hm.le,
        mul_one_div_cancel hp_pos.ne', Real.rpow_one,
        show p * (1 - 1 / p) = p - 1 by field_simp [hp_pos.ne']]
    have harith : ∑ i ∈ (Finset.univ : Finset (Fin 2)), wt i * z i =
        (1 / p) * w K ^ p + (1 - 1 / p) * m ^ p := by
      simp [Fin.sum_univ_two, z, wt]
    have hineq := Real.geom_mean_le_arith_mean_weighted Finset.univ wt z
      (fun i hi ↦ (hwt_pos i hi).le) hwt_sum hz_nn
    have heq := Real.geom_mean_eq_arith_mean_weighted_iff_of_pos Finset.univ wt z hwt_pos
      hwt_sum hz_nn
    rw [hgeom, harith] at hineq heq
    refine ⟨hineq, heq.trans ?_⟩
    constructor
    · intro hconst
      have h01 : w K ^ p = m ^ p := hconst 0 (Finset.mem_univ 0) 1 (Finset.mem_univ 1)
      exact Real.rpow_left_injOn hp_pos.ne' (hw K).le hm.le h01
    · intro hwm j _ k _
      dsimp [z]; rw [hwm]; fin_cases j <;> fin_cases k <;> rfl
  have hsum_le : ∑ K : ι, w K * m ^ (p - 1) ≤
      ∑ K : ι, ((1 / p) * w K ^ p + (1 - 1 / p) * m ^ p) :=
    Finset.sum_le_sum fun K _ ↦ (hterm K).1
  have hlhs_sum : ∑ K : ι, w K * m ^ (p - 1) = N * m ^ p := by
    rw [← Finset.sum_mul]
    have hσ_eq : (∑ K : ι, w K) = N * m := by change σ = N * m; dsimp [m]; field_simp [hN.ne']
    rw [hσ_eq, mul_assoc]
    congr 1; nth_rw 1 [← Real.rpow_one m]; rw [← Real.rpow_add hm]; ring_nf
  have hrhs_sum : ∑ K : ι, ((1 / p) * w K ^ p + (1 - 1 / p) * m ^ p) =
      (1 / p) * (∑ K : ι, w K ^ p) + (1 - 1 / p) * (N * m ^ p) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]; ring
  have hNmp_eq : σ ^ p / N ^ (p - 1) = N * m ^ p := by
    have hmp : m ^ p = σ ^ p * N ^ (-p) := by
      dsimp [m]
      rw [div_eq_mul_inv, Real.mul_rpow hσ.le (inv_nonneg.mpr hN.le), Real.inv_rpow hN.le,
        ← Real.rpow_neg hN.le]
    have hNpow : (N ^ (p - 1))⁻¹ = N * N ^ (-p) := by
      rw [← Real.rpow_neg hN.le]
      symm
      nth_rw 1 [← Real.rpow_one N]
      rw [← Real.rpow_add hN]
      congr 1; ring
    rw [div_eq_mul_inv, hNpow, hmp]
    ring
  rw [hlhs_sum, hrhs_sum] at hsum_le
  have h1p_pos : 0 < 1 / p := div_pos one_pos hp_pos
  have hmain_le : N * m ^ p ≤ ∑ K : ι, w K ^ p := by
    have hsub : (1 / p) * (N * m ^ p) ≤ (1 / p) * ∑ K : ι, w K ^ p := by linarith
    exact le_of_mul_le_mul_left hsub h1p_pos
  refine ⟨by rwa [hNmp_eq], ?_⟩
  rw [hNmp_eq]
  have heq_lin : N * m ^ p = ∑ K : ι, w K ^ p ↔
      N * m ^ p = (1 / p) * (∑ K : ι, w K ^ p) + (1 - 1 / p) * (N * m ^ p) := by
    constructor
    · intro h; rw [← h]; ring
    · intro h
      have hmul : (1 / p) * (N * m ^ p) = (1 / p) * ∑ K : ι, w K ^ p := by linarith
      exact mul_left_cancel₀ h1p_pos.ne' hmul
  have hsum_iff : N * m ^ p = (1 / p) * (∑ K : ι, w K ^ p) + (1 - 1 / p) * (N * m ^ p) ↔
      ∑ K : ι, w K * m ^ (p - 1) =
        ∑ K : ι, ((1 / p) * w K ^ p + (1 - 1 / p) * m ^ p) := by
    rw [hlhs_sum, hrhs_sum]
  rw [heq_lin, hsum_iff, Finset.sum_eq_sum_iff_of_le (fun K _ ↦ (hterm K).1)]
  simp only [Finset.mem_univ, forall_true_left]
  exact forall_congr' fun K ↦ (hterm K).2

/-- Sharp lower bound and global variational optimality characterization of the regularized
nonlocal trace functional: for any nonempty finite mesh with reference simplex volume
$v_{\mathrm{ref}} > 0$, orientation-preserving Jacobians ($\det F_K' > 0$), element volumes
$|K| = v_{\mathrm{ref}}\det F_K'$, and SPD matrices $A_K$, letting
$\mathbb{M}_K = \det(A_K)^{-1/(d+2)} A_K$, we have
$$d\,v_{\mathrm{ref}}^{-2/d}\,\frac{\sigma_h^{1 + 2/d}}{N^{2/d}} \le
  \sum_K |K|\,\mathrm{tr}\!\left((F_K')^{\mathsf{T}} A_K F_K'\right),$$
with equality if and only if the mesh satisfies both `IsEquidistributed vol M` and
`∀ K, IsElementDualAligned (F_jac K) (M K)`. -/
theorem nonlocalTraceBound_ge_and_eq_iff
    {ι : Type*} [Fintype ι] [Nonempty ι] {d : ℕ} [NeZero d]
    {v_ref : ℝ} (hv_ref : 0 < v_ref)
    {vol : ι → ℝ} {F_jac A : ι → Matrix (Fin d) (Fin d) ℝ}
    (hF_det : ∀ K, 0 < (F_jac K).det)
    (hvol : ∀ K, vol K = v_ref * (F_jac K).det)
    (hA : ∀ K, (A K).PosDef) :
    let M : ι → Matrix (Fin d) (Fin d) ℝ := fun K ↦ nonlocalGoalMetricFromAux (A K)
    (d : ℝ) * v_ref ^ (-(2 / (d : ℝ))) *
        (meshSigma vol M) ^ (1 + 2 / (d : ℝ)) / (Fintype.card ι : ℝ) ^ (2 / (d : ℝ)) ≤
      ∑ K : ι, vol K * ((F_jac K)ᵀ * A K * F_jac K).trace ∧
    ((d : ℝ) * v_ref ^ (-(2 / (d : ℝ))) *
        (meshSigma vol M) ^ (1 + 2 / (d : ℝ)) / (Fintype.card ι : ℝ) ^ (2 / (d : ℝ)) =
      ∑ K : ι, vol K * ((F_jac K)ᵀ * A K * F_jac K).trace ↔
      IsEquidistributed vol M ∧ ∀ K : ι, IsElementDualAligned (F_jac K) (M K)) := by
  dsimp only
  let M : ι → Matrix (Fin d) (Fin d) ℝ := fun K ↦ nonlocalGoalMetricFromAux (A K)
  let p : ℝ := 1 + 2 / (d : ℝ)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hp_gt : 1 < p := by dsimp [p]; linarith [div_pos two_pos hd_pos]
  have hvol_pos : ∀ K, 0 < vol K := fun K ↦ hvol K ▸ mul_pos hv_ref (hF_det K)
  have hM : ∀ K, (M K).PosDef := fun K ↦ posDef_nonlocalGoalMetricFromAux (hA K)
  let w : ι → ℝ := fun K ↦ vol K * Real.sqrt (M K).det
  have hw_pos : ∀ K, 0 < w K := fun K ↦ mul_pos (hvol_pos K) (Real.sqrt_pos.mpr (hM K).det_pos)
  let c₀ : ℝ := (d : ℝ) * v_ref ^ (-(2 / (d : ℝ)))
  have hc₀_pos : 0 < c₀ := mul_pos hd_pos (Real.rpow_pos_of_pos hv_ref _)
  have helem : ∀ K : ι,
      c₀ * w K ^ p ≤ vol K * ((F_jac K)ᵀ * A K * F_jac K).trace ∧
        (c₀ * w K ^ p = vol K * ((F_jac K)ᵀ * A K * F_jac K).trace ↔
          IsElementDualAligned (F_jac K) (M K)) := fun K ↦ by
    let C_K := (F_jac K)ᵀ * A K * F_jac K
    have hF_unit : IsUnit (F_jac K) := (F_jac K).isUnit_iff_isUnit_det.mpr (hF_det K).ne'.isUnit
    have hC_pos : C_K.PosDef := by
      simpa [C_K, Matrix.conjTranspose_eq_transpose_of_trivial] using
        (hA K).conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hF_unit)
    have hC_det : C_K.det ^ ((d : ℝ)⁻¹) =
        v_ref ^ (-(2 / (d : ℝ))) * (vol K) ^ (2 / (d : ℝ)) * (A K).det ^ (1 / (d : ℝ)) := by
      have hdet_mul : C_K.det = ((vol K / v_ref) ^ 2) * (A K).det := by
        have hF_eq : (F_jac K).det = vol K / v_ref := by rw [hvol K]; field_simp [hv_ref.ne']
        dsimp [C_K]
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hF_eq]; ring
      have hdiv_pos : 0 < vol K / v_ref := div_pos (hvol_pos K) hv_ref
      rw [hdet_mul, Real.mul_rpow (sq_nonneg _) (hA K).det_pos.le,
        ← Real.rpow_natCast (vol K / v_ref) 2, ← Real.rpow_mul hdiv_pos.le,
        show ((2 : ℕ) : ℝ) * (d : ℝ)⁻¹ = 2 / (d : ℝ) by push_cast; ring,
        div_eq_mul_inv (vol K) v_ref, Real.mul_rpow (hvol_pos K).le (inv_nonneg.mpr hv_ref.le),
        Real.inv_rpow hv_ref.le, ← Real.rpow_neg hv_ref.le, one_div]
      ring
    have hw_pow : w K ^ p = (vol K) ^ (1 + 2 / (d : ℝ)) * (A K).det ^ (1 / (d : ℝ)) := by
      simpa [w, M, p, appendixARepairedBeta_def] using
        (repaired_appendixA_exponent_matching (hvol_pos K) (hA K)).2.2
    have hlhs_id : c₀ * w K ^ p = vol K * ((d : ℝ) * C_K.det ^ ((d : ℝ)⁻¹)) := by
      have hv_comb : vol K * (vol K) ^ (2 / (d : ℝ)) = (vol K) ^ (1 + 2 / (d : ℝ)) := by
        nth_rw 1 [← Real.rpow_one (vol K)]; rw [← Real.rpow_add (hvol_pos K)]
      rw [hC_det, hw_pow]
      dsimp [c₀]
      calc
        (d : ℝ) * v_ref ^ (-(2 / (d : ℝ))) *
            ((vol K) ^ (1 + 2 / (d : ℝ)) * (A K).det ^ (1 / (d : ℝ)))
          = (d : ℝ) * v_ref ^ (-(2 / (d : ℝ))) *
              ((vol K * (vol K) ^ (2 / (d : ℝ))) * (A K).det ^ (1 / (d : ℝ))) := by rw [hv_comb]
        _ = vol K * ((d : ℝ) * (v_ref ^ (-(2 / (d : ℝ))) * (vol K) ^ (2 / (d : ℝ)) *
              (A K).det ^ (1 / (d : ℝ)))) := by ring
    have htr_le : (d : ℝ) * C_K.det ^ ((d : ℝ)⁻¹) ≤ C_K.trace := by
      have h' := mul_le_mul_of_nonneg_left (det_rpow_le_trace_div hC_pos) hd_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul] at h'
    refine ⟨hlhs_id ▸ mul_le_mul_of_nonneg_left htr_le (hvol_pos K).le, ?_⟩
    rw [hlhs_id, mul_right_inj' (hvol_pos K).ne']
    have hd_iff : (d : ℝ) * C_K.det ^ ((d : ℝ)⁻¹) = C_K.trace ↔
        C_K.det ^ ((d : ℝ)⁻¹) = (d : ℝ)⁻¹ * C_K.trace := by
      constructor
      · intro h; rw [← h, ← mul_assoc, inv_mul_cancel₀ hd_pos.ne', one_mul]
      · intro h; rw [h, ← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul]
    rw [hd_iff, det_rpow_eq_trace_div_iff hC_pos,
      isElementDualAligned_iff_exists_congr_eq_smul_one hF_unit (hM K)]
    let ρ : ℝ := (A K).det ^ (-(1 : ℝ) / ((d : ℝ) + 2))
    have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos (hA K).det_pos _
    have hM_congr : (F_jac K)ᵀ * M K * F_jac K = ρ • C_K := by
      dsimp [M, C_K, ρ]
      rw [nonlocalGoalMetricFromAux_def, Matrix.mul_smul, Matrix.smul_mul]
    rw [hM_congr]
    constructor
    · rintro ⟨μ, hμ, hCK⟩
      exact ⟨ρ * μ, mul_pos hρ_pos hμ, by rw [hCK, smul_smul]⟩
    · rintro ⟨c, hc, hρCK⟩
      refine ⟨ρ⁻¹ * c, mul_pos (inv_pos.mpr hρ_pos) hc, ?_⟩
      calc
        C_K = ρ⁻¹ • (ρ • C_K) := by rw [smul_smul, inv_mul_cancel₀ hρ_pos.ne', one_smul]
        _ = (ρ⁻¹ * c) • (1 : Matrix (Fin d) (Fin d) ℝ) := by rw [hρCK, smul_smul]
  let mid : ℝ := c₀ * ∑ K : ι, w K ^ p
  have halign_step : mid ≤ ∑ K : ι, vol K * ((F_jac K)ᵀ * A K * F_jac K).trace ∧
      (mid = ∑ K : ι, vol K * ((F_jac K)ᵀ * A K * F_jac K).trace ↔
        ∀ K : ι, IsElementDualAligned (F_jac K) (M K)) := by
    dsimp [mid]
    rw [Finset.mul_sum]
    refine ⟨Finset.sum_le_sum fun K _ ↦ (helem K).1, ?_⟩
    rw [Finset.sum_eq_sum_iff_of_le (fun K _ ↦ (helem K).1)]
    simp only [Finset.mem_univ, forall_true_left]
    exact forall_congr' fun K ↦ (helem K).2
  obtain ⟨hpwr_le, hpwr_eq⟩ := sum_rpow_ge_and_eq_iff_of_one_lt hp_gt hw_pos
  have hσ_eq : meshSigma vol M = ∑ K : ι, w K := by simp [meshSigma_def, w]
  have hp_sub : p - 1 = 2 / (d : ℝ) := by dsimp [p]; ring
  let lhs : ℝ := c₀ * (meshSigma vol M) ^ p / (Fintype.card ι : ℝ) ^ (2 / (d : ℝ))
  have hlhs_eq : lhs = c₀ * ((∑ K : ι, w K) ^ p / (Fintype.card ι : ℝ) ^ (p - 1)) := by
    dsimp [lhs]; rw [hσ_eq, hp_sub, mul_div_assoc]
  have hequi_iff : (∀ K : ι, w K = (∑ K : ι, w K) / (Fintype.card ι : ℝ)) ↔
      IsEquidistributed vol M := by
    rw [isEquidistributed_iff, ← hσ_eq]
    exact forall_congr' fun K ↦ by simp [w, mul_comm]
  have hequi_step : lhs ≤ mid ∧ (lhs = mid ↔ IsEquidistributed vol M) := by
    rw [hlhs_eq]
    refine ⟨mul_le_mul_of_nonneg_left hpwr_le hc₀_pos.le, ?_⟩
    dsimp [mid]
    rw [mul_right_inj' hc₀_pos.ne']
    exact hpwr_eq.trans hequi_iff
  refine ⟨le_trans hequi_step.1 halign_step.1, ?_⟩
  change lhs = ∑ K : ι, vol K * ((F_jac K)ᵀ * A K * F_jac K).trace ↔ _
  constructor
  · intro heq
    have h1 : lhs = mid := by linarith [hequi_step.1, halign_step.1, heq]
    have h2 : mid = ∑ K : ι, vol K * ((F_jac K)ᵀ * A K * F_jac K).trace := by
      linarith [hequi_step.1, halign_step.1, heq]
    exact ⟨hequi_step.2.mp h1, halign_step.2.mp h2⟩
  · rintro ⟨hequi, halign⟩
    exact (hequi_step.2.mpr hequi).trans (halign_step.2.mpr halign)

/-- Primal-alignment optimality characterization corollary of `nonlocalTraceBound_ge_and_eq_iff`,
using the equivalence between `IsElementAligned` and `IsElementDualAligned`. -/
theorem nonlocalTraceBound_eq_iff_aligned
    {ι : Type*} [Fintype ι] [Nonempty ι] {d : ℕ} [NeZero d]
    {v_ref : ℝ} (hv_ref : 0 < v_ref)
    {vol : ι → ℝ} {F_jac A : ι → Matrix (Fin d) (Fin d) ℝ}
    (hF_det : ∀ K, 0 < (F_jac K).det)
    (hvol : ∀ K, vol K = v_ref * (F_jac K).det)
    (hA : ∀ K, (A K).PosDef) :
    let M : ι → Matrix (Fin d) (Fin d) ℝ := fun K ↦ nonlocalGoalMetricFromAux (A K)
    ((d : ℝ) * v_ref ^ (-(2 / (d : ℝ))) *
        (meshSigma vol M) ^ (1 + 2 / (d : ℝ)) / (Fintype.card ι : ℝ) ^ (2 / (d : ℝ)) =
      ∑ K : ι, vol K * ((F_jac K)ᵀ * A K * F_jac K).trace ↔
      IsEquidistributed vol M ∧ ∀ K : ι, IsElementAligned (F_jac K) (M K)) := by
  dsimp only
  rw [(nonlocalTraceBound_ge_and_eq_iff hv_ref hF_det hvol hA).2]
  refine and_congr_right' (forall_congr' fun K ↦ ?_)
  have hF_unit : IsUnit (F_jac K) := (F_jac K).isUnit_iff_isUnit_det.mpr (hF_det K).ne'.isUnit
  exact (isElementAligned_iff_isElementDualAligned hF_unit
    (posDef_nonlocalGoalMetricFromAux (hA K))).symm

end Papers.arxiv_2502_09754
