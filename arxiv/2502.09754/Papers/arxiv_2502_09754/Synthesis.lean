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

public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.UniformPlanar
public import Papers.arxiv_2502_09754.EnsembleDA
public import Papers.arxiv_2502_09754.GoalOrientedMetric
public import Papers.arxiv_2502_09754.MeshDensity
public import Papers.arxiv_2502_09754.MetricTensor
public import Papers.arxiv_2502_09754.NonlocalObs
public import Papers.arxiv_2502_09754.SimplexInterp

/-!
# End-to-End Adaptive-Mesh Nonlocal Ensemble Data Assimilation Synthesis

This module synthesizes the adaptive moving-mesh metric tensor theory, nonlocal convolution
observation discretization, goal-oriented variational metric tensor optimization, and ensemble
Kalman data assimilation schemes from `arXiv:2502.09754v1` on canonical carriers under standard
Lean axioms.

1. **Method A and Method B look-ahead metric tensors**: formalizes `methodACommonMetric`,
   `lahNonlocalGoalMetricNonFlow`, and `lahNonlocalGoalMetricFlow`, proving positive definiteness,
   Loewner and determinant dominance, and shrinkage of anisotropic localization neighborhoods.
2. **Dynamic metric-tensor localization for nonlocal observations**: proves shifted kernel support
   containment in dynamic and uniform Euclidean closed balls under midpoint determinant cutoffs.
3. **Nodal nonlocal quadrature matrix and ensemble DA cycle**: defines `nonlocalQuadMatrix`, proves
   exact agreement with `simplexCentroidQuad`, establishes equivalence of EnKF, ETKF, and global
   LETKF analysis updates, and proves end-to-end $C^2$/Lipschitz observation discretization bounds
   along with their optimal-mesh variational reduction.
4. **Concrete two-dimensional conforming triangulation benchmark**: instantiates the full pipeline
   on `uniformTriMesh 2` over `(0, 1)^2` with `gaussianKernel 1`, anisotropic Hessian
   `Matrix.diagonal ![2, 4]`, dynamic nodal localization radii, and a three-member ensemble.

## Main declarations

* `Papers.arxiv_2502_09754.methodACommonMetric`,
  `Papers.arxiv_2502_09754.lahNonlocalGoalMetricNonFlow`, and
  `Papers.arxiv_2502_09754.lahNonlocalGoalMetricFlow`.
* `Papers.arxiv_2502_09754.support_subset_dynamic_nonlocalClosedBall`.
* `Papers.arxiv_2502_09754.nonlocalQuadMatrix`,
  `Papers.arxiv_2502_09754.nonlocalQuadMatrix_mulVec_eq_simplexCentroidQuad`,
  `Papers.arxiv_2502_09754.nonlocalCycleEnkf_eq_etkf_and_letkf`,
  `Papers.arxiv_2502_09754.sum_abs_nonlocalObsOp_sub_nonlocalQuadMatrix_le`, and
  `Papers.arxiv_2502_09754.sum_abs_nonlocalObsOp_sub_nonlocalQuadMatrix_le_of_optimal_mesh`.
* `Papers.arxiv_2502_09754.benchmark2DNodes`,
  `Papers.arxiv_2502_09754.benchmark2DVertexIdx`, `Papers.arxiv_2502_09754.benchmark2DObs`, and
  `Papers.arxiv_2502_09754.unitSquare2D_adaptiveNonlocalDABenchmark`.

## Source correspondence

* `main.tex` (`arXiv:2502.09754v1`), Sections 2–2.2 (lines 239–355),
  Section 3.2 (`\label{LAHMesh2}`, lines 477–484), Sections 4–4.2.1
  (`\label{eq:DA_pred}`,
  lines 575–736), and Appendix A (`\label{AppA}`, lines 1650–1699).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_09754

open MeasureTheory
open scoped BigOperators Matrix NNReal

/-! ### 1. Method A and Method B Look-Ahead Adaptive-Mesh Metric Tensors -/

private lemma posSemidef_sub_trans {d : ℕ} {A B C : Matrix (Fin d) (Fin d) ℝ}
    (hCB : (C - B).PosSemidef) (hBA : (B - A).PosSemidef) : (C - A).PosSemidef :=
  sub_add_sub_cancel C B A ▸ hCB.add hBA

/-- Method A pre-analysis common metric tensor
$\mathbb{M} = (\bigcap_i \mathbb{M}^{(i)}) \cap \mathbb{M}_{\mathrm{obs}}$. -/
noncomputable def methodACommonMetric {d n : ℕ}
    (M_ens : Fin (n + 1) → Matrix (Fin d) (Fin d) ℝ)
    (M_obs : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  metricIntersect (accumMetricTensor M_ens) M_obs

theorem methodACommonMetric_def {d n : ℕ} (M_ens : Fin (n + 1) → Matrix (Fin d) (Fin d) ℝ)
    (M_obs : Matrix (Fin d) (Fin d) ℝ) :
    methodACommonMetric M_ens M_obs = metricIntersect (accumMetricTensor M_ens) M_obs := by rfl

section MethodA

variable {d n : ℕ} {M_ens : Fin (n + 1) → Matrix (Fin d) (Fin d) ℝ}
  {M_obs : Matrix (Fin d) (Fin d) ℝ}

/-- `methodACommonMetric` preserves symmetric positive definiteness on SPD inputs. -/
theorem posDef_methodACommonMetric (h_ens : ∀ i, (M_ens i).PosDef) (h_obs : M_obs.PosDef) :
    (methodACommonMetric M_ens M_obs).PosDef :=
  posDef_metricIntersect (posDef_accumMetricTensor h_ens) h_obs

/-- `methodACommonMetric` Loewner-dominates every ensemble member metric tensor `M_ens i`. -/
theorem posSemidef_methodACommonMetric_sub_ens (h_ens : ∀ i, (M_ens i).PosDef)
    (h_obs : M_obs.PosDef) (i : Fin (n + 1)) :
    (methodACommonMetric M_ens M_obs - M_ens i).PosSemidef :=
  posSemidef_sub_trans
    (posSemidef_metricIntersect_sub_left (posDef_accumMetricTensor h_ens) h_obs)
    (posSemidef_accumMetricTensor_sub h_ens i)

/-- `methodACommonMetric` Loewner-dominates the observation metric tensor `M_obs`. -/
theorem posSemidef_methodACommonMetric_sub_obs (h_ens : ∀ i, (M_ens i).PosDef)
    (h_obs : M_obs.PosDef) : (methodACommonMetric M_ens M_obs - M_obs).PosSemidef :=
  posSemidef_metricIntersect_sub_right (posDef_accumMetricTensor h_ens) h_obs

/-- Determinant dominance of `methodACommonMetric` over every `M_ens i` and over `M_obs`. -/
theorem det_le_det_methodACommonMetric (h_ens : ∀ i, (M_ens i).PosDef) (h_obs : M_obs.PosDef)
    (i : Fin (n + 1)) :
    (M_ens i).det ≤ (methodACommonMetric M_ens M_obs).det ∧
      M_obs.det ≤ (methodACommonMetric M_ens M_obs).det :=
  ⟨det_le_det_of_posSemidef_sub (h_ens i) (posSemidef_methodACommonMetric_sub_ens h_ens h_obs i),
    det_le_det_of_posSemidef_sub h_obs (posSemidef_methodACommonMetric_sub_obs h_ens h_obs)⟩

end MethodA

/-- Method B non-flowing look-ahead metric tensor on element $K$, combining small-ensemble forecast
Hessian metric tensors with the goal-oriented nonlocal observation metric tensor at $x_K$. -/
noncomputable def lahNonlocalGoalMetricNonFlow {d N_se M N_y : ℕ} (α : ℝ)
    (H_ens : Fin (N_se + 1) → Fin (M + 1) → Matrix (Fin d) (Fin d) ℝ) (α_obs : ℝ)
    (H_obs : Matrix (Fin d) (Fin d) ℝ) (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (x_obs : Fin N_y → EuclideanSpace ℝ (Fin d))
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) : Matrix (Fin d) (Fin d) ℝ :=
  lahMetricTensorNonFlow (fun i m ↦ hessianMetricTensor α (H_ens i m))
    (nonlocalGoalMetricTensor α_obs H_obs
      (nonlocalKernelAbsSum G x_obs (FiniteElement.simplexBarycenter K)))

theorem lahNonlocalGoalMetricNonFlow_def {d N_se M N_y : ℕ} (α : ℝ)
    (H_ens : Fin (N_se + 1) → Fin (M + 1) → Matrix (Fin d) (Fin d) ℝ) (α_obs : ℝ)
    (H_obs : Matrix (Fin d) (Fin d) ℝ) (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (x_obs : Fin N_y → EuclideanSpace ℝ (Fin d))
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    lahNonlocalGoalMetricNonFlow α H_ens α_obs H_obs G x_obs K =
      lahMetricTensorNonFlow (fun i m ↦ hessianMetricTensor α (H_ens i m))
        (nonlocalGoalMetricTensor α_obs H_obs
          (nonlocalKernelAbsSum G x_obs (FiniteElement.simplexBarycenter K))) := by rfl

/-- Method B flowing look-ahead metric tensor on element $K$, combining small-ensemble forecast
Hessian metric tensors with time-indexed goal-oriented nonlocal observation metric tensors. -/
noncomputable def lahNonlocalGoalMetricFlow {d N_se M N_y : ℕ} (α : ℝ)
    (H_ens : Fin (N_se + 1) → Fin (M + 1) → Matrix (Fin d) (Fin d) ℝ) (α_obs : ℝ)
    (H_obs : Fin (M + 1) → Matrix (Fin d) (Fin d) ℝ) (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (x_obs : Fin (M + 1) → Fin N_y → EuclideanSpace ℝ (Fin d))
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) : Matrix (Fin d) (Fin d) ℝ :=
  lahMetricTensorFlow (fun i m ↦ hessianMetricTensor α (H_ens i m))
    (fun m ↦ nonlocalGoalMetricTensor α_obs (H_obs m)
      (nonlocalKernelAbsSum G (x_obs m) (FiniteElement.simplexBarycenter K)))

theorem lahNonlocalGoalMetricFlow_def {d N_se M N_y : ℕ} (α : ℝ)
    (H_ens : Fin (N_se + 1) → Fin (M + 1) → Matrix (Fin d) (Fin d) ℝ) (α_obs : ℝ)
    (H_obs : Fin (M + 1) → Matrix (Fin d) (Fin d) ℝ) (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (x_obs : Fin (M + 1) → Fin N_y → EuclideanSpace ℝ (Fin d))
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    lahNonlocalGoalMetricFlow α H_ens α_obs H_obs G x_obs K =
      lahMetricTensorFlow (fun i m ↦ hessianMetricTensor α (H_ens i m))
        (fun m ↦ nonlocalGoalMetricTensor α_obs (H_obs m)
          (nonlocalKernelAbsSum G (x_obs m) (FiniteElement.simplexBarycenter K))) := by rfl

section MethodBNonFlow

variable {d N_se M N_y : ℕ} {α α_obs : ℝ}
  (H_ens : Fin (N_se + 1) → Fin (M + 1) → Matrix (Fin d) (Fin d) ℝ)
  (H_obs : Matrix (Fin d) (Fin d) ℝ) (G : EuclideanSpace ℝ (Fin d) → ℝ)
  (x_obs : Fin N_y → EuclideanSpace ℝ (Fin d))
  (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)

/-- For $\alpha > 0$ and $\alpha_{\mathrm{obs}} > 0$, `lahNonlocalGoalMetricNonFlow` is SPD. -/
theorem posDef_lahNonlocalGoalMetricNonFlow (hα : 0 < α) (hα_obs : 0 < α_obs) :
    (lahNonlocalGoalMetricNonFlow α H_ens α_obs H_obs G x_obs K).PosDef :=
  posDef_lahMetricTensorNonFlow (fun i m ↦ posDef_hessianMetricTensor hα (H_ens i m))
    (posDef_nonlocalGoalMetricTensor hα_obs
      (nonlocalKernelAbsSum_nonneg G x_obs (FiniteElement.simplexBarycenter K)) H_obs)

/-- `lahNonlocalGoalMetricNonFlow` Loewner-dominates every `hessianMetricTensor α (H_ens i m)`. -/
theorem posSemidef_lahNonlocalGoalMetricNonFlow_sub_ens (hα : 0 < α) (hα_obs : 0 < α_obs)
    (i : Fin (N_se + 1)) (m : Fin (M + 1)) :
    (lahNonlocalGoalMetricNonFlow α H_ens α_obs H_obs G x_obs K -
      hessianMetricTensor α (H_ens i m)).PosSemidef :=
  posSemidef_lahMetricTensorNonFlow_sub_ens (fun r s ↦ posDef_hessianMetricTensor hα (H_ens r s))
    (posDef_nonlocalGoalMetricTensor hα_obs
      (nonlocalKernelAbsSum_nonneg G x_obs (FiniteElement.simplexBarycenter K)) H_obs) i m

/-- `lahNonlocalGoalMetricNonFlow` Loewner-dominates the goal-oriented observation metric tensor. -/
theorem posSemidef_lahNonlocalGoalMetricNonFlow_sub_obs (hα : 0 < α) (hα_obs : 0 < α_obs) :
    (lahNonlocalGoalMetricNonFlow α H_ens α_obs H_obs G x_obs K -
      nonlocalGoalMetricTensor α_obs H_obs
        (nonlocalKernelAbsSum G x_obs (FiniteElement.simplexBarycenter K))).PosSemidef :=
  posSemidef_lahMetricTensorNonFlow_sub_obs (fun r s ↦ posDef_hessianMetricTensor hα (H_ens r s))
    (posDef_nonlocalGoalMetricTensor hα_obs
      (nonlocalKernelAbsSum_nonneg G x_obs (FiniteElement.simplexBarycenter K)) H_obs)

/-- Determinant dominance and unit determinant lower bound for `lahNonlocalGoalMetricNonFlow`. -/
theorem det_lahNonlocalGoalMetricNonFlow_ge (hα : 0 < α) (hα_obs : 0 < α_obs)
    (i : Fin (N_se + 1)) (m : Fin (M + 1)) :
    let M_lah := lahNonlocalGoalMetricNonFlow α H_ens α_obs H_obs G x_obs K
    let M_obs := nonlocalGoalMetricTensor α_obs H_obs
      (nonlocalKernelAbsSum G x_obs (FiniteElement.simplexBarycenter K))
    (hessianMetricTensor α (H_ens i m)).det ≤ M_lah.det ∧
      M_obs.det ≤ M_lah.det ∧ 1 ≤ M_lah.det := by
  intro M_lah M_obs
  have hG_nn := nonlocalKernelAbsSum_nonneg G x_obs (FiniteElement.simplexBarycenter K)
  have h_dom := det_le_det_lahMetricTensorNonFlow
    (fun r s ↦ posDef_hessianMetricTensor hα (H_ens r s))
    (posDef_nonlocalGoalMetricTensor hα_obs hG_nn H_obs) i m
  exact ⟨h_dom.1, h_dom.2, (one_le_det_nonlocalGoalMetricTensor hα_obs hG_nn H_obs).trans h_dom.2⟩

/-- `anisotropicMetricNeighborhood` under `lahNonlocalGoalMetricNonFlow` is contained in the
neighborhoods induced by both `nonlocalGoalMetricTensor` and `hessianMetricTensor α (H_ens i m)`. -/
theorem anisotropicMetricNeighborhood_lahNonlocalGoalMetricNonFlow_subset
    (hα : 0 < α) (hα_obs : 0 < α_obs) (i : Fin (N_se + 1)) (m : Fin (M + 1))
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    anisotropicMetricNeighborhood
        (lahNonlocalGoalMetricNonFlow α H_ens α_obs H_obs G x_obs K) x r ⊆
      anisotropicMetricNeighborhood
        (nonlocalGoalMetricTensor α_obs H_obs
          (nonlocalKernelAbsSum G x_obs (FiniteElement.simplexBarycenter K))) x r ∧
    anisotropicMetricNeighborhood
        (lahNonlocalGoalMetricNonFlow α H_ens α_obs H_obs G x_obs K) x r ⊆
      anisotropicMetricNeighborhood (hessianMetricTensor α (H_ens i m)) x r :=
  ⟨anisotropicMetricNeighborhood_anti_loewner
      (posSemidef_lahNonlocalGoalMetricNonFlow_sub_obs H_ens H_obs G x_obs K hα hα_obs) x r,
    anisotropicMetricNeighborhood_anti_loewner
      (posSemidef_lahNonlocalGoalMetricNonFlow_sub_ens H_ens H_obs G x_obs K hα hα_obs i m) x r⟩

end MethodBNonFlow

section MethodBFlow

variable {d N_se M N_y : ℕ} {α α_obs : ℝ}
  (H_ens : Fin (N_se + 1) → Fin (M + 1) → Matrix (Fin d) (Fin d) ℝ)
  (H_obs : Fin (M + 1) → Matrix (Fin d) (Fin d) ℝ) (G : EuclideanSpace ℝ (Fin d) → ℝ)
  (x_obs : Fin (M + 1) → Fin N_y → EuclideanSpace ℝ (Fin d))
  (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)

/-- For $\alpha > 0$ and $\alpha_{\mathrm{obs}} > 0$, `lahNonlocalGoalMetricFlow` is SPD. -/
theorem posDef_lahNonlocalGoalMetricFlow (hα : 0 < α) (hα_obs : 0 < α_obs) :
    (lahNonlocalGoalMetricFlow α H_ens α_obs H_obs G x_obs K).PosDef :=
  posDef_lahMetricTensorFlow (fun i m ↦ posDef_hessianMetricTensor hα (H_ens i m))
    (fun m ↦ posDef_nonlocalGoalMetricTensor hα_obs
      (nonlocalKernelAbsSum_nonneg G (x_obs m) (FiniteElement.simplexBarycenter K)) (H_obs m))

/-- `lahNonlocalGoalMetricFlow` Loewner-dominates every forecast and observation metric tensor. -/
theorem posSemidef_lahNonlocalGoalMetricFlow_sub (hα : 0 < α) (hα_obs : 0 < α_obs)
    (i : Fin (N_se + 1)) (m : Fin (M + 1)) :
    (lahNonlocalGoalMetricFlow α H_ens α_obs H_obs G x_obs K -
        hessianMetricTensor α (H_ens i m)).PosSemidef ∧
      (lahNonlocalGoalMetricFlow α H_ens α_obs H_obs G x_obs K -
        nonlocalGoalMetricTensor α_obs (H_obs m)
          (nonlocalKernelAbsSum G (x_obs m) (FiniteElement.simplexBarycenter K))).PosSemidef := by
  have h_ens := fun r s ↦ posDef_hessianMetricTensor hα (H_ens r s)
  have h_obs := fun s ↦ posDef_nonlocalGoalMetricTensor hα_obs
    (nonlocalKernelAbsSum_nonneg G (x_obs s) (FiniteElement.simplexBarycenter K)) (H_obs s)
  exact ⟨posSemidef_lahMetricTensorFlow_sub_ens h_ens h_obs i m,
    posSemidef_lahMetricTensorFlow_sub_obs h_ens h_obs m⟩

/-- Determinant dominance and unit determinant lower bound for `lahNonlocalGoalMetricFlow`. -/
theorem det_lahNonlocalGoalMetricFlow_ge (hα : 0 < α) (hα_obs : 0 < α_obs)
    (i : Fin (N_se + 1)) (m : Fin (M + 1)) :
    let M_lah := lahNonlocalGoalMetricFlow α H_ens α_obs H_obs G x_obs K
    let M_obs := nonlocalGoalMetricTensor α_obs (H_obs m)
      (nonlocalKernelAbsSum G (x_obs m) (FiniteElement.simplexBarycenter K))
    (hessianMetricTensor α (H_ens i m)).det ≤ M_lah.det ∧
      M_obs.det ≤ M_lah.det ∧ 1 ≤ M_lah.det := by
  intro M_lah M_obs
  have hG_nn := fun s ↦ nonlocalKernelAbsSum_nonneg G (x_obs s) (FiniteElement.simplexBarycenter K)
  have h_dom := det_le_det_lahMetricTensorFlow
    (fun r s ↦ posDef_hessianMetricTensor hα (H_ens r s))
    (fun s ↦ posDef_nonlocalGoalMetricTensor hα_obs (hG_nn s) (H_obs s)) i m
  exact ⟨h_dom.1, h_dom.2,
    (one_le_det_nonlocalGoalMetricTensor hα_obs (hG_nn m) (H_obs m)).trans h_dom.2⟩

end MethodBFlow

/-! ### 2. Dynamic Metric-Tensor Localization and Expanded Nonlocal Support -/

/-- Under nodal SPD metric tensors `M_node` with midpoint cutoff `c = mtMidpointCutoff M_node`,
base radius `r₀ > 0`, and kernel `G` supported in `Metric.closedBall 0 r_obs`, any observation
`x_hat` within `mtLocalizationRadius M_node c r₀ i` of `x_node i` has its shifted support contained
in both `Metric.closedBall (x_node i) (nonlocalExpandedRadius r_i r_obs)` and
`Metric.closedBall (x_node i) (r₀ + r_obs)`. -/
theorem support_subset_dynamic_nonlocalClosedBall {d N_u : ℕ} [NeZero N_u]
    {M_node : Fin N_u → Matrix (Fin d) (Fin d) ℝ} (hM : ∀ i, (M_node i).PosDef)
    (x_node : Fin N_u → EuclideanSpace ℝ (Fin d)) {r₀ : ℝ} (hr₀ : 0 < r₀) (r_obs : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → ℝ} (hsupp : Function.support G ⊆ Metric.closedBall 0 r_obs)
    (i : Fin N_u) {x_hat : EuclideanSpace ℝ (Fin d)}
    (hcenter : ‖x_node i - x_hat‖ ≤ mtLocalizationRadius M_node (mtMidpointCutoff M_node) r₀ i) :
    let c := mtMidpointCutoff M_node
    let r_i := mtLocalizationRadius M_node c r₀ i
    Function.support (fun y ↦ G (x_hat - y)) ⊆
        Metric.closedBall (x_node i) (nonlocalExpandedRadius r_i r_obs) ∧
      Function.support (fun y ↦ G (x_hat - y)) ⊆ Metric.closedBall (x_node i) (r₀ + r_obs) := by
  intro c r_i
  have hsub := support_subset_closedBall_nonlocalExpandedRadius hsupp hcenter
  have hr_le := (mtLocalizationRadius_bounds hM hr₀ (mtRawMinDet_le_mtMidpointCutoff M_node).1 i).2
  refine ⟨hsub, hsub.trans ?_⟩
  rw [nonlocalExpandedRadius_apply]
  exact Metric.closedBall_subset_closedBall (by linarith)

/-! ### 3. Linear Nonlocal Quadrature Matrix and Ensemble DA Cycle Equivalence -/

/-- Linear observation matrix $H \in \mathbb{R}^{N_y \times N_u}$ representing simplicial centroid
quadrature on nodal degrees of freedom via element vertex-to-node index map `v_idx`. -/
noncomputable def nonlocalQuadMatrix {d N_u N_y : ℕ}
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (v_idx : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d → Fin (d + 1) → Fin N_u)
    (G : EuclideanSpace ℝ (Fin d) → ℝ) (x_obs : Fin N_y → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin N_y) (Fin N_u) ℝ :=
  Matrix.of fun i m ↦
    ∑ K ∈ mesh, (MeasureTheory.volume K.closedInterior).toReal *
      G (x_obs i - FiniteElement.simplexBarycenter K) *
      (((d : ℝ) + 1)⁻¹ * ∑ j : Fin (d + 1), if v_idx K j = m then 1 else 0)

theorem nonlocalQuadMatrix_def {d N_u N_y : ℕ}
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (v_idx : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d → Fin (d + 1) → Fin N_u)
    (G : EuclideanSpace ℝ (Fin d) → ℝ) (x_obs : Fin N_y → EuclideanSpace ℝ (Fin d)) :
    nonlocalQuadMatrix mesh v_idx G x_obs =
      Matrix.of fun i m ↦
        ∑ K ∈ mesh, (MeasureTheory.volume K.closedInterior).toReal *
          G (x_obs i - FiniteElement.simplexBarycenter K) *
          (((d : ℝ) + 1)⁻¹ * ∑ j : Fin (d + 1), if v_idx K j = m then 1 else 0) := by rfl

@[simp, grind =]
theorem nonlocalQuadMatrix_apply {d N_u N_y : ℕ}
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (v_idx : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d → Fin (d + 1) → Fin N_u)
    (G : EuclideanSpace ℝ (Fin d) → ℝ) (x_obs : Fin N_y → EuclideanSpace ℝ (Fin d))
    (i : Fin N_y) (m : Fin N_u) :
    nonlocalQuadMatrix mesh v_idx G x_obs i m =
      ∑ K ∈ mesh, (MeasureTheory.volume K.closedInterior).toReal *
        G (x_obs i - FiniteElement.simplexBarycenter K) *
        (((d : ℝ) + 1)⁻¹ * ∑ j : Fin (d + 1), if v_idx K j = m then 1 else 0) := by rfl

/-- When `K.points j = x_node (v_idx K j)` for all `K ∈ mesh` and `j`, multiplying
`nonlocalQuadMatrix` by nodal evaluations reproduces `simplexCentroidQuad`. -/
theorem nonlocalQuadMatrix_mulVec_eq_simplexCentroidQuad {d N_u N_y : ℕ}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    {v_idx : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d → Fin (d + 1) → Fin N_u}
    {x_node : Fin N_u → EuclideanSpace ℝ (Fin d)}
    (hv_idx : ∀ K ∈ mesh, ∀ j : Fin (d + 1), K.points j = x_node (v_idx K j))
    (G u : EuclideanSpace ℝ (Fin d) → ℝ) (x_obs : Fin N_y → EuclideanSpace ℝ (Fin d))
    (i : Fin N_y) :
    (nonlocalQuadMatrix mesh v_idx G x_obs *ᵥ (fun m ↦ u (x_node m))) i =
      simplexCentroidQuad mesh G u (x_obs i) := by
  simp only [Matrix.mulVec, dotProduct, nonlocalQuadMatrix_apply, Finset.sum_mul]
  rw [Finset.sum_comm, simplexCentroidQuad_def]
  refine Finset.sum_congr rfl fun K hK ↦ ?_
  simp_rw [mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 3
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single (v_idx K j)]
  · simp [hv_idx K hK j]
  · intro m _ hm; simp [hm.symm]
  · simp

/-- Across a nonlocal ensemble DA cycle with `2 ≤ N_e`, positive definite `R`, and linear
observation matrix `H = nonlocalQuadMatrix mesh v_idx G x_obs`, the innovation covariance
`H * P_f * Hᵀ + R` is SPD, the EnKF analysis update equals the ensemble-space ETKF update, and
under global localization radii `r_glob` the LETKF update agrees identically with both. -/
theorem nonlocalCycleEnkf_eq_etkf_and_letkf {d N_u N_y N_e : ℕ} (hNe : 2 ≤ N_e)
    (mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (v_idx : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d → Fin (d + 1) → Fin N_u)
    (G : EuclideanSpace ℝ (Fin d) → ℝ) (x_node : Fin N_u → EuclideanSpace ℝ (Fin d))
    (x_obs : Fin N_y → EuclideanSpace ℝ (Fin d)) (r_glob : Fin N_u → ℝ)
    (hx : ∀ m₁ m₂ : Fin N_u, ‖x_node m₁ - x_node m₂‖ ≤ r_glob m₁)
    (hxo : ∀ (m : Fin N_u) (i : Fin N_y), ‖x_node m - x_obs i‖ ≤ r_glob m)
    (u_f : Fin N_e → Fin N_u → ℝ) {R : Matrix (Fin N_y) (Fin N_y) ℝ} (hR : R.PosDef)
    (y : Fin N_y → ℝ) (k : Fin N_e) :
    let P_f := ProbabilityTheory.ensembleCovarianceMatrix u_f
    let X := normalizedAnomalyMatrix u_f
    let H := nonlocalQuadMatrix mesh v_idx G x_obs; let Y := H * X
    let innov := innovation (H *ᵥ ·) y (u_f k)
    (H * P_f * Hᵀ + R).PosDef ∧
      enkfAnalysisUpdate P_f H R (H *ᵥ ·) y (u_f k) = u_f k + X *ᵥ etkfWeightEnsSpace Y R innov ∧
      letkfGlobalUpdate x_node x_obs r_glob H X R innov (u_f k) =
        enkfAnalysisUpdate P_f H R (H *ᵥ ·) y (u_f k) := by
  intro P_f X H Y innov
  have hPf : P_f = X * Xᵀ :=
    ensembleCovarianceMatrix_eq_normalizedAnomalyMatrix_mul_transpose hNe u_f
  have hEnkf := (enkfAnalysisUpdate_eq_etkfAnalysisUpdate hPf H rfl hR (H *ᵥ ·) y (u_f k)).1
  have hLetkf := letkfGlobalUpdate_eq_etkf_of_global_radius x_node x_obs r_glob H X hR innov
    (u_f k) hx hxo
  exact ⟨ProbabilityTheory.posDef_kalmanInnovCov H
      (ProbabilityTheory.posSemidef_ensembleCovarianceMatrix hNe u_f) hR,
    hEnkf, hLetkf.trans hEnkf.symm⟩

private lemma setIntegral_simplexP1Interp_closedInterior {d : ℕ} [NeZero d]
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) :
    ∫ x in K.closedInterior, simplexP1Interp K u x * c =
      (MeasureTheory.volume K.closedInterior).toReal * c *
        (((d : ℝ) + 1)⁻¹ * ∑ j : Fin (d + 1), u (K.points j)) := by
  let a : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ :=
    { toFun := simplexP1Interp K u
      linear := ∑ j : Fin (d + 1), u (K.points j) • (FiniteElement.barycentricCoord K j).linear
      map_vadd' := fun p v ↦ by
        simp only [simplexP1Interp_def, LinearMap.sum_apply, LinearMap.smul_apply,
          vadd_eq_add, smul_eq_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hb := (FiniteElement.barycentricCoord K j).map_vadd p v
        simp only [vadd_eq_add] at hb; rw [hb]; ring }
  have hsingle := FiniteElement.isConformingMesh_singleton K
  have heq := nonlocalObsOp_eq_simplexCentroidQuad_of_piecewise_affine hsingle (u := a) c
    (x_hat := 0) (fun _ _ ↦ ⟨a, fun _ _ ↦ rfl⟩)
  have hint : IntegrableOn (fun x ↦ a x * c) (interior K.closedInterior) MeasureTheory.volume :=
    (((continuous_simplexP1Interp K u).mul continuous_const).continuousOn.integrableOn_compact
      (FiniteElement.isCompact_closedInterior K)).mono_set interior_subset
  rw [nonlocalObsOp_def, hsingle.setIntegral_eq_sum_closedInterior hint, Finset.sum_singleton,
    simplexCentroidQuad_def, Finset.sum_singleton] at heq
  simpa only [a, AffineMap.coe_mk, simplexP1Interp_vertex] using heq

/-- End-to-end observation discretization bound over a conforming simplicial mesh: for $u \in C^2$
bounded by $M_u$ on $\overline{\Omega}$ and $L$-Lipschitz kernel $G$, the total $\ell^1$ error
between `nonlocalObsOp Ω G u` and `nonlocalQuadMatrix mesh v_idx G x_obs *ᵥ (fun m ↦ u (x_node m))`
is bounded by the regularized goal-oriented trace sum plus $N_y L M_u h\,|\Omega|$. -/
theorem sum_abs_nonlocalObsOp_sub_nonlocalQuadMatrix_le {d N_u N_y : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    {v_idx : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d → Fin (d + 1) → Fin N_u}
    {x_node : Fin N_u → EuclideanSpace ℝ (Fin d)}
    (hv_idx : ∀ K ∈ mesh, ∀ j : Fin (d + 1), K.points j = x_node (v_idx K j))
    {L : ℝ≥0} {G : EuclideanSpace ℝ (Fin d) → ℝ} (hG : LipschitzWith L G)
    (x_obs : Fin N_y → EuclideanSpace ℝ (Fin d)) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 u) {M_u : ℝ} (hu_bdd : ∀ x ∈ closure Ω, |u x| ≤ M_u)
    {C α_h : ℝ} (hC : 0 ≤ C) (hα : 0 < α_h)
    {H_hess : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d → Matrix (Fin d) (Fin d) ℝ}
    (hH_symm : ∀ K ∈ mesh, (H_hess K).IsSymm)
    (hH_bound : ∀ K ∈ mesh, ∀ y ∈ K.closedInterior, ∀ v : EuclideanSpace ℝ (Fin d),
      |fderiv ℝ (fderiv ℝ u) y v v| ≤ C * |dotProduct v.ofLp (H_hess K *ᵥ v.ofLp)|) :
    ∑ i : Fin N_y,
      |nonlocalObsOp Ω G u (x_obs i) -
        (nonlocalQuadMatrix mesh v_idx G x_obs *ᵥ (fun m ↦ u (x_node m))) i| ≤
      C * α_h * ∑ K ∈ mesh, (MeasureTheory.volume K.closedInterior).toReal *
        ((simplexJacobianMatrix K)ᵀ *
          nonlocalAuxMatrix α_h (H_hess K)
            (nonlocalKernelAbsSum G x_obs (FiniteElement.simplexBarycenter K)) *
          simplexJacobianMatrix K).trace +
        (N_y : ℝ) * (L : ℝ) * M_u * FiniteElement.simplexMeshDiam mesh *
          (MeasureTheory.volume Ω).toReal := by
  obtain ⟨K₀, hK₀⟩ := hmesh.nonempty
  have hM_u : 0 ≤ M_u := (abs_nonneg _).trans
    (hu_bdd (K₀.points 0) (hmesh.closedInterior_subset_closure hK₀ (K₀.point_mem_closedInterior 0)))
  have hvol_sum : ∑ K ∈ mesh, (MeasureTheory.volume K.closedInterior).toReal =
      (MeasureTheory.volume Ω).toReal := by
    have hint_one : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) Ω volume :=
      (continuousOn_const.integrableOn_compact hmesh.isCompact_closure).mono_set subset_closure
    have h1 := hmesh.setIntegral_eq_sum_closedInterior hint_one
    simp only [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def] at h1; exact h1.symm
  have hobs_bound : ∀ i : Fin N_y,
      |nonlocalObsOp Ω G u (x_obs i) -
          (nonlocalQuadMatrix mesh v_idx G x_obs *ᵥ (fun m ↦ u (x_node m))) i| ≤
        (∑ K ∈ mesh, |G (x_obs i - FiniteElement.simplexBarycenter K)| *
          ∫ x in K.closedInterior, |u x - simplexP1Interp K u x|) +
        (L : ℝ) * M_u * FiniteElement.simplexMeshDiam mesh *
          (MeasureTheory.volume Ω).toReal := fun i ↦ by
    rw [nonlocalQuadMatrix_mulVec_eq_simplexCentroidQuad hv_idx G u x_obs i]
    have hf_cont : Continuous (fun x ↦ u x * G (x_obs i - x)) :=
      hu.continuous.mul (hG.continuous.comp (continuous_const.sub continuous_id))
    have hint_Ω : IntegrableOn (fun x ↦ u x * G (x_obs i - x)) Ω volume :=
      (hf_cont.continuousOn.integrableOn_compact hmesh.isCompact_closure).mono_set subset_closure
    rw [nonlocalObsOp_def, hmesh.setIntegral_eq_sum_closedInterior hint_Ω,
      simplexCentroidQuad_def, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have helem : ∀ K ∈ mesh,
        |(∫ x in K.closedInterior, u x * G (x_obs i - x)) -
            (MeasureTheory.volume K.closedInterior).toReal *
              G (x_obs i - FiniteElement.simplexBarycenter K) *
              (((d : ℝ) + 1)⁻¹ * ∑ j : Fin (d + 1), u (K.points j))| ≤
          |G (x_obs i - FiniteElement.simplexBarycenter K)| *
            (∫ x in K.closedInterior, |u x - simplexP1Interp K u x|) +
          (L : ℝ) * M_u * FiniteElement.simplexMeshDiam mesh *
            (MeasureTheory.volume K.closedInterior).toReal := fun K hK ↦ by
      let xK := FiniteElement.simplexBarycenter K
      have hK_comp := FiniteElement.isCompact_closedInterior K
      have hK_meas := (FiniteElement.isClosed_closedInterior K).measurableSet
      have hxK_mem : xK ∈ K.closedInterior :=
        (FiniteElement.mem_closedInterior_iff_barycentricCoord_nonneg K xK).mpr fun j ↦ by
          rw [FiniteElement.barycentricCoord_apply_simplexBarycenter]; positivity
      rw [← setIntegral_simplexP1Interp_closedInterior K u (G (x_obs i - xK))]
      have hint1 : IntegrableOn (fun x ↦ u x * G (x_obs i - x)) K.closedInterior volume :=
        hf_cont.continuousOn.integrableOn_compact hK_comp
      have hint2 : IntegrableOn (fun x ↦ simplexP1Interp K u x * G (x_obs i - xK))
          K.closedInterior volume :=
        ((continuous_simplexP1Interp K u).mul continuous_const).continuousOn.integrableOn_compact
          hK_comp
      have hint_err : IntegrableOn (fun x ↦ |u x - simplexP1Interp K u x|)
          K.closedInterior volume :=
        (hu.continuous.sub (continuous_simplexP1Interp K u)).abs.continuousOn.integrableOn_compact
          hK_comp
      rw [← integral_sub hint1 hint2]
      refine abs_integral_le_integral_abs.trans ?_
      have hmaj_int : IntegrableOn
          (fun x ↦ |G (x_obs i - xK)| * |u x - simplexP1Interp K u x| +
            (L : ℝ) * M_u * FiniteElement.simplexMeshDiam mesh) K.closedInterior volume :=
        (hint_err.const_mul _).add (continuousOn_const.integrableOn_compact hK_comp)
      refine (setIntegral_mono_on (hint1.sub hint2).abs hmaj_int hK_meas fun x hx ↦ ?_).trans ?_
      · simp only [Pi.sub_apply]
        have hsplit : u x * G (x_obs i - x) - simplexP1Interp K u x * G (x_obs i - xK) =
            G (x_obs i - xK) * (u x - simplexP1Interp K u x) +
              u x * (G (x_obs i - x) - G (x_obs i - xK)) := by ring
        rw [hsplit]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        refine add_le_add_right ?_ _
        have hu_le : |u x| ≤ M_u := hu_bdd x (hmesh.closedInterior_subset_closure hK hx)
        have h1 : |G (x_obs i - x) - G (x_obs i - xK)| ≤
            (L : ℝ) * dist (x_obs i - x) (x_obs i - xK) := by
          simpa [Real.dist_eq] using hG.dist_le_mul (x_obs i - x) (x_obs i - xK)
        have h2 : dist (x_obs i - x) (x_obs i - xK) ≤ FiniteElement.simplexMeshDiam mesh := by
          rw [dist_sub_left, dist_comm]
          exact (Metric.dist_le_diam_of_mem hK_comp.isBounded hxK_mem hx).trans
            (FiniteElement.le_simplexMeshDiam hK)
        exact (mul_le_mul hu_le (h1.trans (mul_le_mul_of_nonneg_left h2 L.coe_nonneg))
          (abs_nonneg _) hM_u).trans_eq (by ring)
      · rw [integral_add (hint_err.const_mul _) (continuousOn_const.integrableOn_compact hK_comp),
          integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real_def]
        exact le_of_eq (by ring)
    refine (Finset.sum_le_sum helem).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hvol_sum]
  refine (Finset.sum_le_sum fun i _ ↦ hobs_bound i).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  have hlip_sum : ∑ _i : Fin N_y,
      (L : ℝ) * M_u * FiniteElement.simplexMeshDiam mesh * (MeasureTheory.volume Ω).toReal =
      (N_y : ℝ) * (L : ℝ) * M_u * FiniteElement.simplexMeshDiam mesh *
        (MeasureTheory.volume Ω).toReal := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [hlip_sum, Finset.mul_sum]
  refine add_le_add_left (Finset.sum_le_sum fun K hK ↦ ?_) _
  have h_on : ∀ S ∈ ({K} : Finset _),
      Set.EqOn (simplexP1Interp K u) (simplexP1Interp S u) S.closedInterior := fun S hS ↦ by
    rw [Finset.mem_singleton.mp hS]; exact fun _ _ ↦ rfl
  have hcent := nonlocalCentroidError_le_regularizedTraceSum {K} G x_obs hu h_on hC hα (H := H_hess)
    (fun S hS ↦ hH_symm S (Finset.mem_singleton.mp hS ▸ hK))
    (fun S hS ↦ hH_bound S (Finset.mem_singleton.mp hS ▸ hK))
  rw [nonlocalCentroidError_def] at hcent
  simpa only [Finset.sum_singleton, mul_assoc] using hcent

/-- Variational optimality specialization of `sum_abs_nonlocalObsOp_sub_nonlocalQuadMatrix_le`: on
an orientation-preserving conforming mesh that is equidistributed and dual-aligned with respect to
the goal-oriented nonlocal metric tensors, the regularized trace bound reduces to
$C \alpha_h d\,v_{\mathrm{ref}}^{-2/d}\,\sigma_h^{1 + 2/d} / N^{2/d}$. -/
theorem sum_abs_nonlocalObsOp_sub_nonlocalQuadMatrix_le_of_optimal_mesh
    {d N_u N_y : ℕ} [NeZero d] {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    (hdet_pos : ∀ K ∈ mesh, 0 < (simplexJacobianMatrix K).det)
    {v_idx : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d → Fin (d + 1) → Fin N_u}
    {x_node : Fin N_u → EuclideanSpace ℝ (Fin d)}
    (hv_idx : ∀ K ∈ mesh, ∀ j : Fin (d + 1), K.points j = x_node (v_idx K j))
    {L : ℝ≥0} {G : EuclideanSpace ℝ (Fin d) → ℝ} (hG : LipschitzWith L G)
    (x_obs : Fin N_y → EuclideanSpace ℝ (Fin d)) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 u) {M_u : ℝ} (hu_bdd : ∀ x ∈ closure Ω, |u x| ≤ M_u)
    {C α_h : ℝ} (hC : 0 ≤ C) (hα : 0 < α_h)
    {H_hess : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d → Matrix (Fin d) (Fin d) ℝ}
    (hH_symm : ∀ K ∈ mesh, (H_hess K).IsSymm)
    (hH_bound : ∀ K ∈ mesh, ∀ y ∈ K.closedInterior, ∀ v : EuclideanSpace ℝ (Fin d),
      |fderiv ℝ (fderiv ℝ u) y v v| ≤ C * |dotProduct v.ofLp (H_hess K *ᵥ v.ofLp)|)
    (hequi : IsEquidistributed (fun K : ↥mesh ↦ (MeasureTheory.volume K.1.closedInterior).toReal)
      (fun K : ↥mesh ↦ nonlocalGoalMetricTensor α_h (H_hess K.1)
        (nonlocalKernelAbsSum G x_obs (FiniteElement.simplexBarycenter K.1))))
    (halign : ∀ K : ↥mesh, IsElementDualAligned (simplexJacobianMatrix K.1)
      (nonlocalGoalMetricTensor α_h (H_hess K.1)
        (nonlocalKernelAbsSum G x_obs (FiniteElement.simplexBarycenter K.1)))) :
    let v_ref := (MeasureTheory.volume (FiniteElement.refSimplex d).closedInterior).toReal
    let vol := fun K : ↥mesh ↦ (MeasureTheory.volume K.1.closedInterior).toReal
    let M_goal := fun K : ↥mesh ↦ nonlocalGoalMetricTensor α_h (H_hess K.1)
      (nonlocalKernelAbsSum G x_obs (FiniteElement.simplexBarycenter K.1))
    ∑ i : Fin N_y,
      |nonlocalObsOp Ω G u (x_obs i) -
        (nonlocalQuadMatrix mesh v_idx G x_obs *ᵥ (fun m ↦ u (x_node m))) i| ≤
      C * α_h * ((d : ℝ) * v_ref ^ (-(2 / (d : ℝ))) *
          (meshSigma vol M_goal) ^ (1 + 2 / (d : ℝ)) / (mesh.card : ℝ) ^ (2 / (d : ℝ))) +
        (N_y : ℝ) * (L : ℝ) * M_u * FiniteElement.simplexMeshDiam mesh *
          (MeasureTheory.volume Ω).toReal := by
  intro v_ref vol M_goal
  have : Nonempty ↥mesh := hmesh.nonempty.coe_sort
  let T_ref := FiniteElement.refSimplex d
  have hv_ref : 0 < v_ref := ENNReal.toReal_pos
    ((Metric.measure_ball_pos volume (FiniteElement.simplexIncenter T_ref)
      (FiniteElement.simplexInradius_pos T_ref)).trans_le
      (measure_mono (Metric.ball_subset_closedBall.trans
        (FiniteElement.closedBall_simplexIncenter_subset_closedInterior T_ref)))).ne'
    (FiniteElement.isCompact_closedInterior T_ref).measure_lt_top.ne
  let F_jac : ↥mesh → Matrix (Fin d) (Fin d) ℝ := fun K ↦ simplexJacobianMatrix K.1
  let A_mat : ↥mesh → Matrix (Fin d) (Fin d) ℝ := fun K ↦
    nonlocalAuxMatrix α_h (H_hess K.1)
      (nonlocalKernelAbsSum G x_obs (FiniteElement.simplexBarycenter K.1))
  have hM_eq : M_goal = fun K : ↥mesh ↦ nonlocalGoalMetricFromAux (A_mat K) :=
    funext fun K ↦ nonlocalGoalMetricTensor_def α_h (H_hess K.1) _
  have hvol_eq : ∀ K : ↥mesh, vol K = v_ref * (F_jac K).det := fun K ↦ by
    have hv := volume_closedInterior_eq_mul_abs_det K.1; rwa [abs_of_pos (hdet_pos K.1 K.2)] at hv
  have hopt := (nonlocalTraceBound_ge_and_eq_iff hv_ref (fun K : ↥mesh ↦ hdet_pos K.1 K.2) hvol_eq
    (fun K : ↥mesh ↦ posDef_nonlocalAuxMatrix hα (nonlocalKernelAbsSum_nonneg G x_obs _)
      (H_hess K.1))).2.mpr ⟨hM_eq ▸ hequi, fun K ↦ nonlocalGoalMetricTensor_def α_h (H_hess K.1)
        (nonlocalKernelAbsSum G x_obs (FiniteElement.simplexBarycenter K.1)) ▸ halign K⟩
  have hsum_coe := Finset.sum_coe_sort mesh fun K ↦ (MeasureTheory.volume K.closedInterior).toReal *
    ((simplexJacobianMatrix K)ᵀ * nonlocalAuxMatrix α_h (H_hess K)
      (nonlocalKernelAbsSum G x_obs (FiniteElement.simplexBarycenter K)) *
      simplexJacobianMatrix K).trace
  have hcard : (Fintype.card ↥mesh : ℝ) = (mesh.card : ℝ) := by simp
  rw [← hM_eq, hsum_coe, hcard] at hopt
  have hmain := sum_abs_nonlocalObsOp_sub_nonlocalQuadMatrix_le hmesh hv_idx hG x_obs hu hu_bdd
    hC hα hH_symm hH_bound
  rwa [← hopt] at hmain

/-! ### 4. Concrete Two-Dimensional Conforming Triangulation Benchmark on $(0, 1)^2$ -/

/-- Enumeration of the $9$ lattice vertices $(a / 2, b / 2)$ ($a, b \in \{0, 1, 2\}$) on $[0, 1]^2$.
-/
noncomputable def benchmark2DNodes (m : Fin 9) : EuclideanSpace ℝ (Fin 2) :=
  FiniteElement.TaylorHood.gridPoint 2 (m.val / 3) (m.val % 3)

theorem benchmark2DNodes_def (m : Fin 9) :
    benchmark2DNodes m = FiniteElement.TaylorHood.gridPoint 2 (m.val / 3) (m.val % 3) := by rfl

private noncomputable def benchmark2DCoordSlot (t : ℝ) : ℕ :=
  if t ≤ 0 then 0 else if t ≤ 1 / 2 then 1 else 2

/-- Vertex-to-node index map sending vertex `j` of triangle `K` in `[0, 1]^2` to `Fin 9`. -/
noncomputable def benchmark2DVertexIdx
    (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (j : Fin 3) : Fin 9 :=
  have h0 : benchmark2DCoordSlot (K.points j 0) ≤ 2 := by
    unfold benchmark2DCoordSlot; split_ifs <;> omega
  have h1 : benchmark2DCoordSlot (K.points j 1) ≤ 2 := by
    unfold benchmark2DCoordSlot; split_ifs <;> omega
  ⟨3 * benchmark2DCoordSlot (K.points j 0) + benchmark2DCoordSlot (K.points j 1), by omega⟩

/-- Two interior nonlocal observation centers $(1/4, 1/4)$ and $(3/4, 3/4)$ in $(0, 1)^2$. -/
noncomputable def benchmark2DObs : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![FiniteElement.TaylorHood.vec2 (1 / 4) (1 / 4), FiniteElement.TaylorHood.vec2 (3 / 4) (3 / 4)]

theorem benchmark2DObs_def :
    benchmark2DObs = ![FiniteElement.TaylorHood.vec2 (1 / 4) (1 / 4),
      FiniteElement.TaylorHood.vec2 (3 / 4) (3 / 4)] := by rfl

private lemma benchmark2DCoordSlot_half {a : ℕ} (ha : a ≤ 2) :
    benchmark2DCoordSlot ((a : ℝ) / 2) = a := by
  unfold benchmark2DCoordSlot; interval_cases a <;> norm_num

private lemma uniformTriMesh2_vertex_eq_node {K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hK : K ∈ FiniteElement.TaylorHood.uniformTriMesh 2 (by norm_num)) (v : Fin 3) :
    K.points v = benchmark2DNodes (benchmark2DVertexIdx K v) := by
  have hgrid : ∀ {a b : ℕ}, a ≤ 2 → b ≤ 2 →
      K.points v = FiniteElement.TaylorHood.gridPoint 2 a b →
      K.points v = benchmark2DNodes (benchmark2DVertexIdx K v) := fun {a b} ha hb hpt ↦ by
    have hs0 : benchmark2DCoordSlot (K.points v 0) = a := by
      rw [hpt, FiniteElement.TaylorHood.gridPoint_zero]; exact benchmark2DCoordSlot_half ha
    have hs1 : benchmark2DCoordSlot (K.points v 1) = b := by
      rw [hpt, FiniteElement.TaylorHood.gridPoint_one]; exact benchmark2DCoordSlot_half hb
    have hidx : (benchmark2DVertexIdx K v).val = 3 * a + b := by
      simp [benchmark2DVertexIdx, hs0, hs1]
    rw [benchmark2DNodes_def, hidx, hpt]
    have hdiv : (3 * a + b) / 3 = a := by omega
    have hmod : (3 * a + b) % 3 = b := by omega
    rw [hdiv, hmod]
  obtain ⟨i, j, rfl | rfl⟩ :=
    (FiniteElement.TaylorHood.mem_uniformTriMesh_iff (by norm_num)).mp hK <;>
  · have hi : i.val ≤ 1 := Nat.lt_succ_iff.mp i.isLt
    have hj : j.val ≤ 1 := Nat.lt_succ_iff.mp j.isLt
    fin_cases v <;> exact hgrid (by omega) (by omega) rfl

/-- Concrete two-dimensional conforming triangulation benchmark on $(0, 1)^2 \subset \mathbb{R}^2$
establishing conformity and mesh diameter $\sqrt{2} / 2$ of `uniformTriMesh 2`, vertex-to-node
compatibility across all $8$ triangles and $9$ lattice nodes, positive definiteness and determinant
$\ge 1$ of `lahNonlocalGoalMetricNonFlow` on every element, positive bounded nodal dynamic
localization radii, and nonzero forecast covariance with positive definite innovation covariance for
a three-member ensemble (`N_e = 3`). -/
theorem unitSquare2D_adaptiveNonlocalDABenchmark :
    let Ω := FiniteElement.TaylorHood.unitSquareOpen
    let mesh := FiniteElement.TaylorHood.uniformTriMesh 2 (by norm_num)
    let H_aniso : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 4]
    let H_ens : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ H_aniso
    let M_node : Fin 9 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun m ↦ hessianMetricTensor 1 (((m.val : ℝ) + 1) • H_aniso)
    let c := mtMidpointCutoff M_node
    let u_f : Fin 3 → Fin 9 → ℝ :=
      ![fun m ↦ -((m.val : ℝ) + 1), fun _ ↦ 0, fun m ↦ (m.val : ℝ) + 1]
    let H := nonlocalQuadMatrix mesh benchmark2DVertexIdx (gaussianKernel 1) benchmark2DObs
    FiniteElement.IsConformingMesh Ω mesh (2 + 2 * Real.sqrt 2) 1 ∧
      FiniteElement.simplexMeshDiam mesh = Real.sqrt 2 / 2 ∧
      (∀ K ∈ mesh, ∀ j : Fin 3, K.points j = benchmark2DNodes (benchmark2DVertexIdx K j)) ∧
      (∀ K ∈ mesh,
        (lahNonlocalGoalMetricNonFlow 1 H_ens 1 H_aniso (gaussianKernel 1)
          benchmark2DObs K).PosDef ∧
        1 ≤ (lahNonlocalGoalMetricNonFlow 1 H_ens 1 H_aniso (gaussianKernel 1)
          benchmark2DObs K).det) ∧
      (∀ m : Fin 9,
        0 < mtLocalizationRadius M_node c 1 m ∧
        1 * Real.exp (-(c - mtMinTruncatedDet M_node c) / (2 * mtMinTruncatedDet M_node c)) ≤
          mtLocalizationRadius M_node c 1 m ∧
        mtLocalizationRadius M_node c 1 m ≤ 1) ∧
      ProbabilityTheory.ensembleCovarianceMatrix u_f ≠ 0 ∧
      (H * ProbabilityTheory.ensembleCovarianceMatrix u_f * Hᵀ + 1).PosDef := by
  intro Ω mesh H_aniso H_ens M_node c u_f H
  have hM_node : ∀ m : Fin 9, (M_node m).PosDef := fun m ↦
    posDef_hessianMetricTensor zero_lt_one (((m.val : ℝ) + 1) • H_aniso)
  have hcov_ne : ProbabilityTheory.ensembleCovarianceMatrix u_f ≠ 0 := fun hzero ↦ by
    have h00 : ProbabilityTheory.ensembleCovarianceMatrix u_f 0 0 = 0 := by rw [hzero]; rfl
    have hmean : ProbabilityTheory.ensembleMean u_f 0 = 0 := by
      rw [ProbabilityTheory.ensembleMean_apply, Fin.sum_univ_three]; simp [u_f]
    rw [ProbabilityTheory.ensembleCovarianceMatrix_apply, hmean, Fin.sum_univ_three] at h00
    simp [u_f] at h00; norm_num at h00
  refine ⟨FiniteElement.isConformingMesh_uniformTriMesh 2 (by norm_num),
    by simpa using FiniteElement.simplexMeshDiam_uniformTriMesh 2 (by norm_num),
    fun K hK v ↦ uniformTriMesh2_vertex_eq_node hK v,
    fun K _ ↦ ⟨posDef_lahNonlocalGoalMetricNonFlow H_ens H_aniso (gaussianKernel 1)
        benchmark2DObs K zero_lt_one zero_lt_one,
      (det_lahNonlocalGoalMetricNonFlow_ge H_ens H_aniso (gaussianKernel 1)
        benchmark2DObs K zero_lt_one zero_lt_one 0 0).2.2⟩,
    fun m ↦ ⟨mtLocalizationRadius_pos M_node c zero_lt_one m,
      mtLocalizationRadius_bounds hM_node zero_lt_one
        (mtRawMinDet_le_mtMidpointCutoff M_node).1 m⟩,
    hcov_ne,
    ProbabilityTheory.posDef_kalmanInnovCov H
      (ProbabilityTheory.posSemidef_ensembleCovarianceMatrix (by norm_num : 2 ≤ 3) u_f)
      Matrix.PosDef.one⟩

end Papers.arxiv_2502_09754
