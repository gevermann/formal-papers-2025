module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanpeng Gong, Yida He, Yue Mei, Xiaoying
   Zhuang, Fei Qin, Timon Rabczuk, "Physics-Informed Kolmogorov-Arnold Networks for
   multi-material elasticity problems in electronic packaging", arXiv:2508.16999,
   https://arxiv.org/abs/2508.16999v1, DOI: https://doi.org/10.1016/j.apm.2026.116793. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.KolmogorovArnold.Basic
public import PaperLib.NumericalAnalysis.NeuralNetwork.KolmogorovArnold.SplineLayer
public import Papers.arxiv_2508_16999.ElasticityEnergy
public import Papers.arxiv_2508_16999.TriangularQuadrature

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# End-to-End PIKAN Methodology, Multi-Material Single-Network Exactness, and Hyperparameter Scaling

Formalization of Sections 3.1–3.2 (Kolmogorov–Arnold networks, coordinate normalization,
intermediate `tanh` range clamping, and admissible PIKAN predictors), Section 4 and Appendix A
(single-network multi-material variational and quadrature losses and exactness across material
interfaces versus smooth `tanh`-MLP rigidity), the Section 5 relative-loss early-stopping
criterion, and Appendix B (architecture depth scaling and non-nested uniform B-spline grid
refinement) from Yanpeng Gong, Yida He, Yue Mei, Xiaoying Zhuang, Fei Qin, and Timon Rabczuk,
*Physics-Informed Kolmogorov-Arnold Networks for multi-material elasticity problems in electronic
packaging* (`PIKAN_manuscritp.tex`, `arXiv:2508.16999`,
*Applied Mathematical Modelling* **156** (2026), 116793).

## Main declarations

* **Coordinate normalization & PIKAN admissible predictors**: `coordNormalize`,
  `coordNormalize2D`, `coordNormalize2D_mem_unit_square`, `coordNormalize2D_mem_symm_square`,
  `dispStrainField_comp_coordNormalize`, `pikanPredictor`, `pikanBSplinePredictor`,
  `pikanScalarPredictor`, `pikanBSplinePredictor_eq_of_mem_essentialBdy`,
  `pikanBSplinePredictor_coord_eq_of_mem`, `pikanBSplinePredictor_dirichletBoundaryLoss_eq_zero`,
  `pikanPredictor_hiddenAct_mem_Ioo`, `pikanPredictor_surjective_at_interior`,
  `pikanPredictor_continuous`, `pikanPredictor_contDiff`.
* **KAN layer parameter accounting & Line 382 summation-order note**:
  `kanTableOne_superposition_bridge`, `kanTableOne_param_decomposition`,
  `line382_repaired_scaled_layer_eq`, `line382_postSum_counterexample_two_five`.
* **Multi-material PIKAN losses & single-network interface exactness vs. `tanh`-MLP rigidity**:
  `pikanContinuumLoss`, `pikanContinuumLoss_eq_potentialEnergyLoss`, `pikanMultiMaterialQuadLoss`,
  `pikanBSplineMultiMaterialLoss`, `pikanCentroidMeshLoss`, `bimaterialStripExactDisp`,
  `bimaterialStrip_continuity_and_equilibrium`, `bimaterialStripEnergy`, `bimaterialStripAdmSpace`,
  `bimaterialStrip_isMinOn_energy`, `bimaterialStripBSplineParams`, `bimaterialStripKANChain`,
  `bimaterialStripDeepKANChain`, `bimaterialStrip_single_kan_exact`,
  `bimaterialStrip_pikanPredictor_global_min`, `bimaterialStrip_not_realizable_by_tanh_ann`.
* **Early stopping & Appendix B hyperparameter sensitivity**: `earlyStoppingRelChange`,
  `IsEarlyStoppedAt`, `isEarlyStoppedAt_self`, `isEarlyStoppedAt_const_mul_iff`,
  `abs_sub_lt_of_isEarlyStoppedAt`, `appendixB_arch_param_formulas`,
  `appendixB_depth_strict_hierarchy`, `appendixB_non_nested_uniform_knots`,
  `appendixB_grid_refinement_non_monotone_error`.

## Source correspondence

`PIKAN_manuscritp.tex`:
* Section 3.1 (`\label{sec:kan_overview}`, Eqs. (6)–(15),
  L380–382): `kanTableOne_superposition_bridge`, `kanTableOne_param_decomposition`,
  `line382_repaired_scaled_layer_eq`, `line382_postSum_counterexample_two_five`.
* Section 3.2: `coordNormalize`,
  `coordNormalize2D`, `dispStrainField_comp_coordNormalize`, `pikanPredictor`,
  `pikanBSplinePredictor`, `pikanScalarPredictor`, and boundary/range/smoothness theorems.
* Section 4 and Appendix A: `pikanContinuumLoss`, `pikanMultiMaterialQuadLoss`,
  `pikanBSplineMultiMaterialLoss`, `pikanCentroidMeshLoss`, `bimaterialStripExactDisp`,
  `bimaterialStrip_isMinOn_energy`, `bimaterialStrip_single_kan_exact`,
  `bimaterialStrip_pikanPredictor_global_min`, `bimaterialStrip_not_realizable_by_tanh_ann`.
* Section 5 (L1275 early stopping) and Appendix B: `earlyStoppingRelChange`, `IsEarlyStoppedAt`,
  `appendixB_arch_param_formulas`, `appendixB_depth_strict_hierarchy`,
  `appendixB_non_nested_uniform_knots`, `appendixB_grid_refinement_non_monotone_error`.

## Formalization notes

* **Section 3.1, line 382 (matrix-dimension and summation-order discrepancy)**: the shorthand
  $\boldsymbol{\Phi}_l^*(\mathbf{x}^{(l)}) = \boldsymbol{\Phi}_l(\mathbf{x}^{(l)}) \odot
  \mathbf{M}_l + \mathbf{W}_l \cdot \sigma(\mathbf{x}^{(l)})$ applies $\mathbf{M}_l \in
  \mathbb{R}^{N_{l+1} \times N_l}$ after row summation instead of entrywise prior to summation as
  in Eqs. (14)–(15) (`line382_repaired_scaled_layer_eq`,
  `line382_postSum_counterexample_two_five`).
-/

@[expose] public section

namespace Papers.arxiv_2508_16999

open Matrix MeasureTheory Set
open PaperLib
open scoped EuclideanGeometry RealInnerProductSpace

/-! ### 1. Geometric Coordinate Normalization and Fréchet Strain Scaling -/

section CoordinateNormalization

variable {d : ℕ}

/-- Characteristic-length coordinate normalization `x̃ = (1 / L) • x` mapping physical coordinates
into preset B-spline domains. -/
noncomputable def coordNormalize (L : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := (1 / L) • x

/-- Definitional expansion of `coordNormalize`. -/
theorem coordNormalize_def (L : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    coordNormalize L x = (1 / L) • x := rfl

@[simp, grind =] theorem coordNormalize_apply (L : ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    coordNormalize L x i = x i / L := by
  simp only [coordNormalize_def, PiLp.smul_apply, smul_eq_mul]; ring

/-- Planar 2D specialization `(x_A / L, y_A / L)` of `coordNormalize`. -/
noncomputable def coordNormalize2D (L : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := coordNormalize L x

/-- Definitional expansion of `coordNormalize2D`. -/
theorem coordNormalize2D_def (L : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    coordNormalize2D L x = coordNormalize L x := rfl

@[simp, grind =] theorem coordNormalize2D_zero (L : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    coordNormalize2D L x 0 = x 0 / L := coordNormalize_apply L x 0
@[simp, grind =] theorem coordNormalize2D_one (L : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    coordNormalize2D L x 1 = x 1 / L := coordNormalize_apply L x 1

/-- When `0 < H` and `H ≤ L`, `coordNormalize2D L` maps `[0, L] × [0, H]` into `[0, 1] × [0, 1]`. -/
theorem coordNormalize2D_mem_unit_square {L H : ℝ} (hH : 0 < H) (hHL : H ≤ L)
    {x : EuclideanSpace ℝ (Fin 2)} (hx0 : x 0 ∈ Set.Icc 0 L) (hx1 : x 1 ∈ Set.Icc 0 H) :
    coordNormalize2D L x 0 ∈ Set.Icc 0 1 ∧ coordNormalize2D L x 1 ∈ Set.Icc 0 1 := by
  have hL : 0 < L := lt_of_lt_of_le hH hHL
  simp only [coordNormalize2D_zero, coordNormalize2D_one]
  exact ⟨⟨div_nonneg hx0.1 hL.le, (div_le_one hL).mpr hx0.2⟩,
    ⟨div_nonneg hx1.1 hL.le, (div_le_one hL).mpr (hx1.2.trans hHL)⟩⟩

/-- When `0 < H` and `H ≤ L`, `coordNormalize2D L` maps `[-L, L] × [-H, H]` into
`[-1, 1] × [-1, 1]`. -/
theorem coordNormalize2D_mem_symm_square {L H : ℝ} (hH : 0 < H) (hHL : H ≤ L)
    {x : EuclideanSpace ℝ (Fin 2)} (hx0 : x 0 ∈ Set.Icc (-L) L) (hx1 : x 1 ∈ Set.Icc (-H) H) :
    coordNormalize2D L x 0 ∈ Set.Icc (-1) 1 ∧ coordNormalize2D L x 1 ∈ Set.Icc (-1) 1 := by
  have hL : 0 < L := lt_of_lt_of_le hH hHL
  simp only [coordNormalize2D_zero, coordNormalize2D_one]
  refine ⟨⟨?_, (div_le_one hL).mpr hx0.2⟩, ⟨?_, (div_le_one hL).mpr (hx1.2.trans hHL)⟩⟩
  · rw [le_div_iff₀ hL]; linarith [hx0.1]
  · rw [le_div_iff₀ hL]; linarith [hx1.1]

/-- Smoothness (`ContDiff ℝ r`) of `coordNormalize L` for every regularity order `r`. -/
theorem contDiff_coordNormalize (L : ℝ) {r : WithTop ℕ∞} :
    ContDiff ℝ r (coordNormalize (d := d) L) :=
  (contDiff_fun_id (E := EuclideanSpace ℝ (Fin d))).const_smul (1 / L)

/-- Exact Fréchet derivative `(1 / L) • id` of `coordNormalize L`. -/
theorem hasFDerivAt_coordNormalize (L : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (coordNormalize L)
      ((1 / L) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x :=
  (hasFDerivAt_id x).const_smul (1 / L)

/-- Chain rule for `HasFDerivAt` under `coordNormalize L`. -/
theorem hasFDerivAt_comp_coordNormalize {L : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {F' : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hF : HasFDerivAt F F' (coordNormalize L x)) :
    HasFDerivAt (fun z ↦ F (coordNormalize L z)) ((1 / L) • F') x := by
  refine (hF.comp x (hasFDerivAt_coordNormalize L x)).congr_fderiv ?_; ext v; simp

/-- Exact `fderiv` scaling under `coordNormalize L` for `L ≠ 0`. -/
theorem fderiv_comp_coordNormalize {L : ℝ} (hL : L ≠ 0)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun z ↦ F (coordNormalize L z)) x = (1 / L) • fderiv ℝ F (coordNormalize L x) := by
  by_cases hdiff : DifferentiableAt ℝ F (coordNormalize L x)
  · exact (hasFDerivAt_comp_coordNormalize hdiff.hasFDerivAt).fderiv
  · have hnot : ¬ DifferentiableAt ℝ (fun z ↦ F (coordNormalize L z)) x := fun hcomp ↦ by
      have hscale : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin d) ↦ L • w)
          (coordNormalize L x) :=
        ((hasFDerivAt_id (coordNormalize L x)).const_smul L).differentiableAt
      have hLx : L • coordNormalize L x = x := by
        ext i; simp [coordNormalize_apply, mul_div_cancel₀ _ hL]
      rw [← hLx] at hcomp
      have hback := hcomp.comp (coordNormalize L x) hscale
      have heq : ((fun z ↦ F (coordNormalize L z)) ∘ fun w ↦ L • w) = F :=
        funext fun w ↦ congrArg F (by ext i; simp [coordNormalize_apply, mul_div_cancel_left₀ _ hL])
      exact hdiff (heq ▸ hback)
    rw [fderiv_zero_of_not_differentiableAt hnot, fderiv_zero_of_not_differentiableAt hdiff]
    exact (smul_zero _).symm

/-- Exact displacement-gradient matrix scaling under `coordNormalize L` for `L ≠ 0`. -/
theorem dispGradMatrix_comp_coordNormalize {L : ℝ} (hL : L ≠ 0)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    dispGradMatrix (fun z ↦ F (coordNormalize L z)) x =
      (1 / L) • dispGradMatrix F (coordNormalize L x) := by
  apply Matrix.toEuclideanLin.injective
  ext v i
  rw [dispGradMatrix_toEuclideanLin, map_smul, LinearMap.smul_apply,
    dispGradMatrix_toEuclideanLin, fderiv_comp_coordNormalize hL]
  rfl

/-- Exact linearized strain scaling under `coordNormalize L` for `L ≠ 0`. -/
theorem dispStrainField_comp_coordNormalize {L : ℝ} (hL : L ≠ 0)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    dispStrainField (fun z ↦ F (coordNormalize L z)) x =
      (1 / L) • dispStrainField F (coordNormalize L x) := by
  ext i j
  simp only [dispStrainField_apply, dispGradMatrix_comp_coordNormalize hL, Matrix.smul_apply,
    smul_eq_mul]; ring

end CoordinateNormalization

/-! ### 2. End-to-End PIKAN Predictor, Table 1 Accounting, and Line 382 Discrepancy -/

section PIKANPredictorAndLayerTheory

variable {d : ℕ}

/-- End-to-end PIKAN admissible displacement predictor
`u^{pred}(x) = P(x) + D(x) ⊙ C.evalTanhEuclid σ (coordNormalize L x)`. -/
noncomputable def pikanPredictor (σ : ℝ → ℝ) {hs : List ℕ}
    (P D : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (L : ℝ)
    (C : NeuralNetwork.KANChain d d hs) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  admissibleDisp P D (fun z ↦ C.evalTanhEuclid σ (coordNormalize L z)) x

/-- Definitional expansion of `pikanPredictor`. -/
theorem pikanPredictor_def (σ : ℝ → ℝ) {hs : List ℕ}
    (P D : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (L : ℝ)
    (C : NeuralNetwork.KANChain d d hs) (x : EuclideanSpace ℝ (Fin d)) :
    pikanPredictor σ P D L C x =
      admissibleDisp P D (fun z ↦ C.evalTanhEuclid σ (coordNormalize L z)) x := rfl

/-- Uniform `[a, b]` clamped B-spline PIKAN predictor family parameterized by trainable tuples
`params : BSplineChainParams G k d d hs`. -/
noncomputable def pikanBSplinePredictor {G k : ℕ} (σ : ℝ → ℝ) {hs : List ℕ} (a b : ℝ)
    (P D : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (L : ℝ)
    (params : NeuralNetwork.BSplineChainParams G k d d hs)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  pikanPredictor σ P D L (NeuralNetwork.uniformBSplineKANChain a b params) x

/-- Definitional expansion of `pikanBSplinePredictor`. -/
theorem pikanBSplinePredictor_def {G k : ℕ} (σ : ℝ → ℝ) {hs : List ℕ} (a b : ℝ)
    (P D : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (L : ℝ)
    (params : NeuralNetwork.BSplineChainParams G k d d hs) (x : EuclideanSpace ℝ (Fin d)) :
    pikanBSplinePredictor σ a b P D L params x =
      pikanPredictor σ P D L (NeuralNetwork.uniformBSplineKANChain a b params) x := rfl

/-- Scalar-distance PIKAN predictor `P(x) + boundaryDistance Γu x • C.evalTanhEuclid σ (x / L)`. -/
noncomputable def pikanScalarPredictor (σ : ℝ → ℝ) {hs : List ℕ}
    (Γu : Set (EuclideanSpace ℝ (Fin d)))
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (L : ℝ)
    (C : NeuralNetwork.KANChain d d hs) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  scalarAdmissibleDisp P (boundaryDistance Γu) (fun z ↦ C.evalTanhEuclid σ (coordNormalize L z)) x

/-- Definitional expansion of `pikanScalarPredictor`. -/
theorem pikanScalarPredictor_def (σ : ℝ → ℝ) {hs : List ℕ}
    (Γu : Set (EuclideanSpace ℝ (Fin d)))
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (L : ℝ)
    (C : NeuralNetwork.KANChain d d hs) (x : EuclideanSpace ℝ (Fin d)) :
    pikanScalarPredictor σ Γu P L C x =
      scalarAdmissibleDisp P (boundaryDistance Γu)
        (fun z ↦ C.evalTanhEuclid σ (coordNormalize L z)) x := rfl

/-- **Exact essential Dirichlet BC enforcement**: for every parameter tuple `params`, every `L`,
and every `x ∈ Γu` where `D x = 0`, `pikanBSplinePredictor` matches `P x` identically. -/
theorem pikanBSplinePredictor_eq_of_mem_essentialBdy {G k : ℕ} (σ : ℝ → ℝ) {hs : List ℕ}
    (a b : ℝ) {Γu : Set (EuclideanSpace ℝ (Fin d))}
    {P D : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hD : ∀ x ∈ Γu, D x = 0)
    (L : ℝ) (params : NeuralNetwork.BSplineChainParams G k d d hs)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Γu) :
    pikanBSplinePredictor σ a b P D L params x = P x := by
  rw [pikanBSplinePredictor_def, pikanPredictor_def]
  exact admissibleDisp_eq_of_mem_essentialBdy hD hx

/-- Exact Dirichlet BC satisfaction for `pikanScalarPredictor` on `Γu`. -/
theorem pikanScalarPredictor_eq_of_mem (σ : ℝ → ℝ) {hs : List ℕ}
    {Γu : Set (EuclideanSpace ℝ (Fin d))}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (L : ℝ)
    (C : NeuralNetwork.KANChain d d hs) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Γu) :
    pikanScalarPredictor σ Γu P L C x = P x := by
  rw [pikanScalarPredictor_def]
  exact scalarAdmissibleDisp_boundaryDistance_eq_of_mem P _ hx

/-- **Exact split-component symmetry BC enforcement**: when `(D x).ofLp i = 0` on `Γc i`, the
`i`-th component of `pikanBSplinePredictor` matches `(P x).ofLp i` for all `params` and all `L`. -/
theorem pikanBSplinePredictor_coord_eq_of_mem {G k : ℕ} (σ : ℝ → ℝ) {hs : List ℕ} (a b : ℝ)
    {Γc : Fin d → Set (EuclideanSpace ℝ (Fin d))}
    {P D : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hD : ∀ i, ∀ x ∈ Γc i, (D x).ofLp i = 0) (L : ℝ)
    (params : NeuralNetwork.BSplineChainParams G k d d hs) {i : Fin d}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Γc i) :
    (pikanBSplinePredictor σ a b P D L params x).ofLp i = (P x).ofLp i := by
  rw [pikanBSplinePredictor_def, pikanPredictor_def]
  exact admissibleDisp_coord_eq_of_mem hD hx

/-- Identical vanishing of `NeuralNetwork.dirichletBoundaryLoss` for `pikanBSplinePredictor` across
all trainable B-spline parameters `params` and characteristic scales `L`. -/
theorem pikanBSplinePredictor_dirichletBoundaryLoss_eq_zero {ι_b : Type*} [Fintype ι_b]
    {G k : ℕ} (σ : ℝ → ℝ) {hs : List ℕ} (a b : ℝ) {Γu : Set (EuclideanSpace ℝ (Fin d))}
    {P D : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hD : ∀ x ∈ Γu, D x = 0)
    (pts_b : ι_b → EuclideanSpace ℝ (Fin d)) (hpts : ∀ j, pts_b j ∈ Γu) (L : ℝ)
    (params : NeuralNetwork.BSplineChainParams G k d d hs) :
    NeuralNetwork.dirichletBoundaryLoss P pts_b (pikanBSplinePredictor σ a b P D L params) = 0 :=
  dirichletBoundaryLoss_admissibleDisp_eq_zero hD pts_b hpts _

/-- **Hidden-layer `(-1, 1)` range containment**: every intermediate `tanh`-clamped hidden state
evaluated at `coordNormalize L x` lies strictly in `(-1, 1)`, preventing subsequent B-spline domain
overflow on `[-1, 1]`. -/
theorem pikanPredictor_hiddenAct_mem_Ioo (σ : ℝ → ℝ) {hs : List ℕ} (L : ℝ)
    (C : NeuralNetwork.KANChain d d hs) (x : EuclideanSpace ℝ (Fin d))
    (ℓ : Fin hs.length) (j : Fin (hs.get ℓ)) :
    C.hiddenAct σ (coordNormalize L x).ofLp ℓ j ∈ Set.Ioo (-1 : ℝ) 1 :=
  C.hiddenAct_mem_Ioo σ (coordNormalize L x).ofLp ℓ j

/-- **Unbounded output-range surjectivity at interior points**: when `1 ≤ hs.getLastD d` and every
component of `D x₀` is nonzero, `pikanPredictor` can attain any target physical displacement vector
`uTarget` of arbitrary magnitude at `x₀`. -/
theorem pikanPredictor_surjective_at_interior (σ : ℝ → ℝ) {hs : List ℕ}
    (hlast : 1 ≤ hs.getLastD d)
    (P D : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (L : ℝ)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hD : ∀ i, D x₀ i ≠ 0)
    (uTarget : EuclideanSpace ℝ (Fin d)) :
    ∃ C : NeuralNetwork.KANChain d d hs, pikanPredictor σ P D L C x₀ = uTarget := by
  let y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ (uTarget i - P x₀ i) / D x₀ i
  obtain ⟨C, hC⟩ := NeuralNetwork.exists_kanChain_evalTanhEuclid_eq hlast σ
    (coordNormalize L x₀) y
  refine ⟨C, ?_⟩
  ext i
  rw [pikanPredictor_def, admissibleDisp_def, PiLp.add_apply, hadamardEuclid_apply, hC]
  change P x₀ i + D x₀ i * ((uTarget i - P x₀ i) / D x₀ i) = uTarget i
  rw [mul_div_cancel₀ _ (hD i), add_sub_cancel]

/-- Continuity transfer for `pikanPredictor`. -/
theorem pikanPredictor_continuous {σ : ℝ → ℝ} {hs : List ℕ}
    {P D : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (L : ℝ)
    {C : NeuralNetwork.KANChain d d hs}
    (hP : Continuous P) (hD : Continuous D) (hC : C.HasContinuous) (hσ : Continuous σ) :
    Continuous (pikanPredictor σ P D L C) :=
  continuous_admissibleDisp hP hD
    ((hC.continuous_evalTanhEuclid hσ).comp (contDiff_coordNormalize (r := 0) L).continuous)

/-- Smoothness (`ContDiff ℝ r`) transfer for `pikanPredictor`. -/
theorem pikanPredictor_contDiff {r : WithTop ℕ∞} {σ : ℝ → ℝ} {hs : List ℕ}
    {P D : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (L : ℝ)
    {C : NeuralNetwork.KANChain d d hs}
    (hP : ContDiff ℝ r P) (hD : ContDiff ℝ r D)
    (hC : C.HasContDiff r) (hσ : ContDiff ℝ r σ) :
    ContDiff ℝ r (pikanPredictor σ P D L C) := by
  have hF : ContDiff ℝ r (fun z ↦ C.evalTanhEuclid σ (coordNormalize L z)) :=
    (hC.contDiff_evalTanhEuclid hσ).comp (contDiff_coordNormalize L)
  have hhad : ContDiff ℝ r
      (fun x ↦ hadamardEuclid (D x) (C.evalTanhEuclid σ (coordNormalize L x))) := by
    refine (PiLp.contDiff_toLp (p := 2)).comp (contDiff_pi.mpr fun i ↦ ?_)
    have hDi : ContDiff ℝ r (fun x ↦ (D x).ofLp i) :=
      (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i).comp ((PiLp.contDiff_ofLp (p := 2)).comp hD)
    have hFi : ContDiff ℝ r (fun x ↦ (C.evalTanhEuclid σ (coordNormalize L x)).ofLp i) :=
      (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i).comp ((PiLp.contDiff_ofLp (p := 2)).comp hF)
    exact hDi.mul hFi
  exact hP.add hhad

/-- Kolmogorov–Arnold two-layer superposition bridge: depth-`2` realization of arbitrary finite
univariate function superpositions on `ℝⁿ`. -/
theorem kanTableOne_superposition_bridge {n : ℕ}
    (inner : Fin (2 * n + 1) → Fin n → ℝ → ℝ) (outer : Fin (2 * n + 1) → ℝ → ℝ)
    (σ : ℝ → ℝ) (x : Fin n → ℝ) :
    (NeuralNetwork.kanSuperpositionChain inner outer).depth = 2 ∧
    (NeuralNetwork.kanSuperpositionChain inner outer).eval σ x 0 =
      ∑ h : Fin (2 * n + 1), outer h (∑ g : Fin n, inner h g (x g)) :=
  ⟨NeuralNetwork.depth_kanSuperpositionChain inner outer,
    NeuralNetwork.kanSuperpositionChain_eval inner outer σ x⟩

/-- Uniform-grid B-spline, scaling-factor, and base-weight trainable parameter decomposition for a
scaled residual KAN layer, together with the `[2, 5, 5, 5, 2]` (`G = 10, k = 3`) benchmark count. -/
theorem kanTableOne_param_decomposition (nIn nOut G k : ℕ) :
    NeuralNetwork.kanHeteroSplineParams (nIn := nIn) (nOut := nOut)
        (fun _ _ ↦ G) (fun _ _ ↦ k) =
      NeuralNetwork.kanUniformSplineParams nIn nOut G k ∧
    NeuralNetwork.kanScaledLayerParams nIn nOut G k =
      NeuralNetwork.kanUniformSplineParams nIn nOut G k + nIn * nOut + nIn * nOut ∧
    NeuralNetwork.kanArchParams [2, 5, 5, 5, 2] 10 3 = 1050 :=
  ⟨NeuralNetwork.kanHeteroSplineParams_const nIn nOut G k,
    NeuralNetwork.kanScaledLayerParams_eq_spline_add_scale_add_base nIn nOut G k, rfl⟩

/-- **Repaired matrix-before-row-sum formulation** of a scaled residual KAN layer: Hadamard scaling
applies entrywise to the `nOut × nIn` edge-evaluation matrix prior to row summation. -/
theorem line382_repaired_scaled_layer_eq {nIn nOut : ℕ} (σ : ℝ → ℝ)
    (layer : NeuralNetwork.ScaledKANLayer nIn nOut) (x : Fin nIn → ℝ) :
    layer.scaledMatrix x =
      Matrix.of (fun j i ↦ layer.scale j i * layer.toKANLayer.actMatrix x j i) ∧
    (layer.scaledMatrix x).mulVec (fun _ ↦ 1) + layer.baseWeight.mulVec (fun i ↦ σ (x i)) =
      layer.eval σ x :=
  ⟨layer.scaledMatrix_eq_entrywise x,
    layer.scaledMatrix_mulVec_one_add_baseWeight_mulVec σ x⟩

/-- **Summation-order separation on `(nIn, nOut) = (2, 5)`**: on the input transition of
`[2, 5, 5, 5, 2]`, the column count `2` of `layer.scale : Matrix (Fin 5) (Fin 2) ℝ` differs from
the length `5` of `layer.toKANLayer.eval x`, and there exists an explicit uniform linear B-spline
layer on `[0, 1]` (`G = 1, k = 1`, `M_{0,0} = 1 ≠ 2 = M_{0,1}`, `W = 0`) that no post-summation
vector `s : Fin 5 → ℝ` can match on `[0, 1]²`. -/
theorem line382_postSum_counterexample_two_five (σ : ℝ → ℝ) :
    Fintype.card (Fin 2) ≠ Fintype.card (Fin 5) ∧
    ∃ (coeff : Fin 5 → Fin 2 → Fin 2 → ℝ) (M : Matrix (Fin 5) (Fin 2) ℝ),
      let layer := NeuralNetwork.uniformBSplineScaledKANLayer 0 1 1 1 coeff M 0
      M 0 0 = 1 ∧ M 0 1 = 2 ∧
      ¬ ∃ s : Fin 5 → ℝ, ∀ x : Fin 2 → ℝ, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) →
          (fun j ↦ s j * layer.toKANLayer.eval x j) = layer.eval σ x := by
  refine ⟨by decide, fun _ _ ↦ ![0, 1],
    Matrix.of (fun j i ↦ if j = 0 then (if i = 0 then 1 else 2) else 0), rfl, rfl, ?_⟩
  rintro ⟨s, hs⟩
  let u := BSpline.clampedUniformKnot 1 1 0 1
  have hu1 : u 1 = 0 := BSpline.clampedUniformKnot_of_le 1 1 0 1 le_rfl
  have hu2 : u 2 = 1 := BSpline.clampedUniformKnot_of_ge le_rfl 0 1 le_rfl
  have hu3 : u 3 = 1 := BSpline.clampedUniformKnot_of_ge le_rfl 0 1 (by omega)
  have hlt : (0 : ℝ) < u 2 := by rw [hu2]; norm_num
  have h0 : NeuralNetwork.uniformBSplineEdgeAct 0 1 1 1 ![0, 1] 0 = 0 := by
    rw [NeuralNetwork.uniformBSplineEdgeAct_apply, NeuralNetwork.bsplineEdgeAct_apply,
      Fin.sum_univ_two]
    change (0 : ℝ) * BSpline.clampedBasis u 1 1 0 0 + 1 * BSpline.clampedBasis u 1 1 1 0 = 0
    rw [BSpline.clampedBasis_eq_basis_of_lt u 1 1 0 hlt,
      BSpline.clampedBasis_eq_basis_of_lt u 1 1 1 hlt, BSpline.basis_succ_apply,
      BSpline.basis_succ_apply]; simp [hu1, hu2, hu3]
  have h1 : NeuralNetwork.uniformBSplineEdgeAct 0 1 1 1 ![0, 1] 1 = 1 := by
    rw [NeuralNetwork.uniformBSplineEdgeAct_apply, NeuralNetwork.bsplineEdgeAct_apply,
      Fin.sum_univ_two]
    have hlt' : u 1 < u 2 := by rw [hu1, hu2]; norm_num
    have hr0 := BSpline.clampedBasis_right (n := 1) hlt' 0
    have hr1 := BSpline.clampedBasis_right (n := 1) hlt' 1
    rw [hu2] at hr0 hr1
    change (0 : ℝ) * BSpline.clampedBasis u 1 1 0 1 + 1 * BSpline.clampedBasis u 1 1 1 1 = 1
    rw [hr0, hr1]; norm_num
  have eq₀ := congr_fun (hs ![1, 0] fun i ↦ by fin_cases i <;> simp) 0
  have eq₁ := congr_fun (hs ![0, 1] fun i ↦ by fin_cases i <;> simp) 0
  have hne10 : ¬ ((1 : Fin 2) = 0) := by decide
  simp only [NeuralNetwork.KANLayer.eval_apply, NeuralNetwork.ScaledKANLayer.eval_apply,
    NeuralNetwork.ScaledKANLayer.toKANLayer_edgeAct,
    NeuralNetwork.uniformBSplineScaledKANLayer_edgeAct,
    NeuralNetwork.uniformBSplineScaledKANLayer_scale,
    NeuralNetwork.uniformBSplineScaledKANLayer_baseWeight, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.zero_apply, zero_mul, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1,
    hne10, ↓reduceIte] at eq₀ eq₁
  linarith

end PIKANPredictorAndLayerTheory

/-! ### 3. Multi-Material Single-Network Losses and Bimaterial Strip Exactness -/

section MultiMaterialSingleKAN

/-- Continuum multi-material PIKAN potential energy loss `∑ i, Ψ_{in}^{m_i}(u) - Ψ_{ex}(u)`. -/
noncomputable def pikanContinuumLoss {d n : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) (lamSub muSub : Fin n → ℝ)
    (pBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Ωs : Fin n → Set (EuclideanSpace ℝ (Fin d))) (Γσ : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ i : Fin n, internalStrainEnergy μ (fun _ ↦ lamSub i) (fun _ ↦ muSub i) (Ωs i) u) -
    externalWork ν pBar Γσ u

/-- Definitional expansion of `pikanContinuumLoss`. -/
theorem pikanContinuumLoss_def {d n : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) (lamSub muSub : Fin n → ℝ)
    (pBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Ωs : Fin n → Set (EuclideanSpace ℝ (Fin d))) (Γσ : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    pikanContinuumLoss μ ν lamSub muSub pBar Ωs Γσ u =
      (∑ i : Fin n, internalStrainEnergy μ (fun _ ↦ lamSub i) (fun _ ↦ muSub i) (Ωs i) u) -
        externalWork ν pBar Γσ u := rfl

/-- Bridge identifying `pikanContinuumLoss` with `potentialEnergyLoss` on `⋃ i, Ωs i`. -/
theorem pikanContinuumLoss_eq_potentialEnergyLoss {d n : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} {lamSub muSub : Fin n → ℝ}
    {lamField muField : EuclideanSpace ℝ (Fin d) → ℝ}
    {pBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ωs : Fin n → Set (EuclideanSpace ℝ (Fin d))} {Γσ : Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : ∀ i : Fin n, NullMeasurableSet (Ωs i) μ)
    (hdisj : Pairwise (fun i j ↦ AEDisjoint μ (Ωs i) (Ωs j)))
    (hlam : ∀ i, ∀ x ∈ Ωs i, lamField x = lamSub i)
    (hmu : ∀ i, ∀ x ∈ Ωs i, muField x = muSub i)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hint : ∀ i : Fin n, IntegrableOn
      (fun x ↦ lameStrainEnergyDensity (lamField x) (muField x) (dispStrainField u x))
      (Ωs i) μ) :
    pikanContinuumLoss μ ν lamSub muSub pBar Ωs Γσ u =
      potentialEnergyLoss μ ν lamField muField pBar (⋃ i, Ωs i) Γσ u := by
  rw [multiMaterialPotentialEnergy_eq_sum hmeas hdisj u hint, pikanContinuumLoss_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [internalStrainEnergy_def, internalStrainEnergy_def]
  exact setIntegral_congr_fun₀ (hmeas i) fun x hx ↦ by rw [hlam i x hx, hmu i x hx]

/-- Discrete multi-material weighted quadrature loss over material subdomains and traction boundary
sample points. -/
noncomputable def pikanMultiMaterialQuadLoss {n : ℕ} {κ : Fin n → Type*} [∀ i, Fintype (κ i)]
    {ι_σ : Type*} [Fintype ι_σ] (lamSub muSub : Fin n → ℝ)
    (domPts : (i : Fin n) → κ i → EuclideanSpace ℝ (Fin 2))
    (domAreas : (i : Fin n) → κ i → ℝ)
    (pBar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (tracPts : ι_σ → EuclideanSpace ℝ (Fin 2)) (tracWeights : ι_σ → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (∑ i : Fin n, weightedSampleQuad (domPts i) (domAreas i)
    (fun x ↦ lameStrainEnergyDensity (lamSub i) (muSub i) (dispStrainField u x))) -
    ∑ q : ι_σ, ⟪pBar (tracPts q), u (tracPts q)⟫ * tracWeights q

/-- Definitional expansion of `pikanMultiMaterialQuadLoss`. -/
theorem pikanMultiMaterialQuadLoss_def {n : ℕ} {κ : Fin n → Type*} [∀ i, Fintype (κ i)]
    {ι_σ : Type*} [Fintype ι_σ] (lamSub muSub : Fin n → ℝ)
    (domPts : (i : Fin n) → κ i → EuclideanSpace ℝ (Fin 2))
    (domAreas : (i : Fin n) → κ i → ℝ)
    (pBar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (tracPts : ι_σ → EuclideanSpace ℝ (Fin 2)) (tracWeights : ι_σ → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    pikanMultiMaterialQuadLoss lamSub muSub domPts domAreas pBar tracPts tracWeights u =
      (∑ i : Fin n, weightedSampleQuad (domPts i) (domAreas i)
        (fun x ↦ lameStrainEnergyDensity (lamSub i) (muSub i) (dispStrainField u x))) -
        ∑ q : ι_σ, ⟪pBar (tracPts q), u (tracPts q)⟫ * tracWeights q := rfl

/-- **End-to-end Algorithm 1 (`\label{alg:pikan_multimaterial}`, Appendix A) discrete PIKAN
objective** as a function of trainable uniform B-spline KAN parameters
`params : BSplineChainParams G k 2 2 hs`: normalizes physical domain and traction coordinates via
`coordNormalize L` inside `pikanBSplinePredictor`, evaluates the single admissible B-spline KAN
displacement field, sums subdomain strain-energy weighted quadratures across all `n` material
regions, and subtracts the external traction quadrature work. -/
noncomputable def pikanBSplineMultiMaterialLoss {n G k : ℕ}
    {κ : Fin n → Type*} [∀ i, Fintype (κ i)] {ι_σ : Type*} [Fintype ι_σ]
    (σ : ℝ → ℝ) {hs : List ℕ} (a b : ℝ)
    (P D : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (L : ℝ)
    (lamSub muSub : Fin n → ℝ)
    (domPts : (i : Fin n) → κ i → EuclideanSpace ℝ (Fin 2))
    (domAreas : (i : Fin n) → κ i → ℝ)
    (pBar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (tracPts : ι_σ → EuclideanSpace ℝ (Fin 2)) (tracWeights : ι_σ → ℝ)
    (params : NeuralNetwork.BSplineChainParams G k 2 2 hs) : ℝ :=
  pikanMultiMaterialQuadLoss lamSub muSub domPts domAreas pBar tracPts tracWeights
    (pikanBSplinePredictor σ a b P D L params)

/-- Definitional expansion of `pikanBSplineMultiMaterialLoss`. -/
theorem pikanBSplineMultiMaterialLoss_def {n G k : ℕ}
    {κ : Fin n → Type*} [∀ i, Fintype (κ i)] {ι_σ : Type*} [Fintype ι_σ]
    (σ : ℝ → ℝ) {hs : List ℕ} (a b : ℝ)
    (P D : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (L : ℝ)
    (lamSub muSub : Fin n → ℝ)
    (domPts : (i : Fin n) → κ i → EuclideanSpace ℝ (Fin 2))
    (domAreas : (i : Fin n) → κ i → ℝ)
    (pBar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (tracPts : ι_σ → EuclideanSpace ℝ (Fin 2)) (tracWeights : ι_σ → ℝ)
    (params : NeuralNetwork.BSplineChainParams G k 2 2 hs) :
    pikanBSplineMultiMaterialLoss σ a b P D L lamSub muSub domPts domAreas pBar tracPts
      tracWeights params =
      pikanMultiMaterialQuadLoss lamSub muSub domPts domAreas pBar tracPts tracWeights
        (pikanBSplinePredictor σ a b P D L params) := rfl

/-- Explicit Algorithm 1 quadrature expansion displaying `coordNormalize L`,
`uniformBSplineKANChain`, `admissibleDisp`, subdomain strain-energy weighted quadrature, and
traction boundary quadrature. -/
theorem pikanBSplineMultiMaterialLoss_eq_expanded {n G k : ℕ}
    {κ : Fin n → Type*} [∀ i, Fintype (κ i)] {ι_σ : Type*} [Fintype ι_σ]
    (σ : ℝ → ℝ) {hs : List ℕ} (a b : ℝ)
    (P D : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (L : ℝ)
    (lamSub muSub : Fin n → ℝ)
    (domPts : (i : Fin n) → κ i → EuclideanSpace ℝ (Fin 2))
    (domAreas : (i : Fin n) → κ i → ℝ)
    (pBar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (tracPts : ι_σ → EuclideanSpace ℝ (Fin 2)) (tracWeights : ι_σ → ℝ)
    (params : NeuralNetwork.BSplineChainParams G k 2 2 hs) :
    pikanBSplineMultiMaterialLoss σ a b P D L lamSub muSub domPts domAreas pBar tracPts
      tracWeights params =
      (∑ i : Fin n, weightedSampleQuad (domPts i) (domAreas i)
        (fun x ↦ lameStrainEnergyDensity (lamSub i) (muSub i)
          (dispStrainField (admissibleDisp P D (fun z ↦
            (NeuralNetwork.uniformBSplineKANChain a b params).evalTanhEuclid σ
              (coordNormalize L z))) x))) -
        ∑ q : ι_σ, ⟪pBar (tracPts q),
          admissibleDisp P D (fun z ↦
            (NeuralNetwork.uniformBSplineKANChain a b params).evalTanhEuclid σ
              (coordNormalize L z)) (tracPts q)⟫ * tracWeights q := rfl

/-- Triangular centroid-mesh specialization of `pikanMultiMaterialQuadLoss`. -/
noncomputable def pikanCentroidMeshLoss {n : ℕ} {κ : Fin n → Type*} [∀ i, Fintype (κ i)]
    {ι_σ : Type*} [Fintype ι_σ] (lamSub muSub : Fin n → ℝ)
    (subMeshes : (i : Fin n) → κ i → PlanarTriangle)
    (pBar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (tracPts : ι_σ → EuclideanSpace ℝ (Fin 2)) (tracWeights : ι_σ → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  pikanMultiMaterialQuadLoss lamSub muSub
    (fun i k ↦ (subMeshes i k).centroid) (fun i k ↦ (subMeshes i k).area)
    pBar tracPts tracWeights u

/-- Expressing `pikanCentroidMeshLoss` via `centroidMeshQuad` on each material subdomain. -/
theorem pikanCentroidMeshLoss_eq_sum_centroidMeshQuad {n : ℕ} {κ : Fin n → Type*}
    [∀ i, Fintype (κ i)] {ι_σ : Type*} [Fintype ι_σ] (lamSub muSub : Fin n → ℝ)
    (subMeshes : (i : Fin n) → κ i → PlanarTriangle)
    (pBar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (tracPts : ι_σ → EuclideanSpace ℝ (Fin 2)) (tracWeights : ι_σ → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    pikanCentroidMeshLoss lamSub muSub subMeshes pBar tracPts tracWeights u =
      (∑ i : Fin n, centroidMeshQuad (subMeshes i)
        (fun x ↦ lameStrainEnergyDensity (lamSub i) (muSub i) (dispStrainField u x))) -
        ∑ q : ι_σ, ⟪pBar (tracPts q), u (tracPts q)⟫ * tracWeights q := rfl

/-! #### 2D Bimaterial Strip Equilibrium, Single-KAN Exactness, and `tanh`-MLP Impossibility -/

/-- Full 2D unit-square bimaterial strip domain `[0, 1] × [0, 1]`. -/
def bimaterialStripDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc 0 1 ∧ x 1 ∈ Set.Icc 0 1}

/-- Clamped left boundary `{x | x 0 = 0}` of the bimaterial strip. -/
def bimaterialStripClampedBdy : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 = 0}

/-- Exact piecewise-linear axial displacement profile `u_x(x_0)` on the 2D bimaterial strip. -/
noncomputable def bimaterialStripExactUx (mu₁ mu₂ pBar t : ℝ) : ℝ :=
  if t ≤ 1 / 2 then (pBar / (2 * mu₁)) * t
  else (pBar / (2 * mu₁)) * (1 / 2) + (pBar / (2 * mu₂)) * (t - 1 / 2)

/-- Exact 2D equilibrium displacement field `(u_x(x_0), 0)` of the two-material elastic strip. -/
noncomputable def bimaterialStripExactDisp (mu₁ mu₂ pBar : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[bimaterialStripExactUx mu₁ mu₂ pBar (x 0), 0]

/-- Definitional expansion of `bimaterialStripExactDisp`. -/
theorem bimaterialStripExactDisp_def (mu₁ mu₂ pBar : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    bimaterialStripExactDisp mu₁ mu₂ pBar x =
      !₂[bimaterialStripExactUx mu₁ mu₂ pBar (x 0), 0] := rfl

private lemma bimaterialStrip_affine_hasFDerivAt (s c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ !₂[s * y 0 + c, 0])
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![s, (0 : ℝ)])) x := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![s, (0 : ℝ)]
  have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ !₂[s * y 0 + c, (0 : ℝ)]) =
      fun y ↦ A.toEuclideanLin y + !₂[c, 0] := by
    ext y i; fin_cases i <;>
      simp [A, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [hfun]
  exact ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) A).hasFDerivAt (x := x)).add_const !₂[c, 0]

private lemma bimaterialStrip_affine_dispStrain (s c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    dispStrainField (fun y : EuclideanSpace ℝ (Fin 2) ↦ !₂[s * y 0 + c, 0]) x =
      Matrix.diagonal ![s, (0 : ℝ)] := by
  have hfderiv := bimaterialStrip_affine_hasFDerivAt s c x
  have hgrad : dispGradMatrix (fun y : EuclideanSpace ℝ (Fin 2) ↦ !₂[s * y 0 + c, 0]) x =
      Matrix.diagonal ![s, (0 : ℝ)] := by
    apply Matrix.toEuclideanLin.injective
    ext v i; rw [dispGradMatrix_toEuclideanLin, hfderiv.fderiv]; rfl
  ext i j; rw [dispStrainField_apply, hgrad]
  by_cases hij : i = j
  · subst hij; ring
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij)]

private lemma bimaterialStripExactDisp_ev_left (mu₁ mu₂ pBar : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x 0 < 1 / 2) :
    bimaterialStripExactDisp mu₁ mu₂ pBar =ᶠ[nhds x]
      fun y : EuclideanSpace ℝ (Fin 2) ↦ !₂[(pBar / (2 * mu₁)) * y 0 + 0, 0] := by
  have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 2) | y 0 < (1 / 2 : ℝ)} :=
    isOpen_lt ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)) continuous_const
  filter_upwards [hopen.mem_nhds hx] with y hy
  have hle : y 0 ≤ 1 / 2 := le_of_lt hy
  ext i; fin_cases i
  · change bimaterialStripExactUx mu₁ mu₂ pBar (y 0) = (pBar / (2 * mu₁)) * y 0 + 0
    rw [bimaterialStripExactUx, ite_eq_left_iff.mpr fun h ↦ absurd hle h, add_zero]
  · rfl

private lemma bimaterialStripExactDisp_ev_right (mu₁ mu₂ pBar : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : 1 / 2 < x 0) :
    bimaterialStripExactDisp mu₁ mu₂ pBar =ᶠ[nhds x]
      fun y : EuclideanSpace ℝ (Fin 2) ↦
        !₂[(pBar / (2 * mu₂)) * y 0 + ((pBar / (2 * mu₁) - pBar / (2 * mu₂)) * (1 / 2)), 0] := by
  have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 2) | (1 / 2 : ℝ) < y 0} :=
    isOpen_lt continuous_const ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _))
  filter_upwards [hopen.mem_nhds hx] with y hy
  have hnot : ¬ y 0 ≤ 1 / 2 := not_le_of_gt hy
  ext i; fin_cases i
  · dsimp only [bimaterialStripExactDisp]
    change bimaterialStripExactUx mu₁ mu₂ pBar (y 0) =
      (pBar / (2 * mu₂)) * y 0 + ((pBar / (2 * mu₁) - pBar / (2 * mu₂)) * (1 / 2))
    rw [bimaterialStripExactUx, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]; ring
  · rfl

private lemma bimaterialStrip_dispStrain_of_ev_affine
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} {s c : ℝ}
    (hev : u =ᶠ[nhds x] fun y : EuclideanSpace ℝ (Fin 2) ↦ !₂[s * y 0 + c, 0]) :
    dispStrainField u x = Matrix.diagonal ![s, (0 : ℝ)] := by
  have hf := hev.fderiv_eq (𝕜 := ℝ)
  have hgrad : dispGradMatrix u x =
      dispGradMatrix (fun y : EuclideanSpace ℝ (Fin 2) ↦ !₂[s * y 0 + c, 0]) x := by
    apply Matrix.toEuclideanLin.injective
    ext v i; simp [dispGradMatrix_toEuclideanLin, hf]
  rw [← bimaterialStrip_affine_dispStrain s c x]
  ext i j; simp [dispStrainField_apply, hgrad]

private lemma bimaterialStripExactDisp_strain_left {mu₁ mu₂ pBar : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x 0 < 1 / 2) :
    dispStrainField (bimaterialStripExactDisp mu₁ mu₂ pBar) x =
      Matrix.diagonal ![pBar / (2 * mu₁), (0 : ℝ)] :=
  bimaterialStrip_dispStrain_of_ev_affine (bimaterialStripExactDisp_ev_left mu₁ mu₂ pBar hx)

private lemma bimaterialStripExactDisp_strain_right {mu₁ mu₂ pBar : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : 1 / 2 < x 0) :
    dispStrainField (bimaterialStripExactDisp mu₁ mu₂ pBar) x =
      Matrix.diagonal ![pBar / (2 * mu₂), (0 : ℝ)] :=
  bimaterialStrip_dispStrain_of_ev_affine (bimaterialStripExactDisp_ev_right mu₁ mu₂ pBar hx)

private lemma continuous_bimaterialStripExactUx (mu₁ mu₂ pBar : ℝ) :
    Continuous (bimaterialStripExactUx mu₁ mu₂ pBar) := by
  let g : ℝ → ℝ := fun t ↦ (pBar / (2 * mu₁)) * (1 / 2) +
    ((pBar / (2 * mu₂) + pBar / (2 * mu₁)) / 2) * (t - 1 / 2) +
    ((pBar / (2 * mu₂) - pBar / (2 * mu₁)) / 2) * |t - 1 / 2|
  refine (by fun_prop : Continuous g).congr fun t ↦ ?_
  by_cases ht : t ≤ 1 / 2
  · simp only [bimaterialStripExactUx, ht, ↓reduceIte, g, abs_of_nonpos (sub_nonpos.mpr ht)]; ring
  · simp only [bimaterialStripExactUx, ht, ↓reduceIte, g,
      abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge ht))]; ring

/-- **Continuity, clamped BC, discontinuous strain, and continuous normal stress** of
`bimaterialStripExactDisp` across the material interface `x 0 = 1 / 2`. -/
theorem bimaterialStrip_continuity_and_equilibrium {mu₁ mu₂ pBar : ℝ}
    (hmu₁ : mu₁ ≠ 0) (hmu₂ : mu₂ ≠ 0) (hne : mu₁ ≠ mu₂) (hp : pBar ≠ 0) :
    Continuous (bimaterialStripExactDisp mu₁ mu₂ pBar) ∧
    (∀ x ∈ bimaterialStripClampedBdy, bimaterialStripExactDisp mu₁ mu₂ pBar x = 0) ∧
    (∀ xL xR : EuclideanSpace ℝ (Fin 2), xL 0 < 1 / 2 → 1 / 2 < xR 0 →
      dispStrainField (bimaterialStripExactDisp mu₁ mu₂ pBar) xL 0 0 ≠
        dispStrainField (bimaterialStripExactDisp mu₁ mu₂ pBar) xR 0 0 ∧
      lameStressTensor 0 mu₁ (dispStrainField (bimaterialStripExactDisp mu₁ mu₂ pBar) xL) =
        Matrix.diagonal ![pBar, 0] ∧
      lameStressTensor 0 mu₂ (dispStrainField (bimaterialStripExactDisp mu₁ mu₂ pBar) xR) =
        Matrix.diagonal ![pBar, 0]) := by
  have hcont : Continuous (bimaterialStripExactDisp mu₁ mu₂ pBar) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact (continuous_bimaterialStripExactUx mu₁ mu₂ pBar).comp
        ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _))
    · exact continuous_const
  refine ⟨hcont, fun x hx ↦ ?_, fun xL xR hxL hxR ↦ ?_⟩
  · ext i; fin_cases i
    · change bimaterialStripExactUx mu₁ mu₂ pBar (x 0) = 0; rw [hx]; simp [bimaterialStripExactUx]
    · rfl
  · rw [bimaterialStripExactDisp_strain_left hxL, bimaterialStripExactDisp_strain_right hxR]
    refine ⟨?_, ?_, ?_⟩
    · simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
      intro heq
      rw [div_eq_div_iff (mul_ne_zero two_ne_zero hmu₁) (mul_ne_zero two_ne_zero hmu₂)] at heq
      exact hne (by linarith [mul_left_cancel₀ hp heq.symm])
    · ext i j; fin_cases i <;> fin_cases j <;> simp [lameStressTensor_apply]; field_simp [hmu₁]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [lameStressTensor_apply]; field_simp [hmu₂]

/-- Continuum two-material potential energy functional on `[0, 1] × [0, 1]`. -/
noncomputable def bimaterialStripEnergy (mu₁ mu₂ pBar : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..(1 / 2),
    lameStrainEnergyDensity 0 mu₁ (dispStrainField u !₂[x, y])) +
  (∫ y in (0 : ℝ)..1, ∫ x in (1 / 2 : ℝ)..1,
    lameStrainEnergyDensity 0 mu₂ (dispStrainField u !₂[x, y])) -
  ∫ y in (0 : ℝ)..1, pBar * (u !₂[1, y]) 0

/-- Infinite-dimensional space of continuous piecewise-differentiable admissible 2D displacement
fields on `[0, 1]²` vanishing on the clamped left boundary `x 0 = 0`. -/
def bimaterialStripAdmSpace (mu₁ mu₂ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :=
  {u | (∀ y ∈ Set.Icc (0 : ℝ) 1, u !₂[0, y] = 0) ∧
    (∀ y ∈ Set.Icc (0 : ℝ) 1, ContinuousOn (fun x ↦ (u !₂[x, y]) 0) (Set.Icc 0 1)) ∧
    (∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2), DifferentiableAt ℝ u !₂[x, y]) ∧
    (∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Ioo (1 / 2 : ℝ) 1, DifferentiableAt ℝ u !₂[x, y]) ∧
    (∀ y ∈ Set.Icc (0 : ℝ) 1, IntervalIntegrable
      (fun x ↦ lameStrainEnergyDensity 0 mu₁ (dispStrainField u !₂[x, y])) volume 0 (1 / 2)) ∧
    (∀ y ∈ Set.Icc (0 : ℝ) 1, IntervalIntegrable
      (fun x ↦ lameStrainEnergyDensity 0 mu₂ (dispStrainField u !₂[x, y])) volume (1 / 2) 1) ∧
    (∀ y ∈ Set.Icc (0 : ℝ) 1, IntervalIntegrable
      (fun x ↦ dispStrainField u !₂[x, y] 0 0) volume 0 (1 / 2)) ∧
    (∀ y ∈ Set.Icc (0 : ℝ) 1, IntervalIntegrable
      (fun x ↦ dispStrainField u !₂[x, y] 0 0) volume (1 / 2) 1) ∧
    IntervalIntegrable (fun y ↦ ∫ x in (0 : ℝ)..(1 / 2),
      lameStrainEnergyDensity 0 mu₁ (dispStrainField u !₂[x, y])) volume 0 1 ∧
    IntervalIntegrable (fun y ↦ ∫ x in (1 / 2 : ℝ)..1,
      lameStrainEnergyDensity 0 mu₂ (dispStrainField u !₂[x, y])) volume 0 1 ∧
    IntervalIntegrable (fun y ↦ (u !₂[1, y]) 0) volume 0 1}

private lemma hasDerivAt_ux_eq_dispStrainField_zero_zero
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {x y : ℝ}
    (hu : DifferentiableAt ℝ u !₂[x, y]) :
    HasDerivAt (fun t : ℝ ↦ (u !₂[t, y]) 0) (dispStrainField u !₂[x, y] 0 0) x := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have hγ : HasDerivAt (fun t : ℝ ↦ t • e₀ + !₂[0, y]) e₀ x := by
    simpa [one_smul] using ((hasDerivAt_id' x).smul_const e₀).add_const (!₂[0, y])
  have hpath : (fun t : ℝ ↦ t • e₀ + !₂[0, y]) = fun t : ℝ ↦ !₂[t, y] := by
    ext t i; fin_cases i <;> simp [e₀]
  rw [hpath] at hγ
  have hcomp := (innerSL ℝ e₀).hasFDerivAt.comp_hasDerivAt x (hu.hasFDerivAt.comp_hasDerivAt x hγ)
  have hproj : ∀ v : EuclideanSpace ℝ (Fin 2), ⟪e₀, v⟫ = v 0 := fun v ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
    simp [e₀]
  have hdval : ⟪e₀, fderiv ℝ u !₂[x, y] e₀⟫ = dispStrainField u !₂[x, y] 0 0 := by
    rw [hproj, ← dispGradMatrix_toEuclideanLin]
    simp only [e₀, dispStrainField_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  refine (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · dsimp only [Function.comp_apply, innerSL_apply_apply]; exact (hproj _).symm
  · rw [innerSL_apply_apply, hdval]

private lemma lameStrainEnergyDensity_zero_lam_diagonal (mu s : ℝ) :
    lameStrainEnergyDensity 0 mu (Matrix.diagonal ![s, (0 : ℝ)]) = mu * s ^ 2 := by
  rw [lameStrainEnergyDensity_def, strainEnergyDensity_def, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, lameStressTensor_apply, zero_mul, zero_add]
  have h01 : Matrix.diagonal ![s, (0 : ℝ)] 0 1 = 0 := Matrix.diagonal_apply_ne _ (by decide)
  have h10 : Matrix.diagonal ![s, (0 : ℝ)] 1 0 = 0 := Matrix.diagonal_apply_ne _ (by decide)
  rw [h01, h10, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma lameStrainEnergyDensity_zero_lam_ge {mu : ℝ} (hmu : 0 < mu) (pBar : ℝ)
    (ε : Matrix (Fin 2) (Fin 2) ℝ) :
    pBar * ε 0 0 - pBar ^ 2 / (4 * mu) ≤ lameStrainEnergyDensity 0 mu ε := by
  have hexp : lameStrainEnergyDensity 0 mu ε =
      mu * (ε 0 0 ^ 2 + ε 0 1 ^ 2 + ε 1 0 ^ 2 + ε 1 1 ^ 2) := by
    rw [lameStrainEnergyDensity_def, strainEnergyDensity_def]
    simp only [Fin.sum_univ_two, lameStressTensor_apply, zero_mul, zero_add]; ring
  rw [hexp]
  have hsq : 0 ≤ mu * (ε 0 0 - pBar / (2 * mu)) ^ 2 +
      mu * (ε 0 1 ^ 2 + ε 1 0 ^ 2 + ε 1 1 ^ 2) := by positivity
  have hid : mu * (ε 0 0 ^ 2 + ε 0 1 ^ 2 + ε 1 0 ^ 2 + ε 1 1 ^ 2) -
      (pBar * ε 0 0 - pBar ^ 2 / (4 * mu)) =
      mu * (ε 0 0 - pBar / (2 * mu)) ^ 2 + mu * (ε 0 1 ^ 2 + ε 1 0 ^ 2 + ε 1 1 ^ 2) := by
    field_simp [hmu.ne']; ring
  linarith

/-- **Global variational optimality of `bimaterialStripExactDisp`**: for `0 < mu₁` and `0 < mu₂`,
`bimaterialStripExactDisp mu₁ mu₂ pBar` belongs to `bimaterialStripAdmSpace mu₁ mu₂`, evaluates to
exact minimum energy `-(pBar ^ 2 / (8 * mu₁) + pBar ^ 2 / (8 * mu₂))`, and globally minimizes
`bimaterialStripEnergy mu₁ mu₂ pBar` over all `u ∈ bimaterialStripAdmSpace mu₁ mu₂`. -/
theorem bimaterialStrip_isMinOn_energy {mu₁ mu₂ : ℝ} (hmu₁ : 0 < mu₁) (hmu₂ : 0 < mu₂)
    (pBar : ℝ) :
    let uStar := bimaterialStripExactDisp mu₁ mu₂ pBar
    uStar ∈ bimaterialStripAdmSpace mu₁ mu₂ ∧
    bimaterialStripEnergy mu₁ mu₂ pBar uStar =
      -(pBar ^ 2 / (8 * mu₁) + pBar ^ 2 / (8 * mu₂)) ∧
    IsMinOn (bimaterialStripEnergy mu₁ mu₂ pBar) (bimaterialStripAdmSpace mu₁ mu₂) uStar := by
  intro uStar
  have hdiffL : ∀ y, ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2), DifferentiableAt ℝ uStar !₂[x, y] :=
    fun y x hx ↦ ((bimaterialStrip_affine_hasFDerivAt (pBar / (2 * mu₁)) 0 !₂[x, y]
      ).congr_of_eventuallyEq (bimaterialStripExactDisp_ev_left mu₁ mu₂ pBar hx.2)).differentiableAt
  have hdiffR : ∀ y, ∀ x ∈ Set.Ioo (1 / 2 : ℝ) 1, DifferentiableAt ℝ uStar !₂[x, y] :=
    fun y x hx ↦
      ((bimaterialStrip_affine_hasFDerivAt (pBar / (2 * mu₂))
        ((pBar / (2 * mu₁) - pBar / (2 * mu₂)) * (1 / 2)) !₂[x, y]).congr_of_eventuallyEq
        (bimaterialStripExactDisp_ev_right mu₁ mu₂ pBar hx.1)).differentiableAt
  have hae_strainL : (fun x ↦ dispStrainField uStar !₂[x, 0])
      =ᶠ[ae (volume.restrict (Set.uIoc 0 (1 / 2)))]
        fun _ ↦ Matrix.diagonal ![pBar / (2 * mu₁), (0 : ℝ)] := by
    have hne : ∀ᵐ x ∂volume, x ≠ (1 / 2 : ℝ) := by rw [ae_iff]; simp
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hne] with x hxne hxmem
    rw [Set.uIoc_of_le (by norm_num)] at hxmem
    exact bimaterialStripExactDisp_strain_left (lt_of_le_of_ne hxmem.2 hxne)
  have hae_strainR : (fun x ↦ dispStrainField uStar !₂[x, 0])
      =ᶠ[ae (volume.restrict (Set.uIoc (1 / 2) 1))]
        fun _ ↦ Matrix.diagonal ![pBar / (2 * mu₂), (0 : ℝ)] := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    refine Filter.Eventually.of_forall fun x hxmem ↦ ?_
    rw [Set.uIoc_of_le (by norm_num)] at hxmem
    exact bimaterialStripExactDisp_strain_right hxmem.1
  have hstrain_y : ∀ x y : ℝ, dispStrainField uStar !₂[x, y] = dispStrainField uStar !₂[x, 0] := by
    intro x y
    have hshift : uStar = fun z : EuclideanSpace ℝ (Fin 2) ↦ uStar (z + !₂[0, -y]) := by
      ext z i; fin_cases i <;> simp [uStar, bimaterialStripExactDisp]
    have hgrad : dispGradMatrix uStar !₂[x, y] = dispGradMatrix uStar !₂[x, 0] := by
      apply Matrix.toEuclideanLin.injective
      ext v i
      rw [dispGradMatrix_toEuclideanLin, dispGradMatrix_toEuclideanLin]
      conv_lhs => rw [hshift]
      have hd := fderiv_comp_add_right (𝕜 := ℝ) (f := uStar) (x := !₂[x, y]) !₂[0, -y]
      have hpt : (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) + !₂[0, -y] = !₂[x, 0] := by
        ext k; fin_cases k <;> simp
      rw [hd, hpt]
    ext i j; simp [dispStrainField_apply, hgrad]
  have haeL : ∀ y : ℝ, (fun x ↦ lameStrainEnergyDensity 0 mu₁ (dispStrainField uStar !₂[x, y]))
      =ᶠ[ae (volume.restrict (Set.uIoc 0 (1 / 2)))] fun _ ↦ pBar ^ 2 / (4 * mu₁) := fun y ↦ by
    filter_upwards [hae_strainL] with x hx
    rw [hstrain_y, hx, lameStrainEnergyDensity_zero_lam_diagonal]; field_simp [hmu₁.ne']; ring
  have haeR : ∀ y : ℝ, (fun x ↦ lameStrainEnergyDensity 0 mu₂ (dispStrainField uStar !₂[x, y]))
      =ᶠ[ae (volume.restrict (Set.uIoc (1 / 2) 1))] fun _ ↦ pBar ^ 2 / (4 * mu₂) := fun y ↦ by
    filter_upwards [hae_strainR] with x hx
    rw [hstrain_y, hx, lameStrainEnergyDensity_zero_lam_diagonal]; field_simp [hmu₂.ne']; ring
  have haeSL : ∀ y : ℝ, (fun x ↦ dispStrainField uStar !₂[x, y] 0 0)
      =ᶠ[ae (volume.restrict (Set.uIoc 0 (1 / 2)))] fun _ ↦ pBar / (2 * mu₁) := fun y ↦ by
    filter_upwards [hae_strainL] with x hx; rw [hstrain_y, hx]; simp
  have haeSR : ∀ y : ℝ, (fun x ↦ dispStrainField uStar !₂[x, y] 0 0)
      =ᶠ[ae (volume.restrict (Set.uIoc (1 / 2) 1))] fun _ ↦ pBar / (2 * mu₂) := fun y ↦ by
    filter_upwards [hae_strainR] with x hx; rw [hstrain_y, hx]; simp
  have hintL_val : ∀ y : ℝ, (∫ x in (0 : ℝ)..(1 / 2),
      lameStrainEnergyDensity 0 mu₁ (dispStrainField uStar !₂[x, y])) = pBar ^ 2 / (8 * mu₁) :=
    fun y ↦ by
      rw [intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict (haeL y)),
        intervalIntegral.integral_const, smul_eq_mul]; ring
  have hintR_val : ∀ y : ℝ, (∫ x in (1 / 2 : ℝ)..1,
      lameStrainEnergyDensity 0 mu₂ (dispStrainField uStar !₂[x, y])) = pBar ^ 2 / (8 * mu₂) :=
    fun y ↦ by
      rw [intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict (haeR y)),
        intervalIntegral.integral_const, smul_eq_mul]; ring
  have hu1 : ∀ y : ℝ, (uStar !₂[1, y]) 0 =
      (pBar / (2 * mu₁)) * (1 / 2) + (pBar / (2 * mu₂)) * (1 / 2) := fun y ↦ by
    change bimaterialStripExactUx mu₁ mu₂ pBar 1 = _
    rw [bimaterialStripExactUx, ite_eq_right_iff.mpr (by norm_num)]; ring
  have hmem : uStar ∈ bimaterialStripAdmSpace mu₁ mu₂ := by
    refine ⟨?_, ?_, fun y _ x hx ↦ hdiffL y x hx, fun y _ x hx ↦ hdiffR y x hx,
      fun y _ ↦ intervalIntegrable_const.congr_ae (haeL y).symm,
      fun y _ ↦ intervalIntegrable_const.congr_ae (haeR y).symm,
      fun y _ ↦ intervalIntegrable_const.congr_ae (haeSL y).symm,
      fun y _ ↦ intervalIntegrable_const.congr_ae (haeSR y).symm, ?_, ?_, ?_⟩
    · intro y _; ext i
      fin_cases i <;> simp [uStar, bimaterialStripExactDisp, bimaterialStripExactUx]
    · intro y _; exact (continuous_bimaterialStripExactUx mu₁ mu₂ pBar).continuousOn
    · simp_rw [hintL_val]; exact intervalIntegrable_const
    · simp_rw [hintR_val]; exact intervalIntegrable_const
    · simp_rw [hu1]; exact intervalIntegrable_const
  have hval : bimaterialStripEnergy mu₁ mu₂ pBar uStar =
      -(pBar ^ 2 / (8 * mu₁) + pBar ^ 2 / (8 * mu₂)) := by
    rw [bimaterialStripEnergy]; simp_rw [hintL_val, hintR_val, hu1, intervalIntegral.integral_const,
      smul_eq_mul]; field_simp [hmu₁.ne', hmu₂.ne']; ring
  refine ⟨hmem, hval, fun u hu ↦ ?_⟩
  rcases hu with ⟨hu0, huCont, huDL, huDR, huIL, huIR, huSL, huSR, huYL, huYR, huY1⟩
  change bimaterialStripEnergy mu₁ mu₂ pBar uStar ≤ bimaterialStripEnergy mu₁ mu₂ pBar u
  rw [hval, bimaterialStripEnergy]
  have hfiber : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      -(pBar ^ 2 / (8 * mu₁) + pBar ^ 2 / (8 * mu₂)) ≤
        (∫ x in (0 : ℝ)..(1 / 2), lameStrainEnergyDensity 0 mu₁ (dispStrainField u !₂[x, y])) +
        (∫ x in (1 / 2 : ℝ)..1, lameStrainEnergyDensity 0 mu₂ (dispStrainField u !₂[x, y])) -
        pBar * (u !₂[1, y]) 0 := by
    intro y hy
    have hftcL : ∫ x in (0 : ℝ)..(1 / 2), dispStrainField u !₂[x, y] 0 0 =
        (u !₂[1 / 2, y]) 0 - (u !₂[0, y]) 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
        ((huCont y hy).mono (Set.Icc_subset_Icc_right (by norm_num)))
        (fun x hx ↦ hasDerivAt_ux_eq_dispStrainField_zero_zero (huDL y hy x hx)) (huSL y hy)
    have hftcR : ∫ x in (1 / 2 : ℝ)..1, dispStrainField u !₂[x, y] 0 0 =
        (u !₂[1, y]) 0 - (u !₂[1 / 2, y]) 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
        ((huCont y hy).mono (Set.Icc_subset_Icc_left (by norm_num)))
        (fun x hx ↦ hasDerivAt_ux_eq_dispStrainField_zero_zero (huDR y hy x hx)) (huSR y hy)
    have hbdL := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (((huSL y hy).const_mul pBar).sub intervalIntegrable_const) (huIL y hy)
      fun x _ ↦ lameStrainEnergyDensity_zero_lam_ge hmu₁ pBar _
    have hbdR := intervalIntegral.integral_mono_on (by norm_num : (1 / 2 : ℝ) ≤ 1)
      (((huSR y hy).const_mul pBar).sub intervalIntegrable_const) (huIR y hy)
      fun x _ ↦ lameStrainEnergyDensity_zero_lam_ge hmu₂ pBar _
    rw [intervalIntegral.integral_sub ((huSL y hy).const_mul pBar) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, hftcL, hu0 y hy, PiLp.zero_apply, sub_zero,
      intervalIntegral.integral_const, smul_eq_mul] at hbdL
    rw [intervalIntegral.integral_sub ((huSR y hy).const_mul pBar) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, hftcR,
      intervalIntegral.integral_const, smul_eq_mul] at hbdR
    have hcL : (1 / 2 - (0 : ℝ)) * (pBar ^ 2 / (4 * mu₁)) = pBar ^ 2 / (8 * mu₁) := by ring
    have hcR : (1 - (1 / 2 : ℝ)) * (pBar ^ 2 / (4 * mu₂)) = pBar ^ 2 / (8 * mu₂) := by ring
    rw [hcL] at hbdL; rw [hcR] at hbdR; linarith
  have hint_rhs : IntervalIntegrable
      (fun y ↦ (∫ x in (0 : ℝ)..(1 / 2),
          lameStrainEnergyDensity 0 mu₁ (dispStrainField u !₂[x, y])) +
        (∫ x in (1 / 2 : ℝ)..1,
          lameStrainEnergyDensity 0 mu₂ (dispStrainField u !₂[x, y])) -
        pBar * (u !₂[1, y]) 0) volume 0 1 :=
    (huYL.add huYR).sub (huY1.const_mul pBar)
  have hint_le := intervalIntegral.integral_mono_on zero_le_one
    intervalIntegrable_const hint_rhs hfiber
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul,
    intervalIntegral.integral_sub (huYL.add huYR) (huY1.const_mul pBar),
    intervalIntegral.integral_add huYL huYR] at hint_le
  exact hint_le

private lemma twoSpanClampedKnots_unit_half_eq :
    NeuralNetwork.twoSpanClampedKnots 0 (1 / 2) 1 = BSpline.clampedUniformKnot 2 1 0 1 := by
  ext j
  match j with
  | 0 => simp
  | 1 => simp
  | 2 => rw [BSpline.clampedUniformKnot_def]; norm_num
  | m + 3 =>
    change (1 : ℝ) = BSpline.clampedUniformKnot 2 1 0 1 (m + 3)
    rw [BSpline.clampedUniformKnot_of_ge (by omega) 0 1 (by omega)]

/-- Single-layer (`G = 2, k = 1`) uniform B-spline parameter tuple on `[0, 1]` realizing
`bimaterialStripExactDisp mu₁ mu₂ pBar`. -/
noncomputable def bimaterialStripBSplineParams (mu₁ mu₂ pBar : ℝ) :
    NeuralNetwork.BSplineChainParams 2 1 2 2 [] :=
  NeuralNetwork.BSplineChainParams.single
    (fun j i ↦ if j = 0 ∧ i = 0 then
      NeuralNetwork.kinkBSplineCoeff 0 (1 / 2) 1 ((pBar / (2 * mu₁)) * (1 / 2))
        (pBar / (2 * mu₁)) (pBar / (2 * mu₂))
      else 0)
    (Matrix.of fun j i ↦ if j = 0 ∧ i = 0 then 1 else 0) 0

/-- Single-layer `KANChain 2 2 []` on `[0, 1]` built from `bimaterialStripBSplineParams`. -/
noncomputable def bimaterialStripKANChain (mu₁ mu₂ pBar : ℝ) : NeuralNetwork.KANChain 2 2 [] :=
  NeuralNetwork.uniformBSplineKANChain 0 1 (bimaterialStripBSplineParams mu₁ mu₂ pBar)

/-- Depth-2 `KANChain 2 2 [2]` on `[0, 1]` built by composing an identity linear B-spline input
layer before `bimaterialStripKANChain`. -/
noncomputable def bimaterialStripDeepKANChain (mu₁ mu₂ pBar : ℝ) :
    NeuralNetwork.KANChain 2 2 [2] :=
  NeuralNetwork.uniformBSplineKANChain 0 1
    ((bimaterialStripBSplineParams mu₁ mu₂ pBar).comp
      (NeuralNetwork.BSplineChainParams.single
        (fun j i ↦ if j = 0 ∧ i = 0 then
          NeuralNetwork.kinkBSplineCoeff 0 (1 / 2) 1 (1 / 2) 1 1 else 0)
        (Matrix.of fun j i ↦ if j = 0 ∧ i = 0 then 1 else 0) 0))

private lemma kinkBSplineEdgeAct_eq_exactUx (mu₁ mu₂ pBar : ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    NeuralNetwork.kinkBSplineEdgeAct 0 (1 / 2) 1 ((pBar / (2 * mu₁)) * (1 / 2))
      (pBar / (2 * mu₁)) (pBar / (2 * mu₂)) t = bimaterialStripExactUx mu₁ mu₂ pBar t := by
  by_cases hle : t ≤ 1 / 2
  · rw [NeuralNetwork.kinkBSplineEdgeAct_of_mem_Icc_left (by norm_num) (by norm_num) _ _ _
      ⟨ht.1, hle⟩]
    simp only [bimaterialStripExactUx, hle, ↓reduceIte]; ring
  · rw [NeuralNetwork.kinkBSplineEdgeAct_of_mem_Icc_right (by norm_num) (by norm_num) _ _ _
      ⟨le_of_not_ge hle, ht.2⟩]
    simp only [bimaterialStripExactUx, hle, ↓reduceIte]

private lemma eval_single_kink_layer (v₀ sL sR : ℝ) (σ : ℝ → ℝ) {x : EuclideanSpace ℝ (Fin 2)} :
    (NeuralNetwork.uniformBSplineKANChain 0 1
      (NeuralNetwork.BSplineChainParams.single (G := 2) (k := 1)
        (fun j i : Fin 2 ↦ if j = 0 ∧ i = 0 then
          NeuralNetwork.kinkBSplineCoeff 0 (1 / 2) 1 v₀ sL sR else 0)
        (Matrix.of fun j i : Fin 2 ↦ if j = 0 ∧ i = 0 then 1 else 0) 0)).evalEuclid σ x =
      !₂[NeuralNetwork.kinkBSplineEdgeAct 0 (1 / 2) 1 v₀ sL sR (x 0), 0] := by
  change (NeuralNetwork.KANChain.single
    (NeuralNetwork.bsplineScaledKANLayer (BSpline.clampedUniformKnot 2 1 0 1) 2 1
      (fun j i : Fin 2 ↦ if j = 0 ∧ i = 0 then
        NeuralNetwork.kinkBSplineCoeff 0 (1 / 2) 1 v₀ sL sR else 0)
      (Matrix.of fun j i : Fin 2 ↦ if j = 0 ∧ i = 0 then 1 else 0) 0)).evalEuclid σ x = _
  rw [← twoSpanClampedKnots_unit_half_eq]
  have hne10 : ¬ ((1 : Fin 2) = 0) := by decide
  ext j; fin_cases j
  · change ((NeuralNetwork.KANChain.single _).evalEuclid σ x).ofLp 0 =
      NeuralNetwork.kinkBSplineEdgeAct 0 (1 / 2) 1 v₀ sL sR (x 0)
    rw [NeuralNetwork.KANChain.evalEuclid_ofLp, NeuralNetwork.KANChain.eval_single,
      NeuralNetwork.ScaledKANLayer.eval_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [NeuralNetwork.bsplineScaledKANLayer_scale,
      NeuralNetwork.bsplineScaledKANLayer_edgeAct,
      NeuralNetwork.bsplineScaledKANLayer_baseWeight, Matrix.of_apply, Matrix.zero_apply,
      hne10, and_self, and_false, ↓reduceIte, one_mul, zero_mul, add_zero]
    rfl
  · change ((NeuralNetwork.KANChain.single _).evalEuclid σ x).ofLp 1 = 0
    rw [NeuralNetwork.KANChain.evalEuclid_ofLp, NeuralNetwork.KANChain.eval_single,
      NeuralNetwork.ScaledKANLayer.eval_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [hne10]

/-- **Exact single-KAN realization across the bimaterial interface**: both the single-layer uniform
B-spline chain `bimaterialStripKANChain : KANChain 2 2 []` (under `evalTanhEuclid`) and the depth-2
uniform B-spline chain `bimaterialStripDeepKANChain : KANChain 2 2 [2]` (under `evalEuclid`)
reproduce `bimaterialStripExactDisp mu₁ mu₂ pBar` with **zero error** throughout `[0, 1]²`. -/
theorem bimaterialStrip_single_kan_exact (mu₁ mu₂ pBar : ℝ) (σ : ℝ → ℝ) :
    (∀ x ∈ bimaterialStripDomain,
      (bimaterialStripKANChain mu₁ mu₂ pBar).evalTanhEuclid σ x =
        bimaterialStripExactDisp mu₁ mu₂ pBar x) ∧
    (∀ x ∈ bimaterialStripDomain,
      (bimaterialStripDeepKANChain mu₁ mu₂ pBar).evalEuclid σ x =
        bimaterialStripExactDisp mu₁ mu₂ pBar x) := by
  have hsingle_euclid : ∀ x ∈ bimaterialStripDomain,
      (bimaterialStripKANChain mu₁ mu₂ pBar).evalEuclid σ x =
        bimaterialStripExactDisp mu₁ mu₂ pBar x := fun x hx ↦ by
    rw [bimaterialStripKANChain, bimaterialStripBSplineParams, eval_single_kink_layer,
      kinkBSplineEdgeAct_eq_exactUx mu₁ mu₂ pBar hx.1, bimaterialStripExactDisp_def]
  have hsingle_tanh : ∀ x ∈ bimaterialStripDomain,
      (bimaterialStripKANChain mu₁ mu₂ pBar).evalTanhEuclid σ x =
        bimaterialStripExactDisp mu₁ mu₂ pBar x := fun x hx ↦ by
    have heq : (bimaterialStripKANChain mu₁ mu₂ pBar).evalTanhEuclid σ x =
        (bimaterialStripKANChain mu₁ mu₂ pBar).evalEuclid σ x := rfl
    rw [heq, hsingle_euclid x hx]
  refine ⟨hsingle_tanh, fun x hx ↦ ?_⟩
  rw [bimaterialStripDeepKANChain, NeuralNetwork.uniformBSplineKANChain_comp,
    NeuralNetwork.KANChain.evalEuclid_comp, eval_single_kink_layer]
  have hid : NeuralNetwork.kinkBSplineEdgeAct 0 (1 / 2) 1 (1 / 2) 1 1 (x 0) = x 0 := by
    by_cases hle : x 0 ≤ 1 / 2
    · rw [NeuralNetwork.kinkBSplineEdgeAct_of_mem_Icc_left (by norm_num) (by norm_num) _ _ _
        ⟨hx.1.1, hle⟩]; ring
    · rw [NeuralNetwork.kinkBSplineEdgeAct_of_mem_Icc_right (by norm_num) (by norm_num) _ _ _
        ⟨le_of_not_ge hle, hx.1.2⟩]; ring
  rw [hid]
  have hmem0 : (!₂[x 0, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) ∈ bimaterialStripDomain :=
    ⟨hx.1, le_rfl, zero_le_one⟩
  change (bimaterialStripKANChain mu₁ mu₂ pBar).evalEuclid σ !₂[x 0, 0] = _
  rw [hsingle_euclid _ hmem0]; rfl

/-- **End-to-end PIKAN exactness and global variational optimality on the bimaterial strip**:
for `0 < mu₁`, `0 < mu₂`, and any `pBar : ℝ` and `σ : ℝ → ℝ`, instantiating `pikanPredictor`
with `P = 0`, `D(x) = !₂[1, 0]`, `L = 1`, and `bimaterialStripKANChain mu₁ mu₂ pBar` recovers
`bimaterialStripExactDisp mu₁ mu₂ pBar` identically on `bimaterialStripDomain`, belongs to
`bimaterialStripAdmSpace mu₁ mu₂`, attains exact energy
`-(pBar ^ 2 / (8 * mu₁) + pBar ^ 2 / (8 * mu₂))`, and globally minimizes
`bimaterialStripEnergy mu₁ mu₂ pBar` over `bimaterialStripAdmSpace mu₁ mu₂`. -/
theorem bimaterialStrip_pikanPredictor_global_min {mu₁ mu₂ : ℝ} (hmu₁ : 0 < mu₁) (hmu₂ : 0 < mu₂)
    (pBar : ℝ) (σ : ℝ → ℝ) :
    let uPred := pikanPredictor σ (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (fun _ ↦ !₂[(1 : ℝ), 0]) 1 (bimaterialStripKANChain mu₁ mu₂ pBar)
    (∀ x ∈ bimaterialStripDomain, uPred x = bimaterialStripExactDisp mu₁ mu₂ pBar x) ∧
    uPred ∈ bimaterialStripAdmSpace mu₁ mu₂ ∧
    bimaterialStripEnergy mu₁ mu₂ pBar uPred =
      -(pBar ^ 2 / (8 * mu₁) + pBar ^ 2 / (8 * mu₂)) ∧
    IsMinOn (bimaterialStripEnergy mu₁ mu₂ pBar) (bimaterialStripAdmSpace mu₁ mu₂) uPred := by
  intro uPred
  set uStar := bimaterialStripExactDisp mu₁ mu₂ pBar
  have hnorm1 : ∀ z : EuclideanSpace ℝ (Fin 2), coordNormalize (1 : ℝ) z = z := fun z ↦ by
    ext i; simp [coordNormalize_apply]
  have hstrip : ∀ z : EuclideanSpace ℝ (Fin 2), z 0 ∈ Set.Icc (0 : ℝ) 1 →
      uPred z = uStar z := fun z hz0 ↦ by
    have hchain : (bimaterialStripKANChain mu₁ mu₂ pBar).evalTanhEuclid σ (coordNormalize 1 z) =
        !₂[bimaterialStripExactUx mu₁ mu₂ pBar (z 0), 0] := by
      rw [hnorm1 z]
      change (bimaterialStripKANChain mu₁ mu₂ pBar).evalEuclid σ z = _
      rw [bimaterialStripKANChain, bimaterialStripBSplineParams, eval_single_kink_layer,
        kinkBSplineEdgeAct_eq_exactUx mu₁ mu₂ pBar hz0]
    ext i; fin_cases i
    · change (0 : ℝ) + 1 * ((bimaterialStripKANChain mu₁ mu₂ pBar).evalTanhEuclid σ
        (coordNormalize 1 z)).ofLp 0 = bimaterialStripExactUx mu₁ mu₂ pBar (z 0)
      rw [hchain]; simp
    · change (0 : ℝ) + 0 * ((bimaterialStripKANChain mu₁ mu₂ pBar).evalTanhEuclid σ
        (coordNormalize 1 z)).ofLp 1 = 0; simp
  have hev_open : ∀ {x y : ℝ}, x ∈ Set.Ioo (0 : ℝ) 1 → uPred =ᶠ[nhds !₂[x, y]] uStar := fun hx ↦ by
    have hopen : IsOpen {z : EuclideanSpace ℝ (Fin 2) | z 0 ∈ Set.Ioo (0 : ℝ) 1} :=
      isOpen_Ioo.preimage ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _))
    filter_upwards [hopen.mem_nhds hx] with z hz using hstrip z ⟨hz.1.le, hz.2.le⟩
  have hstrain_eq : ∀ {x y : ℝ}, x ∈ Set.Ioo (0 : ℝ) 1 →
      dispStrainField uPred !₂[x, y] = dispStrainField uStar !₂[x, y] := fun {x y} hx ↦ by
    have hgrad : dispGradMatrix uPred !₂[x, y] = dispGradMatrix uStar !₂[x, y] := by
      apply Matrix.toEuclideanLin.injective
      ext v i; simp [dispGradMatrix_toEuclideanLin, (hev_open (y := y) hx).fderiv_eq]
    ext i j; simp [dispStrainField_apply, hgrad]
  have haeL : ∀ (y : ℝ) (f : Matrix (Fin 2) (Fin 2) ℝ → ℝ),
      (fun x ↦ f (dispStrainField uPred !₂[x, y])) =ᶠ[ae (volume.restrict (Set.uIoc 0 (1 / 2)))]
        fun x ↦ f (dispStrainField uStar !₂[x, y]) := fun y f ↦ by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    refine Filter.Eventually.of_forall fun x hx ↦ ?_
    rw [Set.uIoc_of_le (by norm_num)] at hx
    rw [hstrain_eq ⟨hx.1, hx.2.trans_lt (by norm_num)⟩]
  have haeR : ∀ (y : ℝ) (f : Matrix (Fin 2) (Fin 2) ℝ → ℝ),
      (fun x ↦ f (dispStrainField uPred !₂[x, y])) =ᶠ[ae (volume.restrict (Set.uIoc (1 / 2) 1))]
        fun x ↦ f (dispStrainField uStar !₂[x, y]) := fun y f ↦ by
    have hne : ∀ᵐ x ∂volume, x ≠ (1 : ℝ) := by rw [ae_iff]; simp
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hne] with x hxne hx
    rw [Set.uIoc_of_le (by norm_num)] at hx
    rw [hstrain_eq ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans hx.1, lt_of_le_of_ne hx.2 hxne⟩]
  obtain ⟨hstar_mem, hstar_val, hstar_min⟩ := bimaterialStrip_isMinOn_energy hmu₁ hmu₂ pBar
  have hadm : uPred ∈ bimaterialStripAdmSpace mu₁ mu₂ := by
    rcases hstar_mem with ⟨hu0, huCont, huDL, huDR, huIL, huIR, huSL, huSR, huYL, huYR, huY1⟩
    refine ⟨?_, ?_, ?_, ?_,
      fun y hy ↦ (huIL y hy).congr_ae (haeL y _).symm,
      fun y hy ↦ (huIR y hy).congr_ae (haeR y _).symm,
      fun y hy ↦ (huSL y hy).congr_ae (haeL y (fun ε ↦ ε 0 0)).symm,
      fun y hy ↦ (huSR y hy).congr_ae (haeR y (fun ε ↦ ε 0 0)).symm,
      huYL.congr fun y _ ↦ intervalIntegral.integral_congr_ae
        (ae_imp_of_ae_restrict (haeL y _).symm),
      huYR.congr fun y _ ↦ intervalIntegral.integral_congr_ae
        (ae_imp_of_ae_restrict (haeR y _).symm), ?_⟩
    · intro y hy
      rw [hstrip !₂[0, y] (by change (0 : ℝ) ∈ Set.Icc 0 1; norm_num)]; exact hu0 y hy
    · intro y hy
      exact (huCont y hy).congr fun x hx ↦ congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0)
        (hstrip !₂[x, y] hx)
    · intro y hy x hx
      exact ((hev_open (y := y) ⟨hx.1, hx.2.trans (by norm_num)⟩).differentiableAt_iff).mpr
        (huDL y hy x hx)
    · intro y hy x hx
      exact ((hev_open (y := y) ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans hx.1, hx.2⟩
        ).differentiableAt_iff).mpr (huDR y hy x hx)
    · refine huY1.congr fun y _ ↦ congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0)
        (hstrip !₂[1, y] (by change (1 : ℝ) ∈ Set.Icc 0 1; norm_num)).symm
  have henergy : bimaterialStripEnergy mu₁ mu₂ pBar uPred =
      bimaterialStripEnergy mu₁ mu₂ pBar uStar := by
    rw [bimaterialStripEnergy, bimaterialStripEnergy]
    congr 1
    · congr 1
      · exact intervalIntegral.integral_congr fun y _ ↦
          intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict (haeL y _))
      · exact intervalIntegral.integral_congr fun y _ ↦
          intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict (haeR y _))
    · exact intervalIntegral.integral_congr fun y _ ↦ by
        rw [hstrip !₂[1, y] (by change (1 : ℝ) ∈ Set.Icc 0 1; norm_num)]
  refine ⟨fun x hx ↦ hstrip x hx.1, hadm, henergy.trans hstar_val, fun w hw ↦ ?_⟩
  change bimaterialStripEnergy mu₁ mu₂ pBar uPred ≤ bimaterialStripEnergy mu₁ mu₂ pBar w
  rw [henergy]; exact hstar_min hw

/-- **Smooth `tanh`-MLP impossibility across the bimaterial interface**: whenever `mu₁ ≠ 0`,
`mu₂ ≠ 0`, `mu₁ ≠ mu₂`, and `pBar ≠ 0`, no single `Φ : NeuralNetwork.ANN` (`Φ.inDim = 2`,
`Φ.outDim = 2`) with `Real.tanh` activation — either directly or wrapped in distance masking
`scalarAdmissibleDisp 0 (fun z ↦ z 0)` — can agree with `bimaterialStripExactDisp mu₁ mu₂ pBar`
on `bimaterialStripDomain`. -/
theorem bimaterialStrip_not_realizable_by_tanh_ann {mu₁ mu₂ pBar : ℝ}
    (hmu₁ : mu₁ ≠ 0) (hmu₂ : mu₂ ≠ 0) (hne : mu₁ ≠ mu₂) (hp : pBar ≠ 0)
    (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = 2) (hout : Φ.outDim = 2) :
    (¬ ∀ x ∈ bimaterialStripDomain,
      Φ.realizeEuclidVec Real.tanh hin hout x = bimaterialStripExactDisp mu₁ mu₂ pBar x) ∧
    (¬ ∀ x ∈ bimaterialStripDomain,
      scalarAdmissibleDisp 0 (fun z ↦ z 0) (Φ.realizeEuclidVec Real.tanh hin hout) x =
        bimaterialStripExactDisp mu₁ mu₂ pBar x) := by
  have hslopes : pBar / (2 * mu₁) ≠ pBar / (2 * mu₂) := fun heq ↦ by
    rw [div_eq_div_iff (mul_ne_zero two_ne_zero hmu₁) (mul_ne_zero two_ne_zero hmu₂)] at heq
    exact hne (by linarith [mul_left_cancel₀ hp heq.symm])
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ !₂[t, 1 / 2]
  have hγ : ContDiff ℝ 1 γ := (PiLp.contDiff_toLp (p := 2)).comp (contDiff_pi.mpr fun i ↦ by
    fin_cases i
    · exact contDiff_fun_id
    · exact contDiff_const)
  have hnot_smooth : ∀ G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      ContDiff ℝ 1 G →
      ¬ ∀ x ∈ bimaterialStripDomain, G x = bimaterialStripExactDisp mu₁ mu₂ pBar x := by
    intro G hG heq
    have hslice : ContDiff ℝ 1 (fun t : ℝ ↦ (G (γ t)).ofLp 0) :=
      (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp
        ((PiLp.contDiff_ofLp (p := 2)).comp (hG.comp hγ))
    have hev : NeuralNetwork.kinkBSplineEdgeAct 0 (1 / 2) 1 ((pBar / (2 * mu₁)) * (1 / 2))
        (pBar / (2 * mu₁)) (pBar / (2 * mu₂)) =ᶠ[nhds (1 / 2)] fun t : ℝ ↦ (G (γ t)).ofLp 0 := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
        with t ht
      have hmem' : γ t ∈ bimaterialStripDomain :=
        ⟨⟨ht.1.le, ht.2.le⟩, by change (0 : ℝ) ≤ 1 / 2; norm_num,
          by change (1 / 2 : ℝ) ≤ 1; norm_num⟩
      rw [kinkBSplineEdgeAct_eq_exactUx mu₁ mu₂ pBar ⟨ht.1.le, ht.2.le⟩, heq (γ t) hmem']; rfl
    have hdiff : DifferentiableAt ℝ
        (NeuralNetwork.kinkBSplineEdgeAct 0 (1 / 2) 1 ((pBar / (2 * mu₁)) * (1 / 2))
          (pBar / (2 * mu₁)) (pBar / (2 * mu₂))) (1 / 2) :=
      ((hslice.differentiable one_ne_zero).differentiableAt.hasDerivAt.congr_of_eventuallyEq
        hev).differentiableAt
    exact NeuralNetwork.not_differentiableAt_kinkBSplineEdgeAct (by norm_num) (by norm_num) _
      hslopes hdiff
  have hΦ : ContDiff ℝ 1 (Φ.realizeEuclidVec Real.tanh hin hout) :=
    Φ.contDiff_realizeEuclidVec_tanh hin hout
  have hadm : ContDiff ℝ 1
      (scalarAdmissibleDisp 0 (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
        (Φ.realizeEuclidVec Real.tanh hin hout)) :=
    contDiff_const.add (((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp
      (PiLp.contDiff_ofLp (p := 2))).smul hΦ)
  exact ⟨hnot_smooth _ hΦ, hnot_smooth _ hadm⟩

end MultiMaterialSingleKAN

/-! ### 4. Relative-Loss Early Stopping and Appendix B Hyperparameter Sensitivity -/

section EarlyStoppingAndAppendixB

/-- Guarded relative loss change `|lossCurr - lossPrev| / |lossPrev|` over consecutive optimization
iterations. -/
noncomputable def earlyStoppingRelChange (lossPrev lossCurr : ℝ) : ℝ :=
  |lossCurr - lossPrev| / |lossPrev|

/-- Definitional expansion of `earlyStoppingRelChange`. -/
theorem earlyStoppingRelChange_def (lossPrev lossCurr : ℝ) :
    earlyStoppingRelChange lossPrev lossCurr = |lossCurr - lossPrev| / |lossPrev| := rfl

/-- Relative-loss early-stopping criterion `lossPrev ≠ 0 ∧ earlyStoppingRelChange < tol`. -/
def IsEarlyStoppedAt (tol lossPrev lossCurr : ℝ) : Prop :=
  lossPrev ≠ 0 ∧ earlyStoppingRelChange lossPrev lossCurr < tol

/-- Definitional expansion of `IsEarlyStoppedAt`. -/
theorem isEarlyStoppedAt_def (tol lossPrev lossCurr : ℝ) :
    IsEarlyStoppedAt tol lossPrev lossCurr ↔
      lossPrev ≠ 0 ∧ earlyStoppingRelChange lossPrev lossCurr < tol := Iff.rfl

@[simp, grind =] theorem earlyStoppingRelChange_self (L : ℝ) : earlyStoppingRelChange L L = 0 := by
  simp [earlyStoppingRelChange_def]

/-- Stationary nonzero loss values satisfy `IsEarlyStoppedAt tol L L` for every `0 < tol`. -/
theorem isEarlyStoppedAt_self {tol L : ℝ} (htol : 0 < tol) (hL : L ≠ 0) :
    IsEarlyStoppedAt tol L L := ⟨hL, by simpa using htol⟩

/-- Scale invariance of `IsEarlyStoppedAt` under simultaneous nonzero loss rescaling `c ≠ 0`. -/
theorem isEarlyStoppedAt_const_mul_iff {tol c : ℝ} (hc : c ≠ 0) (lossPrev lossCurr : ℝ) :
    IsEarlyStoppedAt tol (c * lossPrev) (c * lossCurr) ↔
      IsEarlyStoppedAt tol lossPrev lossCurr := by
  rw [isEarlyStoppedAt_def, isEarlyStoppedAt_def, mul_ne_zero_iff_left hc,
    earlyStoppingRelChange_def, earlyStoppingRelChange_def, ← mul_sub, abs_mul, abs_mul,
    mul_div_mul_left _ _ (abs_ne_zero.mpr hc)]

/-- Quantitative absolute-change bound `|lossCurr - lossPrev| < tol * |lossPrev|` implied by
`IsEarlyStoppedAt`. -/
theorem abs_sub_lt_of_isEarlyStoppedAt {tol lossPrev lossCurr : ℝ}
    (h : IsEarlyStoppedAt tol lossPrev lossCurr) :
    |lossCurr - lossPrev| < tol * |lossPrev| := by
  have h2 := h.2
  rwa [earlyStoppingRelChange_def, div_lt_iff₀ (abs_pos.mpr h.1)] at h2

/-- **Closed-form depth-`5` trainable parameter counts**: exact formulas `45 * (G + k + 2)`,
`70 * (G + k + 2)`, and `95 * (G + k + 2)` for `[2, 5, 5, 2]`, `[2, 5, 5, 5, 2]`, and
`[2, 5, 5, 5, 5, 2]`. -/
theorem appendixB_arch_param_formulas (G k : ℕ) :
    NeuralNetwork.kanChainParams 2 2 [5, 5] G k = 45 * (G + k + 2) ∧
    NeuralNetwork.kanChainParams 2 2 [5, 5, 5] G k = 70 * (G + k + 2) ∧
    NeuralNetwork.kanChainParams 2 2 [5, 5, 5, 5] G k = 95 * (G + k + 2) ∧
    NeuralNetwork.kanArchParams [2, 5, 5, 2] G k = 45 * (G + k + 2) ∧
    NeuralNetwork.kanArchParams [2, 5, 5, 5, 2] G k = 70 * (G + k + 2) ∧
    NeuralNetwork.kanArchParams [2, 5, 5, 5, 5, 2] G k = 95 * (G + k + 2) := by
  have h1 : NeuralNetwork.kanChainParams 2 2 [5, 5] G k = 45 * (G + k + 2) := by
    simp only [NeuralNetwork.kanChainParams_cons, NeuralNetwork.kanChainParams_nil,
      NeuralNetwork.kanScaledLayerParams_def]; ring
  have h2 : NeuralNetwork.kanChainParams 2 2 [5, 5, 5] G k = 70 * (G + k + 2) := by
    simp only [NeuralNetwork.kanChainParams_cons, NeuralNetwork.kanChainParams_nil,
      NeuralNetwork.kanScaledLayerParams_def]; ring
  have h3 : NeuralNetwork.kanChainParams 2 2 [5, 5, 5, 5] G k = 95 * (G + k + 2) := by
    simp only [NeuralNetwork.kanChainParams_cons, NeuralNetwork.kanChainParams_nil,
      NeuralNetwork.kanScaledLayerParams_def]; ring
  refine ⟨h1, h2, h3,
    by simpa using (NeuralNetwork.kanArchParams_eq_kanChainParams 2 2 [5, 5] G k).trans h1,
    by simpa using (NeuralNetwork.kanArchParams_eq_kanChainParams 2 2 [5, 5, 5] G k).trans h2,
    by simpa using (NeuralNetwork.kanArchParams_eq_kanChainParams 2 2 [5, 5, 5, 5] G k).trans h3⟩

/-- **Strict depth parameter hierarchy** across `[2, 5, 5, 2]`, `[2, 5, 5, 5, 2]`, and
`[2, 5, 5, 5, 5, 2]` for all `G, k`. -/
theorem appendixB_depth_strict_hierarchy (G k : ℕ) :
    NeuralNetwork.kanChainParams 2 2 [5, 5] G k <
      NeuralNetwork.kanChainParams 2 2 [5, 5, 5] G k ∧
    NeuralNetwork.kanChainParams 2 2 [5, 5, 5] G k <
      NeuralNetwork.kanChainParams 2 2 [5, 5, 5, 5] G k := by
  obtain ⟨h2, h3, h4, _⟩ := appendixB_arch_param_formulas G k
  rw [h2, h3, h4]; exact ⟨by omega, by omega⟩

/-- **Non-nested uniform knot sets (`G = 2` vs. `G = 3` on `[0, 1]`)**: for every spline order
`k`, `1 / 2` is an active knot for `G = 2` yet absent from the `G = 3` uniform clamped knot
sequence, so `Set.range u₂ ⊈ Set.range u₃`. -/
theorem appendixB_non_nested_uniform_knots (k : ℕ) :
    let u₂ := BSpline.clampedUniformKnot (2 + k - 1) k 0 1
    let u₃ := BSpline.clampedUniformKnot (3 + k - 1) k 0 1
    (1 / 2 : ℝ) ∈ Set.range u₂ ∧
    (1 / 2 : ℝ) ∉ Set.range u₃ ∧
    ¬ (Set.range u₂ ⊆ Set.range u₃) := by
  intro u₂ u₃
  have hmem₂ : (1 / 2 : ℝ) ∈ Set.range u₂ := by
    refine ⟨k + 1, ?_⟩; simp only [u₂, BSpline.clampedUniformKnot_def]
    split_ifs with h1 h2
    · omega
    · omega
    · have hs1 : k + 1 - k = 1 := by omega
      have hs2 : 2 + k - 1 - k + 1 = 2 := by omega
      rw [hs1, hs2]; norm_num
  have hnot₃ : (1 / 2 : ℝ) ∉ Set.range u₃ := by
    rintro ⟨j, hj⟩; simp only [u₃, BSpline.clampedUniformKnot_def] at hj
    split_ifs at hj with hj1 hj2
    · norm_num at hj
    · norm_num at hj
    · have hden : 3 + k - 1 - k + 1 = 3 := by omega
      have hnum : j - k = 1 ∨ j - k = 2 := by omega
      rcases hnum with hn | hn <;> { rw [hden, hn] at hj; norm_num at hj }
  exact ⟨hmem₂, hnot₃, fun hsub ↦ hnot₃ (hsub hmem₂)⟩

/-- **Non-monotonicity of discrete relative `L₂` error under uniform grid refinement (`G = 2` vs.
`G = 3`)**: on `![1/3, 1/2, 2/3]` for `bimaterialStripExactUx 1 2 4`, grid size `G = 2` (`k = 1`)
achieves **zero** `relativeL2Error`, whereas **every** control vector `coeff₃ : Fin 4 → ℝ` at
the larger grid size `G = 3` (`k = 1`) incurs strictly positive `relativeL2Error`. -/
theorem appendixB_grid_refinement_non_monotone_error :
    let pts : Fin 3 → ℝ := ![1 / 3, 1 / 2, 2 / 3]
    let uRef : Fin 3 → ℝ := fun i ↦ bimaterialStripExactUx 1 2 4 (pts i)
    (∃ coeff₂ : Fin 3 → ℝ,
      NumericalAnalysis.relativeL2Error uRef
        (fun i ↦ NeuralNetwork.uniformBSplineEdgeAct 0 1 2 1 coeff₂ (pts i)) = 0) ∧
    (∀ coeff₃ : Fin 4 → ℝ,
      0 < NumericalAnalysis.relativeL2Error uRef
        (fun i ↦ NeuralNetwork.uniformBSplineEdgeAct 0 1 3 1 coeff₃ (pts i))) := by
  intro pts uRef
  have huRef_ne : uRef ≠ 0 := fun h0 ↦ by
    have h1 := congrFun h0 1; simp [uRef, pts, bimaterialStripExactUx] at h1
  refine ⟨⟨NeuralNetwork.kinkBSplineCoeff 0 (1 / 2) 1 1 2 1, ?_⟩, fun coeff₃ ↦ ?_⟩
  · rw [NumericalAnalysis.relativeL2Error_eq_zero_iff huRef_ne]; ext i
    have hmem : pts i ∈ Set.Icc (0 : ℝ) 1 := by fin_cases i <;> simp [pts] <;> norm_num
    have hcoeff : NeuralNetwork.kinkBSplineCoeff 0 (1 / 2) 1 ((4 / (2 * (1 : ℝ))) * (1 / 2))
        (4 / (2 * (1 : ℝ))) (4 / (2 * (2 : ℝ))) =
        NeuralNetwork.kinkBSplineCoeff 0 (1 / 2) 1 1 2 1 := by congr 1 <;> norm_num
    rw [NeuralNetwork.uniformBSplineEdgeAct_apply, ← twoSpanClampedKnots_unit_half_eq, ← hcoeff,
      ← NeuralNetwork.kinkBSplineEdgeAct_def, kinkBSplineEdgeAct_eq_exactUx 1 2 4 hmem]
  · rw [NumericalAnalysis.relativeL2Error_pos_iff huRef_ne]; intro heq
    let u₃ := BSpline.clampedUniformKnot 3 1 0 1
    have hu0 : u₃ 0 = 0 := BSpline.clampedUniformKnot_of_le 3 1 0 1 (by omega)
    have hu1 : u₃ 1 = 0 := BSpline.clampedUniformKnot_of_le 3 1 0 1 le_rfl
    have hu2 : u₃ 2 = 1 / 3 := by dsimp only [u₃]; rw [BSpline.clampedUniformKnot_def]; norm_num
    have hu3 : u₃ 3 = 2 / 3 := by dsimp only [u₃]; rw [BSpline.clampedUniformKnot_def]; norm_num
    have hu4 : u₃ 4 = 1 := BSpline.clampedUniformKnot_of_ge (by omega) 0 1 (by omega)
    have hu5 : u₃ 5 = 1 := BSpline.clampedUniformKnot_of_ge (by omega) 0 1 (by omega)
    let g := NeuralNetwork.uniformBSplineEdgeAct 0 1 3 1 coeff₃
    have hlin : g (1 / 3) + g (2 / 3) = 2 * g (1 / 2) := by
      have heval : ∀ x : ℝ, x < 1 → g x =
          coeff₃ 0 * BSpline.basis u₃ 1 0 x + coeff₃ 1 * BSpline.basis u₃ 1 1 x +
          coeff₃ 2 * BSpline.basis u₃ 1 2 x + coeff₃ 3 * BSpline.basis u₃ 1 3 x := fun x hx ↦ by
        have hx4 : x < u₃ 4 := by rwa [hu4]
        dsimp only [g]; rw [NeuralNetwork.uniformBSplineEdgeAct_apply,
          NeuralNetwork.bsplineEdgeAct_apply]
        refine (Finset.sum_congr rfl fun p _ ↦ ?_).trans
          (Fin.sum_univ_four (fun p : Fin 4 ↦ coeff₃ p * BSpline.basis u₃ 1 p.1 x))
        change coeff₃ p * BSpline.clampedBasis u₃ 1 3 p.1 x = _
        rw [BSpline.clampedBasis_eq_basis_of_lt u₃ 1 3 p.1 hx4]
      rw [heval (1 / 3) (by norm_num), heval (2 / 3) (by norm_num), heval (1 / 2) (by norm_num)]
      simp only [BSpline.basis_succ_apply, BSpline.basis_zero_apply, hu0, hu1, hu2, hu3, hu4, hu5]
      norm_num; ring
    have h0 := congrFun heq 0
    have h1 := congrFun heq 1
    have h2 := congrFun heq 2
    simp only [pts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h0 h1 h2
    change g (1 / 3) = uRef 0 at h0
    change g (1 / 2) = uRef 1 at h1
    change g (2 / 3) = uRef 2 at h2
    rw [h0, h1, h2] at hlin
    simp only [uRef, pts, bimaterialStripExactUx, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two] at hlin
    norm_num at hlin

end EarlyStoppingAndAppendixB

end Papers.arxiv_2508_16999
