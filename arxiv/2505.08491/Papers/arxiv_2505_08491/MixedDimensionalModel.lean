module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nunzio Dimola, Nicola Rares Franco, Paolo
   Zunino, "Numerical Solution of Mixed-Dimensional PDEs Using a Neural Preconditioner",
   arXiv:2505.08491 (v1), https://arxiv.org/abs/2505.08491. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.FiniteElement.CoupledGalerkin
public import PaperLib.NumericalAnalysis.FiniteElement.Galerkin
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import Mathlib.MeasureTheory.Function.L2Space

import PaperLib.NumericalAnalysis.LinearAlgebra.Preconditioning
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Mixed-Dimensional 3D-1D Elliptic Model, Distance Parametrization, and Block Preconditioning

This module formalizes Section 2 (`\label{sec:model}`, `\label{subsec:discretization}`,
`\label{subsec:preconditioning}`) of Dimola, Franco, and Zunino (`arXiv:2505.08491v1`):
1. Generalized cylinder $\Sigma$, continuous and bounded-continuous 3D distance maps $d(\Lambda)$
   equipping $\mathcal{P} \subseteq (\Omega \to_b \mathbb{R})$ with the supremum-norm topology,
   unique identification of nonempty closed subsets $\Lambda \subseteq \Omega$, Hausdorff Lipschitz
   continuity, and discrete nodal distance vectors $\mathbf{d}_h^\mu$.
2. Weighted $L^2$ bilinear forms (`\label{eq:aomega}`, `\label{eq:alambda}`), coupled 3D-1D form
   `mixedDimBilin`, symmetry and coercivity (Remark 1), unique weak and Galerkin solvability
   (`\label{eq:problem_weak}`, `\label{eq:problem_weak_h}`), a Lebesgue $L^2$ instantiation on
   $(0, 1)^3 \times (0, 1)$, and a counterexample for the second-slot slip in line 189.
3. Galerkin assembly of `\label{eq:mainsys}`, positive semidefiniteness of the metric blocks,
   positive definiteness of `decoupled3DMatrix` (`\label{eq:matrixC}`), `decoupled1DMatrix`, and
   `coupledSystemMatrix`, two-step back-substitution (`\label{eq:right-prec full problem}`,
   `\label{eq:twosteps}`, `\label{eq:decoupled_3d_problem}`), and acceptable 3D right-hand sides
   $\mathcal{B}$ (`\label{eq:setB}`).

## Main declarations

* `generalizedCylinder`, `generalizedCylinderUnion`, `graphDistMap`, `graphDistBCF`,
  `distanceParamSpace`, `graphDistMap_eq_iff_eq`, `dist_graphDistBCF_le_hausdorffDist`,
  `nodalDistVec`.
* `mixedDimBilin`, `continuousDecoupled3DBilin`, `ellipticReactionBilin`, `arcDiffusionBilin`,
  `isCoercive_mixedDimBilin`, `existsUnique_mixedDim_weak_solution`,
  `existsUnique_mixedDim_galerkin_solution`.
* `coupledSystemMatrix`, `galerkinStiffness_mixedDimBilin`, `coupledSystemMatrix_mulVec_eq_iff`,
  `posSemidef_couplingBlockMatrix`, `coupledUpperTriPart_mulVec_eq_iff`, `acceptableRhsSet`,
  `mem_acceptableRhsSet_of_zero_top_block`.

## Source correspondence

* `\label{sec:model}`: `generalizedCylinder`, `centerline_subset_generalizedCylinder`,
  `infDist_le_of_mem_generalizedCylinder`, `generalizedCylinderUnion`,
  `infDist_le_of_mem_generalizedCylinderUnion`.
* `\label{subsec:discretization}`, `\label{eq:problem_weak}`, `\label{eq:aomega}`,
  `\label{eq:alambda}`, `\label{eq:problem_weak_h}`, `\label{eq:mainsys}`, Remark 1, Remark 3
  (`\label{remark:continuous-discrete}`):
  `graphDistMap`, `graphDistBCF`, `distanceParamSpace`, `graphDistMap_eq_iff_eq`,
  `dist_graphDistBCF_le_hausdorffDist`, `nodalDistVec`, `ellipticReactionBilin`,
  `arcDiffusionBilin`, `mixedDimBilin`, `continuousDecoupled3DBilin`, `mixedDimBilin_symm`,
  `isCoercive_mixedDimBilin`, `isCoercive_continuousDecoupled3DBilin`,
  `existsUnique_mixedDim_weak_solution`, `existsUnique_mixedDim_galerkin_solution`,
  `coupledSystemMatrix`, `galerkinStiffness_mixedDimBilin`, `coupledSystemMatrix_mulVec_eq_iff`.
* `\label{subsec:preconditioning}`, `\label{eq:right-prec full problem}`, `\label{eq:twosteps}`,
  `\label{eq:decoupled_3d_problem}`, `\label{eq:matrixC}`, `\label{eq:setB}`:
  `posSemidef_metricBlock00`, `posSemidef_couplingBlockMatrix`, `decoupled3DMatrix`,
  `galerkinStiffness_continuousDecoupled3DBilin`, `decoupled1DMatrix`, `coupledUpperTriPart`,
  `isUnit_coupledUpperTriPart`, `coupledRightPrecond_mulVec_eq_iff`,
  `coupledRightPrecond_mulVec_mul_eq_iff`, `coupledUpperTriPart_mulVec_eq_iff`,
  `acceptableRhsSet`, `mem_acceptableRhsSet_of_zero_top_block`.
-/

public section
noncomputable section

namespace Papers.arxiv_2505_08491

open MeasureTheory
open scoped RealInnerProductSpace BoundedContinuousFunction Matrix

/-! ### 1. Slender Cylindrical Geometry and 3D Distance Parameter Space -/

section CylinderAndDistance

/-- Generalized cylinder of radius `ε` around `lam` on `(0, S)` orthogonal to `tau s`. -/
def generalizedCylinder (S : ℝ) (lam tau : ℝ → EuclideanSpace ℝ (Fin 3)) (ε : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∃ s ∈ Set.Ioo 0 S, ∃ w, ‖w‖ ≤ ε ∧ ⟪w, tau s⟫ = 0 ∧ x = lam s + w}
theorem generalizedCylinder_def (S : ℝ) (lam tau : ℝ → EuclideanSpace ℝ (Fin 3)) (ε : ℝ) :
    generalizedCylinder S lam tau ε =
      {x | ∃ s ∈ Set.Ioo 0 S, ∃ w, ‖w‖ ≤ ε ∧ ⟪w, tau s⟫ = 0 ∧ x = lam s + w} := by rfl
@[simp, grind =] theorem mem_generalizedCylinder_iff {S : ℝ}
    {lam tau : ℝ → EuclideanSpace ℝ (Fin 3)} {ε : ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ generalizedCylinder S lam tau ε ↔
      ∃ s ∈ Set.Ioo 0 S, ∃ w, ‖w‖ ≤ ε ∧ ⟪w, tau s⟫ = 0 ∧ x = lam s + w := by rfl

/-- For `ε ≥ 0`, `lam '' (0, S)` is contained in `generalizedCylinder S lam tau ε`. -/
theorem centerline_subset_generalizedCylinder {S : ℝ} (lam tau : ℝ → EuclideanSpace ℝ (Fin 3))
    {ε : ℝ} (hε : 0 ≤ ε) : lam '' Set.Ioo 0 S ⊆ generalizedCylinder S lam tau ε := by
  rintro x ⟨s, hs, rfl⟩
  exact ⟨s, hs, 0, by simpa only [norm_zero] using hε, inner_zero_left _, (add_zero _).symm⟩

/-- Every point of `generalizedCylinder S lam tau ε` has distance at most `ε` to `lam '' (0, S)`. -/
theorem infDist_le_of_mem_generalizedCylinder {S : ℝ} {lam tau : ℝ → EuclideanSpace ℝ (Fin 3)}
    {ε : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ generalizedCylinder S lam tau ε) :
    Metric.infDist x (lam '' Set.Ioo 0 S) ≤ ε := by
  rcases hx with ⟨s, hs, w, hw, -, rfl⟩
  exact (Metric.infDist_le_dist_of_mem (show lam s ∈ lam '' Set.Ioo 0 S from ⟨s, hs, rfl⟩)).trans
    (by simpa only [dist_self_add_left] using hw)

/-- Multi-branch slender domain $\Sigma = \bigcup_i \Sigma_i$ formed by a family of generalized
cylinders of common radius `ε`. -/
def generalizedCylinderUnion {ι : Type*} (S : ι → ℝ)
    (lam tau : ι → ℝ → EuclideanSpace ℝ (Fin 3)) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  ⋃ i : ι, generalizedCylinder (S i) (lam i) (tau i) ε

/-- Every point of `generalizedCylinderUnion S lam tau ε` lies within distance `ε` of the combined
1D metric-graph centerline $\Lambda = \bigcup_i \lambda_i((0, S_i))$. -/
theorem infDist_le_of_mem_generalizedCylinderUnion {ι : Type*} {S : ι → ℝ}
    {lam tau : ι → ℝ → EuclideanSpace ℝ (Fin 3)} {ε : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ generalizedCylinderUnion S lam tau ε) :
    Metric.infDist x (⋃ i : ι, lam i '' Set.Ioo 0 (S i)) ≤ ε := by
  rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
  rcases mem_generalizedCylinder_iff.mp hxi with ⟨s, hs, w, hw, -, rfl⟩
  have hmem : lam i s ∈ ⋃ j : ι, lam j '' Set.Ioo 0 (S j) := Set.mem_iUnion.mpr ⟨i, s, hs, rfl⟩
  exact (Metric.infDist_le_dist_of_mem hmem).trans (by simpa only [dist_self_add_left] using hw)

variable {E : Type*} [MetricSpace E]

/-- Continuous distance function `Ω → ℝ` sending `x ∈ Ω` to `Metric.infDist x.1 Λ`. -/
def graphDistMap (Ω Λ : Set E) : C(Ω, ℝ) :=
  ⟨fun x ↦ Metric.infDist x.1 Λ, (Metric.continuous_infDist_pt Λ).comp continuous_subtype_val⟩
@[simp, grind =] theorem graphDistMap_apply (Ω Λ : Set E) (x : Ω) :
    graphDistMap Ω Λ x = Metric.infDist x.1 Λ := by rfl

private lemma dist_graphDistMap_le_diam {Ω : Set E} (hΩ : Bornology.IsBounded Ω) (Λ : Set E)
    (x y : Ω) : dist (graphDistMap Ω Λ x) (graphDistMap Ω Λ y) ≤ Metric.diam Ω := by
  have hlip : dist (Metric.infDist x.1 Λ) (Metric.infDist y.1 Λ) ≤ dist x.1 y.1 := by
    simpa only [NNReal.coe_one, one_mul] using (Metric.lipschitz_infDist_pt Λ).dist_le_mul x.1 y.1
  exact hlip.trans (Metric.dist_le_diam_of_mem hΩ x.2 y.2)

/-- Bounded continuous distance function `Ω →ᵇ ℝ` associated with `Λ` on bounded `Ω`. -/
def graphDistBCF (Ω : Set E) (hΩ : Bornology.IsBounded Ω) (Λ : Set E) : Ω →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound (graphDistMap Ω Λ) (Metric.diam Ω)
    (dist_graphDistMap_le_diam hΩ Λ)
@[simp, grind =] theorem graphDistBCF_apply (Ω : Set E) (hΩ : Bornology.IsBounded Ω) (Λ : Set E)
    (x : Ω) : graphDistBCF Ω hΩ Λ x = Metric.infDist x.1 Λ := by rfl

/-- Parameter space `𝒫 = {d(Λ) : Λ ∈ G} ⊆ (Ω →ᵇ ℝ)` with the supremum-norm metric topology. -/
def distanceParamSpace (Ω : Set E) (hΩ : Bornology.IsBounded Ω) (G : Set (Set E)) : Set (Ω →ᵇ ℝ) :=
  graphDistBCF Ω hΩ '' G
theorem distanceParamSpace_def (Ω : Set E) (hΩ : Bornology.IsBounded Ω) (G : Set (Set E)) :
    distanceParamSpace Ω hΩ G = graphDistBCF Ω hΩ '' G := by rfl
@[simp, grind =] theorem mem_distanceParamSpace_iff {Ω : Set E} {hΩ : Bornology.IsBounded Ω}
    {G : Set (Set E)} {μ : Ω →ᵇ ℝ} :
    μ ∈ distanceParamSpace Ω hΩ G ↔ ∃ Λ ∈ G, graphDistBCF Ω hΩ Λ = μ := by rfl

/-- Nonempty closed subsets `Λ₁, Λ₂ ⊆ Ω` are uniquely determined by `graphDistMap Ω Λᵢ`. -/
theorem graphDistMap_eq_iff_eq {Ω Λ₁ Λ₂ : Set E} (h₁Ω : Λ₁ ⊆ Ω) (h₂Ω : Λ₂ ⊆ Ω)
    (hc₁ : IsClosed Λ₁) (hc₂ : IsClosed Λ₂) (hne₁ : Λ₁.Nonempty) (hne₂ : Λ₂.Nonempty) :
    graphDistMap Ω Λ₁ = graphDistMap Ω Λ₂ ↔ Λ₁ = Λ₂ := by
  refine ⟨fun h ↦ Set.Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_), fun h ↦ h ▸ rfl⟩
  · have heval := DFunLike.congr_fun h ⟨x, h₁Ω hx⟩
    exact (hc₂.mem_iff_infDist_zero hne₂).mpr
      (by simpa only [graphDistMap_apply, Metric.infDist_zero_of_mem hx] using heval.symm)
  · have heval := DFunLike.congr_fun h ⟨x, h₂Ω hx⟩
    exact (hc₁.mem_iff_infDist_zero hne₁).mpr
      (by simpa only [graphDistMap_apply, Metric.infDist_zero_of_mem hx] using heval)

/-- Nonempty closed subsets `Λ₁, Λ₂ ⊆ Ω` are uniquely determined by `graphDistBCF Ω hΩ Λᵢ`. -/
theorem graphDistBCF_eq_iff_eq {Ω : Set E} (hΩ : Bornology.IsBounded Ω) {Λ₁ Λ₂ : Set E}
    (h₁Ω : Λ₁ ⊆ Ω) (h₂Ω : Λ₂ ⊆ Ω) (hc₁ : IsClosed Λ₁) (hc₂ : IsClosed Λ₂)
    (hne₁ : Λ₁.Nonempty) (hne₂ : Λ₂.Nonempty) :
    graphDistBCF Ω hΩ Λ₁ = graphDistBCF Ω hΩ Λ₂ ↔ Λ₁ = Λ₂ := by
  rw [← graphDistMap_eq_iff_eq h₁Ω h₂Ω hc₁ hc₂ hne₁ hne₂]
  exact ⟨fun h ↦ ContinuousMap.ext fun x ↦ DFunLike.congr_fun h x,
    fun h ↦ BoundedContinuousFunction.ext fun x ↦ DFunLike.congr_fun h x⟩

/-- Supremum-distance Hausdorff Lipschitz bound for `graphDistBCF` on nonempty bounded sets. -/
theorem dist_graphDistBCF_le_hausdorffDist {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {Λ₁ Λ₂ : Set E} (hne₁ : Λ₁.Nonempty) (hne₂ : Λ₂.Nonempty)
    (hb₁ : Bornology.IsBounded Λ₁) (hb₂ : Bornology.IsBounded Λ₂) :
    dist (graphDistBCF Ω hΩ Λ₁) (graphDistBCF Ω hΩ Λ₂) ≤ Metric.hausdorffDist Λ₁ Λ₂ := by
  have hfin₁₂ := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hne₁ hne₂ hb₁ hb₂
  have hfin₂₁ := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hne₂ hne₁ hb₂ hb₁
  refine (BoundedContinuousFunction.dist_le Metric.hausdorffDist_nonneg).mpr fun x ↦ ?_
  rw [graphDistBCF_apply, graphDistBCF_apply, Real.dist_eq, abs_sub_le_iff]
  have hle₁ := Metric.infDist_le_infDist_add_hausdorffDist (x := x.1) hfin₂₁
  have hle₂ := Metric.infDist_le_infDist_add_hausdorffDist (x := x.1) hfin₁₂
  have hsym := Metric.hausdorffDist_comm (s := Λ₁) (t := Λ₂)
  exact ⟨by linarith, by linarith⟩

/-- Supremum-norm Hausdorff Lipschitz bound for `graphDistBCF` on nonempty bounded sets. -/
theorem norm_sub_graphDistBCF_le_hausdorffDist {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {Λ₁ Λ₂ : Set E} (hne₁ : Λ₁.Nonempty) (hne₂ : Λ₂.Nonempty)
    (hb₁ : Bornology.IsBounded Λ₁) (hb₂ : Bornology.IsBounded Λ₂) :
    ‖graphDistBCF Ω hΩ Λ₁ - graphDistBCF Ω hΩ Λ₂‖ ≤ Metric.hausdorffDist Λ₁ Λ₂ := by
  rw [← dist_eq_norm]; exact dist_graphDistBCF_le_hausdorffDist hΩ hne₁ hne₂ hb₁ hb₂

/-- Nodal distance vector `d_h^μ ∈ ℝ^{n₀}` evaluating `Metric.infDist · Λ` at `nodes`. -/
def nodalDistVec {n₀ : ℕ} (nodes : Fin n₀ → E) (Λ : Set E) : EuclideanSpace ℝ (Fin n₀) :=
  WithLp.toLp 2 fun i ↦ Metric.infDist (nodes i) Λ
@[simp, grind =] theorem nodalDistVec_apply {n₀ : ℕ} (nodes : Fin n₀ → E) (Λ : Set E) (i : Fin n₀) :
    nodalDistVec nodes Λ i = Metric.infDist (nodes i) Λ := by rfl

/-- Discrete finite-dimensional parameter space `𝒫_h = {d_h^μ : Λ ∈ G} ⊆ ℝ^{n₀}`. -/
def discreteDistanceParamSpace {n₀ : ℕ} (nodes : Fin n₀ → E) (G : Set (Set E)) :
    Set (EuclideanSpace ℝ (Fin n₀)) := nodalDistVec nodes '' G
@[simp, grind =] theorem mem_discreteDistanceParamSpace_iff {n₀ : ℕ} {nodes : Fin n₀ → E}
    {G : Set (Set E)} {d : EuclideanSpace ℝ (Fin n₀)} :
    d ∈ discreteDistanceParamSpace nodes G ↔ ∃ Λ ∈ G, nodalDistVec nodes Λ = d := by rfl

end CylinderAndDistance

/-! ### 2. Mixed-Dimensional Variational Formulation, Weighted $L^2$ Forms, and Coercivity -/

section VariationalFormulation

section NormedCoupling
variable {V_Ω V_Λ H_Λ : Type*} [SeminormedAddCommGroup V_Ω] [NormedSpace ℝ V_Ω]
  [SeminormedAddCommGroup V_Λ] [NormedSpace ℝ V_Λ]
  [NormedAddCommGroup H_Λ] [InnerProductSpace ℝ H_Λ]

/-- Continuous linear interface jump operator `(u_Ω, u_Λ) ↦ T_Λ u_Ω - ι_Λ u_Λ`. -/
def interfaceJumpOp (TΛ : V_Ω →L[ℝ] H_Λ) (ιΛ : V_Λ →L[ℝ] H_Λ) :
    WithLp 2 (V_Ω × V_Λ) →L[ℝ] H_Λ :=
  TΛ.comp (WithLp.fstL 2 ℝ V_Ω V_Λ) - ιΛ.comp (WithLp.sndL 2 ℝ V_Ω V_Λ)
@[simp, grind =] theorem interfaceJumpOp_apply (TΛ : V_Ω →L[ℝ] H_Λ) (ιΛ : V_Λ →L[ℝ] H_Λ)
    (u : WithLp 2 (V_Ω × V_Λ)) : interfaceJumpOp TΛ ιΛ u = TΛ u.fst - ιΛ u.snd := by rfl

/-- Coupled 3D-1D continuous bilinear form on `WithLp 2 (V_Ω × V_Λ)` evaluating to
`aΩ u₁ v₁ + aΛ u₂ v₂ + 2π ε ⟪TΛ u₁ - ιΛ u₂, TΛ v₁ - ιΛ v₂⟫`. -/
def mixedDimBilin (aΩ : V_Ω →L[ℝ] V_Ω →L[ℝ] ℝ) (aΛ : V_Λ →L[ℝ] V_Λ →L[ℝ] ℝ)
    (TΛ : V_Ω →L[ℝ] H_Λ) (ιΛ : V_Λ →L[ℝ] H_Λ) (ε : ℝ) :
    WithLp 2 (V_Ω × V_Λ) →L[ℝ] WithLp 2 (V_Ω × V_Λ) →L[ℝ] ℝ :=
  aΩ.bilinearComp (WithLp.fstL 2 ℝ V_Ω V_Λ) (WithLp.fstL 2 ℝ V_Ω V_Λ) +
    aΛ.bilinearComp (WithLp.sndL 2 ℝ V_Ω V_Λ) (WithLp.sndL 2 ℝ V_Ω V_Λ) +
    (2 * Real.pi * ε) •
      ((innerSL ℝ).bilinearComp (interfaceJumpOp TΛ ιΛ) (interfaceJumpOp TΛ ιΛ) :
        WithLp 2 (V_Ω × V_Λ) →L[ℝ] WithLp 2 (V_Ω × V_Λ) →L[ℝ] ℝ)
@[simp, grind =] theorem mixedDimBilin_apply (aΩ : V_Ω →L[ℝ] V_Ω →L[ℝ] ℝ)
    (aΛ : V_Λ →L[ℝ] V_Λ →L[ℝ] ℝ) (TΛ : V_Ω →L[ℝ] H_Λ) (ιΛ : V_Λ →L[ℝ] H_Λ) (ε : ℝ)
    (u v : WithLp 2 (V_Ω × V_Λ)) :
    mixedDimBilin aΩ aΛ TΛ ιΛ ε u v = aΩ u.fst v.fst + aΛ u.snd v.snd +
      2 * Real.pi * ε * ⟪TΛ u.fst - ιΛ u.snd, TΛ v.fst - ιΛ v.snd⟫ := by
  simp only [mixedDimBilin, add_apply, smul_apply, ContinuousLinearMap.bilinearComp_apply,
    WithLp.fstL_apply, WithLp.sndL_apply, interfaceJumpOp_apply, innerSL_apply_apply, smul_eq_mul]

/-- Symmetry of `mixedDimBilin` when `aΩ` and `aΛ` are symmetric. -/
theorem mixedDimBilin_symm {aΩ : V_Ω →L[ℝ] V_Ω →L[ℝ] ℝ} {aΛ : V_Λ →L[ℝ] V_Λ →L[ℝ] ℝ}
    (hsymΩ : ∀ u v : V_Ω, aΩ u v = aΩ v u) (hsymΛ : ∀ u v : V_Λ, aΛ u v = aΛ v u)
    (TΛ : V_Ω →L[ℝ] H_Λ) (ιΛ : V_Λ →L[ℝ] H_Λ) (ε : ℝ) (u v : WithLp 2 (V_Ω × V_Λ)) :
    mixedDimBilin aΩ aΛ TΛ ιΛ ε u v = mixedDimBilin aΩ aΛ TΛ ιΛ ε v u := by
  rw [mixedDimBilin_apply, mixedDimBilin_apply, hsymΩ, hsymΛ, real_inner_comm]

/-- Coercivity lower bound `min αΩ αΛ * ‖z‖ ^ 2 ≤ mixedDimBilin aΩ aΛ TΛ ιΛ ε z z` for `ε ≥ 0`. -/
theorem mixedDimBilin_coercive_bound {aΩ : V_Ω →L[ℝ] V_Ω →L[ℝ] ℝ} {aΛ : V_Λ →L[ℝ] V_Λ →L[ℝ] ℝ}
    {αΩ αΛ ε : ℝ} (hcoerΩ : ∀ u : V_Ω, αΩ * ‖u‖ ^ 2 ≤ aΩ u u)
    (hcoerΛ : ∀ w : V_Λ, αΛ * ‖w‖ ^ 2 ≤ aΛ w w) (hε : 0 ≤ ε)
    (TΛ : V_Ω →L[ℝ] H_Λ) (ιΛ : V_Λ →L[ℝ] H_Λ) (z : WithLp 2 (V_Ω × V_Λ)) :
    min αΩ αΛ * ‖z‖ ^ 2 ≤ mixedDimBilin aΩ aΛ TΛ ιΛ ε z z := by
  have hpen : 0 ≤ 2 * Real.pi * ε * ⟪TΛ z.fst - ιΛ z.snd, TΛ z.fst - ιΛ z.snd⟫ := by
    rw [real_inner_self_eq_norm_sq]
    exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) hε) (sq_nonneg _)
  have h1 := (mul_le_mul_of_nonneg_right (min_le_left αΩ αΛ) (sq_nonneg _)).trans (hcoerΩ z.fst)
  have h2 := (mul_le_mul_of_nonneg_right (min_le_right αΩ αΛ) (sq_nonneg _)).trans (hcoerΛ z.snd)
  rw [mixedDimBilin_apply, WithLp.prod_norm_sq_eq_of_L2, mul_add]; linarith

/-- Coercivity (`IsCoercive`) of `mixedDimBilin` when `0 < αΩ`, `0 < αΛ`, and `0 ≤ ε`. -/
theorem isCoercive_mixedDimBilin {aΩ : V_Ω →L[ℝ] V_Ω →L[ℝ] ℝ} {aΛ : V_Λ →L[ℝ] V_Λ →L[ℝ] ℝ}
    {αΩ αΛ ε : ℝ} (hαΩ : 0 < αΩ) (hcoerΩ : ∀ u : V_Ω, αΩ * ‖u‖ ^ 2 ≤ aΩ u u)
    (hαΛ : 0 < αΛ) (hcoerΛ : ∀ w : V_Λ, αΛ * ‖w‖ ^ 2 ≤ aΛ w w) (hε : 0 ≤ ε)
    (TΛ : V_Ω →L[ℝ] H_Λ) (ιΛ : V_Λ →L[ℝ] H_Λ) : IsCoercive (mixedDimBilin aΩ aΛ TΛ ιΛ ε) :=
  ⟨min αΩ αΛ, lt_min hαΩ hαΛ, fun z ↦ by
    simpa only [mul_assoc, ← sq] using mixedDimBilin_coercive_bound hcoerΩ hcoerΛ hε TΛ ιΛ z⟩

/-- Continuous decoupled 3D metric-perturbed bilinear form
`u, v ↦ aΩ u v + 2π ε ⟪TΛ u, TΛ v⟫`. -/
def continuousDecoupled3DBilin (aΩ : V_Ω →L[ℝ] V_Ω →L[ℝ] ℝ) (TΛ : V_Ω →L[ℝ] H_Λ) (ε : ℝ) :
    V_Ω →L[ℝ] V_Ω →L[ℝ] ℝ :=
  aΩ + (2 * Real.pi * ε) • ((innerSL ℝ).bilinearComp TΛ TΛ : V_Ω →L[ℝ] V_Ω →L[ℝ] ℝ)

@[simp, grind =]
theorem continuousDecoupled3DBilin_apply (aΩ : V_Ω →L[ℝ] V_Ω →L[ℝ] ℝ) (TΛ : V_Ω →L[ℝ] H_Λ)
    (ε : ℝ) (u v : V_Ω) :
    continuousDecoupled3DBilin aΩ TΛ ε u v = aΩ u v + 2 * Real.pi * ε * ⟪TΛ u, TΛ v⟫ := by
  simp [continuousDecoupled3DBilin]

/-- Coercivity (`IsCoercive`) of `continuousDecoupled3DBilin` when `0 < αΩ` and `0 ≤ ε`. -/
theorem isCoercive_continuousDecoupled3DBilin {aΩ : V_Ω →L[ℝ] V_Ω →L[ℝ] ℝ} {αΩ ε : ℝ}
    (hαΩ : 0 < αΩ) (hcoerΩ : ∀ u : V_Ω, αΩ * ‖u‖ ^ 2 ≤ aΩ u u) (hε : 0 ≤ ε)
    (TΛ : V_Ω →L[ℝ] H_Λ) : IsCoercive (continuousDecoupled3DBilin aΩ TΛ ε) := by
  refine ⟨αΩ, hαΩ, fun u ↦ ?_⟩
  have hpen : 0 ≤ 2 * Real.pi * ε * ⟪TΛ u, TΛ u⟫ := by
    rw [real_inner_self_eq_norm_sq]
    exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) hε) (sq_nonneg _)
  have h1 : αΩ * ‖u‖ * ‖u‖ ≤ aΩ u u := by simpa only [mul_assoc, ← sq] using hcoerΩ u
  rw [continuousDecoupled3DBilin_apply]; linarith

end NormedCoupling

section HilbertWellPosedness
variable {V_Ω V_Λ H_Λ : Type*} [NormedAddCommGroup V_Ω] [InnerProductSpace ℝ V_Ω]
  [NormedAddCommGroup V_Λ] [InnerProductSpace ℝ V_Λ]
  [NormedAddCommGroup H_Λ] [InnerProductSpace ℝ H_Λ]

/-- Unique existence of the weak solution `u ∈ WithLp 2 (V_Ω × V_Λ)` on complete Hilbert spaces
(representing the translated mixed-dimensional space `H¹(Ω) × H¹_{0, ∂Λ_D}(Λ)`). -/
theorem existsUnique_mixedDim_weak_solution [CompleteSpace V_Ω] [CompleteSpace V_Λ]
    {aΩ : V_Ω →L[ℝ] V_Ω →L[ℝ] ℝ} {aΛ : V_Λ →L[ℝ] V_Λ →L[ℝ] ℝ} {αΩ αΛ ε : ℝ}
    (hαΩ : 0 < αΩ) (hcoerΩ : ∀ u : V_Ω, αΩ * ‖u‖ ^ 2 ≤ aΩ u u)
    (hαΛ : 0 < αΛ) (hcoerΛ : ∀ w : V_Λ, αΛ * ‖w‖ ^ 2 ≤ aΛ w w) (hε : 0 ≤ ε)
    (TΛ : V_Ω →L[ℝ] H_Λ) (ιΛ : V_Λ →L[ℝ] H_Λ) (F : StrongDual ℝ (WithLp 2 (V_Ω × V_Λ))) :
    ∃! u : WithLp 2 (V_Ω × V_Λ), ∀ v, mixedDimBilin aΩ aΛ TΛ ιΛ ε u v = F v :=
  (isCoercive_mixedDimBilin hαΩ hcoerΩ hαΛ hcoerΛ hε TΛ ιΛ).existsUnique_forall_eq F

/-- Unique existence of the conforming Galerkin approximation on any complete subspace `W_h`. -/
theorem existsUnique_mixedDim_galerkin_solution
    {aΩ : V_Ω →L[ℝ] V_Ω →L[ℝ] ℝ} {aΛ : V_Λ →L[ℝ] V_Λ →L[ℝ] ℝ} {αΩ αΛ ε : ℝ}
    (hαΩ : 0 < αΩ) (hcoerΩ : ∀ u : V_Ω, αΩ * ‖u‖ ^ 2 ≤ aΩ u u)
    (hαΛ : 0 < αΛ) (hcoerΛ : ∀ w : V_Λ, αΛ * ‖w‖ ^ 2 ≤ aΛ w w) (hε : 0 ≤ ε)
    (TΛ : V_Ω →L[ℝ] H_Λ) (ιΛ : V_Λ →L[ℝ] H_Λ) (W_h : Submodule ℝ (WithLp 2 (V_Ω × V_Λ)))
    [CompleteSpace W_h] (F : StrongDual ℝ (WithLp 2 (V_Ω × V_Λ))) :
    ∃! u_h : WithLp 2 (V_Ω × V_Λ), u_h ∈ W_h ∧
      ∀ v_h ∈ W_h, mixedDimBilin aΩ aΛ TΛ ιΛ ε u_h v_h = F v_h :=
  (isCoercive_mixedDimBilin hαΩ hcoerΩ hαΛ hcoerΛ hε TΛ ιΛ).existsUnique_mem_forall_eq W_h F

/-- Product finite-element Galerkin well-posedness on `coupledSubmodule V_hΩ V_hΛ`. -/
theorem existsUnique_mixedDim_product_galerkin_solution
    {aΩ : V_Ω →L[ℝ] V_Ω →L[ℝ] ℝ} {aΛ : V_Λ →L[ℝ] V_Λ →L[ℝ] ℝ} {αΩ αΛ ε : ℝ}
    (hαΩ : 0 < αΩ) (hcoerΩ : ∀ u : V_Ω, αΩ * ‖u‖ ^ 2 ≤ aΩ u u)
    (hαΛ : 0 < αΛ) (hcoerΛ : ∀ w : V_Λ, αΛ * ‖w‖ ^ 2 ≤ aΛ w w) (hε : 0 ≤ ε)
    (TΛ : V_Ω →L[ℝ] H_Λ) (ιΛ : V_Λ →L[ℝ] H_Λ) (V_hΩ : Submodule ℝ V_Ω) (V_hΛ : Submodule ℝ V_Λ)
    [CompleteSpace (ContinuousLinearMap.coupledSubmodule V_hΩ V_hΛ)]
    (F : StrongDual ℝ (WithLp 2 (V_Ω × V_Λ))) :
    ∃! u_h : WithLp 2 (V_Ω × V_Λ), u_h ∈ ContinuousLinearMap.coupledSubmodule V_hΩ V_hΛ ∧
      ∀ v_h ∈ ContinuousLinearMap.coupledSubmodule V_hΩ V_hΛ,
        mixedDimBilin aΩ aΛ TΛ ιΛ ε u_h v_h = F v_h :=
  existsUnique_mixedDim_galerkin_solution hαΩ hcoerΩ hαΛ hcoerΛ hε TΛ ιΛ
    (ContinuousLinearMap.coupledSubmodule V_hΩ V_hΛ) F

end HilbertWellPosedness

section WeightedL2Instantiation
variable {X_Ω X_Λ : Type*} [MeasurableSpace X_Ω] [MeasurableSpace X_Λ]
  {V_Ω V_Λ : Type*} [SeminormedAddCommGroup V_Ω] [NormedSpace ℝ V_Ω]
  [SeminormedAddCommGroup V_Λ] [NormedSpace ℝ V_Λ]

/-- Three-dimensional elliptic-reaction bilinear form on `(X_Ω, μΩ)`. -/
def ellipticReactionBilin {μΩ : Measure X_Ω}
    (gradΩ : V_Ω →L[ℝ] Lp (EuclideanSpace ℝ (Fin 3)) 2 μΩ) (valΩ : V_Ω →L[ℝ] Lp ℝ 2 μΩ)
    (kΩ σΩ : ℝ) : V_Ω →L[ℝ] V_Ω →L[ℝ] ℝ :=
  kΩ • (innerSL ℝ : Lp (EuclideanSpace ℝ (Fin 3)) 2 μΩ →L[ℝ] _ →L[ℝ] ℝ).bilinearComp gradΩ gradΩ +
    σΩ • (innerSL ℝ : Lp ℝ 2 μΩ →L[ℝ] Lp ℝ 2 μΩ →L[ℝ] ℝ).bilinearComp valΩ valΩ

/-- Integral representation of `ellipticReactionBilin` on `(X_Ω, μΩ)`. -/
theorem ellipticReactionBilin_eq_integral {μΩ : Measure X_Ω}
    (gradΩ : V_Ω →L[ℝ] Lp (EuclideanSpace ℝ (Fin 3)) 2 μΩ) (valΩ : V_Ω →L[ℝ] Lp ℝ 2 μΩ)
    (kΩ σΩ : ℝ) (u v : V_Ω) : ellipticReactionBilin gradΩ valΩ kΩ σΩ u v =
      kΩ * (∫ x, ⟪gradΩ u x, gradΩ v x⟫ ∂μΩ) + σΩ * (∫ x, valΩ u x * valΩ v x ∂μΩ) := by
  simp only [ellipticReactionBilin, add_apply, smul_apply, ContinuousLinearMap.bilinearComp_apply,
    innerSL_apply_apply, smul_eq_mul, L2.inner_def, RCLike.inner_apply, conj_trivial,
    mul_comm (valΩ u _)]

/-- One-dimensional cross-section-weighted arc-length diffusion bilinear form on `(X_Λ, μD)`. -/
def arcDiffusionBilin {μD : Measure X_Λ} (arcDeriv : V_Λ →L[ℝ] Lp ℝ 2 μD) (kΛ : ℝ) :
    V_Λ →L[ℝ] V_Λ →L[ℝ] ℝ :=
  kΛ • (innerSL ℝ : Lp ℝ 2 μD →L[ℝ] Lp ℝ 2 μD →L[ℝ] ℝ).bilinearComp arcDeriv arcDeriv

/-- Integral representation of `arcDiffusionBilin` with respect to `μD`. -/
theorem arcDiffusionBilin_eq_integral {μD : Measure X_Λ} (arcDeriv : V_Λ →L[ℝ] Lp ℝ 2 μD)
    (kΛ : ℝ) (u v : V_Λ) :
    arcDiffusionBilin arcDeriv kΛ u v = kΛ * ∫ s, arcDeriv u s * arcDeriv v s ∂μD := by
  simp only [arcDiffusionBilin, smul_apply, ContinuousLinearMap.bilinearComp_apply,
    innerSL_apply_apply, smul_eq_mul, L2.inner_def, RCLike.inner_apply, conj_trivial,
    mul_comm (arcDeriv u _)]

/-- Integral representation of `mixedDimBilin` when the interface space is `Lp ℝ 2 μdD`. -/
theorem mixedDimBilin_lp_coupling_eq_integral {μdD : Measure X_Λ}
    (aΩ : V_Ω →L[ℝ] V_Ω →L[ℝ] ℝ) (aΛ : V_Λ →L[ℝ] V_Λ →L[ℝ] ℝ)
    (TΛ : V_Ω →L[ℝ] Lp ℝ 2 μdD) (ιΛ : V_Λ →L[ℝ] Lp ℝ 2 μdD) (ε : ℝ)
    (u v : WithLp 2 (V_Ω × V_Λ)) : mixedDimBilin aΩ aΛ TΛ ιΛ ε u v = aΩ u.fst v.fst +
      aΛ u.snd v.snd +
      2 * Real.pi * ε * ∫ s, (TΛ u.fst - ιΛ u.snd) s * (TΛ v.fst - ιΛ v.snd) s ∂μdD := by
  simp only [mixedDimBilin_apply, L2.inner_def, RCLike.inner_apply, conj_trivial,
    mul_comm ((TΛ u.fst - ιΛ u.snd) _)]

/-- Non-degenerate Lebesgue-measure 3D-1D operator instantiation on `(0, 1)^3` and `(0, 1)` with a
nonzero integral-average trace operator `TΛ` and coercive symmetric `mixedDimBilin`. -/
theorem exists_measureTheory_mixedDim_coercive_operator :
    ∃ (μΩ : Measure (Fin 3 → ℝ)) (μΛ : Measure ℝ),
      let VΩ := WithLp 2 (Lp ℝ 2 μΩ × Lp (EuclideanSpace ℝ (Fin 3)) 2 μΩ)
      let VΛ := Lp ℝ 2 μΛ
      let aΩ := ellipticReactionBilin (WithLp.sndL 2 ℝ (Lp ℝ 2 μΩ) _)
        (WithLp.fstL 2 ℝ _ (Lp (EuclideanSpace ℝ (Fin 3)) 2 μΩ)) 1 1
      let aΛ := arcDiffusionBilin (ContinuousLinearMap.id ℝ VΛ) 1
      let ιΛ := ContinuousLinearMap.id ℝ VΛ
      ∃ TΛ : VΩ →L[ℝ] Lp ℝ 2 μΛ, TΛ ≠ 0 ∧ IsCoercive (mixedDimBilin aΩ aΛ TΛ ιΛ 1) ∧
        (∀ u v, mixedDimBilin aΩ aΛ TΛ ιΛ 1 u v = mixedDimBilin aΩ aΛ TΛ ιΛ 1 v u) ∧
        ∃ z : WithLp 2 (VΩ × VΛ), interfaceJumpOp TΛ ιΛ z ≠ 0 := by
  let μΩ : Measure (Fin 3 → ℝ) := volume.restrict (Set.univ.pi fun _ ↦ Set.Ioo (0 : ℝ) 1)
  let μΛ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hμΩ : μΩ Set.univ = 1 := by simp [μΩ, volume_pi_pi, Real.volume_Ioo]
  have hμΛ : μΛ Set.univ = 1 := by simp [μΛ, Real.volume_Ioo]
  have : IsFiniteMeasure μΩ := ⟨by rw [hμΩ]; exact ENNReal.one_lt_top⟩
  have : IsFiniteMeasure μΛ := ⟨by rw [hμΛ]; exact ENNReal.one_lt_top⟩
  have : NeZero μΩ := ⟨by rw [← Measure.measure_univ_ne_zero, hμΩ]; exact one_ne_zero⟩
  have : NeZero μΛ := ⟨by rw [← Measure.measure_univ_ne_zero, hμΛ]; exact one_ne_zero⟩
  let u1 : Lp ℝ 2 μΩ := Lp.const 2 μΩ (1 : ℝ)
  let w1 : Lp ℝ 2 μΛ := Lp.const 2 μΛ (1 : ℝ)
  have hu1_norm : ‖u1‖ = 1 := by
    simp [u1, Lp.norm_const 2 μΩ (1 : ℝ) two_ne_zero, Measure.real, hμΩ]
  have hu1_ne : u1 ≠ 0 := fun h0 ↦ by simp [h0] at hu1_norm
  have hw1_ne : w1 ≠ 0 := fun hw0 ↦ by
    have h1 : ‖w1‖ = 1 := by simp [w1, Lp.norm_const 2 μΛ (1 : ℝ) two_ne_zero, Measure.real, hμΛ]
    simp [hw0] at h1
  let TΛ : WithLp 2 (Lp ℝ 2 μΩ × Lp (EuclideanSpace ℝ (Fin 3)) 2 μΩ) →L[ℝ] Lp ℝ 2 μΛ :=
    ((innerSL ℝ u1).comp (WithLp.fstL 2 ℝ _ _)).smulRight w1
  refine ⟨μΩ, μΛ, TΛ, fun hT0 ↦ hw1_ne ?_, ?_, ?_, ⟨WithLp.toLp 2 (0, w1), by simpa [TΛ]⟩⟩
  · have hval := congrArg (fun L ↦ L (WithLp.toLp 2 (u1, 0))) hT0
    exact (by simpa [TΛ] using hval : u1 = 0 ∨ w1 = 0).resolve_left hu1_ne
  · refine isCoercive_mixedDimBilin zero_lt_one (fun u ↦ ?_) zero_lt_one
      (fun w ↦ by simp [arcDiffusionBilin]) zero_le_one TΛ (.id ℝ _)
    simp only [ellipticReactionBilin, one_smul, add_apply, ContinuousLinearMap.bilinearComp_apply,
      innerSL_apply_apply, WithLp.sndL_apply, WithLp.fstL_apply, real_inner_self_eq_norm_sq,
      one_mul, WithLp.prod_norm_sq_eq_of_L2]
    linarith
  · exact fun u v ↦ mixedDimBilin_symm
      (fun x y ↦ by simp [ellipticReactionBilin, real_inner_comm])
      (fun x y ↦ by simp [arcDiffusionBilin, real_inner_comm]) TΛ (.id ℝ _) 1 u v

end WeightedL2Instantiation

section ErrataCounterexample

/-- Literal transcription of `aΩ u₁ v₁ + aΛ u₂ u₂ + 2π ε ⟪TΛ u₁ - ιΛ u₂, TΛ v₁ - ιΛ v₂⟫` carrying
the repeated `u₂` argument in `aΛ`. -/
def printedMixedDimDisplay {V_Ω V_Λ H_Λ : Type*} [SeminormedAddCommGroup V_Ω] [NormedSpace ℝ V_Ω]
    [SeminormedAddCommGroup V_Λ] [NormedSpace ℝ V_Λ]
    [NormedAddCommGroup H_Λ] [InnerProductSpace ℝ H_Λ]
    (aΩ : V_Ω →L[ℝ] V_Ω →L[ℝ] ℝ) (aΛ : V_Λ →L[ℝ] V_Λ →L[ℝ] ℝ)
    (TΛ : V_Ω →L[ℝ] H_Λ) (ιΛ : V_Λ →L[ℝ] H_Λ) (ε : ℝ) (u v : WithLp 2 (V_Ω × V_Λ)) : ℝ :=
  aΩ u.fst v.fst + aΛ u.snd u.snd +
    2 * Real.pi * ε * ⟪TΛ u.fst - ιΛ u.snd, TΛ v.fst - ιΛ v.snd⟫

/-- On any nontrivial 1D space `V_Λ` with coercive `aΛ`, `printedMixedDimDisplay` is neither
right-additive nor symmetric for any `aΩ`, `TΛ`, `ιΛ`, and `ε`. -/
theorem printedMixedDimDisplay_not_symm_not_linear_right {V_Ω V_Λ H_Λ : Type*}
    [SeminormedAddCommGroup V_Ω] [NormedSpace ℝ V_Ω]
    [NormedAddCommGroup V_Λ] [NormedSpace ℝ V_Λ] [Nontrivial V_Λ]
    [NormedAddCommGroup H_Λ] [InnerProductSpace ℝ H_Λ]
    (aΩ : V_Ω →L[ℝ] V_Ω →L[ℝ] ℝ) {aΛ : V_Λ →L[ℝ] V_Λ →L[ℝ] ℝ} {αΛ : ℝ} (hαΛ : 0 < αΛ)
    (hcoerΛ : ∀ w : V_Λ, αΛ * ‖w‖ ^ 2 ≤ aΛ w w)
    (TΛ : V_Ω →L[ℝ] H_Λ) (ιΛ : V_Λ →L[ℝ] H_Λ) (ε : ℝ) :
    let f := printedMixedDimDisplay aΩ aΛ TΛ ιΛ ε
    (∃ u v₁ v₂ : WithLp 2 (V_Ω × V_Λ), u ≠ 0 ∧ v₁ ≠ 0 ∧ v₂ ≠ 0 ∧ f u (v₁ + v₂) ≠ f u v₁ + f u v₂) ∧
    (∃ u v : WithLp 2 (V_Ω × V_Λ), u ≠ 0 ∧ v ≠ 0 ∧ f u v ≠ f v u) := by
  intro f; obtain ⟨w, hw⟩ := exists_ne (0 : V_Λ)
  have ha_pos : 0 < aΛ w w :=
    (mul_pos hαΛ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hw))).trans_le (hcoerΛ w)
  let u : WithLp 2 (V_Ω × V_Λ) := WithLp.toLp 2 (0, w)
  let v : WithLp 2 (V_Ω × V_Λ) := WithLp.toLp 2 (0, (2 : ℝ) • w)
  have hu_ne : u ≠ 0 := fun h ↦ hw (congrArg WithLp.snd h)
  have hv_ne : v ≠ 0 := fun h ↦
    hw ((smul_eq_zero.mp (congrArg WithLp.snd h)).resolve_left two_ne_zero)
  refine ⟨⟨u, u, u, hu_ne, hu_ne, hu_ne, fun hadd ↦ ?_⟩, ⟨u, v, hu_ne, hv_ne, fun hsym ↦ ?_⟩⟩
  · have hval : f u (u + u) - (f u u + f u u) = -aΛ w w := by
      simp only [f, printedMixedDimDisplay, u, WithLp.add_fst, WithLp.add_snd, WithLp.toLp_fst,
        WithLp.toLp_snd, add_zero, map_zero, map_add, zero_sub, neg_add, inner_neg_left,
        inner_neg_right, neg_neg, inner_add_right]; ring
    linarith
  · have hval : f u v - f v u = -3 * aΛ w w := by
      simp only [f, printedMixedDimDisplay, u, v, WithLp.toLp_fst, WithLp.toLp_snd, map_zero,
        map_smul, smul_apply, smul_eq_mul, zero_sub, inner_neg_left, inner_neg_right, neg_neg,
        real_inner_smul_left, real_inner_smul_right]; ring
    linarith

/-- Lebesgue $L^2((0, 1)^3) \times L^2((0, 1))$ counterexample showing that with symmetric coercive
`ellipticReactionBilin` and `arcDiffusionBilin` and a nonzero integral-average trace `TΛ`,
`printedMixedDimDisplay` fails both right-additivity and symmetry for every `ε : ℝ`. -/
theorem exists_printed_mixedDim_display_not_symm_not_linear_right (ε : ℝ) :
    ∃ (μΩ : Measure (Fin 3 → ℝ)) (μΛ : Measure ℝ),
      let VΩ := WithLp 2 (Lp ℝ 2 μΩ × Lp (EuclideanSpace ℝ (Fin 3)) 2 μΩ)
      let VΛ := Lp ℝ 2 μΛ
      let aΩ := ellipticReactionBilin (WithLp.sndL 2 ℝ (Lp ℝ 2 μΩ) _)
        (WithLp.fstL 2 ℝ _ (Lp (EuclideanSpace ℝ (Fin 3)) 2 μΩ)) 1 1
      let aΛ := arcDiffusionBilin (ContinuousLinearMap.id ℝ VΛ) 1
      ∃ TΛ : VΩ →L[ℝ] VΛ, TΛ ≠ 0 ∧ IsCoercive (mixedDimBilin aΩ aΛ TΛ (.id ℝ VΛ) 1) ∧
        let f := printedMixedDimDisplay aΩ aΛ TΛ (.id ℝ VΛ) ε
        (∃ u v₁ v₂ : WithLp 2 (VΩ × VΛ), u ≠ 0 ∧ v₁ ≠ 0 ∧ v₂ ≠ 0 ∧
          f u (v₁ + v₂) ≠ f u v₁ + f u v₂) ∧
        (∃ u v : WithLp 2 (VΩ × VΛ), u ≠ 0 ∧ v ≠ 0 ∧ f u v ≠ f v u) := by
  obtain ⟨μΩ, μΛ, TΛ, hT_ne, hcoer, -, ⟨z, hz⟩⟩ := exists_measureTheory_mixedDim_coercive_operator
  have : Nontrivial (Lp ℝ 2 μΛ) := ⟨0, TΛ z.fst - z.snd, hz.symm⟩
  exact ⟨μΩ, μΛ, TΛ, hT_ne, hcoer, printedMixedDimDisplay_not_symm_not_linear_right _ zero_lt_one
    (fun w ↦ by simp [arcDiffusionBilin]) TΛ (.id ℝ _) ε⟩

end ErrataCounterexample
end VariationalFormulation

/-! ### 3. Discrete $2 \times 2$ Block System, Metric Term, and Block Right Preconditioning -/

section DiscreteBlockSystem
variable {n₀ n₁ : ℕ}

/-- Block-diagonal uncoupled stiffness matrix `K_h^μ = diag(K_{h,00}, K_{h,11}^μ)`. -/
def coupledDiagStiffness (K00 : Matrix (Fin n₀) (Fin n₀) ℝ) (K11 : Matrix (Fin n₁) (Fin n₁) ℝ) :
    Matrix (Fin n₀ ⊕ Fin n₁) (Fin n₀ ⊕ Fin n₁) ℝ := Matrix.fromBlocks K00 0 0 K11

/-- Full coupled $2 \times 2$ block matrix `A_h^μ = K_h^μ + 2π ε M_h^μ`. -/
def coupledSystemMatrix (K00 : Matrix (Fin n₀) (Fin n₀) ℝ) (K11 : Matrix (Fin n₁) (Fin n₁) ℝ)
    (M00 : Matrix (Fin n₀) (Fin n₀) ℝ) (M01 : Matrix (Fin n₀) (Fin n₁) ℝ)
    (M10 : Matrix (Fin n₁) (Fin n₀) ℝ) (M11 : Matrix (Fin n₁) (Fin n₁) ℝ) (ε : ℝ) :
    Matrix (Fin n₀ ⊕ Fin n₁) (Fin n₀ ⊕ Fin n₁) ℝ :=
  Matrix.fromBlocks K00 0 0 K11 + (2 * Real.pi * ε) • Matrix.fromBlocks M00 M01 M10 M11

/-- Positive definiteness of `coupledDiagStiffness K00 K11` when `K00` and `K11` are `PosDef`. -/
theorem posDef_coupledDiagStiffness {K00 : Matrix (Fin n₀) (Fin n₀) ℝ}
    {K11 : Matrix (Fin n₁) (Fin n₁) ℝ} (hK00 : K00.PosDef) (hK11 : K11.PosDef) :
    (coupledDiagStiffness K00 K11).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.IsHermitian.fromBlocks hK00.isHermitian (by simp) hK11.isHermitian) fun x hx ↦ ?_
  simp only [coupledDiagStiffness, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add,
    star_trivial, Matrix.dotProduct_block, Sum.elim_comp_inl, Sum.elim_comp_inr]
  have hne : x ∘ Sum.inl ≠ 0 ∨ x ∘ Sum.inr ≠ 0 := by
    by_contra h; push Not at h
    exact hx (funext fun i ↦ by cases i <;> [exact congrFun h.1 _; exact congrFun h.2 _])
  rcases hne with h0 | h1
  · exact add_pos_of_pos_of_nonneg (by simpa [star_trivial] using hK00.dotProduct_mulVec_pos h0)
      (by simpa [star_trivial] using hK11.posSemidef.dotProduct_mulVec_nonneg _)
  · exact add_pos_of_nonneg_of_pos
      (by simpa [star_trivial] using hK00.posSemidef.dotProduct_mulVec_nonneg _)
      (by simpa [star_trivial] using hK11.dotProduct_mulVec_pos h1)

section AssemblyAndPosDef
variable {V_Ω V_Λ H_Λ : Type*} [SeminormedAddCommGroup V_Ω] [NormedSpace ℝ V_Ω]
  [SeminormedAddCommGroup V_Λ] [NormedSpace ℝ V_Λ]
  [NormedAddCommGroup H_Λ] [InnerProductSpace ℝ H_Λ]

/-- Combined finite element basis on `Fin n₀ ⊕ Fin n₁` in `WithLp 2 (V_Ω × V_Λ)`. -/
def coupledBasis (ΦΩ : Fin n₀ → V_Ω) (ΦΛ : Fin n₁ → V_Λ) :
    Fin n₀ ⊕ Fin n₁ → WithLp 2 (V_Ω × V_Λ) :=
  Sum.elim (fun i ↦ WithLp.toLp 2 (ΦΩ i, 0)) (fun k ↦ WithLp.toLp 2 (0, ΦΛ k))

/-- Top-left 3D metric coupling block `M_{h,00}^μ` with entries `⟪TΛ (ΦΩ j), TΛ (ΦΩ i)⟫`. -/
def metricBlock00 (TΛ : V_Ω →L[ℝ] H_Λ) (ΦΩ : Fin n₀ → V_Ω) : Matrix (Fin n₀) (Fin n₀) ℝ :=
  Matrix.gramMass TΛ.toLinearMap ΦΩ

/-- Top-right 3D-1D coupling block `M_{h,01}^μ` with entries `-⟪TΛ (ΦΩ i), ιΛ (ΦΛ l)⟫`. -/
def metricBlock01 (TΛ : V_Ω →L[ℝ] H_Λ) (ιΛ : V_Λ →L[ℝ] H_Λ) (ΦΩ : Fin n₀ → V_Ω)
    (ΦΛ : Fin n₁ → V_Λ) : Matrix (Fin n₀) (Fin n₁) ℝ :=
  Matrix.of fun i l ↦ -⟪TΛ (ΦΩ i), ιΛ (ΦΛ l)⟫

/-- Bottom-left 1D-3D coupling block `M_{h,10}^μ` with entries `-⟪TΛ (ΦΩ j), ιΛ (ΦΛ k)⟫`. -/
def metricBlock10 (TΛ : V_Ω →L[ℝ] H_Λ) (ιΛ : V_Λ →L[ℝ] H_Λ) (ΦΩ : Fin n₀ → V_Ω)
    (ΦΛ : Fin n₁ → V_Λ) : Matrix (Fin n₁) (Fin n₀) ℝ :=
  Matrix.of fun k j ↦ -⟪TΛ (ΦΩ j), ιΛ (ΦΛ k)⟫

/-- Bottom-right 1D mass coupling block `M_{h,11}^μ` with entries `⟪ιΛ (ΦΛ l), ιΛ (ΦΛ k)⟫`. -/
def metricBlock11 (ιΛ : V_Λ →L[ℝ] H_Λ) (ΦΛ : Fin n₁ → V_Λ) : Matrix (Fin n₁) (Fin n₁) ℝ :=
  Matrix.gramMass ιΛ.toLinearMap ΦΛ

@[simp, grind =]
theorem metricBlock10_eq_transpose_metricBlock01 (TΛ : V_Ω →L[ℝ] H_Λ) (ιΛ : V_Λ →L[ℝ] H_Λ)
    (ΦΩ : Fin n₀ → V_Ω) (ΦΛ : Fin n₁ → V_Λ) :
    metricBlock10 TΛ ιΛ ΦΩ ΦΛ = (metricBlock01 TΛ ιΛ ΦΩ ΦΛ)ᵀ := by rfl

/-- Assembled $2 \times 2$ coupling block matrix `M_h^μ`. -/
def couplingBlockMatrix (TΛ : V_Ω →L[ℝ] H_Λ) (ιΛ : V_Λ →L[ℝ] H_Λ) (ΦΩ : Fin n₀ → V_Ω)
    (ΦΛ : Fin n₁ → V_Λ) : Matrix (Fin n₀ ⊕ Fin n₁) (Fin n₀ ⊕ Fin n₁) ℝ :=
  Matrix.fromBlocks (metricBlock00 TΛ ΦΩ) (metricBlock01 TΛ ιΛ ΦΩ ΦΛ)
    (metricBlock10 TΛ ιΛ ΦΩ ΦΛ) (metricBlock11 ιΛ ΦΛ)

/-- Identification of `couplingBlockMatrix` with the Gram mass matrix of `interfaceJumpOp`. -/
theorem couplingBlockMatrix_eq_gramMass (TΛ : V_Ω →L[ℝ] H_Λ) (ιΛ : V_Λ →L[ℝ] H_Λ)
    (ΦΩ : Fin n₀ → V_Ω) (ΦΛ : Fin n₁ → V_Λ) : couplingBlockMatrix TΛ ιΛ ΦΩ ΦΛ =
      Matrix.gramMass (interfaceJumpOp TΛ ιΛ).toLinearMap (coupledBasis ΦΩ ΦΛ) := by
  ext (i | k) (j | l) <;>
    simp [couplingBlockMatrix, metricBlock00, metricBlock01, metricBlock10, metricBlock11,
      coupledBasis, real_inner_comm]

/-- Exact Galerkin assembly identity between `Matrix.galerkinStiffness` of `mixedDimBilin` and
`coupledSystemMatrix`. -/
theorem galerkinStiffness_mixedDimBilin (aΩ : V_Ω →L[ℝ] V_Ω →L[ℝ] ℝ)
    (aΛ : V_Λ →L[ℝ] V_Λ →L[ℝ] ℝ) (TΛ : V_Ω →L[ℝ] H_Λ) (ιΛ : V_Λ →L[ℝ] H_Λ) (ε : ℝ)
    (ΦΩ : Fin n₀ → V_Ω) (ΦΛ : Fin n₁ → V_Λ) :
    Matrix.galerkinStiffness (mixedDimBilin aΩ aΛ TΛ ιΛ ε).toLinearMap₁₂ (coupledBasis ΦΩ ΦΛ) =
      coupledSystemMatrix (Matrix.galerkinStiffness aΩ.toLinearMap₁₂ ΦΩ)
        (Matrix.galerkinStiffness aΛ.toLinearMap₁₂ ΦΛ) (metricBlock00 TΛ ΦΩ)
        (metricBlock01 TΛ ιΛ ΦΩ ΦΛ) (metricBlock10 TΛ ιΛ ΦΩ ΦΛ) (metricBlock11 ιΛ ΦΛ) ε := by
  ext (i | k) (j | l) <;>
    simp [coupledBasis, coupledSystemMatrix, metricBlock00, metricBlock01, metricBlock10,
      metricBlock11, smul_eq_mul, real_inner_comm]

/-- Positive semidefiniteness of `metricBlock00`. -/
theorem posSemidef_metricBlock00 (TΛ : V_Ω →L[ℝ] H_Λ) (ΦΩ : Fin n₀ → V_Ω) :
    (metricBlock00 TΛ ΦΩ).PosSemidef := Matrix.posSemidef_gramMass TΛ.toLinearMap ΦΩ

/-- Positive semidefiniteness of `metricBlock11`. -/
theorem posSemidef_metricBlock11 (ιΛ : V_Λ →L[ℝ] H_Λ) (ΦΛ : Fin n₁ → V_Λ) :
    (metricBlock11 ιΛ ΦΛ).PosSemidef := Matrix.posSemidef_gramMass ιΛ.toLinearMap ΦΛ

/-- Positive semidefiniteness of `couplingBlockMatrix`. -/
theorem posSemidef_couplingBlockMatrix (TΛ : V_Ω →L[ℝ] H_Λ) (ιΛ : V_Λ →L[ℝ] H_Λ)
    (ΦΩ : Fin n₀ → V_Ω) (ΦΛ : Fin n₁ → V_Λ) : (couplingBlockMatrix TΛ ιΛ ΦΩ ΦΛ).PosSemidef :=
  couplingBlockMatrix_eq_gramMass TΛ ιΛ ΦΩ ΦΛ ▸
    Matrix.posSemidef_gramMass (interfaceJumpOp TΛ ιΛ).toLinearMap (coupledBasis ΦΩ ΦΛ)

/-- Positive definiteness of the Galerkin `coupledSystemMatrix` for `K00.PosDef`, `K11.PosDef`,
and `ε ≥ 0`. -/
theorem posDef_coupledSystemMatrix_galerkin {K00 : Matrix (Fin n₀) (Fin n₀) ℝ}
    {K11 : Matrix (Fin n₁) (Fin n₁) ℝ} (hK00 : K00.PosDef) (hK11 : K11.PosDef)
    (TΛ : V_Ω →L[ℝ] H_Λ) (ιΛ : V_Λ →L[ℝ] H_Λ) (ΦΩ : Fin n₀ → V_Ω) (ΦΛ : Fin n₁ → V_Λ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (coupledSystemMatrix K00 K11 (metricBlock00 TΛ ΦΩ) (metricBlock01 TΛ ιΛ ΦΩ ΦΛ)
      (metricBlock10 TΛ ιΛ ΦΩ ΦΛ) (metricBlock11 ιΛ ΦΛ) ε).PosDef :=
  (posDef_coupledDiagStiffness hK00 hK11).add_posSemidef
    ((posSemidef_couplingBlockMatrix TΛ ιΛ ΦΩ ΦΛ).smul
      (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) hε))

/-- Nonsingularity of the Galerkin `coupledSystemMatrix` for `K00.PosDef`, `K11.PosDef`, and
`ε ≥ 0`. -/
theorem isUnit_coupledSystemMatrix_galerkin {K00 : Matrix (Fin n₀) (Fin n₀) ℝ}
    {K11 : Matrix (Fin n₁) (Fin n₁) ℝ} (hK00 : K00.PosDef) (hK11 : K11.PosDef)
    (TΛ : V_Ω →L[ℝ] H_Λ) (ιΛ : V_Λ →L[ℝ] H_Λ) (ΦΩ : Fin n₀ → V_Ω) (ΦΛ : Fin n₁ → V_Λ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    IsUnit (coupledSystemMatrix K00 K11 (metricBlock00 TΛ ΦΩ) (metricBlock01 TΛ ιΛ ΦΩ ΦΛ)
      (metricBlock10 TΛ ιΛ ΦΩ ΦΛ) (metricBlock11 ιΛ ΦΛ) ε) :=
  (posDef_coupledSystemMatrix_galerkin hK00 hK11 TΛ ιΛ ΦΩ ΦΛ hε).isUnit

end AssemblyAndPosDef

/-- Decoupled 3D metric-perturbed operator `C_h^μ = K_{h,00} + 2π ε M_{h,00}^μ`. -/
def decoupled3DMatrix (K00 M00 : Matrix (Fin n₀) (Fin n₀) ℝ) (ε : ℝ) : Matrix (Fin n₀) (Fin n₀) ℝ :=
  K00 + (2 * Real.pi * ε) • M00
theorem decoupled3DMatrix_def (K00 M00 : Matrix (Fin n₀) (Fin n₀) ℝ) (ε : ℝ) :
    decoupled3DMatrix K00 M00 ε = K00 + (2 * Real.pi * ε) • M00 := by rfl

/-- Decoupled 1D diagonal block `K_{h,11}^μ + 2π ε M_{h,11}^μ`. -/
def decoupled1DMatrix (K11 M11 : Matrix (Fin n₁) (Fin n₁) ℝ) (ε : ℝ) : Matrix (Fin n₁) (Fin n₁) ℝ :=
  K11 + (2 * Real.pi * ε) • M11

section GalerkinMatrixEquiv
variable {V_Ω V_Λ H_Λ : Type*} [SeminormedAddCommGroup V_Ω] [NormedSpace ℝ V_Ω]
  [SeminormedAddCommGroup V_Λ] [NormedSpace ℝ V_Λ]
  [NormedAddCommGroup H_Λ] [InnerProductSpace ℝ H_Λ]

/-- Exact Galerkin assembly of `continuousDecoupled3DBilin` as `decoupled3DMatrix`. -/
theorem galerkinStiffness_continuousDecoupled3DBilin (aΩ : V_Ω →L[ℝ] V_Ω →L[ℝ] ℝ)
    (TΛ : V_Ω →L[ℝ] H_Λ) (ε : ℝ) (ΦΩ : Fin n₀ → V_Ω) :
    Matrix.galerkinStiffness (continuousDecoupled3DBilin aΩ TΛ ε).toLinearMap₁₂ ΦΩ =
      decoupled3DMatrix (Matrix.galerkinStiffness aΩ.toLinearMap₁₂ ΦΩ) (metricBlock00 TΛ ΦΩ) ε := by
  ext i j; simp [decoupled3DMatrix, metricBlock00, smul_eq_mul, real_inner_comm]

/-- Equivalence between the discrete Galerkin variational system on basis test vectors and the
block matrix equation `coupledSystemMatrix *ᵥ u = F`. -/
theorem coupledSystemMatrix_mulVec_eq_iff (aΩ : V_Ω →L[ℝ] V_Ω →L[ℝ] ℝ)
    (aΛ : V_Λ →L[ℝ] V_Λ →L[ℝ] ℝ) (TΛ : V_Ω →L[ℝ] H_Λ) (ιΛ : V_Λ →L[ℝ] H_Λ) (ε : ℝ)
    (ΦΩ : Fin n₀ → V_Ω) (ΦΛ : Fin n₁ → V_Λ) (F : StrongDual ℝ (WithLp 2 (V_Ω × V_Λ)))
    (u : Fin n₀ ⊕ Fin n₁ → ℝ) :
    coupledSystemMatrix (Matrix.galerkinStiffness aΩ.toLinearMap₁₂ ΦΩ)
        (Matrix.galerkinStiffness aΛ.toLinearMap₁₂ ΦΛ) (metricBlock00 TΛ ΦΩ)
        (metricBlock01 TΛ ιΛ ΦΩ ΦΛ) (metricBlock10 TΛ ιΛ ΦΩ ΦΛ) (metricBlock11 ιΛ ΦΛ) ε *ᵥ u =
      (fun idx ↦ F (coupledBasis ΦΩ ΦΛ idx)) ↔
      ∀ idx : Fin n₀ ⊕ Fin n₁,
        mixedDimBilin aΩ aΛ TΛ ιΛ ε (∑ j, u j • coupledBasis ΦΩ ΦΛ j)
          (coupledBasis ΦΩ ΦΛ idx) = F (coupledBasis ΦΩ ΦΛ idx) := by
  rw [← galerkinStiffness_mixedDimBilin, funext_iff]
  refine forall_congr' fun idx ↦ ?_
  rw [Matrix.mulVec_galerkinStiffness_apply]; rfl

end GalerkinMatrixEquiv

/-- Positive definiteness of `decoupled3DMatrix` for `K00.PosDef`, `M00.PosSemidef`, and `ε ≥ 0`. -/
theorem posDef_decoupled3DMatrix {K00 M00 : Matrix (Fin n₀) (Fin n₀) ℝ} {ε : ℝ}
    (hK00 : K00.PosDef) (hM00 : M00.PosSemidef) (hε : 0 ≤ ε) :
    (decoupled3DMatrix K00 M00 ε).PosDef :=
  hK00.add_posSemidef (hM00.smul (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) hε))

/-- Nonsingularity of `decoupled3DMatrix` for `K00.PosDef`, `M00.PosSemidef`, and `ε ≥ 0`. -/
theorem isUnit_decoupled3DMatrix {K00 M00 : Matrix (Fin n₀) (Fin n₀) ℝ} {ε : ℝ}
    (hK00 : K00.PosDef) (hM00 : M00.PosSemidef) (hε : 0 ≤ ε) :
    IsUnit (decoupled3DMatrix K00 M00 ε) := (posDef_decoupled3DMatrix hK00 hM00 hε).isUnit

/-- Positive definiteness of `decoupled1DMatrix` for `K11.PosDef`, `M11.PosSemidef`, and `ε ≥ 0`. -/
theorem posDef_decoupled1DMatrix {K11 M11 : Matrix (Fin n₁) (Fin n₁) ℝ} {ε : ℝ}
    (hK11 : K11.PosDef) (hM11 : M11.PosSemidef) (hε : 0 ≤ ε) :
    (decoupled1DMatrix K11 M11 ε).PosDef :=
  hK11.add_posSemidef (hM11.smul (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) hε))

/-- Nonsingularity of `decoupled1DMatrix` for `K11.PosDef`, `M11.PosSemidef`, and `ε ≥ 0`. -/
theorem isUnit_decoupled1DMatrix {K11 M11 : Matrix (Fin n₁) (Fin n₁) ℝ} {ε : ℝ}
    (hK11 : K11.PosDef) (hM11 : M11.PosSemidef) (hε : 0 ≤ ε) :
    IsUnit (decoupled1DMatrix K11 M11 ε) := (posDef_decoupled1DMatrix hK11 hM11 hε).isUnit

/-- Block upper-triangular part `U_h^μ` of `coupledSystemMatrix`. -/
def coupledUpperTriPart (K00 : Matrix (Fin n₀) (Fin n₀) ℝ) (K11 : Matrix (Fin n₁) (Fin n₁) ℝ)
    (M00 : Matrix (Fin n₀) (Fin n₀) ℝ) (M01 : Matrix (Fin n₀) (Fin n₁) ℝ)
    (M11 : Matrix (Fin n₁) (Fin n₁) ℝ) (ε : ℝ) : Matrix (Fin n₀ ⊕ Fin n₁) (Fin n₀ ⊕ Fin n₁) ℝ :=
  Matrix.fromBlocks (decoupled3DMatrix K00 M00 ε) ((2 * Real.pi * ε) • M01) 0
    (decoupled1DMatrix K11 M11 ε)
theorem coupledUpperTriPart_def (K00 : Matrix (Fin n₀) (Fin n₀) ℝ)
    (K11 : Matrix (Fin n₁) (Fin n₁) ℝ) (M00 : Matrix (Fin n₀) (Fin n₀) ℝ)
    (M01 : Matrix (Fin n₀) (Fin n₁) ℝ) (M11 : Matrix (Fin n₁) (Fin n₁) ℝ) (ε : ℝ) :
    coupledUpperTriPart K00 K11 M00 M01 M11 ε =
      Matrix.fromBlocks (decoupled3DMatrix K00 M00 ε) ((2 * Real.pi * ε) • M01) 0
        (decoupled1DMatrix K11 M11 ε) := by rfl

/-- `coupledUpperTriPart` is a unit iff `decoupled3DMatrix` and `decoupled1DMatrix` are units. -/
theorem isUnit_coupledUpperTriPart {K00 M00 : Matrix (Fin n₀) (Fin n₀) ℝ}
    {K11 M11 : Matrix (Fin n₁) (Fin n₁) ℝ} {M01 : Matrix (Fin n₀) (Fin n₁) ℝ} {ε : ℝ} :
    IsUnit (coupledUpperTriPart K00 K11 M00 M01 M11 ε) ↔
      IsUnit (decoupled3DMatrix K00 M00 ε) ∧ IsUnit (decoupled1DMatrix K11 M11 ε) :=
  Matrix.isUnit_fromBlocks_zero₂₁

/-- Nonsingularity of `coupledUpperTriPart` for `K00, K11` `PosDef`, `M00, M11` `PosSemidef`, and
`ε ≥ 0`. -/
theorem isUnit_coupledUpperTriPart_of_posDef {K00 M00 : Matrix (Fin n₀) (Fin n₀) ℝ}
    {K11 M11 : Matrix (Fin n₁) (Fin n₁) ℝ} (M01 : Matrix (Fin n₀) (Fin n₁) ℝ) {ε : ℝ}
    (hK00 : K00.PosDef) (hM00 : M00.PosSemidef) (hK11 : K11.PosDef) (hM11 : M11.PosSemidef)
    (hε : 0 ≤ ε) : IsUnit (coupledUpperTriPart K00 K11 M00 M01 M11 ε) :=
  isUnit_coupledUpperTriPart.mpr
    ⟨isUnit_decoupled3DMatrix hK00 hM00 hε, isUnit_decoupled1DMatrix hK11 hM11 hε⟩

/-- Right-preconditioned coupled algebraic equivalence
`(A_h^μ (U_h^μ)⁻¹) z = F ↔ A_h^μ ((U_h^μ)⁻¹ z) = F`. -/
theorem coupledRightPrecond_mulVec_eq_iff (K00 M00 : Matrix (Fin n₀) (Fin n₀) ℝ)
    (K11 M11 : Matrix (Fin n₁) (Fin n₁) ℝ) (M01 : Matrix (Fin n₀) (Fin n₁) ℝ)
    (M10 : Matrix (Fin n₁) (Fin n₀) ℝ) (ε : ℝ) (F z : Fin n₀ ⊕ Fin n₁ → ℝ) :
    (coupledSystemMatrix K00 K11 M00 M01 M10 M11 ε *
        (coupledUpperTriPart K00 K11 M00 M01 M11 ε)⁻¹) *ᵥ z = F ↔
      coupledSystemMatrix K00 K11 M00 M01 M10 M11 ε *ᵥ
        ((coupledUpperTriPart K00 K11 M00 M01 M11 ε)⁻¹ *ᵥ z) = F :=
  Matrix.rightPrecond_mulVec_eq_iff _ _ F z

/-- Right-preconditioned coupled change of variables `(A_h^μ (U_h^μ)⁻¹) (U_h^μ u) = F ↔ A_h^μ u = F`
when `coupledUpperTriPart` is a unit. -/
theorem coupledRightPrecond_mulVec_mul_eq_iff {K00 M00 : Matrix (Fin n₀) (Fin n₀) ℝ}
    {K11 M11 : Matrix (Fin n₁) (Fin n₁) ℝ} {M01 : Matrix (Fin n₀) (Fin n₁) ℝ}
    (M10 : Matrix (Fin n₁) (Fin n₀) ℝ) {ε : ℝ}
    (hU : IsUnit (coupledUpperTriPart K00 K11 M00 M01 M11 ε)) (F u : Fin n₀ ⊕ Fin n₁ → ℝ) :
    (coupledSystemMatrix K00 K11 M00 M01 M10 M11 ε *
        (coupledUpperTriPart K00 K11 M00 M01 M11 ε)⁻¹) *ᵥ
      (coupledUpperTriPart K00 K11 M00 M01 M11 ε *ᵥ u) = F ↔
      coupledSystemMatrix K00 K11 M00 M01 M10 M11 ε *ᵥ u = F :=
  Matrix.rightPrecond_mulVec_mul_eq_iff hU F u

/-- Exact two-step back-substitution equivalence for `coupledUpperTriPart`. -/
theorem coupledUpperTriPart_mulVec_eq_iff (K00 M00 : Matrix (Fin n₀) (Fin n₀) ℝ)
    (K11 M11 : Matrix (Fin n₁) (Fin n₁) ℝ) (M01 : Matrix (Fin n₀) (Fin n₁) ℝ) (ε : ℝ)
    (zTilde0 z0 : Fin n₀ → ℝ) (zTilde1 z1 : Fin n₁ → ℝ) :
    coupledUpperTriPart K00 K11 M00 M01 M11 ε *ᵥ Sum.elim zTilde0 zTilde1 = Sum.elim z0 z1 ↔
      decoupled1DMatrix K11 M11 ε *ᵥ zTilde1 = z1 ∧
        decoupled3DMatrix K00 M00 ε *ᵥ zTilde0 = z0 - (2 * Real.pi * ε) • (M01 *ᵥ zTilde1) := by
  rw [coupledUpperTriPart, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, zero_add,
    Matrix.smul_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
  refine ⟨fun h ↦ ⟨funext fun k ↦ congrFun h (Sum.inr k),
    eq_sub_of_add_eq (funext fun i ↦ congrFun h (Sum.inl i))⟩, fun ⟨h1, h0⟩ ↦ ?_⟩
  ext (i | k)
  · exact congrFun (eq_sub_iff_add_eq.mp h0) i
  · exact congrFun h1 k

/-- Acceptable right-hand side set `ℬ ⊆ ℝ^{n₀}` of 3D forcing vectors `-2π ε M_{01,h}^μ x`
generated by solutions `x : Fin n₁ → ℝ` of `decoupled1DMatrix (K11 μ) (M11 μ) ε *ᵥ x = f1 μ`. -/
def acceptableRhsSet {P : Type*} (S : Set P) (K11 M11 : P → Matrix (Fin n₁) (Fin n₁) ℝ)
    (M01 : P → Matrix (Fin n₀) (Fin n₁) ℝ) (f1 : P → Fin n₁ → ℝ) (ε : ℝ) : Set (Fin n₀ → ℝ) :=
  {b | ∃ μ ∈ S, ∃ x : Fin n₁ → ℝ,
    decoupled1DMatrix (K11 μ) (M11 μ) ε *ᵥ x = f1 μ ∧ b = -(2 * Real.pi * ε) • (M01 μ *ᵥ x)}
@[simp, grind =] theorem mem_acceptableRhsSet_iff {P : Type*} {S : Set P}
    {K11 M11 : P → Matrix (Fin n₁) (Fin n₁) ℝ} {M01 : P → Matrix (Fin n₀) (Fin n₁) ℝ}
    {f1 : P → Fin n₁ → ℝ} {ε : ℝ} {b : Fin n₀ → ℝ} :
    b ∈ acceptableRhsSet S K11 M11 M01 f1 ε ↔ ∃ μ ∈ S, ∃ x : Fin n₁ → ℝ,
      decoupled1DMatrix (K11 μ) (M11 μ) ε *ᵥ x = f1 μ ∧
        b = -(2 * Real.pi * ε) • (M01 μ *ᵥ x) := by rfl

/-- When the coupled right-hand side has zero top block `z0 = 0`, any solution `zTilde1` of the 1D
step `decoupled1DMatrix (K11 μ) (M11 μ) ε *ᵥ zTilde1 = f1 μ` produces a decoupled 3D forcing vector
in `acceptableRhsSet`. -/
theorem mem_acceptableRhsSet_of_zero_top_block {P : Type*} {S : Set P}
    {K11 M11 : P → Matrix (Fin n₁) (Fin n₁) ℝ} {M01 : P → Matrix (Fin n₀) (Fin n₁) ℝ}
    {f1 : P → Fin n₁ → ℝ} {ε : ℝ} {μ : P} (hμ : μ ∈ S) {z0 : Fin n₀ → ℝ} (hz0 : z0 = 0)
    {zTilde1 : Fin n₁ → ℝ} (hz1 : decoupled1DMatrix (K11 μ) (M11 μ) ε *ᵥ zTilde1 = f1 μ) :
    z0 - (2 * Real.pi * ε) • (M01 μ *ᵥ zTilde1) ∈ acceptableRhsSet S K11 M11 M01 f1 ε :=
  ⟨μ, hμ, zTilde1, hz1, by rw [hz0, zero_sub, neg_smul]⟩

end DiscreteBlockSystem

end Papers.arxiv_2505_08491
