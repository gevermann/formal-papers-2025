module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Oprea, Alex Townsend, Yunan Yang,
   "The Distributional Koopman Operator for Random Dynamical Systems", arXiv:2504.11643,
   https://arxiv.org/abs/2504.11643, DOI: https://doi.org/10.1007/s00498-025-00423-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2504_11643.MatrixDMD
public import Papers.arxiv_2504_11643.RandomMeasureHilbert
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Probability.StrongLaw

/-!
# Hilbert–Schmidt Residual Norm, Population Best Approximation, and DMD Convergence

This module formalizes under standard Lean axioms the finite-dimensional Hilbert–Schmidt residual
norm, the population best-approximation matrix $D_\infty = Y G^{-1}$ of the Distributional Koopman
Operator (DKO), and the large-data almost-sure Frobenius-norm convergence $\lim_{m \to \infty}
\|D_\infty - D_m\|_F = 0$ in Oprea, Townsend, and Yang (`arXiv:2504.11643`).

We define the population Gram matrix $G$, cross-moment matrix $Y$, Frobenius condition number
`matrixFrobeniusCond`, and residual operator $\mathcal{E}_D \colon V_n \to L^2(\mathbf{P})$ on the
span $V_n = \mathrm{span}\{h_1, \dots, h_n\}$, prove that the basis-free Hilbert–Schmidt norm equals
$\sqrt{\mathrm{tr}(G^{-1} E(D))}$, establish the exact Pythagorean excess-trace identity and unique
global optimality of $D_\infty = Y G^{-1}$, and prove almost-sure Frobenius convergence of the DKO
DMD matrix $D_m$ to $D_\infty$ both on general pairwise independent sample spaces and on the
canonical infinite product measure, instantiated end-to-end on the stochastic uniform random walk
RDS on $\mathbb{R}$.

## Main declarations

* `Papers.arxiv_2504_11643.dkoGramMatrix`, `dkoCrossMatrix`, `dkoBestApproxMatrix`,
  `mul_dkoGramMatrix_eq_dkoCrossMatrix_iff`, `matrixFrobeniusCond`,
  `matrixFrobeniusCond_pos_of_isUnit`, `matrixFrobeniusCond_pos_iff_isUnit`.
* `Papers.arxiv_2504_11643.dkoResidual`, `dkoResidualCombo`, `dkoResidualGram`,
  `dkoResidualHSNorm`, `dkoSubspace`, `posDef_dkoGramMatrix_iff_linearIndependent`,
  `isUnit_dkoGramMatrix`, `matrixFrobeniusCond_dkoGramMatrix_pos_iff_linearIndependent`.
* `Papers.arxiv_2504_11643.operatorHSNorm`, `hilbertSchmidtNorm_eq_sqrt_trace_gram_inv_mul`,
  `dkoResidualLinearMap`, `hilbertSchmidtNorm_dkoResidualLinearMap_eq`,
  `dkoResidualGram_eq_add_excess`, `sq_dkoResidualHSNorm_eq_add_trace`,
  `forall_dkoResidualHSNorm_le_iff_eq_dkoBestApproxMatrix`.
* `Papers.arxiv_2504_11643.paperHSFormula_quadratic_homogeneity`,
  `exists_dkoBestApproxMatrix_not_min_paperHSFormula`.
* `Papers.arxiv_2504_11643.tendsto_dkoDMDMatrix_ae`, `tendsto_dkoDMDMatrix_ae_of_openPos`,
  `tendsto_dkoDMDMatrix_infinitePi`, `tendsto_dkoDMDMatrix_infinitePi_of_openPos`, and
  `tendsto_dkoDMDMatrix_uniformRandomWalkRDS`.

## Source correspondence

* Section 4.4 (`\eqref{eq:HilbertSchmidt}`): `dkoGramMatrix`, `dkoResidualGram`,
  `dkoResidualHSNorm`, `operatorHSNorm`, `hilbertSchmidtNorm_eq_sqrt_trace_gram_inv_mul`,
  `dkoResidualLinearMap`, `hilbertSchmidtNorm_dkoResidualLinearMap_eq`.
* Section 5 (`\eqref{eq:Dinf}`): `dkoCrossMatrix`,
  `dkoBestApproxMatrix`, `mul_dkoGramMatrix_eq_dkoCrossMatrix_iff`, `matrixFrobeniusCond`,
  `matrixFrobeniusCond_pos_of_isUnit`, `dkoResidual`, `dkoResidualCombo`,
  `dkoResidualGram_eq_add_excess`, `sq_dkoResidualHSNorm_eq_add_trace`,
  `forall_dkoResidualHSNorm_le_iff_eq_dkoBestApproxMatrix`, `tendsto_dkoDMDMatrix_ae`,
  `tendsto_dkoDMDMatrix_ae_of_openPos`, `tendsto_dkoDMDMatrix_infinitePi`,
  `tendsto_dkoDMDMatrix_infinitePi_of_openPos`, `tendsto_dkoDMDMatrix_uniformRandomWalkRDS`.

## Formalization Notes

* Section 4.4 (`\eqref{eq:HilbertSchmidt}`, line 624) and Section 5 (line 645) of `arXiv:2504.11643`
  write $\|\mathcal{E}\|_{\mathrm{HS}} = \|G^{-1} E\|_F$. Because $E_{ij} =
  \langle \mathcal{E} h_i, \mathcal{E} h_j \rangle_{\mathbf{P}}$ is already quadratic in
  $\mathcal{E}$, the expression $\|G^{-1} E\|_F$ scales quadratically under $\mathcal{E} \mapsto
  c \mathcal{E}$ (`paperHSFormula_quadratic_homogeneity`) and need not be minimized at
  $D_\infty = Y G^{-1}$ (`exists_dkoBestApproxMatrix_not_min_paperHSFormula`). The exact
  basis-independent Hilbert–Schmidt norm is $\sqrt{\mathrm{tr}(G^{-1} E)}$ (`dkoResidualHSNorm`,
  `hilbertSchmidtNorm_dkoResidualLinearMap_eq`), which is uniquely minimized at
  $D_\infty = Y G^{-1}$ (`forall_dkoResidualHSNorm_le_iff_eq_dkoBestApproxMatrix`).
-/

public section

open Filter Matrix MeasureTheory Set Topology BoundedContinuousFunction
open scoped ENNReal NNReal Topology Matrix InnerProductSpace BoundedContinuousFunction
  ComplexOrder Matrix.Norms.Frobenius

namespace Papers.arxiv_2504_11643

/-! ### 1. Population Matrices, Frobenius Condition Number, and Residual Operators -/

section MatrixDefs

variable {T Ω M : Type*} [AddCommMonoid T] [Preorder T] [MeasurableSpace T] [MeasurableSpace Ω]
  [TopologicalSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
  (rds : RandomDynamicalSystem T Ω M) (P : ProbabilityMeasure (ProbabilityMeasure M))
  (Δt : T) {n : ℕ} (h : Fin n → DKOObservable M)

/-- Population Gram matrix $G_{ij} = \langle h_i, h_j \rangle_{\mathbf{P}}$ of `n` observables. -/
noncomputable def dkoGramMatrix : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ dkoInner P (h i) (h j)

/-- Definitional unfolding of `dkoGramMatrix`. -/
theorem dkoGramMatrix_def : dkoGramMatrix P h = Matrix.of fun i j ↦ dkoInner P (h i) (h j) := by
  rfl

/-- Entry formula for `dkoGramMatrix`. -/
@[simp, grind =]
theorem dkoGramMatrix_apply (i j : Fin n) :
    dkoGramMatrix P h i j = dkoInner P (h i) (h j) := by
  rfl

/-- Population cross-moment matrix $Y_{ij}$ pairing $\mathcal{D}_{\Delta t} h_i$ with $h_j$. -/
noncomputable def dkoCrossMatrix : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ∫ π, rds.dkoRaw Δt (h i) π * h j π ∂(P : Measure (ProbabilityMeasure M))

/-- Definitional unfolding of `dkoCrossMatrix`. -/
theorem dkoCrossMatrix_def : dkoCrossMatrix rds P Δt h =
    Matrix.of fun i j ↦ ∫ π, rds.dkoRaw Δt (h i) π * h j π ∂(P : Measure _) := by
  rfl

/-- Entry formula for `dkoCrossMatrix`. -/
@[simp, grind =]
theorem dkoCrossMatrix_apply (i j : Fin n) :
    dkoCrossMatrix rds P Δt h i j =
      ∫ π, rds.dkoRaw Δt (h i) π * h j π ∂(P : Measure (ProbabilityMeasure M)) := by
  rfl

/-- Population best-approximation matrix $D_\infty = Y G^{-1}$. -/
noncomputable def dkoBestApproxMatrix : Matrix (Fin n) (Fin n) ℝ :=
  dkoCrossMatrix rds P Δt h * (dkoGramMatrix P h)⁻¹

/-- Definitional unfolding of `dkoBestApproxMatrix`. -/
theorem dkoBestApproxMatrix_def :
    dkoBestApproxMatrix rds P Δt h = dkoCrossMatrix rds P Δt h * (dkoGramMatrix P h)⁻¹ := by
  rfl

/-- Entry formula for `dkoBestApproxMatrix`. -/
@[simp, grind =]
theorem dkoBestApproxMatrix_apply (i j : Fin n) :
    dkoBestApproxMatrix rds P Δt h i j =
      (dkoCrossMatrix rds P Δt h * (dkoGramMatrix P h)⁻¹) i j := by
  rfl

omit [TopologicalSpace M] [OpensMeasurableSpace M] in
/-- When `dkoGramMatrix P h` is invertible, `dkoBestApproxMatrix` satisfies $D_\infty G = Y$. -/
theorem dkoBestApproxMatrix_mul_gram [TopologicalSpace M] [OpensMeasurableSpace M]
    {h : Fin n → DKOObservable M} (hG : IsUnit (dkoGramMatrix P h)) :
    dkoBestApproxMatrix rds P Δt h * dkoGramMatrix P h = dkoCrossMatrix rds P Δt h := by
  rw [dkoBestApproxMatrix_def, Matrix.mul_assoc,
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hG), Matrix.mul_one]

omit [TopologicalSpace M] [OpensMeasurableSpace M] in
/-- When `dkoGramMatrix P h` is invertible, $D G = Y$ holds if and only if $D = D_\infty$. -/
theorem mul_dkoGramMatrix_eq_dkoCrossMatrix_iff [TopologicalSpace M] [OpensMeasurableSpace M]
    {h : Fin n → DKOObservable M} (hG : IsUnit (dkoGramMatrix P h))
    (D : Matrix (Fin n) (Fin n) ℝ) :
    D * dkoGramMatrix P h = dkoCrossMatrix rds P Δt h ↔ D = dkoBestApproxMatrix rds P Δt h := by
  refine ⟨fun heq ↦ ?_, fun hD ↦ hD ▸ dkoBestApproxMatrix_mul_gram rds P Δt hG⟩
  rw [dkoBestApproxMatrix_def, ← heq, Matrix.mul_assoc,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hG), Matrix.mul_one]

/-- Pointwise basis residual $(\mathcal{E} h_i)(\pi)$ for a candidate matrix `D`. -/
noncomputable def dkoResidual (D : Matrix (Fin n) (Fin n) ℝ) (i : Fin n)
    (π : ProbabilityMeasure M) : ℝ :=
  rds.dkoRaw Δt (h i) π - ∑ k : Fin n, D i k * h k π

/-- Definitional unfolding of `dkoResidual`. -/
theorem dkoResidual_def (D : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    dkoResidual rds Δt h D i = fun π ↦ rds.dkoRaw Δt (h i) π - ∑ k : Fin n, D i k * h k π := by
  rfl

/-- Pointwise evaluation of `dkoResidual`. -/
@[simp, grind =]
theorem dkoResidual_apply (D : Matrix (Fin n) (Fin n) ℝ) (i : Fin n)
    (π : ProbabilityMeasure M) :
    dkoResidual rds Δt h D i π = rds.dkoRaw Δt (h i) π - ∑ k : Fin n, D i k * h k π := by
  rfl

/-- Residual evaluated on a coordinate vector `g : Fin n → ℝ` representing $\sum_i g_i h_i$. -/
noncomputable def dkoResidualCombo (D : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ)
    (π : ProbabilityMeasure M) : ℝ :=
  ∑ i : Fin n, g i * rds.dkoRaw Δt (h i) π - ∑ i : Fin n, g i * ∑ k : Fin n, D i k * h k π

/-- Definitional unfolding of `dkoResidualCombo`. -/
theorem dkoResidualCombo_def (D : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ) :
    dkoResidualCombo rds Δt h D g = fun π ↦
      ∑ i : Fin n, g i * rds.dkoRaw Δt (h i) π -
        ∑ i : Fin n, g i * ∑ k : Fin n, D i k * h k π := by
  rfl

/-- Expansion of `dkoResidualCombo` as a linear combination of basis residuals `dkoResidual`. -/
@[simp, grind =]
theorem dkoResidualCombo_eq_sum (D : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ)
    (π : ProbabilityMeasure M) :
    dkoResidualCombo rds Δt h D g π = ∑ i : Fin n, g i * dkoResidual rds Δt h D i π := by
  simp [dkoResidualCombo_def, mul_sub, Finset.sum_sub_distrib]

/-- Residual Gram matrix $E_{ij}(D)$ pairing $\mathcal{E}_D h_i$ and $\mathcal{E}_D h_j$. -/
noncomputable def dkoResidualGram (D : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    ∫ π, dkoResidual rds Δt h D i π * dkoResidual rds Δt h D j π ∂(P : Measure _)

/-- Definitional unfolding of `dkoResidualGram`. -/
theorem dkoResidualGram_def (D : Matrix (Fin n) (Fin n) ℝ) :
    dkoResidualGram rds P Δt h D = Matrix.of fun i j ↦
      ∫ π, dkoResidual rds Δt h D i π * dkoResidual rds Δt h D j π ∂(P : Measure _) := by
  rfl

/-- Entry formula for `dkoResidualGram`. -/
@[simp, grind =]
theorem dkoResidualGram_apply (D : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    dkoResidualGram rds P Δt h D i j =
      ∫ π, dkoResidual rds Δt h D i π * dkoResidual rds Δt h D j π ∂(P : Measure _) := by
  rfl

/-- Exact Hilbert–Schmidt norm $\sqrt{\mathrm{tr}(G^{-1} E(D))}$ of the DKO residual operator. -/
noncomputable def dkoResidualHSNorm (D : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  √((dkoGramMatrix P h)⁻¹ * dkoResidualGram rds P Δt h D).trace

/-- Definitional unfolding of `dkoResidualHSNorm`. -/
theorem dkoResidualHSNorm_def (D : Matrix (Fin n) (Fin n) ℝ) :
    dkoResidualHSNorm rds P Δt h D =
      √((dkoGramMatrix P h)⁻¹ * dkoResidualGram rds P Δt h D).trace := by
  rfl

/-- Nonnegativity of `dkoResidualHSNorm`. -/
theorem dkoResidualHSNorm_nonneg (D : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ dkoResidualHSNorm rds P Δt h D :=
  Real.sqrt_nonneg _

/-- Finite-dimensional subspace $\mathrm{span}\{h_1, \dots, h_n\}$ of `DKOHilbertObs P`. -/
noncomputable abbrev dkoSubspace : Submodule ℝ (DKOHilbertObs P) :=
  Submodule.span ℝ (Set.range fun i : Fin n ↦ DKOHilbertObs.ofObs (P := P) (h i))

end MatrixDefs

section FrobeniusConditionNumber

/-- Frobenius condition number `‖G‖ * ‖G⁻¹‖` of an `n × n` real matrix `G`. -/
noncomputable def matrixFrobeniusCond {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ‖G‖ * ‖G⁻¹‖

/-- Definitional unfolding of `matrixFrobeniusCond`. -/
theorem matrixFrobeniusCond_def {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) :
    matrixFrobeniusCond G = ‖G‖ * ‖G⁻¹‖ := by
  rfl

/-- Nonnegativity of `matrixFrobeniusCond G`. -/
theorem matrixFrobeniusCond_nonneg {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ matrixFrobeniusCond G :=
  mul_nonneg (norm_nonneg G) (norm_nonneg G⁻¹)

/-- When `0 < n` and `G` is invertible, `matrixFrobeniusCond G` is strictly positive. -/
theorem matrixFrobeniusCond_pos_of_isUnit {n : ℕ} (hn : 0 < n)
    {G : Matrix (Fin n) (Fin n) ℝ} (hG : IsUnit G) :
    0 < matrixFrobeniusCond G := by
  have hmul : G * G⁻¹ = 1 := mul_nonsing_inv G ((isUnit_iff_isUnit_det G).mp hG)
  have hone : (1 : Matrix (Fin n) (Fin n) ℝ) ≠ 0 := fun h0 ↦ by
    have := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M ⟨0, hn⟩ ⟨0, hn⟩) h0
    simp at this
  have hG_ne : G ≠ 0 := fun h0 ↦ hone (by rw [← hmul, h0, Matrix.zero_mul])
  have hGinv_ne : G⁻¹ ≠ 0 := fun h0 ↦ hone (by rw [← hmul, h0, Matrix.mul_zero])
  exact mul_pos (norm_pos_iff.mpr hG_ne) (norm_pos_iff.mpr hGinv_ne)

/-- For `0 < n`, `0 < matrixFrobeniusCond G` holds if and only if `G` is invertible. -/
theorem matrixFrobeniusCond_pos_iff_isUnit {n : ℕ} (hn : 0 < n)
    (G : Matrix (Fin n) (Fin n) ℝ) :
    0 < matrixFrobeniusCond G ↔ IsUnit G := by
  refine ⟨fun hpos ↦ ?_, matrixFrobeniusCond_pos_of_isUnit hn⟩
  rw [isUnit_iff_isUnit_det]
  by_contra hdet
  rw [matrixFrobeniusCond_def, nonsing_inv_apply_not_isUnit G hdet, norm_zero, mul_zero] at hpos
  exact lt_irrefl 0 hpos

end FrobeniusConditionNumber

/-! ### 2. Gram Positivity, Basis-Free Hilbert–Schmidt Bridge, and Global Optimality -/

section PolishOptimality

variable {T Ω M : Type*} [AddCommMonoid T] [Preorder T] [MeasurableSpace T] [MeasurableSpace Ω]
  [TopologicalSpace M] [PolishSpace M] [MeasurableSpace M] [BorelSpace M]

private theorem isBoundedMeasurable_mul_real {X : Type*} [MeasurableSpace X] {f g : X → ℝ}
    (hf : IsBoundedMeasurable f) (hg : IsBoundedMeasurable g) :
    IsBoundedMeasurable (fun x ↦ f x * g x) := by
  obtain ⟨C₁, hC₁₀, hC₁⟩ := hf.exists_nonneg_bound
  obtain ⟨C₂, _, hC₂⟩ := hg.exists_nonneg_bound
  exact (isBoundedMeasurable_iff _).mpr ⟨hf.measurable.mul hg.measurable,
    ⟨C₁ * C₂, fun x ↦ (norm_mul _ _).trans_le
      (mul_le_mul (hC₁ x) (hC₂ x) (norm_nonneg _) hC₁₀)⟩⟩

private theorem dkoGramMatrix_eq_gram_toLp (P : ProbabilityMeasure (ProbabilityMeasure M)) {n : ℕ}
    (h : Fin n → DKOObservable M) :
    dkoGramMatrix P h = Matrix.gram ℝ (fun i ↦
      BoundedContinuousFunction.toLp 2 (P : Measure (ProbabilityMeasure M)) ℝ (h i)) := by
  ext i j
  simpa [dkoGramMatrix_apply, Matrix.gram_apply, dkoInner_def, mul_comm] using
    (BoundedContinuousFunction.inner_toLp (P : Measure (ProbabilityMeasure M)) (h i) (h j)).symm

/-- Positive semidefiniteness of `dkoGramMatrix P h`. -/
theorem posSemidef_dkoGramMatrix (P : ProbabilityMeasure (ProbabilityMeasure M)) {n : ℕ}
    (h : Fin n → DKOObservable M) : (dkoGramMatrix P h).PosSemidef := by
  rw [dkoGramMatrix_eq_gram_toLp]
  exact Matrix.posSemidef_gram ℝ _

/-- Symmetry of `dkoGramMatrix P h`. -/
theorem isSymm_dkoGramMatrix (P : ProbabilityMeasure (ProbabilityMeasure M)) {n : ℕ}
    (h : Fin n → DKOObservable M) : (dkoGramMatrix P h).IsSymm := by
  have hH := (posSemidef_dkoGramMatrix P h).isHermitian
  rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at hH

/-- Invertibility of `dkoGramMatrix P h` implies linear independence of `h` over `ℝ`. -/
theorem linearIndependent_of_isUnit_dkoGramMatrix
    {P : ProbabilityMeasure (ProbabilityMeasure M)} {n : ℕ} {h : Fin n → DKOObservable M}
    (hG : IsUnit (dkoGramMatrix P h)) : LinearIndependent ℝ h := by
  have hpd := (posSemidef_dkoGramMatrix P h).posDef_iff_isUnit.mpr hG
  rw [dkoGramMatrix_eq_gram_toLp] at hpd
  exact LinearIndependent.of_comp
    (BoundedContinuousFunction.toLp 2 (P : Measure (ProbabilityMeasure M)) ℝ).toLinearMap
    (Matrix.linearIndependent_of_posDef_gram hpd)

/-- Under open-positivity of `P`, `dkoGramMatrix P h` is positive definite if and only if `h` is
linearly independent over `ℝ`. -/
theorem posDef_dkoGramMatrix_iff_linearIndependent (P : ProbabilityMeasure (ProbabilityMeasure M))
    [(P : Measure (ProbabilityMeasure M)).IsOpenPosMeasure] {n : ℕ}
    (h : Fin n → DKOObservable M) :
    (dkoGramMatrix P h).PosDef ↔ LinearIndependent ℝ h := by
  have heq : dkoGramMatrix P h = Matrix.gram ℝ (fun i ↦ DKOHilbertObs.ofObs (P := P) (h i)) := by
    ext i j
    rfl
  rw [heq]
  exact Matrix.posDef_gram_iff_linearIndependent.trans
    ((DKOHilbertObs.ofObsLinearEquiv P).toLinearMap.linearIndependent_iff
      (DKOHilbertObs.ofObsLinearEquiv P).ker)

/-- Under open-positivity of `P`, linearly independent DKO observables have a positive-definite
population Gram matrix. -/
theorem posDef_dkoGramMatrix (P : ProbabilityMeasure (ProbabilityMeasure M))
    [(P : Measure (ProbabilityMeasure M)).IsOpenPosMeasure] {n : ℕ}
    {h : Fin n → DKOObservable M} (hli : LinearIndependent ℝ h) :
    (dkoGramMatrix P h).PosDef :=
  (posDef_dkoGramMatrix_iff_linearIndependent P h).mpr hli

/-- Under open-positivity of `P`, linearly independent DKO observables have an invertible
population Gram matrix. -/
theorem isUnit_dkoGramMatrix (P : ProbabilityMeasure (ProbabilityMeasure M))
    [(P : Measure (ProbabilityMeasure M)).IsOpenPosMeasure] {n : ℕ}
    {h : Fin n → DKOObservable M} (hli : LinearIndependent ℝ h) :
    IsUnit (dkoGramMatrix P h) :=
  (posDef_dkoGramMatrix P hli).isUnit

/-- Under open-positivity of `P` and `0 < n`, `0 < matrixFrobeniusCond (dkoGramMatrix P h)` holds
if and only if `LinearIndependent ℝ h`. -/
theorem matrixFrobeniusCond_dkoGramMatrix_pos_iff_linearIndependent
    (P : ProbabilityMeasure (ProbabilityMeasure M))
    [(P : Measure (ProbabilityMeasure M)).IsOpenPosMeasure] {n : ℕ} (hn : 0 < n)
    (h : Fin n → DKOObservable M) :
    0 < matrixFrobeniusCond (dkoGramMatrix P h) ↔ LinearIndependent ℝ h :=
  (matrixFrobeniusCond_pos_iff_isUnit hn (dkoGramMatrix P h)).trans
    ⟨linearIndependent_of_isUnit_dkoGramMatrix, isUnit_dkoGramMatrix P⟩

private theorem isBoundedMeasurable_dkoRaw (rds : RandomDynamicalSystem T Ω M) (Δt : T)
    (f : DKOObservable M) : IsBoundedMeasurable (rds.dkoRaw Δt f) := by
  rw [rds.dkoRaw_def]
  exact (isBoundedMeasurable_bcf f).comp_measurable (rds.measurable_transferOp Δt)

private theorem isBoundedMeasurable_sum_obs {n : ℕ} (h : Fin n → DKOObservable M)
    (c : Fin n → ℝ) :
    IsBoundedMeasurable (fun π : ProbabilityMeasure M ↦ ∑ k : Fin n, c k * h k π) :=
  (isBoundedMeasurable_iff _).mpr
    ⟨Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_const.mul (isBoundedMeasurable_bcf (h k)).measurable,
    ⟨∑ k : Fin n, |c k| * ‖h k‖, fun π ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left ((h k).norm_coe_le_norm π) (abs_nonneg _))⟩⟩

private theorem isBoundedMeasurable_dkoResidual (rds : RandomDynamicalSystem T Ω M) (Δt : T)
    {n : ℕ} (h : Fin n → DKOObservable M) (D : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    IsBoundedMeasurable (dkoResidual rds Δt h D i) := by
  obtain ⟨m₁, ⟨C₁, hC₁⟩⟩ :=
    (isBoundedMeasurable_iff _).mp (isBoundedMeasurable_dkoRaw rds Δt (h i))
  obtain ⟨m₂, ⟨C₂, hC₂⟩⟩ := (isBoundedMeasurable_iff _).mp (isBoundedMeasurable_sum_obs h (D i))
  exact (isBoundedMeasurable_iff _).mpr
    ⟨m₁.sub m₂, ⟨C₁ + C₂, fun π ↦ (norm_sub_le _ _).trans (add_le_add (hC₁ π) (hC₂ π))⟩⟩

omit [TopologicalSpace M] [PolishSpace M] [BorelSpace M] in
private theorem memLpTwoOfBM {f : ProbabilityMeasure M → ℝ}
    (hf : IsBoundedMeasurable f) (P : ProbabilityMeasure (ProbabilityMeasure M)) :
    MemLp f 2 (P : Measure (ProbabilityMeasure M)) :=
  (hf.memLp_top (P : Measure (ProbabilityMeasure M))).mono_exponent (by simp : (2 : ℝ≥0∞) ≤ ⊤)

private noncomputable def dkoResidualToLp (rds : RandomDynamicalSystem T Ω M)
    (P : ProbabilityMeasure (ProbabilityMeasure M)) (Δt : T) {n : ℕ}
    (h : Fin n → DKOObservable M) (D : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    Lp ℝ 2 (P : Measure (ProbabilityMeasure M)) :=
  (memLpTwoOfBM (isBoundedMeasurable_dkoResidual rds Δt h D i) P).toLp _

private theorem dkoResidualGram_eq_gram_toLp (rds : RandomDynamicalSystem T Ω M)
    (P : ProbabilityMeasure (ProbabilityMeasure M)) (Δt : T) {n : ℕ}
    (h : Fin n → DKOObservable M) (D : Matrix (Fin n) (Fin n) ℝ) :
    dkoResidualGram rds P Δt h D = Matrix.gram ℝ (dkoResidualToLp rds P Δt h D) := by
  ext i j
  rw [dkoResidualGram_apply, Matrix.gram_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLpTwoOfBM (isBoundedMeasurable_dkoResidual rds Δt h D i) P).coeFn_toLp,
    (memLpTwoOfBM (isBoundedMeasurable_dkoResidual rds Δt h D j) P).coeFn_toLp] with π hπi hπj
  change _ = RCLike.re (dkoResidualToLp rds P Δt h D j π * star (dkoResidualToLp rds P Δt h D i π))
  rw [dkoResidualToLp, dkoResidualToLp, hπi, hπj]
  simp [mul_comm]

/-- Positive semidefiniteness of the residual Gram matrix `dkoResidualGram rds P Δt h D`. -/
theorem posSemidef_dkoResidualGram (rds : RandomDynamicalSystem T Ω M)
    (P : ProbabilityMeasure (ProbabilityMeasure M)) (Δt : T) {n : ℕ}
    (h : Fin n → DKOObservable M) (D : Matrix (Fin n) (Fin n) ℝ) :
    (dkoResidualGram rds P Δt h D).PosSemidef := by
  rw [dkoResidualGram_eq_gram_toLp]
  exact Matrix.posSemidef_gram ℝ _

/-- Basis-free Hilbert–Schmidt norm of `𝓔 : V →ₗ[ℝ] F` on finite-dimensional `V`. -/
noncomputable def operatorHSNorm {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (𝓔 : V →ₗ[ℝ] F) : ℝ :=
  have := FiniteDimensional.completeSpace ℝ V
  (LinearMap.toContinuousLinearMap 𝓔).hilbertSchmidtNorm

/-- Definitional unfolding of `operatorHSNorm`. -/
theorem operatorHSNorm_def {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (𝓔 : V →ₗ[ℝ] F) :
    operatorHSNorm 𝓔 =
      (have := FiniteDimensional.completeSpace ℝ V
       (LinearMap.toContinuousLinearMap 𝓔).hilbertSchmidtNorm) := by
  rfl

/-- For linearly independent `v : Fin n → V` and orthonormal basis `b` of `V`, `operatorHSNorm 𝓔`
equals both `√(∑ k, ‖𝓔 (b k)‖ ^ 2)` and `√(((gram ℝ v)⁻¹ * gram ℝ (𝓔 ∘ v)).trace)`. -/
theorem hilbertSchmidtNorm_eq_sqrt_trace_gram_inv_mul {V F : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {n : ℕ}
    {v : Fin n → V} (hv_li : LinearIndependent ℝ v) (b : OrthonormalBasis (Fin n) ℝ V)
    (𝓔 : V →ₗ[ℝ] F) :
    operatorHSNorm 𝓔 = √(∑ k : Fin n, ‖𝓔 (b k)‖ ^ 2) ∧
      operatorHSNorm 𝓔 = √((Matrix.gram ℝ v)⁻¹ * Matrix.gram ℝ (𝓔 ∘ v)).trace := by
  have := FiniteDimensional.completeSpace ℝ V
  have h1 : operatorHSNorm 𝓔 = √(∑ k : Fin n, ‖𝓔 (b k)‖ ^ 2) := by
    rw [operatorHSNorm, ContinuousLinearMap.hilbertSchmidtNorm_eq_sqrt _ b.toHilbertBasis,
      ContinuousLinearMap.hilbertSchmidtEnergy_def, tsum_fintype]
    congr 1
    simp only [b.coe_toHilbertBasis, LinearMap.coe_toContinuousLinearMap', ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _),
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine ⟨h1, h1.trans ?_⟩
  congr 1
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun k j ↦ b.repr (v j) k
  have hG : Matrix.gram ℝ v = Aᵀ * A := by
    simpa [A, conjTranspose_eq_transpose_of_trivial] using Matrix.gram_eq_conjTranspose_mul b v
  have hdetG : IsUnit (Aᵀ * A).det := (isUnit_iff_isUnit_det _).mp
    (hG ▸ (Matrix.posDef_gram_of_linearIndependent hv_li).isUnit)
  have hdetA : IsUnit A.det := by
    rw [det_mul, det_transpose] at hdetG
    exact isUnit_of_mul_isUnit_left hdetG
  have hAAinv : A * A⁻¹ = 1 := mul_nonsing_inv A hdetA
  have hAinvA : A⁻¹ * A = 1 := nonsing_inv_mul A hdetA
  have hGinv : (Matrix.gram ℝ v)⁻¹ = A⁻¹ * (A⁻¹)ᵀ := by
    rw [hG]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, hAAinv, Matrix.one_mul, ← transpose_mul, hAinvA,
      transpose_one]
  have hv_expand (j : Fin n) : v j = ∑ k : Fin n, A k j • b k := (b.sum_repr (v j)).symm
  have hb_expand (k : Fin n) : b k = ∑ j : Fin n, A⁻¹ j k • v j := by
    calc
      b k = ∑ l : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) l k • b l := by simp [Matrix.one_apply]
      _ = ∑ l : Fin n, (∑ j : Fin n, A l j * A⁻¹ j k) • b l := by rw [← hAAinv]; rfl
      _ = ∑ j : Fin n, A⁻¹ j k • ∑ l : Fin n, A l j • b l := by
        simp_rw [Finset.sum_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by rw [mul_comm, mul_smul]
      _ = ∑ j : Fin n, A⁻¹ j k • v j := by simp_rw [← hv_expand]
  calc
    ∑ k : Fin n, ‖𝓔 (b k)‖ ^ 2
      = ∑ k : Fin n, ⟪𝓔 (b k), 𝓔 (b k)⟫_ℝ := by simp_rw [real_inner_self_eq_norm_sq]
    _ = ∑ k : Fin n, ∑ j : Fin n, ∑ i : Fin n,
          A⁻¹ i k * (Matrix.gram ℝ (𝓔 ∘ v) i j * A⁻¹ j k) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hb_expand k, map_sum]
        simp_rw [map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, Matrix.gram_apply, Function.comp_apply]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ((A⁻¹)ᵀ * Matrix.gram ℝ (𝓔 ∘ v) * A⁻¹).trace := by
        simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
    _ = ((Matrix.gram ℝ v)⁻¹ * Matrix.gram ℝ (𝓔 ∘ v)).trace := by
        rw [Matrix.trace_mul_comm ((A⁻¹)ᵀ * Matrix.gram ℝ (𝓔 ∘ v)) A⁻¹, ← Matrix.mul_assoc, hGinv]

omit [PolishSpace M] in
private theorem linearIndependent_ofObs {P : ProbabilityMeasure (ProbabilityMeasure M)} {n : ℕ}
    {h : Fin n → DKOObservable M} (hli : LinearIndependent ℝ h) :
    LinearIndependent ℝ (fun i : Fin n ↦ DKOHilbertObs.ofObs (P := P) (h i)) :=
  ((DKOHilbertObs.ofObsLinearEquiv P).toLinearMap.linearIndependent_iff
    (DKOHilbertObs.ofObsLinearEquiv P).ker).mpr hli

omit [PolishSpace M] in
/-- Finite-dimensionality of `dkoSubspace P h` spanned by `n` DKO observables. -/
instance instFiniteDimensionalDKOSubspace (P : ProbabilityMeasure (ProbabilityMeasure M)) {n : ℕ}
    (h : Fin n → DKOObservable M) : FiniteDimensional ℝ (dkoSubspace P h) :=
  Module.Finite.span_of_finite ℝ (Set.finite_range _)

/-- Residual operator $\mathcal{E}_D \colon V_n \to L^2(\mathbf{P})$ on `dkoSubspace P h`. -/
noncomputable def dkoResidualLinearMap (rds : RandomDynamicalSystem T Ω M)
    (P : ProbabilityMeasure (ProbabilityMeasure M)) (Δt : T) {n : ℕ}
    {h : Fin n → DKOObservable M} (hli : LinearIndependent ℝ h)
    (D : Matrix (Fin n) (Fin n) ℝ) :
    dkoSubspace P h →ₗ[ℝ] Lp ℝ 2 (P : Measure (ProbabilityMeasure M)) :=
  (Module.Basis.span (linearIndependent_ofObs (P := P) hli)).constr ℝ
    (dkoResidualToLp rds P Δt h D)

/-- Bridge theorem: when `P` is open-positive and `h` is linearly independent, `dkoResidualHSNorm`
equals `operatorHSNorm` of `dkoResidualLinearMap`. -/
theorem hilbertSchmidtNorm_dkoResidualLinearMap_eq (rds : RandomDynamicalSystem T Ω M)
    (P : ProbabilityMeasure (ProbabilityMeasure M))
    [(P : Measure (ProbabilityMeasure M)).IsOpenPosMeasure] (Δt : T) {n : ℕ}
    {h : Fin n → DKOObservable M} (hli : LinearIndependent ℝ h)
    (D : Matrix (Fin n) (Fin n) ℝ) :
    operatorHSNorm (dkoResidualLinearMap rds P Δt hli D) = dkoResidualHSNorm rds P Δt h D := by
  let B := Module.Basis.span (linearIndependent_ofObs (P := P) hli)
  have hfin : Module.finrank ℝ (dkoSubspace P h) = n := by
    simpa using Module.finrank_eq_card_basis B
  let b : OrthonormalBasis (Fin n) ℝ (dkoSubspace P h) :=
    (stdOrthonormalBasis ℝ (dkoSubspace P h)).reindex (Fintype.equivOfCardEq (by simp [hfin]))
  have hG_eq : Matrix.gram ℝ B = dkoGramMatrix P h := by
    ext i j
    simp [B]
  have hE_eq : Matrix.gram ℝ (⇑(dkoResidualLinearMap rds P Δt hli D) ∘ B) =
      dkoResidualGram rds P Δt h D := by
    rw [dkoResidualGram_eq_gram_toLp]
    ext i j
    change ⟪(B.constr ℝ (dkoResidualToLp rds P Δt h D)) (B i),
        (B.constr ℝ (dkoResidualToLp rds P Δt h D)) (B j)⟫_ℝ =
      ⟪dkoResidualToLp rds P Δt h D i, dkoResidualToLp rds P Δt h D j⟫_ℝ
    rw [Module.Basis.constr_basis, Module.Basis.constr_basis]
  rw [(hilbertSchmidtNorm_eq_sqrt_trace_gram_inv_mul B.linearIndependent b
    (dkoResidualLinearMap rds P Δt hli D)).2, hG_eq, hE_eq, dkoResidualHSNorm_def]

private theorem trace_mul_nonneg_and_eq_zero_iff_of_posDef_posSemidef {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace ∧ ((A * B).trace = 0 ↔ B = 0) := by
  let U := hA.1.eigenvectorUnitary
  let UM : Matrix (Fin n) (Fin n) ℝ := U
  let d := hA.1.eigenvalues
  obtain ⟨_, hU_right⟩ := Unitary.mem_iff.mp U.2
  have hspec : A = UM * diagonal d * star UM := by
    simpa [UM, U, d, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id] using
      hA.1.spectral_theorem
  let C : Matrix (Fin n) (Fin n) ℝ := star UM * B * UM
  have hC_psd : C.PosSemidef := by
    simpa [C, star_eq_conjTranspose] using hB.conjTranspose_mul_mul_same UM
  have htr : (A * B).trace = ∑ i : Fin n, d i * C i i := by
    calc
      (A * B).trace = ((UM * diagonal d) * (star UM * B)).trace := by
        rw [hspec]
        simp only [Matrix.mul_assoc]
      _ = (C * diagonal d).trace := by
        rw [Matrix.trace_mul_comm (UM * diagonal d) (star UM * B)]
        simp only [C, Matrix.mul_assoc]
      _ = ∑ i : Fin n, d i * C i i := by simp [Matrix.trace, Matrix.diag, mul_comm]
  have hd_pos (i : Fin n) : 0 < d i := hA.eigenvalues_pos i
  have hterm_nn (i : Fin n) : 0 ≤ d i * C i i := mul_nonneg (hd_pos i).le hC_psd.diag_nonneg
  refine ⟨htr ▸ Finset.sum_nonneg fun i _ ↦ hterm_nn i, ?_⟩
  rw [htr, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hterm_nn i]
  refine ⟨fun h0 ↦ ?_, fun hB0 _ _ ↦ by simp [C, hB0]⟩
  have hC0 : C = 0 := hC_psd.trace_eq_zero_iff.mp <| Finset.sum_eq_zero fun i _ ↦
    (mul_eq_zero.mp (h0 i (Finset.mem_univ i))).resolve_left (hd_pos i).ne'
  calc
    B = (UM * star UM) * B * (UM * star UM) := by rw [hU_right]; simp
    _ = UM * C * star UM := by simp only [C, Matrix.mul_assoc]
    _ = 0 := by rw [hC0, Matrix.mul_zero, Matrix.zero_mul]

omit [TopologicalSpace M] [PolishSpace M] [BorelSpace M] in
private theorem lp_coeFn_finset_sum {ι : Type*} (P : ProbabilityMeasure (ProbabilityMeasure M))
    (s : Finset ι) (f : ι → Lp ℝ 2 (P : Measure (ProbabilityMeasure M))) :
    ∀ᵐ π ∂(P : Measure (ProbabilityMeasure M)), (∑ k ∈ s, f k) π = ∑ k ∈ s, f k π := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 (P : Measure (ProbabilityMeasure M))] with π h0
    rw [Finset.sum_empty, Finset.sum_empty]
    exact h0
  | insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (f a) (∑ k ∈ s, f k), ih] with π hadd hs
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, Pi.add_apply, hs]

private theorem dkoResidualGram_quadratic_expansion (rds : RandomDynamicalSystem T Ω M)
    (P : ProbabilityMeasure (ProbabilityMeasure M)) (Δt : T) {n : ℕ}
    (h : Fin n → DKOObservable M) (D : Matrix (Fin n) (Fin n) ℝ) :
    dkoResidualGram rds P Δt h D =
      (Matrix.of fun i j ↦
        ∫ π, rds.dkoRaw Δt (h i) π * rds.dkoRaw Δt (h j) π ∂(P : Measure _)) -
        dkoCrossMatrix rds P Δt h * Dᵀ - D * (dkoCrossMatrix rds P Δt h)ᵀ +
        D * dkoGramMatrix P h * Dᵀ := by
  let u (i : Fin n) := (memLpTwoOfBM (isBoundedMeasurable_dkoRaw rds Δt (h i)) P).toLp _
  let v (k : Fin n) := BoundedContinuousFunction.toLp 2 (P : Measure _) ℝ (h k)
  have hr_eq (i : Fin n) : dkoResidualToLp rds P Δt h D i = u i - ∑ k : Fin n, D i k • v k := by
    rw [dkoResidualToLp, Lp.ext_iff]
    have hv_ae : ∀ᵐ π ∂(P : Measure _), ∀ k : Fin n, (D i k • v k) π = D i k * h k π :=
      ae_all_iff.mpr fun k ↦ by
        filter_upwards [Lp.coeFn_smul (D i k) (v k), (h k).coeFn_toLp 2 (P : Measure _) ℝ]
          with π hsm hvk
        rw [hsm, Pi.smul_apply, hvk, smul_eq_mul]
    filter_upwards [(memLpTwoOfBM (isBoundedMeasurable_dkoResidual rds Δt h D i) P).coeFn_toLp,
      (memLpTwoOfBM (isBoundedMeasurable_dkoRaw rds Δt (h i)) P).coeFn_toLp,
      Lp.coeFn_sub (u i) (∑ k : Fin n, D i k • v k),
      lp_coeFn_finset_sum P Finset.univ (fun k ↦ D i k • v k), hv_ae] with π hr hu hsub hs hv
    rw [hr, hsub, Pi.sub_apply, hu, hs, dkoResidual_apply]
    exact sub_eq_sub_iff_sub_eq_sub.mp
      (by rw [sub_self, Finset.sum_congr rfl fun k _ ↦ hv k, sub_self])
  have huu (i j : Fin n) : ⟪u i, u j⟫_ℝ =
      ∫ π, rds.dkoRaw Δt (h i) π * rds.dkoRaw Δt (h j) π ∂(P : Measure _) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLpTwoOfBM (isBoundedMeasurable_dkoRaw rds Δt (h i)) P).coeFn_toLp,
      (memLpTwoOfBM (isBoundedMeasurable_dkoRaw rds Δt (h j)) P).coeFn_toLp] with π hi hj
    change RCLike.re (u j π * star (u i π)) = _
    rw [hi, hj]
    simp [mul_comm]
  have huv (i k : Fin n) : ⟪u i, v k⟫_ℝ = dkoCrossMatrix rds P Δt h i k := by
    rw [L2.inner_def, dkoCrossMatrix_apply]
    refine integral_congr_ae ?_
    filter_upwards [(memLpTwoOfBM (isBoundedMeasurable_dkoRaw rds Δt (h i)) P).coeFn_toLp,
      (h k).coeFn_toLp 2 (P : Measure _) ℝ] with π hi hk
    change RCLike.re (v k π * star (u i π)) = _
    rw [hi, hk]
    simp [mul_comm]
  have hvu (k i : Fin n) : ⟪v k, u i⟫_ℝ = dkoCrossMatrix rds P Δt h i k :=
    (real_inner_comm _ _).trans (huv i k)
  have hvv (k l : Fin n) : ⟪v k, v l⟫_ℝ = dkoGramMatrix P h k l := by
    simpa [v, dkoGramMatrix_apply, dkoInner_def, mul_comm] using
      BoundedContinuousFunction.inner_toLp (P : Measure _) (h k) (h l)
  ext i j
  rw [dkoResidualGram_eq_gram_toLp, Matrix.gram_apply, hr_eq i, hr_eq j,
    inner_sub_left, inner_sub_right, inner_sub_right, huu]
  simp only [inner_sum, sum_inner, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    huv, hvu, hvv, Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply, Matrix.mul_apply,
    transpose_apply, Finset.sum_mul]
  rw [show (∑ l : Fin n, D j l * dkoCrossMatrix rds P Δt h i l) =
      ∑ l : Fin n, dkoCrossMatrix rds P Δt h i l * D j l from
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _,
    show (∑ l : Fin n, D j l * ∑ k : Fin n, D i k * dkoGramMatrix P h k l) =
      ∑ l : Fin n, ∑ k : Fin n, D i k * dkoGramMatrix P h k l * D j l from
        Finset.sum_congr rfl fun _ _ ↦ by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  ring

/-- Exact matrix decomposition $E(D) = E(D_\infty) + (D - D_\infty) G (D - D_\infty)^\top$. -/
theorem dkoResidualGram_eq_add_excess (rds : RandomDynamicalSystem T Ω M)
    (P : ProbabilityMeasure (ProbabilityMeasure M)) (Δt : T) {n : ℕ}
    {h : Fin n → DKOObservable M} (hG : IsUnit (dkoGramMatrix P h))
    (D : Matrix (Fin n) (Fin n) ℝ) :
    dkoResidualGram rds P Δt h D =
      dkoResidualGram rds P Δt h (dkoBestApproxMatrix rds P Δt h) +
        (D - dkoBestApproxMatrix rds P Δt h) * dkoGramMatrix P h *
          (D - dkoBestApproxMatrix rds P Δt h)ᵀ := by
  let G := dkoGramMatrix P h
  let Y := dkoCrossMatrix rds P Δt h
  let Dinf := dkoBestApproxMatrix rds P Δt h
  have hY : Y = Dinf * G := (dkoBestApproxMatrix_mul_gram rds P Δt hG).symm
  have hGT : Gᵀ = G := isSymm_dkoGramMatrix P h
  rw [dkoResidualGram_quadratic_expansion rds P Δt h D,
    dkoResidualGram_quadratic_expansion rds P Δt h Dinf]
  change _ - Y * Dᵀ - D * Yᵀ + D * G * Dᵀ =
    (_ - Y * Dinfᵀ - Dinf * Yᵀ + Dinf * G * Dinfᵀ) + (D - Dinf) * G * (D - Dinf)ᵀ
  rw [hY]
  simp only [transpose_mul, hGT, transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  abel

/-- When `dkoGramMatrix P h` is invertible, `dkoResidualHSNorm ^ 2` equals
`((dkoGramMatrix P h)⁻¹ * dkoResidualGram rds P Δt h D).trace`. -/
theorem sq_dkoResidualHSNorm (rds : RandomDynamicalSystem T Ω M)
    (P : ProbabilityMeasure (ProbabilityMeasure M)) (Δt : T) {n : ℕ}
    {h : Fin n → DKOObservable M} (hG : IsUnit (dkoGramMatrix P h))
    (D : Matrix (Fin n) (Fin n) ℝ) :
    dkoResidualHSNorm rds P Δt h D ^ 2 =
      ((dkoGramMatrix P h)⁻¹ * dkoResidualGram rds P Δt h D).trace := by
  have hG_pd := (posSemidef_dkoGramMatrix P h).posDef_iff_isUnit.mpr hG
  exact Real.sq_sqrt (trace_mul_nonneg_and_eq_zero_iff_of_posDef_posSemidef
    hG_pd.inv (posSemidef_dkoResidualGram rds P Δt h D)).1

/-- Nonnegativity and definiteness of the excess trace
`tr(G⁻¹ * ((D - D_∞) * G * (D - D_∞)ᵀ))`. -/
theorem trace_gram_inv_excess_nonneg_and_eq_zero_iff (rds : RandomDynamicalSystem T Ω M)
    (P : ProbabilityMeasure (ProbabilityMeasure M)) (Δt : T) {n : ℕ}
    {h : Fin n → DKOObservable M} (hG : IsUnit (dkoGramMatrix P h))
    (D : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ ((dkoGramMatrix P h)⁻¹ *
          ((D - dkoBestApproxMatrix rds P Δt h) * dkoGramMatrix P h *
            (D - dkoBestApproxMatrix rds P Δt h)ᵀ)).trace ∧
      (((dkoGramMatrix P h)⁻¹ *
          ((D - dkoBestApproxMatrix rds P Δt h) * dkoGramMatrix P h *
            (D - dkoBestApproxMatrix rds P Δt h)ᵀ)).trace = 0 ↔
        D = dkoBestApproxMatrix rds P Δt h) := by
  let G := dkoGramMatrix P h
  let Δ := D - dkoBestApproxMatrix rds P Δt h
  have hG_pd : G.PosDef := (posSemidef_dkoGramMatrix P h).posDef_iff_isUnit.mpr hG
  have hEx_psd : (Δ * G * Δᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      hG_pd.posSemidef.mul_mul_conjTranspose_same Δ
  obtain ⟨hnonneg, hzero_iff⟩ :=
    trace_mul_nonneg_and_eq_zero_iff_of_posDef_posSemidef hG_pd.inv hEx_psd
  refine ⟨hnonneg, hzero_iff.trans ⟨fun hEx0 ↦ sub_eq_zero.mp ?_,
    fun hD ↦ by simp [Δ, hD, sub_self]⟩⟩
  ext i j
  have hrow : Δ i = 0 := by
    by_contra hne
    have hpos : 0 < star (Δ i) ⬝ᵥ (G *ᵥ Δ i) := hG_pd.dotProduct_mulVec_pos hne
    have hentry : star (Δ i) ⬝ᵥ (G *ᵥ Δ i) = (Δ * G * Δᵀ) i i := by
      simp only [dotProduct, mulVec, Matrix.mul_apply, transpose_apply, Pi.star_apply,
        RCLike.star_def, RCLike.conj_to_real, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    rw [hentry, hEx0] at hpos
    exact lt_irrefl 0 hpos
  exact congrFun hrow j

/-- Exact Pythagorean decomposition of `dkoResidualHSNorm ^ 2` around `dkoBestApproxMatrix`. -/
theorem sq_dkoResidualHSNorm_eq_add_trace (rds : RandomDynamicalSystem T Ω M)
    (P : ProbabilityMeasure (ProbabilityMeasure M)) (Δt : T) {n : ℕ}
    {h : Fin n → DKOObservable M} (hG : IsUnit (dkoGramMatrix P h))
    (D : Matrix (Fin n) (Fin n) ℝ) :
    dkoResidualHSNorm rds P Δt h D ^ 2 =
      dkoResidualHSNorm rds P Δt h (dkoBestApproxMatrix rds P Δt h) ^ 2 +
        ((dkoGramMatrix P h)⁻¹ *
          ((D - dkoBestApproxMatrix rds P Δt h) * dkoGramMatrix P h *
            (D - dkoBestApproxMatrix rds P Δt h)ᵀ)).trace := by
  rw [sq_dkoResidualHSNorm rds P Δt hG D,
    sq_dkoResidualHSNorm rds P Δt hG (dkoBestApproxMatrix rds P Δt h),
    dkoResidualGram_eq_add_excess rds P Δt hG D, Matrix.mul_add, Matrix.trace_add]

/-- Unique global Hilbert–Schmidt optimality of $D_\infty = Y G^{-1}$. -/
theorem forall_dkoResidualHSNorm_le_iff_eq_dkoBestApproxMatrix
    (rds : RandomDynamicalSystem T Ω M) (P : ProbabilityMeasure (ProbabilityMeasure M))
    (Δt : T) {n : ℕ} {h : Fin n → DKOObservable M} (hG : IsUnit (dkoGramMatrix P h))
    (D : Matrix (Fin n) (Fin n) ℝ) :
    (∀ D' : Matrix (Fin n) (Fin n) ℝ,
        dkoResidualHSNorm rds P Δt h D ≤ dkoResidualHSNorm rds P Δt h D') ↔
      D = dkoBestApproxMatrix rds P Δt h := by
  refine ⟨fun hmin ↦ ?_, fun hD D' ↦ ?_⟩
  · have hle := (sq_le_sq₀ (dkoResidualHSNorm_nonneg rds P Δt h D)
      (dkoResidualHSNorm_nonneg rds P Δt h (dkoBestApproxMatrix rds P Δt h))).mpr
        (hmin (dkoBestApproxMatrix rds P Δt h))
    rw [sq_dkoResidualHSNorm_eq_add_trace rds P Δt hG D] at hle
    obtain ⟨hnonneg, hzero_iff⟩ := trace_gram_inv_excess_nonneg_and_eq_zero_iff rds P Δt hG D
    exact hzero_iff.mp (le_antisymm (by linarith) hnonneg)
  · subst hD
    refine (sq_le_sq₀ (dkoResidualHSNorm_nonneg _ _ _ _ _)
      (dkoResidualHSNorm_nonneg _ _ _ _ _)).mp ?_
    rw [sq_dkoResidualHSNorm_eq_add_trace rds P Δt hG D']
    linarith [(trace_gram_inv_excess_nonneg_and_eq_zero_iff rds P Δt hG D').1]

end PolishOptimality

/-! ### 3. Counterexamples for the Unrooted Frobenius Formula `‖G⁻¹ * E‖_F` -/

/-- The formula `‖G⁻¹ * E‖_F` scales by `c ^ 2` under `𝓔 ↦ c • 𝓔` and for `n = 1`, `G = 1`
evaluates to `‖𝓕 (w 0)‖ ^ 2` rather than `‖𝓕 (w 0)‖`. -/
theorem paperHSFormula_quadratic_homogeneity {V F : Type*} [SeminormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}
    (v : Fin n → V) (𝓔 : V →ₗ[ℝ] F) (c : ℝ) (w : Fin 1 → V) (𝓕 : V →ₗ[ℝ] F)
    (hw : Matrix.gram ℝ w = 1) :
    ‖(Matrix.gram ℝ v)⁻¹ * Matrix.gram ℝ (⇑(c • 𝓔) ∘ v)‖ =
      c ^ 2 * ‖(Matrix.gram ℝ v)⁻¹ * Matrix.gram ℝ (𝓔 ∘ v)‖ ∧
    ‖(Matrix.gram ℝ w)⁻¹ * Matrix.gram ℝ (𝓕 ∘ w)‖ = ‖𝓕 (w 0)‖ ^ 2 := by
  have hscale : Matrix.gram ℝ (⇑(c • 𝓔) ∘ v) = c ^ 2 • Matrix.gram ℝ (𝓔 ∘ v) := by
    ext i j
    simp [Matrix.gram_apply, inner_smul_left, inner_smul_right, sq, mul_assoc]
  have hinv1 : (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.mul_one 1)
  refine ⟨by rw [hscale, mul_smul_comm, norm_smul, Real.norm_of_nonneg (sq_nonneg c)], ?_⟩
  rw [hw, hinv1, Matrix.one_mul, ← sq_eq_sq₀ (norm_nonneg _) (sq_nonneg _),
    ← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_eq_transpose_of_trivial]
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.gram_apply, sq]

private noncomputable def linearDKOObsReal (ĥ : ℝ →ᵇ ℝ) : DKOObservable ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun π : ProbabilityMeasure ℝ ↦ ∫ x, ĥ x ∂(π : Measure ℝ),
      ProbabilityMeasure.continuous_integral_boundedContinuousFunction ĥ⟩
    (2 * ‖ĥ‖) fun π₁ π₂ ↦ by
      have hle (π : ProbabilityMeasure ℝ) : ‖∫ x, ĥ x ∂(π : Measure ℝ)‖ ≤ ‖ĥ‖ := by
        simpa using norm_integral_le_of_norm_le_const (μ := (π : Measure ℝ))
          (C := ‖ĥ‖) (ae_of_all _ ĥ.norm_coe_le_norm)
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans ((add_le_add (hle π₁) (hle π₂)).trans_eq (by ring))

private noncomputable def tentLinearDKOObs (k : ℝ) : DKOObservable ℝ :=
  linearDKOObsReal <| BoundedContinuousFunction.mkOfBound
    ⟨fun x : ℝ ↦ max 0 (1 - 2 * |x - k|),
      continuous_const.max (continuous_const.sub (continuous_const.mul
        (continuous_id.sub continuous_const).abs))⟩
    2 fun x y ↦ by
      change dist (max 0 (1 - 2 * |x - k|)) (max 0 (1 - 2 * |y - k|)) ≤ 2
      have h0 (z : ℝ) : 0 ≤ max (0 : ℝ) (1 - 2 * |z - k|) := le_max_left 0 _
      have h1 (z : ℝ) : max (0 : ℝ) (1 - 2 * |z - k|) ≤ 1 :=
        max_le zero_le_one (by linarith [abs_nonneg (z - k)])
      rw [Real.dist_eq]
      calc
        |max 0 (1 - 2 * |x - k|) - max 0 (1 - 2 * |y - k|)|
          ≤ |max 0 (1 - 2 * |x - k|)| + |max 0 (1 - 2 * |y - k|)| := abs_sub _ _
        _ = max 0 (1 - 2 * |x - k|) + max 0 (1 - 2 * |y - k|) := by
          rw [abs_of_nonneg (h0 x), abs_of_nonneg (h0 y)]
        _ ≤ 1 + 1 := add_le_add (h1 x) (h1 y)
        _ = 2 := by norm_num

private theorem tentLinearDKOObs_dirac (k x : ℝ) :
    tentLinearDKOObs k (diracProba x) = max 0 (1 - 2 * |x - k|) :=
  integral_diracProba_of_measurable
    (continuous_const.max (continuous_const.sub (continuous_const.mul
      (continuous_id.sub continuous_const).abs))).measurable x

private noncomputable def shiftRealRDS : RandomDynamicalSystem ℝ Unit ℝ where
  p := diracProba ()
  θ _ := id
  Φ t _ x := x + t
  measurable_θ _ _ := measurable_id
  measurePreserving_θ _ _ := MeasurePreserving.id _
  θ_zero _ := rfl
  θ_add _ _ _ _ _ := rfl
  measurable_Φ := (measurable_snd.comp measurable_snd).add measurable_fst
  Φ_zero _ x := add_zero x
  Φ_add _ _ _ _ _ _ := by ring

private theorem isMarkovRDS_shiftRealRDS : IsMarkovRDS shiftRealRDS :=
  ⟨fun _ _ x ↦ ProbabilityTheory.indepFun_const_right id (x + _)⟩

private theorem shiftRealRDS_transferOp_dirac (t x : ℝ) :
    shiftRealRDS.transferOp t (diracProba x) = diracProba (x + t) := by
  rw [shiftRealRDS.transferOp_dirac t x]
  apply ProbabilityMeasure.toMeasure_injective
  ext S hS
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (shiftRealRDS.measurable_Φ_state t x) hS,
    diracProba_toMeasure_apply' (x + t) hS]
  change (diracProba () : Measure Unit) ((fun _ : Unit ↦ x + t) ⁻¹' S) = _
  rw [diracProba_toMeasure_apply' () (measurable_const hS)]
  by_cases hx : x + t ∈ S <;> simp [hx]

private noncomputable def threePointMeasure : ProbabilityMeasure (ProbabilityMeasure ℝ) :=
  ⟨((3 : ℝ≥0∞)⁻¹) • (Measure.dirac (diracProba 0) + Measure.dirac (diracProba 2) +
      Measure.dirac (diracProba 4)), ⟨by
    simp only [smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      indicator_of_mem (mem_univ _), Pi.one_apply, smul_eq_mul]
    rw [show (1 : ℝ≥0∞) + 1 + 1 = 3 by norm_num,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩⟩

private theorem integral_threePointMeasure {f : ProbabilityMeasure ℝ → ℝ}
    (hf : IsBoundedMeasurable f) :
    ∫ π, f π ∂(threePointMeasure : Measure (ProbabilityMeasure ℝ)) =
      (3 : ℝ)⁻¹ * (f (diracProba 0) + f (diracProba 2) + f (diracProba 4)) := by
  change ∫ π, f π ∂(((3 : ℝ≥0∞)⁻¹) • ((Measure.dirac (diracProba 0) +
      Measure.dirac (diracProba 2)) + Measure.dirac (diracProba 4))) = _
  rw [integral_smul_measure, integral_add_measure ((hf.integrable _).add_measure (hf.integrable _))
    (hf.integrable _), integral_add_measure (hf.integrable _) (hf.integrable _)]
  simp [integral_dirac' f _ hf.measurable.stronglyMeasurable]

private theorem tsum_geometric_inv_two_succ' : ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1) = 1 := by
  rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

private theorem ennreal_tsum_split_three (f : ℕ → ℝ≥0∞) :
    ∑' n : ℕ, f n = (f 0 + f 1 + f 2) + ∑' k : ℕ, f (k + 3) := by
  simpa [Finset.sum_range_succ, add_assoc] using
    (CompleteLattice.summable (f := fun k ↦ f (k + 3))).hasSum.sum_range_add.tsum_eq

private noncomputable def mixedWeight (m : ℕ) : ℕ → ℝ≥0∞ :=
  let ε : ℝ≥0 := ((m + 2 : ℕ) : ℝ≥0)⁻¹
  fun
    | 0 | 1 | 2 => ((1 - ε : ℝ≥0) : ℝ≥0∞) * (3 : ℝ≥0∞)⁻¹
    | k + 3 => (ε : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (k + 1)

private noncomputable def mixedDiscreteRandomMeasure (m : ℕ) : RandomMeasure ℕ ℝ :=
  have hsum : ∑' n : ℕ, mixedWeight m n = 1 := by
    let ε : ℝ≥0 := ((m + 2 : ℕ) : ℝ≥0)⁻¹
    rw [ennreal_tsum_split_three]
    simp only [mixedWeight, ENNReal.tsum_mul_left, tsum_geometric_inv_two_succ', mul_one]
    have hthree :
        ((1 - ε : ℝ≥0) : ℝ≥0∞) * (3 : ℝ≥0∞)⁻¹ + ((1 - ε : ℝ≥0) : ℝ≥0∞) * (3 : ℝ≥0∞)⁻¹ +
          ((1 - ε : ℝ≥0) : ℝ≥0∞) * (3 : ℝ≥0∞)⁻¹ = ((1 - ε : ℝ≥0) : ℝ≥0∞) := by
      rw [← mul_add, ← mul_add, show (3 : ℝ≥0∞)⁻¹ + (3 : ℝ≥0∞)⁻¹ + (3 : ℝ≥0∞)⁻¹ =
        3 * (3 : ℝ≥0∞)⁻¹ by ring, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
    have hle : ε ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.le_add_left 1 (m + 1))
    change ((1 - ε : ℝ≥0) : ℝ≥0∞) * (3 : ℝ≥0∞)⁻¹ + ((1 - ε : ℝ≥0) : ℝ≥0∞) * (3 : ℝ≥0∞)⁻¹ +
      ((1 - ε : ℝ≥0) : ℝ≥0∞) * (3 : ℝ≥0∞)⁻¹ + (ε : ℝ≥0∞) = 1
    rw [hthree, ← ENNReal.coe_add, tsub_add_cancel_of_le hle, ENNReal.coe_one]
  { ℙ := ⟨Measure.sum fun n : ℕ ↦ mixedWeight m n • Measure.dirac n, ⟨by
      simp [Measure.sum_apply _ MeasurableSet.univ, hsum]⟩⟩
    Λ := fun
      | 0 => diracProba 0 | 1 => diracProba 2 | 2 => diracProba 4
      | k + 3 => TopologicalSpace.denseSeq (ProbabilityMeasure ℝ) k
    measurable_Λ := measurable_of_countable _ }

private theorem isContinuousDenseRandomMeasure_mixedDiscrete (m : ℕ) :
    IsContinuousDenseRandomMeasure (mixedDiscreteRandomMeasure m) := by
  rw [isContinuousDenseRandomMeasure_iff]
  refine ⟨(TopologicalSpace.denseRange_denseSeq (ProbabilityMeasure ℝ)).mono
    fun _ hx ↦ by rcases hx with ⟨k, hk⟩; exact ⟨k + 3, hk⟩, ?_,
    continuous_of_discreteTopology⟩
  rw [Measure.support_eq_setOf_singleton_ne_zero]
  ext n
  simp only [Set.mem_ofPred_eq, mem_univ, iff_true]
  change (Measure.sum fun j ↦ mixedWeight m j • Measure.dirac j) {n} ≠ 0
  rw [Measure.sum_apply _ (measurableSet_singleton n)]
  refine mt tsum_eq_zero_iff.mp (not_forall.mpr ⟨n, ?_⟩)
  simp only [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton n),
    Set.indicator_of_mem (mem_singleton n), Pi.one_apply, smul_eq_mul, mul_one]
  let ε : ℝ≥0 := ((m + 2 : ℕ) : ℝ≥0)⁻¹
  have hε0 : (ε : ℝ≥0∞) ≠ 0 := by simp [ε]
  have h1ε : ((1 - ε : ℝ≥0) : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr
    (tsub_pos_iff_lt.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < m + 2)))).ne'
  rcases n with _ | _ | _ | k
  · exact mul_ne_zero h1ε (by norm_num)
  · exact mul_ne_zero h1ε (by norm_num)
  · exact mul_ne_zero h1ε (by norm_num)
  · exact mul_ne_zero hε0 (pow_ne_zero _ (by norm_num))

private noncomputable def tailDenseProba : ProbabilityMeasure (ProbabilityMeasure ℝ) :=
  ⟨(Measure.sum fun k : ℕ ↦ ((2⁻¹ : ℝ≥0∞) ^ (k + 1)) • Measure.dirac k).map
      (TopologicalSpace.denseSeq (ProbabilityMeasure ℝ)),
    ⟨by
      rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ, Set.preimage_univ]
      simp [Measure.sum_apply _ MeasurableSet.univ, tsum_geometric_inv_two_succ']⟩⟩

private theorem toMeasure_law_mixedDiscrete (m : ℕ) :
    ((mixedDiscreteRandomMeasure m).law : Measure (ProbabilityMeasure ℝ)) =
      (1 - ((m + 2 : ℕ) : ℝ≥0)⁻¹) • (threePointMeasure : Measure (ProbabilityMeasure ℝ)) +
        (((m + 2 : ℕ) : ℝ≥0)⁻¹) • (tailDenseProba : Measure (ProbabilityMeasure ℝ)) := by
  let ε : ℝ≥0 := ((m + 2 : ℕ) : ℝ≥0)⁻¹
  ext S hS
  rw [(mixedDiscreteRandomMeasure m).law_apply hS]
  change (Measure.sum _) _ = _
  rw [Measure.sum_apply _ (measurable_of_countable _ hS), ennreal_tsum_split_three]
  simp only [smul_apply, add_apply, smul_eq_mul]
  change _ = ((1 - ε : ℝ≥0) : ℝ≥0∞) * (((3 : ℝ≥0∞)⁻¹) *
    ((Measure.dirac (diracProba 0) S + Measure.dirac (diracProba 2) S) +
      Measure.dirac (diracProba 4) S)) +
    (ε : ℝ≥0∞) * ((Measure.sum fun k : ℕ ↦ ((2⁻¹ : ℝ≥0∞) ^ (k + 1)) • Measure.dirac k).map
      (TopologicalSpace.denseSeq (ProbabilityMeasure ℝ))) S
  rw [Measure.map_apply (measurable_of_countable _) hS,
    Measure.sum_apply _ (measurable_of_countable _ hS)]
  simp only [smul_apply, smul_eq_mul, ← ENNReal.tsum_mul_left, ← mul_assoc, mixedWeight]
  congr 1
  · simp only [Measure.dirac_apply' _ (measurable_of_countable _ hS), Measure.dirac_apply' _ hS]
    have h0 : (0 ∈ (mixedDiscreteRandomMeasure m).Λ ⁻¹' S) ↔ diracProba 0 ∈ S := .rfl
    have h1 : (1 ∈ (mixedDiscreteRandomMeasure m).Λ ⁻¹' S) ↔ diracProba 2 ∈ S := .rfl
    have h2 : (2 ∈ (mixedDiscreteRandomMeasure m).Λ ⁻¹' S) ↔ diracProba 4 ∈ S := .rfl
    by_cases c0 : diracProba 0 ∈ S <;> by_cases c1 : diracProba 2 ∈ S <;>
      by_cases c2 : diracProba 4 ∈ S <;> simp [Set.indicator, h0, h1, h2, c0, c1, c2, ε] <;> ring
  · refine tsum_congr fun k ↦ ?_
    simp only [Measure.dirac_apply' _ (measurable_of_countable _ hS)]
    have hk : (k + 3 ∈ (mixedDiscreteRandomMeasure m).Λ ⁻¹' S) ↔
        TopologicalSpace.denseSeq (ProbabilityMeasure ℝ) k ∈ S := .rfl
    by_cases ck : TopologicalSpace.denseSeq (ProbabilityMeasure ℝ) k ∈ S <;>
      simp [Set.indicator, hk, ck, ε]

/-- Concrete counterexample on `M = ℝ` showing that $D_\infty = Y G^{-1}$ need not minimize the
literal matrix Frobenius expression `‖G⁻¹ * E(D)‖_F`, even for a continuous dense random measure,
a Feller Markov RDS, and linearly independent observables. -/
theorem exists_dkoBestApproxMatrix_not_min_paperHSFormula :
    ∃ (rm : RandomMeasure ℕ ℝ) (rds : RandomDynamicalSystem ℝ Unit ℝ)
      (h : Fin 2 → DKOObservable ℝ) (D : Matrix (Fin 2) (Fin 2) ℝ),
      IsContinuousDenseRandomMeasure rm ∧ IsMarkovRDS rds ∧ Continuous (rds.transferOp 1) ∧
      LinearIndependent ℝ h ∧
      ‖(dkoGramMatrix rm.law h)⁻¹ * dkoResidualGram rds rm.law 1 h D‖ <
        ‖(dkoGramMatrix rm.law h)⁻¹ *
          dkoResidualGram rds rm.law 1 h (dkoBestApproxMatrix rds rm.law 1 h)‖ := by
  let h : Fin 2 → DKOObservable ℝ :=
    ![tentLinearDKOObs 0 + tentLinearDKOObs 5, (2 : ℝ) • tentLinearDKOObs 2 + tentLinearDKOObs 5]
  have h0_eval (x : ℝ) :
      h 0 (diracProba x) = max 0 (1 - 2 * |x - 0|) + max 0 (1 - 2 * |x - 5|) := by
    simp [h, tentLinearDKOObs_dirac]
  have h1_eval (x : ℝ) :
      h 1 (diracProba x) = 2 * max 0 (1 - 2 * |x - 2|) + max 0 (1 - 2 * |x - 5|) := by
    simp [h, tentLinearDKOObs_dirac]
  have hli : LinearIndependent ℝ h := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc0 := congrArg (fun f : DKOObservable ℝ ↦ f (diracProba 0)) hc
    have hc1 := congrArg (fun f : DKOObservable ℝ ↦ f (diracProba 2)) hc
    simp only [Fin.sum_univ_two, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      zero_apply, h0_eval, h1_eval] at hc0 hc1
    norm_num at hc0 hc1
    intro i
    fin_cases i
    · exact hc0
    · exact hc1
  let G0M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, 4]]
  let G0InvM : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, (4 : ℝ)⁻¹]]
  have hG0 : dkoGramMatrix threePointMeasure h = (3 : ℝ)⁻¹ • G0M := by
    ext i j
    rw [dkoGramMatrix_apply, dkoInner_def,
      integral_threePointMeasure (f := fun π ↦ h i π * h j π)
        (isBoundedMeasurable_mul_real (isBoundedMeasurable_bcf (h i))
          (isBoundedMeasurable_bcf (h j)))]
    fin_cases i <;> fin_cases j <;>
      (dsimp [G0M]; repeat first | rw [h0_eval] | rw [h1_eval]) <;> norm_num
  have hY0 : dkoCrossMatrix shiftRealRDS threePointMeasure 1 h = 0 := by
    ext i j
    rw [dkoCrossMatrix_apply,
      integral_threePointMeasure (f := fun π ↦ shiftRealRDS.dkoRaw 1 (h i) π * h j π)
        (isBoundedMeasurable_mul_real (isBoundedMeasurable_dkoRaw shiftRealRDS 1 (h i))
          (isBoundedMeasurable_bcf (h j)))]
    simp only [shiftRealRDS.dkoRaw_apply, shiftRealRDS_transferOp_dirac]
    fin_cases i <;> fin_cases j <;>
      (dsimp; repeat first | rw [h0_eval] | rw [h1_eval]) <;> norm_num
  have hDinf0 : dkoBestApproxMatrix shiftRealRDS threePointMeasure 1 h = 0 := by
    rw [dkoBestApproxMatrix_def, hY0, Matrix.zero_mul]
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 / 3 : ℝ), 0], ![-4 / 3, 0]]
  let E0ZeroM : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![1, 1]]
  have hE0_zero : dkoResidualGram shiftRealRDS threePointMeasure 1 h 0 =
      (3 : ℝ)⁻¹ • E0ZeroM := by
    ext i j
    rw [dkoResidualGram_apply,
      integral_threePointMeasure
        (f := fun π ↦ dkoResidual shiftRealRDS 1 h 0 i π * dkoResidual shiftRealRDS 1 h 0 j π)
        (isBoundedMeasurable_mul_real (isBoundedMeasurable_dkoResidual shiftRealRDS 1 h 0 i)
          (isBoundedMeasurable_dkoResidual shiftRealRDS 1 h 0 j))]
    simp only [dkoResidual_apply, shiftRealRDS.dkoRaw_apply, shiftRealRDS_transferOp_dirac,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
    fin_cases i <;> fin_cases j <;>
      (dsimp [E0ZeroM]; repeat first | rw [h0_eval] | rw [h1_eval]) <;> norm_num
  have hG0_inv : (dkoGramMatrix threePointMeasure h)⁻¹ = (3 : ℝ) • G0InvM := by
    rw [hG0]
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> (dsimp [G0M, G0InvM]; norm_num)
  have hG0_unit : IsUnit (dkoGramMatrix threePointMeasure h) := by
    refine ⟨⟨dkoGramMatrix threePointMeasure h, (3 : ℝ) • G0InvM, ?_, ?_⟩, rfl⟩ <;>
      (rw [hG0]; ext i j;
       simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two];
       fin_cases i <;> fin_cases j <;> (dsimp [G0M, G0InvM]; norm_num))
  let E0DM : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(10 / 9 : ℝ), 5 / 9], ![5 / 9, 25 / 9]]
  have hE0_D : dkoResidualGram shiftRealRDS threePointMeasure 1 h D = (3 : ℝ)⁻¹ • E0DM := by
    rw [dkoResidualGram_eq_add_excess shiftRealRDS threePointMeasure 1 hG0_unit D, hDinf0,
      sub_zero, hE0_zero, hG0]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> (dsimp [D, G0M, E0ZeroM, E0DM]; norm_num)
  have hsq (A : Matrix (Fin 2) (Fin 2) ℝ) : ‖A‖ ^ 2 = (Aᵀ * A).trace := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      conjTranspose_eq_transpose_of_trivial]
  have hStrict0 :
      ‖(dkoGramMatrix threePointMeasure h)⁻¹ *
          dkoResidualGram shiftRealRDS threePointMeasure 1 h D‖ <
        ‖(dkoGramMatrix threePointMeasure h)⁻¹ *
          dkoResidualGram shiftRealRDS threePointMeasure 1 h 0‖ := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), hsq, hsq, hG0_inv, hE0_D, hE0_zero]
    simp [G0InvM, E0DM, E0ZeroM, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hint_mix {f : ProbabilityMeasure ℝ → ℝ} (hf : IsBoundedMeasurable f) :
      Tendsto (fun m : ℕ ↦ ∫ π, f π ∂((mixedDiscreteRandomMeasure m).law : Measure _)) atTop
        (𝓝 (∫ π, f π ∂(threePointMeasure : Measure _))) := by
    have heq (m : ℕ) : ∫ π, f π ∂((mixedDiscreteRandomMeasure m).law : Measure _) =
        (1 - ((m + 2 : ℕ) : ℝ)⁻¹) * ∫ π, f π ∂(threePointMeasure : Measure _) +
          ((m + 2 : ℕ) : ℝ)⁻¹ * ∫ π, f π ∂(tailDenseProba : Measure _) := by
      let ε : ℝ≥0 := ((m + 2 : ℕ) : ℝ≥0)⁻¹
      have hle : ε ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.le_add_left 1 (m + 1))
      rw [toMeasure_law_mixedDiscrete m, integral_add_measure (hf.integrable _) (hf.integrable _),
        integral_smul_nnreal_measure, integral_smul_nnreal_measure]
      change ((1 - ε : ℝ≥0) : ℝ) * _ + (ε : ℝ) * _ = _
      rw [NNReal.coe_sub hle, NNReal.coe_one]
      simp [ε]
    simp_rw [heq]
    have hinv : Tendsto (fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul_const
      (∫ π, f π ∂(threePointMeasure : Measure _))).add
        (hinv.mul_const (∫ π, f π ∂(tailDenseProba : Measure _)))
  have hGm (i j : Fin 2) :
      Tendsto (fun m : ℕ ↦ dkoGramMatrix (mixedDiscreteRandomMeasure m).law h i j) atTop
        (𝓝 (dkoGramMatrix threePointMeasure h i j)) := by
    simp only [dkoGramMatrix_apply, dkoInner_def]
    exact hint_mix (isBoundedMeasurable_mul_real
      (isBoundedMeasurable_bcf (h i)) (isBoundedMeasurable_bcf (h j)))
  have hGm_mat : Tendsto (fun m : ℕ ↦ dkoGramMatrix (mixedDiscreteRandomMeasure m).law h) atTop
      (𝓝 (dkoGramMatrix threePointMeasure h)) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hGm i j
  have hYm_mat : Tendsto
      (fun m : ℕ ↦ dkoCrossMatrix shiftRealRDS (mixedDiscreteRandomMeasure m).law 1 h)
      atTop (𝓝 (dkoCrossMatrix shiftRealRDS threePointMeasure 1 h)) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦
      hint_mix (isBoundedMeasurable_mul_real (isBoundedMeasurable_dkoRaw shiftRealRDS 1 (h i))
        (isBoundedMeasurable_bcf (h j)))
  have hGinv_m : Tendsto (fun m : ℕ ↦ (dkoGramMatrix (mixedDiscreteRandomMeasure m).law h)⁻¹)
      atTop (𝓝 (dkoGramMatrix threePointMeasure h)⁻¹) := by
    have hbridge := (tendsto_frobenius_mul_inv_of_entrywise (Y := 1) hG0_unit
      (Ym := fun _ ↦ 1) (Gm := fun m ↦ dkoGramMatrix (mixedDiscreteRandomMeasure m).law h)
      (Dm := fun m ↦ (dkoGramMatrix (mixedDiscreteRandomMeasure m).law h)⁻¹)
      hGm (fun _ _ ↦ tendsto_const_nhds)
      (Eventually.of_forall fun _ _ ↦ (Matrix.one_mul _).symm)).2
    rw [Matrix.one_mul] at hbridge
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hbridge
    rw [norm_sub_rev]
    let B := (dkoGramMatrix threePointMeasure h)⁻¹ -
      (dkoGramMatrix (mixedDiscreteRandomMeasure m).law h)⁻¹
    refine (sq_le_sq₀ (norm_nonneg (B i j)) (norm_nonneg B)).mp ?_
    rw [hsq B, Real.norm_eq_abs, sq_abs, show (Bᵀ * B).trace = ∑ k : Fin 2, ∑ l : Fin 2, (B k l) ^ 2
      by simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, sq]; ring]
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two] <;>
      nlinarith [sq_nonneg (B 0 0), sq_nonneg (B 0 1), sq_nonneg (B 1 0), sq_nonneg (B 1 1)]
  have hDinf_m : Tendsto
      (fun m : ℕ ↦ dkoBestApproxMatrix shiftRealRDS (mixedDiscreteRandomMeasure m).law 1 h)
      atTop (𝓝 0) := by
    simpa only [dkoBestApproxMatrix_def, hY0, Matrix.zero_mul] using hYm_mat.mul hGinv_m
  have hED_m : Tendsto
      (fun m : ℕ ↦ dkoResidualGram shiftRealRDS (mixedDiscreteRandomMeasure m).law 1 h D)
      atTop (𝓝 (dkoResidualGram shiftRealRDS threePointMeasure 1 h D)) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦
      hint_mix (isBoundedMeasurable_mul_real
        (isBoundedMeasurable_dkoResidual shiftRealRDS 1 h D i)
        (isBoundedMeasurable_dkoResidual shiftRealRDS 1 h D j))
  have hEZ_m : Tendsto
      (fun m : ℕ ↦ dkoResidualGram shiftRealRDS (mixedDiscreteRandomMeasure m).law 1 h 0)
      atTop (𝓝 (dkoResidualGram shiftRealRDS threePointMeasure 1 h 0)) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦
      hint_mix (isBoundedMeasurable_mul_real
        (isBoundedMeasurable_dkoResidual shiftRealRDS 1 h 0 i)
        (isBoundedMeasurable_dkoResidual shiftRealRDS 1 h 0 j))
  have hEDinf_m : Tendsto
      (fun m : ℕ ↦ dkoResidualGram shiftRealRDS (mixedDiscreteRandomMeasure m).law 1 h
        (dkoBestApproxMatrix shiftRealRDS (mixedDiscreteRandomMeasure m).law 1 h))
      atTop (𝓝 (dkoResidualGram shiftRealRDS threePointMeasure 1 h 0)) := by
    have heq (m : ℕ) :
        dkoResidualGram shiftRealRDS (mixedDiscreteRandomMeasure m).law 1 h
          (dkoBestApproxMatrix shiftRealRDS (mixedDiscreteRandomMeasure m).law 1 h) =
        dkoResidualGram shiftRealRDS (mixedDiscreteRandomMeasure m).law 1 h 0 -
          (dkoBestApproxMatrix shiftRealRDS (mixedDiscreteRandomMeasure m).law 1 h) *
            dkoGramMatrix (mixedDiscreteRandomMeasure m).law h *
            (dkoBestApproxMatrix shiftRealRDS (mixedDiscreteRandomMeasure m).law 1 h)ᵀ := by
      have : Measure.IsOpenPosMeasure
          ((mixedDiscreteRandomMeasure m).law : Measure (ProbabilityMeasure ℝ)) :=
        (isContinuousDenseRandomMeasure_mixedDiscrete m).isOpenPosMeasure_law
      have hex := dkoResidualGram_eq_add_excess shiftRealRDS
        (mixedDiscreteRandomMeasure m).law 1 (isUnit_dkoGramMatrix _ hli) 0
      rw [zero_sub, Matrix.neg_mul, Matrix.neg_mul, transpose_neg, Matrix.mul_neg, neg_neg] at hex
      rw [eq_sub_iff_add_eq]
      exact hex.symm
    simp_rw [heq]
    have hDinfT_m : Tendsto
        (fun m : ℕ ↦ (dkoBestApproxMatrix shiftRealRDS (mixedDiscreteRandomMeasure m).law 1 h)ᵀ)
        atTop (𝓝 0) :=
      tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦
        (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hDinf_m j) i)
    simpa using hEZ_m.sub ((hDinf_m.mul hGm_mat).mul hDinfT_m)
  have hcont_norm : Continuous (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ ‖A‖) := by
    have hfn (A : Matrix (Fin 2) (Fin 2) ℝ) :
        ‖A‖ = √((A 0 0 * A 0 0 + A 1 0 * A 1 0) + (A 0 1 * A 0 1 + A 1 1 * A 1 1)) := by
      rw [← Real.sqrt_sq (norm_nonneg A), hsq A]
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    simp_rw [hfn]
    have hc (i j : Fin 2) : Continuous (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A i j) :=
      (continuous_apply j).comp (continuous_apply i)
    exact Real.continuous_sqrt.comp
      (((hc 0 0).mul (hc 0 0) |>.add ((hc 1 0).mul (hc 1 0))).add
        ((hc 0 1).mul (hc 0 1) |>.add ((hc 1 1).mul (hc 1 1))))
  have hLHS := hcont_norm.continuousAt.tendsto.comp (hGinv_m.mul hED_m)
  have hRHS := hcont_norm.continuousAt.tendsto.comp (hGinv_m.mul hEDinf_m)
  obtain ⟨m, hm⟩ := ((tendsto_order.mp (hRHS.sub hLHS)).1 0 (sub_pos.mpr hStrict0)).exists
  refine ⟨mixedDiscreteRandomMeasure m, shiftRealRDS, h, D,
    isContinuousDenseRandomMeasure_mixedDiscrete m, isMarkovRDS_shiftRealRDS, ?_, hli,
    sub_pos.mp hm⟩
  exact shiftRealRDS.continuous_transferOp_of_ae_continuous 1
    (ae_of_all _ fun _ ↦ continuous_id.add continuous_const)

/-! ### 4. Large-Data Almost-Sure Convergence $\|D_\infty - D_m\|_F \to 0$ -/

section Convergence

variable {T Ω M Ω_s : Type*} [AddCommMonoid T] [Preorder T]
  [MeasurableSpace T] [MeasurableSpace Ω] [TopologicalSpace M] [PolishSpace M]
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace Ω_s]

/-- Almost-sure Frobenius convergence of `dkoDMDMatrix` to `dkoBestApproxMatrix rds P Δt h` under
pairwise independent identically distributed distribution snapshots with invertible `G`. -/
theorem tendsto_dkoDMDMatrix_ae (rds : RandomDynamicalSystem T Ω M) (Δt : T)
    (P : ProbabilityMeasure (ProbabilityMeasure M)) {n : ℕ} (h : Fin n → DKOObservable M)
    (hG : IsUnit (dkoGramMatrix P h)) (ℙ_s : ProbabilityMeasure Ω_s)
    {π : ℕ → Ω_s → ProbabilityMeasure M}
    (hmeas : ∀ k, AEMeasurable (π k) (ℙ_s : Measure Ω_s))
    (hindep : Pairwise fun i j ↦ ProbabilityTheory.IndepFun (π i) (π j) (ℙ_s : Measure Ω_s))
    (hlaw : ∀ k, Measure.map (π k) (ℙ_s : Measure Ω_s) = (P : Measure (ProbabilityMeasure M))) :
    ∀ᵐ ω ∂(ℙ_s : Measure Ω_s),
      Tendsto (fun m : ℕ ↦
        ‖dkoBestApproxMatrix rds P Δt h -
          dkoDMDMatrix (fun i ↦ (h i : ProbabilityMeasure M → ℝ)) (fun j : Fin m ↦ π j ω)
            (fun j : Fin m ↦ rds.transferOp Δt (π j ω))‖) atTop (𝓝 0) := by
  let h' : Fin n → ProbabilityMeasure M → ℝ := fun i ↦ (h i : ProbabilityMeasure M → ℝ)
  have hGm_ae (i j : Fin n) : ∀ᵐ ω ∂(ℙ_s : Measure Ω_s),
      Tendsto (fun m : ℕ ↦
        ((m : ℝ)⁻¹ • (dkoPsiMatrix h' (fun k : Fin m ↦ π k ω) *
          (dkoPsiMatrix h' (fun k : Fin m ↦ π k ω))ᵀ)) i j)
        atTop (𝓝 (dkoGramMatrix P h i j)) := by
    have hb := isBoundedMeasurable_mul_real
      (isBoundedMeasurable_bcf (h i)) (isBoundedMeasurable_bcf (h j))
    filter_upwards [tendsto_empirical_average_ae_of_isBoundedMeasurable ℙ_s P hmeas hindep hlaw hb]
      with ω hω
    simp only [dkoGramMatrix_apply, dkoInner_def] at hω ⊢
    exact hω.congr fun m ↦ by
      rw [scaled_dkoPsi_gram_apply,
        ← Fin.sum_univ_eq_sum_range (fun k ↦ h i (π k ω) * h j (π k ω)) m]
  have hYm_ae (i j : Fin n) : ∀ᵐ ω ∂(ℙ_s : Measure Ω_s),
      Tendsto (fun m : ℕ ↦
        ((m : ℝ)⁻¹ • (dkoPhiMatrix h' (fun k : Fin m ↦ rds.transferOp Δt (π k ω)) *
          (dkoPsiMatrix h' (fun k : Fin m ↦ π k ω))ᵀ)) i j)
        atTop (𝓝 (dkoCrossMatrix rds P Δt h i j)) := by
    have hb := isBoundedMeasurable_mul_real
      (isBoundedMeasurable_dkoRaw rds Δt (h i)) (isBoundedMeasurable_bcf (h j))
    filter_upwards [tendsto_empirical_average_ae_of_isBoundedMeasurable ℙ_s P hmeas hindep hlaw hb]
      with ω hω
    simp only [dkoCrossMatrix_apply, rds.dkoRaw_apply] at hω ⊢
    exact hω.congr fun m ↦ by
      rw [scaled_dkoPhi_psi_apply,
        ← Fin.sum_univ_eq_sum_range (fun k ↦ h i (rds.transferOp Δt (π k ω)) * h j (π k ω)) m]
  filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hGm_ae i j,
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hYm_ae i j] with ω hGm hYm
  rw [dkoBestApproxMatrix_def]
  refine (tendsto_frobenius_mul_inv_of_entrywise hG hGm hYm ?_).2
  filter_upwards [eventually_gt_atTop 0] with m hm hUnit
  exact dkoDMDMatrix_eq_scaled_inv_of_isUnit_scaled h' (fun k : Fin m ↦ π k ω)
    (fun k : Fin m ↦ rds.transferOp Δt (π k ω)) hm hUnit

/-- Open-positive specialization of `tendsto_dkoDMDMatrix_ae` assuming only
`LinearIndependent ℝ h`. -/
theorem tendsto_dkoDMDMatrix_ae_of_openPos (rds : RandomDynamicalSystem T Ω M) (Δt : T)
    (P : ProbabilityMeasure (ProbabilityMeasure M))
    [(P : Measure (ProbabilityMeasure M)).IsOpenPosMeasure]
    {n : ℕ} {h : Fin n → DKOObservable M} (hli : LinearIndependent ℝ h)
    (ℙ_s : ProbabilityMeasure Ω_s) {π : ℕ → Ω_s → ProbabilityMeasure M}
    (hmeas : ∀ k, AEMeasurable (π k) (ℙ_s : Measure Ω_s))
    (hindep : Pairwise fun i j ↦ ProbabilityTheory.IndepFun (π i) (π j) (ℙ_s : Measure Ω_s))
    (hlaw : ∀ k, Measure.map (π k) (ℙ_s : Measure Ω_s) = (P : Measure (ProbabilityMeasure M))) :
    ∀ᵐ ω ∂(ℙ_s : Measure Ω_s),
      Tendsto (fun m : ℕ ↦
        ‖dkoBestApproxMatrix rds P Δt h -
          dkoDMDMatrix (fun i ↦ (h i : ProbabilityMeasure M → ℝ)) (fun j : Fin m ↦ π j ω)
            (fun j : Fin m ↦ rds.transferOp Δt (π j ω))‖) atTop (𝓝 0) :=
  tendsto_dkoDMDMatrix_ae rds Δt P h (isUnit_dkoGramMatrix P hli) ℙ_s hmeas hindep hlaw

/-- Canonical infinite-product realization of `tendsto_dkoDMDMatrix_ae` on
`Measure.infinitePi fun _ : ℕ ↦ (P : Measure (ProbabilityMeasure M))`. -/
theorem tendsto_dkoDMDMatrix_infinitePi (rds : RandomDynamicalSystem T Ω M) (Δt : T)
    (P : ProbabilityMeasure (ProbabilityMeasure M)) {n : ℕ} (h : Fin n → DKOObservable M)
    (hG : IsUnit (dkoGramMatrix P h)) :
    ∀ᵐ π ∂(Measure.infinitePi fun _ : ℕ ↦ (P : Measure (ProbabilityMeasure M))),
      Tendsto (fun m : ℕ ↦
        ‖dkoBestApproxMatrix rds P Δt h -
          dkoDMDMatrix (fun i ↦ (h i : ProbabilityMeasure M → ℝ)) (fun j : Fin m ↦ π j)
            (fun j : Fin m ↦ rds.transferOp Δt (π j))‖) atTop (𝓝 0) := by
  let h' : Fin n → ProbabilityMeasure M → ℝ := fun i ↦ (h i : ProbabilityMeasure M → ℝ)
  set Q : Measure (ProbabilityMeasure M) := (P : Measure (ProbabilityMeasure M))
  have hGm_ae (i j : Fin n) : ∀ᵐ π ∂(Measure.infinitePi fun _ : ℕ ↦ Q),
      Tendsto (fun m : ℕ ↦
        ((m : ℝ)⁻¹ • (dkoPsiMatrix h' (fun k : Fin m ↦ π k) *
          (dkoPsiMatrix h' (fun k : Fin m ↦ π k))ᵀ)) i j)
        atTop (𝓝 (dkoGramMatrix P h i j)) := by
    filter_upwards [TauCeti.Probability.strong_law_ae_infinitePi Q
      ((isBoundedMeasurable_mul_real (isBoundedMeasurable_bcf (h i))
        (isBoundedMeasurable_bcf (h j))).integrable Q)] with π hπ
    exact (by simpa [smul_eq_mul, dkoGramMatrix_apply, dkoInner_def, Q] using hπ :
      Tendsto _ _ _).congr fun m ↦ by
      rw [scaled_dkoPsi_gram_apply,
        ← Fin.sum_univ_eq_sum_range (fun k ↦ h i (π k) * h j (π k)) m]
  have hYm_ae (i j : Fin n) : ∀ᵐ π ∂(Measure.infinitePi fun _ : ℕ ↦ Q),
      Tendsto (fun m : ℕ ↦
        ((m : ℝ)⁻¹ • (dkoPhiMatrix h' (fun k : Fin m ↦ rds.transferOp Δt (π k)) *
          (dkoPsiMatrix h' (fun k : Fin m ↦ π k))ᵀ)) i j)
        atTop (𝓝 (dkoCrossMatrix rds P Δt h i j)) := by
    filter_upwards [TauCeti.Probability.strong_law_ae_infinitePi Q
      ((isBoundedMeasurable_mul_real (isBoundedMeasurable_dkoRaw rds Δt (h i))
        (isBoundedMeasurable_bcf (h j))).integrable Q)] with π hπ
    exact (by simpa [smul_eq_mul, dkoCrossMatrix_apply, rds.dkoRaw_apply, Q] using hπ :
      Tendsto _ _ _).congr fun m ↦ by
      rw [scaled_dkoPhi_psi_apply,
        ← Fin.sum_univ_eq_sum_range (fun k ↦ h i (rds.transferOp Δt (π k)) * h j (π k)) m]
  filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hGm_ae i j,
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hYm_ae i j] with π hGm hYm
  rw [dkoBestApproxMatrix_def]
  refine (tendsto_frobenius_mul_inv_of_entrywise hG hGm hYm ?_).2
  filter_upwards [eventually_gt_atTop 0] with m hm hUnit
  exact dkoDMDMatrix_eq_scaled_inv_of_isUnit_scaled h' (fun k : Fin m ↦ π k)
    (fun k : Fin m ↦ rds.transferOp Δt (π k)) hm hUnit

/-- Open-positive specialization of `tendsto_dkoDMDMatrix_infinitePi` assuming only
`LinearIndependent ℝ h`. -/
theorem tendsto_dkoDMDMatrix_infinitePi_of_openPos (rds : RandomDynamicalSystem T Ω M) (Δt : T)
    (P : ProbabilityMeasure (ProbabilityMeasure M))
    [(P : Measure (ProbabilityMeasure M)).IsOpenPosMeasure] {n : ℕ}
    {h : Fin n → DKOObservable M} (hli : LinearIndependent ℝ h) :
    ∀ᵐ π ∂(Measure.infinitePi fun _ : ℕ ↦ (P : Measure (ProbabilityMeasure M))),
      Tendsto (fun m : ℕ ↦
        ‖dkoBestApproxMatrix rds P Δt h -
          dkoDMDMatrix (fun i ↦ (h i : ProbabilityMeasure M → ℝ)) (fun j : Fin m ↦ π j)
            (fun j : Fin m ↦ rds.transferOp Δt (π j))‖) atTop (𝓝 0) :=
  tendsto_dkoDMDMatrix_infinitePi rds Δt P h (isUnit_dkoGramMatrix P hli)

/-- Concrete joint intended-domain instantiation on the genuine stochastic Markov RDS
`RandomDynamicalSystem.uniformRandomWalkRDS` on `ℝ` at `Δt = 1` and the full-support random
measure `denseDiscreteRandomMeasure ℝ` with two linearly independent DKO observables. -/
theorem tendsto_dkoDMDMatrix_uniformRandomWalkRDS :
    ∃ h : Fin 2 → DKOObservable ℝ,
      IsMarkovRDS RandomDynamicalSystem.uniformRandomWalkRDS ∧
      IsContinuousDenseRandomMeasure (denseDiscreteRandomMeasure ℝ) ∧
      LinearIndependent ℝ h ∧
      IsUnit (dkoGramMatrix (denseDiscreteRandomMeasure ℝ).law h) ∧
      0 < matrixFrobeniusCond (dkoGramMatrix (denseDiscreteRandomMeasure ℝ).law h) ∧
      ∀ᵐ π ∂(Measure.infinitePi fun _ : ℕ ↦
          ((denseDiscreteRandomMeasure ℝ).law : Measure (ProbabilityMeasure ℝ))),
        Tendsto (fun m : ℕ ↦
          ‖dkoBestApproxMatrix RandomDynamicalSystem.uniformRandomWalkRDS
              (denseDiscreteRandomMeasure ℝ).law 1 h -
            dkoDMDMatrix (fun i ↦ (h i : ProbabilityMeasure ℝ → ℝ)) (fun j : Fin m ↦ π j)
              (fun j : Fin m ↦
                RandomDynamicalSystem.uniformRandomWalkRDS.transferOp 1 (π j))‖)
          atTop (𝓝 0) := by
  let h : Fin 2 → DKOObservable ℝ := ![tentLinearDKOObs 0, tentLinearDKOObs 2]
  have hli : LinearIndependent ℝ h := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc0 := congrArg (fun f : DKOObservable ℝ ↦ f (diracProba 0)) hc
    have hc1 := congrArg (fun f : DKOObservable ℝ ↦ f (diracProba 2)) hc
    simp only [h, Fin.sum_univ_two, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, tentLinearDKOObs_dirac] at hc0 hc1
    norm_num at hc0 hc1
    intro i
    fin_cases i
    · exact hc0
    · exact hc1
  have hUnit := isUnit_dkoGramMatrix (denseDiscreteRandomMeasure ℝ).law hli
  exact ⟨h, inferInstance, isContinuousDenseRandomMeasure_denseDiscreteRandomMeasure ℝ, hli,
    hUnit, matrixFrobeniusCond_pos_of_isUnit (by decide) hUnit,
    tendsto_dkoDMDMatrix_infinitePi_of_openPos RandomDynamicalSystem.uniformRandomWalkRDS 1
      (denseDiscreteRandomMeasure ℝ).law hli⟩

end Convergence

end Papers.arxiv_2504_11643
