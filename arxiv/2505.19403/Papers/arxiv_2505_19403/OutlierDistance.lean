module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Camille Mondon, Huong Thi Trinh, Anne
   Ruiz-Gazen, Christine Thomas-Agnan, "ICS for complex data with application to outlier
   detection for density data", arXiv:2505.19403 (v1), https://arxiv.org/abs/2505.19403.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_19403.WeightedCov
public import PaperLib.Statistics.Multivariate.MahalanobisCalibration
public import TauCeti.Probability.Quantile

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Truncated ICS Reconstruction, ICS Distances, and Outlier Detection

Formalizes truncated ICS reconstruction, squared and unsquared ICS distances, their generalized
Mahalanobis and Euclidean norm identities, affine and isometric invariance, and the quantile-based
outlier flagging procedure (`arXiv:2505.19403v1`, Section 3.1):

1. **Truncated reconstruction and ICS distance**: `truncatedReconstructionAt`,
   `truncatedReconstruction`, `icsDistSqAt`, `icsDistAt`, `icsDistSq`, and `icsDist`, with
   nonnegativity, monotonicity in `κ`, stabilization for `p ≤ κ`, and continuity/measurability.
2. **Norm identities and full-component Mahalanobis equality**: proving that `icsDistSqAt μ H κ x`
   equals the squared `S₁[X]`-Mahalanobis norm of the centered truncated reconstruction
   `truncatedReconstructionAt (S₁ X) hUnit μ H κ x - μ` (reducing to the ambient Euclidean norm
   when `S₁[X] = 1`), and equals `ProbabilityTheory.mahalanobisSq` /
   `ProbabilityTheory.mahalanobisDist` on `EuclideanSpace ℝ (Fin p)` when `p ≤ κ`.
3. **Affine and isometric invariance**: transporting an ICS eigenbasis under `Y = A ∘ X + b` via
   `adjointSymmEquiv A = (A.symm)†`, preserving the ICS spectrum, invariant coordinates, and ICS
   distances, alongside invariance under `φ : E ≃ₗᵢ[ℝ] F`.
4. **Outlier flagging and quantile cut-offs**: `IsICSOutlier`, `icsOutlierIndices`,
   `icsDistSqQuantile`, and `icsDistQuantile`, with monotonicity via
   `MeasureTheory.Measure.monotoneOn_quantile`, reference tail bounds, affine/isometric
   invariance, and equivalence with Mahalanobis threshold outliers and chi-squared Gaussian
   reference quantiles at `κ = p`.

## Main declarations

- `Papers.arxiv_2505_19403.truncatedReconstructionAt`, `truncatedReconstruction`
- `Papers.arxiv_2505_19403.icsDistSqAt`, `icsDistAt`, `icsDistSq`, `icsDist`
- `Papers.arxiv_2505_19403.inner_inv_truncatedReconstructionAt_sub`
- `Papers.arxiv_2505_19403.norm_metricChangeTransport_truncatedReconstructionAt_sub`
- `Papers.arxiv_2505_19403.norm_sq_truncatedReconstructionAt_one_sub`
- `Papers.arxiv_2505_19403.icsDistSqAt_eq_norm_sq_metricChangeTransport_of_le`
- `Papers.arxiv_2505_19403.posDef_euclideanOpMatrix_of_isICSSolution`
- `Papers.arxiv_2505_19403.icsDistSqAt_eq_mahalanobisSq`, `icsDistAt_eq_mahalanobisDist`
- `Papers.arxiv_2505_19403.adjointSymmEquiv`, `isICSSolution_affine_iff`, `icsDistSq_affine`
- `Papers.arxiv_2505_19403.icsDistSqAt_isometry`, `icsDistSq_isometry`
- `Papers.arxiv_2505_19403.IsICSOutlier`, `icsOutlierIndices`
- `Papers.arxiv_2505_19403.icsDistSqQuantile`, `icsDistQuantile`
- `Papers.arxiv_2505_19403.icsOutlierIndices_anti_quantile`
- `Papers.arxiv_2505_19403.measureReal_isICSOutlier_quantile_le`
- `Papers.arxiv_2505_19403.icsOutlierIndices_eq_mahalanobis`
- `Papers.arxiv_2505_19403.icsDistSqQuantile_multivariateGaussian_eq_chiSquared`

## Source correspondence

- `\label{sec-icsout}`: all declarations formalize the truncated ICS reconstruction, squared ICS
  distance, Mahalanobis identity, and quantile outlier cut-off of Section 3.1.

## Formalization Notes

In `\label{sec-icsout}`, the paper states that the ICS distance equals the Euclidean norm of the
`κ`-component reconstructed observation. For a general scatter operator `S₁[X]`, this equality
holds in the `S₁[X]`-Mahalanobis (whitened) norm `‖S₁[X]^{-1/2}(r - μ)‖` rather than the ambient
Euclidean norm `‖r - μ‖` (which coincides with it when `S₁[X] = 1`).
-/

public section

open MeasureTheory ProbabilityTheory InnerProductSpace TauCeti.Probability
open scoped RealInnerProductSpace InnerProductSpace Matrix

namespace Papers.arxiv_2505_19403

/-! ### 1. Truncated ICS Reconstruction and ICS Distances -/

section TruncatedDefinitions

variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section ReconstructionDef

variable [FiniteDimensional ℝ E]

/-- The truncated `κ`-component ICS reconstruction at `x ∈ E` relative to center `μ ∈ E`
and first-scatter operator `S₁X`: `μ + ∑_{j < κ} ⟪x - μ, H j⟫ • (S₁X (H j))`. -/
noncomputable def truncatedReconstructionAt {p : ℕ} (S₁X : E →L[ℝ] E) (hUnit : IsUnit S₁X)
    (μ : E) (H : Module.Basis (Fin p) ℝ E) (κ : ℕ) (x : E) : E :=
  μ + ∑ j : Fin p with j.val < κ,
    invariantCoordAt μ H j x • dualEigenbasis S₁X hUnit H j

theorem truncatedReconstructionAt_def {p : ℕ} (S₁X : E →L[ℝ] E) (hUnit : IsUnit S₁X)
    (μ : E) (H : Module.Basis (Fin p) ℝ E) (κ : ℕ) :
    truncatedReconstructionAt S₁X hUnit μ H κ = fun x ↦
      μ + ∑ j : Fin p with j.val < κ,
        invariantCoordAt μ H j x • dualEigenbasis S₁X hUnit H j := (rfl)

theorem truncatedReconstructionAt_eq_sum {p : ℕ} (S₁X : E →L[ℝ] E) (hUnit : IsUnit S₁X)
    (μ : E) (H : Module.Basis (Fin p) ℝ E) (κ : ℕ) (x : E) :
    truncatedReconstructionAt S₁X hUnit μ H κ x =
      μ + ∑ j : Fin p with j.val < κ,
        invariantCoordAt μ H j x • dualEigenbasis S₁X hUnit H j := (rfl)

@[simp, grind =]
theorem truncatedReconstructionAt_apply {p : ℕ} (S₁X : E →L[ℝ] E) (hUnit : IsUnit S₁X)
    (μ : E) (H : Module.Basis (Fin p) ℝ E) (κ : ℕ) (x : E) :
    truncatedReconstructionAt S₁X hUnit μ H κ x =
      μ + ∑ j : Fin p with j.val < κ, ⟪x - μ, H j⟫_ℝ • S₁X (H j) := by
  simp only [truncatedReconstructionAt_eq_sum, invariantCoordAt_apply, dualEigenbasis_apply]

theorem truncatedReconstructionAt_zero {p : ℕ} (S₁X : E →L[ℝ] E) (hUnit : IsUnit S₁X)
    (μ : E) (H : Module.Basis (Fin p) ℝ E) (x : E) :
    truncatedReconstructionAt S₁X hUnit μ H 0 x = μ := by
  simp

theorem truncatedReconstructionAt_eq_of_le {p : ℕ} (S₁X : E →L[ℝ] E) (hUnit : IsUnit S₁X)
    (μ : E) (H : Module.Basis (Fin p) ℝ E) {κ : ℕ} (hκ : p ≤ κ) (x : E) :
    truncatedReconstructionAt S₁X hUnit μ H κ x =
      μ + ∑ j : Fin p, invariantCoordAt μ H j x • dualEigenbasis S₁X hUnit H j := by
  rw [truncatedReconstructionAt_eq_sum]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp [lt_of_lt_of_le j.isLt hκ]

/-- Retaining `p ≤ κ` components of an ICS solution reconstructs `x` exactly. -/
theorem truncatedReconstructionAt_eq_self {p : ℕ} {S₁ S₂ : (Ω → E) → (E →L[ℝ] E)} {X : Ω → E}
    {H : Module.Basis (Fin p) ℝ E} {Λ : Fin p → ℝ}
    (hSymm : (S₁ X : E →ₗ[ℝ] E).IsSymmetric) (hICS : IsICSSolution S₁ S₂ X H Λ)
    (hUnit : IsUnit (S₁ X)) (μ : E) {κ : ℕ} (hκ : p ≤ κ) (x : E) :
    truncatedReconstructionAt (S₁ X) hUnit μ H κ x = x := by
  rw [truncatedReconstructionAt_eq_of_le (S₁ X) hUnit μ H hκ x]
  exact (prp_reconstruction_pointwise hSymm hICS hUnit μ x).symm

/-- The truncated `κ`-component ICS reconstruction random variable. -/
noncomputable def truncatedReconstruction [MeasurableSpace Ω] (P : Measure Ω) {p : ℕ}
    (S₁X : E →L[ℝ] E) (hUnit : IsUnit S₁X) (X : Ω → E)
    (H : Module.Basis (Fin p) ℝ E) (κ : ℕ) (ω : Ω) : E :=
  truncatedReconstructionAt S₁X hUnit (∫ t, X t ∂P) H κ (X ω)

theorem truncatedReconstruction_def [MeasurableSpace Ω] (P : Measure Ω) {p : ℕ}
    (S₁X : E →L[ℝ] E) (hUnit : IsUnit S₁X) (X : Ω → E)
    (H : Module.Basis (Fin p) ℝ E) (κ : ℕ) :
    truncatedReconstruction P S₁X hUnit X H κ =
      fun ω ↦ truncatedReconstructionAt S₁X hUnit (∫ t, X t ∂P) H κ (X ω) := (rfl)

theorem truncatedReconstruction_eq_at [MeasurableSpace Ω] (P : Measure Ω) {p : ℕ}
    (S₁X : E →L[ℝ] E) (hUnit : IsUnit S₁X) (X : Ω → E)
    (H : Module.Basis (Fin p) ℝ E) (κ : ℕ) (ω : Ω) :
    truncatedReconstruction P S₁X hUnit X H κ ω =
      truncatedReconstructionAt S₁X hUnit (∫ t, X t ∂P) H κ (X ω) := (rfl)

@[simp, grind =]
theorem truncatedReconstruction_apply [MeasurableSpace Ω] (P : Measure Ω) {p : ℕ}
    (S₁X : E →L[ℝ] E) (hUnit : IsUnit S₁X) (X : Ω → E)
    (H : Module.Basis (Fin p) ℝ E) (κ : ℕ) (ω : Ω) :
    truncatedReconstruction P S₁X hUnit X H κ ω =
      (∫ t, X t ∂P) + ∑ j : Fin p with j.val < κ,
        ⟪X ω - ∫ t, X t ∂P, H j⟫_ℝ • S₁X (H j) := by
  rw [truncatedReconstruction_eq_at, truncatedReconstructionAt_apply]

/-- Retaining `p ≤ κ` components recovers `X ω` pointwise. -/
theorem truncatedReconstruction_eq_self [MeasurableSpace Ω] (P : Measure Ω) {p : ℕ}
    {S₁ S₂ : (Ω → E) → (E →L[ℝ] E)} {X : Ω → E}
    {H : Module.Basis (Fin p) ℝ E} {Λ : Fin p → ℝ}
    (hSymm : (S₁ X : E →ₗ[ℝ] E).IsSymmetric) (hICS : IsICSSolution S₁ S₂ X H Λ)
    (hUnit : IsUnit (S₁ X)) {κ : ℕ} (hκ : p ≤ κ) (ω : Ω) :
    truncatedReconstruction P (S₁ X) hUnit X H κ ω = X ω :=
  truncatedReconstructionAt_eq_self hSymm hICS hUnit (∫ t, X t ∂P) hκ (X ω)

end ReconstructionDef

section DistanceDef

/-- The squared `κ`-component ICS distance `∑_{j < κ} ⟪x - μ, H j⟫^2`. -/
noncomputable def icsDistSqAt {p : ℕ} (μ : E) (H : Module.Basis (Fin p) ℝ E)
    (κ : ℕ) (x : E) : ℝ :=
  ∑ j : Fin p with j.val < κ, invariantCoordAt μ H j x ^ 2

theorem icsDistSqAt_def {p : ℕ} (μ : E) (H : Module.Basis (Fin p) ℝ E) (κ : ℕ) :
    icsDistSqAt μ H κ = fun x ↦ ∑ j : Fin p with j.val < κ, invariantCoordAt μ H j x ^ 2 :=
  (rfl)

theorem icsDistSqAt_eq_sum {p : ℕ} (μ : E) (H : Module.Basis (Fin p) ℝ E) (κ : ℕ) (x : E) :
    icsDistSqAt μ H κ x = ∑ j : Fin p with j.val < κ, invariantCoordAt μ H j x ^ 2 := (rfl)

@[simp, grind =]
theorem icsDistSqAt_apply {p : ℕ} (μ : E) (H : Module.Basis (Fin p) ℝ E) (κ : ℕ) (x : E) :
    icsDistSqAt μ H κ x = ∑ j : Fin p with j.val < κ, ⟪x - μ, H j⟫_ℝ ^ 2 := by
  simp only [icsDistSqAt_eq_sum, invariantCoordAt_apply]

/-- The `κ`-component ICS distance `√(icsDistSqAt μ H κ x)`. -/
noncomputable def icsDistAt {p : ℕ} (μ : E) (H : Module.Basis (Fin p) ℝ E)
    (κ : ℕ) (x : E) : ℝ :=
  Real.sqrt (icsDistSqAt μ H κ x)

theorem icsDistAt_def {p : ℕ} (μ : E) (H : Module.Basis (Fin p) ℝ E) (κ : ℕ) :
    icsDistAt μ H κ = fun x ↦ Real.sqrt (icsDistSqAt μ H κ x) := (rfl)

theorem icsDistAt_eq_sqrt {p : ℕ} (μ : E) (H : Module.Basis (Fin p) ℝ E) (κ : ℕ) (x : E) :
    icsDistAt μ H κ x = Real.sqrt (icsDistSqAt μ H κ x) := (rfl)

@[simp, grind =]
theorem icsDistAt_apply {p : ℕ} (μ : E) (H : Module.Basis (Fin p) ℝ E) (κ : ℕ) (x : E) :
    icsDistAt μ H κ x = Real.sqrt (∑ j : Fin p with j.val < κ, ⟪x - μ, H j⟫_ℝ ^ 2) := by
  rw [icsDistAt_eq_sqrt, icsDistSqAt_apply]

/-- The squared `κ`-component ICS distance random variable. -/
noncomputable def icsDistSq [MeasurableSpace Ω] (P : Measure Ω) {p : ℕ} (X : Ω → E)
    (H : Module.Basis (Fin p) ℝ E) (κ : ℕ) (ω : Ω) : ℝ :=
  icsDistSqAt (∫ t, X t ∂P) H κ (X ω)

theorem icsDistSq_def [MeasurableSpace Ω] (P : Measure Ω) {p : ℕ} (X : Ω → E)
    (H : Module.Basis (Fin p) ℝ E) (κ : ℕ) :
    icsDistSq P X H κ = fun ω ↦ icsDistSqAt (∫ t, X t ∂P) H κ (X ω) := (rfl)

theorem icsDistSq_eq_at [MeasurableSpace Ω] (P : Measure Ω) {p : ℕ} (X : Ω → E)
    (H : Module.Basis (Fin p) ℝ E) (κ : ℕ) (ω : Ω) :
    icsDistSq P X H κ ω = icsDistSqAt (∫ t, X t ∂P) H κ (X ω) := (rfl)

@[simp, grind =]
theorem icsDistSq_apply [MeasurableSpace Ω] (P : Measure Ω) {p : ℕ} (X : Ω → E)
    (H : Module.Basis (Fin p) ℝ E) (κ : ℕ) (ω : Ω) :
    icsDistSq P X H κ ω = ∑ j : Fin p with j.val < κ, ⟪X ω - ∫ t, X t ∂P, H j⟫_ℝ ^ 2 := by
  rw [icsDistSq_eq_at, icsDistSqAt_apply]

/-- The `κ`-component ICS distance random variable. -/
noncomputable def icsDist [MeasurableSpace Ω] (P : Measure Ω) {p : ℕ} (X : Ω → E)
    (H : Module.Basis (Fin p) ℝ E) (κ : ℕ) (ω : Ω) : ℝ :=
  icsDistAt (∫ t, X t ∂P) H κ (X ω)

theorem icsDist_def [MeasurableSpace Ω] (P : Measure Ω) {p : ℕ} (X : Ω → E)
    (H : Module.Basis (Fin p) ℝ E) (κ : ℕ) :
    icsDist P X H κ = fun ω ↦ icsDistAt (∫ t, X t ∂P) H κ (X ω) := (rfl)

theorem icsDist_eq_at [MeasurableSpace Ω] (P : Measure Ω) {p : ℕ} (X : Ω → E)
    (H : Module.Basis (Fin p) ℝ E) (κ : ℕ) (ω : Ω) :
    icsDist P X H κ ω = icsDistAt (∫ t, X t ∂P) H κ (X ω) := (rfl)

@[simp, grind =]
theorem icsDist_apply [MeasurableSpace Ω] (P : Measure Ω) {p : ℕ} (X : Ω → E)
    (H : Module.Basis (Fin p) ℝ E) (κ : ℕ) (ω : Ω) :
    icsDist P X H κ ω =
      Real.sqrt (∑ j : Fin p with j.val < κ, ⟪X ω - ∫ t, X t ∂P, H j⟫_ℝ ^ 2) := by
  rw [icsDist_eq_at, icsDistAt_apply]

theorem icsDist_eq_sqrt_icsDistSq [MeasurableSpace Ω] (P : Measure Ω) {p : ℕ} (X : Ω → E)
    (H : Module.Basis (Fin p) ℝ E) (κ : ℕ) (ω : Ω) :
    icsDist P X H κ ω = Real.sqrt (icsDistSq P X H κ ω) := (rfl)

theorem icsDistSqAt_nonneg {p : ℕ} (μ : E) (H : Module.Basis (Fin p) ℝ E) (κ : ℕ) (x : E) :
    0 ≤ icsDistSqAt μ H κ x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem icsDistAt_nonneg {p : ℕ} (μ : E) (H : Module.Basis (Fin p) ℝ E) (κ : ℕ) (x : E) :
    0 ≤ icsDistAt μ H κ x :=
  Real.sqrt_nonneg _

theorem sq_icsDistAt {p : ℕ} (μ : E) (H : Module.Basis (Fin p) ℝ E) (κ : ℕ) (x : E) :
    icsDistAt μ H κ x ^ 2 = icsDistSqAt μ H κ x :=
  Real.sq_sqrt (icsDistSqAt_nonneg μ H κ x)

theorem icsDistSqAt_zero {p : ℕ} (μ : E) (H : Module.Basis (Fin p) ℝ E) (x : E) :
    icsDistSqAt μ H 0 x = 0 := by simp

theorem icsDistSqAt_self {p : ℕ} (μ : E) (H : Module.Basis (Fin p) ℝ E) (κ : ℕ) :
    icsDistSqAt μ H κ μ = 0 := by simp

/-- Monotonicity of `icsDistSqAt` in the number of retained components `κ`. -/
theorem icsDistSqAt_mono {p : ℕ} (μ : E) (H : Module.Basis (Fin p) ℝ E)
    {κ₁ κ₂ : ℕ} (hκ : κ₁ ≤ κ₂) (x : E) :
    icsDistSqAt μ H κ₁ x ≤ icsDistSqAt μ H κ₂ x := by
  simp only [icsDistSqAt_eq_sum]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ sq_nonneg _)
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact lt_of_lt_of_le hj hκ

/-- Monotonicity of `icsDistAt` in the number of retained components `κ`. -/
theorem icsDistAt_mono {p : ℕ} (μ : E) (H : Module.Basis (Fin p) ℝ E)
    {κ₁ κ₂ : ℕ} (hκ : κ₁ ≤ κ₂) (x : E) :
    icsDistAt μ H κ₁ x ≤ icsDistAt μ H κ₂ x :=
  Real.sqrt_le_sqrt (icsDistSqAt_mono μ H hκ x)

/-- For `p ≤ κ`, `icsDistSqAt` equals the full sum over all `p` components. -/
theorem icsDistSqAt_eq_sum_univ {p : ℕ} (μ : E) (H : Module.Basis (Fin p) ℝ E)
    {κ : ℕ} (hκ : p ≤ κ) (x : E) :
    icsDistSqAt μ H κ x = ∑ j : Fin p, invariantCoordAt μ H j x ^ 2 := by
  rw [icsDistSqAt_eq_sum]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp [lt_of_lt_of_le j.isLt hκ]

/-- For `p ≤ κ`, `icsDistSqAt μ H κ x` stabilizes at `icsDistSqAt μ H p x`. -/
theorem icsDistSqAt_eq_of_le {p : ℕ} (μ : E) (H : Module.Basis (Fin p) ℝ E)
    {κ : ℕ} (hκ : p ≤ κ) (x : E) :
    icsDistSqAt μ H κ x = icsDistSqAt μ H p x := by
  rw [icsDistSqAt_eq_sum_univ μ H hκ x, icsDistSqAt_eq_sum_univ μ H le_rfl x]

/-- For `p ≤ κ`, `icsDistAt μ H κ x` stabilizes at `icsDistAt μ H p x`. -/
theorem icsDistAt_eq_of_le {p : ℕ} (μ : E) (H : Module.Basis (Fin p) ℝ E)
    {κ : ℕ} (hκ : p ≤ κ) (x : E) :
    icsDistAt μ H κ x = icsDistAt μ H p x := by
  rw [icsDistAt_eq_sqrt, icsDistSqAt_eq_of_le μ H hκ x, icsDistAt_eq_sqrt]

/-- For `p ≤ κ`, `icsDistSqAt μ H κ x = 0` iff `x = μ`. -/
theorem icsDistSqAt_eq_zero_iff {p : ℕ} (μ : E) (H : Module.Basis (Fin p) ℝ E)
    {κ : ℕ} (hκ : p ≤ κ) (x : E) :
    icsDistSqAt μ H κ x = 0 ↔ x = μ := by
  rw [icsDistSqAt_eq_sum_univ μ H hκ x]
  constructor
  · intro hsum
    have hzero : ∀ j ∈ Finset.univ, invariantCoordAt μ H j x ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum
    have hperp : ∀ j : Fin p, ⟪x - μ, H j⟫_ℝ = 0 := fun j ↦ by
      simpa [invariantCoordAt_apply] using sq_eq_zero_iff.mp (hzero j (Finset.mem_univ j))
    have hsub : x - μ = 0 := by
      refine ext_inner_right ℝ fun y ↦ ?_
      rw [inner_zero_left, ← H.sum_repr y, inner_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [real_inner_smul_right, hperp j, mul_zero]
    exact sub_eq_zero.mp hsub
  · rintro rfl; simp

theorem continuous_icsDistSqAt {p : ℕ} (μ : E) (H : Module.Basis (Fin p) ℝ E) (κ : ℕ) :
    Continuous (icsDistSqAt μ H κ) := by
  simp only [icsDistSqAt_def, invariantCoordAt_apply]
  fun_prop

theorem measurable_icsDistSqAt [MeasurableSpace E] [BorelSpace E] {p : ℕ}
    (μ : E) (H : Module.Basis (Fin p) ℝ E) (κ : ℕ) :
    Measurable (icsDistSqAt μ H κ) :=
  (continuous_icsDistSqAt μ H κ).measurable

theorem continuous_icsDistAt {p : ℕ} (μ : E) (H : Module.Basis (Fin p) ℝ E) (κ : ℕ) :
    Continuous (icsDistAt μ H κ) :=
  (continuous_icsDistSqAt μ H κ).sqrt

theorem measurable_icsDistAt [MeasurableSpace E] [BorelSpace E] {p : ℕ}
    (μ : E) (H : Module.Basis (Fin p) ℝ E) (κ : ℕ) :
    Measurable (icsDistAt μ H κ) :=
  (continuous_icsDistAt μ H κ).measurable

end DistanceDef

end TruncatedDefinitions

/-! ### 2. Norm Identities and Full-Component Mahalanobis Equality -/

section NormAndMahalanobis

section GeneralSpace

variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Generalized `S₁[X]`-Mahalanobis norm identity for truncated ICS reconstruction**:
`⟪S₁[X]⁻¹ (r_κ - μ), r_κ - μ⟫ = icsDistSqAt μ H κ x`. -/
theorem inner_inv_truncatedReconstructionAt_sub {p : ℕ}
    {S₁ S₂ : (Ω → E) → (E →L[ℝ] E)} {X : Ω → E}
    {H : Module.Basis (Fin p) ℝ E} {Λ : Fin p → ℝ}
    (hSymm : (S₁ X : E →ₗ[ℝ] E).IsSymmetric) (hICS : IsICSSolution S₁ S₂ X H Λ)
    (hUnit : IsUnit (S₁ X)) (μ : E) (κ : ℕ) (x : E) :
    ⟪((hUnit.unit⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E)
        (truncatedReconstructionAt (S₁ X) hUnit μ H κ x - μ),
      truncatedReconstructionAt (S₁ X) hUnit μ H κ x - μ⟫_ℝ =
      icsDistSqAt μ H κ x := by
  have hsub : truncatedReconstructionAt (S₁ X) hUnit μ H κ x - μ =
      ∑ j : Fin p with j.val < κ,
        invariantCoordAt μ H j x • dualEigenbasis (S₁ X) hUnit H j := by
    rw [truncatedReconstructionAt_eq_sum, add_sub_cancel_left]
  have hinv_dual : ∀ j : Fin p,
      ((hUnit.unit⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) (dualEigenbasis (S₁ X) hUnit H j) =
        H j := fun j ↦ by
    rw [dualEigenbasis_apply]
    change (((hUnit.unit⁻¹ : (E →L[ℝ] E)ˣ) * (hUnit.unit : (E →L[ℝ] E)ˣ) :
      (E →L[ℝ] E)ˣ) : E →L[ℝ] E) (H j) = H j
    rw [inv_mul_cancel, Units.val_one, one_apply_eq_self]
  rw [hsub, map_sum]
  simp only [map_smul, hinv_dual, sum_inner, real_inner_smul_left, inner_sum,
    real_inner_smul_right]
  rw [icsDistSqAt_eq_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  refine (Finset.sum_eq_single j ?_ fun hjn ↦ absurd hj hjn).trans ?_
  · intro j' _ hj'j
    rw [inner_basis_dualEigenbasis hSymm hICS hUnit j' j, ite_eq_right hj'j, mul_zero, mul_zero]
  · rw [inner_basis_dualEigenbasis hSymm hICS hUnit j j, ite_eq_left rfl, mul_one, sq]

/-- **Whitened Euclidean norm identity for truncated ICS reconstruction**:
`‖S₁[X]^{-1/2} (r_κ - μ)‖^2 = icsDistSqAt μ H κ x`. -/
theorem norm_metricChangeTransport_truncatedReconstructionAt_sub {p : ℕ}
    {S₁ S₂ : (Ω → E) → (E →L[ℝ] E)} {X : Ω → E}
    {H : Module.Basis (Fin p) ℝ E} {Λ : Fin p → ℝ}
    (hPos : (S₁ X).IsPositive) (hICS : IsICSSolution S₁ S₂ X H Λ)
    (hUnit : IsUnit (S₁ X)) (μ : E) (κ : ℕ) (x : E) :
    ‖(bilinOfCLM (S₁ X)).metricChangeTransport
        (truncatedReconstructionAt (S₁ X) hUnit μ H κ x - μ)‖ ^ 2 =
      icsDistSqAt μ H κ x := by
  let B : E →L[ℝ] E := (bilinOfCLM (S₁ X)).metricChangeTransport
  have hBsp : IsStrictlyPositive B :=
    ContinuousLinearMap.isStrictlyPositive_metricChangeTransport
      (isStrictlyPositive_continuousLinearMapOfBilin_bilinOfCLM hPos hUnit)
  have hBadj : B.adjoint = B := hBsp.isSelfAdjoint.adjoint_eq
  have hBB : B ∘L B = ((hUnit.unit⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) :=
    metricChangeTransport_bilinOfCLM_comp_self hPos hUnit
  let v := truncatedReconstructionAt (S₁ X) hUnit μ H κ x - μ
  calc ‖B v‖ ^ 2 = ⟪B v, B v⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
    _ = ⟪B.adjoint (B v), v⟫_ℝ := (ContinuousLinearMap.adjoint_inner_left B v (B v)).symm
    _ = ⟪(B ∘L B) v, v⟫_ℝ := by rw [hBadj]; rfl
    _ = ⟪((hUnit.unit⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) v, v⟫_ℝ := by rw [hBB]
    _ = icsDistSqAt μ H κ x :=
        inner_inv_truncatedReconstructionAt_sub hPos.isSymmetric hICS hUnit μ κ x

/-- Unsquared whitened norm identity:
`‖S₁[X]^{-1/2} (r_κ - μ)‖ = icsDistAt μ H κ x`. -/
theorem norm_metricChangeTransport_truncatedReconstructionAt_sub_eq_icsDistAt {p : ℕ}
    {S₁ S₂ : (Ω → E) → (E →L[ℝ] E)} {X : Ω → E}
    {H : Module.Basis (Fin p) ℝ E} {Λ : Fin p → ℝ}
    (hPos : (S₁ X).IsPositive) (hICS : IsICSSolution S₁ S₂ X H Λ)
    (hUnit : IsUnit (S₁ X)) (μ : E) (κ : ℕ) (x : E) :
    ‖(bilinOfCLM (S₁ X)).metricChangeTransport
        (truncatedReconstructionAt (S₁ X) hUnit μ H κ x - μ)‖ =
      icsDistAt μ H κ x := by
  rw [icsDistAt_eq_sqrt, ← norm_metricChangeTransport_truncatedReconstructionAt_sub
    hPos hICS hUnit μ κ x, Real.sqrt_sq (norm_nonneg _)]

/-- **Isotropic ambient specialization**: when `S₁[X] = 1` (whitened or isotropic `Cov[X] = I`),
the ambient squared Euclidean norm of `r_κ - μ` equals `icsDistSqAt μ H κ x`. -/
theorem norm_sq_truncatedReconstructionAt_one_sub {p : ℕ}
    {S₁ S₂ : (Ω → E) → (E →L[ℝ] E)} {X : Ω → E}
    {H : Module.Basis (Fin p) ℝ E} {Λ : Fin p → ℝ}
    (hS1 : S₁ X = 1) (hICS : IsICSSolution S₁ S₂ X H Λ)
    (hUnit : IsUnit (S₁ X)) (μ : E) (κ : ℕ) (x : E) :
    ‖truncatedReconstructionAt (S₁ X) hUnit μ H κ x - μ‖ ^ 2 = icsDistSqAt μ H κ x := by
  have hSymm : (S₁ X : E →ₗ[ℝ] E).IsSymmetric := by rw [hS1]; exact fun _ _ ↦ rfl
  have hinv_one : ((hUnit.unit⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) = 1 := by
    have hu : (hUnit.unit : E →L[ℝ] E) = 1 := by simp [hS1]
    have h1 : (hUnit.unit : (E →L[ℝ] E)ˣ) = 1 := Units.ext hu
    rw [h1, inv_one, Units.val_one]
  have h := inner_inv_truncatedReconstructionAt_sub hSymm hICS hUnit μ κ x
  rwa [hinv_one, one_apply_eq_self, real_inner_self_eq_norm_sq] at h

/-- Ambient Euclidean norm specialization for `S₁[X] = 1`: `‖r_κ - μ‖ = icsDistAt μ H κ x`. -/
theorem norm_truncatedReconstructionAt_one_sub {p : ℕ}
    {S₁ S₂ : (Ω → E) → (E →L[ℝ] E)} {X : Ω → E}
    {H : Module.Basis (Fin p) ℝ E} {Λ : Fin p → ℝ}
    (hS1 : S₁ X = 1) (hICS : IsICSSolution S₁ S₂ X H Λ)
    (hUnit : IsUnit (S₁ X)) (μ : E) (κ : ℕ) (x : E) :
    ‖truncatedReconstructionAt (S₁ X) hUnit μ H κ x - μ‖ = icsDistAt μ H κ x := by
  rw [icsDistAt_eq_sqrt, ← norm_sq_truncatedReconstructionAt_one_sub hS1 hICS hUnit μ κ x,
    Real.sqrt_sq (norm_nonneg _)]

/-- **Full-component identity (`p ≤ κ`) on general Euclidean spaces**:
`icsDistSqAt μ H κ x = ⟪S₁[X]⁻¹ (x - μ), x - μ⟫`. -/
theorem icsDistSqAt_eq_inner_inv_of_le {p : ℕ}
    {S₁ S₂ : (Ω → E) → (E →L[ℝ] E)} {X : Ω → E}
    {H : Module.Basis (Fin p) ℝ E} {Λ : Fin p → ℝ}
    (hSymm : (S₁ X : E →ₗ[ℝ] E).IsSymmetric) (hICS : IsICSSolution S₁ S₂ X H Λ)
    (hUnit : IsUnit (S₁ X)) (μ : E) {κ : ℕ} (hκ : p ≤ κ) (x : E) :
    icsDistSqAt μ H κ x =
      ⟪((hUnit.unit⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) (x - μ), x - μ⟫_ℝ := by
  have h := inner_inv_truncatedReconstructionAt_sub hSymm hICS hUnit μ κ x
  rw [truncatedReconstructionAt_eq_self hSymm hICS hUnit μ hκ x] at h
  exact h.symm

/-- **Full-component whitened norm identity (`p ≤ κ`) on general Euclidean spaces**:
`icsDistSqAt μ H κ x = ‖S₁[X]^{-1/2} (x - μ)‖^2`. -/
theorem icsDistSqAt_eq_norm_sq_metricChangeTransport_of_le {p : ℕ}
    {S₁ S₂ : (Ω → E) → (E →L[ℝ] E)} {X : Ω → E}
    {H : Module.Basis (Fin p) ℝ E} {Λ : Fin p → ℝ}
    (hPos : (S₁ X).IsPositive) (hICS : IsICSSolution S₁ S₂ X H Λ)
    (μ : E) {κ : ℕ} (hκ : p ≤ κ) (x : E) :
    icsDistSqAt μ H κ x =
      ‖(bilinOfCLM (S₁ X)).metricChangeTransport (x - μ)‖ ^ 2 := by
  have hUnit := isUnit_of_isICSSolution hICS
  have h := norm_metricChangeTransport_truncatedReconstructionAt_sub hPos hICS hUnit μ κ x
  rw [truncatedReconstructionAt_eq_self hPos.isSymmetric hICS hUnit μ hκ x] at h
  exact h.symm

theorem icsDistAt_eq_norm_metricChangeTransport_of_le {p : ℕ}
    {S₁ S₂ : (Ω → E) → (E →L[ℝ] E)} {X : Ω → E}
    {H : Module.Basis (Fin p) ℝ E} {Λ : Fin p → ℝ}
    (hPos : (S₁ X).IsPositive) (hICS : IsICSSolution S₁ S₂ X H Λ)
    (μ : E) {κ : ℕ} (hκ : p ≤ κ) (x : E) :
    icsDistAt μ H κ x =
      ‖(bilinOfCLM (S₁ X)).metricChangeTransport (x - μ)‖ := by
  rw [icsDistAt_eq_sqrt, icsDistSqAt_eq_norm_sq_metricChangeTransport_of_le hPos hICS μ hκ x,
    Real.sqrt_sq (norm_nonneg _)]

end GeneralSpace

section EuclideanMahalanobis

variable {Ω : Type*}

private theorem isSymmetric_of_posDef_euclideanOpMatrix {p : ℕ}
    {T : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)}
    (hM : (euclideanOpMatrix T).PosDef) :
    (T : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin p)).IsSymmetric := by
  have hadj : T.adjoint = T := by
    rw [← toEuclideanCLM_euclideanOpMatrix T, ← ContinuousLinearMap.star_eq_adjoint,
      ← map_star, Matrix.star_eq_conjTranspose, hM.isHermitian.eq]
  intro u v
  calc ⟪T u, v⟫_ℝ = ⟪u, T.adjoint v⟫_ℝ := (ContinuousLinearMap.adjoint_inner_right T u v).symm
    _ = ⟪u, T v⟫_ℝ := by rw [hadj]

/-- Any ICS solution with symmetric `S₁[X]` on `EuclideanSpace ℝ (Fin p)` has positive-definite
matrix `euclideanOpMatrix (S₁ X)`. -/
theorem posDef_euclideanOpMatrix_of_isICSSolution {p : ℕ}
    {S₁ S₂ : (Ω → EuclideanSpace ℝ (Fin p)) →
      (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p))}
    {X : Ω → EuclideanSpace ℝ (Fin p)}
    {H : Module.Basis (Fin p) ℝ (EuclideanSpace ℝ (Fin p))} {Λ : Fin p → ℝ}
    (hSymm : (S₁ X : EuclideanSpace ℝ (Fin p) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin p)).IsSymmetric)
    (hICS : IsICSSolution S₁ S₂ X H Λ) :
    (euclideanOpMatrix (S₁ X)).PosDef := by
  have hHerm : (euclideanOpMatrix (S₁ X)).IsHermitian := by
    ext i j
    rw [Matrix.conjTranspose_apply, star_trivial, euclideanOpMatrix_apply,
      euclideanOpMatrix_apply, real_inner_comm]
    exact hSymm (EuclideanSpace.basisFun (Fin p) ℝ i) (EuclideanSpace.basisFun (Fin p) ℝ j)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  let v : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 x
  have hv : v ≠ 0 := fun h0 ↦ hx (congrArg WithLp.ofLp h0)
  have hinner : ⟪v, S₁ X v⟫_ℝ = star x ⬝ᵥ (euclideanOpMatrix (S₁ X) *ᵥ x) := by
    conv_lhs => rw [← toEuclideanCLM_euclideanOpMatrix (S₁ X), Matrix.inner_toEuclideanCLM]
    simp [v, star_trivial]
  rw [← hinner, real_inner_comm]
  exact inner_S1_self_pos_of_isICSSolution hICS hv

private theorem euclidean_inv_apply_eq_matrix_inv {p : ℕ}
    {T : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)}
    (hUnit : IsUnit T) (v : EuclideanSpace ℝ (Fin p)) :
    ((hUnit.unit⁻¹ :
      (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p))ˣ) :
        EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)) v =
      (euclideanOpMatrix T)⁻¹.toEuclideanLin v := by
  let e := (Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ))
  let M := euclideanOpMatrix T
  have hM : IsUnit M := by
    dsimp [M]
    rw [euclideanOpMatrix_def]
    exact hUnit.map e.symm
  have hMdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hRM : T * e M⁻¹ = 1 := by
    calc T * e M⁻¹ = e M * e M⁻¹ := by rw [toEuclideanCLM_euclideanOpMatrix]
      _ = e (M * M⁻¹) := (map_mul e M M⁻¹).symm
      _ = e 1 := by rw [Matrix.mul_nonsing_inv M hMdet]
      _ = 1 := map_one e
  have hinv_eq : e M⁻¹ = ((hUnit.unit⁻¹ :
      (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p))ˣ) :
        EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)) := by
    calc e M⁻¹ = ((hUnit.unit⁻¹ * hUnit.unit : _ˣ) : _ →L[ℝ] _) * e M⁻¹ := by
          rw [inv_mul_cancel, Units.val_one, one_mul]
      _ = ((hUnit.unit⁻¹ : _ˣ) : _ →L[ℝ] _) * (T * e M⁻¹) := by
          rw [Units.val_mul, mul_assoc]; rfl
      _ = ((hUnit.unit⁻¹ : _ˣ) : _ →L[ℝ] _) := by rw [hRM, mul_one]
  rw [← hinv_eq, Matrix.toEuclideanCLM_apply]

/-- **Full-component ICS squared distance equals squared Mahalanobis distance (`p ≤ κ`)**. -/
theorem icsDistSqAt_eq_mahalanobisSq_of_le {p : ℕ}
    {S₁ S₂ : (Ω → EuclideanSpace ℝ (Fin p)) →
      (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p))}
    {X : Ω → EuclideanSpace ℝ (Fin p)}
    {H : Module.Basis (Fin p) ℝ (EuclideanSpace ℝ (Fin p))} {Λ : Fin p → ℝ}
    (hM₁ : (euclideanOpMatrix (S₁ X)).PosDef) (hICS : IsICSSolution S₁ S₂ X H Λ)
    (μ : EuclideanSpace ℝ (Fin p)) {κ : ℕ} (hκ : p ≤ κ)
    (x : EuclideanSpace ℝ (Fin p)) :
    icsDistSqAt μ H κ x = ProbabilityTheory.mahalanobisSq μ (euclideanOpMatrix (S₁ X)) x := by
  have hSymm := isSymmetric_of_posDef_euclideanOpMatrix hM₁
  have hUnit := isUnit_of_isICSSolution hICS
  rw [icsDistSqAt_eq_inner_inv_of_le hSymm hICS hUnit μ hκ x,
    euclidean_inv_apply_eq_matrix_inv hUnit, real_inner_comm,
    ProbabilityTheory.mahalanobisSq_def]

/-- **Full-component ICS squared distance equals squared Mahalanobis distance (`κ = p`)**. -/
theorem icsDistSqAt_eq_mahalanobisSq {p : ℕ}
    {S₁ S₂ : (Ω → EuclideanSpace ℝ (Fin p)) →
      (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p))}
    {X : Ω → EuclideanSpace ℝ (Fin p)}
    {H : Module.Basis (Fin p) ℝ (EuclideanSpace ℝ (Fin p))} {Λ : Fin p → ℝ}
    (hM₁ : (euclideanOpMatrix (S₁ X)).PosDef) (hICS : IsICSSolution S₁ S₂ X H Λ)
    (μ x : EuclideanSpace ℝ (Fin p)) :
    icsDistSqAt μ H p x = ProbabilityTheory.mahalanobisSq μ (euclideanOpMatrix (S₁ X)) x :=
  icsDistSqAt_eq_mahalanobisSq_of_le hM₁ hICS μ le_rfl x

/-- **Full-component ICS distance equals Mahalanobis distance (`p ≤ κ`)**. -/
theorem icsDistAt_eq_mahalanobisDist_of_le {p : ℕ}
    {S₁ S₂ : (Ω → EuclideanSpace ℝ (Fin p)) →
      (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p))}
    {X : Ω → EuclideanSpace ℝ (Fin p)}
    {H : Module.Basis (Fin p) ℝ (EuclideanSpace ℝ (Fin p))} {Λ : Fin p → ℝ}
    (hM₁ : (euclideanOpMatrix (S₁ X)).PosDef) (hICS : IsICSSolution S₁ S₂ X H Λ)
    (μ : EuclideanSpace ℝ (Fin p)) {κ : ℕ} (hκ : p ≤ κ)
    (x : EuclideanSpace ℝ (Fin p)) :
    icsDistAt μ H κ x = ProbabilityTheory.mahalanobisDist (euclideanOpMatrix (S₁ X)) μ x := by
  rw [icsDistAt_eq_sqrt, ProbabilityTheory.mahalanobisDist_eq_sqrt_mahalanobisSq,
    icsDistSqAt_eq_mahalanobisSq_of_le hM₁ hICS μ hκ x]

/-- **Full-component ICS distance equals Mahalanobis distance (`κ = p`)**. -/
theorem icsDistAt_eq_mahalanobisDist {p : ℕ}
    {S₁ S₂ : (Ω → EuclideanSpace ℝ (Fin p)) →
      (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p))}
    {X : Ω → EuclideanSpace ℝ (Fin p)}
    {H : Module.Basis (Fin p) ℝ (EuclideanSpace ℝ (Fin p))} {Λ : Fin p → ℝ}
    (hM₁ : (euclideanOpMatrix (S₁ X)).PosDef) (hICS : IsICSSolution S₁ S₂ X H Λ)
    (μ x : EuclideanSpace ℝ (Fin p)) :
    icsDistAt μ H p x = ProbabilityTheory.mahalanobisDist (euclideanOpMatrix (S₁ X)) μ x :=
  icsDistAt_eq_mahalanobisDist_of_le hM₁ hICS μ le_rfl x

end EuclideanMahalanobis

end NormAndMahalanobis

/-! ### 3. Affine and Isometric Invariance of ICS Coordinates and Distances -/

section AffineAndIsometricInvariance

section AffineTransport

variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The dual continuous linear equivalence `(A.symm)† : E ≃L[ℝ] E` transporting an ICS eigenbasis
under an invertible continuous affine transformation `X ↦ A ∘ X + b`. -/
noncomputable def adjointSymmEquiv (A : E ≃L[ℝ] E) : E ≃L[ℝ] E where
  toLinearMap := ((A.symm : E →L[ℝ] E).adjoint : E →ₗ[ℝ] E)
  invFun := (A : E →L[ℝ] E).adjoint
  left_inv x := by
    change ((A : E →L[ℝ] E).adjoint ∘L (A.symm : E →L[ℝ] E).adjoint) x = x
    rw [← ContinuousLinearMap.adjoint_comp]
    have hcomp : (A.symm : E →L[ℝ] E) ∘L (A : E →L[ℝ] E) = 1 := by ext y; simp
    rw [hcomp, ← ContinuousLinearMap.star_eq_adjoint, star_one, one_apply_eq_self]
  right_inv x := by
    change ((A.symm : E →L[ℝ] E).adjoint ∘L (A : E →L[ℝ] E).adjoint) x = x
    rw [← ContinuousLinearMap.adjoint_comp]
    have hcomp : (A : E →L[ℝ] E) ∘L (A.symm : E →L[ℝ] E) = 1 := by ext y; simp
    rw [hcomp, ← ContinuousLinearMap.star_eq_adjoint, star_one, one_apply_eq_self]
  continuous_toFun := (A.symm : E →L[ℝ] E).adjoint.continuous
  continuous_invFun := (A : E →L[ℝ] E).adjoint.continuous

theorem adjointSymmEquiv_def (A : E ≃L[ℝ] E) :
    (adjointSymmEquiv A : E →L[ℝ] E) = (A.symm : E →L[ℝ] E).adjoint := (rfl)

@[simp, grind =]
theorem adjointSymmEquiv_apply (A : E ≃L[ℝ] E) (v : E) :
    adjointSymmEquiv A v = (A.symm : E →L[ℝ] E).adjoint v := (rfl)

@[simp, grind =]
theorem adjointSymmEquiv_symm_apply (A : E ≃L[ℝ] E) (v : E) :
    (adjointSymmEquiv A).symm v = (A : E →L[ℝ] E).adjoint v := (rfl)

/-- **Affine invariance of ICS solutions**: `(H.map (adjointSymmEquiv A).toLinearEquiv, Λ)` solves
`ICS(A ∘ X + b, S₁, S₂)` iff `(H, Λ)` solves `ICS(X, S₁, S₂)`. -/
theorem isICSSolution_affine_iff [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {Eset : Set (Ω → E)} {S₁ S₂ : (Ω → E) → (E →L[ℝ] E)}
    (hS₁ : IsScatterOperator P Eset S₁) (hS₂ : IsScatterOperator P Eset S₂)
    {X : Ω → E} (hX : X ∈ Eset) (A : E ≃L[ℝ] E) (b : E)
    {p : ℕ} (H : Module.Basis (Fin p) ℝ E) (Λ : Fin p → ℝ) :
    IsICSSolution S₁ S₂ (fun ω ↦ A (X ω) + b)
        (H.map (adjointSymmEquiv A).toLinearEquiv) Λ ↔
      IsICSSolution S₁ S₂ X H Λ := by
  have hinner : ∀ (S : (Ω → E) → (E →L[ℝ] E)), IsScatterOperator P Eset S →
      ∀ j j' : Fin p,
        ⟪S (fun ω ↦ A (X ω) + b) (H.map (adjointSymmEquiv A).toLinearEquiv j),
          H.map (adjointSymmEquiv A).toLinearEquiv j'⟫_ℝ = ⟪S X (H j), H j'⟫_ℝ := by
    intro S hS j j'
    rw [hS.affine hX A b, Module.Basis.map_apply, Module.Basis.map_apply]
    change ⟪A (S X ((A : E →L[ℝ] E).adjoint (adjointSymmEquiv A (H j)))),
      (A.symm : E →L[ℝ] E).adjoint (H j')⟫_ℝ = ⟪S X (H j), H j'⟫_ℝ
    rw [← adjointSymmEquiv_symm_apply A, (adjointSymmEquiv A).symm_apply_apply (H j),
      ContinuousLinearMap.adjoint_inner_right]
    simp
  simp only [isICSSolution_iff, hinner S₁ hS₁, hinner S₂ hS₂]

theorem invariantCoordAt_affine (A : E ≃L[ℝ] E) (b μ : E)
    {p : ℕ} (H : Module.Basis (Fin p) ℝ E) (j : Fin p) (x : E) :
    invariantCoordAt (A μ + b) (H.map (adjointSymmEquiv A).toLinearEquiv) j (A x + b) =
      invariantCoordAt μ H j x := by
  rw [invariantCoordAt_apply, invariantCoordAt_apply, Module.Basis.map_apply]
  have hsub : (A x + b) - (A μ + b) = A (x - μ) := by rw [map_sub]; abel
  change ⟪(A x + b) - (A μ + b), (A.symm : E →L[ℝ] E).adjoint (H j)⟫_ℝ = ⟪x - μ, H j⟫_ℝ
  rw [hsub, ContinuousLinearMap.adjoint_inner_right]
  simp

theorem invariantCoord_affine [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → E} (hInt : Integrable X P) (A : E ≃L[ℝ] E) (b : E)
    {p : ℕ} (H : Module.Basis (Fin p) ℝ E) (j : Fin p) (ω : Ω) :
    invariantCoord P (fun ω' ↦ A (X ω') + b)
        (H.map (adjointSymmEquiv A).toLinearEquiv) j ω =
      invariantCoord P X H j ω := by
  have hmean : ∫ t, A (X t) + b ∂P = A (∫ t, X t ∂P) + b := by
    simpa using integral_affine hInt (A : E →L[ℝ] E) b
  rw [invariantCoord_apply, invariantCoord_apply, hmean]
  simpa only [invariantCoordAt_apply] using invariantCoordAt_affine A b (∫ t, X t ∂P) H j (X ω)

theorem icsDistSqAt_affine (A : E ≃L[ℝ] E) (b μ : E)
    {p : ℕ} (H : Module.Basis (Fin p) ℝ E) (κ : ℕ) (x : E) :
    icsDistSqAt (A μ + b) (H.map (adjointSymmEquiv A).toLinearEquiv) κ (A x + b) =
      icsDistSqAt μ H κ x := by
  simp only [icsDistSqAt_eq_sum, invariantCoordAt_affine]

theorem icsDistAt_affine (A : E ≃L[ℝ] E) (b μ : E)
    {p : ℕ} (H : Module.Basis (Fin p) ℝ E) (κ : ℕ) (x : E) :
    icsDistAt (A μ + b) (H.map (adjointSymmEquiv A).toLinearEquiv) κ (A x + b) =
      icsDistAt μ H κ x := by
  rw [icsDistAt_eq_sqrt, icsDistSqAt_affine, icsDistAt_eq_sqrt]

/-- **Affine invariance of the squared ICS distance random variable**. -/
theorem icsDistSq_affine [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → E} (hInt : Integrable X P) (A : E ≃L[ℝ] E) (b : E)
    {p : ℕ} (H : Module.Basis (Fin p) ℝ E) (κ : ℕ) (ω : Ω) :
    icsDistSq P (fun ω' ↦ A (X ω') + b)
        (H.map (adjointSymmEquiv A).toLinearEquiv) κ ω =
      icsDistSq P X H κ ω := by
  have hmean : ∫ t, A (X t) + b ∂P = A (∫ t, X t ∂P) + b := by
    simpa using integral_affine hInt (A : E →L[ℝ] E) b
  rw [icsDistSq_eq_at, icsDistSq_eq_at, hmean, icsDistSqAt_affine]

/-- **Affine invariance of the ICS distance random variable**. -/
theorem icsDist_affine [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → E} (hInt : Integrable X P) (A : E ≃L[ℝ] E) (b : E)
    {p : ℕ} (H : Module.Basis (Fin p) ℝ E) (κ : ℕ) (ω : Ω) :
    icsDist P (fun ω' ↦ A (X ω') + b)
        (H.map (adjointSymmEquiv A).toLinearEquiv) κ ω =
      icsDist P X H κ ω := by
  rw [icsDist_eq_sqrt_icsDistSq, icsDistSq_affine hInt A b H κ ω, ← icsDist_eq_sqrt_icsDistSq]

end AffineTransport

section IsometricInvariance

variable {Ω E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem invariantCoordAt_isometry (φ : E ≃ₗᵢ[ℝ] F) (μ : E)
    {p : ℕ} (H : Module.Basis (Fin p) ℝ E) (j : Fin p) (x : E) :
    invariantCoordAt (φ μ) (H.map φ.toLinearEquiv) j (φ x) = invariantCoordAt μ H j x := by
  rw [invariantCoordAt_apply, invariantCoordAt_apply, Module.Basis.map_apply, ← φ.map_sub]
  exact φ.inner_map_map (x - μ) (H j)

theorem invariantCoord_isometry [MeasurableSpace Ω] {P : Measure Ω}
    [CompleteSpace E] [CompleteSpace F] (φ : E ≃ₗᵢ[ℝ] F)
    {X : Ω → E} (hInt : Integrable X P) {p : ℕ} (H : Module.Basis (Fin p) ℝ E)
    (j : Fin p) (ω : Ω) :
    invariantCoord P (fun ω' ↦ φ (X ω')) (H.map φ.toLinearEquiv) j ω =
      invariantCoord P X H j ω := by
  have hmean : ∫ t, φ (X t) ∂P = φ (∫ t, X t ∂P) :=
    (φ : E →L[ℝ] F).integral_comp_comm hInt
  rw [invariantCoord_apply, invariantCoord_apply, hmean]
  simpa only [invariantCoordAt_apply] using
    invariantCoordAt_isometry φ (∫ t, X t ∂P) H j (X ω)

theorem icsDistSqAt_isometry (φ : E ≃ₗᵢ[ℝ] F) (μ : E)
    {p : ℕ} (H : Module.Basis (Fin p) ℝ E) (κ : ℕ) (x : E) :
    icsDistSqAt (φ μ) (H.map φ.toLinearEquiv) κ (φ x) = icsDistSqAt μ H κ x := by
  simp only [icsDistSqAt_eq_sum, invariantCoordAt_isometry]

theorem icsDistAt_isometry (φ : E ≃ₗᵢ[ℝ] F) (μ : E)
    {p : ℕ} (H : Module.Basis (Fin p) ℝ E) (κ : ℕ) (x : E) :
    icsDistAt (φ μ) (H.map φ.toLinearEquiv) κ (φ x) = icsDistAt μ H κ x := by
  rw [icsDistAt_eq_sqrt, icsDistSqAt_isometry, icsDistAt_eq_sqrt]

theorem icsDistSq_isometry [MeasurableSpace Ω] {P : Measure Ω}
    [CompleteSpace E] [CompleteSpace F] (φ : E ≃ₗᵢ[ℝ] F)
    {X : Ω → E} (hInt : Integrable X P) {p : ℕ} (H : Module.Basis (Fin p) ℝ E)
    (κ : ℕ) (ω : Ω) :
    icsDistSq P (fun ω' ↦ φ (X ω')) (H.map φ.toLinearEquiv) κ ω = icsDistSq P X H κ ω := by
  have hmean : ∫ t, φ (X t) ∂P = φ (∫ t, X t ∂P) :=
    (φ : E →L[ℝ] F).integral_comp_comm hInt
  rw [icsDistSq_eq_at, hmean, icsDistSqAt_isometry, ← icsDistSq_eq_at]

theorem icsDist_isometry [MeasurableSpace Ω] {P : Measure Ω}
    [CompleteSpace E] [CompleteSpace F] (φ : E ≃ₗᵢ[ℝ] F)
    {X : Ω → E} (hInt : Integrable X P) {p : ℕ} (H : Module.Basis (Fin p) ℝ E)
    (κ : ℕ) (ω : Ω) :
    icsDist P (fun ω' ↦ φ (X ω')) (H.map φ.toLinearEquiv) κ ω = icsDist P X H κ ω := by
  rw [icsDist_eq_sqrt_icsDistSq, icsDistSq_isometry φ hInt H κ ω, ← icsDist_eq_sqrt_icsDistSq]

end IsometricInvariance

end AffineAndIsometricInvariance

/-! ### 4. Outlier Flagging Rule and Quantile Cut-Off -/

section OutlierFlagging

section PredicatesAndIndices

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pointwise outlier predicate at squared cut-off `cutoff`. -/
def IsICSOutlier {p : ℕ} (μ : E) (H : Module.Basis (Fin p) ℝ E) (κ : ℕ)
    (cutoff : ℝ) (x : E) : Prop :=
  cutoff < icsDistSqAt μ H κ x

theorem isICSOutlier_def {p : ℕ} (μ : E) (H : Module.Basis (Fin p) ℝ E) (κ : ℕ)
    (cutoff : ℝ) (x : E) :
    IsICSOutlier μ H κ cutoff x ↔ cutoff < icsDistSqAt μ H κ x := Iff.rfl

@[simp, grind =]
theorem isICSOutlier_iff {p : ℕ} (μ : E) (H : Module.Basis (Fin p) ℝ E) (κ : ℕ)
    (cutoff : ℝ) (x : E) :
    IsICSOutlier μ H κ cutoff x ↔
      cutoff < ∑ j : Fin p with j.val < κ, ⟪x - μ, H j⟫_ℝ ^ 2 := by
  simp only [isICSOutlier_def, icsDistSqAt_apply]

theorem isICSOutlier_sq_iff_lt_icsDistAt {p : ℕ} (μ : E) (H : Module.Basis (Fin p) ℝ E)
    (κ : ℕ) {c : ℝ} (hc : 0 ≤ c) (x : E) :
    IsICSOutlier μ H κ (c ^ 2) x ↔ c < icsDistAt μ H κ x := by
  rw [isICSOutlier_def, icsDistAt_eq_sqrt, Real.lt_sqrt hc]

/-- The finite set of flagged outlier indices in an `n`-sample `X : Fin n → E`. -/
noncomputable def icsOutlierIndices {n p : ℕ} (X : Fin n → E) (μ : E)
    (H : Module.Basis (Fin p) ℝ E) (κ : ℕ) (cutoff : ℝ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i ↦ cutoff < icsDistSqAt μ H κ (X i)

theorem mem_icsOutlierIndices_iff_isICSOutlier {n p : ℕ} (X : Fin n → E) (μ : E)
    (H : Module.Basis (Fin p) ℝ E) (κ : ℕ) (cutoff : ℝ) (i : Fin n) :
    i ∈ icsOutlierIndices X μ H κ cutoff ↔ IsICSOutlier μ H κ cutoff (X i) := by
  classical
  simp only [icsOutlierIndices, Finset.mem_filter, Finset.mem_univ, true_and, isICSOutlier_def]

@[simp, grind =]
theorem mem_icsOutlierIndices_iff {n p : ℕ} (X : Fin n → E) (μ : E)
    (H : Module.Basis (Fin p) ℝ E) (κ : ℕ) (cutoff : ℝ) (i : Fin n) :
    i ∈ icsOutlierIndices X μ H κ cutoff ↔
      cutoff < ∑ j : Fin p with j.val < κ, ⟪X i - μ, H j⟫_ℝ ^ 2 := by
  rw [mem_icsOutlierIndices_iff_isICSOutlier, isICSOutlier_iff]

theorem IsICSOutlier.mono_cutoff {p : ℕ} {μ : E} {H : Module.Basis (Fin p) ℝ E} {κ : ℕ}
    {cutoff₁ cutoff₂ : ℝ} (hc : cutoff₁ ≤ cutoff₂) {x : E}
    (hx : IsICSOutlier μ H κ cutoff₂ x) : IsICSOutlier μ H κ cutoff₁ x :=
  lt_of_le_of_lt hc hx

theorem icsOutlierIndices_anti_cutoff {n p : ℕ} (X : Fin n → E) (μ : E)
    (H : Module.Basis (Fin p) ℝ E) (κ : ℕ) {cutoff₁ cutoff₂ : ℝ} (hc : cutoff₁ ≤ cutoff₂) :
    icsOutlierIndices X μ H κ cutoff₂ ⊆ icsOutlierIndices X μ H κ cutoff₁ := by
  intro i hi
  rw [mem_icsOutlierIndices_iff_isICSOutlier] at hi ⊢
  exact hi.mono_cutoff hc

theorem IsICSOutlier.mono_dim {p : ℕ} {μ : E} {H : Module.Basis (Fin p) ℝ E}
    {κ₁ κ₂ : ℕ} (hκ : κ₁ ≤ κ₂) {cutoff : ℝ} {x : E}
    (hx : IsICSOutlier μ H κ₁ cutoff x) : IsICSOutlier μ H κ₂ cutoff x :=
  lt_of_lt_of_le hx (icsDistSqAt_mono μ H hκ x)

theorem icsOutlierIndices_mono_dim {n p : ℕ} (X : Fin n → E) (μ : E)
    (H : Module.Basis (Fin p) ℝ E) {κ₁ κ₂ : ℕ} (hκ : κ₁ ≤ κ₂) (cutoff : ℝ) :
    icsOutlierIndices X μ H κ₁ cutoff ⊆ icsOutlierIndices X μ H κ₂ cutoff := by
  intro i hi
  rw [mem_icsOutlierIndices_iff_isICSOutlier] at hi ⊢
  exact hi.mono_dim hκ

theorem isICSOutlier_affine [CompleteSpace E] (A : E ≃L[ℝ] E) (b μ : E)
    {p : ℕ} (H : Module.Basis (Fin p) ℝ E) (κ : ℕ) (cutoff : ℝ) (x : E) :
    IsICSOutlier (A μ + b) (H.map (adjointSymmEquiv A).toLinearEquiv) κ cutoff (A x + b) ↔
      IsICSOutlier μ H κ cutoff x := by
  simp only [isICSOutlier_def, icsDistSqAt_affine]

theorem icsOutlierIndices_affine [CompleteSpace E] {n p : ℕ} (X : Fin n → E)
    (A : E ≃L[ℝ] E) (b μ : E) (H : Module.Basis (Fin p) ℝ E) (κ : ℕ) (cutoff : ℝ) :
    icsOutlierIndices (fun i ↦ A (X i) + b) (A μ + b)
        (H.map (adjointSymmEquiv A).toLinearEquiv) κ cutoff =
      icsOutlierIndices X μ H κ cutoff := by
  ext i
  simp only [mem_icsOutlierIndices_iff_isICSOutlier, isICSOutlier_affine]

theorem isICSOutlier_isometry {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (φ : E ≃ₗᵢ[ℝ] F) (μ : E) {p : ℕ} (H : Module.Basis (Fin p) ℝ E)
    (κ : ℕ) (cutoff : ℝ) (x : E) :
    IsICSOutlier (φ μ) (H.map φ.toLinearEquiv) κ cutoff (φ x) ↔
      IsICSOutlier μ H κ cutoff x := by
  simp only [isICSOutlier_def, icsDistSqAt_isometry]

theorem icsOutlierIndices_isometry {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {n p : ℕ} (X : Fin n → E) (φ : E ≃ₗᵢ[ℝ] F) (μ : E)
    (H : Module.Basis (Fin p) ℝ E) (κ : ℕ) (cutoff : ℝ) :
    icsOutlierIndices (fun i ↦ φ (X i)) (φ μ) (H.map φ.toLinearEquiv) κ cutoff =
      icsOutlierIndices X μ H κ cutoff := by
  ext i
  simp only [mem_icsOutlierIndices_iff_isICSOutlier, isICSOutlier_isometry]

end PredicatesAndIndices

section QuantileCutoff

variable {Ω' E : Type*} [MeasurableSpace Ω'] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The `q`-quantile cut-off of the squared `κ`-component ICS distance under a reference
distribution `P_ref`. -/
noncomputable def icsDistSqQuantile (P_ref : Measure Ω') {p : ℕ} (μ_ref : E)
    (H_ref : Module.Basis (Fin p) ℝ E) (κ : ℕ) (X_ref : Ω' → E) (q : ℝ) : ℝ :=
  (P_ref.map (fun ω ↦ icsDistSqAt μ_ref H_ref κ (X_ref ω))).quantile q

theorem icsDistSqQuantile_def (P_ref : Measure Ω') {p : ℕ} (μ_ref : E)
    (H_ref : Module.Basis (Fin p) ℝ E) (κ : ℕ) (X_ref : Ω' → E) (q : ℝ) :
    icsDistSqQuantile P_ref μ_ref H_ref κ X_ref q =
      (P_ref.map (fun ω ↦ icsDistSqAt μ_ref H_ref κ (X_ref ω))).quantile q := (rfl)

/-- The `q`-quantile cut-off of the unsquared `κ`-component ICS distance under `P_ref`. -/
noncomputable def icsDistQuantile (P_ref : Measure Ω') {p : ℕ} (μ_ref : E)
    (H_ref : Module.Basis (Fin p) ℝ E) (κ : ℕ) (X_ref : Ω' → E) (q : ℝ) : ℝ :=
  (P_ref.map (fun ω ↦ icsDistAt μ_ref H_ref κ (X_ref ω))).quantile q

theorem icsDistQuantile_def (P_ref : Measure Ω') {p : ℕ} (μ_ref : E)
    (H_ref : Module.Basis (Fin p) ℝ E) (κ : ℕ) (X_ref : Ω' → E) (q : ℝ) :
    icsDistQuantile P_ref μ_ref H_ref κ X_ref q =
      (P_ref.map (fun ω ↦ icsDistAt μ_ref H_ref κ (X_ref ω))).quantile q := (rfl)

theorem icsDistSqQuantile_monotoneOn (P_ref : Measure Ω') {p : ℕ} (μ_ref : E)
    (H_ref : Module.Basis (Fin p) ℝ E) (κ : ℕ) (X_ref : Ω' → E) :
    MonotoneOn (icsDistSqQuantile P_ref μ_ref H_ref κ X_ref) (Set.Ioo 0 1) :=
  Measure.monotoneOn_quantile _

theorem icsDistQuantile_monotoneOn (P_ref : Measure Ω') {p : ℕ} (μ_ref : E)
    (H_ref : Module.Basis (Fin p) ℝ E) (κ : ℕ) (X_ref : Ω' → E) :
    MonotoneOn (icsDistQuantile P_ref μ_ref H_ref κ X_ref) (Set.Ioo 0 1) :=
  Measure.monotoneOn_quantile _

/-- Raising the quantile level `q ∈ (0, 1)` shrinks the flagged outlier index set. -/
theorem icsOutlierIndices_anti_quantile {n p : ℕ} (X : Fin n → E) (μ : E)
    (H : Module.Basis (Fin p) ℝ E) (κ : ℕ)
    (P_ref : Measure Ω') {p_ref : ℕ} (μ_ref : E)
    (H_ref : Module.Basis (Fin p_ref) ℝ E) (κ_ref : ℕ) (X_ref : Ω' → E)
    {q₁ q₂ : ℝ} (hq₁ : q₁ ∈ Set.Ioo 0 1) (hq₂ : q₂ ∈ Set.Ioo 0 1) (hq : q₁ ≤ q₂) :
    icsOutlierIndices X μ H κ (icsDistSqQuantile P_ref μ_ref H_ref κ_ref X_ref q₂) ⊆
      icsOutlierIndices X μ H κ (icsDistSqQuantile P_ref μ_ref H_ref κ_ref X_ref q₁) :=
  icsOutlierIndices_anti_cutoff X μ H κ
    (icsDistSqQuantile_monotoneOn P_ref μ_ref H_ref κ_ref X_ref hq₁ hq₂ hq)

theorem icsDistSqQuantile_nonneg [MeasurableSpace E] [BorelSpace E]
    (P_ref : Measure Ω') [IsProbabilityMeasure P_ref] {p : ℕ} (μ_ref : E)
    (H_ref : Module.Basis (Fin p) ℝ E) (κ : ℕ) {X_ref : Ω' → E}
    (hX : AEMeasurable X_ref P_ref) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    0 ≤ icsDistSqQuantile P_ref μ_ref H_ref κ X_ref q := by
  have hf : AEMeasurable (fun ω ↦ icsDistSqAt μ_ref H_ref κ (X_ref ω)) P_ref :=
    (measurable_icsDistSqAt μ_ref H_ref κ).comp_aemeasurable hX
  have hprob : IsProbabilityMeasure
      (P_ref.map (fun ω ↦ icsDistSqAt μ_ref H_ref κ (X_ref ω))) :=
    (Measure.isProbabilityMeasure_map_iff hf).2 inferInstance
  have hae : ∀ᵐ y ∂(P_ref.map (fun ω ↦ icsDistSqAt μ_ref H_ref κ (X_ref ω))), 0 ≤ y := by
    rw [ae_map_iff hf measurableSet_Ici]
    exact Filter.Eventually.of_forall fun ω ↦ icsDistSqAt_nonneg μ_ref H_ref κ (X_ref ω)
  exact Set.OrdConnected.quantile_mem Set.ordConnected_Ici hae hq0 hq1

/-- For `q ∈ (0, 1)`, the `q`-quantile of the unsquared ICS distance equals the square root of
the `q`-quantile of the squared ICS distance. -/
theorem icsDistQuantile_eq_sqrt_icsDistSqQuantile [MeasurableSpace E] [BorelSpace E]
    (P_ref : Measure Ω') [IsProbabilityMeasure P_ref] {p : ℕ} (μ_ref : E)
    (H_ref : Module.Basis (Fin p) ℝ E) (κ : ℕ) {X_ref : Ω' → E}
    (hX : AEMeasurable X_ref P_ref) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    icsDistQuantile P_ref μ_ref H_ref κ X_ref q =
      Real.sqrt (icsDistSqQuantile P_ref μ_ref H_ref κ X_ref q) := by
  set f : Ω' → ℝ := fun ω ↦ icsDistSqAt μ_ref H_ref κ (X_ref ω)
  have hf : AEMeasurable f P_ref := (measurable_icsDistSqAt μ_ref H_ref κ).comp_aemeasurable hX
  have hprob_f : IsProbabilityMeasure (P_ref.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf).2 inferInstance
  have hmap_sqrt : P_ref.map (fun ω ↦ icsDistAt μ_ref H_ref κ (X_ref ω)) =
      (P_ref.map f).map Real.sqrt := by
    have hsqrt_am : AEMeasurable Real.sqrt (P_ref.map f) :=
      Real.continuous_sqrt.measurable.aemeasurable
    exact (hsqrt_am.map_map_of_aemeasurable hf).symm
  have hq_sq_nn : 0 ≤ (P_ref.map f).quantile q :=
    icsDistSqQuantile_nonneg P_ref μ_ref H_ref κ hX hq0 hq1
  have hsqrt_nn : 0 ≤ Real.sqrt ((P_ref.map f).quantile q) := Real.sqrt_nonneg _
  have hiff : ∀ x : ℝ,
      icsDistQuantile P_ref μ_ref H_ref κ X_ref q ≤ x ↔
        Real.sqrt ((P_ref.map f).quantile q) ≤ x := by
    intro x
    rw [icsDistQuantile_def, hmap_sqrt, Measure.quantile_le_iff _ hq0 hq1]
    have hcdf := (P_ref.map f).cdf_map_const_mul_sqrt (s := 1) one_pos x
    simp only [one_mul, div_one] at hcdf
    rw [hcdf]
    by_cases hx : x < 0
    · simp only [hx, ↓reduceIte]
      exact ⟨fun h ↦ False.elim (not_lt_of_ge h hq0),
        fun h ↦ False.elim (not_le_of_gt hx (hsqrt_nn.trans h))⟩
    · simp only [hx, ↓reduceIte]
      have hx0 : 0 ≤ x := not_lt.mp hx
      rw [← Measure.quantile_le_iff (P_ref.map f) hq0 hq1]
      constructor
      · intro h
        calc Real.sqrt ((P_ref.map f).quantile q) ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt h
          _ = x := Real.sqrt_sq hx0
      · intro h
        calc (P_ref.map f).quantile q = Real.sqrt ((P_ref.map f).quantile q) ^ 2 :=
              (Real.sq_sqrt hq_sq_nn).symm
          _ ≤ x ^ 2 := sq_le_sq₀ hsqrt_nn hx0 |>.mpr h
  exact le_antisymm ((hiff _).mpr le_rfl) ((hiff _).mp le_rfl)

/-- Under the reference distribution `P_ref`, the probability of exceeding the `q`-quantile
cut-off is at most `1 - q` (e.g., `0.025` at `q = 0.975`). -/
theorem measureReal_isICSOutlier_quantile_le [MeasurableSpace E] [BorelSpace E]
    (P_ref : Measure Ω') [IsProbabilityMeasure P_ref] {p : ℕ} (μ_ref : E)
    (H_ref : Module.Basis (Fin p) ℝ E) (κ : ℕ) {X_ref : Ω' → E}
    (hX : AEMeasurable X_ref P_ref) {q : ℝ} (hq : q < 1) :
    P_ref.real {ω | IsICSOutlier μ_ref H_ref κ
        (icsDistSqQuantile P_ref μ_ref H_ref κ X_ref q) (X_ref ω)} ≤ 1 - q := by
  set f : Ω' → ℝ := fun ω ↦ icsDistSqAt μ_ref H_ref κ (X_ref ω)
  have hf : AEMeasurable f P_ref := (measurable_icsDistSqAt μ_ref H_ref κ).comp_aemeasurable hX
  have hprob : IsProbabilityMeasure (P_ref.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf).2 inferInstance
  set c := (P_ref.map f).quantile q
  have hset : {ω | IsICSOutlier μ_ref H_ref κ c (X_ref ω)} = f ⁻¹' Set.Ioi c := rfl
  rw [icsDistSqQuantile_def, hset, Measure.real_def,
    ← Measure.map_apply_of_aemeasurable hf measurableSet_Ioi, ← Measure.real_def,
    Measure.measureReal_Ioi_eq_one_sub_cdf (P_ref.map f) c]
  exact sub_le_sub_left (Measure.le_cdf_quantile (P_ref.map f) hq) 1

/-- **Equivalence with Mahalanobis threshold outliers at `p ≤ κ`** on `EuclideanSpace ℝ (Fin p)`. -/
theorem isICSOutlier_iff_mahalanobisSq {Ω : Type*} {p : ℕ}
    {S₁ S₂ : (Ω → EuclideanSpace ℝ (Fin p)) →
      (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p))}
    {X : Ω → EuclideanSpace ℝ (Fin p)}
    {H : Module.Basis (Fin p) ℝ (EuclideanSpace ℝ (Fin p))} {Λ : Fin p → ℝ}
    (hM₁ : (euclideanOpMatrix (S₁ X)).PosDef) (hICS : IsICSSolution S₁ S₂ X H Λ)
    (μ : EuclideanSpace ℝ (Fin p)) {κ : ℕ} (hκ : p ≤ κ) (cutoff : ℝ)
    (x : EuclideanSpace ℝ (Fin p)) :
    IsICSOutlier μ H κ cutoff x ↔
      cutoff < ProbabilityTheory.mahalanobisSq μ (euclideanOpMatrix (S₁ X)) x := by
  rw [isICSOutlier_def, icsDistSqAt_eq_mahalanobisSq_of_le hM₁ hICS μ hκ x]

/-- Equivalence between squared ICS outliers and Mahalanobis distance thresholding (`p ≤ κ`). -/
theorem isICSOutlier_sq_iff_mahalanobisDist {Ω : Type*} {p : ℕ}
    {S₁ S₂ : (Ω → EuclideanSpace ℝ (Fin p)) →
      (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p))}
    {X : Ω → EuclideanSpace ℝ (Fin p)}
    {H : Module.Basis (Fin p) ℝ (EuclideanSpace ℝ (Fin p))} {Λ : Fin p → ℝ}
    (hM₁ : (euclideanOpMatrix (S₁ X)).PosDef) (hICS : IsICSSolution S₁ S₂ X H Λ)
    (μ : EuclideanSpace ℝ (Fin p)) {κ : ℕ} (hκ : p ≤ κ) {c : ℝ} (hc : 0 ≤ c)
    (x : EuclideanSpace ℝ (Fin p)) :
    IsICSOutlier μ H κ (c ^ 2) x ↔
      c < ProbabilityTheory.mahalanobisDist (euclideanOpMatrix (S₁ X)) μ x := by
  rw [isICSOutlier_sq_iff_lt_icsDistAt μ H κ hc x,
    icsDistAt_eq_mahalanobisDist_of_le hM₁ hICS μ hκ x]

/-- Membership equivalence with Mahalanobis threshold outliers when `p ≤ κ`. -/
theorem mem_icsOutlierIndices_iff_mahalanobisSq {Ω : Type*} {n p : ℕ}
    (X_samp : Fin n → EuclideanSpace ℝ (Fin p))
    {S₁ S₂ : (Ω → EuclideanSpace ℝ (Fin p)) →
      (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p))}
    {X : Ω → EuclideanSpace ℝ (Fin p)}
    {H : Module.Basis (Fin p) ℝ (EuclideanSpace ℝ (Fin p))} {Λ : Fin p → ℝ}
    (hM₁ : (euclideanOpMatrix (S₁ X)).PosDef) (hICS : IsICSSolution S₁ S₂ X H Λ)
    (μ : EuclideanSpace ℝ (Fin p)) {κ : ℕ} (hκ : p ≤ κ) (cutoff : ℝ) (i : Fin n) :
    i ∈ icsOutlierIndices X_samp μ H κ cutoff ↔
      cutoff < ProbabilityTheory.mahalanobisSq μ (euclideanOpMatrix (S₁ X)) (X_samp i) := by
  rw [mem_icsOutlierIndices_iff_isICSOutlier, isICSOutlier_iff_mahalanobisSq hM₁ hICS μ hκ cutoff]

/-- Equivalence of flagged outlier sample indices with Mahalanobis threshold outliers when `p ≤ κ`.
-/
theorem icsOutlierIndices_eq_mahalanobis {Ω : Type*} {n p : ℕ}
    (X_samp : Fin n → EuclideanSpace ℝ (Fin p))
    {S₁ S₂ : (Ω → EuclideanSpace ℝ (Fin p)) →
      (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p))}
    {X : Ω → EuclideanSpace ℝ (Fin p)}
    {H : Module.Basis (Fin p) ℝ (EuclideanSpace ℝ (Fin p))} {Λ : Fin p → ℝ}
    (hM₁ : (euclideanOpMatrix (S₁ X)).PosDef) (hICS : IsICSSolution S₁ S₂ X H Λ)
    (μ : EuclideanSpace ℝ (Fin p)) {κ : ℕ} (hκ : p ≤ κ) (cutoff : ℝ)
    [DecidablePred fun i ↦
      cutoff < ProbabilityTheory.mahalanobisSq μ (euclideanOpMatrix (S₁ X)) (X_samp i)] :
    icsOutlierIndices X_samp μ H κ cutoff =
      Finset.univ.filter fun i ↦
        cutoff < ProbabilityTheory.mahalanobisSq μ (euclideanOpMatrix (S₁ X)) (X_samp i) := by
  ext i
  simp only [mem_icsOutlierIndices_iff_isICSOutlier, Finset.mem_filter, Finset.mem_univ, true_and,
    isICSOutlier_iff_mahalanobisSq hM₁ hICS μ hκ cutoff]

/-- Gaussian reference calibration at `p ≤ κ`: pushing `multivariateGaussian μ M₁` forward along
`icsDistSqAt μ H κ` produces `chiSquaredMeasure p`, so the ICS quantile cut-off agrees with the
`chiSquaredMeasure p` quantile. -/
theorem icsDistSqQuantile_multivariateGaussian_eq_chiSquared {Ω : Type*} {p : ℕ}
    {S₁ S₂ : (Ω → EuclideanSpace ℝ (Fin p)) →
      (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p))}
    {X : Ω → EuclideanSpace ℝ (Fin p)}
    {H : Module.Basis (Fin p) ℝ (EuclideanSpace ℝ (Fin p))} {Λ : Fin p → ℝ}
    (hM₁ : (euclideanOpMatrix (S₁ X)).PosDef) (hICS : IsICSSolution S₁ S₂ X H Λ)
    (μ_ref : EuclideanSpace ℝ (Fin p)) {κ : ℕ} (hκ : p ≤ κ)
    {P_ref : Measure Ω'} {X_ref : Ω' → EuclideanSpace ℝ (Fin p)}
    (hRef : HasLaw X_ref (multivariateGaussian μ_ref (euclideanOpMatrix (S₁ X))) P_ref) (q : ℝ) :
    icsDistSqQuantile P_ref μ_ref H κ X_ref q = (chiSquaredMeasure p).quantile q := by
  have hfun : (fun ω ↦ icsDistSqAt μ_ref H κ (X_ref ω)) =
      (fun x ↦ ProbabilityTheory.mahalanobisDist (euclideanOpMatrix (S₁ X)) μ_ref x ^ 2) ∘
        X_ref := by
    ext ω
    dsimp only [Function.comp_apply]
    rw [icsDistSqAt_eq_mahalanobisSq_of_le hM₁ hICS μ_ref hκ (X_ref ω),
      ProbabilityTheory.sq_mahalanobisDist hM₁ μ_ref (X_ref ω),
      ProbabilityTheory.mahalanobisSq_eq_mahalanobisForm]
  have hmap : P_ref.map (fun ω ↦ icsDistSqAt μ_ref H κ (X_ref ω)) = chiSquaredMeasure p := by
    have hmeas : Measurable
        (fun x : EuclideanSpace ℝ (Fin p) ↦
          ProbabilityTheory.mahalanobisDist (euclideanOpMatrix (S₁ X)) μ_ref x ^ 2) := by
      rw [funext (ProbabilityTheory.sq_mahalanobisDist hM₁ μ_ref)]
      have hm : Measurable (ProbabilityTheory.mahalanobisForm (euclideanOpMatrix (S₁ X))) := by
        rw [funext (ProbabilityTheory.mahalanobisForm_eq_norm_sq_inv_cfcSqrt hM₁)]
        fun_prop
      exact hm.comp (measurable_id.sub measurable_const)
    rw [hfun, ← hmeas.aemeasurable.map_map_of_aemeasurable hRef.aemeasurable, hRef.map_eq]
    simpa only [Fintype.card_fin] using
      ProbabilityTheory.map_mahalanobisDist_sq_multivariateGaussian hM₁ μ_ref
  rw [icsDistSqQuantile_def, hmap]

end QuantileCutoff

end OutlierFlagging

end Papers.arxiv_2505_19403
