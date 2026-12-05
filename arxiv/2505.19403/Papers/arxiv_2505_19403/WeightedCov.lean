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

public import Papers.arxiv_2505_19403.Spectral

/-!
# Weighted Covariance Operators and Isometric Transport

Formalizes the weighted covariance operators `Cov_w[X]`, their classical and fourth-order moment
specializations `Cov` and `Cov_4`, and their isometric transport properties for coordinate-free ICS
(`arXiv:2505.19403v1`, Section 2.2 and Appendix):

1. **Weighted covariance operators**: defining the
   domain `weightedCovDomain`, the weighted centered random object `weightedCenteredRV`, and
   `weightedCovOp`, together with its integral inner-product formula (`inner_weightedCovOp`),
   distribution invariance (`weightedCovOp_congr_law`), Mahalanobis radius invariance, affine
   equivariance (`weightedCovOp_affine`), and scatter-operator structure
   (`weightedCovOp_isScatterOperator`).
2. **Classical covariance specialization**: recovering `covOp` when `w = 1`
   (`mem_weightedCovDomain_one_iff`, `weightedCovOp_one`).
3. **Fourth-order moment operator**: defining `cov4Weight` and `cov4Op`,
   identifying `weightedCovDomain P E (cov4Weight p)` with `L^4(P, E) ∩ {X | IsUnit (covOp P X)}`
   (`mem_weightedCovDomain_cov4_iff`), and proving `inner_cov4Op`.
4. **Isometric transport**: invariance
   of `weightedCovDomain` (`pushforwardSet_weightedCovDomain`), equivariance of `weightedCovOp`
   (`weightedCovOp_comp_isometry`), and equivalence of ICS solutions (`cor_isometry_covw`).

## Main declarations

- `Papers.arxiv_2505_19403.weightedCenteredRV`
- `Papers.arxiv_2505_19403.weightedCovDomain`
- `Papers.arxiv_2505_19403.weightedCovOp`
- `Papers.arxiv_2505_19403.inner_weightedCovOp`
- `Papers.arxiv_2505_19403.weightedCovOp_congr_law`
- `Papers.arxiv_2505_19403.isAffineInvariant_weightedCovDomain`
- `Papers.arxiv_2505_19403.weightedCovOp_affine`
- `Papers.arxiv_2505_19403.weightedCovOp_isScatterOperator`
- `Papers.arxiv_2505_19403.mem_weightedCovDomain_one_iff`
- `Papers.arxiv_2505_19403.weightedCovOp_one`
- `Papers.arxiv_2505_19403.cov4Weight`
- `Papers.arxiv_2505_19403.cov4Op`
- `Papers.arxiv_2505_19403.mem_weightedCovDomain_cov4_iff`
- `Papers.arxiv_2505_19403.inner_cov4Op`
- `Papers.arxiv_2505_19403.pushforwardSet_weightedCovDomain`
- `Papers.arxiv_2505_19403.weightedCovOp_comp_isometry`
- `Papers.arxiv_2505_19403.cor_isometry_covw`

## Source correspondence

- `\label{def-covw}`, `\label{eq-covw}` (`index.tex:556-575`): `weightedCenteredRV`,
  `weightedCovDomain`, `weightedCovOp`, `inner_weightedCovOp`, `weightedCovOp_congr_law`,
  `norm_metricChangeTransport_covOp_affine`, `isAffineInvariant_weightedCovDomain`,
  `weightedCovOp_affine`, `weightedCovOp_isScatterOperator`.
- `\label{exm-cov}` (`index.tex:577-582`): `mem_weightedCovDomain_one_iff`, `weightedCovOp_one`.
- `\label{exm-cov4}` (`index.tex:584-591`): `cov4Weight`, `cov4Op`,
  `mem_weightedCovDomain_cov4_iff`, `inner_cov4Op`.
- `\label{cor-isometry-covw}`, `\label{eq-isometry-covw}` (`index.tex:599-626, 2042-2066`):
  `mem_weightedCovDomain_comp_isometry_iff`, `pushforwardSet_weightedCovDomain`,
  `weightedCovOp_comp_isometry`, `pushforwardScatter_weightedCovOp`,
  `isICSSolution_weightedCovOp_comp_isometry_iff`, `cor_isometry_covw`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace InnerProductSpace

namespace Papers.arxiv_2505_19403

/-! ### 1. Weighted Covariance Operators (`def-covw`, `eq-covw`) -/

section WeightedCenteredRV

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

/-- The `w`-weighted centered random object
`w ‖Cov[X]^{-1/2}(X - E[X])‖ • (X - E[X])`. -/
noncomputable def weightedCenteredRV (P : Measure Ω) (w : ℝ → ℝ) (X : Ω → E) (ω : Ω) : E :=
  w ‖(bilinOfCLM (covOp P X)).metricChangeTransport (X ω - ∫ t, X t ∂P)‖ •
    (X ω - ∫ t, X t ∂P)

theorem weightedCenteredRV_def (P : Measure Ω) (w : ℝ → ℝ) (X : Ω → E) :
    weightedCenteredRV P w X = fun ω ↦
      w ‖(bilinOfCLM (covOp P X)).metricChangeTransport (X ω - ∫ t, X t ∂P)‖ •
        (X ω - ∫ t, X t ∂P) := (rfl)

@[simp, grind =]
theorem weightedCenteredRV_apply (P : Measure Ω) (w : ℝ → ℝ) (X : Ω → E) (ω : Ω) :
    weightedCenteredRV P w X ω =
      w ‖(bilinOfCLM (covOp P X)).metricChangeTransport (X ω - ∫ t, X t ∂P)‖ •
        (X ω - ∫ t, X t ∂P) := (rfl)

end WeightedCenteredRV

section WeightedCovDomain

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The domain `\mathcal E_w` of the `w`-weighted covariance operator:
random objects `X ∈ L^2(P, E)` with invertible covariance `covOp P X` such that
`ω ↦ w ‖Cov[X]^{-1/2}(X ω - E[X])‖ * ‖X ω - E[X]‖` belongs to `L^2(P, ℝ)`. -/
def weightedCovDomain (P : Measure Ω) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] (w : ℝ → ℝ) : Set (Ω → E) :=
  {X : Ω → E |
    MemLp X 2 P ∧
    IsUnit (covOp P X) ∧
    MemLp (fun ω ↦
      w ‖(bilinOfCLM (covOp P X)).metricChangeTransport (X ω - ∫ t, X t ∂P)‖ *
        ‖X ω - ∫ t, X t ∂P‖) 2 P}

theorem weightedCovDomain_def (P : Measure Ω) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] (w : ℝ → ℝ) :
    weightedCovDomain P E w =
      {X : Ω → E |
        MemLp X 2 P ∧
        IsUnit (covOp P X) ∧
        MemLp (fun ω ↦
          w ‖(bilinOfCLM (covOp P X)).metricChangeTransport (X ω - ∫ t, X t ∂P)‖ *
            ‖X ω - ∫ t, X t ∂P‖) 2 P} := (rfl)

end WeightedCovDomain

section WeightedCovDefs

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

@[simp, grind =]
theorem mem_weightedCovDomain_iff (P : Measure Ω) (w : ℝ → ℝ) (X : Ω → E) :
    X ∈ weightedCovDomain P E w ↔
      MemLp X 2 P ∧
      IsUnit (covOp P X) ∧
      MemLp (fun ω ↦
        w ‖(bilinOfCLM (covOp P X)).metricChangeTransport (X ω - ∫ t, X t ∂P)‖ *
          ‖X ω - ∫ t, X t ∂P‖) 2 P :=
  Iff.rfl

/-- The `w`-weighted covariance operator `Cov_w[X]`,
defined as the covariance operator of `weightedCenteredRV P w X`. -/
noncomputable def weightedCovOp (P : Measure Ω) (w : ℝ → ℝ) (X : Ω → E) : E →L[ℝ] E :=
  ProbabilityTheory.covarianceOperator (P.map (weightedCenteredRV P w X))

theorem weightedCovOp_def (P : Measure Ω) (w : ℝ → ℝ) (X : Ω → E) :
    weightedCovOp P w X = ProbabilityTheory.covarianceOperator (P.map (weightedCenteredRV P w X)) :=
  (rfl)

/-- `weightedCovOp P w X` is always a positive operator. -/
theorem weightedCovOp_isPositive (P : Measure Ω) (w : ℝ → ℝ) (X : Ω → E) :
    (weightedCovOp P w X).IsPositive := by
  rw [weightedCovOp_def, ← ContinuousLinearMap.isPositive_toLinearMap_iff]
  exact isPositive_covarianceOperator

/-- `weightedCovOp P w X` is always symmetric. -/
theorem weightedCovOp_isSymmetric (P : Measure Ω) (w : ℝ → ℝ) (X : Ω → E) :
    (weightedCovOp P w X : E →ₗ[ℝ] E).IsSymmetric :=
  (weightedCovOp_isPositive P w X).isSymmetric

end WeightedCovDefs

section OperatorInvariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem isUnit_adjoint_of_equiv (A : E ≃L[ℝ] E) :
    IsUnit (A : E →L[ℝ] E).adjoint := by
  let A0 : E →L[ℝ] E := (A : E →L[ℝ] E)
  let A0inv : E →L[ℝ] E := (A.symm : E →L[ℝ] E)
  have hL : A0inv ∘L A0 = 1 := by ext x; simp [A0, A0inv]
  have hR : A0 ∘L A0inv = 1 := by ext x; simp [A0, A0inv]
  refine ⟨⟨A0.adjoint, A0inv.adjoint, ?_, ?_⟩, rfl⟩
  · calc A0.adjoint * A0inv.adjoint = (A0inv ∘L A0).adjoint := by
          rw [ContinuousLinearMap.adjoint_comp]; rfl
      _ = 1 := by rw [hL, ← ContinuousLinearMap.star_eq_adjoint, star_one]
  · calc A0inv.adjoint * A0.adjoint = (A0 ∘L A0inv).adjoint := by
          rw [ContinuousLinearMap.adjoint_comp]; rfl
      _ = 1 := by rw [hR, ← ContinuousLinearMap.star_eq_adjoint, star_one]

private theorem isUnit_conj_adjoint {S : E →L[ℝ] E} (hUnit : IsUnit S) (A : E ≃L[ℝ] E) :
    IsUnit ((A : E →L[ℝ] E) ∘L S ∘L (A : E →L[ℝ] E).adjoint) := by
  let A0 : E →L[ℝ] E := (A : E →L[ℝ] E)
  let A0inv : E →L[ℝ] E := (A.symm : E →L[ℝ] E)
  have hA : IsUnit A0 := ⟨⟨A0, A0inv, by ext x; simp [A0, A0inv], by ext x; simp [A0, A0inv]⟩, rfl⟩
  exact (hA.mul hUnit).mul (isUnit_adjoint_of_equiv A)

/-- Mahalanobis radius invariance under congruence `S ↦ A ∘L S ∘L A†` for an invertible
continuous linear map `A : E ≃L[ℝ] E`. -/
theorem norm_metricChangeTransport_conj_adjoint {S : E →L[ℝ] E}
    (hPos : S.IsPositive) (hUnit : IsUnit S) (A : E ≃L[ℝ] E) (v : E) :
    ‖(bilinOfCLM ((A : E →L[ℝ] E) ∘L S ∘L (A : E →L[ℝ] E).adjoint)).metricChangeTransport
        (A v)‖ =
      ‖(bilinOfCLM S).metricChangeTransport v‖ := by
  let A0 : E →L[ℝ] E := (A : E →L[ℝ] E)
  let A0inv : E →L[ℝ] E := (A.symm : E →L[ℝ] E)
  let S' : E →L[ℝ] E := A0 ∘L S ∘L A0.adjoint
  have hPos' : S'.IsPositive := hPos.conj_adjoint A0
  have hUnit' : IsUnit S' := isUnit_conj_adjoint hUnit A
  let B := (bilinOfCLM S).metricChangeTransport
  let B' := (bilinOfCLM S').metricChangeTransport
  have hBadj : B.adjoint = B :=
    (ContinuousLinearMap.isStrictlyPositive_metricChangeTransport
      (isStrictlyPositive_continuousLinearMapOfBilin_bilinOfCLM hPos hUnit)
        ).isSelfAdjoint.adjoint_eq
  have hB'adj : B'.adjoint = B' :=
    (ContinuousLinearMap.isStrictlyPositive_metricChangeTransport
      (isStrictlyPositive_continuousLinearMapOfBilin_bilinOfCLM hPos' hUnit')
        ).isSelfAdjoint.adjoint_eq
  have hBB : B ∘L B = ((hUnit.unit⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) :=
    metricChangeTransport_bilinOfCLM_comp_self hPos hUnit
  have hB'B' : B' ∘L B' = ((hUnit'.unit⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) :=
    metricChangeTransport_bilinOfCLM_comp_self hPos' hUnit'
  have hA_LR : A0 ∘L A0inv = 1 := by ext x; simp [A0, A0inv]
  have hAadj_R : A0.adjoint ∘L A0inv.adjoint = 1 := by
    calc A0.adjoint ∘L A0inv.adjoint = (A0inv ∘L A0).adjoint :=
          (ContinuousLinearMap.adjoint_comp A0inv A0).symm
      _ = 1 := by
          have hRL : A0inv ∘L A0 = 1 := by ext x; simp [A0, A0inv]
          rw [hRL, ← ContinuousLinearMap.star_eq_adjoint, star_one]
  let T : E →L[ℝ] E := A0inv.adjoint ∘L (B ∘L B) ∘L A0inv
  have hS'_mul_T : S' * T = 1 := by
    have hSSinv : S * (B ∘L B) = 1 := by
      rw [hBB]
      change ((hUnit.unit : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) *
          ((hUnit.unit⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) = 1
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    calc S' * T
        = A0 * (S * ((A0.adjoint * A0inv.adjoint) * ((B ∘L B) * A0inv))) := by
            simp only [S', T, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
      _ = A0 * ((S * (B ∘L B)) * A0inv) := by
            rw [show A0.adjoint * A0inv.adjoint = 1 from hAadj_R, one_mul]
            simp only [mul_assoc]
      _ = A0 * A0inv := by rw [hSSinv, one_mul]
      _ = 1 := hA_LR
  have hB'B'_eq : B' ∘L B' = T := by
    rw [hB'B']
    calc ((hUnit'.unit⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E)
        = ((hUnit'.unit⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) * (S' * T) := by rw [hS'_mul_T, mul_one]
      _ = (((hUnit'.unit⁻¹ * hUnit'.unit : (E →L[ℝ] E)ˣ) : E →L[ℝ] E)) * T := by
            rw [← mul_assoc]; rfl
      _ = T := by rw [inv_mul_cancel, Units.val_one, one_mul]
  have hsq : ‖B' (A v)‖ ^ 2 = ‖B v‖ ^ 2 := by
    calc ‖B' (A v)‖ ^ 2 = ⟪B' (A v), B' (A v)⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
      _ = ⟪B'.adjoint (B' (A v)), A v⟫_ℝ :=
          (ContinuousLinearMap.adjoint_inner_left B' (A v) (B' (A v))).symm
      _ = ⟪(B' ∘L B') (A0 v), A0 v⟫_ℝ := by rw [hB'adj]; rfl
      _ = ⟪T (A0 v), A0 v⟫_ℝ := by rw [hB'B'_eq]
      _ = ⟪A0inv.adjoint ((B ∘L B) (A0inv (A0 v))), A0 v⟫_ℝ := rfl
      _ = ⟪(B ∘L B) (A0inv (A0 v)), A0inv (A0 v)⟫_ℝ :=
          ContinuousLinearMap.adjoint_inner_left A0inv (A0 v) ((B ∘L B) (A0inv (A0 v)))
      _ = ⟪B (B v), v⟫_ℝ := by
          have hv : A0inv (A0 v) = v := by simp [A0, A0inv]
          rw [hv]; rfl
      _ = ⟪B.adjoint (B v), v⟫_ℝ := by rw [hBadj]
      _ = ⟪B v, B v⟫_ℝ := ContinuousLinearMap.adjoint_inner_left B v (B v)
      _ = ‖B v‖ ^ 2 := real_inner_self_eq_norm_sq _
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

end OperatorInvariance

section WeightedCovCore

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

private theorem aestronglyMeasurable_weightedCenteredRV {P : Measure Ω} {w : ℝ → ℝ}
    (hw : Measurable w) {X : Ω → E} (hX : AEStronglyMeasurable X P) :
    AEStronglyMeasurable (weightedCenteredRV P w X) P := by
  have hsub : AEStronglyMeasurable (fun ω ↦ X ω - ∫ t, X t ∂P) P :=
    hX.sub aestronglyMeasurable_const
  have hnorm : AEMeasurable
      (fun ω ↦ ‖(bilinOfCLM (covOp P X)).metricChangeTransport (X ω - ∫ t, X t ∂P)‖) P := by
    have hcont : Continuous (fun z : E ↦
        ‖(bilinOfCLM (covOp P X)).metricChangeTransport (z - ∫ t, X t ∂P)‖) :=
      ((bilinOfCLM (covOp P X)).metricChangeTransport.continuous.comp
        (continuous_id.sub continuous_const)).norm
    exact hcont.measurable.comp_aemeasurable hX.aemeasurable
  have hw_meas : AEStronglyMeasurable
      (fun ω ↦ w ‖(bilinOfCLM (covOp P X)).metricChangeTransport (X ω - ∫ t, X t ∂P)‖) P :=
    (hw.comp_aemeasurable hnorm).aestronglyMeasurable
  exact hw_meas.smul hsub

/-- Any `X ∈ weightedCovDomain P E w` has `weightedCenteredRV P w X ∈ L^2(P, E)`. -/
theorem memLp_weightedCenteredRV {P : Measure Ω} {w : ℝ → ℝ} {X : Ω → E}
    (hX : X ∈ weightedCovDomain P E w) :
    MemLp (weightedCenteredRV P w X) 2 P := by
  rcases hX with ⟨hX2, _, hW⟩
  set μ := ∫ t, X t ∂P
  set B := (bilinOfCLM (covOp P X)).metricChangeTransport
  have hsub_meas : AEStronglyMeasurable (fun ω ↦ X ω - μ) P :=
    hX2.aestronglyMeasurable.sub aestronglyMeasurable_const
  have hinv_meas : AEStronglyMeasurable (fun ω ↦ ‖X ω - μ‖⁻¹) P :=
    (hsub_meas.norm.aemeasurable.inv).aestronglyMeasurable
  have heq : weightedCenteredRV P w X =
      fun ω ↦ (w ‖B (X ω - μ)‖ * ‖X ω - μ‖) • (‖X ω - μ‖⁻¹ • (X ω - μ)) := by
    ext ω
    simp only [weightedCenteredRV_apply]
    by_cases hv : X ω - μ = 0
    · simp [μ, hv]
    · have hnz : ‖X ω - μ‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      change w ‖B (X ω - μ)‖ • (X ω - μ) =
        (w ‖B (X ω - μ)‖ * ‖X ω - μ‖) • (‖X ω - μ‖⁻¹ • (X ω - μ))
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ hnz, mul_one]
  have hasm : AEStronglyMeasurable (weightedCenteredRV P w X) P := by
    rw [heq]
    exact hW.aestronglyMeasurable.smul (hinv_meas.smul hsub_meas)
  refine hW.norm.mono' hasm (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [weightedCenteredRV_apply, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (norm_nonneg _)]

private theorem memLp_weightedCenteredRV_of_measurable {P : Measure Ω} {w : ℝ → ℝ}
    (hw : Measurable w) {X : Ω → E} (hX : X ∈ weightedCovDomain P E w) :
    MemLp (weightedCenteredRV P w X) 2 P := by
  have hasm := aestronglyMeasurable_weightedCenteredRV hw hX.1.aestronglyMeasurable
  refine hX.2.2.norm.mono' hasm (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [weightedCenteredRV_apply, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (norm_nonneg _)]

/-- Integral formula for the `w`-weighted covariance operator:
`⟪Cov_w[X] x, y⟫ =
  ∫ ω, w(‖Cov[X]^{-1/2}(X ω - E[X])‖)^2 * ⟪X ω - E[X], x⟫ * ⟪X ω - E[X], y⟫ ∂P`. -/
theorem inner_weightedCovOp {P : Measure Ω} [SecondCountableTopology E]
    {w : ℝ → ℝ} (hw : Measurable w) {X : Ω → E} (hX : X ∈ weightedCovDomain P E w) (x y : E) :
    ⟪weightedCovOp P w X x, y⟫_ℝ =
      ∫ ω, (w ‖(bilinOfCLM (covOp P X)).metricChangeTransport (X ω - ∫ t, X t ∂P)‖) ^ 2 *
        ⟪X ω - ∫ t, X t ∂P, x⟫_ℝ * ⟪X ω - ∫ t, X t ∂P, y⟫_ℝ ∂P := by
  have hZ : MemLp (weightedCenteredRV P w X) 2 P := memLp_weightedCenteredRV_of_measurable hw hX
  have hmZ : AEMeasurable (weightedCenteredRV P w X) P := hZ.aestronglyMeasurable.aemeasurable
  have hmap_lp : MemLp id 2 (P.map (weightedCenteredRV P w X)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hmZ).2 hZ
  rw [weightedCovOp_def, covarianceOperator_inner hmap_lp x y, integral_map hmZ]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [weightedCenteredRV_apply, real_inner_smul_right, real_inner_comm x,
      real_inner_comm y]
    ring
  · exact (((continuous_inner.comp (continuous_const.prodMk continuous_id)).mul
      (continuous_inner.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)

/-- `weightedCovOp P w X` depends only on the law `P.map X` when `w` is measurable. -/
theorem weightedCovOp_congr_law {P : Measure Ω} [SecondCountableTopology E] {w : ℝ → ℝ}
    (hw : Measurable w) {X Y : Ω → E} (hmX : AEMeasurable X P) (hmY : AEMeasurable Y P)
    (hLaw : P.map X = P.map Y) :
    weightedCovOp P w X = weightedCovOp P w Y := by
  have hmean : ∫ t, X t ∂P = ∫ t, Y t ∂P := by
    calc ∫ t, X t ∂P = ∫ z : E, id z ∂(P.map X) :=
          (integral_map hmX aestronglyMeasurable_id).symm
      _ = ∫ z : E, id z ∂(P.map Y) := by rw [hLaw]
      _ = ∫ t, Y t ∂P := integral_map hmY aestronglyMeasurable_id
  have hcov : covOp P X = covOp P Y := covOp_congr_law hLaw
  let g : E → E := fun z ↦
    w ‖(bilinOfCLM (covOp P X)).metricChangeTransport (z - ∫ t, X t ∂P)‖ •
      (z - ∫ t, X t ∂P)
  have hg : Measurable g := by
    have hsub : Measurable (fun z : E ↦ z - ∫ t, X t ∂P) :=
      (continuous_id.sub continuous_const).measurable
    have hnorm : Measurable
        (fun z : E ↦ ‖(bilinOfCLM (covOp P X)).metricChangeTransport (z - ∫ t, X t ∂P)‖) :=
      ((bilinOfCLM (covOp P X)).metricChangeTransport.continuous.comp
        (continuous_id.sub continuous_const)).norm.measurable
    exact (hw.comp hnorm).smul hsub
  have hmap_eq : P.map (weightedCenteredRV P w X) = P.map (weightedCenteredRV P w Y) := by
    have h1 : weightedCenteredRV P w X = g ∘ X := rfl
    have h2 : weightedCenteredRV P w Y = g ∘ Y := by
      ext ω
      simp only [weightedCenteredRV_apply, Function.comp_apply, g, hcov, hmean]
    rw [h1, h2, ← hg.aemeasurable.map_map_of_aemeasurable hmX, hLaw,
      hg.aemeasurable.map_map_of_aemeasurable hmY]
  rw [weightedCovOp_def, weightedCovOp_def, hmap_eq]

/-- Mahalanobis radius invariance under invertible continuous affine transformations of `X`. -/
theorem norm_metricChangeTransport_covOp_affine {P : Measure Ω} [IsProbabilityMeasure P]
    [SecondCountableTopology E] {X : Ω → E} (hX : MemLp X 2 P) (hUnit : IsUnit (covOp P X))
    (A : E ≃L[ℝ] E) (b : E) (ω : Ω) :
    ‖(bilinOfCLM (covOp P (fun ω' ↦ A (X ω') + b))).metricChangeTransport
        (A (X ω - ∫ t, X t ∂P))‖ =
      ‖(bilinOfCLM (covOp P X)).metricChangeTransport (X ω - ∫ t, X t ∂P)‖ := by
  have hcov : covOp P (fun ω' ↦ A (X ω') + b) =
      (A : E →L[ℝ] E) ∘L covOp P X ∘L (A : E →L[ℝ] E).adjoint := by
    simpa using covOp_affine hX (A : E →L[ℝ] E) b
  rw [hcov]
  exact norm_metricChangeTransport_conj_adjoint (covOp_isPositive P X) hUnit A _

/-- The domain `weightedCovDomain P E w` is affine invariant whenever `w` is measurable. -/
theorem isAffineInvariant_weightedCovDomain {P : Measure Ω} [IsProbabilityMeasure P]
    [SecondCountableTopology E] {w : ℝ → ℝ} (hw : Measurable w) :
    IsAffineInvariant (weightedCovDomain P E w) := by
  rw [isAffineInvariant_iff]
  intro X hX A b
  rcases hX with ⟨hX2, hUnit, hW⟩
  have hY2 : MemLp (fun ω ↦ A (X ω) + b) 2 P := memLp_affine hX2 (A : E →L[ℝ] E) b
  have hYUnit : IsUnit (covOp P (fun ω ↦ A (X ω) + b)) := by
    have hcov : covOp P (fun ω ↦ A (X ω) + b) =
        (A : E →L[ℝ] E) ∘L covOp P X ∘L (A : E →L[ℝ] E).adjoint := by
      simpa using covOp_affine hX2 (A : E →L[ℝ] E) b
    rw [hcov]
    exact isUnit_conj_adjoint hUnit A
  have hInt : Integrable X P := hX2.integrable one_le_two
  have heq :
      (fun ω ↦
        w ‖(bilinOfCLM (covOp P (fun ω' ↦ A (X ω') + b))).metricChangeTransport
            ((A (X ω) + b) - ∫ t, A (X t) + b ∂P)‖ *
          ‖(A (X ω) + b) - ∫ t, A (X t) + b ∂P‖) =
      fun ω ↦
        w ‖(bilinOfCLM (covOp P X)).metricChangeTransport (X ω - ∫ t, X t ∂P)‖ *
          ‖A (X ω - ∫ t, X t ∂P)‖ := by
    ext ω
    have hsub : (A (X ω) + b) - (∫ t, A (X t) + b ∂P) = A (X ω - ∫ t, X t ∂P) := by
      simpa using affine_sub_integral hInt (A : E →L[ℝ] E) b ω
    rw [hsub, norm_metricChangeTransport_covOp_affine hX2 hUnit A b ω]
  have hasm : AEStronglyMeasurable
      (fun ω ↦
        w ‖(bilinOfCLM (covOp P X)).metricChangeTransport (X ω - ∫ t, X t ∂P)‖ *
          ‖A (X ω - ∫ t, X t ∂P)‖) P := by
    have hXam : AEMeasurable X P := hX2.aestronglyMeasurable.aemeasurable
    have hnormB : AEMeasurable
        (fun ω ↦ ‖(bilinOfCLM (covOp P X)).metricChangeTransport (X ω - ∫ t, X t ∂P)‖) P :=
      ((bilinOfCLM (covOp P X)).metricChangeTransport.continuous.comp
        (continuous_id.sub continuous_const)).norm.measurable.comp_aemeasurable hXam
    have hnormA : AEStronglyMeasurable (fun ω ↦ ‖A (X ω - ∫ t, X t ∂P)‖) P :=
      (((A : E →L[ℝ] E).continuous.comp
        (continuous_id.sub continuous_const)).norm.measurable.comp_aemeasurable
          hXam).aestronglyMeasurable
    exact (hw.comp_aemeasurable hnormB).aestronglyMeasurable.mul hnormA
  refine ⟨hY2, hYUnit, ?_⟩
  rw [heq]
  refine (hW.norm.const_mul ‖(A : E →L[ℝ] E)‖).mono' hasm (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _),
    abs_mul, abs_of_nonneg (norm_nonneg _), mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((A : E →L[ℝ] E).le_opNorm _) (abs_nonneg _)

private theorem covarianceOperator_map_comp {P : Measure Ω} [SecondCountableTopology E]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {Z : Ω → E} (hZ : MemLp Z 2 P) (L : E →L[ℝ] F) :
    ProbabilityTheory.covarianceOperator (P.map (fun ω ↦ L (Z ω))) =
      L ∘L ProbabilityTheory.covarianceOperator (P.map Z) ∘L L.adjoint := by
  have hmZ : AEMeasurable Z P := hZ.aestronglyMeasurable.aemeasurable
  have hmLZ : AEMeasurable (fun ω ↦ L (Z ω)) P :=
    L.continuous.measurable.comp_aemeasurable hmZ
  have hmap_Z : MemLp id 2 (P.map Z) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hmZ).2 hZ
  have hmap_LZ : MemLp id 2 (P.map (fun ω ↦ L (Z ω))) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hmLZ).2 (L.comp_memLp' hZ)
  ext x
  refine ext_inner_right ℝ fun y ↦ ?_
  have hintF : AEStronglyMeasurable (fun z : F ↦ ⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ)
      (P.map (fun ω ↦ L (Z ω))) :=
    ((continuous_inner.comp (continuous_const.prodMk continuous_id)).mul
      (continuous_inner.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  have hintE : AEStronglyMeasurable (fun z : E ↦ ⟪L.adjoint x, z⟫_ℝ * ⟪L.adjoint y, z⟫_ℝ)
      (P.map Z) :=
    ((continuous_inner.comp (continuous_const.prodMk continuous_id)).mul
      (continuous_inner.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  simp only [ContinuousLinearMap.comp_apply]
  rw [covarianceOperator_inner hmap_LZ x y, integral_map hmLZ hintF,
    ← L.adjoint_inner_right, covarianceOperator_inner hmap_Z, integral_map hmZ hintE]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [L.adjoint_inner_left, L.adjoint_inner_left]

/-- **Affine equivariance of `weightedCovOp`**:
`Cov_w[A X + b] = A ∘L Cov_w[X] ∘L A†` for `X ∈ weightedCovDomain P E w` and `A : E ≃L[ℝ] E`. -/
theorem weightedCovOp_affine {P : Measure Ω} [IsProbabilityMeasure P] [SecondCountableTopology E]
    {w : ℝ → ℝ} {X : Ω → E} (hX : X ∈ weightedCovDomain P E w) (A : E ≃L[ℝ] E) (b : E) :
    weightedCovOp P w (fun ω ↦ A (X ω) + b) =
      (A : E →L[ℝ] E) ∘L weightedCovOp P w X ∘L (A : E →L[ℝ] E).adjoint := by
  have hX2 := hX.1
  have hUnit := hX.2.1
  have hInt : Integrable X P := hX2.integrable one_le_two
  have hrv : weightedCenteredRV P w (fun ω ↦ A (X ω) + b) =
      fun ω ↦ (A : E →L[ℝ] E) (weightedCenteredRV P w X ω) := by
    ext ω
    have hsub : (A (X ω) + b) - (∫ t, A (X t) + b ∂P) = A (X ω - ∫ t, X t ∂P) := by
      simpa using affine_sub_integral hInt (A : E →L[ℝ] E) b ω
    simp only [weightedCenteredRV_apply]
    rw [hsub, norm_metricChangeTransport_covOp_affine hX2 hUnit A b ω]
    change w _ • (A : E →L[ℝ] E) (X ω - ∫ t, X t ∂P) =
      (A : E →L[ℝ] E) (w _ • (X ω - ∫ t, X t ∂P))
    rw [map_smul]
  rw [weightedCovOp_def, hrv, covarianceOperator_map_comp (memLp_weightedCenteredRV hX)
    (A : E →L[ℝ] E), ← weightedCovOp_def]

/-- `weightedCovOp P w` is an affine equivariant scatter operator on `weightedCovDomain P E w`
whenever `w` is measurable. -/
theorem weightedCovOp_isScatterOperator {P : Measure Ω} [IsProbabilityMeasure P]
    [SecondCountableTopology E] {w : ℝ → ℝ} (hw : Measurable w) :
    IsScatterOperator P (weightedCovDomain P E w) (weightedCovOp P w) := by
  rw [isScatterOperator_iff]
  exact ⟨fun X _ ↦ weightedCovOp_isPositive P w X,
    fun _ hX _ hY hLaw ↦ weightedCovOp_congr_law hw
      hX.1.aestronglyMeasurable.aemeasurable hY.1.aestronglyMeasurable.aemeasurable hLaw,
    fun _ hX A b ↦ weightedCovOp_affine hX A b⟩

end WeightedCovCore

/-! ### 2. Classical Covariance Specialization (`exm-cov`) -/

section ClassicalCov

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

/-- Characterization of `weightedCovDomain` for the constant weight `w = 1`:
`X ∈ weightedCovDomain P E (fun _ ↦ 1) ↔ MemLp X 2 P ∧ IsUnit (covOp P X)`. -/
theorem mem_weightedCovDomain_one_iff {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → E} :
    X ∈ weightedCovDomain P E (fun _ ↦ 1) ↔ MemLp X 2 P ∧ IsUnit (covOp P X) := by
  rw [mem_weightedCovDomain_iff]
  constructor
  · rintro ⟨hX2, hUnit, _⟩
    exact ⟨hX2, hUnit⟩
  · rintro ⟨hX2, hUnit⟩
    refine ⟨hX2, hUnit, ?_⟩
    have hnorm : MemLp (fun ω ↦ ‖X ω - ∫ t, X t ∂P‖) 2 P := by
      simpa using (hX2.sub (memLp_const (∫ t, X t ∂P))).norm
    simpa only [one_mul] using hnorm

/-- When `w = 1`, `weightedCovOp` reduces to the centered covariance operator `covOp`. -/
theorem weightedCovOp_one {P : Measure Ω} [IsProbabilityMeasure P] [SecondCountableTopology E]
    {X : Ω → E} (hX : MemLp X 2 P) :
    weightedCovOp P (fun _ ↦ 1) X = covOp P X := by
  have hsub : MemLp (fun ω ↦ X ω - ∫ t, X t ∂P) 2 P := hX.sub (memLp_const _)
  have hrv : weightedCenteredRV P (fun _ ↦ 1) X = fun ω ↦ X ω - ∫ t, X t ∂P := by
    ext ω
    simp [weightedCenteredRV_apply]
  have hmZ : AEMeasurable (weightedCenteredRV P (fun _ ↦ 1) X) P := by
    rw [hrv]
    exact hsub.aestronglyMeasurable.aemeasurable
  have hZ : MemLp (weightedCenteredRV P (fun _ ↦ 1) X) 2 P := by
    rw [hrv]
    exact hsub
  have hmap_lp : MemLp id 2 (P.map (weightedCenteredRV P (fun _ ↦ 1) X)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hmZ).2 hZ
  ext x
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [weightedCovOp_def, covarianceOperator_inner hmap_lp x y, integral_map hmZ,
    inner_covOp hX x y]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [hrv]
    dsimp only
    rw [real_inner_comm x, real_inner_comm y]
  · exact (((continuous_inner.comp (continuous_const.prodMk continuous_id)).mul
      (continuous_inner.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)

end ClassicalCov

/-! ### 3. Fourth-Order Moment Operator (`exm-cov4`) -/

section MemLpFourth

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]

private theorem memLp_norm_sq_two_iff_memLp_four {P : Measure Ω} {v : Ω → E}
    (hv : AEStronglyMeasurable v P) :
    MemLp (fun ω ↦ ‖v ω‖ ^ 2) 2 P ↔ MemLp v 4 P := by
  have hvsq : AEStronglyMeasurable (fun ω ↦ ‖v ω‖ ^ 2) P := (hv.norm).pow 2
  change eLpNorm (fun ω ↦ ‖v ω‖ ^ 2) 2 P < ⊤ ↔ eLpNorm v 4 P < ⊤
  rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hvsq,
    eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hv]
  have hcongr : (fun ω ↦ ‖‖v ω‖ ^ 2‖ₑ ^ (2 : ENNReal).toReal) =
      fun ω ↦ ‖v ω‖ₑ ^ (4 : ENNReal).toReal := by
    ext ω
    rw [eNorm_pow, eNorm_norm, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat,
      ← ENNReal.rpow_natCast ‖v ω‖ₑ 2, ← ENNReal.rpow_mul]
    norm_num
  rw [hcongr]

end MemLpFourth

section FourthOrderCov

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

/-- The radial weight `w(x) = (p + 2)^{-1/2} x` defining the fourth-order moment scatter
operator `Cov_4`. -/
noncomputable def cov4Weight (p : ℕ) (x : ℝ) : ℝ :=
  ((p : ℝ) + 2) ^ (-(1 / 2 : ℝ)) * x

theorem cov4Weight_def (p : ℕ) :
    cov4Weight p = fun x ↦ ((p : ℝ) + 2) ^ (-(1 / 2 : ℝ)) * x := (rfl)

@[simp, grind =]
theorem cov4Weight_apply (p : ℕ) (x : ℝ) :
    cov4Weight p x = ((p : ℝ) + 2) ^ (-(1 / 2 : ℝ)) * x := (rfl)

/-- `cov4Weight p` is measurable. -/
theorem measurable_cov4Weight (p : ℕ) : Measurable (cov4Weight p) :=
  measurable_const_mul _

theorem cov4Weight_sq (p : ℕ) (x : ℝ) :
    (cov4Weight p x) ^ 2 = ((p : ℝ) + 2)⁻¹ * x ^ 2 := by
  rw [cov4Weight_apply, mul_pow]
  congr 1
  rw [← Real.rpow_natCast (((p : ℝ) + 2) ^ (-(1 / 2 : ℝ))) 2,
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (p : ℝ) + 2)]
  norm_num
  exact Real.rpow_neg_one _

/-- The fourth-order moment operator `Cov_4[X]`. -/
noncomputable def cov4Op (P : Measure Ω) (p : ℕ) (X : Ω → E) : E →L[ℝ] E :=
  weightedCovOp P (cov4Weight p) X

theorem cov4Op_def (P : Measure Ω) (p : ℕ) (X : Ω → E) :
    cov4Op P p X = weightedCovOp P (cov4Weight p) X := (rfl)

/-- Domain characterization for `Cov_4`:
`X ∈ weightedCovDomain P E (cov4Weight p) ↔ MemLp X 4 P ∧ IsUnit (covOp P X)`. -/
theorem mem_weightedCovDomain_cov4_iff {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℕ} {X : Ω → E} :
    X ∈ weightedCovDomain P E (cov4Weight p) ↔ MemLp X 4 P ∧ IsUnit (covOp P X) := by
  rw [mem_weightedCovDomain_iff]
  set μ := ∫ t, X t ∂P
  set B := (bilinOfCLM (covOp P X)).metricChangeTransport
  set c : ℝ := ((p : ℝ) + 2) ^ (-(1 / 2 : ℝ))
  have hc_pos : 0 < c := by positivity
  constructor
  · rintro ⟨hX2, hUnit, hW⟩
    refine ⟨?_, hUnit⟩
    have hv_asm : AEStronglyMeasurable (fun ω ↦ X ω - μ) P :=
      hX2.aestronglyMeasurable.sub aestronglyMeasurable_const
    have hH := isStrictlyPositive_continuousLinearMapOfBilin_bilinOfCLM
      (covOp_isPositive P X) hUnit
    have hsqrt_inv : ∀ ω, CFC.sqrt (covOp P X) (B (X ω - μ)) = X ω - μ := fun ω ↦ by
      simpa [B, continuousLinearMapOfBilin_bilinOfCLM] using
        ContinuousLinearMap.sqrt_apply_metricChangeTransport_apply hH (X ω - μ)
    have hsq_lp : MemLp (fun ω ↦ ‖X ω - μ‖ ^ 2) 2 P := by
      refine (hW.norm.const_mul (‖CFC.sqrt (covOp P X)‖ * c⁻¹)).mono'
        ((hv_asm.norm).pow 2) (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (norm_nonneg _), cov4Weight_apply, abs_mul, abs_of_pos hc_pos,
        abs_of_nonneg (norm_nonneg _)]
      have h1 : ‖X ω - μ‖ ≤ ‖CFC.sqrt (covOp P X)‖ * ‖B (X ω - μ)‖ := by
        conv_lhs => rw [← hsqrt_inv ω]
        exact (CFC.sqrt (covOp P X)).le_opNorm _
      calc ‖X ω - μ‖ ^ 2 = ‖X ω - μ‖ * ‖X ω - μ‖ := sq _
        _ ≤ (‖CFC.sqrt (covOp P X)‖ * ‖B (X ω - μ)‖) * ‖X ω - μ‖ :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ = ‖CFC.sqrt (covOp P X)‖ * c⁻¹ * (c * ‖B (X ω - μ)‖ * ‖X ω - μ‖) := by
            field_simp [hc_pos.ne']
    have hv4 : MemLp (fun ω ↦ X ω - μ) 4 P :=
      (memLp_norm_sq_two_iff_memLp_four hv_asm).mp hsq_lp
    have hX_eq : X = fun ω ↦ (X ω - μ) + μ := by ext ω; abel
    rw [hX_eq]
    exact hv4.add (memLp_const μ)
  · rintro ⟨hX4, hUnit⟩
    refine ⟨hX4.mono_exponent (by norm_num), hUnit, ?_⟩
    have hv4 : MemLp (fun ω ↦ X ω - μ) 4 P := hX4.sub (memLp_const μ)
    have hvsq : MemLp (fun ω ↦ ‖X ω - μ‖ ^ 2) 2 P :=
      (memLp_norm_sq_two_iff_memLp_four hv4.aestronglyMeasurable).mpr hv4
    have hasm : AEStronglyMeasurable
        (fun ω ↦ cov4Weight p ‖B (X ω - μ)‖ * ‖X ω - μ‖) P := by
      have hnormB : AEMeasurable (fun ω ↦ ‖B (X ω - μ)‖) P :=
        (B.continuous.comp (continuous_id.sub continuous_const)).norm.measurable.comp_aemeasurable
          hX4.aestronglyMeasurable.aemeasurable
      exact (((measurable_cov4Weight p).comp_aemeasurable hnormB).aestronglyMeasurable).mul
        hv4.aestronglyMeasurable.norm
    refine (hvsq.norm.const_mul (c * ‖B‖)).mono' hasm (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [cov4Weight_apply, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hc_pos,
      abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _),
      Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc_pos.le
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _)

/-- Integral characterization of the fourth-order moment operator `Cov_4`:
`⟪Cov_4[X] x, y⟫ = (p + 2)⁻¹ *
  ∫ ω, ‖Cov[X]^{-1/2}(X ω - E[X])‖^2 * ⟪X ω - E[X], x⟫ * ⟪X ω - E[X], y⟫ ∂P`. -/
theorem inner_cov4Op {P : Measure Ω} [IsProbabilityMeasure P] [SecondCountableTopology E]
    {p : ℕ} {X : Ω → E} (hX4 : MemLp X 4 P) (hUnit : IsUnit (covOp P X)) (x y : E) :
    ⟪cov4Op P p X x, y⟫_ℝ =
      ((p : ℝ) + 2)⁻¹ *
        ∫ ω, ‖(bilinOfCLM (covOp P X)).metricChangeTransport (X ω - ∫ t, X t ∂P)‖ ^ 2 *
          ⟪X ω - ∫ t, X t ∂P, x⟫_ℝ * ⟪X ω - ∫ t, X t ∂P, y⟫_ℝ ∂P := by
  have hXdom : X ∈ weightedCovDomain P E (cov4Weight p) :=
    mem_weightedCovDomain_cov4_iff.mpr ⟨hX4, hUnit⟩
  rw [cov4Op_def, inner_weightedCovOp (measurable_cov4Weight p) hXdom x y, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [cov4Weight_sq]
  ring

/-- `cov4Op P p X` is always positive and symmetric. -/
theorem cov4Op_isPositive (P : Measure Ω) (p : ℕ) (X : Ω → E) :
    (cov4Op P p X).IsPositive :=
  weightedCovOp_isPositive P (cov4Weight p) X

/-- `cov4Op P p X` is always symmetric. -/
theorem cov4Op_isSymmetric (P : Measure Ω) (p : ℕ) (X : Ω → E) :
    (cov4Op P p X : E →ₗ[ℝ] E).IsSymmetric :=
  weightedCovOp_isSymmetric P (cov4Weight p) X

/-- `cov4Op P p` is an affine equivariant scatter operator on
`{X : Ω → E | MemLp X 4 P ∧ IsUnit (covOp P X)}`. -/
theorem cov4Op_isScatterOperator {P : Measure Ω} [IsProbabilityMeasure P]
    [SecondCountableTopology E] (p : ℕ) :
    IsScatterOperator P {X : Ω → E | MemLp X 4 P ∧ IsUnit (covOp P X)} (cov4Op P p) := by
  have hdom : {X : Ω → E | MemLp X 4 P ∧ IsUnit (covOp P X)} =
      weightedCovDomain P E (cov4Weight p) := by
    ext X
    exact mem_weightedCovDomain_cov4_iff.symm
  rw [hdom]
  exact weightedCovOp_isScatterOperator (measurable_cov4Weight p)

end FourthOrderCov

/-! ### 4. Isometric Transport of Weighted Covariance (`cor-isometry-covw`) -/

section IsometricTransport

variable {Ω E F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [CompleteSpace F] [MeasurableSpace F] [BorelSpace F]

private theorem bilinearComp_bilinOfCLM_covOp_isometry {P : Measure Ω} [IsFiniteMeasure P]
    [SecondCountableTopology E] [SecondCountableTopology F] (φ : E ≃ₗᵢ[ℝ] F)
    {X : Ω → E} (hX : MemLp X 2 P) :
    (bilinOfCLM (covOp P (fun ω ↦ φ (X ω)))).bilinearComp (φ : E →L[ℝ] F) (φ : E →L[ℝ] F) =
      bilinOfCLM (covOp P X) := by
  have hcov : covOp P (fun ω ↦ φ (X ω)) =
      (φ : E →L[ℝ] F) ∘L covOp P X ∘L (φ.symm : F →L[ℝ] E) := by
    simpa [LinearIsometryEquiv.adjoint_eq_symm] using covOp_comp hX (φ : E →L[ℝ] F)
  ext u v
  simp only [ContinuousLinearMap.bilinearComp_apply, bilinOfCLM_apply]
  have h1 : (φ.symm : F →L[ℝ] E) ((φ : E →L[ℝ] F) u) = u := φ.symm_apply_apply u
  rw [hcov, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h1]
  exact φ.inner_map_map (covOp P X u) v

private theorem norm_metricChangeTransport_covOp_isometry {P : Measure Ω} [IsFiniteMeasure P]
    [SecondCountableTopology E] [SecondCountableTopology F] (φ : E ≃ₗᵢ[ℝ] F)
    {X : Ω → E} (hX : MemLp X 2 P) (hUnit : IsUnit (covOp P (fun ω ↦ φ (X ω)))) (v : E) :
    ‖(bilinOfCLM (covOp P (fun ω ↦ φ (X ω)))).metricChangeTransport (φ v)‖ =
      ‖(bilinOfCLM (covOp P X)).metricChangeTransport v‖ := by
  have hk_sp : IsStrictlyPositive
      (InnerProductSpace.continuousLinearMapOfBilin (bilinOfCLM (covOp P (fun ω ↦ φ (X ω))))) :=
    isStrictlyPositive_continuousLinearMapOfBilin_bilinOfCLM (covOp_isPositive _ _) hUnit
  have htr := ContinuousLinearMap.metricChangeTransport_bilinearComp φ hk_sp v
  rw [bilinearComp_bilinOfCLM_covOp_isometry φ hX] at htr
  rw [htr, LinearIsometryEquiv.norm_map]

private theorem isUnit_covOp_comp_isometry_iff {P : Measure Ω} [IsFiniteMeasure P]
    [SecondCountableTopology E] [SecondCountableTopology F] (φ : E ≃ₗᵢ[ℝ] F)
    {X : Ω → E} (hX : MemLp X 2 P) :
    IsUnit (covOp P (fun ω ↦ φ (X ω))) ↔ IsUnit (covOp P X) := by
  have hcov : covOp P (fun ω ↦ φ (X ω)) = φ.conjStarAlgEquiv (covOp P X) := by
    rw [φ.conjStarAlgEquiv_apply]
    simpa [LinearIsometryEquiv.adjoint_eq_symm] using covOp_comp hX (φ : E →L[ℝ] F)
  rw [hcov]
  exact ⟨fun h ↦ by simpa using h.map φ.symm.conjStarAlgEquiv,
    fun h ↦ h.map φ.conjStarAlgEquiv⟩

/-- Membership in `weightedCovDomain` is invariant under linear isometric equivalence. -/
theorem mem_weightedCovDomain_comp_isometry_iff {P : Measure Ω} [IsFiniteMeasure P]
    [SecondCountableTopology E] [SecondCountableTopology F] (φ : E ≃ₗᵢ[ℝ] F)
    {w : ℝ → ℝ} {X : Ω → E} :
    (fun ω ↦ φ (X ω)) ∈ weightedCovDomain P F w ↔ X ∈ weightedCovDomain P E w := by
  rw [mem_weightedCovDomain_iff, mem_weightedCovDomain_iff, memLp_comp_isometry_iff φ X]
  refine and_congr_right fun hX2 ↦ ?_
  rw [isUnit_covOp_comp_isometry_iff φ hX2]
  refine and_congr_right fun hUnit ↦ ?_
  have hUnitF : IsUnit (covOp P (fun ω ↦ φ (X ω))) :=
    (isUnit_covOp_comp_isometry_iff φ hX2).mpr hUnit
  have hInt : Integrable X P := hX2.integrable one_le_two
  have hmean : ∫ t, φ (X t) ∂P = φ (∫ t, X t ∂P) :=
    (φ : E →L[ℝ] F).integral_comp_comm hInt
  have heq :
      (fun ω ↦
        w ‖(bilinOfCLM (covOp P (fun ω' ↦ φ (X ω')))).metricChangeTransport
            (φ (X ω) - ∫ t, φ (X t) ∂P)‖ *
          ‖φ (X ω) - ∫ t, φ (X t) ∂P‖) =
      fun ω ↦
        w ‖(bilinOfCLM (covOp P X)).metricChangeTransport (X ω - ∫ t, X t ∂P)‖ *
          ‖X ω - ∫ t, X t ∂P‖ := by
    ext ω
    rw [hmean, ← φ.map_sub, norm_metricChangeTransport_covOp_isometry φ hX2 hUnitF, φ.norm_map]
  rw [heq]

/-- The pushforward of `weightedCovDomain P E w` along `φ : E ≃ₗᵢ[ℝ] F` equals
`weightedCovDomain P F w`. -/
theorem pushforwardSet_weightedCovDomain {P : Measure Ω} [IsFiniteMeasure P]
    [SecondCountableTopology E] [SecondCountableTopology F] (φ : E ≃ₗᵢ[ℝ] F) (w : ℝ → ℝ) :
    pushforwardSet φ (weightedCovDomain P E w) = weightedCovDomain P F w := by
  ext Y
  rw [mem_pushforwardSet_iff]
  constructor
  · rintro ⟨X, hX, rfl⟩
    exact (mem_weightedCovDomain_comp_isometry_iff φ).mpr hX
  · intro hY
    refine ⟨fun ω ↦ φ.symm (Y ω), ?_, by ext ω; simp⟩
    rw [← mem_weightedCovDomain_comp_isometry_iff φ]
    simpa using hY

/-- **Isometric equivariance of weighted covariance operators**:
`Cov_w^F[φ(X)] = φ ∘L Cov_w^E[X] ∘L φ⁻¹`. -/
theorem weightedCovOp_comp_isometry {P : Measure Ω} [IsFiniteMeasure P]
    [SecondCountableTopology E] [SecondCountableTopology F] (φ : E ≃ₗᵢ[ℝ] F)
    {w : ℝ → ℝ} {X : Ω → E} (hX : X ∈ weightedCovDomain P E w) :
    weightedCovOp P w (fun ω ↦ φ (X ω)) =
      (φ : E →L[ℝ] F) ∘L weightedCovOp P w X ∘L (φ.symm : F →L[ℝ] E) := by
  have hX2 := hX.1
  have hUnit := hX.2.1
  have hUnitF : IsUnit (covOp P (fun ω ↦ φ (X ω))) :=
    (isUnit_covOp_comp_isometry_iff φ hX2).mpr hUnit
  have hInt : Integrable X P := hX2.integrable one_le_two
  have hmean : ∫ t, φ (X t) ∂P = φ (∫ t, X t ∂P) :=
    (φ : E →L[ℝ] F).integral_comp_comm hInt
  have hrv : weightedCenteredRV P w (fun ω ↦ φ (X ω)) =
      fun ω ↦ (φ : E →L[ℝ] F) (weightedCenteredRV P w X ω) := by
    ext ω
    simp only [weightedCenteredRV_apply]
    rw [hmean, ← φ.map_sub, norm_metricChangeTransport_covOp_isometry φ hX2 hUnitF]
    change w _ • (φ : E →L[ℝ] F) (X ω - ∫ t, X t ∂P) =
      (φ : E →L[ℝ] F) (w _ • (X ω - ∫ t, X t ∂P))
    rw [map_smul]
  rw [weightedCovOp_def, hrv, covarianceOperator_map_comp (memLp_weightedCenteredRV hX)
    (φ : E →L[ℝ] F), LinearIsometryEquiv.adjoint_eq_symm, ← weightedCovOp_def]

/-- The pushforward scatter operator of `weightedCovOp P w` along `φ : E ≃ₗᵢ[ℝ] F` agrees with
`weightedCovOp P w` on `weightedCovDomain P F w`. -/
theorem pushforwardScatter_weightedCovOp {P : Measure Ω} [IsFiniteMeasure P]
    [SecondCountableTopology E] [SecondCountableTopology F] (φ : E ≃ₗᵢ[ℝ] F)
    {w : ℝ → ℝ} {Y : Ω → F} (hY : Y ∈ weightedCovDomain P F w) :
    pushforwardScatter φ (weightedCovOp P w) Y = weightedCovOp P w Y := by
  let X : Ω → E := fun ω ↦ φ.symm (Y ω)
  have hX : X ∈ weightedCovDomain P E w := by
    rw [← mem_weightedCovDomain_comp_isometry_iff φ]
    simpa [X] using hY
  have hYeq : Y = fun ω ↦ φ (X ω) := by ext ω; simp [X]
  rw [hYeq, pushforwardScatter_comp, weightedCovOp_comp_isometry φ hX]

/-- Equivalence (i) ↔ (ii) of `\label{cor-isometry-covw}` for any pair of weighted covariance
operators `Cov_{w₁}` and `Cov_{w₂}`. -/
theorem isICSSolution_weightedCovOp_comp_isometry_iff {P : Measure Ω} [IsFiniteMeasure P]
    [SecondCountableTopology E] [SecondCountableTopology F] (φ : E ≃ₗᵢ[ℝ] F)
    {w₁ w₂ : ℝ → ℝ} {X : Ω → E} (hX : X ∈ weightedCovDomain P E w₁ ∩ weightedCovDomain P E w₂)
    {p : ℕ} (H : Module.Basis (Fin p) ℝ E) (Λ : Fin p → ℝ) :
    IsICSSolution (weightedCovOp P w₁) (weightedCovOp P w₂) X H Λ ↔
      IsICSSolution (weightedCovOp P w₁) (weightedCovOp P w₂) (fun ω ↦ φ (X ω))
        (H.map φ.toLinearEquiv) Λ := by
  have hpush1 : pushforwardScatter φ (weightedCovOp P w₁) (fun ω ↦ φ (X ω)) =
      weightedCovOp P w₁ (fun ω ↦ φ (X ω)) := by
    rw [pushforwardScatter_comp, weightedCovOp_comp_isometry φ hX.1]
  have hpush2 : pushforwardScatter φ (weightedCovOp P w₂) (fun ω ↦ φ (X ω)) =
      weightedCovOp P w₂ (fun ω ↦ φ (X ω)) := by
    rw [pushforwardScatter_comp, weightedCovOp_comp_isometry φ hX.2]
  rw [isICSSolution_pushforward_iff φ (weightedCovOp P w₁) (weightedCovOp P w₂) X H Λ]
  simp only [isICSSolution_iff, hpush1, hpush2]

/-- **Isometric transport of ICS for weighted covariance operators**:
combining `\label{eq-isometry-covw}` for `w₁` and `w₂` with the equivalence of ICS solutions
in `E` and `F`. -/
theorem cor_isometry_covw {P : Measure Ω} [IsFiniteMeasure P]
    [SecondCountableTopology E] [SecondCountableTopology F] (φ : E ≃ₗᵢ[ℝ] F)
    {w₁ w₂ : ℝ → ℝ} {X : Ω → E} (hX : X ∈ weightedCovDomain P E w₁ ∩ weightedCovDomain P E w₂) :
    (weightedCovOp P w₁ (fun ω ↦ φ (X ω)) =
        (φ : E →L[ℝ] F) ∘L weightedCovOp P w₁ X ∘L (φ.symm : F →L[ℝ] E) ∧
      weightedCovOp P w₂ (fun ω ↦ φ (X ω)) =
        (φ : E →L[ℝ] F) ∘L weightedCovOp P w₂ X ∘L (φ.symm : F →L[ℝ] E)) ∧
    ∀ {p : ℕ} (H : Module.Basis (Fin p) ℝ E) (Λ : Fin p → ℝ),
      IsICSSolution (weightedCovOp P w₁) (weightedCovOp P w₂) X H Λ ↔
        IsICSSolution (weightedCovOp P w₁) (weightedCovOp P w₂) (fun ω ↦ φ (X ω))
          (H.map φ.toLinearEquiv) Λ :=
  ⟨⟨weightedCovOp_comp_isometry φ hX.1, weightedCovOp_comp_isometry φ hX.2⟩,
   fun H Λ ↦ isICSSolution_weightedCovOp_comp_isometry_iff φ hX H Λ⟩

end IsometricTransport

end Papers.arxiv_2505_19403
