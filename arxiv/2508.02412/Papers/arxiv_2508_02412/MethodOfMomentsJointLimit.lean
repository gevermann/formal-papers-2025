module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Una Radojicic, Klaus Nordhausen, Joni
   Virta, "Unsupervised linear discrimination using skewness", arXiv:2508.02412,
   https://arxiv.org/abs/2508.02412, DOI: https://doi.org/10.1016/j.jmva.2025.105524. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import Papers.arxiv_2508_02412.AsymptoticLinearization
public import Papers.arxiv_2508_02412.MixtureMoments
public import Papers.arxiv_2508_02412.RankOneKronecker

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Joint Limiting Distribution of Sample Second and Third Moments

This module formalizes Section 8.1 of Una Radojičić, Klaus
Nordhausen, and Joni Virta, *Unsupervised linear discrimination using skewness*,
`arXiv:2508.02412v1`:

1. **Sample i.i.d. mixture setup and method-of-moments estimator**:
   `IsIIDGaussianLocationMixture`, `momSampleEstimator`, translation invariance, and
   measurability.
2. **Joint limiting distribution of `(vec(Ĉ₂), ĉ₃)`**:
   `momCenteringMatrix`, `momMomentBlockMatrix`, `momJointInfluenceMatrix`,
   `momJointLimitingCov`, `joint_limiting_linearization`, and `joint_limiting_moments`.

## Source correspondence

Formalizes `main.tex` (`arXiv:2508.02412v1`), Section 8.1
(`lines 763–835`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_02412

open Filter Finset Matrix MeasureTheory ProbabilityTheory Real Set Topology WithLp
open scoped BigOperators ENNReal Kronecker Matrix.Norms.Elementwise NNReal RealInnerProductSpace

private theorem isLittleOInProb_sum {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {ι : Type*} [Fintype ι] {f : ι → (n : ℕ) → Ω n → ℝ}
    (hf : ∀ j : ι, IsLittleOInProb P (f j)) :
    IsLittleOInProb P (fun n ω ↦ ∑ j : ι, f j n ω) := by
  classical
  suffices hs : ∀ s : Finset ι, IsLittleOInProb P (fun n ω ↦ ∑ j ∈ s, f j n ω) from hs Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (IsLittleOInProb.zero : IsLittleOInProb P (fun (_ : ℕ) (_ : _) ↦ (0 : ℝ)))
  | insert j s' hj ih => simpa [Finset.sum_insert hj] using (hf j).add ih

/-! ### 1. Sample I.I.D. Mixture Setup, Estimator, and Measurability -/

section SampleSetup

/-- Predicate stating that `X : ℕ → Ω → EuclideanSpace ℝ (Fin p)` is an i.i.d. sequence drawn
from the two-component Gaussian location mixture `gaussianLocationMixture α₁ α₂ μ₁ μ₂ S` on
`(Ω, P)`. -/
def IsIIDGaussianLocationMixture {p : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (α₁ α₂ : ℝ) (μ₁ μ₂ : EuclideanSpace ℝ (Fin p)) (S : Matrix (Fin p) (Fin p) ℝ)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin p)) : Prop :=
  iIndepFun X P ∧ ∀ k : ℕ, HasLaw (X k) (gaussianLocationMixture α₁ α₂ μ₁ μ₂ S) P

theorem isIIDGaussianLocationMixture_def {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (α₁ α₂ : ℝ) (μ₁ μ₂ : EuclideanSpace ℝ (Fin p))
    (S : Matrix (Fin p) (Fin p) ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin p)) :
    IsIIDGaussianLocationMixture P α₁ α₂ μ₁ μ₂ S X ↔
      iIndepFun X P ∧ ∀ k : ℕ, HasLaw (X k) (gaussianLocationMixture α₁ α₂ μ₁ μ₂ S) P :=
  Iff.rfl

@[simp, grind =]
theorem isIIDGaussianLocationMixture_iff {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (α₁ α₂ : ℝ) (μ₁ μ₂ : EuclideanSpace ℝ (Fin p))
    (S : Matrix (Fin p) (Fin p) ℝ) (X : ℕ → Ω → EuclideanSpace ℝ (Fin p)) :
    IsIIDGaussianLocationMixture P α₁ α₂ μ₁ μ₂ S X ↔
      iIndepFun X P ∧ ∀ k : ℕ, HasLaw (X k) (gaussianLocationMixture α₁ α₂ μ₁ μ₂ S) P :=
  Iff.rfl

/-- Subtracting the population mean `α₁ • μ₁ + α₂ • μ₂` from an i.i.d. Gaussian location mixture
sample yields an i.i.d. centered Gaussian location mixture sample with separation `μ₂ - μ₁`. -/
theorem IsIIDGaussianLocationMixture.sub_mean {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α₁ α₂ : ℝ} (hsum : α₁ + α₂ = 1)
    {μ₁ μ₂ : EuclideanSpace ℝ (Fin p)} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hX : IsIIDGaussianLocationMixture P α₁ α₂ μ₁ μ₂ S X) :
    IsIIDGaussianLocationMixture P α₁ α₂ (-α₂ • (μ₂ - μ₁)) (α₁ • (μ₂ - μ₁)) S
      (fun k ω ↦ X k ω - (α₁ • μ₁ + α₂ • μ₂)) := by
  let shift : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) :=
    fun x ↦ x - (α₁ • μ₁ + α₂ • μ₂)
  have hmeas : Measurable shift := by fun_prop
  refine ⟨hX.1.comp (fun _ ↦ shift) (fun _ ↦ hmeas), fun k ↦ ?_⟩
  refine ⟨hmeas.comp_aemeasurable (hX.2 k).aemeasurable, ?_⟩
  change P.map (shift ∘ X k) = _
  rw [← AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable (hX.2 k).aemeasurable,
    (hX.2 k).map_eq, map_sub_mean_gaussianLocationMixture hsum μ₁ μ₂ hS]

/-- Sample method-of-moments estimator
$\hat{\boldsymbol{\theta}}_{\mathrm{M}} =
  (\hat{\mathbf{C}}_2 - \beta^{1/3}\gamma^{-2/3}\|\hat{\mathbf{c}}_3\|^{-4/3}
    \hat{\mathbf{c}}_3\hat{\mathbf{c}}_3^\top)^{-1}
  \beta^{-1/3}\gamma^{-1/3}\|\hat{\mathbf{c}}_3\|^{-2/3}\hat{\mathbf{c}}_3$. -/
noncomputable def momSampleEstimator {p n : ℕ} (β γ : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  momPopEstimator β γ (sampleCovMatrix x) (sampleThirdMomentVec x)

theorem momSampleEstimator_def {p n : ℕ} (β γ : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    momSampleEstimator β γ x =
      momPopEstimator β γ (sampleCovMatrix x) (sampleThirdMomentVec x) := by
  unfold momSampleEstimator; rfl

@[simp]
theorem momSampleEstimator_add_const {p n : ℕ} (β γ : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (b : EuclideanSpace ℝ (Fin p)) :
    momSampleEstimator β γ (fun i ↦ x i + b) = momSampleEstimator β γ x := by
  rw [momSampleEstimator_def, sampleCovMatrix_add_const, sampleThirdMomentVec_add_const,
    ← momSampleEstimator_def]

@[fun_prop]
theorem measurable_matrix_inv {p : ℕ} :
    Measurable (Inv.inv : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ) := by
  have hfun : (Inv.inv : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ) =
      fun A ↦ A.det⁻¹ • A.adjugate := by
    ext A i j; simp [Matrix.inv_def]
  rw [hfun]
  have hdet : Continuous (Matrix.det : Matrix (Fin p) (Fin p) ℝ → ℝ) := by
    have hd : (Matrix.det : Matrix (Fin p) (Fin p) ℝ → ℝ) =
        fun A ↦ ∑ σ : Equiv.Perm (Fin p), Equiv.Perm.sign σ • ∏ i : Fin p, A (σ i) i :=
      funext Matrix.det_apply
    rw [hd]; fun_prop
  have hadj : Continuous (Matrix.adjugate : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ by simp only [Matrix.adjugate_apply]; fun_prop
  exact (hdet.measurable.inv).smul hadj.measurable

@[fun_prop]
theorem measurable_momSampleEstimator {p n : ℕ} (β γ : ℝ) :
    Measurable (momSampleEstimator β γ :
      (Fin n → EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (Fin p)) := by
  have hrew : (momSampleEstimator β γ :
      (Fin n → EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (Fin p)) =
      fun x ↦ (sampleCovMatrix x -
        (β ^ ((1 : ℝ) / 3) * γ ^ (-(2 : ℝ) / 3) * ‖sampleThirdMomentVec x‖ ^ (-(4 : ℝ) / 3)) •
          Matrix.vecMulVec (sampleThirdMomentVec x).ofLp
            (sampleThirdMomentVec x).ofLp)⁻¹.toEuclideanLin
        ((β ^ (-(1 : ℝ) / 3) * γ ^ (-(1 : ℝ) / 3) * ‖sampleThirdMomentVec x‖ ^ (-(2 : ℝ) / 3)) •
          sampleThirdMomentVec x) := by
    ext x i
    rw [momSampleEstimator_def, momPopEstimator_def, momPopMatrix_def]
  rw [hrew]
  have hmat : Measurable (fun x : Fin n → EuclideanSpace ℝ (Fin p) ↦
      sampleCovMatrix x -
        (β ^ ((1 : ℝ) / 3) * γ ^ (-(2 : ℝ) / 3) * ‖sampleThirdMomentVec x‖ ^ (-(4 : ℝ) / 3)) •
          Matrix.vecMulVec (sampleThirdMomentVec x).ofLp
            (sampleThirdMomentVec x).ofLp) := by
    refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    have hcov : Measurable (fun x : Fin n → EuclideanSpace ℝ (Fin p) ↦ sampleCovMatrix x i j) :=
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_sampleCovMatrix)
    have hc3_i : Measurable (fun x : Fin n → EuclideanSpace ℝ (Fin p) ↦
        (sampleThirdMomentVec x).ofLp i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comp measurable_sampleThirdMomentVec
    have hc3_j : Measurable (fun x : Fin n → EuclideanSpace ℝ (Fin p) ↦
        (sampleThirdMomentVec x).ofLp j) :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).measurable.comp measurable_sampleThirdMomentVec
    have hc3_n : Measurable (fun x : Fin n → EuclideanSpace ℝ (Fin p) ↦
        ‖sampleThirdMomentVec x‖ ^ (-(4 : ℝ) / 3)) :=
      (continuous_norm.measurable.comp measurable_sampleThirdMomentVec).pow_const _
    exact hcov.sub ((measurable_const.mul hc3_n).mul (hc3_i.mul hc3_j))
  have hinv := measurable_matrix_inv.comp hmat
  have hvec : Measurable (fun x : Fin n → EuclideanSpace ℝ (Fin p) ↦
      (β ^ (-(1 : ℝ) / 3) * γ ^ (-(1 : ℝ) / 3) * ‖sampleThirdMomentVec x‖ ^ (-(2 : ℝ) / 3)) •
        sampleThirdMomentVec x) := by
    have hc3_n : Measurable (fun x : Fin n → EuclideanSpace ℝ (Fin p) ↦
        ‖sampleThirdMomentVec x‖ ^ (-(2 : ℝ) / 3)) :=
      (continuous_norm.measurable.comp measurable_sampleThirdMomentVec).pow_const _
    exact (measurable_const.mul hc3_n).smul measurable_sampleThirdMomentVec
  refine (WithLp.measurable_toLp 2 (Fin p → ℝ)).comp (Measurable.of_eval fun i ↦ ?_)
  have hcoord : (fun x : Fin n → EuclideanSpace ℝ (Fin p) ↦
      ((sampleCovMatrix x -
        (β ^ ((1 : ℝ) / 3) * γ ^ (-(2 : ℝ) / 3) * ‖sampleThirdMomentVec x‖ ^ (-(4 : ℝ) / 3)) •
          Matrix.vecMulVec (sampleThirdMomentVec x).ofLp
            (sampleThirdMomentVec x).ofLp)⁻¹.toEuclideanLin
        ((β ^ (-(1 : ℝ) / 3) * γ ^ (-(1 : ℝ) / 3) * ‖sampleThirdMomentVec x‖ ^ (-(2 : ℝ) / 3)) •
          sampleThirdMomentVec x)).ofLp i) =
      fun x ↦ ∑ j : Fin p,
        (sampleCovMatrix x -
          (β ^ ((1 : ℝ) / 3) * γ ^ (-(2 : ℝ) / 3) * ‖sampleThirdMomentVec x‖ ^ (-(4 : ℝ) / 3)) •
            Matrix.vecMulVec (sampleThirdMomentVec x).ofLp
              (sampleThirdMomentVec x).ofLp)⁻¹ i j *
        ((β ^ (-(1 : ℝ) / 3) * γ ^ (-(1 : ℝ) / 3) * ‖sampleThirdMomentVec x‖ ^ (-(2 : ℝ) / 3)) •
          sampleThirdMomentVec x).ofLp j := by
    ext x
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hsum : Measurable (fun x : Fin n → EuclideanSpace ℝ (Fin p) ↦ ∑ j : Fin p,
      (sampleCovMatrix x -
        (β ^ ((1 : ℝ) / 3) * γ ^ (-(2 : ℝ) / 3) * ‖sampleThirdMomentVec x‖ ^ (-(4 : ℝ) / 3)) •
          Matrix.vecMulVec (sampleThirdMomentVec x).ofLp
            (sampleThirdMomentVec x).ofLp)⁻¹ i j *
      ((β ^ (-(1 : ℝ) / 3) * γ ^ (-(1 : ℝ) / 3) * ‖sampleThirdMomentVec x‖ ^ (-(2 : ℝ) / 3)) •
        sampleThirdMomentVec x).ofLp j) :=
    Finset.measurable_sum Finset.univ fun j _ ↦
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hinv)).mul
        ((measurable_pi_apply j).comp ((WithLp.measurable_ofLp 2 (Fin p → ℝ)).comp hvec))
  exact hcoord ▸ hsum

end SampleSetup

/-! ### 2. Joint Limiting Distribution of `(vec(Ĉ₂), ĉ₃)` -/

section JointLimiting

/-- Centering correction matrix
$\mathbf{B} := 2\boldsymbol{\Sigma} + 2\beta\mathbf{h}\mathbf{h}^\top +
  (\mathrm{tr}(\boldsymbol{\Sigma}) + \beta\|\mathbf{h}\|^2)\mathbf{I}_p$
appearing in the asymptotic expansion of $\sqrt{n}(\hat{\mathbf{c}}_3 - \mathbf{c}_3)$. -/
noncomputable def momCenteringMatrix {p : ℕ} (α₁ α₂ : ℝ) (h : EuclideanSpace ℝ (Fin p))
    (S : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  let β := mixtureBeta α₁ α₂
  (2 : ℝ) • S + (2 * β) • Matrix.vecMulVec h.ofLp h.ofLp +
    (S.trace + β * ‖h‖ ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ)

theorem momCenteringMatrix_def {p : ℕ} (α₁ α₂ : ℝ) (h : EuclideanSpace ℝ (Fin p))
    (S : Matrix (Fin p) (Fin p) ℝ) :
    momCenteringMatrix α₁ α₂ h S =
      (2 : ℝ) • S + (2 * mixtureBeta α₁ α₂) • Matrix.vecMulVec h.ofLp h.ofLp +
        (S.trace + mixtureBeta α₁ α₂ * ‖h‖ ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
  unfold momCenteringMatrix; rfl

theorem isSymm_momCenteringMatrix {p : ℕ} (α₁ α₂ : ℝ) (h : EuclideanSpace ℝ (Fin p))
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) :
    (momCenteringMatrix α₁ α₂ h S).IsSymm := by
  have hS_symm : Sᵀ = S := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
  rw [IsSymm, momCenteringMatrix_def, transpose_add, transpose_add, transpose_smul,
    transpose_smul, transpose_smul, hS_symm, transpose_vecMulVec, transpose_one]

theorem momCenteringMatrix_eq_two_mul_cov {p : ℕ} {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hsum : α₁ + α₂ = 1) (h : EuclideanSpace ℝ (Fin p))
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) :
    let C₂ := popCovMatrix (gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S)
    momCenteringMatrix α₁ α₂ h S = (2 : ℝ) • C₂ + C₂.trace • (1 : Matrix (Fin p) (Fin p) ℝ) := by
  dsimp only
  rw [cov_x hα₁ hα₂ hsum h hS, trace_add, trace_smul, smul_eq_mul]
  have htr : (Matrix.vecMulVec h.ofLp h.ofLp).trace = ‖h‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, RCLike.inner_apply,
      conj_trivial]
  rw [htr, momCenteringMatrix_def, smul_add, smul_smul, add_assoc]

/-- The 6 covariance blocks $\mathbf{V}_{k,\ell}$ ($1 \le k, \ell \le 3$) of
$(\mathbf{x}, \mathbf{x} \otimes \mathbf{x}, \|\mathbf{x}\|^2\mathbf{x})$ under the centered
Gaussian location mixture, assembled into a $(p + p^2 + p) \times (p + p^2 + p)$ block matrix. -/
@[expose] noncomputable def momMomentBlockMatrix {p : ℕ} (α₁ α₂ : ℝ) (h : EuclideanSpace ℝ (Fin p))
    (S : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin p ⊕ (Fin p × Fin p) ⊕ Fin p) (Fin p ⊕ (Fin p × Fin p) ⊕ Fin p) ℝ :=
  let μ_mix := gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S
  let V₁₁ := popCovMatrix μ_mix
  let V₁₂ := ∫ x, Matrix.vecMulVec x.ofLp (fun kl : Fin p × Fin p ↦ x kl.1 * x kl.2) ∂μ_mix
  let V₁₃ := ∫ x, Matrix.vecMulVec x.ofLp (‖x‖ ^ 2 • x).ofLp ∂μ_mix
  let m₂ := ∫ y, (fun kl : Fin p × Fin p ↦ y kl.1 * y kl.2) ∂μ_mix
  let V₂₂ := ∫ x, Matrix.vecMulVec ((fun kl : Fin p × Fin p ↦ x kl.1 * x kl.2) - m₂)
    ((fun kl : Fin p × Fin p ↦ x kl.1 * x kl.2) - m₂) ∂μ_mix
  let V₂₃ := ∫ x, Matrix.vecMulVec ((fun kl : Fin p × Fin p ↦ x kl.1 * x kl.2) - m₂)
    (‖x‖ ^ 2 • x - popThirdMomentVec μ_mix).ofLp ∂μ_mix
  let V₃₃ := ∫ x, Matrix.vecMulVec (‖x‖ ^ 2 • x - popThirdMomentVec μ_mix).ofLp
    (‖x‖ ^ 2 • x - popThirdMomentVec μ_mix).ofLp ∂μ_mix
  Matrix.of fun a b ↦
    match a, b with
    | Sum.inl i, Sum.inl j => V₁₁ i j
    | Sum.inl i, Sum.inr (Sum.inl kl) => V₁₂ i kl
    | Sum.inl i, Sum.inr (Sum.inr j) => V₁₃ i j
    | Sum.inr (Sum.inl kl), Sum.inl j => V₁₂ j kl
    | Sum.inr (Sum.inl kl), Sum.inr (Sum.inl rs) => V₂₂ kl rs
    | Sum.inr (Sum.inl kl), Sum.inr (Sum.inr j) => V₂₃ kl j
    | Sum.inr (Sum.inr i), Sum.inl j => V₁₃ j i
    | Sum.inr (Sum.inr i), Sum.inr (Sum.inl rs) => V₂₃ rs i
    | Sum.inr (Sum.inr i), Sum.inr (Sum.inr j) => V₃₃ i j

theorem momMomentBlockMatrix_def {p : ℕ} (α₁ α₂ : ℝ) (h : EuclideanSpace ℝ (Fin p))
    (S : Matrix (Fin p) (Fin p) ℝ) :
    momMomentBlockMatrix α₁ α₂ h S =
      let μ_mix := gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S
      let V₁₁ := popCovMatrix μ_mix
      let V₁₂ := ∫ x, Matrix.vecMulVec x.ofLp (fun kl : Fin p × Fin p ↦ x kl.1 * x kl.2) ∂μ_mix
      let V₁₃ := ∫ x, Matrix.vecMulVec x.ofLp (‖x‖ ^ 2 • x).ofLp ∂μ_mix
      let m₂ := ∫ y, (fun kl : Fin p × Fin p ↦ y kl.1 * y kl.2) ∂μ_mix
      let V₂₂ := ∫ x, Matrix.vecMulVec ((fun kl : Fin p × Fin p ↦ x kl.1 * x kl.2) - m₂)
        ((fun kl : Fin p × Fin p ↦ x kl.1 * x kl.2) - m₂) ∂μ_mix
      let V₂₃ := ∫ x, Matrix.vecMulVec ((fun kl : Fin p × Fin p ↦ x kl.1 * x kl.2) - m₂)
        (‖x‖ ^ 2 • x - popThirdMomentVec μ_mix).ofLp ∂μ_mix
      let V₃₃ := ∫ x, Matrix.vecMulVec (‖x‖ ^ 2 • x - popThirdMomentVec μ_mix).ofLp
        (‖x‖ ^ 2 • x - popThirdMomentVec μ_mix).ofLp ∂μ_mix
      Matrix.of fun a b ↦
        match a, b with
        | Sum.inl i, Sum.inl j => V₁₁ i j
        | Sum.inl i, Sum.inr (Sum.inl kl) => V₁₂ i kl
        | Sum.inl i, Sum.inr (Sum.inr j) => V₁₃ i j
        | Sum.inr (Sum.inl kl), Sum.inl j => V₁₂ j kl
        | Sum.inr (Sum.inl kl), Sum.inr (Sum.inl rs) => V₂₂ kl rs
        | Sum.inr (Sum.inl kl), Sum.inr (Sum.inr j) => V₂₃ kl j
        | Sum.inr (Sum.inr i), Sum.inl j => V₁₃ j i
        | Sum.inr (Sum.inr i), Sum.inr (Sum.inl rs) => V₂₃ rs i
        | Sum.inr (Sum.inr i), Sum.inr (Sum.inr j) => V₃₃ i j := by
  unfold momMomentBlockMatrix; rfl

/-- Linear transformation matrix
$\begin{pmatrix} \mathbf{0} & \mathbf{I}_{p^2} & \mathbf{0} \\
-\mathbf{B} & \mathbf{0} & \mathbf{I}_p \end{pmatrix}$
mapping $(\mathbf{x}, \mathbf{x} \otimes \mathbf{x}, \|\mathbf{x}\|^2\mathbf{x})$ to the
influence function of $(\mathrm{vec}(\hat{\mathbf{C}}_2), \hat{\mathbf{c}}_3)$. -/
@[expose] noncomputable def momJointInfluenceMatrix {p : ℕ} (α₁ α₂ : ℝ)
    (h : EuclideanSpace ℝ (Fin p)) (S : Matrix (Fin p) (Fin p) ℝ) :
    Matrix ((Fin p × Fin p) ⊕ Fin p) (Fin p ⊕ (Fin p × Fin p) ⊕ Fin p) ℝ :=
  let B := momCenteringMatrix α₁ α₂ h S
  Matrix.of fun a b ↦
    match a, b with
    | Sum.inl _, Sum.inl _ => 0
    | Sum.inl kl, Sum.inr (Sum.inl rs) => if kl = rs then 1 else 0
    | Sum.inl _, Sum.inr (Sum.inr _) => 0
    | Sum.inr i, Sum.inl j => -B i j
    | Sum.inr _, Sum.inr (Sum.inl _) => 0
    | Sum.inr i, Sum.inr (Sum.inr j) => if i = j then 1 else 0

theorem momJointInfluenceMatrix_def {p : ℕ} (α₁ α₂ : ℝ) (h : EuclideanSpace ℝ (Fin p))
    (S : Matrix (Fin p) (Fin p) ℝ) :
    momJointInfluenceMatrix α₁ α₂ h S =
      Matrix.of fun a b ↦
        match a, b with
        | Sum.inl _, Sum.inl _ => 0
        | Sum.inl kl, Sum.inr (Sum.inl rs) => if kl = rs then 1 else 0
        | Sum.inl _, Sum.inr (Sum.inr _) => 0
        | Sum.inr i, Sum.inl j => -(momCenteringMatrix α₁ α₂ h S) i j
        | Sum.inr _, Sum.inr (Sum.inl _) => 0
        | Sum.inr i, Sum.inr (Sum.inr j) => if i = j then 1 else 0 := by
  unfold momJointInfluenceMatrix; rfl

/-- Joint asymptotic covariance matrix
$\boldsymbol{\Theta} = \mathbf{M} \mathbf{V} \mathbf{M}^\top$ of
$\sqrt{n}(\mathrm{vec}(\hat{\mathbf{C}}_2 - \mathbf{C}_2), \hat{\mathbf{c}}_3 - \mathbf{c}_3)$.
-/
noncomputable def momJointLimitingCov {p : ℕ} (α₁ α₂ : ℝ) (h : EuclideanSpace ℝ (Fin p))
    (S : Matrix (Fin p) (Fin p) ℝ) :
    Matrix ((Fin p × Fin p) ⊕ Fin p) ((Fin p × Fin p) ⊕ Fin p) ℝ :=
  momJointInfluenceMatrix α₁ α₂ h S * momMomentBlockMatrix α₁ α₂ h S *
    (momJointInfluenceMatrix α₁ α₂ h S)ᵀ

theorem momJointLimitingCov_def {p : ℕ} (α₁ α₂ : ℝ) (h : EuclideanSpace ℝ (Fin p))
    (S : Matrix (Fin p) (Fin p) ℝ) :
    momJointLimitingCov α₁ α₂ h S =
      momJointInfluenceMatrix α₁ α₂ h S * momMomentBlockMatrix α₁ α₂ h S *
        (momJointInfluenceMatrix α₁ α₂ h S)ᵀ := by
  unfold momJointLimitingCov; rfl

/-- Pack a sample second-moment matrix difference `ΔC₂` and third-moment vector difference `Δc₃`
into `EuclideanSpace ℝ ((Fin p × Fin p) ⊕ Fin p)` as `(vec(ΔC₂), Δc₃)`. -/
noncomputable def packVecPair {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ)
    (v : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ ((Fin p × Fin p) ⊕ Fin p) :=
  WithLp.toLp 2 fun a ↦
    match a with
    | Sum.inl kl => M.vec kl
    | Sum.inr j => v j

theorem packVecPair_def {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ)
    (v : EuclideanSpace ℝ (Fin p)) :
    packVecPair M v = WithLp.toLp 2 (fun a ↦
      match a with
      | Sum.inl kl => M.vec kl
      | Sum.inr j => v j) := by
  unfold packVecPair; rfl

@[simp, grind =]
theorem packVecPair_apply_inl {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ)
    (v : EuclideanSpace ℝ (Fin p)) (kl : Fin p × Fin p) :
    packVecPair M v (Sum.inl kl) = M kl.2 kl.1 := by
  simp [packVecPair_def]

@[simp, grind =]
theorem packVecPair_apply_inr {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ)
    (v : EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    packVecPair M v (Sum.inr j) = v j := by
  simp [packVecPair_def]

/-- Sample influence summand
$\mathbf{g}(\mathbf{x}_i) =
  \begin{pmatrix}
    \mathrm{vec}(\mathbf{x}_i \mathbf{x}_i^\top - \mathbf{C}_2) \\
    (\|\mathbf{x}_i\|^2\mathbf{x}_i - \mathbf{c}_3) - \mathbf{B}\mathbf{x}_i
  \end{pmatrix}$
from Lemma `\label{lem:joint_limiting}` (`main.tex` lines 773–776). -/
noncomputable def momJointInfluenceSummand {p : ℕ} (α₁ α₂ : ℝ) (h : EuclideanSpace ℝ (Fin p))
    (S : Matrix (Fin p) (Fin p) ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ ((Fin p × Fin p) ⊕ Fin p) :=
  let μ_mix := gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S
  let C₂ := popCovMatrix μ_mix
  let c₃ := popThirdMomentVec μ_mix
  let B := momCenteringMatrix α₁ α₂ h S
  packVecPair (Matrix.vecMulVec x.ofLp x.ofLp - C₂)
    ((‖x‖ ^ 2 • x - c₃) - B.toEuclideanLin x)

theorem momJointInfluenceSummand_def {p : ℕ} (α₁ α₂ : ℝ) (h : EuclideanSpace ℝ (Fin p))
    (S : Matrix (Fin p) (Fin p) ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    momJointInfluenceSummand α₁ α₂ h S x =
      packVecPair
        (Matrix.vecMulVec x.ofLp x.ofLp -
          popCovMatrix (gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S))
        ((‖x‖ ^ 2 • x -
            popThirdMomentVec (gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S)) -
          (momCenteringMatrix α₁ α₂ h S).toEuclideanLin x) := by
  unfold momJointInfluenceSummand; rfl

private noncomputable def jointMomentEmbedding {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p ⊕ (Fin p × Fin p) ⊕ Fin p) :=
  WithLp.toLp 2 fun a ↦
    match a with
    | Sum.inl i => x i
    | Sum.inr (Sum.inl kl) => x kl.1 * x kl.2
    | Sum.inr (Sum.inr j) => (‖x‖ ^ 2 • x) j

@[fun_prop]
private theorem measurable_jointMomentEmbedding {p : ℕ} :
    Measurable (jointMomentEmbedding :
      EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p ⊕ (Fin p × Fin p) ⊕ Fin p)) := by
  refine (WithLp.measurable_toLp 2 (Fin p ⊕ (Fin p × Fin p) ⊕ Fin p → ℝ)).comp
    (Measurable.of_eval fun a ↦ ?_)
  rcases a with i | (kl | j)
  · exact (EuclideanSpace.proj (𝕜 := ℝ) i).measurable
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) kl.1).measurable).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) kl.2).measurable)
  · simp only [PiLp.smul_apply, smul_eq_mul]
    exact (continuous_norm.measurable.pow_const 2).mul (EuclideanSpace.proj (𝕜 := ℝ) j).measurable

private theorem memLp_jointMomentEmbedding {p : ℕ} (α₁ α₂ : ℝ)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin p)) (S : Matrix (Fin p) (Fin p) ℝ) :
    MemLp (jointMomentEmbedding :
        EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p ⊕ (Fin p × Fin p) ⊕ Fin p)) 2
      (gaussianLocationMixture α₁ α₂ μ₁ μ₂ S) := by
  refine memLp_of_norm_le_pow_gaussianLocationMixture α₁ α₂ μ₁ μ₂ S 2
    measurable_jointMomentEmbedding (C := (p + p * p + p : ℝ) + 1) (d := 3) fun x ↦ ?_
  have h1x : 1 ≤ 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg x)
  have h1x_pow (k : ℕ) (hk : k ≤ 3) : ‖x‖ ^ k ≤ (1 + ‖x‖) ^ 3 :=
    (pow_le_pow_left₀ (norm_nonneg x) (le_add_of_nonneg_left zero_le_one) k).trans
      (pow_le_pow_right₀ h1x hk)
  have habs (a : Fin p ⊕ (Fin p × Fin p) ⊕ Fin p) :
      |jointMomentEmbedding x a| ≤ (1 + ‖x‖) ^ 3 := by
    rcases a with i | (⟨k, l⟩ | j)
    · have hi : |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
      exact hi.trans (by simpa only [pow_one] using h1x_pow 1 (by norm_num))
    · have hk : |x k| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x k
      have hl : |x l| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x l
      have hkl : |x k * x l| ≤ ‖x‖ ^ 2 := by
        rw [abs_mul, sq]; exact mul_le_mul hk hl (abs_nonneg _) (norm_nonneg x)
      exact hkl.trans (h1x_pow 2 (by norm_num))
    · have hj : |x j| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j
      have hnj : |(‖x‖ ^ 2 • x) j| ≤ ‖x‖ ^ 3 := by
        simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_pow, abs_norm]
        calc ‖x‖ ^ 2 * |x j| ≤ ‖x‖ ^ 2 * ‖x‖ := mul_le_mul_of_nonneg_left hj (sq_nonneg _)
          _ = ‖x‖ ^ 3 := by ring
      exact hnj.trans (h1x_pow 3 le_rfl)
  have hentry_sq (a : Fin p ⊕ (Fin p × Fin p) ⊕ Fin p) :
      (jointMomentEmbedding x a) ^ 2 ≤ ((1 + ‖x‖) ^ 3) ^ 2 := by
    nlinarith [habs a, abs_nonneg (jointMomentEmbedding x a), sq_abs (jointMomentEmbedding x a),
      pow_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖x‖) 3]
  have hnorm_sq : ‖jointMomentEmbedding x‖ ^ 2 ≤
      (((p + p * p + p : ℝ) + 1) * (1 + ‖x‖) ^ 3) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ a : Fin p ⊕ (Fin p × Fin p) ⊕ Fin p, ‖jointMomentEmbedding x a‖ ^ 2
        ≤ ∑ _a : Fin p ⊕ (Fin p × Fin p) ⊕ Fin p, ((1 + ‖x‖) ^ 3) ^ 2 :=
          Finset.sum_le_sum fun a _ ↦ by simpa only [Real.norm_eq_abs, sq_abs] using hentry_sq a
      _ = (Fintype.card (Fin p ⊕ (Fin p × Fin p) ⊕ Fin p) : ℝ) * ((1 + ‖x‖) ^ 3) ^ 2 := by
          simp [Finset.sum_const]
      _ ≤ (((p + p * p + p : ℝ) + 1) * (1 + ‖x‖) ^ 3) ^ 2 := by
          simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.cast_add,
            Nat.cast_mul]
          have hpos : 0 ≤ (p + p * p + p : ℝ) := by positivity
          nlinarith [sq_nonneg ((1 + ‖x‖) ^ 3)]
  have hpos_rhs : 0 ≤ ((p + p * p + p : ℝ) + 1) * (1 + ‖x‖) ^ 3 := by positivity
  nlinarith [norm_nonneg (jointMomentEmbedding x), hpos_rhs]

private theorem integral_jointMomentEmbedding_centered {p : ℕ} {α₁ α₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hsum : α₁ + α₂ = 1) (h : EuclideanSpace ℝ (Fin p))
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    (a : Fin p ⊕ (Fin p × Fin p) ⊕ Fin p) :
    (∫ x, jointMomentEmbedding x
        ∂(gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S)) a =
      match a with
      | Sum.inl _ => 0
      | Sum.inr (Sum.inl kl) =>
          popCovMatrix (gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S) kl.2 kl.1
      | Sum.inr (Sum.inr j) =>
          popThirdMomentVec (gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S) j := by
  let μ_mix := gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S
  have hprob := isProbabilityMeasure_gaussianLocationMixture hα₁ hα₂ hsum (-α₂ • h) (α₁ • h) S
  have hint := (memLp_jointMomentEmbedding α₁ α₂ (-α₂ • h) (α₁ • h) S).integrable one_le_two
  have ha_eq : (∫ x, jointMomentEmbedding x ∂μ_mix) a =
      ∫ x, jointMomentEmbedding x a ∂μ_mix := by
    simpa only [EuclideanSpace.coe_proj] using
      ((EuclideanSpace.proj (𝕜 := ℝ) a).integral_comp_comm hint).symm
  rw [ha_eq]
  rcases a with i | (⟨k, l⟩ | j)
  · dsimp only [jointMomentEmbedding, WithLp.ofLp_toLp]
    have hm := congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v i)
      (popMeanVec_gaussianLocationMixture_centered hα₁ hα₂ h S)
    rw [popMeanVec_def] at hm
    have hproj_i : ∫ x : EuclideanSpace ℝ (Fin p), x.ofLp i ∂μ_mix =
        (∫ x : EuclideanSpace ℝ (Fin p), x ∂μ_mix).ofLp i := by
      simpa only [EuclideanSpace.coe_proj, id_eq] using
        (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
          ((memLp_id_gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S 1).integrable le_rfl)
    rw [hproj_i]; exact hm
  · dsimp only [jointMomentEmbedding, WithLp.ofLp_toLp]
    have hint_kl (μ : EuclideanSpace ℝ (Fin p)) :
        Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦ x k * x l) (multivariateGaussian μ S) :=
      integrable_of_eval_mvPolynomial_eq μ S (MvPolynomial.X k * MvPolynomial.X l) fun x ↦ by simp
    rw [integral_gaussianLocationMixture_of_integrable hα₁ hα₂ (hint_kl _) (hint_kl _),
      cov_x hα₁ hα₂ hsum h hS]
    simp only [integral_mul_eval_multivariateGaussian _ hS, PiLp.smul_apply, smul_eq_mul,
      Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, mixtureBeta_def]
    have hS_symm : S l k = S k l :=
      ((Matrix.isHermitian_iff_isSymm.mp hS.isHermitian).apply l k).symm
    rw [hS_symm]
    linear_combination (S k l + α₁ * α₂ * h k * h l) * hsum
  · dsimp only [jointMomentEmbedding, WithLp.ofLp_toLp]
    have hint_3 : Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦ ‖x‖ ^ 2 • x) μ_mix := by
      refine memLp_one_iff_integrable.mp
        (memLp_of_norm_le_pow_gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S 1
          (by fun_prop) (C := 1) (d := 3) fun x ↦ ?_)
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg ‖x‖), one_mul]
      have h0 : 0 ≤ ‖x‖ := norm_nonneg x; nlinarith
    rw [popThirdMomentVec_def, popMeanVec_gaussianLocationMixture_centered hα₁ hα₂ h S]
    simp only [sub_zero]
    simpa only [EuclideanSpace.coe_proj] using
      (EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm hint_3

private theorem tauCeti_covMatrix_jointMomentEmbedding {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hsum : α₁ + α₂ = 1) (h : EuclideanSpace ℝ (Fin p))
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    {X₀ : Ω → EuclideanSpace ℝ (Fin p)}
    (hX₀ : HasLaw X₀ (gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S) P) :
    TauCeti.covMatrix (P.map (jointMomentEmbedding ∘ X₀)) = momMomentBlockMatrix α₁ α₂ h S := by
  let μ_mix := gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S
  have hprob := isProbabilityMeasure_gaussianLocationMixture hα₁ hα₂ hsum (-α₂ • h) (α₁ • h) S
  have hLp_mix := memLp_jointMomentEmbedding α₁ α₂ (-α₂ • h) (α₁ • h) S
  have hLp_P : MemLp (jointMomentEmbedding ∘ X₀) 2 P :=
    (memLp_map_measure_iff measurable_jointMomentEmbedding.aestronglyMeasurable
      hX₀.aemeasurable).mp (hX₀.map_eq ▸ hLp_mix)
  have hcoord_Lp (a : Fin p ⊕ (Fin p × Fin p) ⊕ Fin p) :
      MemLp (fun x ↦ jointMomentEmbedding x a) 2 μ_mix :=
    (EuclideanSpace.proj (𝕜 := ℝ) a).comp_memLp' hLp_mix
  have hcoord_mean (a : Fin p ⊕ (Fin p × Fin p) ⊕ Fin p) :
      ∫ x, jointMomentEmbedding x a ∂μ_mix = (∫ x, jointMomentEmbedding x ∂μ_mix) a := by
    simpa only [EuclideanSpace.coe_proj] using
      (EuclideanSpace.proj (𝕜 := ℝ) a).integral_comp_comm (hLp_mix.integrable one_le_two)
  have hcov_eq (a b : Fin p ⊕ (Fin p × Fin p) ⊕ Fin p) :
      cov[(fun x ↦ jointMomentEmbedding x a) ∘ X₀,
        (fun x ↦ jointMomentEmbedding x b) ∘ X₀; P] =
      ∫ x, (jointMomentEmbedding x a - (∫ y, jointMomentEmbedding y ∂μ_mix) a) *
        (jointMomentEmbedding x b - (∫ y, jointMomentEmbedding y ∂μ_mix) b) ∂μ_mix := by
    have ha_meas : AEStronglyMeasurable (fun x ↦ jointMomentEmbedding x a) (P.map X₀) := by
      rw [hX₀.map_eq]; exact (hcoord_Lp a).aestronglyMeasurable
    have hb_meas : AEStronglyMeasurable (fun x ↦ jointMomentEmbedding x b) (P.map X₀) := by
      rw [hX₀.map_eq]; exact (hcoord_Lp b).aestronglyMeasurable
    have hcomp :
        cov[(fun x ↦ jointMomentEmbedding x a) ∘ X₀,
          (fun x ↦ jointMomentEmbedding x b) ∘ X₀; P] =
        cov[fun x ↦ jointMomentEmbedding x a, fun x ↦ jointMomentEmbedding x b;
          gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S] := by
      rw [← hX₀.map_eq]
      exact (covariance_map ha_meas hb_meas hX₀.aemeasurable).symm
    rw [hcomp, covariance]
    congr 1; ext x
    rw [hcoord_mean a, hcoord_mean b]
  have hint_mat {m n : Type} [Fintype m] [Fintype n]
      {u : EuclideanSpace ℝ (Fin p) → m → ℝ} {v : EuclideanSpace ℝ (Fin p) → n → ℝ}
      (hu : ∀ r, MemLp (fun x ↦ u x r) 2 μ_mix) (hv : ∀ s, MemLp (fun x ↦ v x s) 2 μ_mix)
      (r : m) (s : n) :
      (∫ x, Matrix.vecMulVec (u x) (v x) ∂μ_mix) r s = ∫ x, u x r * v x s ∂μ_mix := by
    have hF : Integrable (fun x ↦ Matrix.vecMulVec (u x) (v x)) μ_mix :=
      integrable_matrix_iff.mpr fun r' s' ↦ (hu r').integrable_mul (hv s')
    exact (integral_matrix_apply hF r s).trans rfl
  have hL1 (i : Fin p) : MemLp (fun x : EuclideanSpace ℝ (Fin p) ↦ x i - 0) 2 μ_mix := by
    have hi : (fun x : EuclideanSpace ℝ (Fin p) ↦ x i - 0) =
        fun x ↦ jointMomentEmbedding x (Sum.inl i) := by
      ext x; simp [jointMomentEmbedding]
    rw [hi]; exact hcoord_Lp (Sum.inl i)
  have hL2 (kl : Fin p × Fin p) :
      MemLp (fun x : EuclideanSpace ℝ (Fin p) ↦ x kl.1 * x kl.2 - popCovMatrix μ_mix kl.2 kl.1)
        2 μ_mix :=
    (hcoord_Lp (Sum.inr (Sum.inl kl))).sub (memLp_const _)
  have hL3 (j : Fin p) :
      MemLp (fun x : EuclideanSpace ℝ (Fin p) ↦
        (‖x‖ ^ 2 • x) j - popThirdMomentVec μ_mix j) 2 μ_mix :=
    (hcoord_Lp (Sum.inr (Sum.inr j))).sub (memLp_const _)
  have hm₂_eq (kl : Fin p × Fin p) :
      (∫ y, (fun rs : Fin p × Fin p ↦ y rs.1 * y rs.2) ∂μ_mix) kl =
        popCovMatrix μ_mix kl.2 kl.1 := by
    have hpi : (∫ y : EuclideanSpace ℝ (Fin p),
        (fun rs : Fin p × Fin p ↦ y rs.1 * y rs.2) ∂μ_mix) kl =
        ∫ y : EuclideanSpace ℝ (Fin p), y kl.1 * y kl.2 ∂μ_mix :=
      MeasureTheory.eval_integral (fun rs ↦ (hcoord_Lp (Sum.inr (Sum.inl rs))).integrable
        one_le_two) kl
    rw [hpi]
    change ∫ x, jointMomentEmbedding x (Sum.inr (Sum.inl kl)) ∂μ_mix = _
    rw [hcoord_mean (Sum.inr (Sum.inl kl)),
      integral_jointMomentEmbedding_centered hα₁ hα₂ hsum h hS]
  have hcross12 (i : Fin p) (rs : Fin p × Fin p) :
      ∫ x, (jointMomentEmbedding x (Sum.inl i) - 0) *
          (jointMomentEmbedding x (Sum.inr (Sum.inl rs)) - popCovMatrix μ_mix rs.2 rs.1) ∂μ_mix =
        (∫ x, Matrix.vecMulVec x.ofLp (fun kl : Fin p × Fin p ↦ x kl.1 * x kl.2) ∂μ_mix) i rs := by
    have h0 : popCovMatrix μ_mix rs.2 rs.1 =
        ∫ x, jointMomentEmbedding x (Sum.inr (Sum.inl rs)) ∂μ_mix := by
      rw [hcoord_mean, integral_jointMomentEmbedding_centered hα₁ hα₂ hsum h hS]
    have hmean_i : ∫ x, jointMomentEmbedding x (Sum.inl i) ∂μ_mix = 0 := by
      rw [hcoord_mean, integral_jointMomentEmbedding_centered hα₁ hα₂ hsum h hS]
    have hF12 : Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦
        Matrix.vecMulVec x.ofLp (fun kl : Fin p × Fin p ↦ x kl.1 * x kl.2)) μ_mix :=
      integrable_matrix_iff.mpr fun r s ↦
        (hcoord_Lp (Sum.inl r)).integrable_mul (hcoord_Lp (Sum.inr (Sum.inl s)))
    have hmat12 : (∫ x, Matrix.vecMulVec x.ofLp (fun kl : Fin p × Fin p ↦ x kl.1 * x kl.2)
          ∂μ_mix) i rs =
        ∫ x, jointMomentEmbedding x (Sum.inl i) *
          jointMomentEmbedding x (Sum.inr (Sum.inl rs)) ∂μ_mix :=
      (integral_matrix_apply hF12 i rs).trans rfl
    rw [hmat12]
    calc ∫ x, (jointMomentEmbedding x (Sum.inl i) - 0) *
            (jointMomentEmbedding x (Sum.inr (Sum.inl rs)) - popCovMatrix μ_mix rs.2 rs.1) ∂μ_mix
        = cov[fun x ↦ jointMomentEmbedding x (Sum.inl i),
            fun x ↦ jointMomentEmbedding x (Sum.inr (Sum.inl rs)) - popCovMatrix μ_mix rs.2 rs.1;
            μ_mix] := by
          rw [covariance]
          have hsub_int : ∫ x, (jointMomentEmbedding x (Sum.inr (Sum.inl rs)) -
              popCovMatrix μ_mix rs.2 rs.1) ∂μ_mix = 0 := by
            rw [integral_sub ((hcoord_Lp (Sum.inr (Sum.inl rs))).integrable one_le_two)
              (integrable_const _), integral_const, probReal_univ, one_smul, h0, sub_self]
          simp [hmean_i, hsub_int]
      _ = cov[fun x ↦ jointMomentEmbedding x (Sum.inl i),
            fun x ↦ jointMomentEmbedding x (Sum.inr (Sum.inl rs)); μ_mix] :=
          covariance_sub_const_right ((hcoord_Lp (Sum.inr (Sum.inl rs))).integrable one_le_two) _
      _ = ∫ x, jointMomentEmbedding x (Sum.inl i) *
            jointMomentEmbedding x (Sum.inr (Sum.inl rs)) ∂μ_mix := by
          rw [covariance]
          have hsub : ∀ x, (jointMomentEmbedding x (Sum.inl i) -
              ∫ y, jointMomentEmbedding y (Sum.inl i) ∂μ_mix) *
              (jointMomentEmbedding x (Sum.inr (Sum.inl rs)) -
                ∫ y, jointMomentEmbedding y (Sum.inr (Sum.inl rs)) ∂μ_mix) =
              jointMomentEmbedding x (Sum.inl i) *
                jointMomentEmbedding x (Sum.inr (Sum.inl rs)) -
              (∫ y, jointMomentEmbedding y (Sum.inr (Sum.inl rs)) ∂μ_mix) *
                jointMomentEmbedding x (Sum.inl i) := fun x ↦ by rw [hmean_i]; ring
          simp_rw [hsub]
          have hint_prod : Integrable (fun ω ↦
              jointMomentEmbedding ω (Sum.inl i) *
                jointMomentEmbedding ω (Sum.inr (Sum.inl rs))) μ_mix :=
            (hcoord_Lp (Sum.inl i)).integrable_mul (hcoord_Lp (Sum.inr (Sum.inl rs)))
          rw [integral_sub hint_prod
            (((hcoord_Lp (Sum.inl i)).integrable one_le_two).const_mul _),
            integral_const_mul, hmean_i, mul_zero, sub_zero]
  have hcross13 (i j : Fin p) :
      ∫ x, (jointMomentEmbedding x (Sum.inl i) - 0) *
          (jointMomentEmbedding x (Sum.inr (Sum.inr j)) - popThirdMomentVec μ_mix j) ∂μ_mix =
        (∫ x, Matrix.vecMulVec x.ofLp (‖x‖ ^ 2 • x).ofLp ∂μ_mix) i j := by
    have hmean_i : ∫ x, jointMomentEmbedding x (Sum.inl i) ∂μ_mix = 0 := by
      rw [hcoord_mean, integral_jointMomentEmbedding_centered hα₁ hα₂ hsum h hS]
    have h0 : popThirdMomentVec μ_mix j =
        ∫ x, jointMomentEmbedding x (Sum.inr (Sum.inr j)) ∂μ_mix := by
      rw [hcoord_mean, integral_jointMomentEmbedding_centered hα₁ hα₂ hsum h hS]
    have hF13 : Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦
        Matrix.vecMulVec x.ofLp (‖x‖ ^ 2 • x).ofLp) μ_mix :=
      integrable_matrix_iff.mpr fun r s ↦
        (hcoord_Lp (Sum.inl r)).integrable_mul (hcoord_Lp (Sum.inr (Sum.inr s)))
    have hmat13 : (∫ x, Matrix.vecMulVec x.ofLp (‖x‖ ^ 2 • x).ofLp ∂μ_mix) i j =
        ∫ x, jointMomentEmbedding x (Sum.inl i) *
          jointMomentEmbedding x (Sum.inr (Sum.inr j)) ∂μ_mix :=
      (integral_matrix_apply hF13 i j).trans rfl
    rw [hmat13]
    calc ∫ x, (jointMomentEmbedding x (Sum.inl i) - 0) *
            (jointMomentEmbedding x (Sum.inr (Sum.inr j)) - popThirdMomentVec μ_mix j) ∂μ_mix
        = cov[fun x ↦ jointMomentEmbedding x (Sum.inl i),
            fun x ↦ jointMomentEmbedding x (Sum.inr (Sum.inr j)) - popThirdMomentVec μ_mix j;
            μ_mix] := by
          rw [covariance]
          have hsub_int : ∫ x, (jointMomentEmbedding x (Sum.inr (Sum.inr j)) -
              popThirdMomentVec μ_mix j) ∂μ_mix = 0 := by
            rw [integral_sub ((hcoord_Lp (Sum.inr (Sum.inr j))).integrable one_le_two)
              (integrable_const _), integral_const, probReal_univ, one_smul, h0, sub_self]
          simp [hmean_i, hsub_int]
      _ = cov[fun x ↦ jointMomentEmbedding x (Sum.inl i),
            fun x ↦ jointMomentEmbedding x (Sum.inr (Sum.inr j)); μ_mix] :=
          covariance_sub_const_right ((hcoord_Lp (Sum.inr (Sum.inr j))).integrable one_le_two) _
      _ = ∫ x, jointMomentEmbedding x (Sum.inl i) *
            jointMomentEmbedding x (Sum.inr (Sum.inr j)) ∂μ_mix := by
          rw [covariance]
          have hsub : ∀ x, (jointMomentEmbedding x (Sum.inl i) -
              ∫ y, jointMomentEmbedding y (Sum.inl i) ∂μ_mix) *
              (jointMomentEmbedding x (Sum.inr (Sum.inr j)) -
                ∫ y, jointMomentEmbedding y (Sum.inr (Sum.inr j)) ∂μ_mix) =
              jointMomentEmbedding x (Sum.inl i) *
                jointMomentEmbedding x (Sum.inr (Sum.inr j)) -
              (∫ y, jointMomentEmbedding y (Sum.inr (Sum.inr j)) ∂μ_mix) *
                jointMomentEmbedding x (Sum.inl i) := fun x ↦ by rw [hmean_i]; ring
          simp_rw [hsub]
          have hint_prod : Integrable (fun ω ↦
              jointMomentEmbedding ω (Sum.inl i) *
                jointMomentEmbedding ω (Sum.inr (Sum.inr j))) μ_mix :=
            (hcoord_Lp (Sum.inl i)).integrable_mul (hcoord_Lp (Sum.inr (Sum.inr j)))
          rw [integral_sub hint_prod
            (((hcoord_Lp (Sum.inl i)).integrable one_le_two).const_mul _),
            integral_const_mul, hmean_i, mul_zero, sub_zero]
  ext a b
  rw [covMatrix_map_apply hLp_P a b]
  change cov[(fun x ↦ jointMomentEmbedding x a) ∘ X₀,
    (fun x ↦ jointMomentEmbedding x b) ∘ X₀; P] = _
  rw [hcov_eq]
  have hmean_simp (c : Fin p ⊕ (Fin p × Fin p) ⊕ Fin p) :
      (∫ y, jointMomentEmbedding y ∂μ_mix) c =
        match c with
        | Sum.inl _ => 0
        | Sum.inr (Sum.inl kl) => popCovMatrix μ_mix kl.2 kl.1
        | Sum.inr (Sum.inr j) => popThirdMomentVec μ_mix j :=
    integral_jointMomentEmbedding_centered hα₁ hα₂ hsum h hS c
  simp_rw [hmean_simp]
  rw [momMomentBlockMatrix_def]
  dsimp only
  rw [Matrix.of_apply]
  have hm₂_fun : (∫ y : EuclideanSpace ℝ (Fin p),
      (fun rs : Fin p × Fin p ↦ y rs.1 * y rs.2) ∂μ_mix) =
      fun kl : Fin p × Fin p ↦ popCovMatrix μ_mix kl.2 kl.1 := funext hm₂_eq
  rcases a with i | (kl | i) <;> rcases b with j | (rs | j) <;> dsimp only
  · have hcov_ij : popCovMatrix μ_mix i j =
        (∫ x, Matrix.vecMulVec x.ofLp x.ofLp ∂μ_mix) i j := by
      rw [popCovMatrix_def, popMeanVec_gaussianLocationMixture_centered hα₁ hα₂ h S]; simp
    simp only [sub_zero]
    rw [hcov_ij, hint_mat (u := fun x (r : Fin p) ↦ x r) (v := fun x (r : Fin p) ↦ x r)
      (by simpa using hL1) (by simpa using hL1) i j]
    exact integral_congr_ae (.of_forall fun x ↦ by simp [jointMomentEmbedding])
  · exact hcross12 i rs
  · exact hcross13 i j
  · rw [← hcross12 j kl]; exact integral_congr_ae (.of_forall fun x ↦ mul_comm _ _)
  · rw [hm₂_fun, hint_mat
      (u := fun x ↦ (fun kl : Fin p × Fin p ↦ x kl.1 * x kl.2) -
        fun kl : Fin p × Fin p ↦ popCovMatrix μ_mix kl.2 kl.1)
      (v := fun x ↦ (fun kl : Fin p × Fin p ↦ x kl.1 * x kl.2) -
        fun kl : Fin p × Fin p ↦ popCovMatrix μ_mix kl.2 kl.1)
      hL2 hL2 kl rs]
    exact integral_congr_ae (.of_forall fun x ↦ by simp [jointMomentEmbedding])
  · rw [hm₂_fun, hint_mat
      (u := fun x ↦ (fun kl : Fin p × Fin p ↦ x kl.1 * x kl.2) -
        fun kl : Fin p × Fin p ↦ popCovMatrix μ_mix kl.2 kl.1)
      (v := fun x (r' : Fin p) ↦ (‖x‖ ^ 2 • x - popThirdMomentVec μ_mix).ofLp r')
      hL2 hL3 kl j]
    exact integral_congr_ae (.of_forall fun x ↦ by simp [jointMomentEmbedding])
  · rw [← hcross13 j i]; exact integral_congr_ae (.of_forall fun x ↦ mul_comm _ _)
  · rw [hm₂_fun, hint_mat
      (u := fun x ↦ (fun kl : Fin p × Fin p ↦ x kl.1 * x kl.2) -
        fun kl : Fin p × Fin p ↦ popCovMatrix μ_mix kl.2 kl.1)
      (v := fun x (r' : Fin p) ↦ (‖x‖ ^ 2 • x - popThirdMomentVec μ_mix).ofLp r')
      hL2 hL3 rs i]
    exact integral_congr_ae (.of_forall fun x ↦ by simp [jointMomentEmbedding, mul_comm])
  · rw [hint_mat
      (u := fun x (r' : Fin p) ↦ (‖x‖ ^ 2 • x - popThirdMomentVec μ_mix).ofLp r')
      (v := fun x (r' : Fin p) ↦ (‖x‖ ^ 2 • x - popThirdMomentVec μ_mix).ofLp r')
      hL3 hL3 i j]
    exact integral_congr_ae (.of_forall fun x ↦ by simp [jointMomentEmbedding])

/-- Positive semidefiniteness of the joint limiting covariance matrix `momJointLimitingCov`. -/
theorem posSemidef_momJointLimitingCov {p : ℕ} {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hsum : α₁ + α₂ = 1) (h : EuclideanSpace ℝ (Fin p))
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) :
    (momJointLimitingCov α₁ α₂ h S).PosSemidef := by
  let μ_mix := gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S
  have hprob := isProbabilityMeasure_gaussianLocationMixture hα₁ hα₂ hsum (-α₂ • h) (α₁ • h) S
  have hV : (momMomentBlockMatrix α₁ α₂ h S).PosSemidef := by
    rw [← tauCeti_covMatrix_jointMomentEmbedding hα₁ hα₂ hsum h hS (HasLaw.id (μ := μ_mix))]
    exact posSemidef_covMatrix_map (memLp_jointMomentEmbedding α₁ α₂ (-α₂ • h) (α₁ • h) S)
  exact posSemidef_mul_mul_transpose hV (momJointInfluenceMatrix α₁ α₂ h S)

private theorem momJointInfluenceMatrix_toEuclideanLin_sub_mean {p : ℕ} {α₁ α₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hsum : α₁ + α₂ = 1) (h : EuclideanSpace ℝ (Fin p))
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) (x : EuclideanSpace ℝ (Fin p)) :
    (momJointInfluenceMatrix α₁ α₂ h S).toEuclideanLin
      (jointMomentEmbedding x -
        ∫ y, jointMomentEmbedding y
          ∂(gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S)) =
      momJointInfluenceSummand α₁ α₂ h S x := by
  ext a
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    PiLp.sub_apply, integral_jointMomentEmbedding_centered hα₁ hα₂ hsum h hS,
    momJointInfluenceSummand_def]
  rw [momJointInfluenceMatrix_def, Fintype.sum_sum_type, Fintype.sum_sum_type]
  rcases a with kl | i
  · simp [jointMomentEmbedding, Matrix.vecMulVec_apply, mul_comm]
  · simp [jointMomentEmbedding, packVecPair_apply_inr, Matrix.mulVec, dotProduct,
      sub_eq_add_neg, add_comm]

private noncomputable def rawSecondMomentMatrix {p n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin p)) : Matrix (Fin p) (Fin p) ℝ :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (x i).ofLp (x i).ofLp

private noncomputable def rawThirdMomentVec {p n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, ‖x i‖ ^ 2 • x i

private theorem sampleCovMatrix_eq_rawSecondMomentMatrix_sub {p n : ℕ} (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    sampleCovMatrix x =
      rawSecondMomentMatrix x -
        Matrix.vecMulVec (sampleMeanVec x).ofLp (sampleMeanVec x).ofLp := by
  have hn₀ : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  ext k l
  simp only [sampleCovMatrix_def, rawSecondMomentMatrix, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.sum_apply, Matrix.vecMulVec_apply, PiLp.sub_apply, smul_eq_mul]
  have hsum_r (r : Fin p) : ∑ i : Fin n, x i r = (n : ℝ) * sampleMeanVec x r := by
    rw [sampleMeanVec_apply, ← mul_assoc, mul_inv_cancel₀ hn₀, one_mul]
  have hexp : ∑ i : Fin n, (x i k - sampleMeanVec x k) * (x i l - sampleMeanVec x l) =
      (∑ i : Fin n, x i k * x i l) - (∑ i : Fin n, x i k) * sampleMeanVec x l -
        sampleMeanVec x k * (∑ i : Fin n, x i l) +
        (n : ℝ) * (sampleMeanVec x k * sampleMeanVec x l) := by
    calc ∑ i : Fin n, (x i k - sampleMeanVec x k) * (x i l - sampleMeanVec x l)
        = ∑ i : Fin n, ((x i k * x i l - x i k * sampleMeanVec x l) -
            sampleMeanVec x k * x i l + sampleMeanVec x k * sampleMeanVec x l) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (∑ i : Fin n, x i k * x i l) - (∑ i : Fin n, x i k) * sampleMeanVec x l -
            sampleMeanVec x k * (∑ i : Fin n, x i l) +
            (n : ℝ) * (sampleMeanVec x k * sampleMeanVec x l) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
            ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  rw [hexp, hsum_r k, hsum_r l]
  field_simp [hn₀]; ring

private theorem sampleThirdMomentVec_eq_rawThirdMomentVec_sub {p n : ℕ} (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    sampleThirdMomentVec x =
      rawThirdMomentVec x -
        (2 : ℝ) • (rawSecondMomentMatrix x).toEuclideanLin (sampleMeanVec x) -
        (rawSecondMomentMatrix x).trace • sampleMeanVec x +
        (2 * ‖sampleMeanVec x‖ ^ 2) • sampleMeanVec x := by
  have hn₀ : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsum_r (r : Fin p) : ∑ i : Fin n, x i r = (n : ℝ) * sampleMeanVec x r := by
    rw [sampleMeanVec_apply, ← mul_assoc, mul_inv_cancel₀ hn₀, one_mul]
  have hnorm_sq (v : EuclideanSpace ℝ (Fin p)) : ‖v‖ ^ 2 = ∑ r : Fin p, v r * v r := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
  ext j
  simp only [sampleThirdMomentVec_def, rawThirdMomentVec, rawSecondMomentMatrix,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.trace,
    Matrix.diag_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, Matrix.smul_apply,
    Matrix.sum_apply, Matrix.vecMulVec_apply, smul_eq_mul, hnorm_sq]
  have hexp :
      ∑ i : Fin n, (∑ r : Fin p, (x i r - sampleMeanVec x r) * (x i r - sampleMeanVec x r)) *
        (x i j - sampleMeanVec x j) =
      (∑ i : Fin n, (∑ r : Fin p, x i r * x i r) * x i j) -
        2 * ∑ r : Fin p, (∑ i : Fin n, x i j * x i r) * sampleMeanVec x r -
        (∑ r : Fin p, ∑ i : Fin n, x i r * x i r) * sampleMeanVec x j +
        2 * (n : ℝ) * (∑ r : Fin p, sampleMeanVec x r * sampleMeanVec x r) * sampleMeanVec x j := by
    have hsplit : ∑ i : Fin n,
          (∑ r : Fin p, (x i r - sampleMeanVec x r) * (x i r - sampleMeanVec x r)) *
            (x i j - sampleMeanVec x j) =
        ∑ i : Fin n, ∑ r : Fin p,
          ((x i r * x i r) * x i j - (x i r * x i r) * sampleMeanVec x j -
            2 * ((x i j * x i r) * sampleMeanVec x r) +
            2 * (x i r * sampleMeanVec x r) * sampleMeanVec x j +
            (sampleMeanVec x r * sampleMeanVec x r) * x i j -
            (sampleMeanVec x r * sampleMeanVec x r) * sampleMeanVec x j) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hsplit, Finset.sum_comm]
    have hsplit_sum :
        ∑ r : Fin p, ∑ i : Fin n,
          (x i r * x i r * x i j - x i r * x i r * sampleMeanVec x j -
            2 * (x i j * x i r * sampleMeanVec x r) +
            2 * (x i r * sampleMeanVec x r) * sampleMeanVec x j +
            sampleMeanVec x r * sampleMeanVec x r * x i j -
            sampleMeanVec x r * sampleMeanVec x r * sampleMeanVec x j) =
        (∑ r : Fin p, ∑ i : Fin n, x i r * x i r * x i j) -
          (∑ r : Fin p, ∑ i : Fin n, x i r * x i r * sampleMeanVec x j) -
          (∑ r : Fin p, ∑ i : Fin n, 2 * (x i j * x i r * sampleMeanVec x r)) +
          (∑ r : Fin p, ∑ i : Fin n, 2 * (x i r * sampleMeanVec x r) * sampleMeanVec x j) +
          (∑ r : Fin p, ∑ i : Fin n, sampleMeanVec x r * sampleMeanVec x r * x i j) -
          (∑ r : Fin p, ∑ _i : Fin n,
            sampleMeanVec x r * sampleMeanVec x r * sampleMeanVec x j) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hswap : (∑ r : Fin p, ∑ i : Fin n, (x i).ofLp r * (x i).ofLp r * (x i).ofLp j) =
        ∑ i : Fin n, (∑ r : Fin p, (x i).ofLp r * (x i).ofLp r) * (x i).ofLp j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_mul]
    have ht1 : ∑ r : Fin p, ∑ i : Fin n,
          2 * ((x i).ofLp j * (x i).ofLp r * (sampleMeanVec x).ofLp r) =
        2 * ∑ r : Fin p, (∑ i : Fin n, (x i).ofLp j * (x i).ofLp r) * (sampleMeanVec x).ofLp r := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]
    have ht2 : ∑ r : Fin p, ∑ i : Fin n, (x i).ofLp r * (x i).ofLp r * (sampleMeanVec x).ofLp j =
        (∑ r : Fin p, ∑ i : Fin n, (x i).ofLp r * (x i).ofLp r) * (sampleMeanVec x).ofLp j := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ ↦ (Finset.sum_mul _ _ _).symm
    have ht3 : ∑ r : Fin p, ∑ i : Fin n,
          2 * ((x i).ofLp r * (sampleMeanVec x).ofLp r) * (sampleMeanVec x).ofLp j =
        2 * (n : ℝ) * (∑ r : Fin p, (sampleMeanVec x).ofLp r * (sampleMeanVec x).ofLp r) *
          (sampleMeanVec x).ofLp j := by
      have h1 : ∀ r : Fin p, ∑ i : Fin n,
            2 * ((x i).ofLp r * (sampleMeanVec x).ofLp r) * (sampleMeanVec x).ofLp j =
          ((2 * (n : ℝ)) * ((sampleMeanVec x).ofLp r * (sampleMeanVec x).ofLp r)) *
            (sampleMeanVec x).ofLp j := fun r ↦ by
        have h1' : ∑ i : Fin n,
            2 * ((x i).ofLp r * (sampleMeanVec x).ofLp r) * (sampleMeanVec x).ofLp j =
            (∑ i : Fin n, (x i).ofLp r) *
              (2 * (sampleMeanVec x).ofLp r * (sampleMeanVec x).ofLp j) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [h1', hsum_r]; ring
      rw [Finset.sum_congr rfl fun r _ ↦ h1 r, ← Finset.sum_mul, ← Finset.mul_sum]
    have ht4 : ∑ r : Fin p, ∑ i : Fin n,
          (sampleMeanVec x).ofLp r * (sampleMeanVec x).ofLp r * (x i).ofLp j =
        (n : ℝ) * (∑ r : Fin p, (sampleMeanVec x).ofLp r * (sampleMeanVec x).ofLp r) *
          (sampleMeanVec x).ofLp j := by
      have h1 : ∀ r : Fin p, ∑ i : Fin n,
            (sampleMeanVec x).ofLp r * (sampleMeanVec x).ofLp r * (x i).ofLp j =
          ((n : ℝ) * ((sampleMeanVec x).ofLp r * (sampleMeanVec x).ofLp r)) *
            (sampleMeanVec x).ofLp j := fun r ↦ by
        rw [← Finset.mul_sum, hsum_r]; ring
      rw [Finset.sum_congr rfl fun r _ ↦ h1 r, ← Finset.sum_mul, ← Finset.mul_sum]
    have ht5 : ∑ r : Fin p, ∑ _i : Fin n,
          (sampleMeanVec x).ofLp r * (sampleMeanVec x).ofLp r * (sampleMeanVec x).ofLp j =
        (n : ℝ) * (∑ r : Fin p, (sampleMeanVec x).ofLp r * (sampleMeanVec x).ofLp r) *
          (sampleMeanVec x).ofLp j := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, ← Finset.sum_mul]; ring
    rw [hsplit_sum, hswap, ht1, ht2, ht3, ht4, ht5]
    ring
  have hlhs_simp : (n : ℝ)⁻¹ * (∑ x_1 : Fin n,
      ((∑ r : Fin p, ((x x_1).ofLp r - (sampleMeanVec x).ofLp r) *
        ((x x_1).ofLp r - (sampleMeanVec x).ofLp r)) •
      (x x_1 - sampleMeanVec x)).ofLp j) =
    (n : ℝ)⁻¹ * ∑ i : Fin n,
      (∑ r : Fin p, (x i r - sampleMeanVec x r) * (x i r - sampleMeanVec x r)) *
        (x i j - sampleMeanVec x j) := rfl
  have hrhs_simp :
      (n : ℝ)⁻¹ * ∑ x_1 : Fin n,
          (∑ x_2 : Fin p, (x x_1).ofLp x_2 * (x x_1).ofLp x_2) * (x x_1).ofLp j -
          2 * ∑ x_1 : Fin p, ((n : ℝ)⁻¹ * ∑ x_2 : Fin n, (x x_2).ofLp j * (x x_2).ofLp x_1) *
            (sampleMeanVec x).ofLp x_1 -
          (∑ x_1 : Fin p, (n : ℝ)⁻¹ * ∑ x_2 : Fin n, (x x_2).ofLp x_1 * (x x_2).ofLp x_1) *
            (sampleMeanVec x).ofLp j +
          2 * (∑ r : Fin p, (sampleMeanVec x).ofLp r * (sampleMeanVec x).ofLp r) *
            (sampleMeanVec x).ofLp j =
      (n : ℝ)⁻¹ * ((∑ i : Fin n, (∑ r : Fin p, x i r * x i r) * x i j) -
        2 * ∑ r : Fin p, (∑ i : Fin n, x i j * x i r) * sampleMeanVec x r -
        (∑ r : Fin p, ∑ i : Fin n, x i r * x i r) * sampleMeanVec x j +
        2 * (n : ℝ) * (∑ r : Fin p, sampleMeanVec x r * sampleMeanVec x r) *
          sampleMeanVec x j) := by
    simp only [Finset.sum_mul, Finset.mul_sum, mul_add, mul_sub]
    refine congrArg₂ (· + ·) (congrArg₂ (· - ·) (congrArg₂ (· - ·) rfl ?_) ?_) ?_
    · refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    · refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    · refine Finset.sum_congr rfl fun r _ ↦ by field_simp [hn₀]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] at hlhs_simp ⊢
  rw [hlhs_simp, hexp, ← hrhs_simp]

private theorem jointMomentEmbedding_clt {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hsum : α₁ + α₂ = 1) (h : EuclideanSpace ℝ (Fin p))
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hX : IsIIDGaussianLocationMixture P α₁ α₂ (-α₂ • h) (α₁ • h) S X) :
    let V := momMomentBlockMatrix α₁ α₂ h S
    have : IsProbabilityMeasure (multivariateGaussian 0 V) := inferInstance
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (Real.sqrt n)⁻¹ •
        (∑ k ∈ Finset.range n, jointMomentEmbedding (X k ω) -
          (n : ℝ) • ∫ y, jointMomentEmbedding y
            ∂(gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S)))
      atTop (id : EuclideanSpace ℝ (Fin p ⊕ (Fin p × Fin p) ⊕ Fin p) → _)
      (fun _ ↦ P) (multivariateGaussian 0 V) := by
  let μ_mix := gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S
  have hprob := isProbabilityMeasure_gaussianLocationMixture hα₁ hα₂ hsum (-α₂ • h) (α₁ • h) S
  let Y : ℕ → Ω → EuclideanSpace ℝ (Fin p ⊕ (Fin p × Fin p) ⊕ Fin p) :=
    fun k ω ↦ jointMomentEmbedding (X k ω)
  have hY_indep : iIndepFun Y P :=
    hX.1.comp (fun _ ↦ jointMomentEmbedding) (fun _ ↦ measurable_jointMomentEmbedding)
  have hY_ident (k : ℕ) : IdentDistrib (Y k) (Y 0) P P :=
    ((hX.2 k).identDistrib (hX.2 0)).comp measurable_jointMomentEmbedding
  have hY_Lp : MemLp (Y 0) 2 P :=
    (memLp_map_measure_iff measurable_jointMomentEmbedding.aestronglyMeasurable
      (hX.2 0).aemeasurable).mp
      ((hX.2 0).map_eq ▸ memLp_jointMomentEmbedding α₁ α₂ (-α₂ • h) (α₁ • h) S)
  have hY_int : ∫ ω', Y 0 ω' ∂P = ∫ y, jointMomentEmbedding y ∂μ_mix := by
    have hmap := integral_map (hX.2 0).aemeasurable
      measurable_jointMomentEmbedding.aestronglyMeasurable
    rw [(hX.2 0).map_eq] at hmap; exact hmap.symm
  have hV_eq : TauCeti.covMatrix (P.map (Y 0)) = momMomentBlockMatrix α₁ α₂ h S :=
    tauCeti_covMatrix_jointMomentEmbedding hα₁ hα₂ hsum h hS (hX.2 0)
  have hZ_law : HasLaw (id : EuclideanSpace ℝ (Fin p ⊕ (Fin p × Fin p) ⊕ Fin p) → _)
      (multivariateGaussian 0 (TauCeti.covMatrix (P.map (Y 0))))
      (multivariateGaussian 0 (momMomentBlockMatrix α₁ α₂ h S)) := by
    rw [hV_eq]; exact HasLaw.id
  have hclt := tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
    hY_indep hY_ident hY_Lp hZ_law
  simpa only [Y, hY_int] using hclt

/-- **Joint asymptotic linearization (`\label{lem:joint_limiting}`, part 1)**: under the centered
two-component Gaussian location mixture,
$\sqrt{n}(\mathrm{vec}(\hat{\mathbf{C}}_2 - \mathbf{C}_2), \hat{\mathbf{c}}_3 - \mathbf{c}_3) =
  n^{-1/2}\sum_{i=1}^n \mathbf{g}(\mathbf{x}_i) + o_P(1)$. -/
theorem joint_limiting_linearization {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hsum : α₁ + α₂ = 1) (h : EuclideanSpace ℝ (Fin p))
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hX : IsIIDGaussianLocationMixture P α₁ α₂ (-α₂ • h) (α₁ • h) S X) :
    IsLittleOInProb (fun _ : ℕ ↦ P) fun n ω ↦
      Real.sqrt n • packVecPair
        (sampleCovMatrix (fun i : Fin n ↦ X i.1 ω) -
          popCovMatrix (gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S))
        (sampleThirdMomentVec (fun i : Fin n ↦ X i.1 ω) -
          popThirdMomentVec (gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S)) -
      (Real.sqrt n)⁻¹ • ∑ k ∈ Finset.range n, momJointInfluenceSummand α₁ α₂ h S (X k ω) := by
  let μ_mix := gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S
  have hprob := isProbabilityMeasure_gaussianLocationMixture hα₁ hα₂ hsum (-α₂ • h) (α₁ • h) S
  let C₂ := popCovMatrix μ_mix
  let c₃ := popThirdMomentVec μ_mix
  let B := momCenteringMatrix α₁ α₂ h S
  let U : ℕ → Ω → EuclideanSpace ℝ (Fin p ⊕ (Fin p × Fin p) ⊕ Fin p) :=
    fun n ω ↦ (Real.sqrt n)⁻¹ •
      (∑ k ∈ Finset.range n, jointMomentEmbedding (X k ω) -
        (n : ℝ) • ∫ y, jointMomentEmbedding y ∂μ_mix)
  have hU_O : IsBigOInProb (fun _ : ℕ ↦ P) U :=
    IsBigOInProb.of_tendstoInDistribution (jointMomentEmbedding_clt hα₁ hα₂ hsum h hS hX)
  have hr : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  let xBar : ℕ → Ω → EuclideanSpace ℝ (Fin p) :=
    fun n ω ↦ sampleMeanVec (fun i : Fin n ↦ X i.1 ω)
  have hxBar_O : IsBigOInProb (fun _ : ℕ ↦ P) fun n ω ↦ Real.sqrt n • xBar n ω := by
    let proj1 : EuclideanSpace ℝ (Fin p ⊕ (Fin p × Fin p) ⊕ Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
      (Matrix.of (fun (i : Fin p) (a : Fin p ⊕ (Fin p × Fin p) ⊕ Fin p) ↦
        match a with | Sum.inl j => if i = j then (1 : ℝ) else 0 | _ => 0) :
        Matrix (Fin p) (Fin p ⊕ (Fin p × Fin p) ⊕ Fin p) ℝ).toEuclideanLin.toContinuousLinearMap
    refine (hU_O.continuousLinearMap_comp proj1).congr_ae_eventually
      ((eventually_ge_atTop 1).mono fun n hn ↦ Eventually.of_forall fun ω ↦ ?_)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hmean_inl (x : Fin p) : (∫ y, jointMomentEmbedding y ∂μ_mix) (Sum.inl x) = 0 :=
      integral_jointMomentEmbedding_centered hα₁ hα₂ hsum h hS (Sum.inl x)
    have hentry (x : Fin p) : (U n ω) (Sum.inl x) = Real.sqrt n * xBar n ω x := by
      dsimp only [U]
      rw [PiLp.smul_apply, PiLp.sub_apply, PiLp.smul_apply, hmean_inl x, smul_zero, sub_zero,
        WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
      have hterm : ∑ k ∈ Finset.range n, jointMomentEmbedding (X k ω) (Sum.inl x) =
          ∑ k : Fin n, X k.1 ω x := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun k _ ↦ rfl
      rw [hterm]
      change (Real.sqrt n)⁻¹ * ∑ i : Fin n, X i.1 ω x = Real.sqrt n * xBar n ω x
      dsimp only [xBar]
      rw [sampleMeanVec_apply]
      have hsq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      have hs : Real.sqrt n ≠ 0 := Real.sqrt_ne_zero'.mpr hn_pos
      calc (Real.sqrt n)⁻¹ * ∑ i : Fin n, X i.1 ω x
          = Real.sqrt n * ((n : ℝ)⁻¹ * ∑ i : Fin n, X i.1 ω x) := by
            field_simp [hs, hn_pos.ne']; rw [hsq]; ring
        _ = Real.sqrt n * ((n : ℝ)⁻¹ • ∑ i : Fin n, (X i.1 ω).ofLp x) := rfl
    ext i
    change ((Matrix.of (fun (i : Fin p) (a : Fin p ⊕ (Fin p × Fin p) ⊕ Fin p) ↦
        match a with | Sum.inl j => if i = j then (1 : ℝ) else 0 | _ => 0) :
        Matrix (Fin p) (Fin p ⊕ (Fin p × Fin p) ⊕ Fin p) ℝ).toEuclideanLin (U n ω)) i =
      (Real.sqrt n • xBar n ω) i
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.of_apply, Fintype.sum_sum_type, hentry, ite_mul, one_mul, zero_mul,
      Finset.sum_const_zero, add_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      PiLp.smul_apply, smul_eq_mul]
  have hxBar_o : IsLittleOInProb (fun _ : ℕ ↦ P) xBar :=
    IsLittleOInProb.of_tendsto_atTop_smul_isBigOInProb hr hxBar_O
  have hsq_xBar_o : IsLittleOInProb (fun _ : ℕ ↦ P) fun n ω ↦ Real.sqrt n * ‖xBar n ω‖ ^ 2 :=
    IsLittleOInProb.mul_norm_sq_of_tendsto_atTop_smul_isBigOInProb hr hxBar_O
  have hM2_entry_o (k l : Fin p) :
      IsLittleOInProb (fun _ : ℕ ↦ P) fun n ω ↦
        rawSecondMomentMatrix (fun i : Fin n ↦ X i.1 ω) k l - C₂ k l := by
    have hcoord : IsBigOInProb (fun _ : ℕ ↦ P) fun n ω ↦
        U n ω (Sum.inr (Sum.inl (l, k))) :=
      hU_O.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr (Sum.inl (l, k))))
    have hscaled : IsBigOInProb (fun _ : ℕ ↦ P) fun n ω ↦
        Real.sqrt n • (rawSecondMomentMatrix (fun i : Fin n ↦ X i.1 ω) k l - C₂ k l) := by
      refine hcoord.congr_ae_eventually
        ((eventually_ge_atTop 1).mono fun n hn ↦ Eventually.of_forall fun ω ↦ ?_)
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hmean_kl : (∫ y, jointMomentEmbedding y ∂μ_mix) (Sum.inr (Sum.inl (l, k))) = C₂ k l :=
        integral_jointMomentEmbedding_centered hα₁ hα₂ hsum h hS (Sum.inr (Sum.inl (l, k)))
      dsimp only [U]
      rw [PiLp.smul_apply, PiLp.sub_apply, PiLp.smul_apply, hmean_kl, smul_eq_mul, smul_eq_mul,
        WithLp.ofLp_sum, Finset.sum_apply, ← Fin.sum_univ_eq_sum_range]
      have hsum_kl : ∑ i : Fin n, jointMomentEmbedding (X i.1 ω) (Sum.inr (Sum.inl (l, k))) =
          ∑ i : Fin n, X i.1 ω k * X i.1 ω l :=
        Finset.sum_congr rfl fun i _ ↦ by simp [jointMomentEmbedding, mul_comm]
      rw [hsum_kl]
      have hraw_kl : rawSecondMomentMatrix (fun i : Fin n ↦ X i.1 ω) k l =
          (n : ℝ)⁻¹ * ∑ i : Fin n, X i.1 ω k * X i.1 ω l := by
        simp [rawSecondMomentMatrix, Matrix.smul_apply, Matrix.sum_apply,
          Matrix.vecMulVec_apply, smul_eq_mul]
      rw [hraw_kl]
      have hsq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      have hs : Real.sqrt n ≠ 0 := Real.sqrt_ne_zero'.mpr hn_pos
      change (Real.sqrt n)⁻¹ * (∑ i : Fin n, X i.1 ω k * X i.1 ω l - (n : ℝ) * C₂ k l) =
        Real.sqrt n * ((n : ℝ)⁻¹ * ∑ i : Fin n, X i.1 ω k * X i.1 ω l - C₂ k l)
      field_simp [hs, hn_pos.ne']; rw [hsq]
    exact IsLittleOInProb.of_tendsto_atTop_smul_isBigOInProb hr hscaled
  have hB_eq : B = (2 : ℝ) • C₂ + C₂.trace • (1 : Matrix (Fin p) (Fin p) ℝ) :=
    momCenteringMatrix_eq_two_mul_cov hα₁ hα₂ hsum h hS
  have hdiff_coord (a : (Fin p × Fin p) ⊕ Fin p) :
      IsLittleOInProb (fun _ : ℕ ↦ P) fun n ω ↦
        (Real.sqrt n • packVecPair
          (sampleCovMatrix (fun i : Fin n ↦ X i.1 ω) - C₂)
          (sampleThirdMomentVec (fun i : Fin n ↦ X i.1 ω) - c₃) -
        (Real.sqrt n)⁻¹ • ∑ k ∈ Finset.range n, momJointInfluenceSummand α₁ α₂ h S (X k ω)) a := by
    rcases a with ⟨k, l⟩ | j
    · refine hsq_xBar_o.of_norm_le zero_le_one
        ((eventually_ge_atTop 1).mono fun n hn ω ↦ ?_)
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [one_mul, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)),
        Real.norm_eq_abs]
      have hcov_id := sampleCovMatrix_eq_rawSecondMomentMatrix_sub hn (fun i : Fin n ↦ X i.1 ω)
      simp only [PiLp.sub_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
        packVecPair_apply_inl, momJointInfluenceSummand_def, smul_eq_mul, hcov_id,
        Matrix.sub_apply, Matrix.vecMulVec_apply, rawSecondMomentMatrix, Matrix.smul_apply,
        Matrix.sum_apply]
      rw [← Fin.sum_univ_eq_sum_range]
      have hsum_eq : (Real.sqrt n)⁻¹ * ∑ i : Fin n, (X i.1 ω l * X i.1 ω k - C₂ l k) =
          Real.sqrt n * ((n : ℝ)⁻¹ * (∑ i : Fin n, X i.1 ω l * X i.1 ω k) - C₂ l k) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        have hsq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
        have hs : Real.sqrt n ≠ 0 := Real.sqrt_ne_zero'.mpr hn_pos
        field_simp [hs, hn_pos.ne']; rw [hsq]
      rw [hsum_eq]
      have hcancel : Real.sqrt n * ((n : ℝ)⁻¹ * (∑ i : Fin n, X i.1 ω l * X i.1 ω k) -
            xBar n ω l * xBar n ω k - C₂ l k) -
          Real.sqrt n * ((n : ℝ)⁻¹ * (∑ i : Fin n, X i.1 ω l * X i.1 ω k) - C₂ l k) =
          -(Real.sqrt n * (xBar n ω l * xBar n ω k)) := by ring
      rw [hcancel, abs_neg, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_mul]
      have hl : |xBar n ω l| ≤ ‖xBar n ω‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (xBar n ω) l
      have hk : |xBar n ω k| ≤ ‖xBar n ω‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (xBar n ω) k
      have hprod : |xBar n ω l| * |xBar n ω k| ≤ ‖xBar n ω‖ ^ 2 := by
        rw [sq]; exact mul_le_mul hl hk (abs_nonneg _) (norm_nonneg _)
      exact mul_le_mul_of_nonneg_left hprod (Real.sqrt_nonneg _)
    · have hxBar_r_O (r : Fin p) :
          IsBigOInProb (fun _ : ℕ ↦ P) fun n ω ↦ Real.sqrt n * xBar n ω r := by
        simpa [PiLp.smul_apply, smul_eq_mul] using
          hxBar_O.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) r)
      have ht1 : IsLittleOInProb (fun _ : ℕ ↦ P) fun n ω ↦
          ∑ r : Fin p, (rawSecondMomentMatrix (fun i : Fin n ↦ X i.1 ω) j r - C₂ j r) *
            (Real.sqrt n * xBar n ω r) :=
        isLittleOInProb_sum fun r ↦ (hM2_entry_o j r).mul_of_isBigOInProb (hxBar_r_O r)
      have htr_o : IsLittleOInProb (fun _ : ℕ ↦ P) fun n ω ↦
          (rawSecondMomentMatrix (fun i : Fin n ↦ X i.1 ω)).trace - C₂.trace := by
        simpa [Matrix.trace, Matrix.diag_apply, Finset.sum_sub_distrib] using
          isLittleOInProb_sum fun r : Fin p ↦ hM2_entry_o r r
      have ht2 := htr_o.mul_of_isBigOInProb (hxBar_r_O j)
      have hxBar_j_o : IsLittleOInProb (fun _ : ℕ ↦ P) fun n ω ↦ xBar n ω j := by
        simpa using hxBar_o.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) j)
      have ht3 := hsq_xBar_o.mul_of_isBigOInProb (IsBigOInProb.of_isLittleOInProb hxBar_j_o)
      refine (((ht1.const_smul (-2)).sub ht2).add (ht3.const_smul 2)).congr_eventually
        ((eventually_ge_atTop 1).mono fun n hn ω ↦ ?_)
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hc3_id := sampleThirdMomentVec_eq_rawThirdMomentVec_sub hn (fun i : Fin n ↦ X i.1 ω)
      have hsq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      have hs : Real.sqrt n ≠ 0 := Real.sqrt_ne_zero'.mpr hn_pos
      have hsum_xr (r : Fin p) : (Real.sqrt n)⁻¹ * ∑ i : Fin n, X i.1 ω r =
          Real.sqrt n * xBar n ω r := by
        simp only [xBar, sampleMeanVec_apply]; field_simp [hs, hn_pos.ne']; rw [hsq]; ring
      have hsum_c3 : (Real.sqrt n)⁻¹ * ∑ i : Fin n, (‖X i.1 ω‖ ^ 2 * X i.1 ω j - c₃ j) =
          Real.sqrt n * ((n : ℝ)⁻¹ * (∑ i : Fin n, ‖X i.1 ω‖ ^ 2 * X i.1 ω j) - c₃ j) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        field_simp [hs, hn_pos.ne']; rw [hsq]
      have hB_entry (i : Fin n) : ∑ r : Fin p, B j r * X i.1 ω r =
          (∑ r : Fin p, (2 * C₂ j r) * X i.1 ω r) + C₂.trace * X i.1 ω j := by
        have h1 : ∀ r : Fin p, B j r * X i.1 ω r =
            2 * C₂ j r * X i.1 ω r + (if j = r then C₂.trace * X i.1 ω r else 0) := fun r ↦ by
          rw [hB_eq]; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
            smul_eq_mul, add_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      have hrew_sum : (Real.sqrt n)⁻¹ * ∑ i : Fin n,
            (‖X i.1 ω‖ ^ 2 * X i.1 ω j - c₃ j - ∑ r : Fin p, B j r * X i.1 ω r) =
          (Real.sqrt n)⁻¹ * ∑ i : Fin n, (‖X i.1 ω‖ ^ 2 * X i.1 ω j - c₃ j) -
            2 * ∑ r : Fin p, C₂ j r * ((Real.sqrt n)⁻¹ * ∑ i : Fin n, X i.1 ω r) -
            C₂.trace * ((Real.sqrt n)⁻¹ * ∑ i : Fin n, X i.1 ω j) := by
        simp_rw [hB_entry, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_sub, mul_add]
        have ht_r : (Real.sqrt n)⁻¹ * ∑ i : Fin n, ∑ r : Fin p, 2 * C₂ j r * X i.1 ω r =
            2 * ∑ r : Fin p, C₂ j r * ((Real.sqrt n)⁻¹ * ∑ i : Fin n, X i.1 ω r) := by
          rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ ↦ by
            simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        have ht_tr : (Real.sqrt n)⁻¹ * ∑ i : Fin n, C₂.trace * X i.1 ω j =
            C₂.trace * ((Real.sqrt n)⁻¹ * ∑ i : Fin n, X i.1 ω j) := by
          simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [ht_r, ht_tr]; ring
      have hgoal_eq :
          (Real.sqrt n • packVecPair
            (sampleCovMatrix (fun i : Fin n ↦ X i.1 ω) - C₂)
            (sampleThirdMomentVec (fun i : Fin n ↦ X i.1 ω) - c₃) -
          (Real.sqrt n)⁻¹ • ∑ k ∈ Finset.range n,
            momJointInfluenceSummand α₁ α₂ h S (X k ω)) (Sum.inr j) =
          -(2 : ℝ) * ∑ r : Fin p,
              (rawSecondMomentMatrix (fun i : Fin n ↦ X i.1 ω) j r - C₂ j r) *
                (Real.sqrt n * xBar n ω r) -
            ((rawSecondMomentMatrix (fun i : Fin n ↦ X i.1 ω)).trace - C₂.trace) *
              (Real.sqrt n * xBar n ω j) +
            2 * (Real.sqrt n * ‖xBar n ω‖ ^ 2 * xBar n ω j) := by
        simp only [PiLp.sub_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
          packVecPair_apply_inr, momJointInfluenceSummand_def, smul_eq_mul, hc3_id,
          PiLp.add_apply, rawThirdMomentVec, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          Matrix.mulVec, dotProduct]
        rw [← Fin.sum_univ_eq_sum_range, hrew_sum, hsum_c3, hsum_xr j]
        have hM2_term : ∑ r : Fin p,
              (rawSecondMomentMatrix (fun i : Fin n ↦ X i.1 ω) j r * (Real.sqrt n * xBar n ω r) -
                C₂ j r * (Real.sqrt n * xBar n ω r)) =
            ∑ r : Fin p, (rawSecondMomentMatrix (fun i : Fin n ↦ X i.1 ω) j r - C₂ j r) *
              (Real.sqrt n * xBar n ω r) :=
          Finset.sum_congr rfl fun r _ ↦ by ring
        have htr_term :
            Real.sqrt n * (2 * ∑ r : Fin p,
              rawSecondMomentMatrix (fun i : Fin n ↦ X i.1 ω) j r *
                (sampleMeanVec fun i : Fin n ↦ X i.1 ω).ofLp r) =
            2 * ∑ r : Fin p,
              rawSecondMomentMatrix (fun i : Fin n ↦ X i.1 ω) j r *
                (Real.sqrt n * xBar n ω r) := by
          rw [← mul_assoc, mul_comm (Real.sqrt n) 2, mul_assoc, Finset.mul_sum, Finset.mul_sum,
            ← Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun r _ ↦ by dsimp only [xBar]; ring
        have hsplit_c : ∑ r : Fin p,
              (rawSecondMomentMatrix (fun i : Fin n ↦ X i.1 ω) j r * (Real.sqrt n * xBar n ω r) -
                C₂ j r * (Real.sqrt n * xBar n ω r)) =
            (∑ r : Fin p, rawSecondMomentMatrix (fun i : Fin n ↦ X i.1 ω) j r *
              (Real.sqrt n * xBar n ω r)) -
            (∑ r : Fin p, C₂ j r * (Real.sqrt n * xBar n ω r)) := by
          simp only [Finset.sum_sub_distrib]
        have hsq_term :
            Real.sqrt n * (2 * ‖sampleMeanVec fun i : Fin n ↦ X i.1 ω‖ ^ 2 *
              (sampleMeanVec fun i : Fin n ↦ X i.1 ω).ofLp j) =
            2 * (Real.sqrt n * ‖xBar n ω‖ ^ 2 * xBar n ω j) := by
          dsimp only [xBar]; ring
        have hraw3 :
            Real.sqrt n * (∑ i : Fin n, (n : ℝ)⁻¹ * (‖X i.1 ω‖ ^ 2 * (X i.1 ω).ofLp j)) =
            Real.sqrt n * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖X i.1 ω‖ ^ 2 * (X i.1 ω).ofLp j) := by
          rw [← Finset.mul_sum]
        have htr2 :
            Real.sqrt n * ((rawSecondMomentMatrix fun i : Fin n ↦ X i.1 ω).trace *
              (sampleMeanVec fun i : Fin n ↦ X i.1 ω).ofLp j) =
            (rawSecondMomentMatrix fun i : Fin n ↦ X i.1 ω).trace *
              (Real.sqrt n * xBar n ω j) := by
          dsimp only [xBar]; ring
        have hmain :
            (Real.sqrt n * (∑ i : Fin n, (n : ℝ)⁻¹ * (‖X i.1 ω‖ ^ 2 * (X i.1 ω).ofLp j) -
                2 * ∑ r : Fin p, rawSecondMomentMatrix (fun i : Fin n ↦ X i.1 ω) j r *
                  (sampleMeanVec fun i : Fin n ↦ X i.1 ω).ofLp r -
                (rawSecondMomentMatrix fun i : Fin n ↦ X i.1 ω).trace *
                  (sampleMeanVec fun i : Fin n ↦ X i.1 ω).ofLp j +
                2 * ‖sampleMeanVec fun i : Fin n ↦ X i.1 ω‖ ^ 2 *
                  (sampleMeanVec fun i : Fin n ↦ X i.1 ω).ofLp j - c₃.ofLp j) -
              (Real.sqrt n *
                  ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖X i.1 ω‖ ^ 2 * (X i.1 ω).ofLp j - c₃.ofLp j) -
                2 * ∑ r : Fin p, C₂ j r * (Real.sqrt n * xBar n ω r) -
                C₂.trace * (Real.sqrt n * xBar n ω j))) =
            -(2 : ℝ) * ∑ r : Fin p,
                (rawSecondMomentMatrix (fun i : Fin n ↦ X i.1 ω) j r - C₂ j r) *
                  (Real.sqrt n * xBar n ω r) -
              ((rawSecondMomentMatrix fun i : Fin n ↦ X i.1 ω).trace - C₂.trace) *
                (Real.sqrt n * xBar n ω j) +
              2 * (Real.sqrt n * ‖xBar n ω‖ ^ 2 * xBar n ω j) := by
          simp only [mul_add, mul_sub, hraw3, htr_term, htr2, hsq_term]
          rw [← hM2_term, hsplit_c]
          ring
        have hsub1 :
            Real.sqrt n * (∑ i : Fin n, (n : ℝ)⁻¹ * (‖X i.1 ω‖ ^ 2 * (X i.1 ω).ofLp j) -
                ∑ r : Fin p, 2 * (rawSecondMomentMatrix (fun i : Fin n ↦ X i.1 ω) j r *
                  (sampleMeanVec fun i : Fin n ↦ X i.1 ω).ofLp r) -
                (rawSecondMomentMatrix fun i : Fin n ↦ X i.1 ω).trace *
                  (sampleMeanVec fun i : Fin n ↦ X i.1 ω).ofLp j +
                2 * ‖sampleMeanVec fun i : Fin n ↦ X i.1 ω‖ ^ 2 *
                  (sampleMeanVec fun i : Fin n ↦ X i.1 ω).ofLp j - c₃.ofLp j) -
              (Real.sqrt n *
                  ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖X i.1 ω‖ ^ 2 * (X i.1 ω).ofLp j - c₃.ofLp j) -
                2 * ∑ r : Fin p, C₂ j r * ((Real.sqrt n)⁻¹ * ∑ i : Fin n, (X i.1 ω).ofLp r) -
                C₂.trace * (Real.sqrt n * xBar n ω j)) =
            Real.sqrt n * (∑ i : Fin n, (n : ℝ)⁻¹ * (‖X i.1 ω‖ ^ 2 * (X i.1 ω).ofLp j) -
                2 * ∑ r : Fin p, rawSecondMomentMatrix (fun i : Fin n ↦ X i.1 ω) j r *
                  (sampleMeanVec fun i : Fin n ↦ X i.1 ω).ofLp r -
                (rawSecondMomentMatrix fun i : Fin n ↦ X i.1 ω).trace *
                  (sampleMeanVec fun i : Fin n ↦ X i.1 ω).ofLp j +
                2 * ‖sampleMeanVec fun i : Fin n ↦ X i.1 ω‖ ^ 2 *
                  (sampleMeanVec fun i : Fin n ↦ X i.1 ω).ofLp j - c₃.ofLp j) -
              (Real.sqrt n *
                  ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖X i.1 ω‖ ^ 2 * (X i.1 ω).ofLp j - c₃.ofLp j) -
                2 * ∑ r : Fin p, C₂ j r * (Real.sqrt n * xBar n ω r) -
                C₂.trace * (Real.sqrt n * xBar n ω j)) := by
          simp_rw [hsum_xr, ← Finset.mul_sum]
        have hsub2 :
            -(2 : ℝ) * ∑ r : Fin p,
                (rawSecondMomentMatrix (fun i : Fin n ↦ X i.1 ω) j r - C₂ j r) *
                  (Real.sqrt n * xBar n ω r) -
              ((rawSecondMomentMatrix fun i : Fin n ↦ X i.1 ω).trace - C₂.trace) *
                (Real.sqrt n * xBar n ω j) +
              2 * (Real.sqrt n * ‖xBar n ω‖ ^ 2 * xBar n ω j) =
            -(2 : ℝ) * ∑ r : Fin p,
                (rawSecondMomentMatrix (fun i : Fin n ↦ X i.1 ω) j r - C₂ j r) *
                  (Real.sqrt n * xBar n ω r) -
              ((rawSecondMomentMatrix fun i : Fin n ↦ X i.1 ω).trace - C₂.trace) *
                (Real.sqrt n * xBar n ω j) +
              2 * (Real.sqrt n * ‖xBar n ω‖ ^ 2 * xBar n ω j) := rfl
        calc
          _ = Real.sqrt n * (∑ i : Fin n, (n : ℝ)⁻¹ * (‖X i.1 ω‖ ^ 2 * (X i.1 ω).ofLp j) -
                  ∑ r : Fin p, 2 * (rawSecondMomentMatrix (fun i : Fin n ↦ X i.1 ω) j r *
                    (sampleMeanVec fun i : Fin n ↦ X i.1 ω).ofLp r) -
                  (rawSecondMomentMatrix fun i : Fin n ↦ X i.1 ω).trace *
                    (sampleMeanVec fun i : Fin n ↦ X i.1 ω).ofLp j +
                  2 * ‖sampleMeanVec fun i : Fin n ↦ X i.1 ω‖ ^ 2 *
                    (sampleMeanVec fun i : Fin n ↦ X i.1 ω).ofLp j - c₃.ofLp j) -
                (Real.sqrt n *
                    ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖X i.1 ω‖ ^ 2 * (X i.1 ω).ofLp j - c₃.ofLp j) -
                  2 * ∑ r : Fin p, C₂ j r * ((Real.sqrt n)⁻¹ * ∑ i : Fin n, (X i.1 ω).ofLp r) -
                  C₂.trace * (Real.sqrt n * xBar n ω j)) := by
              congr 1
              simp only [← Finset.mul_sum]
          _ = _ := hsub1.trans (hmain.trans hsub2)
      rw [hgoal_eq]
      simp only [smul_eq_mul, Finset.mul_sum]
  refine (isLittleOInProb_sum fun a ↦ isLittleOInProb_norm_iff.mpr (hdiff_coord a)).of_norm_le
    zero_le_one (Eventually.of_forall fun n ω ↦ ?_)
  rw [one_mul, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
    EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, ?_⟩
  let f : (Fin p × Fin p) ⊕ Fin p → ℝ := fun a ↦
    ‖(Real.sqrt n • packVecPair
      (sampleCovMatrix (fun i : Fin n ↦ X i.1 ω) - C₂)
      (sampleThirdMomentVec (fun i : Fin n ↦ X i.1 ω) - c₃) -
    (Real.sqrt n)⁻¹ • ∑ k ∈ Finset.range n, momJointInfluenceSummand α₁ α₂ h S (X k ω)) a‖
  change ∑ a ∈ Finset.univ, f a ^ 2 ≤ (∑ a ∈ Finset.univ, f a) ^ 2
  have hf : ∀ a, 0 ≤ f a := fun _ ↦ norm_nonneg _
  induction (Finset.univ : Finset ((Fin p × Fin p) ⊕ Fin p)) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
    have h1 : 0 ≤ 2 * f a * ∑ x ∈ s, f x :=
      mul_nonneg (mul_nonneg zero_le_two (hf a)) (Finset.sum_nonneg fun _ _ ↦ hf _)
    linarith

/-- **Joint limiting normal distribution (`\label{lem:joint_limiting}`, part 2)**:
$\sqrt{n}(\mathrm{vec}(\hat{\mathbf{C}}_2 - \mathbf{C}_2), \hat{\mathbf{c}}_3 - \mathbf{c}_3)
  \rightsquigarrow \mathcal{N}_{p^2 + p}(\mathbf{0}, \boldsymbol{\Theta})$. -/
theorem joint_limiting_moments {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hsum : α₁ + α₂ = 1) (h : EuclideanSpace ℝ (Fin p))
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hX : IsIIDGaussianLocationMixture P α₁ α₂ (-α₂ • h) (α₁ • h) S X)
    {Z : Ω' → EuclideanSpace ℝ ((Fin p × Fin p) ⊕ Fin p)}
    (hZ : HasLaw Z (multivariateGaussian 0 (momJointLimitingCov α₁ α₂ h S)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ Real.sqrt n • packVecPair
        (sampleCovMatrix (fun i : Fin n ↦ X i.1 ω) -
          popCovMatrix (gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S))
        (sampleThirdMomentVec (fun i : Fin n ↦ X i.1 ω) -
          popThirdMomentVec (gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S)))
      atTop Z (fun _ ↦ P) P' := by
  let μ_mix := gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S
  have hprob := isProbabilityMeasure_gaussianLocationMixture hα₁ hα₂ hsum (-α₂ • h) (α₁ • h) S
  let V := momMomentBlockMatrix α₁ α₂ h S
  have hV_psd : V.PosSemidef := by
    dsimp only [V]
    rw [← tauCeti_covMatrix_jointMomentEmbedding hα₁ hα₂ hsum h hS (HasLaw.id (μ := μ_mix))]
    exact posSemidef_covMatrix_map (memLp_jointMomentEmbedding α₁ α₂ (-α₂ • h) (α₁ • h) S)
  have hP'_prob : IsProbabilityMeasure (multivariateGaussian 0 V) := inferInstance
  let U : ℕ → Ω → EuclideanSpace ℝ (Fin p ⊕ (Fin p × Fin p) ⊕ Fin p) :=
    fun n ω ↦ (Real.sqrt n)⁻¹ •
      (∑ k ∈ Finset.range n, jointMomentEmbedding (X k ω) -
        (n : ℝ) • ∫ y, jointMomentEmbedding y ∂μ_mix)
  have hU_clt := jointMomentEmbedding_clt hα₁ hα₂ hsum h hS hX
  let M := momJointInfluenceMatrix α₁ α₂ h S
  let L := M.toEuclideanLin.toContinuousLinearMap
  have hMU_comp := hU_clt.continuous_comp (g := fun v ↦ L v) L.continuous
  have hmap_M :
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin p ⊕ (Fin p × Fin p) ⊕ Fin p)) V).map
        (fun v ↦ M.toEuclideanLin v) =
      multivariateGaussian (0 : EuclideanSpace ℝ ((Fin p × Fin p) ⊕ Fin p))
        (momJointLimitingCov α₁ α₂ h S) := by
    have h0 := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin p ⊕ (Fin p × Fin p) ⊕ Fin p)) hV_psd M 0
    simpa only [add_zero, map_zero, momJointLimitingCov_def] using h0
  have hL_U (n : ℕ) (ω : Ω) :
      (Real.sqrt n)⁻¹ • ∑ k ∈ Finset.range n, momJointInfluenceSummand α₁ α₂ h S (X k ω) =
        L (U n ω) := by
    change _ = M.toEuclideanLin ((Real.sqrt n)⁻¹ •
      (∑ k ∈ Finset.range n, jointMomentEmbedding (X k ω) -
        (n : ℝ) • ∫ y, jointMomentEmbedding y ∂μ_mix))
    have hsum_eq : ∑ k ∈ Finset.range n, momJointInfluenceSummand α₁ α₂ h S (X k ω) =
        M.toEuclideanLin (∑ k ∈ Finset.range n, jointMomentEmbedding (X k ω) -
          (n : ℝ) • ∫ y, jointMomentEmbedding y ∂μ_mix) := by
      have hterm (k : ℕ) : momJointInfluenceSummand α₁ α₂ h S (X k ω) =
          M.toEuclideanLin (jointMomentEmbedding (X k ω)) -
            M.toEuclideanLin (∫ y, jointMomentEmbedding y ∂μ_mix) := by
        simpa only [map_sub] using
          (momJointInfluenceMatrix_toEuclideanLin_sub_mean hα₁ hα₂ hsum h hS (X k ω)).symm
      rw [map_sub, map_sum, Finset.sum_congr rfl (fun k _ ↦ hterm k), Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ n, map_smul]
    rw [hsum_eq, map_smul]
  have hinf_clt : TendstoInDistribution
      (fun (n : ℕ) ω ↦ (Real.sqrt n)⁻¹ •
        ∑ k ∈ Finset.range n, momJointInfluenceSummand α₁ α₂ h S (X k ω))
      atTop Z (fun _ ↦ P) P' := by
    refine ⟨?_, hZ.aemeasurable, ?_⟩
    · intro n
      have h1 : (fun ω ↦ (Real.sqrt n)⁻¹ • ∑ k ∈ Finset.range n,
          momJointInfluenceSummand α₁ α₂ h S (X k ω)) =
          fun ω ↦ L (U n ω) := funext fun ω ↦ hL_U n ω
      rw [h1]; exact hMU_comp.forall_aemeasurable n
    · have hpm_eq : (⟨P'.map Z, inferInstance⟩ :
          ProbabilityMeasure (EuclideanSpace ℝ ((Fin p × Fin p) ⊕ Fin p))) =
          ⟨(multivariateGaussian (0 : EuclideanSpace ℝ (Fin p ⊕ (Fin p × Fin p) ⊕ Fin p)) V).map
            ((fun v ↦ L v) ∘ id), inferInstance⟩ := by
        apply Subtype.ext
        simp only [Function.comp_id]
        rw [hZ.map_eq]; exact hmap_M.symm
      have hfn_eq : (fun n : ℕ ↦ (⟨P.map (fun ω ↦ (Real.sqrt n)⁻¹ • ∑ k ∈ Finset.range n,
          momJointInfluenceSummand α₁ α₂ h S (X k ω)), inferInstance⟩ :
          ProbabilityMeasure (EuclideanSpace ℝ ((Fin p × Fin p) ⊕ Fin p)))) =
          fun n ↦ ⟨P.map ((fun v ↦ L v) ∘ U n), inferInstance⟩ := by
        refine funext fun n ↦ Subtype.ext ?_
        change P.map (fun ω ↦ (Real.sqrt n)⁻¹ •
          ∑ k ∈ Finset.range n, momJointInfluenceSummand α₁ α₂ h S (X k ω)) =
          P.map ((fun v ↦ L v) ∘ U n)
        congr 1; exact funext fun ω ↦ hL_U n ω
      rw [hpm_eq, hfn_eq]; exact hMU_comp.tendsto
  have hmeas_lhs (n : ℕ) : AEMeasurable
      (fun ω ↦ Real.sqrt n • packVecPair
        (sampleCovMatrix (fun i : Fin n ↦ X i.1 ω) - popCovMatrix μ_mix)
        (sampleThirdMomentVec (fun i : Fin n ↦ X i.1 ω) - popThirdMomentVec μ_mix)) P := by
    have hsample : AEMeasurable (fun ω (i : Fin n) ↦ X i.1 ω) P :=
      AEMeasurable.of_eval fun i : Fin n ↦ (hX.2 i.1).aemeasurable
    have hpack : Measurable (fun q : Matrix (Fin p) (Fin p) ℝ × EuclideanSpace ℝ (Fin p) ↦
        packVecPair (q.1 - popCovMatrix μ_mix) (q.2 - popThirdMomentVec μ_mix)) := by
      refine (WithLp.measurable_toLp 2 ((Fin p × Fin p) ⊕ Fin p → ℝ)).comp
        (Measurable.of_eval fun a ↦ ?_)
      rcases a with ⟨k, l⟩ | j
      · have hpi1 : Measurable (fun A : Matrix (Fin p) (Fin p) ℝ ↦ A l k) :=
          (measurable_pi_apply k).comp (measurable_pi_apply l)
        exact ((hpi1.comp measurable_fst).sub measurable_const)
      · exact ((EuclideanSpace.proj (𝕜 := ℝ) j).measurable.comp measurable_snd).sub
          measurable_const
    have hmeas_pair : Measurable (fun q : Fin n → EuclideanSpace ℝ (Fin p) ↦
        (sampleCovMatrix q, sampleThirdMomentVec q)) :=
      measurable_sampleCovMatrix.prodMk measurable_sampleThirdMomentVec
    exact ((measurable_const_smul (Real.sqrt n)).comp (hpack.comp hmeas_pair)).comp_aemeasurable
      hsample
  exact TendstoInDistribution.of_isLittleOInProb_sub hinf_clt hmeas_lhs
    (joint_limiting_linearization hα₁ hα₂ hsum h hS hX)

end JointLimiting

end Papers.arxiv_2508_02412
