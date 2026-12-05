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

public import Papers.arxiv_2508_02412.TobiGenericSimplicity

import Papers.arxiv_2508_02412.WhiteningLinearization

/-!
# Measurability and Almost-Sure Affine Equivariance of Sample TOBI

This module establishes the Borel measurability and sharp almost-sure affine equivariance of
`tobiSampleEstimator` under i.i.d. two-component Gaussian location mixtures:

1. `measurable_tobiSampleEstimator`: Borel measurability of `tobiSampleEstimator` on sample arrays
   `Fin n → EuclideanSpace ℝ (Fin p)`.
2. `tobiSampleEstimator_affineEquivariant_ae`: sharp almost-sure affine equivariance of
   `tobiSampleEstimator` whenever $p = 0$, $p = 1 \wedge n \ge 2$, or
   $p \ge 2 \wedge n \ge p + 2$, complementing the sharp $n = p + 1$ ($p \ge 2$) regular-simplex
   counterexample in `TobiSampleRegularity`.

## Source correspondence

Formalizes `\label{lem:tobi_ae}` (Section 5 and Appendix A, `main.tex` lines 356–363 and
1516–1535 of `arXiv:2508.02412v1`).

## Formalization Notes

See `TobiSampleRegularity` and `README.md#formalization-notes` (Erratum #2:
`\label{lem:tobi_ae}` requires $n \ge p + 2$ when $p \ge 2$).
-/

public section

namespace Papers.arxiv_2508_02412

open Finset Matrix MeasureTheory ProbabilityTheory Real WithLp
open scoped BigOperators

section TobiMeasurabilityAndAE

private lemma measurable_sampleTobiMatrix {p n : ℕ} :
    Measurable (sampleTobiMatrix :
      (Fin n → EuclideanSpace ℝ (Fin p)) → Matrix (Fin p) (Fin p) ℝ) := by
  have hentry (k r s : Fin p) :
      Measurable (fun x : Fin n → EuclideanSpace ℝ (Fin p) ↦
        sampleThirdMomentSliceMatrix x k r s) := by
    have hfun : (fun x : Fin n → EuclideanSpace ℝ (Fin p) ↦
        sampleThirdMomentSliceMatrix x k r s) =
        fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (x i).ofLp r * (x i).ofLp k * (x i).ofLp s := by
      ext x; rw [sampleThirdMomentSliceMatrix_apply]
    rw [hfun]
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
    exact (((EuclideanSpace.proj (𝕜 := ℝ) r).measurable.comp (measurable_pi_apply i)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) k).measurable.comp (measurable_pi_apply i))).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) s).measurable.comp (measurable_pi_apply i))
  refine Measurable.of_eval fun r ↦ Measurable.of_eval fun s ↦ ?_
  have hfun : (fun x : Fin n → EuclideanSpace ℝ (Fin p) ↦ sampleTobiMatrix x r s) =
      fun x ↦ ∑ k : Fin p, ∑ l : Fin p,
        sampleThirdMomentSliceMatrix x k r l * sampleThirdMomentSliceMatrix x k l s := by
    ext x
    simp only [sampleTobiMatrix_eq_sum_sq, Matrix.sum_apply, sq, Matrix.mul_apply]
  rw [hfun]
  exact Finset.measurable_sum Finset.univ fun k _ ↦
    Finset.measurable_sum Finset.univ fun l _ ↦ (hentry k r l).mul (hentry k l s)

/-- Borel measurability of `tobiSampleEstimator`. -/
theorem measurable_tobiSampleEstimator {p n : ℕ} :
    Measurable (tobiSampleEstimator :
      (Fin n → EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (Fin p)) := by
  by_cases hp : p = 0
  · subst hp
    have hconst : (tobiSampleEstimator :
        (Fin n → EuclideanSpace ℝ (Fin 0)) → EuclideanSpace ℝ (Fin 0)) = fun _ ↦ 0 :=
      funext fun _ ↦ Subsingleton.elim _ _
    rw [hconst]
    exact measurable_const
  · have : NeZero p := ⟨hp⟩
    have hrew : (tobiSampleEstimator :
        (Fin n → EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (Fin p)) =
        fun x ↦ (posDefInvSqrt (sampleCovMatrix x)).toEuclideanLin
          (measurableLeadingEigenvector (sampleTobiMatrix (whitenSample x))) := by
      ext x i; rw [tobiSampleEstimator_def]
    rw [hrew]
    exact measurable_matrix_apply_euclidean measurable_posDefInvSqrt_sampleCovMatrix
      ((measurable_measurableLeadingEigenvector.comp measurable_sampleTobiMatrix).comp
        measurable_whitenSample)

/-- **Almost-sure affine equivariance of sample TOBI**:
under any i.i.d. two-component Gaussian location mixture with positive-definite within-group
covariance $\boldsymbol{\Sigma} > \mathbf{0}$, whenever $p = 0$, $p = 1 \wedge n \ge 2$, or
$p \ge 2 \wedge n \ge p + 2$, for every invertible $\mathbf{A} \in \mathbb{R}^{p \times p}$ and
shift $\mathbf{b} \in \mathbb{R}^p$, almost surely
$$\hat{\boldsymbol{\theta}}_{\mathrm{L}}(\mathbf{A}^\top \mathbf{X}_i + \mathbf{b}) =
s \mathbf{A}^{-1} \hat{\boldsymbol{\theta}}_{\mathrm{L}}(\mathbf{X}_i)$$
for some sign $s \in \{-1, 1\}$. -/
theorem tobiSampleEstimator_affineEquivariant_ae {p n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hsum : α₁ + α₂ = 1) (μ₁ μ₂ : EuclideanSpace ℝ (Fin p))
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    (hdim : p = 0 ∨ (p = 1 ∧ 2 ≤ n) ∨ (2 ≤ p ∧ p + 2 ≤ n))
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hX : IsIIDGaussianLocationMixture P α₁ α₂ μ₁ μ₂ S X)
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : IsUnit A) (b : EuclideanSpace ℝ (Fin p)) :
    ∀ᵐ ω ∂P, ∃ s ∈ ({-1, 1} : Set ℝ),
      tobiSampleEstimator (fun i : Fin n ↦ Aᵀ.toEuclideanLin (X i.1 ω) + b) =
        s • A⁻¹.toEuclideanLin (tobiSampleEstimator (fun i : Fin n ↦ X i.1 ω)) := by
  have hn_cov : p = 0 ∨ p + 1 ≤ n := by
    rcases hdim with rfl | ⟨rfl, hn⟩ | ⟨hp, hpn⟩ <;> omega
  have hCov := sampleCovMatrix_posDef_ae hα₁ hα₂ hsum μ₁ μ₂ hS hn_cov hX
  have hSimple := ae_hasSimpleLeadingEigenvector_sampleTobiMatrix hα₁ hα₂ hsum μ₁ μ₂ hS hdim hX
  filter_upwards [hCov, hSimple] with ω hC hsim
  exact tobiSampleEstimator_affineEquivariant_of_simple (fun i : Fin n ↦ X i.1 ω) hC hsim hA b

end TobiMeasurabilityAndAE

end Papers.arxiv_2508_02412
