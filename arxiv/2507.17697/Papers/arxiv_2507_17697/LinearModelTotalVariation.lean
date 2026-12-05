module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janis Keck, "Frequentist Asymptotics of
   Variational Laplace", arXiv:2507.17697, https://arxiv.org/abs/2507.17697. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_17697.LinearModelExactVIAsymptotics
public import Papers.arxiv_2507_17697.TotalVariationLemma
public import Papers.arxiv_2507_17697.UnderdispersionAndNonEquivalence
public import TauCeti.Analysis.Matrix.EuclideanLin

import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Optimal Diagonal Gaussian and Total Variation Convergence in the Linear Model

This module establishes the KL-optimality of the diagonal Gaussian limit `g̃_h^{(n)}` and proves
total variation convergence between rescaled Variational
Laplace, `g̃_h^{(n)}`, and the rescaled exact mean-field Gaussian KL-minimizer `q*^{(n)}` in
Janis Keck, *Frequentist Asymptotics of Variational Laplace*
(`arXiv:2507.17697`):

1. **Optimal diagonal KL projection**: invariance of `optDiagCov` on
   `c • I(θ₀, λ₀)⁻¹` (`c ≠ 0`), diagonal KL optimality, and unique zero-KL characterization.
2. **Rescaled Gaussian laws and product-measure equivalence**: definitions of
   `linearOneStepEstimator`, `linearRescaledVLGaussian`, `linearRescaledExactVIGaussian`, and
   `linearRescaledOptimalGaussian`, together with exact pushforward and `paperTVDist` agreement
   between diagonal 2D `multivariateGaussian` measures on `EuclideanSpace ℝ (Fin 2)` and product
   Gaussians on `ℝ × ℝ`.
3. **Total variation convergence**: `paperTVDist` and `tvDist`
   convergence of rescaled VL and rescaled exact VI to `g̃_h^{(n)}` and to each other (both via
   Bahadur linearization and via `HasLAN` + local regularity using
   `totalvariationconvergencelemma_repaired`).

## Main declarations

* `Papers.arxiv_2507_17697.optDiagCov_smul_linearFisherInfoInv`,
  `Papers.arxiv_2507_17697.klDiv_multivariateGaussian_diagonal_linearFisherInfoInv_le`,
  `Papers.arxiv_2507_17697.klDiv_multivariateGaussian_diagonal_linearFisherInfoInv_eq_zero_iff`:
  diagonal KL projection optimality for `\label{optimalGaussian}`.
* `Papers.arxiv_2507_17697.linearOneStepEstimator`,
  `Papers.arxiv_2507_17697.linearOneStepEstimator_def`,
  `Papers.arxiv_2507_17697.linearOneStepEstimator_bahadur_zero`,
  `Papers.arxiv_2507_17697.linearOneStepEstimator_bahadur_isLittleOP`,
  `Papers.arxiv_2507_17697.linearRescaledVLGaussian`,
  `Papers.arxiv_2507_17697.linearRescaledVLGaussian_def`,
  `Papers.arxiv_2507_17697.linearRescaledExactVIGaussian`,
  `Papers.arxiv_2507_17697.linearRescaledExactVIGaussian_def`,
  `Papers.arxiv_2507_17697.linearRescaledOptimalGaussian`,
  `Papers.arxiv_2507_17697.linearRescaledOptimalGaussian_def`: rescaled Gaussian approximations
  and canonical one-step estimator.
* `Papers.arxiv_2507_17697.multivariateGaussian_diagonal_finTwo_map_eq_prod`,
  `Papers.arxiv_2507_17697.paperTVDist_map_measurableEquiv`,
  `Papers.arxiv_2507_17697.paperTVDist_multivariateGaussian_diagonal_finTwo_eq_prod`:
  `paperTVDist` invariance and product-Gaussian equivalence.
* `Papers.arxiv_2507_17697.linear_vl_paperTVDist_optimalGaussian_isLittleOP`,
  `Papers.arxiv_2507_17697.linear_exact_vi_paperTVDist_optimalGaussian_isLittleOP`,
  `Papers.arxiv_2507_17697.prop_variationconvergence_linear`,
  `Papers.arxiv_2507_17697.prop_variationconvergence_linear_of_kl_minimizer`,
  `Papers.arxiv_2507_17697.linear_vl_paperTVDist_optimalGaussian_of_hasLAN_isLittleOP`:
  `\label{variationconvergence}` and LAN total variation convergence.

## Source correspondence

From `thesis.tex` (`arXiv:2507.17697`):
* `\label{optimalGaussian}` (L825), `\label{variationconvergence}` (L961–969, L1849–1868):
  `klDiv_multivariateGaussian_diagonal_linearFisherInfoInv_eq_zero_iff`,
  `linear_vl_paperTVDist_optimalGaussian_isLittleOP`, `prop_variationconvergence_linear`,
  `prop_variationconvergence_linear_of_kl_minimizer`.
* `\label{totalvariationconvergencelemma}` (L1873–1899):
  `linear_vl_paperTVDist_optimalGaussian_of_hasLAN_isLittleOP`.
-/

public section

open Filter InformationTheory Matrix MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2507_17697

/-! ### 1. `optimalGaussian` (L825) and Rescaled Gaussian Approximations -/

section OptimalGaussianAndTV

private lemma posDef_smul_linearFisherInfoInv {a : ℝ} (ha : a ≠ 0) (lam₀ : ℝ) {c : ℝ}
    (hc : 0 < c) : (c • linearFisherInfoInv a lam₀).PosDef := by
  have hdiag : c • linearFisherInfoInv a lam₀ =
      Matrix.diagonal ![c * (Real.exp lam₀ / a ^ 2), c * 2] := by
    rw [linearFisherInfoInv_def]; ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hdiag, Matrix.posDef_diagonal_iff]
  intro i; fin_cases i
  · change 0 < c * (Real.exp lam₀ / a ^ 2); positivity
  · change 0 < c * 2; positivity

/-- Because `linearFisherInfoInv a lam₀` is already diagonal, `optDiagCov` leaves
`c • linearFisherInfoInv a lam₀` invariant for `c ≠ 0` (Eq. L1853–1858). -/
theorem optDiagCov_smul_linearFisherInfoInv {a : ℝ} (ha : a ≠ 0) (lam₀ : ℝ) {c : ℝ} (hc : c ≠ 0) :
    optDiagCov (c • linearFisherInfoInv a lam₀) = c • linearFisherInfoInv a lam₀ := by
  have hsmul : c • linearFisherInfoInv a lam₀ =
      Matrix.diagonal ![c * (Real.exp lam₀ / a ^ 2), c * 2] := by
    rw [linearFisherInfoInv_def]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hinv : (c • linearFisherInfoInv a lam₀)⁻¹ =
      Matrix.diagonal ![(c * (Real.exp lam₀ / a ^ 2))⁻¹, (c * 2)⁻¹] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hsmul, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp
    · field_simp [hc, ha, (Real.exp_pos lam₀).ne']
    · field_simp [hc]
  rw [optDiagCov_def, hinv, hsmul]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- KL optimality for diagonal Gaussian approximations to `N(m₂, c • I(θ₀, λ₀)⁻¹)` (`c > 0`,
`\label{optimalGaussian}` L825, L1853): `N(m₂, c • I(θ₀, λ₀)⁻¹)` itself attains the minimum. -/
theorem klDiv_multivariateGaussian_diagonal_linearFisherInfoInv_le {a : ℝ} (ha : a ≠ 0)
    (lam₀ : ℝ) {c : ℝ} (hc : 0 < c) (m₁ m₂ : EuclideanSpace ℝ (Fin 2)) {σ : Fin 2 → ℝ}
    (hσ : ∀ j, 0 < σ j) :
    klDiv (multivariateGaussian m₂ (c • linearFisherInfoInv a lam₀))
        (multivariateGaussian m₂ (c • linearFisherInfoInv a lam₀)) ≤
      klDiv (multivariateGaussian m₁ (Matrix.diagonal σ))
        (multivariateGaussian m₂ (c • linearFisherInfoInv a lam₀)) := by
  have hle := klDiv_multivariateGaussian_optDiagCov_le m₁ m₂ hσ
    (posDef_smul_linearFisherInfoInv ha lam₀ hc)
  rwa [optDiagCov_smul_linearFisherInfoInv ha lam₀ hc.ne'] at hle

/-- Unique KL minimization for `\label{optimalGaussian}` (L825, L1853): a diagonal Gaussian
`N(m₁, diag σ)` has zero KL divergence to `N(m₂, c • I(θ₀, λ₀)⁻¹)` (`c > 0`) if and only if
`m₁ = m₂` and `Matrix.diagonal σ = c • linearFisherInfoInv a lam₀`. -/
theorem klDiv_multivariateGaussian_diagonal_linearFisherInfoInv_eq_zero_iff {a : ℝ} (ha : a ≠ 0)
    (lam₀ : ℝ) {c : ℝ} (hc : 0 < c) (m₁ m₂ : EuclideanSpace ℝ (Fin 2)) {σ : Fin 2 → ℝ}
    (hσ : ∀ j, 0 < σ j) :
    klDiv (multivariateGaussian m₁ (Matrix.diagonal σ))
        (multivariateGaussian m₂ (c • linearFisherInfoInv a lam₀)) = 0 ↔
      m₁ = m₂ ∧ Matrix.diagonal σ = c • linearFisherInfoInv a lam₀ := by
  have hS := posDef_smul_linearFisherInfoInv ha lam₀ hc
  have h0 : klDiv (multivariateGaussian m₂ (optDiagCov (c • linearFisherInfoInv a lam₀)))
      (multivariateGaussian m₂ (c • linearFisherInfoInv a lam₀)) = 0 := by
    rw [optDiagCov_smul_linearFisherInfoInv ha lam₀ hc.ne', klDiv_self]
  have hiff := klDiv_multivariateGaussian_optDiagCov_eq_iff m₁ m₂ hσ hS
  rw [h0] at hiff
  refine hiff.trans (and_congr Iff.rfl ⟨fun h ↦ ?_, fun h j ↦ ?_⟩)
  · ext i j; by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply, ↓reduceIte]
      rw [h i, ← optDiagCov_apply_diag (c • linearFisherInfoInv a lam₀) i,
        optDiagCov_smul_linearFisherInfoInv ha lam₀ hc.ne']
    · rw [Matrix.diagonal_apply_ne _ hij, Matrix.smul_apply, linearFisherInfoInv_def,
        Matrix.diagonal_apply_ne _ hij, smul_zero]
  · have hj := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M j j) h
    simp only [Matrix.diagonal_apply, ↓reduceIte] at hj
    rw [← optDiagCov_smul_linearFisherInfoInv ha lam₀ hc.ne', optDiagCov_apply_diag] at hj
    exact hj

/-- Canonical score-based one-step asymptotically efficient estimator
`θ̂^{(n)} = (θ₀, λ₀) + I(θ₀, λ₀)⁻¹ Ψ^{(n)}(θ₀, λ₀)`. -/
noncomputable def linearOneStepEstimator (a θ₀ lam₀ : ℝ) (n : ℕ) (y : ℕ → ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![θ₀, lam₀] +
    (linearFisherInfoInv a lam₀).toEuclideanLin
      (linearSampleScore a n y (WithLp.toLp 2 ![θ₀, lam₀]))

/-- Definitional unfolding of `linearOneStepEstimator`. -/
theorem linearOneStepEstimator_def (a θ₀ lam₀ : ℝ) (n : ℕ) (y : ℕ → ℝ) :
    linearOneStepEstimator a θ₀ lam₀ n y =
      WithLp.toLp 2 ![θ₀, lam₀] +
        (linearFisherInfoInv a lam₀).toEuclideanLin
          (linearSampleScore a n y (WithLp.toLp 2 ![θ₀, lam₀])) :=
  by rfl

/-- Exact zero Bahadur residual for `linearOneStepEstimator`. -/
theorem linearOneStepEstimator_bahadur_zero (a θ₀ lam₀ : ℝ) (n : ℕ) (y : ℕ → ℝ) :
    √(n : ℝ) • (linearOneStepEstimator a θ₀ lam₀ n y - WithLp.toLp 2 ![θ₀, lam₀]) -
      (linearFisherInfoInv a lam₀).toEuclideanLin
        (√(n : ℝ) • linearSampleScore a n y (WithLp.toLp 2 ![θ₀, lam₀])) = 0 := by
  rw [linearOneStepEstimator_def, add_sub_cancel_left, LinearMap.map_smul, sub_self]

/-- Zero-Bahadur representation in probability (`o_P(1)`) for `linearOneStepEstimator`. -/
theorem linearOneStepEstimator_bahadur_isLittleOP {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (a θ₀ lam₀ : ℝ) (y : ℕ → Ω → ℝ) :
    IsLittleOP P (fun n ω ↦
      √(n : ℝ) • (linearOneStepEstimator a θ₀ lam₀ n (fun i ↦ y i ω) -
        WithLp.toLp 2 ![θ₀, lam₀]) -
        (linearFisherInfoInv a lam₀).toEuclideanLin (√(n : ℝ) •
          linearSampleScore a n (fun i ↦ y i ω) (WithLp.toLp 2 ![θ₀, lam₀]))) := by
  have h0 : (fun (n : ℕ) (ω : Ω) ↦
      √(n : ℝ) • (linearOneStepEstimator a θ₀ lam₀ n (fun i ↦ y i ω) -
        WithLp.toLp 2 ![θ₀, lam₀]) -
        (linearFisherInfoInv a lam₀).toEuclideanLin (√(n : ℝ) •
          linearSampleScore a n (fun i ↦ y i ω) (WithLp.toLp 2 ![θ₀, lam₀]))) =
      fun _ _ ↦ 0 := funext fun n ↦ funext fun ω ↦
    linearOneStepEstimator_bahadur_zero a θ₀ lam₀ n (fun i ↦ y i ω)
  rw [h0]; exact isLittleOP_const tendsto_const_nhds

/-- Rescaled Variational Laplace Gaussian distribution
`q̃_{μ̃^{(n)}, Σ̃^{(n)}} = N(√n ((μ_θ, μ_λ) - (θ₀, λ₀)), n diag(σ_θ, σ_λ))` (L962–967). -/
noncomputable def linearRescaledVLGaussian (θ₀ lam₀ : ℝ) (n : ℕ) (x : ℝ × ℝ × ℝ × ℝ) :
    Measure (EuclideanSpace ℝ (Fin 2)) :=
  multivariateGaussian
    (√(n : ℝ) • (WithLp.toLp 2 ![x.1, x.2.2.1] - WithLp.toLp 2 ![θ₀, lam₀]))
    ((n : ℝ) • Matrix.diagonal ![x.2.1, x.2.2.2])

/-- Definitional unfolding of `linearRescaledVLGaussian`. -/
theorem linearRescaledVLGaussian_def (θ₀ lam₀ : ℝ) (n : ℕ) (x : ℝ × ℝ × ℝ × ℝ) :
    linearRescaledVLGaussian θ₀ lam₀ n x =
      multivariateGaussian
        (√(n : ℝ) • (WithLp.toLp 2 ![x.1, x.2.2.1] - WithLp.toLp 2 ![θ₀, lam₀]))
        ((n : ℝ) • Matrix.diagonal ![x.2.1, x.2.2.2]) :=
  by rfl

/-- Rescaled exact mean-field Gaussian KL-minimizer distribution
`q̃_h^{*(n)} = N(√n ((μ_θ*, μ_λ*) - (θ₀, λ₀)), n diag(σ_θ*, σ_λ*))` (L964–967). -/
noncomputable def linearRescaledExactVIGaussian (θ₀ lam₀ : ℝ) (n : ℕ) (x : ℝ × ℝ × ℝ × ℝ) :
    Measure (EuclideanSpace ℝ (Fin 2)) :=
  linearRescaledVLGaussian θ₀ lam₀ n x

/-- Definitional unfolding of `linearRescaledExactVIGaussian`. -/
theorem linearRescaledExactVIGaussian_def (θ₀ lam₀ : ℝ) (n : ℕ) (x : ℝ × ℝ × ℝ × ℝ) :
    linearRescaledExactVIGaussian θ₀ lam₀ n x =
      multivariateGaussian
        (√(n : ℝ) • (WithLp.toLp 2 ![x.1, x.2.2.1] - WithLp.toLp 2 ![θ₀, lam₀]))
        ((n : ℝ) • Matrix.diagonal ![x.2.1, x.2.2.2]) :=
  by rfl

/-- Rescaled KL-optimal diagonal Gaussian `g̃_h^{(n)} = N(√n (θ̂^{(n)} - (θ₀, λ₀)), I(θ₀, λ₀)⁻¹)`
(Eqs. L825, L1858). -/
noncomputable def linearRescaledOptimalGaussian (a θ₀ lam₀ : ℝ) (n : ℕ)
    (θ_hat : EuclideanSpace ℝ (Fin 2)) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  multivariateGaussian (√(n : ℝ) • (θ_hat - WithLp.toLp 2 ![θ₀, lam₀]))
    (linearFisherInfoInv a lam₀)

/-- Definitional unfolding of `linearRescaledOptimalGaussian`. -/
theorem linearRescaledOptimalGaussian_def (a θ₀ lam₀ : ℝ) (n : ℕ)
    (θ_hat : EuclideanSpace ℝ (Fin 2)) :
    linearRescaledOptimalGaussian a θ₀ lam₀ n θ_hat =
      multivariateGaussian (√(n : ℝ) • (θ_hat - WithLp.toLp 2 ![θ₀, lam₀]))
        (linearFisherInfoInv a lam₀) :=
  by rfl

/-- Exact pushforward equivalence identifying a diagonal 2D `multivariateGaussian` on
`EuclideanSpace ℝ (Fin 2)` with the product `(gaussianReal μ₁ σ₁.toNNReal).prod (gaussianReal μ₂
σ₂.toNNReal)` on `ℝ × ℝ`. -/
theorem multivariateGaussian_diagonal_finTwo_map_eq_prod (μ₁ μ₂ : ℝ) {σ₁ σ₂ : ℝ} (hσ₁ : 0 ≤ σ₁)
    (hσ₂ : 0 ≤ σ₂) :
    (multivariateGaussian (WithLp.toLp 2 ![μ₁, μ₂]) (Matrix.diagonal ![σ₁, σ₂])).map
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0, x 1)) =
      (gaussianReal μ₁ σ₁.toNNReal).prod (gaussianReal μ₂ σ₂.toNNReal) := by
  let m : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![μ₁, μ₂]
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![Real.sqrt σ₁, Real.sqrt σ₂]
  have htr : D.transpose = D := by
    dsimp only [D]; ext i j; by_cases hij : i = j <;> simp [hij, Ne.symm]
  have hcov : D * (1 : Matrix (Fin 2) (Fin 2) ℝ) * D.transpose = Matrix.diagonal ![σ₁, σ₂] := by
    rw [Matrix.mul_one, htr]; dsimp only [D]; rw [Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Real.mul_self_sqrt hσ₁, Real.mul_self_sqrt hσ₂]
  have haff := TauCeti.Probability.map_affine_multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
    Matrix.PosSemidef.one D m
  rw [D.toEuclideanLin.map_zero, zero_add, hcov] at haff
  rw [← haff, TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0,
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable]
  have hcomp : (((fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0, x 1)) ∘
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ D.toEuclideanLin x + m)) ∘
      (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2))) =
      Prod.map (fun t ↦ μ₁ + Real.sqrt σ₁ * t) (fun t ↦ μ₂ + Real.sqrt σ₂ * t) ∘
        MeasurableEquiv.piFinTwo (fun _ ↦ ℝ) := by
    ext f <;> simp [D, m, Matrix.toLpLin_apply, Matrix.mulVec_diagonal] <;> ring
  rw [hcomp, ← Measure.map_map (by fun_prop) (MeasurableEquiv.piFinTwo (fun _ ↦ ℝ)).measurable]
  simp only [PiLp.zero_apply]
  rw [(measurePreserving_piFinTwo (fun _ : Fin 2 ↦ gaussianReal 0 1)).map_eq,
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    TauCeti.Probability.gaussianReal_map_const_add_const_mul,
    TauCeti.Probability.gaussianReal_map_const_add_const_mul]
  congr 2
  · simp
  · apply NNReal.coe_injective; simp [Real.sq_sqrt hσ₁, Real.coe_toNNReal _ hσ₁]
  · simp
  · apply NNReal.coe_injective; simp [Real.sq_sqrt hσ₂, Real.coe_toNNReal _ hσ₂]

/-- Invariance of `paperTVDist` under measurable equivalences of probability spaces. -/
theorem paperTVDist_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    paperTVDist (μ.map e) (ν.map e) = paperTVDist μ ν := by
  rw [paperTVDist_eq_iSup_abs_measureReal_sub, paperTVDist_eq_iSup_abs_measureReal_sub]
  refine le_antisymm (ciSup_le fun ⟨s, hs⟩ ↦ ?_) (ciSup_le fun ⟨t, ht⟩ ↦ ?_)
  · dsimp only
    rw [map_measureReal_apply e.measurable hs, map_measureReal_apply e.measurable hs]
    exact (abs_measureReal_sub_le_paperTVDist μ ν (e.measurable hs)).trans_eq
      (paperTVDist_eq_iSup_abs_measureReal_sub μ ν)
  · dsimp only
    have ht' : e ⁻¹' (e.symm ⁻¹' t) = t := by ext x; simp
    rw [← ht', ← map_measureReal_apply e.measurable (e.symm.measurable ht),
      ← map_measureReal_apply e.measurable (e.symm.measurable ht)]
    exact (abs_measureReal_sub_le_paperTVDist (μ.map e) (ν.map e)
      (e.symm.measurable ht)).trans_eq
      (paperTVDist_eq_iSup_abs_measureReal_sub (μ.map e) (ν.map e))

/-- Exact `paperTVDist` (and hence `tvDist`) agreement between diagonal 2D `multivariateGaussian`
measures on `EuclideanSpace ℝ (Fin 2)` and product Gaussians on `ℝ × ℝ`. -/
theorem paperTVDist_multivariateGaussian_diagonal_finTwo_eq_prod (μ₁ μ₂ ν₁ ν₂ : ℝ)
    {σ₁ σ₂ τ₁ τ₂ : ℝ} (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂) (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) :
    paperTVDist
        ((gaussianReal μ₁ σ₁.toNNReal).prod (gaussianReal μ₂ σ₂.toNNReal))
        ((gaussianReal ν₁ τ₁.toNNReal).prod (gaussianReal ν₂ τ₂.toNNReal)) =
      paperTVDist
        (multivariateGaussian (WithLp.toLp 2 ![μ₁, μ₂]) (Matrix.diagonal ![σ₁, σ₂]))
        (multivariateGaussian (WithLp.toLp 2 ![ν₁, ν₂]) (Matrix.diagonal ![τ₁, τ₂])) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.piFinTwo (fun _ ↦ ℝ))
  rw [← multivariateGaussian_diagonal_finTwo_map_eq_prod μ₁ μ₂ hσ₁ hσ₂,
    ← multivariateGaussian_diagonal_finTwo_map_eq_prod ν₁ ν₂ hτ₁ hτ₂]
  exact paperTVDist_map_measurableEquiv e _ _

/-! ### 2. `\label{variationconvergence}` (L961–969) and LAN Comparison -/

section TVConvergence

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {a m_θ s_θ m_lam s_lam θ₀ lam₀ : ℝ} {y : ℕ → Ω → ℝ}
  {fp vi : ℕ → Ω → ℝ × ℝ × ℝ × ℝ}

omit [MeasurableSpace Ω] in
private lemma posDef_rescaled_vl_cov (hs_θ : 0 < s_θ) (hs_lam : 0 < s_lam)
    (hfp : ∀ n, 1 ≤ n → ∀ ω,
      IsLinearVLFixedPoint a m_θ s_θ m_lam s_lam n (fun i ↦ y i ω) (fp n ω)) :
    ∀ᶠ (n : ℕ) in atTop, ∀ ω,
      ((n : ℝ) • Matrix.diagonal ![(fp n ω).2.1, (fp n ω).2.2.2]).PosDef := by
  filter_upwards [eventually_ge_atTop 1] with n hn ω
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfp' := isLinearVLFixedPoint_eta (hfp n hn ω)
  have hdiag : (n : ℝ) • Matrix.diagonal ![(fp n ω).2.1, (fp n ω).2.2.2] =
      Matrix.diagonal ![(n : ℝ) * (fp n ω).2.1, (n : ℝ) * (fp n ω).2.2.2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hdiag, Matrix.posDef_diagonal_iff]
  intro i; fin_cases i
  · exact mul_pos hn_pos (hfp'.sigmaTheta_pos hs_θ.ne')
  · exact mul_pos hn_pos (hfp'.sigmaLambda_pos hs_lam.ne')

omit [MeasurableSpace Ω] in
private lemma posDef_rescaled_exact_vi_cov
    (hvi : ∀ n, 1 ≤ n → ∀ ω,
      IsLinearGaussianVIFixedPoint a m_θ s_θ m_lam s_lam n (fun i ↦ y i ω) (vi n ω)) :
    ∀ᶠ (n : ℕ) in atTop, ∀ ω,
      ((n : ℝ) • Matrix.diagonal ![(vi n ω).2.1, (vi n ω).2.2.2]).PosDef := by
  filter_upwards [eventually_ge_atTop 1] with n hn ω
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hvi' := (isLinearGaussianVIFixedPoint_def ..).mp (hvi n hn ω)
  have hdiag : (n : ℝ) • Matrix.diagonal ![(vi n ω).2.1, (vi n ω).2.2.2] =
      Matrix.diagonal ![(n : ℝ) * (vi n ω).2.1, (n : ℝ) * (vi n ω).2.2.2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hdiag, Matrix.posDef_diagonal_iff]
  intro i; fin_cases i
  · exact mul_pos hn_pos hvi'.1
  · exact mul_pos hn_pos hvi'.2.1

/-- Total variation convergence between the rescaled Variational Laplace Gaussian and the
rescaled KL-optimal diagonal Gaussian `g̃_h^{(n)}` for any asymptotically linear estimator
`θ_hat`. -/
theorem linear_vl_paperTVDist_optimalGaussian_isLittleOP (ha : a ≠ 0) (hs_θ : 0 < s_θ)
    (hs_lam : 0 < s_lam) (hindep : iIndepFun y P)
    (hlaw : ∀ i, HasLaw (y i) (gaussianReal (a * θ₀) (Real.exp lam₀).toNNReal) P)
    (hfp : ∀ n, 1 ≤ n → ∀ ω,
      IsLinearVLFixedPoint a m_θ s_θ m_lam s_lam n (fun i ↦ y i ω) (fp n ω))
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hbah : IsLittleOP P (fun n ω ↦
      √(n : ℝ) • (θ_hat n ω - WithLp.toLp 2 ![θ₀, lam₀]) -
        (linearFisherInfoInv a lam₀).toEuclideanLin
          (√(n : ℝ) • linearSampleScore a n (fun i ↦ y i ω) (WithLp.toLp 2 ![θ₀, lam₀])))) :
    IsLittleOP P (fun n ω ↦ paperTVDist
      (linearRescaledVLGaussian θ₀ lam₀ n (fp n ω))
      (linearRescaledOptimalGaussian a θ₀ lam₀ n (θ_hat n ω))) := by
  simp_rw [linearRescaledVLGaussian_def, linearRescaledOptimalGaussian_def]
  exact tendsto_paperTVDist_multivariateGaussian_of_diff_isLittleOP P _ _ _
    (linearFisherInfoInv a lam₀) (posDef_rescaled_vl_cov hs_θ hs_lam hfp)
    (by simpa using posDef_smul_linearFisherInfoInv ha lam₀ one_pos)
    (((linear_vl_bahadur_representation ha hs_θ hs_lam hindep hlaw hfp).sub hbah).congr'
      (Eventually.of_forall fun _ ↦ by funext ω; abel))
    (linear_vl_rescaled_cov_entry_tendsto ha hs_θ hs_lam hindep hlaw hfp)

/-- Total variation convergence between the rescaled exact mean-field Gaussian KL-minimizer and
`g̃_h^{(n)}` for any asymptotically linear estimator `θ_hat`. -/
theorem linear_exact_vi_paperTVDist_optimalGaussian_isLittleOP (ha : a ≠ 0) (hs_θ : 0 < s_θ)
    (hs_lam : 0 < s_lam) (hindep : iIndepFun y P)
    (hlaw : ∀ i, HasLaw (y i) (gaussianReal (a * θ₀) (Real.exp lam₀).toNNReal) P)
    (hvi : ∀ n, 1 ≤ n → ∀ ω,
      IsLinearGaussianVIFixedPoint a m_θ s_θ m_lam s_lam n (fun i ↦ y i ω) (vi n ω))
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hbah : IsLittleOP P (fun n ω ↦
      √(n : ℝ) • (θ_hat n ω - WithLp.toLp 2 ![θ₀, lam₀]) -
        (linearFisherInfoInv a lam₀).toEuclideanLin
          (√(n : ℝ) • linearSampleScore a n (fun i ↦ y i ω) (WithLp.toLp 2 ![θ₀, lam₀])))) :
    IsLittleOP P (fun n ω ↦ paperTVDist
      (linearRescaledExactVIGaussian θ₀ lam₀ n (vi n ω))
      (linearRescaledOptimalGaussian a θ₀ lam₀ n (θ_hat n ω))) := by
  simp_rw [linearRescaledExactVIGaussian_def, linearRescaledOptimalGaussian_def]
  exact tendsto_paperTVDist_multivariateGaussian_of_diff_isLittleOP P _ _ _
    (linearFisherInfoInv a lam₀) (posDef_rescaled_exact_vi_cov hvi)
    (by simpa using posDef_smul_linearFisherInfoInv ha lam₀ one_pos)
    (((linear_exact_vi_bahadur_representation ha hs_θ hs_lam hindep hlaw hvi).sub hbah).congr'
      (Eventually.of_forall fun _ ↦ by funext ω; abel))
    (linear_exact_vi_rescaled_cov_entry_tendsto ha hs_θ hs_lam hindep hlaw hvi)

/-- **Proposition `\label{variationconvergence}` (L961–969, L1849–1868)**:
for i.i.d. observations `y_i ~ N(a θ₀, e^{λ₀})` (`a ≠ 0`, `s_θ, s_λ > 0`), the rescaled
Variational Laplace distribution and the rescaled exact mean-field Gaussian KL-minimizer
(equivalently `IsLinearGaussianVIFixedPoint`) converge to each other in total variation distance
(both `paperTVDist` and `tvDist`), and both converge to `g̃_h^{(n)}`. -/
theorem prop_variationconvergence_linear (ha : a ≠ 0) (hs_θ : 0 < s_θ) (hs_lam : 0 < s_lam)
    (hindep : iIndepFun y P)
    (hlaw : ∀ i, HasLaw (y i) (gaussianReal (a * θ₀) (Real.exp lam₀).toNNReal) P)
    (hfp : ∀ n, 1 ≤ n → ∀ ω,
      IsLinearVLFixedPoint a m_θ s_θ m_lam s_lam n (fun i ↦ y i ω) (fp n ω))
    (hvi : ∀ n, 1 ≤ n → ∀ ω,
      IsLinearGaussianVIFixedPoint a m_θ s_θ m_lam s_lam n (fun i ↦ y i ω) (vi n ω)) :
    IsLittleOP P (fun n ω ↦ paperTVDist
      (linearRescaledVLGaussian θ₀ lam₀ n (fp n ω))
      (linearRescaledExactVIGaussian θ₀ lam₀ n (vi n ω))) ∧
    IsLittleOP P (fun n ω ↦ tvDist
      (linearRescaledVLGaussian θ₀ lam₀ n (fp n ω))
      (linearRescaledExactVIGaussian θ₀ lam₀ n (vi n ω))) := by
  let θ_opt : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun n ω ↦
    linearOneStepEstimator a θ₀ lam₀ n (fun i ↦ y i ω)
  have hbah := linearOneStepEstimator_bahadur_isLittleOP P a θ₀ lam₀ y
  have h1 := linear_vl_paperTVDist_optimalGaussian_isLittleOP ha hs_θ hs_lam hindep hlaw hfp hbah
  have h2 := linear_exact_vi_paperTVDist_optimalGaussian_isLittleOP ha hs_θ hs_lam hindep hlaw hvi
    hbah
  have hpaper : IsLittleOP P (fun n ω ↦ paperTVDist
      (linearRescaledVLGaussian θ₀ lam₀ n (fp n ω))
      (linearRescaledExactVIGaussian θ₀ lam₀ n (vi n ω))) := by
    refine isLittleOP_of_norm_le (h1.add h2) (Eventually.of_forall fun n ω ↦ ?_)
    have _ : IsProbabilityMeasure
        (linearRescaledOptimalGaussian a θ₀ lam₀ n (θ_opt n ω)) := by
      rw [linearRescaledOptimalGaussian_def]; infer_instance
    have htri := paperTVDist_triangle
      (linearRescaledVLGaussian θ₀ lam₀ n (fp n ω))
      (linearRescaledOptimalGaussian a θ₀ lam₀ n (θ_opt n ω))
      (linearRescaledExactVIGaussian θ₀ lam₀ n (vi n ω))
    rw [paperTVDist_comm (linearRescaledOptimalGaussian a θ₀ lam₀ n (θ_opt n ω))] at htri
    rw [Real.norm_of_nonneg (paperTVDist_nonneg _ _),
      Real.norm_of_nonneg (add_nonneg (paperTVDist_nonneg _ _) (paperTVDist_nonneg _ _))]
    exact htri
  refine ⟨hpaper, (hpaper.const_mul 2).congr' (Eventually.of_forall fun _ ↦ ?_)⟩
  funext ω; dsimp only; rw [paperTVDist_def]; ring

/-- Direct KL-minimizer formulation of `prop_variationconvergence_linear`: any `vi` minimizing
`klDiv ((gaussianReal μ₁ v₁).prod (gaussianReal μ₂ v₂)) (linearPosterior ...)` over all
mean-field Gaussians automatically satisfies `IsLinearGaussianVIFixedPoint`, hence satisfies
`\label{variationconvergence}` (both on `EuclideanSpace ℝ (Fin 2)` and as product measures on
`ℝ × ℝ`). -/
theorem prop_variationconvergence_linear_of_kl_minimizer (ha : a ≠ 0) (hs_θ : 0 < s_θ)
    (hs_lam : 0 < s_lam) (hindep : iIndepFun y P)
    (hlaw : ∀ i, HasLaw (y i) (gaussianReal (a * θ₀) (Real.exp lam₀).toNNReal) P)
    (hfp : ∀ n, 1 ≤ n → ∀ ω,
      IsLinearVLFixedPoint a m_θ s_θ m_lam s_lam n (fun i ↦ y i ω) (fp n ω))
    (hvi_pos : ∀ n, 1 ≤ n → ∀ ω, 0 < (vi n ω).2.1 ∧ 0 < (vi n ω).2.2.2)
    (hvi_kl : ∀ n, 1 ≤ n → ∀ ω (μ₁ : ℝ) (v₁ : ℝ≥0) (μ₂ : ℝ) (v₂ : ℝ≥0),
      klDiv ((gaussianReal (vi n ω).1 (vi n ω).2.1.toNNReal).prod
          (gaussianReal (vi n ω).2.2.1 (vi n ω).2.2.2.toNNReal))
          (linearPosterior a m_θ s_θ m_lam s_lam n (fun i ↦ y i ω)) ≤
        klDiv ((gaussianReal μ₁ v₁).prod (gaussianReal μ₂ v₂))
          (linearPosterior a m_θ s_θ m_lam s_lam n (fun i ↦ y i ω))) :
    IsLittleOP P (fun n ω ↦ paperTVDist
      (linearRescaledVLGaussian θ₀ lam₀ n (fp n ω))
      (linearRescaledExactVIGaussian θ₀ lam₀ n (vi n ω))) ∧
    IsLittleOP P (fun n ω ↦ paperTVDist
      ((gaussianReal (√(n : ℝ) * ((fp n ω).1 - θ₀)) ((n : ℝ) * (fp n ω).2.1).toNNReal).prod
        (gaussianReal (√(n : ℝ) * ((fp n ω).2.2.1 - lam₀))
          ((n : ℝ) * (fp n ω).2.2.2).toNNReal))
      ((gaussianReal (√(n : ℝ) * ((vi n ω).1 - θ₀)) ((n : ℝ) * (vi n ω).2.1).toNNReal).prod
        (gaussianReal (√(n : ℝ) * ((vi n ω).2.2.1 - lam₀))
          ((n : ℝ) * (vi n ω).2.2.2).toNNReal))) := by
  have hvi : ∀ n, 1 ≤ n → ∀ ω,
      IsLinearGaussianVIFixedPoint a m_θ s_θ m_lam s_lam n (fun i ↦ y i ω) (vi n ω) :=
    fun n hn ω ↦ IsLinearGaussianVIFixedPoint.of_isMaxOn (hvi_pos n hn ω).1 (hvi_pos n hn ω).2
      fun x' hx1' hx2' ↦
        (klDiv_prod_gaussianReal_linearPosterior_le_iff hs_θ hs_lam n (fun i ↦ y i ω)
          (hvi_pos n hn ω) ⟨hx1', hx2'⟩).mp
          (hvi_kl n hn ω x'.1 x'.2.1.toNNReal x'.2.2.1 x'.2.2.2.toNNReal)
  have hvc := (prop_variationconvergence_linear ha hs_θ hs_lam hindep hlaw hfp hvi).1
  refine ⟨hvc, hvc.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn; funext ω
  have hfp' := isLinearVLFixedPoint_eta (hfp n hn ω)
  have hv (x : ℝ × ℝ × ℝ × ℝ) :
      √(n : ℝ) • (WithLp.toLp 2 ![x.1, x.2.2.1] - WithLp.toLp 2 ![θ₀, lam₀]) =
        WithLp.toLp 2 ![√(n : ℝ) * (x.1 - θ₀), √(n : ℝ) * (x.2.2.1 - lam₀)] := by
    ext i; fin_cases i <;> simp
  have hm (x : ℝ × ℝ × ℝ × ℝ) :
      (n : ℝ) • Matrix.diagonal ![x.2.1, x.2.2.2] =
        Matrix.diagonal ![(n : ℝ) * x.2.1, (n : ℝ) * x.2.2.2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [linearRescaledVLGaussian_def, linearRescaledExactVIGaussian_def,
    hv (fp n ω), hv (vi n ω), hm (fp n ω), hm (vi n ω),
    paperTVDist_multivariateGaussian_diagonal_finTwo_eq_prod _ _ _ _
      (mul_nonneg (Nat.cast_nonneg n) (hfp'.sigmaTheta_pos hs_θ.ne').le)
      (mul_nonneg (Nat.cast_nonneg n) (hfp'.sigmaLambda_pos hs_lam.ne').le)
      (mul_nonneg (Nat.cast_nonneg n) (hvi_pos n hn ω).1.le)
      (mul_nonneg (Nat.cast_nonneg n) (hvi_pos n hn ω).2.le)]

end TVConvergence

section LANOptimalGaussian

/-- **LAN comparison of rescaled Variational Laplace against any locally regular efficient
estimator `θ_hat`** (via `totalvariationconvergencelemma_repaired`): in a LAN experiment
`HasLAN atTop P_exp (toLp 2 ![θ₀, lam₀]) (fun n ↦ √n) Δ Λ (linearFisherInfo a lam₀)` whose true
law at `(θ₀, λ₀)` is `P`, if `fp` and `θ_hat` are both locally regular asymptotically efficient,
then `paperTVDist (linearRescaledVLGaussian θ₀ lam₀ n (fp n ω))
(linearRescaledOptimalGaussian a θ₀ lam₀ n (θ_hat n ω)) = o_P(1)`. -/
theorem linear_vl_paperTVDist_optimalGaussian_of_hasLAN_isLittleOP
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a m_θ s_θ m_lam s_lam θ₀ lam₀ : ℝ} {y : ℕ → Ω → ℝ} {fp : ℕ → Ω → ℝ × ℝ × ℝ × ℝ}
    (ha : a ≠ 0) (hs_θ : 0 < s_θ) (hs_lam : 0 < s_lam) (hindep : iIndepFun y P)
    (hlaw : ∀ i, HasLaw (y i) (gaussianReal (a * θ₀) (Real.exp lam₀).toNNReal) P)
    (hfp : ∀ n, 1 ≤ n → ∀ ω,
      IsLinearVLFixedPoint a m_θ s_θ m_lam s_lam n (fun i ↦ y i ω) (fp n ω))
    (P_exp : ℕ → EuclideanSpace ℝ (Fin 2) → Measure Ω)
    [∀ n θ, IsProbabilityMeasure (P_exp n θ)]
    (hP_true : ∀ n, P_exp n (WithLp.toLp 2 ![θ₀, lam₀]) = P)
    {Δ : ℕ → Ω → EuclideanSpace ℝ (Fin 2)} {Λ : ℕ → EuclideanSpace ℝ (Fin 2) → Ω → ℝ}
    (hLAN : HasLAN atTop P_exp (WithLp.toLp 2 ![θ₀, lam₀]) (fun n ↦ √(n : ℝ)) Δ Λ
      (linearFisherInfo a lam₀))
    (hReg_fp : IsLocallyRegularEstimator atTop P_exp (WithLp.toLp 2 ![θ₀, lam₀])
      (fun n ↦ √(n : ℝ)) id (fun n ω ↦ WithLp.toLp 2 ![(fp n ω).1, (fp n ω).2.2.1])
      (multivariateGaussian 0 (linearFisherInfo a lam₀)⁻¹))
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hReg_θ : IsLocallyRegularEstimator atTop P_exp (WithLp.toLp 2 ![θ₀, lam₀])
      (fun n ↦ √(n : ℝ)) id θ_hat (multivariateGaussian 0 (linearFisherInfo a lam₀)⁻¹)) :
    IsLittleOP P (fun n ω ↦ paperTVDist
      (linearRescaledVLGaussian θ₀ lam₀ n (fp n ω))
      (linearRescaledOptimalGaussian a θ₀ lam₀ n (θ_hat n ω))) := by
  have hrep := totalvariationconvergencelemma_repaired P_exp (WithLp.toLp 2 ![θ₀, lam₀])
    (fun n ↦ √(n : ℝ)) Δ Λ (linearFisherInfo a lam₀)
    (fun n ω ↦ WithLp.toLp 2 ![(fp n ω).1, (fp n ω).2.2.1]) θ_hat
    (fun n ω ↦ (n : ℝ) • Matrix.diagonal ![(fp n ω).2.1, (fp n ω).2.2.2])
    (linearFisherInfoInv a lam₀) hLAN (posDef_linearFisherInfo ha lam₀) hReg_fp hReg_θ
    (posDef_rescaled_vl_cov hs_θ hs_lam hfp)
    (by simpa using posDef_smul_linearFisherInfoInv ha lam₀ one_pos)
    (fun i j ε hε ↦ by
      simpa only [hP_true, Real.norm_eq_abs] using
        linear_vl_rescaled_cov_entry_tendsto ha hs_θ hs_lam hindep hlaw hfp i j ε hε)
  intro ε hε
  refine (hrep ε hε).congr fun n ↦ ?_
  rw [hP_true]; congr 1; ext ω
  simp only [Set.mem_ofPred_eq, Real.norm_of_nonneg (paperTVDist_nonneg _ _),
    linearRescaledVLGaussian_def, linearRescaledOptimalGaussian_def]

end LANOptimalGaussian

end OptimalGaussianAndTV

end Papers.arxiv_2507_17697
