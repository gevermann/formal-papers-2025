module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeganeh Alimohammadi, Kiana Asgari,
   "Mallows Model with Learned Distance Metrics: Sampling and Maximum Likelihood Estimation",
   arXiv:2507.08108, https://arxiv.org/abs/2507.08108. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Title: Mallows Model with Learned Distance Metrics: Sampling and Maximum Likelihood Estimation
Authors: Yeganeh Alimohammadi, Kiana Asgari
Source: arXiv:2507.08108 (v1), https://arxiv.org/abs/2507.08108
Copyright: Copyright © 2025 Yeganeh Alimohammadi, Kiana Asgari
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
  https://creativecommons.org/licenses/by/4.0/legalcode)
Disclaimer of warranties: Provided as-is without warranties (see CC BY 4.0 Section 5).
Adaptation notice: This Lean 4 module is an AI-generated formalization adapted from the source.
Non-endorsement notice: Neither the authors nor the licensor endorse this adaptation.
-/

public import PaperLib.Statistics.Asymptotic.UniformSLLN
public import TauCeti.Probability.Moments.Covariance
public import «Papers».arxiv_2507_08108.IdentifiabilityScore

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta

/-!
# Fisher Information Positive Definiteness and Global KL Identifiability (`arXiv:2507.08108v1`)

This module formalizes the $2 \times 2$ Fisher information matrix $\mathcal{I}_{\alpha_0, \beta_0}$
of the $L_\alpha$-Mallows model, its strict positive definiteness for all $n \ge 3$, $\alpha_0 > 0$,
$\beta_0 > 0$ (together with $n = 2$ sharpness), and global strict Kullback–Leibler identifiability
of the population log-likelihood $\ell(\alpha, \beta)$ on $(0, \infty)^2$ under standard Lean
axioms:

1. **Score observable and Fisher information matrix**: `mallowsScoreObs`, `mallowsFisherMatrix`,
   covariance decomposition `covariance_perm_eq_sub`, right-shift measure invariance
   `map_mulRight_inv_mallowsMeasure`, and pushforward covariance identity
   `covMatrix_map_mallowsScoreObs`.
2. **Strict positive definiteness and $n = 2$ sharpness**: `posSemidef_mallowsFisherMatrix`,
   `posDef_mallowsFisherMatrix` for all $3 \le n$, $\alpha_0 > 0$, $\beta_0 > 0$, and sharpness at
   $n = 2$ (`mallowsMeasure_two_eq_one`, `not_posDef_mallowsFisherMatrix_two`).
3. **Global Kullback–Leibler and $n = 3$ score identifiability**: `mallowsPopLogLik_lt_of_ne`
   for all $\theta \in (0, \infty)^2 \setminus \{(\alpha_0, \beta_0)\}$ ($3 \le n$, $\alpha_0 > 0$,
   $\beta_0 > 0$), `isKLIdentifiableOn_mallowsPopLogLik` on arbitrary subsets
   $\Theta \subseteq (0, \infty)^2$ containing $\theta_0$, and global uniqueness of zeros of
   `mallowsPopScore 3 α₀ β₀` on $(0, \infty)^2$ (`mallowsPopScore_eq_zero_iff_three`).

## Main declarations

* `Papers.arxiv_2507_08108.mallowsScoreObs`,
  `Papers.arxiv_2507_08108.mallowsFisherMatrix`,
  `Papers.arxiv_2507_08108.covariance_perm_eq_sub`,
  `Papers.arxiv_2507_08108.map_mulRight_inv_mallowsMeasure`,
  `Papers.arxiv_2507_08108.covMatrix_map_mallowsScoreObs`.
* `Papers.arxiv_2507_08108.posSemidef_mallowsFisherMatrix`,
  `Papers.arxiv_2507_08108.posDef_mallowsFisherMatrix`,
  `Papers.arxiv_2507_08108.mallowsMeasure_two_eq_one`,
  `Papers.arxiv_2507_08108.not_posDef_mallowsFisherMatrix_two`.
* `Papers.arxiv_2507_08108.mallowsPopLogLik_lt_of_ne`,
  `Papers.arxiv_2507_08108.isKLIdentifiableOn_mallowsPopLogLik`,
  `Papers.arxiv_2507_08108.mallowsPopScore_eq_zero_iff_three`.

## Source correspondence

Corresponds to `arXiv:2507.08108v1`:

* `text/mle.tex` (lines 156–165): Fisher information matrix $\mathcal{I}_{\alpha_0, \beta_0}$.
* `text/appendix.tex` (`\label{lm: identifiable}`, lines 404–472, 689): population likelihood
  identifiability and strict positive definiteness of $\mathcal{I}_{\alpha_0, \beta_0}$.
-/

@[expose] public section

namespace Papers.arxiv_2507_08108

open scoped BigOperators ENNReal Matrix RealInnerProductSpace Topology
open Filter Finset MeasureTheory ProbabilityTheory Set WithLp

/-! ### 1. Score Observable and Fisher Information Matrix -/

/-- Zero-parameter identity `mallowsParam 0 0 = 0`. -/
@[simp]
theorem mallowsParam_zero_zero : mallowsParam 0 0 = 0 := by
  ext i
  fin_cases i <;> rfl

/-- Covariance decomposition under any probability measure on `Equiv.Perm (Fin n)`. -/
theorem covariance_perm_eq_sub {n : ℕ} (μ : Measure (Equiv.Perm (Fin n)))
    [IsProbabilityMeasure μ] (f g : Equiv.Perm (Fin n) → ℝ) :
    ProbabilityTheory.covariance f g μ =
      (∫ π, f π * g π ∂μ) - (∫ π, f π ∂μ) * (∫ π, g π ∂μ) :=
  ProbabilityTheory.covariance_eq_sub MemLp.of_discrete MemLp.of_discrete

/-- Single-observation negative log-likelihood score vector
$(\beta_0 \dot{d}_{\alpha_0}(\pi, \sigma), d_{\alpha_0}(\pi, \sigma)) \in \mathbb{R}^2$. -/
noncomputable def mallowsScoreObs (n : ℕ) (α₀ β₀ : ℝ) (σ : Equiv.Perm (Fin n))
    (π : Equiv.Perm (Fin n)) : EuclideanSpace ℝ (Fin 2) :=
  mallowsParam (β₀ * mallowsDerivDist α₀ π σ) (mallowsDist α₀ π σ)

/-- Definitional unfolding of `mallowsScoreObs`. -/
theorem mallowsScoreObs_def (n : ℕ) (α₀ β₀ : ℝ) (σ π : Equiv.Perm (Fin n)) :
    mallowsScoreObs n α₀ β₀ σ π =
      mallowsParam (β₀ * mallowsDerivDist α₀ π σ) (mallowsDist α₀ π σ) :=
  rfl

@[simp, grind =]
theorem mallowsScoreObs_zero (n : ℕ) (α₀ β₀ : ℝ) (σ π : Equiv.Perm (Fin n)) :
    mallowsScoreObs n α₀ β₀ σ π 0 = β₀ * mallowsDerivDist α₀ π σ :=
  rfl

@[simp, grind =]
theorem mallowsScoreObs_one (n : ℕ) (α₀ β₀ : ℝ) (σ π : Equiv.Perm (Fin n)) :
    mallowsScoreObs n α₀ β₀ σ π 1 = mallowsDist α₀ π σ :=
  rfl

@[simp]
theorem mallowsScoreObs_ofLp_zero (n : ℕ) (α₀ β₀ : ℝ) (σ π : Equiv.Perm (Fin n)) :
    (mallowsScoreObs n α₀ β₀ σ π).ofLp 0 = β₀ * mallowsDerivDist α₀ π σ :=
  rfl

@[simp]
theorem mallowsScoreObs_ofLp_one (n : ℕ) (α₀ β₀ : ℝ) (σ π : Equiv.Perm (Fin n)) :
    (mallowsScoreObs n α₀ β₀ σ π).ofLp 1 = mallowsDist α₀ π σ :=
  rfl

/-- The $2 \times 2$ Fisher information matrix $\mathcal{I}_{\alpha_0, \beta_0}$ of the
$L_\alpha$-Mallows model. -/
noncomputable def mallowsFisherMatrix (n : ℕ) (α₀ β₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of
    ![![β₀ ^ 2 * ProbabilityTheory.variance (fun π ↦ mallowsDerivDist α₀ π 1)
          (mallowsMeasure n α₀ β₀ 1),
        β₀ * ProbabilityTheory.covariance (fun π ↦ mallowsDerivDist α₀ π 1)
          (fun π ↦ mallowsDist α₀ π 1) (mallowsMeasure n α₀ β₀ 1)],
      ![β₀ * ProbabilityTheory.covariance (fun π ↦ mallowsDerivDist α₀ π 1)
          (fun π ↦ mallowsDist α₀ π 1) (mallowsMeasure n α₀ β₀ 1),
        ProbabilityTheory.variance (fun π ↦ mallowsDist α₀ π 1)
          (mallowsMeasure n α₀ β₀ 1)]]

/-- Definitional unfolding of `mallowsFisherMatrix`. -/
theorem mallowsFisherMatrix_def (n : ℕ) (α₀ β₀ : ℝ) :
    mallowsFisherMatrix n α₀ β₀ =
      Matrix.of
        ![![β₀ ^ 2 * ProbabilityTheory.variance (fun π ↦ mallowsDerivDist α₀ π 1)
              (mallowsMeasure n α₀ β₀ 1),
            β₀ * ProbabilityTheory.covariance (fun π ↦ mallowsDerivDist α₀ π 1)
              (fun π ↦ mallowsDist α₀ π 1) (mallowsMeasure n α₀ β₀ 1)],
          ![β₀ * ProbabilityTheory.covariance (fun π ↦ mallowsDerivDist α₀ π 1)
              (fun π ↦ mallowsDist α₀ π 1) (mallowsMeasure n α₀ β₀ 1),
            ProbabilityTheory.variance (fun π ↦ mallowsDist α₀ π 1)
              (mallowsMeasure n α₀ β₀ 1)]] :=
  rfl

@[simp]
theorem mallowsFisherMatrix_zero_zero (n : ℕ) (α₀ β₀ : ℝ) :
    mallowsFisherMatrix n α₀ β₀ 0 0 =
      β₀ ^ 2 * ProbabilityTheory.variance (fun π ↦ mallowsDerivDist α₀ π 1)
        (mallowsMeasure n α₀ β₀ 1) :=
  rfl

@[simp]
theorem mallowsFisherMatrix_zero_one (n : ℕ) (α₀ β₀ : ℝ) :
    mallowsFisherMatrix n α₀ β₀ 0 1 =
      β₀ * ProbabilityTheory.covariance (fun π ↦ mallowsDerivDist α₀ π 1)
        (fun π ↦ mallowsDist α₀ π 1) (mallowsMeasure n α₀ β₀ 1) :=
  rfl

@[simp]
theorem mallowsFisherMatrix_one_zero (n : ℕ) (α₀ β₀ : ℝ) :
    mallowsFisherMatrix n α₀ β₀ 1 0 =
      β₀ * ProbabilityTheory.covariance (fun π ↦ mallowsDerivDist α₀ π 1)
        (fun π ↦ mallowsDist α₀ π 1) (mallowsMeasure n α₀ β₀ 1) :=
  rfl

@[simp]
theorem mallowsFisherMatrix_one_one (n : ℕ) (α₀ β₀ : ℝ) :
    mallowsFisherMatrix n α₀ β₀ 1 1 =
      ProbabilityTheory.variance (fun π ↦ mallowsDist α₀ π 1)
        (mallowsMeasure n α₀ β₀ 1) :=
  rfl

@[simp]
theorem mallowsFisherMatrix_transpose (n : ℕ) (α₀ β₀ : ℝ) :
    (mallowsFisherMatrix n α₀ β₀)ᵀ = mallowsFisherMatrix n α₀ β₀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Right-shift pushforward invariance of `mallowsMeasure` under `π ↦ π * σ⁻¹`. -/
theorem map_mulRight_inv_mallowsMeasure (n : ℕ) (α β : ℝ) (σ : Equiv.Perm (Fin n)) :
    (mallowsMeasure n α β σ).map (fun π ↦ π * σ⁻¹) = mallowsMeasure n α β 1 := by
  refine Measure.ext_of_singleton fun π ↦ ?_
  rw [Measure.map_apply (Measurable.of_discrete) (MeasurableSet.singleton π)]
  have hpre : (fun τ : Equiv.Perm (Fin n) ↦ τ * σ⁻¹) ⁻¹' {π} = {π * σ} := by
    ext τ
    simp
  rw [hpre, mallowsMeasure_singleton, mallowsMeasure_singleton, mallowsPMF_apply,
    mallowsPMF_apply, mallowsPartition_eq_one n α β σ]
  have hw : mallowsWeight α β (π * σ) σ = mallowsWeight α β π 1 := by
    conv_lhs => rw [← one_mul σ]
    exact mallowsWeight_mul_right α β π 1 σ
  rw [hw]

/-- For every central ranking $\sigma \in S_n$, the covariance matrix of `mallowsScoreObs n α₀ β₀ σ`
under `mallowsMeasure n α₀ β₀ σ` equals `mallowsFisherMatrix n α₀ β₀`. -/
theorem covMatrix_map_mallowsScoreObs (n : ℕ) (α₀ β₀ : ℝ) (σ : Equiv.Perm (Fin n)) :
    TauCeti.covMatrix ((mallowsMeasure n α₀ β₀ σ).map (mallowsScoreObs n α₀ β₀ σ)) =
      mallowsFisherMatrix n α₀ β₀ := by
  have hcomp : mallowsScoreObs n α₀ β₀ σ =
      mallowsScoreObs n α₀ β₀ 1 ∘ fun π : Equiv.Perm (Fin n) ↦ π * σ⁻¹ := by
    ext π i
    fin_cases i <;>
      simp [mallowsScoreObs_def, ← mallowsDerivDist_mul_right α₀ _ 1 σ,
        ← mallowsDist_mul_right α₀ _ 1 σ]
  rw [hcomp, ← Measure.map_map (Measurable.of_discrete) (Measurable.of_discrete),
    map_mulRight_inv_mallowsMeasure]
  have hLp : MemLp (mallowsScoreObs n α₀ β₀ 1) 2 (mallowsMeasure n α₀ β₀ 1) :=
    MemLp.of_discrete
  ext i j
  rw [ProbabilityTheory.covMatrix_map_apply hLp i j]
  fin_cases i <;> fin_cases j
  · simp [ProbabilityTheory.covariance_self (Measurable.of_discrete).aemeasurable,
      ProbabilityTheory.variance_const_mul]
  · simp only [Fin.zero_eta, Fin.mk_one, mallowsScoreObs_ofLp_zero, mallowsScoreObs_ofLp_one,
      mallowsFisherMatrix_zero_one, covariance_perm_eq_sub]
    have hmul : (fun π : Equiv.Perm (Fin n) ↦ β₀ * mallowsDerivDist α₀ π 1 * mallowsDist α₀ π 1) =
        fun π ↦ β₀ * (mallowsDerivDist α₀ π 1 * mallowsDist α₀ π 1) :=
      funext fun _ ↦ mul_assoc _ _ _
    rw [hmul, integral_const_mul, integral_const_mul]
    ring
  · simp only [Fin.zero_eta, Fin.mk_one, mallowsScoreObs_ofLp_zero, mallowsScoreObs_ofLp_one,
      mallowsFisherMatrix_one_zero, covariance_perm_eq_sub]
    have hmul : (fun π : Equiv.Perm (Fin n) ↦ mallowsDist α₀ π 1 * (β₀ * mallowsDerivDist α₀ π 1)) =
        fun π ↦ β₀ * (mallowsDerivDist α₀ π 1 * mallowsDist α₀ π 1) :=
      funext fun _ ↦ by ring
    rw [hmul, integral_const_mul, integral_const_mul]
    ring
  · simp [ProbabilityTheory.covariance_self (Measurable.of_discrete).aemeasurable]

/-! ### 2. Strict Positive Definiteness and $n = 2$ Sharpness -/

/-- Positive semidefiniteness of `mallowsFisherMatrix n α₀ β₀` for all `n, α₀, β₀`. -/
theorem posSemidef_mallowsFisherMatrix (n : ℕ) (α₀ β₀ : ℝ) :
    (mallowsFisherMatrix n α₀ β₀).PosSemidef := by
  rw [← covMatrix_map_mallowsScoreObs n α₀ β₀ 1]
  have hLp : MemLp (mallowsScoreObs n α₀ β₀ 1) 2 (mallowsMeasure n α₀ β₀ 1) :=
    MemLp.of_discrete
  exact ProbabilityTheory.posSemidef_covMatrix_map hLp

private lemma eq_const_of_variance_eq_zero {n : ℕ} {α₀ β₀ : ℝ} {g : Equiv.Perm (Fin n) → ℝ}
    (hvar : ProbabilityTheory.variance g (mallowsMeasure n α₀ β₀ 1) = 0) :
    ∀ π : Equiv.Perm (Fin n), g π = ∫ τ, g τ ∂mallowsMeasure n α₀ β₀ 1 := by
  set m : ℝ := ∫ τ, g τ ∂mallowsMeasure n α₀ β₀ 1
  have hsum : ∑ π : Equiv.Perm (Fin n),
      (mallowsWeight α₀ β₀ π 1 / mallowsPartition n α₀ β₀ 1) * (g π - m) ^ 2 = 0 := by
    rw [← integral_mallowsMeasure n α₀ β₀ 1 (fun π ↦ (g π - m) ^ 2),
      ← ProbabilityTheory.variance_eq_integral (Measurable.of_discrete).aemeasurable]
    exact hvar
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun π _ ↦
    mul_nonneg (div_nonneg (mallowsWeight_nonneg α₀ β₀ π 1) (mallowsPartition_pos n α₀ β₀ 1).le)
      (sq_nonneg _)).mp hsum
  intro π
  have hterm := hall π (Finset.mem_univ π)
  have hw_pos : 0 < mallowsWeight α₀ β₀ π 1 / mallowsPartition n α₀ β₀ 1 :=
    div_pos (mallowsWeight_pos α₀ β₀ π 1) (mallowsPartition_pos n α₀ β₀ 1)
  have hsq : (g π - m) ^ 2 = 0 := (mul_eq_zero.mp hterm).resolve_left hw_pos.ne'
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- **Strict positive definiteness of the Fisher information matrix**: for all $n \ge 3$,
$\alpha_0 > 0$, and $\beta_0 > 0$, `mallowsFisherMatrix n α₀ β₀` is symmetric positive definite. -/
theorem posDef_mallowsFisherMatrix {n : ℕ} (hn : 3 ≤ n) {α₀ β₀ : ℝ} (hα₀ : 0 < α₀)
    (hβ₀ : 0 < β₀) : (mallowsFisherMatrix n α₀ β₀).PosDef := by
  have hpsd := posSemidef_mallowsFisherMatrix n α₀ β₀
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun v hv ↦ ?_
  have hnn : 0 ≤ star v ⬝ᵥ (mallowsFisherMatrix n α₀ β₀).mulVec v :=
    hpsd.dotProduct_mulVec_nonneg v
  refine lt_of_le_of_ne hnn fun hzero ↦ hv ?_
  let μ := mallowsMeasure n α₀ β₀ 1
  let Y : Equiv.Perm (Fin n) → ℝ :=
    fun π ↦ v 0 * (β₀ * mallowsDerivDist α₀ π 1) + v 1 * mallowsDist α₀ π 1
  have hY_var : ProbabilityTheory.variance Y μ =
      star v ⬝ᵥ (mallowsFisherMatrix n α₀ β₀).mulVec v := by
    have h1 : Y = fun π ↦ ⟪mallowsScoreObs n α₀ β₀ 1 π, toLp 2 v⟫ := by
      ext π
      simp [Y, PiLp.inner_apply, Fin.sum_univ_two]
    have hLp : MemLp (mallowsScoreObs n α₀ β₀ 1) 2 μ := MemLp.of_discrete
    have hmap : MemLp id 2 (μ.map (mallowsScoreObs n α₀ β₀ 1)) :=
      (memLp_map_measure_iff aestronglyMeasurable_id
        (Measurable.of_discrete).aemeasurable).mpr hLp
    have hcomm : Y = (fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪toLp 2 v, z⟫) ∘
        mallowsScoreObs n α₀ β₀ 1 := by
      ext π
      rw [h1, Function.comp_apply, real_inner_comm]
    rw [hcomm, ← ProbabilityTheory.variance_map (by fun_prop) (Measurable.of_discrete).aemeasurable,
      ← ProbabilityTheory.covariance_self (by fun_prop),
      ← ProbabilityTheory.covarianceBilin_apply_eq_cov hmap,
      TauCeti.covarianceBilin_eq_covMatrix _ hmap (toLp 2 v) (toLp 2 v),
      covMatrix_map_mallowsScoreObs]
    simp [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]
  have hconst := eq_const_of_variance_eq_zero (hY_var.trans hzero.symm)
  have hm0 : ∫ τ, Y τ ∂μ = 0 := by
    have h1 := hconst 1
    simpa [Y, mallowsDist_self hα₀] using h1.symm
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let i₂ : Fin n := ⟨2, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have h02 : i₀ ≠ i₂ := by simp [i₀, i₂, Fin.ext_iff]
  have hdiff01 : coordAbsDiff i₀ i₁ = 1 := by norm_num [coordAbsDiff_def, i₀, i₁]
  have hdiff02 : coordAbsDiff i₀ i₂ = 2 := by norm_num [coordAbsDiff_def, i₀, i₂]
  have hv1 : v 1 = 0 := by
    have hswap01 := (hconst (Equiv.swap i₀ i₁)).trans hm0
    rw [show Y (Equiv.swap i₀ i₁) =
        v 0 * (β₀ * mallowsDerivDist α₀ (Equiv.swap i₀ i₁) 1) +
          v 1 * mallowsDist α₀ (Equiv.swap i₀ i₁) 1 from rfl,
      mallowsDist_swap_one hα₀ h01, mallowsDerivDist_swap_one α₀ h01, hdiff01,
      Real.one_rpow, Real.log_one] at hswap01
    linarith
  have hv0 : v 0 = 0 := by
    have hswap02 := (hconst (Equiv.swap i₀ i₂)).trans hm0
    rw [show Y (Equiv.swap i₀ i₂) =
        v 0 * (β₀ * mallowsDerivDist α₀ (Equiv.swap i₀ i₂) 1) +
          v 1 * mallowsDist α₀ (Equiv.swap i₀ i₂) 1 from rfl,
      mallowsDist_swap_one hα₀ h02, mallowsDerivDist_swap_one α₀ h02, hdiff02, hv1,
      zero_mul, add_zero] at hswap02
    have hpos : 0 < β₀ * (2 * ((2 : ℝ) ^ α₀ * Real.log 2)) :=
      mul_pos hβ₀ (mul_pos zero_lt_two
        (mul_pos (Real.rpow_pos_of_pos zero_lt_two α₀) (Real.log_pos one_lt_two)))
    exact (mul_eq_zero.mp hswap02).resolve_right hpos.ne'
  ext k
  fin_cases k
  · exact hv0
  · exact hv1

/-- Sharpness at $n = 2$: for every $\alpha > 0$, `mallowsMeasure 2 α β σ` is independent of
$\alpha$ and coincides with `mallowsMeasure 2 1 β σ`. -/
theorem mallowsMeasure_two_eq_one {α : ℝ} (hα : 0 < α) (β : ℝ) (σ : Equiv.Perm (Fin 2)) :
    mallowsMeasure 2 α β σ = mallowsMeasure 2 1 β σ := by
  have hcoord : ∀ a b : Fin 2, mallowsCoordDist α a b = mallowsCoordDist 1 a b := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [mallowsCoordDist_def, coordAbsDiff_def, Real.zero_rpow hα.ne']
  have hdist : ∀ π : Equiv.Perm (Fin 2), mallowsDist α π σ = mallowsDist 1 π σ := fun π ↦
    Finset.sum_congr rfl fun i _ ↦ hcoord (π i) (σ i)
  have hw : ∀ π : Equiv.Perm (Fin 2), mallowsWeight α β π σ = mallowsWeight 1 β π σ := fun π ↦ by
    rw [mallowsWeight_def, mallowsWeight_def, hdist π]
  have hZ : mallowsPartition 2 α β σ = mallowsPartition 2 1 β σ :=
    Finset.sum_congr rfl fun π _ ↦ hw π
  refine Measure.ext_of_singleton fun π ↦ ?_
  simp [mallowsPMF_apply, hw π, hZ]

/-- Sharpness at $n = 2$: `mallowsFisherMatrix 2 α₀ β₀` has zero `(0, 0)` entry and is never
positive definite. -/
theorem not_posDef_mallowsFisherMatrix_two (α₀ β₀ : ℝ) :
    mallowsFisherMatrix 2 α₀ β₀ 0 0 = 0 ∧ ¬ (mallowsFisherMatrix 2 α₀ β₀).PosDef := by
  have hcoord : ∀ a b : Fin 2, mallowsDerivCoordDist α₀ a b = 0 := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [mallowsDerivCoordDist_def, coordAbsDiff_def]
  have hd0 : (fun π : Equiv.Perm (Fin 2) ↦ mallowsDerivDist α₀ π 1) = 0 := by
    ext π
    rw [Pi.zero_apply, mallowsDerivDist_def]
    exact Finset.sum_eq_zero fun i _ ↦ hcoord (π i) ((1 : Equiv.Perm (Fin 2)) i)
  have h00 : mallowsFisherMatrix 2 α₀ β₀ 0 0 = 0 := by
    rw [mallowsFisherMatrix_zero_zero, hd0, ProbabilityTheory.variance_zero, mul_zero]
  refine ⟨h00, fun hpd ↦ ?_⟩
  have hpos := hpd.re_dotProduct_pos (x := ![1, 0]) (by
    intro h
    have := congrFun h 0
    norm_num at this)
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00] at hpos

/-! ### 3. Global Strict Kullback–Leibler Identifiability -/

/-- **Global strict Kullback–Leibler identifiability on $(0, \infty)^2$**: for all $n \ge 3$,
$\alpha_0 > 0$, $\beta_0 > 0$, and every $\theta \in (0, \infty)^2$ with
$\theta \ne (\alpha_0, \beta_0)$,
`mallowsPopLogLik n α₀ β₀ θ < mallowsPopLogLik n α₀ β₀ (mallowsParam α₀ β₀)`. -/
theorem mallowsPopLogLik_lt_of_ne {n : ℕ} (hn : 3 ≤ n) {α₀ β₀ : ℝ} (hα₀ : 0 < α₀)
    (hβ₀ : 0 < β₀) {θ : EuclideanSpace ℝ (Fin 2)} (hθ : θ ∈ mallowsParamSpace)
    (hne : θ ≠ mallowsParam α₀ β₀) :
    mallowsPopLogLik n α₀ β₀ θ < mallowsPopLogLik n α₀ β₀ (mallowsParam α₀ β₀) := by
  let p₀ : Equiv.Perm (Fin n) → ℝ := fun π ↦ (mallowsPMF n α₀ β₀ 1 π).toReal
  let p : Equiv.Perm (Fin n) → ℝ := fun π ↦ (mallowsPMF n (θ 0) (θ 1) 1 π).toReal
  have hp₀_pos : ∀ π, 0 < p₀ π := fun π ↦ by
    dsimp only [p₀]
    rw [mallowsPMF_apply_toReal]
    exact div_pos (mallowsWeight_pos α₀ β₀ π 1) (mallowsPartition_pos n α₀ β₀ 1)
  have hp_pos : ∀ π, 0 < p π := fun π ↦ by
    dsimp only [p]
    rw [mallowsPMF_apply_toReal]
    exact div_pos (mallowsWeight_pos (θ 0) (θ 1) π 1) (mallowsPartition_pos n (θ 0) (θ 1) 1)
  have hsum_p₀ : ∑ π : Equiv.Perm (Fin n), p₀ π = 1 := by
    simp_rw [p₀, mallowsPMF_apply_toReal, ← Finset.sum_div, ← mallowsPartition_def,
      div_self (mallowsPartition_ne_zero n α₀ β₀ 1)]
  have hsum_p : ∑ π : Equiv.Perm (Fin n), p π = 1 := by
    simp_rw [p, mallowsPMF_apply_toReal, ← Finset.sum_div, ← mallowsPartition_def,
      div_self (mallowsPartition_ne_zero n (θ 0) (θ 1) 1)]
  have hexists_ne : ∃ π : Equiv.Perm (Fin n), p₀ π ≠ p π := by
    by_contra! hall
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    let i₂ : Fin n := ⟨2, by omega⟩
    have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
    have h02 : i₀ ≠ i₂ := by simp [i₀, i₂, Fin.ext_iff]
    have hdiff01 : coordAbsDiff i₀ i₁ = 1 := by norm_num [coordAbsDiff_def, i₀, i₁]
    have hdiff02 : coordAbsDiff i₀ i₂ = 2 := by norm_num [coordAbsDiff_def, i₀, i₂]
    have hratio : ∀ π : Equiv.Perm (Fin n),
        mallowsWeight α₀ β₀ π 1 = mallowsWeight (θ 0) (θ 1) π 1 := by
      intro π
      have h1 : p₀ 1 = p 1 := hall 1
      have hπ : p₀ π = p π := hall π
      simp only [p₀, p, mallowsPMF_apply_toReal, mallowsWeight_def, mallowsDist_self hα₀,
        mallowsDist_self hθ.1, mul_zero, Real.exp_zero, one_div] at h1
      have hZ : mallowsPartition n α₀ β₀ 1 = mallowsPartition n (θ 0) (θ 1) 1 := inv_inj.mp h1
      simpa only [p₀, p, mallowsPMF_apply_toReal, hZ,
        div_left_inj₀ (mallowsPartition_ne_zero n (θ 0) (θ 1) 1)] using hπ
    have hβ_eq : θ 1 = β₀ := by
      have hw01 := Real.exp_injective (hratio (Equiv.swap i₀ i₁))
      rw [mallowsDist_swap_one hα₀ h01, mallowsDist_swap_one hθ.1 h01, hdiff01,
        Real.one_rpow, Real.one_rpow] at hw01
      linarith
    have hα_eq : θ 0 = α₀ := by
      have hw02 := Real.exp_injective (hratio (Equiv.swap i₀ i₂))
      rw [mallowsDist_swap_one hα₀ h02, mallowsDist_swap_one hθ.1 h02, hdiff02, hβ_eq] at hw02
      have hpow : (2 : ℝ) ^ (θ 0) = (2 : ℝ) ^ α₀ := by
        have hmul : -β₀ * (2 * (2 : ℝ) ^ α₀) = -β₀ * (2 * (2 : ℝ) ^ (θ 0)) := hw02
        have h2 := mul_left_cancel₀ (neg_ne_zero.mpr hβ₀.ne') hmul
        linarith
      exact (Real.rpow_right_inj zero_lt_two (by norm_num : (2 : ℝ) ≠ 1)).mp hpow
    exact hne (by rw [← mallowsParam_eta θ, hα_eq, hβ_eq])
  obtain ⟨π₀, hπ₀_ne⟩ := hexists_ne
  have hdiff : mallowsPopLogLik n α₀ β₀ θ - mallowsPopLogLik n α₀ β₀ (mallowsParam α₀ β₀) =
      ∑ π : Equiv.Perm (Fin n),
        p₀ π * ((Real.log (p π) - p π / p₀ π) - (Real.log (p₀ π) - 1)) := by
    rw [mallowsPopLogLik_eq_integral_log_pmf n α₀ β₀ 1 θ,
      mallowsPopLogLik_eq_integral_log_pmf n α₀ β₀ 1 (mallowsParam α₀ β₀),
      integral_mallowsMeasure, integral_mallowsMeasure]
    simp only [mallowsParam_zero, mallowsParam_one, ← mallowsPMF_apply_toReal]
    have h1 : ∑ π : Equiv.Perm (Fin n), p₀ π * (p π / p₀ π) = 1 := by
      rw [← hsum_p]
      exact Finset.sum_congr rfl fun π _ ↦ mul_div_cancel₀ (p π) (hp₀_pos π).ne'
    have h2 : ∑ π : Equiv.Perm (Fin n), p₀ π * 1 = 1 := by simpa using hsum_p₀
    have hrew : ∀ π : Equiv.Perm (Fin n),
        p₀ π * ((Real.log (p π) - p π / p₀ π) - (Real.log (p₀ π) - 1)) =
          (p₀ π * Real.log (p π) - p₀ π * Real.log (p₀ π)) -
            (p₀ π * (p π / p₀ π) - p₀ π * 1) := fun _ ↦ by ring
    simp_rw [hrew, Finset.sum_sub_distrib, h1, h2, sub_self, sub_zero]
    rfl
  have hpos_neg : 0 < ∑ π : Equiv.Perm (Fin n),
      -(p₀ π * ((Real.log (p π) - p π / p₀ π) - (Real.log (p₀ π) - 1))) := by
    refine Finset.sum_pos' (fun π _ ↦ neg_nonneg.mpr ?_)
      ⟨π₀, Finset.mem_univ π₀, neg_pos.mpr ?_⟩
    · exact mul_nonpos_of_nonneg_of_nonpos (hp₀_pos π).le
        (sub_nonpos.mpr (Real.log_sub_div_le_log_sub_one (hp₀_pos π) (hp_pos π)))
    · exact mul_neg_of_pos_of_neg (hp₀_pos π₀)
        (sub_neg.mpr (Real.log_sub_div_lt_log_sub_one (hp₀_pos π₀) (hp_pos π₀) hπ₀_ne))
  rw [Finset.sum_neg_distrib] at hpos_neg
  linarith

/-- `mallowsPopLogLik n α₀ β₀` satisfies `ProbabilityTheory.IsKLIdentifiableOn` on every parameter
set $\Theta \subseteq (0, \infty)^2$ containing $\theta_0 = (\alpha_0, \beta_0)$ ($n \ge 3$). -/
theorem isKLIdentifiableOn_mallowsPopLogLik {n : ℕ} (hn : 3 ≤ n) {α₀ β₀ : ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin 2))} (hΘ : Θ ⊆ mallowsParamSpace)
    (hθ₀ : mallowsParam α₀ β₀ ∈ Θ) :
    ProbabilityTheory.IsKLIdentifiableOn Θ (mallowsPopLogLik n α₀ β₀) (mallowsParam α₀ β₀) := by
  have hpos := hΘ hθ₀
  exact ⟨hθ₀, fun θ hθ_mem hne ↦ mallowsPopLogLik_lt_of_ne hn hpos.1 hpos.2 (hΘ hθ_mem) hne⟩

private noncomputable def mallowsStepCountThree (d : ℝ) (π : Equiv.Perm (Fin 3)) : ℝ :=
  ∑ i : Fin 3, if coordAbsDiff (π i) i = d then 1 else 0

private lemma coordAbsDiff_three_cases (x y : Fin 3) :
    coordAbsDiff x y = 0 ∨ coordAbsDiff x y = 1 ∨ coordAbsDiff x y = 2 := by
  fin_cases x <;> fin_cases y <;> norm_num [coordAbsDiff_def]

private lemma eq_of_coordAbsDiff_three_zero {x y : Fin 3} (h : coordAbsDiff x y = 0) :
    x = y := by
  fin_cases x <;> fin_cases y <;> first | rfl | norm_num [coordAbsDiff_def] at h

private lemma mallowsDist_three_eq {α : ℝ} (hα : 0 < α) (π : Equiv.Perm (Fin 3)) :
    mallowsDist α π 1 =
      mallowsStepCountThree 1 π + (2 : ℝ) ^ α * mallowsStepCountThree 2 π := by
  rw [mallowsDist_def, mallowsStepCountThree, mallowsStepCountThree, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases coordAbsDiff_three_cases (π i) i with h0 | h1 | h2
  · simp [mallowsCoordDist_def, h0, Real.zero_rpow hα.ne']
  · simp [mallowsCoordDist_def, h1]
  · simp [mallowsCoordDist_def, h2]

private lemma mallowsDerivDist_three_eq (α : ℝ) (π : Equiv.Perm (Fin 3)) :
    mallowsDerivDist α π 1 =
      ((2 : ℝ) ^ α * Real.log 2) * mallowsStepCountThree 2 π := by
  rw [mallowsDerivDist_def, mallowsStepCountThree, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases coordAbsDiff_three_cases (π i) i with h0 | h1 | h2
  · have hpi : π i = i := eq_of_coordAbsDiff_three_zero h0
    simp [hpi]
  · simp [mallowsDerivCoordDist_def, h1]
  · simp [mallowsDerivCoordDist_def, h2, mul_comm]

/-- **Global score zero-uniqueness for $n = 3$**: for all $\alpha_0 > 0$, $\beta_0 > 0$, and
$\theta \in (0, \infty)^2$, `mallowsPopScore 3 α₀ β₀ θ = 0` if and only if
$\theta = (\alpha_0, \beta_0)$. -/
theorem mallowsPopScore_eq_zero_iff_three {α₀ β₀ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : θ ∈ mallowsParamSpace) :
    mallowsPopScore 3 α₀ β₀ θ = 0 ↔ θ = mallowsParam α₀ β₀ := by
  refine ⟨fun hzero ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hne
  let α : ℝ := θ 0
  let β : ℝ := θ 1
  have hα : 0 < α := hθ.1
  have hβ : 0 < β := hθ.2
  have h1 : mallowsPopScore 3 α₀ β₀ θ 1 = 0 := by
    simpa only [PiLp.zero_apply] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hzero
  have h0 : mallowsPopScore 3 α₀ β₀ θ 0 = 0 := by
    simpa only [PiLp.zero_apply] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hzero
  rw [mallowsPopScore_one] at h1
  rw [mallowsPopScore_zero] at h0
  have hint_c2 : ∫ π, mallowsStepCountThree 2 π ∂mallowsMeasure 3 α β 1 =
      ∫ π, mallowsStepCountThree 2 π ∂mallowsMeasure 3 α₀ β₀ 1 := by
    have hconst_pos : 0 < (2 : ℝ) ^ α * Real.log 2 :=
      mul_pos (Real.rpow_pos_of_pos zero_lt_two α) (Real.log_pos one_lt_two)
    have hrew : ∀ μ : Measure (Equiv.Perm (Fin 3)),
        ∫ π, mallowsDerivDist α π 1 ∂μ =
          ((2 : ℝ) ^ α * Real.log 2) * ∫ π, mallowsStepCountThree 2 π ∂μ := fun μ ↦ by
      simp_rw [mallowsDerivDist_three_eq α, integral_const_mul]
    rw [hrew, hrew, ← mul_sub] at h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hconst_pos.ne')
  have hint_c1 : ∫ π, mallowsStepCountThree 1 π ∂mallowsMeasure 3 α β 1 =
      ∫ π, mallowsStepCountThree 1 π ∂mallowsMeasure 3 α₀ β₀ 1 := by
    have hrew : ∀ (μ : Measure (Equiv.Perm (Fin 3))) [IsFiniteMeasure μ],
        ∫ π, mallowsDist α π 1 ∂μ =
          (∫ π, mallowsStepCountThree 1 π ∂μ) +
            (2 : ℝ) ^ α * ∫ π, mallowsStepCountThree 2 π ∂μ := fun μ _ ↦ by
      simp_rw [mallowsDist_three_eq hα]
      rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul]
    rw [hrew, hrew, hint_c2] at h0
    linarith
  have hint_d_alpha : ∫ π, mallowsDist α π 1 ∂mallowsMeasure 3 α β 1 =
      ∫ π, mallowsDist α π 1 ∂mallowsMeasure 3 α₀ β₀ 1 := sub_eq_zero.mp h0
  have hint_d_alpha0 : ∫ π, mallowsDist α₀ π 1 ∂mallowsMeasure 3 α β 1 =
      ∫ π, mallowsDist α₀ π 1 ∂mallowsMeasure 3 α₀ β₀ 1 := by
    have hrew : ∀ (μ : Measure (Equiv.Perm (Fin 3))) [IsFiniteMeasure μ],
        ∫ π, mallowsDist α₀ π 1 ∂μ =
          (∫ π, mallowsStepCountThree 1 π ∂μ) +
            (2 : ℝ) ^ α₀ * ∫ π, mallowsStepCountThree 2 π ∂μ := fun μ _ ↦ by
      simp_rw [mallowsDist_three_eq hα₀]
      rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul]
    rw [hrew, hrew, hint_c1, hint_c2]
  have hll_1 : mallowsPopLogLik 3 α₀ β₀ θ = mallowsPopLogLik 3 α β (mallowsParam α β) := by
    simp only [mallowsPopLogLik_def, mallowsParam_zero, mallowsParam_one]
    change -β * (∫ π, mallowsDist α π 1 ∂mallowsMeasure 3 α₀ β₀ 1) -
        Real.log (mallowsPartition 3 α β 1) =
      -β * (∫ π, mallowsDist α π 1 ∂mallowsMeasure 3 α β 1) -
        Real.log (mallowsPartition 3 α β 1)
    rw [hint_d_alpha]
  have hll_2 : mallowsPopLogLik 3 α β (mallowsParam α₀ β₀) =
      mallowsPopLogLik 3 α₀ β₀ (mallowsParam α₀ β₀) := by
    simp only [mallowsPopLogLik_def, mallowsParam_zero, mallowsParam_one]
    rw [hint_d_alpha0]
  have hlt1 := mallowsPopLogLik_lt_of_ne (le_refl 3) hα₀ hβ₀ hθ hne
  have hlt2 := mallowsPopLogLik_lt_of_ne (le_refl 3) hα hβ
    (show mallowsParam α₀ β₀ ∈ mallowsParamSpace from ⟨hα₀, hβ₀⟩)
    (by
      intro heq
      apply hne
      rw [← mallowsParam_eta θ]
      exact heq.symm)
  linarith

end Papers.arxiv_2507_08108

end
