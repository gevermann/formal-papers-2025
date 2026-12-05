module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakhrom G. Oripov, Andrew Dienstfrey, Adam
   N. McCaughan, Sonia M. Buckley, "Scaling of hardware-compatible perturbative training
   algorithms", arXiv:2501.15403 (v1), https://arxiv.org/abs/2501.15403v1, DOI:
   https://doi.org/10.1063/5.0258271. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Probability.Independence.Integration

/-!
# Moments and Covariance of Multiplexed Gradient Descent Estimators

This module formalizes the stochastic perturbation model and first- and second-order moment
theory of multiplexed gradient descent (MGD) from Section 2.2 and Appendix A.1--A.2 of Oripov,
Dienstfrey, McCaughan, and Buckley, *Scaling of hardware-compatible perturbative training
algorithms* (`arXiv:2501.15403v1`).

Given $K$ perturbation coordinates over $\tau_\theta$ discrete time steps represented by mutually
independent, mean-zero random variables $\theta_i(t)$ with time-invariant variances
$\mathrm{E}[\theta_i(t)^2] = \sigma_i^2$ and fourth moments
$\mathrm{E}[\theta_i(t)^4] = \alpha_i^4$, and a linearized cost variation
$\Delta C(t) = \sum_{i=1}^K g_i \theta_i(t)$, the MGD gradient estimator is
$$G_m = \frac{1}{\tau_\theta \sigma_m^2} \sum_{t=1}^{\tau_\theta} \Delta C(t)\,\theta_m(t).$$
We prove that $\mathrm{E}[\mathbf{G}] = \mathbf{g}$ (unbiasedness), derive the exact diagonal
and off-diagonal second moments and covariance matrix $\mathrm{Cov}(\mathbf{G})$, prove that
$\mathrm{Cov}(\mathbf{G}) \to 0$ as $\tau_\theta \to \infty$, and establish the squared-norm
expectation formula including its equal-scale (Bernoulli) specialization.

## Main declarations

* `Papers.arxiv_2501_15403.perturbationVec`: perturbation vector $\Theta(t) \in \mathbb{R}^K$.
* `Papers.arxiv_2501_15403.IsSymmetricMoments`: vanishing of all odd moments
  $\mathrm{E}[\theta_i(t)^{2k+1}] = 0$.
* `Papers.arxiv_2501_15403.perturbationCovMatrix_eq_diagonal` and
  `Papers.arxiv_2501_15403.covMatrix_map_perturbationVec`: diagonal covariance matrix
  $\boldsymbol{\Lambda} = \mathrm{diag}(\sigma_1^2, \ldots, \sigma_K^2)$ of $\Theta(t)$.
* `Papers.arxiv_2501_15403.linearCostChange`: linearized cost change $\Delta C(t)$.
* `Papers.arxiv_2501_15403.mgdEstimatorComponent` and
  `Papers.arxiv_2501_15403.mgdEstimator`: coordinate and vector MGD gradient estimators, with
  `mgdEstimator_eq_inv_diagonal_mulVec` expressing
  $\mathbf{G} = \tau_\theta^{-1} \boldsymbol{\Lambda}^{-1} \sum_t \Delta C(t)\Theta(t)$.
* `Papers.arxiv_2501_15403.integral_mgdEstimatorComponent` and
  `Papers.arxiv_2501_15403.integral_mgdEstimator`: unbiasedness
  $\mathrm{E}[\mathbf{G}] = \mathbf{g}$.
* `Papers.arxiv_2501_15403.integral_mgdEstimatorComponent_mul_of_ne`,
  `Papers.arxiv_2501_15403.integral_mgdEstimatorComponent_sq`,
  `Papers.arxiv_2501_15403.mgdCovMatrixFormula`,
  `Papers.arxiv_2501_15403.covariance_mgdEstimatorComponent`, and
  `Papers.arxiv_2501_15403.covMatrix_map_mgdEstimator`: exact second moments and covariance
  matrix of $\mathbf{G}$.
* `Papers.arxiv_2501_15403.tendsto_mgdCovMatrixFormula_atTop` and
  `Papers.arxiv_2501_15403.tendsto_covariance_mgdEstimatorComponent_atTop`: asymptotic vanishing
  $\mathrm{Cov}(\mathbf{G})_{m,n} \to 0$ as $\tau_\theta \to \infty$.
* `Papers.arxiv_2501_15403.integral_norm_sq_mgdEstimator` and
  `Papers.arxiv_2501_15403.integral_norm_sq_mgdEstimator_equal_scale`: expected squared norm
  $\mathrm{E}[\|\mathbf{G}\|^2]$ and its equal-scale specialization.

## Source correspondence

* Section 2.2, `def:dTheta`: `perturbationVec`
* Section 2.2, `eqn:thetaCov`: `integral_perturbation_mul_same_time`,
  `covariance_perturbation_same_time`, `perturbationCovMatrix_eq_diagonal`,
  `covMatrix_map_perturbationVec`
* Section 2.2, `eqn:linearCost`: `linearCostChange`
* Section 2.2, `def:G`: `mgdEstimatorComponent`, `mgdEstimator`,
  `mgdEstimator_eq_inv_diagonal_mulVec`
* Section 2.2 (asymptotic limit) and Appendix A.2: `tendsto_mgdCovMatrixFormula_atTop`,
  `tendsto_covariance_mgdEstimatorComponent_atTop`
* Appendix A.1: `IsSymmetricMoments`, `integral_eq_zero_of_isSymmetricMoments`
* Appendix A.2, `thm:MGD` (`eqn:meanG`, `def:covG`, `eqn:covGmn`, `eqn:covGmm`, `eqn:covG`):
  `integral_mgdEstimatorComponent`, `integral_mgdEstimator`,
  `covariance_mgdEstimatorComponent_eq_integral_mul_sub`,
  `integral_mgdEstimatorComponent_mul_of_ne`, `integral_mgdEstimatorComponent_sq`,
  `mgdCovMatrixFormula`, `covariance_mgdEstimatorComponent`, `covMatrix_map_mgdEstimator`
* Appendix A.2, `thm:normG` (`eqn:Gnorm`, `eqn:GnormBias`): `integral_norm_sq_mgdEstimator`,
  `integral_norm_sq_mgdEstimator_equal_scale`

## Formalization Notes

None. The non-degeneracy assumptions $\tau_\theta \neq 0$ and $\sigma_i \neq 0$ implicit in the
matrix inverse $\boldsymbol{\Lambda}^{-1}$ and denominators $\tau_\theta \sigma_m^2$ in
`arXiv:2501.15403v1` are stated explicitly in the theorem hypotheses.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

open scoped ENNReal Matrix

namespace Papers.arxiv_2501_15403

section PrivateHelpers

private lemma holderTriple_four_four_two : ENNReal.HolderTriple 4 4 2 where
  inv_add_inv_eq_inv := by
    refine ENNReal.eq_inv_of_mul_eq_one_left ?_
    have h42 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
    rw [add_mul, h42, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one,
      ← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

private lemma memLp_two_mul_of_memLp_four {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 4 μ) (hg : MemLp g 4 μ) :
    MemLp (fun ω ↦ f ω * g ω) 2 μ := by
  have htriple := holderTriple_four_four_two
  exact hf.fun_mul hg

private lemma integrable_mul_four_of_memLp_four {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f₁ f₂ f₃ f₄ : Ω → ℝ} (h₁ : MemLp f₁ 4 μ) (h₂ : MemLp f₂ 4 μ)
    (h₃ : MemLp f₃ 4 μ) (h₄ : MemLp f₄ 4 μ) :
    Integrable (fun ω ↦ f₁ ω * f₂ ω * f₃ ω * f₄ ω) μ := by
  have h12 : MemLp (fun ω ↦ f₁ ω * f₂ ω) 2 μ := memLp_two_mul_of_memLp_four h₁ h₂
  have h34 : MemLp (fun ω ↦ f₃ ω * f₄ ω) 2 μ := memLp_two_mul_of_memLp_four h₃ h₄
  have hprod : (fun ω ↦ f₁ ω * f₂ ω * f₃ ω * f₄ ω) =
      (fun ω ↦ f₁ ω * f₂ ω) * (fun ω ↦ f₃ ω * f₄ ω) := by
    ext ω
    simp only [Pi.mul_apply]
    ring
  rw [hprod]
  exact h12.integrable_mul h34

private lemma integral_mul_eq_zero_of_ne {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ι → Ω → ℝ} (hX : iIndepFun X μ)
    (hmeas : ∀ p, AEStronglyMeasurable (X p) μ) (hmean : ∀ p, ∫ ω, X p ω ∂μ = 0)
    {p q : ι} (hpq : p ≠ q) :
    ∫ ω, X p ω * X q ω ∂μ = 0 := by
  rw [(hX.indepFun hpq).integral_fun_mul_eq_mul_integral (hmeas p) (hmeas q), hmean p, zero_mul]

private lemma integral_mul_pair_eq_mul {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    {μ : Measure Ω} {X : ι → Ω → ℝ} (hX : iIndepFun X μ)
    (hmeas : ∀ p, AEMeasurable (X p) μ) {p q r s : ι}
    (hdisj : Disjoint ({p, q} : Finset ι) {r, s}) :
    ∫ ω, (X p ω * X q ω) * (X r ω * X s ω) ∂μ =
      (∫ ω, X p ω * X q ω ∂μ) * (∫ ω, X r ω * X s ω ∂μ) := by
  have hind : IndepFun (fun ω ↦ X p ω * X q ω) (fun ω ↦ X r ω * X s ω) μ := by
    have h1 : (fun ω ↦ X p ω * X q ω) =
        (fun v : ({p, q} : Finset ι) → ℝ ↦
          v ⟨p, Finset.mem_insert_self p _⟩ *
          v ⟨q, Finset.mem_insert_of_mem (Finset.mem_singleton_self q)⟩) ∘
          (fun ω (i : ({p, q} : Finset ι)) ↦ X i ω) := rfl
    have h2 : (fun ω ↦ X r ω * X s ω) =
        (fun v : ({r, s} : Finset ι) → ℝ ↦
          v ⟨r, Finset.mem_insert_self r _⟩ *
          v ⟨s, Finset.mem_insert_of_mem (Finset.mem_singleton_self s)⟩) ∘
          (fun ω (i : ({r, s} : Finset ι)) ↦ X i ω) := rfl
    rw [h1, h2]
    exact (hX.indepFun_finset₀ {p, q} {r, s} hdisj hmeas).comp
      (by fun_prop) (by fun_prop)
  exact hind.integral_fun_mul_eq_mul_integral
    ((hmeas p).mul (hmeas q)).aestronglyMeasurable
    ((hmeas r).mul (hmeas s)).aestronglyMeasurable

private lemma integral_mul_three_eq_zero {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ι → Ω → ℝ} (hX : iIndepFun X μ)
    (hmeas : ∀ p, AEMeasurable (X p) μ) (hmean : ∀ p, ∫ ω, X p ω ∂μ = 0)
    {p q r s : ι} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) :
    ∫ ω, X p ω * (X q ω * X r ω * X s ω) ∂μ = 0 := by
  classical
  have hind : IndepFun (X p) (fun ω ↦ X q ω * X r ω * X s ω) μ := by
    have hdisj : Disjoint ({p} : Finset ι) {q, r, s} := by
      simp [hpq, hpr, hps]
    have h1 : X p =
        (fun v : ({p} : Finset ι) → ℝ ↦ v ⟨p, Finset.mem_singleton_self p⟩) ∘
          (fun ω (i : ({p} : Finset ι)) ↦ X i ω) := rfl
    have h2 : (fun ω ↦ X q ω * X r ω * X s ω) =
        (fun v : ({q, r, s} : Finset ι) → ℝ ↦
          v ⟨q, Finset.mem_insert_self q _⟩ *
          v ⟨r, Finset.mem_insert_of_mem (Finset.mem_insert_self r _)⟩ *
          v ⟨s, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_singleton_self s))⟩) ∘
          (fun ω (i : ({q, r, s} : Finset ι)) ↦ X i ω) := rfl
    rw [h1, h2]
    exact (hX.indepFun_finset₀ {p} {q, r, s} hdisj hmeas).comp
      (measurable_pi_apply _) (by fun_prop)
  rw [hind.integral_fun_mul_eq_mul_integral (hmeas p).aestronglyMeasurable
    (((hmeas q).mul (hmeas r)).mul (hmeas s)).aestronglyMeasurable, hmean p, zero_mul]

private lemma integral_four_mul {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    {μ : Measure Ω} {X : ι → Ω → ℝ} {v f : ι → ℝ} (hX : iIndepFun X μ)
    (hmeas : ∀ p, AEMeasurable (X p) μ) (hmean : ∀ p, ∫ ω, X p ω ∂μ = 0)
    (hvar : ∀ p, ∫ ω, (X p ω) ^ 2 ∂μ = v p)
    (hfourth : ∀ p, ∫ ω, (X p ω) ^ 4 ∂μ = f p)
    (p₁ p₂ p₃ p₄ : ι) :
    ∫ ω, X p₁ ω * X p₂ ω * X p₃ ω * X p₄ ω ∂μ =
      if p₁ = p₂ then
        (if p₃ = p₄ then (if p₁ = p₃ then f p₁ else v p₁ * v p₃) else 0)
      else if p₁ = p₃ then
        (if p₂ = p₄ then v p₁ * v p₂ else 0)
      else if p₁ = p₄ then
        (if p₂ = p₃ then v p₁ * v p₂ else 0)
      else 0 := by
  have hsq_eq : ∀ p, ∫ ω, X p ω * X p ω ∂μ = v p := fun p ↦ by
    simpa only [sq] using hvar p
  have hfour_eq : ∀ p, ∫ ω, X p ω * X p ω * X p ω * X p ω ∂μ = f p := fun p ↦ by
    have hpow : (fun ω ↦ X p ω * X p ω * X p ω * X p ω) = fun ω ↦ (X p ω) ^ 4 := by
      ext ω; ring
    rw [hpow, hfourth p]
  by_cases h12 : p₁ = p₂
  · subst h12
    by_cases h34 : p₃ = p₄
    · subst h34
      by_cases h13 : p₁ = p₃
      · subst h13
        simp [hfour_eq]
      · have hdisj : Disjoint ({p₁, p₁} : Finset ι) {p₃, p₃} := by simp [h13]
        have hpair := integral_mul_pair_eq_mul hX hmeas hdisj
        have hassoc : (fun ω ↦ X p₁ ω * X p₁ ω * X p₃ ω * X p₃ ω) =
            fun ω ↦ (X p₁ ω * X p₁ ω) * (X p₃ ω * X p₃ ω) := by ext ω; ring
        rw [hassoc, hpair, hsq_eq, hsq_eq]
        simp [h13]
    · by_cases h13 : p₁ = p₃
      · subst h13
        have hperm : (fun ω ↦ X p₁ ω * X p₁ ω * X p₁ ω * X p₄ ω) =
            fun ω ↦ X p₄ ω * (X p₁ ω * X p₁ ω * X p₁ ω) := by ext ω; ring
        have h0 := integral_mul_three_eq_zero hX hmeas hmean
          (Ne.symm h34) (Ne.symm h34) (Ne.symm h34)
        rw [hperm, h0]
        simp [h34]
      · have hperm : (fun ω ↦ X p₁ ω * X p₁ ω * X p₃ ω * X p₄ ω) =
            fun ω ↦ X p₃ ω * (X p₁ ω * X p₁ ω * X p₄ ω) := by ext ω; ring
        have h0 := integral_mul_three_eq_zero hX hmeas hmean (Ne.symm h13) (Ne.symm h13) h34
        rw [hperm, h0]
        simp [h34]
  · by_cases h13 : p₁ = p₃
    · subst h13
      by_cases h24 : p₂ = p₄
      · subst h24
        have hdisj : Disjoint ({p₁, p₁} : Finset ι) {p₂, p₂} := by simp [h12]
        have hpair := integral_mul_pair_eq_mul hX hmeas hdisj
        have hassoc : (fun ω ↦ X p₁ ω * X p₂ ω * X p₁ ω * X p₂ ω) =
            fun ω ↦ (X p₁ ω * X p₁ ω) * (X p₂ ω * X p₂ ω) := by ext ω; ring
        rw [hassoc, hpair, hsq_eq, hsq_eq]
        simp [h12]
      · by_cases h14 : p₁ = p₄
        · subst h14
          have hperm : (fun ω ↦ X p₁ ω * X p₂ ω * X p₁ ω * X p₁ ω) =
              fun ω ↦ X p₂ ω * (X p₁ ω * X p₁ ω * X p₁ ω) := by ext ω; ring
          have h0 := integral_mul_three_eq_zero hX hmeas hmean
            (Ne.symm h12) (Ne.symm h12) (Ne.symm h12)
          rw [hperm, h0]
          simp [h12, h24]
        · have hperm : (fun ω ↦ X p₁ ω * X p₂ ω * X p₁ ω * X p₄ ω) =
              fun ω ↦ X p₄ ω * (X p₁ ω * X p₂ ω * X p₁ ω) := by ext ω; ring
          have h0 := integral_mul_three_eq_zero hX hmeas hmean
            (Ne.symm h14) (Ne.symm h24) (Ne.symm h14)
          rw [hperm, h0]
          simp [h12, h24]
    · by_cases h14 : p₁ = p₄
      · subst h14
        by_cases h23 : p₂ = p₃
        · subst h23
          have hdisj : Disjoint ({p₁, p₁} : Finset ι) {p₂, p₂} := by simp [h12]
          have hpair := integral_mul_pair_eq_mul hX hmeas hdisj
          have hassoc : (fun ω ↦ X p₁ ω * X p₂ ω * X p₂ ω * X p₁ ω) =
              fun ω ↦ (X p₁ ω * X p₁ ω) * (X p₂ ω * X p₂ ω) := by ext ω; ring
          rw [hassoc, hpair, hsq_eq, hsq_eq]
          simp [h12]
        · have hperm : (fun ω ↦ X p₁ ω * X p₂ ω * X p₃ ω * X p₁ ω) =
              fun ω ↦ X p₂ ω * (X p₁ ω * X p₃ ω * X p₁ ω) := by ext ω; ring
          have h0 := integral_mul_three_eq_zero hX hmeas hmean
            (Ne.symm h12) h23 (Ne.symm h12)
          rw [hperm, h0]
          simp [h12, h13, h23]
      · have h0 := integral_mul_three_eq_zero hX hmeas hmean h12 h13 h14
        have hassoc : (fun ω ↦ X p₁ ω * X p₂ ω * X p₃ ω * X p₄ ω) =
            fun ω ↦ X p₁ ω * (X p₂ ω * X p₃ ω * X p₄ ω) := by ext ω; ring
        rw [hassoc, h0]
        simp [h12, h13, h14]

private lemma sum_ite_pair_eq {K : ℕ} (a b : Fin K) (c : ℝ) :
    (∑ i : Fin K, ∑ j : Fin K, if i = a ∧ j = b then c else 0) = c := by
  have h : ∀ i j : Fin K,
      (if i = a ∧ j = b then c else 0) = if i = a then (if j = b then c else 0) else 0 := by
    intro i j
    split_ifs <;> simp_all
  simp [h]

private lemma sum_ite_ne_and_eq {K : ℕ} (m : Fin K) (f : Fin K → ℝ) :
    (∑ i : Fin K, ∑ j : Fin K, if i ≠ m ∧ i = j then f i else 0) =
      ∑ ν ∈ Finset.univ.erase m, f ν := by
  have h : ∀ i j : Fin K,
      (if i ≠ m ∧ i = j then f i else 0) =
        if j = i then (if i = m then 0 else f i) else 0 := by
    intro i j
    split_ifs <;> simp_all
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ m)]
  have h2 : ∀ i : Fin K, (if i = m then (0 : ℝ) else f i) = f i - if i = m then f i else 0 :=
    fun i ↦ by split_ifs <;> ring
  simp [h2]

private lemma sum_ite_diag_time {τ : ℕ} (c : ℝ) :
    (∑ t : Fin τ, ∑ t' : Fin τ, if t = t' then c else 0) = (τ : ℝ) * c := by
  simp

end PrivateHelpers

section PerturbationModel

/-- The perturbation vector $\Theta(t) = (\theta_1(t), \ldots, \theta_K(t)) \in \mathbb{R}^K$
at discrete time step `t` and sample `ω`. -/
def perturbationVec {Ω : Type*} {K τ : ℕ} (θ : Fin K → Fin τ → Ω → ℝ)
    (t : Fin τ) (ω : Ω) : EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 (fun m ↦ θ m t ω)

@[simp]
theorem perturbationVec_apply {Ω : Type*} {K τ : ℕ} (θ : Fin K → Fin τ → Ω → ℝ)
    (t : Fin τ) (ω : Ω) (m : Fin K) :
    perturbationVec θ t ω m = θ m t ω :=
  rfl

/-- A perturbation family `θ` has symmetric moments under `μ` if every odd moment
$\mathrm{E}[\theta_i(t)^{2k+1}]$ vanishes for all $k \ge 0$, coordinate `i`, and time `t`. -/
def IsSymmetricMoments {Ω : Type*} [MeasurableSpace Ω] {K τ : ℕ} (μ : Measure Ω)
    (θ : Fin K → Fin τ → Ω → ℝ) : Prop :=
  ∀ (k : ℕ) (i : Fin K) (t : Fin τ), ∫ ω, (θ i t ω) ^ (2 * k + 1) ∂μ = 0

/-- Under symmetric moments, every perturbation coordinate has expectation zero. -/
theorem integral_eq_zero_of_isSymmetricMoments {Ω : Type*} [MeasurableSpace Ω] {K τ : ℕ}
    {μ : Measure Ω} {θ : Fin K → Fin τ → Ω → ℝ} (hsym : IsSymmetricMoments μ θ)
    (i : Fin K) (t : Fin τ) :
    ∫ ω, θ i t ω ∂μ = 0 := by
  simpa using hsym 0 i t

/-- Same-time pairwise product expectation
$\mathrm{E}[\theta_m(t)\theta_n(t)] = \delta_{m,n}\sigma_m^2$ under $L^2$ integrability, mutual
independence, zero mean, and time-invariant variance. -/
theorem integral_perturbation_mul_same_time_of_memLp_two {Ω : Type*} [MeasurableSpace Ω]
    {K τ : ℕ} {μ : Measure Ω} {θ : Fin K → Fin τ → Ω → ℝ} {σ : Fin K → ℝ}
    (hindep : iIndepFun (fun p : Fin K × Fin τ ↦ θ p.1 p.2) μ)
    (hmem : ∀ i t, MemLp (θ i t) 2 μ)
    (hmean : ∀ i t, ∫ ω, θ i t ω ∂μ = 0)
    (hvar : ∀ i t, ∫ ω, (θ i t ω) ^ 2 ∂μ = (σ i) ^ 2)
    (m n : Fin K) (t : Fin τ) :
    ∫ ω, θ m t ω * θ n t ω ∂μ = if m = n then (σ m) ^ 2 else 0 := by
  rcases eq_or_ne m n with rfl | hmn
  · simp only [↓reduceIte, ← sq, hvar]
  · have hpq : (m, t) ≠ (n, t) := by simp [hmn]
    simp only [hmn, ↓reduceIte]
    exact integral_mul_eq_zero_of_ne hindep (fun p ↦ (hmem p.1 p.2).aestronglyMeasurable)
      (fun p ↦ hmean p.1 p.2) hpq

/-- Same-time pairwise product expectation
$\mathrm{E}[\theta_m(t)\theta_n(t)] = \delta_{m,n}\sigma_m^2$ under $L^4$ integrability, mutual
independence, zero mean, and time-invariant variance. -/
theorem integral_perturbation_mul_same_time {Ω : Type*} [MeasurableSpace Ω]
    {K τ : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {θ : Fin K → Fin τ → Ω → ℝ} {σ : Fin K → ℝ}
    (hindep : iIndepFun (fun p : Fin K × Fin τ ↦ θ p.1 p.2) μ)
    (hmem : ∀ i t, MemLp (θ i t) 4 μ)
    (hmean : ∀ i t, ∫ ω, θ i t ω ∂μ = 0)
    (hvar : ∀ i t, ∫ ω, (θ i t ω) ^ 2 ∂μ = (σ i) ^ 2)
    (m n : Fin K) (t : Fin τ) :
    ∫ ω, θ m t ω * θ n t ω ∂μ = if m = n then (σ m) ^ 2 else 0 :=
  integral_perturbation_mul_same_time_of_memLp_two hindep
    (fun i t ↦ (hmem i t).mono_exponent (by norm_num)) hmean hvar m n t

/-- Same-time entrywise covariance $\mathrm{Cov}(\theta_m(t), \theta_n(t)) = \delta_{m,n}\sigma_m^2$
under $L^2$ integrability. -/
theorem covariance_perturbation_same_time_of_memLp_two {Ω : Type*} [MeasurableSpace Ω]
    {K τ : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {θ : Fin K → Fin τ → Ω → ℝ} {σ : Fin K → ℝ}
    (hindep : iIndepFun (fun p : Fin K × Fin τ ↦ θ p.1 p.2) μ)
    (hmem : ∀ i t, MemLp (θ i t) 2 μ)
    (hmean : ∀ i t, ∫ ω, θ i t ω ∂μ = 0)
    (hvar : ∀ i t, ∫ ω, (θ i t ω) ^ 2 ∂μ = (σ i) ^ 2)
    (m n : Fin K) (t : Fin τ) :
    cov[θ m t, θ n t; μ] = if m = n then (σ m) ^ 2 else 0 := by
  rw [covariance_eq_sub (hmem m t) (hmem n t)]
  change (∫ ω, θ m t ω * θ n t ω ∂μ) - (∫ ω, θ m t ω ∂μ) * (∫ ω, θ n t ω ∂μ) = _
  rw [integral_perturbation_mul_same_time_of_memLp_two hindep hmem hmean hvar m n t,
    hmean m t, hmean n t, mul_zero, sub_zero]

/-- Same-time entrywise covariance
$\mathrm{Cov}(\theta_m(t), \theta_n(t)) = \delta_{m,n}\sigma_m^2$. -/
theorem covariance_perturbation_same_time {Ω : Type*} [MeasurableSpace Ω]
    {K τ : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {θ : Fin K → Fin τ → Ω → ℝ} {σ : Fin K → ℝ}
    (hindep : iIndepFun (fun p : Fin K × Fin τ ↦ θ p.1 p.2) μ)
    (hmem : ∀ i t, MemLp (θ i t) 4 μ)
    (hmean : ∀ i t, ∫ ω, θ i t ω ∂μ = 0)
    (hvar : ∀ i t, ∫ ω, (θ i t ω) ^ 2 ∂μ = (σ i) ^ 2)
    (m n : Fin K) (t : Fin τ) :
    cov[θ m t, θ n t; μ] = if m = n then (σ m) ^ 2 else 0 :=
  covariance_perturbation_same_time_of_memLp_two hindep
    (fun i t ↦ (hmem i t).mono_exponent (by norm_num)) hmean hvar m n t

/-- The perturbation covariance matrix at any time step `t` is diagonal with entries
$\sigma_m^2$. -/
theorem perturbationCovMatrix_eq_diagonal {Ω : Type*} [MeasurableSpace Ω]
    {K τ : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {θ : Fin K → Fin τ → Ω → ℝ} {σ : Fin K → ℝ}
    (hindep : iIndepFun (fun p : Fin K × Fin τ ↦ θ p.1 p.2) μ)
    (hmem : ∀ i t, MemLp (θ i t) 4 μ)
    (hmean : ∀ i t, ∫ ω, θ i t ω ∂μ = 0)
    (hvar : ∀ i t, ∫ ω, (θ i t ω) ^ 2 ∂μ = (σ i) ^ 2)
    (t : Fin τ) :
    Matrix.of (fun m n ↦ cov[θ m t, θ n t; μ]) = Matrix.diagonal (fun m ↦ (σ m) ^ 2) := by
  ext m n
  simp only [Matrix.of_apply, Matrix.diagonal_apply]
  exact covariance_perturbation_same_time hindep hmem hmean hvar m n t

/-- The pushforward covariance matrix `TauCeti.covMatrix (μ.map (perturbationVec θ t))` equals
$\mathrm{diag}(\sigma_1^2, \ldots, \sigma_K^2)$. -/
theorem covMatrix_map_perturbationVec {Ω : Type*} [MeasurableSpace Ω]
    {K τ : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {θ : Fin K → Fin τ → Ω → ℝ} {σ : Fin K → ℝ}
    (hindep : iIndepFun (fun p : Fin K × Fin τ ↦ θ p.1 p.2) μ)
    (hmem : ∀ i t, MemLp (θ i t) 4 μ)
    (hmean : ∀ i t, ∫ ω, θ i t ω ∂μ = 0)
    (hvar : ∀ i t, ∫ ω, (θ i t ω) ^ 2 ∂μ = (σ i) ^ 2)
    (t : Fin τ) :
    TauCeti.covMatrix (μ.map (perturbationVec θ t)) = Matrix.diagonal (fun m ↦ (σ m) ^ 2) := by
  have hvec : AEMeasurable (perturbationVec θ t) μ :=
    (memLp_piLp_iff.2 fun m ↦ hmem m t).aestronglyMeasurable.aemeasurable
  ext m n
  rw [TauCeti.covMatrix_apply,
    covariance_map_fun (PiLp.continuous_apply 2 _ m).aestronglyMeasurable
      (PiLp.continuous_apply 2 _ n).aestronglyMeasurable hvec]
  simp only [perturbationVec_apply, Matrix.diagonal_apply]
  exact covariance_perturbation_same_time hindep hmem hmean hvar m n t

end PerturbationModel

section MGDEstimator

/-- The linearized cost change $\Delta C(t) = \sum_{i=1}^K g_i \theta_i(t)$ at time step `t`
and sample `ω`, where `g i` denotes $\partial C / \partial \theta_i$. -/
def linearCostChange {Ω : Type*} {K τ : ℕ} (g : Fin K → ℝ)
    (θ : Fin K → Fin τ → Ω → ℝ) (t : Fin τ) (ω : Ω) : ℝ :=
  ∑ i : Fin K, g i * θ i t ω

/-- The `m`-th coordinate of the multiplexed gradient descent (MGD) estimator,
$G_m = \frac{1}{\tau_\theta \sigma_m^2} \sum_{t=1}^{\tau_\theta} \Delta C(t)\,\theta_m(t)$. -/
def mgdEstimatorComponent {Ω : Type*} {K τ : ℕ} (g σ : Fin K → ℝ)
    (θ : Fin K → Fin τ → Ω → ℝ) (m : Fin K) (ω : Ω) : ℝ :=
  (∑ t : Fin τ, linearCostChange g θ t ω * θ m t ω) / ((τ : ℝ) * (σ m) ^ 2)

/-- The multiplexed gradient descent (MGD) random gradient estimator
$\mathbf{G} \in \mathbb{R}^K$. -/
def mgdEstimator {Ω : Type*} {K τ : ℕ} (g σ : Fin K → ℝ)
    (θ : Fin K → Fin τ → Ω → ℝ) (ω : Ω) : EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 (fun m ↦ mgdEstimatorComponent g σ θ m ω)

@[simp]
theorem mgdEstimator_apply {Ω : Type*} {K τ : ℕ} (g σ : Fin K → ℝ)
    (θ : Fin K → Fin τ → Ω → ℝ) (ω : Ω) (m : Fin K) :
    mgdEstimator g σ θ ω m = mgdEstimatorComponent g σ θ m ω :=
  rfl

/-- Matrix-vector identity for the MGD estimator:
$\mathbf{G} = \tau_\theta^{-1} \boldsymbol{\Lambda}^{-1} \sum_{t=1}^{\tau_\theta}
\Delta C(t)\Theta(t)$, where
$\boldsymbol{\Lambda} = \mathrm{diag}(\sigma_1^2, \ldots, \sigma_K^2)$. -/
theorem mgdEstimator_eq_inv_diagonal_mulVec {Ω : Type*} {K τ : ℕ} (g σ : Fin K → ℝ)
    (hσ : ∀ i, σ i ≠ 0) (θ : Fin K → Fin τ → Ω → ℝ) (ω : Ω) :
    mgdEstimator g σ θ ω =
      (τ : ℝ)⁻¹ • WithLp.toLp 2
        ((Matrix.diagonal (fun m ↦ (σ m) ^ 2))⁻¹ *ᵥ
          ⇑(∑ t : Fin τ, linearCostChange g θ t ω • perturbationVec θ t ω)) := by
  let u : (Fin K → ℝ)ˣ :=
    ⟨fun i ↦ (σ i) ^ 2, fun i ↦ ((σ i) ^ 2)⁻¹,
      funext fun i ↦ mul_inv_cancel₀ (pow_ne_zero 2 (hσ i)),
      funext fun i ↦ inv_mul_cancel₀ (pow_ne_zero 2 (hσ i))⟩
  have hu : (fun i ↦ (σ i) ^ 2) = (u : Fin K → ℝ) := rfl
  ext m
  change mgdEstimatorComponent g σ θ m ω =
    (τ : ℝ)⁻¹ * (((Matrix.diagonal (fun m ↦ (σ m) ^ 2))⁻¹ *ᵥ
      ⇑(∑ t : Fin τ, linearCostChange g θ t ω • perturbationVec θ t ω)) m)
  rw [mgdEstimatorComponent, hu, Matrix.inv_diagonal, Ring.inverse_unit u, Matrix.mulVec_diagonal]
  have hsum : (⇑(∑ t : Fin τ, linearCostChange g θ t ω • perturbationVec θ t ω)) m =
      ∑ t : Fin τ, linearCostChange g θ t ω * θ m t ω := by
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, perturbationVec_apply]
  rw [hsum]
  change (∑ t : Fin τ, linearCostChange g θ t ω * θ m t ω) / ((τ : ℝ) * (σ m) ^ 2) =
    (τ : ℝ)⁻¹ * (((σ m) ^ 2)⁻¹ * ∑ t : Fin τ, linearCostChange g θ t ω * θ m t ω)
  ring

/-- Each coordinate $G_m$ belongs to $L^2(\mu)$ whenever every perturbation coordinate $\theta_i(t)$
belongs to $L^4(\mu)$. -/
theorem memLp_two_mgdEstimatorComponent {Ω : Type*} [MeasurableSpace Ω] {K τ : ℕ}
    {μ : Measure Ω} (g σ : Fin K → ℝ) {θ : Fin K → Fin τ → Ω → ℝ}
    (hmem : ∀ i t, MemLp (θ i t) 4 μ) (m : Fin K) :
    MemLp (mgdEstimatorComponent g σ θ m) 2 μ := by
  have hcost : ∀ t, MemLp (linearCostChange g θ t) 4 μ := fun t ↦ by
    have heq : linearCostChange g θ t = ∑ i : Fin K, fun ω ↦ g i * θ i t ω := by
      ext ω
      simp [linearCostChange]
    rw [heq]
    exact memLp_finsetSum' Finset.univ fun i _ ↦ (hmem i t).const_mul (g i)
  have hterm : ∀ t, MemLp (fun ω ↦ linearCostChange g θ t ω * θ m t ω) 2 μ := fun t ↦
    memLp_two_mul_of_memLp_four (hcost t) (hmem m t)
  have hsum : MemLp (fun ω ↦ ∑ t : Fin τ, linearCostChange g θ t ω * θ m t ω) 2 μ := by
    have heq : (fun ω ↦ ∑ t : Fin τ, linearCostChange g θ t ω * θ m t ω) =
        ∑ t : Fin τ, fun ω ↦ linearCostChange g θ t ω * θ m t ω := by
      ext ω
      simp
    rw [heq]
    exact memLp_finsetSum' Finset.univ fun t _ ↦ hterm t
  have hdiv : mgdEstimatorComponent g σ θ m =
      fun ω ↦ ((τ : ℝ) * (σ m) ^ 2)⁻¹ * ∑ t : Fin τ, linearCostChange g θ t ω * θ m t ω := by
    ext ω
    simp only [mgdEstimatorComponent, div_eq_inv_mul]
  rw [hdiv]
  exact hsum.const_mul _

/-- Each coordinate $G_m$ is integrable whenever every perturbation coordinate $\theta_i(t)$
belongs to $L^2(\mu)$. -/
theorem integrable_mgdEstimatorComponent_of_memLp_two {Ω : Type*} [MeasurableSpace Ω]
    {K τ : ℕ} {μ : Measure Ω} (g σ : Fin K → ℝ) {θ : Fin K → Fin τ → Ω → ℝ}
    (hmem : ∀ i t, MemLp (θ i t) 2 μ) (m : Fin K) :
    Integrable (mgdEstimatorComponent g σ θ m) μ := by
  have hcost : ∀ t, MemLp (linearCostChange g θ t) 2 μ := fun t ↦ by
    have heq : linearCostChange g θ t = ∑ i : Fin K, fun ω ↦ g i * θ i t ω := by
      ext ω
      simp [linearCostChange]
    rw [heq]
    exact memLp_finsetSum' Finset.univ fun i _ ↦ (hmem i t).const_mul (g i)
  have hterm : ∀ t, Integrable (fun ω ↦ linearCostChange g θ t ω * θ m t ω) μ := fun t ↦
    (hcost t).integrable_mul (hmem m t)
  have hsum : Integrable (fun ω ↦ ∑ t : Fin τ, linearCostChange g θ t ω * θ m t ω) μ :=
    integrable_finsetSum Finset.univ fun t _ ↦ hterm t
  have hdiv : mgdEstimatorComponent g σ θ m =
      fun ω ↦ ((τ : ℝ) * (σ m) ^ 2)⁻¹ * ∑ t : Fin τ, linearCostChange g θ t ω * θ m t ω := by
    ext ω
    simp only [mgdEstimatorComponent, div_eq_inv_mul]
  rw [hdiv]
  exact hsum.const_mul _

/-- Each coordinate $G_m$ is integrable under $L^4$ perturbation moments. -/
theorem integrable_mgdEstimatorComponent {Ω : Type*} [MeasurableSpace Ω] {K τ : ℕ}
    {μ : Measure Ω} [IsFiniteMeasure μ] (g σ : Fin K → ℝ) {θ : Fin K → Fin τ → Ω → ℝ}
    (hmem : ∀ i t, MemLp (θ i t) 4 μ) (m : Fin K) :
    Integrable (mgdEstimatorComponent g σ θ m) μ :=
  (memLp_two_mgdEstimatorComponent g σ hmem m).integrable one_le_two

/-- The vector estimator $\mathbf{G}$ is Bochner integrable under $L^2$ perturbation moments. -/
theorem integrable_mgdEstimator_of_memLp_two {Ω : Type*} [MeasurableSpace Ω] {K τ : ℕ}
    {μ : Measure Ω} (g σ : Fin K → ℝ) {θ : Fin K → Fin τ → Ω → ℝ}
    (hmem : ∀ i t, MemLp (θ i t) 2 μ) :
    Integrable (mgdEstimator g σ θ) μ :=
  integrable_piLp_iff.2 fun m ↦ integrable_mgdEstimatorComponent_of_memLp_two g σ hmem m

/-- The vector estimator $\mathbf{G}$ is Bochner integrable under $L^4$ perturbation moments. -/
theorem integrable_mgdEstimator {Ω : Type*} [MeasurableSpace Ω] {K τ : ℕ}
    {μ : Measure Ω} [IsFiniteMeasure μ] (g σ : Fin K → ℝ) {θ : Fin K → Fin τ → Ω → ℝ}
    (hmem : ∀ i t, MemLp (θ i t) 4 μ) :
    Integrable (mgdEstimator g σ θ) μ :=
  integrable_piLp_iff.2 fun m ↦ integrable_mgdEstimatorComponent g σ hmem m

end MGDEstimator

section FirstMoment

/-- Coordinatewise unbiasedness of the MGD estimator under $L^2$ perturbation moments:
$\mathrm{E}[G_m] = g_m$ whenever $\tau_\theta \neq 0$ and $\sigma_m \neq 0$. -/
theorem integral_mgdEstimatorComponent_of_memLp_two {Ω : Type*} [MeasurableSpace Ω]
    {K τ : ℕ} {μ : Measure Ω} (g σ : Fin K → ℝ) {θ : Fin K → Fin τ → Ω → ℝ}
    (hτ : τ ≠ 0) (hσ : ∀ i, σ i ≠ 0)
    (hindep : iIndepFun (fun p : Fin K × Fin τ ↦ θ p.1 p.2) μ)
    (hmem : ∀ i t, MemLp (θ i t) 2 μ)
    (hmean : ∀ i t, ∫ ω, θ i t ω ∂μ = 0)
    (hvar : ∀ i t, ∫ ω, (θ i t ω) ^ 2 ∂μ = (σ i) ^ 2)
    (m : Fin K) :
    ∫ ω, mgdEstimatorComponent g σ θ m ω ∂μ = g m := by
  have hint_prod : ∀ t i, Integrable (fun ω ↦ g i * (θ i t ω * θ m t ω)) μ := fun t i ↦
    ((hmem i t).integrable_mul (hmem m t)).const_mul (g i)
  have hint_t : ∀ t, Integrable (fun ω ↦ linearCostChange g θ t ω * θ m t ω) μ := fun t ↦ by
    have hfun : (fun ω ↦ linearCostChange g θ t ω * θ m t ω) =
        fun ω ↦ ∑ i : Fin K, g i * (θ i t ω * θ m t ω) := by
      ext ω
      simp only [linearCostChange, Finset.sum_mul, mul_assoc]
    rw [hfun]
    exact integrable_finsetSum Finset.univ fun i _ ↦ hint_prod t i
  have hsum_int : ∫ ω, (∑ t : Fin τ, linearCostChange g θ t ω * θ m t ω) ∂μ =
      ∑ t : Fin τ, ∑ i : Fin K, g i * ∫ ω, θ i t ω * θ m t ω ∂μ := by
    rw [integral_finsetSum Finset.univ fun t _ ↦ hint_t t]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hfun : (fun ω ↦ linearCostChange g θ t ω * θ m t ω) =
        fun ω ↦ ∑ i : Fin K, g i * (θ i t ω * θ m t ω) := by
      ext ω
      simp only [linearCostChange, Finset.sum_mul, mul_assoc]
    rw [hfun, integral_finsetSum Finset.univ fun i _ ↦ hint_prod t i]
    refine Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
  simp_rw [mgdEstimatorComponent, div_eq_inv_mul, integral_const_mul, hsum_int]
  have hinner : ∀ t : Fin τ,
      (∑ i : Fin K, g i * ∫ ω, θ i t ω * θ m t ω ∂μ) = g m * (σ m) ^ 2 := by
    intro t
    have hterm : ∀ i : Fin K,
        g i * ∫ ω, θ i t ω * θ m t ω ∂μ = if i = m then g m * (σ m) ^ 2 else 0 := by
      intro i
      rw [integral_perturbation_mul_same_time_of_memLp_two hindep hmem hmean hvar i m t]
      split_ifs with him
      · subst him; rfl
      · ring
    simp [hterm]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hτ_ne : (τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hτ
  have hσ_ne : σ m ≠ 0 := hσ m
  field_simp

/-- Coordinatewise unbiasedness of the MGD estimator: $\mathrm{E}[G_m] = g_m$ whenever
$\tau_\theta \neq 0$ and $\sigma_m \neq 0$. -/
theorem integral_mgdEstimatorComponent {Ω : Type*} [MeasurableSpace Ω] {K τ : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (g σ : Fin K → ℝ)
    {θ : Fin K → Fin τ → Ω → ℝ} (hτ : τ ≠ 0) (hσ : ∀ i, σ i ≠ 0)
    (hindep : iIndepFun (fun p : Fin K × Fin τ ↦ θ p.1 p.2) μ)
    (hmem : ∀ i t, MemLp (θ i t) 4 μ)
    (hmean : ∀ i t, ∫ ω, θ i t ω ∂μ = 0)
    (hvar : ∀ i t, ∫ ω, (θ i t ω) ^ 2 ∂μ = (σ i) ^ 2)
    (m : Fin K) :
    ∫ ω, mgdEstimatorComponent g σ θ m ω ∂μ = g m :=
  integral_mgdEstimatorComponent_of_memLp_two g σ hτ hσ hindep
    (fun i t ↦ (hmem i t).mono_exponent (by norm_num)) hmean hvar m

/-- Unbiasedness of the vector MGD estimator under $L^2$ perturbation moments:
$\mathrm{E}[\mathbf{G}] = \mathbf{g}$. -/
theorem integral_mgdEstimator_of_memLp_two {Ω : Type*} [MeasurableSpace Ω] {K τ : ℕ}
    {μ : Measure Ω} (g σ : Fin K → ℝ) {θ : Fin K → Fin τ → Ω → ℝ}
    (hτ : τ ≠ 0) (hσ : ∀ i, σ i ≠ 0)
    (hindep : iIndepFun (fun p : Fin K × Fin τ ↦ θ p.1 p.2) μ)
    (hmem : ∀ i t, MemLp (θ i t) 2 μ)
    (hmean : ∀ i t, ∫ ω, θ i t ω ∂μ = 0)
    (hvar : ∀ i t, ∫ ω, (θ i t ω) ^ 2 ∂μ = (σ i) ^ 2) :
    ∫ ω, mgdEstimator g σ θ ω ∂μ = WithLp.toLp 2 g := by
  ext m
  change (∫ ω, mgdEstimator g σ θ ω ∂μ) m = g m
  rw [eval_integral_piLp (fun i ↦ integrable_mgdEstimatorComponent_of_memLp_two g σ hmem i) m]
  exact integral_mgdEstimatorComponent_of_memLp_two g σ hτ hσ hindep hmem hmean hvar m

/-- Unbiasedness of the vector MGD estimator: $\mathrm{E}[\mathbf{G}] = \mathbf{g}$. -/
theorem integral_mgdEstimator {Ω : Type*} [MeasurableSpace Ω] {K τ : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (g σ : Fin K → ℝ)
    {θ : Fin K → Fin τ → Ω → ℝ} (hτ : τ ≠ 0) (hσ : ∀ i, σ i ≠ 0)
    (hindep : iIndepFun (fun p : Fin K × Fin τ ↦ θ p.1 p.2) μ)
    (hmem : ∀ i t, MemLp (θ i t) 4 μ)
    (hmean : ∀ i t, ∫ ω, θ i t ω ∂μ = 0)
    (hvar : ∀ i t, ∫ ω, (θ i t ω) ^ 2 ∂μ = (σ i) ^ 2) :
    ∫ ω, mgdEstimator g σ θ ω ∂μ = WithLp.toLp 2 g :=
  integral_mgdEstimator_of_memLp_two g σ hτ hσ hindep
    (fun i t ↦ (hmem i t).mono_exponent (by norm_num)) hmean hvar

end FirstMoment

section SecondMomentAndCovariance

private lemma integral_mgdEstimatorComponent_mul_expand {Ω : Type*} [MeasurableSpace Ω]
    {K τ : ℕ} {μ : Measure Ω} (g σ : Fin K → ℝ) {θ : Fin K → Fin τ → Ω → ℝ}
    (hmem : ∀ i t, MemLp (θ i t) 4 μ) (m n : Fin K) :
    ∫ ω, mgdEstimatorComponent g σ θ m ω * mgdEstimatorComponent g σ θ n ω ∂μ =
      (∑ t : Fin τ, ∑ t' : Fin τ, ∑ i : Fin K, ∑ j : Fin K,
        (g i * g j) * ∫ ω, θ i t ω * θ m t ω * θ j t' ω * θ n t' ω ∂μ) /
        ((τ : ℝ) ^ 2 * (σ m) ^ 2 * (σ n) ^ 2) := by
  have hint : ∀ t t' i j,
      Integrable (fun ω ↦ (g i * g j) * (θ i t ω * θ m t ω * θ j t' ω * θ n t' ω)) μ :=
    fun t t' i j ↦ (integrable_mul_four_of_memLp_four (hmem i t) (hmem m t)
      (hmem j t') (hmem n t')).const_mul (g i * g j)
  have hprod : (fun ω ↦ mgdEstimatorComponent g σ θ m ω * mgdEstimatorComponent g σ θ n ω) =
      fun ω ↦ ((τ : ℝ) ^ 2 * (σ m) ^ 2 * (σ n) ^ 2)⁻¹ *
        ∑ t : Fin τ, ∑ t' : Fin τ, ∑ i : Fin K, ∑ j : Fin K,
          (g i * g j) * (θ i t ω * θ m t ω * θ j t' ω * θ n t' ω) := by
    ext ω
    simp only [mgdEstimatorComponent]
    rw [div_mul_div_comm, div_eq_inv_mul]
    have hden : ((τ : ℝ) * (σ m) ^ 2 * ((τ : ℝ) * (σ n) ^ 2))⁻¹ =
        ((τ : ℝ) ^ 2 * (σ m) ^ 2 * (σ n) ^ 2)⁻¹ := by
      congr 1; ring
    rw [hden]
    congr 1
    simp only [linearCostChange]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun t' _ ↦ ?_
    simp_rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hint3 : ∀ t t' i, Integrable (fun ω ↦
      ∑ j : Fin K, (g i * g j) * (θ i t ω * θ m t ω * θ j t' ω * θ n t' ω)) μ :=
    fun t t' i ↦ integrable_finsetSum Finset.univ fun j _ ↦ hint t t' i j
  have hint2 : ∀ t t', Integrable (fun ω ↦
      ∑ i : Fin K, ∑ j : Fin K, (g i * g j) * (θ i t ω * θ m t ω * θ j t' ω * θ n t' ω)) μ :=
    fun t t' ↦ integrable_finsetSum Finset.univ fun i _ ↦ hint3 t t' i
  have hint1 : ∀ t, Integrable (fun ω ↦
      ∑ t' : Fin τ, ∑ i : Fin K, ∑ j : Fin K,
        (g i * g j) * (θ i t ω * θ m t ω * θ j t' ω * θ n t' ω)) μ :=
    fun t ↦ integrable_finsetSum Finset.univ fun t' _ ↦ hint2 t t'
  rw [hprod, integral_const_mul, div_eq_inv_mul]
  congr 1
  rw [integral_finsetSum Finset.univ fun t _ ↦ hint1 t]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun t' _ ↦ hint2 t t']
  refine Finset.sum_congr rfl fun t' _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint3 t t' i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint t t' i j]
  refine Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _

/-- Off-diagonal second moment of the MGD estimator: for $m \neq n$,
$\mathrm{E}[G_m G_n] = g_m g_n + \frac{g_m g_n}{\tau_\theta}$. -/
theorem integral_mgdEstimatorComponent_mul_of_ne {Ω : Type*} [MeasurableSpace Ω]
    {K τ : ℕ} {μ : Measure Ω} (g σ : Fin K → ℝ) {θ : Fin K → Fin τ → Ω → ℝ}
    (hτ : τ ≠ 0) (hσ : ∀ i, σ i ≠ 0)
    (hindep : iIndepFun (fun p : Fin K × Fin τ ↦ θ p.1 p.2) μ)
    (hmem : ∀ i t, MemLp (θ i t) 4 μ)
    (hmean : ∀ i t, ∫ ω, θ i t ω ∂μ = 0)
    (hvar : ∀ i t, ∫ ω, (θ i t ω) ^ 2 ∂μ = (σ i) ^ 2)
    {m n : Fin K} (hmn : m ≠ n) :
    ∫ ω, mgdEstimatorComponent g σ θ m ω * mgdEstimatorComponent g σ θ n ω ∂μ =
      g m * g n + (g m * g n) / (τ : ℝ) := by
  have hfourth_dummy : ∀ p : Fin K × Fin τ,
      ∫ ω, (θ p.1 p.2 ω) ^ 4 ∂μ = ∫ ω, (θ p.1 p.2 ω) ^ 4 ∂μ := fun _ ↦ rfl
  rw [integral_mgdEstimatorComponent_mul_expand g σ hmem m n]
  have hmeas : ∀ p : Fin K × Fin τ, AEMeasurable (θ p.1 p.2) μ :=
    fun p ↦ (hmem p.1 p.2).aestronglyMeasurable.aemeasurable
  set cOff : ℝ := g m * g n * (σ m) ^ 2 * (σ n) ^ 2
  have hinner : ∀ t t' : Fin τ,
      (∑ i : Fin K, ∑ j : Fin K,
        (g i * g j) * ∫ ω, θ i t ω * θ m t ω * θ j t' ω * θ n t' ω ∂μ) =
        cOff + if t = t' then cOff else 0 := by
    intro t t'
    have hterm : ∀ i j : Fin K,
        (g i * g j) * ∫ ω, θ i t ω * θ m t ω * θ j t' ω * θ n t' ω ∂μ =
          (if i = m ∧ j = n then cOff else 0) +
            (if t = t' ∧ i = n ∧ j = m then cOff else 0) := by
      intro i j
      rw [integral_four_mul hindep hmeas (fun p ↦ hmean p.1 p.2)
        (fun p ↦ hvar p.1 p.2) hfourth_dummy (i, t) (m, t) (j, t') (n, t')]
      rcases eq_or_ne t t' with rfl | htt'
      · split_ifs <;> simp_all [cOff] <;> ring
      · split_ifs <;> simp_all [cOff]; ring
    simp_rw [hterm, Finset.sum_add_distrib]
    have hs1 : (∑ i : Fin K, ∑ j : Fin K, if i = m ∧ j = n then cOff else 0) = cOff :=
      sum_ite_pair_eq m n cOff
    have hs2 : (∑ i : Fin K, ∑ j : Fin K, if t = t' ∧ i = n ∧ j = m then cOff else 0) =
        if t = t' then cOff else 0 := by
      rcases eq_or_ne t t' with rfl | htt'
      · simp only [↓reduceIte, true_and]
        exact sum_ite_pair_eq n m cOff
      · simp only [htt', false_and, ↓reduceIte, Finset.sum_const_zero]
    rw [hs1, hs2]
  simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, sum_ite_diag_time]
  have hτ_ne : (τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hτ
  have hσm_ne : σ m ≠ 0 := hσ m
  have hσn_ne : σ n ≠ 0 := hσ n
  simp only [cOff]
  field_simp

/-- Diagonal second moment of the MGD estimator:
$\mathrm{E}[G_m^2] = g_m^2 + \frac{1}{\tau_\theta}
\left(g_m^2\left(\frac{\alpha_m^4}{\sigma_m^4} - 1\right)
+ \sum_{\mu \neq m} g_\mu^2 \frac{\sigma_\mu^2}{\sigma_m^2}\right)$. -/
theorem integral_mgdEstimatorComponent_sq {Ω : Type*} [MeasurableSpace Ω]
    {K τ : ℕ} {μ : Measure Ω} (g σ α : Fin K → ℝ) {θ : Fin K → Fin τ → Ω → ℝ}
    (hτ : τ ≠ 0) (hσ : ∀ i, σ i ≠ 0)
    (hindep : iIndepFun (fun p : Fin K × Fin τ ↦ θ p.1 p.2) μ)
    (hmem : ∀ i t, MemLp (θ i t) 4 μ)
    (hmean : ∀ i t, ∫ ω, θ i t ω ∂μ = 0)
    (hvar : ∀ i t, ∫ ω, (θ i t ω) ^ 2 ∂μ = (σ i) ^ 2)
    (hfourth : ∀ i t, ∫ ω, (θ i t ω) ^ 4 ∂μ = (α i) ^ 4)
    (m : Fin K) :
    ∫ ω, (mgdEstimatorComponent g σ θ m ω) ^ 2 ∂μ =
      (g m) ^ 2 +
        ((g m) ^ 2 * ((α m) ^ 4 / (σ m) ^ 4 - 1) +
          ∑ μ ∈ Finset.univ.erase m, (g μ) ^ 2 * ((σ μ) ^ 2 / (σ m) ^ 2)) / (τ : ℝ) := by
  simp_rw [sq (mgdEstimatorComponent g σ θ m _)]
  rw [integral_mgdEstimatorComponent_mul_expand g σ hmem m m]
  have hmeas : ∀ p : Fin K × Fin τ, AEMeasurable (θ p.1 p.2) μ :=
    fun p ↦ (hmem p.1 p.2).aestronglyMeasurable.aemeasurable
  set offVal : ℝ := (g m) ^ 2 * (σ m) ^ 4
  set diagSelf : ℝ := (g m) ^ 2 * ((α m) ^ 4 - (σ m) ^ 4)
  set diagDiff : ℝ :=
    diagSelf + ∑ ν ∈ Finset.univ.erase m, (g ν) ^ 2 * (σ ν) ^ 2 * (σ m) ^ 2
  have hinner : ∀ t t' : Fin τ,
      (∑ i : Fin K, ∑ j : Fin K,
        (g i * g j) * ∫ ω, θ i t ω * θ m t ω * θ j t' ω * θ m t' ω ∂μ) =
        offVal + if t = t' then diagDiff else 0 := by
    intro t t'
    have hterm : ∀ i j : Fin K,
        (g i * g j) * ∫ ω, θ i t ω * θ m t ω * θ j t' ω * θ m t' ω ∂μ =
          (if i = m ∧ j = m then offVal else 0) +
            (if t = t' ∧ i = m ∧ j = m then diagSelf else 0) +
            (if t = t' ∧ i ≠ m ∧ i = j then
              (g i) ^ 2 * (σ i) ^ 2 * (σ m) ^ 2 else 0) := by
      intro i j
      rw [integral_four_mul hindep hmeas (fun p ↦ hmean p.1 p.2)
        (fun p ↦ hvar p.1 p.2) (fun p ↦ hfourth p.1 p.2) (i, t) (m, t) (j, t') (m, t')]
      rcases eq_or_ne t t' with rfl | htt'
      · split_ifs <;> simp_all [offVal] <;> ring
      · split_ifs <;> simp_all [offVal]; ring
    simp_rw [hterm, Finset.sum_add_distrib]
    have hs1 : (∑ i : Fin K, ∑ j : Fin K, if i = m ∧ j = m then offVal else 0) = offVal :=
      sum_ite_pair_eq m m offVal
    have hs2 : (∑ i : Fin K, ∑ j : Fin K,
        if t = t' ∧ i = m ∧ j = m then diagSelf else 0) =
        if t = t' then diagSelf else 0 := by
      rcases eq_or_ne t t' with rfl | htt'
      · simp only [↓reduceIte, true_and]
        exact sum_ite_pair_eq m m diagSelf
      · simp only [htt', false_and, ↓reduceIte, Finset.sum_const_zero]
    have hs3 : (∑ i : Fin K, ∑ j : Fin K,
        if t = t' ∧ i ≠ m ∧ i = j then (g i) ^ 2 * (σ i) ^ 2 * (σ m) ^ 2 else 0) =
        if t = t' then
          ∑ ν ∈ Finset.univ.erase m, (g ν) ^ 2 * (σ ν) ^ 2 * (σ m) ^ 2
        else 0 := by
      rcases eq_or_ne t t' with rfl | htt'
      · simp only [↓reduceIte, true_and]
        exact sum_ite_ne_and_eq m fun ν ↦ (g ν) ^ 2 * (σ ν) ^ 2 * (σ m) ^ 2
      · simp only [htt', false_and, ↓reduceIte, Finset.sum_const_zero]
    rw [hs1, hs2, hs3]
    rcases eq_or_ne t t' with rfl | htt'
    · simp only [↓reduceIte, diagDiff]; ring
    · simp only [htt', ↓reduceIte, add_zero]
  simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, sum_ite_diag_time]
  have hτ_ne : (τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hτ
  have hσm_ne : σ m ≠ 0 := hσ m
  have hsum_div :
      (∑ μ ∈ Finset.univ.erase m, (g μ) ^ 2 * ((σ μ) ^ 2 / (σ m) ^ 2)) =
        (∑ ν ∈ Finset.univ.erase m, (g ν) ^ 2 * (σ ν) ^ 2 * (σ m) ^ 2) / (σ m) ^ 4 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    field_simp
  rw [hsum_div]
  simp only [offVal, diagDiff, diagSelf]
  field_simp

/-- Closed-form entrywise covariance formula for the MGD estimator:
$\mathrm{Cov}(\mathbf{G})_{m,n}$ equals
$\tau_\theta^{-1}\big(g_m^2(\alpha_m^4 / \sigma_m^4 - 1) +
\sum_{\mu \neq m} g_\mu^2 (\sigma_\mu^2 / \sigma_m^2)\big)$
when $m = n$, and $\tau_\theta^{-1} g_m g_n$ when $m \neq n$. -/
def mgdCovMatrixFormula {K : ℕ} (τ : ℕ) (g σ α : Fin K → ℝ) (m n : Fin K) : ℝ :=
  if m = n then
    ((g m) ^ 2 * ((α m) ^ 4 / (σ m) ^ 4 - 1) +
      ∑ μ ∈ Finset.univ.erase m, (g μ) ^ 2 * ((σ μ) ^ 2 / (σ m) ^ 2)) / (τ : ℝ)
  else
    (g m * g n) / (τ : ℝ)

@[simp]
theorem mgdCovMatrixFormula_self {K : ℕ} (τ : ℕ) (g σ α : Fin K → ℝ) (m : Fin K) :
    mgdCovMatrixFormula τ g σ α m m =
      ((g m) ^ 2 * ((α m) ^ 4 / (σ m) ^ 4 - 1) +
        ∑ μ ∈ Finset.univ.erase m, (g μ) ^ 2 * ((σ μ) ^ 2 / (σ m) ^ 2)) / (τ : ℝ) := by
  simp only [mgdCovMatrixFormula, ↓reduceIte]

theorem mgdCovMatrixFormula_of_ne {K : ℕ} (τ : ℕ) (g σ α : Fin K → ℝ) {m n : Fin K}
    (hmn : m ≠ n) :
    mgdCovMatrixFormula τ g σ α m n = (g m * g n) / (τ : ℝ) := by
  simp only [mgdCovMatrixFormula, hmn, ↓reduceIte]

/-- Componentwise covariance identity
$\mathrm{Cov}(\mathbf{G})_{m,n} = \mathrm{E}[G_m G_n] - g_m g_n$. -/
theorem covariance_mgdEstimatorComponent_eq_integral_mul_sub {Ω : Type*} [MeasurableSpace Ω]
    {K τ : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ] (g σ : Fin K → ℝ)
    {θ : Fin K → Fin τ → Ω → ℝ} (hτ : τ ≠ 0) (hσ : ∀ i, σ i ≠ 0)
    (hindep : iIndepFun (fun p : Fin K × Fin τ ↦ θ p.1 p.2) μ)
    (hmem : ∀ i t, MemLp (θ i t) 4 μ)
    (hmean : ∀ i t, ∫ ω, θ i t ω ∂μ = 0)
    (hvar : ∀ i t, ∫ ω, (θ i t ω) ^ 2 ∂μ = (σ i) ^ 2)
    (m n : Fin K) :
    cov[mgdEstimatorComponent g σ θ m, mgdEstimatorComponent g σ θ n; μ] =
      (∫ ω, mgdEstimatorComponent g σ θ m ω * mgdEstimatorComponent g σ θ n ω ∂μ) -
        g m * g n := by
  rw [covariance_eq_sub (memLp_two_mgdEstimatorComponent g σ hmem m)
    (memLp_two_mgdEstimatorComponent g σ hmem n)]
  change (∫ ω, mgdEstimatorComponent g σ θ m ω * mgdEstimatorComponent g σ θ n ω ∂μ) -
    (∫ ω, mgdEstimatorComponent g σ θ m ω ∂μ) *
      (∫ ω, mgdEstimatorComponent g σ θ n ω ∂μ) = _
  rw [integral_mgdEstimatorComponent g σ hτ hσ hindep hmem hmean hvar m,
    integral_mgdEstimatorComponent g σ hτ hσ hindep hmem hmean hvar n]

/-- Entrywise covariance formula for the MGD estimator:
$\mathrm{Cov}(G_m, G_n) = \mathrm{mgdCovMatrixFormula}(\tau_\theta, g, \sigma, \alpha, m, n)$. -/
theorem covariance_mgdEstimatorComponent {Ω : Type*} [MeasurableSpace Ω]
    {K τ : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ] (g σ α : Fin K → ℝ)
    {θ : Fin K → Fin τ → Ω → ℝ} (hτ : τ ≠ 0) (hσ : ∀ i, σ i ≠ 0)
    (hindep : iIndepFun (fun p : Fin K × Fin τ ↦ θ p.1 p.2) μ)
    (hmem : ∀ i t, MemLp (θ i t) 4 μ)
    (hmean : ∀ i t, ∫ ω, θ i t ω ∂μ = 0)
    (hvar : ∀ i t, ∫ ω, (θ i t ω) ^ 2 ∂μ = (σ i) ^ 2)
    (hfourth : ∀ i t, ∫ ω, (θ i t ω) ^ 4 ∂μ = (α i) ^ 4)
    (m n : Fin K) :
    cov[mgdEstimatorComponent g σ θ m, mgdEstimatorComponent g σ θ n; μ] =
      mgdCovMatrixFormula τ g σ α m n := by
  rw [covariance_mgdEstimatorComponent_eq_integral_mul_sub g σ hτ hσ hindep hmem hmean hvar m n]
  rcases eq_or_ne m n with rfl | hmn
  · simp_rw [← sq]
    rw [integral_mgdEstimatorComponent_sq g σ α hτ hσ hindep hmem hmean hvar hfourth m,
      mgdCovMatrixFormula_self]
    ring
  · rw [integral_mgdEstimatorComponent_mul_of_ne g σ hτ hσ hindep hmem hmean hvar hmn,
      mgdCovMatrixFormula_of_ne τ g σ α hmn]
    ring

/-- The pushforward covariance matrix `TauCeti.covMatrix (μ.map (mgdEstimator g σ θ))` equals
`Matrix.of (mgdCovMatrixFormula τ g σ α)`. -/
theorem covMatrix_map_mgdEstimator {Ω : Type*} [MeasurableSpace Ω]
    {K τ : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ] (g σ α : Fin K → ℝ)
    {θ : Fin K → Fin τ → Ω → ℝ} (hτ : τ ≠ 0) (hσ : ∀ i, σ i ≠ 0)
    (hindep : iIndepFun (fun p : Fin K × Fin τ ↦ θ p.1 p.2) μ)
    (hmem : ∀ i t, MemLp (θ i t) 4 μ)
    (hmean : ∀ i t, ∫ ω, θ i t ω ∂μ = 0)
    (hvar : ∀ i t, ∫ ω, (θ i t ω) ^ 2 ∂μ = (σ i) ^ 2)
    (hfourth : ∀ i t, ∫ ω, (θ i t ω) ^ 4 ∂μ = (α i) ^ 4) :
    TauCeti.covMatrix (μ.map (mgdEstimator g σ θ)) =
      Matrix.of (mgdCovMatrixFormula τ g σ α) := by
  have hvec : AEMeasurable (mgdEstimator g σ θ) μ :=
    (memLp_piLp_iff.2 fun m ↦
      memLp_two_mgdEstimatorComponent g σ hmem m).aestronglyMeasurable.aemeasurable
  ext m n
  rw [TauCeti.covMatrix_apply,
    covariance_map_fun (PiLp.continuous_apply 2 _ m).aestronglyMeasurable
      (PiLp.continuous_apply 2 _ n).aestronglyMeasurable hvec,
    Matrix.of_apply]
  simp only [mgdEstimator_apply]
  exact covariance_mgdEstimatorComponent g σ α hτ hσ hindep hmem hmean hvar hfourth m n

end SecondMomentAndCovariance

section AsymptoticLimit

/-- Every entry of the closed-form MGD covariance matrix vanishes as $\tau_\theta \to \infty$. -/
theorem tendsto_mgdCovMatrixFormula_atTop {K : ℕ} (g σ α : Fin K → ℝ) (m n : Fin K) :
    Filter.Tendsto (fun τ : ℕ ↦ mgdCovMatrixFormula τ g σ α m n) Filter.atTop (nhds 0) := by
  rcases eq_or_ne m n with rfl | hmn
  · simp_rw [mgdCovMatrixFormula_self]
    exact tendsto_const_div_atTop_nhds_zero_nat _
  · simp_rw [mgdCovMatrixFormula_of_ne _ g σ α hmn]
    exact tendsto_const_div_atTop_nhds_zero_nat _

/-- Entrywise MGD covariance vanishes as $\tau_\theta \to \infty$ for any sequence of
probability spaces and independent perturbation arrays. -/
theorem tendsto_covariance_mgdEstimatorComponent_family_atTop {Ω : ℕ → Type*}
    [∀ τ, MeasurableSpace (Ω τ)] {μ : ∀ τ, Measure (Ω τ)}
    [∀ τ, IsProbabilityMeasure (μ τ)] {K : ℕ} (g σ α : Fin K → ℝ) (hσ : ∀ i, σ i ≠ 0)
    (θ : ∀ τ, Fin K → Fin τ → Ω τ → ℝ)
    (hindep : ∀ τ, iIndepFun (fun p : Fin K × Fin τ ↦ θ τ p.1 p.2) (μ τ))
    (hmem : ∀ τ i t, MemLp (θ τ i t) 4 (μ τ))
    (hmean : ∀ τ i t, ∫ ω, θ τ i t ω ∂(μ τ) = 0)
    (hvar : ∀ τ i t, ∫ ω, (θ τ i t ω) ^ 2 ∂(μ τ) = (σ i) ^ 2)
    (hfourth : ∀ τ i t, ∫ ω, (θ τ i t ω) ^ 4 ∂(μ τ) = (α i) ^ 4)
    (m n : Fin K) :
    Filter.Tendsto
      (fun τ : ℕ ↦ cov[mgdEstimatorComponent g σ (θ τ) m, mgdEstimatorComponent g σ (θ τ) n; μ τ])
      Filter.atTop (nhds 0) := by
  refine (tendsto_mgdCovMatrixFormula_atTop g σ α m n).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with τ hτ
  exact (covariance_mgdEstimatorComponent g σ α (Nat.one_le_iff_ne_zero.mp hτ) hσ
    (hindep τ) (hmem τ) (hmean τ) (hvar τ) (hfourth τ) m n).symm

/-- Entrywise MGD covariance vanishes as $\tau_\theta \to \infty$ on a fixed probability space. -/
theorem tendsto_covariance_mgdEstimatorComponent_atTop {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℕ} (g σ α : Fin K → ℝ)
    (hσ : ∀ i, σ i ≠ 0) (θ : ∀ τ, Fin K → Fin τ → Ω → ℝ)
    (hindep : ∀ τ, iIndepFun (fun p : Fin K × Fin τ ↦ θ τ p.1 p.2) μ)
    (hmem : ∀ τ i t, MemLp (θ τ i t) 4 μ)
    (hmean : ∀ τ i t, ∫ ω, θ τ i t ω ∂μ = 0)
    (hvar : ∀ τ i t, ∫ ω, (θ τ i t ω) ^ 2 ∂μ = (σ i) ^ 2)
    (hfourth : ∀ τ i t, ∫ ω, (θ τ i t ω) ^ 4 ∂μ = (α i) ^ 4)
    (m n : Fin K) :
    Filter.Tendsto
      (fun τ : ℕ ↦ cov[mgdEstimatorComponent g σ (θ τ) m, mgdEstimatorComponent g σ (θ τ) n; μ])
      Filter.atTop (nhds 0) :=
  tendsto_covariance_mgdEstimatorComponent_family_atTop g σ α hσ θ hindep hmem hmean hvar hfourth
    m n

/-- The covariance matrix `TauCeti.covMatrix (μ.map (mgdEstimator g σ (θ τ)))` converges to `0`
as $\tau_\theta \to \infty$. -/
theorem tendsto_covMatrix_map_mgdEstimator_atTop {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℕ} (g σ α : Fin K → ℝ)
    (hσ : ∀ i, σ i ≠ 0) (θ : ∀ τ, Fin K → Fin τ → Ω → ℝ)
    (hindep : ∀ τ, iIndepFun (fun p : Fin K × Fin τ ↦ θ τ p.1 p.2) μ)
    (hmem : ∀ τ i t, MemLp (θ τ i t) 4 μ)
    (hmean : ∀ τ i t, ∫ ω, θ τ i t ω ∂μ = 0)
    (hvar : ∀ τ i t, ∫ ω, (θ τ i t ω) ^ 2 ∂μ = (σ i) ^ 2)
    (hfourth : ∀ τ i t, ∫ ω, (θ τ i t ω) ^ 4 ∂μ = (α i) ^ 4) :
    Filter.Tendsto (fun τ : ℕ ↦ TauCeti.covMatrix (μ.map (mgdEstimator g σ (θ τ))))
      Filter.atTop (nhds 0) := by
  change Filter.Tendsto
    (fun τ : ℕ ↦ fun m n : Fin K ↦ TauCeti.covMatrix (μ.map (mgdEstimator g σ (θ τ))) m n)
    Filter.atTop (nhds (fun _ _ : Fin K ↦ (0 : ℝ)))
  rw [tendsto_pi_nhds]
  intro m
  rw [tendsto_pi_nhds]
  intro n
  refine (tendsto_covariance_mgdEstimatorComponent_atTop g σ α hσ θ hindep hmem hmean hvar
    hfourth m n).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with τ hτ
  rw [covMatrix_map_mgdEstimator g σ α (Nat.one_le_iff_ne_zero.mp hτ) hσ
    (hindep τ) (hmem τ) (hmean τ) (hvar τ) (hfourth τ), Matrix.of_apply,
    covariance_mgdEstimatorComponent g σ α (Nat.one_le_iff_ne_zero.mp hτ) hσ
      (hindep τ) (hmem τ) (hmean τ) (hvar τ) (hfourth τ) m n]

end AsymptoticLimit

section NormSquaredExpectation

/-- Expected squared Euclidean norm of the MGD estimator:
$\mathrm{E}[\|\mathbf{G}\|^2] = \|\mathbf{g}\|^2 + \frac{1}{\tau_\theta} \sum_{m=1}^K
\left(g_m^2\left(\frac{\alpha_m^4}{\sigma_m^4} - 1\right) +
\sum_{\mu \neq m} g_\mu^2 \frac{\sigma_\mu^2}{\sigma_m^2}\right)$. -/
theorem integral_norm_sq_mgdEstimator {Ω : Type*} [MeasurableSpace Ω]
    {K τ : ℕ} {μ : Measure Ω} (g σ α : Fin K → ℝ) {θ : Fin K → Fin τ → Ω → ℝ}
    (hτ : τ ≠ 0) (hσ : ∀ i, σ i ≠ 0)
    (hindep : iIndepFun (fun p : Fin K × Fin τ ↦ θ p.1 p.2) μ)
    (hmem : ∀ i t, MemLp (θ i t) 4 μ)
    (hmean : ∀ i t, ∫ ω, θ i t ω ∂μ = 0)
    (hvar : ∀ i t, ∫ ω, (θ i t ω) ^ 2 ∂μ = (σ i) ^ 2)
    (hfourth : ∀ i t, ∫ ω, (θ i t ω) ^ 4 ∂μ = (α i) ^ 4) :
    ∫ ω, ‖mgdEstimator g σ θ ω‖ ^ 2 ∂μ =
      ‖WithLp.toLp 2 g‖ ^ 2 +
        (∑ m : Fin K, ((g m) ^ 2 * ((α m) ^ 4 / (σ m) ^ 4 - 1) +
          ∑ ν ∈ Finset.univ.erase m, (g ν) ^ 2 * ((σ ν) ^ 2 / (σ m) ^ 2))) / (τ : ℝ) := by
  have hsq_int : ∀ m : Fin K, Integrable (fun ω ↦ (mgdEstimatorComponent g σ θ m ω) ^ 2) μ :=
    fun m ↦ by
      have hm2 := memLp_two_mgdEstimatorComponent g σ hmem m
      simpa only [Real.norm_eq_abs, sq_abs] using
        (memLp_two_iff_integrable_sq_norm hm2.aestronglyMeasurable).1 hm2
  have hnorm_G : (fun ω ↦ ‖mgdEstimator g σ θ ω‖ ^ 2) =
      fun ω ↦ ∑ m : Fin K, (mgdEstimatorComponent g σ θ m ω) ^ 2 := by
    ext ω
    simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, mgdEstimator_apply]
  have hnorm_g : ‖WithLp.toLp 2 g‖ ^ 2 = ∑ m : Fin K, (g m) ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  rw [hnorm_G, integral_finsetSum Finset.univ fun m _ ↦ hsq_int m, hnorm_g]
  simp_rw [integral_mgdEstimatorComponent_sq g σ α hτ hσ hindep hmem hmean hvar hfourth]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [← Finset.sum_div]

/-- Equal-scale (Bernoulli $\pm\varepsilon$) specialization of the expected squared norm:
when $\sigma_m = \alpha_m = \varepsilon \neq 0$,
$\mathrm{E}[\|\mathbf{G}\|^2] = \left(1 + \frac{K - 1}{\tau_\theta}\right) \|\mathbf{g}\|^2$. -/
theorem integral_norm_sq_mgdEstimator_equal_scale {Ω : Type*} [MeasurableSpace Ω]
    {K τ : ℕ} {μ : Measure Ω} (g : Fin K → ℝ) (ε : ℝ) (hε : ε ≠ 0)
    {θ : Fin K → Fin τ → Ω → ℝ} (hτ : τ ≠ 0)
    (hindep : iIndepFun (fun p : Fin K × Fin τ ↦ θ p.1 p.2) μ)
    (hmem : ∀ i t, MemLp (θ i t) 4 μ)
    (hmean : ∀ i t, ∫ ω, θ i t ω ∂μ = 0)
    (hvar : ∀ i t, ∫ ω, (θ i t ω) ^ 2 ∂μ = ε ^ 2)
    (hfourth : ∀ i t, ∫ ω, (θ i t ω) ^ 4 ∂μ = ε ^ 4) :
    ∫ ω, ‖mgdEstimator g (fun _ ↦ ε) θ ω‖ ^ 2 ∂μ =
      (1 + ((K : ℝ) - 1) / (τ : ℝ)) * ‖WithLp.toLp 2 g‖ ^ 2 := by
  rw [integral_norm_sq_mgdEstimator g (fun _ ↦ ε) (fun _ ↦ ε) hτ (fun _ ↦ hε)
    hindep hmem hmean hvar hfourth]
  have hnorm_g : ‖WithLp.toLp 2 g‖ ^ 2 = ∑ m : Fin K, (g m) ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  have hterm : ∀ m : Fin K,
      (g m) ^ 2 * (ε ^ 4 / ε ^ 4 - 1) +
        ∑ ν ∈ Finset.univ.erase m, (g ν) ^ 2 * (ε ^ 2 / ε ^ 2) =
        ‖WithLp.toLp 2 g‖ ^ 2 - (g m) ^ 2 := by
    intro m
    have h4 : ε ^ 4 / ε ^ 4 = 1 := div_self (pow_ne_zero 4 hε)
    have h2 : ε ^ 2 / ε ^ 2 = 1 := div_self (pow_ne_zero 2 hε)
    simp only [h4, sub_self, mul_zero, zero_add, h2, mul_one]
    rw [hnorm_g, ← Finset.add_sum_erase Finset.univ (fun ν ↦ (g ν) ^ 2) (Finset.mem_univ m)]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← hnorm_g, div_eq_mul_inv]
  ring

end NormSquaredExpectation

end Papers.arxiv_2501_15403

end
