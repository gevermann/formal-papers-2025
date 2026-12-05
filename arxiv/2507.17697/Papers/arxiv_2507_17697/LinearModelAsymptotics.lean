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

public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import PaperLib.Statistics.Asymptotic.MEstimator
public import Papers.arxiv_2507_17697.LinearModelConsistency
public import Papers.arxiv_2507_17697.LinearModelRatesAndDirac

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Score Decomposition, Bahadur Representation, and Asymptotic Efficiency in the Linear Model

This module formalizes the score + remainder decomposition, Bahadur representation, and
asymptotic efficiency (`prop:asymptoticefficiency`) of Variational Laplace fixed points in the
two-parameter linear Gaussian model with unknown log-variance from Janis Keck, *Frequentist
Asymptotics of Variational Laplace* (`arXiv:2507.17697`):

* Exact fixed-point decomposition $\Psi^{(n)}(\mu_\theta^{(n)}, \mu_\lambda^{(n)}) +
  R^{(n)}(\mu_\theta^{(n)}, \mu_\lambda^{(n)}) = 0$,
* Negligibility $\sqrt{n} R^{(n)} = o_P(1)$ and $\sqrt{n} \Psi^{(n)}(\mu_\theta^{(n)},
  \mu_\lambda^{(n)}) = o_P(1)$,
* Explicit algebraic stochastic equicontinuity of $\Psi^{(n)} - \Psi$,
* Multivariate score CLT $\sqrt{n} \Psi^{(n)}(\theta_0, \lambda_0) \xrightarrow{d}
  \mathcal{N}(0, \mathcal{I}(\theta_0, \lambda_0))$,
* Bahadur linearization and asymptotic efficiency $\sqrt{n}((\mu_\theta^{(n)},
  \mu_\lambda^{(n)}) - (\theta_0, \lambda_0)) \xrightarrow{d}
  \mathcal{N}(0, \mathcal{I}(\theta_0, \lambda_0)^{-1})$.

## Main declarations

* `Papers.arxiv_2507_17697.linearSampleScore`, `Papers.arxiv_2507_17697.linearPopScore`,
  `Papers.arxiv_2507_17697.linearVLRemainder`,
  `Papers.arxiv_2507_17697.hasFDerivAt_linearPopScore`,
  `Papers.arxiv_2507_17697.linearSampleScore_add_remainder_eq_zero`,
  `Papers.arxiv_2507_17697.isLittleOP_toLp_fin2`,
  `Papers.arxiv_2507_17697.linear_vl_sqrt_remainder_isLittleOP`,
  `Papers.arxiv_2507_17697.linear_vl_sqrt_sampleScore_isLittleOP`,
  `Papers.arxiv_2507_17697.linearSampleScore_stochastic_equicontinuity`,
  `Papers.arxiv_2507_17697.tendstoInDistribution_sqrt_linearSampleScore`,
  `Papers.arxiv_2507_17697.linear_vl_bahadur_representation`,
  `Papers.arxiv_2507_17697.prop_asymptotic_efficiency_linear`: score decomposition, Bahadur
  representation, and asymptotic efficiency.

## Source correspondence

From `thesis.tex` (`arXiv:2507.17697`):

* `\label{prop:asymptoticefficiency}` (L937–940, L1747–1847): `linearSampleScore`,
  `linearPopScore`, `linearVLRemainder`, `hasFDerivAt_linearPopScore`,
  `linearSampleScore_add_remainder_eq_zero`, `linear_vl_sqrt_remainder_isLittleOP`,
  `linearSampleScore_stochastic_equicontinuity`, `tendstoInDistribution_sqrt_linearSampleScore`,
  `linear_vl_bahadur_representation`, `prop_asymptotic_efficiency_linear`.

## Formalization Notes

None (minor display typos in L1767 swapping row order of $\Psi^{(n)}$, L1784/L1790 writing
$s_\lambda, s_\theta$ instead of $s_\lambda^2, s_\theta^2$, and L1797–1798 omitting $1/2$ and
writing $H_{L_y}^\theta$ in a denominator do not affect $o_P(1)$ rates; exact first-order
identities from `IsLinearVLFixedPoint.stationarity_theta` and `.stationarity_lambda` are proved).
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2507_17697

/-! ### 4. Score Decomposition, Bahadur Representation, and Asymptotic Efficiency (L937–940) -/

section AsymptoticEfficiency

/-- Empirical 2D score vector $\Psi^{(n)}(\theta, \lambda) = n^{-1} \sum_{i < n} \nabla \ln p(y_i
\mid \theta, \lambda)$ on `EuclideanSpace ℝ (Fin 2)` (Eq. L1767, ordered as $(\theta, \lambda)$).
-/
noncomputable def linearSampleScore (a : ℝ) (n : ℕ) (y : ℕ → ℝ)
    (θ_vec : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, linearScore a (θ_vec 0) (θ_vec 1) (y i)

/-- Unfolding lemma for `linearSampleScore`. -/
theorem linearSampleScore_def (a : ℝ) (n : ℕ) (y : ℕ → ℝ) (θ_vec : EuclideanSpace ℝ (Fin 2)) :
    linearSampleScore a n y θ_vec =
      (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, linearScore a (θ_vec 0) (θ_vec 1) (y i) := by
  rfl

/-- First coordinate ($\theta$-component) of `linearSampleScore`. -/
@[simp]
theorem linearSampleScore_apply_zero (a : ℝ) (n : ℕ) (y : ℕ → ℝ)
    (θ_vec : EuclideanSpace ℝ (Fin 2)) :
    linearSampleScore a n y θ_vec 0 =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, a * (y i - a * θ_vec 0) / Real.exp (θ_vec 1) := by
  rw [linearSampleScore_def, PiLp.smul_apply, smul_eq_mul]
  congr 1
  rw [show (∑ i ∈ Finset.range n, linearScore a (θ_vec 0) (θ_vec 1) (y i)) 0 =
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
        (∑ i ∈ Finset.range n, linearScore a (θ_vec 0) (θ_vec 1) (y i)) from rfl,
    map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ linearScore_apply_zero a (θ_vec 0) (θ_vec 1) (y i)

/-- Second coordinate ($\lambda$-component) of `linearSampleScore`. -/
@[simp]
theorem linearSampleScore_apply_one (a : ℝ) (n : ℕ) (y : ℕ → ℝ)
    (θ_vec : EuclideanSpace ℝ (Fin 2)) :
    linearSampleScore a n y θ_vec 1 =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        2⁻¹ * ((y i - a * θ_vec 0) ^ 2 / Real.exp (θ_vec 1) - 1) := by
  rw [linearSampleScore_def, PiLp.smul_apply, smul_eq_mul]
  congr 1
  rw [show (∑ i ∈ Finset.range n, linearScore a (θ_vec 0) (θ_vec 1) (y i)) 1 =
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
        (∑ i ∈ Finset.range n, linearScore a (θ_vec 0) (θ_vec 1) (y i)) from rfl,
    map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ linearScore_apply_one a (θ_vec 0) (θ_vec 1) (y i)

/-- Population 2D score $\Psi(\theta, \lambda) = \mathbb{E}_{\theta_0, \lambda_0}[\nabla \ln p(Y
\mid \theta, \lambda)]$ on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def linearPopScore (a θ₀ lam₀ : ℝ)
    (θ_vec : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![a ^ 2 * (θ₀ - θ_vec 0) / Real.exp (θ_vec 1),
      2⁻¹ * ((Real.exp lam₀ + (a * (θ₀ - θ_vec 0)) ^ 2) / Real.exp (θ_vec 1) - 1)]

/-- Unfolding lemma for `linearPopScore`. -/
theorem linearPopScore_def (a θ₀ lam₀ : ℝ) (θ_vec : EuclideanSpace ℝ (Fin 2)) :
    linearPopScore a θ₀ lam₀ θ_vec =
      WithLp.toLp 2
        ![a ^ 2 * (θ₀ - θ_vec 0) / Real.exp (θ_vec 1),
          2⁻¹ * ((Real.exp lam₀ + (a * (θ₀ - θ_vec 0)) ^ 2) / Real.exp (θ_vec 1) - 1)] := by
  rfl

/-- First coordinate of `linearPopScore`. -/
@[simp]
theorem linearPopScore_apply_zero (a θ₀ lam₀ : ℝ) (θ_vec : EuclideanSpace ℝ (Fin 2)) :
    linearPopScore a θ₀ lam₀ θ_vec 0 = a ^ 2 * (θ₀ - θ_vec 0) / Real.exp (θ_vec 1) := by
  rfl

/-- Second coordinate of `linearPopScore`. -/
@[simp]
theorem linearPopScore_apply_one (a θ₀ lam₀ : ℝ) (θ_vec : EuclideanSpace ℝ (Fin 2)) :
    linearPopScore a θ₀ lam₀ θ_vec 1 =
      2⁻¹ * ((Real.exp lam₀ + (a * (θ₀ - θ_vec 0)) ^ 2) / Real.exp (θ_vec 1) - 1) := by
  rfl

/-- `linearPopScore` vanishes at the true parameter $(\theta_0, \lambda_0)$. -/
@[simp]
theorem linearPopScore_self (a θ₀ lam₀ : ℝ) :
    linearPopScore a θ₀ lam₀ (WithLp.toLp 2 ![θ₀, lam₀]) = 0 := by
  ext i
  fin_cases i
  · simp
  · simp [(Real.exp_pos lam₀).ne']

/-- Fréchet derivative of `linearPopScore` at $(\theta_0, \lambda_0)$ equals
`Matrix.toEuclideanCLM (-linearFisherInfo a lam₀)` (Eq. L1842–1846). -/
theorem hasFDerivAt_linearPopScore (a θ₀ lam₀ : ℝ) :
    HasFDerivAt (linearPopScore a θ₀ lam₀)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (-linearFisherInfo a lam₀))
      (WithLp.toLp 2 ![θ₀, lam₀]) := by
  set θ_true : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![θ₀, lam₀]
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hp0 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) p0 θ_true := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) p1 θ_true := p1.hasFDerivAt
  have hexp_neg : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-v 1))
      ((-Real.exp (-lam₀)) • p1) θ_true := by
    have h1 := hp1.neg.exp
    simpa [θ_true, smul_neg, neg_smul] using h1
  have hf0 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ linearPopScore a θ₀ lam₀ v 0)
      (-(a ^ 2 / Real.exp lam₀) • p0) θ_true := by
    have heq : (fun v : EuclideanSpace ℝ (Fin 2) ↦ linearPopScore a θ₀ lam₀ v 0) =
        fun v ↦ (a ^ 2 * (θ₀ - v 0)) * Real.exp (-v 1) := by
      ext v; simp [Real.exp_neg, div_eq_mul_inv]
    rw [heq]
    have hu : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ a ^ 2 * (θ₀ - v 0))
        ((-a ^ 2) • p0) θ_true := by
      have hsub : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ θ₀ - v 0) (-p0) θ_true := by
        simpa using (hasFDerivAt_const θ₀ θ_true).fun_sub hp0
      simpa [smul_neg, neg_smul] using hsub.const_mul (a ^ 2)
    have hmul := hu.mul hexp_neg
    refine hmul.congr_fderiv ?_
    ext h
    simp [θ_true, p0, p1, Real.exp_neg, div_eq_mul_inv]
    ring
  have hf1 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ linearPopScore a θ₀ lam₀ v 1)
      (-(2 : ℝ)⁻¹ • p1) θ_true := by
    have heq : (fun v : EuclideanSpace ℝ (Fin 2) ↦ linearPopScore a θ₀ lam₀ v 1) =
        fun v ↦ 2⁻¹ * ((Real.exp lam₀ + (a * (θ₀ - v 0)) ^ 2) * Real.exp (-v 1) - 1) := by
      ext v; simp [Real.exp_neg, div_eq_mul_inv]
    rw [heq]
    have hsq : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ (a * (θ₀ - v 0)) ^ 2)
        (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) θ_true := by
      have hlin : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ a * (θ₀ - v 0))
          ((-a) • p0) θ_true := by
        have hsub : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ θ₀ - v 0) (-p0) θ_true := by
          simpa using (hasFDerivAt_const θ₀ θ_true).fun_sub hp0
        simpa [smul_neg, neg_smul] using hsub.const_mul a
      have hp2 := hlin.pow 2
      simpa [θ_true] using hp2
    have hnum : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦
        Real.exp lam₀ + (a * (θ₀ - v 0)) ^ 2) 0 θ_true :=
      hsq.const_add (Real.exp lam₀)
    have hprod := ((hnum.mul hexp_neg).sub_const 1).const_mul (2 : ℝ)⁻¹
    refine hprod.congr_fderiv ?_
    ext h
    simp [θ_true, p1, Real.exp_neg]
  have hpi : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.ofLp (linearPopScore a θ₀ lam₀ v))
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        if i = 0 then -(a ^ 2 / Real.exp lam₀) • p0 else -(2 : ℝ)⁻¹ • p1) θ_true := by
    rw [hasFDerivAt_pi]
    intro i; fin_cases i
    · simpa using hf0
    · simpa using hf1
  let e_cle := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm
  have hcomp : HasFDerivAt (fun v ↦ e_cle (WithLp.ofLp (linearPopScore a θ₀ lam₀ v)))
      ((e_cle : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
        (ContinuousLinearMap.pi fun i : Fin 2 ↦
          if i = 0 then -(a ^ 2 / Real.exp lam₀) • p0 else -(2 : ℝ)⁻¹ • p1)) θ_true :=
    e_cle.hasFDerivAt.comp θ_true hpi
  have hfun : (fun v ↦ e_cle (WithLp.ofLp (linearPopScore a θ₀ lam₀ v))) =
      linearPopScore a θ₀ lam₀ := rfl
  rw [hfun] at hcomp
  refine hcomp.congr_fderiv ?_
  ext h i
  fin_cases i <;>
    simp [e_cle, p0, p1, linearFisherInfo_def, Matrix.toEuclideanCLM_apply, Matrix.mulVec_diagonal]

/-- Variational Laplace score remainder $R^{(n)}$ in $(\theta, \lambda)$ coordinates (Eqs.
L1761–1775), encoding the prior and curvature-correction terms of the fixed-point stationarity
system. -/
noncomputable def linearVLRemainder (a m_θ s_θ m_lam s_lam : ℝ) (n : ℕ) (y : ℕ → ℝ)
    (x : ℝ × ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![(x.2.2.2 / 2) * (a * ((∑ i ∈ Finset.range n, y i) / (n : ℝ) - a * x.1) / Real.exp x.2.2.1) +
        (m_θ - x.1) / ((n : ℝ) * s_θ ^ 2),
      2⁻¹ * (a ^ 2 * x.2.1 / Real.exp x.2.2.1) - (x.2.2.1 - m_lam) / ((n : ℝ) * s_lam ^ 2)]

/-- Unfolding lemma for `linearVLRemainder`. -/
theorem linearVLRemainder_def (a m_θ s_θ m_lam s_lam : ℝ) (n : ℕ) (y : ℕ → ℝ)
    (x : ℝ × ℝ × ℝ × ℝ) :
    linearVLRemainder a m_θ s_θ m_lam s_lam n y x =
      WithLp.toLp 2
        ![(x.2.2.2 / 2) *
            (a * ((∑ i ∈ Finset.range n, y i) / (n : ℝ) - a * x.1) / Real.exp x.2.2.1) +
            (m_θ - x.1) / ((n : ℝ) * s_θ ^ 2),
          2⁻¹ * (a ^ 2 * x.2.1 / Real.exp x.2.2.1) -
            (x.2.2.1 - m_lam) / ((n : ℝ) * s_lam ^ 2)] := by
  rfl

/-- Exact fixed-point score + remainder identity (Eq. L1761): for $n \ge 1$, any fixed point
$x = (\mu_\theta, \sigma_\theta, \mu_\lambda, \sigma_\lambda)$ of $F_n$ satisfies
$\Psi^{(n)}(\mu_\theta, \mu_\lambda) + R^{(n)}(x) = 0$. -/
theorem linearSampleScore_add_remainder_eq_zero {a m_θ s_θ m_lam s_lam : ℝ}
    (hs_θ : 0 < s_θ) (hs_lam : 0 < s_lam) {n : ℕ} (hn : 1 ≤ n) {y : ℕ → ℝ}
    {x : ℝ × ℝ × ℝ × ℝ} (hx : IsLinearVLFixedPoint a m_θ s_θ m_lam s_lam n y x) :
    linearSampleScore a n y (WithLp.toLp 2 ![x.1, x.2.2.1]) +
      linearVLRemainder a m_θ s_θ m_lam s_lam n y x = 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx' := isLinearVLFixedPoint_eta hx
  have hst_θ := hx'.stationarity_theta hs_θ hs_lam.ne' hn
  have hst_l := hx'.stationarity_lambda hs_θ.ne' hs_lam hn
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.zero_apply, linearSampleScore_apply_zero,
      linearVLRemainder_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hsum : ∑ j ∈ Finset.range n, a * (y j - a * x.1) / Real.exp x.2.2.1 =
        (n : ℝ) * (a * ((∑ j ∈ Finset.range n, y j) / (n : ℝ) - a * x.1) / Real.exp x.2.2.1) := by
      rw [← Finset.sum_div]
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
      field_simp [hn_pos.ne', (Real.exp_pos x.2.2.1).ne']
    rw [hsum] at hst_θ ⊢
    have hdiv : ((1 + x.2.2.2 / 2) *
        ((n : ℝ) * (a * ((∑ j ∈ Finset.range n, y j) / (n : ℝ) - a * x.1) / Real.exp x.2.2.1)) +
        (m_θ - x.1) / s_θ ^ 2) / (n : ℝ) = 0 := by
      rw [hst_θ, zero_div]
    field_simp [hn_pos.ne', hs_θ.ne', (Real.exp_pos x.2.2.1).ne'] at hdiv ⊢
    linarith
  · simp only [Fin.mk_one, PiLp.add_apply, PiLp.zero_apply, linearSampleScore_apply_one,
      linearVLRemainder_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hsum : ∑ j ∈ Finset.range n, 2⁻¹ * ((y j - a * x.1) ^ 2 / Real.exp x.2.2.1 - 1) =
        2⁻¹ * (∑ j ∈ Finset.range n, (y j - a * x.1) ^ 2) / Real.exp x.2.2.1 - (n : ℝ) / 2 := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    rw [hsum]
    have hdiv : (2⁻¹ * (∑ j ∈ Finset.range n, (y j - a * x.1) ^ 2) / Real.exp x.2.2.1 +
        2⁻¹ * (a ^ 2 * (n : ℝ) / Real.exp x.2.2.1) * x.2.1 -
        (x.2.2.1 - m_lam) / s_lam ^ 2 - (n : ℝ) / 2) / (n : ℝ) = 0 := by
      rw [hst_l, zero_div]
    field_simp [hn_pos.ne', hs_lam.ne', (Real.exp_pos x.2.2.1).ne'] at hdiv ⊢
    linarith

/-- Package two real-valued $o_P(1)$ sequences into an $o_P(1)$ sequence in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isLittleOP_toLp_fin2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X₀ X₁ : ℕ → Ω → ℝ}
    (h₀ : IsLittleOP P X₀) (h₁ : IsLittleOP P X₁) :
    IsLittleOP P (fun n ω ↦ WithLp.toLp 2 ![X₀ n ω, X₁ n ω]) := by
  have hn₀ : IsLittleOP P (fun n ω ↦ ‖X₀ n ω‖) :=
    isLittleOP_of_norm_le h₀ (Eventually.of_forall fun _ _ ↦ by simp)
  have hn₁ : IsLittleOP P (fun n ω ↦ ‖X₁ n ω‖) :=
    isLittleOP_of_norm_le h₁ (Eventually.of_forall fun _ _ ↦ by simp)
  refine isLittleOP_of_norm_le (hn₀.add hn₁) (Eventually.of_forall fun n ω ↦ ?_)
  have hsq : ‖(WithLp.toLp 2 ![X₀ n ω, X₁ n ω] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤
      (‖X₀ n ω‖ + ‖X₁ n ω‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [norm_nonneg (X₀ n ω), norm_nonneg (X₁ n ω)]
  have hsum_nn : 0 ≤ ‖X₀ n ω‖ + ‖X₁ n ω‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [Real.norm_of_nonneg hsum_nn]
  nlinarith [norm_nonneg (WithLp.toLp 2 ![X₀ n ω, X₁ n ω] : EuclideanSpace ℝ (Fin 2))]

section ProbabilisticEfficiency

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {a m_θ s_θ m_lam s_lam θ₀ lam₀ : ℝ} {y : ℕ → Ω → ℝ}
  {fp : ℕ → Ω → ℝ × ℝ × ℝ × ℝ}

/-- Asymptotic negligibility $\sqrt{n} R^{(n)}(\mu_\theta^{(n)}, \sigma_\theta^{(n)},
\mu_\lambda^{(n)}, \sigma_\lambda^{(n)}) = o_P(1)$ (Eqs. L1784–1814). -/
theorem linear_vl_sqrt_remainder_isLittleOP (ha : a ≠ 0) (hs_θ : 0 < s_θ) (hs_lam : 0 < s_lam)
    (hindep : iIndepFun y P)
    (hlaw : ∀ i, HasLaw (y i) (gaussianReal (a * θ₀) (Real.exp lam₀).toNNReal) P)
    (hfp : ∀ n, 1 ≤ n → ∀ ω,
      IsLinearVLFixedPoint a m_θ s_θ m_lam s_lam n (fun i ↦ y i ω) (fp n ω)) :
    IsLittleOP P (fun n ω ↦ √(n : ℝ) • linearVLRemainder a m_θ s_θ m_lam s_lam n
      (fun i ↦ y i ω) (fp n ω)) := by
  have hinv_sqrt : IsLittleOP P (fun (n : ℕ) (_ : Ω) ↦ (√(n : ℝ))⁻¹) :=
    isLittleOP_const (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  have hμθ_cons := linear_vl_muTheta_consistent ha hs_θ hs_lam hindep hlaw hfp
  have hμl_cons := linear_vl_muLambda_consistent ha hs_θ hs_lam hindep hlaw hfp
  have hexp_inv_cons : IsLittleOP P (fun n ω ↦
      (Real.exp (fp n ω).2.2.1)⁻¹ - (Real.exp lam₀)⁻¹) :=
    isLittleOP_sub_of_continuousAt (g := fun l : ℝ ↦ (Real.exp l)⁻¹)
      ((continuousAt_inv₀ (Real.exp_pos lam₀).ne').comp Real.continuous_exp.continuousAt)
      hμl_cons
  have hexp_inv_big : IsBigOP P (fun n ω ↦ (Real.exp (fp n ω).2.2.1)⁻¹) :=
    isBigOP_of_isLittleOP_sub_const hexp_inv_cons
  have h_prior_θ : IsLittleOP P (fun n ω ↦
      √(n : ℝ) * ((m_θ - (fp n ω).1) / ((n : ℝ) * s_θ ^ 2))) := by
    have hbig : IsBigOP P (fun n ω ↦ (m_θ - (fp n ω).1) / s_θ ^ 2) := by
      have hsub : IsLittleOP P (fun n ω ↦ (m_θ - (fp n ω).1) / s_θ ^ 2 - (m_θ - θ₀) / s_θ ^ 2) :=
        (hμθ_cons.neg.const_mul (s_θ ^ 2)⁻¹).congr' (Eventually.of_forall fun _ ↦ by funext ω; ring)
      exact isBigOP_of_isLittleOP_sub_const hsub
    refine (hinv_sqrt.mul_isBigOP hbig).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    funext ω
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    calc (√(n : ℝ))⁻¹ * ((m_θ - (fp n ω).1) / s_θ ^ 2)
        = √(n : ℝ) * ((m_θ - (fp n ω).1) / ((√(n : ℝ) * √(n : ℝ)) * s_θ ^ 2)) := by
            field_simp [(Real.sqrt_pos.mpr hn_pos).ne', hs_θ.ne']
      _ = √(n : ℝ) * ((m_θ - (fp n ω).1) / ((n : ℝ) * s_θ ^ 2)) := by rw [hsq]
  have h_prior_l : IsLittleOP P (fun n ω ↦
      √(n : ℝ) * (((fp n ω).2.2.1 - m_lam) / ((n : ℝ) * s_lam ^ 2))) := by
    have hbig : IsBigOP P (fun n ω ↦ ((fp n ω).2.2.1 - m_lam) / s_lam ^ 2) := by
      have hsub : IsLittleOP P (fun n ω ↦
          ((fp n ω).2.2.1 - m_lam) / s_lam ^ 2 - (lam₀ - m_lam) / s_lam ^ 2) :=
        (hμl_cons.const_mul (s_lam ^ 2)⁻¹).congr' (Eventually.of_forall fun _ ↦ by funext ω; ring)
      exact isBigOP_of_isLittleOP_sub_const hsub
    refine (hinv_sqrt.mul_isBigOP hbig).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    funext ω
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    calc (√(n : ℝ))⁻¹ * (((fp n ω).2.2.1 - m_lam) / s_lam ^ 2)
        = √(n : ℝ) * (((fp n ω).2.2.1 - m_lam) / ((√(n : ℝ) * √(n : ℝ)) * s_lam ^ 2)) := by
            field_simp [(Real.sqrt_pos.mpr hn_pos).ne', hs_lam.ne']
      _ = √(n : ℝ) * (((fp n ω).2.2.1 - m_lam) / ((n : ℝ) * s_lam ^ 2)) := by rw [hsq]
  have h_curv_θ : IsLittleOP P (fun n ω ↦
      √(n : ℝ) * (((fp n ω).2.2.2 / 2) *
        (a * ((∑ i ∈ Finset.range n, y i ω) / (n : ℝ) - a * (fp n ω).1) /
          Real.exp (fp n ω).2.2.1))) := by
    have hσl_big : IsBigOP P (fun n ω ↦ (n : ℝ) * (fp n ω).2.2.2) :=
      isBigOP_of_isLittleOP_sub_const
        (linear_vl_rescaled_sigmaLambda_tendsto ha hs_θ hs_lam hindep hlaw hfp)
    have hres_op : IsLittleOP P (fun n ω ↦
        a * ((∑ i ∈ Finset.range n, y i ω) / (n : ℝ) - a * (fp n ω).1)) := by
      have hy := linear_sampleMean_isLittleOP hindep hlaw
      refine ((hy.sub (hμθ_cons.const_mul a)).const_mul a).congr'
        (Eventually.of_forall fun _ ↦ by funext ω; ring)
    have hprod := (((hinv_sqrt.const_mul 2⁻¹).mul_isBigOP hσl_big).mul_isBigOP
      (hres_op.isBigOP)).mul_isBigOP hexp_inv_big
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    funext ω
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    calc 2⁻¹ * (√(n : ℝ))⁻¹ * ((n : ℝ) * (fp n ω).2.2.2) *
          (a * ((∑ i ∈ Finset.range n, y i ω) / (n : ℝ) - a * (fp n ω).1)) *
          (Real.exp (fp n ω).2.2.1)⁻¹
        = 2⁻¹ * (√(n : ℝ))⁻¹ * ((√(n : ℝ) * √(n : ℝ)) * (fp n ω).2.2.2) *
          (a * ((∑ i ∈ Finset.range n, y i ω) / (n : ℝ) - a * (fp n ω).1)) *
          (Real.exp (fp n ω).2.2.1)⁻¹ := by rw [hsq]
      _ = √(n : ℝ) * (((fp n ω).2.2.2 / 2) *
          (a * ((∑ i ∈ Finset.range n, y i ω) / (n : ℝ) - a * (fp n ω).1) /
            Real.exp (fp n ω).2.2.1)) := by
          field_simp [(Real.sqrt_pos.mpr hn_pos).ne', (Real.exp_pos (fp n ω).2.2.1).ne']
  have h_curv_l : IsLittleOP P (fun n ω ↦
      √(n : ℝ) * (2⁻¹ * (a ^ 2 * (fp n ω).2.1 / Real.exp (fp n ω).2.2.1))) := by
    have hσθ_big : IsBigOP P (fun n ω ↦ (n : ℝ) * (fp n ω).2.1) :=
      isBigOP_of_isLittleOP_sub_const
        (linear_vl_rescaled_sigmaTheta_tendsto ha hs_θ hs_lam hindep hlaw hfp)
    have hprod := ((hinv_sqrt.const_mul (2⁻¹ * a ^ 2)).mul_isBigOP hσθ_big).mul_isBigOP
      hexp_inv_big
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    funext ω
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    calc 2⁻¹ * a ^ 2 * (√(n : ℝ))⁻¹ * ((n : ℝ) * (fp n ω).2.1) *
          (Real.exp (fp n ω).2.2.1)⁻¹
        = 2⁻¹ * a ^ 2 * (√(n : ℝ))⁻¹ * ((√(n : ℝ) * √(n : ℝ)) * (fp n ω).2.1) *
          (Real.exp (fp n ω).2.2.1)⁻¹ := by rw [hsq]
      _ = √(n : ℝ) * (2⁻¹ * (a ^ 2 * (fp n ω).2.1 / Real.exp (fp n ω).2.2.1)) := by
          field_simp [(Real.sqrt_pos.mpr hn_pos).ne', (Real.exp_pos (fp n ω).2.2.1).ne']
  have hvec := isLittleOP_toLp_fin2 (h_curv_θ.add h_prior_θ) (h_curv_l.sub h_prior_l)
  refine hvec.congr' (Eventually.of_forall fun n ↦ ?_)
  funext ω
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, PiLp.smul_apply, smul_eq_mul, linearVLRemainder_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
    ring

/-- Approximate $Z$-estimator rate $\sqrt{n} \Psi^{(n)}(\mu_\theta^{(n)}, \mu_\lambda^{(n)}) =
o_P(1)$ at any fixed point sequence of $F_n$ (Eq. L1761, L1780). -/
theorem linear_vl_sqrt_sampleScore_isLittleOP (ha : a ≠ 0) (hs_θ : 0 < s_θ) (hs_lam : 0 < s_lam)
    (hindep : iIndepFun y P)
    (hlaw : ∀ i, HasLaw (y i) (gaussianReal (a * θ₀) (Real.exp lam₀).toNNReal) P)
    (hfp : ∀ n, 1 ≤ n → ∀ ω,
      IsLinearVLFixedPoint a m_θ s_θ m_lam s_lam n (fun i ↦ y i ω) (fp n ω)) :
    IsLittleOP P (fun n ω ↦ √(n : ℝ) •
      linearSampleScore a n (fun i ↦ y i ω) (WithLp.toLp 2 ![(fp n ω).1, (fp n ω).2.2.1])) := by
  have hrem := (linear_vl_sqrt_remainder_isLittleOP ha hs_θ hs_lam hindep hlaw hfp).neg
  refine hrem.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  funext ω
  have h0 := linearSampleScore_add_remainder_eq_zero hs_θ hs_lam hn (hfp n hn ω)
  rw [eq_neg_of_add_eq_zero_left h0, smul_neg]

private lemma abs_exp_neg_sub_le {l l₀ : ℝ} (hl : |l - l₀| ≤ 1) :
    |Real.exp (-l) - Real.exp (-l₀)| ≤ Real.exp (1 - l₀) * |l - l₀| := by
  have h1 : |-l - -l₀| = |l - l₀| := by rw [show -l - -l₀ = -(l - l₀) by ring, abs_neg]
  have hlo : -l ≤ 1 - l₀ := by linarith [(abs_le.mp hl).1]
  have hl₀ : -l₀ ≤ 1 - l₀ := by linarith
  rcases lt_trichotomy (-l) (-l₀) with hlt | heq | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hlt
      (fun t _ ↦ Real.continuous_exp.continuousAt.continuousWithinAt)
      (fun t _ ↦ Real.hasDerivAt_exp t)
    have hdiff : Real.exp (-l₀) - Real.exp (-l) = Real.exp c * (-l₀ - -l) := by
      rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hslope; exact hslope.symm
    have hexp_le : Real.exp c ≤ Real.exp (1 - l₀) := Real.exp_le_exp.mpr (hc.2.le.trans hl₀)
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (Real.exp_lt_exp.mpr hlt)), hdiff, ← h1,
      abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]
    exact mul_le_mul_of_nonneg_right hexp_le (sub_pos.mpr hlt).le
  · rw [heq, sub_self, abs_zero]
    positivity
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hgt
      (fun t _ ↦ Real.continuous_exp.continuousAt.continuousWithinAt)
      (fun t _ ↦ Real.hasDerivAt_exp t)
    have hdiff : Real.exp (-l) - Real.exp (-l₀) = Real.exp c * (-l - -l₀) := by
      rw [eq_div_iff (sub_pos.mpr hgt).ne'] at hslope; exact hslope.symm
    have hexp_le : Real.exp c ≤ Real.exp (1 - l₀) := Real.exp_le_exp.mpr (hc.2.le.trans hlo)
    rw [abs_of_pos (sub_pos.mpr (Real.exp_lt_exp.mpr hgt)), hdiff, ← h1,
      abs_of_pos (sub_pos.mpr hgt)]
    exact mul_le_mul_of_nonneg_right hexp_le (sub_pos.mpr hgt).le

private lemma score_centered_diff_norm_le {a θ₀ lam₀ : ℝ} {n : ℕ} (hn : 1 ≤ n) (y : ℕ → ℝ)
    {v : EuclideanSpace ℝ (Fin 2)}
    (hv : ‖v - WithLp.toLp 2 ![θ₀, lam₀]‖ ≤ 1) :
    let v₀ := WithLp.toLp 2 ![θ₀, lam₀]
    let d₁ := (∑ i ∈ Finset.range n, y i) / (n : ℝ) - a * θ₀
    let d₂ := (∑ i ∈ Finset.range n, (y i) ^ 2) / (n : ℝ) - ((a * θ₀) ^ 2 + Real.exp lam₀)
    let C := (|a| * Real.exp (1 - lam₀) + |a| * Real.exp (-lam₀) +
      |a| * (|θ₀| + 1) * Real.exp (1 - lam₀) + 2⁻¹ * Real.exp (1 - lam₀))
    ‖(linearSampleScore a n y v - linearPopScore a θ₀ lam₀ v) -
      (linearSampleScore a n y v₀ - linearPopScore a θ₀ lam₀ v₀)‖ ≤
      C * (|d₁| + |d₂|) * ‖v - v₀‖ := by
  intro v₀ d₁ d₂ C
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hv0_le : |v 0 - θ₀| ≤ ‖v - v₀‖ := by
    simpa [v₀, PiLp.sub_apply] using PiLp.norm_apply_le (v - v₀) (0 : Fin 2)
  have hv1_le : |v 1 - lam₀| ≤ ‖v - v₀‖ := by
    simpa [v₀, PiLp.sub_apply] using PiLp.norm_apply_le (v - v₀) (1 : Fin 2)
  have hv0_bd : |v 0| ≤ |θ₀| + 1 := by
    have htri := abs_add_le (v 0 - θ₀) θ₀
    rw [sub_add_cancel] at htri
    linarith [hv0_le.trans hv]
  have hexp_lip : |Real.exp (-v 1) - Real.exp (-lam₀)| ≤ Real.exp (1 - lam₀) * ‖v - v₀‖ :=
    (abs_exp_neg_sub_le (hv1_le.trans hv)).trans
      (mul_le_mul_of_nonneg_left hv1_le (Real.exp_pos _).le)
  let Δ : EuclideanSpace ℝ (Fin 2) :=
    (linearSampleScore a n y v - linearPopScore a θ₀ lam₀ v) -
      (linearSampleScore a n y v₀ - linearPopScore a θ₀ lam₀ v₀)
  have hΔ0 : Δ 0 = a * (Real.exp (-v 1) - Real.exp (-lam₀)) * d₁ := by
    simp only [Δ, v₀, PiLp.sub_apply, linearSampleScore_apply_zero, linearPopScore_apply_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hsum (t l : ℝ) :
        (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, a * (y i - a * t) / Real.exp l) -
          a ^ 2 * (θ₀ - t) / Real.exp l = a * Real.exp (-l) * d₁ := by
      rw [← Finset.sum_div]
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, Real.exp_neg, d₁]
      field_simp [hn_pos.ne', (Real.exp_pos l).ne']
      ring
    rw [hsum (v 0) (v 1), hsum θ₀ lam₀]
    ring
  have hΔ1 : Δ 1 = 2⁻¹ * (Real.exp (-v 1) - Real.exp (-lam₀)) * d₂ -
      a * (v 0 - θ₀) * Real.exp (-lam₀) * d₁ -
      a * v 0 * (Real.exp (-v 1) - Real.exp (-lam₀)) * d₁ := by
    simp only [Δ, v₀, PiLp.sub_apply, linearSampleScore_apply_one, linearPopScore_apply_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hsum (t l : ℝ) :
        (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, 2⁻¹ * ((y i - a * t) ^ 2 / Real.exp l - 1)) -
          2⁻¹ * ((Real.exp lam₀ + (a * (θ₀ - t)) ^ 2) / Real.exp l - 1) =
          Real.exp (-l) * (2⁻¹ * d₂ - a * t * d₁) := by
      have hid := residualSqMean_sub_identity a θ₀ lam₀ t n hn y
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, Real.exp_neg]
      have h1 : (n : ℝ)⁻¹ * (2⁻¹ * ((∑ i ∈ Finset.range n, (y i - a * t) ^ 2) / Real.exp l)) -
          (n : ℝ)⁻¹ * ((n : ℝ) * 2⁻¹) -
          (2⁻¹ * ((Real.exp lam₀ + (a * θ₀ - a * t) ^ 2) / Real.exp l) - 2⁻¹) =
          (Real.exp l)⁻¹ * 2⁻¹ * ((∑ i ∈ Finset.range n, (y i - a * t) ^ 2) / (n : ℝ) -
            (Real.exp lam₀ + (a * (θ₀ - t)) ^ 2)) := by
        field_simp [hn_pos.ne', (Real.exp_pos l).ne']; ring
      rw [h1, hid]
      dsimp only [d₁, d₂]
      ring
    rw [hsum (v 0) (v 1), hsum θ₀ lam₀]
    ring
  have hbd0 : |Δ 0| ≤ |a| * Real.exp (1 - lam₀) * |d₁| * ‖v - v₀‖ := by
    rw [hΔ0, abs_mul, abs_mul]
    calc |a| * |Real.exp (-v 1) - Real.exp (-lam₀)| * |d₁|
        ≤ |a| * (Real.exp (1 - lam₀) * ‖v - v₀‖) * |d₁| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp_lip (abs_nonneg a)) (abs_nonneg d₁)
      _ = |a| * Real.exp (1 - lam₀) * |d₁| * ‖v - v₀‖ := by ring
  have hbd1 : |Δ 1| ≤ 2⁻¹ * Real.exp (1 - lam₀) * |d₂| * ‖v - v₀‖ +
      |a| * Real.exp (-lam₀) * |d₁| * ‖v - v₀‖ +
      |a| * (|θ₀| + 1) * Real.exp (1 - lam₀) * |d₁| * ‖v - v₀‖ := by
    rw [hΔ1]
    have ht1 : |2⁻¹ * (Real.exp (-v 1) - Real.exp (-lam₀)) * d₂| ≤
        2⁻¹ * Real.exp (1 - lam₀) * |d₂| * ‖v - v₀‖ := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2⁻¹)]
      calc 2⁻¹ * |Real.exp (-v 1) - Real.exp (-lam₀)| * |d₂|
          ≤ 2⁻¹ * (Real.exp (1 - lam₀) * ‖v - v₀‖) * |d₂| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp_lip (by positivity)) (abs_nonneg d₂)
        _ = 2⁻¹ * Real.exp (1 - lam₀) * |d₂| * ‖v - v₀‖ := by ring
    have ht2 : |a * (v 0 - θ₀) * Real.exp (-lam₀) * d₁| ≤
        |a| * Real.exp (-lam₀) * |d₁| * ‖v - v₀‖ := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc |a| * |v 0 - θ₀| * Real.exp (-lam₀) * |d₁|
          ≤ |a| * ‖v - v₀‖ * Real.exp (-lam₀) * |d₁| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hv0_le (abs_nonneg a)) (Real.exp_pos _).le) (abs_nonneg d₁)
        _ = |a| * Real.exp (-lam₀) * |d₁| * ‖v - v₀‖ := by ring
    have ht3 : |a * v 0 * (Real.exp (-v 1) - Real.exp (-lam₀)) * d₁| ≤
        |a| * (|θ₀| + 1) * Real.exp (1 - lam₀) * |d₁| * ‖v - v₀‖ := by
      rw [abs_mul, abs_mul, abs_mul]
      have hm1 : |a| * |v 0| ≤ |a| * (|θ₀| + 1) :=
        mul_le_mul_of_nonneg_left hv0_bd (abs_nonneg a)
      have hm2 : |a| * |v 0| * |Real.exp (-v 1) - Real.exp (-lam₀)| ≤
          |a| * (|θ₀| + 1) * (Real.exp (1 - lam₀) * ‖v - v₀‖) :=
        mul_le_mul hm1 hexp_lip (abs_nonneg _) (by positivity)
      calc |a| * |v 0| * |Real.exp (-v 1) - Real.exp (-lam₀)| * |d₁|
          ≤ |a| * (|θ₀| + 1) * (Real.exp (1 - lam₀) * ‖v - v₀‖) * |d₁| :=
            mul_le_mul_of_nonneg_right hm2 (abs_nonneg d₁)
        _ = |a| * (|θ₀| + 1) * Real.exp (1 - lam₀) * |d₁| * ‖v - v₀‖ := by ring
    have htri1 := abs_sub (2⁻¹ * (Real.exp (-v 1) - Real.exp (-lam₀)) * d₂ -
        a * (v 0 - θ₀) * Real.exp (-lam₀) * d₁)
      (a * v 0 * (Real.exp (-v 1) - Real.exp (-lam₀)) * d₁)
    have htri2 := abs_sub (2⁻¹ * (Real.exp (-v 1) - Real.exp (-lam₀)) * d₂)
      (a * (v 0 - θ₀) * Real.exp (-lam₀) * d₁)
    linarith
  have hnorm_le : ‖Δ‖ ≤ |Δ 0| + |Δ 1| := by
    have hsq : ‖Δ‖ ^ 2 ≤ (|Δ 0| + |Δ 1|) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs]
      nlinarith [abs_nonneg (Δ 0), abs_nonneg (Δ 1)]
    nlinarith [norm_nonneg Δ, abs_nonneg (Δ 0), abs_nonneg (Δ 1)]
  have hsum_le : |Δ 0| + |Δ 1| ≤ C * (|d₁| + |d₂|) * ‖v - v₀‖ := by
    have hexp1 : 0 ≤ Real.exp (1 - lam₀) := (Real.exp_pos _).le
    have hexp0 : 0 ≤ Real.exp (-lam₀) := (Real.exp_pos _).le
    have hvn : 0 ≤ ‖v - v₀‖ := norm_nonneg _
    have hd1_nn : 0 ≤ |d₁| := abs_nonneg _
    have hd2_nn : 0 ≤ |d₂| := abs_nonneg _
    have ha_nn : 0 ≤ |a| := abs_nonneg _
    have hθ_nn : 0 ≤ |θ₀| + 1 := by positivity
    dsimp only [C]
    nlinarith [hbd0, hbd1, mul_nonneg (mul_nonneg ha_nn hexp1) (mul_nonneg hd2_nn hvn),
      mul_nonneg (mul_nonneg ha_nn hexp0) (mul_nonneg hd2_nn hvn),
      mul_nonneg (mul_nonneg (mul_nonneg ha_nn hθ_nn) hexp1) (mul_nonneg hd2_nn hvn),
      mul_nonneg hexp1 (mul_nonneg hd1_nn hvn)]
  exact hnorm_le.trans hsum_le

/-- Shrinking-neighborhood stochastic equicontinuity of `linearSampleScore` (L1780): for any
estimator sequence $\hat{\theta}_n \xrightarrow{\mathbb{P}} (\theta_0, \lambda_0)$,
$\|(\Psi^{(n)}(\hat{\theta}_n) - \Psi(\hat{\theta}_n)) - (\Psi^{(n)}(\theta_0, \lambda_0) -
\Psi(\theta_0, \lambda_0))\| = o_P(n^{-1/2} + \|\hat{\theta}_n - (\theta_0, \lambda_0)\|)$. -/
theorem linearSampleScore_stochastic_equicontinuity
    (hindep : iIndepFun y P)
    (hlaw : ∀ i, HasLaw (y i) (gaussianReal (a * θ₀) (Real.exp lam₀).toNNReal) P)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hθ_cons : IsLittleOP P (fun n ω ↦ θ_hat n ω - WithLp.toLp 2 ![θ₀, lam₀]))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real
      {ω | ε * ((√(n : ℝ))⁻¹ + ‖θ_hat n ω - WithLp.toLp 2 ![θ₀, lam₀]‖) ≤
        ‖(linearSampleScore a n (fun i ↦ y i ω) (θ_hat n ω) -
            linearPopScore a θ₀ lam₀ (θ_hat n ω)) -
          (linearSampleScore a n (fun i ↦ y i ω) (WithLp.toLp 2 ![θ₀, lam₀]) -
            linearPopScore a θ₀ lam₀ (WithLp.toLp 2 ![θ₀, lam₀]))‖})
      atTop (𝓝 0) := by
  let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![θ₀, lam₀]
  let d₁ : ℕ → Ω → ℝ := fun n ω ↦ (∑ i ∈ Finset.range n, y i ω) / (n : ℝ) - a * θ₀
  let d₂ : ℕ → Ω → ℝ := fun n ω ↦
    (∑ i ∈ Finset.range n, (y i ω) ^ 2) / (n : ℝ) - ((a * θ₀) ^ 2 + Real.exp lam₀)
  set C : ℝ := |a| * Real.exp (1 - lam₀) + |a| * Real.exp (-lam₀) +
    |a| * (|θ₀| + 1) * Real.exp (1 - lam₀) + 2⁻¹ * Real.exp (1 - lam₀)
  have hC_pos : 0 < C := by
    have : 0 < 2⁻¹ * Real.exp (1 - lam₀) := by positivity
    have : 0 ≤ |a| * Real.exp (1 - lam₀) + |a| * Real.exp (-lam₀) +
        |a| * (|θ₀| + 1) * Real.exp (1 - lam₀) := by positivity
    dsimp [C]; linarith
  have hd_op : IsLittleOP P (fun n ω ↦ |d₁ n ω| + |d₂ n ω|) := by
    have h1 : IsLittleOP P (fun n ω ↦ |d₁ n ω|) :=
      isLittleOP_of_norm_le (linear_sampleMean_isLittleOP hindep hlaw)
        (Eventually.of_forall fun _ _ ↦ by dsimp only [d₁]; simp)
    have h2 : IsLittleOP P (fun n ω ↦ |d₂ n ω|) :=
      isLittleOP_of_norm_le (linear_sampleSqMean_isLittleOP hindep hlaw)
        (Eventually.of_forall fun _ _ ↦ by dsimp only [d₂]; simp)
    exact h1.add h2
  have hη : 0 < ε / C := div_pos hε hC_pos
  have hsum_tend : Tendsto (fun n : ℕ ↦
      P.real {ω | (1 : ℝ) ≤ ‖θ_hat n ω - v₀‖} +
        P.real {ω | ε / C ≤ ‖|d₁ n ω| + |d₂ n ω|‖}) atTop (𝓝 0) := by
    simpa using (hθ_cons 1 zero_lt_one).add (hd_op (ε / C) hη)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsum_tend
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hsub : {ω : Ω | ε * ((√(n : ℝ))⁻¹ + ‖θ_hat n ω - v₀‖) ≤
      ‖(linearSampleScore a n (fun i ↦ y i ω) (θ_hat n ω) -
          linearPopScore a θ₀ lam₀ (θ_hat n ω)) -
        (linearSampleScore a n (fun i ↦ y i ω) v₀ -
          linearPopScore a θ₀ lam₀ v₀)‖} ⊆
      {ω | (1 : ℝ) ≤ ‖θ_hat n ω - v₀‖} ∪ {ω | ε / C ≤ ‖|d₁ n ω| + |d₂ n ω|‖} := by
    intro ω hω
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
    by_contra! hgood
    obtain ⟨hθ_lt, hd_lt⟩ := hgood
    rw [Real.norm_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))] at hd_lt
    have hlip := score_centered_diff_norm_le (a := a) (θ₀ := θ₀) (lam₀ := lam₀)
      hn (fun i ↦ y i ω) hθ_lt.le
    change ‖(linearSampleScore a n (fun i ↦ y i ω) (θ_hat n ω) -
        linearPopScore a θ₀ lam₀ (θ_hat n ω)) -
      (linearSampleScore a n (fun i ↦ y i ω) v₀ -
        linearPopScore a θ₀ lam₀ v₀)‖ ≤ C * (|d₁ n ω| + |d₂ n ω|) * ‖θ_hat n ω - v₀‖ at hlip
    have hC_mul : C * (|d₁ n ω| + |d₂ n ω|) < ε := by
      have := mul_lt_mul_of_pos_left hd_lt hC_pos
      rwa [mul_div_cancel₀ ε hC_pos.ne'] at this
    have hprod_le : C * (|d₁ n ω| + |d₂ n ω|) * ‖θ_hat n ω - v₀‖ ≤ ε * ‖θ_hat n ω - v₀‖ :=
      mul_le_mul_of_nonneg_right hC_mul.le (norm_nonneg _)
    have hinv_pos : 0 < (√(n : ℝ))⁻¹ :=
      inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))
    have hstrict : ε * ‖θ_hat n ω - v₀‖ < ε * ((√(n : ℝ))⁻¹ + ‖θ_hat n ω - v₀‖) := by
      nlinarith
    linarith
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- Multivariate central limit theorem for the linear-model sample score at $(\theta_0, \lambda_0)$:
$\sqrt{n} \Psi^{(n)}(\theta_0, \lambda_0) \xrightarrow{d}
\mathcal{N}(0, \mathcal{I}(\theta_0, \lambda_0))$. -/
theorem tendstoInDistribution_sqrt_linearSampleScore
    (hindep : iIndepFun y P)
    (hlaw : ∀ i, HasLaw (y i) (gaussianReal (a * θ₀) (Real.exp lam₀).toNNReal) P) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦
        √(n : ℝ) • linearSampleScore a n (fun i ↦ y i ω) (WithLp.toLp 2 ![θ₀, lam₀]))
      atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (fun _ ↦ P)
      (multivariateGaussian 0 (linearFisherInfo a lam₀)) := by
  let S : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun i ω ↦ linearScore a θ₀ lam₀ (y i ω)
  have hs_meas : Measurable (linearScore a θ₀ lam₀) := by
    rw [show linearScore a θ₀ lam₀ = fun z ↦ WithLp.toLp 2
        ![a * (z - a * θ₀) / Real.exp lam₀, 2⁻¹ * ((z - a * θ₀) ^ 2 / Real.exp lam₀ - 1)] from
      funext (linearScore_def a θ₀ lam₀)]
    refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun j ↦ ?_)
    fin_cases j
    · exact ((measurable_id.sub measurable_const).const_mul a).div_const _
    · exact (((measurable_id.sub measurable_const).pow_const 2 |>.div_const _).sub
        measurable_const).const_mul _
  have hS_indep : iIndepFun S P := hindep.comp (fun _ ↦ linearScore a θ₀ lam₀) (fun _ ↦ hs_meas)
  have hS_ident (k : ℕ) : IdentDistrib (S k) (S 0) P P :=
    ((hlaw k).identDistrib (hlaw 0)).comp hs_meas
  have hS_Lp : MemLp (S 0) 2 P :=
    (hlaw 0).memLp_comp (memLp_two_linearScore a θ₀ lam₀)
  have hmap_S0 : P.map (S 0) =
      (gaussianReal (a * θ₀) (Real.exp lam₀).toNNReal).map (linearScore a θ₀ lam₀) := by
    change P.map (linearScore a θ₀ lam₀ ∘ y 0) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hs_meas.aemeasurable (hlaw 0).aemeasurable,
      (hlaw 0).map_eq]
  have hcov : TauCeti.covMatrix (P.map (S 0)) = linearFisherInfo a lam₀ := by
    rw [hmap_S0, covMatrix_map_linearScore_gaussianReal]
  have hmean : ∫ ω', S 0 ω' ∂P = 0 := by
    have h1 : ∫ ω', S 0 ω' ∂P = ∫ x, id x ∂(P.map (S 0)) :=
      (integral_map (hS_Lp.aestronglyMeasurable.aemeasurable) aestronglyMeasurable_id).symm
    have h2 : ∫ x, id x ∂(gaussianReal (a * θ₀) (Real.exp lam₀).toNNReal).map
        (linearScore a θ₀ lam₀) =
        ∫ y, linearScore a θ₀ lam₀ y ∂gaussianReal (a * θ₀) (Real.exp lam₀).toNNReal :=
      integral_map (memLp_two_linearScore a θ₀ lam₀).aestronglyMeasurable.aemeasurable
        aestronglyMeasurable_id
    rw [h1, hmap_S0, h2, integral_linearScore_gaussianReal]
  have hclt := tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
    (X := S) (P' := multivariateGaussian 0 (linearFisherInfo a lam₀)) (Z := id)
    hS_indep hS_ident hS_Lp (hcov.symm ▸ HasLaw.id)
  have heq : (fun (n : ℕ) ω ↦
      √(n : ℝ) • linearSampleScore a n (fun i ↦ y i ω) (WithLp.toLp 2 ![θ₀, lam₀])) =
      fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ •
        (∑ k ∈ Finset.range n, S k ω - (n : ℝ) • ∫ ω', S 0 ω' ∂P) := by
    ext n ω j
    rw [hmean, smul_zero, sub_zero, linearSampleScore_def, smul_smul]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    by_cases hn : n = 0
    · subst hn; simp
    · have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hmul : √(n : ℝ) * (n : ℝ)⁻¹ = (√(n : ℝ))⁻¹ :=
        calc √(n : ℝ) * (n : ℝ)⁻¹ = √(n : ℝ) * (√(n : ℝ) * √(n : ℝ))⁻¹ := by
              rw [Real.mul_self_sqrt hpos.le]
          _ = (√(n : ℝ))⁻¹ := by field_simp [(Real.sqrt_pos.mpr hpos).ne']
      rw [hmul]
  rwa [heq]

/-- **Bahadur Linearization of Variational Laplace Means** (underlying `prop:asymptoticefficiency`
and `variationconvergence`, L937–940, L1780–1823): at any fixed point sequence of $F_n$,
$\sqrt{n}((\mu_\theta^{(n)}, \mu_\lambda^{(n)}) - (\theta_0, \lambda_0)) -
\mathcal{I}(\theta_0, \lambda_0)^{-1} \sqrt{n} \Psi^{(n)}(\theta_0, \lambda_0) = o_P(1)$. -/
theorem linear_vl_bahadur_representation (ha : a ≠ 0) (hs_θ : 0 < s_θ) (hs_lam : 0 < s_lam)
    (hindep : iIndepFun y P)
    (hlaw : ∀ i, HasLaw (y i) (gaussianReal (a * θ₀) (Real.exp lam₀).toNNReal) P)
    (hfp : ∀ n, 1 ≤ n → ∀ ω,
      IsLinearVLFixedPoint a m_θ s_θ m_lam s_lam n (fun i ↦ y i ω) (fp n ω)) :
    IsLittleOP P (fun n ω ↦
      √(n : ℝ) • (WithLp.toLp 2 ![(fp n ω).1, (fp n ω).2.2.1] - WithLp.toLp 2 ![θ₀, lam₀]) -
        (linearFisherInfoInv a lam₀).toEuclideanLin
          (√(n : ℝ) • linearSampleScore a n (fun i ↦ y i ω) (WithLp.toLp 2 ![θ₀, lam₀]))) := by
  let θ_true : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![θ₀, lam₀]
  let θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun n ω ↦
    WithLp.toLp 2 ![(fp n ω).1, (fp n ω).2.2.1]
  have hI_pd := posDef_linearFisherInfo ha lam₀
  have hI_det : (linearFisherInfo a lam₀).det ≠ 0 := hI_pd.det_pos.ne'
  let V_cle := (linearFisherInfo a lam₀).toEuclideanCLE hI_det
  have hr : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hΦ_deriv : HasFDerivAt (fun v ↦ -linearPopScore a θ₀ lam₀ v)
      (V_cle : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) θ_true := by
    have hneg := (hasFDerivAt_linearPopScore a θ₀ lam₀).neg
    rw [← map_neg, neg_neg] at hneg
    dsimp only [V_cle]
    rwa [Matrix.coe_toEuclideanCLE]
  have hθ_cons : IsLittleOP P (fun n ω ↦ θ_hat n ω - θ_true) := by
    have hvec := isLittleOP_toLp_fin2
      (linear_vl_muTheta_consistent ha hs_θ hs_lam hindep hlaw hfp)
      (linear_vl_muLambda_consistent ha hs_θ hs_lam hindep hlaw hfp)
    refine hvec.congr' (Eventually.of_forall fun n ↦ ?_)
    funext ω; ext i; fin_cases i <;> rfl
  have hZ_approx := linear_vl_sqrt_sampleScore_isLittleOP ha hs_θ hs_lam hindep hlaw hfp
  have hclt_pos := tendstoInDistribution_sqrt_linearSampleScore hindep hlaw
  have hclt_neg : TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) • (-linearSampleScore a n (fun i ↦ y i ω) θ_true))
      atTop (fun z : EuclideanSpace ℝ (Fin 2) ↦ -z) (fun _ ↦ P)
      (multivariateGaussian 0 (linearFisherInfo a lam₀)) := by
    dsimp only [θ_true]
    simpa only [Function.comp_def, id_eq, smul_neg] using
      hclt_pos.continuous_comp continuous_neg
  rw [isLittleOP_iff]
  intro ε hε
  have hbah := tendsto_bahadur_representation_of_zEstimator
    (Ψ := fun v ↦ -linearPopScore a θ₀ lam₀ v)
    (Ψ_est := fun n ω v ↦ -linearSampleScore a n (fun i ↦ y i ω) v)
    (V := V_cle) (θ_hat := θ_hat) (θ₀ := θ_true)
    hr (by simp [θ_true]) hΦ_deriv hθ_cons
    (fun c hc ↦ by simpa only [smul_neg, norm_neg] using hZ_approx c hc)
    (fun c hc ↦ by
      refine (linearSampleScore_stochastic_equicontinuity hindep hlaw hθ_cons c hc).congr fun n ↦ ?_
      congr 1; ext ω; simp only [Set.mem_ofPred_eq]
      have hdiff : (-linearSampleScore a n (fun i ↦ y i ω) (θ_hat n ω) -
          -linearPopScore a θ₀ lam₀ (θ_hat n ω)) -
          (-linearSampleScore a n (fun i ↦ y i ω) θ_true - -linearPopScore a θ₀ lam₀ θ_true) =
          -((linearSampleScore a n (fun i ↦ y i ω) (θ_hat n ω) -
            linearPopScore a θ₀ lam₀ (θ_hat n ω)) -
          (linearSampleScore a n (fun i ↦ y i ω) θ_true -
            linearPopScore a θ₀ lam₀ θ_true)) := by abel
      rw [hdiff, norm_neg])
    hclt_neg hε
  refine hbah.congr fun n ↦ ?_
  congr 1; ext ω
  simp only [Set.mem_ofPred_eq]
  have hsymm : V_cle.symm (√(n : ℝ) • (-linearSampleScore a n (fun i ↦ y i ω) θ_true)) =
      -(linearFisherInfoInv a lam₀).toEuclideanLin
        (√(n : ℝ) • linearSampleScore a n (fun i ↦ y i ω) θ_true) := by
    dsimp only [V_cle]
    rw [smul_neg, map_neg, Matrix.toEuclideanCLE_symm_apply, inv_linearFisherInfo ha lam₀]
  rw [hsymm, ← sub_eq_add_neg]

/-- **Proposition `prop:asymptoticefficiency` (L937–940, proof L1747–1847)**: for i.i.d.
observations $y_i \sim \mathcal{N}(a \theta_0, e^{\lambda_0})$ with $a \ne 0$, $s_\theta > 0$,
and $s_\lambda > 0$, any measurable sequence of Variational Laplace fixed points satisfies
$\sqrt{n}((\mu_\theta^{(n)}, \mu_\lambda^{(n)}) - (\theta_0, \lambda_0)) \xrightarrow{d} G \sim
\mathcal{N}(0, \mathcal{I}(\theta_0, \lambda_0)^{-1})$. -/
theorem prop_asymptotic_efficiency_linear {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {G : Ω' → EuclideanSpace ℝ (Fin 2)}
    (ha : a ≠ 0) (hs_θ : 0 < s_θ) (hs_lam : 0 < s_lam)
    (hindep : iIndepFun y P)
    (hlaw : ∀ i, HasLaw (y i) (gaussianReal (a * θ₀) (Real.exp lam₀).toNNReal) P)
    (hfp : ∀ n, 1 ≤ n → ∀ ω,
      IsLinearVLFixedPoint a m_θ s_θ m_lam s_lam n (fun i ↦ y i ω) (fp n ω))
    (hmeas : ∀ n, AEMeasurable (fun ω ↦ WithLp.toLp 2 ![(fp n ω).1, (fp n ω).2.2.1]) P)
    (hG : HasLaw G (multivariateGaussian 0 (linearFisherInfoInv a lam₀)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) • (WithLp.toLp 2 ![(fp n ω).1, (fp n ω).2.2.1] -
        WithLp.toLp 2 ![θ₀, lam₀]))
      atTop G (fun _ ↦ P) P' := by
  let θ_true : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![θ₀, lam₀]
  let θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun n ω ↦
    WithLp.toLp 2 ![(fp n ω).1, (fp n ω).2.2.1]
  have hI_pd := posDef_linearFisherInfo ha lam₀
  have hr : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hΦ_deriv : HasFDerivAt (fun v ↦ -linearPopScore a θ₀ lam₀ v)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (linearFisherInfo a lam₀)) θ_true := by
    have hneg := (hasFDerivAt_linearPopScore a θ₀ lam₀).neg
    rwa [← map_neg, neg_neg] at hneg
  have hθ_cons : IsLittleOP P (fun n ω ↦ θ_hat n ω - θ_true) := by
    have hvec := isLittleOP_toLp_fin2
      (linear_vl_muTheta_consistent ha hs_θ hs_lam hindep hlaw hfp)
      (linear_vl_muLambda_consistent ha hs_θ hs_lam hindep hlaw hfp)
    refine hvec.congr' (Eventually.of_forall fun n ↦ ?_)
    funext ω; ext i; fin_cases i <;> rfl
  have hZ_approx := linear_vl_sqrt_sampleScore_isLittleOP ha hs_θ hs_lam hindep hlaw hfp
  have hclt_pos := tendstoInDistribution_sqrt_linearSampleScore hindep hlaw
  have hclt_neg : TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) • (-linearSampleScore a n (fun i ↦ y i ω) θ_true))
      atTop (fun z : EuclideanSpace ℝ (Fin 2) ↦ -z) (fun _ ↦ P)
      (multivariateGaussian 0 (linearFisherInfo a lam₀)) := by
    dsimp only [θ_true]
    simpa only [Function.comp_def, id_eq, smul_neg] using
      hclt_pos.continuous_comp continuous_neg
  have hZ_neg_law : HasLaw (fun z : EuclideanSpace ℝ (Fin 2) ↦ -z)
      (multivariateGaussian 0 (linearFisherInfo a lam₀))
      (multivariateGaussian 0 (linearFisherInfo a lam₀)) := by
    refine ⟨continuous_neg.measurable.aemeasurable, ?_⟩
    have hfun : (fun z : EuclideanSpace ℝ (Fin 2) ↦ -z) =
        fun x ↦ (-1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin x + 0 := by ext x k; simp
    rw [hfun, TauCeti.Probability.map_affine_multivariateGaussian 0 hI_pd.posSemidef (-1) 0]
    simp
  have hG' : HasLaw G (multivariateGaussian 0 (linearFisherInfo a lam₀)⁻¹) P' := by
    rwa [inv_linearFisherInfo ha lam₀]
  refine tendstoInDistribution_information_equality_multivariateGaussian
    (Ψ := fun v ↦ -linearPopScore a θ₀ lam₀ v)
    (Ψ_est := fun n ω v ↦ -linearSampleScore a n (fun i ↦ y i ω) v)
    hI_pd hr (by simp) hΦ_deriv hmeas hθ_cons
    (fun c hc ↦ by simpa only [smul_neg, norm_neg] using hZ_approx c hc)
    (fun c hc ↦ by
      refine (linearSampleScore_stochastic_equicontinuity hindep hlaw hθ_cons c hc).congr fun n ↦ ?_
      congr 1; ext ω; simp only [Set.mem_ofPred_eq]
      have hdiff : (-linearSampleScore a n (fun i ↦ y i ω) (θ_hat n ω) -
          -linearPopScore a θ₀ lam₀ (θ_hat n ω)) -
          (-linearSampleScore a n (fun i ↦ y i ω) θ_true - -linearPopScore a θ₀ lam₀ θ_true) =
          -((linearSampleScore a n (fun i ↦ y i ω) (θ_hat n ω) -
            linearPopScore a θ₀ lam₀ (θ_hat n ω)) -
          (linearSampleScore a n (fun i ↦ y i ω) θ_true -
            linearPopScore a θ₀ lam₀ θ_true)) := by abel
      rw [hdiff, norm_neg])
    hclt_neg hZ_neg_law hG'

end ProbabilisticEfficiency

end AsymptoticEfficiency

end Papers.arxiv_2507_17697
