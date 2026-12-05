module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiliang Deng, Zhiyuan Wang, Xiaomei Yang,
   Xiaofei Guan, "A novel viewpoint for Bayesian inversion based on the Poisson point process",
   arXiv:2510.05994, https://arxiv.org/abs/2510.05994. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_05994/README.md.
-/

public import Papers.arxiv_2510_05994.PointProcess
public import Papers.arxiv_2510_05994.BayesianPosterior
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Numerical Examples, Intended-Domain Non-Vacuity, and Errata Counterexamples

Formalization of the four model inverse problems in Section 5 of Deng, Wang, Yang, and Guan
(*A novel viewpoint for Bayesian inversion based on the Poisson point process*,
`arXiv:2510.05994`, `Poisson_v1.tex`, lines 609–827), together with a joint intended-domain
non-vacuity witness for the convergence theory of Section 3 and explicit counterexamples
documenting the three statement discrepancies in Section 3.

## Main declarations

* `Papers.arxiv_2510_05994.standardNormal2D`: standard bivariate Gaussian prior
  $\mathcal{N}(0, I_2)$ on `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2510_05994.unimodalEllipticSolution`,
  `Papers.arxiv_2510_05994.unimodalEllipticSolution_bc_zero`,
  `Papers.arxiv_2510_05994.unimodalEllipticSolution_bc_one`,
  `Papers.arxiv_2510_05994.unimodalEllipticSolution_ode`,
  `Papers.arxiv_2510_05994.unimodalEllipticForward`,
  `Papers.arxiv_2510_05994.isStuartPotential_unimodalEllipticMisfit`, and
  `Papers.arxiv_2510_05994.unimodalElliptic_posterior_wellPosed`: Section 5.1 two-dimensional
  unimodal elliptic inverse problem, boundary-value verification, Stuart regularity, and
  posterior well-posedness under $\mathcal{N}(0, I_2)$.
* `Papers.arxiv_2510_05994.bimodalForward`,
  `Papers.arxiv_2510_05994.isStuartPotential_bimodalMisfit`, and
  `Papers.arxiv_2510_05994.bimodalMisfit_swap_symm`: Section 5.2 two-dimensional bimodal
  nonlinear inverse problem $G(\theta) = (\theta_1 - \theta_2)^2$, Stuart regularity, and
  coordinate-swap invariance.
* `Papers.arxiv_2510_05994.ihcpConductivity` and
  `Papers.arxiv_2510_05994.ihcpConductivity_bounds`: Section 5.3 inverse heat conduction
  conductivity parameterization $\kappa(\theta) = 30 + 6 \arctan \theta$ and uniform ellipticity
  bounds $20 < \kappa(\theta) < 40$.
* `Papers.arxiv_2510_05994.klExpansion` and
  `Papers.arxiv_2510_05994.klExpansion_abs_le`: Section 5.4 truncated Karhunen–Loève
  expansion $p_N(x) = \sum_{k=1}^N \theta_k \phi_k(x)$ and Cauchy–Schwarz bound.
* `Papers.arxiv_2510_05994.joint_convergence_nonvacuity_witness`: non-degenerate intended-domain
  witness on `EuclideanSpace ℝ (Fin 2)` with Gaussian prior $\mathcal{N}(0, I_2)$ satisfying all
  hypotheses and conclusions of the Hellinger, total variation, and PPP intensity convergence
  theorems simultaneously.
* `Papers.arxiv_2510_05994.erratum1_counterexample`,
  `Papers.arxiv_2510_05994.erratum2_counterexample`, and
  `Papers.arxiv_2510_05994.erratum3_counterexample`: compiling counterexamples showing that
  Theorem 3.1 requires quadratic exponential tail integrability on the prior even for
  continuous $1$-Lipschitz potentials satisfying `IsStuartPotential`, that Theorem 3.2 requires
  a factor of $2$ with $d_{\mathrm{TV}} = \frac{1}{2}\mathrm{tvDist}$ under all standing and
  Theorem 3.1 hypotheses, and that equation (11) in the proof of Theorem 3.3 requires the sign
  $-\sum_i t_i \eta(A_i)$ rather than $\sum_i \eta(A_i)(e^{-t_i} - 1)$.

## Source correspondence

* `Poisson_v1.tex` (`arXiv:2510.05994v1`), Section 5 (lines
  609–827): Subsections 5.1–5.4, plus Section 3 Theorem 3.1 (`\label{thmStuart2010}`, lines
  382–395), Theorem 3.2 (lines 454–464), and Theorem 3.3 proof eq. (11) (lines 466–484).

## Formalization Notes

* **Theorem 3.1 (`\label{thmStuart2010}`, lines 382–395)**: assuming only
  $\mu_{\mathrm{pr}}(\mathbb{X}) = 1$ without quadratic exponential prior integrability allows
  heavy-tailed priors (such as the discrete $p(m) \propto (m+1)^{-3/2}$ prior with continuous
  $1$-Lipschitz ramp potentials $\tilde{\Phi}_N(\theta; u) = \min(1, \max(0, |\theta| - N + 1))$
  in `erratum1_counterexample`) to violate the $O(\psi(N))$ posterior Hellinger and total
  variation convergence rates.
* **Theorem 3.2 (lines 454–464)**: under the paper's normalized total variation distance
  $d_{\mathrm{TV}}(\mu, \nu) = \frac{1}{2} \sup_{|g|\le 1}
  |\int g\,\mathrm{d}\mu - \int g\,\mathrm{d}\nu|$, the bound
  $|\int f\,\mathrm{d}\tilde{\Lambda}_N - \int f\,\mathrm{d}\Lambda| \le \|f\|_\infty
  d_{\mathrm{TV}}(\tilde{\Lambda}_N, \Lambda)$ misses a factor of $2$, as shown under all
  standing and Theorem 3.1 hypotheses by $\mu_{\mathrm{pr}} = \frac{1}{2}(\delta_0 + \delta_1)$,
  $\Phi = 0$, $\tilde{\Phi}_N(\theta; u) = (N+1)^{-1}\min(1, \max(0, \theta))$, $\gamma = 1$,
  and $f(\theta) = \cos(\pi\theta)$ in `erratum2_counterexample`.
* **Theorem 3.3 proof eq. (11) (line 480)**: writing the joint Laplace functional exponent as
  $\sum_i \eta(A_i)(e^{-t_i} - 1)$ instead of $-\sum_i t_i \eta(A_i)$ gives
  $\mathbb{E}[\exp(\eta(A_1)(e^{-t_1} - 1))] = \exp(\Lambda(A_1)(e^{e^{-t_1}-1} - 1)) >
  \exp(\Lambda(A_1)(e^{-t_1} - 1))$ for $\Lambda = \delta_0$, $A_1 = \mathbb{R}$, and $t_1 = 1$,
  as shown in `erratum3_counterexample`.
-/

@[expose] public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_05994

/-! ### Bivariate standard Gaussian prior and Stuart regularity helper -/

section GaussianPriorAndHelper

/-- Continuous linear equivalence identifying `ℝ × ℝ` with `EuclideanSpace ℝ (Fin 2)`. -/
def finTwoToEuclidean : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := WithLp.toLp 2 ![p.1, p.2]
  invFun θ := (θ 0, θ 1)
  map_add' p q := by
    ext i
    fin_cases i <;> simp
  map_smul' r p := by
    ext i
    fin_cases i <;> simp
  left_inv p := by
    ext <;> rfl
  right_inv θ := by
    ext i
    fin_cases i <;> rfl
  continuous_toFun := by
    refine ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous).comp (continuous_pi fun i ↦ ?_)
    fin_cases i <;> fun_prop
  continuous_invFun := by
    have hev := (EuclideanSpace.equiv (Fin 2) ℝ).continuous
    exact ((continuous_apply 0).comp hev).prodMk ((continuous_apply 1).comp hev)

@[simp]
theorem finTwoToEuclidean_apply_zero (p : ℝ × ℝ) :
    finTwoToEuclidean p 0 = p.1 := rfl

@[simp]
theorem finTwoToEuclidean_apply_one (p : ℝ × ℝ) :
    finTwoToEuclidean p 1 = p.2 := rfl

/-- Standard bivariate Gaussian prior $\mathcal{N}(0, I_2)$ on `EuclideanSpace ℝ (Fin 2)`. -/
def standardNormal2D : Measure (EuclideanSpace ℝ (Fin 2)) :=
  ((gaussianReal 0 1).prod (gaussianReal 0 1)).map finTwoToEuclidean

/-- Unfolding equation for `standardNormal2D`. -/
theorem standardNormal2D_def :
    standardNormal2D = ((gaussianReal 0 1).prod (gaussianReal 0 1)).map finTwoToEuclidean := rfl

/-- `standardNormal2D` is a probability measure. -/
theorem isProbabilityMeasure_standardNormal2D : IsProbabilityMeasure standardNormal2D :=
  ⟨by
    rw [standardNormal2D_def,
      Measure.map_apply finTwoToEuclidean.continuous.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

/-- `standardNormal2D` is a Gaussian measure. -/
theorem isGaussian_standardNormal2D : IsGaussian standardNormal2D := by
  rw [standardNormal2D_def]
  infer_instance

private lemma isStuartPotential_operatorMisfitPotential
    {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : X → Y} (invSqrtCov : Y →L[ℝ] Y)
    (hG_exp : ∃ K₀ > 0, ∀ θ : X, ‖G θ‖ ≤ K₀ * Real.exp ‖θ‖)
    (hG_lip : ∀ R > 0, ∃ L > 0, ∀ θ₁ θ₂ : X,
      ‖θ₁‖ < R → ‖θ₂‖ < R → ‖G θ₁ - G θ₂‖ ≤ L * ‖θ₁ - θ₂‖) :
    IsStuartPotential (operatorMisfitPotential G invSqrtCov) := by
  set A : ℝ := ‖invSqrtCov‖
  have hA : 0 ≤ A := norm_nonneg invSqrtCov
  obtain ⟨K₀, hK₀, hG_bound⟩ := hG_exp
  refine isStuartPotential_of_nonneg
    (fun θ u ↦ operatorMisfitPotential_nonneg G invSqrtCov θ u) ?_ ?_ ?_
  · intro R hR
    set B : ℝ := A * (K₀ * Real.exp R + R)
    refine ⟨B ^ 2 + 1, by positivity, fun θ u hθ hu ↦ ?_⟩
    simp only [operatorMisfitPotential_apply]
    have hGθ : ‖G θ‖ ≤ K₀ * Real.exp R :=
      (hG_bound θ).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hθ.le) hK₀.le)
    have hdiff : ‖G θ - u‖ ≤ K₀ * Real.exp R + R :=
      (norm_sub_le _ _).trans (by linarith)
    have hv : ‖invSqrtCov (G θ - u)‖ ≤ B :=
      (invSqrtCov.le_opNorm _).trans (mul_le_mul_of_nonneg_left hdiff hA)
    have hsq : ‖invSqrtCov (G θ - u)‖ ^ 2 ≤ B ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hv 2
    linarith
  · intro R hR
    obtain ⟨L, hL, hlip⟩ := hG_lip R hR
    set B : ℝ := A * (K₀ * Real.exp R + R)
    refine ⟨2 * B * (A * L) + 1, by positivity, fun θ₁ θ₂ u hθ₁ hθ₂ hu ↦ ?_⟩
    simp only [operatorMisfitPotential_apply]
    have hb : ∀ θ : X, ‖θ‖ < R → ‖invSqrtCov (G θ - u)‖ ≤ B := fun θ hθ ↦ by
      have hGθ : ‖G θ‖ ≤ K₀ * Real.exp R :=
        (hG_bound θ).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hθ.le) hK₀.le)
      exact (invSqrtCov.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith)) hA)
    have hsub : ‖invSqrtCov (G θ₁ - u) - invSqrtCov (G θ₂ - u)‖ ≤ A * L * ‖θ₁ - θ₂‖ := by
      have heq : invSqrtCov (G θ₁ - u) - invSqrtCov (G θ₂ - u) = invSqrtCov (G θ₁ - G θ₂) := by
        rw [← map_sub]; congr 1; abel
      rw [heq]
      calc ‖invSqrtCov (G θ₁ - G θ₂)‖ ≤ A * ‖G θ₁ - G θ₂‖ := invSqrtCov.le_opNorm _
        _ ≤ A * (L * ‖θ₁ - θ₂‖) := mul_le_mul_of_nonneg_left (hlip θ₁ θ₂ hθ₁ hθ₂) hA
        _ = A * L * ‖θ₁ - θ₂‖ := by ring
    have hsq_diff : |‖invSqrtCov (G θ₁ - u)‖ ^ 2 - ‖invSqrtCov (G θ₂ - u)‖ ^ 2| ≤
        (‖invSqrtCov (G θ₁ - u)‖ + ‖invSqrtCov (G θ₂ - u)‖) *
          ‖invSqrtCov (G θ₁ - u) - invSqrtCov (G θ₂ - u)‖ := by
      have hfac : ‖invSqrtCov (G θ₁ - u)‖ ^ 2 - ‖invSqrtCov (G θ₂ - u)‖ ^ 2 =
          (‖invSqrtCov (G θ₁ - u)‖ + ‖invSqrtCov (G θ₂ - u)‖) *
            (‖invSqrtCov (G θ₁ - u)‖ - ‖invSqrtCov (G θ₂ - u)‖) := by ring
      rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _)
        (add_nonneg (norm_nonneg _) (norm_nonneg _))
    have hsum_le : ‖invSqrtCov (G θ₁ - u)‖ + ‖invSqrtCov (G θ₂ - u)‖ ≤ 2 * B := by
      linarith [hb θ₁ hθ₁, hb θ₂ hθ₂]
    calc |‖invSqrtCov (G θ₁ - u)‖ ^ 2 - ‖invSqrtCov (G θ₂ - u)‖ ^ 2|
        ≤ (2 * B) * (A * L * ‖θ₁ - θ₂‖) :=
          hsq_diff.trans (mul_le_mul hsum_le hsub (norm_nonneg _) (by positivity))
      _ ≤ (2 * B * (A * L) + 1) * ‖θ₁ - θ₂‖ := by
          nlinarith [norm_nonneg (θ₁ - θ₂)]
  · intro β hβ R hR
    set M₀ : ℝ := 2 * A ^ 2 * (K₀ + R) + 1
    have hM₀ : 1 ≤ M₀ := by
      dsimp [M₀]
      have : 0 ≤ 2 * A ^ 2 * (K₀ + R) := by positivity
      linarith
    set C : ℝ := M₀ + 1 / (4 * β)
    refine ⟨C, by positivity, fun θ y₁ y₂ hy₁ hy₂ ↦ ?_⟩
    simp only [operatorMisfitPotential_apply]
    have hsub : ‖invSqrtCov (G θ - y₁) - invSqrtCov (G θ - y₂)‖ ≤ A * ‖y₁ - y₂‖ := by
      have heq : invSqrtCov (G θ - y₁) - invSqrtCov (G θ - y₂) = invSqrtCov (y₂ - y₁) := by
        rw [← map_sub]; congr 1; abel
      rw [heq, norm_sub_rev]
      exact invSqrtCov.le_opNorm _
    have hsum : ‖invSqrtCov (G θ - y₁)‖ + ‖invSqrtCov (G θ - y₂)‖ ≤
        2 * A * (K₀ + R) * Real.exp ‖θ‖ := by
      have h1 : ‖invSqrtCov (G θ - y₁)‖ ≤ A * (K₀ * Real.exp ‖θ‖ + R) :=
        (invSqrtCov.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith [hG_bound θ])) hA)
      have h2 : ‖invSqrtCov (G θ - y₂)‖ ≤ A * (K₀ * Real.exp ‖θ‖ + R) :=
        (invSqrtCov.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith [hG_bound θ])) hA)
      have hexp1 : 1 ≤ Real.exp ‖θ‖ := Real.one_le_exp (norm_nonneg θ)
      have hR_exp : R ≤ R * Real.exp ‖θ‖ := by nlinarith [hR.le]
      calc ‖invSqrtCov (G θ - y₁)‖ + ‖invSqrtCov (G θ - y₂)‖
          ≤ A * (K₀ * Real.exp ‖θ‖ + R) + A * (K₀ * Real.exp ‖θ‖ + R) := add_le_add h1 h2
        _ = 2 * A * (K₀ * Real.exp ‖θ‖ + R) := by ring
        _ ≤ 2 * A * (K₀ * Real.exp ‖θ‖ + R * Real.exp ‖θ‖) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 2 * A * (K₀ + R) * Real.exp ‖θ‖ := by ring
    have hsq_diff : |‖invSqrtCov (G θ - y₁)‖ ^ 2 - ‖invSqrtCov (G θ - y₂)‖ ^ 2| ≤
        (‖invSqrtCov (G θ - y₁)‖ + ‖invSqrtCov (G θ - y₂)‖) *
          ‖invSqrtCov (G θ - y₁) - invSqrtCov (G θ - y₂)‖ := by
      have hfac : ‖invSqrtCov (G θ - y₁)‖ ^ 2 - ‖invSqrtCov (G θ - y₂)‖ ^ 2 =
          (‖invSqrtCov (G θ - y₁)‖ + ‖invSqrtCov (G θ - y₂)‖) *
            (‖invSqrtCov (G θ - y₁)‖ - ‖invSqrtCov (G θ - y₂)‖) := by ring
      rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _)
        (add_nonneg (norm_nonneg _) (norm_nonneg _))
    have hquad : ‖θ‖ ≤ β * ‖θ‖ ^ 2 + 1 / (4 * β) := by
      have hsq : 0 ≤ (2 * β * ‖θ‖ - 1) ^ 2 := sq_nonneg _
      have h1 : 4 * β * ‖θ‖ ≤ 4 * β ^ 2 * ‖θ‖ ^ 2 + 1 := by nlinarith
      have h2 : 4 * β * ‖θ‖ ≤ (4 * β) * (β * ‖θ‖ ^ 2 + 1 / (4 * β)) := by
        have h4β : (4 * β) * (β * ‖θ‖ ^ 2 + 1 / (4 * β)) = 4 * β ^ 2 * ‖θ‖ ^ 2 + 1 := by
          field_simp [hβ.ne']
        linarith
      exact le_of_mul_le_mul_left h2 (by positivity)
    have hexp_bound : M₀ * Real.exp ‖θ‖ ≤ Real.exp (β * ‖θ‖ ^ 2 + C) := by
      have hM₀_exp : M₀ ≤ Real.exp M₀ := by linarith [Real.add_one_le_exp M₀]
      calc M₀ * Real.exp ‖θ‖ ≤ Real.exp M₀ * Real.exp ‖θ‖ :=
            mul_le_mul_of_nonneg_right hM₀_exp (Real.exp_nonneg _)
        _ = Real.exp (M₀ + ‖θ‖) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (β * ‖θ‖ ^ 2 + C) := by
            refine Real.exp_le_exp.mpr ?_
            dsimp [C]; linarith
    calc |‖invSqrtCov (G θ - y₁)‖ ^ 2 - ‖invSqrtCov (G θ - y₂)‖ ^ 2|
        ≤ (2 * A * (K₀ + R) * Real.exp ‖θ‖) * (A * ‖y₁ - y₂‖) :=
          hsq_diff.trans (mul_le_mul hsum hsub (norm_nonneg _) (by positivity))
      _ = (2 * A ^ 2 * (K₀ + R) * Real.exp ‖θ‖) * ‖y₁ - y₂‖ := by ring
      _ ≤ (M₀ * Real.exp ‖θ‖) * ‖y₁ - y₂‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact mul_le_mul_of_nonneg_right (by dsimp [M₀]; linarith) (Real.exp_nonneg _)
      _ ≤ Real.exp (β * ‖θ‖ ^ 2 + C) * ‖y₁ - y₂‖ :=
          mul_le_mul_of_nonneg_right hexp_bound (norm_nonneg _)

end GaussianPriorAndHelper

/-! ### Section 5.1: Two-dimensional unimodal elliptic inverse problem -/

section UnimodalElliptic

/-- Explicit solution $u(x; \theta_1, \theta_2) = \theta_2 x + \exp(-\theta_1)(-x^2/2 + x/2)$
to the one-dimensional elliptic boundary-value problem
$-\frac{d}{dx}(\exp(\theta_1) \frac{du}{dx}) = 1$ on $[0, 1]$ with $u(0) = 0$ and
$u(1) = \theta_2$. -/
def unimodalEllipticSolution (θ₁ θ₂ x : ℝ) : ℝ :=
  θ₂ * x + Real.exp (-θ₁) * (-x ^ 2 / 2 + x / 2)

/-- Unfolding equation for `unimodalEllipticSolution`. -/
theorem unimodalEllipticSolution_def (θ₁ θ₂ x : ℝ) :
    unimodalEllipticSolution θ₁ θ₂ x = θ₂ * x + Real.exp (-θ₁) * (-x ^ 2 / 2 + x / 2) := rfl

/-- Left Dirichlet boundary condition $u(0; \theta_1, \theta_2) = 0$. -/
theorem unimodalEllipticSolution_bc_zero (θ₁ θ₂ : ℝ) :
    unimodalEllipticSolution θ₁ θ₂ 0 = 0 := by
  simp [unimodalEllipticSolution_def]

/-- Right Dirichlet boundary condition $u(1; \theta_1, \theta_2) = \theta_2$. -/
theorem unimodalEllipticSolution_bc_one (θ₁ θ₂ : ℝ) :
    unimodalEllipticSolution θ₁ θ₂ 1 = θ₂ := by
  rw [unimodalEllipticSolution_def]
  ring

private lemma hasDerivAt_unimodalEllipticSolution (θ₁ θ₂ x : ℝ) :
    HasDerivAt (unimodalEllipticSolution θ₁ θ₂) (θ₂ + Real.exp (-θ₁) * (-x + 1 / 2)) x := by
  have h1 : HasDerivAt (fun s : ℝ ↦ θ₂ * s) (θ₂ * 1) x :=
    (hasDerivAt_id x).const_mul θ₂
  have h2 : HasDerivAt (fun s : ℝ ↦ -s ^ 2 / 2 + s / 2) (-x + 1 / 2) x := by
    have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) ((2 : ℕ) * x ^ (2 - 1)) x := hasDerivAt_pow 2 x
    have hq : HasDerivAt (fun s : ℝ ↦ -s ^ 2 / 2 + s / 2)
        (-((2 : ℕ) * x ^ (2 - 1)) / 2 + 1 / 2) x :=
      ((hp.neg.div_const 2).add ((hasDerivAt_id x).div_const 2))
    convert hq using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have h3 := h1.add (h2.const_mul (Real.exp (-θ₁)))
  convert h3 using 1
  · ext s
    exact (unimodalEllipticSolution_def θ₁ θ₂ s).symm
  · ring

/-- Differential equation verification
$-\frac{d}{dx}(\exp(\theta_1) \frac{du}{dx}(x; \theta_1, \theta_2)) = 1$ for all
$x \in \mathbb{R}$. -/
theorem unimodalEllipticSolution_ode (θ₁ θ₂ x : ℝ) :
    -deriv (fun t ↦ Real.exp θ₁ * deriv (unimodalEllipticSolution θ₁ θ₂) t) x = 1 := by
  have hflux : (fun t ↦ Real.exp θ₁ * deriv (unimodalEllipticSolution θ₁ θ₂) t) =
      fun t ↦ Real.exp θ₁ * θ₂ + (-t + 1 / 2) := by
    ext t
    rw [(hasDerivAt_unimodalEllipticSolution θ₁ θ₂ t).deriv, mul_add, ← mul_assoc,
      ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hd : HasDerivAt (fun t ↦ Real.exp θ₁ * θ₂ + (-t + 1 / 2)) (-1) x := by
    have hlin : HasDerivAt (fun t : ℝ ↦ -t + 1 / 2) (-1) x := by
      simpa using ((hasDerivAt_id x).neg.add_const (1 / 2 : ℝ))
    simpa using hlin.const_add (Real.exp θ₁ * θ₂)
  rw [hflux, hd.deriv]
  ring

/-- Forward operator $G(\theta) = (u(1/4; \theta_1, \theta_2), u(3/4; \theta_1, \theta_2))^\top$
for the two-dimensional unimodal elliptic inverse problem. -/
def unimodalEllipticForward (θ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![unimodalEllipticSolution (θ 0) (θ 1) (1 / 4),
    unimodalEllipticSolution (θ 0) (θ 1) (3 / 4)]

/-- Unfolding equation for `unimodalEllipticForward`. -/
theorem unimodalEllipticForward_def (θ : EuclideanSpace ℝ (Fin 2)) :
    unimodalEllipticForward θ =
      WithLp.toLp 2 ![unimodalEllipticSolution (θ 0) (θ 1) (1 / 4),
        unimodalEllipticSolution (θ 0) (θ 1) (3 / 4)] := rfl

private lemma norm_finTwo_euclidean_le (θ : EuclideanSpace ℝ (Fin 2)) :
    ‖θ‖ ≤ |θ 0| + |θ 1| := by
  have h0 : ‖WithLp.toLp 2 ![θ 0, (0 : ℝ)]‖ = |θ 0| := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, Real.sqrt_sq_eq_abs]
  have h1 : ‖WithLp.toLp 2 ![(0 : ℝ), θ 1]‖ = |θ 1| := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, Real.sqrt_sq_eq_abs]
  have hdecomp : θ = WithLp.toLp 2 ![θ 0, (0 : ℝ)] + WithLp.toLp 2 ![(0 : ℝ), θ 1] := by
    ext i
    fin_cases i <;> simp
  calc ‖θ‖ = ‖WithLp.toLp 2 ![θ 0, (0 : ℝ)] + WithLp.toLp 2 ![(0 : ℝ), θ 1]‖ := by
        conv_lhs => rw [hdecomp]
    _ ≤ ‖WithLp.toLp 2 ![θ 0, (0 : ℝ)]‖ + ‖WithLp.toLp 2 ![(0 : ℝ), θ 1]‖ := norm_add_le _ _
    _ = |θ 0| + |θ 1| := by rw [h0, h1]

private lemma abs_coord_le_norm (θ : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |θ i| ≤ ‖θ‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le θ i

/-- The misfit potential induced by `unimodalEllipticForward` and any bounded linear inverse
square-root covariance satisfies Stuart's potential regularity conditions. -/
theorem isStuartPotential_unimodalEllipticMisfit
    (invSqrtCov : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    IsStuartPotential (operatorMisfitPotential unimodalEllipticForward invSqrtCov) := by
  refine isStuartPotential_operatorMisfitPotential invSqrtCov ?_ ?_
  · refine ⟨2, zero_lt_two, fun θ ↦ ?_⟩
    have h0 : |θ 0| ≤ ‖θ‖ := abs_coord_le_norm θ 0
    have h1 : |θ 1| ≤ ‖θ‖ := abs_coord_le_norm θ 1
    have hexp : Real.exp (-θ 0) ≤ Real.exp ‖θ‖ :=
      Real.exp_le_exp.mpr ((neg_le_abs (θ 0)).trans h0)
    have h1_exp : |θ 1| ≤ Real.exp ‖θ‖ :=
      h1.trans (by linarith [Real.add_one_le_exp ‖θ‖])
    have hc0 : |unimodalEllipticSolution (θ 0) (θ 1) (1 / 4)| ≤ Real.exp ‖θ‖ := by
      rw [unimodalEllipticSolution_def]
      calc |θ 1 * (1 / 4) + Real.exp (-θ 0) * (-(1 / 4) ^ 2 / 2 + (1 / 4) / 2)|
          ≤ |θ 1 * (1 / 4)| + |Real.exp (-θ 0) * (-(1 / 4) ^ 2 / 2 + (1 / 4) / 2)| :=
            abs_add_le _ _
        _ = (1 / 4) * |θ 1| + (3 / 32) * Real.exp (-θ 0) := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
              abs_of_pos (Real.exp_pos _),
              abs_of_pos (by norm_num : (0 : ℝ) < -(1 / 4) ^ 2 / 2 + (1 / 4) / 2)]
            ring
        _ ≤ Real.exp ‖θ‖ := by linarith [Real.exp_pos ‖θ‖]
    have hc1 : |unimodalEllipticSolution (θ 0) (θ 1) (3 / 4)| ≤ Real.exp ‖θ‖ := by
      rw [unimodalEllipticSolution_def]
      calc |θ 1 * (3 / 4) + Real.exp (-θ 0) * (-(3 / 4) ^ 2 / 2 + (3 / 4) / 2)|
          ≤ |θ 1 * (3 / 4)| + |Real.exp (-θ 0) * (-(3 / 4) ^ 2 / 2 + (3 / 4) / 2)| :=
            abs_add_le _ _
        _ = (3 / 4) * |θ 1| + (3 / 32) * Real.exp (-θ 0) := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4),
              abs_of_pos (Real.exp_pos _),
              abs_of_pos (by norm_num : (0 : ℝ) < -(3 / 4) ^ 2 / 2 + (3 / 4) / 2)]
            ring
        _ ≤ Real.exp ‖θ‖ := by linarith [Real.exp_pos ‖θ‖]
    calc ‖unimodalEllipticForward θ‖
        ≤ |unimodalEllipticForward θ 0| + |unimodalEllipticForward θ 1| :=
          norm_finTwo_euclidean_le _
      _ ≤ 2 * Real.exp ‖θ‖ := by
          simp only [unimodalEllipticForward_def, Matrix.cons_val_zero, Matrix.cons_val_one]
          linarith
  · intro R hR
    refine ⟨2 * (1 + Real.exp R) + 1, by positivity, fun θ₁ θ₂ hθ₁ hθ₂ ↦ ?_⟩
    have hexp_lip : |Real.exp (-θ₁ 0) - Real.exp (-θ₂ 0)| ≤ Real.exp R * |θ₁ 0 - θ₂ 0| := by
      have hle : ∀ {a b : ℝ}, a ≤ b → Real.exp b - Real.exp a ≤ Real.exp b * (b - a) := by
        intro a b hab
        have h1 : (a - b + 1) * Real.exp b ≤ Real.exp a :=
          (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (a - b)) (Real.exp_nonneg _)).trans_eq
            (by rw [← Real.exp_add]; ring_nf)
        linarith
      have hb1 : -θ₁ 0 ≤ R := (neg_le_abs _).trans ((abs_coord_le_norm θ₁ 0).trans hθ₁.le)
      have hb2 : -θ₂ 0 ≤ R := (neg_le_abs _).trans ((abs_coord_le_norm θ₂ 0).trans hθ₂.le)
      rcases le_total (-θ₁ 0) (-θ₂ 0) with h | h
      · rw [abs_sub_comm (Real.exp _), abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h))]
        calc Real.exp (-θ₂ 0) - Real.exp (-θ₁ 0) ≤ Real.exp (-θ₂ 0) * (-θ₂ 0 - -θ₁ 0) := hle h
          _ ≤ Real.exp R * |θ₁ 0 - θ₂ 0| := by
              rw [show -θ₂ 0 - -θ₁ 0 = θ₁ 0 - θ₂ 0 by ring]
              exact mul_le_mul (Real.exp_le_exp.mpr hb2) (le_abs_self _) (by linarith)
                (Real.exp_nonneg _)
      · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h))]
        calc Real.exp (-θ₁ 0) - Real.exp (-θ₂ 0) ≤ Real.exp (-θ₁ 0) * (-θ₁ 0 - -θ₂ 0) := hle h
          _ ≤ Real.exp R * |θ₁ 0 - θ₂ 0| := by
              rw [show -θ₁ 0 - -θ₂ 0 = -(θ₁ 0 - θ₂ 0) by ring]
              exact mul_le_mul (Real.exp_le_exp.mpr hb1) (neg_le_abs _) (by linarith)
                (Real.exp_nonneg _)
    have hdiff0 : |unimodalEllipticForward θ₁ 0 - unimodalEllipticForward θ₂ 0| ≤
        (1 + Real.exp R) * ‖θ₁ - θ₂‖ := by
      simp only [unimodalEllipticForward_def, unimodalEllipticSolution_def,
        Matrix.cons_val_zero]
      have hre : θ₁ 1 * (1 / 4) + Real.exp (-θ₁ 0) * (-(1 / 4) ^ 2 / 2 + (1 / 4) / 2) -
          (θ₂ 1 * (1 / 4) + Real.exp (-θ₂ 0) * (-(1 / 4) ^ 2 / 2 + (1 / 4) / 2)) =
          (1 / 4) * (θ₁ 1 - θ₂ 1) + (3 / 32) * (Real.exp (-θ₁ 0) - Real.exp (-θ₂ 0)) := by ring
      rw [hre]
      have hd0 : |θ₁ 0 - θ₂ 0| ≤ ‖θ₁ - θ₂‖ := abs_coord_le_norm (θ₁ - θ₂) 0
      have hd1 : |θ₁ 1 - θ₂ 1| ≤ ‖θ₁ - θ₂‖ := abs_coord_le_norm (θ₁ - θ₂) 1
      have hnn := norm_nonneg (θ₁ - θ₂)
      calc |(1 / 4) * (θ₁ 1 - θ₂ 1) + (3 / 32) * (Real.exp (-θ₁ 0) - Real.exp (-θ₂ 0))|
          ≤ |(1 / 4) * (θ₁ 1 - θ₂ 1)| + |(3 / 32) * (Real.exp (-θ₁ 0) - Real.exp (-θ₂ 0))| :=
            abs_add_le _ _
        _ = (1 / 4) * |θ₁ 1 - θ₂ 1| + (3 / 32) * |Real.exp (-θ₁ 0) - Real.exp (-θ₂ 0)| := by
            rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 4),
              abs_of_pos (by positivity : (0 : ℝ) < 3 / 32)]
        _ ≤ 1 * ‖θ₁ - θ₂‖ + Real.exp R * (1 * ‖θ₁ - θ₂‖) := by
            nlinarith [Real.exp_pos R]
        _ = (1 + Real.exp R) * ‖θ₁ - θ₂‖ := by ring
    have hdiff1 : |unimodalEllipticForward θ₁ 1 - unimodalEllipticForward θ₂ 1| ≤
        (1 + Real.exp R) * ‖θ₁ - θ₂‖ := by
      simp only [unimodalEllipticForward_def, unimodalEllipticSolution_def,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      have hre : θ₁ 1 * (3 / 4) + Real.exp (-θ₁ 0) * (-(3 / 4) ^ 2 / 2 + (3 / 4) / 2) -
          (θ₂ 1 * (3 / 4) + Real.exp (-θ₂ 0) * (-(3 / 4) ^ 2 / 2 + (3 / 4) / 2)) =
          (3 / 4) * (θ₁ 1 - θ₂ 1) + (3 / 32) * (Real.exp (-θ₁ 0) - Real.exp (-θ₂ 0)) := by ring
      rw [hre]
      have hd0 : |θ₁ 0 - θ₂ 0| ≤ ‖θ₁ - θ₂‖ := abs_coord_le_norm (θ₁ - θ₂) 0
      have hd1 : |θ₁ 1 - θ₂ 1| ≤ ‖θ₁ - θ₂‖ := abs_coord_le_norm (θ₁ - θ₂) 1
      have hnn := norm_nonneg (θ₁ - θ₂)
      calc |(3 / 4) * (θ₁ 1 - θ₂ 1) + (3 / 32) * (Real.exp (-θ₁ 0) - Real.exp (-θ₂ 0))|
          ≤ |(3 / 4) * (θ₁ 1 - θ₂ 1)| + |(3 / 32) * (Real.exp (-θ₁ 0) - Real.exp (-θ₂ 0))| :=
            abs_add_le _ _
        _ = (3 / 4) * |θ₁ 1 - θ₂ 1| + (3 / 32) * |Real.exp (-θ₁ 0) - Real.exp (-θ₂ 0)| := by
            rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 / 4),
              abs_of_pos (by positivity : (0 : ℝ) < 3 / 32)]
        _ ≤ 1 * ‖θ₁ - θ₂‖ + Real.exp R * (1 * ‖θ₁ - θ₂‖) := by
            nlinarith [Real.exp_pos R]
        _ = (1 + Real.exp R) * ‖θ₁ - θ₂‖ := by ring
    calc ‖unimodalEllipticForward θ₁ - unimodalEllipticForward θ₂‖
        ≤ |(unimodalEllipticForward θ₁ - unimodalEllipticForward θ₂) 0| +
            |(unimodalEllipticForward θ₁ - unimodalEllipticForward θ₂) 1| :=
          norm_finTwo_euclidean_le _
      _ ≤ (1 + Real.exp R) * ‖θ₁ - θ₂‖ + (1 + Real.exp R) * ‖θ₁ - θ₂‖ := add_le_add hdiff0 hdiff1
      _ ≤ (2 * (1 + Real.exp R) + 1) * ‖θ₁ - θ₂‖ := by
          nlinarith [norm_nonneg (θ₁ - θ₂)]

/-- Posterior well-posedness for the two-dimensional unimodal elliptic inverse problem under the
standard bivariate Gaussian prior $\mathcal{N}(0, I_2)$: for every observation $u$, the Bayesian
posterior is a probability measure absolutely continuous with respect to `standardNormal2D` and
locally Lipschitz in $u$ with respect to both normalized Hellinger and total variation metrics. -/
theorem unimodalElliptic_posterior_wellPosed
    (invSqrtCov : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    let Φ := operatorMisfitPotential unimodalEllipticForward invSqrtCov
    (∀ u : EuclideanSpace ℝ (Fin 2),
      IsProbabilityMeasure (bayesianPosterior standardNormal2D Φ u)) ∧
    (∀ u : EuclideanSpace ℝ (Fin 2),
      bayesianPosterior standardNormal2D Φ u ≪ standardNormal2D) ∧
    (∀ r > 0, ∃ C > 0, ∀ u₁ u₂ : EuclideanSpace ℝ (Fin 2),
      ‖u₁‖ < r → ‖u₂‖ < r →
      paperHellingerDist (bayesianPosterior standardNormal2D Φ u₁)
        (bayesianPosterior standardNormal2D Φ u₂) ≤ C * ‖u₁ - u₂‖ ∧
      paperTvDist (bayesianPosterior standardNormal2D Φ u₁)
        (bayesianPosterior standardNormal2D Φ u₂) ≤ √2 * C * ‖u₁ - u₂‖) := by
  intro Φ
  have hprob : IsProbabilityMeasure standardNormal2D := isProbabilityMeasure_standardNormal2D
  have hgauss : IsGaussian standardNormal2D := isGaussian_standardNormal2D
  have hΦ : IsStuartPotential Φ := isStuartPotential_unimodalEllipticMisfit invSqrtCov
  have hwp := hΦ.wellPosed_of_isGaussian standardNormal2D
  refine ⟨fun u ↦ ?_, fun u ↦ ?_, fun r hr ↦ ?_⟩
  · rw [bayesianPosterior_def]; exact hwp.1 u
  · rw [bayesianPosterior_def]; exact hwp.2.1 u
  · obtain ⟨C, hC, hstab⟩ := hwp.2.2.2 r hr
    refine ⟨C, hC, fun u₁ u₂ hu₁ hu₂ ↦ ?_⟩
    have hhell : paperHellingerDist (bayesianPosterior standardNormal2D Φ u₁)
        (bayesianPosterior standardNormal2D Φ u₂) ≤ C * ‖u₁ - u₂‖ := by
      rw [paperHellingerDist_eq_inv_sqrt_two_mul_hellingerDist,
        bayesianPosterior_def, bayesianPosterior_def]
      have hinv : (√2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr one_le_two)
      calc (√2)⁻¹ * hellingerDist (gibbsPosterior standardNormal2D (fun θ ↦ Φ θ u₁))
            (gibbsPosterior standardNormal2D (fun θ ↦ Φ θ u₂))
          ≤ 1 * (C * ‖u₁ - u₂‖) :=
            mul_le_mul hinv (hstab u₁ u₂ hu₁ hu₂) (hellingerDist_nonneg _ _) zero_le_one
        _ = C * ‖u₁ - u₂‖ := one_mul _
    have hpost₁ : IsProbabilityMeasure (bayesianPosterior standardNormal2D Φ u₁) := by
      rw [bayesianPosterior_def]; exact hwp.1 u₁
    have hpost₂ : IsProbabilityMeasure (bayesianPosterior standardNormal2D Φ u₂) := by
      rw [bayesianPosterior_def]; exact hwp.1 u₂
    refine ⟨hhell, ?_⟩
    calc paperTvDist (bayesianPosterior standardNormal2D Φ u₁)
          (bayesianPosterior standardNormal2D Φ u₂)
        ≤ √2 * paperHellingerDist (bayesianPosterior standardNormal2D Φ u₁)
            (bayesianPosterior standardNormal2D Φ u₂) :=
          paperTvDist_le_sqrt_two_mul_paperHellingerDist _ _
      _ ≤ √2 * (C * ‖u₁ - u₂‖) := mul_le_mul_of_nonneg_left hhell (Real.sqrt_nonneg _)
      _ = √2 * C * ‖u₁ - u₂‖ := by ring

end UnimodalElliptic

/-! ### Section 5.2: Two-dimensional bimodal nonlinear inverse problem -/

section BimodalNonlinear

/-- Nonlinear forward map $G(\theta) = (\theta_1 - \theta_2)^2$ for the two-dimensional bimodal
inverse problem. -/
def bimodalForward (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (θ 0 - θ 1) ^ 2

/-- Unfolding equation for `bimodalForward`. -/
theorem bimodalForward_def (θ : EuclideanSpace ℝ (Fin 2)) :
    bimodalForward θ = (θ 0 - θ 1) ^ 2 := rfl

/-- The misfit potential induced by `bimodalForward` and any bounded linear inverse square-root
covariance satisfies Stuart's potential regularity conditions. -/
theorem isStuartPotential_bimodalMisfit (invSqrtCov : ℝ →L[ℝ] ℝ) :
    IsStuartPotential (operatorMisfitPotential bimodalForward invSqrtCov) := by
  refine isStuartPotential_operatorMisfitPotential invSqrtCov ?_ ?_
  · refine ⟨16, by norm_num, fun θ ↦ ?_⟩
    have h0 : |θ 0| ≤ ‖θ‖ := abs_coord_le_norm θ 0
    have h1 : |θ 1| ≤ ‖θ‖ := abs_coord_le_norm θ 1
    have hdiff : |θ 0 - θ 1| ≤ 2 * ‖θ‖ := (abs_sub _ _).trans (by linarith)
    have hsq : (θ 0 - θ 1) ^ 2 ≤ 4 * ‖θ‖ ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
      rw [sq_abs] at this
      linarith
    have hsq_exp : ‖θ‖ ^ 2 ≤ 4 * Real.exp ‖θ‖ := by
      have hhalf : ‖θ‖ / 2 ≤ Real.exp (‖θ‖ / 2) := by linarith [Real.add_one_le_exp (‖θ‖ / 2)]
      have hmul := pow_le_pow_left₀ (by positivity) hhalf 2
      rw [← Real.exp_nat_mul] at hmul
      have h2half : (2 : ℕ) * (‖θ‖ / 2) = ‖θ‖ := by ring
      rw [h2half] at hmul
      have hdiv4 : (‖θ‖ / 2) ^ 2 = ‖θ‖ ^ 2 / 4 := by ring
      linarith
    rw [Real.norm_eq_abs, bimodalForward_def, abs_of_nonneg (sq_nonneg _)]
    calc (θ 0 - θ 1) ^ 2 ≤ 4 * ‖θ‖ ^ 2 := hsq
      _ ≤ 4 * (4 * Real.exp ‖θ‖) := mul_le_mul_of_nonneg_left hsq_exp zero_le_four
      _ = 16 * Real.exp ‖θ‖ := by ring
  · intro R hR
    refine ⟨8 * R + 1, by positivity, fun θ₁ θ₂ hθ₁ hθ₂ ↦ ?_⟩
    rw [Real.norm_eq_abs, bimodalForward_def, bimodalForward_def]
    have hfac : (θ₁ 0 - θ₁ 1) ^ 2 - (θ₂ 0 - θ₂ 1) ^ 2 =
        ((θ₁ 0 - θ₁ 1) + (θ₂ 0 - θ₂ 1)) * ((θ₁ 0 - θ₂ 0) - (θ₁ 1 - θ₂ 1)) := by ring
    rw [hfac, abs_mul]
    have hsum : |(θ₁ 0 - θ₁ 1) + (θ₂ 0 - θ₂ 1)| ≤ 4 * R := by
      calc |(θ₁ 0 - θ₁ 1) + (θ₂ 0 - θ₂ 1)|
          ≤ |θ₁ 0 - θ₁ 1| + |θ₂ 0 - θ₂ 1| := abs_add_le _ _
        _ ≤ (|θ₁ 0| + |θ₁ 1|) + (|θ₂ 0| + |θ₂ 1|) := add_le_add (abs_sub _ _) (abs_sub _ _)
        _ ≤ 4 * R := by
            linarith [abs_coord_le_norm θ₁ 0, abs_coord_le_norm θ₁ 1,
              abs_coord_le_norm θ₂ 0, abs_coord_le_norm θ₂ 1]
    have hdiff : |(θ₁ 0 - θ₂ 0) - (θ₁ 1 - θ₂ 1)| ≤ 2 * ‖θ₁ - θ₂‖ :=
      (abs_sub _ _).trans
        ((add_le_add (abs_coord_le_norm (θ₁ - θ₂) 0)
          (abs_coord_le_norm (θ₁ - θ₂) 1)).trans_eq (two_mul _).symm)
    calc |(θ₁ 0 - θ₁ 1) + (θ₂ 0 - θ₂ 1)| * |(θ₁ 0 - θ₂ 0) - (θ₁ 1 - θ₂ 1)|
        ≤ (4 * R) * (2 * ‖θ₁ - θ₂‖) :=
          mul_le_mul hsum hdiff (abs_nonneg _) (by positivity)
      _ ≤ (8 * R + 1) * ‖θ₁ - θ₂‖ := by nlinarith [norm_nonneg (θ₁ - θ₂)]

/-- Coordinate-swap invariance of `bimodalForward`. -/
theorem bimodalForward_swap (θ : EuclideanSpace ℝ (Fin 2)) :
    bimodalForward (WithLp.toLp 2 ![θ 1, θ 0]) = bimodalForward θ := by
  simp only [bimodalForward_def, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Coordinate-swap invariance of `operatorMisfitPotential bimodalForward invSqrtCov`,
reflecting the bimodal symmetry $(\theta_1, \theta_2) \leftrightarrow (\theta_2, \theta_1)$ of
the posterior. -/
theorem bimodalMisfit_swap_symm (invSqrtCov : ℝ →L[ℝ] ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    operatorMisfitPotential bimodalForward invSqrtCov (WithLp.toLp 2 ![θ 1, θ 0]) u =
      operatorMisfitPotential bimodalForward invSqrtCov θ u := by
  simp only [operatorMisfitPotential_apply, bimodalForward_swap]

end BimodalNonlinear

/-! ### Section 5.3: 2D inverse heat conduction arctan parameterization -/

section InverseHeatConduction

/-- Thermal conductivity parameterization $\kappa(\theta) = 30 + 6 \arctan \theta$ for the 2D
inverse heat conduction problem. -/
def ihcpConductivity (θ : ℝ) : ℝ :=
  30 + 6 * Real.arctan θ

/-- Unfolding equation for `ihcpConductivity`. -/
theorem ihcpConductivity_def (θ : ℝ) :
    ihcpConductivity θ = 30 + 6 * Real.arctan θ := rfl

/-- Uniform ellipticity bounds $20 < \kappa(\theta) < 40$ for `ihcpConductivity` across all
$\theta \in \mathbb{R}$. -/
theorem ihcpConductivity_bounds (θ : ℝ) :
    20 < ihcpConductivity θ ∧ ihcpConductivity θ < 40 := by
  rw [ihcpConductivity_def]
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hlo : -(Real.pi / 2) < Real.arctan θ := Real.neg_pi_div_two_lt_arctan θ
  have hhi : Real.arctan θ < Real.pi / 2 := Real.arctan_lt_pi_div_two θ
  constructor <;> linarith

end InverseHeatConduction

/-! ### Section 5.4: Truncated Karhunen–Loève expansion -/

section KarhunenLoeve

/-- Truncated Karhunen–Loève expansion
$p_N(x) = \sum_{k=1}^N \theta_k \phi_k(x)$ of order $N$. -/
def klExpansion {N : ℕ} (θ : Fin N → ℝ) (φ : Fin N → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ k : Fin N, θ k * φ k x

/-- Unfolding equation for `klExpansion`. -/
theorem klExpansion_def {N : ℕ} (θ : Fin N → ℝ) (φ : Fin N → ℝ → ℝ) (x : ℝ) :
    klExpansion θ φ x = ∑ k : Fin N, θ k * φ k x := rfl

/-- Pointwise Cauchy–Schwarz bound
$|p_N(x)| \le \sqrt{\sum_{k=1}^N \theta_k^2} \sqrt{\sum_{k=1}^N \phi_k(x)^2}$ for the truncated
Karhunen–Loève expansion. -/
theorem klExpansion_abs_le {N : ℕ} (θ : Fin N → ℝ) (φ : Fin N → ℝ → ℝ) (x : ℝ) :
    |klExpansion θ φ x| ≤ √(∑ k : Fin N, θ k ^ 2) * √(∑ k : Fin N, φ k x ^ 2) := by
  rw [klExpansion_def, ← Real.sqrt_sq_eq_abs,
    ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ θ (fun k ↦ φ k x))

end KarhunenLoeve

/-! ### Joint intended-domain non-vacuity witness -/

section NonVacuityWitness

/-- Intended-domain non-vacuity witness: on `EuclideanSpace ℝ (Fin 2)` equipped with the
bivariate Gaussian prior `standardNormal2D` ($\mathcal{N}(0, I_2)$), the bimodal misfit
potential $\Phi(\theta; u) = ((\theta_1 - \theta_2)^2 - u)^2$ and its approximations
$\tilde{\Phi}_N(\theta; u) = (1 + (N+1)^{-1})\Phi(\theta; u)$ with rate $\psi(N) = (N+1)^{-1}$
jointly satisfy all hypotheses and conclusions of the Hellinger, total variation, and PPP
intensity convergence theorems at $u = 4$ and $\gamma = 1$. -/
theorem joint_convergence_nonvacuity_witness :
    let Φ := operatorMisfitPotential bimodalForward (ContinuousLinearMap.id ℝ ℝ)
    let Φ_tilde : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ :=
      fun N θ u ↦ (1 + 1 / ((N : ℝ) + 1)) * Φ θ u
    let ψ : ℕ → ℝ := fun N ↦ 1 / ((N : ℝ) + 1)
    Φ 0 4 ≠ 0 ∧
    (∀ N : ℕ, Φ_tilde N 0 4 ≠ Φ 0 4) ∧
    HasSubquadGrowthAndLocalBound Φ ∧
    HasUniformSubquadGrowthAndLocalBound Φ_tilde ∧
    IsUniformPotentialApprox Φ Φ_tilde ψ ∧
    Tendsto ψ atTop (𝓝 0) ∧
    (∃ C > 0, ∀ N : ℕ,
      paperHellingerDist (bayesianPosterior standardNormal2D Φ 4)
        (approxBayesianPosterior standardNormal2D Φ_tilde N 4) ≤ C * ψ N ∧
      paperTvDist (bayesianPosterior standardNormal2D Φ 4)
        (approxBayesianPosterior standardNormal2D Φ_tilde N 4) ≤ √2 * C * ψ N) ∧
    Tendsto (fun N ↦
      paperTvDist
        (posteriorPPPIntensity 1 (approxBayesianPosterior standardNormal2D Φ_tilde N 4))
        (posteriorPPPIntensity 1 (bayesianPosterior standardNormal2D Φ 4)))
      atTop (𝓝 0) := by
  intro Φ Φ_tilde ψ
  have hprob : IsProbabilityMeasure standardNormal2D := isProbabilityMeasure_standardNormal2D
  have hgauss : IsGaussian standardNormal2D := isGaussian_standardNormal2D
  have hStuart : IsStuartPotential Φ := isStuartPotential_bimodalMisfit (ContinuousLinearMap.id ℝ ℝ)
  have hΦ : HasSubquadGrowthAndLocalBound Φ :=
    IsStuartPotential.hasSubquadGrowthAndLocalBound hStuart
  have hΦ_tilde : HasUniformSubquadGrowthAndLocalBound Φ_tilde := by
    rw [hasUniformSubquadGrowthAndLocalBound_iff]
    refine ⟨fun ε hε r hr ↦ ⟨0, fun N θ u _ ↦ ?_⟩, fun r hr ↦ ?_⟩
    · have h1 : 0 ≤ 1 + 1 / ((N : ℝ) + 1) := by positivity
      have h2 : 0 ≤ Φ θ u := operatorMisfitPotential_nonneg _ _ _ _
      have h3 : 0 ≤ ε * ‖θ‖ ^ 2 := by positivity
      dsimp [Φ_tilde]
      nlinarith
    · obtain ⟨K, hK, hK_ub⟩ := hStuart.upper_bound hr
      refine ⟨2 * K, by positivity, fun N θ u hθ hu ↦ ?_⟩
      have h1 : 1 + 1 / ((N : ℝ) + 1) ≤ 2 := by
        have hle : 1 / ((N : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        linarith
      have h2 : 0 ≤ Φ θ u := operatorMisfitPotential_nonneg _ _ _ _
      dsimp [Φ_tilde]
      nlinarith [hK_ub θ u hθ hu]
  have happrox : IsUniformPotentialApprox Φ Φ_tilde ψ := by
    rw [isUniformPotentialApprox_iff]
    intro ε hε r hr
    set K : ℝ := 32 * (4 / ε ^ 2) + 2 * r ^ 2 + 1
    refine ⟨K, by positivity, fun N θ u hu ↦ ?_⟩
    have hdiff : |Φ θ u - Φ_tilde N θ u| = Φ θ u * ψ N := by
      dsimp [Φ_tilde, ψ]
      have heq : Φ θ u - (1 + 1 / ((N : ℝ) + 1)) * Φ θ u =
          -(Φ θ u * (1 / ((N : ℝ) + 1))) := by ring
      rw [heq, abs_neg, abs_of_nonneg (mul_nonneg (operatorMisfitPotential_nonneg _ _ _ _)
        (by positivity))]
    have hΦ_poly : Φ θ u ≤ 32 * ‖θ‖ ^ 4 + 2 * r ^ 2 := by
      simp only [Φ, operatorMisfitPotential_apply, ContinuousLinearMap.id_apply, Real.norm_eq_abs,
        sq_abs, bimodalForward_def]
      have hd : |θ 0 - θ 1| ≤ 2 * ‖θ‖ :=
        (abs_sub _ _).trans (by linarith [abs_coord_le_norm θ 0, abs_coord_le_norm θ 1])
      have hb : (θ 0 - θ 1) ^ 2 ≤ 4 * ‖θ‖ ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hd 2
        rw [sq_abs] at this
        linarith
      rw [Real.norm_eq_abs] at hu
      have hu_abs : |u| ≤ r := hu.le
      have hsub : |(θ 0 - θ 1) ^ 2 - u| ≤ 4 * ‖θ‖ ^ 2 + r := by
        calc |(θ 0 - θ 1) ^ 2 - u| ≤ |(θ 0 - θ 1) ^ 2| + |u| := abs_sub _ _
          _ ≤ 4 * ‖θ‖ ^ 2 + r := by rw [abs_of_nonneg (sq_nonneg _)]; linarith
      have hsq : ((θ 0 - θ 1) ^ 2 - u) ^ 2 ≤ (4 * ‖θ‖ ^ 2 + r) ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hsub 2
        rw [sq_abs] at this
        exact this
      nlinarith [sq_nonneg (4 * ‖θ‖ ^ 2 - r)]
    have hquartic : ‖θ‖ ^ 4 ≤ (4 / ε ^ 2) * Real.exp (ε * ‖θ‖ ^ 2) := by
      set t : ℝ := (ε / 2) * ‖θ‖ ^ 2
      have ht : 0 ≤ t := by positivity
      have hexp_t : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
      have hsq_t : t ^ 2 ≤ Real.exp (2 * t) := by
        have := pow_le_pow_left₀ ht hexp_t 2
        rw [← Real.exp_nat_mul] at this
        simpa using this
      have h2t : 2 * t = ε * ‖θ‖ ^ 2 := by dsimp [t]; ring
      rw [h2t] at hsq_t
      have hrel : ‖θ‖ ^ 4 = (4 / ε ^ 2) * t ^ 2 := by
        dsimp [t]; field_simp [hε.ne']; ring
      calc ‖θ‖ ^ 4 = (4 / ε ^ 2) * t ^ 2 := hrel
        _ ≤ (4 / ε ^ 2) * Real.exp (ε * ‖θ‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsq_t (by positivity)
    have hΦ_exp : Φ θ u ≤ K * Real.exp (ε * ‖θ‖ ^ 2) := by
      have hexp1 : 1 ≤ Real.exp (ε * ‖θ‖ ^ 2) := Real.one_le_exp (by positivity)
      dsimp [K]
      nlinarith [Real.exp_pos (ε * ‖θ‖ ^ 2)]
    rw [hdiff]
    exact mul_le_mul_of_nonneg_right hΦ_exp (by dsimp [ψ]; positivity)
  have hψ_tendsto : Tendsto ψ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hG_meas : Measurable bimodalForward := by
    have hev := (EuclideanSpace.equiv (Fin 2) ℝ).continuous.measurable
    have h0 : Measurable fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 0 :=
      (continuous_apply 0).measurable.comp hev
    have h1 : Measurable fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 1 :=
      (continuous_apply 1).measurable.comp hev
    exact (h0.sub h1).pow_const 2
  have hΦ_meas : Measurable (fun θ ↦ Φ θ 4) :=
    measurable_operatorMisfitPotential hG_meas _ 4
  have hΦ_tilde_meas : ∀ N : ℕ, Measurable (fun θ ↦ Φ_tilde N θ 4) := fun N ↦
    measurable_const.mul hΦ_meas
  refine ⟨?_, ?_, hΦ, hΦ_tilde, happrox, hψ_tendsto, ?_, ?_⟩
  · simp [Φ, operatorMisfitPotential_apply, bimodalForward_def]
  · intro N
    have hpos : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
    simp only [Φ_tilde, Φ, operatorMisfitPotential_apply, ContinuousLinearMap.id_apply,
      bimodalForward_def, PiLp.zero_apply, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_sub, norm_neg, Real.norm_ofNat]
    linarith
  · exact stuart_hellinger_and_tv_convergence_of_isGaussian hΦ hΦ_tilde 4
      (happrox.isPotentialApproxAt 4) hΦ_meas hΦ_tilde_meas
  · exact tendsto_paperTvDist_posteriorIntensity
      (IsGaussian.exists_integrable_exp_sq standardNormal2D)
      hΦ hΦ_tilde 4 (happrox.isPotentialApproxAt 4) hΦ_meas hΦ_tilde_meas hψ_tendsto zero_le_one

end NonVacuityWitness

/-! ### Compiling counterexamples for Section 3 statement discrepancies -/

section ErrataCounterexamples

private lemma abs_measureReal_sub_le_paperTvDist {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set X} (hs : MeasurableSet s) :
    |μ.real s - ν.real s| ≤ paperTvDist μ ν := by
  have hsub : ∀ t : Set X, |μ.real t - ν.real t| ≤ tvDist (μ.restrict t) (ν.restrict t) :=
    fun t ↦ by
      have ha : μ.real t ≤ tvDist (μ.restrict t) (ν.restrict t) + ν.real t := by
        calc μ.real t = (μ.restrict t).real Set.univ := by simp [Measure.real]
          _ = tvDist (μ.restrict t) 0 := (tvDist_zero_right _).symm
          _ ≤ tvDist (μ.restrict t) (ν.restrict t) + tvDist (ν.restrict t) 0 :=
              tvDist_triangle _ _ _
          _ = tvDist (μ.restrict t) (ν.restrict t) + ν.real t := by simp [Measure.real]
      have hb : ν.real t ≤ tvDist (μ.restrict t) (ν.restrict t) + μ.real t := by
        calc ν.real t = (ν.restrict t).real Set.univ := by simp [Measure.real]
          _ = tvDist 0 (ν.restrict t) := (tvDist_zero_left _).symm
          _ ≤ tvDist 0 (μ.restrict t) + tvDist (μ.restrict t) (ν.restrict t) :=
              tvDist_triangle _ _ _
          _ = tvDist (μ.restrict t) (ν.restrict t) + μ.real t := by
              simp [Measure.real, add_comm]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hcompl : |μ.real sᶜ - ν.real sᶜ| = |μ.real s - ν.real s| := by
    have hμ : μ.real s + μ.real sᶜ = 1 := by
      rw [measureReal_add_measureReal_compl hs, probReal_univ]
    have hν : ν.real s + ν.real sᶜ = 1 := by
      rw [measureReal_add_measureReal_compl hs, probReal_univ]
    rw [show μ.real sᶜ - ν.real sᶜ = -(μ.real s - ν.real s) by linarith, abs_neg]
  rw [paperTvDist_def, ← tvDist_restrict_add_compl hs]
  linarith [hsub s, hsub sᶜ]

private lemma clamp_nonneg (x : ℝ) : 0 ≤ min 1 (max 0 x) :=
  le_min zero_le_one (le_max_left _ _)

private lemma clamp_le_one (x : ℝ) : min 1 (max 0 x) ≤ 1 :=
  min_le_left _ _

private lemma abs_clamp_sub_clamp_le (a b : ℝ) :
    |min 1 (max 0 a) - min 1 (max 0 b)| ≤ |a - b| := by
  have hmono : ∀ {x y : ℝ}, x ≤ y → min 1 (max 0 y) - min 1 (max 0 x) ≤ y - x := by
    intro x y hxy
    have hmax : max 0 y - max 0 x ≤ y - x := by
      rcases le_total y 0 with hy | hy
      · rw [max_eq_left (hxy.trans hy), max_eq_left hy]; linarith
      · rw [max_eq_right hy]; linarith [le_max_right 0 x]
    rcases le_total 1 (max 0 x) with hx | hx
    · rw [min_eq_left (hx.trans (max_le_max_left 0 hxy)), min_eq_left hx]; linarith
    · rw [min_eq_right hx]; linarith [min_le_right (1 : ℝ) (max 0 y)]
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
        (min_le_min_left 1 (max_le_max_left 0 hab))),
      abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]
    exact hmono hab
  · rw [abs_of_nonneg (sub_nonneg.mpr (min_le_min_left 1 (max_le_max_left 0 hba))),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    exact hmono hba

private lemma isStuartPotential_clamp_mul (c : ℝ) (hc : 0 ≤ c) (g : ℝ → ℝ)
    (hg : ∀ x y : ℝ, |g x - g y| ≤ |x - y|) :
    IsStuartPotential (fun θ (_ : ℝ) ↦ c * min 1 (max 0 (g θ))) := by
  refine isStuartPotential_of_nonneg
    (fun θ _ ↦ mul_nonneg hc (clamp_nonneg _))
    (fun _ _ ↦ ⟨c + 1, by positivity, fun θ _ _ _ ↦ by nlinarith [clamp_le_one (g θ)]⟩)
    (fun _ _ ↦ ⟨c + 1, by positivity, fun θ₁ θ₂ _ _ _ _ ↦ by
      rw [← mul_sub, abs_mul, abs_of_nonneg hc, Real.norm_eq_abs]
      calc c * |min 1 (max 0 (g θ₁)) - min 1 (max 0 (g θ₂))|
          ≤ c * |g θ₁ - g θ₂| := mul_le_mul_of_nonneg_left (abs_clamp_sub_clamp_le _ _) hc
        _ ≤ c * |θ₁ - θ₂| := mul_le_mul_of_nonneg_left (hg θ₁ θ₂) hc
        _ ≤ (c + 1) * |θ₁ - θ₂| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)⟩)
    (fun _ _ _ _ ↦ ⟨1, zero_lt_one, fun _ _ _ _ _ ↦ by simp only [sub_self, abs_zero]; positivity⟩)

private lemma hasUniformSubquadGrowthAndLocalBound_clamp_mul
    (c : ℕ → ℝ) (hc0 : ∀ N, 0 ≤ c N) (hc1 : ∀ N, c N ≤ 1) (g : ℕ → ℝ → ℝ) :
    HasUniformSubquadGrowthAndLocalBound (fun N θ (_ : ℝ) ↦ c N * min 1 (max 0 (g N θ))) := by
  rw [hasUniformSubquadGrowthAndLocalBound_iff]
  refine ⟨fun ε _ _ _ ↦ ⟨0, fun N θ _ _ ↦ ?_⟩,
    fun _ _ ↦ ⟨1, zero_lt_one, fun N θ _ _ _ ↦ ?_⟩⟩
  · nlinarith [mul_nonneg (hc0 N) (clamp_nonneg (g N θ)), sq_nonneg ‖θ‖]
  · calc c N * min 1 (max 0 (g N θ))
        ≤ 1 * 1 := mul_le_mul (hc1 N) (clamp_le_one _) (clamp_nonneg _) zero_le_one
      _ = 1 := one_mul 1

private lemma bayesianPosterior_zero_potential {X Y : Type*} [MeasurableSpace X]
    (μ_pr : Measure X) [IsProbabilityMeasure μ_pr] (u : Y) :
    bayesianPosterior μ_pr (fun (_ : X) (_ : Y) ↦ (0 : ℝ)) u = μ_pr := by
  have hZ0 : gibbsPartition μ_pr (fun _ : X ↦ (0 : ℝ)) = 1 := by
    rw [gibbsPartition_eq_integral]; simp
  rw [bayesianPosterior_def, gibbsPosterior_def, weightedGibbsPosterior_def]
  have hfun : (fun θ ↦ ENNReal.ofReal
      (weightedGibbsDensity μ_pr (fun _ ↦ 1) (fun _ ↦ (0 : ℝ)) θ)) = 1 := by
    ext θ
    rw [weightedGibbsDensity_apply, weightedGibbsLikelihood_apply, one_mul,
      ← gibbsPartition_def, hZ0]
    simp
  rw [hfun, withDensity_one]

/-- **Counterexample for Erratum 1 (Theorem 3.1 without quadratic exponential prior
integrability)**: with the heavy-tailed probability prior
$\mu_{\mathrm{pr}} = \sum_{m=0}^\infty p_m \delta_m$ where $p_m \propto (m + 1)^{-3/2}$,
continuous $1$-Lipschitz potentials $\Phi(\theta; u) = 0$ and
$\tilde{\Phi}_N(\theta; u) = \min(1, \max(0, |\theta| - N + 1))$ satisfying `IsStuartPotential`
for every $N$, and rate $\psi(N) = (N + 1)^{-1}$, all standing and literal assumptions of
Theorem 3.1 hold while $d_{\mathrm{TV}}(\mu^0, \tilde{\mu}^0_N) \gtrsim (N + 1)^{-1/2}$,
refuting any $O(\psi(N))$ Hellinger or total variation convergence bound. -/
theorem erratum1_counterexample :
    let w : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1) ^ (-(3 / 2 : ℝ))
    let Z₀ : ℝ := ∑' m : ℕ, w m
    let p : ℕ → ℝ := fun m ↦ w m / Z₀
    let μ_pr : Measure ℝ := Measure.sum fun m : ℕ ↦ ENNReal.ofReal (p m) • Measure.dirac (m : ℝ)
    let Φ : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let Φ_tilde : ℕ → ℝ → ℝ → ℝ := fun N θ _ ↦ min 1 (max 0 (|θ| - (N : ℝ) + 1))
    let ψ : ℕ → ℝ := fun N ↦ 1 / ((N : ℝ) + 1)
    IsProbabilityMeasure μ_pr ∧
    Continuous (fun θ ↦ Φ θ 0) ∧
    (∀ N : ℕ, Continuous (fun θ ↦ Φ_tilde N θ 0)) ∧
    IsStuartPotential Φ ∧
    (∀ N : ℕ, IsStuartPotential (Φ_tilde N)) ∧
    HasSubquadGrowthAndLocalBound Φ ∧
    HasUniformSubquadGrowthAndLocalBound Φ_tilde ∧
    IsUniformPotentialApprox Φ Φ_tilde ψ ∧
    Tendsto ψ atTop (𝓝 0) ∧
    (¬ ∃ C > 0, ∀ N : ℕ,
      paperHellingerDist (bayesianPosterior μ_pr Φ 0)
        (approxBayesianPosterior μ_pr Φ_tilde N 0) ≤ C * ψ N) ∧
    (¬ ∃ C > 0, ∀ N : ℕ,
      paperTvDist (bayesianPosterior μ_pr Φ 0)
        (approxBayesianPosterior μ_pr Φ_tilde N 0) ≤ √2 * C * ψ N) := by
  intro w Z₀ p μ_pr Φ Φ_tilde ψ
  have hw_sum : Summable w := by
    have h0 : Summable (fun m : ℕ ↦ (m : ℝ) ^ (-(3 / 2 : ℝ))) :=
      Real.summable_nat_rpow.mpr (by norm_num)
    simpa [w, Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h0
  have hw_pos : ∀ m : ℕ, 0 < w m := fun m ↦ Real.rpow_pos_of_pos (by positivity) _
  have hZ₀_pos : 0 < Z₀ := hw_sum.tsum_pos (fun m ↦ (hw_pos m).le) 0 (hw_pos 0)
  have hp_sum : Summable p := hw_sum.div_const Z₀
  have hp_pos : ∀ m : ℕ, 0 < p m := fun m ↦ div_pos (hw_pos m) hZ₀_pos
  have hp_tsum : ∑' m : ℕ, p m = 1 := by rw [tsum_div_const, div_self hZ₀_pos.ne']
  have hμ_prob : IsProbabilityMeasure μ_pr := by
    refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ (hp_pos m).le) hp_sum, hp_tsum, ENNReal.ofReal_one]
  have hΦ_cont : Continuous (fun θ ↦ Φ θ 0) := continuous_const
  have hΦN_cont : ∀ N : ℕ, Continuous (fun θ ↦ Φ_tilde N θ 0) := fun N ↦ by
    dsimp [Φ_tilde]; fun_prop
  have hΦ_stuart : IsStuartPotential Φ := by
    simpa [Φ] using isStuartPotential_clamp_mul 0 le_rfl id (fun _ _ ↦ le_rfl)
  have hΦN_stuart : ∀ N : ℕ, IsStuartPotential (Φ_tilde N) := fun N ↦ by
    simpa [Φ_tilde] using isStuartPotential_clamp_mul 1 zero_le_one
      (fun θ ↦ |θ| - (N : ℝ) + 1) fun x y ↦ by
        rw [show (|x| - (N : ℝ) + 1) - (|y| - (N : ℝ) + 1) = |x| - |y| by ring]
        exact abs_abs_sub_abs_le x y
  have hΦ : HasSubquadGrowthAndLocalBound Φ :=
    IsStuartPotential.hasSubquadGrowthAndLocalBound hΦ_stuart
  have hΦ_tilde : HasUniformSubquadGrowthAndLocalBound Φ_tilde := by
    simpa [Φ_tilde] using hasUniformSubquadGrowthAndLocalBound_clamp_mul
      (fun _ ↦ 1) (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) (fun N θ ↦ |θ| - (N : ℝ) + 1)
  have happrox : IsUniformPotentialApprox Φ Φ_tilde ψ := by
    rw [isUniformPotentialApprox_iff]
    intro ε hε _ _
    set K : ℝ := 2 + 1 / ε
    refine ⟨K, by positivity, fun N θ _ _ ↦ ?_⟩
    dsimp [Φ, Φ_tilde, ψ]
    rw [zero_sub, abs_neg, abs_of_nonneg (clamp_nonneg _)]
    by_cases hθ : |θ| ≤ (N : ℝ) - 1
    · rw [max_eq_left (by linarith), min_eq_right zero_le_one]; positivity
    · push Not at hθ
      have hN1 : (N : ℝ) + 1 ≤ |θ| + 2 := by linarith
      have hexp_t : ε * ‖θ‖ ^ 2 + 1 ≤ Real.exp (ε * ‖θ‖ ^ 2) :=
        Real.add_one_le_exp (ε * ‖θ‖ ^ 2)
      have ham : |θ| ≤ ε * θ ^ 2 + 1 / ε := by
        have hmul : ε * |θ| ≤ ε * (ε * θ ^ 2 + 1 / ε) := by
          have h1 : ε * (ε * θ ^ 2 + 1 / ε) = ε ^ 2 * θ ^ 2 + 1 := by field_simp [hε.ne']
          have h2 : 0 ≤ (ε * |θ| - 1) ^ 2 := sq_nonneg _
          have h3 : |θ| ^ 2 = θ ^ 2 := sq_abs θ
          nlinarith [mul_nonneg hε.le (abs_nonneg θ)]
        exact le_of_mul_le_mul_left hmul hε
      have hK_eq : K * (ε * θ ^ 2 + 1) = (ε * θ ^ 2 + 1 / ε) + ε * θ ^ 2 + θ ^ 2 + 2 := by
        dsimp [K]; field_simp [hε.ne']; ring
      have hlin_quad : |θ| + 2 ≤ K * Real.exp (ε * ‖θ‖ ^ 2) := by
        have h1 : |θ| + 2 ≤ K * (ε * θ ^ 2 + 1) := by rw [hK_eq]; nlinarith [sq_nonneg θ]
        rw [show θ ^ 2 = ‖θ‖ ^ 2 by rw [Real.norm_eq_abs, sq_abs]] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left hexp_t (by positivity))
      calc min 1 (max 0 (|θ| - (N : ℝ) + 1))
          ≤ 1 := clamp_le_one _
        _ = ((N : ℝ) + 1) * (1 / ((N : ℝ) + 1)) := by field_simp
        _ ≤ (K * Real.exp (ε * ‖θ‖ ^ 2)) * (1 / ((N : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right (hN1.trans hlin_quad) (by positivity)
  have hψ_tendsto : Tendsto ψ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let _ := hμ_prob
  have hpost0 : bayesianPosterior μ_pr Φ 0 = μ_pr := bayesianPosterior_zero_potential μ_pr 0
  have hpost0_prob : IsProbabilityMeasure (bayesianPosterior μ_pr Φ 0) := by
    rw [hpost0]; exact hμ_prob
  have hpostN_prob : ∀ N : ℕ, IsProbabilityMeasure (approxBayesianPosterior μ_pr Φ_tilde N 0) :=
    fun N ↦ by
      rw [approxBayesianPosterior_def]
      refine isProbabilityMeasure_gibbsPosterior ?_
      refine (integrable_const (1 : ℝ)).mono'
        (Real.measurable_exp.comp (hΦN_cont N).measurable.neg).aestronglyMeasurable
        (ae_of_all _ fun θ ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff, neg_nonpos]
      exact clamp_nonneg _
  have hae_step : ∀ N : ℕ,
      (fun θ : ℝ ↦ Φ_tilde N θ 0) =ᵐ[μ_pr] fun θ ↦ if (N : ℝ) ≤ |θ| then 1 else 0 := by
    intro N
    let step : ℝ → ℝ := fun θ ↦ if (N : ℝ) ≤ |θ| then 1 else 0
    have hs : MeasurableSet {θ : ℝ | (N : ℝ) ≤ |θ|} :=
      measurableSet_le measurable_const continuous_abs.measurable
    have hstep_meas : Measurable step := Measurable.ite hs measurable_const measurable_const
    let E : Set ℝ := {θ : ℝ | Φ_tilde N θ 0 ≠ step θ}
    have hE_eq : E = ((fun θ ↦ Φ_tilde N θ 0 - step θ) ⁻¹' {0})ᶜ := by
      ext θ; simp [E, sub_eq_zero]
    have hE_meas : MeasurableSet E :=
      hE_eq ▸ ((measurableSet_singleton (0 : ℝ)).preimage
        ((hΦN_cont N).measurable.sub hstep_meas)).compl
    have hnat_eq : ∀ m : ℕ, Φ_tilde N (m : ℝ) 0 = step (m : ℝ) := fun m ↦ by
      dsimp [Φ_tilde, step]
      rw [Nat.abs_cast]
      by_cases hm : N ≤ m
      · have hm' : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hm' h, max_eq_right (by linarith),
          min_eq_left (by linarith)]
      · have hm' : ¬ (N : ℝ) ≤ (m : ℝ) := fun h ↦ hm (Nat.cast_le.mp h)
        have hm1 : (m : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.lt_of_not_ge hm
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm', max_eq_left (by linarith),
          min_eq_right zero_le_one]
    have hμE : μ_pr E = 0 := by
      rw [Measure.sum_apply _ hE_meas]
      have hterm0 : ∀ m : ℕ, (ENNReal.ofReal (p m) • Measure.dirac (m : ℝ)) E = 0 := fun m ↦ by
        have hnot : (m : ℝ) ∉ E := not_not.mpr (hnat_eq m)
        simp [smul_apply, Measure.dirac_apply' _ hE_meas, hnot]
      simp [hterm0]
    exact ae_iff.mpr hμE
  set c₀ : ℝ := (1 - Real.exp (-1)) * p 0 * ((2 : ℝ) ^ (-(3 / 2 : ℝ)) / Z₀)
  have hexp1_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hc₀_pos : 0 < c₀ := by
    have h2pow : 0 < (2 : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos zero_lt_two _
    have hp0 := hp_pos 0
    positivity
  have hlower : ∀ N : ℕ, 1 ≤ N →
      c₀ * ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤
        paperTvDist (bayesianPosterior μ_pr Φ 0) (approxBayesianPosterior μ_pr Φ_tilde N 0) := by
    intro N hN
    set s : Set ℝ := {θ : ℝ | (N : ℝ) ≤ |θ|}
    have hs : MeasurableSet s := measurableSet_le measurable_const continuous_abs.measurable
    set T_N : ℝ := ∑' k : ℕ, p (N + k)
    have hT_sum : Summable (fun k : ℕ ↦ p (N + k)) := by
      simpa [Nat.add_comm] using (summable_nat_add_iff N).mpr hp_sum
    have hμ_s : μ_pr s = ENNReal.ofReal T_N := by
      rw [Measure.sum_apply _ hs]
      have hterm : ∀ m : ℕ, ENNReal.ofReal (p m) * Measure.dirac (m : ℝ) s =
          ENNReal.ofReal (if N ≤ m then p m else 0) := fun m ↦ by
        have hmem : (m : ℝ) ∈ s ↔ N ≤ m := by
          simp only [s, Set.mem_ofPred_eq, Nat.abs_cast, Nat.cast_le]
        by_cases hm : N ≤ m
        · rw [Measure.dirac_apply' _ hs, Set.indicator_of_mem (hmem.mpr hm), Pi.one_apply,
            ite_eq_left_iff.mpr fun h ↦ absurd hm h, mul_one]
        · rw [Measure.dirac_apply' _ hs, Set.indicator_of_notMem (fun h ↦ hm (hmem.mp h)),
            ite_eq_right_iff.mpr fun h ↦ absurd h hm, mul_zero, ENNReal.ofReal_zero]
      simp only [smul_apply, smul_eq_mul, hterm]
      have hsum_ite : Summable (fun m : ℕ ↦ if N ≤ m then p m else 0) :=
        Summable.of_nonneg_of_le (fun m ↦ by split_ifs <;> [exact (hp_pos m).le; exact le_rfl])
          (fun m ↦ by split_ifs <;> [exact le_rfl; exact (hp_pos m).le]) hp_sum
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun m ↦ by split_ifs <;> [exact (hp_pos m).le; exact le_rfl]) hsum_ite]
      congr 1
      rw [← hsum_ite.sum_add_tsum_nat_add N]
      have hzero_sum : ∑ i ∈ Finset.range N, (if N ≤ i then p i else 0) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ ite_eq_right_iff.mpr
          fun h ↦ absurd h (not_le.mpr (Finset.mem_range.mp hi))
      have htail_eq : ∑' k : ℕ, (if N ≤ k + N then p (k + N) else 0) = T_N := by
        refine tsum_congr fun k ↦ ?_
        rw [Nat.add_comm k N, ite_eq_left_iff.mpr fun h ↦ absurd (Nat.le_add_right N k) h]
      rw [hzero_sum, zero_add, htail_eq]
    have hT_nonneg : 0 ≤ T_N := tsum_nonneg fun k ↦ (hp_pos (N + k)).le
    have hμ_real_s : μ_pr.real s = T_N := by
      rw [Measure.real, hμ_s, ENNReal.toReal_ofReal hT_nonneg]
    have hμ_real_sc : μ_pr.real sᶜ = 1 - T_N := by
      have hadd : μ_pr.real s + μ_pr.real sᶜ = 1 := by
        rw [measureReal_add_measureReal_compl hs, probReal_univ]
      linarith
    have hT_le : T_N ≤ 1 - p 0 := by
      have hsplit := hp_sum.sum_add_tsum_nat_add N
      rw [hp_tsum] at hsplit
      simp_rw [Nat.add_comm _ N] at hsplit
      have hp0_le : p 0 ≤ ∑ i ∈ Finset.range N, p i :=
        Finset.single_le_sum (fun i _ ↦ (hp_pos i).le) (Finset.mem_range.mpr (by omega))
      dsimp [T_N]; linarith
    have hZN_eq : bayesianPartition μ_pr (Φ_tilde N) 0 = 1 - (1 - Real.exp (-1)) * T_N := by
      rw [bayesianPartition_eq_integral]
      have hae_exp : (fun θ : ℝ ↦ Real.exp (-Φ_tilde N θ 0)) =ᵐ[μ_pr]
          fun θ ↦ s.indicator (fun _ ↦ Real.exp (-1)) θ + sᶜ.indicator (fun _ ↦ (1 : ℝ)) θ := by
        filter_upwards [hae_step N] with θ hθ
        rw [hθ]
        by_cases hθs : θ ∈ s
        · have hθ' : (N : ℝ) ≤ |θ| := hθs
          simp [hθs, hθ']
        · have hθ' : ¬ (N : ℝ) ≤ |θ| := hθs
          simp [hθs, hθ']
      rw [integral_congr_ae hae_exp, integral_add
        ((integrable_const _).indicator hs) ((integrable_const _).indicator hs.compl),
        integral_indicator_const _ hs, integral_indicator_const _ hs.compl,
        smul_eq_mul, smul_eq_mul, hμ_real_s, hμ_real_sc]
      ring
    set Z_N : ℝ := bayesianPartition μ_pr (Φ_tilde N) 0
    have hZN_pos : 0 < Z_N := by
      have : T_N ≤ 1 := by linarith [hp_pos 0]
      nlinarith [Real.exp_pos (-1)]
    have hZN_le_one : Z_N ≤ 1 := by nlinarith
    have _ := hpostN_prob N
    have hpostN_real_s : (approxBayesianPosterior μ_pr Φ_tilde N 0).real s =
        Z_N⁻¹ * Real.exp (-1) * T_N := by
      rw [approxBayesianPosterior_def, gibbsPosterior_def, weightedGibbsPosterior_def,
        Measure.real, withDensity_apply _ hs]
      have hcongr : ∫⁻ θ in s, ENNReal.ofReal
          (weightedGibbsDensity μ_pr (fun _ ↦ 1) (fun θ ↦ Φ_tilde N θ 0) θ) ∂μ_pr =
          ∫⁻ _ in s, ENNReal.ofReal (Z_N⁻¹ * Real.exp (-1)) ∂μ_pr := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem hs, ae_restrict_of_ae (hae_step N)] with θ hθ hθeq
        have hθ' : (N : ℝ) ≤ |θ| := hθ
        rw [weightedGibbsDensity_apply, weightedGibbsLikelihood_apply, one_mul,
          ← gibbsPartition_def, ← bayesianPartition_def]
        change ENNReal.ofReal (Z_N⁻¹ * Real.exp (-Φ_tilde N θ 0)) = _
        rw [hθeq]; simp [Z_N, hθ']
      rw [hcongr, setLIntegral_const, hμ_s, ← ENNReal.ofReal_mul (by positivity),
        ENNReal.toReal_ofReal (by positivity)]
    have hT_lb : ((2 : ℝ) ^ (-(3 / 2 : ℝ)) / Z₀) * ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤ T_N := by
      have hterm_lb : ∀ k ∈ Finset.range (N + 1),
          (2 * ((N : ℝ) + 1)) ^ (-(3 / 2 : ℝ)) / Z₀ ≤ p (N + k) := fun k hk ↦ by
        have hk_le : (k : ℝ) ≤ (N : ℝ) :=
          Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
        exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (by positivity)
          (by push_cast; linarith) (by norm_num)) hZ₀_pos.le
      have hsum_lb : ((N : ℝ) + 1) * ((2 * ((N : ℝ) + 1)) ^ (-(3 / 2 : ℝ)) / Z₀) ≤ T_N := by
        calc ((N : ℝ) + 1) * ((2 * ((N : ℝ) + 1)) ^ (-(3 / 2 : ℝ)) / Z₀)
            = ∑ _ ∈ Finset.range (N + 1), ((2 * ((N : ℝ) + 1)) ^ (-(3 / 2 : ℝ)) / Z₀) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          _ ≤ ∑ k ∈ Finset.range (N + 1), p (N + k) := Finset.sum_le_sum hterm_lb
          _ ≤ T_N := hT_sum.sum_le_tsum (Finset.range (N + 1)) (fun k _ ↦ (hp_pos (N + k)).le)
      rw [Real.mul_rpow zero_le_two (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1)] at hsum_lb
      have hmul : ((N : ℝ) + 1) ^ (1 : ℝ) * ((N : ℝ) + 1) ^ (-(3 / 2 : ℝ)) =
          ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_add (by positivity : (0 : ℝ) < (N : ℝ) + 1)]; congr 1; norm_num
      calc ((2 : ℝ) ^ (-(3 / 2 : ℝ)) / Z₀) * ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ))
          = ((2 : ℝ) ^ (-(3 / 2 : ℝ)) / Z₀) *
              (((N : ℝ) + 1) ^ (1 : ℝ) * ((N : ℝ) + 1) ^ (-(3 / 2 : ℝ))) := by rw [hmul]
        _ = ((N : ℝ) + 1) *
              ((2 : ℝ) ^ (-(3 / 2 : ℝ)) * ((N : ℝ) + 1) ^ (-(3 / 2 : ℝ)) / Z₀) := by
            rw [Real.rpow_one]; ring
        _ ≤ T_N := hsum_lb
    have hdiff_s : (1 - Real.exp (-1)) * p 0 * T_N ≤
        (bayesianPosterior μ_pr Φ 0).real s -
          (approxBayesianPosterior μ_pr Φ_tilde N 0).real s := by
      rw [hpost0, hμ_real_s, hpostN_real_s]
      have hnum : T_N - Z_N⁻¹ * Real.exp (-1) * T_N =
          (1 - Real.exp (-1)) * (1 - T_N) * T_N / Z_N := by
        calc T_N - Z_N⁻¹ * Real.exp (-1) * T_N
            = T_N * (Z_N - Real.exp (-1)) / Z_N := by field_simp [hZN_pos.ne']
          _ = (1 - Real.exp (-1)) * (1 - T_N) * T_N / Z_N := by rw [hZN_eq]; ring
      rw [hnum]
      have hp0_pos := hp_pos 0
      have h1 : 0 ≤ 1 - Real.exp (-1) := sub_nonneg.mpr hexp1_lt.le
      have hnum_nn : 0 ≤ (1 - Real.exp (-1)) * (1 - T_N) * T_N :=
        mul_nonneg (mul_nonneg h1 (by linarith)) hT_nonneg
      have hnum_lb : (1 - Real.exp (-1)) * p 0 * T_N ≤
          (1 - Real.exp (-1)) * (1 - T_N) * T_N := by nlinarith
      calc (1 - Real.exp (-1)) * p 0 * T_N
          ≤ (1 - Real.exp (-1)) * (1 - T_N) * T_N / 1 := by linarith
        _ ≤ (1 - Real.exp (-1)) * (1 - T_N) * T_N / Z_N :=
            div_le_div_of_nonneg_left hnum_nn hZN_pos hZN_le_one
    have hp0_pos := hp_pos 0
    calc c₀ * ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ))
        = (1 - Real.exp (-1)) * p 0 *
            (((2 : ℝ) ^ (-(3 / 2 : ℝ)) / Z₀) * ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ))) := by
          dsimp [c₀]; ring
      _ ≤ (1 - Real.exp (-1)) * p 0 * T_N := mul_le_mul_of_nonneg_left hT_lb (by positivity)
      _ ≤ |(bayesianPosterior μ_pr Φ 0).real s -
            (approxBayesianPosterior μ_pr Φ_tilde N 0).real s| := hdiff_s.trans (le_abs_self _)
      _ ≤ paperTvDist (bayesianPosterior μ_pr Φ 0)
            (approxBayesianPosterior μ_pr Φ_tilde N 0) :=
          abs_measureReal_sub_le_paperTvDist _ _ hs
  have hno_tv : ¬ ∃ C > 0, ∀ N : ℕ,
      paperTvDist (bayesianPosterior μ_pr Φ 0)
        (approxBayesianPosterior μ_pr Φ_tilde N 0) ≤ √2 * C * ψ N := by
    rintro ⟨C, hC_pos, hbound⟩
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((√2 * C / c₀) ^ 2)
    set N : ℕ := N₀ + 1
    have h1 : c₀ * ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤ √2 * C * (1 / ((N : ℝ) + 1)) :=
      (hlower N (by omega)).trans (hbound N)
    have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hpow : ((N : ℝ) + 1) ^ (1 / 2 : ℝ) =
        ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * ((N : ℝ) + 1) := by
      calc ((N : ℝ) + 1) ^ (1 / 2 : ℝ)
          = ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ) + 1) := by congr 1; norm_num
        _ = ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * ((N : ℝ) + 1) := by
            rw [Real.rpow_add hN1_pos, Real.rpow_one]
    have hsqrt_le : ((N : ℝ) + 1) ^ (1 / 2 : ℝ) ≤ √2 * C / c₀ := by
      refine (le_div_iff₀ hc₀_pos).mpr ?_
      calc ((N : ℝ) + 1) ^ (1 / 2 : ℝ) * c₀
          = (c₀ * ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ))) * ((N : ℝ) + 1) := by rw [hpow]; ring
        _ ≤ (√2 * C * (1 / ((N : ℝ) + 1))) * ((N : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right h1 hN1_pos.le
        _ = √2 * C := by field_simp [hN1_pos.ne']
    have hpow2 : (((N : ℝ) + 1) ^ (1 / 2 : ℝ)) ^ 2 = (N : ℝ) + 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN1_pos.le]; norm_num
    have hsq_le : (N : ℝ) + 1 ≤ (√2 * C / c₀) ^ 2 :=
      hpow2 ▸ pow_le_pow_left₀ (Real.rpow_nonneg hN1_pos.le _) hsqrt_le 2
    have hN₀_lt : (N₀ : ℝ) < (N : ℝ) + 1 := by dsimp [N]; push_cast; linarith
    linarith
  have hno_hell : ¬ ∃ C > 0, ∀ N : ℕ,
      paperHellingerDist (bayesianPosterior μ_pr Φ 0)
        (approxBayesianPosterior μ_pr Φ_tilde N 0) ≤ C * ψ N := by
    rintro ⟨C, hC_pos, hhell_bound⟩
    refine hno_tv ⟨C, hC_pos, fun N ↦ ?_⟩
    have _ := hpostN_prob N
    calc paperTvDist (bayesianPosterior μ_pr Φ 0) (approxBayesianPosterior μ_pr Φ_tilde N 0)
        ≤ √2 * paperHellingerDist (bayesianPosterior μ_pr Φ 0)
            (approxBayesianPosterior μ_pr Φ_tilde N 0) :=
          paperTvDist_le_sqrt_two_mul_paperHellingerDist _ _
      _ ≤ √2 * (C * ψ N) := mul_le_mul_of_nonneg_left (hhell_bound N) (Real.sqrt_nonneg _)
      _ = √2 * C * ψ N := by ring
  exact ⟨hμ_prob, hΦ_cont, hΦN_cont, hΦ_stuart, hΦN_stuart, hΦ, hΦ_tilde, happrox,
    hψ_tendsto, hno_hell, hno_tv⟩

/-- **Counterexample for Erratum 2 (missing factor of $2$ in Theorem 3.2)**: under all standing
and Theorem 3.1 hypotheses—with prior $\mu_{\mathrm{pr}} = \frac{1}{2}(\delta_0 + \delta_1)$,
exact potential $\Phi(\theta; u) = 0$, approximate potentials
$\tilde{\Phi}_N(\theta; u) = (N + 1)^{-1} \min(1, \max(0, \theta))$, rate
$\psi(N) = (N + 1)^{-1} \to 0$, $\gamma = 1$, and $f(\theta) = \cos(\pi \theta) \in C_b(\mathbb{R})$
with $\|f\|_\infty = 1$—every $N \in \mathbb{N}$ satisfies
$\|f\|_\infty d_{\mathrm{TV}}(\tilde{\Lambda}_N, \Lambda) <
\left|\int_{\mathbb{R}} f\,\mathrm{d}\tilde{\Lambda}_N -
\int_{\mathbb{R}} f\,\mathrm{d}\Lambda\right|$. -/
theorem erratum2_counterexample :
    let μ_pr : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
    let Φ : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let Φ_tilde : ℕ → ℝ → ℝ → ℝ := fun N θ _ ↦ (1 / ((N : ℝ) + 1)) * min 1 (max 0 θ)
    let ψ : ℕ → ℝ := fun N ↦ 1 / ((N : ℝ) + 1)
    IsProbabilityMeasure μ_pr ∧
    (∃ c > 0, Integrable (fun θ : ℝ ↦ Real.exp (c * ‖θ‖ ^ 2)) μ_pr) ∧
    IsStuartPotential Φ ∧
    (∀ N : ℕ, IsStuartPotential (Φ_tilde N)) ∧
    HasSubquadGrowthAndLocalBound Φ ∧
    HasUniformSubquadGrowthAndLocalBound Φ_tilde ∧
    IsUniformPotentialApprox Φ Φ_tilde ψ ∧
    Tendsto ψ atTop (𝓝 0) ∧
    bayesianPosterior μ_pr Φ 0 ≪ μ_pr ∧
    (∀ N : ℕ, approxBayesianPosterior μ_pr Φ_tilde N 0 ≪ μ_pr) ∧
    ∃ f : BoundedContinuousFunction ℝ ℝ,
      (∀ θ, f θ = Real.cos (Real.pi * θ)) ∧
      ‖f‖ = 1 ∧
      ∀ N : ℕ,
        ‖f‖ * paperTvDist (posteriorPPPIntensity 1 (approxBayesianPosterior μ_pr Φ_tilde N 0))
          (posteriorPPPIntensity 1 (bayesianPosterior μ_pr Φ 0)) <
        |∫ θ, f θ ∂posteriorPPPIntensity 1 (approxBayesianPosterior μ_pr Φ_tilde N 0) -
          ∫ θ, f θ ∂posteriorPPPIntensity 1 (bayesianPosterior μ_pr Φ 0)| := by
  intro μ_pr Φ Φ_tilde ψ
  have hμ_prob : IsProbabilityMeasure μ_pr := by
    refine ⟨?_⟩
    have h0 : ((2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℝ)) Set.univ = 2⁻¹ := by simp
    have h1 : ((2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ)) Set.univ = 2⁻¹ := by simp
    dsimp [μ_pr]
    rw [add_apply]
    simp only [one_div]
    rw [h0, h1, ENNReal.inv_two_add_inv_two]
  have hint_pr : ∀ g : ℝ → ℝ, Integrable g μ_pr ∧ ∫ θ, g θ ∂μ_pr = (g 0 + g 1) / 2 := by
    intro g
    have h0 : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ)) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    have h1 : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    refine ⟨h0.add_measure h1, ?_⟩
    rw [integral_add_measure h0 h1, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul]
    have hhalf : ((1 / 2 : ℝ≥0∞)).toReal = 1 / 2 := by simp
    rw [hhalf]; ring
  have hFernique : ∃ c > 0, Integrable (fun θ : ℝ ↦ Real.exp (c * ‖θ‖ ^ 2)) μ_pr :=
    ⟨1, zero_lt_one, (hint_pr fun θ ↦ Real.exp (1 * ‖θ‖ ^ 2)).1⟩
  have hΦ_stuart : IsStuartPotential Φ := by
    simpa [Φ] using isStuartPotential_clamp_mul 0 le_rfl id (fun _ _ ↦ le_rfl)
  have hΦN_stuart : ∀ N : ℕ, IsStuartPotential (Φ_tilde N) := fun N ↦ by
    simpa [Φ_tilde] using
      isStuartPotential_clamp_mul (1 / ((N : ℝ) + 1)) (by positivity) id (fun _ _ ↦ le_rfl)
  have hΦ : HasSubquadGrowthAndLocalBound Φ :=
    IsStuartPotential.hasSubquadGrowthAndLocalBound hΦ_stuart
  have hΦ_tilde : HasUniformSubquadGrowthAndLocalBound Φ_tilde := by
    simpa [Φ_tilde] using hasUniformSubquadGrowthAndLocalBound_clamp_mul
      (fun N ↦ 1 / ((N : ℝ) + 1)) (fun _ ↦ by positivity)
      (fun N ↦ div_le_one_of_le₀ (by linarith) (by positivity)) (fun _ θ ↦ θ)
  have happrox : IsUniformPotentialApprox Φ Φ_tilde ψ := by
    rw [isUniformPotentialApprox_iff]
    refine fun ε hε _ _ ↦ ⟨1, zero_lt_one, fun N θ _ _ ↦ ?_⟩
    dsimp [Φ, Φ_tilde, ψ]
    rw [zero_sub, abs_neg, abs_of_nonneg (mul_nonneg (by positivity) (clamp_nonneg θ))]
    have hexp1 : 1 ≤ Real.exp (ε * ‖θ‖ ^ 2) := Real.one_le_exp (by positivity)
    calc (1 / ((N : ℝ) + 1)) * min 1 (max 0 θ)
        ≤ (1 / ((N : ℝ) + 1)) * 1 := mul_le_mul_of_nonneg_left (clamp_le_one θ) (by positivity)
      _ = 1 * (1 / ((N : ℝ) + 1)) := by ring
      _ ≤ (1 * Real.exp (ε * ‖θ‖ ^ 2)) * (1 / ((N : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hψ_tendsto : Tendsto ψ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let f : BoundedContinuousFunction ℝ ℝ :=
    { toFun := fun θ ↦ Real.cos (Real.pi * θ)
      continuous_toFun := by fun_prop
      map_bounded' := ⟨2, fun x y ↦ by
        rw [Real.dist_eq]
        have hx1 := Real.neg_one_le_cos (Real.pi * x)
        have hx2 := Real.cos_le_one (Real.pi * x)
        have hy1 := Real.neg_one_le_cos (Real.pi * y)
        have hy2 := Real.cos_le_one (Real.pi * y)
        exact abs_le.mpr ⟨by linarith, by linarith⟩⟩ }
  have hnorm : ‖f‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine (BoundedContinuousFunction.norm_le zero_le_one).mpr fun θ ↦ ?_
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
    · calc (1 : ℝ) = ‖f 0‖ := by simp [f]
        _ ≤ ‖f‖ := BoundedContinuousFunction.norm_coe_le_norm f 0
  refine ⟨hμ_prob, hFernique, hΦ_stuart, hΦN_stuart, hΦ, hΦ_tilde, happrox, hψ_tendsto,
    bayesianPosterior_absolutelyContinuous μ_pr Φ 0,
    fun N ↦ approxBayesianPosterior_absolutelyContinuous μ_pr Φ_tilde N 0,
    f, fun _ ↦ rfl, hnorm, fun N ↦ ?_⟩
  let _ := hμ_prob
  have hppp : ∀ ν : Measure ℝ, posteriorPPPIntensity 1 ν = ν := fun ν ↦ by
    rw [posteriorPPPIntensity_def, ENNReal.ofReal_one, one_smul]
  rw [hppp, hppp]
  set μ₀ : Measure ℝ := bayesianPosterior μ_pr Φ 0
  set μ_N : Measure ℝ := approxBayesianPosterior μ_pr Φ_tilde N 0
  have hZ₀ : bayesianPartition μ_pr Φ 0 = 1 := by
    rw [bayesianPartition_eq_integral]; simp [Φ]
  have hμ₀_eq : μ₀ = μ_pr := bayesianPosterior_zero_potential μ_pr 0
  have hμ₀_prob : IsProbabilityMeasure μ₀ := by rw [hμ₀_eq]; exact hμ_prob
  have hΦN_meas : Measurable (fun θ ↦ Φ_tilde N θ 0) := (hΦN_stuart N).measurable_state 0
  set a : ℝ := Real.exp (-(1 / ((N : ℝ) + 1)))
  have ha_pos : 0 < a := Real.exp_pos _
  have ha_lt : a < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  set Z_N : ℝ := bayesianPartition μ_pr (Φ_tilde N) 0
  have hZN_eq : Z_N = (1 + a) / 2 := by
    rw [show Z_N = bayesianPartition μ_pr (Φ_tilde N) 0 from rfl,
      bayesianPartition_eq_integral, (hint_pr _).2]
    have h0 : Φ_tilde N 0 0 = 0 := by simp [Φ_tilde]
    have h1 : Φ_tilde N 1 0 = 1 / ((N : ℝ) + 1) := by simp [Φ_tilde]
    rw [h0, h1, neg_zero, Real.exp_zero]
  have hZN_pos : 0 < Z_N := by rw [hZN_eq]; linarith
  set w_N : ℝ → ℝ := fun θ ↦ Z_N⁻¹ * Real.exp (-Φ_tilde N θ 0)
  have hwN_nn : ∀ θ, 0 ≤ w_N θ := fun θ ↦ mul_nonneg (inv_nonneg.mpr hZN_pos.le) (Real.exp_nonneg _)
  have hwN_meas : Measurable w_N := measurable_const.mul (Real.measurable_exp.comp hΦN_meas.neg)
  have hw0 : w_N 0 = 2 / (1 + a) := by
    dsimp [w_N]; rw [hZN_eq]
    have h0 : Φ_tilde N 0 0 = 0 := by simp [Φ_tilde]
    rw [h0, neg_zero, Real.exp_zero]; field_simp
  have hw1 : w_N 1 = 2 * a / (1 + a) := by
    dsimp [w_N]; rw [hZN_eq]
    have h1 : Φ_tilde N 1 0 = 1 / ((N : ℝ) + 1) := by simp [Φ_tilde]
    rw [h1]; change ((1 + a) / 2)⁻¹ * a = 2 * a / (1 + a); field_simp
  have hμN_dens : μ_N = μ_pr.withDensity (fun θ ↦ ENNReal.ofReal (w_N θ)) := by
    rw [show μ_N = approxBayesianPosterior μ_pr Φ_tilde N 0 from rfl,
      approxBayesianPosterior_def, gibbsPosterior_def, weightedGibbsPosterior_def]
    congr 1; ext θ
    rw [weightedGibbsDensity_apply, weightedGibbsLikelihood_apply, one_mul,
      ← gibbsPartition_def, ← bayesianPartition_def]
  have hμN_prob : IsProbabilityMeasure μ_N := by
    rw [show μ_N = approxBayesianPosterior μ_pr Φ_tilde N 0 from rfl, approxBayesianPosterior_def]
    refine isProbabilityMeasure_gibbsPosterior ?_
    refine (integrable_const (1 : ℝ)).mono'
      (Real.measurable_exp.comp hΦN_meas.neg).aestronglyMeasurable (ae_of_all _ fun θ ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg (by positivity) (clamp_nonneg θ)
  have hf0 : f 0 = 1 := by simp [f]
  have hf1 : f 1 = -1 := by simp [f]
  have hint_N : ∫ θ, f θ ∂μ_N = (1 - a) / (1 + a) := by
    rw [hμN_dens, TauCeti.Probability.integral_withDensity_ofReal
      hwN_meas.aemeasurable (ae_of_all _ hwN_nn)]
    simp_rw [smul_eq_mul]
    rw [(hint_pr _).2, hf0, hf1, hw0, hw1]; ring
  have hint_0 : ∫ θ, f θ ∂μ₀ = 0 := by rw [hμ₀_eq, (hint_pr f).2, hf0, hf1]; ring
  have htv : paperTvDist μ_N μ₀ = (1 / 2) * ((1 - a) / (1 + a)) := by
    rw [paperTvDist_eq_integral_rnDeriv
      (approxBayesianPosterior_absolutelyContinuous μ_pr Φ_tilde N 0)
      (bayesianPosterior_absolutelyContinuous μ_pr Φ 0)]
    have hrnN := rnDeriv_approxBayesianPosterior (μ_pr := μ_pr) hΦN_meas
    have hrn0 := rnDeriv_bayesianPosterior (μ_pr := μ_pr) (Φ := Φ) (u := 0) measurable_const
    have hae_abs : (fun θ ↦ |(μ_N.rnDeriv μ_pr θ).toReal - (μ₀.rnDeriv μ_pr θ).toReal|) =ᵐ[μ_pr]
        fun θ ↦ |w_N θ - 1| := by
      filter_upwards [hrnN, hrn0] with θ h1 h2
      change |((approxBayesianPosterior μ_pr Φ_tilde N 0).rnDeriv μ_pr θ).toReal -
        ((bayesianPosterior μ_pr Φ 0).rnDeriv μ_pr θ).toReal| = _
      rw [h1, h2, ENNReal.toReal_ofReal (hwN_nn θ), hZ₀, inv_one, one_mul]
      simp [Φ, w_N]
    rw [integral_congr_ae hae_abs, (hint_pr _).2]
    have h0_eq : |w_N 0 - 1| = (1 - a) / (1 + a) := by
      rw [hw0, show 2 / (1 + a) - 1 = (1 - a) / (1 + a) by field_simp; ring,
        abs_of_pos (div_pos (by linarith) (by linarith))]
    have h1_eq : |w_N 1 - 1| = (1 - a) / (1 + a) := by
      rw [hw1, show 2 * a / (1 + a) - 1 = -((1 - a) / (1 + a)) by field_simp; ring,
        abs_neg, abs_of_pos (div_pos (by linarith) (by linarith))]
    rw [h0_eq, h1_eq]; ring
  have hpos_q : 0 < (1 - a) / (1 + a) := div_pos (by linarith) (by linarith)
  rw [hnorm, one_mul, htv, hint_N, hint_0, sub_zero, abs_of_pos hpos_q]
  linarith

/-- **Counterexample for Erratum 3 (Theorem 3.3 proof eq. (11), `Poisson_v1.tex` line 480)**:
writing the joint Laplace functional exponent as $\sum_i \eta(A_i)(e^{-t_i} - 1)$ instead of
$-\sum_i t_i \eta(A_i)$ yields
$\mathbb{E}[\exp(\eta(A_1)(e^{-t_1} - 1))] = \exp(\Lambda(A_1)(e^{e^{-t_1}-1} - 1)) >
\exp(\Lambda(A_1)(e^{-t_1} - 1))$ for $\Lambda = \delta_0$, $A_1 = \mathbb{R}$, and $t_1 = 1$. -/
theorem erratum3_counterexample :
    let μ_pr : Measure ℝ := Measure.dirac (0 : ℝ)
    let Φ : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let Λ : Measure ℝ := posteriorPPPIntensity 1 (bayesianPosterior μ_pr Φ 0)
    let P : Measure ℕ := poissonMeasure 1
    let η : ℕ → Measure ℝ := fun n ↦ (n : ℝ≥0∞) • Measure.dirac 0
    let A : Fin 1 → Set ℝ := fun _ ↦ Set.univ
    let t : Fin 1 → ℝ≥0 := fun _ ↦ 1
    IsProbabilityMeasure μ_pr ∧
    TauCeti.Probability.IsPoissonRandomMeasure P η Λ ∧
    Pairwise (Function.onFun Disjoint A) ∧
    (∀ i, MeasurableSet (A i)) ∧
    ∏ i : Fin 1, Real.exp ((Λ (A i)).toReal * (Real.exp (-(t i : ℝ)) - 1)) <
      ∫ ω, Real.exp (∑ i : Fin 1, (η ω (A i)).toReal * (Real.exp (-(t i : ℝ)) - 1)) ∂P := by
  intro μ_pr Φ Λ P η A t
  have hμ_prob : IsProbabilityMeasure μ_pr := inferInstance
  have hΛ_eq : Λ = ((1 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (0 : ℝ) := by
    have hpost0 : bayesianPosterior μ_pr Φ 0 = μ_pr := bayesianPosterior_zero_potential μ_pr 0
    simp [Λ, hpost0, μ_pr, posteriorPPPIntensity_def]
  have hprm : TauCeti.Probability.IsPoissonRandomMeasure P η Λ := by
    rw [hΛ_eq]
    exact TauCeti.Probability.isPoissonRandomMeasure_smul_dirac (1 : ℝ≥0) (0 : ℝ)
  have hdisj : Pairwise (Function.onFun Disjoint A) :=
    fun i j hij ↦ absurd (Subsingleton.elim i j) hij
  have hmeas : ∀ i, MeasurableSet (A i) := fun _ ↦ MeasurableSet.univ
  set x : ℝ := Real.exp (-1) - 1
  have hlhs : ∏ i : Fin 1, Real.exp ((Λ (A i)).toReal * (Real.exp (-(t i : ℝ)) - 1)) =
      Real.exp x := by
    rw [Fin.prod_univ_one, hΛ_eq]
    simp [A, t, x]
  have hrhs : ∫ ω, Real.exp (∑ i : Fin 1, (η ω (A i)).toReal * (Real.exp (-(t i : ℝ)) - 1)) ∂P =
      Real.exp (Real.exp x - 1) := by
    have hmgf := congr_fun (TauCeti.Probability.mgf_id_map_cast_poissonMeasure (1 : ℝ≥0)) x
    change ∫ y : ℝ, Real.exp (x * y) ∂((poissonMeasure (1 : ℝ≥0)).map Nat.cast) =
      Real.exp (((1 : ℝ≥0) : ℝ) * (Real.exp x - 1)) at hmgf
    rw [integral_map AEMeasurable.of_discrete (by fun_prop)] at hmgf
    simp only [NNReal.coe_one, one_mul] at hmgf
    rw [← hmgf]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [Fin.sum_univ_one]
    have hη_univ : (η ω (A 0)).toReal = (ω : ℝ) := by simp [η, A]
    rw [hη_univ]
    simp [t, x, mul_comm]
  have hx_lt : x < Real.exp x - 1 := by
    have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hx_ne : x ≠ 0 := by dsimp [x]; linarith
    linarith [Real.add_one_lt_exp hx_ne]
  refine ⟨hμ_prob, hprm, hdisj, hmeas, ?_⟩
  rw [hlhs, hrhs]
  exact Real.exp_lt_exp.mpr hx_lt

end ErrataCounterexamples

end Papers.arxiv_2510_05994
