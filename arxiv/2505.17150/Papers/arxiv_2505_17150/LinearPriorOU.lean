module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rembert Daems, Manfred Opper, Guillaume
   Crevecoeur, Tolga Birdal, "Efficient Training of Neural SDEs Using Stochastic Optimal
   Control", arXiv:2505.17150 (v1), https://arxiv.org/abs/2505.17150, DOI:
   https://doi.org/10.14428/esann/2025.es2025-182. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_17150.OptimalControl
public import PaperLib.Probability.Diffusion.OrnsteinUhlenbeckCovariance
public import PaperLib.Probability.KacRiceOneDim.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# One-Dimensional Linear Prior SDE and Ornstein–Uhlenbeck Process

This module formalizes the one-dimensional linear (Ornstein–Uhlenbeck) prior SDE, its pathwise and
Wiener-integral solutions, its exact conditional mean vector and covariance matrix, its exact joint
multivariate Gaussian law at finite observation times, and the resulting closed-form HJBE optimal
control formula from Section 3.1 (`\label{sec:optimal-control}`, Equations 7–11)
of Rembert Daems, Manfred Opper, Guillaume Crevecoeur, and Tolga Birdal, *Efficient Training of
Neural SDEs Using Stochastic Optimal Control* (`arXiv:2505.17150v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_17150.linearPriorDrift1D`, `linearPriorDrift1D_apply`,
  `ornsteinUhlenbeckPathwise_eq_linearPriorIntegral`, `linearPriorOUVec`,
  `linearPriorOUVec_ofLp`, `linearPriorOU_ae_eq_wienerIntegral`: 1D linear prior drift, pathwise
  integral solution, finite-dimensional OU observation vector, and Wiener-integral representation
  (Equations 7–8).
- `Papers.arxiv_2505_17150.linearPriorMean1D`, `linearPriorMean1D_apply`,
  `linearPriorDriftIntegral_eq_linearPriorMean1D`, `linearPriorMean1D_eq_ornsteinUhlenbeckMean`,
  `integral_linearPriorOU_eq_linearPriorMean1D`, `linearPriorMeanVec`, `linearPriorMeanVec_ofLp`,
  `linearPriorMeanDerivVec`, `linearPriorMeanDerivVec_ofLp`, `hasFDerivAt_linearPriorMeanVec`:
  exact conditional mean vector and its Fréchet derivative (`\label{eq:linear-prior-mean}`,
  Equation 9).
- `Papers.arxiv_2505_17150.linearPriorCovIntegral`, `linearPriorCovIntegral_apply`,
  `linearPriorCov`, `linearPriorCov_apply`, `linearPriorCovIntegral_eq_linearPriorCov`,
  `covariance_linearPriorOU_eq_linearPriorCov`, `linearPriorCov_diag_eq_ornsteinUhlenbeckVar`,
  `isSymm_linearPriorCov`, `posSemidef_linearPriorCov`, `posDef_linearPriorCov_add`:
  integral and closed-form conditional covariance matrix, symmetry, positive semidefiniteness, and
  positive definiteness of $\mathbf{C} + \boldsymbol{\Sigma}_0$ (`\label{eq:linear-prior-cov}`,
  Equations 10–11).
- `Papers.arxiv_2505_17150.hasLaw_linearPriorOUVec`,
  `integral_obsLikelihood_linearPriorOUVec_eq`, `linearOptimalControl1D`,
  `linearOptimalControl1D_apply`, `linearOptimalControl1DVec`, `linearOptimalControl1DVec_ofLp`,
  `linearOptimalControl1D_eq_hjbe`, `linearOptimalControl1D_eq_hjbe_of_ouProcess`: exact joint
  multivariate Gaussian law of the OU observation vector, Gaussian marginal likelihood identity,
  and end-to-end closed-form HJBE stochastic optimal control (Equations 7–11 + Proposition 2).

## Source correspondence

- `main.tex` (`\label{sec:optimal-control}`, lines 191–207):
  - Equations (7)–(8): `linearPriorDrift1D`, `ornsteinUhlenbeckPathwise_eq_linearPriorIntegral`,
    `linearPriorOUVec`, `linearPriorOU_ae_eq_wienerIntegral`.
  - Equation (9): `linearPriorMean1D`,
    `linearPriorDriftIntegral_eq_linearPriorMean1D`, `linearPriorMean1D_eq_ornsteinUhlenbeckMean`,
    `integral_linearPriorOU_eq_linearPriorMean1D`, `linearPriorMeanVec`, `linearPriorMeanDerivVec`,
    `hasFDerivAt_linearPriorMeanVec`.
  - Equations (10)–(11):
    `linearPriorCovIntegral`, `linearPriorCov`, `linearPriorCovIntegral_eq_linearPriorCov`,
    `covariance_linearPriorOU_eq_linearPriorCov`, `linearPriorCov_diag_eq_ornsteinUhlenbeckVar`,
    `isSymm_linearPriorCov`, `posSemidef_linearPriorCov`, `posDef_linearPriorCov_add`.
  - Joint OU Gaussian law & Proposition 2 specialization: `hasLaw_linearPriorOUVec`,
    `integral_obsLikelihood_linearPriorOUVec_eq`, `linearOptimalControl1D`,
    `linearOptimalControl1DVec`, `linearOptimalControl1D_eq_hjbe`,
    `linearOptimalControl1D_eq_hjbe_of_ouProcess`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Real Filter Set InnerProductSpace
open TauCeti.Probability (multivariateGaussianPDFReal timeMeasure)
open scoped NNReal ENNReal Topology Matrix RealInnerProductSpace

namespace Papers.arxiv_2505_17150

/-! ### 1. 1D Linear Prior SDE Drift and Pathwise Ornstein–Uhlenbeck Solution -/

section LinearPriorDriftAndOU

/-- One-dimensional affine prior drift $b(x) = -\lambda x + \eta$ for the linear SDE
$\mathrm{d}X(t) = (-\lambda X(t) + \eta)\,\mathrm{d}t + \varsigma\,\mathrm{d}B(t)$
(Equation 7). -/
def linearPriorDrift1D (lam η x : ℝ) : ℝ :=
  -lam * x + η

@[simp]
theorem linearPriorDrift1D_apply (lam η x : ℝ) :
    linearPriorDrift1D lam η x = -lam * x + η := by
  rw [linearPriorDrift1D]

/-- Pathwise integral solution of the 1D linear prior SDE (Equations 7–8):
for $\lambda \ne 0$ and any continuous driving trajectory $s \mapsto W_s(\omega)$, Doob's pathwise
Ornstein–Uhlenbeck process with long-run mean $\mu = \eta / \lambda$ satisfies
$$X(t) = x_0 + \int_0^t (-\lambda X(s) + \eta)\,\mathrm{d}s + \varsigma(W(t) - W(0)).$$ -/
theorem ornsteinUhlenbeckPathwise_eq_linearPriorIntegral {Ω : Type*} {lam : ℝ} (hlam : lam ≠ 0)
    (η ς x₀ : ℝ) {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hWc : Continuous fun s : ℝ≥0 ↦ W s ω) (t : ℝ≥0) :
    ornsteinUhlenbeckPathwise lam (η / lam) ς x₀ W t ω =
      x₀ + (∫ s in (0 : ℝ)..(t : ℝ),
        linearPriorDrift1D lam η
          (ornsteinUhlenbeckPathwise lam (η / lam) ς x₀ W s.toNNReal ω)) +
        ς * (W t ω - W 0 ω) := by
  have h1 := ornsteinUhlenbeckPathwise_eq_integral lam (η / lam) ς x₀ hWc t
  have hint : -lam * (∫ s in (0 : ℝ)..(t : ℝ),
      (ornsteinUhlenbeckPathwise lam (η / lam) ς x₀ W s.toNNReal ω - η / lam)) =
      ∫ s in (0 : ℝ)..(t : ℝ),
        linearPriorDrift1D lam η
          (ornsteinUhlenbeckPathwise lam (η / lam) ς x₀ W s.toNNReal ω) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [linearPriorDrift1D_apply]
    calc
      -lam * (ornsteinUhlenbeckPathwise lam (η / lam) ς x₀ W s.toNNReal ω - η / lam)
        = -lam * ornsteinUhlenbeckPathwise lam (η / lam) ς x₀ W s.toNNReal ω +
            (η / lam) * lam := by ring
      _ = -lam * ornsteinUhlenbeckPathwise lam (η / lam) ς x₀ W s.toNNReal ω + η := by
            rw [div_mul_cancel₀ η hlam]
  linarith [h1, hint]

/-- Finite-dimensional observation-time vector $\mathbf{X}(\mathbf{T}) \in \mathbb{R}^\iota$
formed by evaluating the pathwise Ornstein–Uhlenbeck solution started at $x$ at elapsed times
$T_i - t$ ($i \in \iota$). -/
def linearPriorOUVec {ι Ω : Type*} (lam η ς : ℝ) (t : ℝ≥0) (T : ι → ℝ≥0)
    (B : ℝ≥0 → Ω → ℝ) (x : ℝ) (ω : Ω) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i : ι ↦ ornsteinUhlenbeckPathwise lam (η / lam) ς x B (T i - t) ω)

@[simp]
theorem linearPriorOUVec_ofLp {ι Ω : Type*} (lam η ς : ℝ) (t : ℝ≥0) (T : ι → ℝ≥0)
    (B : ℝ≥0 → Ω → ℝ) (x : ℝ) (ω : Ω) (i : ι) :
    (linearPriorOUVec lam η ς t T B x ω).ofLp i =
      ornsteinUhlenbeckPathwise lam (η / lam) ς x B (T i - t) ω := by
  rw [linearPriorOUVec]

end LinearPriorDriftAndOU

/-! ### 2. Conditional Mean Vector and Wiener-Integral Representation -/

section LinearPriorMean

/-- Exact conditional mean of the 1D linear prior SDE at time $T$ given $X(t) = x$
(`\label{eq:linear-prior-mean}`, Equation 9):
$$m_x(T) = x e^{-\lambda(T - t)} + \frac{\eta}{\lambda}\bigl(1 - e^{-\lambda(T - t)}\bigr).$$ -/
def linearPriorMean1D (lam η t T x : ℝ) : ℝ :=
  x * Real.exp (-lam * (T - t)) + (η / lam) * (1 - Real.exp (-lam * (T - t)))

@[simp]
theorem linearPriorMean1D_apply (lam η t T x : ℝ) :
    linearPriorMean1D lam η t T x =
      x * Real.exp (-lam * (T - t)) + (η / lam) * (1 - Real.exp (-lam * (T - t))) := by
  rw [linearPriorMean1D]

/-- Exact evaluation of the deterministic drift integral in Equation (8) yields the closed-form
mean of Equation (9):
$$x e^{-\lambda(T - t)} + \int_t^T e^{-\lambda(T - s)} \eta\,\mathrm{d}s
  = x e^{-\lambda(T - t)} + \frac{\eta}{\lambda}\bigl(1 - e^{-\lambda(T - t)}\bigr).$$ -/
theorem linearPriorDriftIntegral_eq_linearPriorMean1D {lam : ℝ} (hlam : lam ≠ 0)
    (η t T x : ℝ) :
    x * Real.exp (-lam * (T - t)) + ∫ s in t..T, Real.exp (-lam * (T - s)) * η =
      linearPriorMean1D lam η t T x := by
  have hderiv : ∀ u ∈ uIcc t T,
      HasDerivAt (fun s : ℝ ↦ (η / lam) * Real.exp (-lam * (T - s)))
        (Real.exp (-lam * (T - u)) * η) u := by
    intro u _
    have hlin : HasDerivAt (fun s : ℝ ↦ -lam * (T - s)) lam u := by
      simpa using (((hasDerivAt_id u).const_sub T).const_mul (-lam)).congr_deriv (by ring)
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-lam * (T - s)))
        (Real.exp (-lam * (T - u)) * lam) u := hlin.exp
    refine (hexp.const_mul (η / lam)).congr_deriv ?_
    calc
      (η / lam) * (Real.exp (-lam * (T - u)) * lam)
        = Real.exp (-lam * (T - u)) * ((η / lam) * lam) := by ring
      _ = Real.exp (-lam * (T - u)) * η := by rw [div_mul_cancel₀ η hlam]
  have hint : Continuous fun s : ℝ ↦ Real.exp (-lam * (T - s)) * η := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint.intervalIntegrable _ _),
    sub_self, mul_zero, Real.exp_zero, mul_one, linearPriorMean1D_apply]
  ring

/-- Identification of `linearPriorMean1D` with the canonical Ornstein–Uhlenbeck transition mean
`ornsteinUhlenbeckMean lam (η / lam) (T - t) x`. -/
theorem linearPriorMean1D_eq_ornsteinUhlenbeckMean (lam η t T x : ℝ) :
    linearPriorMean1D lam η t T x = ornsteinUhlenbeckMean lam (η / lam) (T - t) x := by
  rw [linearPriorMean1D_apply, ornsteinUhlenbeckMean_apply]
  ring

/-- Wiener-integral representation of the 1D linear prior SDE solution (Equation 8): for any
Brownian motion `B`, $\lambda \ne 0$, $t \le T$, and $L^2$-kernel
$k(s) = e^{-\lambda((T - t) - s)}$, the pathwise OU process agrees almost surely with
$$x e^{-\lambda(T - t)} + \int_t^T e^{-\lambda(T - s)} \eta\,\mathrm{d}s
  + \varsigma \int_0^{T - t} e^{-\lambda((T - t) - s)}\,\mathrm{d}B(s).$$ -/
theorem linearPriorOU_ae_eq_wienerIntegral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {lam : ℝ} (hlam : lam ≠ 0)
    (η ς x : ℝ) {t T : ℝ≥0} (htT : t ≤ T)
    {kLp : Lp ℝ 2 (timeMeasure (T - t))}
    (hkLp : ⇑kLp =ᵐ[timeMeasure (T - t)]
      fun s : ℝ≥0 ↦ Real.exp (-lam * (((T - t : ℝ≥0) : ℝ) - s))) :
    ornsteinUhlenbeckPathwise lam (η / lam) ς x B (T - t) =ᵐ[P]
      fun ω ↦ x * Real.exp (-lam * ((T : ℝ) - (t : ℝ))) +
        (∫ s in (t : ℝ)..(T : ℝ), Real.exp (-lam * ((T : ℝ) - s)) * η) +
        ς * hB.toIsPreBrownianReal.wienerIntegralL2 (T - t) kLp ω := by
  have hae := hB.ornsteinUhlenbeckPathwise_ae_eq_wienerIntegralL2 lam (η / lam) ς x (T - t) hkLp
  filter_upwards [hae] with ω hω
  rw [hω, NNReal.coe_sub htT, ← linearPriorMean1D_eq_ornsteinUhlenbeckMean lam η (t : ℝ) (T : ℝ) x,
    ← linearPriorDriftIntegral_eq_linearPriorMean1D hlam η (t : ℝ) (T : ℝ) x]

/-- Exact expectation of the 1D linear prior OU process at elapsed time $T - t$ equals
`linearPriorMean1D` (`\label{eq:linear-prior-mean}`, Equation 9). -/
theorem integral_linearPriorOU_eq_linearPriorMean1D {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (lam η ς x : ℝ) {t T : ℝ≥0} (htT : t ≤ T) :
    ∫ ω, ornsteinUhlenbeckPathwise lam (η / lam) ς x B (T - t) ω ∂P =
      linearPriorMean1D lam η (t : ℝ) (T : ℝ) x := by
  rw [hB.integral_ornsteinUhlenbeckPathwise lam (η / lam) ς x (T - t), NNReal.coe_sub htT,
    ← linearPriorMean1D_eq_ornsteinUhlenbeckMean]

/-- Vector of conditional means $\mathbf{m}_x \in \mathbb{R}^\iota$ at observation times $T_i$
(`\label{eq:linear-prior-mean}`, Equation 9). -/
def linearPriorMeanVec {ι : Type*} (lam η t : ℝ) (T : ι → ℝ) (x : ℝ) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i : ι ↦ linearPriorMean1D lam η t (T i) x)

@[simp]
theorem linearPriorMeanVec_ofLp {ι : Type*} (lam η t : ℝ) (T : ι → ℝ) (x : ℝ) (i : ι) :
    (linearPriorMeanVec lam η t T x).ofLp i = linearPriorMean1D lam η t (T i) x := by
  rw [linearPriorMeanVec]

/-- Coordinate sensitivity vector $\partial_x \mathbf{m}_x = \bigl(e^{-\lambda(T_i - t)}\bigr)_i
\in \mathbb{R}^\iota$ of the linear prior mean with respect to the state $x$. -/
def linearPriorMeanDerivVec {ι : Type*} (lam t : ℝ) (T : ι → ℝ) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i : ι ↦ Real.exp (-lam * (T i - t)))

@[simp]
theorem linearPriorMeanDerivVec_ofLp {ι : Type*} (lam t : ℝ) (T : ι → ℝ) (i : ι) :
    (linearPriorMeanDerivVec lam t T).ofLp i = Real.exp (-lam * (T i - t)) := by
  rw [linearPriorMeanDerivVec]

/-- Scalar derivative of the conditional mean $m_x(T)$ with respect to $x$
(`\label{eq:linear-prior-mean}`, Equation 9):
$$\frac{\partial m_x(T)}{\partial x} = e^{-\lambda(T - t)}.$$ -/
theorem hasDerivAt_linearPriorMean1D (lam η t T x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ linearPriorMean1D lam η t T y) (Real.exp (-lam * (T - t))) x := by
  have hfun : (fun y : ℝ ↦ linearPriorMean1D lam η t T y) =
      fun y ↦ y * Real.exp (-lam * (T - t)) + (η / lam) * (1 - Real.exp (-lam * (T - t))) := by
    ext y; rw [linearPriorMean1D_apply]
  rw [hfun]
  simpa using ((hasDerivAt_id x).mul_const (Real.exp (-lam * (T - t)))).add_const
    ((η / lam) * (1 - Real.exp (-lam * (T - t))))

private lemma hasFDerivAt_linearPriorMeanVec {ι : Type*} [Finite ι]
    (lam η t : ℝ) (T : ι → ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ linearPriorMeanVec lam η t T (y.ofLp 0))
      ((EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : ι ↦
          Real.exp (-lam * (T i - t)) •
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).toContinuousLinearMap)) x := by
  have := Fintype.ofFinite ι
  have hcoord : ∀ i : ι, HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ linearPriorMean1D lam η t (T i) (y.ofLp 0))
      (Real.exp (-lam * (T i - t)) •
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).toContinuousLinearMap) x := by
    intro i
    have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y.ofLp 0)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).toContinuousLinearMap x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).toContinuousLinearMap.hasFDerivAt
    simpa [Function.comp_def] using
      (hasDerivAt_linearPriorMean1D lam η t (T i) (x.ofLp 0)).comp_hasFDerivAt x h0
  change HasFDerivAt
    ((EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap ∘
      fun y i ↦ linearPriorMean1D lam η t (T i) (y.ofLp 0))
    ((EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : ι ↦
        Real.exp (-lam * (T i - t)) •
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).toContinuousLinearMap)) x
  exact HasFDerivAt.comp x
    (EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap.hasFDerivAt
    (hasFDerivAt_pi.mpr hcoord)

end LinearPriorMean

/-! ### 3. Conditional Covariance Matrix -/

section LinearPriorCovariance

/-- Integral form of the conditional covariance matrix $\mathbf{C}_{i,j}$
(`\label{eq:linear-prior-cov}`, Equation 10):
$$\mathbf{C}_{i,j} = \varsigma^2 \int_t^{\min(T_i, T_j)}
  e^{-\lambda(T_i - s)} e^{-\lambda(T_j - s)}\,\mathrm{d}s.$$ -/
def linearPriorCovIntegral {ι : Type*} (lam ς t : ℝ) (T : ι → ℝ) (i j : ι) : ℝ :=
  ς ^ 2 * ∫ s in t..min (T i) (T j),
    Real.exp (-lam * (T i - s)) * Real.exp (-lam * (T j - s))

@[simp]
theorem linearPriorCovIntegral_apply {ι : Type*} (lam ς t : ℝ) (T : ι → ℝ) (i j : ι) :
    linearPriorCovIntegral lam ς t T i j =
      ς ^ 2 * ∫ s in t..min (T i) (T j),
        Real.exp (-lam * (T i - s)) * Real.exp (-lam * (T j - s)) := by
  rw [linearPriorCovIntegral]

/-- Closed-form conditional covariance matrix $\mathbf{C} \in \mathbb{R}^{\iota \times \iota}$
(`\label{eq:linear-prior-cov-bis}`, Equation 11):
$$\mathbf{C}_{i,j} = \varsigma^2
  \frac{e^{-\lambda |T_i - T_j|} - e^{-\lambda(T_i + T_j - 2t)}}{2\lambda}.$$ -/
def linearPriorCov {ι : Type*} (lam ς t : ℝ) (T : ι → ℝ) : Matrix ι ι ℝ :=
  fun i j ↦
    ς ^ 2 * ((Real.exp (-lam * |T i - T j|) - Real.exp (-lam * (T i + T j - 2 * t))) / (2 * lam))

@[simp]
theorem linearPriorCov_apply {ι : Type*} (lam ς t : ℝ) (T : ι → ℝ) (i j : ι) :
    linearPriorCov lam ς t T i j =
      ς ^ 2 * ((Real.exp (-lam * |T i - T j|) - Real.exp (-lam * (T i + T j - 2 * t))) /
        (2 * lam)) := by
  rw [linearPriorCov]

/-- Exact evaluation of the covariance integral (`\label{eq:linear-prior-cov}`, Equation 10) yields
the closed-form covariance matrix (`\label{eq:linear-prior-cov-bis}`, Equation 11). -/
theorem linearPriorCovIntegral_eq_linearPriorCov {ι : Type*} {lam : ℝ} (hlam : lam ≠ 0)
    (ς t : ℝ) (T : ι → ℝ) (i j : ι) :
    linearPriorCovIntegral lam ς t T i j = linearPriorCov lam ς t T i j := by
  rw [linearPriorCovIntegral_apply, linearPriorCov_apply]
  congr 1
  have h2lam : 2 * lam ≠ 0 := mul_ne_zero two_ne_zero hlam
  have hint_eq : (∫ s in t..min (T i) (T j),
      Real.exp (-lam * (T i - s)) * Real.exp (-lam * (T j - s))) =
      ∫ s in t..min (T i) (T j),
        Real.exp (-lam * (T i + T j)) * Real.exp (2 * lam * s) := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [hint_eq]
  have hderiv : ∀ u ∈ uIcc t (min (T i) (T j)),
      HasDerivAt (fun s : ℝ ↦ Real.exp (-lam * (T i + T j)) * Real.exp (2 * lam * s) / (2 * lam))
        (Real.exp (-lam * (T i + T j)) * Real.exp (2 * lam * u)) u := by
    intro u _
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * lam * s) (2 * lam) u := by
      simpa using (hasDerivAt_id u).const_mul (2 * lam)
    have hmul := (hlin.exp.const_mul (Real.exp (-lam * (T i + T j)))).div_const (2 * lam)
    refine hmul.congr_deriv ?_
    calc
      Real.exp (-lam * (T i + T j)) * (Real.exp (2 * lam * u) * (2 * lam)) / (2 * lam)
        = Real.exp (-lam * (T i + T j)) * Real.exp (2 * lam * u) * ((2 * lam) / (2 * lam)) := by
            ring
      _ = Real.exp (-lam * (T i + T j)) * Real.exp (2 * lam * u) := by
            rw [div_self h2lam, mul_one]
  have hcont : Continuous fun s : ℝ ↦
      Real.exp (-lam * (T i + T j)) * Real.exp (2 * lam * s) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have hmin : T i + T j - 2 * min (T i) (T j) = |T i - T j| := by
    rcases le_total (T i) (T j) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  have hupper : Real.exp (-lam * (T i + T j)) * Real.exp (2 * lam * min (T i) (T j)) =
      Real.exp (-lam * |T i - T j|) := by
    rw [← Real.exp_add, ← hmin]
    congr 1
    ring
  have hlower : Real.exp (-lam * (T i + T j)) * Real.exp (2 * lam * t) =
      Real.exp (-lam * (T i + T j - 2 * t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hupper, hlower, sub_div]

/-- Exact covariance of the pathwise Ornstein–Uhlenbeck process at elapsed times $T_i - t$ and
$T_j - t$ equals `linearPriorCov` (`\label{eq:linear-prior-cov-bis}`, Equation 11). -/
theorem covariance_linearPriorOU_eq_linearPriorCov {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    {lam : ℝ} (hlam : lam ≠ 0) (η ς x : ℝ) {t : ℝ≥0} {T : ι → ℝ≥0} {i j : ι}
    (hTi : t ≤ T i) (hTj : t ≤ T j) :
    cov[ornsteinUhlenbeckPathwise lam (η / lam) ς x B (T i - t),
      ornsteinUhlenbeckPathwise lam (η / lam) ς x B (T j - t); P] =
      linearPriorCov lam ς (t : ℝ) (fun k ↦ (T k : ℝ)) i j := by
  rw [hB.covariance_ornsteinUhlenbeckPathwise hlam (η / lam) ς x (T i - t) (T j - t),
    NNReal.coe_sub hTi, NNReal.coe_sub hTj, linearPriorCov_apply]
  have habs : |((T j : ℝ) - (t : ℝ)) - ((T i : ℝ) - (t : ℝ))| = |(T i : ℝ) - (T j : ℝ)| := by
    rw [show ((T j : ℝ) - (t : ℝ)) - ((T i : ℝ) - (t : ℝ)) = (T j : ℝ) - (T i : ℝ) by ring,
      abs_sub_comm]
  have hsum : ((T j : ℝ) - (t : ℝ)) + ((T i : ℝ) - (t : ℝ)) =
      (T i : ℝ) + (T j : ℝ) - 2 * (t : ℝ) := by
    ring
  rw [habs, hsum]
  ring

/-- On the diagonal $i = j$, for $\lambda > 0$ and $t \le T_i$, `linearPriorCov` agrees with the
canonical Ornstein–Uhlenbeck variance `ornsteinUhlenbeckVar lam ς (T i - t)`. -/
theorem linearPriorCov_diag_eq_ornsteinUhlenbeckVar {ι : Type*} {lam : ℝ} (hlam : 0 < lam)
    (ς t : ℝ) (T : ι → ℝ) {i : ι} (hTi : t ≤ T i) :
    linearPriorCov lam ς t T i i = (ornsteinUhlenbeckVar lam ς (T i - t) : ℝ) := by
  rw [linearPriorCov_apply, coe_ornsteinUhlenbeckVar hlam (sub_nonneg.mpr hTi),
    sub_self, abs_zero, mul_zero, Real.exp_zero]
  have harg : -lam * (T i + T i - 2 * t) = -2 * lam * (T i - t) := by ring
  rw [harg]
  ring

/-- Symmetry of the conditional covariance matrix $\mathbf{C}$. -/
theorem isSymm_linearPriorCov {ι : Type*} (lam ς t : ℝ) (T : ι → ℝ) :
    (linearPriorCov lam ς t T).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, linearPriorCov_apply, abs_sub_comm, add_comm]

private lemma memLp_linearPriorOUVec {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (lam η ς : ℝ) (t : ℝ≥0) (T : ι → ℝ≥0) (x : ℝ) :
    MemLp (linearPriorOUVec lam η ς t T B x) 2 P := by
  have hpi : MemLp (fun ω (i : ι) ↦ ornsteinUhlenbeckPathwise lam (η / lam) ς x B (T i - t) ω)
      2 P :=
    memLp_pi_iff.mpr fun i ↦ hB.memLp_ornsteinUhlenbeckPathwise lam (η / lam) ς x (T i - t)
  have hcomp : MemLp ((EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap ∘
      fun ω (i : ι) ↦ ornsteinUhlenbeckPathwise lam (η / lam) ς x B (T i - t) ω) 2 P :=
    (EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap.comp_memLp' hpi
  refine hcomp.ae_eq ?_
  filter_upwards with ω
  ext i
  rw [linearPriorOUVec_ofLp]
  rfl

private lemma covMatrix_map_linearPriorOUVec {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Finite ι] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    {lam : ℝ} (hlam : lam ≠ 0) (η ς : ℝ) (t : ℝ≥0) (T : ι → ℝ≥0)
    (hT : ∀ i, t ≤ T i) (x : ℝ) :
    TauCeti.covMatrix (P.map (linearPriorOUVec lam η ς t T B x)) =
      linearPriorCov lam ς (t : ℝ) (fun k ↦ (T k : ℝ)) := by
  have := Fintype.ofFinite ι
  have hae : AEMeasurable (linearPriorOUVec lam η ς t T B x) P :=
    (memLp_linearPriorOUVec hB lam η ς t T x).aestronglyMeasurable.aemeasurable
  ext i j
  rw [TauCeti.covMatrix_apply,
    covariance_map (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).aestronglyMeasurable
      (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) j).aestronglyMeasurable hae]
  exact covariance_linearPriorOU_eq_linearPriorCov hB hlam η ς x (hT i) (hT j)

/-- Positive semidefiniteness of the conditional covariance matrix $\mathbf{C} \succeq 0$ for any
$\lambda \ne 0$ and observation times $T_i \ge t$. -/
theorem posSemidef_linearPriorCov {ι : Type*} [Finite ι] {lam : ℝ} (hlam : lam ≠ 0)
    (ς t : ℝ) (T : ι → ℝ) (hT : ∀ i, t ≤ T i) :
    (linearPriorCov lam ς t T).PosSemidef := by
  have := Fintype.ofFinite ι
  obtain ⟨Ω, mΩ, P, B, _, _, hP, hB, _, _, _⟩ :=
    exists_gluedWiener_ornsteinUhlenbeckCovariance_witness
  let Tnn : ι → ℝ≥0 := fun i ↦ (T i - t).toNNReal
  let X : Ω → EuclideanSpace ℝ ι := linearPriorOUVec lam 0 ς 0 Tnn B 0
  have hX_mem : MemLp X 2 P := memLp_linearPriorOUVec hB lam 0 ς 0 Tnn 0
  have hmap_mem : MemLp id 2 (P.map X) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hX_mem.aestronglyMeasurable.aemeasurable).mpr
      hX_mem
  have hcov_eq : TauCeti.covMatrix (P.map X) = linearPriorCov lam ς t T := by
    rw [covMatrix_map_linearPriorOUVec hB hlam 0 ς 0 Tnn (fun _ ↦ zero_le) 0]
    ext i j
    simp only [linearPriorCov_apply, NNReal.coe_zero, mul_zero, sub_zero, Tnn,
      Real.coe_toNNReal _ (sub_nonneg.mpr (hT i)), Real.coe_toNNReal _ (sub_nonneg.mpr (hT j))]
    have habs : |(T i - t) - (T j - t)| = |T i - T j| := by
      congr 1; ring
    have hsum : (T i - t) + (T j - t) = T i + T j - 2 * t := by ring
    rw [habs, hsum]
  have hpsd := TauCeti.posSemidef_covMatrix (P.map X) hmap_mem
  rwa [hcov_eq] at hpsd

/-- Positive definiteness of the marginal observation covariance matrix
$\mathbf{C} + \boldsymbol{\Sigma}_0 \succ 0$ whenever $\lambda \ne 0$, $T_i \ge t$, and
$\boldsymbol{\Sigma}_0 \succ 0$. -/
theorem posDef_linearPriorCov_add {ι : Type*} [Finite ι]
    {lam : ℝ} (hlam : lam ≠ 0) (ς t : ℝ) (T : ι → ℝ) (hT : ∀ i, t ≤ T i)
    {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) :
    (linearPriorCov lam ς t T + S₀).PosDef := by
  rw [add_comm]
  exact hS₀.add_posSemidef (posSemidef_linearPriorCov hlam ς t T hT)

end LinearPriorCovariance

/-! ### 4. Joint Gaussian Law and End-to-End Stochastic Optimal Control -/

section JointLawAndOptimalControl

private lemma hasGaussianLaw_linearPriorOUVec {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Finite ι] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (lam η ς : ℝ) (t : ℝ≥0) (T : ι → ℝ≥0) (x : ℝ) :
    HasGaussianLaw (linearPriorOUVec lam η ς t T B x) P := by
  classical
  have := Fintype.ofFinite ι
  have hGP : IsGaussianProcess (ornsteinUhlenbeckPathwise lam (η / lam) ς x B) P :=
    hB.isGaussianProcess_ornsteinUhlenbeckPathwise lam (η / lam) ς x
  let I : Finset ℝ≥0 := Finset.univ.image fun i : ι ↦ T i - t
  have hI : HasGaussianLaw
      (fun ω (s : I) ↦ ornsteinUhlenbeckPathwise lam (η / lam) ς x B s ω) P :=
    hGP.hasGaussianLaw I
  let L : (I → ℝ) →L[ℝ] EuclideanSpace ℝ ι :=
    LinearMap.toContinuousLinearMap
      { toFun v := WithLp.toLp 2 fun i : ι ↦
          v ⟨T i - t, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
  have hmap := hI.map_fun L
  refine hmap.congr (Eventually.of_forall fun ω ↦ ?_)
  ext i
  rw [linearPriorOUVec_ofLp]
  rfl

/-- Exact joint multivariate Gaussian law of the Ornstein–Uhlenbeck observation-time vector
$\mathbf{X}(\mathbf{T}) \in \mathbb{R}^\iota$ conditioned on $X(t) = x$:
$$\mathbf{X}(\mathbf{T}) \sim \mathcal{N}(\mathbf{m}_x, \mathbf{C}),$$
where $\mathbf{m}_x$ is `linearPriorMeanVec` (Equation 9) and $\mathbf{C}$ is `linearPriorCov`
(Equations 10–11). -/
theorem hasLaw_linearPriorOUVec {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [DecidableEq ι] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    {lam : ℝ} (hlam : lam ≠ 0) (η ς : ℝ) (t : ℝ≥0) (T : ι → ℝ≥0)
    (hT : ∀ i, t ≤ T i) (x : ℝ) :
    HasLaw (linearPriorOUVec lam η ς t T B x)
      (multivariateGaussian
        (linearPriorMeanVec lam η (t : ℝ) (fun i ↦ (T i : ℝ)) x)
        (linearPriorCov lam ς (t : ℝ) (fun i ↦ (T i : ℝ)))) P := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hG := hasGaussianLaw_linearPriorOUVec hB lam η ς t T x
  have hlaw := ProbabilityTheory.hasLaw_multivariateGaussian_of_hasGaussianLaw hG
  have hint : Integrable (linearPriorOUVec lam η ς t T B x) P :=
    (memLp_linearPriorOUVec hB lam η ς t T x).integrable one_le_two
  have hmean : (∫ ω, linearPriorOUVec lam η ς t T B x ω ∂P) =
      linearPriorMeanVec lam η (t : ℝ) (fun i ↦ (T i : ℝ)) x := by
    ext i
    have hcoord := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint
    change (∫ ω, (linearPriorOUVec lam η ς t T B x ω).ofLp i ∂P) =
      (∫ ω, linearPriorOUVec lam η ς t T B x ω ∂P).ofLp i at hcoord
    simp only [linearPriorOUVec_ofLp] at hcoord
    rw [← hcoord, linearPriorMeanVec_ofLp]
    exact integral_linearPriorOU_eq_linearPriorMean1D hB lam η ς x (hT i)
  rw [hmean, covMatrix_map_linearPriorOUVec hB hlam η ς t T hT x] at hlaw
  exact hlaw

/-- Exact Gaussian marginalization identity for the 1D linear prior Ornstein–Uhlenbeck process:
$$\mathbb{E}_P\bigl[\mathcal{N}(\mathbf{O}; \mathbf{X}(\mathbf{T}), \boldsymbol{\Sigma}_0)\bigr]
  = \mathcal{N}(\mathbf{O}; \mathbf{m}_x, \mathbf{C} + \boldsymbol{\Sigma}_0).$$ -/
theorem integral_obsLikelihood_linearPriorOUVec_eq {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] [DecidableEq ι] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    {lam : ℝ} (hlam : lam ≠ 0) (η ς : ℝ) (t : ℝ≥0) (T : ι → ℝ≥0) (hT : ∀ i, t ≤ T i)
    {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (O : EuclideanSpace ℝ ι) (x : ℝ) :
    (∫ ω, multivariateGaussianPDFReal (linearPriorOUVec lam η ς t T B x ω) S₀ O ∂P) =
      multivariateGaussianPDFReal
        (linearPriorMeanVec lam η (t : ℝ) (fun i ↦ (T i : ℝ)) x)
        (linearPriorCov lam ς (t : ℝ) (fun i ↦ (T i : ℝ)) + S₀) O :=
  integral_obsLikelihood_eq_of_hasLaw_multivariateGaussian
    (hasLaw_linearPriorOUVec hB hlam η ς t T hT x)
    (posSemidef_linearPriorCov hlam ς (t : ℝ) (fun i ↦ (T i : ℝ))
      (fun i ↦ NNReal.coe_le_coe.mpr (hT i)))
    hS₀ O

/-- Closed-form scalar optimal control term $u(x, t)$ for the 1D linear prior SDE
(Equations 5 and 9–11):
$$u(x, t) = \varsigma \bigl\langle \partial_x \mathbf{m}_x,
  (\mathbf{C} + \boldsymbol{\Sigma}_0)^{-1}(\mathbf{O} - \mathbf{m}_x) \bigr\rangle.$$ -/
def linearOptimalControl1D {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam η ς t : ℝ) (T : ι → ℝ) (S₀ : Matrix ι ι ℝ)
    (O : EuclideanSpace ℝ ι) (x : ℝ) : ℝ :=
  ς * ⟪linearPriorMeanDerivVec lam t T,
    (linearPriorCov lam ς t T + S₀)⁻¹.toEuclideanLin (O - linearPriorMeanVec lam η t T x)⟫

@[simp]
theorem linearOptimalControl1D_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam η ς t : ℝ) (T : ι → ℝ) (S₀ : Matrix ι ι ℝ)
    (O : EuclideanSpace ℝ ι) (x : ℝ) :
    linearOptimalControl1D lam η ς t T S₀ O x =
      ς * ⟪linearPriorMeanDerivVec lam t T,
        (linearPriorCov lam ς t T + S₀)⁻¹.toEuclideanLin
          (O - linearPriorMeanVec lam η t T x)⟫ := by
  rw [linearOptimalControl1D]

/-- Vectorized `EuclideanSpace ℝ (Fin 1)` wrapper for the 1D closed-form linear optimal control
`linearOptimalControl1D`. -/
def linearOptimalControl1DVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam η ς : ℝ) (T : ι → ℝ) (S₀ : Matrix ι ι ℝ) (O : EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ≥0) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ linearOptimalControl1D lam η ς (t : ℝ) T S₀ O (x.ofLp 0))

@[simp]
theorem linearOptimalControl1DVec_ofLp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam η ς : ℝ) (T : ι → ℝ) (S₀ : Matrix ι ι ℝ) (O : EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ≥0) (k : Fin 1) :
    (linearOptimalControl1DVec lam η ς T S₀ O x t).ofLp k =
      linearOptimalControl1D lam η ς (t : ℝ) T S₀ O (x.ofLp 0) := by
  rw [linearOptimalControl1DVec]

private lemma linearOptimalControlMatrix_eq_linearOptimalControl1DVec
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam η ς : ℝ) (T : ι → ℝ) (S₀ : Matrix ι ι ℝ) (O : EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ≥0) :
    linearOptimalControlMatrix
        (fun _ ↦ Matrix.of fun _ _ ↦ ς)
        (fun y ↦ linearPriorMeanVec lam η (t : ℝ) T (y.ofLp 0))
        (fun _ ↦ Matrix.of fun i (_ : Fin 1) ↦ Real.exp (-lam * (T i - (t : ℝ))))
        (linearPriorCov lam ς (t : ℝ) T) S₀ O x t =
      linearOptimalControl1DVec lam η ς T S₀ O x t := by
  rw [linearOptimalControlMatrix_apply]
  ext k
  fin_cases k
  rw [linearOptimalControl1DVec_ofLp, linearOptimalControl1D_apply,
    EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
    Fin.sum_univ_one, star_trivial, linearPriorMeanDerivVec_ofLp]
  rw [Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Exact HJBE optimal control for the marginal Gaussian likelihood of the 1D linear prior SDE
coincides with the closed-form formula `linearOptimalControl1DVec`
(Equations 5 and 9–11). -/
theorem linearOptimalControl1D_eq_hjbe {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ℝ} (hlam : lam ≠ 0) (η ς : ℝ) (T : ι → ℝ) (t : ℝ≥0)
    (hT : ∀ i, (t : ℝ) ≤ T i) {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef)
    (O : EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ (Fin 1)) :
    hjbeExactControl (fun _ _ ↦ Matrix.of fun _ _ ↦ ς)
        (fun y s ↦ multivariateGaussianPDFReal
          (linearPriorMeanVec lam η (s : ℝ) T (y.ofLp 0))
          (linearPriorCov lam ς (s : ℝ) T + S₀) O) x t =
      linearOptimalControl1DVec lam η ς T S₀ O x t := by
  have hCS : (linearPriorCov lam ς (t : ℝ) T + S₀).PosDef :=
    posDef_linearPriorCov_add hlam ς (t : ℝ) T hT hS₀
  let A : Matrix ι (Fin 1) ℝ :=
    Matrix.of fun i (_ : Fin 1) ↦ Real.exp (-lam * (T i - (t : ℝ)))
  have hmain := hjbeExactControl_gaussian_eq_linearOptimalControl
    (fun _ ↦ Matrix.of fun (_ _ : Fin 1) ↦ ς)
    (J_x := fun _ ↦ A.toEuclideanLin.toContinuousLinearMap)
    (isSymm_linearPriorCov lam ς (t : ℝ) T) hS₀.isHermitian.isSymm hCS.det_pos O
    ((hasFDerivAt_linearPriorMeanVec lam η (t : ℝ) T x).congr_fderiv (by
      ext v i
      simp [A, Matrix.mulVec, dotProduct])) t
  rw [hjbeExactControl_apply]
  have hmain' : (Matrix.of fun (_ _ : Fin 1) ↦ ς)ᵀ.toEuclideanLin
        (gradient (fun y ↦ Real.log (multivariateGaussianPDFReal
          (linearPriorMeanVec lam η (t : ℝ) T (y.ofLp 0))
          (linearPriorCov lam ς (t : ℝ) T + S₀) O)) x) =
      linearOptimalControlMatrix
        (fun _ ↦ Matrix.of fun (_ _ : Fin 1) ↦ ς)
        (fun y ↦ linearPriorMeanVec lam η (t : ℝ) T (y.ofLp 0))
        (fun _ ↦ A)
        (linearPriorCov lam ς (t : ℝ) T) S₀ O x t := by
    rw [hjbeExactControl_stateIndependent, linearOptimalControlCLM_apply,
      adjoint_toEuclideanLin_apply] at hmain
    rw [hmain, linearOptimalControlMatrix_apply]
  rw [hmain', linearOptimalControlMatrix_eq_linearOptimalControl1DVec]

/-- **End-to-end stochastic optimal control theorem for the 1D linear prior Ornstein–Uhlenbeck
SDE** (Equations 7–11 + Proposition 2): given any Brownian motion $B$ under $P$, $\lambda \ne 0$,
observation times $T_i \ge t$, and positive-definite observation noise covariance
$\boldsymbol{\Sigma}_0 \succ 0$, the exact HJBE posterior control of the prior expectation
$V(y, t) = \mathbb{E}_P\bigl[\mathcal{N}(\mathbf{O}; \mathbf{X}_y(\mathbf{T}),
\boldsymbol{\Sigma}_0)\bigr]$ driven by the pathwise OU solution `linearPriorOUVec` equals the
closed-form control `linearOptimalControl1DVec`. -/
theorem linearOptimalControl1D_eq_hjbe_of_ouProcess {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] [DecidableEq ι] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {lam : ℝ} (hlam : lam ≠ 0) (η ς : ℝ) (t : ℝ≥0)
    (T : ι → ℝ≥0) (hT : ∀ i, t ≤ T i) {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef)
    (O : EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ (Fin 1)) :
    hjbeExactControl (fun _ _ ↦ Matrix.of fun _ _ ↦ ς)
        (fun y _ ↦ ∫ ω, multivariateGaussianPDFReal
          (linearPriorOUVec lam η ς t T B (y.ofLp 0) ω) S₀ O ∂P) x t =
      linearOptimalControl1DVec lam η ς (fun i ↦ (T i : ℝ)) S₀ O x t := by
  let A : Matrix ι (Fin 1) ℝ :=
    Matrix.of fun i (_ : Fin 1) ↦ Real.exp (-lam * ((T i : ℝ) - (t : ℝ)))
  have hmain := hjbeExactControl_hasLaw_gaussian_matrix_eq
    (fun _ ↦ Matrix.of fun (_ _ : Fin 1) ↦ ς)
    (m_x := fun y ↦ linearPriorMeanVec lam η (t : ℝ) (fun i ↦ (T i : ℝ)) (y.ofLp 0))
    (grad_m_x := fun _ ↦ A)
    (fun y ↦ hasLaw_linearPriorOUVec hB hlam η ς t T hT (y.ofLp 0))
    (posSemidef_linearPriorCov hlam ς (t : ℝ) (fun i ↦ (T i : ℝ))
      (fun i ↦ NNReal.coe_le_coe.mpr (hT i)))
    hS₀ O
    ((hasFDerivAt_linearPriorMeanVec lam η (t : ℝ) (fun i ↦ (T i : ℝ)) x).congr_fderiv (by
      ext v i
      simp [A, Matrix.mulVec, dotProduct])) t
  rw [hmain.1, hmain.2, linearOptimalControlMatrix_eq_linearOptimalControl1DVec]

end JointLawAndOptimalControl

end Papers.arxiv_2505_17150
