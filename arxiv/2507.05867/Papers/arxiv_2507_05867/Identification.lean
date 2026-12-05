module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Savin, Elena Ambrosovskaya, Dmitry
   Romaev, Anton Proskurnikov, "Assessing Linear Control Strategies for Zero-Speed Fin Roll
   Damping", arXiv:2507.05867 (v1), https://arxiv.org/abs/2507.05867v1, DOI:
   https://doi.org/10.1016/j.ifacol.2025.11.729. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2507_05867.Defs
public import Papers.arxiv_2507_05867.RollModel

/-!
# Harmonic Control-Moment Comparison and Open-Loop Least-Squares Identification

This module formalizes Sections 4.1–4.2 of Savin, Ambrosovskaya, Romaev, and Proskurnikov,
*Assessing Linear Control Strategies for Zero-Speed Fin Roll Damping* (`arXiv:2507.05867v1`),
covering the harmonic comparison of lift-induced and zero-speed drag fin moments (Fig. 6,
), the open-loop identification model Eq. (15), its
zero-speed and full-speed linear-in-parameters regressor forms, and general least-squares
optimality and unique parameter recovery under persistent excitation.

## Main declarations

* `Papers.arxiv_2507_05867.harmonicFinAngle`, `Papers.arxiv_2507_05867.harmonicFinRate`,
  `Papers.arxiv_2507_05867.hasDerivAt_harmonicFinAngle`:
  harmonic fin deflection trajectory and its angular rate derivative.
* `Papers.arxiv_2507_05867.harmonicLiftMomentAmplitude`,
  `Papers.arxiv_2507_05867.harmonicZeroSpeedMomentAmplitude`,
  `Papers.arxiv_2507_05867.finLiftMoment_harmonic`,
  `Papers.arxiv_2507_05867.finZeroSpeedMoment_harmonic`,
  `Papers.arxiv_2507_05867.harmonicLiftMomentAmplitude_scale_speed`,
  `Papers.arxiv_2507_05867.harmonicLiftMomentAmplitude_lt_zeroSpeed`:
  amplitude, waveform, quadratic speed scaling, and low-speed dominance of the zero-speed drag
  moment over the lift-induced moment.
* `Papers.arxiv_2507_05867.openLoopIdentificationRHS`,
  `Papers.arxiv_2507_05867.satisfiesNormalizedLinearRoll_iff_openLoopIdentificationRHS`,
  `Papers.arxiv_2507_05867.zeroSpeedRegressor`, `Papers.arxiv_2507_05867.zeroSpeedParamVec`,
  `Papers.arxiv_2507_05867.zeroSpeedRegressor_dotProduct_paramVec`,
  `Papers.arxiv_2507_05867.fullSpeedRegressor`, `Papers.arxiv_2507_05867.fullSpeedParamVec`,
  `Papers.arxiv_2507_05867.fullSpeedRegressor_dotProduct_paramVec`,
  `Papers.arxiv_2507_05867.RollModelParams.toZeroSpeedParamVec`:
  open-loop identification dynamics Eq. (15) and its 3-parameter zero-speed and 4-parameter
  full-speed regressor factorizations.
* `Papers.arxiv_2507_05867.leastSquaresLoss`,
  `Papers.arxiv_2507_05867.leastSquaresLoss_eq_dotProduct`,
  `Papers.arxiv_2507_05867.leastSquaresLoss_decomp_of_normalEq`,
  `Papers.arxiv_2507_05867.leastSquaresLoss_min_of_normalEq`,
  `Papers.arxiv_2507_05867.leastSquares_unique_recovery`:
  dimension-polymorphic least-squares objective, normal-equation Pythagorean decomposition,
  global optimality, and unique parameter recovery for positive-definite Gram matrices
  $X^\top X$.

## Source correspondence

* Section 4.1, Fig. 6: `harmonicFinAngle`, `harmonicFinRate`,
  `hasDerivAt_harmonicFinAngle`, `harmonicLiftMomentAmplitude`,
  `harmonicZeroSpeedMomentAmplitude`, `finLiftMoment_harmonic`, `finZeroSpeedMoment_harmonic`,
  `harmonicLiftMomentAmplitude_scale_speed`, `harmonicLiftMomentAmplitude_lt_zeroSpeed`.
* Section 4.2, Eq. (15): `openLoopIdentificationRHS`,
  `satisfiesNormalizedLinearRoll_iff_openLoopIdentificationRHS`, `zeroSpeedRegressor`,
  `zeroSpeedParamVec`, `zeroSpeedRegressor_dotProduct_paramVec`, `fullSpeedRegressor`,
  `fullSpeedParamVec`, `fullSpeedRegressor_dotProduct_paramVec`,
  `RollModelParams.toZeroSpeedParamVec`, `zeroSpeedRegressor_dotProduct_rollModelParams`,
  `leastSquaresLoss`, `leastSquaresLoss_eq_dotProduct`, `leastSquaresLoss_decomp_of_normalEq`,
  `leastSquaresLoss_min_of_normalEq`, `leastSquares_unique_recovery`.
-/

public section

namespace Papers.arxiv_2507_05867

open scoped BigOperators

/-! ## Section 4.1: Harmonic Lift vs. Zero-Speed Drag Moment Comparison (Fig. 6) -/

/-- Harmonic fin deflection trajectory $\delta_f(t) = A_u \sin(\omega_u t)$ used to compare
lift-based and zero-speed drag control moments. -/
noncomputable def harmonicFinAngle (A_u ω_u t : ℝ) : ℝ :=
  A_u * Real.sin (ω_u * t)

theorem harmonicFinAngle_def (A_u ω_u t : ℝ) :
    harmonicFinAngle A_u ω_u t = A_u * Real.sin (ω_u * t) := by rfl

/-- Angular rate $\omega_f(t) = \dot\delta_f(t) = A_u \omega_u \cos(\omega_u t)$ of a harmonically
oscillating fin. -/
noncomputable def harmonicFinRate (A_u ω_u t : ℝ) : ℝ :=
  A_u * ω_u * Real.cos (ω_u * t)

theorem harmonicFinRate_def (A_u ω_u t : ℝ) :
    harmonicFinRate A_u ω_u t = A_u * ω_u * Real.cos (ω_u * t) := by rfl

/-- The time derivative of `harmonicFinAngle A_u ω_u` at time $t$ is
`harmonicFinRate A_u ω_u t`. -/
theorem hasDerivAt_harmonicFinAngle (A_u ω_u t : ℝ) :
    HasDerivAt (harmonicFinAngle A_u ω_u) (harmonicFinRate A_u ω_u t) t := by
  have hfn : harmonicFinAngle A_u ω_u = fun s => A_u * Real.sin (ω_u * s) := by
    funext s
    exact harmonicFinAngle_def A_u ω_u s
  rw [hfn, harmonicFinRate_def]
  have h1 : HasDerivAt (fun s : ℝ => ω_u * s) ω_u t := by
    simpa using (hasDerivAt_id t).const_mul ω_u
  have h2 : HasDerivAt (fun s : ℝ => Real.sin (ω_u * s)) (Real.cos (ω_u * t) * ω_u) t :=
    (Real.hasDerivAt_sin (ω_u * t)).comp t h1
  convert h2.const_mul A_u using 1
  ring

/-- Peak lift-moment amplitude
$M_{\mathrm{lift},\max}(V_f) = \frac{1}{2} \rho V_f^2 S_f l_f C^\delta A_u$ under harmonic fin
oscillation of amplitude $A_u$. -/
noncomputable def harmonicLiftMomentAmplitude (ρ V_f S_f l_f C_δ A_u : ℝ) : ℝ :=
  (ρ * V_f ^ 2 / 2) * S_f * l_f * C_δ * A_u

theorem harmonicLiftMomentAmplitude_def (ρ V_f S_f l_f C_δ A_u : ℝ) :
    harmonicLiftMomentAmplitude ρ V_f S_f l_f C_δ A_u =
      (ρ * V_f ^ 2 / 2) * S_f * l_f * C_δ * A_u := by rfl

/-- Peak zero-speed drag-moment amplitude
$M_{\mathrm{zero},\max} = l_f S_f k (A_u \omega_u)^2$ under harmonic fin oscillation of amplitude
$A_u$ and angular frequency $\omega_u$, independent of vessel speed $V_f$. -/
def harmonicZeroSpeedMomentAmplitude (l_f S_f k A_u ω_u : ℝ) : ℝ :=
  l_f * S_f * k * (A_u * ω_u) ^ 2

theorem harmonicZeroSpeedMomentAmplitude_def (l_f S_f k A_u ω_u : ℝ) :
    harmonicZeroSpeedMomentAmplitude l_f S_f k A_u ω_u =
      l_f * S_f * k * (A_u * ω_u) ^ 2 := by rfl

/-- Under harmonic fin motion $\delta_f(t) = A_u \sin(\omega_u t)$, the lift-induced moment is a
pure sine wave $M_{\mathrm{lift},\max}(V_f) \sin(\omega_u t)$ in phase with $\delta_f(t)$. -/
theorem finLiftMoment_harmonic (ρ V_f S_f l_f C_δ A_u ω_u t : ℝ) :
    finLiftMoment ρ V_f S_f l_f (linearLiftCoeff C_δ) (harmonicFinAngle A_u ω_u t) =
      harmonicLiftMomentAmplitude ρ V_f S_f l_f C_δ A_u * Real.sin (ω_u * t) := by
  rw [finLiftMoment_def, linearLiftCoeff_def, harmonicFinAngle_def,
    harmonicLiftMomentAmplitude_def]
  ring

/-- Under harmonic fin motion with $A_u \omega_u \ge 0$, the zero-speed drag moment is the
phase-shifted non-harmonic waveform
$M_{\mathrm{zero},\max} \cos(\omega_u t) |\cos(\omega_u t)|$. -/
theorem finZeroSpeedMoment_harmonic {A_u ω_u : ℝ} (hAω : 0 ≤ A_u * ω_u)
    (l_f S_f k t : ℝ) :
    finZeroSpeedMoment l_f S_f (quadZeroSpeedCoeff k) (harmonicFinRate A_u ω_u t) =
      harmonicZeroSpeedMomentAmplitude l_f S_f k A_u ω_u *
        (Real.cos (ω_u * t) * |Real.cos (ω_u * t)|) := by
  rw [finZeroSpeedMoment_def, quadZeroSpeedCoeff_def, harmonicFinRate_def,
    harmonicZeroSpeedMomentAmplitude_def, abs_mul, abs_of_nonneg hAω]
  ring

/-- The amplitude of the lift-induced fin moment scales quadratically with inflow speed $V_f$. -/
theorem harmonicLiftMomentAmplitude_scale_speed (c ρ V_f S_f l_f C_δ A_u : ℝ) :
    harmonicLiftMomentAmplitude ρ (c * V_f) S_f l_f C_δ A_u =
      c ^ 2 * harmonicLiftMomentAmplitude ρ V_f S_f l_f C_δ A_u := by
  rw [harmonicLiftMomentAmplitude_def, harmonicLiftMomentAmplitude_def]
  ring

/-- At low vessel speed ($\rho C^\delta V_f^2 < 2 k A_u \omega_u^2$), the zero-speed drag moment
amplitude strictly dominates the lift-induced moment amplitude. -/
theorem harmonicLiftMomentAmplitude_lt_zeroSpeed
    {ρ V_f S_f l_f C_δ k A_u ω_u : ℝ}
    (hS : 0 < S_f) (hl : 0 < l_f) (hA : 0 < A_u)
    (hV : ρ * C_δ * V_f ^ 2 < 2 * k * A_u * ω_u ^ 2) :
    harmonicLiftMomentAmplitude ρ V_f S_f l_f C_δ A_u <
      harmonicZeroSpeedMomentAmplitude l_f S_f k A_u ω_u := by
  rw [harmonicLiftMomentAmplitude_def, harmonicZeroSpeedMomentAmplitude_def]
  have hfactor : 0 < S_f * l_f * A_u / 2 := by positivity
  have hmul := mul_lt_mul_of_pos_right hV hfactor
  linarith

/-! ## Section 4.2: Open-Loop Identification Model Eq. (15) and Least-Squares Estimation -/

/-- Right-hand side of the open-loop roll angular acceleration identification model
$\ddot\theta = -2 n_\theta \dot\theta - \omega_0^2 \theta + k_1 V_f^2 \delta_f +
k_{02} \dot\delta_f |\dot\delta_f|$. -/
def openLoopIdentificationRHS (n_θ ω₀_sq k₁ k₀₂ V_f θ θ' δ_f ω_f : ℝ) : ℝ :=
  -2 * n_θ * θ' - ω₀_sq * θ + k₁ * V_f ^ 2 * δ_f + k₀₂ * ω_f * |ω_f|

theorem openLoopIdentificationRHS_def (n_θ ω₀_sq k₁ k₀₂ V_f θ θ' δ_f ω_f : ℝ) :
    openLoopIdentificationRHS n_θ ω₀_sq k₁ k₀₂ V_f θ θ' δ_f ω_f =
      -2 * n_θ * θ' - ω₀_sq * θ + k₁ * V_f ^ 2 * δ_f + k₀₂ * ω_f * |ω_f| := by rfl

/-- With zero wave disturbance and the decomposed lift-plus-drag fin control moment, the
normalized linear roll dynamics is equivalent to the open-loop identification equation with
$n_\theta = \nu_\theta \omega_0$, $k_1 = \rho S_f l_f C^\delta / (2 J_{xx})$, and
$k_{02} = l_f S_f k / J_{xx}$. -/
theorem satisfiesNormalizedLinearRoll_iff_openLoopIdentificationRHS
    (ν_θ ω₀ J_xx ρ V_f S_f l_f C_δ k : ℝ)
    (δ_f ω_f θ θ' θ'' : ℝ → ℝ) (t : ℝ) :
    SatisfiesNormalizedLinearRoll ν_θ ω₀ J_xx (fun _ => 0)
        (fun s => finControlMoment ρ V_f S_f l_f
          (linearLiftCoeff C_δ) (quadZeroSpeedCoeff k) (δ_f s) (ω_f s))
        θ θ' θ'' t ↔
      θ'' t = openLoopIdentificationRHS (rollDampingRate ν_θ ω₀) (ω₀ ^ 2)
        (ρ * S_f * l_f * C_δ / (2 * J_xx)) (l_f * S_f * k / J_xx)
        V_f (θ t) (θ' t) (δ_f t) (ω_f t) := by
  rw [satisfiesNormalizedLinearRoll_iff, add_zero, finControlMoment_full_div_inertia,
    openLoopIdentificationRHS_def, rollDampingRate_def]
  constructor <;> intro h <;> linarith

/-- Three-component regressor vector
$\phi(\theta, \dot\theta, \omega_f) = (-2\dot\theta, -\theta, \omega_f |\omega_f|)^\top$
for zero-speed ($V_f = 0$) roll identification. -/
def zeroSpeedRegressor (θ θ' ω_f : ℝ) : Fin 3 → ℝ :=
  ![-2 * θ', -θ, ω_f * |ω_f|]

theorem zeroSpeedRegressor_def (θ θ' ω_f : ℝ) :
    zeroSpeedRegressor θ θ' ω_f = ![-2 * θ', -θ, ω_f * |ω_f|] := by rfl

/-- Three-component parameter vector $\vartheta = (n_\theta, \omega_0^2, k_{02})^\top$ estimated
by least-squares identification at zero vessel speed. -/
def zeroSpeedParamVec (n_θ ω₀_sq k₀₂ : ℝ) : Fin 3 → ℝ :=
  ![n_θ, ω₀_sq, k₀₂]

theorem zeroSpeedParamVec_def (n_θ ω₀_sq k₀₂ : ℝ) :
    zeroSpeedParamVec n_θ ω₀_sq k₀₂ = ![n_θ, ω₀_sq, k₀₂] := by rfl

/-- At zero speed ($V_f = 0$), the open-loop roll identification model is linear in the parameter
vector $\vartheta = (n_\theta, \omega_0^2, k_{02})^\top$:
$\ddot\theta = \phi(\theta, \dot\theta, \omega_f)^\top \vartheta$. -/
theorem zeroSpeedRegressor_dotProduct_paramVec (n_θ ω₀_sq k₁ k₀₂ θ θ' δ_f ω_f : ℝ) :
    dotProduct (zeroSpeedRegressor θ θ' ω_f) (zeroSpeedParamVec n_θ ω₀_sq k₀₂) =
      openLoopIdentificationRHS n_θ ω₀_sq k₁ k₀₂ 0 θ θ' δ_f ω_f := by
  rw [zeroSpeedRegressor_def, zeroSpeedParamVec_def, openLoopIdentificationRHS_def]
  simp [Fin.sum_univ_three, dotProduct]
  ring

/-- Embed a `RollModelParams` triple $(\omega_0, \nu_\theta, k_{02})$ into the three-component
zero-speed identification parameter vector $(n_\theta, \omega_0^2, k_{02})^\top$ with
$n_\theta = \nu_\theta \omega_0$. -/
def RollModelParams.toZeroSpeedParamVec (p : RollModelParams) : Fin 3 → ℝ :=
  zeroSpeedParamVec p.dampingRate p.freqSq p.k₀₂

theorem RollModelParams.toZeroSpeedParamVec_def (p : RollModelParams) :
    p.toZeroSpeedParamVec = zeroSpeedParamVec p.dampingRate p.freqSq p.k₀₂ := by rfl

/-- The inner product of the zero-speed regressor with `p.toZeroSpeedParamVec` reproduces the
zero-speed open-loop roll acceleration model parameterized by `p`. -/
theorem zeroSpeedRegressor_dotProduct_rollModelParams (p : RollModelParams)
    (k₁ θ θ' δ_f ω_f : ℝ) :
    dotProduct (zeroSpeedRegressor θ θ' ω_f) p.toZeroSpeedParamVec =
      openLoopIdentificationRHS p.dampingRate p.freqSq k₁ p.k₀₂ 0 θ θ' δ_f ω_f := by
  rw [RollModelParams.toZeroSpeedParamVec_def]
  exact zeroSpeedRegressor_dotProduct_paramVec p.dampingRate p.freqSq k₁ p.k₀₂ θ θ' δ_f ω_f

/-- Four-component regressor vector
$\phi(V_f, \theta, \dot\theta, \delta_f, \omega_f) =
(-2\dot\theta, -\theta, V_f^2 \delta_f, \omega_f |\omega_f|)^\top$
for full-speed open-loop roll identification. -/
def fullSpeedRegressor (V_f θ θ' δ_f ω_f : ℝ) : Fin 4 → ℝ :=
  ![-2 * θ', -θ, V_f ^ 2 * δ_f, ω_f * |ω_f|]

theorem fullSpeedRegressor_def (V_f θ θ' δ_f ω_f : ℝ) :
    fullSpeedRegressor V_f θ θ' δ_f ω_f = ![-2 * θ', -θ, V_f ^ 2 * δ_f, ω_f * |ω_f|] := by rfl

/-- Four-component parameter vector $\vartheta = (n_\theta, \omega_0^2, k_1, k_{02})^\top$
estimated by least-squares identification across arbitrary vessel speeds $V_f$. -/
def fullSpeedParamVec (n_θ ω₀_sq k₁ k₀₂ : ℝ) : Fin 4 → ℝ :=
  ![n_θ, ω₀_sq, k₁, k₀₂]

theorem fullSpeedParamVec_def (n_θ ω₀_sq k₁ k₀₂ : ℝ) :
    fullSpeedParamVec n_θ ω₀_sq k₁ k₀₂ = ![n_θ, ω₀_sq, k₁, k₀₂] := by rfl

/-- At arbitrary vessel speed $V_f$, the open-loop roll identification model is linear in the
four-component parameter vector $\vartheta = (n_\theta, \omega_0^2, k_1, k_{02})^\top$:
$\ddot\theta = \phi(V_f, \theta, \dot\theta, \delta_f, \omega_f)^\top \vartheta$. -/
theorem fullSpeedRegressor_dotProduct_paramVec (n_θ ω₀_sq k₁ k₀₂ V_f θ θ' δ_f ω_f : ℝ) :
    dotProduct (fullSpeedRegressor V_f θ θ' δ_f ω_f) (fullSpeedParamVec n_θ ω₀_sq k₁ k₀₂) =
      openLoopIdentificationRHS n_θ ω₀_sq k₁ k₀₂ V_f θ θ' δ_f ω_f := by
  rw [fullSpeedRegressor_def, fullSpeedParamVec_def, openLoopIdentificationRHS_def]
  simp [Fin.sum_univ_four, dotProduct]
  ring

/-! ## General Least-Squares Optimality and Unique Parameter Recovery -/

/-- Sum of squared residuals $\sum_{i \in m} ((X \vartheta)_i - Y_i)^2$ for a finite-sample
design matrix $X \in \mathbb{R}^{m \times p}$ and observation vector $Y \in \mathbb{R}^m$. -/
def leastSquaresLoss {m p : Type*} [Fintype m] [Fintype p]
    (X : Matrix m p ℝ) (Y : m → ℝ) (ϑ : p → ℝ) : ℝ :=
  ∑ i : m, (X.mulVec ϑ i - Y i) ^ 2

theorem leastSquaresLoss_def {m p : Type*} [Fintype m] [Fintype p]
    (X : Matrix m p ℝ) (Y : m → ℝ) (ϑ : p → ℝ) :
    leastSquaresLoss X Y ϑ = ∑ i : m, (X.mulVec ϑ i - Y i) ^ 2 := by rfl

/-- The least-squares objective equals the Euclidean dot product of the residual vector
$X \vartheta - Y$ with itself. -/
theorem leastSquaresLoss_eq_dotProduct {m p : Type*} [Fintype m] [Fintype p]
    (X : Matrix m p ℝ) (Y : m → ℝ) (ϑ : p → ℝ) :
    leastSquaresLoss X Y ϑ = dotProduct (X.mulVec ϑ - Y) (X.mulVec ϑ - Y) := by
  rw [leastSquaresLoss_def, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [sq]

/-- Pythagorean decomposition of the least-squares objective around any solution $\hat\vartheta$
of the normal equations $X^\top X \hat\vartheta = X^\top Y$:
$\|X \vartheta - Y\|_2^2 = \|X \hat\vartheta - Y\|_2^2 +
\|X (\vartheta - \hat\vartheta)\|_2^2$. -/
theorem leastSquaresLoss_decomp_of_normalEq {m p : Type*} [Fintype m] [Fintype p]
    (X : Matrix m p ℝ) (Y : m → ℝ) {ϑ_hat : p → ℝ}
    (hnorm : (X.transpose * X).mulVec ϑ_hat = X.transpose.mulVec Y)
    (ϑ : p → ℝ) :
    leastSquaresLoss X Y ϑ =
      leastSquaresLoss X Y ϑ_hat + ∑ i : m, (X.mulVec (ϑ - ϑ_hat) i) ^ 2 := by
  have horth : dotProduct (X.mulVec (ϑ - ϑ_hat)) (X.mulVec ϑ_hat - Y) = 0 := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec]
    have hvec : X.vecMul (X.mulVec ϑ_hat - Y) = 0 := by
      rw [← Matrix.mulVec_transpose, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hnorm, sub_self]
    rw [hvec, zero_dotProduct]
  have hsum_orth :
      (∑ i : m, (X.mulVec (ϑ - ϑ_hat) i) * (X.mulVec ϑ_hat i - Y i)) = 0 := horth
  rw [leastSquaresLoss_def, leastSquaresLoss_def]
  have hpoint : ∀ i : m,
      (X.mulVec ϑ i - Y i) ^ 2 =
        (X.mulVec ϑ_hat i - Y i) ^ 2 + (X.mulVec (ϑ - ϑ_hat) i) ^ 2 +
          2 * ((X.mulVec (ϑ - ϑ_hat) i) * (X.mulVec ϑ_hat i - Y i)) := by
    intro i
    have hsub : X.mulVec (ϑ - ϑ_hat) i = X.mulVec ϑ i - X.mulVec ϑ_hat i := by
      rw [Matrix.mulVec_sub, Pi.sub_apply]
    rw [hsub]
    ring
  simp_rw [hpoint, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_orth, mul_zero, add_zero]

/-- Any solution $\hat\vartheta$ of the normal equations $X^\top X \hat\vartheta = X^\top Y$
globally minimizes the least-squares residual loss over all parameter vectors
$\vartheta \in \mathbb{R}^p$. -/
theorem leastSquaresLoss_min_of_normalEq {m p : Type*} [Fintype m] [Fintype p]
    (X : Matrix m p ℝ) (Y : m → ℝ) {ϑ_hat : p → ℝ}
    (hnorm : (X.transpose * X).mulVec ϑ_hat = X.transpose.mulVec Y)
    (ϑ : p → ℝ) :
    leastSquaresLoss X Y ϑ_hat ≤ leastSquaresLoss X Y ϑ := by
  rw [leastSquaresLoss_decomp_of_normalEq X Y hnorm ϑ]
  have hnonneg : 0 ≤ ∑ i : m, (X.mulVec (ϑ - ϑ_hat) i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

/-- Under persistent excitation ($X^\top X$ positive definite) and noiseless observations
$Y = X \vartheta_{\mathrm{true}}$, the least-squares normal-equation estimator uniquely recovers
the true parameter vector $\hat\vartheta = \vartheta_{\mathrm{true}}$. -/
theorem leastSquares_unique_recovery {m p : Type*} [Fintype m] [Fintype p]
    (X : Matrix m p ℝ) {ϑ_true ϑ_hat : p → ℝ}
    (hpd : (X.transpose * X).PosDef)
    (hnorm : (X.transpose * X).mulVec ϑ_hat = X.transpose.mulVec (X.mulVec ϑ_true)) :
    ϑ_hat = ϑ_true :=
  hpd.mulVec_injective (hnorm.trans (Matrix.mulVec_mulVec ϑ_true X.transpose X))

end Papers.arxiv_2507_05867
