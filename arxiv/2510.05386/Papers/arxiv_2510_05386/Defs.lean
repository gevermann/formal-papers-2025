module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikil Foss, Andrew Lamperski, "A Neural
   Network Algorithm for KL Divergence Estimation with Quantitative Error Bounds",
   arXiv:2510.05386 (v1), https://arxiv.org/abs/2510.05386. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.BarronRidge
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Core Definitions and Assumptions for KL Divergence Estimation via Random Features

This module defines the mathematical objects, constants, algorithm iterations, and standing
regularity/support assumptions from Foss and Lamperski (`arXiv:2510.05386v1`), together with
a self-contained `@[simp]` and evaluation API.

## Main declarations

- `signReal`: scalar sign function (reusing `Real.relu` and `Real.reluRidgeNet` from
  `PaperLib.Analysis.Approximation.BarronRidge`).
- `randomFeature`, `rfNet`, `klObjective`: random-feature map $\phi(x)$, single-hidden-layer
  network $\psi(x, \theta) = \phi(x)^\top \theta = \mathrm{reluRidgeNet}\,\theta\,w\,b\,0\,x$,
  and convex Donsker–Varadhan objective $f(\theta)$.
- `fourierSmoothnessNorm`, `fourierSmoothnessNormReal`: Fourier smoothness norm $\|g\|_{F^k}$.
- `sphereArea`, `sphereHalfArea`, `approxConst`, `paramBoundConst`: geometric and approximation
  constants $A_{n-1}$, $H_{n-1}$, $\kappa$, and $C_\Theta$.
- `paramBox`, `boxProj`, `algGradEst`, `algStepTheta`, `algStepZ`, `algIter`, `algAvgTheta`:
  parameter constraint set $\Theta$, Euclidean box projection $\Pi_\Theta$, and stochastic
  approximation updates $(\theta_k, z_k)$ and Cesàro average $\overline{\theta}_T$.
- `HasBallSupport`, `HasSmoothLogRatio`: standing support and smoothness assumptions on
  $(\mathbb{P}, \mathbb{Q})$.
- `diamTheta`, `zInterval`, `diamZ`, `lipZ`, `gradBoundG`, `lipF`, `varBoundNu`,
  `b1Const`, `b2Const`, `b3Const`, `b4Const`, `optAlpha`, `optR`, `beta1Const`, `beta2Const`:
  optimization and error-bound constants.

## Source correspondence

- `algorithm.tex` (`\label{eq:randomFeature}`, `\label{eq:objective}`, `\label{eq:algorithm}`,
  `\label{eq:Fnorm}`, `\label{as:support}`, `\label{as:smooth}`, `\label{eq:estErrorBound}`,
  `\label{eq:constraints}`, `\label{thm:main}`).
- `elementary.tex` (`\label{eq:spherical}`), `approximation.tex` (`\label{lem:optLinear}`),
  `mainProof.tex` (`\label{lem:constants}`).

## Formalization notes

In `algorithm.tex` (`\label{thm:main}`), the printed formulas for $b_1, b_2, b_3, b_4$ contain
constant-factor misprints relative to `lem:constants` and `lem:cvx` in `mainProof.tex`; both the
corrected constants `b1Const`–`b4Const` and the raw printed constants `b1RawPaper`–`b4RawPaper`
are defined here.
-/

namespace Papers.arxiv_2510_05386

open MeasureTheory Set
open scoped ENNReal FourierTransform

public section

/-! ### Scalar Sign Function -/

/-- The real sign function $\mathrm{sign}(t) \in \{-1, 0, 1\}$. -/
noncomputable def signReal (t : ℝ) : ℝ :=
  if 0 < t then 1 else if t < 0 then -1 else 0

lemma signReal_def (t : ℝ) :
    signReal t = if 0 < t then 1 else if t < 0 then -1 else 0 := by
  unfold signReal; rfl

@[simp]
lemma signReal_zero : signReal 0 = 0 := by
  simp [signReal]

@[simp]
lemma signReal_of_pos {t : ℝ} (ht : 0 < t) : signReal t = 1 := by
  simp [signReal, ht]

@[simp]
lemma signReal_of_neg {t : ℝ} (ht : t < 0) : signReal t = -1 := by
  have hnot : ¬ (0 < t) := not_lt.mpr ht.le
  simp [signReal, hnot, ht]

lemma signReal_neg (t : ℝ) : signReal (-t) = -signReal t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hpos : 0 < -t := neg_pos.mpr ht
    simp [ht, hpos]
  · simp
  · have hneg : -t < 0 := neg_neg_of_pos ht
    simp [ht, hneg]

lemma signReal_sub_neg (t : ℝ) : signReal t - signReal (-t) = 2 * signReal t := by
  rw [signReal_neg]
  ring

lemma abs_signReal_le_one (t : ℝ) : |signReal t| ≤ 1 := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · simp [ht]
  · simp
  · simp [ht]

lemma mul_signReal_self (t : ℝ) : t * signReal t = |t| := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · simp [ht, abs_of_neg ht]
  · simp
  · simp [ht, abs_of_pos ht]

/-! ### Random Feature Neural Network and Variational Objective -/

/-- Random feature vector $\phi(x) = (\sigma(w_i^\top x + b_i))_{i=1}^m \in \mathbb{R}^m$. -/
noncomputable def randomFeature {n m : ℕ}
    (w : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ Real.relu (inner ℝ (w i) x + b i))

@[simp]
lemma randomFeature_apply {n m : ℕ}
    (w : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    (randomFeature w b x).ofLp i = Real.relu (inner ℝ (w i) x + b i) := by
  unfold randomFeature; rfl

/-- Single-hidden-layer random feature neural network $\psi(x, \theta) = \phi(x)^\top \theta$. -/
noncomputable def rfNet {n m : ℕ}
    (w : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (θ : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.reluRidgeNet θ.ofLp w b 0 x

lemma rfNet_eq_reluRidgeNet {n m : ℕ}
    (w : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (θ : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    rfNet w b θ x = Real.reluRidgeNet θ.ofLp w b 0 x := by
  unfold rfNet; rfl

lemma rfNet_def {n m : ℕ}
    (w : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (θ : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    rfNet w b θ x = inner ℝ (randomFeature w b x) θ := by
  rw [rfNet_eq_reluRidgeNet, Real.reluRidgeNet_def, zero_add, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [randomFeature_apply]

lemma rfNet_eq_sum {n m : ℕ}
    (w : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (θ : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    rfNet w b θ x = ∑ i : Fin m, (θ.ofLp i) * Real.relu (inner ℝ (w i) x + b i) := by
  rw [rfNet_eq_reluRidgeNet, Real.reluRidgeNet_def, zero_add]

/-- Negated Donsker–Varadhan variational objective
$f(\theta) = -\mathbb{E}_{\mathbb{P}}[\phi(x)^\top \theta]
+ \log(\mathbb{E}_{\mathbb{Q}}[e^{\phi(y)^\top \theta}])$. -/
noncomputable def klObjective {n m : ℕ}
    (P Q : Measure (EuclideanSpace ℝ (Fin n)))
    (w : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (θ : EuclideanSpace ℝ (Fin m)) : ℝ :=
  -(∫ x, rfNet w b θ x ∂P) + Real.log (∫ y, Real.exp (rfNet w b θ y) ∂Q)

lemma klObjective_def {n m : ℕ}
    (P Q : Measure (EuclideanSpace ℝ (Fin n)))
    (w : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (θ : EuclideanSpace ℝ (Fin m)) :
    klObjective P Q w b θ =
      -(∫ x, rfNet w b θ x ∂P) + Real.log (∫ y, Real.exp (rfNet w b θ y) ∂Q) := by
  unfold klObjective; rfl

/-! ### Fourier Smoothness Norm and Sphere Geometric Constants -/

/-- Fourier smoothness norm $\|g\|_{F^k} = \mathrm{ess\,sup}_{\omega \in \mathbb{R}^n}
|\hat{g}(\omega)| (1 + (2\pi \|\omega\|_2)^k)$ for complex-valued functions. -/
noncomputable def fourierSmoothnessNorm {n : ℕ} (k : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → ℂ) : ℝ≥0∞ :=
  essSup (fun ω : EuclideanSpace ℝ (Fin n) ↦
    ENNReal.ofReal (‖𝓕 g ω‖ * (1 + (2 * Real.pi * ‖ω‖) ^ k))) volume

lemma fourierSmoothnessNorm_def {n : ℕ} (k : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → ℂ) :
    fourierSmoothnessNorm k g =
      essSup (fun ω : EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal (‖𝓕 g ω‖ * (1 + (2 * Real.pi * ‖ω‖) ^ k))) volume := by
  unfold fourierSmoothnessNorm; rfl

/-- Fourier smoothness norm $\|g\|_{F^k}$ for real-valued functions
$g : \mathbb{R}^n \to \mathbb{R}$. -/
noncomputable def fourierSmoothnessNormReal {n : ℕ} (k : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ≥0∞ :=
  fourierSmoothnessNorm k (fun x ↦ (g x : ℂ))

lemma fourierSmoothnessNormReal_def {n : ℕ} (k : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    fourierSmoothnessNormReal k g = fourierSmoothnessNorm k (fun x ↦ (g x : ℂ)) := by
  unfold fourierSmoothnessNormReal; rfl

/-- Surface area $A_{n-1} = \frac{2\pi^{n/2}}{\Gamma(n/2)}$ of the unit sphere
$\mathbb{S}^{n-1}$. -/
noncomputable def sphereArea (n : ℕ) : ℝ :=
  TauCeti.roundSphereVolume (n - 1)

lemma sphereArea_def (n : ℕ) : sphereArea n = TauCeti.roundSphereVolume (n - 1) := by
  unfold sphereArea; rfl

lemma sphereArea_pos (n : ℕ) : 0 < sphereArea n :=
  TauCeti.roundSphereVolume_pos (n - 1)

lemma sphereArea_eq {n : ℕ} (hn : 1 ≤ n) :
    sphereArea n = 2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) := by
  unfold sphereArea
  rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]
  have hcast : (((n - 1 : ℕ) : ℝ) + 1) = (n : ℝ) := by
    rw [Nat.cast_sub hn, Nat.cast_one]
    ring
  rw [hcast]

/-- Normalization constant $H_{n-1} = \frac{2\pi^{(n-1)/2}}{\Gamma((n+1)/2)}$ appearing in
optimal $L^\infty(\mathbb{S}^{n-1})$ linear feature representations. -/
noncomputable def sphereHalfArea (n : ℕ) : ℝ :=
  2 * Real.pi ^ (((n : ℝ) - 1) / 2) / Real.Gamma (((n : ℝ) + 1) / 2)

lemma sphereHalfArea_def (n : ℕ) :
    sphereHalfArea n = 2 * Real.pi ^ (((n : ℝ) - 1) / 2) / Real.Gamma (((n : ℝ) + 1) / 2) := by
  unfold sphereHalfArea; rfl

lemma sphereHalfArea_pos {n : ℕ} (hn : 1 ≤ n) : 0 < sphereHalfArea n := by
  unfold sphereHalfArea
  refine div_pos (mul_pos zero_lt_two (Real.rpow_pos_of_pos Real.pi_pos _)) ?_
  refine Real.Gamma_pos_of_pos ?_
  have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  linarith

/-- Approximation error constant $\kappa$ from `\eqref{eq:estErrorBound}`. -/
noncomputable def approxConst (n : ℕ) (R ρ : ℝ) : ℝ :=
  (16 * R ^ 2 + 32 * R + 21 * Real.sqrt n * R + 36) *
    (2 * sphereArea n / (2 * Real.pi) ^ n) * ρ

lemma approxConst_def (n : ℕ) (R ρ : ℝ) :
    approxConst n R ρ =
      (16 * R ^ 2 + 32 * R + 21 * Real.sqrt n * R + 36) *
        (2 * sphereArea n / (2 * Real.pi) ^ n) * ρ := by
  unfold approxConst; rfl

/-- Parameter constraint constant $C_\Theta$ from `\eqref{eq:estErrorBound}`. -/
noncomputable def paramBoundConst (n : ℕ) (R ρ : ℝ) : ℝ :=
  (2 * R + 4 + 3 * Real.sqrt n + 4 * R⁻¹) *
    (2 * sphereArea n / (2 * Real.pi) ^ n) * ρ

lemma paramBoundConst_def (n : ℕ) (R ρ : ℝ) :
    paramBoundConst n R ρ =
      (2 * R + 4 + 3 * Real.sqrt n + 4 * R⁻¹) *
        (2 * sphereArea n / (2 * Real.pi) ^ n) * ρ := by
  unfold paramBoundConst; rfl

lemma approxConst_pos {n : ℕ} {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) :
    0 < approxConst n R ρ := by
  unfold approxConst
  refine mul_pos (mul_pos ?_ ?_) hρ
  · have h1 : 0 ≤ 16 * R ^ 2 := by positivity
    have h2 : 0 ≤ 32 * R := by positivity
    have h3 : 0 ≤ 21 * Real.sqrt n * R := by positivity
    linarith
  · exact div_pos (mul_pos zero_lt_two (sphereArea_pos n)) (pow_pos (by positivity) n)

lemma paramBoundConst_pos {n : ℕ} {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) :
    0 < paramBoundConst n R ρ := by
  unfold paramBoundConst
  refine mul_pos (mul_pos ?_ ?_) hρ
  · have h1 : 0 ≤ 2 * R := by positivity
    have h2 : 0 ≤ 3 * Real.sqrt n := by positivity
    have h3 : 0 ≤ 4 * R⁻¹ := by positivity
    linarith
  · exact div_pos (mul_pos zero_lt_two (sphereArea_pos n)) (pow_pos (by positivity) n)

/-! ### Constraint Set, Box Projection, and Algorithm Iterates -/

/-- Parameter box $\Theta = \{c \in \mathbb{R}^m \mid \forall i, |c_i| \le C_\Theta / m\}$. -/
def paramBox (m : ℕ) (CΘ : ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {θ | ∀ i : Fin m, |(θ.ofLp i)| ≤ CΘ / (m : ℝ)}

lemma mem_paramBox_iff {m : ℕ} {CΘ : ℝ} {θ : EuclideanSpace ℝ (Fin m)} :
    θ ∈ paramBox m CΘ ↔ ∀ i : Fin m, |(θ.ofLp i)| ≤ CΘ / (m : ℝ) := by
  unfold paramBox; rfl

/-- Coordinatewise Euclidean orthogonal projection onto $[-B, B]^m$. -/
noncomputable def boxProj {m : ℕ} (B : ℝ)
    (θ : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ max (-B) (min B (θ.ofLp i)))

@[simp]
lemma boxProj_apply {m : ℕ} (B : ℝ) (θ : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (boxProj B θ).ofLp i = max (-B) (min B (θ.ofLp i)) := by
  unfold boxProj; rfl

lemma boxProj_mem_paramBox {m : ℕ} {CΘ : ℝ} (hC : 0 ≤ CΘ)
    (θ : EuclideanSpace ℝ (Fin m)) :
    boxProj (CΘ / (m : ℝ)) θ ∈ paramBox m CΘ := by
  intro i
  have hB : 0 ≤ CΘ / (m : ℝ) := div_nonneg hC (Nat.cast_nonneg m)
  simp only [boxProj_apply, abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (neg_le_self hB) (min_le_left _ _)

/-- Stochastic gradient ascent direction
$F(\theta, z, \zeta) = \phi(x) - \frac{1}{z} e^{\phi(y)^\top \theta} \phi(y)$
for $\zeta = (x, y)$. -/
noncomputable def algGradEst {n m : ℕ}
    (w : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (θ : EuclideanSpace ℝ (Fin m)) (z : ℝ)
    (ζ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) :=
  randomFeature w b ζ.1 -
    (z⁻¹ * Real.exp (rfNet w b θ ζ.2)) • randomFeature w b ζ.2

lemma algGradEst_def {n m : ℕ}
    (w : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (θ : EuclideanSpace ℝ (Fin m)) (z : ℝ)
    (ζ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    algGradEst w b θ z ζ =
      randomFeature w b ζ.1 -
        (z⁻¹ * Real.exp (rfNet w b θ ζ.2)) • randomFeature w b ζ.2 := by
  unfold algGradEst; rfl

/-- Single parameter update
$\theta_{k+1} = \Pi_\Theta(\theta_k + \alpha r F(\theta_k, z_k, \zeta_k))$. -/
noncomputable def algStepTheta {n m : ℕ}
    (CΘ α r : ℝ) (w : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (θ : EuclideanSpace ℝ (Fin m)) (z : ℝ)
    (ζ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) :=
  boxProj (CΘ / (m : ℝ)) (θ + (α * r) • algGradEst w b θ z ζ)

lemma algStepTheta_def {n m : ℕ}
    (CΘ α r : ℝ) (w : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (θ : EuclideanSpace ℝ (Fin m)) (z : ℝ)
    (ζ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    algStepTheta CΘ α r w b θ z ζ =
      boxProj (CΘ / (m : ℝ)) (θ + (α * r) • algGradEst w b θ z ζ) := by
  unfold algStepTheta; rfl

/-- Single normalization-constant update
$z_{k+1} = z_k + \alpha (e^{\phi(y_k)^\top \theta_k} - z_k)$. -/
noncomputable def algStepZ {n m : ℕ}
    (α : ℝ) (w : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (θ : EuclideanSpace ℝ (Fin m)) (z : ℝ)
    (ζ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  z + α * (Real.exp (rfNet w b θ ζ.2) - z)

lemma algStepZ_def {n m : ℕ}
    (α : ℝ) (w : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (θ : EuclideanSpace ℝ (Fin m)) (z : ℝ)
    (ζ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    algStepZ α w b θ z ζ = z + α * (Real.exp (rfNet w b θ ζ.2) - z) := by
  unfold algStepZ; rfl

/-- Joint trajectory $(\theta_k, z_k)_{k \ge 0}$ of the KL divergence estimation algorithm. -/
noncomputable def algIter {n m : ℕ}
    (CΘ α r : ℝ) (w : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin m)) (z₀ : ℝ)
    (ζ : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin m) × ℝ
  | 0 => (θ₀, z₀)
  | k + 1 =>
    let st := algIter CΘ α r w b θ₀ z₀ ζ k
    (algStepTheta CΘ α r w b st.1 st.2 (ζ k), algStepZ α w b st.1 st.2 (ζ k))

@[simp]
lemma algIter_zero {n m : ℕ}
    (CΘ α r : ℝ) (w : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin m)) (z₀ : ℝ)
    (ζ : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    algIter CΘ α r w b θ₀ z₀ ζ 0 = (θ₀, z₀) := by
  unfold algIter; rfl

@[simp]
lemma algIter_succ {n m : ℕ}
    (CΘ α r : ℝ) (w : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin m)) (z₀ : ℝ)
    (ζ : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    algIter CΘ α r w b θ₀ z₀ ζ (k + 1) =
      (algStepTheta CΘ α r w b (algIter CΘ α r w b θ₀ z₀ ζ k).1
        (algIter CΘ α r w b θ₀ z₀ ζ k).2 (ζ k),
       algStepZ α w b (algIter CΘ α r w b θ₀ z₀ ζ k).1
        (algIter CΘ α r w b θ₀ z₀ ζ k).2 (ζ k)) := by
  conv_lhs => unfold algIter

/-- Cesàro average $\overline{\theta}_T = \frac{1}{T} \sum_{k=0}^{T-1} \theta_k$. -/
noncomputable def algAvgTheta {n m : ℕ}
    (CΘ α r : ℝ) (w : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin m)) (z₀ : ℝ)
    (ζ : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (T : ℕ) : EuclideanSpace ℝ (Fin m) :=
  ((T : ℝ)⁻¹) • ∑ k ∈ Finset.range T, (algIter CΘ α r w b θ₀ z₀ ζ k).1

lemma algAvgTheta_def {n m : ℕ}
    (CΘ α r : ℝ) (w : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin m)) (z₀ : ℝ)
    (ζ : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (T : ℕ) :
    algAvgTheta CΘ α r w b θ₀ z₀ ζ T =
      ((T : ℝ)⁻¹) • ∑ k ∈ Finset.range T, (algIter CΘ α r w b θ₀ z₀ ζ k).1 := by
  unfold algAvgTheta; rfl

/-! ### Standing Support and Smoothness Assumptions -/

/-- Assumption 1 (`\label{as:support}`): $\mathbb{P}$ and $\mathbb{Q}$ are probability measures
supported on a measurable subset $\Omega \subseteq B_R$. -/
structure HasBallSupport {n : ℕ}
    (P Q : Measure (EuclideanSpace ℝ (Fin n)))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (R : ℝ) : Prop where
  isProbability_left : IsProbabilityMeasure P
  isProbability_right : IsProbabilityMeasure Q
  subset_closedBall : Ω ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R
  measurableSet_domain : MeasurableSet Ω
  support_left : P Ωᶜ = 0
  support_right : Q Ωᶜ = 0

/-- Assumption 2 (`\label{as:smooth}`): $\mathbb{P} \ll \mathbb{Q}$ with $\mathbb{P}$-integrable
log-likelihood ratio, and there exist $\xi \in \mathbb{R}$, $\rho > 0$, and
$g : \mathbb{R}^n \to \mathbb{R}$ extending $\log(d\mathbb{P}/d\mathbb{Q}) + \xi$ on $\Omega$
with $\|g\|_{F^{n+3}} \le \rho$. -/
structure HasSmoothLogRatio {n : ℕ}
    (P Q : Measure (EuclideanSpace ℝ (Fin n)))
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ξ : ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ) (ρ : ℝ) : Prop where
  ac : P ≪ Q
  integrable_llr : Integrable (MeasureTheory.llr P Q) P
  smooth_bound : fourierSmoothnessNormReal (n + 3) g ≤ ENNReal.ofReal ρ
  extends_logRatio : ∀ x ∈ Ω, g x = Real.log ((P.rnDeriv Q x).toReal) + ξ

/-! ### Optimization Constants -/

/-- Diameter bound $D_\Theta = 2 C_\Theta / \sqrt{m}$ on $\Theta$. -/
noncomputable def diamTheta (m : ℕ) (CΘ : ℝ) : ℝ :=
  2 * CΘ / Real.sqrt m

lemma diamTheta_def (m : ℕ) (CΘ : ℝ) : diamTheta m CΘ = 2 * CΘ / Real.sqrt m := by
  unfold diamTheta; rfl

/-- Invariant interval $\mathcal{Z} = [e^{-2RC_\Theta}, e^{2RC_\Theta}]$ for $z_k$. -/
noncomputable def zInterval (R CΘ : ℝ) : Set ℝ :=
  Icc (Real.exp (-2 * R * CΘ)) (Real.exp (2 * R * CΘ))

lemma zInterval_def (R CΘ : ℝ) :
    zInterval R CΘ = Icc (Real.exp (-2 * R * CΘ)) (Real.exp (2 * R * CΘ)) := by
  unfold zInterval; rfl

/-- Diameter upper bound $D_{\mathcal{Z}} = e^{2RC_\Theta}$ for $\mathcal{Z}$. -/
noncomputable def diamZ (R CΘ : ℝ) : ℝ :=
  Real.exp (2 * R * CΘ)

lemma diamZ_def (R CΘ : ℝ) : diamZ R CΘ = Real.exp (2 * R * CΘ) := by
  unfold diamZ; rfl

/-- Lipschitz constant $L_z = 2 R \sqrt{m} e^{2RC_\Theta}$ for $z^\star(\theta)$. -/
noncomputable def lipZ (m : ℕ) (R CΘ : ℝ) : ℝ :=
  2 * R * Real.sqrt m * Real.exp (2 * R * CΘ)

lemma lipZ_def (m : ℕ) (R CΘ : ℝ) :
    lipZ m R CΘ = 2 * R * Real.sqrt m * Real.exp (2 * R * CΘ) := by
  unfold lipZ; rfl

/-- Gradient norm bound $G = 2 R \sqrt{m} (1 + e^{4RC_\Theta})$. -/
noncomputable def gradBoundG (m : ℕ) (R CΘ : ℝ) : ℝ :=
  2 * R * Real.sqrt m * (1 + Real.exp (4 * R * CΘ))

lemma gradBoundG_def (m : ℕ) (R CΘ : ℝ) :
    gradBoundG m R CΘ = 2 * R * Real.sqrt m * (1 + Real.exp (4 * R * CΘ)) := by
  unfold gradBoundG; rfl

/-- Lipschitz constant $L_F = 2 R \sqrt{m} e^{6RC_\Theta}$ for $F(\theta, \cdot, \zeta)$. -/
noncomputable def lipF (m : ℕ) (R CΘ : ℝ) : ℝ :=
  2 * R * Real.sqrt m * Real.exp (6 * R * CΘ)

lemma lipF_def (m : ℕ) (R CΘ : ℝ) :
    lipF m R CΘ = 2 * R * Real.sqrt m * Real.exp (6 * R * CΘ) := by
  unfold lipF; rfl

/-- Standard deviation bound $\nu = e^{2RC_\Theta}$ (where $\nu^2 = e^{4RC_\Theta}$). -/
noncomputable def varBoundNu (R CΘ : ℝ) : ℝ :=
  Real.exp (2 * R * CΘ)

lemma varBoundNu_def (R CΘ : ℝ) : varBoundNu R CΘ = Real.exp (2 * R * CΘ) := by
  unfold varBoundNu; rfl

/-- Exact constant $b_1 = L_F D_\Theta D_{\mathcal{Z}} = 4 R C_\Theta e^{8 R C_\Theta}$. -/
noncomputable def b1Const (R CΘ : ℝ) : ℝ :=
  4 * R * CΘ * Real.exp (8 * R * CΘ)

lemma b1Const_def (R CΘ : ℝ) : b1Const R CΘ = 4 * R * CΘ * Real.exp (8 * R * CΘ) := by
  unfold b1Const; rfl

/-- Exact constant $b_2 = \frac{1}{2} m D_\Theta^2 = 2 C_\Theta^2$. -/
def b2Const (CΘ : ℝ) : ℝ :=
  2 * CΘ ^ 2

lemma b2Const_def (CΘ : ℝ) : b2Const CΘ = 2 * CΘ ^ 2 := by
  unfold b2Const; rfl

/-- Exact constant $b_3 = \frac{1}{m}(L_F L_z D_\Theta G + G^2 / 2)
= 16 R^3 C_\Theta (e^{8 R C_\Theta} + e^{12 R C_\Theta}) + 2 R^2 (1 + e^{4 R C_\Theta})^2$. -/
noncomputable def b3Const (R CΘ : ℝ) : ℝ :=
  16 * R ^ 3 * CΘ * (Real.exp (8 * R * CΘ) + Real.exp (12 * R * CΘ)) +
    2 * R ^ 2 * (1 + Real.exp (4 * R * CΘ)) ^ 2

lemma b3Const_def (R CΘ : ℝ) :
    b3Const R CΘ =
      16 * R ^ 3 * CΘ * (Real.exp (8 * R * CΘ) + Real.exp (12 * R * CΘ)) +
        2 * R ^ 2 * (1 + Real.exp (4 * R * CΘ)) ^ 2 := by
  unfold b3Const; rfl

/-- Exact constant $b_4 = \nu L_F D_\Theta = 4 R C_\Theta e^{8 R C_\Theta}$. -/
noncomputable def b4Const (R CΘ : ℝ) : ℝ :=
  4 * R * CΘ * Real.exp (8 * R * CΘ)

lemma b4Const_def (R CΘ : ℝ) : b4Const R CΘ = 4 * R * CΘ * Real.exp (8 * R * CΘ) := by
  unfold b4Const; rfl

/-- Raw printed constant $b_1^{\mathrm{raw}} = 2 R C_\Theta e^{8 R C_\Theta}$
from `algorithm.tex`. -/
noncomputable def b1RawPaper (R CΘ : ℝ) : ℝ :=
  2 * R * CΘ * Real.exp (8 * R * CΘ)

lemma b1RawPaper_def (R CΘ : ℝ) : b1RawPaper R CΘ = 2 * R * CΘ * Real.exp (8 * R * CΘ) := by
  unfold b1RawPaper; rfl

/-- Raw printed constant $b_2^{\mathrm{raw}} = C_\Theta^2 / 2$ from `algorithm.tex`. -/
noncomputable def b2RawPaper (CΘ : ℝ) : ℝ :=
  CΘ ^ 2 / 2

lemma b2RawPaper_def (CΘ : ℝ) : b2RawPaper CΘ = CΘ ^ 2 / 2 := by
  unfold b2RawPaper; rfl

/-- Raw printed constant $b_3^{\mathrm{raw}}$ from `algorithm.tex`. -/
noncomputable def b3RawPaper (R CΘ : ℝ) : ℝ :=
  8 * R ^ 3 * CΘ * (Real.exp (8 * R * CΘ) + Real.exp (12 * R * CΘ)) +
    2 * R ^ 2 * (1 + Real.exp (4 * R * CΘ)) ^ 2

lemma b3RawPaper_def (R CΘ : ℝ) :
    b3RawPaper R CΘ =
      8 * R ^ 3 * CΘ * (Real.exp (8 * R * CΘ) + Real.exp (12 * R * CΘ)) +
        2 * R ^ 2 * (1 + Real.exp (4 * R * CΘ)) ^ 2 := by
  unfold b3RawPaper; rfl

/-- Raw printed constant $b_4^{\mathrm{raw}} = 2 R C_\Theta e^{10 R C_\Theta}$
from `algorithm.tex`. -/
noncomputable def b4RawPaper (R CΘ : ℝ) : ℝ :=
  2 * R * CΘ * Real.exp (10 * R * CΘ)

lemma b4RawPaper_def (R CΘ : ℝ) : b4RawPaper R CΘ = 2 * R * CΘ * Real.exp (10 * R * CΘ) := by
  unfold b4RawPaper; rfl

/-- Optimal step size $\alpha = 2^{2/3} T^{-2/3}$. -/
noncomputable def optAlpha (T : ℕ) : ℝ :=
  (2 : ℝ) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ (-(2 : ℝ) / 3)

lemma optAlpha_def (T : ℕ) :
    optAlpha T = (2 : ℝ) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ (-(2 : ℝ) / 3) := by
  unfold optAlpha; rfl

/-- Optimal scaling parameter $r = \frac{T^{1/6}}{m} 2^{-2/3} \sqrt{b_2 / b_3}$. -/
noncomputable def optR (m T : ℕ) (R CΘ : ℝ) : ℝ :=
  (T : ℝ) ^ ((1 : ℝ) / 6) / (m : ℝ) * (2 : ℝ) ^ (-(2 : ℝ) / 3) *
    Real.sqrt (b2Const CΘ / b3Const R CΘ)

lemma optR_def (m T : ℕ) (R CΘ : ℝ) :
    optR m T R CΘ =
      (T : ℝ) ^ ((1 : ℝ) / 6) / (m : ℝ) * (2 : ℝ) ^ (-(2 : ℝ) / 3) *
        Real.sqrt (b2Const CΘ / b3Const R CΘ) := by
  unfold optR; rfl

/-- Combined rate constant $\beta_1 = (2^{-2/3} + 2^{1/3}) b_1^{1/3} b_4^{2/3}$. -/
noncomputable def beta1Const (R CΘ : ℝ) : ℝ :=
  ((2 : ℝ) ^ (-(2 : ℝ) / 3) + (2 : ℝ) ^ ((1 : ℝ) / 3)) *
    (b1Const R CΘ) ^ ((1 : ℝ) / 3) * (b4Const R CΘ) ^ ((2 : ℝ) / 3)

lemma beta1Const_def (R CΘ : ℝ) :
    beta1Const R CΘ =
      ((2 : ℝ) ^ (-(2 : ℝ) / 3) + (2 : ℝ) ^ ((1 : ℝ) / 3)) *
        (b1Const R CΘ) ^ ((1 : ℝ) / 3) * (b4Const R CΘ) ^ ((2 : ℝ) / 3) := by
  unfold beta1Const; rfl

/-- Combined rate constant $\beta_2 = 2 \sqrt{b_2 b_3}$. -/
noncomputable def beta2Const (R CΘ : ℝ) : ℝ :=
  2 * Real.sqrt (b2Const CΘ * b3Const R CΘ)

lemma beta2Const_def (R CΘ : ℝ) :
    beta2Const R CΘ = 2 * Real.sqrt (b2Const CΘ * b3Const R CΘ) := by
  unfold beta2Const; rfl

end

end Papers.arxiv_2510_05386
