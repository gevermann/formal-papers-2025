module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anand Jerry George, Rodrigo Veiga, Nicolas
   Macris, "Analysis of Diffusion Models for Manifold Data", arXiv:2502.04339 (v1),
   https://arxiv.org/abs/2502.04339, DOI: https://doi.org/10.1109/ISIT63088.2025.11195641.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Probability.Distributions.Gaussian.Real
public import PaperLib.Probability.Diffusion.OrnsteinUhlenbeck

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Manifold Diffusion Model Setup and Exact Score Decomposition

This module formalizes Section 2 and the exact score identity of Section 3 (Eq. (5)) of George,
Veiga, and Macris (`arXiv:2502.04339v1`):

- The standardized forward Ornstein–Uhlenbeck transition parameters `a_t = exp(-t)` and
  `h_t = 1 - exp(-2t)`, bridged directly to `ProbabilityTheory.ornsteinUhlenbeckMean` and
  `ProbabilityTheory.ornsteinUhlenbeckVar`.
- The latent two-component Gaussian mixture `q(ξ) = (1/2) q_+(ξ) + (1/2) q_-(ξ)` on `ℝ^p` with
  variance `ρ > 0` and centers `μ_+, μ_- ∈ ℝ^p`, linked to products of
  `ProbabilityTheory.gaussianPDFReal`.
- The nonlinear manifold map `Φ_{F,φ}(ξ)_j = φ((F ξ)_j / √p)` into ambient space `ℝ^d`, the
  forward diffused mixture density `P_t(x) = (1/2) P_t^+(x) + (1/2) P_t^-(x)`, and the empirical
  diffused density `P_t^e(x)`.
- The cumulant potential `g_±(x)` and exact coordinate score decomposition
  `∂_{x_j} log P_t(x) = -x_j / h_t + ∂_{x_j} log(exp(g_+(x)) + exp(g_-(x)))`.

## Main declarations

- `Papers.arxiv_2502_04339.ouSignalScale`, `Papers.arxiv_2502_04339.ouNoiseVar`,
  `Papers.arxiv_2502_04339.ouSnr`: forward OU decay, variance, and signal-to-noise ratio.
- `Papers.arxiv_2502_04339.ouSignalScale_mul_eq_ornsteinUhlenbeckMean`,
  `Papers.arxiv_2502_04339.ouNoiseVar_eq_ornsteinUhlenbeckVar`: bridge to canonical OU carriers.
- `Papers.arxiv_2502_04339.manifoldEmbed`, `Papers.arxiv_2502_04339.gaussianVecDensity`,
  `Papers.arxiv_2502_04339.gaussianVecDensity_eq_prod_gaussianPDFReal`: manifold map and
  isotropic multivariate Gaussian density.
- `Papers.arxiv_2502_04339.latentComponentDensity`,
  `Papers.arxiv_2502_04339.latentMixtureDensity`,
  `Papers.arxiv_2502_04339.forwardComponentDensity`,
  `Papers.arxiv_2502_04339.forwardMixtureDensity`,
  `Papers.arxiv_2502_04339.empiricalForwardDensity`: latent, population, and empirical densities.
- `Papers.arxiv_2502_04339.cumulantPotential`, `Papers.arxiv_2502_04339.tiltWeight`,
  `Papers.arxiv_2502_04339.forwardComponentDensity_eq_mul_tiltWeight`,
  `Papers.arxiv_2502_04339.hasDerivAt_log_forwardMixtureDensity`: cumulant representation and
  exact coordinate score formula.

## Source correspondence

- `main.tex` (Section 2, lines 84–113; Section 3, Eq. (5), lines 132–139; Section 4.1, Eq. (23),
  line 261).
-/

public section

noncomputable section

open MeasureTheory Real Finset
open scoped NNReal

namespace Papers.arxiv_2502_04339

section OrnsteinUhlenbeckSchedule

/-- Signal attenuation factor `a_t = exp(-t)` of the standardized forward Ornstein–Uhlenbeck
process `dX_t = -X_t dt + √2 dW_t` (`main.tex:88`). -/
@[expose] def ouSignalScale (t : ℝ) : ℝ :=
  Real.exp (-t)

/-- Unfolding lemma for `ouSignalScale`. -/
theorem ouSignalScale_def (t : ℝ) : ouSignalScale t = Real.exp (-t) := rfl

/-- Noise variance `h_t = 1 - exp(-2t)` of the standardized forward Ornstein–Uhlenbeck process
(`main.tex:88`). -/
@[expose] def ouNoiseVar (t : ℝ) : ℝ :=
  1 - Real.exp (-2 * t)

/-- Unfolding lemma for `ouNoiseVar`. -/
theorem ouNoiseVar_def (t : ℝ) : ouNoiseVar t = 1 - Real.exp (-2 * t) := rfl

/-- Signal-to-noise ratio `η_t = a_t² / h_t` (`main.tex:275,309`). -/
@[expose] def ouSnr (t : ℝ) : ℝ :=
  ouSignalScale t ^ 2 / ouNoiseVar t

/-- Unfolding lemma for `ouSnr`. -/
theorem ouSnr_def (t : ℝ) : ouSnr t = ouSignalScale t ^ 2 / ouNoiseVar t := rfl

/-- `a_t > 0` for all `t : ℝ`. -/
theorem ouSignalScale_pos (t : ℝ) : 0 < ouSignalScale t :=
  Real.exp_pos (-t)

/-- `h_t > 0` for all `t > 0`. -/
theorem ouNoiseVar_pos {t : ℝ} (ht : 0 < t) : 0 < ouNoiseVar t := by
  rw [ouNoiseVar_def, sub_pos]
  exact Real.exp_lt_one_iff.mpr (by linarith)

/-- `h_t < 1` for all `t : ℝ`. -/
theorem ouNoiseVar_lt_one (t : ℝ) : ouNoiseVar t < 1 := by
  rw [ouNoiseVar_def]
  linarith [Real.exp_pos (-2 * t)]

/-- Variance conservation `a_t² + h_t = 1`. -/
theorem ouSignalScale_sq_add_ouNoiseVar (t : ℝ) :
    ouSignalScale t ^ 2 + ouNoiseVar t = 1 := by
  rw [ouSignalScale_def, ouNoiseVar_def, ← Real.exp_nat_mul]
  have h1 : (Nat.cast 2 : ℝ) * -t = -2 * t := by push_cast; ring
  rw [h1]
  ring

/-- For `t > 0`, the signal-to-noise ratio satisfies `η_t = (exp(2t) - 1)⁻¹`. -/
theorem ouSnr_eq_inv_exp_sub_one {t : ℝ} (ht : 0 < t) :
    ouSnr t = (Real.exp (2 * t) - 1)⁻¹ := by
  rw [ouSnr_def, ouSignalScale_def, ouNoiseVar_def, ← Real.exp_nat_mul]
  have h1 : (Nat.cast 2 : ℝ) * -t = -(2 * t) := by push_cast; ring
  have h2 : -2 * t = -(2 * t) := by ring
  have hexp : Real.exp (-(2 * t)) = (Real.exp (2 * t))⁻¹ := Real.exp_neg (2 * t)
  have hgt : 1 < Real.exp (2 * t) := Real.one_lt_exp_iff.mpr (by linarith)
  have hne : Real.exp (2 * t) ≠ 0 := (zero_lt_one.trans hgt).ne'
  have hsub : Real.exp (2 * t) - 1 ≠ 0 := sub_ne_zero.mpr hgt.ne'
  have hden : 1 - (Real.exp (2 * t))⁻¹ ≠ 0 :=
    sub_ne_zero.mpr (inv_lt_one_of_one_lt₀ hgt).ne'
  rw [h1, h2, hexp]
  field_simp [hne, hsub, hden]

/-- `a_t * x` agrees with `ProbabilityTheory.ornsteinUhlenbeckMean 1 0 t x`. -/
theorem ouSignalScale_mul_eq_ornsteinUhlenbeckMean (t x : ℝ) :
    ouSignalScale t * x = ProbabilityTheory.ornsteinUhlenbeckMean 1 0 t x := by
  simp [ouSignalScale_def, ProbabilityTheory.ornsteinUhlenbeckMean_apply]

/-- For `0 ≤ t`, `h_t` agrees with `ProbabilityTheory.ornsteinUhlenbeckVar 1 (√2) t`. -/
theorem ouNoiseVar_eq_ornsteinUhlenbeckVar {t : ℝ} (ht : 0 ≤ t) :
    ouNoiseVar t = (ProbabilityTheory.ornsteinUhlenbeckVar 1 (Real.sqrt 2) t : ℝ) := by
  simp [ouNoiseVar_def, ProbabilityTheory.coe_ornsteinUhlenbeckVar zero_lt_one ht (Real.sqrt 2),
    Real.sq_sqrt zero_le_two]

end OrnsteinUhlenbeckSchedule

section ManifoldAndDensities

/-- Nonlinear manifold embedding `Φ_{F,φ}(ξ)_j = φ((F ξ)_j / √p)` mapping `ℝ^p` into ambient
space `ℝ^d` (`main.tex:105`). -/
@[expose] def manifoldEmbed {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (φ : ℝ → ℝ)
    (ξ : Fin p → ℝ) : Fin d → ℝ :=
  fun j ↦ φ ((F.mulVec ξ j) / Real.sqrt p)

/-- Unfolding lemma for `manifoldEmbed`. -/
theorem manifoldEmbed_apply {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (φ : ℝ → ℝ) (ξ : Fin p → ℝ)
    (j : Fin d) :
    manifoldEmbed F φ ξ j = φ ((F.mulVec ξ j) / Real.sqrt p) := rfl

/-- Isotropic multivariate Gaussian density `(2π v)^{-k/2} exp(-‖x - μ‖² / (2v))` on `ℝ^k`. -/
@[expose] def gaussianVecDensity {k : ℕ} (μ : Fin k → ℝ) (v : ℝ) (x : Fin k → ℝ) : ℝ :=
  (2 * Real.pi * v) ^ (-(k : ℝ) / 2) * Real.exp (-((∑ i : Fin k, (x i - μ i) ^ 2) / (2 * v)))

/-- Unfolding lemma for `gaussianVecDensity`. -/
theorem gaussianVecDensity_def {k : ℕ} (μ : Fin k → ℝ) (v : ℝ) (x : Fin k → ℝ) :
    gaussianVecDensity μ v x =
      (2 * Real.pi * v) ^ (-(k : ℝ) / 2) *
        Real.exp (-((∑ i : Fin k, (x i - μ i) ^ 2) / (2 * v))) := rfl

/-- For `v > 0`, `gaussianVecDensity μ v x` factors into the product of coordinate-wise
`ProbabilityTheory.gaussianPDFReal` densities. -/
theorem gaussianVecDensity_eq_prod_gaussianPDFReal {k : ℕ} (μ : Fin k → ℝ) {v : ℝ} (hv : 0 < v)
    (x : Fin k → ℝ) :
    gaussianVecDensity μ v x =
      ∏ i : Fin k, ProbabilityTheory.gaussianPDFReal (μ i) ⟨v, hv.le⟩ (x i) := by
  rw [gaussianVecDensity_def]
  let vv : ℝ≥0 := ⟨v, hv.le⟩
  have hvv : (vv : ℝ) = v := rfl
  change _ = ∏ i : Fin k, ProbabilityTheory.gaussianPDFReal (μ i) vv (x i)
  simp only [ProbabilityTheory.gaussianPDFReal_def, hvv]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← Real.exp_sum,
    Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity), ← sum_div]
  congr 2
  · ring
  · rw [← neg_div, sum_neg_distrib]

/-- Latent Gaussian component density `q_±(ξ) = (2πρ)^{-p/2} exp(-‖ξ - μ_±‖² / (2ρ))`
(`main.tex:108`). -/
@[expose] def latentComponentDensity {p : ℕ} (ρ : ℝ) (μ : Fin p → ℝ) (ξ : Fin p → ℝ) : ℝ :=
  gaussianVecDensity μ ρ ξ

/-- Unfolding lemma for `latentComponentDensity`. -/
theorem latentComponentDensity_def {p : ℕ} (ρ : ℝ) (μ : Fin p → ℝ) (ξ : Fin p → ℝ) :
    latentComponentDensity ρ μ ξ = gaussianVecDensity μ ρ ξ := rfl

/-- Latent two-component Gaussian mixture density `q(ξ) = (1/2) q_+(ξ) + (1/2) q_-(ξ)`
(`main.tex:105`). -/
@[expose] def latentMixtureDensity {p : ℕ} (ρ : ℝ) (μPos μNeg : Fin p → ℝ) (ξ : Fin p → ℝ) : ℝ :=
  (1 / 2 : ℝ) * latentComponentDensity ρ μPos ξ + (1 / 2 : ℝ) * latentComponentDensity ρ μNeg ξ

/-- Unfolding lemma for `latentMixtureDensity`. -/
theorem latentMixtureDensity_def {p : ℕ} (ρ : ℝ) (μPos μNeg : Fin p → ℝ) (ξ : Fin p → ℝ) :
    latentMixtureDensity ρ μPos μNeg ξ =
      (1 / 2 : ℝ) * latentComponentDensity ρ μPos ξ +
        (1 / 2 : ℝ) * latentComponentDensity ρ μNeg ξ := rfl

/-- Forward diffused conditional density `P_t^±(x)` of a single Gaussian component pushed through
the manifold embedding `Φ_{F,φ}` (`main.tex:261`). -/
@[expose] def forwardComponentDensity {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (φ : ℝ → ℝ)
    (ρ : ℝ) (μ : Fin p → ℝ) (t : ℝ) (x : Fin d → ℝ) : ℝ :=
  ∫ ξ : Fin p → ℝ,
    latentComponentDensity ρ μ ξ *
      gaussianVecDensity (fun j ↦ ouSignalScale t * manifoldEmbed F φ ξ j) (ouNoiseVar t) x

/-- Unfolding lemma for `forwardComponentDensity`. -/
theorem forwardComponentDensity_def {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (φ : ℝ → ℝ)
    (ρ : ℝ) (μ : Fin p → ℝ) (t : ℝ) (x : Fin d → ℝ) :
    forwardComponentDensity F φ ρ μ t x =
      ∫ ξ : Fin p → ℝ,
        latentComponentDensity ρ μ ξ *
          gaussianVecDensity (fun j ↦ ouSignalScale t * manifoldEmbed F φ ξ j) (ouNoiseVar t) x :=
  rfl

/-- Forward diffused mixture density `P_t(x) = (1/2) P_t^+(x) + (1/2) P_t^-(x)` (`main.tex:90`). -/
@[expose] def forwardMixtureDensity {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (φ : ℝ → ℝ)
    (ρ : ℝ) (μPos μNeg : Fin p → ℝ) (t : ℝ) (x : Fin d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * forwardComponentDensity F φ ρ μPos t x +
    (1 / 2 : ℝ) * forwardComponentDensity F φ ρ μNeg t x

/-- Unfolding lemma for `forwardMixtureDensity`. -/
theorem forwardMixtureDensity_def {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (φ : ℝ → ℝ)
    (ρ : ℝ) (μPos μNeg : Fin p → ℝ) (t : ℝ) (x : Fin d → ℝ) :
    forwardMixtureDensity F φ ρ μPos μNeg t x =
      (1 / 2 : ℝ) * forwardComponentDensity F φ ρ μPos t x +
        (1 / 2 : ℝ) * forwardComponentDensity F φ ρ μNeg t x := rfl

/-- Empirical diffused density `P_t^e(x)` averaged over `n` sample points `xs` (`main.tex:101`). -/
@[expose] def empiricalForwardDensity {d n : ℕ} (xs : Fin n → Fin d → ℝ) (t : ℝ)
    (x : Fin d → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n,
    gaussianVecDensity (fun j ↦ ouSignalScale t * xs i j) (ouNoiseVar t) x

/-- Unfolding lemma for `empiricalForwardDensity`. -/
theorem empiricalForwardDensity_def {d n : ℕ} (xs : Fin n → Fin d → ℝ) (t : ℝ) (x : Fin d → ℝ) :
    empiricalForwardDensity xs t x =
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        gaussianVecDensity (fun j ↦ ouSignalScale t * xs i j) (ouNoiseVar t) x := rfl

end ManifoldAndDensities

section CumulantAndExactScore

/-- Linear-plus-quadratic exponential tilt `(a_t / h_t) ⟨Φ(ξ), x⟩ - (a_t² / (2 h_t)) ‖Φ(ξ)‖²`
appearing in the cumulant generating function `g_±(x)` (`main.tex:138`). -/
@[expose] def cumulantTilt {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (φ : ℝ → ℝ)
    (t : ℝ) (x : Fin d → ℝ) (ξ : Fin p → ℝ) : ℝ :=
  (ouSignalScale t / ouNoiseVar t) * (∑ j : Fin d, manifoldEmbed F φ ξ j * x j) -
    (ouSignalScale t ^ 2 / (2 * ouNoiseVar t)) * (∑ j : Fin d, manifoldEmbed F φ ξ j ^ 2)

/-- Unfolding lemma for `cumulantTilt`. -/
theorem cumulantTilt_def {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (φ : ℝ → ℝ)
    (t : ℝ) (x : Fin d → ℝ) (ξ : Fin p → ℝ) :
    cumulantTilt F φ t x ξ =
      (ouSignalScale t / ouNoiseVar t) * (∑ j : Fin d, manifoldEmbed F φ ξ j * x j) -
        (ouSignalScale t ^ 2 / (2 * ouNoiseVar t)) * (∑ j : Fin d, manifoldEmbed F φ ξ j ^ 2) :=
  rfl

/-- Cumulant generating potential `g_±(x) = log ∫ q_±(ξ) exp(cumulantTilt(t, x, ξ)) dξ`
(`main.tex:138`). -/
@[expose] def cumulantPotential {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (φ : ℝ → ℝ)
    (ρ : ℝ) (μ : Fin p → ℝ) (t : ℝ) (x : Fin d → ℝ) : ℝ :=
  Real.log (∫ ξ : Fin p → ℝ, latentComponentDensity ρ μ ξ * Real.exp (cumulantTilt F φ t x ξ))

/-- Unfolding lemma for `cumulantPotential`. -/
theorem cumulantPotential_def {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (φ : ℝ → ℝ)
    (ρ : ℝ) (μ : Fin p → ℝ) (t : ℝ) (x : Fin d → ℝ) :
    cumulantPotential F φ ρ μ t x =
      Real.log
        (∫ ξ : Fin p → ℝ, latentComponentDensity ρ μ ξ * Real.exp (cumulantTilt F φ t x ξ)) :=
  rfl

/-- Exponentially weighted component factor `z_t^±(x) = exp(-‖x‖² / (2 h_t) + g_±(x))`
(`main.tex:136`). -/
@[expose] def tiltWeight {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (φ : ℝ → ℝ)
    (ρ : ℝ) (μ : Fin p → ℝ) (t : ℝ) (x : Fin d → ℝ) : ℝ :=
  Real.exp (-((∑ j : Fin d, x j ^ 2) / (2 * ouNoiseVar t)) + cumulantPotential F φ ρ μ t x)

/-- Unfolding lemma for `tiltWeight`. -/
theorem tiltWeight_def {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (φ : ℝ → ℝ)
    (ρ : ℝ) (μ : Fin p → ℝ) (t : ℝ) (x : Fin d → ℝ) :
    tiltWeight F φ ρ μ t x =
      Real.exp
        (-((∑ j : Fin d, x j ^ 2) / (2 * ouNoiseVar t)) + cumulantPotential F φ ρ μ t x) :=
  rfl

/-- Factorization `P_t^±(x) = (2π h_t)^{-d/2} z_t^±(x)` whenever the cumulant expectation is
strictly positive (`main.tex:136–138`). -/
theorem forwardComponentDensity_eq_mul_tiltWeight {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ)
    (φ : ℝ → ℝ) (ρ : ℝ) (μ : Fin p → ℝ) {t : ℝ} (ht : 0 < t) (x : Fin d → ℝ)
    (hpos : 0 < ∫ ξ : Fin p → ℝ,
      latentComponentDensity ρ μ ξ * Real.exp (cumulantTilt F φ t x ξ)) :
    forwardComponentDensity F φ ρ μ t x =
      (2 * Real.pi * ouNoiseVar t) ^ (-(d : ℝ) / 2) * tiltWeight F φ ρ μ t x := by
  have hh : ouNoiseVar t ≠ 0 := (ouNoiseVar_pos ht).ne'
  have hpoint : ∀ ξ : Fin p → ℝ,
      latentComponentDensity ρ μ ξ *
        gaussianVecDensity (fun j ↦ ouSignalScale t * manifoldEmbed F φ ξ j) (ouNoiseVar t) x =
      ((2 * Real.pi * ouNoiseVar t) ^ (-(d : ℝ) / 2) *
        Real.exp (-((∑ j : Fin d, x j ^ 2) / (2 * ouNoiseVar t)))) *
        (latentComponentDensity ρ μ ξ * Real.exp (cumulantTilt F φ t x ξ)) := by
    intro ξ
    rw [gaussianVecDensity_def, cumulantTilt_def]
    have hsq : ∑ j : Fin d, (x j - ouSignalScale t * manifoldEmbed F φ ξ j) ^ 2 =
        (∑ j : Fin d, x j ^ 2) -
          2 * ouSignalScale t * (∑ j : Fin d, manifoldEmbed F φ ξ j * x j) +
          ouSignalScale t ^ 2 * (∑ j : Fin d, manifoldEmbed F φ ξ j ^ 2) := by
      calc
        ∑ j : Fin d, (x j - ouSignalScale t * manifoldEmbed F φ ξ j) ^ 2
          = ∑ j : Fin d, (x j ^ 2 - 2 * ouSignalScale t * (manifoldEmbed F φ ξ j * x j) +
              ouSignalScale t ^ 2 * manifoldEmbed F φ ξ j ^ 2) := by
            refine sum_congr rfl fun j _ ↦ ?_; ring
        _ = (∑ j : Fin d, x j ^ 2) -
              2 * ouSignalScale t * (∑ j : Fin d, manifoldEmbed F φ ξ j * x j) +
              ouSignalScale t ^ 2 * (∑ j : Fin d, manifoldEmbed F φ ξ j ^ 2) := by
            rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
    have hexp_eq :
        Real.exp (-((∑ j : Fin d, (x j - ouSignalScale t * manifoldEmbed F φ ξ j) ^ 2) /
          (2 * ouNoiseVar t))) =
        Real.exp (-((∑ j : Fin d, x j ^ 2) / (2 * ouNoiseVar t))) *
          Real.exp ((ouSignalScale t / ouNoiseVar t) *
              (∑ j : Fin d, manifoldEmbed F φ ξ j * x j) -
            (ouSignalScale t ^ 2 / (2 * ouNoiseVar t)) *
              (∑ j : Fin d, manifoldEmbed F φ ξ j ^ 2)) := by
      rw [← Real.exp_add, hsq]
      congr 1
      field_simp [hh]
      ring
    rw [hexp_eq]
    ring
  rw [forwardComponentDensity_def, tiltWeight_def, cumulantPotential_def, Real.exp_add,
    Real.exp_log hpos]
  simp_rw [hpoint]
  rw [integral_const_mul]
  ring

/-- **Exact coordinate score decomposition** (Section 3, Eq. (5) repaired, `main.tex:134–138`):
for `t > 0`, the partial derivative of `log P_t(x)` with respect to `x_j` equals
`-x_j / h_t + ∂_{x_j} log(exp(g_+(x)) + exp(g_-(x)))`. -/
theorem hasDerivAt_log_forwardMixtureDensity {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ)
    (φ : ℝ → ℝ) (ρ : ℝ) (μPos μNeg : Fin p → ℝ) {t : ℝ} (ht : 0 < t)
    (x : Fin d → ℝ) (j : Fin d) {dgPos dgNeg : ℝ}
    (hposPlus : ∀ᶠ u in nhds (x j), 0 < ∫ ξ : Fin p → ℝ,
      latentComponentDensity ρ μPos ξ *
        Real.exp (cumulantTilt F φ t (Function.update x j u) ξ))
    (hposMinus : ∀ᶠ u in nhds (x j), 0 < ∫ ξ : Fin p → ℝ,
      latentComponentDensity ρ μNeg ξ *
        Real.exp (cumulantTilt F φ t (Function.update x j u) ξ))
    (hdPos : HasDerivAt (fun u ↦ cumulantPotential F φ ρ μPos t (Function.update x j u))
      dgPos (x j))
    (hdNeg : HasDerivAt (fun u ↦ cumulantPotential F φ ρ μNeg t (Function.update x j u))
      dgNeg (x j)) :
    HasDerivAt (fun u ↦ Real.log (forwardMixtureDensity F φ ρ μPos μNeg t (Function.update x j u)))
      (-x j / ouNoiseVar t +
        (Real.exp (cumulantPotential F φ ρ μPos t x) * dgPos +
          Real.exp (cumulantPotential F φ ρ μNeg t x) * dgNeg) /
          (Real.exp (cumulantPotential F φ ρ μPos t x) +
            Real.exp (cumulantPotential F φ ρ μNeg t x))) (x j) := by
  have hh_pos : 0 < ouNoiseVar t := ouNoiseVar_pos ht
  have hh : ouNoiseVar t ≠ 0 := hh_pos.ne'
  have hc_pos : 0 < (1 / 2 : ℝ) * (2 * Real.pi * ouNoiseVar t) ^ (-(d : ℝ) / 2) := by
    positivity
  have hev : ∀ᶠ u in nhds (x j),
      Real.log (forwardMixtureDensity F φ ρ μPos μNeg t (Function.update x j u)) =
        Real.log ((1 / 2 : ℝ) * (2 * Real.pi * ouNoiseVar t) ^ (-(d : ℝ) / 2)) -
          (∑ k : Fin d, (Function.update x j u k) ^ 2) / (2 * ouNoiseVar t) +
          Real.log (Real.exp (cumulantPotential F φ ρ μPos t (Function.update x j u)) +
            Real.exp (cumulantPotential F φ ρ μNeg t (Function.update x j u))) := by
    filter_upwards [hposPlus, hposMinus] with u hp hm
    rw [forwardMixtureDensity_def,
      forwardComponentDensity_eq_mul_tiltWeight F φ ρ μPos ht _ hp,
      forwardComponentDensity_eq_mul_tiltWeight F φ ρ μNeg ht _ hm,
      tiltWeight_def, tiltWeight_def, Real.exp_add, Real.exp_add]
    set C := (1 / 2 : ℝ) * (2 * Real.pi * ouNoiseVar t) ^ (-(d : ℝ) / 2)
    set E0 := Real.exp (-((∑ k : Fin d, (Function.update x j u k) ^ 2) / (2 * ouNoiseVar t)))
    set G := Real.exp (cumulantPotential F φ ρ μPos t (Function.update x j u)) +
      Real.exp (cumulantPotential F φ ρ μNeg t (Function.update x j u))
    have hG_pos : 0 < G := by positivity
    have hE0_pos : 0 < E0 := Real.exp_pos _
    have hfactor :
        (1 / 2 : ℝ) * ((2 * Real.pi * ouNoiseVar t) ^ (-(d : ℝ) / 2) *
          (E0 * Real.exp (cumulantPotential F φ ρ μPos t (Function.update x j u)))) +
        (1 / 2 : ℝ) * ((2 * Real.pi * ouNoiseVar t) ^ (-(d : ℝ) / 2) *
          (E0 * Real.exp (cumulantPotential F φ ρ μNeg t (Function.update x j u)))) =
        (C * E0) * G := by dsimp [C, E0, G]; ring
    rw [hfactor, Real.log_mul (mul_ne_zero hc_pos.ne' hE0_pos.ne') hG_pos.ne',
      Real.log_mul hc_pos.ne' hE0_pos.ne', Real.log_exp]
    ring
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hsum_deriv : HasDerivAt
      (fun u : ℝ ↦ ∑ k : Fin d, (Function.update x j u k) ^ 2) (2 * x j) (x j) := by
    have hdecomp : (fun u : ℝ ↦ ∑ k : Fin d, (Function.update x j u k) ^ 2) =
        fun u : ℝ ↦ u ^ 2 + ∑ k ∈ univ.erase j, x k ^ 2 := by
      ext u
      rw [← add_sum_erase univ _ (mem_univ j), Function.update_self]
      congr 1
      refine sum_congr rfl fun k hk ↦ ?_
      rw [Function.update_of_ne (ne_of_mem_erase hk)]
    rw [hdecomp]
    simpa using ((hasDerivAt_id (x j)).pow 2).add_const (∑ k ∈ univ.erase j, x k ^ 2)
  have hquad_deriv : HasDerivAt
      (fun u : ℝ ↦ Real.log ((1 / 2 : ℝ) * (2 * Real.pi * ouNoiseVar t) ^ (-(d : ℝ) / 2)) -
        (∑ k : Fin d, (Function.update x j u k) ^ 2) / (2 * ouNoiseVar t))
      (-x j / ouNoiseVar t) (x j) := by
    convert (hasDerivAt_const (x j) _).sub (hsum_deriv.div_const (2 * ouNoiseVar t)) using 1
    field_simp [hh]
    ring
  have hupd_self : Function.update x j (x j) = x := Function.update_eq_self j x
  have hexpPos : HasDerivAt
      (fun u ↦ Real.exp (cumulantPotential F φ ρ μPos t (Function.update x j u)))
      (Real.exp (cumulantPotential F φ ρ μPos t x) * dgPos) (x j) := by
    simpa [hupd_self] using hdPos.exp
  have hexpNeg : HasDerivAt
      (fun u ↦ Real.exp (cumulantPotential F φ ρ μNeg t (Function.update x j u)))
      (Real.exp (cumulantPotential F φ ρ μNeg t x) * dgNeg) (x j) := by
    simpa [hupd_self] using hdNeg.exp
  have hG_pos : 0 < Real.exp (cumulantPotential F φ ρ μPos t x) +
      Real.exp (cumulantPotential F φ ρ μNeg t x) := by positivity
  have hsum_exp : HasDerivAt
      (fun u ↦ Real.exp (cumulantPotential F φ ρ μPos t (Function.update x j u)) +
        Real.exp (cumulantPotential F φ ρ μNeg t (Function.update x j u)))
      (Real.exp (cumulantPotential F φ ρ μPos t x) * dgPos +
        Real.exp (cumulantPotential F φ ρ μNeg t x) * dgNeg) (x j) :=
    hexpPos.add hexpNeg
  have hlogG := hsum_exp.log (by simp [hG_pos.ne'])
  rw [hupd_self] at hlogG
  convert hquad_deriv.add hlogG using 1

end CumulantAndExactScore

end Papers.arxiv_2502_04339
