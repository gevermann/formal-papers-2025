module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Cypres Verbeeck and Nikolaos Sfakianakis,
"Beyond Classical Diffusion: Fractional Derivatives in Transport and Stochastic Systems",
arXiv:2503.13096 (v1), https://arxiv.org/abs/2503.13096. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv-2503.13096/README.md.
-/

public import PaperLib.Probability.Distributions.Elliptical
public import TauCeti.Probability.Distributions.Stable.Basic

import TauCeti.Probability.Distributions.Stable.Laplace
import TauCeti.Probability.Distributions.Stable.LaplaceIntegral
import TauCeti.Probability.Distributions.Stable.Support

/-!
# Nolan $S_1$ Stable Laws, Sub-Gaussian Distributions, and Agent-Based FSDE Steps

Formalizes Section 3.3 and Section 4.1 of Cypres Verbeeck and Nikolaos Sfakianakis,
*"Beyond Classical Diffusion: Fractional Derivatives in Transport and Stochastic Systems"*
(`arXiv:2503.13096v1`):

1. **Nolan $S_1$ univariate stable laws (Section 3.3.1)**:
   Nolan's $S_1$ characteristic function and probability measure on $\mathbb{R}$, symmetric and
   univariate elliptical specializations, and the repaired symmetric $\alpha$-stable formula
   $\varphi(k; \alpha, 0, 1, 0) = \mathrm{e}^{-|k|^\alpha}$ alongside the counterexample to the
   exponent-omitted formula $\mathrm{e}^{-|k|}$.
2. **Multivariate elliptical / sub-Gaussian stable laws and FSDE increments
   (Sections 3.3.1 & 4.1)**:
   the positive $(\alpha / 2)$-stable subordinator $S$ with topological support $[0, \infty)$,
   almost-sure nonnegativity, and Laplace transform $\mathbb{E}[\mathrm{e}^{-u S}] =
   \mathrm{e}^{-u^{\alpha / 2}}$ ($u \ge 0$), spherical and elliptical symmetry and characteristic
   functions of the sub-Gaussian product family $\sqrt{c S}\,\bm{G}$ on `EuclideanSpace ℝ (Fin d)`,
   and the two-dimensional agent-based fractional SDE increment step.

## Main declarations

* `Papers.«arxiv-2503.13096».s1StablePhi`, `Papers.«arxiv-2503.13096».s1StableCharFun`,
  `Papers.«arxiv-2503.13096».stableS1Measure`: Nolan $S_1$ stable characteristic function and
  probability measure (`isProbabilityMeasure_stableS1Measure`, `charFun_stableS1Measure`,
  `s1StableCharFun_symm_std`, `s1StableCharFun_elliptic`, `s1StableCharFun_ne_exp_neg_abs`).
* `Papers.«arxiv-2503.13096».multivariateEllipticCharFun`,
  `Papers.«arxiv-2503.13096».subgaussianSubordinatorScale`,
  `Papers.«arxiv-2503.13096».subgaussianSubordinatorMeasure`,
  `Papers.«arxiv-2503.13096».subgaussianProductMeasure`,
  `Papers.«arxiv-2503.13096».fsdeIncrementMeasure`: multivariate elliptical characteristic
  function, one-sided $(\alpha / 2)$-stable subordinator
  (`ae_nonneg_subgaussianSubordinatorMeasure`, `laplace_subgaussianSubordinatorMeasure`),
  sub-Gaussian product measures with spherical and
  elliptical symmetry (`isSphericallySymmetric_subgaussianProductMeasure_one`,
  `isEllipticallySymmetric_subgaussianProductMeasure`), characteristic-function evaluations at
  $c = 1$ and $c = 2$ (`charFun_subgaussianProductMeasure_one`,
  `charFun_subgaussianProductMeasure_one_ne`, `charFun_subgaussianProductMeasure_two`), and
  two-dimensional agent-based FSDE increments (`charFun_fsdeIncrementMeasure_two_fin_two`).

## Source correspondence

* `\label{stabledistr}`, `\label{FourAlpha}`, `\label{elliptic}` (`ex_article.tex`, lines 988–1014):
  `s1StablePhi`, `s1StableCharFun`, `stableS1Measure`, `isProbabilityMeasure_stableS1Measure`,
  `charFun_stableS1Measure`, `s1StableCharFun_symm_std`, `charFun_stableS1Measure_symm_std`,
  `s1StableCharFun_elliptic`, `s1StableCharFun_ne_exp_neg_abs`,
  `charFun_stableS1Measure_ne_exp_neg_abs`.
* `\label{charmulti}`–`\label{Gnormdim2}` and `\label{sec:agentbased}` (`ex_article.tex`,
  lines 1015–1063): `multivariateEllipticCharFun`, `subgaussianSubordinatorScale`,
  `subgaussianSubordinatorMeasure`, `ae_nonneg_subgaussianSubordinatorMeasure`,
  `laplace_subgaussianSubordinatorMeasure`, `subgaussianProductMeasure`,
  `isProbabilityMeasure_subgaussianProductMeasure`,
  `isSphericallySymmetric_subgaussianProductMeasure_one`,
  `isEllipticallySymmetric_subgaussianProductMeasure`, `charFun_subgaussianProductMeasure`,
  `charFun_subgaussianProductMeasure_one`, `charFun_subgaussianProductMeasure_one_ne`,
  `charFun_multivariateGaussian_one_ne_elliptic_two`, `charFun_multivariateGaussian_two_smul`,
  `charFun_subgaussianProductMeasure_two`, `fsdeIncrementMeasure`,
  `charFun_fsdeIncrementMeasure_two_fin_two`, `charFun_fsdeIncrementMeasure_one_fin_two`.

## Formalization notes

Two formula discrepancies in `arXiv:2503.13096v1` are recorded alongside both counterexamples and
repaired statements:

1. **Symmetric $\alpha$-stable characteristic function (`\label{FourAlpha}`, line 1000)**:
   `\eqref{FourAlpha}` writes $\varphi(k; \alpha, \beta = 0, \sigma = 1, \mu = 0) =
   \mathrm{e}^{-|k|}$, omitting the stability exponent $\alpha$ on $|k|$ (compare `\eqref{elliptic}`
   on line 1012 and line 981). For $\alpha = 3 / 2 \in (0, 2]$ and $k = 4$,
   `s1StableCharFun_ne_exp_neg_abs` shows $\varphi(4; 3/2, 0, 1, 0) = \mathrm{e}^{-8} \ne
   \mathrm{e}^{-4}$, while `s1StableCharFun_symm_std` proves $\varphi(k; \alpha, 0, 1, 0) =
   \mathrm{e}^{-|k|^\alpha}$.
2. **Factor of $2$ in the Gaussian covariance and sub-Gaussian representation
   (`\label{charmulti}`–`\label{Gnormdim2}`, lines 1016–1048, and line 1060)**:
   Under $\Psi(\vec{t}) = \mathrm{e}^{\mathrm{i}\vec{t}^T\bm{\mu}}
   \mathrm{e}^{-|\vec{t}^T\bm{Q}\vec{t}|^{\alpha / 2}}$ (`\eqref{charmulti}`), setting $\alpha = 2$
   corresponds to $\mathcal{N}(\bm{\mu}, 2\bm{Q})$ rather than $\mathcal{N}(\bm{\mu}, \bm{Q})$
   (`charFun_multivariateGaussian_two_smul`, `charFun_multivariateGaussian_one_ne_elliptic_two`).
   Likewise, for $\bm{G} \sim \mathcal{N}(\bm{0}, \bm{Q})$ and $S \sim \mathrm{Stable}(\alpha / 2,
   1, (\cos(\pi\alpha / 4))^{2 / \alpha}, 0)$, the product $\sqrt{S}\bm{G}$ has characteristic
   function $\exp(-(\tfrac{1}{2}\vec{t}^T\bm{Q}\vec{t})^{\alpha / 2})$
   (`charFun_subgaussianProductMeasure_one`, refuted against $\Psi$ on $\mathbb{R}^2$ at
   $\alpha = 3 / 2$, $\bm{Q} = \bm{I}_2$ in `charFun_subgaussianProductMeasure_one_ne`), whereas
   $\sqrt{2 S}\bm{G}$ (equivalently $\sqrt{S}\tilde{\bm{G}}$ with $\tilde{\bm{G}} \sim
   \mathcal{N}(\bm{0}, 2\bm{Q})$) realizes $\Psi(\vec{t})$
   (`charFun_subgaussianProductMeasure_two`).
-/

public section

noncomputable section

namespace Papers.arxiv_2503_13096

open MeasureTheory Matrix ProbabilityTheory Set
open scoped InnerProductSpace MatrixOrder NNReal Real Topology

/-! ### Section 3.3: Nolan $S_1$ Scalar Stable Laws -/

section S1Stable

/-- Auxiliary phase factor $\Phi_\alpha(t)$ in Nolan's $S_1$ univariate stable characteristic
function. -/
def s1StablePhi (α t : ℝ) : ℝ :=
  if α = 1 then -(2 / Real.pi) * Real.log |t| else Real.tan (Real.pi * α / 2)

lemma s1StablePhi_def (α t : ℝ) :
    s1StablePhi α t =
      if α = 1 then -(2 / Real.pi) * Real.log |t| else Real.tan (Real.pi * α / 2) := by rfl

@[simp, grind =]
theorem s1StablePhi_one (t : ℝ) :
    s1StablePhi 1 t = -(2 / Real.pi) * Real.log |t| := by exact ite_eq_left rfl

@[simp, grind =]
theorem s1StablePhi_of_ne_one {α : ℝ} (hα : α ≠ 1) (t : ℝ) :
    s1StablePhi α t = Real.tan (Real.pi * α / 2) := by exact ite_eq_right hα

/-- Univariate stable characteristic function $\varphi(t; \alpha, \beta, \sigma, \mu)$ in Nolan's
$S_1$ parameterization. -/
def s1StableCharFun (α β σ μ t : ℝ) : ℂ :=
  Complex.exp (Complex.I * t * μ -
    ((|σ * t| ^ α : ℝ) * (1 - Complex.I * β * Real.sign t * s1StablePhi α t)))

lemma s1StableCharFun_def (α β σ μ t : ℝ) :
    s1StableCharFun α β σ μ t = Complex.exp (Complex.I * t * μ -
      ((|σ * t| ^ α : ℝ) * (1 - Complex.I * β * Real.sign t * s1StablePhi α t))) := by rfl

/-- Scalar stable probability measure on $\mathbb{R}$ in Nolan's $S_1$ parameterization. -/
def stableS1Measure (α β : ℝ) (σ : ℝ≥0) (μ : ℝ) : Measure ℝ :=
  TauCeti.Probability.stableMeasure α β σ (μ - TauCeti.Probability.stableS1Location α β σ 0)

lemma stableS1Measure_def (α β : ℝ) (σ : ℝ≥0) (μ : ℝ) :
    stableS1Measure α β σ μ = TauCeti.Probability.stableMeasure α β σ
      (μ - TauCeti.Probability.stableS1Location α β σ 0) := by rfl

/-- For $\alpha \in (0, 2]$ and $|\beta| \le 1$, `stableS1Measure α β σ μ` is a probability
measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_stableS1Measure {α β : ℝ} (hα : α ∈ Ioc 0 2) (hβ : |β| ≤ 1)
    (σ : ℝ≥0) (μ : ℝ) : IsProbabilityMeasure (stableS1Measure α β σ μ) := by
  exact TauCeti.Probability.isProbabilityMeasure_stableMeasure hα hβ σ _

/-- Exact characteristic function of `stableS1Measure`: for $\alpha \in (0, 2]$ and $|\beta| \le 1$,
$\widehat{\nu_{\alpha, \beta, \sigma, \mu}}(t) = \varphi(t; \alpha, \beta, \sigma, \mu)$. -/
theorem charFun_stableS1Measure {α β : ℝ} (hα : α ∈ Ioc 0 2) (hβ : |β| ≤ 1)
    (σ : ℝ≥0) (μ t : ℝ) : charFun (stableS1Measure α β σ μ) t = s1StableCharFun α β σ μ t := by
  set m₀ : ℝ := μ - TauCeti.Probability.stableS1Location α β σ 0
  have hloc : TauCeti.Probability.stableS1Location α β σ m₀ = μ := by
    rw [TauCeti.Probability.stableS1Location_eq_add]; dsimp only [m₀]; ring
  rw [stableS1Measure_def, TauCeti.Probability.charFun_stableMeasure hα hβ σ m₀ t,
    s1StableCharFun_def]; congr 1
  rcases eq_or_ne α 1 with rfl | hα1
  · rw [TauCeti.Probability.stableCharacteristicExponent_add_location_eq_s1_one β σ m₀ t,
      hloc, s1StablePhi_one, Real.rpow_one]
    have habs_sign : |(σ : ℝ) * t| * Real.sign t = (σ : ℝ) * t := by
      rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg σ), mul_assoc]; congr 1
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · rw [abs_of_neg ht, Real.sign_of_neg ht]; ring
      · simp
      · rw [abs_of_pos ht, Real.sign_of_pos ht]; ring
    apply Complex.ext
    · simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero,
        Complex.sub_re, Complex.one_re, mul_one]; ring
    · simp only [Complex.add_im, Complex.neg_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, zero_mul, add_zero, neg_zero,
        zero_add, Complex.sub_im, Complex.one_im]
      linear_combination (2 / Real.pi * β * Real.log |t|) * habs_sign
  · rw [TauCeti.Probability.stableCharacteristicExponent_add_location_eq_s1_of_ne_one
      hα1 hα.1.ne' β σ m₀ t, hloc, s1StablePhi_of_ne_one hα1]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.sub_re,
        Complex.one_re, mul_one]; ring
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, Complex.I_re, mul_one, zero_mul, add_zero, zero_add, Complex.sub_im,
        Complex.one_im]; ring

/-- Standard symmetric $\alpha$-stable characteristic function
$\varphi(k; \alpha, 0, 1, 0) = \mathrm{e}^{-|k|^\alpha}$. -/
@[simp, grind =]
theorem s1StableCharFun_symm_std (α k : ℝ) :
    s1StableCharFun α 0 1 0 k = Complex.exp (-((|k| ^ α : ℝ) : ℂ)) := by
  rw [s1StableCharFun_def]; simp

/-- Measure-level symmetric $\alpha$-stable characteristic function for $\alpha \in (0, 2]$. -/
theorem charFun_stableS1Measure_symm_std {α : ℝ} (hα : α ∈ Ioc 0 2) (k : ℝ) :
    charFun (stableS1Measure α 0 1 0) k = Complex.exp (-((|k| ^ α : ℝ) : ℂ)) := by
  rw [charFun_stableS1Measure hα (by simp), NNReal.coe_one, s1StableCharFun_symm_std]

/-- Univariate elliptical $\alpha$-stable characteristic function: for $\sigma \ge 0$,
$\varphi(t; \alpha, 0, \sigma, \mu) = \mathrm{e}^{\mathrm{i} t \mu - (\sigma |t|)^\alpha}$. -/
theorem s1StableCharFun_elliptic {σ : ℝ} (hσ : 0 ≤ σ) (α μ t : ℝ) :
    s1StableCharFun α 0 σ μ t =
      Complex.exp (Complex.I * t * μ - (((σ * |t|) ^ α : ℝ) : ℂ)) := by
  rw [s1StableCharFun_def, abs_mul, abs_of_nonneg hσ]; simp

/-- Counterexample to the exponent-omitted formula $\mathrm{e}^{-|k|}$ at
$\alpha = 3 / 2 \in (0, 2]$ and $k = 4$. -/
theorem s1StableCharFun_ne_exp_neg_abs :
    s1StableCharFun (3 / 2) 0 1 0 4 ≠ Complex.exp (-((|(4 : ℝ)| : ℝ) : ℂ)) := by
  rw [s1StableCharFun_symm_std]
  have hpow : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by positivity)]; norm_num
  rw [show |(4 : ℝ)| = 4 by norm_num, hpow, ← Complex.ofReal_neg, ← Complex.ofReal_neg,
    ← Complex.ofReal_exp, ← Complex.ofReal_exp]
  intro heq; have hreal := Real.exp_injective (Complex.ofReal_injective heq); norm_num at hreal

/-- Measure-level counterexample to $\mathrm{e}^{-|k|}$ on `stableS1Measure (3 / 2) 0 1 0` at
$k = 4$. -/
theorem charFun_stableS1Measure_ne_exp_neg_abs :
    charFun (stableS1Measure (3 / 2) 0 1 0) 4 ≠ Complex.exp (-((|(4 : ℝ)| : ℝ) : ℂ)) := by
  rw [charFun_stableS1Measure_symm_std (by norm_num)]
  simpa only [s1StableCharFun_symm_std] using s1StableCharFun_ne_exp_neg_abs

end S1Stable

/-! ### Section 3.3.1 & Section 4.1: Multivariate Sub-Gaussian Laws and Agent-Based FSDE Step -/

section Subgaussian

/-- Multivariate elliptical $\alpha$-stable characteristic function
$\Psi(\vec{t}) = \exp(\mathrm{i}\langle \vec{t}, \bm{\mu}\rangle -
|\vec{t}^T \bm{Q} \vec{t}|^{\alpha / 2})$ on `EuclideanSpace ℝ (Fin d)`. -/
def multivariateEllipticCharFun {d : ℕ} (α : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)
    (μ t : EuclideanSpace ℝ (Fin d)) : ℂ :=
  Complex.exp ((⟪t, μ⟫_ℝ : ℂ) * Complex.I -
    ((|(t : Fin d → ℝ) ⬝ᵥ Q *ᵥ (t : Fin d → ℝ)| ^ (α / 2) : ℝ) : ℂ))

lemma multivariateEllipticCharFun_def {d : ℕ} (α : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)
    (μ t : EuclideanSpace ℝ (Fin d)) :
    multivariateEllipticCharFun α Q μ t = Complex.exp ((⟪t, μ⟫_ℝ : ℂ) * Complex.I -
      ((|(t : Fin d → ℝ) ⬝ᵥ Q *ᵥ (t : Fin d → ℝ)| ^ (α / 2) : ℝ) : ℂ)) := by rfl

/-- Isotropic centered specialization $\Psi(\vec{t}) = \mathrm{e}^{-\|\vec{t}\|^\alpha}$ when
$\bm{Q} = \bm{I}_d$ and $\bm{\mu} = \bm{0}$. -/
@[simp, grind =]
theorem multivariateEllipticCharFun_one_zero {d : ℕ} (α : ℝ) (t : EuclideanSpace ℝ (Fin d)) :
    multivariateEllipticCharFun α (1 : Matrix (Fin d) (Fin d) ℝ) 0 t =
      Complex.exp (-((‖t‖ ^ α : ℝ) : ℂ)) := by
  rw [multivariateEllipticCharFun_def, inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub,
    Matrix.one_mulVec]
  have hdot : (t : Fin d → ℝ) ⬝ᵥ (t : Fin d → ℝ) = ‖t‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
  rw [hdot, abs_of_nonneg (sq_nonneg ‖t‖), ← Real.rpow_natCast,
    ← Real.rpow_mul (norm_nonneg t), show (2 : ℕ) * (α / 2) = α by push_cast; ring]

/-- Scale parameter $\sigma = (\cos(\pi\alpha / 4))^{2 / \alpha}$ of the positive
$(\alpha / 2)$-stable subordinator. -/
def subgaussianSubordinatorScale (α : ℝ) : ℝ≥0 :=
  Real.toNNReal ((Real.cos (Real.pi * α / 4)) ^ (2 / α))

lemma subgaussianSubordinatorScale_def (α : ℝ) :
    subgaussianSubordinatorScale α = Real.toNNReal ((Real.cos (Real.pi * α / 4)) ^ (2 / α)) := by
  rfl

/-- Univariate $(\alpha / 2)$-stable subordinator law
$S \sim \mathrm{Stable}(\alpha / 2, 1, (\cos(\pi\alpha / 4))^{2 / \alpha}, 0)$ in Nolan's $S_1$
parameterization. -/
def subgaussianSubordinatorMeasure (α : ℝ) : Measure ℝ :=
  stableS1Measure (α / 2) 1 (subgaussianSubordinatorScale α) 0

lemma subgaussianSubordinatorMeasure_def (α : ℝ) :
    subgaussianSubordinatorMeasure α =
      stableS1Measure (α / 2) 1 (subgaussianSubordinatorScale α) 0 := by rfl

private lemma cos_pi_mul_div_four_pos {α : ℝ} (hα : α ∈ Ioo 0 2) :
    0 < Real.cos (Real.pi * α / 4) :=
  Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, hα.1], by nlinarith [Real.pi_pos, hα.2]⟩

private lemma subgaussianSubordinatorScale_pos {α : ℝ} (hα : α ∈ Ioo 0 2) :
    0 < subgaussianSubordinatorScale α := by
  have hcos := cos_pi_mul_div_four_pos hα
  rw [← NNReal.coe_pos, subgaussianSubordinatorScale_def,
    Real.coe_toNNReal _ (Real.rpow_nonneg hcos.le _)]; exact Real.rpow_pos_of_pos hcos _

private lemma subgaussianSubordinatorScale_rpow {α : ℝ} (hα : α ∈ Ioo 0 2) :
    (subgaussianSubordinatorScale α : ℝ) ^ (α / 2) = Real.cos (Real.pi * α / 4) := by
  have hcos := cos_pi_mul_div_four_pos hα
  rw [subgaussianSubordinatorScale_def, Real.coe_toNNReal _ (Real.rpow_nonneg hcos.le _),
    ← Real.rpow_mul hcos.le, show 2 / α * (α / 2) = 1 by field_simp [hα.1.ne'], Real.rpow_one]

/-- For $\alpha \in (0, 2)$, `subgaussianSubordinatorMeasure α` is a probability measure. -/
theorem isProbabilityMeasure_subgaussianSubordinatorMeasure {α : ℝ} (hα : α ∈ Ioo 0 2) :
    IsProbabilityMeasure (subgaussianSubordinatorMeasure α) := by
  exact isProbabilityMeasure_stableS1Measure ⟨by linarith [hα.1], by linarith [hα.2]⟩ (by simp) _ 0

/-- Topological support of `subgaussianSubordinatorMeasure α` ($\alpha \in (0, 2)$) is
$[0, \infty)$. -/
theorem support_subgaussianSubordinatorMeasure {α : ℝ} (hα : α ∈ Ioo 0 2) :
    (subgaussianSubordinatorMeasure α).support = Ici 0 := by
  set σ := subgaussianSubordinatorScale α
  set m₀ := (0 : ℝ) - TauCeti.Probability.stableS1Location (α / 2) 1 σ 0
  have hloc : TauCeti.Probability.stableS1Location (α / 2) 1 σ m₀ = 0 := by
    rw [TauCeti.Probability.stableS1Location_eq_add]; dsimp only [m₀]; ring
  rw [subgaussianSubordinatorMeasure_def, stableS1Measure_def,
    TauCeti.Probability.support_stableMeasure_one_of_lt_one
      ⟨by linarith [hα.1], by linarith [hα.2]⟩ (subgaussianSubordinatorScale_pos hα) m₀, hloc]

/-- Samples from `subgaussianSubordinatorMeasure α` ($\alpha \in (0, 2)$) are almost surely
nonnegative. -/
theorem ae_nonneg_subgaussianSubordinatorMeasure {α : ℝ} (hα : α ∈ Ioo 0 2) :
    ∀ᵐ s ∂subgaussianSubordinatorMeasure α, 0 ≤ s := by
  rw [ae_iff]
  have hsub : {s : ℝ | ¬ 0 ≤ s} ⊆ (subgaussianSubordinatorMeasure α).supportᶜ := by
    rw [support_subgaussianSubordinatorMeasure hα]; intro _ hs; simpa using hs
  exact measure_mono_null hsub Measure.measure_compl_support

/-- Exact Laplace transform of the positive $(\alpha / 2)$-stable subordinator: for
$\alpha \in (0, 2)$ and $u \ge 0$,
$\int_{\mathbb{R}} \mathrm{e}^{-u s}\,\mathrm{d}\mu_S(s) = \mathrm{e}^{-u^{\alpha / 2}}$. -/
theorem laplace_subgaussianSubordinatorMeasure {α u : ℝ} (hα : α ∈ Ioo 0 2) (hu : 0 ≤ u) :
    (∫ s : ℝ, Real.exp (-(u * s)) ∂subgaussianSubordinatorMeasure α) =
      Real.exp (-(u ^ (α / 2))) := by
  set σ := subgaussianSubordinatorScale α
  set m₀ := (0 : ℝ) - TauCeti.Probability.stableS1Location (α / 2) 1 σ 0
  have hα_half : α / 2 ∈ Ioo 0 2 := ⟨by linarith [hα.1], by linarith [hα.2]⟩
  have hα_ne1 : α / 2 ≠ 1 := by linarith [hα.2]
  have hm₀ : m₀ = (σ : ℝ) * Real.tan (Real.pi * (α / 2) / 2) := by
    dsimp only [m₀]; rw [TauCeti.Probability.stableS1Location_of_ne_one hα_ne1]; ring
  have hmgf := TauCeti.Probability.mgf_id_stableMeasure_eq_exp_integral
    (α := α / 2) (β := 1) hα_half (by norm_num) σ m₀ (t := -u) (by rw [one_mul]; linarith)
  have hint := TauCeti.Probability.integral_exp_mul_sub_one_sub_mul_sin_stableLevyMeasure_of_ne_one
    (α := α / 2) (β := 1) (t := (σ : ℝ) * (-u)) hα_half hα_ne1 (by norm_num)
    (by rw [one_mul]; exact mul_nonpos_of_nonneg_of_nonpos (NNReal.coe_nonneg σ) (by linarith))
  have hlhs : (∫ s : ℝ, Real.exp (-(u * s)) ∂subgaussianSubordinatorMeasure α) =
      mgf id (TauCeti.Probability.stableMeasure (α / 2) 1 σ m₀) (-u) := by
    rw [mgf, subgaussianSubordinatorMeasure_def, stableS1Measure_def]
    congr 1; ext s; simp [neg_mul]
  rw [hlhs, hmgf, hint, hm₀]; congr 1
  have habs : |(σ : ℝ) * -u| ^ (α / 2) = Real.cos (Real.pi * α / 4) * u ^ (α / 2) := by
    rw [abs_mul, abs_neg, abs_of_nonneg (NNReal.coe_nonneg σ), abs_of_nonneg hu,
      Real.mul_rpow (NNReal.coe_nonneg σ) hu, subgaussianSubordinatorScale_rpow hα]
  have hcos : Real.cos (Real.pi * α / 4) ≠ 0 := (cos_pi_mul_div_four_pos hα).ne'
  rw [habs, show Real.pi * (α / 2) / 2 = Real.pi * α / 4 by ring]; field_simp [hcos]; ring

/-- Sub-Gaussian product measure on `EuclideanSpace ℝ (Fin d)` given by the law of
$\sqrt{c S}\,\bm{G}$ for independent $S \sim \text{`subgaussianSubordinatorMeasure α`}$ and
$\bm{G} \sim \mathcal{N}(\bm{0}, \bm{Q})$. -/
def subgaussianProductMeasure (d : ℕ) (α c : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  ((subgaussianSubordinatorMeasure α).prod (multivariateGaussian 0 Q)).map
    (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (c * p.1) • p.2)

lemma subgaussianProductMeasure_def (d : ℕ) (α c : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) :
    subgaussianProductMeasure d α c Q =
      ((subgaussianSubordinatorMeasure α).prod (multivariateGaussian 0 Q)).map
        (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (c * p.1) • p.2) := by rfl

private lemma measurable_subgaussianProductMap (d : ℕ) (c : ℝ) :
    Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (c * p.1) • p.2) :=
  (((continuous_const.mul continuous_fst).sqrt).smul continuous_snd).measurable

/-- For $\alpha \in (0, 2)$, `subgaussianProductMeasure d α c Q` is a probability measure. -/
theorem isProbabilityMeasure_subgaussianProductMeasure {d : ℕ} {α : ℝ} (hα : α ∈ Ioo 0 2)
    (c : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) :
    IsProbabilityMeasure (subgaussianProductMeasure d α c Q) := by
  let _ := isProbabilityMeasure_subgaussianSubordinatorMeasure hα
  rw [subgaussianProductMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_subgaussianProductMap d c).aemeasurable).mpr inferInstance

/-- At $\bm{Q} = \bm{I}_d$, `subgaussianProductMeasure d α c 1` is spherically symmetric on
`EuclideanSpace ℝ (Fin d)`. -/
theorem isSphericallySymmetric_subgaussianProductMeasure_one (d : ℕ) (α c : ℝ) :
    IsSphericallySymmetric (subgaussianProductMeasure d α c (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  rw [isSphericallySymmetric_def]; intro U
  have _ : IsFiniteMeasure (subgaussianSubordinatorMeasure α) := by
    rw [subgaussianSubordinatorMeasure_def, stableS1Measure_def]; infer_instance
  have hmeas := measurable_subgaussianProductMap d c
  rw [subgaussianProductMeasure_def, multivariateGaussian_zero_one,
    Measure.map_map U.continuous.measurable hmeas]
  have hcomp : (U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ∘
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (c * p.1) • p.2) =
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (c * p.1) • p.2) ∘
        Prod.map id (U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) := by
    funext p; simp [map_smul]
  rw [hcomp, ← Measure.map_map hmeas (measurable_id.prodMap U.continuous.measurable),
    ← Measure.map_prod_map _ _ measurable_id U.continuous.measurable, Measure.map_id,
    stdGaussian_map U]

/-- For $\alpha \in (0, 2)$ and positive semidefinite $\bm{Q}$, `subgaussianProductMeasure d α c Q`
is elliptically symmetric on `EuclideanSpace ℝ (Fin d)`. -/
theorem isEllipticallySymmetric_subgaussianProductMeasure {d : ℕ} {α : ℝ} (hα : α ∈ Ioo 0 2)
    (c : ℝ) {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosSemidef) :
    IsEllipticallySymmetric (subgaussianProductMeasure d α c Q) := by
  let _ := isProbabilityMeasure_subgaussianSubordinatorMeasure hα
  let _ := isProbabilityMeasure_subgaussianProductMeasure hα c (1 : Matrix (Fin d) (Fin d) ℝ)
  obtain ⟨P, -, hP⟩ := exists_isEllipticalWith_multivariateGaussian 0 hQ
  rw [isEllipticalWith_iff] at hP
  refine ⟨0, P, subgaussianProductMeasure d α c 1, inferInstance,
    isSphericallySymmetric_subgaussianProductMeasure_one d α c, ?_⟩
  have hmeas := measurable_subgaussianProductMap d c
  have hmeas_ell := measurable_ellipticalTransform (0 : EuclideanSpace ℝ (Fin d)) P
  rw [subgaussianProductMeasure_def, subgaussianProductMeasure_def, multivariateGaussian_zero_one,
    hP.2, ← Measure.map_id (μ := subgaussianSubordinatorMeasure α),
    Measure.map_prod_map _ _ measurable_id hmeas_ell, Measure.map_id,
    Measure.map_map hmeas (measurable_id.prodMap hmeas_ell), Measure.map_map hmeas_ell hmeas]
  congr 1; funext p; simp [ellipticalTransform_apply, map_smul]

/-- Master characteristic-function formula for `subgaussianProductMeasure d α c Q`: when
$\alpha \in (0, 2)$, $c \ge 0$, and $\bm{Q}$ is positive semidefinite,
$\widehat{\mu_{d, \alpha, c, Q}}(\vec{t}) =
\exp(-(\frac{c}{2}\,\vec{t}^T \bm{Q} \vec{t})^{\alpha / 2})$. -/
theorem charFun_subgaussianProductMeasure {d : ℕ} {α c : ℝ} (hα : α ∈ Ioo 0 2) (hc : 0 ≤ c)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosSemidef) (t : EuclideanSpace ℝ (Fin d)) :
    charFun (subgaussianProductMeasure d α c Q) t =
      Complex.exp
        (-(((c / 2 * ((t : Fin d → ℝ) ⬝ᵥ Q *ᵥ (t : Fin d → ℝ))) ^ (α / 2) : ℝ) : ℂ)) := by
  let _ := isProbabilityMeasure_subgaussianSubordinatorMeasure hα
  set μ_S := subgaussianSubordinatorMeasure α
  set μ_G := multivariateGaussian 0 Q
  set q : ℝ := (t : Fin d → ℝ) ⬝ᵥ Q *ᵥ (t : Fin d → ℝ)
  have hq : 0 ≤ q := hQ.dotProduct_mulVec_nonneg (t : Fin d → ℝ)
  let Φ : ℝ × EuclideanSpace ℝ (Fin d) → ℂ := fun p ↦
    Complex.exp ((⟪Real.sqrt (c * p.1) • p.2, t⟫_ℝ : ℂ) * Complex.I)
  have hΦ_cont : Continuous Φ := Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp
      ((((continuous_const.mul continuous_fst).sqrt).smul continuous_snd).inner
        continuous_const)).mul continuous_const)
  have hΦ_int : Integrable Φ (μ_S.prod μ_G) :=
    Integrable.of_bound hΦ_cont.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
      dsimp only [Φ]; rw [Complex.norm_exp]; simp)
  rw [charFun_apply, subgaussianProductMeasure_def,
    integral_map (measurable_subgaussianProductMap d c).aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))]
  change (∫ p, Φ p ∂μ_S.prod μ_G) = _
  rw [integral_prod Φ hΦ_int]
  have hinner : ∀ s : ℝ, (∫ g, Φ (s, g) ∂μ_G) =
      Complex.exp (-(((Real.sqrt (c * s) ^ 2 * q / 2 : ℝ)) : ℂ)) := fun s ↦ by
    have heq_g : (∫ g, Φ (s, g) ∂μ_G) = charFun μ_G (Real.sqrt (c * s) • t) := by
      rw [charFun_apply]; refine integral_congr_ae (ae_of_all _ fun _ ↦ ?_)
      dsimp only [Φ]; rw [real_inner_smul_left, real_inner_smul_right]
    rw [heq_g, charFun_multivariateGaussian hQ (Real.sqrt (c * s) • t)]; congr 1
    have hquad : ((Real.sqrt (c * s) • t : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ) ⬝ᵥ
        Q *ᵥ ((Real.sqrt (c * s) • t : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ) =
        Real.sqrt (c * s) ^ 2 * q := by
      change (Real.sqrt (c * s) • (t : Fin d → ℝ)) ⬝ᵥ
        Q *ᵥ (Real.sqrt (c * s) • (t : Fin d → ℝ)) = _
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      dsimp only [q]; ring
    rw [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, hquad]; push_cast; ring
  simp_rw [hinner]
  have hae : (fun s : ℝ ↦ Complex.exp (-(((Real.sqrt (c * s) ^ 2 * q / 2 : ℝ)) : ℂ)))
      =ᵐ[μ_S] fun s : ℝ ↦ (Real.exp (-((c / 2 * q) * s)) : ℂ) := by
    filter_upwards [ae_nonneg_subgaussianSubordinatorMeasure hα] with s hs
    rw [Real.sq_sqrt (mul_nonneg hc hs), Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [integral_congr_ae hae, integral_complex_ofReal,
    laplace_subgaussianSubordinatorMeasure hα (by positivity : 0 ≤ c / 2 * q),
    Complex.ofReal_exp, Complex.ofReal_neg]

/-- Characteristic function of the unscaled product $\sqrt{S}\bm{G}$ ($c = 1$) for
$\alpha \in (0, 2)$ and positive semidefinite $\bm{Q}$. -/
theorem charFun_subgaussianProductMeasure_one {d : ℕ} {α : ℝ} (hα : α ∈ Ioo 0 2)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosSemidef) (t : EuclideanSpace ℝ (Fin d)) :
    charFun (subgaussianProductMeasure d α 1 Q) t =
      Complex.exp
        (-(((2⁻¹ * ((t : Fin d → ℝ) ⬝ᵥ Q *ᵥ (t : Fin d → ℝ))) ^ (α / 2) : ℝ) : ℂ)) := by
  simpa only [one_div] using charFun_subgaussianProductMeasure hα zero_le_one hQ t

/-- Counterexample in dimension $d = 2$: at $\alpha = 3 / 2 \in (0, 2)$, $\bm{Q} = \bm{I}_2$, and
$\vec{t} = \bm{e}_0$, $\widehat{\mu_{2, 3/2, 1, I_2}}(\bm{e}_0) = \mathrm{e}^{-2^{-3 / 4}} \ne
\mathrm{e}^{-1} = \Psi(\bm{e}_0)$. -/
theorem charFun_subgaussianProductMeasure_one_ne :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    charFun (subgaussianProductMeasure 2 (3 / 2) 1 (1 : Matrix (Fin 2) (Fin 2) ℝ)) e₀ ≠
      multivariateEllipticCharFun (3 / 2) (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 e₀ := by
  intro e₀
  have hα : (3 / 2 : ℝ) ∈ Ioo 0 2 := by norm_num
  have he0_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he0_quad : (e₀ : Fin 2 → ℝ) ⬝ᵥ (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (e₀ : Fin 2 → ℝ) = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by rw [he0_norm]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at hsq; rw [Matrix.one_mulVec]
    simpa [dotProduct, Real.norm_eq_abs, sq] using hsq
  rw [charFun_subgaussianProductMeasure_one hα Matrix.PosSemidef.one e₀, he0_quad, mul_one,
    multivariateEllipticCharFun_one_zero, he0_norm, Real.one_rpow,
    show (3 / 2 : ℝ) / 2 = 3 / 4 by ring, ← Complex.ofReal_neg, ← Complex.ofReal_neg,
    ← Complex.ofReal_exp, ← Complex.ofReal_exp]
  intro heq
  have hreal := Real.exp_injective (Complex.ofReal_injective heq)
  have hlt : (2⁻¹ : ℝ) ^ (3 / 4 : ℝ) < 1 :=
    (Real.rpow_lt_rpow (by positivity) (by norm_num) (by positivity)).trans_eq (Real.one_rpow _)
  linarith

/-- Gaussian covariance discrepancy at $\alpha = 2$: on $\mathbb{R}^2$ with $\bm{Q} = \bm{I}_2$,
$\mathcal{N}(\bm{0}, \bm{I}_2)$ has characteristic function $\mathrm{e}^{-1 / 2}$ at $\bm{e}_0$,
whereas $\Psi(\bm{e}_0) = \mathrm{e}^{-1}$. -/
theorem charFun_multivariateGaussian_one_ne_elliptic_two :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    charFun (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) e₀ ≠
      multivariateEllipticCharFun 2 (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 e₀ := by
  intro e₀
  have he0_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  rw [multivariateGaussian_zero_one, charFun_stdGaussian, he0_norm,
    multivariateEllipticCharFun_one_zero, he0_norm]; norm_num
  rw [show -((1 : ℂ) / 2) = ((-1 / 2 : ℝ) : ℂ) by push_cast; ring,
    show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp, ← Complex.ofReal_exp]
  intro heq; have hreal := Real.exp_injective (Complex.ofReal_injective heq); norm_num at hreal

/-- Repaired Gaussian specialization at $\alpha = 2$: for positive semidefinite $\bm{Q}$,
$\mathcal{N}(\bm{\mu}, 2\bm{Q})$ has characteristic function `multivariateEllipticCharFun 2 Q μ`. -/
theorem charFun_multivariateGaussian_two_smul {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosSemidef) (μ t : EuclideanSpace ℝ (Fin d)) :
    charFun (multivariateGaussian μ ((2 : ℝ) • Q)) t =
      multivariateEllipticCharFun 2 Q μ t := by
  have hq : 0 ≤ (t : Fin d → ℝ) ⬝ᵥ Q *ᵥ (t : Fin d → ℝ) :=
    hQ.dotProduct_mulVec_nonneg (t : Fin d → ℝ)
  rw [charFun_multivariateGaussian (hQ.smul zero_le_two) t, multivariateEllipticCharFun_def,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, abs_of_nonneg hq,
    show (2 : ℝ) / 2 = 1 by ring, Real.rpow_one]
  congr 2; push_cast; ring

/-- Repaired sub-Gaussian representation ($c = 2$): for $\alpha \in (0, 2)$ and positive
semidefinite $\bm{Q}$, $\bm{Z} = \sqrt{2 S}\,\bm{G}$ (`subgaussianProductMeasure d α 2 Q`) has
exact characteristic function `multivariateEllipticCharFun α Q 0`. -/
theorem charFun_subgaussianProductMeasure_two {d : ℕ} {α : ℝ} (hα : α ∈ Ioo 0 2)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosSemidef) (t : EuclideanSpace ℝ (Fin d)) :
    charFun (subgaussianProductMeasure d α 2 Q) t = multivariateEllipticCharFun α Q 0 t := by
  have hq : 0 ≤ (t : Fin d → ℝ) ⬝ᵥ Q *ᵥ (t : Fin d → ℝ) :=
    hQ.dotProduct_mulVec_nonneg (t : Fin d → ℝ)
  rw [charFun_subgaussianProductMeasure hα zero_le_two hQ t, multivariateEllipticCharFun_def,
    inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, div_self two_ne_zero, one_mul,
    abs_of_nonneg hq]

/-- Equivalence between $\sqrt{2 S}\,\bm{G}$ ($\bm{G} \sim \mathcal{N}(\bm{0}, \bm{Q})$) and
$\sqrt{S}\,\tilde{\bm{G}}$ ($\tilde{\bm{G}} \sim \mathcal{N}(\bm{0}, 2\bm{Q})$) for
$\alpha \in (0, 2)$ and positive semidefinite $\bm{Q}$. -/
theorem subgaussianProductMeasure_two_eq_prod_two_smul {d : ℕ} {α : ℝ} (hα : α ∈ Ioo 0 2)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosSemidef) :
    subgaussianProductMeasure d α 2 Q = subgaussianProductMeasure d α 1 ((2 : ℝ) • Q) := by
  let _ := isProbabilityMeasure_subgaussianProductMeasure hα 2 Q
  let _ := isProbabilityMeasure_subgaussianProductMeasure hα 1 ((2 : ℝ) • Q)
  apply Measure.ext_of_charFun; funext t
  have hq : 0 ≤ (t : Fin d → ℝ) ⬝ᵥ Q *ᵥ (t : Fin d → ℝ) :=
    hQ.dotProduct_mulVec_nonneg (t : Fin d → ℝ)
  rw [charFun_subgaussianProductMeasure_two hα hQ t,
    charFun_subgaussianProductMeasure_one hα (hQ.smul zero_le_two) t,
    multivariateEllipticCharFun_def, inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, abs_of_nonneg hq]
  congr 4; ring

/-- Single-step spatial increment law $(\Delta t)^{1 / \alpha} \sqrt{c S}\,\bm{G}$ on
`EuclideanSpace ℝ (Fin d)` for the agent-based fractional SDE. -/
def fsdeIncrementMeasure (d : ℕ) (α c Δt : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (subgaussianProductMeasure d α c Q).map (fun z ↦ (Δt ^ (1 / α)) • z)

lemma fsdeIncrementMeasure_def (d : ℕ) (α c Δt : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) :
    fsdeIncrementMeasure d α c Δt Q =
      (subgaussianProductMeasure d α c Q).map (fun z ↦ (Δt ^ (1 / α)) • z) := by rfl

/-- For $\alpha \in (0, 2)$, `fsdeIncrementMeasure d α c Δt Q` is a probability measure. -/
theorem isProbabilityMeasure_fsdeIncrementMeasure {d : ℕ} {α : ℝ} (hα : α ∈ Ioo 0 2)
    (c Δt : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) :
    IsProbabilityMeasure (fsdeIncrementMeasure d α c Δt Q) := by
  let _ := isProbabilityMeasure_subgaussianProductMeasure hα c Q
  rw [fsdeIncrementMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (continuous_const_smul _).measurable.aemeasurable).mpr inferInstance

/-- Characteristic function of the repaired two-dimensional isotropic FSDE increment
$(\Delta t)^{1 / \alpha} \sqrt{2 S}\,\bm{G}$ ($\bm{G} \sim \mathcal{N}(\bm{0}, \bm{I}_2)$): for
$\alpha \in (0, 2)$ and $\Delta t > 0$, $\widehat{\mu_{\Delta X}}(\vec{k}) =
\mathrm{e}^{-\Delta t\,\|\vec{k}\|^\alpha}$. -/
theorem charFun_fsdeIncrementMeasure_two_fin_two {α Δt : ℝ} (hα : α ∈ Ioo 0 2) (hΔt : 0 < Δt)
    (k : EuclideanSpace ℝ (Fin 2)) :
    charFun (fsdeIncrementMeasure 2 α 2 Δt (1 : Matrix (Fin 2) (Fin 2) ℝ)) k =
      Complex.exp (-((Δt * ‖k‖ ^ α : ℝ) : ℂ)) := by
  let _ := isProbabilityMeasure_subgaussianProductMeasure hα 2 (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hscale_pos : 0 < Δt ^ (1 / α) := Real.rpow_pos_of_pos hΔt (1 / α)
  have hcf_map : charFun (fsdeIncrementMeasure 2 α 2 Δt (1 : Matrix (Fin 2) (Fin 2) ℝ)) k =
      charFun (subgaussianProductMeasure 2 α 2 (1 : Matrix (Fin 2) (Fin 2) ℝ))
        ((Δt ^ (1 / α)) • k) := by
    rw [fsdeIncrementMeasure_def, charFun_apply, charFun_apply,
      integral_map (continuous_const_smul _).measurable.aemeasurable
        (Continuous.aestronglyMeasurable (by fun_prop))]
    refine integral_congr_ae (ae_of_all _ fun _ ↦ ?_)
    dsimp only; rw [real_inner_smul_left, real_inner_smul_right]
  rw [hcf_map, charFun_subgaussianProductMeasure_two hα Matrix.PosSemidef.one,
    multivariateEllipticCharFun_one_zero, norm_smul, Real.norm_of_nonneg hscale_pos.le,
    Real.mul_rpow hscale_pos.le (norm_nonneg k), ← Real.rpow_mul hΔt.le,
    one_div_mul_cancel hα.1.ne', Real.rpow_one]

/-- Characteristic function of the literal unscaled two-dimensional FSDE increment
$(\Delta t)^{1 / \alpha} \sqrt{S}\,\bm{G}$ ($c = 1$): for $\alpha \in (0, 2)$ and $\Delta t > 0$,
$\widehat{\mu_{\Delta X, 1}}(\vec{k}) =
\mathrm{e}^{-2^{-\alpha / 2}\,\Delta t\,\|\vec{k}\|^\alpha}$. -/
theorem charFun_fsdeIncrementMeasure_one_fin_two {α Δt : ℝ} (hα : α ∈ Ioo 0 2) (hΔt : 0 < Δt)
    (k : EuclideanSpace ℝ (Fin 2)) :
    charFun (fsdeIncrementMeasure 2 α 1 Δt (1 : Matrix (Fin 2) (Fin 2) ℝ)) k =
      Complex.exp (-(((2⁻¹ : ℝ) ^ (α / 2) * Δt * ‖k‖ ^ α : ℝ) : ℂ)) := by
  let _ := isProbabilityMeasure_subgaussianProductMeasure hα 1 (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hscale_pos : 0 < Δt ^ (1 / α) := Real.rpow_pos_of_pos hΔt (1 / α)
  have hcf_map : charFun (fsdeIncrementMeasure 2 α 1 Δt (1 : Matrix (Fin 2) (Fin 2) ℝ)) k =
      charFun (subgaussianProductMeasure 2 α 1 (1 : Matrix (Fin 2) (Fin 2) ℝ))
        ((Δt ^ (1 / α)) • k) := by
    rw [fsdeIncrementMeasure_def, charFun_apply, charFun_apply,
      integral_map (continuous_const_smul _).measurable.aemeasurable
        (Continuous.aestronglyMeasurable (by fun_prop))]
    refine integral_congr_ae (ae_of_all _ fun _ ↦ ?_)
    dsimp only; rw [real_inner_smul_left, real_inner_smul_right]
  set v := ((Δt ^ (1 / α)) • k : EuclideanSpace ℝ (Fin 2))
  have hv_quad : (v : Fin 2 → ℝ) ⬝ᵥ (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (v : Fin 2 → ℝ) =
      ‖v‖ ^ 2 := by
    rw [Matrix.one_mulVec, EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
  have hv_norm : ‖v‖ ^ 2 = (Δt ^ (1 / α)) ^ 2 * ‖k‖ ^ 2 := by
    dsimp only [v]; rw [norm_smul, Real.norm_of_nonneg hscale_pos.le, mul_pow]
  rw [hcf_map, charFun_subgaussianProductMeasure_one hα Matrix.PosSemidef.one, hv_quad, hv_norm]
  congr 2
  have hbase : 2⁻¹ * ((Δt ^ (1 / α)) ^ 2 * ‖k‖ ^ 2) =
      2⁻¹ * ((Δt ^ (1 / α) * ‖k‖) ^ (2 : ℝ)) := by
    rw [← mul_pow, ← Real.rpow_natCast]; push_cast; rfl
  rw [hbase, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (by positivity), show (2 : ℝ) * (α / 2) = α by ring,
    Real.mul_rpow hscale_pos.le (norm_nonneg k), ← Real.rpow_mul hΔt.le,
    one_div_mul_cancel hα.1.ne', Real.rpow_one, mul_assoc]

end Subgaussian

end Papers.arxiv_2503_13096
