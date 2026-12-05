module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico M. Temme, "Asymptotic analysis of the
   normal inverse Gaussian cumulative distribution", arXiv:2509.05664v2,
   https://arxiv.org/abs/2509.05664. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Mehler
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Basic.Real.Sign
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Definitions for the Normal Inverse Gaussian Cumulative Distribution and Its Asymptotics

This module defines the parameters, integral representations, complex saddle-point and pole
quantities, series coefficients, and asymptotic expansion partial sums from Nico M. Temme,
*Asymptotic analysis of the normal inverse Gaussian cumulative distribution* (`arXiv:2509.05664v2`).

## Main definitions

* `Papers.arxiv_2509_05664.ValidNIGParams`: standing parameter conditions
  `0 < α ∧ -α < β ∧ β < α ∧ 0 < δ` (Eq. (1.5)).
* `Papers.arxiv_2509_05664.nigGamma`, `nigXi`, `nigXiZero`, `nigTransitionPoint`,
  `nigOmega`, `nigLargeParam`, `nigTau`, `nigNu`, `nigPhase`, `nigPoleSPlus`, `nigPoleSMinus`,
  `nigSigmaPlus`, `nigSigmaMinus`, `nigW`, `nigZetaPlus`, `nigZetaMinus`:
  derived parameters $\gamma, \xi, \xi_0, x_0, \omega, z, \tau, \nu, \phi(t), s_\pm, \sigma_\pm,
  w, \zeta_\pm$ (Eqs. (1.3), (1.5), (2.2), (2.4), (2.5), (2.11), (2.12), (3.7), (3.11), (4.16)).
* `Papers.arxiv_2509_05664.nigPDFBessel`, `nigCDFBessel`, `nigComplementaryBessel`,
  `nigComplementaryElem`, `nigCDFElemNeg`: Bessel-$K_1$ and elementary-function integral
  representations of $F$ and $G$ (Eqs. (1.1), (1.2), (1.4), (1.6)).
* `Papers.arxiv_2509_05664.nigIntegralTrans01`, `nigIntegralTrans03`, `nigIntegralTrans07`,
  `nigShiftedIntegralG`, `nigShiftedIntegralF`, `nigIntegralPrep03`, `nigIntegrandF`,
  `nigIntegralPrep05`, `nigIntegralU`, `nigIntegralV`, `nigKernelG`, `nigKernelGZero`,
  `nigFPlusIntegral`, `nigFPlus`, `nigFMinus`, `nigF`, `nigG`, `nigGPlus`: transformed integrals
  and uniform decomposition components (Sections 2–4).
* `Papers.arxiv_2509_05664.pochhammer`, `nigCoeffU`, `nigAsympSumU`, `faddeevaW`,
  `nigCoeffB`, `nigCoeffC`, `nigCoeffA`, `nigCoeffD`, `nigUniformAsympU`,
  `nigUniformAsympFPlus`, `nigUniformAsympFMinus`, `nigUniformAsympFPlusSimplified`,
  `nigUniformAsympFMinusSimplified`, `nigUniformAsympGPlus`: Pochhammer symbol, Maclaurin and
  recursive coefficients, and Laplace / uniform complementary-error-function asymptotic partial sums
  (Sections 4–5).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_05664

open Complex Filter MeasureTheory Set
open scoped Topology

/-! ### Section 1–3: Parameters and geometric / pole quantities -/

/-- Standing domain hypotheses for the four parameters `(α, β, μ, δ)` of the normal inverse
Gaussian distribution (Eq. (1.5)): `0 < α`, `-α < β < α`, and `0 < δ`. -/
def ValidNIGParams (α β _μ δ : ℝ) : Prop :=
  0 < α ∧ -α < β ∧ β < α ∧ 0 < δ

theorem validNIGParams_def (α β μ δ : ℝ) :
    ValidNIGParams α β μ δ ↔ 0 < α ∧ -α < β ∧ β < α ∧ 0 < δ := by
  rfl

@[simp]
theorem validNIGParams_iff (α β μ δ : ℝ) :
    ValidNIGParams α β μ δ ↔ 0 < α ∧ -α < β ∧ β < α ∧ 0 < δ := by
  rfl

/-- Parameter $\gamma = \sqrt{\alpha^2 - \beta^2}$ (Eqs. (1.1), (1.5), (3.11)). -/
def nigGamma (α β : ℝ) : ℝ :=
  Real.sqrt (α ^ 2 - β ^ 2)

theorem nigGamma_def (α β : ℝ) : nigGamma α β = Real.sqrt (α ^ 2 - β ^ 2) := by
  rfl

@[simp]
theorem nigGamma_apply (α β : ℝ) : nigGamma α β = Real.sqrt (α ^ 2 - β ^ 2) := by
  rfl

/-- Shifted argument $\xi = x - \mu$ (Eqs. (1.5), (3.11)). -/
def nigXi (x μ : ℝ) : ℝ :=
  x - μ

theorem nigXi_def (x μ : ℝ) : nigXi x μ = x - μ := by
  rfl

@[simp]
theorem nigXi_apply (x μ : ℝ) : nigXi x μ = x - μ := by
  rfl

/-- Transition shift $\xi_0 = \frac{\beta \delta}{\gamma}$ (Eqs. (2.12), (3.11)). -/
def nigXiZero (α β δ : ℝ) : ℝ :=
  β * δ / nigGamma α β

theorem nigXiZero_def (α β δ : ℝ) : nigXiZero α β δ = β * δ / nigGamma α β := by
  rfl

@[simp]
theorem nigXiZero_apply (α β δ : ℝ) : nigXiZero α β δ = β * δ / nigGamma α β := by
  rfl

/-- Transition value $x_0 = \mu + \frac{\beta \delta}{\sqrt{\alpha^2 - \beta^2}} = \mu + \xi_0$
(Eqs. (1.3), (2.12), (3.11)). -/
def nigTransitionPoint (α β μ δ : ℝ) : ℝ :=
  μ + nigXiZero α β δ

theorem nigTransitionPoint_def (α β μ δ : ℝ) :
    nigTransitionPoint α β μ δ = μ + nigXiZero α β δ := by
  rfl

@[simp]
theorem nigTransitionPoint_apply (α β μ δ : ℝ) :
    nigTransitionPoint α β μ δ = μ + nigXiZero α β δ := by
  rfl

/-- Distance parameter $\omega = \sqrt{\xi^2 + \delta^2} = \sqrt{(x - \mu)^2 + \delta^2}$
(Eqs. (2.4), (3.11)). -/
def nigOmega (x μ δ : ℝ) : ℝ :=
  Real.sqrt ((nigXi x μ) ^ 2 + δ ^ 2)

theorem nigOmega_def (x μ δ : ℝ) :
    nigOmega x μ δ = Real.sqrt ((nigXi x μ) ^ 2 + δ ^ 2) := by
  rfl

@[simp]
theorem nigOmega_apply (x μ δ : ℝ) :
    nigOmega x μ δ = Real.sqrt ((nigXi x μ) ^ 2 + δ ^ 2) := by
  rfl

/-- Large asymptotic parameter $z = 2 \alpha \omega$ (Eq. (3.11)). -/
def nigLargeParam (x α μ δ : ℝ) : ℝ :=
  2 * α * nigOmega x μ δ

theorem nigLargeParam_def (x α μ δ : ℝ) :
    nigLargeParam x α μ δ = 2 * α * nigOmega x μ δ := by
  rfl

@[simp]
theorem nigLargeParam_apply (x α μ δ : ℝ) :
    nigLargeParam x α μ δ = 2 * α * nigOmega x μ δ := by
  rfl

/-- Angle $\tau = \arccos(\beta / \alpha) \in (0, \pi)$ satisfying $\cos(\tau) = \beta / \alpha$
(Eqs. (2.2), (3.11)). -/
def nigTau (α β : ℝ) : ℝ :=
  Real.arccos (β / α)

theorem nigTau_def (α β : ℝ) : nigTau α β = Real.arccos (β / α) := by
  rfl

@[simp]
theorem nigTau_apply (α β : ℝ) : nigTau α β = Real.arccos (β / α) := by
  rfl

/-- Angle $\nu = \arccos(\xi / \omega) \in (0, \pi)$ satisfying $\xi = \omega \cos(\nu)$ and
$\delta = \omega \sin(\nu)$, with $\nu = \arctan(\delta / \xi) \in (0, \pi / 2)$ when $\xi > 0$
(Eqs. (2.5), (2.11), (3.11)). -/
def nigNu (x μ δ : ℝ) : ℝ :=
  Real.arccos (nigXi x μ / nigOmega x μ δ)

theorem nigNu_def (x μ δ : ℝ) :
    nigNu x μ δ = Real.arccos (nigXi x μ / nigOmega x μ δ) := by
  rfl

@[simp]
theorem nigNu_apply (x μ δ : ℝ) :
    nigNu x μ δ = Real.arccos (nigXi x μ / nigOmega x μ δ) := by
  rfl

/-- Phase function $\phi(t) = \frac{\xi}{\omega} \cosh(t) - i \frac{\delta}{\omega} \sinh(t)$
(Eq. (2.4)). -/
def nigPhase (x μ δ t : ℝ) : ℂ :=
  ((nigXi x μ / nigOmega x μ δ * Real.cosh t : ℝ) : ℂ) -
    Complex.I * ((δ / nigOmega x μ δ * Real.sinh t : ℝ) : ℂ)

theorem nigPhase_def (x μ δ t : ℝ) :
    nigPhase x μ δ t =
      ((nigXi x μ / nigOmega x μ δ * Real.cosh t : ℝ) : ℂ) -
        Complex.I * ((δ / nigOmega x μ δ * Real.sinh t : ℝ) : ℂ) := by
  rfl

/-- Pole $s_+ = -i (\nu - \tau)$ in the shifted $s$-plane (Eq. (2.11)). -/
def nigPoleSPlus (x α β μ δ : ℝ) : ℂ :=
  -Complex.I * ((nigNu x μ δ - nigTau α β : ℝ) : ℂ)

theorem nigPoleSPlus_def (x α β μ δ : ℝ) :
    nigPoleSPlus x α β μ δ = -Complex.I * ((nigNu x μ δ - nigTau α β : ℝ) : ℂ) := by
  rfl

/-- Pole $s_- = -i (\nu + \tau)$ in the shifted $s$-plane (Eq. (2.11)). -/
def nigPoleSMinus (x α β μ δ : ℝ) : ℂ :=
  -Complex.I * ((nigNu x μ δ + nigTau α β : ℝ) : ℂ)

theorem nigPoleSMinus_def (x α β μ δ : ℝ) :
    nigPoleSMinus x α β μ δ = -Complex.I * ((nigNu x μ δ + nigTau α β : ℝ) : ℂ) := by
  rfl

/-- Transformed pole $\sigma_+ = -i \sin\left(\frac{1}{2}(\nu - \tau)\right)$
(Eqs. (3.7), (3.11)). -/
def nigSigmaPlus (x α β μ δ : ℝ) : ℂ :=
  -Complex.I * ((Real.sin ((nigNu x μ δ - nigTau α β) / 2) : ℝ) : ℂ)

theorem nigSigmaPlus_def (x α β μ δ : ℝ) :
    nigSigmaPlus x α β μ δ =
      -Complex.I * ((Real.sin ((nigNu x μ δ - nigTau α β) / 2) : ℝ) : ℂ) := by
  rfl

/-- Transformed pole $\sigma_- = -i \sin\left(\frac{1}{2}(\nu + \tau)\right)$
(Eqs. (3.7), (3.11)). -/
def nigSigmaMinus (x α β μ δ : ℝ) : ℂ :=
  -Complex.I * ((Real.sin ((nigNu x μ δ + nigTau α β) / 2) : ℝ) : ℂ)

theorem nigSigmaMinus_def (x α β μ δ : ℝ) :
    nigSigmaMinus x α β μ δ =
      -Complex.I * ((Real.sin ((nigNu x μ δ + nigTau α β) / 2) : ℝ) : ℂ) := by
  rfl

/-- Auxiliary quantity $w(\rho) = \sqrt{1 + \mathrm{Re}(\rho^2)}$, equal to
$\cos\left(\frac{1}{2}(\nu \mp \tau)\right)$ at $\rho = \sigma_\pm$ (Eqs. (4.19), (5.1)). -/
def nigW (ρ : ℂ) : ℝ :=
  Real.sqrt (1 + (ρ ^ 2).re)

theorem nigW_def (ρ : ℂ) : nigW ρ = Real.sqrt (1 + (ρ ^ 2).re) := by
  rfl

@[simp]
theorem nigW_apply (ρ : ℂ) : nigW ρ = Real.sqrt (1 + (ρ ^ 2).re) := by
  rfl

/-- Complementary error function argument
$\zeta_+ = \sin\left(\frac{1}{2}(\nu - \tau)\right)\sqrt{z}$ (Eq. (4.16)). -/
def nigZetaPlus (x α β μ δ : ℝ) : ℝ :=
  Real.sin ((nigNu x μ δ - nigTau α β) / 2) * Real.sqrt (nigLargeParam x α μ δ)

theorem nigZetaPlus_def (x α β μ δ : ℝ) :
    nigZetaPlus x α β μ δ =
      Real.sin ((nigNu x μ δ - nigTau α β) / 2) * Real.sqrt (nigLargeParam x α μ δ) := by
  rfl

/-- Complementary error function argument
$\zeta_- = \sin\left(\frac{1}{2}(\nu + \tau)\right)\sqrt{z}$ (Eq. (4.16)). -/
def nigZetaMinus (x α β μ δ : ℝ) : ℝ :=
  Real.sin ((nigNu x μ δ + nigTau α β) / 2) * Real.sqrt (nigLargeParam x α μ δ)

theorem nigZetaMinus_def (x α β μ δ : ℝ) :
    nigZetaMinus x α β μ δ =
      Real.sin ((nigNu x μ δ + nigTau α β) / 2) * Real.sqrt (nigLargeParam x α μ δ) := by
  rfl

/-! ### Section 1–3: Integral representations of $F$ and $G$ -/

/-- The normal inverse Gaussian probability density function via the modified Bessel function $K_1$
(integrand of Eq. (1.1)). -/
def nigPDFBessel (α β μ δ t : ℝ) : ℝ :=
  α * δ * Real.exp (δ * nigGamma α β) / Real.pi *
    (Real.besselK 1 (α * Real.sqrt (δ ^ 2 + (t - μ) ^ 2)) /
      Real.sqrt (δ ^ 2 + (t - μ) ^ 2)) *
    Real.exp (β * (t - μ))

theorem nigPDFBessel_def (α β μ δ t : ℝ) :
    nigPDFBessel α β μ δ t =
      α * δ * Real.exp (δ * nigGamma α β) / Real.pi *
        (Real.besselK 1 (α * Real.sqrt (δ ^ 2 + (t - μ) ^ 2)) /
          Real.sqrt (δ ^ 2 + (t - μ) ^ 2)) *
        Real.exp (β * (t - μ)) := by
  rfl

/-- Bessel-$K_1$ representation of the normal inverse Gaussian cumulative distribution function
$F(x; \alpha, \beta, \mu, \delta)$ (Eq. (1.1)). -/
def nigCDFBessel (x α β μ δ : ℝ) : ℝ :=
  ∫ t in Iic x, nigPDFBessel α β μ δ t

theorem nigCDFBessel_def (x α β μ δ : ℝ) :
    nigCDFBessel x α β μ δ = ∫ t in Iic x, nigPDFBessel α β μ δ t := by
  rfl

/-- Complementary distribution function $1 - F(x; \alpha, \beta, \mu, \delta)$ associated to the
Bessel-$K_1$ cumulative distribution (Eq. (1.2)). -/
def nigComplementaryBessel (x α β μ δ : ℝ) : ℝ :=
  1 - nigCDFBessel x α β μ δ

theorem nigComplementaryBessel_def (x α β μ δ : ℝ) :
    nigComplementaryBessel x α β μ δ = 1 - nigCDFBessel x α β μ δ := by
  rfl

/-- Elementary-function integral representation of the complementary function
$G(x; \alpha, \beta, \mu, \delta)$ for $\xi = x - \mu \ge 0$ (Eq. (1.4)). -/
def nigComplementaryElem (x α β μ δ : ℝ) : ℝ :=
  Real.exp (δ * nigGamma α β) / Real.pi *
    ∫ r in Ioi (0 : ℝ),
      r * Real.exp (-nigXi x μ * (Real.sqrt (r ^ 2 + α ^ 2) - β)) /
        (Real.sqrt (r ^ 2 + α ^ 2) * (Real.sqrt (r ^ 2 + α ^ 2) - β)) *
        Real.sin (δ * r)

theorem nigComplementaryElem_def (x α β μ δ : ℝ) :
    nigComplementaryElem x α β μ δ =
      Real.exp (δ * nigGamma α β) / Real.pi *
        ∫ r in Ioi (0 : ℝ),
          r * Real.exp (-nigXi x μ * (Real.sqrt (r ^ 2 + α ^ 2) - β)) /
            (Real.sqrt (r ^ 2 + α ^ 2) * (Real.sqrt (r ^ 2 + α ^ 2) - β)) *
            Real.sin (δ * r) := by
  rfl

/-- Elementary-function integral representation of $F(x; \alpha, \beta, \mu, \delta)$ for
$\xi = x - \mu < 0$ (Eq. (1.6)). -/
def nigCDFElemNeg (x α β μ δ : ℝ) : ℝ :=
  Real.exp (δ * nigGamma α β) / Real.pi *
    ∫ r in Ioi (0 : ℝ),
      r * Real.exp (nigXi x μ * (Real.sqrt (r ^ 2 + α ^ 2) + β)) /
        (Real.sqrt (r ^ 2 + α ^ 2) * (Real.sqrt (r ^ 2 + α ^ 2) + β)) *
        Real.sin (δ * r)

theorem nigCDFElemNeg_def (x α β μ δ : ℝ) :
    nigCDFElemNeg x α β μ δ =
      Real.exp (δ * nigGamma α β) / Real.pi *
        ∫ r in Ioi (0 : ℝ),
          r * Real.exp (nigXi x μ * (Real.sqrt (r ^ 2 + α ^ 2) + β)) /
            (Real.sqrt (r ^ 2 + α ^ 2) * (Real.sqrt (r ^ 2 + α ^ 2) + β)) *
            Real.sin (δ * r) := by
  rfl

/-- Full-line hyperbolic integral representation of $G(x; \alpha, \beta, \mu, \delta)$ obtained via
$r = \alpha \sinh(t)$ (Eq. (2.1)). -/
def nigIntegralTrans01 (x α β μ δ : ℝ) : ℝ :=
  Real.exp (δ * nigGamma α β + β * nigXi x μ) / (2 * Real.pi) *
    ∫ t : ℝ,
      Real.exp (-nigXi x μ * α * Real.cosh t) *
        (Real.sinh t * Real.sin (α * δ * Real.sinh t) /
          (Real.cosh t - Real.cos (nigTau α β)))

theorem nigIntegralTrans01_def (x α β μ δ : ℝ) :
    nigIntegralTrans01 x α β μ δ =
      Real.exp (δ * nigGamma α β + β * nigXi x μ) / (2 * Real.pi) *
        ∫ t : ℝ,
          Real.exp (-nigXi x μ * α * Real.cosh t) *
            (Real.sinh t * Real.sin (α * δ * Real.sinh t) /
              (Real.cosh t - Real.cos (nigTau α β))) := by
  rfl

/-- Complex phase integral representation of $G(x; \alpha, \beta, \mu, \delta)$ using $\phi(t)$
(Eq. (2.3)). -/
def nigIntegralTrans03 (x α β μ δ : ℝ) : ℂ :=
  ((Real.exp (δ * nigGamma α β + β * nigXi x μ) : ℝ) : ℂ) / (2 * Real.pi * Complex.I) *
    ∫ t : ℝ,
      Complex.exp (-((α * nigOmega x μ δ : ℝ) : ℂ) * nigPhase x μ δ t) *
        (((Real.sinh t / (Real.cosh t - Real.cos (nigTau α β)) : ℝ)) : ℂ)

theorem nigIntegralTrans03_def (x α β μ δ : ℝ) :
    nigIntegralTrans03 x α β μ δ =
      ((Real.exp (δ * nigGamma α β + β * nigXi x μ) : ℝ) : ℂ) / (2 * Real.pi * Complex.I) *
        ∫ t : ℝ,
          Complex.exp (-((α * nigOmega x μ δ : ℝ) : ℂ) * nigPhase x μ δ t) *
            (((Real.sinh t / (Real.cosh t - Real.cos (nigTau α β)) : ℝ)) : ℂ) := by
  rfl

/-- Complex shifted-argument integral representation of $G(x; \alpha, \beta, \mu, \delta)$ using
$\cosh(t - i \nu)$ (Eq. (2.7)). -/
def nigIntegralTrans07 (x α β μ δ : ℝ) : ℂ :=
  ((Real.exp (δ * nigGamma α β + β * nigXi x μ) : ℝ) : ℂ) / (2 * Real.pi * Complex.I) *
    ∫ t : ℝ,
      Complex.exp
        (-((α * nigOmega x μ δ : ℝ) : ℂ) *
          Complex.cosh ((t : ℂ) - Complex.I * (nigNu x μ δ : ℂ))) *
        (((Real.sinh t / (Real.cosh t - Real.cos (nigTau α β)) : ℝ)) : ℂ)

theorem nigIntegralTrans07_def (x α β μ δ : ℝ) :
    nigIntegralTrans07 x α β μ δ =
      ((Real.exp (δ * nigGamma α β + β * nigXi x μ) : ℝ) : ℂ) / (2 * Real.pi * Complex.I) *
        ∫ t : ℝ,
          Complex.exp
            (-((α * nigOmega x μ δ : ℝ) : ℂ) *
              Complex.cosh ((t : ℂ) - Complex.I * (nigNu x μ δ : ℂ))) *
            (((Real.sinh t / (Real.cosh t - Real.cos (nigTau α β)) : ℝ)) : ℂ) := by
  rfl

/-- Shifted-path integral for $G(x; \alpha, \beta, \mu, \delta)$ along $\mathrm{Im}\, t = \nu$ when
$\tau > \nu$ (first line of Eq. (2.9)). -/
def nigShiftedIntegralG (x α β μ δ : ℝ) : ℂ :=
  ((Real.exp (δ * nigGamma α β + β * nigXi x μ) : ℝ) : ℂ) / (2 * Real.pi * Complex.I) *
    ∫ s : ℝ,
      ((Real.exp (-α * nigOmega x μ δ * Real.cosh s) : ℝ) : ℂ) *
        (Complex.sinh ((s : ℂ) + Complex.I * (nigNu x μ δ : ℂ)) /
          (Complex.cosh ((s : ℂ) + Complex.I * (nigNu x μ δ : ℂ)) -
            ((Real.cos (nigTau α β) : ℝ) : ℂ)))

theorem nigShiftedIntegralG_def (x α β μ δ : ℝ) :
    nigShiftedIntegralG x α β μ δ =
      ((Real.exp (δ * nigGamma α β + β * nigXi x μ) : ℝ) : ℂ) / (2 * Real.pi * Complex.I) *
        ∫ s : ℝ,
          ((Real.exp (-α * nigOmega x μ δ * Real.cosh s) : ℝ) : ℂ) *
            (Complex.sinh ((s : ℂ) + Complex.I * (nigNu x μ δ : ℂ)) /
              (Complex.cosh ((s : ℂ) + Complex.I * (nigNu x μ δ : ℂ)) -
                ((Real.cos (nigTau α β) : ℝ) : ℂ))) := by
  rfl

/-- Shifted-path integral for $F(x; \alpha, \beta, \mu, \delta)$ along $\mathrm{Im}\, t = \nu$ when
$\tau < \nu$ (second line of Eq. (2.9) and Eq. (2.10)). -/
def nigShiftedIntegralF (x α β μ δ : ℝ) : ℂ :=
  ((Real.exp (δ * nigGamma α β + β * nigXi x μ) : ℝ) : ℂ) / (2 * Real.pi * Complex.I) *
    ∫ s : ℝ,
      ((Real.exp (-α * nigOmega x μ δ * Real.cosh s) : ℝ) : ℂ) *
        (Complex.sinh ((s : ℂ) + Complex.I * (nigNu x μ δ : ℂ)) /
          (((Real.cos (nigTau α β) : ℝ) : ℂ) -
            Complex.cosh ((s : ℂ) + Complex.I * (nigNu x μ δ : ℂ))))

theorem nigShiftedIntegralF_def (x α β μ δ : ℝ) :
    nigShiftedIntegralF x α β μ δ =
      ((Real.exp (δ * nigGamma α β + β * nigXi x μ) : ℝ) : ℂ) / (2 * Real.pi * Complex.I) *
        ∫ s : ℝ,
          ((Real.exp (-α * nigOmega x μ δ * Real.cosh s) : ℝ) : ℂ) *
            (Complex.sinh ((s : ℂ) + Complex.I * (nigNu x μ δ : ℂ)) /
              (((Real.cos (nigTau α β) : ℝ) : ℂ) -
                Complex.cosh ((s : ℂ) + Complex.I * (nigNu x μ δ : ℂ)))) := by
  rfl

/-- Real steepest-descent integral representation of $F(x; \alpha, \beta, \mu, \delta)$ for
$\nu > \tau$ after eliminating the odd real part (Eq. (3.3)). -/
def nigIntegralPrep03 (x α β μ δ : ℝ) : ℝ :=
  Real.exp (δ * nigGamma α β + β * nigXi x μ) / (2 * Real.pi) *
    ∫ s : ℝ,
      Real.exp (-α * nigOmega x μ δ * Real.cosh s) * Real.sin (nigNu x μ δ) *
        (Real.cos (nigTau α β) * Real.cosh s - Real.cos (nigNu x μ δ)) /
        ((Real.cosh s - Real.cos (nigTau α β) * Real.cos (nigNu x μ δ)) ^ 2 -
          Real.sin (nigTau α β) ^ 2 * Real.sin (nigNu x μ δ) ^ 2)

theorem nigIntegralPrep03_def (x α β μ δ : ℝ) :
    nigIntegralPrep03 x α β μ δ =
      Real.exp (δ * nigGamma α β + β * nigXi x μ) / (2 * Real.pi) *
        ∫ s : ℝ,
          Real.exp (-α * nigOmega x μ δ * Real.cosh s) * Real.sin (nigNu x μ δ) *
            (Real.cos (nigTau α β) * Real.cosh s - Real.cos (nigNu x μ δ)) /
            ((Real.cosh s - Real.cos (nigTau α β) * Real.cos (nigNu x μ δ)) ^ 2 -
              Real.sin (nigTau α β) ^ 2 * Real.sin (nigNu x μ δ) ^ 2) := by
  rfl

/-- Transformed integrand $f(\sigma)$ in the variable $\sigma = \sinh(s / 2)$
(first line of Eq. (3.6)). -/
def nigIntegrandF (x α β μ δ σ : ℝ) : ℝ :=
  Real.sin (nigNu x μ δ) / Real.sqrt (1 + σ ^ 2) *
    ((Real.cos (nigTau α β) * (1 + 2 * σ ^ 2) - Real.cos (nigNu x μ δ)) /
      ((σ ^ 2 + 1 / 2 - 1 / 2 * Real.cos (nigTau α β) * Real.cos (nigNu x μ δ)) ^ 2 -
        1 / 4 * Real.sin (nigTau α β) ^ 2 * Real.sin (nigNu x μ δ) ^ 2))

theorem nigIntegrandF_def (x α β μ δ σ : ℝ) :
    nigIntegrandF x α β μ δ σ =
      Real.sin (nigNu x μ δ) / Real.sqrt (1 + σ ^ 2) *
        ((Real.cos (nigTau α β) * (1 + 2 * σ ^ 2) - Real.cos (nigNu x μ δ)) /
          ((σ ^ 2 + 1 / 2 - 1 / 2 * Real.cos (nigTau α β) * Real.cos (nigNu x μ δ)) ^ 2 -
            1 / 4 * Real.sin (nigTau α β) ^ 2 * Real.sin (nigNu x μ δ) ^ 2)) := by
  rfl

/-- Gaussian-form integral representation of $F(x; \alpha, \beta, \mu, \delta)$ for $\nu > \tau$
after substituting $\sigma = \sinh(s / 2)$ (Eq. (3.5)). -/
def nigIntegralPrep05 (x α β μ δ : ℝ) : ℝ :=
  Real.exp (δ * nigGamma α β + β * nigXi x μ - α * nigOmega x μ δ) / (4 * Real.pi) *
    ∫ σ : ℝ, Real.exp (-2 * α * nigOmega x μ δ * σ ^ 2) * nigIntegrandF x α β μ δ σ

theorem nigIntegralPrep05_def (x α β μ δ : ℝ) :
    nigIntegralPrep05 x α β μ δ =
      Real.exp (δ * nigGamma α β + β * nigXi x μ - α * nigOmega x μ δ) / (4 * Real.pi) *
        ∫ σ : ℝ, Real.exp (-2 * α * nigOmega x μ δ * σ ^ 2) * nigIntegrandF x α β μ δ σ := by
  rfl

/-- The canonical Laplace-type integral $U(\rho, z) =
\int_{-\infty}^\infty e^{-z \sigma^2} \frac{d\sigma}{(\sigma^2 - \rho^2)\sqrt{1 + \sigma^2}}$
for purely imaginary pole parameter $\rho$ (Theorem 3.1, Eq. (3.10)). -/
def nigIntegralU (ρ : ℂ) (z : ℝ) : ℝ :=
  ∫ σ : ℝ, Real.exp (-z * σ ^ 2) / ((σ ^ 2 - (ρ ^ 2).re) * Real.sqrt (1 + σ ^ 2))

theorem nigIntegralU_def (ρ : ℂ) (z : ℝ) :
    nigIntegralU ρ z =
      ∫ σ : ℝ, Real.exp (-z * σ ^ 2) / ((σ ^ 2 - (ρ ^ 2).re) * Real.sqrt (1 + σ ^ 2)) := by
  rfl

/-- The Gaussian pole integral
$V(\rho, z) = \int_{-\infty}^\infty e^{-z \sigma^2} \frac{d\sigma}{\sigma^2 - \rho^2}$
(Eq. (4.5)). -/
def nigIntegralV (ρ : ℂ) (z : ℝ) : ℝ :=
  ∫ σ : ℝ, Real.exp (-z * σ ^ 2) / (σ ^ 2 - (ρ ^ 2).re)

theorem nigIntegralV_def (ρ : ℂ) (z : ℝ) :
    nigIntegralV ρ z = ∫ σ : ℝ, Real.exp (-z * σ ^ 2) / (σ ^ 2 - (ρ ^ 2).re) := by
  rfl

/-- The pole-regularized kernel $g(\sigma, \rho) =
-\frac{1}{\sqrt{1 + \sigma^2}\sqrt{1 + \rho^2}(\sqrt{1 + \sigma^2} + \sqrt{1 + \rho^2})}$
(Eqs. (4.6)–(4.7)). -/
def nigKernelG (σ : ℝ) (ρ : ℂ) : ℝ :=
  -1 / (Real.sqrt (1 + σ ^ 2) * nigW ρ * (Real.sqrt (1 + σ ^ 2) + nigW ρ))

theorem nigKernelG_def (σ : ℝ) (ρ : ℂ) :
    nigKernelG σ ρ =
      -1 / (Real.sqrt (1 + σ ^ 2) * nigW ρ * (Real.sqrt (1 + σ ^ 2) + nigW ρ)) := by
  rfl

/-- Value of the regularized kernel at the saddle point $\sigma = 0$:
$g(0, \rho) = -\frac{1}{\sqrt{1 + \rho^2}(1 + \sqrt{1 + \rho^2})}$
(Eq. (4.9)). -/
def nigKernelGZero (ρ : ℂ) : ℝ :=
  -1 / (nigW ρ * (1 + nigW ρ))

theorem nigKernelGZero_def (ρ : ℂ) :
    nigKernelGZero ρ = -1 / (nigW ρ * (1 + nigW ρ)) := by
  rfl

/-- Unregularized $U(\sigma_+, z)$ form of $F^+(x; \alpha, \beta, \mu, \delta)$ on the domain
$\nu > \tau$ ($x < x_0$) of Theorem 3.1 (Eq. (3.10)). -/
def nigFPlusIntegral (x α β μ δ : ℝ) : ℝ :=
  Real.exp (nigLargeParam x α μ δ * ((nigSigmaPlus x α β μ δ) ^ 2).re) / (4 * Real.pi) *
    Real.sin (nigNu x μ δ - nigTau α β) *
    nigIntegralU (nigSigmaPlus x α β μ δ) (nigLargeParam x α μ δ)

theorem nigFPlusIntegral_def (x α β μ δ : ℝ) :
    nigFPlusIntegral x α β μ δ =
      Real.exp (nigLargeParam x α μ δ * ((nigSigmaPlus x α β μ δ) ^ 2).re) / (4 * Real.pi) *
        Real.sin (nigNu x μ δ - nigTau α β) *
        nigIntegralU (nigSigmaPlus x α β μ δ) (nigLargeParam x α μ δ) := by
  rfl

/-- First component $F^+(x; \alpha, \beta, \mu, \delta)$ of the normal inverse Gaussian cumulative
distribution in its globally smooth pole-regularized form (agreeing with `nigFPlusIntegral` for
$\nu > \tau$ and extending smoothly across the transition point $x = x_0$, Theorem 3.1, Eq. (4.8),
Eq. (4.13), and Observations 2–3). -/
def nigFPlus (x α β μ δ : ℝ) : ℝ :=
  1 / 2 * TauCeti.Real.erfc (nigZetaPlus x α β μ δ) +
    Real.exp (nigLargeParam x α μ δ * ((nigSigmaPlus x α β μ δ) ^ 2).re) / (4 * Real.pi) *
      Real.sin (nigNu x μ δ - nigTau α β) *
      ∫ σ : ℝ, Real.exp (-nigLargeParam x α μ δ * σ ^ 2) *
        nigKernelG σ (nigSigmaPlus x α β μ δ)

theorem nigFPlus_def (x α β μ δ : ℝ) :
    nigFPlus x α β μ δ =
      1 / 2 * TauCeti.Real.erfc (nigZetaPlus x α β μ δ) +
        Real.exp (nigLargeParam x α μ δ * ((nigSigmaPlus x α β μ δ) ^ 2).re) / (4 * Real.pi) *
          Real.sin (nigNu x μ δ - nigTau α β) *
          ∫ σ : ℝ, Real.exp (-nigLargeParam x α μ δ * σ ^ 2) *
            nigKernelG σ (nigSigmaPlus x α β μ δ) := by
  rfl

/-- Second component $F^-(x; \alpha, \beta, \mu, \delta) = \frac{e^{z \sigma_+^2}}{4\pi}
\sin(\nu + \tau) U(\sigma_-, z)$ of the normal inverse Gaussian cumulative distribution
(Theorem 3.1, Eq. (3.10)). -/
def nigFMinus (x α β μ δ : ℝ) : ℝ :=
  Real.exp (nigLargeParam x α μ δ * ((nigSigmaPlus x α β μ δ) ^ 2).re) / (4 * Real.pi) *
    Real.sin (nigNu x μ δ + nigTau α β) *
    nigIntegralU (nigSigmaMinus x α β μ δ) (nigLargeParam x α μ δ)

theorem nigFMinus_def (x α β μ δ : ℝ) :
    nigFMinus x α β μ δ =
      Real.exp (nigLargeParam x α μ δ * ((nigSigmaPlus x α β μ δ) ^ 2).re) / (4 * Real.pi) *
        Real.sin (nigNu x μ δ + nigTau α β) *
        nigIntegralU (nigSigmaMinus x α β μ δ) (nigLargeParam x α μ δ) := by
  rfl

/-- Normal inverse Gaussian cumulative distribution $F(x; \alpha, \beta, \mu, \delta) =
F^+(x; \alpha, \beta, \mu, \delta) + F^-(x; \alpha, \beta, \mu, \delta)$
(Theorem 3.1, Eq. (3.10)). -/
def nigF (x α β μ δ : ℝ) : ℝ :=
  nigFPlus x α β μ δ + nigFMinus x α β μ δ

theorem nigF_def (x α β μ δ : ℝ) :
    nigF x α β μ δ = nigFPlus x α β μ δ + nigFMinus x α β μ δ := by
  rfl

/-- Complementary normal inverse Gaussian distribution $G(x; \alpha, \beta, \mu, \delta) =
1 - F(x; \alpha, \beta, \mu, \delta)$ (Eq. (1.2) and Corollary 4.2). -/
def nigG (x α β μ δ : ℝ) : ℝ :=
  1 - nigF x α β μ δ

theorem nigG_def (x α β μ δ : ℝ) :
    nigG x α β μ δ = 1 - nigF x α β μ δ := by
  rfl

/-- First complementary component $G^+(x; \alpha, \beta, \mu, \delta) =
1 - F^+(x; \alpha, \beta, \mu, \delta)$ (Corollary 4.2, Eqs. (4.17)–(4.18)). -/
def nigGPlus (x α β μ δ : ℝ) : ℝ :=
  1 - nigFPlus x α β μ δ

theorem nigGPlus_def (x α β μ δ : ℝ) :
    nigGPlus x α β μ δ = 1 - nigFPlus x α β μ δ := by
  rfl

/-! ### Section 4–5: Series coefficients and asymptotic partial sums -/

/-- Rising factorial (Pochhammer symbol) $(a)_k = a(a+1)\cdots(a+k-1)$ evaluated via
`ascPochhammer ℝ k` (Section 4, line 357). -/
def pochhammer (a : ℝ) (k : ℕ) : ℝ :=
  (ascPochhammer ℝ k).eval a

theorem pochhammer_def (a : ℝ) (k : ℕ) :
    pochhammer a k = (ascPochhammer ℝ k).eval a := by
  rfl

@[simp]
theorem pochhammer_apply (a : ℝ) (k : ℕ) :
    pochhammer a k = (ascPochhammer ℝ k).eval a := by
  rfl

/-- Maclaurin coefficient $u_k(\rho)$ in the expansion
$\frac{1}{(\sigma^2 - \rho^2)\sqrt{1 + \sigma^2}} = \sum_{k=0}^\infty u_k(\rho) \sigma^{2k}$
(Eq. (4.1)). -/
def nigCoeffU (k : ℕ) (ρ : ℂ) : ℝ :=
  -∑ m ∈ Finset.range (k + 1),
    (-1 : ℝ) ^ m * pochhammer (1 / 2) m / ((Nat.factorial m : ℝ) * ((ρ ^ 2).re) ^ (k - m + 1))

theorem nigCoeffU_def (k : ℕ) (ρ : ℂ) :
    nigCoeffU k ρ =
      -∑ m ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ m * pochhammer (1 / 2) m /
          ((Nat.factorial m : ℝ) * ((ρ ^ 2).re) ^ (k - m + 1)) := by
  rfl

/-- Non-uniform $N$-term Laplace asymptotic partial sum for $U(\rho, z)$
(Eq. (4.2)). -/
def nigAsympSumU (N : ℕ) (ρ : ℂ) (z : ℝ) : ℝ :=
  Real.sqrt (Real.pi / z) *
    ∑ k ∈ Finset.range N, nigCoeffU k ρ * pochhammer (1 / 2) k / z ^ k

theorem nigAsympSumU_def (N : ℕ) (ρ : ℂ) (z : ℝ) :
    nigAsympSumU N ρ z =
      Real.sqrt (Real.pi / z) *
        ∑ k ∈ Finset.range N, nigCoeffU k ρ * pochhammer (1 / 2) k / z ^ k := by
  rfl

/-- Faddeeva function $w(z) = e^{-z^2} \mathrm{erfc}(-i z) = e^{-z^2}(1 - \mathrm{erf}(-i z))$
(Eq. (4.4)). -/
def faddeevaW (z : ℂ) : ℂ :=
  Complex.exp (-z ^ 2) * (1 - Complex.erf (-Complex.I * z))

theorem faddeevaW_def (z : ℂ) :
    faddeevaW z = Complex.exp (-z ^ 2) * (1 - Complex.erf (-Complex.I * z)) := by
  rfl

/-- Auxiliary coefficient sequence $b_k(\rho)$ from Section 5 Appendix (Eq. (5.3)): $b_0 = w +
w^2$, $b_1 = w + \frac{1}{2}w^2$, and
$b_k = w^2 (-1)^k \frac{(-1/2)_k}{k!}$ for $k \ge 2$, where $w = \sqrt{1 + \rho^2}$. -/
def nigCoeffB (k : ℕ) (w : ℝ) : ℝ :=
  match k with
  | 0 => w + w ^ 2
  | 1 => w + 1 / 2 * w ^ 2
  | m + 2 => w ^ 2 * (-1 : ℝ) ^ (m + 2) * pochhammer (-1 / 2) (m + 2) /
      (Nat.factorial (m + 2) : ℝ)

theorem nigCoeffB_def (k : ℕ) (w : ℝ) :
    nigCoeffB k w =
      match k with
      | 0 => w + w ^ 2
      | 1 => w + 1 / 2 * w ^ 2
      | m + 2 => w ^ 2 * (-1 : ℝ) ^ (m + 2) * pochhammer (-1 / 2) (m + 2) /
          (Nat.factorial (m + 2) : ℝ) := by
  rfl

@[simp]
theorem nigCoeffB_zero (w : ℝ) : nigCoeffB 0 w = w + w ^ 2 := by
  rfl

@[simp]
theorem nigCoeffB_one (w : ℝ) : nigCoeffB 1 w = w + 1 / 2 * w ^ 2 := by
  rfl

@[simp]
theorem nigCoeffB_add_two (m : ℕ) (w : ℝ) :
    nigCoeffB (m + 2) w =
      w ^ 2 * (-1 : ℝ) ^ (m + 2) * pochhammer (-1 / 2) (m + 2) /
        (Nat.factorial (m + 2) : ℝ) := by
  rfl

/-- Recursive Maclaurin coefficient sequence $c_k(\rho)$ of $g(\sigma, \rho) / g(0, \rho)$
defined by $c_0 = 1$ and $c_k = -\frac{1}{b_0} \sum_{j=1}^k b_j c_{k-j}$ for $k \ge 1$
(Eqs. (4.9), (5.3), (5.5)). -/
def nigCoeffC : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k + 1, w =>
      -(1 / nigCoeffB 0 w) *
        ∑ m : Fin (k + 1), nigCoeffB (k + 1 - (m : ℕ)) w * nigCoeffC (m : ℕ) w

@[simp]
theorem nigCoeffC_zero (w : ℝ) : nigCoeffC 0 w = 1 := by
  rw [nigCoeffC]

theorem nigCoeffC_succ (k : ℕ) (w : ℝ) :
    nigCoeffC (k + 1) w =
      -(1 / nigCoeffB 0 w) *
        ∑ m : Fin (k + 1), nigCoeffB (k + 1 - (m : ℕ)) w * nigCoeffC (m : ℕ) w := by
  rw [nigCoeffC]

/-- Cauchy-product coefficient $a_k(\rho) = \sum_{j=0}^k b_j(\rho) c_{k-j}(\rho)$ from Section 5
Appendix (Eq. (5.4)). -/
def nigCoeffA (k : ℕ) (w : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), nigCoeffB j w * nigCoeffC (k - j) w

theorem nigCoeffA_def (k : ℕ) (w : ℝ) :
    nigCoeffA k w = ∑ j ∈ Finset.range (k + 1), nigCoeffB j w * nigCoeffC (k - j) w := by
  rfl

/-- Uniform asymptotic expansion coefficient $d_k(\rho) = c_k(\rho) \left(\frac{1}{2}\right)_k$
(Eqs. (4.11), (4.19)). -/
def nigCoeffD (k : ℕ) (w : ℝ) : ℝ :=
  nigCoeffC k w * pochhammer (1 / 2) k

theorem nigCoeffD_def (k : ℕ) (w : ℝ) :
    nigCoeffD k w = nigCoeffC k w * pochhammer (1 / 2) k := by
  rfl

@[simp]
theorem nigCoeffD_apply (k : ℕ) (w : ℝ) :
    nigCoeffD k w = nigCoeffC k w * pochhammer (1 / 2) k := by
  rfl

/-- Uniform $N$-term asymptotic approximation of $U(\rho, z)$ for $\mathrm{Im}\,\rho < 0$
(Eq. (4.10)). -/
def nigUniformAsympU (N : ℕ) (ρ : ℂ) (z : ℝ) : ℝ :=
  Real.pi / ((Complex.I * ρ).re * nigW ρ) * Real.exp (-z * (ρ ^ 2).re) *
      TauCeti.Real.erfc ((Complex.I * ρ).re * Real.sqrt z) +
    nigKernelGZero ρ * Real.sqrt (Real.pi / z) *
      ∑ k ∈ Finset.range N, nigCoeffD k (nigW ρ) / z ^ k

theorem nigUniformAsympU_def (N : ℕ) (ρ : ℂ) (z : ℝ) :
    nigUniformAsympU N ρ z =
      Real.pi / ((Complex.I * ρ).re * nigW ρ) * Real.exp (-z * (ρ ^ 2).re) *
          TauCeti.Real.erfc ((Complex.I * ρ).re * Real.sqrt z) +
        nigKernelGZero ρ * Real.sqrt (Real.pi / z) *
          ∑ k ∈ Finset.range N, nigCoeffD k (nigW ρ) / z ^ k := by
  rfl

/-- Uniform $N$-term asymptotic approximation of $F^+(x; \alpha, \beta, \mu, \delta)$ in the primary
form of Theorem 4.1 (Eq. (4.14)). -/
def nigUniformAsympFPlus (N : ℕ) (x α β μ δ : ℝ) : ℝ :=
  let z := nigLargeParam x α μ δ
  let σp := nigSigmaPlus x α β μ δ
  Real.exp (z * (σp ^ 2).re) / (4 * Real.pi) *
    (2 * Real.pi * Real.exp (-z * (σp ^ 2).re) *
        TauCeti.Real.erfc ((Complex.I * σp).re * Real.sqrt z) -
      2 * Real.tan ((nigNu x μ δ - nigTau α β) / 4) * Real.sqrt (Real.pi / z) *
        ∑ k ∈ Finset.range N, nigCoeffD k (nigW σp) / z ^ k)

theorem nigUniformAsympFPlus_def (N : ℕ) (x α β μ δ : ℝ) :
    nigUniformAsympFPlus N x α β μ δ =
      let z := nigLargeParam x α μ δ
      let σp := nigSigmaPlus x α β μ δ
      Real.exp (z * (σp ^ 2).re) / (4 * Real.pi) *
        (2 * Real.pi * Real.exp (-z * (σp ^ 2).re) *
            TauCeti.Real.erfc ((Complex.I * σp).re * Real.sqrt z) -
          2 * Real.tan ((nigNu x μ δ - nigTau α β) / 4) * Real.sqrt (Real.pi / z) *
            ∑ k ∈ Finset.range N, nigCoeffD k (nigW σp) / z ^ k) := by
  rfl

/-- Uniform $N$-term asymptotic approximation of $F^-(x; \alpha, \beta, \mu, \delta)$ in the primary
form of Theorem 4.1 (Eq. (4.14)). -/
def nigUniformAsympFMinus (N : ℕ) (x α β μ δ : ℝ) : ℝ :=
  let z := nigLargeParam x α μ δ
  let σp := nigSigmaPlus x α β μ δ
  let σm := nigSigmaMinus x α β μ δ
  Real.exp (z * (σp ^ 2).re) / (4 * Real.pi) *
    (2 * Real.pi * Real.exp (-z * (σm ^ 2).re) *
        TauCeti.Real.erfc ((Complex.I * σm).re * Real.sqrt z) -
      2 * Real.tan ((nigNu x μ δ + nigTau α β) / 4) * Real.sqrt (Real.pi / z) *
        ∑ k ∈ Finset.range N, nigCoeffD k (nigW σm) / z ^ k)

theorem nigUniformAsympFMinus_def (N : ℕ) (x α β μ δ : ℝ) :
    nigUniformAsympFMinus N x α β μ δ =
      let z := nigLargeParam x α μ δ
      let σp := nigSigmaPlus x α β μ δ
      let σm := nigSigmaMinus x α β μ δ
      Real.exp (z * (σp ^ 2).re) / (4 * Real.pi) *
        (2 * Real.pi * Real.exp (-z * (σm ^ 2).re) *
            TauCeti.Real.erfc ((Complex.I * σm).re * Real.sqrt z) -
          2 * Real.tan ((nigNu x μ δ + nigTau α β) / 4) * Real.sqrt (Real.pi / z) *
            ∑ k ∈ Finset.range N, nigCoeffD k (nigW σm) / z ^ k) := by
  rfl

/-- Simplified $N$-term uniform asymptotic approximation of $F^+(x; \alpha, \beta, \mu, \delta)$
(first line of Eq. (4.15)). -/
def nigUniformAsympFPlusSimplified (N : ℕ) (x α β μ δ : ℝ) : ℝ :=
  let z := nigLargeParam x α μ δ
  let σp := nigSigmaPlus x α β μ δ
  1 / 2 * TauCeti.Real.erfc (nigZetaPlus x α β μ δ) -
    Real.exp (-(nigZetaPlus x α β μ δ) ^ 2) *
      (Real.tan ((nigNu x μ δ - nigTau α β) / 4) / (2 * Real.sqrt (Real.pi * z))) *
      ∑ k ∈ Finset.range N, nigCoeffD k (nigW σp) / z ^ k

theorem nigUniformAsympFPlusSimplified_def (N : ℕ) (x α β μ δ : ℝ) :
    nigUniformAsympFPlusSimplified N x α β μ δ =
      let z := nigLargeParam x α μ δ
      let σp := nigSigmaPlus x α β μ δ
      1 / 2 * TauCeti.Real.erfc (nigZetaPlus x α β μ δ) -
        Real.exp (-(nigZetaPlus x α β μ δ) ^ 2) *
          (Real.tan ((nigNu x μ δ - nigTau α β) / 4) / (2 * Real.sqrt (Real.pi * z))) *
          ∑ k ∈ Finset.range N, nigCoeffD k (nigW σp) / z ^ k := by
  rfl

/-- Simplified $N$-term uniform asymptotic approximation of $F^-(x; \alpha, \beta, \mu, \delta)$
using $z(\sigma_+^2 - \sigma_-^2) = 2\gamma\delta$ and $-\zeta_+^2 = z\sigma_+^2$
(second line of Eq. (4.15)). -/
def nigUniformAsympFMinusSimplified (N : ℕ) (x α β μ δ : ℝ) : ℝ :=
  let z := nigLargeParam x α μ δ
  let σm := nigSigmaMinus x α β μ δ
  1 / 2 * Real.exp (2 * nigGamma α β * δ) * TauCeti.Real.erfc (nigZetaMinus x α β μ δ) -
    Real.exp (-(nigZetaPlus x α β μ δ) ^ 2) *
      (Real.tan ((nigNu x μ δ + nigTau α β) / 4) / (2 * Real.sqrt (Real.pi * z))) *
      ∑ k ∈ Finset.range N, nigCoeffD k (nigW σm) / z ^ k

theorem nigUniformAsympFMinusSimplified_def (N : ℕ) (x α β μ δ : ℝ) :
    nigUniformAsympFMinusSimplified N x α β μ δ =
      let z := nigLargeParam x α μ δ
      let σm := nigSigmaMinus x α β μ δ
      1 / 2 * Real.exp (2 * nigGamma α β * δ) * TauCeti.Real.erfc (nigZetaMinus x α β μ δ) -
        Real.exp (-(nigZetaPlus x α β μ δ) ^ 2) *
          (Real.tan ((nigNu x μ δ + nigTau α β) / 4) / (2 * Real.sqrt (Real.pi * z))) *
          ∑ k ∈ Finset.range N, nigCoeffD k (nigW σm) / z ^ k := by
  rfl

/-- Uniform $N$-term asymptotic approximation of $G^+(x; \alpha, \beta, \mu, \delta)$
(Corollary 4.2, Eq. (4.18)). -/
def nigUniformAsympGPlus (N : ℕ) (x α β μ δ : ℝ) : ℝ :=
  let z := nigLargeParam x α μ δ
  let σp := nigSigmaPlus x α β μ δ
  1 / 2 * TauCeti.Real.erfc (-nigZetaPlus x α β μ δ) +
    Real.exp (z * (σp ^ 2).re) *
      (Real.tan ((nigNu x μ δ - nigTau α β) / 4) / (2 * Real.sqrt (Real.pi * z))) *
      ∑ k ∈ Finset.range N, nigCoeffD k (nigW σp) / z ^ k

theorem nigUniformAsympGPlus_def (N : ℕ) (x α β μ δ : ℝ) :
    nigUniformAsympGPlus N x α β μ δ =
      let z := nigLargeParam x α μ δ
      let σp := nigSigmaPlus x α β μ δ
      1 / 2 * TauCeti.Real.erfc (-nigZetaPlus x α β μ δ) +
        Real.exp (z * (σp ^ 2).re) *
          (Real.tan ((nigNu x μ δ - nigTau α β) / 4) / (2 * Real.sqrt (Real.pi * z))) *
          ∑ k ∈ Finset.range N, nigCoeffD k (nigW σp) / z ^ k := by
  rfl

end Papers.arxiv_2509_05664

end
