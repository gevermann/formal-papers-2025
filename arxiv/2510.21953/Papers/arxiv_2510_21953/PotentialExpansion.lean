module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrián P. Bustamante, Alessandra Celletti,
   Christoph Lhotka, "The dynamics of the spin-spin problem in Celestial Mechanics",
   arXiv:2510.21953, https://arxiv.org/abs/2510.21953, DOI:
   https://doi.org/10.1016/j.cnsns.2024.108548. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21953.EllipsoidPair

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Order-$e^2$ Keplerian Potential Expansion (Appendix B)

Formalization of Appendix B (`\label{sub:potential}`, lines 952–990) and the exact potentials
`\eqref{V024}` (lines 310–320) of Adrián P. Bustamante, Alessandra Celletti, and Christoph Lhotka,
*The dynamics of the spin-spin problem in Celestial Mechanics*
(`CNSNS_2024.tex`, `arXiv:2510.21953`).

## Main declarations

- **Exact spin-spin potentials and order-$e^2$ Keplerian expansion**:
  - `Papers.arxiv_2510_21953.v2Potential`, `Papers.arxiv_2510_21953.v4Potential`,
    `Papers.arxiv_2510_21953.potentialChi`: exact quadrupolar and octupolar-hexadecapolar
    potentials $V_2$, $V_4$, and $V^{(\chi)} = V_2 + \chi V_4$ from `\eqref{V024}`.
  - `Papers.arxiv_2510_21953.rApprox`, `Papers.arxiv_2510_21953.fApprox`: order-$e^2$ Keplerian
    radius $r(t; a, e)$ and true anomaly $f(t; e)$.
  - `Papers.arxiv_2510_21953.v2OrderTwo`, `Papers.arxiv_2510_21953.v4OrderTwo`,
    `Papers.arxiv_2510_21953.potentialChiOrderTwo`: explicit Appendix B expansions up to $O(e^2)$.
  - `Papers.arxiv_2510_21953.v2OrderTwo_eq_taylor`,
    `Papers.arxiv_2510_21953.v4OrderTwo_eq_taylor`,
    `Papers.arxiv_2510_21953.potentialChiOrderTwo_eq_taylor`: exact verification that
    `v2OrderTwo`, `v4OrderTwo`, and `potentialChiOrderTwo` equal the second-order Taylor
    polynomials in `e` at `e = 0` of `v2Potential`, `v4Potential`, and `potentialChi` evaluated at
    `(rApprox, fApprox)`.

## Source correspondence

Corresponds to `CNSNS_2024.tex` (`arXiv:2510.21953`):
- Section 3.1 (`\eqref{V024}`, lines 310–320) and Appendix B (`\label{sub:potential}`,
  lines 952–990).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2510_21953


/-! ### 1. Exact Potentials, Keplerian Order-$e^2$ Orbit, and Appendix B Expansions -/

/-- Exact quadrupolar spin-orbit potential $V_2(\theta_1, \theta_2, r, f)$ from `\eqref{V024}`. -/
def v2Potential (P : BinaryEllipsoids) (G θ₁ θ₂ r f : ℝ) : ℝ :=
  -(G * P.M₂ / (4 * r ^ 3)) * (P.q₁ + 3 * P.d₁ * Real.cos (2 * θ₁ - 2 * f)) -
    G * P.M₁ / (4 * r ^ 3) * (P.q₂ + 3 * P.d₂ * Real.cos (2 * θ₂ - 2 * f))

/-- Definitional expansion of `v2Potential`. -/
theorem v2Potential_def (P : BinaryEllipsoids) (G θ₁ θ₂ r f : ℝ) :
    v2Potential P G θ₁ θ₂ r f =
      -(G * P.M₂ / (4 * r ^ 3)) * (P.q₁ + 3 * P.d₁ * Real.cos (2 * θ₁ - 2 * f)) -
        G * P.M₁ / (4 * r ^ 3) * (P.q₂ + 3 * P.d₂ * Real.cos (2 * θ₂ - 2 * f)) := rfl

/-- Exact fourth-order spin-spin coupling potential $V_4(\theta_1, \theta_2, r, f)$ from
`\eqref{V024}`. -/
def v4Potential (P : BinaryEllipsoids) (G θ₁ θ₂ r f : ℝ) : ℝ :=
  -(3 * G / (64 * r ^ 5)) *
    (12 * P.q₁ * P.q₂ +
      15 / 7 * (P.M₂ / P.M₁ * P.d₁ ^ 2 + 2 * P.M₂ / P.M₁ * P.q₁ ^ 2 +
        P.M₁ / P.M₂ * P.d₂ ^ 2 + 2 * P.M₁ / P.M₂ * P.q₂ ^ 2) +
      P.d₁ * P.M₂ * ((20 * P.q₂ / P.M₂ + 100 / 7 * P.q₁ / P.M₁) * Real.cos (2 * θ₁ - 2 * f) +
        25 * P.d₁ / P.M₁ * Real.cos (4 * θ₁ - 4 * f)) +
      P.d₂ * P.M₁ * ((20 * P.q₁ / P.M₁ + 100 / 7 * P.q₂ / P.M₂) * Real.cos (2 * θ₂ - 2 * f) +
        25 * P.d₂ / P.M₂ * Real.cos (4 * θ₂ - 4 * f)) +
      6 * P.d₁ * P.d₂ * Real.cos (2 * θ₁ - 2 * θ₂) +
      70 * P.d₁ * P.d₂ * Real.cos (2 * θ₁ + 2 * θ₂ - 4 * f))

/-- Definitional expansion of `v4Potential`. -/
theorem v4Potential_def (P : BinaryEllipsoids) (G θ₁ θ₂ r f : ℝ) :
    v4Potential P G θ₁ θ₂ r f = -(3 * G / (64 * r ^ 5)) *
      (12 * P.q₁ * P.q₂ + 15 / 7 * (P.M₂ / P.M₁ * P.d₁ ^ 2 + 2 * P.M₂ / P.M₁ * P.q₁ ^ 2 +
        P.M₁ / P.M₂ * P.d₂ ^ 2 + 2 * P.M₁ / P.M₂ * P.q₂ ^ 2) +
        P.d₁ * P.M₂ * ((20 * P.q₂ / P.M₂ + 100 / 7 * P.q₁ / P.M₁) * Real.cos (2 * θ₁ - 2 * f) +
          25 * P.d₁ / P.M₁ * Real.cos (4 * θ₁ - 4 * f)) +
        P.d₂ * P.M₁ * ((20 * P.q₁ / P.M₁ + 100 / 7 * P.q₂ / P.M₂) * Real.cos (2 * θ₂ - 2 * f) +
          25 * P.d₂ / P.M₂ * Real.cos (4 * θ₂ - 4 * f)) +
        6 * P.d₁ * P.d₂ * Real.cos (2 * θ₁ - 2 * θ₂) +
        70 * P.d₁ * P.d₂ * Real.cos (2 * θ₁ + 2 * θ₂ - 4 * f)) := rfl

/-- Parameterized spin-orbit ($\chi = 0$) and spin-spin ($\chi = 1$) potential
$V^{(\chi)} = V_2 + \chi V_4$. -/
def potentialChi (P : BinaryEllipsoids) (G χ θ₁ θ₂ r f : ℝ) : ℝ :=
  v2Potential P G θ₁ θ₂ r f + χ * v4Potential P G θ₁ θ₂ r f

/-- Definitional expansion of `potentialChi`. -/
theorem potentialChi_def (P : BinaryEllipsoids) (G χ θ₁ θ₂ r f : ℝ) :
    potentialChi P G χ θ₁ θ₂ r f =
      v2Potential P G θ₁ θ₂ r f + χ * v4Potential P G θ₁ θ₂ r f := rfl

/-- Order-$e^2$ Keplerian orbital radius
$r(t; a, e) = a (1 - e \cos t + \frac{e^2}{2}(1 - \cos 2t))$ in normalized mean-motion units. -/
def rApprox (a e t : ℝ) : ℝ :=
  a * (1 - e * Real.cos t + e ^ 2 / 2 * (1 - Real.cos (2 * t)))

/-- Definitional expansion of `rApprox`. -/
theorem rApprox_def (a e t : ℝ) :
    rApprox a e t = a * (1 - e * Real.cos t + e ^ 2 / 2 * (1 - Real.cos (2 * t))) := rfl

/-- Order-$e^2$ Keplerian true anomaly $f(t; e) = t + 2 e \sin t + \frac{5}{4} e^2 \sin(2t)$
in normalized mean-motion units ($n = 1$). -/
def fApprox (e t : ℝ) : ℝ := t + 2 * e * Real.sin t + 5 / 4 * e ^ 2 * Real.sin (2 * t)

/-- Definitional expansion of `fApprox`. -/
theorem fApprox_def (e t : ℝ) :
    fApprox e t = t + 2 * e * Real.sin t + 5 / 4 * e ^ 2 * Real.sin (2 * t) := rfl

/-- Appendix B $O(e^2)$ expansion of $V_2$ (all 18 terms of `CNSNS_2024.tex` lines 957–961). -/
def v2OrderTwo (P : BinaryEllipsoids) (G a e θ₁ θ₂ t : ℝ) : ℝ :=
  (-(G * P.M₂ * P.q₁ / (4 * a ^ 3)) - 3 * e ^ 2 * G * P.M₂ * P.q₁ / (8 * a ^ 3) -
    G * P.M₁ * P.q₂ / (4 * a ^ 3) - 3 * e ^ 2 * G * P.M₁ * P.q₂ / (8 * a ^ 3) -
    3 * e * G * P.M₂ * P.q₁ * Real.cos t / (4 * a ^ 3) -
    3 * e * G * P.M₁ * P.q₂ * Real.cos t / (4 * a ^ 3) -
    9 * e ^ 2 * G * P.M₂ * P.q₁ * Real.cos (2 * t) / (8 * a ^ 3) -
    9 * e ^ 2 * G * P.M₁ * P.q₂ * Real.cos (2 * t) / (8 * a ^ 3) : ℝ) +
  (3 * P.d₁ * e * G * P.M₂ * Real.cos (t - 2 * θ₁) / (8 * a ^ 3) -
    3 * P.d₁ * G * P.M₂ * Real.cos (2 * t - 2 * θ₁) / (4 * a ^ 3) +
    15 * P.d₁ * e ^ 2 * G * P.M₂ * Real.cos (2 * t - 2 * θ₁) / (8 * a ^ 3) -
    21 * P.d₁ * e * G * P.M₂ * Real.cos (3 * t - 2 * θ₁) / (8 * a ^ 3) -
    51 * P.d₁ * e ^ 2 * G * P.M₂ * Real.cos (4 * t - 2 * θ₁) / (8 * a ^ 3) : ℝ) +
  (3 * P.d₂ * e * G * P.M₁ * Real.cos (t - 2 * θ₂) / (8 * a ^ 3) -
    3 * P.d₂ * G * P.M₁ * Real.cos (2 * t - 2 * θ₂) / (4 * a ^ 3) +
    15 * P.d₂ * e ^ 2 * G * P.M₁ * Real.cos (2 * t - 2 * θ₂) / (8 * a ^ 3) -
    21 * P.d₂ * e * G * P.M₁ * Real.cos (3 * t - 2 * θ₂) / (8 * a ^ 3) -
    51 * P.d₂ * e ^ 2 * G * P.M₁ * Real.cos (4 * t - 2 * θ₂) / (8 * a ^ 3) : ℝ)

/-- Definitional expansion of `v2OrderTwo`. -/
theorem v2OrderTwo_def (P : BinaryEllipsoids) (G a e θ₁ θ₂ t : ℝ) :
    v2OrderTwo P G a e θ₁ θ₂ t =
      (-(G * P.M₂ * P.q₁ / (4 * a ^ 3)) - 3 * e ^ 2 * G * P.M₂ * P.q₁ / (8 * a ^ 3) -
        G * P.M₁ * P.q₂ / (4 * a ^ 3) - 3 * e ^ 2 * G * P.M₁ * P.q₂ / (8 * a ^ 3) -
        3 * e * G * P.M₂ * P.q₁ * Real.cos t / (4 * a ^ 3) -
        3 * e * G * P.M₁ * P.q₂ * Real.cos t / (4 * a ^ 3) -
        9 * e ^ 2 * G * P.M₂ * P.q₁ * Real.cos (2 * t) / (8 * a ^ 3) -
        9 * e ^ 2 * G * P.M₁ * P.q₂ * Real.cos (2 * t) / (8 * a ^ 3) : ℝ) +
      (3 * P.d₁ * e * G * P.M₂ * Real.cos (t - 2 * θ₁) / (8 * a ^ 3) -
        3 * P.d₁ * G * P.M₂ * Real.cos (2 * t - 2 * θ₁) / (4 * a ^ 3) +
        15 * P.d₁ * e ^ 2 * G * P.M₂ * Real.cos (2 * t - 2 * θ₁) / (8 * a ^ 3) -
        21 * P.d₁ * e * G * P.M₂ * Real.cos (3 * t - 2 * θ₁) / (8 * a ^ 3) -
        51 * P.d₁ * e ^ 2 * G * P.M₂ * Real.cos (4 * t - 2 * θ₁) / (8 * a ^ 3) : ℝ) +
      (3 * P.d₂ * e * G * P.M₁ * Real.cos (t - 2 * θ₂) / (8 * a ^ 3) -
        3 * P.d₂ * G * P.M₁ * Real.cos (2 * t - 2 * θ₂) / (4 * a ^ 3) +
        15 * P.d₂ * e ^ 2 * G * P.M₁ * Real.cos (2 * t - 2 * θ₂) / (8 * a ^ 3) -
        21 * P.d₂ * e * G * P.M₁ * Real.cos (3 * t - 2 * θ₂) / (8 * a ^ 3) -
        51 * P.d₂ * e ^ 2 * G * P.M₁ * Real.cos (4 * t - 2 * θ₂) / (8 * a ^ 3) : ℝ) := rfl

/-- Constant-in-time radial part of $V_4$ in Appendix B (lines 966–969, 10 terms). -/
def v4OrderTwoRadialConst (P : BinaryEllipsoids) (G a e : ℝ) : ℝ :=
  -(45 * P.d₂ ^ 2 * G * P.M₁ / (448 * a ^ 5 * P.M₂)) -
  225 * P.d₂ ^ 2 * e ^ 2 * G * P.M₁ / (448 * a ^ 5 * P.M₂) -
  45 * P.d₁ ^ 2 * G * P.M₂ / (448 * a ^ 5 * P.M₁) -
  225 * P.d₁ ^ 2 * e ^ 2 * G * P.M₂ / (448 * a ^ 5 * P.M₁) -
  45 * G * P.M₂ * P.q₁ ^ 2 / (224 * a ^ 5 * P.M₁) -
  225 * e ^ 2 * G * P.M₂ * P.q₁ ^ 2 / (224 * a ^ 5 * P.M₁) -
  9 * G * P.q₁ * P.q₂ / (16 * a ^ 5) - 45 * e ^ 2 * G * P.q₁ * P.q₂ / (16 * a ^ 5) -
  45 * G * P.M₁ * P.q₂ ^ 2 / (224 * a ^ 5 * P.M₂) -
  225 * e ^ 2 * G * P.M₁ * P.q₂ ^ 2 / (224 * a ^ 5 * P.M₂)

/-- Definitional expansion of `v4OrderTwoRadialConst`. -/
theorem v4OrderTwoRadialConst_def (P : BinaryEllipsoids) (G a e : ℝ) :
    v4OrderTwoRadialConst P G a e = -(45 * P.d₂ ^ 2 * G * P.M₁ / (448 * a ^ 5 * P.M₂)) -
      225 * P.d₂ ^ 2 * e ^ 2 * G * P.M₁ / (448 * a ^ 5 * P.M₂) -
      45 * P.d₁ ^ 2 * G * P.M₂ / (448 * a ^ 5 * P.M₁) -
      225 * P.d₁ ^ 2 * e ^ 2 * G * P.M₂ / (448 * a ^ 5 * P.M₁) -
      45 * G * P.M₂ * P.q₁ ^ 2 / (224 * a ^ 5 * P.M₁) -
      225 * e ^ 2 * G * P.M₂ * P.q₁ ^ 2 / (224 * a ^ 5 * P.M₁) -
      9 * G * P.q₁ * P.q₂ / (16 * a ^ 5) - 45 * e ^ 2 * G * P.q₁ * P.q₂ / (16 * a ^ 5) -
      45 * G * P.M₁ * P.q₂ ^ 2 / (224 * a ^ 5 * P.M₂) -
      225 * e ^ 2 * G * P.M₁ * P.q₂ ^ 2 / (224 * a ^ 5 * P.M₂) := rfl

/-- Oscillatory purely radial part of $V_4$ in Appendix B (lines 970–972, 10 terms). -/
def v4OrderTwoRadialOsc (P : BinaryEllipsoids) (G a e t : ℝ) : ℝ :=
  -(225 * P.d₂ ^ 2 * e * G * P.M₁ * Real.cos t / (448 * a ^ 5 * P.M₂)) -
  225 * P.d₁ ^ 2 * e * G * P.M₂ * Real.cos t / (448 * a ^ 5 * P.M₁) -
  225 * e * G * P.M₂ * P.q₁ ^ 2 * Real.cos t / (224 * a ^ 5 * P.M₁) -
  45 * e * G * P.q₁ * P.q₂ * Real.cos t / (16 * a ^ 5) -
  225 * e * G * P.M₁ * P.q₂ ^ 2 * Real.cos t / (224 * a ^ 5 * P.M₂) -
  225 * P.d₂ ^ 2 * e ^ 2 * G * P.M₁ * Real.cos (2 * t) / (224 * a ^ 5 * P.M₂) -
  225 * P.d₁ ^ 2 * e ^ 2 * G * P.M₂ * Real.cos (2 * t) / (224 * a ^ 5 * P.M₁) -
  225 * e ^ 2 * G * P.M₂ * P.q₁ ^ 2 * Real.cos (2 * t) / (112 * a ^ 5 * P.M₁) -
  45 * e ^ 2 * G * P.q₁ * P.q₂ * Real.cos (2 * t) / (8 * a ^ 5) -
  225 * e ^ 2 * G * P.M₁ * P.q₂ ^ 2 * Real.cos (2 * t) / (112 * a ^ 5 * P.M₂)

/-- Definitional expansion of `v4OrderTwoRadialOsc`. -/
theorem v4OrderTwoRadialOsc_def (P : BinaryEllipsoids) (G a e t : ℝ) :
    v4OrderTwoRadialOsc P G a e t =
      -(225 * P.d₂ ^ 2 * e * G * P.M₁ * Real.cos t / (448 * a ^ 5 * P.M₂)) -
      225 * P.d₁ ^ 2 * e * G * P.M₂ * Real.cos t / (448 * a ^ 5 * P.M₁) -
      225 * e * G * P.M₂ * P.q₁ ^ 2 * Real.cos t / (224 * a ^ 5 * P.M₁) -
      45 * e * G * P.q₁ * P.q₂ * Real.cos t / (16 * a ^ 5) -
      225 * e * G * P.M₁ * P.q₂ ^ 2 * Real.cos t / (224 * a ^ 5 * P.M₂) -
      225 * P.d₂ ^ 2 * e ^ 2 * G * P.M₁ * Real.cos (2 * t) / (224 * a ^ 5 * P.M₂) -
      225 * P.d₁ ^ 2 * e ^ 2 * G * P.M₂ * Real.cos (2 * t) / (224 * a ^ 5 * P.M₁) -
      225 * e ^ 2 * G * P.M₂ * P.q₁ ^ 2 * Real.cos (2 * t) / (112 * a ^ 5 * P.M₁) -
      45 * e ^ 2 * G * P.q₁ * P.q₂ * Real.cos (2 * t) / (8 * a ^ 5) -
      225 * e ^ 2 * G * P.M₁ * P.q₂ ^ 2 * Real.cos (2 * t) / (112 * a ^ 5 * P.M₂) := rfl

/-- Primary $4\theta_1$ harmonics of $V_4$ in Appendix B (lines 973–974, 6 terms). -/
def v4OrderTwoPrimaryFour (P : BinaryEllipsoids) (G a e θ₁ t : ℝ) : ℝ :=
  -(75 * P.d₁ ^ 2 * e ^ 2 * G * P.M₂ * Real.cos (2 * t - 4 * θ₁) / (128 * a ^ 5 * P.M₁)) +
  225 * P.d₁ ^ 2 * e * G * P.M₂ * Real.cos (3 * t - 4 * θ₁) / (128 * a ^ 5 * P.M₁) -
  75 * P.d₁ ^ 2 * G * P.M₂ * Real.cos (4 * t - 4 * θ₁) / (64 * a ^ 5 * P.M₁) +
  825 * P.d₁ ^ 2 * e ^ 2 * G * P.M₂ * Real.cos (4 * t - 4 * θ₁) / (64 * a ^ 5 * P.M₁) -
  975 * P.d₁ ^ 2 * e * G * P.M₂ * Real.cos (5 * t - 4 * θ₁) / (128 * a ^ 5 * P.M₁) -
  3825 * P.d₁ ^ 2 * e ^ 2 * G * P.M₂ * Real.cos (6 * t - 4 * θ₁) / (128 * a ^ 5 * P.M₁)

/-- Definitional expansion of `v4OrderTwoPrimaryFour`. -/
theorem v4OrderTwoPrimaryFour_def (P : BinaryEllipsoids) (G a e θ₁ t : ℝ) :
    v4OrderTwoPrimaryFour P G a e θ₁ t =
      -(75 * P.d₁ ^ 2 * e ^ 2 * G * P.M₂ * Real.cos (2 * t - 4 * θ₁) / (128 * a ^ 5 * P.M₁)) +
      225 * P.d₁ ^ 2 * e * G * P.M₂ * Real.cos (3 * t - 4 * θ₁) / (128 * a ^ 5 * P.M₁) -
      75 * P.d₁ ^ 2 * G * P.M₂ * Real.cos (4 * t - 4 * θ₁) / (64 * a ^ 5 * P.M₁) +
      825 * P.d₁ ^ 2 * e ^ 2 * G * P.M₂ * Real.cos (4 * t - 4 * θ₁) / (64 * a ^ 5 * P.M₁) -
      975 * P.d₁ ^ 2 * e * G * P.M₂ * Real.cos (5 * t - 4 * θ₁) / (128 * a ^ 5 * P.M₁) -
      3825 * P.d₁ ^ 2 * e ^ 2 * G * P.M₂ * Real.cos (6 * t - 4 * θ₁) / (128 * a ^ 5 * P.M₁) := rfl

/-- Primary $2\theta_1$ harmonics of $V_4$ in Appendix B (lines 975–978, 12 terms). -/
def v4OrderTwoPrimaryTwo (P : BinaryEllipsoids) (G a e θ₁ t : ℝ) : ℝ :=
  -(75 * P.d₁ * e * G * P.M₂ * P.q₁ * Real.cos (t - 2 * θ₁) / (224 * a ^ 5 * P.M₁)) -
  15 * P.d₁ * e * G * P.q₂ * Real.cos (t - 2 * θ₁) / (32 * a ^ 5) -
  75 * P.d₁ * G * P.M₂ * P.q₁ * Real.cos (2 * t - 2 * θ₁) / (112 * a ^ 5 * P.M₁) -
  75 * P.d₁ * e ^ 2 * G * P.M₂ * P.q₁ * Real.cos (2 * t - 2 * θ₁) / (112 * a ^ 5 * P.M₁) -
  15 * P.d₁ * G * P.q₂ * Real.cos (2 * t - 2 * θ₁) / (16 * a ^ 5) -
  15 * P.d₁ * e ^ 2 * G * P.q₂ * Real.cos (2 * t - 2 * θ₁) / (16 * a ^ 5) -
  675 * P.d₁ * e * G * P.M₂ * P.q₁ * Real.cos (3 * t - 2 * θ₁) / (224 * a ^ 5 * P.M₁) -
  135 * P.d₁ * e * G * P.q₂ * Real.cos (3 * t - 2 * θ₁) / (32 * a ^ 5) -
  3975 * P.d₁ * e ^ 2 * G * P.M₂ * P.q₁ * Real.cos (4 * t - 2 * θ₁) / (448 * a ^ 5 * P.M₁) -
  795 * P.d₁ * e ^ 2 * G * P.q₂ * Real.cos (4 * t - 2 * θ₁) / (64 * a ^ 5) -
  225 * P.d₁ * e ^ 2 * G * P.M₂ * P.q₁ * Real.cos (2 * θ₁) / (448 * a ^ 5 * P.M₁) -
  45 * P.d₁ * e ^ 2 * G * P.q₂ * Real.cos (2 * θ₁) / (64 * a ^ 5)

/-- Definitional expansion of `v4OrderTwoPrimaryTwo`. -/
theorem v4OrderTwoPrimaryTwo_def (P : BinaryEllipsoids) (G a e θ₁ t : ℝ) :
    v4OrderTwoPrimaryTwo P G a e θ₁ t =
      -(75 * P.d₁ * e * G * P.M₂ * P.q₁ * Real.cos (t - 2 * θ₁) / (224 * a ^ 5 * P.M₁)) -
      15 * P.d₁ * e * G * P.q₂ * Real.cos (t - 2 * θ₁) / (32 * a ^ 5) -
      75 * P.d₁ * G * P.M₂ * P.q₁ * Real.cos (2 * t - 2 * θ₁) / (112 * a ^ 5 * P.M₁) -
      75 * P.d₁ * e ^ 2 * G * P.M₂ * P.q₁ * Real.cos (2 * t - 2 * θ₁) / (112 * a ^ 5 * P.M₁) -
      15 * P.d₁ * G * P.q₂ * Real.cos (2 * t - 2 * θ₁) / (16 * a ^ 5) -
      15 * P.d₁ * e ^ 2 * G * P.q₂ * Real.cos (2 * t - 2 * θ₁) / (16 * a ^ 5) -
      675 * P.d₁ * e * G * P.M₂ * P.q₁ * Real.cos (3 * t - 2 * θ₁) / (224 * a ^ 5 * P.M₁) -
      135 * P.d₁ * e * G * P.q₂ * Real.cos (3 * t - 2 * θ₁) / (32 * a ^ 5) -
      3975 * P.d₁ * e ^ 2 * G * P.M₂ * P.q₁ * Real.cos (4 * t - 2 * θ₁) / (448 * a ^ 5 * P.M₁) -
      795 * P.d₁ * e ^ 2 * G * P.q₂ * Real.cos (4 * t - 2 * θ₁) / (64 * a ^ 5) -
      225 * P.d₁ * e ^ 2 * G * P.M₂ * P.q₁ * Real.cos (2 * θ₁) / (448 * a ^ 5 * P.M₁) -
      45 * P.d₁ * e ^ 2 * G * P.q₂ * Real.cos (2 * θ₁) / (64 * a ^ 5) := rfl

/-- Secondary $4\theta_2$ harmonics of $V_4$ in Appendix B (lines 979–980, 6 terms). -/
def v4OrderTwoSecondaryFour (P : BinaryEllipsoids) (G a e θ₂ t : ℝ) : ℝ :=
  -(75 * P.d₂ ^ 2 * e ^ 2 * G * P.M₁ * Real.cos (2 * t - 4 * θ₂) / (128 * a ^ 5 * P.M₂)) +
  225 * P.d₂ ^ 2 * e * G * P.M₁ * Real.cos (3 * t - 4 * θ₂) / (128 * a ^ 5 * P.M₂) -
  75 * P.d₂ ^ 2 * G * P.M₁ * Real.cos (4 * t - 4 * θ₂) / (64 * a ^ 5 * P.M₂) +
  825 * P.d₂ ^ 2 * e ^ 2 * G * P.M₁ * Real.cos (4 * t - 4 * θ₂) / (64 * a ^ 5 * P.M₂) -
  975 * P.d₂ ^ 2 * e * G * P.M₁ * Real.cos (5 * t - 4 * θ₂) / (128 * a ^ 5 * P.M₂) -
  3825 * P.d₂ ^ 2 * e ^ 2 * G * P.M₁ * Real.cos (6 * t - 4 * θ₂) / (128 * a ^ 5 * P.M₂)

/-- Definitional expansion of `v4OrderTwoSecondaryFour`. -/
theorem v4OrderTwoSecondaryFour_def (P : BinaryEllipsoids) (G a e θ₂ t : ℝ) :
    v4OrderTwoSecondaryFour P G a e θ₂ t =
      -(75 * P.d₂ ^ 2 * e ^ 2 * G * P.M₁ * Real.cos (2 * t - 4 * θ₂) / (128 * a ^ 5 * P.M₂)) +
      225 * P.d₂ ^ 2 * e * G * P.M₁ * Real.cos (3 * t - 4 * θ₂) / (128 * a ^ 5 * P.M₂) -
      75 * P.d₂ ^ 2 * G * P.M₁ * Real.cos (4 * t - 4 * θ₂) / (64 * a ^ 5 * P.M₂) +
      825 * P.d₂ ^ 2 * e ^ 2 * G * P.M₁ * Real.cos (4 * t - 4 * θ₂) / (64 * a ^ 5 * P.M₂) -
      975 * P.d₂ ^ 2 * e * G * P.M₁ * Real.cos (5 * t - 4 * θ₂) / (128 * a ^ 5 * P.M₂) -
      3825 * P.d₂ ^ 2 * e ^ 2 * G * P.M₁ * Real.cos (6 * t - 4 * θ₂) / (128 * a ^ 5 * P.M₂) := rfl

/-- Secondary $2\theta_2$ harmonics of $V_4$ in Appendix B (lines 981–984 and 988–989, 12 terms). -/
def v4OrderTwoSecondaryTwo (P : BinaryEllipsoids) (G a e θ₂ t : ℝ) : ℝ :=
  -(15 * P.d₂ * e * G * P.q₁ * Real.cos (t - 2 * θ₂) / (32 * a ^ 5)) -
  75 * P.d₂ * e * G * P.M₁ * P.q₂ * Real.cos (t - 2 * θ₂) / (224 * a ^ 5 * P.M₂) -
  15 * P.d₂ * G * P.q₁ * Real.cos (2 * t - 2 * θ₂) / (16 * a ^ 5) -
  15 * P.d₂ * e ^ 2 * G * P.q₁ * Real.cos (2 * t - 2 * θ₂) / (16 * a ^ 5) -
  75 * P.d₂ * G * P.M₁ * P.q₂ * Real.cos (2 * t - 2 * θ₂) / (112 * a ^ 5 * P.M₂) -
  75 * P.d₂ * e ^ 2 * G * P.M₁ * P.q₂ * Real.cos (2 * t - 2 * θ₂) / (112 * a ^ 5 * P.M₂) -
  135 * P.d₂ * e * G * P.q₁ * Real.cos (3 * t - 2 * θ₂) / (32 * a ^ 5) -
  675 * P.d₂ * e * G * P.M₁ * P.q₂ * Real.cos (3 * t - 2 * θ₂) / (224 * a ^ 5 * P.M₂) -
  795 * P.d₂ * e ^ 2 * G * P.q₁ * Real.cos (4 * t - 2 * θ₂) / (64 * a ^ 5) -
  3975 * P.d₂ * e ^ 2 * G * P.M₁ * P.q₂ * Real.cos (4 * t - 2 * θ₂) / (448 * a ^ 5 * P.M₂) -
  45 * P.d₂ * e ^ 2 * G * P.q₁ * Real.cos (2 * θ₂) / (64 * a ^ 5) -
  225 * P.d₂ * e ^ 2 * G * P.M₁ * P.q₂ * Real.cos (2 * θ₂) / (448 * a ^ 5 * P.M₂)

/-- Definitional expansion of `v4OrderTwoSecondaryTwo`. -/
theorem v4OrderTwoSecondaryTwo_def (P : BinaryEllipsoids) (G a e θ₂ t : ℝ) :
    v4OrderTwoSecondaryTwo P G a e θ₂ t =
      -(15 * P.d₂ * e * G * P.q₁ * Real.cos (t - 2 * θ₂) / (32 * a ^ 5)) -
      75 * P.d₂ * e * G * P.M₁ * P.q₂ * Real.cos (t - 2 * θ₂) / (224 * a ^ 5 * P.M₂) -
      15 * P.d₂ * G * P.q₁ * Real.cos (2 * t - 2 * θ₂) / (16 * a ^ 5) -
      15 * P.d₂ * e ^ 2 * G * P.q₁ * Real.cos (2 * t - 2 * θ₂) / (16 * a ^ 5) -
      75 * P.d₂ * G * P.M₁ * P.q₂ * Real.cos (2 * t - 2 * θ₂) / (112 * a ^ 5 * P.M₂) -
      75 * P.d₂ * e ^ 2 * G * P.M₁ * P.q₂ * Real.cos (2 * t - 2 * θ₂) / (112 * a ^ 5 * P.M₂) -
      135 * P.d₂ * e * G * P.q₁ * Real.cos (3 * t - 2 * θ₂) / (32 * a ^ 5) -
      675 * P.d₂ * e * G * P.M₁ * P.q₂ * Real.cos (3 * t - 2 * θ₂) / (224 * a ^ 5 * P.M₂) -
      795 * P.d₂ * e ^ 2 * G * P.q₁ * Real.cos (4 * t - 2 * θ₂) / (64 * a ^ 5) -
      3975 * P.d₂ * e ^ 2 * G * P.M₁ * P.q₂ * Real.cos (4 * t - 2 * θ₂) / (448 * a ^ 5 * P.M₂) -
      45 * P.d₂ * e ^ 2 * G * P.q₁ * Real.cos (2 * θ₂) / (64 * a ^ 5) -
      225 * P.d₂ * e ^ 2 * G * P.M₁ * P.q₂ * Real.cos (2 * θ₂) / (448 * a ^ 5 * P.M₂) := rfl

/-- Spin-spin coupled harmonics of $V_4$ in Appendix B (lines 984–990, 12 terms). -/
def v4OrderTwoCoupled (P : BinaryEllipsoids) (G a e θ₁ θ₂ t : ℝ) : ℝ :=
  -(105 * P.d₁ * P.d₂ * e ^ 2 * G * Real.cos (2 * t - 2 * θ₁ - 2 * θ₂) / (64 * a ^ 5)) +
  315 * P.d₁ * P.d₂ * e * G * Real.cos (3 * t - 2 * θ₁ - 2 * θ₂) / (64 * a ^ 5) -
  105 * P.d₁ * P.d₂ * G * Real.cos (4 * t - 2 * θ₁ - 2 * θ₂) / (32 * a ^ 5) +
  1155 * P.d₁ * P.d₂ * e ^ 2 * G * Real.cos (4 * t - 2 * θ₁ - 2 * θ₂) / (32 * a ^ 5) -
  1365 * P.d₁ * P.d₂ * e * G * Real.cos (5 * t - 2 * θ₁ - 2 * θ₂) / (64 * a ^ 5) -
  5355 * P.d₁ * P.d₂ * e ^ 2 * G * Real.cos (6 * t - 2 * θ₁ - 2 * θ₂) / (64 * a ^ 5) -
  9 * P.d₁ * P.d₂ * G * Real.cos (2 * θ₁ - 2 * θ₂) / (32 * a ^ 5) -
  45 * P.d₁ * P.d₂ * e ^ 2 * G * Real.cos (2 * θ₁ - 2 * θ₂) / (32 * a ^ 5) -
  45 * P.d₁ * P.d₂ * e * G * Real.cos (t + 2 * θ₁ - 2 * θ₂) / (64 * a ^ 5) -
  45 * P.d₁ * P.d₂ * e ^ 2 * G * Real.cos (2 * t + 2 * θ₁ - 2 * θ₂) / (32 * a ^ 5) -
  45 * P.d₁ * P.d₂ * e * G * Real.cos (t - 2 * θ₁ + 2 * θ₂) / (64 * a ^ 5) -
  45 * P.d₁ * P.d₂ * e ^ 2 * G * Real.cos (2 * t - 2 * θ₁ + 2 * θ₂) / (32 * a ^ 5)

/-- Definitional expansion of `v4OrderTwoCoupled`. -/
theorem v4OrderTwoCoupled_def (P : BinaryEllipsoids) (G a e θ₁ θ₂ t : ℝ) :
    v4OrderTwoCoupled P G a e θ₁ θ₂ t =
      -(105 * P.d₁ * P.d₂ * e ^ 2 * G * Real.cos (2 * t - 2 * θ₁ - 2 * θ₂) / (64 * a ^ 5)) +
      315 * P.d₁ * P.d₂ * e * G * Real.cos (3 * t - 2 * θ₁ - 2 * θ₂) / (64 * a ^ 5) -
      105 * P.d₁ * P.d₂ * G * Real.cos (4 * t - 2 * θ₁ - 2 * θ₂) / (32 * a ^ 5) +
      1155 * P.d₁ * P.d₂ * e ^ 2 * G * Real.cos (4 * t - 2 * θ₁ - 2 * θ₂) / (32 * a ^ 5) -
      1365 * P.d₁ * P.d₂ * e * G * Real.cos (5 * t - 2 * θ₁ - 2 * θ₂) / (64 * a ^ 5) -
      5355 * P.d₁ * P.d₂ * e ^ 2 * G * Real.cos (6 * t - 2 * θ₁ - 2 * θ₂) / (64 * a ^ 5) -
      9 * P.d₁ * P.d₂ * G * Real.cos (2 * θ₁ - 2 * θ₂) / (32 * a ^ 5) -
      45 * P.d₁ * P.d₂ * e ^ 2 * G * Real.cos (2 * θ₁ - 2 * θ₂) / (32 * a ^ 5) -
      45 * P.d₁ * P.d₂ * e * G * Real.cos (t + 2 * θ₁ - 2 * θ₂) / (64 * a ^ 5) -
      45 * P.d₁ * P.d₂ * e ^ 2 * G * Real.cos (2 * t + 2 * θ₁ - 2 * θ₂) / (32 * a ^ 5) -
      45 * P.d₁ * P.d₂ * e * G * Real.cos (t - 2 * θ₁ + 2 * θ₂) / (64 * a ^ 5) -
      45 * P.d₁ * P.d₂ * e ^ 2 * G * Real.cos (2 * t - 2 * θ₁ + 2 * θ₂) / (32 * a ^ 5) := rfl

/-- Appendix B $O(e^2)$ expansion of $V_4$ (all 68 terms of `CNSNS_2024.tex` lines 966–990). -/
def v4OrderTwo (P : BinaryEllipsoids) (G a e θ₁ θ₂ t : ℝ) : ℝ :=
  v4OrderTwoRadialConst P G a e + v4OrderTwoRadialOsc P G a e t +
    v4OrderTwoPrimaryFour P G a e θ₁ t + v4OrderTwoPrimaryTwo P G a e θ₁ t +
    v4OrderTwoSecondaryFour P G a e θ₂ t + v4OrderTwoSecondaryTwo P G a e θ₂ t +
    v4OrderTwoCoupled P G a e θ₁ θ₂ t

/-- Definitional expansion of `v4OrderTwo`. -/
theorem v4OrderTwo_def (P : BinaryEllipsoids) (G a e θ₁ θ₂ t : ℝ) :
    v4OrderTwo P G a e θ₁ θ₂ t =
      v4OrderTwoRadialConst P G a e + v4OrderTwoRadialOsc P G a e t +
        v4OrderTwoPrimaryFour P G a e θ₁ t + v4OrderTwoPrimaryTwo P G a e θ₁ t +
        v4OrderTwoSecondaryFour P G a e θ₂ t + v4OrderTwoSecondaryTwo P G a e θ₂ t +
        v4OrderTwoCoupled P G a e θ₁ θ₂ t := rfl

/-- Parameterized order-$e^2$ potential $V^{(\chi)} = V_2 + \chi V_4$ from Appendix B. -/
def potentialChiOrderTwo (P : BinaryEllipsoids) (G a e χ θ₁ θ₂ t : ℝ) : ℝ :=
  v2OrderTwo P G a e θ₁ θ₂ t + χ * v4OrderTwo P G a e θ₁ θ₂ t

/-- Definitional expansion of `potentialChiOrderTwo`. -/
theorem potentialChiOrderTwo_def (P : BinaryEllipsoids) (G a e χ θ₁ θ₂ t : ℝ) :
    potentialChiOrderTwo P G a e χ θ₁ θ₂ t =
      v2OrderTwo P G a e θ₁ θ₂ t + χ * v4OrderTwo P G a e θ₁ θ₂ t := rfl

/-! ### 2. Taylor-Jet Verification from `\eqref{V024}` -/

private def radialFactor (t e : ℝ) : ℝ :=
  1 - e * Real.cos t + e ^ 2 / 2 * (1 - Real.cos (2 * t))

private def invPowRadial (k : ℕ) (t e : ℝ) : ℝ := (radialFactor t e ^ k)⁻¹
private def cosApprox (α m t e : ℝ) : ℝ := Real.cos (α - m * fApprox e t)
private def fourierAtom (k : ℕ) (α m t e : ℝ) : ℝ := invPowRadial k t e * cosApprox α m t e
private def taylorTwo (f : ℝ → ℝ) (e : ℝ) : ℝ :=
  f 0 + deriv f 0 * e + (1 / 2 : ℝ) * iteratedDeriv 2 f 0 * e ^ 2

private lemma radialFactor_zero (t : ℝ) : radialFactor t 0 = 1 := by simp [radialFactor]
private lemma radialFactor_contDiff (t : ℝ) : ContDiff ℝ ⊤ (radialFactor t) := by
  unfold radialFactor; fun_prop

private lemma hasDerivAt_radialFactor (t e : ℝ) :
    HasDerivAt (radialFactor t) (-Real.cos t + e * (1 - Real.cos (2 * t))) e := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x * Real.cos t) (-Real.cos t) e := by
    simpa using ((hasDerivAt_id e).mul_const (Real.cos t)).const_sub 1
  have hp : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) e e := by
    convert (by simpa using (hasDerivAt_id e).fun_pow 2 :
      HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * e) e).div_const 2 using 1; ring
  exact h1.fun_add (by simpa using hp.mul_const (1 - Real.cos (2 * t)))

private lemma invPowRadial_contDiffAt (k : ℕ) (t : ℝ) : ContDiffAt ℝ 2 (invPowRadial k t) 0 :=
  (((radialFactor_contDiff t).contDiffAt.of_le (by norm_num)).pow k).inv
    (by simp [radialFactor_zero])

private lemma hasDerivAt_invPowRadial (k : ℕ) {t e : ℝ} (hw : radialFactor t e ≠ 0) :
    HasDerivAt (invPowRadial k t) (-(k : ℝ) * (-Real.cos t + e * (1 - Real.cos (2 * t))) *
      (radialFactor t e ^ (k + 1))⁻¹) e := by
  cases k with
  | zero =>
    rw [show invPowRadial 0 t = fun _ ↦ (1 : ℝ) from funext fun _ ↦ by simp [invPowRadial]]
    simpa using hasDerivAt_const e (1 : ℝ)
  | succ n =>
    change HasDerivAt (fun x ↦ (radialFactor t x ^ (n + 1))⁻¹) _ e
    convert ((hasDerivAt_radialFactor t e).fun_pow (n + 1)).inv (pow_ne_zero (n + 1) hw) using 1
    have hpow : radialFactor t e ^ n / (radialFactor t e ^ (n + 1)) ^ 2 =
        (radialFactor t e ^ (n + 1 + 1))⁻¹ := by
      rw [div_eq_iff (pow_ne_zero 2 (pow_ne_zero (n + 1) hw)),
        pow_succ (radialFactor t e) (n + 1), pow_succ (radialFactor t e) n]; field_simp [hw]
    calc -((n + 1 : ℕ) : ℝ) * (-Real.cos t + e * (1 - Real.cos (2 * t))) *
          (radialFactor t e ^ (n + 1 + 1))⁻¹
        = -((n + 1 : ℕ) : ℝ) * (-Real.cos t + e * (1 - Real.cos (2 * t))) *
            (radialFactor t e ^ n / (radialFactor t e ^ (n + 1)) ^ 2) := by rw [hpow]
      _ = -((n + 1 : ℕ) * radialFactor t e ^ n * (-Real.cos t + e * (1 - Real.cos (2 * t)))) /
            (radialFactor t e ^ (n + 1)) ^ 2 := by ring

private lemma invPowRadial_derivs (k : ℕ) (t : ℝ) :
    invPowRadial k t 0 = 1 ∧ deriv (invPowRadial k t) 0 = (k : ℝ) * Real.cos t ∧
      iteratedDeriv 2 (invPowRadial k t) 0 =
        (k : ℝ) * ((k : ℝ) - 1) / 2 + (k : ℝ) * ((k : ℝ) + 3) / 2 * Real.cos (2 * t) := by
  have hev : deriv (invPowRadial k t) =ᶠ[nhds (0 : ℝ)] fun e ↦ -(k : ℝ) *
      (-Real.cos t + e * (1 - Real.cos (2 * t))) * invPowRadial (k + 1) t e := by
    filter_upwards [(radialFactor_contDiff t).continuous.continuousAt.eventually_ne
      (by rw [radialFactor_zero]; exact one_ne_zero)] with e he
    exact (hasDerivAt_invPowRadial k he).deriv
  have hf1 : HasDerivAt (fun e : ℝ ↦ -(k : ℝ) * (-Real.cos t + e * (1 - Real.cos (2 * t))))
      (-(k : ℝ) * (1 - Real.cos (2 * t))) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (1 - Real.cos (2 * t))).const_add
      (-Real.cos t)).const_mul (-(k : ℝ))
  have hf2 : HasDerivAt (invPowRadial (k + 1) t) (((k + 1 : ℕ) : ℝ) * Real.cos t) 0 := by
    convert hasDerivAt_invPowRadial (k + 1) (t := t) (e := 0) (by simp [radialFactor_zero]) using 1
    simp [radialFactor_zero]; ring
  refine ⟨by simp [invPowRadial, radialFactor_zero],
    by rw [hev.eq_of_nhds]; simp [invPowRadial, radialFactor_zero], ?_⟩
  change iteratedDeriv (1 + 1) (invPowRadial k t) 0 = _
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, (hf1.fun_mul hf2).deriv]
  simp only [invPowRadial, radialFactor_zero, one_pow, inv_one, mul_one]
  rw [Real.cos_two_mul t]; push_cast; ring

private lemma cosApprox_contDiff (α m t : ℝ) : ContDiff ℝ ⊤ (cosApprox α m t) := by
  unfold cosApprox fApprox; fun_prop

private lemma cosApprox_derivs (α m t : ℝ) :
    cosApprox α m t 0 = Real.cos (α - m * t) ∧
      deriv (cosApprox α m t) 0 = 2 * m * Real.sin t * Real.sin (α - m * t) ∧
      iteratedDeriv 2 (cosApprox α m t) 0 = 5 / 2 * m * Real.sin (2 * t) * Real.sin (α - m * t) -
        4 * m ^ 2 * Real.sin t ^ 2 * Real.cos (α - m * t) := by
  have harg : ∀ e : ℝ, HasDerivAt (fun x : ℝ ↦ α - m * fApprox x t)
      (-m * (2 * Real.sin t + 5 / 2 * e * Real.sin (2 * t))) e := fun e ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ t + 2 * x * Real.sin t) (2 * Real.sin t) e := by
      simpa using (((hasDerivAt_id e).const_mul (2 : ℝ)).mul_const (Real.sin t)).const_add t
    have h2 : HasDerivAt (fun x : ℝ ↦ 5 / 4 * x ^ 2 * Real.sin (2 * t))
        (5 / 2 * e * Real.sin (2 * t)) e := by
      have hp : HasDerivAt (fun x : ℝ ↦ 5 / 4 * x ^ 2) (5 / 2 * e) e := by
        convert (by simpa using (hasDerivAt_id e).fun_pow 2 :
          HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * e) e).const_mul (5 / 4 : ℝ) using 1; ring
      simpa using hp.mul_const (Real.sin (2 * t))
    simpa [neg_mul] using ((show HasDerivAt (fun x : ℝ ↦ fApprox x t) _ e from by
      simpa only [fApprox_def] using h1.fun_add h2).const_mul m).const_sub α
  have hderiv_fun : deriv (cosApprox α m t) = fun e ↦
      m * (2 * Real.sin t + 5 / 2 * e * Real.sin (2 * t)) * Real.sin (α - m * fApprox e t) := by
    ext e; change deriv (Real.cos ∘ fun x ↦ α - m * fApprox x t) e = _
    rw [((Real.hasDerivAt_cos _).comp e (harg e)).deriv]; ring
  have hf1 : HasDerivAt (fun e : ℝ ↦ m * (2 * Real.sin t + 5 / 2 * e * Real.sin (2 * t)))
      (5 / 2 * m * Real.sin (2 * t)) 0 := by
    have hlin : HasDerivAt (fun e : ℝ ↦ 2 * Real.sin t + 5 / 2 * e * Real.sin (2 * t))
        (5 / 2 * Real.sin (2 * t)) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (5 / 2 : ℝ)).mul_const
        (Real.sin (2 * t))).const_add (2 * Real.sin t)
    convert hlin.const_mul m using 1; ring
  have hf2 : HasDerivAt (fun e : ℝ ↦ Real.sin (α - m * fApprox e t))
      (Real.cos (α - m * t) * (-2 * m * Real.sin t)) 0 := by
    change HasDerivAt (Real.sin ∘ fun e ↦ α - m * fApprox e t) _ 0
    convert (Real.hasDerivAt_sin _).comp 0 (harg 0) using 1
    simp only [fApprox_def, mul_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero]; ring
  refine ⟨by simp [cosApprox, fApprox_def], by rw [hderiv_fun]; simp only [fApprox_def, mul_zero,
    zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero]; ring, ?_⟩
  change iteratedDeriv (1 + 1) (cosApprox α m t) 0 = _
  rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_fun, (hf1.fun_mul hf2).deriv]
  simp only [fApprox_def, mul_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero]; ring

private lemma fourierAtom_contDiffAt (k : ℕ) (α m t : ℝ) :
    ContDiffAt ℝ 2 (fourierAtom k α m t) 0 :=
  (invPowRadial_contDiffAt k t).mul ((cosApprox_contDiff α m t).contDiffAt.of_le (by norm_num))

private lemma taylorTwo_fourierAtom (k : ℕ) (α m t e : ℝ) :
    taylorTwo (fourierAtom k α m t) e = Real.cos (α - m * t) +
      e * (((k : ℝ) / 2 + m) * Real.cos (α - (m + 1) * t) +
        ((k : ℝ) / 2 - m) * Real.cos (α - (m - 1) * t)) +
      e ^ 2 * ((-m ^ 2 + (k : ℝ) * ((k : ℝ) - 1) / 4) * Real.cos (α - m * t) +
        (m ^ 2 / 2 + 5 / 8 * m + (k : ℝ) * m / 2 + (k : ℝ) * ((k : ℝ) + 3) / 8) *
          Real.cos (α - (m + 2) * t) +
        (m ^ 2 / 2 - 5 / 8 * m - (k : ℝ) * m / 2 + (k : ℝ) * ((k : ℝ) + 3) / 8) *
          Real.cos (α - (m - 2) * t)) := by
  obtain ⟨hg0, hg1, hg2⟩ := invPowRadial_derivs k t
  obtain ⟨hh0, hh1, hh2⟩ := cosApprox_derivs α m t
  have hcg := invPowRadial_contDiffAt k t
  have hch : ContDiffAt ℝ 2 (cosApprox α m t) 0 :=
    (cosApprox_contDiff α m t).contDiffAt.of_le (by norm_num)
  have hd1 : deriv (fourierAtom k α m t) 0 = ((k : ℝ) * Real.cos t) * Real.cos (α - m * t) +
      1 * (2 * m * Real.sin t * Real.sin (α - m * t)) := by
    change deriv (fun x ↦ invPowRadial k t x * cosApprox α m t x) 0 = _
    rw [deriv_fun_mul (hcg.differentiableAt (by decide)) (hch.differentiableAt (by decide)),
      hg0, hh0, hg1, hh1]
  have hd2 : iteratedDeriv 2 (fourierAtom k α m t) 0 =
      1 * (5 / 2 * m * Real.sin (2 * t) * Real.sin (α - m * t) -
          4 * m ^ 2 * Real.sin t ^ 2 * Real.cos (α - m * t)) +
        2 * ((k : ℝ) * Real.cos t) * (2 * m * Real.sin t * Real.sin (α - m * t)) +
        ((k : ℝ) * ((k : ℝ) - 1) / 2 + (k : ℝ) * ((k : ℝ) + 3) / 2 * Real.cos (2 * t)) *
          Real.cos (α - m * t) := by
    change iteratedDeriv 2 (invPowRadial k t * cosApprox α m t) 0 = _
    rw [iteratedDeriv_mul hcg hch, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one,
      Nat.cast_ofNat, iteratedDeriv_zero, iteratedDeriv_one, Nat.reduceSub, tsub_self]
    rw [hg0, hh0, hg1, hh1, hg2, hh2]; ring
  rw [taylorTwo, show fourierAtom k α m t 0 = 1 * Real.cos (α - m * t) by
      change invPowRadial k t 0 * cosApprox α m t 0 = _; rw [hg0, hh0],
    hd1, hd2, show α - (m + 1) * t = (α - m * t) - t by ring,
    show α - (m - 1) * t = (α - m * t) + t by ring,
    show α - (m + 2) * t = (α - m * t) - 2 * t by ring,
    show α - (m - 2) * t = (α - m * t) + 2 * t by ring,
    Real.cos_sub (α - m * t) t, Real.cos_add (α - m * t) t, Real.cos_sub (α - m * t) (2 * t),
    Real.cos_add (α - m * t) (2 * t), Real.cos_two_mul t, Real.sin_two_mul t]
  linear_combination (-2 * e ^ 2 * m ^ 2 * Real.cos (α - m * t)) * Real.sin_sq_add_cos_sq t

private lemma taylorTwo_add {f g : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0)
    (e : ℝ) : taylorTwo (fun x ↦ f x + g x) e = taylorTwo f e + taylorTwo g e := by
  rw [taylorTwo, taylorTwo, taylorTwo,
    deriv_fun_add (hf.differentiableAt (by decide)) (hg.differentiableAt (by decide)),
    iteratedDeriv_fun_add hf hg]; ring

private lemma taylorTwo_const_mul (c : ℝ) {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) (e : ℝ) :
    taylorTwo (fun x ↦ c * f x) e = c * taylorTwo f e := by
  rw [taylorTwo, taylorTwo, deriv_const_mul c (hf.differentiableAt (by decide)),
    iteratedDeriv_const_mul c hf]; ring

private lemma contDiffAt_const_mul_atom (c : ℝ) (k : ℕ) (α m t : ℝ) :
    ContDiffAt ℝ 2 (fun e ↦ c * fourierAtom k α m t e) 0 :=
  (contDiffAt_const (c := c)).mul (fourierAtom_contDiffAt k α m t)

private lemma cos_sub_eq_neg_sub (a b : ℝ) : Real.cos (a - b) = Real.cos (b - a) := by
  rw [← Real.cos_neg]; congr 1; ring

private lemma v2Potential_eq_atoms (P : BinaryEllipsoids) (G θ₁ θ₂ t : ℝ) {a : ℝ} (ha : a ≠ 0)
    (e : ℝ) :
    v2Potential P G θ₁ θ₂ (rApprox a e t) (fApprox e t) =
      -(G * P.M₂ * P.q₁ / (4 * a ^ 3)) * fourierAtom 3 0 0 t e +
      (-(3 * P.d₁ * G * P.M₂ / (4 * a ^ 3))) * fourierAtom 3 (2 * θ₁) 2 t e +
      (-(G * P.M₁ * P.q₂ / (4 * a ^ 3))) * fourierAtom 3 0 0 t e +
      (-(3 * P.d₂ * G * P.M₁ / (4 * a ^ 3))) * fourierAtom 3 (2 * θ₂) 2 t e := by
  rw [v2Potential_def, rApprox_def]
  simp only [fourierAtom, invPowRadial, cosApprox, radialFactor, zero_mul, sub_zero, Real.cos_zero,
    mul_one]; rw [mul_pow]; field_simp [ha]; ring

/-- **Appendix B $V_2$ verification**: for $a \neq 0$, `v2OrderTwo P G a e θ₁ θ₂ t` is identically
the second-order Taylor polynomial in `e` at `e = 0` of `v2Potential` evaluated along the
order-$e^2$ Keplerian orbit `(rApprox a e t, fApprox e t)`. -/
theorem v2OrderTwo_eq_taylor (P : BinaryEllipsoids) (G : ℝ) {a : ℝ} (ha : a ≠ 0)
    (e θ₁ θ₂ t : ℝ) :
    let V : ℝ → ℝ := fun x ↦ v2Potential P G θ₁ θ₂ (rApprox a x t) (fApprox x t)
    V 0 + deriv V 0 * e + (1 / 2 : ℝ) * iteratedDeriv 2 V 0 * e ^ 2 =
      v2OrderTwo P G a e θ₁ θ₂ t := by
  intro V; change taylorTwo V e = v2OrderTwo P G a e θ₁ θ₂ t
  dsimp only [V]; rw [funext (v2Potential_eq_atoms P G θ₁ θ₂ t ha)]
  have h0 := contDiffAt_const_mul_atom (-(G * P.M₂ * P.q₁ / (4 * a ^ 3))) 3 0 0 t
  have h1 := contDiffAt_const_mul_atom (-(3 * P.d₁ * G * P.M₂ / (4 * a ^ 3))) 3 (2 * θ₁) 2 t
  have h2 := contDiffAt_const_mul_atom (-(G * P.M₁ * P.q₂ / (4 * a ^ 3))) 3 0 0 t
  have h3 := contDiffAt_const_mul_atom (-(3 * P.d₂ * G * P.M₁ / (4 * a ^ 3))) 3 (2 * θ₂) 2 t
  rw [taylorTwo_add ((h0.add h1).add h2) h3, taylorTwo_add (h0.add h1) h2, taylorTwo_add h0 h1,
    taylorTwo_const_mul _ (fourierAtom_contDiffAt 3 0 0 t),
    taylorTwo_const_mul _ (fourierAtom_contDiffAt 3 (2 * θ₁) 2 t),
    taylorTwo_const_mul _ (fourierAtom_contDiffAt 3 0 0 t),
    taylorTwo_const_mul _ (fourierAtom_contDiffAt 3 (2 * θ₂) 2 t)]
  simp only [taylorTwo_fourierAtom, Nat.cast_ofNat, zero_sub, zero_add, zero_mul, sub_zero,
    one_mul, neg_mul, Real.cos_zero, neg_neg, Real.cos_neg]
  rw [v2OrderTwo_def, cos_sub_eq_neg_sub (2 * θ₁) ((2 + 1) * t),
    cos_sub_eq_neg_sub (2 * θ₁) ((2 - 1) * t), cos_sub_eq_neg_sub (2 * θ₁) (2 * t),
    cos_sub_eq_neg_sub (2 * θ₁) ((2 + 2) * t), cos_sub_eq_neg_sub (2 * θ₂) ((2 + 1) * t),
    cos_sub_eq_neg_sub (2 * θ₂) ((2 - 1) * t), cos_sub_eq_neg_sub (2 * θ₂) (2 * t),
    cos_sub_eq_neg_sub (2 * θ₂) ((2 + 2) * t)]
  simp only [show (2 + 1 : ℝ) * t - 2 * θ₁ = 3 * t - 2 * θ₁ by ring,
    show (2 - 1 : ℝ) * t - 2 * θ₁ = t - 2 * θ₁ by ring,
    show (2 + 2 : ℝ) * t - 2 * θ₁ = 4 * t - 2 * θ₁ by ring,
    show (2 + 1 : ℝ) * t - 2 * θ₂ = 3 * t - 2 * θ₂ by ring,
    show (2 - 1 : ℝ) * t - 2 * θ₂ = t - 2 * θ₂ by ring,
    show (2 + 2 : ℝ) * t - 2 * θ₂ = 4 * t - 2 * θ₂ by ring]; ring

private lemma v4Potential_eq_atoms (P : BinaryEllipsoids) (G θ₁ θ₂ t : ℝ) {a : ℝ} (ha : a ≠ 0)
    (e : ℝ) :
    v4Potential P G θ₁ θ₂ (rApprox a e t) (fApprox e t) =
      (-(3 * G / (64 * a ^ 5)) * (12 * P.q₁ * P.q₂ + 15 / 7 * (P.M₂ / P.M₁ * P.d₁ ^ 2 +
        2 * P.M₂ / P.M₁ * P.q₁ ^ 2 + P.M₁ / P.M₂ * P.d₂ ^ 2 + 2 * P.M₁ / P.M₂ * P.q₂ ^ 2))) *
          fourierAtom 5 0 0 t e +
      (-(3 * G / (64 * a ^ 5)) * (P.d₁ * P.M₂ * (20 * P.q₂ / P.M₂ + 100 / 7 * P.q₁ / P.M₁))) *
          fourierAtom 5 (2 * θ₁) 2 t e +
      (-(3 * G / (64 * a ^ 5)) * (P.d₁ * P.M₂ * (25 * P.d₁ / P.M₁))) *
          fourierAtom 5 (4 * θ₁) 4 t e +
      (-(3 * G / (64 * a ^ 5)) * (P.d₂ * P.M₁ * (20 * P.q₁ / P.M₁ + 100 / 7 * P.q₂ / P.M₂))) *
          fourierAtom 5 (2 * θ₂) 2 t e +
      (-(3 * G / (64 * a ^ 5)) * (P.d₂ * P.M₁ * (25 * P.d₂ / P.M₂))) *
          fourierAtom 5 (4 * θ₂) 4 t e +
      (-(3 * G / (64 * a ^ 5)) * (6 * P.d₁ * P.d₂)) *
          fourierAtom 5 (2 * θ₁ - 2 * θ₂) 0 t e +
      (-(3 * G / (64 * a ^ 5)) * (70 * P.d₁ * P.d₂)) *
          fourierAtom 5 (2 * θ₁ + 2 * θ₂) 4 t e := by
  rw [v4Potential_def, rApprox_def]
  simp only [fourierAtom, invPowRadial, cosApprox, radialFactor, zero_mul, sub_zero, Real.cos_zero,
    mul_one]; rw [mul_pow]; field_simp [ha]; ring

private lemma v4_two_taylor_eq (c1 c2 α t e : ℝ) :
    (c1 + c2) * taylorTwo (fourierAtom 5 α 2 t) e = c1 * Real.cos (2 * t - α) +
      c2 * Real.cos (2 * t - α) + (c1 + c2) * (e * (9 / 2 * Real.cos (3 * t - α) +
        1 / 2 * Real.cos (t - α)) + e ^ 2 * (Real.cos (2 * t - α) +
        53 / 4 * Real.cos (4 * t - α) + 3 / 4 * Real.cos α)) := by
  rw [taylorTwo_fourierAtom]; simp only [Nat.cast_ofNat]
  rw [cos_sub_eq_neg_sub α (2 * t), cos_sub_eq_neg_sub α ((2 + 1) * t),
    cos_sub_eq_neg_sub α ((2 - 1) * t), cos_sub_eq_neg_sub α ((2 + 2) * t)]
  simp only [show (2 + 1 : ℝ) * t - α = 3 * t - α by ring,
    show (2 - 1 : ℝ) * t - α = t - α by ring, show (2 + 2 : ℝ) * t - α = 4 * t - α by ring,
    show α - (2 - 2 : ℝ) * t = α by ring]; ring

private lemma v4_four_taylor_eq (c α t e : ℝ) :
    c * taylorTwo (fourierAtom 5 α 4 t) e = c * (Real.cos (4 * t - α) +
      e * (13 / 2 * Real.cos (5 * t - α) - 3 / 2 * Real.cos (3 * t - α)) +
      e ^ 2 * (-11 * Real.cos (4 * t - α) + 51 / 2 * Real.cos (6 * t - α) +
        1 / 2 * Real.cos (2 * t - α))) := by
  rw [taylorTwo_fourierAtom]; simp only [Nat.cast_ofNat]
  rw [cos_sub_eq_neg_sub α (4 * t), cos_sub_eq_neg_sub α ((4 + 1) * t),
    cos_sub_eq_neg_sub α ((4 - 1) * t), cos_sub_eq_neg_sub α ((4 + 2) * t),
    cos_sub_eq_neg_sub α ((4 - 2) * t)]
  simp only [show (4 + 1 : ℝ) * t - α = 5 * t - α by ring,
    show (4 - 1 : ℝ) * t - α = 3 * t - α by ring, show (4 + 2 : ℝ) * t - α = 6 * t - α by ring,
    show (4 - 2 : ℝ) * t - α = 2 * t - α by ring]; ring

private lemma v4_coupled_taylor_eq (P : BinaryEllipsoids) (G a e θ₁ θ₂ t : ℝ) :
    (-(3 * G / (64 * a ^ 5)) * (6 * P.d₁ * P.d₂)) *
        taylorTwo (fourierAtom 5 (2 * θ₁ - 2 * θ₂) 0 t) e +
      (-(3 * G / (64 * a ^ 5)) * (70 * P.d₁ * P.d₂)) *
        taylorTwo (fourierAtom 5 (2 * θ₁ + 2 * θ₂) 4 t) e =
      v4OrderTwoCoupled P G a e θ₁ θ₂ t := by
  rw [v4_four_taylor_eq, taylorTwo_fourierAtom, v4OrderTwoCoupled]
  simp only [Nat.cast_ofNat, zero_mul, sub_zero, zero_add, zero_sub]
  rw [cos_sub_eq_neg_sub (2 * θ₁ - 2 * θ₂) (1 * t), cos_sub_eq_neg_sub (2 * θ₁ - 2 * θ₂) (2 * t)]
  simp only [show 1 * t - (2 * θ₁ - 2 * θ₂) = t - 2 * θ₁ + 2 * θ₂ by ring,
    show 2 * θ₁ - 2 * θ₂ - (-1 : ℝ) * t = t + 2 * θ₁ - 2 * θ₂ by ring,
    show 2 * t - (2 * θ₁ - 2 * θ₂) = 2 * t - 2 * θ₁ + 2 * θ₂ by ring,
    show 2 * θ₁ - 2 * θ₂ - (-2 : ℝ) * t = 2 * t + 2 * θ₁ - 2 * θ₂ by ring,
    show 4 * t - (2 * θ₁ + 2 * θ₂) = 4 * t - 2 * θ₁ - 2 * θ₂ by ring,
    show 5 * t - (2 * θ₁ + 2 * θ₂) = 5 * t - 2 * θ₁ - 2 * θ₂ by ring,
    show 3 * t - (2 * θ₁ + 2 * θ₂) = 3 * t - 2 * θ₁ - 2 * θ₂ by ring,
    show 6 * t - (2 * θ₁ + 2 * θ₂) = 6 * t - 2 * θ₁ - 2 * θ₂ by ring,
    show 2 * t - (2 * θ₁ + 2 * θ₂) = 2 * t - 2 * θ₁ - 2 * θ₂ by ring]; ring

/-- **Appendix B $V_4$ verification**: for $a \neq 0$, `v4OrderTwo P G a e θ₁ θ₂ t` is identically
the second-order Taylor polynomial in `e` at `e = 0` of `v4Potential` evaluated along the
order-$e^2$ Keplerian orbit `(rApprox a e t, fApprox e t)`. -/
theorem v4OrderTwo_eq_taylor (P : BinaryEllipsoids) (G : ℝ) {a : ℝ} (ha : a ≠ 0)
    (e θ₁ θ₂ t : ℝ) :
    let V : ℝ → ℝ := fun x ↦ v4Potential P G θ₁ θ₂ (rApprox a x t) (fApprox x t)
    V 0 + deriv V 0 * e + (1 / 2 : ℝ) * iteratedDeriv 2 V 0 * e ^ 2 =
      v4OrderTwo P G a e θ₁ θ₂ t := by
  intro V; change taylorTwo V e = v4OrderTwo P G a e θ₁ θ₂ t
  dsimp only [V]; rw [funext (v4Potential_eq_atoms P G θ₁ θ₂ t ha)]
  have h0 := contDiffAt_const_mul_atom (-(3 * G / (64 * a ^ 5)) * (12 * P.q₁ * P.q₂ + 15 / 7 *
    (P.M₂ / P.M₁ * P.d₁ ^ 2 + 2 * P.M₂ / P.M₁ * P.q₁ ^ 2 + P.M₁ / P.M₂ * P.d₂ ^ 2 +
      2 * P.M₁ / P.M₂ * P.q₂ ^ 2))) 5 0 0 t
  have h1 := contDiffAt_const_mul_atom (-(3 * G / (64 * a ^ 5)) *
    (P.d₁ * P.M₂ * (20 * P.q₂ / P.M₂ + 100 / 7 * P.q₁ / P.M₁))) 5 (2 * θ₁) 2 t
  have h2 := contDiffAt_const_mul_atom (-(3 * G / (64 * a ^ 5)) *
    (P.d₁ * P.M₂ * (25 * P.d₁ / P.M₁))) 5 (4 * θ₁) 4 t
  have h3 := contDiffAt_const_mul_atom (-(3 * G / (64 * a ^ 5)) *
    (P.d₂ * P.M₁ * (20 * P.q₁ / P.M₁ + 100 / 7 * P.q₂ / P.M₂))) 5 (2 * θ₂) 2 t
  have h4 := contDiffAt_const_mul_atom (-(3 * G / (64 * a ^ 5)) *
    (P.d₂ * P.M₁ * (25 * P.d₂ / P.M₂))) 5 (4 * θ₂) 4 t
  have h5 := contDiffAt_const_mul_atom (-(3 * G / (64 * a ^ 5)) * (6 * P.d₁ * P.d₂))
    5 (2 * θ₁ - 2 * θ₂) 0 t
  have h6 := contDiffAt_const_mul_atom (-(3 * G / (64 * a ^ 5)) * (70 * P.d₁ * P.d₂))
    5 (2 * θ₁ + 2 * θ₂) 4 t
  rw [taylorTwo_add (((((h0.add h1).add h2).add h3).add h4).add h5) h6,
    taylorTwo_add ((((h0.add h1).add h2).add h3).add h4) h5,
    taylorTwo_add (((h0.add h1).add h2).add h3) h4, taylorTwo_add ((h0.add h1).add h2) h3,
    taylorTwo_add (h0.add h1) h2, taylorTwo_add h0 h1,
    taylorTwo_const_mul _ (fourierAtom_contDiffAt 5 0 0 t),
    taylorTwo_const_mul _ (fourierAtom_contDiffAt 5 (2 * θ₁) 2 t),
    taylorTwo_const_mul _ (fourierAtom_contDiffAt 5 (4 * θ₁) 4 t),
    taylorTwo_const_mul _ (fourierAtom_contDiffAt 5 (2 * θ₂) 2 t),
    taylorTwo_const_mul _ (fourierAtom_contDiffAt 5 (4 * θ₂) 4 t),
    taylorTwo_const_mul _ (fourierAtom_contDiffAt 5 (2 * θ₁ - 2 * θ₂) 0 t),
    taylorTwo_const_mul _ (fourierAtom_contDiffAt 5 (2 * θ₁ + 2 * θ₂) 4 t)]
  have hrad : -(3 * G / (64 * a ^ 5)) * (12 * P.q₁ * P.q₂ + 15 / 7 * (P.M₂ / P.M₁ * P.d₁ ^ 2 +
      2 * P.M₂ / P.M₁ * P.q₁ ^ 2 + P.M₁ / P.M₂ * P.d₂ ^ 2 + 2 * P.M₁ / P.M₂ * P.q₂ ^ 2)) *
      taylorTwo (fourierAtom 5 0 0 t) e =
      v4OrderTwoRadialConst P G a e + v4OrderTwoRadialOsc P G a e t := by
    rw [taylorTwo_fourierAtom, v4OrderTwoRadialConst, v4OrderTwoRadialOsc]
    simp only [Nat.cast_ofNat, zero_sub, zero_add, zero_mul, sub_zero, one_mul, neg_mul,
      Real.cos_zero, neg_neg, Real.cos_neg]; field_simp [P.M₁_pos.ne', P.M₂_pos.ne']; ring
  have hp2 : -(3 * G / (64 * a ^ 5)) * (P.d₁ * P.M₂ * (20 * P.q₂ / P.M₂ + 100 / 7 * P.q₁ / P.M₁)) *
      taylorTwo (fourierAtom 5 (2 * θ₁) 2 t) e = v4OrderTwoPrimaryTwo P G a e θ₁ t := by
    rw [show -(3 * G / (64 * a ^ 5)) * (P.d₁ * P.M₂ * (20 * P.q₂ / P.M₂ + 100 / 7 * P.q₁ / P.M₁)) =
        -(75 * P.d₁ * G * P.M₂ * P.q₁ / (112 * a ^ 5 * P.M₁)) +
          -(15 * P.d₁ * G * P.q₂ / (16 * a ^ 5)) by field_simp [P.M₁_pos.ne', P.M₂_pos.ne']; ring,
      v4_two_taylor_eq, v4OrderTwoPrimaryTwo]; ring
  have hs2 : -(3 * G / (64 * a ^ 5)) * (P.d₂ * P.M₁ * (20 * P.q₁ / P.M₁ + 100 / 7 * P.q₂ / P.M₂)) *
      taylorTwo (fourierAtom 5 (2 * θ₂) 2 t) e = v4OrderTwoSecondaryTwo P G a e θ₂ t := by
    rw [show -(3 * G / (64 * a ^ 5)) * (P.d₂ * P.M₁ * (20 * P.q₁ / P.M₁ + 100 / 7 * P.q₂ / P.M₂)) =
        -(15 * P.d₂ * G * P.q₁ / (16 * a ^ 5)) +
          -(75 * P.d₂ * G * P.M₁ * P.q₂ / (112 * a ^ 5 * P.M₂)) by
        field_simp [P.M₁_pos.ne', P.M₂_pos.ne']; ring,
      v4_two_taylor_eq, v4OrderTwoSecondaryTwo]; ring
  have hp4 : -(3 * G / (64 * a ^ 5)) * (P.d₁ * P.M₂ * (25 * P.d₁ / P.M₁)) *
      taylorTwo (fourierAtom 5 (4 * θ₁) 4 t) e = v4OrderTwoPrimaryFour P G a e θ₁ t := by
    rw [v4_four_taylor_eq, v4OrderTwoPrimaryFour]; field_simp [P.M₁_pos.ne']; ring
  have hs4 : -(3 * G / (64 * a ^ 5)) * (P.d₂ * P.M₁ * (25 * P.d₂ / P.M₂)) *
      taylorTwo (fourierAtom 5 (4 * θ₂) 4 t) e = v4OrderTwoSecondaryFour P G a e θ₂ t := by
    rw [v4_four_taylor_eq, v4OrderTwoSecondaryFour]; field_simp [P.M₂_pos.ne']; ring
  rw [hrad, hp2, hp4, hs2, hs4, add_assoc _ (_ * taylorTwo _ e), v4_coupled_taylor_eq,
    v4OrderTwo_def]; ring

/-- **Appendix B $V^{(\chi)}$ verification**: for $a \neq 0$,
`potentialChiOrderTwo P G a e χ θ₁ θ₂ t` is identically the second-order Taylor polynomial in `e`
at `e = 0` of `potentialChi` evaluated along `(rApprox a e t, fApprox e t)`. -/
theorem potentialChiOrderTwo_eq_taylor (P : BinaryEllipsoids) (G : ℝ) {a : ℝ} (ha : a ≠ 0)
    (e χ θ₁ θ₂ t : ℝ) :
    let V : ℝ → ℝ := fun x ↦ potentialChi P G χ θ₁ θ₂ (rApprox a x t) (fApprox x t)
    V 0 + deriv V 0 * e + (1 / 2 : ℝ) * iteratedDeriv 2 V 0 * e ^ 2 =
      potentialChiOrderTwo P G a e χ θ₁ θ₂ t := by
  intro V
  have hc2 : ContDiffAt ℝ 2 (fun x ↦ v2Potential P G θ₁ θ₂ (rApprox a x t) (fApprox x t)) 0 := by
    rw [funext (v2Potential_eq_atoms P G θ₁ θ₂ t ha)]
    exact (((contDiffAt_const_mul_atom _ 3 0 0 t).add (contDiffAt_const_mul_atom _ 3 (2 * θ₁)
      2 t)).add (contDiffAt_const_mul_atom _ 3 0 0 t)).add (contDiffAt_const_mul_atom _ 3
      (2 * θ₂) 2 t)
  have hc4 : ContDiffAt ℝ 2 (fun x ↦ v4Potential P G θ₁ θ₂ (rApprox a x t) (fApprox x t)) 0 := by
    rw [funext (v4Potential_eq_atoms P G θ₁ θ₂ t ha)]
    exact ((((((contDiffAt_const_mul_atom _ 5 0 0 t).add (contDiffAt_const_mul_atom _ 5 (2 * θ₁)
      2 t)).add (contDiffAt_const_mul_atom _ 5 (4 * θ₁) 4 t)).add (contDiffAt_const_mul_atom _ 5
      (2 * θ₂) 2 t)).add (contDiffAt_const_mul_atom _ 5 (4 * θ₂) 4 t)).add
      (contDiffAt_const_mul_atom _ 5 (2 * θ₁ - 2 * θ₂) 0 t)).add
      (contDiffAt_const_mul_atom _ 5 (2 * θ₁ + 2 * θ₂) 4 t)
  change taylorTwo (fun x ↦ v2Potential P G θ₁ θ₂ (rApprox a x t) (fApprox x t) +
      χ * v4Potential P G θ₁ θ₂ (rApprox a x t) (fApprox x t)) e = _
  rw [taylorTwo_add hc2 ((contDiffAt_const (c := χ)).mul hc4), taylorTwo_const_mul χ hc4,
    potentialChiOrderTwo_def]
  exact congrArg₂ (· + χ * ·) (v2OrderTwo_eq_taylor P G ha e θ₁ θ₂ t)
    (v4OrderTwo_eq_taylor P G ha e θ₁ θ₂ t)


end Papers.arxiv_2510_21953

end
