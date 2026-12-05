module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Baki Keskin, "Inverse nodal problems for Dirac differential operators with jump condition",
arXiv:2503.01403 (v1), https://arxiv.org/abs/2503.01403. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import «Papers».arxiv_2503_01403.GaugeAsymptotics

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Principal Asymptotic Terms for the Fundamental Solution (Theorem 1)

Defines the principal $O(1/\mu)$ asymptotic approximations in equations (9)–(12) of Theorem 1
on $[0, \pi / 2]$ and $[\pi / 2, \pi]$ (with the corrected $-\frac{\sigma^- m \cos\theta}{\mu}$
coefficient in equation (12)).

## Main declarations

- `Papers.«arxiv-2503.01403».psi₁LeftAsymp`, `Papers.«arxiv-2503.01403».psi₂LeftAsymp`:
  asymptotic approximations in equations (9)–(10) on $[0, \pi / 2]$.
- `Papers.«arxiv-2503.01403».psi₁RightAsymp`, `Papers.«arxiv-2503.01403».psi₂RightAsymp`:
  asymptotic approximations in equations (11)–(12) on $[\pi / 2, \pi]$.

## Source correspondence

- Equations (9)–(12) in Theorem 1: `main.tex`, lines 211–257.

## Formalization notes

- Equation (12) (`main.tex`, line 248) prints $+\frac{\sigma^- m \sin\theta}{\mu}$ for the fourth
  term of $\psi_2(x, \mu)$ when $x > \pi / 2$, whereas the Volterra expansion of (8) gives
  $-\frac{\sigma^- m \cos\theta}{\mu}$. `psi₂RightAsymp` uses the true coefficient (see
  `README.md#formalization-notes`).
-/

@[expose] public section

open Complex Set

namespace Papers.arxiv_2503_01403

/-- Asymptotic approximation of $\psi_1(x, \mu)$ on $[0, \pi / 2)$ from equation (9). -/
noncomputable def psi₁LeftAsymp (L : DiscontinuousDiracProblem) (μ : ℂ) (x : ℝ) : ℂ :=
  let φ : ℂ := μ * (x : ℂ) - (rho L.V x : ℂ) - (L.θ : ℂ)
  Complex.cos φ +
    ((L.m : ℂ) * (Real.sin L.θ : ℂ) / μ) *
      Complex.sin (μ * (x : ℂ) - (rho L.V x : ℂ)) +
    ((L.m : ℂ) ^ 2 * (x : ℂ) / (2 * μ)) * Complex.sin φ

/-- Asymptotic approximation of $\psi_2(x, \mu)$ on $[0, \pi / 2)$ from equation (10). -/
noncomputable def psi₂LeftAsymp (L : DiscontinuousDiracProblem) (μ : ℂ) (x : ℝ) : ℂ :=
  let φ : ℂ := μ * (x : ℂ) - (rho L.V x : ℂ) - (L.θ : ℂ)
  Complex.sin φ -
    ((L.m : ℂ) * (Real.cos L.θ : ℂ) / μ) *
      Complex.sin (μ * (x : ℂ) - (rho L.V x : ℂ)) -
    ((L.m : ℂ) ^ 2 * (x : ℂ) / (2 * μ)) * Complex.cos φ

/-- Asymptotic approximation of $\psi_1(x, \mu)$ on $(\pi / 2, \pi]$ from equation (11). -/
noncomputable def psi₁RightAsymp (L : DiscontinuousDiracProblem) (μ : ℂ) (x : ℝ) : ℂ :=
  let φ₁ : ℂ := μ * (x : ℂ) - (rho L.V x : ℂ) - (L.θ : ℂ)
  let φ₂ : ℂ := μ * (x : ℂ) - (rho L.V x : ℂ) - μ * (Real.pi : ℂ) +
    2 * (rho L.V (Real.pi / 2) : ℂ) + (L.θ : ℂ)
  (sigmaPlus L.σ : ℂ) * Complex.cos φ₁ +
    (sigmaMinus L.σ : ℂ) * Complex.cos φ₂ +
    ((sigmaPlus L.σ : ℂ) * (L.m : ℂ) * (Real.sin L.θ : ℂ) / μ) *
      Complex.sin (μ * (x : ℂ) - (rho L.V x : ℂ)) -
    ((sigmaMinus L.σ : ℂ) * (L.m : ℂ) * (Real.sin L.θ : ℂ) / μ) *
      Complex.sin (μ * (x : ℂ) - (rho L.V x : ℂ) - μ * (Real.pi : ℂ) +
        2 * (rho L.V (Real.pi / 2) : ℂ)) +
    ((sigmaPlus L.σ : ℂ) * (L.m : ℂ) ^ 2 * (x : ℂ) / (2 * μ)) * Complex.sin φ₁ -
    ((sigmaMinus L.σ : ℂ) * (L.m : ℂ) ^ 2 * ((Real.pi - x : ℝ) : ℂ) / (2 * μ)) *
      Complex.sin φ₂

/-- Asymptotic approximation of $\psi_2(x, \mu)$ on $(\pi / 2, \pi]$ (corrected equation (12),
replacing the misprinted $+\frac{\sigma^- m \sin\theta}{\mu}$ with
$-\frac{\sigma^- m \cos\theta}{\mu}$). -/
noncomputable def psi₂RightAsymp (L : DiscontinuousDiracProblem) (μ : ℂ) (x : ℝ) : ℂ :=
  let φ₁ : ℂ := μ * (x : ℂ) - (rho L.V x : ℂ) - (L.θ : ℂ)
  let φ₂ : ℂ := μ * (x : ℂ) - (rho L.V x : ℂ) - μ * (Real.pi : ℂ) +
    2 * (rho L.V (Real.pi / 2) : ℂ) + (L.θ : ℂ)
  (sigmaPlus L.σ : ℂ) * Complex.sin φ₁ +
    (sigmaMinus L.σ : ℂ) * Complex.sin φ₂ -
    ((sigmaPlus L.σ : ℂ) * (L.m : ℂ) * (Real.cos L.θ : ℂ) / μ) *
      Complex.sin (μ * (x : ℂ) - (rho L.V x : ℂ)) -
    ((sigmaMinus L.σ : ℂ) * (L.m : ℂ) * (Real.cos L.θ : ℂ) / μ) *
      Complex.sin (μ * (x : ℂ) - (rho L.V x : ℂ) - μ * (Real.pi : ℂ) +
        2 * (rho L.V (Real.pi / 2) : ℂ)) -
    ((sigmaPlus L.σ : ℂ) * (L.m : ℂ) ^ 2 * (x : ℂ) / (2 * μ)) * Complex.cos φ₁ +
    ((sigmaMinus L.σ : ℂ) * (L.m : ℂ) ^ 2 * ((Real.pi - x : ℝ) : ℂ) / (2 * μ)) *
      Complex.cos φ₂

end Papers.arxiv_2503_01403
