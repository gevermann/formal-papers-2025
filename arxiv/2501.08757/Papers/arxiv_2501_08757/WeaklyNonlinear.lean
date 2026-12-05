

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fasma Diele, Andrew L. Krause, Deborah
   Lacitignola, Carmela Marangi, Angela Monti, Edgardo Villar-Sepúlveda, "Transient Instability
   and Patterns of Reactivity in Diffusive-Chemotaxis Soil Carbon Dynamics", arXiv:2501.08757,
   https://arxiv.org/abs/2501.08757, DOI: https://doi.org/10.1007/s11538-025-01543-w. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08757.MomosModel

import TauCeti.Analysis.Calculus.Gradient

/-!
# Weakly Nonlinear 1D Stuart–Landau Analysis and 2D Benchmark Regime

This module formalizes the one-dimensional weakly nonlinear reduction along the critical Turing
bifurcation curve of Section `\label{Sec_continuation}`, the exact cubic Stuart–Landau
coefficient classification on the MOMOS benchmark family, the benchmark Case 1 subcritical reactive
regime `(q, β) = (0.0433, 0.806)` of Section `\label{Sec_patterns}`, and exact two-dimensional
cosine heterogeneity evaluation.

## Main declarations

- `Papers.arxiv_2501_08757.ChemotaxisPDE.pdeRhsU1D`,
  `Papers.arxiv_2501_08757.ChemotaxisPDE.pdeRhsV1D`,
  `Papers.arxiv_2501_08757.MomosParameters.pdeRhsU1D_toChemotaxisPDE_eq`,
  `Papers.arxiv_2501_08757.MomosParameters.pdeRhsV1D_toChemotaxisPDE_eq`.
- `Papers.arxiv_2501_08757.twoHarmonicCos`,
  `Papers.arxiv_2501_08757.hasDerivAt_twoHarmonicCos`,
  `Papers.arxiv_2501_08757.hasDerivAt_deriv_twoHarmonicCos`,
  `Papers.arxiv_2501_08757.hasDerivAt_twoHarmonicCos_flux`,
  `Papers.arxiv_2501_08757.MomosParameters.pdeRhsU1D_twoHarmonicCos`,
  `Papers.arxiv_2501_08757.MomosParameters.pdeRhsV1D_twoHarmonicCos`.
- `Papers.arxiv_2501_08757.MomosParameters.critWavenumberSq`,
  `Papers.arxiv_2501_08757.MomosParameters.critWavenumberSq_pos`,
  `Papers.arxiv_2501_08757.MomosParameters.dispersionPoly_withBeta_critBeta_critWavenumberSq`,
  `Papers.arxiv_2501_08757.MomosParameters.critWavenumberSq_eq_dispersionVertex`,
  `Papers.arxiv_2501_08757.MomosParameters.critRightNullVec`,
  `Papers.arxiv_2501_08757.MomosParameters.critLeftNullVec`,
  `Papers.arxiv_2501_08757.MomosParameters.critLeftNullVec_zero_pos`,
  `Papers.arxiv_2501_08757.MomosParameters.critLeftNullVec_dot_critRightNullVec`,
  `Papers.arxiv_2501_08757.MomosParameters.modeJacobian_crit_mulVec_critRightNullVec`,
  `Papers.arxiv_2501_08757.MomosParameters.modeJacobian_crit_transpose_mulVec_critLeftNullVec`,
  `MomosParameters.dispersionPoly_withBeta_critBeta_four_mul_critWavenumberSq`,
  `Papers.arxiv_2501_08757.MomosParameters.det_modeJacobian_four_critWavenumberSq_pos`,
  `Papers.arxiv_2501_08757.MomosParameters.secondHarmonicZero`,
  `Papers.arxiv_2501_08757.MomosParameters.secondHarmonicTwo`,
  `Papers.arxiv_2501_08757.MomosParameters.modeJacobian_zero_mulVec_secondHarmonicZero`,
  `Papers.arxiv_2501_08757.MomosParameters.modeJacobian_four_mulVec_secondHarmonicTwo`,
  `Papers.arxiv_2501_08757.MomosParameters.stuartLandauC1Slope`,
  `Papers.arxiv_2501_08757.MomosParameters.stuartLandauC1Slope_pos`,
  `Papers.arxiv_2501_08757.MomosParameters.stuartLandauC3`,
  `Papers.arxiv_2501_08757.MomosParameters.pdeRhs1D_stuartLandau_expansion`.
- `Papers.arxiv_2501_08757.MomosParameters.critWavenumberSq_sq_momosBenchmark`,
  `Papers.arxiv_2501_08757.MomosParameters.q_eq_momosBenchmark_critWavenumberSq`,
  `Papers.arxiv_2501_08757.MomosParameters.stuartLandauC3_momosBenchmark_eq`,
  `Papers.arxiv_2501_08757.MomosParameters.stuartLandauC3_momosBenchmark_neg`,
  `Papers.arxiv_2501_08757.MomosParameters.stuartLandauC3_momosBenchmark_neg_0196639`,
  `Papers.arxiv_2501_08757.MomosParameters.stuartLandauC3_momosBenchmark_neg_0433`,
  `Papers.arxiv_2501_08757.MomosParameters.stuartLandauC3_momosBenchmark_pos`,
  `Papers.arxiv_2501_08757.MomosParameters.stuartLandauC3_momosBenchmark_eval_9_800000`.
- `Papers.arxiv_2501_08757.momosBenchmark_subcritical_reactive_regime`,
  `Papers.arxiv_2501_08757.heterogeneity2D_cos_eq`,
  `Papers.arxiv_2501_08757.heterogeneity2D_cos_pos`.

## Source correspondence

- `main_arxiv.tex`:
  - Section `\label{Sec_continuation}` (lines 926–930): `ChemotaxisPDE.pdeRhsU1D`,
    `ChemotaxisPDE.pdeRhsV1D`, `twoHarmonicCos`, `MomosParameters.pdeRhsU1D_twoHarmonicCos`,
    `MomosParameters.pdeRhsV1D_twoHarmonicCos`, `MomosParameters.critWavenumberSq`,
    `MomosParameters.critRightNullVec`, `MomosParameters.critLeftNullVec`,
    `MomosParameters.secondHarmonicZero`, `MomosParameters.secondHarmonicTwo`,
    `MomosParameters.stuartLandauC1Slope`, `MomosParameters.stuartLandauC3`,
    `MomosParameters.pdeRhs1D_stuartLandau_expansion`, and the benchmark sign classification
    `stuartLandauC3_momosBenchmark_eq`, `stuartLandauC3_momosBenchmark_neg`,
    `stuartLandauC3_momosBenchmark_pos`, `stuartLandauC3_momosBenchmark_eval_9_800000`.
  - Section `\label{Sec_patterns}` (lines 614–619, 644, 658–660):
    `momosBenchmark_subcritical_reactive_regime`, `heterogeneity2D_cos_eq`,
    `heterogeneity2D_cos_pos`.
-/

@[expose] public section

noncomputable section

open InnerProductSpace Matrix Set MeasureTheory
open scoped InnerProductSpace Topology Gradient Interval

namespace Papers.arxiv_2501_08757

/-! ### 1. 1D Diffusive-Chemotaxis PDE and Two-Harmonic Trigonometric Evaluation -/

namespace ChemotaxisPDE

/-- One-dimensional right-hand side of the `u`-PDE `D_u u'' - β (ℓ(u) v')' + f(u, v)`. -/
def pdeRhsU1D (P : ChemotaxisPDE) (u v : ℝ → ℝ) (x : ℝ) : ℝ :=
  P.Du * deriv (deriv u) x - P.beta * deriv (fun y ↦ P.ell (u y) * deriv v y) x +
    P.f (u x) (v x)

theorem pdeRhsU1D_def (P : ChemotaxisPDE) (u v : ℝ → ℝ) (x : ℝ) :
    P.pdeRhsU1D u v x =
      P.Du * deriv (deriv u) x - P.beta * deriv (fun y ↦ P.ell (u y) * deriv v y) x +
        P.f (u x) (v x) := by rfl

/-- One-dimensional right-hand side of the `v`-PDE `D_v v'' + g(u, v)`. -/
def pdeRhsV1D (P : ChemotaxisPDE) (u v : ℝ → ℝ) (x : ℝ) : ℝ :=
  P.Dv * deriv (deriv v) x + P.g (u x) (v x)

theorem pdeRhsV1D_def (P : ChemotaxisPDE) (u v : ℝ → ℝ) (x : ℝ) :
    P.pdeRhsV1D u v x = P.Dv * deriv (deriv v) x + P.g (u x) (v x) := by rfl

end ChemotaxisPDE

namespace MomosParameters

/-- Explicit 1D `u`-PDE right-hand side for the MOMOS model. -/
theorem pdeRhsU1D_toChemotaxisPDE_eq (M : MomosParameters) (u v : ℝ → ℝ) (x : ℝ) :
    M.toChemotaxisPDE.pdeRhsU1D u v x =
      M.Du * deriv (deriv u) x - M.beta * deriv (fun y ↦ u y * deriv v y) x -
        M.k1 * u x - M.q * (u x) ^ 2 + M.k2 * v x := by
  rw [ChemotaxisPDE.pdeRhsU1D_def, toChemotaxisPDE_Du, toChemotaxisPDE_beta, toChemotaxisPDE_f]
  have hell : (fun y ↦ M.toChemotaxisPDE.ell (u y) * deriv v y) = fun y ↦ u y * deriv v y := by
    ext y; rw [toChemotaxisPDE_ell]
  rw [hell]
  ring

/-- Explicit 1D `v`-PDE right-hand side for the MOMOS model. -/
theorem pdeRhsV1D_toChemotaxisPDE_eq (M : MomosParameters) (u v : ℝ → ℝ) (x : ℝ) :
    M.toChemotaxisPDE.pdeRhsV1D u v x =
      M.Dv * deriv (deriv v) x + M.k1 * u x - M.k2 * v x + M.c := by
  rw [ChemotaxisPDE.pdeRhsV1D_def, toChemotaxisPDE_Dv, toChemotaxisPDE_g]
  ring

end MomosParameters

/-- Two-harmonic cosine profile `c₀ + c₁ cos(k x) + c₂ cos(2 k x)`. -/
def twoHarmonicCos (c₀ c₁ c₂ k x : ℝ) : ℝ :=
  c₀ + c₁ * Real.cos (k * x) + c₂ * Real.cos (2 * k * x)

theorem twoHarmonicCos_def (c₀ c₁ c₂ k x : ℝ) :
    twoHarmonicCos c₀ c₁ c₂ k x = c₀ + c₁ * Real.cos (k * x) + c₂ * Real.cos (2 * k * x) := by
  rfl

private lemma hasDerivAt_cos_mul (a k x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ a * Real.cos (k * y)) (-(a * k) * Real.sin (k * x)) x :=
  (((Real.hasDerivAt_cos (k * x)).comp x
    (by simpa using (hasDerivAt_id x).const_mul k)).const_mul a).congr_deriv (by ring)

private lemma hasDerivAt_sin_mul (a k x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ a * Real.sin (k * y)) (a * k * Real.cos (k * x)) x :=
  (((Real.hasDerivAt_sin (k * x)).comp x
    (by simpa using (hasDerivAt_id x).const_mul k)).const_mul a).congr_deriv (by ring)

/-- First derivative of a two-harmonic cosine profile via `HasDerivAt`. -/
theorem hasDerivAt_twoHarmonicCos (c₀ c₁ c₂ k x : ℝ) :
    HasDerivAt (twoHarmonicCos c₀ c₁ c₂ k)
      (-(c₁ * k) * Real.sin (k * x) - 2 * c₂ * k * Real.sin (2 * k * x)) x := by
  have hfn : twoHarmonicCos c₀ c₁ c₂ k =
      fun y ↦ c₀ + c₁ * Real.cos (k * y) + c₂ * Real.cos ((2 * k) * y) := by
    ext y; rw [twoHarmonicCos_def, mul_assoc]
  rw [hfn]
  exact (((hasDerivAt_const x c₀).add (hasDerivAt_cos_mul c₁ k x)).add
    (hasDerivAt_cos_mul c₂ (2 * k) x)).congr_deriv (by ring)

/-- Pointwise formula for `deriv (twoHarmonicCos c₀ c₁ c₂ k) x`. -/
theorem deriv_twoHarmonicCos (c₀ c₁ c₂ k x : ℝ) :
    deriv (twoHarmonicCos c₀ c₁ c₂ k) x =
      -(c₁ * k) * Real.sin (k * x) - 2 * c₂ * k * Real.sin (2 * k * x) :=
  (hasDerivAt_twoHarmonicCos c₀ c₁ c₂ k x).deriv

/-- Function-level formula for `deriv (twoHarmonicCos c₀ c₁ c₂ k)`. -/
theorem deriv_twoHarmonicCos_eq (c₀ c₁ c₂ k : ℝ) :
    deriv (twoHarmonicCos c₀ c₁ c₂ k) =
      fun x ↦ -(c₁ * k) * Real.sin (k * x) - 2 * c₂ * k * Real.sin (2 * k * x) :=
  funext (deriv_twoHarmonicCos c₀ c₁ c₂ k)

/-- Second derivative of a two-harmonic cosine profile via `HasDerivAt`. -/
theorem hasDerivAt_deriv_twoHarmonicCos (c₀ c₁ c₂ k x : ℝ) :
    HasDerivAt (deriv (twoHarmonicCos c₀ c₁ c₂ k))
      (-k ^ 2 * (c₁ * Real.cos (k * x) + 4 * c₂ * Real.cos (2 * k * x))) x := by
  rw [deriv_twoHarmonicCos_eq]
  have hfn : (fun y : ℝ ↦ -(c₁ * k) * Real.sin (k * y) - 2 * c₂ * k * Real.sin (2 * k * y)) =
      fun y ↦ -(c₁ * k) * Real.sin (k * y) - (2 * c₂ * k) * Real.sin ((2 * k) * y) := by
    ext y; ring_nf
  rw [hfn]
  exact ((hasDerivAt_sin_mul (-(c₁ * k)) k x).sub
    (hasDerivAt_sin_mul (2 * c₂ * k) (2 * k) x)).congr_deriv (by ring)

/-- Pointwise formula for `deriv (deriv (twoHarmonicCos c₀ c₁ c₂ k)) x`. -/
theorem deriv_deriv_twoHarmonicCos (c₀ c₁ c₂ k x : ℝ) :
    deriv (deriv (twoHarmonicCos c₀ c₁ c₂ k)) x =
      -k ^ 2 * (c₁ * Real.cos (k * x) + 4 * c₂ * Real.cos (2 * k * x)) :=
  (hasDerivAt_deriv_twoHarmonicCos c₀ c₁ c₂ k x).deriv

private lemma sin_sq_eq (θ : ℝ) : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
  linear_combination Real.sin_sq_add_cos_sq θ

private lemma cos_three_mul (θ : ℝ) : Real.cos (3 * θ) = 4 * Real.cos θ ^ 3 - 3 * Real.cos θ := by
  rw [show 3 * θ = 2 * θ + θ by ring, Real.cos_add, Real.cos_two_mul, Real.sin_two_mul,
    show (2 * Real.cos θ ^ 2 - 1) * Real.cos θ - 2 * Real.sin θ * Real.cos θ * Real.sin θ =
      (2 * Real.cos θ ^ 2 - 1) * Real.cos θ - 2 * Real.cos θ * Real.sin θ ^ 2 by ring, sin_sq_eq]
  ring

private lemma cos_four_mul (θ : ℝ) :
    Real.cos (4 * θ) = 8 * Real.cos θ ^ 4 - 8 * Real.cos θ ^ 2 + 1 := by
  rw [show 4 * θ = 2 * (2 * θ) by ring, Real.cos_two_mul, Real.cos_two_mul]
  ring

/-- Exact derivative of the chemotactic flux `u * v'` for two-harmonic cosine profiles, expressed
as a sum over `cos(k x), cos(2 k x), cos(3 k x), cos(4 k x)`. -/
theorem hasDerivAt_twoHarmonicCos_flux (a₀ a₁ a₂ b₀ b₁ b₂ k x : ℝ) :
    HasDerivAt
      (fun y ↦ twoHarmonicCos a₀ a₁ a₂ k y * deriv (twoHarmonicCos b₀ b₁ b₂ k) y)
      (k ^ 2 *
        ((-a₀ * b₁ - a₁ * b₂ + a₂ * b₁ / 2) * Real.cos (k * x) +
          (-4 * a₀ * b₂ - a₁ * b₁) * Real.cos (2 * k * x) +
          (-3 * a₁ * b₂ - 3 / 2 * a₂ * b₁) * Real.cos (3 * k * x) +
          (-4 * a₂ * b₂) * Real.cos (4 * k * x))) x := by
  refine ((hasDerivAt_twoHarmonicCos a₀ a₁ a₂ k x).mul
    (hasDerivAt_deriv_twoHarmonicCos b₀ b₁ b₂ k x)).congr_deriv ?_
  rw [twoHarmonicCos_def, deriv_twoHarmonicCos, show 2 * k * x = 2 * (k * x) by ring,
    show 3 * k * x = 3 * (k * x) by ring, show 4 * k * x = 4 * (k * x) by ring,
    Real.sin_two_mul, Real.cos_two_mul, cos_three_mul, cos_four_mul]
  calc (-(a₁ * k) * Real.sin (k * x) - 2 * a₂ * k * (2 * Real.sin (k * x) * Real.cos (k * x))) *
        (-(b₁ * k) * Real.sin (k * x) - 2 * b₂ * k * (2 * Real.sin (k * x) * Real.cos (k * x))) +
        (a₀ + a₁ * Real.cos (k * x) + a₂ * (2 * Real.cos (k * x) ^ 2 - 1)) *
          (-k ^ 2 * (b₁ * Real.cos (k * x) + 4 * b₂ * (2 * Real.cos (k * x) ^ 2 - 1)))
    _ = k ^ 2 * Real.sin (k * x) ^ 2 *
          (a₁ + 4 * a₂ * Real.cos (k * x)) * (b₁ + 4 * b₂ * Real.cos (k * x)) +
        (a₀ + a₁ * Real.cos (k * x) + a₂ * (2 * Real.cos (k * x) ^ 2 - 1)) *
          (-k ^ 2 * (b₁ * Real.cos (k * x) + 4 * b₂ * (2 * Real.cos (k * x) ^ 2 - 1))) := by ring
    _ = k ^ 2 * (1 - Real.cos (k * x) ^ 2) *
          (a₁ + 4 * a₂ * Real.cos (k * x)) * (b₁ + 4 * b₂ * Real.cos (k * x)) +
        (a₀ + a₁ * Real.cos (k * x) + a₂ * (2 * Real.cos (k * x) ^ 2 - 1)) *
          (-k ^ 2 * (b₁ * Real.cos (k * x) + 4 * b₂ * (2 * Real.cos (k * x) ^ 2 - 1))) := by
        rw [sin_sq_eq]
    _ = _ := by ring

/-- Pointwise derivative of the chemotactic flux `u * v'` for two-harmonic cosine profiles. -/
theorem deriv_twoHarmonicCos_flux (a₀ a₁ a₂ b₀ b₁ b₂ k x : ℝ) :
    deriv (fun y ↦ twoHarmonicCos a₀ a₁ a₂ k y * deriv (twoHarmonicCos b₀ b₁ b₂ k) y) x =
      k ^ 2 *
        ((-a₀ * b₁ - a₁ * b₂ + a₂ * b₁ / 2) * Real.cos (k * x) +
          (-4 * a₀ * b₂ - a₁ * b₁) * Real.cos (2 * k * x) +
          (-3 * a₁ * b₂ - 3 / 2 * a₂ * b₁) * Real.cos (3 * k * x) +
          (-4 * a₂ * b₂) * Real.cos (4 * k * x)) :=
  (hasDerivAt_twoHarmonicCos_flux a₀ a₁ a₂ b₀ b₁ b₂ k x).deriv

/-- Exact Fourier cosine expansion of `(twoHarmonicCos a₀ a₁ a₂ k x) ^ 2`. -/
theorem twoHarmonicCos_sq_eq (a₀ a₁ a₂ k x : ℝ) :
    (twoHarmonicCos a₀ a₁ a₂ k x) ^ 2 =
      (a₀ ^ 2 + a₁ ^ 2 / 2 + a₂ ^ 2 / 2) +
        (2 * a₀ * a₁ + a₁ * a₂) * Real.cos (k * x) +
        (2 * a₀ * a₂ + a₁ ^ 2 / 2) * Real.cos (2 * k * x) +
        (a₁ * a₂) * Real.cos (3 * k * x) +
        (a₂ ^ 2 / 2) * Real.cos (4 * k * x) := by
  rw [twoHarmonicCos_def]
  rw [show 2 * k * x = 2 * (k * x) by ring, show 3 * k * x = 3 * (k * x) by ring,
    show 4 * k * x = 4 * (k * x) by ring]
  rw [Real.cos_two_mul, cos_three_mul, cos_four_mul]
  ring

namespace MomosParameters

/-- Exact evaluation of the 1D `u`-PDE right-hand side on two-harmonic cosine profiles as an
explicit sum over `1, cos(k x), cos(2 k x), cos(3 k x), cos(4 k x)`. -/
theorem pdeRhsU1D_twoHarmonicCos (M : MomosParameters) (a₀ a₁ a₂ b₀ b₁ b₂ k x : ℝ) :
    M.toChemotaxisPDE.pdeRhsU1D
        (twoHarmonicCos a₀ a₁ a₂ k) (twoHarmonicCos b₀ b₁ b₂ k) x =
      (-M.k1 * a₀ - M.q * (a₀ ^ 2 + a₁ ^ 2 / 2 + a₂ ^ 2 / 2) + M.k2 * b₀) +
        (-k ^ 2 * M.Du * a₁ + k ^ 2 * M.beta * (a₀ * b₁ + a₁ * b₂ - a₂ * b₁ / 2) -
          M.k1 * a₁ - M.q * (2 * a₀ * a₁ + a₁ * a₂) + M.k2 * b₁) * Real.cos (k * x) +
        (-4 * k ^ 2 * M.Du * a₂ + k ^ 2 * M.beta * (4 * a₀ * b₂ + a₁ * b₁) -
          M.k1 * a₂ - M.q * (2 * a₀ * a₂ + a₁ ^ 2 / 2) + M.k2 * b₂) * Real.cos (2 * k * x) +
        (k ^ 2 * M.beta * (3 * a₁ * b₂ + 3 / 2 * a₂ * b₁) - M.q * a₁ * a₂) *
          Real.cos (3 * k * x) +
        (4 * k ^ 2 * M.beta * a₂ * b₂ - M.q / 2 * a₂ ^ 2) * Real.cos (4 * k * x) := by
  rw [pdeRhsU1D_toChemotaxisPDE_eq, deriv_deriv_twoHarmonicCos, deriv_twoHarmonicCos_flux,
    twoHarmonicCos_sq_eq, twoHarmonicCos_def, twoHarmonicCos_def]
  ring

/-- Exact evaluation of the 1D `v`-PDE right-hand side on two-harmonic cosine profiles as an
explicit sum over `1, cos(k x), cos(2 k x)` (with zero `cos(3 k x)` and `cos(4 k x)` modes). -/
theorem pdeRhsV1D_twoHarmonicCos (M : MomosParameters) (a₀ a₁ a₂ b₀ b₁ b₂ k x : ℝ) :
    M.toChemotaxisPDE.pdeRhsV1D
        (twoHarmonicCos a₀ a₁ a₂ k) (twoHarmonicCos b₀ b₁ b₂ k) x =
      (M.k1 * a₀ - M.k2 * b₀ + M.c) +
        (-k ^ 2 * M.Dv * b₁ + M.k1 * a₁ - M.k2 * b₁) * Real.cos (k * x) +
        (-4 * k ^ 2 * M.Dv * b₂ + M.k1 * a₂ - M.k2 * b₂) * Real.cos (2 * k * x) := by
  rw [pdeRhsV1D_toChemotaxisPDE_eq, deriv_deriv_twoHarmonicCos, twoHarmonicCos_def,
    twoHarmonicCos_def]
  ring

end MomosParameters

/-! ### 2. Critical Bifurcation Mode and 1D Stuart–Landau Cubic Coefficient -/

namespace MomosParameters

/-- Critical Turing squared wavenumber `k_c² = √(2 k₂ √(c q) / (D_u D_v))` at `β = β_c`. -/
def critWavenumberSq (M : MomosParameters) : ℝ :=
  Real.sqrt (2 * M.k2 * Real.sqrt (M.c * M.q) / (M.Du * M.Dv))

theorem critWavenumberSq_def (M : MomosParameters) :
    M.critWavenumberSq = Real.sqrt (2 * M.k2 * Real.sqrt (M.c * M.q) / (M.Du * M.Dv)) := by rfl

/-- Nonnegativity of `critWavenumberSq`. -/
theorem critWavenumberSq_nonneg (M : MomosParameters) : 0 ≤ M.critWavenumberSq :=
  Real.sqrt_nonneg _

/-- Positivity of `critWavenumberSq` under positive kinetics. -/
theorem critWavenumberSq_pos {M : MomosParameters} (h : M.HasPosKinetics) :
    0 < M.critWavenumberSq := by
  obtain ⟨hDu, hDv, _, hk2, hq, hc⟩ := (hasPosKinetics_iff).mp h
  rw [critWavenumberSq_def]; positivity

/-- Squared critical wavenumber formula `k_c⁴ = 2 k₂ √(c q) / (D_u D_v)` under positive kinetics. -/
theorem critWavenumberSq_sq {M : MomosParameters} (h : M.HasPosKinetics) :
    M.critWavenumberSq ^ 2 = 2 * M.k2 * Real.sqrt (M.c * M.q) / (M.Du * M.Dv) := by
  obtain ⟨hDu, hDv, _, hk2, hq, hc⟩ := (hasPosKinetics_iff).mp h
  rw [critWavenumberSq_def]; exact Real.sq_sqrt (by positivity)

private lemma posEquilibU_withBeta (M : MomosParameters) (β : ℝ) :
    (M.withBeta β).posEquilibU = M.posEquilibU := by
  rw [posEquilibU_def, posEquilibU_def, withBeta_c, withBeta_q]

private lemma posEquilibV_withBeta (M : MomosParameters) (β : ℝ) :
    (M.withBeta β).posEquilibV = M.posEquilibV := by
  rw [posEquilibV_def, posEquilibV_def, withBeta_k1, withBeta_k2, withBeta_c, withBeta_q]

private lemma reactJacobian_withBeta_posEquilib {M : MomosParameters} (h : M.HasPosKinetics)
    (β : ℝ) :
    (M.withBeta β).toChemotaxisPDE.reactJacobian M.posEquilibU M.posEquilibV =
      M.toChemotaxisPDE.reactJacobian M.posEquilibU M.posEquilibV := by
  have h1 := reactJacobian_posEquilib_eq (hasPosKinetics_withBeta h β)
  rw [posEquilibU_withBeta, posEquilibV_withBeta, withBeta_k1, withBeta_k2, withBeta_c,
    withBeta_q] at h1
  rw [h1, reactJacobian_posEquilib_eq h]

private lemma dispersion_linCoeff_withBeta_critBeta {M : MomosParameters} (h : M.HasPosKinetics) :
    (M.withBeta M.critBeta).toChemotaxisPDE.dispersionA M.posEquilibU M.posEquilibV +
        (M.withBeta M.critBeta).toChemotaxisPDE.beta *
          ((M.withBeta M.critBeta).toChemotaxisPDE.reactJacobian
            M.posEquilibU M.posEquilibV 1 0) *
          (M.withBeta M.critBeta).toChemotaxisPDE.ell M.posEquilibU =
      2 * M.Du * M.Dv * M.critWavenumberSq := by
  obtain ⟨hDu, hDv, _, hk2, hq, hc⟩ := (hasPosKinetics_iff).mp h
  have hw := hasPosKinetics_withBeta h M.critBeta
  have htm := turingMargin_eq hw
  rw [posEquilibU_withBeta, posEquilibV_withBeta, withBeta_beta,
    show (M.withBeta M.critBeta).critBeta = M.critBeta by
      rw [critBeta_def, critBeta_def, withBeta_Du, withBeta_Dv, withBeta_k1, withBeta_k2,
        withBeta_q, withBeta_c],
    sub_self, mul_zero, sub_eq_zero] at htm
  rw [htm, toChemotaxisPDE_Du, toChemotaxisPDE_Dv, withBeta_Du, withBeta_Dv,
    reactJacobian_withBeta_posEquilib h, det_reactJacobian_posEquilib h, critWavenumberSq_def]
  have hsq : Real.sqrt (M.Du * M.Dv * (2 * M.k2 * Real.sqrt (M.c * M.q))) =
      M.Du * M.Dv * Real.sqrt (2 * M.k2 * Real.sqrt (M.c * M.q) / (M.Du * M.Dv)) := by
    have hnn : 0 ≤ M.Du * M.Dv := (mul_pos hDu hDv).le
    calc Real.sqrt (M.Du * M.Dv * (2 * M.k2 * Real.sqrt (M.c * M.q)))
      _ = Real.sqrt ((M.Du * M.Dv) ^ 2 * (2 * M.k2 * Real.sqrt (M.c * M.q) / (M.Du * M.Dv))) := by
          congr 1; field_simp [hDu.ne', hDv.ne']
      _ = M.Du * M.Dv * Real.sqrt (2 * M.k2 * Real.sqrt (M.c * M.q) / (M.Du * M.Dv)) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnn]
  rw [hsq]
  ring

/-- At `β = β_c`, the critical squared wavenumber `M.critWavenumberSq` coincides with the
parabola vertex `dispersionVertex`. -/
theorem critWavenumberSq_eq_dispersionVertex {M : MomosParameters} (h : M.HasPosKinetics) :
    M.critWavenumberSq =
      (M.withBeta M.critBeta).toChemotaxisPDE.dispersionVertex M.posEquilibU M.posEquilibV := by
  obtain ⟨hDu, hDv, _, _, _, _⟩ := (hasPosKinetics_iff).mp h
  rw [ChemotaxisPDE.dispersionVertex_def, dispersion_linCoeff_withBeta_critBeta h,
    toChemotaxisPDE_Du, toChemotaxisPDE_Dv, withBeta_Du, withBeta_Dv]
  field_simp [hDu.ne', hDv.ne']

/-- At `β = β_c`, the dispersion polynomial vanishes at `k² = M.critWavenumberSq`. -/
theorem dispersionPoly_withBeta_critBeta_critWavenumberSq {M : MomosParameters}
    (h : M.HasPosKinetics) :
    (M.withBeta M.critBeta).toChemotaxisPDE.dispersionPoly M.posEquilibU M.posEquilibV
      M.critWavenumberSq = 0 := by
  obtain ⟨hDu, hDv, _, _, _, _⟩ := (hasPosKinetics_iff).mp h
  rw [ChemotaxisPDE.dispersionPoly_def, dispersion_linCoeff_withBeta_critBeta h,
    toChemotaxisPDE_Du, toChemotaxisPDE_Dv, withBeta_Du, withBeta_Dv,
    reactJacobian_withBeta_posEquilib h, det_reactJacobian_posEquilib h]
  have hsq : M.Du * M.Dv * M.critWavenumberSq ^ 2 = 2 * M.k2 * Real.sqrt (M.c * M.q) := by
    rw [critWavenumberSq_sq h]
    field_simp [hDu.ne', hDv.ne']
  linear_combination -hsq

/-- Critical right null vector `ϕ = [1, k₁ / (k₂ + k_c² D_v)]` of `J(k_c²)` at `β = β_c`. -/
def critRightNullVec (M : MomosParameters) : Fin 2 → ℝ :=
  ![1, M.k1 / (M.k2 + M.critWavenumberSq * M.Dv)]

theorem critRightNullVec_def (M : MomosParameters) :
    M.critRightNullVec = ![1, M.k1 / (M.k2 + M.critWavenumberSq * M.Dv)] := by rfl

@[simp, grind =]
theorem critRightNullVec_zero (M : MomosParameters) : M.critRightNullVec 0 = 1 := by rfl

@[simp, grind =]
theorem critRightNullVec_one (M : MomosParameters) :
    M.critRightNullVec 1 = M.k1 / (M.k2 + M.critWavenumberSq * M.Dv) := by rfl

/-- Critical left null vector `ψ` of `J(k_c²)` at `β = β_c`, normalized by `ψ ⬝ᵥ ϕ = 1`. -/
def critLeftNullVec (M : MomosParameters) : Fin 2 → ℝ :=
  let den := M.k1 + M.k2 + 2 * Real.sqrt (M.c * M.q) + M.critWavenumberSq * (M.Du + M.Dv)
  let psi0 := (M.k2 + M.critWavenumberSq * M.Dv) / den
  ![psi0, (M.k1 + 2 * Real.sqrt (M.c * M.q) + M.critWavenumberSq * M.Du) / M.k1 * psi0]

theorem critLeftNullVec_def (M : MomosParameters) :
    M.critLeftNullVec =
      ![(M.k2 + M.critWavenumberSq * M.Dv) /
          (M.k1 + M.k2 + 2 * Real.sqrt (M.c * M.q) + M.critWavenumberSq * (M.Du + M.Dv)),
        (M.k1 + 2 * Real.sqrt (M.c * M.q) + M.critWavenumberSq * M.Du) / M.k1 *
          ((M.k2 + M.critWavenumberSq * M.Dv) /
            (M.k1 + M.k2 + 2 * Real.sqrt (M.c * M.q) + M.critWavenumberSq * (M.Du + M.Dv)))] := rfl

@[simp, grind =]
theorem critLeftNullVec_zero (M : MomosParameters) :
    M.critLeftNullVec 0 =
      (M.k2 + M.critWavenumberSq * M.Dv) /
        (M.k1 + M.k2 + 2 * Real.sqrt (M.c * M.q) + M.critWavenumberSq * (M.Du + M.Dv)) := rfl

@[simp, grind =]
theorem critLeftNullVec_one (M : MomosParameters) :
    M.critLeftNullVec 1 =
      (M.k1 + 2 * Real.sqrt (M.c * M.q) + M.critWavenumberSq * M.Du) / M.k1 *
        M.critLeftNullVec 0 := rfl

/-- Under positive kinetics, the first component of the normalized left null vector is strictly
positive. -/
theorem critLeftNullVec_zero_pos {M : MomosParameters} (h : M.HasPosKinetics) :
    0 < M.critLeftNullVec 0 := by
  obtain ⟨hDu, hDv, hk1, hk2, hq, hc⟩ := (hasPosKinetics_iff).mp h
  have hkc := critWavenumberSq_pos h
  have hcq : 0 < Real.sqrt (M.c * M.q) := Real.sqrt_pos.mpr (mul_pos hc hq)
  rw [critLeftNullVec_zero]; positivity

/-- Biorthogonality normalization `ψ ⬝ᵥ ϕ = 1` under positive kinetics. -/
theorem critLeftNullVec_dot_critRightNullVec {M : MomosParameters} (h : M.HasPosKinetics) :
    M.critLeftNullVec ⬝ᵥ M.critRightNullVec = 1 := by
  obtain ⟨hDu, hDv, hk1, hk2, hq, hc⟩ := (hasPosKinetics_iff).mp h
  have hkc_nn := M.critWavenumberSq_nonneg
  have hcq_nn : 0 ≤ Real.sqrt (M.c * M.q) := Real.sqrt_nonneg _
  have hden1 : M.k2 + M.critWavenumberSq * M.Dv ≠ 0 := by positivity
  have hden2 :
      M.k1 + M.k2 + 2 * Real.sqrt (M.c * M.q) + M.critWavenumberSq * (M.Du + M.Dv) ≠ 0 := by
    positivity
  simp only [dotProduct, Fin.sum_univ_two, critLeftNullVec_zero, critLeftNullVec_one,
    critRightNullVec_zero, critRightNullVec_one]
  field_simp [hk1.ne', hden1, hden2]; ring

private lemma modeJacobian_crit_det_eq_zero {M : MomosParameters} (h : M.HasPosKinetics) :
    ((M.withBeta M.critBeta).toChemotaxisPDE.modeJacobian
        M.posEquilibU M.posEquilibV M.critWavenumberSq).det = 0 := by
  rw [ChemotaxisPDE.modeJacobian_det_eq_dispersionPoly]
  exact dispersionPoly_withBeta_critBeta_critWavenumberSq h

private lemma modeJacobian_withBeta_posEquilib_eq {M : MomosParameters} (h : M.HasPosKinetics)
    (β k2 : ℝ) :
    (M.withBeta β).toChemotaxisPDE.modeJacobian M.posEquilibU M.posEquilibV k2 =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => -M.k1 - 2 * Real.sqrt (M.c * M.q) - k2 * M.Du
        | 0, 1 => M.k2 + k2 * β * M.posEquilibU
        | 1, 0 => M.k1
        | 1, 1 => -M.k2 - k2 * M.Dv := by
  have hm := modeJacobian_posEquilib_eq (hasPosKinetics_withBeta h β) k2
  rw [posEquilibU_withBeta, posEquilibV_withBeta, withBeta_k1, withBeta_k2, withBeta_c,
    withBeta_q, withBeta_Du, withBeta_Dv, withBeta_beta] at hm
  rw [hm, ← posEquilibU_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Under positive kinetics, `critRightNullVec` lies in the right kernel of `J(k_c²)` at
`β = β_c`. -/
theorem modeJacobian_crit_mulVec_critRightNullVec {M : MomosParameters} (h : M.HasPosKinetics) :
    (M.withBeta M.critBeta).toChemotaxisPDE.modeJacobian
        M.posEquilibU M.posEquilibV M.critWavenumberSq *ᵥ M.critRightNullVec = 0 := by
  obtain ⟨_, hDv, _, hk2, _, _⟩ := (hasPosKinetics_iff).mp h
  have hkc_nn := M.critWavenumberSq_nonneg
  have hden : M.k2 + M.critWavenumberSq * M.Dv ≠ 0 := by positivity
  have hdet := modeJacobian_crit_det_eq_zero h
  rw [Matrix.det_fin_two, modeJacobian_withBeta_posEquilib_eq h] at hdet
  simp only [Matrix.of_apply] at hdet
  ext i; fin_cases i
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, modeJacobian_withBeta_posEquilib_eq h,
      Matrix.of_apply, critRightNullVec_zero, critRightNullVec_one, Pi.zero_apply]
    field_simp [hden]; linear_combination -hdet
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, modeJacobian_withBeta_posEquilib_eq h,
      Matrix.of_apply, critRightNullVec_zero, critRightNullVec_one, Pi.zero_apply]
    field_simp [hden]; ring

/-- Under positive kinetics, `critLeftNullVec` lies in the left kernel of `J(k_c²)` at
`β = β_c`. -/
theorem modeJacobian_crit_transpose_mulVec_critLeftNullVec {M : MomosParameters}
    (h : M.HasPosKinetics) :
    ((M.withBeta M.critBeta).toChemotaxisPDE.modeJacobian
        M.posEquilibU M.posEquilibV M.critWavenumberSq)ᵀ *ᵥ M.critLeftNullVec = 0 := by
  obtain ⟨_, _, hk1, _, _, _⟩ := (hasPosKinetics_iff).mp h
  have hdet := modeJacobian_crit_det_eq_zero h
  rw [Matrix.det_fin_two, modeJacobian_withBeta_posEquilib_eq h] at hdet
  simp only [Matrix.of_apply] at hdet
  ext i; fin_cases i
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
      modeJacobian_withBeta_posEquilib_eq h, Matrix.of_apply, critLeftNullVec_one, Pi.zero_apply]
    field_simp [hk1.ne']; ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
      modeJacobian_withBeta_posEquilib_eq h, Matrix.of_apply, critLeftNullVec_one, Pi.zero_apply]
    field_simp [hk1.ne']; linear_combination -(M.critLeftNullVec 0) * hdet

/-- Exact second-harmonic determinant identity at `β = β_c`:
`h(4 k_c²) = 9 det(J₀)`. -/
theorem dispersionPoly_withBeta_critBeta_four_mul_critWavenumberSq {M : MomosParameters}
    (h : M.HasPosKinetics) :
    (M.withBeta M.critBeta).toChemotaxisPDE.dispersionPoly
        M.posEquilibU M.posEquilibV (4 * M.critWavenumberSq) =
      9 * (M.toChemotaxisPDE.reactJacobian M.posEquilibU M.posEquilibV).det := by
  obtain ⟨hDu, hDv, _, _, _, _⟩ := (hasPosKinetics_iff).mp h
  have hdiff : (M.withBeta M.critBeta).toChemotaxisPDE.HasPosDiff :=
    hasPosDiff_toChemotaxisPDE (hasPosKinetics_withBeta h M.critBeta)
  rw [ChemotaxisPDE.dispersionPoly_eq_vertex_add hdiff, ← critWavenumberSq_eq_dispersionVertex h,
    dispersionPoly_withBeta_critBeta_critWavenumberSq h, add_zero, toChemotaxisPDE_Du,
    toChemotaxisPDE_Dv, withBeta_Du, withBeta_Dv, det_reactJacobian_posEquilib h]
  have hsq : M.Du * M.Dv * M.critWavenumberSq ^ 2 = 2 * M.k2 * Real.sqrt (M.c * M.q) := by
    rw [critWavenumberSq_sq h]
    field_simp [hDu.ne', hDv.ne']
  linear_combination 9 * hsq

/-- Under positive kinetics, the second-harmonic Jacobian `J(4 k_c²)` at `β = β_c` has strictly
positive determinant `18 k₂ √(c q)` and is therefore invertible. -/
theorem det_modeJacobian_four_critWavenumberSq_pos {M : MomosParameters} (h : M.HasPosKinetics) :
    0 < ((M.withBeta M.critBeta).toChemotaxisPDE.modeJacobian
      M.posEquilibU M.posEquilibV (4 * M.critWavenumberSq)).det := by
  obtain ⟨_, _, _, hk2, hq, hc⟩ := (hasPosKinetics_iff).mp h
  rw [ChemotaxisPDE.modeJacobian_det_eq_dispersionPoly,
    dispersionPoly_withBeta_critBeta_four_mul_critWavenumberSq h, det_reactJacobian_posEquilib h]
  positivity

/-- Second-order zero-harmonic correction vector `w₂₀` solving `J(0) w₂₀ = [q / 2, 0]ᵀ`. -/
def secondHarmonicZero (M : MomosParameters) : Fin 2 → ℝ :=
  ((M.withBeta M.critBeta).toChemotaxisPDE.modeJacobian
    M.posEquilibU M.posEquilibV 0)⁻¹ *ᵥ ![M.q / 2, 0]

theorem secondHarmonicZero_def (M : MomosParameters) :
    M.secondHarmonicZero =
      ((M.withBeta M.critBeta).toChemotaxisPDE.modeJacobian
        M.posEquilibU M.posEquilibV 0)⁻¹ *ᵥ ![M.q / 2, 0] := by rfl

/-- Second-order second-harmonic correction vector `w₂₂` solving
`J(4 k_c²) w₂₂ = [-(β_c k_c² ϕ₀ ϕ₁) + q / 2, 0]ᵀ`. -/
def secondHarmonicTwo (M : MomosParameters) : Fin 2 → ℝ :=
  ((M.withBeta M.critBeta).toChemotaxisPDE.modeJacobian
      M.posEquilibU M.posEquilibV (4 * M.critWavenumberSq))⁻¹ *ᵥ
    ![-(M.critBeta * M.critWavenumberSq * M.critRightNullVec 0 * M.critRightNullVec 1) +
      M.q / 2, 0]

theorem secondHarmonicTwo_def (M : MomosParameters) :
    M.secondHarmonicTwo =
      ((M.withBeta M.critBeta).toChemotaxisPDE.modeJacobian
          M.posEquilibU M.posEquilibV (4 * M.critWavenumberSq))⁻¹ *ᵥ
        ![-(M.critBeta * M.critWavenumberSq * M.critRightNullVec 0 * M.critRightNullVec 1) +
          M.q / 2, 0] := by rfl

private lemma mulVec_inv_rhs_zero_one (A : Matrix (Fin 2) (Fin 2) ℝ) (hdet : A.det ≠ 0) (r₀ : ℝ) :
    (A⁻¹ *ᵥ ![r₀, 0]) 0 = A 1 1 * r₀ / A.det ∧
      (A⁻¹ *ᵥ ![r₀, 0]) 1 = -(A 1 0 * r₀) / A.det := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
  have hinv : A⁻¹ = A.det⁻¹ • A.adjugate := by
    rw [Matrix.nonsing_inv_apply A hu, Units.val_inv_eq_inv_val, hu.unit_spec]
  have hadj00 : A.adjugate 0 0 = A 1 1 := by rw [Matrix.adjugate_fin_two]; rfl
  have hadj01 : A.adjugate 0 1 = -A 0 1 := by rw [Matrix.adjugate_fin_two]; rfl
  have hadj10 : A.adjugate 1 0 = -A 1 0 := by rw [Matrix.adjugate_fin_two]; rfl
  have hadj11 : A.adjugate 1 1 = A 0 0 := by rw [Matrix.adjugate_fin_two]; rfl
  have hv0 : (![r₀, 0] : Fin 2 → ℝ) 0 = r₀ := rfl
  have hv1 : (![r₀, 0] : Fin 2 → ℝ) 1 = 0 := rfl
  rw [hinv, Matrix.smul_mulVec]
  constructor
  · rw [Pi.smul_apply, smul_eq_mul]
    change A.det⁻¹ * (∑ j : Fin 2, A.adjugate 0 j * (![r₀, 0] : Fin 2 → ℝ) j) = A 1 1 * r₀ / A.det
    rw [Fin.sum_univ_two, hv0, hv1, hadj00, hadj01, div_eq_inv_mul]; ring
  · rw [Pi.smul_apply, smul_eq_mul]
    change A.det⁻¹ * (∑ j : Fin 2, A.adjugate 1 j * (![r₀, 0] : Fin 2 → ℝ) j) =
      -(A 1 0 * r₀) / A.det
    rw [Fin.sum_univ_two, hv0, hv1, hadj10, hadj11, div_eq_inv_mul]; ring

/-- Under positive kinetics, `secondHarmonicZero` solves `J(0) *ᵥ w₂₀ = ![q / 2, 0]`. -/
theorem modeJacobian_zero_mulVec_secondHarmonicZero {M : MomosParameters} (h : M.HasPosKinetics) :
    (M.withBeta M.critBeta).toChemotaxisPDE.modeJacobian M.posEquilibU M.posEquilibV 0 *ᵥ
      M.secondHarmonicZero = ![M.q / 2, 0] := by
  have hdet_pos : 0 < ((M.withBeta M.critBeta).toChemotaxisPDE.modeJacobian
      M.posEquilibU M.posEquilibV 0).det := by
    rw [ChemotaxisPDE.modeJacobian_zero, reactJacobian_withBeta_posEquilib h,
      det_reactJacobian_posEquilib h]
    obtain ⟨_, _, _, hk2, hq, hc⟩ := (hasPosKinetics_iff).mp h; positivity
  rw [secondHarmonicZero_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet_pos.ne'), Matrix.one_mulVec]

/-- Under positive kinetics, `secondHarmonicTwo` solves
`J(4 k_c²) *ᵥ w₂₂ = ![-(β_c k_c² ϕ₀ ϕ₁) + q / 2, 0]`. -/
theorem modeJacobian_four_mulVec_secondHarmonicTwo {M : MomosParameters} (h : M.HasPosKinetics) :
    (M.withBeta M.critBeta).toChemotaxisPDE.modeJacobian
        M.posEquilibU M.posEquilibV (4 * M.critWavenumberSq) *ᵥ M.secondHarmonicTwo =
      ![-(M.critBeta * M.critWavenumberSq * M.critRightNullVec 0 * M.critRightNullVec 1) +
        M.q / 2, 0] := by
  rw [secondHarmonicTwo_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr (det_modeJacobian_four_critWavenumberSq_pos h).ne'), Matrix.one_mulVec]

private lemma secondHarmonicZero_components {M : MomosParameters} (h : M.HasPosKinetics) :
    M.secondHarmonicZero 0 = -M.q / (4 * Real.sqrt (M.c * M.q)) ∧
      M.secondHarmonicZero 1 = -(M.k1 * M.q) / (4 * M.k2 * Real.sqrt (M.c * M.q)) := by
  obtain ⟨_, _, _, hk2, hq, hc⟩ := (hasPosKinetics_iff).mp h
  have hcq : 0 < Real.sqrt (M.c * M.q) := Real.sqrt_pos.mpr (mul_pos hc hq)
  set A := (M.withBeta M.critBeta).toChemotaxisPDE.modeJacobian M.posEquilibU M.posEquilibV 0
  have hdet_eq : A.det = 2 * M.k2 * Real.sqrt (M.c * M.q) := by
    dsimp [A]; rw [ChemotaxisPDE.modeJacobian_zero, reactJacobian_withBeta_posEquilib h,
      det_reactJacobian_posEquilib h]
  obtain ⟨h0, h1⟩ := mulVec_inv_rhs_zero_one A (by rw [hdet_eq]; positivity) (M.q / 2)
  have hA10 : A 1 0 = M.k1 := by dsimp [A]; rw [modeJacobian_withBeta_posEquilib_eq h]; simp
  have hA11 : A 1 1 = -M.k2 := by dsimp [A]; rw [modeJacobian_withBeta_posEquilib_eq h]; simp
  rw [secondHarmonicZero_def]
  change (A⁻¹ *ᵥ ![M.q / 2, 0]) 0 = _ ∧ (A⁻¹ *ᵥ ![M.q / 2, 0]) 1 = _
  rw [h0, h1, hA10, hA11, hdet_eq]
  constructor <;> field_simp [hk2.ne', hcq.ne'] <;> ring

private lemma secondHarmonicTwo_components {M : MomosParameters} (h : M.HasPosKinetics) :
    let r0 := -(M.critBeta * M.critWavenumberSq * M.critRightNullVec 0 * M.critRightNullVec 1) +
      M.q / 2
    let det4 := 18 * M.k2 * Real.sqrt (M.c * M.q)
    M.secondHarmonicTwo 0 = -(M.k2 + 4 * M.critWavenumberSq * M.Dv) * r0 / det4 ∧
      M.secondHarmonicTwo 1 = -(M.k1 * r0) / det4 := by
  obtain ⟨_, _, _, hk2, hq, hc⟩ := (hasPosKinetics_iff).mp h
  have hcq : 0 < Real.sqrt (M.c * M.q) := Real.sqrt_pos.mpr (mul_pos hc hq)
  set A := (M.withBeta M.critBeta).toChemotaxisPDE.modeJacobian
    M.posEquilibU M.posEquilibV (4 * M.critWavenumberSq)
  have hdet_eq : A.det = 18 * M.k2 * Real.sqrt (M.c * M.q) := by
    dsimp [A]; rw [ChemotaxisPDE.modeJacobian_det_eq_dispersionPoly,
      dispersionPoly_withBeta_critBeta_four_mul_critWavenumberSq h, det_reactJacobian_posEquilib h]
    ring
  set r0 := -(M.critBeta * M.critWavenumberSq * M.critRightNullVec 0 * M.critRightNullVec 1) +
    M.q / 2
  obtain ⟨h0, h1⟩ := mulVec_inv_rhs_zero_one A (by rw [hdet_eq]; positivity) r0
  have hA10 : A 1 0 = M.k1 := by dsimp [A]; rw [modeJacobian_withBeta_posEquilib_eq h]; simp
  have hA11 : A 1 1 = -M.k2 - 4 * M.critWavenumberSq * M.Dv := by
    dsimp [A]; rw [modeJacobian_withBeta_posEquilib_eq h]; simp
  rw [secondHarmonicTwo_def]
  change (A⁻¹ *ᵥ ![r0, 0]) 0 = _ ∧ (A⁻¹ *ᵥ ![r0, 0]) 1 = _
  rw [h0, h1, hA10, hA11, hdet_eq]
  constructor <;> ring

/-- Linear Stuart–Landau growth slope `c₁ / β₂ = ψ₀ k_c² u₀ ϕ₁` with respect to `β - β_c`. -/
def stuartLandauC1Slope (M : MomosParameters) : ℝ :=
  M.critLeftNullVec 0 * M.critWavenumberSq * M.posEquilibU * M.critRightNullVec 1

theorem stuartLandauC1Slope_def (M : MomosParameters) :
    M.stuartLandauC1Slope =
      M.critLeftNullVec 0 * M.critWavenumberSq * M.posEquilibU * M.critRightNullVec 1 := by rfl

/-- Under positive kinetics, the linear Stuart–Landau slope is strictly positive. -/
theorem stuartLandauC1Slope_pos {M : MomosParameters} (h : M.HasPosKinetics) :
    0 < M.stuartLandauC1Slope := by
  obtain ⟨_, hDv, hk1, hk2, _, _⟩ := (hasPosKinetics_iff).mp h
  have hpsi := critLeftNullVec_zero_pos h
  have hkc := critWavenumberSq_pos h
  have hu0 := posEquilibU_pos h
  rw [stuartLandauC1Slope_def, critRightNullVec_one]
  positivity

/-- 1D Stuart–Landau cubic Landau coefficient `c₃` at the critical chemotactic bifurcation. -/
def stuartLandauC3 (M : MomosParameters) : ℝ :=
  M.critLeftNullVec 0 *
    (-2 * M.q * (M.secondHarmonicZero 0 + M.secondHarmonicTwo 0 / 2) +
      M.critBeta * M.critWavenumberSq *
        (M.secondHarmonicZero 0 * M.critRightNullVec 1 + M.secondHarmonicTwo 1 -
          M.secondHarmonicTwo 0 * M.critRightNullVec 1 / 2))

theorem stuartLandauC3_def (M : MomosParameters) :
    M.stuartLandauC3 =
      M.critLeftNullVec 0 *
        (-2 * M.q * (M.secondHarmonicZero 0 + M.secondHarmonicTwo 0 / 2) +
          M.critBeta * M.critWavenumberSq *
            (M.secondHarmonicZero 0 * M.critRightNullVec 1 + M.secondHarmonicTwo 1 -
              M.secondHarmonicTwo 0 * M.critRightNullVec 1 / 2)) := by
  rfl

/-- Direct 1D PDE asymptotic residual expansion along `β = β_c + ε² β₂`: with the two-harmonic
critical profile, the `v`-residual vanishes identically, the `0`-th and `2`-nd cosine modes of the
`u`-residual vanish through `O(ε²)`, the `3`-rd and `4`-th modes are `O(ε³)` and `O(ε⁴)`, and the
left-null projection of the `cos(k_c x)` coefficient equals
`ε³ (β₂ c₁_slope + c₃) + ε⁵ (...)`. -/
theorem pdeRhs1D_stuartLandau_expansion {M : MomosParameters} (h : M.HasPosKinetics)
    (β₂ ε x : ℝ) :
    let kc := Real.sqrt M.critWavenumberSq
    let a₀ := M.secondHarmonicZero 0
    let b₀ := M.secondHarmonicZero 1
    let ϕ₀ := M.critRightNullVec 0
    let ϕ₁ := M.critRightNullVec 1
    let a₂ := M.secondHarmonicTwo 0
    let b₂ := M.secondHarmonicTwo 1
    let Mε := M.withBeta (M.critBeta + ε ^ 2 * β₂)
    let uε := twoHarmonicCos (M.posEquilibU + ε ^ 2 * a₀) (ε * ϕ₀) (ε ^ 2 * a₂) kc
    let vε := twoHarmonicCos (M.posEquilibV + ε ^ 2 * b₀) (ε * ϕ₁) (ε ^ 2 * b₂) kc
    let r₁ := ε ^ 3 * (β₂ * M.critWavenumberSq * M.posEquilibU * ϕ₁ -
          2 * M.q * (a₀ + a₂ / 2) +
          M.critBeta * M.critWavenumberSq * (a₀ * ϕ₁ + b₂ - a₂ * ϕ₁ / 2)) +
        ε ^ 5 * (β₂ * M.critWavenumberSq * (a₀ * ϕ₁ + b₂ - a₂ * ϕ₁ / 2))
    Mε.toChemotaxisPDE.pdeRhsV1D uε vε x = 0 ∧
      Mε.toChemotaxisPDE.pdeRhsU1D uε vε x =
        ε ^ 4 * (-M.q * (a₀ ^ 2 + a₂ ^ 2 / 2)) +
          r₁ * Real.cos (kc * x) +
          ε ^ 4 * (M.critWavenumberSq * β₂ * (4 * M.posEquilibU * b₂ + ϕ₀ * ϕ₁) +
            4 * M.critWavenumberSq * M.critBeta * a₀ * b₂ - 2 * M.q * a₀ * a₂ +
            ε ^ 2 * (4 * M.critWavenumberSq * β₂ * a₀ * b₂)) * Real.cos (2 * kc * x) +
          ε ^ 3 * (M.critWavenumberSq * (M.critBeta + ε ^ 2 * β₂) *
            (3 * ϕ₀ * b₂ + 3 / 2 * a₂ * ϕ₁) - M.q * ϕ₀ * a₂) * Real.cos (3 * kc * x) +
          ε ^ 4 * (4 * M.critWavenumberSq * (M.critBeta + ε ^ 2 * β₂) * a₂ * b₂ -
            M.q / 2 * a₂ ^ 2) * Real.cos (4 * kc * x) ∧
      M.critLeftNullVec ⬝ᵥ ![r₁, 0] =
        ε ^ 3 * (β₂ * M.stuartLandauC1Slope + M.stuartLandauC3) +
          ε ^ 5 * (M.critLeftNullVec 0 * β₂ * M.critWavenumberSq *
            (a₀ * ϕ₁ + b₂ - a₂ * ϕ₁ / 2)) := by
  intro kc a₀ b₀ ϕ₀ ϕ₁ a₂ b₂ Mε uε vε r₁
  have hkc_sq : kc ^ 2 = M.critWavenumberSq := Real.sq_sqrt M.critWavenumberSq_nonneg
  have heq := isEquilibrium_posEquilib h
  rw [ChemotaxisPDE.isEquilibrium_iff, toChemotaxisPDE_f, toChemotaxisPDE_g] at heq
  have hqu : M.q * M.posEquilibU = Real.sqrt (M.c * M.q) := by
    rw [posEquilibU_def]
    have hq_pos := h.2.2.2.2.1
    have heq_sq : Real.sqrt (M.q ^ 2 * (M.c / M.q)) = Real.sqrt (M.c * M.q) := by
      congr 1; field_simp [hq_pos.ne']
    rw [← heq_sq, Real.sqrt_mul (sq_nonneg M.q), Real.sqrt_sq hq_pos.le]
  have hw0 := modeJacobian_zero_mulVec_secondHarmonicZero h
  have hw0_0 : (-M.k1 - 2 * Real.sqrt (M.c * M.q)) * a₀ + M.k2 * b₀ = M.q / 2 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, modeJacobian_withBeta_posEquilib_eq h,
      a₀, b₀] using congrFun hw0 0
  have hw0_1 : M.k1 * a₀ - M.k2 * b₀ = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, modeJacobian_withBeta_posEquilib_eq h,
      a₀, b₀, sub_eq_add_neg] using congrFun hw0 1
  have hphi := modeJacobian_crit_mulVec_critRightNullVec h
  have hphi_0 : (-M.k1 - 2 * Real.sqrt (M.c * M.q) - M.critWavenumberSq * M.Du) * ϕ₀ +
      (M.k2 + M.critWavenumberSq * M.critBeta * M.posEquilibU) * ϕ₁ = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, modeJacobian_withBeta_posEquilib_eq h,
      ϕ₀, ϕ₁] using congrFun hphi 0
  have hphi_1 : M.k1 * ϕ₀ + (-M.k2 - M.critWavenumberSq * M.Dv) * ϕ₁ = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, modeJacobian_withBeta_posEquilib_eq h,
      ϕ₀, ϕ₁] using congrFun hphi 1
  have hw2 := modeJacobian_four_mulVec_secondHarmonicTwo h
  have hw2_0 : (-M.k1 - 2 * Real.sqrt (M.c * M.q) - 4 * M.critWavenumberSq * M.Du) * a₂ +
      (M.k2 + 4 * M.critWavenumberSq * M.critBeta * M.posEquilibU) * b₂ =
      -(M.critBeta * M.critWavenumberSq * ϕ₀ * ϕ₁) + M.q / 2 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, modeJacobian_withBeta_posEquilib_eq h,
      a₂, b₂, ϕ₀, ϕ₁] using congrFun hw2 0
  have hw2_1 : M.k1 * a₂ + (-M.k2 - 4 * M.critWavenumberSq * M.Dv) * b₂ = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, modeJacobian_withBeta_posEquilib_eq h,
      a₂, b₂] using congrFun hw2 1
  refine ⟨?_, ?_, ?_⟩
  · rw [pdeRhsV1D_twoHarmonicCos]
    simp only [Mε, withBeta_Dv, withBeta_k1, withBeta_k2, withBeta_c, hkc_sq]
    linear_combination heq.2 + ε ^ 2 * hw0_1 + ε * Real.cos (kc * x) * hphi_1 +
      ε ^ 2 * Real.cos (2 * kc * x) * hw2_1
  · rw [pdeRhsU1D_twoHarmonicCos]
    simp only [Mε, withBeta_Du, withBeta_beta, withBeta_k1, withBeta_k2, withBeta_q, hkc_sq]
    have hphi0_one : ϕ₀ = 1 := critRightNullVec_zero M
    have hm0 : -M.k1 * (M.posEquilibU + ε ^ 2 * a₀) -
          M.q * ((M.posEquilibU + ε ^ 2 * a₀) ^ 2 + (ε * ϕ₀) ^ 2 / 2 + (ε ^ 2 * a₂) ^ 2 / 2) +
          M.k2 * (M.posEquilibV + ε ^ 2 * b₀) = ε ^ 4 * (-M.q * (a₀ ^ 2 + a₂ ^ 2 / 2)) := by
      rw [hphi0_one]; linear_combination heq.1 + ε ^ 2 * hw0_0 - 2 * ε ^ 2 * a₀ * hqu
    have hm1 : -M.critWavenumberSq * M.Du * (ε * ϕ₀) +
          M.critWavenumberSq * (M.critBeta + ε ^ 2 * β₂) *
            ((M.posEquilibU + ε ^ 2 * a₀) * (ε * ϕ₁) + (ε * ϕ₀) * (ε ^ 2 * b₂) -
              (ε ^ 2 * a₂) * (ε * ϕ₁) / 2) - M.k1 * (ε * ϕ₀) -
          M.q * (2 * (M.posEquilibU + ε ^ 2 * a₀) * (ε * ϕ₀) + (ε * ϕ₀) * (ε ^ 2 * a₂)) +
          M.k2 * (ε * ϕ₁) = r₁ := by
      dsimp only [r₁]; have hphi_0' := hphi_0; rw [hphi0_one] at hphi_0' ⊢
      linear_combination ε * hphi_0' - 2 * ε * hqu
    have hm2 : -4 * M.critWavenumberSq * M.Du * (ε ^ 2 * a₂) +
          M.critWavenumberSq * (M.critBeta + ε ^ 2 * β₂) *
            (4 * (M.posEquilibU + ε ^ 2 * a₀) * (ε ^ 2 * b₂) + (ε * ϕ₀) * (ε * ϕ₁)) -
          M.k1 * (ε ^ 2 * a₂) -
          M.q * (2 * (M.posEquilibU + ε ^ 2 * a₀) * (ε ^ 2 * a₂) + (ε * ϕ₀) ^ 2 / 2) +
          M.k2 * (ε ^ 2 * b₂) =
        ε ^ 4 * (M.critWavenumberSq * β₂ * (4 * M.posEquilibU * b₂ + ϕ₀ * ϕ₁) +
          4 * M.critWavenumberSq * M.critBeta * a₀ * b₂ - 2 * M.q * a₀ * a₂ +
          ε ^ 2 * (4 * M.critWavenumberSq * β₂ * a₀ * b₂)) := by
      have hw2_0' := hw2_0; rw [hphi0_one] at hw2_0' ⊢
      linear_combination ε ^ 2 * hw2_0' - 2 * ε ^ 2 * a₂ * hqu
    rw [hm0, hm1, hm2]; ring
  · simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero,
      add_zero, stuartLandauC1Slope_def, stuartLandauC3_def, r₁]; ring

/-! ### 3. Exact Benchmark Formula and Complete Sign Classification (`momosBenchmark`) -/

section BenchmarkSign

/-- On `momosBenchmark q β`, the critical squared wavenumber satisfies
`r² = (10 / 3) √((4 / 5) q)`. -/
theorem critWavenumberSq_sq_momosBenchmark (q β : ℝ) :
    (momosBenchmark q β).critWavenumberSq ^ 2 = 10 / 3 * Real.sqrt (4 / 5 * q) := by
  rw [critWavenumberSq_def, momosBenchmark_k2, momosBenchmark_c, momosBenchmark_q,
    momosBenchmark_Du, momosBenchmark_Dv]
  have hval : 2 * (3 / 5 : ℝ) * Real.sqrt (4 / 5 * q) / (3 / 5 * (3 / 5)) =
      10 / 3 * Real.sqrt (4 / 5 * q) := by ring
  rw [hval]
  exact Real.sq_sqrt (by positivity)

/-- On `momosBenchmark q β` with `0 ≤ q`, `q = (9 / 80) r⁴` where `r = critWavenumberSq`. -/
theorem q_eq_momosBenchmark_critWavenumberSq {q : ℝ} (hq : 0 ≤ q) (β : ℝ) :
    q = 9 / 80 * (momosBenchmark q β).critWavenumberSq ^ 4 := by
  have hr4 : (momosBenchmark q β).critWavenumberSq ^ 4 = 100 / 9 * (4 / 5 * q) := by
    calc (momosBenchmark q β).critWavenumberSq ^ 4
      _ = ((momosBenchmark q β).critWavenumberSq ^ 2) ^ 2 := by ring
      _ = 100 / 9 * Real.sqrt (4 / 5 * q) ^ 2 := by
          rw [critWavenumberSq_sq_momosBenchmark q β]; ring
      _ = 100 / 9 * (4 / 5 * q) := by rw [Real.sq_sqrt (by positivity)]
  linarith

private lemma momosBenchmark_sqrt_cq (q β : ℝ) :
    Real.sqrt ((momosBenchmark q β).c * (momosBenchmark q β).q) =
      3 / 10 * (momosBenchmark q β).critWavenumberSq ^ 2 := by
  rw [momosBenchmark_c, momosBenchmark_q]; linarith [critWavenumberSq_sq_momosBenchmark q β]

private lemma momosBenchmark_posEquilibU {q : ℝ} (hq : 0 < q) (β : ℝ) :
    (momosBenchmark q β).posEquilibU = 8 / (3 * (momosBenchmark q β).critWavenumberSq ^ 2) := by
  set M := momosBenchmark q β
  set r := M.critWavenumberSq
  have hr_pos : 0 < r := critWavenumberSq_pos (hasPosKinetics_momosBenchmark hq β)
  have hcq : Real.sqrt (M.c * M.q) = 3 / 10 * r ^ 2 := momosBenchmark_sqrt_cq q β
  have hq_r : M.q = 9 / 80 * r ^ 4 := by
    simpa [M, r] using q_eq_momosBenchmark_critWavenumberSq hq.le β
  have hqu : M.q * M.posEquilibU = Real.sqrt (M.c * M.q) := by
    rw [posEquilibU_def]
    have hMq : 0 < M.q := by simpa [M] using hq
    have heq : Real.sqrt (M.q ^ 2 * (M.c / M.q)) = Real.sqrt (M.c * M.q) := by
      congr 1; field_simp [hMq.ne']
    rw [← heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hMq.le]
  rw [hcq, hq_r] at hqu
  have hfac : r ^ 2 * (3 * r ^ 2 * M.posEquilibU - 8) = 0 := by linear_combination 80 / 3 * hqu
  have hlin : 3 * r ^ 2 * M.posEquilibU - 8 = 0 :=
    (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 hr_pos.ne')
  field_simp [hr_pos.ne']
  linarith

private lemma momosBenchmark_critBeta {q : ℝ} (hq : 0 < q) (β : ℝ) :
    (momosBenchmark q β).critBeta =
      9 / 80 * (momosBenchmark q β).critWavenumberSq ^ 2 *
        (5 + 6 * (momosBenchmark q β).critWavenumberSq +
          3 * (momosBenchmark q β).critWavenumberSq ^ 2) := by
  set M := momosBenchmark q β
  set r := M.critWavenumberSq
  have hcq : Real.sqrt (M.c * M.q) = 3 / 10 * r ^ 2 := momosBenchmark_sqrt_cq q β
  have hu0 : M.posEquilibU = 8 / (3 * r ^ 2) := momosBenchmark_posEquilibU hq β
  have hdiv : Real.sqrt M.q / Real.sqrt M.c = 3 * r ^ 2 / 8 := by
    have hpos_eq : M.posEquilibU = Real.sqrt M.c / Real.sqrt M.q := by
      rw [posEquilibU_def, Real.sqrt_div (by rw [momosBenchmark_c]; norm_num)]
    rw [← inv_div, ← hpos_eq, hu0, inv_div]
  have hrad : Real.sqrt (8 * M.Du * M.Dv * M.k2 * Real.sqrt (M.c * M.q)) = 18 / 25 * r := by
    rw [hcq, momosBenchmark_Du, momosBenchmark_Dv, momosBenchmark_k2]
    have hsq : 8 * (3 / 5 : ℝ) * (3 / 5) * (3 / 5) * (3 / 10 * r ^ 2) = (18 / 25 * r) ^ 2 := by
      ring
    rw [hsq, Real.sqrt_sq (mul_nonneg (by norm_num) (critWavenumberSq_nonneg M))]
  rw [critBeta_def, show Real.sqrt M.q / (M.k1 * Real.sqrt M.c) =
    (Real.sqrt M.q / Real.sqrt M.c) / M.k1 by ring, hdiv, hrad, hcq, momosBenchmark_Du,
    momosBenchmark_Dv, momosBenchmark_k1, momosBenchmark_k2]
  ring

/-- Exact rational expression for `stuartLandauC3` on `momosBenchmark q β` (`0 < q`) in terms of
`r = critWavenumberSq`. -/
theorem stuartLandauC3_momosBenchmark_eq {q : ℝ} (hq : 0 < q) (β : ℝ) :
    let r := (momosBenchmark q β).critWavenumberSq
    (momosBenchmark q β).stuartLandauC3 =
      r ^ 4 * (100 - 305 * r - 1014 * r ^ 2 - 1089 * r ^ 3 - 594 * r ^ 4 - 162 * r ^ 5) /
        (2560 * (5 + 11 * r + 9 * r ^ 2 + 3 * r ^ 3)) := by
  intro r
  set M := momosBenchmark q β
  have hk := hasPosKinetics_momosBenchmark hq β
  have hr_def : M.critWavenumberSq = r := rfl
  have hr_pos : 0 < r := critWavenumberSq_pos hk
  have hcq : Real.sqrt (M.c * M.q) = 3 / 10 * r ^ 2 := momosBenchmark_sqrt_cq q β
  have hq_r : M.q = 9 / 80 * r ^ 4 := by
    rw [momosBenchmark_q]; exact q_eq_momosBenchmark_critWavenumberSq hq.le β
  have hbc : M.critBeta = 9 / 80 * r ^ 2 * (5 + 6 * r + 3 * r ^ 2) :=
    momosBenchmark_critBeta hq β
  have hphi1 : M.critRightNullVec 1 = 2 / (3 * (1 + r)) := by
    rw [critRightNullVec_one, hr_def, momosBenchmark_k1, momosBenchmark_k2, momosBenchmark_Dv]
    field_simp [show (1 + r : ℝ) ≠ 0 by positivity]
  have hpsi0 : M.critLeftNullVec 0 = 3 * (1 + r) / (5 + 6 * r + 3 * r ^ 2) := by
    rw [critLeftNullVec_zero, hcq, hr_def, momosBenchmark_k1, momosBenchmark_k2, momosBenchmark_Du,
      momosBenchmark_Dv]
    field_simp [show (5 + 6 * r + 3 * r ^ 2 : ℝ) ≠ 0 by positivity]
    ring
  obtain ⟨hw0_0, _⟩ := secondHarmonicZero_components hk
  obtain ⟨hw2_0, hw2_1⟩ := secondHarmonicTwo_components hk
  have hw0_0' : M.secondHarmonicZero 0 = -3 / 32 * r ^ 2 := by
    rw [hw0_0, hcq, hq_r]; field_simp [hr_pos.ne']; ring
  have hw2_0' : M.secondHarmonicTwo 0 =
      -(3 / 5 + 4 * r * (3 / 5)) * (-(M.critBeta * r * 1 * M.critRightNullVec 1) + M.q / 2) /
        (18 * (3 / 5) * (3 / 10 * r ^ 2)) := by
    rw [hw2_0, hcq, hr_def, momosBenchmark_k2, momosBenchmark_Dv, critRightNullVec_zero]
  have hw2_1' : M.secondHarmonicTwo 1 =
      -(2 / 5 * (-(M.critBeta * r * 1 * M.critRightNullVec 1) + M.q / 2)) /
        (18 * (3 / 5) * (3 / 10 * r ^ 2)) := by
    rw [hw2_1, hcq, hr_def, momosBenchmark_k1, momosBenchmark_k2, critRightNullVec_zero]
  rw [stuartLandauC3_def, hw0_0', hw2_0', hw2_1', hpsi0, hphi1, hbc, hq_r, hr_def]
  have hden1 : 1 + r ≠ 0 := by positivity
  have hden2 : 5 + 6 * r + 3 * r ^ 2 ≠ 0 := by positivity
  have hden3 : 5 + 11 * r + 9 * r ^ 2 + 3 * r ^ 3 ≠ 0 := by positivity
  field_simp [hr_pos.ne', hden1, hden2, hden3]; ring

private lemma stuartLandauC3_num_neg_of_one_fifth_le {r : ℝ} (hr : 1 / 5 ≤ r) :
    100 - 305 * r - 1014 * r ^ 2 - 1089 * r ^ 3 - 594 * r ^ 4 - 162 * r ^ 5 < 0 := by
  have hr_pos : 0 < r := by linarith
  have hr2 : (1 / 25 : ℝ) ≤ r ^ 2 := by nlinarith
  have hr3 : 0 ≤ r ^ 3 := by positivity
  have hr4 : 0 ≤ r ^ 4 := by positivity
  have hr5 : 0 ≤ r ^ 5 := by positivity
  nlinarith

private lemma stuartLandauC3_num_pos_of_pos_le_one_tenth {r : ℝ} (hr_pos : 0 < r)
    (hr_le : r ≤ 1 / 10) :
    0 < 100 - 305 * r - 1014 * r ^ 2 - 1089 * r ^ 3 - 594 * r ^ 4 - 162 * r ^ 5 := by
  have hr2 : r ^ 2 ≤ 1 / 100 := by nlinarith
  have hr3 : r ^ 3 ≤ 1 / 1000 := by nlinarith
  have hr4 : r ^ 4 ≤ 1 / 10000 := by nlinarith
  have hr5 : r ^ 5 ≤ 1 / 100000 := by nlinarith
  linarith

/-- **1D supercriticality on `momosBenchmark`** for all `q ≥ 9 / 50000` (`r ≥ 1 / 5`):
`stuartLandauC3 < 0`. -/
theorem stuartLandauC3_momosBenchmark_neg {q : ℝ} (hq : 9 / 50000 ≤ q) (β : ℝ) :
    (momosBenchmark q β).stuartLandauC3 < 0 := by
  have hq_pos : 0 < q := by linarith
  have hr_pos : 0 < (momosBenchmark q β).critWavenumberSq :=
    critWavenumberSq_pos (hasPosKinetics_momosBenchmark hq_pos β)
  have hqr := q_eq_momosBenchmark_critWavenumberSq hq_pos.le β
  have hr4_ge : (1 / 5 : ℝ) ^ 4 ≤ (momosBenchmark q β).critWavenumberSq ^ 4 := by linarith
  have hr_ge : 1 / 5 ≤ (momosBenchmark q β).critWavenumberSq := by
    by_contra hlt; push Not at hlt
    exact (pow_lt_pow_left₀ hlt hr_pos.le (by norm_num : 4 ≠ 0)).not_ge hr4_ge
  rw [stuartLandauC3_momosBenchmark_eq hq_pos β]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (pow_pos hr_pos 4)
    (stuartLandauC3_num_neg_of_one_fifth_le hr_ge)) (by positivity)

/-- Supercriticality at benchmark `q = 0.0196639`. -/
theorem stuartLandauC3_momosBenchmark_neg_0196639 (β : ℝ) :
    (momosBenchmark (196639 / 10000000) β).stuartLandauC3 < 0 :=
  stuartLandauC3_momosBenchmark_neg (by norm_num) β

/-- Supercriticality at benchmark `q = 0.0433`. -/
theorem stuartLandauC3_momosBenchmark_neg_0433 (β : ℝ) :
    (momosBenchmark (433 / 10000) β).stuartLandauC3 < 0 :=
  stuartLandauC3_momosBenchmark_neg (by norm_num) β

/-- **1D subcriticality on `momosBenchmark`** for small `0 < q ≤ 9 / 800000` (`0 < r ≤ 1 / 10`):
`0 < stuartLandauC3`. -/
theorem stuartLandauC3_momosBenchmark_pos {q : ℝ} (hq_pos : 0 < q) (hq_le : q ≤ 9 / 800000)
    (β : ℝ) : 0 < (momosBenchmark q β).stuartLandauC3 := by
  have hr_pos : 0 < (momosBenchmark q β).critWavenumberSq :=
    critWavenumberSq_pos (hasPosKinetics_momosBenchmark hq_pos β)
  have hqr := q_eq_momosBenchmark_critWavenumberSq hq_pos.le β
  have hr4_le : (momosBenchmark q β).critWavenumberSq ^ 4 ≤ (1 / 10 : ℝ) ^ 4 := by linarith
  have hr_le : (momosBenchmark q β).critWavenumberSq ≤ 1 / 10 := by
    by_contra hgt; push Not at hgt
    exact (pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 4 ≠ 0)).not_ge hr4_le
  rw [stuartLandauC3_momosBenchmark_eq hq_pos β]
  exact div_pos (mul_pos (pow_pos hr_pos 4)
    (stuartLandauC3_num_pos_of_pos_le_one_tenth hr_pos hr_le)) (by positivity)

/-- Exact rational evaluation of `stuartLandauC3` at `q = 9 / 800000` (`r = 1 / 10`). -/
theorem stuartLandauC3_momosBenchmark_eval_9_800000 (β : ℝ) :
    (momosBenchmark (9 / 800000) β).stuartLandauC3 = 2910499 / 7927040000000 := by
  have hr_pos : 0 < (momosBenchmark (9 / 800000) β).critWavenumberSq :=
    critWavenumberSq_pos (hasPosKinetics_momosBenchmark (by norm_num) β)
  have hr4 : (momosBenchmark (9 / 800000) β).critWavenumberSq ^ 4 = (1 / 10 : ℝ) ^ 4 := by
    linarith [q_eq_momosBenchmark_critWavenumberSq (by norm_num : (0 : ℝ) ≤ 9 / 800000) β]
  have hr_eq : (momosBenchmark (9 / 800000) β).critWavenumberSq = 1 / 10 := by
    rcases lt_trichotomy (momosBenchmark (9 / 800000) β).critWavenumberSq (1 / 10) with
      hlt | heq | hgt
    · exact absurd (pow_lt_pow_left₀ hlt hr_pos.le (by norm_num : 4 ≠ 0)) (by linarith)
    · exact heq
    · exact absurd (pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 4 ≠ 0)) (by linarith)
  rw [stuartLandauC3_momosBenchmark_eq (by norm_num) β, hr_eq]
  norm_num

end BenchmarkSign

end MomosParameters

/-! ### 4. Benchmark Subcritical Reactive Regime and 2D Cosine Heterogeneity -/

/-- Whenever `D_u, D_v > 0` and the dispersion discriminant is strictly negative, the dispersion
polynomial `h(k²)` is strictly positive for every `k² : ℝ`. -/
theorem dispersionPoly_pos_of_dispersionDisc_neg {P : ChemotaxisPDE} {u₀ v₀ : ℝ}
    (hdiff : P.HasPosDiff) (hdisc : P.dispersionDisc u₀ v₀ < 0) (k2 : ℝ) :
    0 < P.dispersionPoly u₀ v₀ k2 := by
  obtain ⟨hDu, hDv⟩ := (ChemotaxisPDE.hasPosDiff_iff).mp hdiff
  rw [ChemotaxisPDE.dispersionPoly_eq_vertex_add hdiff k2]
  have hver : P.dispersionPoly u₀ v₀ (P.dispersionVertex u₀ v₀) =
      -(P.dispersionDisc u₀ v₀) / (4 * P.Du * P.Dv) := by
    rw [ChemotaxisPDE.dispersionPoly_def, ChemotaxisPDE.dispersionVertex_def,
      ChemotaxisPDE.dispersionDisc_def]
    field_simp [hDu.ne', hDv.ne']
    ring
  rw [hver]
  have h1 : 0 ≤ P.Du * P.Dv * (k2 - P.dispersionVertex u₀ v₀) ^ 2 := by positivity
  have h2 : 0 < -(P.dispersionDisc u₀ v₀) / (4 * P.Du * P.Dv) :=
    div_pos (neg_pos.mpr hdisc) (by positivity)
  linarith

/-- Verification of the MOMOS Case 1 subcritical reactive benchmark `(q, β) = (0.0433, 0.806)`:
all parameters are positive, `β_r < β < β_c`, the dispersion discriminant is strictly negative,
and both `h(k²)` and the eigenvalue discriminant `Δ_k` are strictly positive for all `k² ≥ 0`. -/
theorem momosBenchmark_subcritical_reactive_regime :
    let M := MomosParameters.momosBenchmark (433 / 10000) (806 / 1000)
    M.HasPosParams ∧
      M.reactivityThresholdBeta < M.beta ∧
      M.beta < M.critBeta ∧
      M.toChemotaxisPDE.dispersionDisc M.posEquilibU M.posEquilibV < 0 ∧
      ∀ k2 : ℝ, 0 ≤ k2 →
        0 < M.toChemotaxisPDE.dispersionPoly M.posEquilibU M.posEquilibV k2 ∧
          0 < M.toChemotaxisPDE.modeDiscriminant M.posEquilibU M.posEquilibV k2 := by
  intro M
  have hk : M.HasPosKinetics := MomosParameters.hasPosKinetics_momosBenchmark (by norm_num) _
  have hp : M.HasPosParams :=
    MomosParameters.hasPosParams_momosBenchmark (by norm_num) (by norm_num)
  have hthresh : M.reactivityThresholdBeta < M.beta := by
    rw [MomosParameters.reactivityThresholdBeta_def]
    simp only [M, MomosParameters.momosBenchmark_Du, MomosParameters.momosBenchmark_Dv,
      MomosParameters.momosBenchmark_q, MomosParameters.momosBenchmark_c,
      MomosParameters.momosBenchmark_beta]
    have hsq : (2 * Real.sqrt (3 / 5 * (3 / 5) * (433 / 10000) / (4 / 5))) ^ 2 <
        (806 / 1000 : ℝ) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    exact (sq_lt_sq₀ (by positivity) (by norm_num)).mp hsq
  set t := Real.sqrt 2165
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by norm_num)
  have ht_sq : t ^ 2 = 2165 := Real.sq_sqrt (by norm_num)
  have hcq : Real.sqrt (M.c * M.q) = t / 250 := by
    simp only [M, MomosParameters.momosBenchmark_c, MomosParameters.momosBenchmark_q]
    rw [show (4 / 5 * (433 / 10000) : ℝ) = (1 / 250) ^ 2 * 2165 by norm_num,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]; ring
  have hdiv_cq : Real.sqrt (M.c / M.q) = 40 * t / 433 := by
    simp only [M, MomosParameters.momosBenchmark_c, MomosParameters.momosBenchmark_q]
    rw [show (4 / 5 / (433 / 10000) : ℝ) = (40 / 433) ^ 2 * 2165 by norm_num,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]; ring
  have hB_eq : M.toChemotaxisPDE.dispersionA M.posEquilibU M.posEquilibV +
      M.toChemotaxisPDE.beta * M.toChemotaxisPDE.reactJacobian M.posEquilibU M.posEquilibV 1 0 *
        M.toChemotaxisPDE.ell M.posEquilibU = -3 / 5 + 6761 / 270625 * t := by
    rw [ChemotaxisPDE.dispersionA_def, MomosParameters.reactJacobian_posEquilib_zero_zero hk,
      MomosParameters.reactJacobian_posEquilib_one_zero hk,
      MomosParameters.reactJacobian_posEquilib_one_one hk,
      MomosParameters.toChemotaxisPDE_Du, MomosParameters.toChemotaxisPDE_Dv,
      MomosParameters.toChemotaxisPDE_beta, MomosParameters.toChemotaxisPDE_ell,
      MomosParameters.posEquilibU_def, hcq, hdiv_cq]
    simp only [M, MomosParameters.momosBenchmark_Du, MomosParameters.momosBenchmark_Dv,
      MomosParameters.momosBenchmark_k1, MomosParameters.momosBenchmark_k2,
      MomosParameters.momosBenchmark_beta]; ring
  have hdet_eq : 4 * M.toChemotaxisPDE.Du * M.toChemotaxisPDE.Dv *
      (M.toChemotaxisPDE.reactJacobian M.posEquilibU M.posEquilibV).det = 108 / 15625 * t := by
    rw [MomosParameters.det_reactJacobian_posEquilib hk, MomosParameters.toChemotaxisPDE_Du,
      MomosParameters.toChemotaxisPDE_Dv, hcq]
    simp only [M, MomosParameters.momosBenchmark_Du, MomosParameters.momosBenchmark_Dv,
      MomosParameters.momosBenchmark_k2]; ring
  have hdisc : M.toChemotaxisPDE.dispersionDisc M.posEquilibU M.posEquilibV < 0 := by
    rw [ChemotaxisPDE.dispersionDisc_def, hB_eq, hdet_eq]
    have hpoly : (-3 / 5 + 6761 / 270625 * t) ^ 2 - 108 / 15625 * t =
        (9 / 25 + (6761 / 270625) ^ 2 * 2165) - (108 / 15625 + 2 * (3 / 5) * (6761 / 270625)) *
          t := by linear_combination (6761 / 270625) ^ 2 * ht_sq
    rw [hpoly, sub_neg]
    have hsq : (9 / 25 + (6761 / 270625 : ℝ) ^ 2 * 2165) ^ 2 <
        ((108 / 15625 + 2 * (3 / 5) * (6761 / 270625)) * t) ^ 2 := by
      rw [mul_pow, ht_sq]; norm_num
    exact (sq_lt_sq₀ (by norm_num) (by positivity)).mp hsq
  have hcrit : M.beta < M.critBeta := by
    have htm := MomosParameters.turingMargin_eq hk
    have hfac_pos : 0 < M.k1 * Real.sqrt (M.c / M.q) := by
      rw [hdiv_cq, MomosParameters.momosBenchmark_k1]; positivity
    have hprod_nn : 0 ≤ M.toChemotaxisPDE.Du * M.toChemotaxisPDE.Dv *
        (M.toChemotaxisPDE.reactJacobian M.posEquilibU M.posEquilibV).det := by
      rw [show M.toChemotaxisPDE.Du * M.toChemotaxisPDE.Dv *
        (M.toChemotaxisPDE.reactJacobian M.posEquilibU M.posEquilibV).det =
        (108 / 15625 * t) / 4 by linarith]; positivity
    have hrad_pos : 0 < 2 * Real.sqrt (M.toChemotaxisPDE.Du * M.toChemotaxisPDE.Dv *
        (M.toChemotaxisPDE.reactJacobian M.posEquilibU M.posEquilibV).det) := by
      rw [show M.toChemotaxisPDE.Du * M.toChemotaxisPDE.Dv *
        (M.toChemotaxisPDE.reactJacobian M.posEquilibU M.posEquilibV).det =
        (108 / 15625 * t) / 4 by linarith]; positivity
    have hB_lt : M.toChemotaxisPDE.dispersionA M.posEquilibU M.posEquilibV +
        M.toChemotaxisPDE.beta * M.toChemotaxisPDE.reactJacobian M.posEquilibU M.posEquilibV 1 0 *
          M.toChemotaxisPDE.ell M.posEquilibU <
        2 * Real.sqrt (M.toChemotaxisPDE.Du * M.toChemotaxisPDE.Dv *
          (M.toChemotaxisPDE.reactJacobian M.posEquilibU M.posEquilibV).det) := by
      have hdisc' := hdisc
      rw [ChemotaxisPDE.dispersionDisc_def] at hdisc'
      have hsq_rad : (2 * Real.sqrt (M.toChemotaxisPDE.Du * M.toChemotaxisPDE.Dv *
          (M.toChemotaxisPDE.reactJacobian M.posEquilibU M.posEquilibV).det)) ^ 2 =
          4 * M.toChemotaxisPDE.Du * M.toChemotaxisPDE.Dv *
            (M.toChemotaxisPDE.reactJacobian M.posEquilibU M.posEquilibV).det := by
        rw [mul_pow, Real.sq_sqrt hprod_nn]; ring
      exact lt_of_abs_lt ((sq_lt_sq₀ (abs_nonneg _) hrad_pos.le).mp
        (by rw [sq_abs]; linarith))
    have hmul_neg : M.k1 * Real.sqrt (M.c / M.q) * (M.beta - M.critBeta) < 0 := by linarith
    nlinarith
  refine ⟨hp, hthresh, hcrit, hdisc, fun k2 hk2 ↦ ⟨?_, ?_⟩⟩
  · exact dispersionPoly_pos_of_dispersionDisc_neg
      (MomosParameters.hasPosDiff_toChemotaxisPDE hk) hdisc k2
  · rw [ChemotaxisPDE.modeDiscriminant_eq, MomosParameters.reactJacobian_posEquilib_zero_one hk,
      MomosParameters.reactJacobian_posEquilib_one_zero hk, MomosParameters.toChemotaxisPDE_Du,
      MomosParameters.toChemotaxisPDE_Dv, MomosParameters.toChemotaxisPDE_beta,
      MomosParameters.toChemotaxisPDE_ell]
    have hu0 : 0 < M.posEquilibU := MomosParameters.posEquilibU_pos hk
    have hsq_nn : 0 ≤ (M.toChemotaxisPDE.reactJacobian M.posEquilibU M.posEquilibV 0 0 -
        M.toChemotaxisPDE.reactJacobian M.posEquilibU M.posEquilibV 1 1 +
        k2 * (M.Dv - M.Du)) ^ 2 := sq_nonneg _
    have hterm_pos : 0 < 4 * M.k1 * (M.k2 + k2 * (M.beta * M.posEquilibU)) := by
      simp only [M, MomosParameters.momosBenchmark_k1, MomosParameters.momosBenchmark_k2,
        MomosParameters.momosBenchmark_beta]; positivity
    linarith

/-- Exact evaluation of the 2D gradient-heterogeneity functional on a one-dimensional Neumann
cosine mode `u₀ + a cos(k x₀)` over the square `[0, L]²`:
`heterogeneity2D L (fun x ↦ u₀ + a * Real.cos (k * x.ofLp 0)) = |a * k| * √(L² / 2)`. -/
theorem heterogeneity2D_cos_eq {L u₀ a k : ℝ} (hL : 0 ≤ L) (hk : k ≠ 0) {m : ℕ}
    (hm : k * L = (m : ℝ) * Real.pi) :
    heterogeneity2D L (fun x ↦ u₀ + a * Real.cos (k * x.ofLp 0)) =
      |a * k| * Real.sqrt (L ^ 2 / 2) := by
  let e₀ : Space2D := WithLp.toLp 2 ![1, 0]
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e₀]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  have hinner : ∀ y : Space2D, ⟪e₀, y⟫_ℝ = y.ofLp 0 := fun y ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e₀]
  have hgrad0 : ∀ x : Space2D, HasGradientAt (fun y : Space2D ↦ y.ofLp 0) e₀ x := fun x ↦ by
    have hfn : (fun y : Space2D ↦ y.ofLp 0) = innerSL ℝ e₀ := by ext y; simp [hinner y]
    rw [hasGradientAt_iff_hasFDerivAt, hfn]
    exact (innerSL ℝ e₀).hasFDerivAt.congr_fderiv (by ext v; simp)
  have hnorm_sq : ∀ x : Space2D,
      ‖∇ (fun y : Space2D ↦ u₀ + a * Real.cos (k * y.ofLp 0)) x‖ ^ 2 =
        (a * k) ^ 2 * Real.sin (k * x.ofLp 0) ^ 2 := fun x ↦ by
    have hcos : HasDerivAt (fun t : ℝ ↦ u₀ + a * Real.cos (k * t))
        (-(a * k) * Real.sin (k * x.ofLp 0)) (x.ofLp 0) :=
      ((hasDerivAt_const (x.ofLp 0) u₀).fun_add (hasDerivAt_cos_mul a k (x.ofLp 0))).congr_deriv
        (by ring)
    have hgrad : ∇ (fun y : Space2D ↦ u₀ + a * Real.cos (k * y.ofLp 0)) x =
        (-(a * k) * Real.sin (k * x.ofLp 0)) • e₀ :=
      (HasDerivAt.comp_hasGradientAt (f := fun t : ℝ ↦ u₀ + a * Real.cos (k * t))
        (g := fun y : Space2D ↦ y.ofLp 0) hcos (hgrad0 x)).gradient
    rw [hgrad, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, sq_abs]; ring
  let e : Space2D ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.piFinTwo fun _ ↦ ℝ)
  have he_mp : MeasurePreserving e (volume : Measure Space2D) (volume : Measure (ℝ × ℝ)) :=
    (MeasureTheory.volume_preserving_piFinTwo fun _ : Fin 2 ↦ ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  have hpre : squareDomain L = e ⁻¹' (Set.Icc 0 L ×ˢ Set.Icc 0 L) := by
    ext x; simp only [mem_squareDomain_iff, mem_preimage, mem_prod, mem_Icc, e]; tauto
  have hint_prod :
      ∫ x in squareDomain L, (a * k) ^ 2 * Real.sin (k * x.ofLp 0) ^ 2 =
        (∫ t in Set.Icc 0 L, (a * k) ^ 2 * Real.sin (k * t) ^ 2) *
          (∫ _ in Set.Icc 0 L, (1 : ℝ)) := by
    rw [show (fun x : Space2D ↦ (a * k) ^ 2 * Real.sin (k * x.ofLp 0) ^ 2) =
        fun x ↦ (fun t : ℝ ↦ (a * k) ^ 2 * Real.sin (k * t) ^ 2) (e x).1 *
          (fun _ : ℝ ↦ (1 : ℝ)) (e x).2 by ext x; simp [e],
      hpre, he_mp.setIntegral_preimage_emb e.measurableEmbedding
        (fun z : ℝ × ℝ ↦ ((a * k) ^ 2 * Real.sin (k * z.1) ^ 2) * (1 : ℝ))
        (Set.Icc 0 L ×ˢ Set.Icc 0 L), Measure.volume_eq_prod]
    exact setIntegral_prod_mul (fun t : ℝ ↦ (a * k) ^ 2 * Real.sin (k * t) ^ 2)
      (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc 0 L) (Set.Icc 0 L)
  have hint1 : ∫ t in Set.Icc 0 L, (a * k) ^ 2 * Real.sin (k * t) ^ 2 =
      (a * k) ^ 2 * (L / 2) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun t : ℝ ↦ Real.sin t ^ 2) hk,
      smul_eq_mul, mul_zero, integral_sin_sq, Real.sin_zero, zero_mul, sub_zero, zero_sub,
      show Real.sin (k * L) = 0 by rw [hm, Real.sin_nat_mul_pi], zero_mul, neg_zero, zero_add]
    field_simp [hk]
  have hint2 : ∫ _ in Set.Icc 0 L, (1 : ℝ) = L := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
  rw [heterogeneity2D_def]; simp_rw [hnorm_sq]
  rw [hint_prod, hint1, hint2, show (a * k) ^ 2 * (L / 2) * L = (a * k) ^ 2 * (L ^ 2 / 2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- Strict positivity of the 2D gradient-heterogeneity functional on any non-constant Neumann
cosine mode `u₀ + a cos(k x₀)` on `[0, L]²` (`0 < L`, `a ≠ 0`, `k ≠ 0`, `k L = m π`). -/
theorem heterogeneity2D_cos_pos {L u₀ a k : ℝ} (hL : 0 < L) (ha : a ≠ 0) (hk : k ≠ 0)
    {m : ℕ} (hm : k * L = (m : ℝ) * Real.pi) :
    0 < heterogeneity2D L (fun x ↦ u₀ + a * Real.cos (k * x.ofLp 0)) := by
  rw [heterogeneity2D_cos_eq hL.le hk hm]; positivity

end Papers.arxiv_2501_08757

end
