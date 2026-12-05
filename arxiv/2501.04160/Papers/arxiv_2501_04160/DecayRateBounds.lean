module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cristian F. Nino, Omkar Sudhir Patil, Christopher D. Petersen, Sean Phillips, and Warren E. Dixon,
"Collaborative Spacecraft Servicing under Partial Feedback using Lyapunov-based Deep Neural
Networks", arXiv:2501.04160 (v1), https://arxiv.org/abs/2501.04160. Original paper copyright (c)
2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2501_04160.LyapunovBounds

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Decay Rate Constants and Quadratic Lyapunov Derivative Inequality (`eq:Vdot-1`–`eq:vDot-3`)

This module formalizes the decay rate constants `\alpha_1, \dots, \alpha_6`, minimum exponential
decay rate `\lambda_3`, ultimate-boundedness residual `\delta`, and the quadratic Young-inequality
and completing-the-square Lyapunov derivative bound (`\dot{V} \le -\lambda_3 \Vert z \Vert^2 +`
`\delta \le -(\lambda_3 / \lambda_2) V + \delta`) from Section 5 of `arXiv:2501.04160v1`.

## Main declarations

- `alpha1Rate`, `alpha2Rate`, `alpha3Rate`, `alpha4Rate`, `alpha5Rate`, `alpha6Rate`
- `minDecayRate`, `uubDisturbanceBound`, `lyapunovV_deriv_le_affine`

## Source correspondence

- Section 5 (`\label{eq:Vdot-1}`, `\label{eq:vDot-1}`, `\label{eq:vDot-2}`, `\label{eq:vDot-3}`,
  lines 857–866 and 939–991): `alpha1Rate`, `alpha2Rate`, `alpha3Rate`, `alpha4Rate`,
  `alpha5Rate`, `alpha6Rate`, `minDecayRate`, `uubDisturbanceBound`, `lyapunovV_deriv_le_affine`.

The decay rates `alpha1Rate`–`alpha6Rate` and residual `uubDisturbanceBound` hold for arbitrary
`0 < k_1` by retaining `(1 - k_1^2) r^\top e` from `eq:Vdot` via Young's inequality, accounting
for all cross-terms from `\tilde{f}` and `\tilde{r}^\top \mathcal{H} \tilde{f}`, and including
the factor `N` in `k_6 N \overline{\theta}^2 \overline{\lambda}_{\mathcal{J}}`.
-/

@[expose] public section

namespace Papers.arxiv_2501_04160

/-! ### 1. Stability Decay Rates `\alpha_1, \dots, \alpha_6`, `\lambda_3`, and `\delta` -/

section DecayRates

/-- Repaired stability decay rate `\alpha_1` for general `0 < k_1` (`main.tex` line 861 &
`Errata.lean`). -/
noncomputable def alpha1Rate (k1 L N lamHBar LPhi : ℝ) : ℝ :=
  2 * k1 - k1 * |1 - k1 ^ 2| / (1 + |1 - k1 ^ 2|) - 2 * k1 * lamHBar * LPhi -
    L * N * (1 + k1) * (lamHBar + 1) * (2 * lamHBar + 1)

lemma alpha1Rate_def (k1 L N lamHBar LPhi : ℝ) :
    alpha1Rate k1 L N lamHBar LPhi =
      2 * k1 - k1 * |1 - k1 ^ 2| / (1 + |1 - k1 ^ 2|) - 2 * k1 * lamHBar * LPhi -
        L * N * (1 + k1) * (lamHBar + 1) * (2 * lamHBar + 1) := rfl

/-- Repaired stability decay rate `\alpha_2` for general `0 < k_1` (`main.tex` line 862 &
`Errata.lean`). -/
noncomputable def alpha2Rate (k1 k2 k3 L N lamHMin lamHBar LPhi : ℝ) : ℝ :=
  k2 * lamHMin - k2 -
    L * N * (2 * k3 + 2 * (2 * lamHBar + 1) + (1 + k1) * (2 * lamHBar + 1) +
      (2 * lamHBar ^ 2 + lamHBar) + 4) -
    LPhi * (1 + lamHBar) - 2 * k1 - |1 - k1 ^ 2| * (1 + |1 - k1 ^ 2|) / k1

lemma alpha2Rate_def (k1 k2 k3 L N lamHMin lamHBar LPhi : ℝ) :
    alpha2Rate k1 k2 k3 L N lamHMin lamHBar LPhi =
      k2 * lamHMin - k2 -
        L * N * (2 * k3 + 2 * (2 * lamHBar + 1) + (1 + k1) * (2 * lamHBar + 1) +
          (2 * lamHBar ^ 2 + lamHBar) + 4) -
        LPhi * (1 + lamHBar) - 2 * k1 - |1 - k1 ^ 2| * (1 + |1 - k1 ^ 2|) / k1 := rfl

/-- Repaired stability decay rate `\alpha_3` (`main.tex` line 863 & `Errata.lean`). -/
def alpha3Rate (k3 L N lamHBar LPhi : ℝ) : ℝ :=
  k3 * (2 - LPhi - 2 * L * N * (lamHBar + 1))

lemma alpha3Rate_def (k3 L N lamHBar LPhi : ℝ) :
    alpha3Rate k3 L N lamHBar LPhi =
      k3 * (2 - LPhi - 2 * L * N * (lamHBar + 1)) := rfl

/-- Repaired stability decay rate `\alpha_4` for general `k_1` (`main.tex` line 864 &
`Errata.lean`). -/
def alpha4Rate (k1 k2 k3 k4 L N lamHBar LPhi : ℝ) : ℝ :=
  k4 - k2 - L * N * ((2 * k3 + 4 + (1 + k1) * (2 * lamHBar + 1)) + 2) * lamHBar -
    L * N * (2 * lamHBar ^ 2 + lamHBar) - LPhi - 2 * L * N

lemma alpha4Rate_def (k1 k2 k3 k4 L N lamHBar LPhi : ℝ) :
    alpha4Rate k1 k2 k3 k4 L N lamHBar LPhi =
      k4 - k2 - L * N * ((2 * k3 + 4 + (1 + k1) * (2 * lamHBar + 1)) + 2) * lamHBar -
        L * N * (2 * lamHBar ^ 2 + lamHBar) - LPhi - 2 * L * N := rfl

/-- Repaired stability decay rate `\alpha_5` (`main.tex` line 865 & `Errata.lean`). -/
def alpha5Rate (k5 L N lamHBar LPhi : ℝ) : ℝ :=
  2 * k5 - 2 * L * N * (lamHBar + 1) - LPhi

lemma alpha5Rate_def (k5 L N lamHBar LPhi : ℝ) :
    alpha5Rate k5 L N lamHBar LPhi =
      2 * k5 - 2 * L * N * (lamHBar + 1) - LPhi := rfl

/-- Repaired stability decay rate `\alpha_6` for general `k_1` (`main.tex` line 866 &
`Errata.lean`). -/
def alpha6Rate (k1 k3 k6 lamHBar lamJMin LPhi : ℝ) : ℝ :=
  k6 * lamJMin - LPhi * (k3 + (2 * k1 + 1) * lamHBar + 3)

lemma alpha6Rate_def (k1 k3 k6 lamHBar lamJMin LPhi : ℝ) :
    alpha6Rate k1 k3 k6 lamHBar lamJMin LPhi =
      k6 * lamJMin - LPhi * (k3 + (2 * k1 + 1) * lamHBar + 3) := rfl

/-- Minimum Lyapunov decay rate `\lambda_3 = \frac{1}{2} \min_{i \in [6]} \alpha_i`
(`main.tex` line 858). -/
noncomputable def minDecayRate (α1 α2 α3 α4 α5 α6 : ℝ) : ℝ :=
  (1 / 2 : ℝ) * min (min (min α1 α2) (min α3 α4)) (min α5 α6)

lemma minDecayRate_def (α1 α2 α3 α4 α5 α6 : ℝ) :
    minDecayRate α1 α2 α3 α4 α5 α6 =
      (1 / 2 : ℝ) * min (min (min α1 α2) (min α3 α4)) (min α5 α6) := rfl

/-- Ultimate-boundedness residual constant `\delta` (`main.tex` line 857). -/
noncomputable def uubDisturbanceBound (k2 k4 k6 L N q0Bar q0DotBar ωBar θbar deltaBar DConst
    lamHMin lamHBar lamJMax : ℝ) : ℝ :=
  (deltaBar + N * ωBar + 2 * L * N ^ 2 * (q0Bar + q0DotBar)) ^ 2 / (lamHMin * k2) +
    (lamHBar * DConst + 2 * L * N ^ 2 * lamHBar * (q0Bar + q0DotBar) + N * ωBar * lamHBar) ^ 2 /
      (2 * k4) +
    k6 * (N * θbar ^ 2) * lamJMax

lemma uubDisturbanceBound_def (k2 k4 k6 L N q0Bar q0DotBar ωBar θbar deltaBar DConst
    lamHMin lamHBar lamJMax : ℝ) :
    uubDisturbanceBound k2 k4 k6 L N q0Bar q0DotBar ωBar θbar deltaBar DConst
        lamHMin lamHBar lamJMax =
      (deltaBar + N * ωBar + 2 * L * N ^ 2 * (q0Bar + q0DotBar)) ^ 2 / (lamHMin * k2) +
        (lamHBar * DConst + 2 * L * N ^ 2 * lamHBar * (q0Bar + q0DotBar) +
            N * ωBar * lamHBar) ^ 2 / (2 * k4) +
        k6 * (N * θbar ^ 2) * lamJMax := rfl

private lemma young_mul_le {c x y : ℝ} (hc : 0 ≤ c) :
    2 * c * (x * y) ≤ c * (x ^ 2 + y ^ 2) := by
  nlinarith [mul_nonneg hc (sq_nonneg (x - y))]

private lemma young_k1_cross_le {k1 eNorm rNorm : ℝ} (hk1 : 0 < k1) :
    |1 - k1 ^ 2| * (eNorm * rNorm) ≤
      (1 / 2 : ℝ) * (k1 * |1 - k1 ^ 2| / (1 + |1 - k1 ^ 2|)) * eNorm ^ 2 +
        (1 / 2 : ℝ) * (|1 - k1 ^ 2| * (1 + |1 - k1 ^ 2|) / k1) * rNorm ^ 2 := by
  have hu : 0 ≤ |1 - k1 ^ 2| := abs_nonneg _
  have h1u : 0 < 1 + |1 - k1 ^ 2| := by linarith
  have hden : 0 < 2 * (1 + |1 - k1 ^ 2|) * k1 := by positivity
  refine le_of_mul_le_mul_right ?_ hden
  have hlhs :
      (|1 - k1 ^ 2| * (eNorm * rNorm)) * (2 * (1 + |1 - k1 ^ 2|) * k1) =
        |1 - k1 ^ 2| * (2 * (k1 * eNorm) * ((1 + |1 - k1 ^ 2|) * rNorm)) := by
    ring
  have hrhs :
      ((1 / 2 : ℝ) * (k1 * |1 - k1 ^ 2| / (1 + |1 - k1 ^ 2|)) * eNorm ^ 2 +
          (1 / 2 : ℝ) * (|1 - k1 ^ 2| * (1 + |1 - k1 ^ 2|) / k1) * rNorm ^ 2) *
        (2 * (1 + |1 - k1 ^ 2|) * k1) =
        |1 - k1 ^ 2| * ((k1 * eNorm) ^ 2 + ((1 + |1 - k1 ^ 2|) * rNorm) ^ 2) := by
    field_simp [h1u.ne', hk1.ne']
  have hdiff :
      |1 - k1 ^ 2| * ((k1 * eNorm) ^ 2 + ((1 + |1 - k1 ^ 2|) * rNorm) ^ 2) -
        |1 - k1 ^ 2| * (2 * (k1 * eNorm) * ((1 + |1 - k1 ^ 2|) * rNorm)) =
        |1 - k1 ^ 2| * (k1 * eNorm - (1 + |1 - k1 ^ 2|) * rNorm) ^ 2 := by
    ring
  have hsq : 0 ≤ |1 - k1 ^ 2| * (k1 * eNorm - (1 + |1 - k1 ^ 2|) * rNorm) ^ 2 := by positivity
  rw [hlhs, hrhs]
  linarith only [hdiff, hsq]

private lemma quad_linear_bound {a b x : ℝ} (ha : 0 < a) :
    -(1 / 2 : ℝ) * a * x ^ 2 + b * x ≤ b ^ 2 / (2 * a) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (a * x - b)]

/-- Quadratic Young-inequality & completing-the-square master bound (`eq:Vdot-1`–`eq:vDot-3`,
lines 939–991) for general `0 < k_1`: whenever `z(t) \in \mathcal{D}`, the Lyapunov derivative
satisfies `\dot{V}(z(t)) \le -\lambda_3 \Vert z(t) \Vert^2 + \delta`
`\le -(\lambda_3 / \lambda_2) V(z(t)) + \delta`. -/
theorem lyapunovV_deriv_le_affine
    {eNorm rNorm ηtNorm rtNorm ρNorm θtNorm reCross Vval Vdot : ℝ}
    {k1 k2 k3 k4 k5 k6 L N q0Bar q0DotBar ωBar θbar deltaBar DConst
      lamHMin lamHBar lamJMin lamJMax lam2 : ℝ}
    (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 ≤ k3) (hk4 : 0 < k4) (hk6 : 0 ≤ k6)
    (hL : 0 ≤ L) (hN : 0 ≤ N)
    (hlamHMin : 0 < lamHMin) (hlamHBar : 0 ≤ lamHBar)
    (hlamJMax : 0 ≤ lamJMax)
    {LPhi : ℝ} (hLPhi : 0 ≤ LPhi) (hlam2 : 0 < lam2)
    (hre_le : reCross ≤ |1 - k1 ^ 2| * (eNorm * rNorm))
    (hV_up :
      Vval ≤ lam2 * (eNorm ^ 2 + rNorm ^ 2 + ηtNorm ^ 2 + rtNorm ^ 2 + ρNorm ^ 2 + θtNorm ^ 2))
    (hVdot_le :
      Vdot ≤
        -k1 * eNorm ^ 2 - k2 * lamHMin * rNorm ^ 2 - k3 * ηtNorm ^ 2 - k4 * rtNorm ^ 2 -
          k5 * ρNorm ^ 2 - (1 / 2 : ℝ) * k6 * lamJMin * θtNorm ^ 2 +
          (1 / 2 : ℝ) * k6 * (N * θbar ^ 2) * lamJMax +
          reCross + k2 * rNorm * rtNorm + k1 * rNorm ^ 2 +
          LPhi * θtNorm *
            (rNorm +
              (k1 * lamHBar * eNorm + lamHBar * rNorm + k3 * ηtNorm + rtNorm + ρNorm) +
              k1 * lamHBar * eNorm) +
          lamHBar * rtNorm *
            (DConst +
              L * N * ((1 + k1) * (2 * lamHBar + 1) * eNorm + (2 * lamHBar + 1) * rNorm +
                2 * k3 * ηtNorm + 2 * rtNorm + 2 * ρNorm + 2 * N * (q0Bar + q0DotBar)) +
              N * ωBar) +
          rNorm *
            (deltaBar + N * ωBar +
              L * N * ((1 + k1) * (2 * lamHBar + 1) * eNorm + (2 * lamHBar + 1) * rNorm +
                2 * k3 * ηtNorm + 2 * rtNorm + 2 * ρNorm + 2 * N * (q0Bar + q0DotBar)))) :
    let α1 := alpha1Rate k1 L N lamHBar LPhi
    let α2 := alpha2Rate k1 k2 k3 L N lamHMin lamHBar LPhi
    let α3 := alpha3Rate k3 L N lamHBar LPhi
    let α4 := alpha4Rate k1 k2 k3 k4 L N lamHBar LPhi
    let α5 := alpha5Rate k5 L N lamHBar LPhi
    let α6 := alpha6Rate k1 k3 k6 lamHBar lamJMin LPhi
    let lam3 := minDecayRate α1 α2 α3 α4 α5 α6
    let δ := uubDisturbanceBound k2 k4 k6 L N q0Bar q0DotBar ωBar θbar deltaBar DConst
      lamHMin lamHBar lamJMax
    0 ≤ lam3 →
      Vdot ≤ -lam3 * (eNorm ^ 2 + rNorm ^ 2 + ηtNorm ^ 2 + rtNorm ^ 2 + ρNorm ^ 2 + θtNorm ^ 2) +
          δ ∧
        Vdot ≤ -(lam3 / lam2) * Vval + δ := by
  dsimp only
  intro hlam3_nn
  have y0 :
      reCross ≤
        (1 / 2 : ℝ) * (k1 * |1 - k1 ^ 2| / (1 + |1 - k1 ^ 2|)) * eNorm ^ 2 +
          (1 / 2 : ℝ) * (|1 - k1 ^ 2| * (1 + |1 - k1 ^ 2|) / k1) * rNorm ^ 2 :=
    hre_le.trans (young_k1_cross_le hk1)
  have y1 : 2 * k1 * lamHBar * LPhi * (θtNorm * eNorm) ≤
      k1 * lamHBar * LPhi * (θtNorm ^ 2 + eNorm ^ 2) := by
    linarith only [young_mul_le (c := k1 * lamHBar * LPhi) (x := θtNorm) (y := eNorm)
      (by positivity)]
  have y2 : LPhi * (1 + lamHBar) * (θtNorm * rNorm) ≤
      (1 / 2 : ℝ) * LPhi * (1 + lamHBar) * (θtNorm ^ 2 + rNorm ^ 2) := by
    linarith only [young_mul_le (x := θtNorm) (y := rNorm)
      (by positivity : 0 ≤ (1 / 2 : ℝ) * LPhi * (1 + lamHBar))]
  have y3 : k3 * LPhi * (θtNorm * ηtNorm) ≤
      (1 / 2 : ℝ) * k3 * LPhi * (θtNorm ^ 2 + ηtNorm ^ 2) := by
    linarith only [young_mul_le (x := θtNorm) (y := ηtNorm)
      (by positivity : 0 ≤ (1 / 2 : ℝ) * k3 * LPhi)]
  have y4 : LPhi * (θtNorm * rtNorm) ≤
      (1 / 2 : ℝ) * LPhi * (θtNorm ^ 2 + rtNorm ^ 2) := by
    linarith only [young_mul_le (x := θtNorm) (y := rtNorm)
      (by positivity : 0 ≤ (1 / 2 : ℝ) * LPhi)]
  have y5 : LPhi * (θtNorm * ρNorm) ≤
      (1 / 2 : ℝ) * LPhi * (θtNorm ^ 2 + ρNorm ^ 2) := by
    linarith only [young_mul_le (x := θtNorm) (y := ρNorm)
      (by positivity : 0 ≤ (1 / 2 : ℝ) * LPhi)]
  have y6 : L * N * (1 + k1) * (2 * lamHBar + 1) * (eNorm * rNorm) ≤
      (1 / 2 : ℝ) * L * N * (1 + k1) * (2 * lamHBar + 1) * (eNorm ^ 2 + rNorm ^ 2) := by
    linarith only [young_mul_le (x := eNorm) (y := rNorm)
      (by positivity : 0 ≤ (1 / 2 : ℝ) * L * N * (1 + k1) * (2 * lamHBar + 1))]
  have y7 : L * N * lamHBar * (1 + k1) * (2 * lamHBar + 1) * (eNorm * rtNorm) ≤
      (1 / 2 : ℝ) * L * N * lamHBar * (1 + k1) * (2 * lamHBar + 1) *
        (eNorm ^ 2 + rtNorm ^ 2) := by
    linarith only [young_mul_le (x := eNorm) (y := rtNorm)
      (by positivity : 0 ≤ (1 / 2 : ℝ) * L * N * lamHBar * (1 + k1) * (2 * lamHBar + 1))]
  have y8 : k2 * (rNorm * rtNorm) ≤
      (1 / 2 : ℝ) * k2 * (rNorm ^ 2 + rtNorm ^ 2) := by
    linarith only [young_mul_le (x := rNorm) (y := rtNorm)
      (by positivity : 0 ≤ (1 / 2 : ℝ) * k2)]
  have y9 : 2 * L * N * k3 * (ηtNorm * rNorm) ≤
      L * N * k3 * (ηtNorm ^ 2 + rNorm ^ 2) := by
    linarith only [young_mul_le (x := ηtNorm) (y := rNorm)
      (by positivity : 0 ≤ L * N * k3)]
  have y10 : 2 * L * N * (rtNorm * rNorm) ≤
      L * N * (rtNorm ^ 2 + rNorm ^ 2) := by
    linarith only [young_mul_le (x := rtNorm) (y := rNorm)
      (by positivity : 0 ≤ L * N)]
  have y10b : (2 * lamHBar ^ 2 + lamHBar) * L * N * (rtNorm * rNorm) ≤
      (1 / 2 : ℝ) * (2 * lamHBar ^ 2 + lamHBar) * L * N * (rtNorm ^ 2 + rNorm ^ 2) := by
    linarith only [young_mul_le (x := rtNorm) (y := rNorm)
      (by positivity : 0 ≤ (1 / 2 : ℝ) * (2 * lamHBar ^ 2 + lamHBar) * L * N)]
  have y11 : 2 * L * N * (ρNorm * rNorm) ≤
      L * N * (ρNorm ^ 2 + rNorm ^ 2) := by
    linarith only [young_mul_le (x := ρNorm) (y := rNorm)
      (by positivity : 0 ≤ L * N)]
  have y12 : 2 * k3 * L * N * lamHBar * (ηtNorm * rtNorm) ≤
      k3 * L * N * lamHBar * (ηtNorm ^ 2 + rtNorm ^ 2) := by
    linarith only [young_mul_le (x := ηtNorm) (y := rtNorm)
      (by positivity : 0 ≤ k3 * L * N * lamHBar)]
  have y13 : 2 * L * N * lamHBar * (ρNorm * rtNorm) ≤
      L * N * lamHBar * (ρNorm ^ 2 + rtNorm ^ 2) := by
    linarith only [young_mul_le (x := ρNorm) (y := rtNorm)
      (by positivity : 0 ≤ L * N * lamHBar)]
  set cE : ℝ := k1 * |1 - k1 ^ 2| / (1 + |1 - k1 ^ 2|)
  set cR : ℝ := |1 - k1 ^ 2| * (1 + |1 - k1 ^ 2|) / k1
  set Ar : ℝ := deltaBar + N * ωBar + 2 * L * N ^ 2 * (q0Bar + q0DotBar)
  set Art : ℝ :=
    lamHBar * DConst + 2 * L * N ^ 2 * lamHBar * (q0Bar + q0DotBar) + N * ωBar * lamHBar
  have hsq_r : -(1 / 2 : ℝ) * k2 * lamHMin * rNorm ^ 2 + Ar * rNorm ≤ Ar ^ 2 / (lamHMin * k2) := by
    have hden : 0 < lamHMin * k2 := mul_pos hlamHMin hk2
    have hdiv_le : -(1 / 2 : ℝ) * k2 * lamHMin * rNorm ^ 2 + Ar * rNorm ≤
        Ar ^ 2 / (2 * (lamHMin * k2)) := by
      have h1 := quad_linear_bound (b := Ar) (x := rNorm) hden
      linarith only [h1]
    have h2 : Ar ^ 2 / (2 * (lamHMin * k2)) ≤ Ar ^ 2 / (lamHMin * k2) :=
      div_le_div_of_nonneg_left (sq_nonneg Ar) hden (by linarith)
    exact hdiv_le.trans h2
  have hsq_rt : -(1 / 2 : ℝ) * k4 * rtNorm ^ 2 + Art * rtNorm ≤ Art ^ 2 / (2 * k4) := by
    have h1 := quad_linear_bound (b := Art) (x := rtNorm) hk4
    linarith only [h1]
  have hθ_const : (1 / 2 : ℝ) * k6 * (N * θbar ^ 2) * lamJMax ≤ k6 * (N * θbar ^ 2) * lamJMax := by
    have hpos : 0 ≤ k6 * (N * θbar ^ 2) * lamJMax := by positivity
    linarith only [hpos]
  have hid_lhs :
      reCross +
        LPhi * θtNorm *
          (rNorm +
            (k1 * lamHBar * eNorm + lamHBar * rNorm + k3 * ηtNorm + rtNorm + ρNorm) +
            k1 * lamHBar * eNorm) +
        lamHBar * rtNorm *
          (DConst +
            L * N * ((1 + k1) * (2 * lamHBar + 1) * eNorm + (2 * lamHBar + 1) * rNorm +
              2 * k3 * ηtNorm + 2 * rtNorm + 2 * ρNorm + 2 * N * (q0Bar + q0DotBar)) +
            N * ωBar) +
        rNorm *
          (deltaBar + N * ωBar +
            L * N * ((1 + k1) * (2 * lamHBar + 1) * eNorm + (2 * lamHBar + 1) * rNorm +
              2 * k3 * ηtNorm + 2 * rtNorm + 2 * ρNorm + 2 * N * (q0Bar + q0DotBar))) +
        k2 * rNorm * rtNorm =
      reCross +
        2 * k1 * lamHBar * LPhi * (θtNorm * eNorm) +
        LPhi * (1 + lamHBar) * (θtNorm * rNorm) +
        k3 * LPhi * (θtNorm * ηtNorm) +
        LPhi * (θtNorm * rtNorm) +
        LPhi * (θtNorm * ρNorm) +
        L * N * (1 + k1) * (2 * lamHBar + 1) * (eNorm * rNorm) +
        L * N * lamHBar * (1 + k1) * (2 * lamHBar + 1) * (eNorm * rtNorm) +
        k2 * (rNorm * rtNorm) +
        2 * L * N * k3 * (ηtNorm * rNorm) +
        2 * L * N * (rtNorm * rNorm) +
        (2 * lamHBar ^ 2 + lamHBar) * L * N * (rtNorm * rNorm) +
        2 * L * N * (ρNorm * rNorm) +
        2 * k3 * L * N * lamHBar * (ηtNorm * rtNorm) +
        2 * L * N * lamHBar * (ρNorm * rtNorm) +
        Ar * rNorm + Art * rtNorm +
        L * N * (2 * lamHBar + 1) * rNorm ^ 2 +
        2 * L * N * lamHBar * rtNorm ^ 2 := by
    dsimp only [Ar, Art]
    ring
  have he_id :
      -k1 * eNorm ^ 2 + (1 / 2 : ℝ) * cE * eNorm ^ 2 + k1 * lamHBar * LPhi * eNorm ^ 2 +
        (1 / 2 : ℝ) * L * N * (1 + k1) * (2 * lamHBar + 1) * eNorm ^ 2 +
        (1 / 2 : ℝ) * L * N * lamHBar * (1 + k1) * (2 * lamHBar + 1) * eNorm ^ 2 =
      -(1 / 2 : ℝ) * alpha1Rate k1 L N lamHBar LPhi * eNorm ^ 2 := by
    unfold alpha1Rate
    dsimp only [cE]
    ring
  have hr_id :
      -k2 * lamHMin * rNorm ^ 2 + k1 * rNorm ^ 2 + (1 / 2 : ℝ) * cR * rNorm ^ 2 +
        (1 / 2 : ℝ) * LPhi * (1 + lamHBar) * rNorm ^ 2 +
        (1 / 2 : ℝ) * L * N * (1 + k1) * (2 * lamHBar + 1) * rNorm ^ 2 +
        (1 / 2 : ℝ) * k2 * rNorm ^ 2 + L * N * k3 * rNorm ^ 2 + L * N * rNorm ^ 2 +
        (1 / 2 : ℝ) * (2 * lamHBar ^ 2 + lamHBar) * L * N * rNorm ^ 2 + L * N * rNorm ^ 2 +
        L * N * (2 * lamHBar + 1) * rNorm ^ 2 =
      -(1 / 2 : ℝ) * alpha2Rate k1 k2 k3 L N lamHMin lamHBar LPhi * rNorm ^ 2 -
        (1 / 2 : ℝ) * k2 * lamHMin * rNorm ^ 2 := by
    unfold alpha2Rate
    dsimp only [cR]
    ring
  have hηt_id :
      -k3 * ηtNorm ^ 2 + (1 / 2 : ℝ) * k3 * LPhi * ηtNorm ^ 2 + L * N * k3 * ηtNorm ^ 2 +
        k3 * L * N * lamHBar * ηtNorm ^ 2 =
      -(1 / 2 : ℝ) * alpha3Rate k3 L N lamHBar LPhi * ηtNorm ^ 2 := by
    unfold alpha3Rate
    ring
  have hrt_id :
      -k4 * rtNorm ^ 2 + (1 / 2 : ℝ) * LPhi * rtNorm ^ 2 +
        (1 / 2 : ℝ) * L * N * lamHBar * (1 + k1) * (2 * lamHBar + 1) * rtNorm ^ 2 +
        (1 / 2 : ℝ) * k2 * rtNorm ^ 2 + L * N * rtNorm ^ 2 +
        (1 / 2 : ℝ) * (2 * lamHBar ^ 2 + lamHBar) * L * N * rtNorm ^ 2 +
        k3 * L * N * lamHBar * rtNorm ^ 2 + L * N * lamHBar * rtNorm ^ 2 +
        2 * L * N * lamHBar * rtNorm ^ 2 =
      -(1 / 2 : ℝ) * alpha4Rate k1 k2 k3 k4 L N lamHBar LPhi * rtNorm ^ 2 -
        (1 / 2 : ℝ) * k4 * rtNorm ^ 2 := by
    unfold alpha4Rate
    ring
  have hρ_id :
      -k5 * ρNorm ^ 2 + (1 / 2 : ℝ) * LPhi * ρNorm ^ 2 + L * N * ρNorm ^ 2 +
        L * N * lamHBar * ρNorm ^ 2 =
      -(1 / 2 : ℝ) * alpha5Rate k5 L N lamHBar LPhi * ρNorm ^ 2 := by
    unfold alpha5Rate
    ring
  have hθt_id :
      -(1 / 2 : ℝ) * k6 * lamJMin * θtNorm ^ 2 + k1 * lamHBar * LPhi * θtNorm ^ 2 +
        (1 / 2 : ℝ) * LPhi * (1 + lamHBar) * θtNorm ^ 2 +
        (1 / 2 : ℝ) * k3 * LPhi * θtNorm ^ 2 + (1 / 2 : ℝ) * LPhi * θtNorm ^ 2 +
        (1 / 2 : ℝ) * LPhi * θtNorm ^ 2 =
      -(1 / 2 : ℝ) * alpha6Rate k1 k3 k6 lamHBar lamJMin LPhi * θtNorm ^ 2 := by
    unfold alpha6Rate
    ring
  have hquad_bound :
      Vdot ≤
        -(1 / 2 : ℝ) * alpha1Rate k1 L N lamHBar LPhi * eNorm ^ 2 -
          (1 / 2 : ℝ) * alpha2Rate k1 k2 k3 L N lamHMin lamHBar LPhi * rNorm ^ 2 -
          (1 / 2 : ℝ) * alpha3Rate k3 L N lamHBar LPhi * ηtNorm ^ 2 -
          (1 / 2 : ℝ) * alpha4Rate k1 k2 k3 k4 L N lamHBar LPhi * rtNorm ^ 2 -
          (1 / 2 : ℝ) * alpha5Rate k5 L N lamHBar LPhi * ρNorm ^ 2 -
          (1 / 2 : ℝ) * alpha6Rate k1 k3 k6 lamHBar lamJMin LPhi * θtNorm ^ 2 +
          uubDisturbanceBound k2 k4 k6 L N q0Bar q0DotBar ωBar θbar deltaBar DConst
            lamHMin lamHBar lamJMax := by
    have hsplit_e : k1 * lamHBar * LPhi * (θtNorm ^ 2 + eNorm ^ 2) =
        k1 * lamHBar * LPhi * θtNorm ^ 2 + k1 * lamHBar * LPhi * eNorm ^ 2 := by ring
    have hsplit_r : (1 / 2 : ℝ) * LPhi * (1 + lamHBar) * (θtNorm ^ 2 + rNorm ^ 2) =
        (1 / 2 : ℝ) * LPhi * (1 + lamHBar) * θtNorm ^ 2 +
        (1 / 2 : ℝ) * LPhi * (1 + lamHBar) * rNorm ^ 2 := by ring
    have hsplit_η : (1 / 2 : ℝ) * k3 * LPhi * (θtNorm ^ 2 + ηtNorm ^ 2) =
        (1 / 2 : ℝ) * k3 * LPhi * θtNorm ^ 2 + (1 / 2 : ℝ) * k3 * LPhi * ηtNorm ^ 2 := by ring
    have hsplit_rt : (1 / 2 : ℝ) * LPhi * (θtNorm ^ 2 + rtNorm ^ 2) =
        (1 / 2 : ℝ) * LPhi * θtNorm ^ 2 + (1 / 2 : ℝ) * LPhi * rtNorm ^ 2 := by ring
    have hsplit_ρ : (1 / 2 : ℝ) * LPhi * (θtNorm ^ 2 + ρNorm ^ 2) =
        (1 / 2 : ℝ) * LPhi * θtNorm ^ 2 + (1 / 2 : ℝ) * LPhi * ρNorm ^ 2 := by ring
    have hsplit_er :
        (1 / 2 : ℝ) * L * N * (1 + k1) * (2 * lamHBar + 1) * (eNorm ^ 2 + rNorm ^ 2) =
        (1 / 2 : ℝ) * L * N * (1 + k1) * (2 * lamHBar + 1) * eNorm ^ 2 +
        (1 / 2 : ℝ) * L * N * (1 + k1) * (2 * lamHBar + 1) * rNorm ^ 2 := by ring
    have hsplit_ert :
        (1 / 2 : ℝ) * L * N * lamHBar * (1 + k1) * (2 * lamHBar + 1) * (eNorm ^ 2 + rtNorm ^ 2) =
        (1 / 2 : ℝ) * L * N * lamHBar * (1 + k1) * (2 * lamHBar + 1) * eNorm ^ 2 +
        (1 / 2 : ℝ) * L * N * lamHBar * (1 + k1) * (2 * lamHBar + 1) * rtNorm ^ 2 := by ring
    have hsplit_rrt : (1 / 2 : ℝ) * k2 * (rNorm ^ 2 + rtNorm ^ 2) =
        (1 / 2 : ℝ) * k2 * rNorm ^ 2 + (1 / 2 : ℝ) * k2 * rtNorm ^ 2 := by ring
    have hsplit_ηr : L * N * k3 * (ηtNorm ^ 2 + rNorm ^ 2) =
        L * N * k3 * ηtNorm ^ 2 + L * N * k3 * rNorm ^ 2 := by ring
    have hsplit_rtr : L * N * (rtNorm ^ 2 + rNorm ^ 2) =
        L * N * rtNorm ^ 2 + L * N * rNorm ^ 2 := by ring
    have hsplit_rtr2 :
        (1 / 2 : ℝ) * (2 * lamHBar ^ 2 + lamHBar) * L * N * (rtNorm ^ 2 + rNorm ^ 2) =
        (1 / 2 : ℝ) * (2 * lamHBar ^ 2 + lamHBar) * L * N * rtNorm ^ 2 +
        (1 / 2 : ℝ) * (2 * lamHBar ^ 2 + lamHBar) * L * N * rNorm ^ 2 := by ring
    have hsplit_ρr : L * N * (ρNorm ^ 2 + rNorm ^ 2) =
        L * N * ρNorm ^ 2 + L * N * rNorm ^ 2 := by ring
    have hsplit_ηrt : k3 * L * N * lamHBar * (ηtNorm ^ 2 + rtNorm ^ 2) =
        k3 * L * N * lamHBar * ηtNorm ^ 2 + k3 * L * N * lamHBar * rtNorm ^ 2 := by ring
    have hsplit_ρrt : L * N * lamHBar * (ρNorm ^ 2 + rtNorm ^ 2) =
        L * N * lamHBar * ρNorm ^ 2 + L * N * lamHBar * rtNorm ^ 2 := by ring
    have hδ_def :
        uubDisturbanceBound k2 k4 k6 L N q0Bar q0DotBar ωBar θbar deltaBar DConst
          lamHMin lamHBar lamJMax =
        Ar ^ 2 / (lamHMin * k2) + Art ^ 2 / (2 * k4) + k6 * (N * θbar ^ 2) * lamJMax := by
      rw [uubDisturbanceBound_def]
    linarith only [hVdot_le, hid_lhs, y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y10b,
      y11, y12, y13, hsplit_e, hsplit_r, hsplit_η, hsplit_rt, hsplit_ρ, hsplit_er, hsplit_ert,
      hsplit_rrt, hsplit_ηr, hsplit_rtr, hsplit_rtr2, hsplit_ρr, hsplit_ηrt, hsplit_ρrt,
      he_id, hr_id, hηt_id, hrt_id, hρ_id, hθt_id, hsq_r, hsq_rt, hθ_const, hδ_def]
  set α1 := alpha1Rate k1 L N lamHBar LPhi
  set α2 := alpha2Rate k1 k2 k3 L N lamHMin lamHBar LPhi
  set α3 := alpha3Rate k3 L N lamHBar LPhi
  set α4 := alpha4Rate k1 k2 k3 k4 L N lamHBar LPhi
  set α5 := alpha5Rate k5 L N lamHBar LPhi
  set α6 := alpha6Rate k1 k3 k6 lamHBar lamJMin LPhi
  set lam3 := minDecayRate α1 α2 α3 α4 α5 α6
  have hlam3_1 : lam3 ≤ (1 / 2 : ℝ) * α1 := by
    dsimp [lam3, minDecayRate]
    linarith [min_le_left (min (min α1 α2) (min α3 α4)) (min α5 α6),
      min_le_left (min α1 α2) (min α3 α4), min_le_left α1 α2]
  have hlam3_2 : lam3 ≤ (1 / 2 : ℝ) * α2 := by
    dsimp [lam3, minDecayRate]
    linarith [min_le_left (min (min α1 α2) (min α3 α4)) (min α5 α6),
      min_le_left (min α1 α2) (min α3 α4), min_le_right α1 α2]
  have hlam3_3 : lam3 ≤ (1 / 2 : ℝ) * α3 := by
    dsimp [lam3, minDecayRate]
    linarith [min_le_left (min (min α1 α2) (min α3 α4)) (min α5 α6),
      min_le_right (min α1 α2) (min α3 α4), min_le_left α3 α4]
  have hlam3_4 : lam3 ≤ (1 / 2 : ℝ) * α4 := by
    dsimp [lam3, minDecayRate]
    linarith [min_le_left (min (min α1 α2) (min α3 α4)) (min α5 α6),
      min_le_right (min α1 α2) (min α3 α4), min_le_right α3 α4]
  have hlam3_5 : lam3 ≤ (1 / 2 : ℝ) * α5 := by
    dsimp [lam3, minDecayRate]
    linarith [min_le_right (min (min α1 α2) (min α3 α4)) (min α5 α6), min_le_left α5 α6]
  have hlam3_6 : lam3 ≤ (1 / 2 : ℝ) * α6 := by
    dsimp [lam3, minDecayRate]
    linarith [min_le_right (min (min α1 α2) (min α3 α4)) (min α5 α6), min_le_right α5 α6]
  have hstep1 :
      Vdot ≤ -lam3 * (eNorm ^ 2 + rNorm ^ 2 + ηtNorm ^ 2 + rtNorm ^ 2 + ρNorm ^ 2 + θtNorm ^ 2) +
        uubDisturbanceBound k2 k4 k6 L N q0Bar q0DotBar ωBar θbar deltaBar DConst
          lamHMin lamHBar lamJMax := by
    have c1 : lam3 * eNorm ^ 2 ≤ (1 / 2 : ℝ) * α1 * eNorm ^ 2 :=
      mul_le_mul_of_nonneg_right hlam3_1 (sq_nonneg _)
    have c2 : lam3 * rNorm ^ 2 ≤ (1 / 2 : ℝ) * α2 * rNorm ^ 2 :=
      mul_le_mul_of_nonneg_right hlam3_2 (sq_nonneg _)
    have c3 : lam3 * ηtNorm ^ 2 ≤ (1 / 2 : ℝ) * α3 * ηtNorm ^ 2 :=
      mul_le_mul_of_nonneg_right hlam3_3 (sq_nonneg _)
    have c4 : lam3 * rtNorm ^ 2 ≤ (1 / 2 : ℝ) * α4 * rtNorm ^ 2 :=
      mul_le_mul_of_nonneg_right hlam3_4 (sq_nonneg _)
    have c5 : lam3 * ρNorm ^ 2 ≤ (1 / 2 : ℝ) * α5 * ρNorm ^ 2 :=
      mul_le_mul_of_nonneg_right hlam3_5 (sq_nonneg _)
    have c6 : lam3 * θtNorm ^ 2 ≤ (1 / 2 : ℝ) * α6 * θtNorm ^ 2 :=
      mul_le_mul_of_nonneg_right hlam3_6 (sq_nonneg _)
    linarith only [hquad_bound, c1, c2, c3, c4, c5, c6]
  refine ⟨hstep1, ?_⟩
  have hV_div :
      Vval / lam2 ≤ eNorm ^ 2 + rNorm ^ 2 + ηtNorm ^ 2 + rtNorm ^ 2 + ρNorm ^ 2 + θtNorm ^ 2 := by
    rw [div_le_iff₀ hlam2]
    linarith only [hV_up]
  have hneg_mul :
      -lam3 * (eNorm ^ 2 + rNorm ^ 2 + ηtNorm ^ 2 + rtNorm ^ 2 + ρNorm ^ 2 + θtNorm ^ 2) ≤
        -(lam3 / lam2) * Vval := by
    calc -lam3 * (eNorm ^ 2 + rNorm ^ 2 + ηtNorm ^ 2 + rtNorm ^ 2 + ρNorm ^ 2 + θtNorm ^ 2)
        ≤ -lam3 * (Vval / lam2) := mul_le_mul_of_nonpos_left hV_div (neg_nonpos.mpr hlam3_nn)
      _ = -(lam3 / lam2) * Vval := by ring
  linarith only [hstep1, hneg_mul]

end DecayRates

end Papers.arxiv_2501_04160
