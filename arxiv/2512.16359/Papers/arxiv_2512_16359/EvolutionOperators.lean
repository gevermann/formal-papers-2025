module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amelie Porfetye, Zhuyan Tang, Shaoshuai
   Chu, Christiane Helzel, Mária Lukáčová-Medvid’ová, "New Fully Discrete Active Flux Methods
   with Truly Multi-Dimensional Evolution Operators and WENO Reconstruction", arXiv:2512.16359,
   https://arxiv.org/abs/2512.16359v1, DOI: https://doi.org/10.1007/s10915-026-03446-x. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.CircleTrapezoidal
public import PaperLib.NumericalAnalysis.Quadrature.CircleTrapezoidalBounds
public import Papers.arxiv_2512_16359.AcousticPDE

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Truly Multi-Dimensional Approximate Evolution Operators for the 2D Acoustic Equations

Formalization of the approximate evolution operators in Sections 2–4 and Appendices A–B of
Porfetye, Tang, Chu, Helzel, and Lukáčová-Medvid'ová (`arXiv:2512.16359v1`), built directly on
the canonical circle quadrature and two-circle extrapolation operators from
`PaperLib.NumericalAnalysis.Quadrature.{CircleTrapezoidal,CircleTrapezoidalBounds}`:

1. **Continuous-Circle Evolution Operators**:
   - `eg2Step`: the third-order bicharacteristic operator $\mathrm{EG2}$ (`\label{eq:eg2}`,
     Section 2.1.2).
   - `egQuadStep`: the quadratic-plane-wave exact evolution operator $\mathrm{EG}^{\mathrm{quad}}$
     (`\label{eq:phiP}`–`\label{eq:vP}`, Section 3), together with its exact identity rewriting the
     $\cos\theta$ and $\sin\theta$ angular integrals via 4-point periodic trapezoidal quadrature.
   - `eg2DeltaStep`: the one-parameter two-circle stabilized family $\mathrm{EG2}_\delta$
     (`\label{eq:eg2_delta}`, Section 4).
   - `eg2DeltaNuStep` and `eg2DeltaNuOpt2Step`: the two-parameter stabilized families
     $\mathrm{EG2}_{\delta,\nu}$ (`\label{eq:EG2nu}`, Option 1 and Option 2, Section 4).
2. **Fully Discrete 8-Point Trapezoidal Operators**:
   - `eg2HatStep`, `eg2DeltaHatStep`, and `eg2DeltaNuHatStep`: the quadrature-accelerated
     operators $\widehat{\mathrm{EG2}}$, $\widehat{\mathrm{EG2}}_\delta$, and
     $\widehat{\mathrm{EG2}}_{\delta,\nu}$ using $n = 8$ equidistant nodes along the base circles
     (Section 4, line 710; Appendix B, line 1614).
3. **Parameter Reductions, Quadrature Lemmas, and Non-Stationarity Witness**:
   - Exact reductions `eg2DeltaStep_zero`, `eg2DeltaNuStep_zero_nu`, `eg2DeltaNuStep_zero_zero`,
     `eg2DeltaNuOpt2Step_zero_nu`.
   - Specializations of Lemma 4.1, Remark 4.2, and Lemma A.1 for $n = 4$ and $n = 8$.
   - Explicit smooth stationary acoustic state (`p = 0`, `u(x, y) = -y⁴`, `v = 0`) demonstrating
     that $\mathrm{EG2}$, $\mathrm{EG}^{\mathrm{quad}}$, $\mathrm{EG2}_\delta$, and both options of
     $\mathrm{EG2}_{\delta,\nu}$ do not preserve all stationary states (Section 2.1.2 and
     Section 4.3).

## Main declarations

- Operators: `eg2Step`, `egQuadStep`, `eg2DeltaStep`, `eg2DeltaNuStep`, `eg2DeltaNuOpt2Step`,
  `eg2HatStep`, `eg2DeltaHatStep`, `eg2DeltaNuHatStep`.
- Structural & reduction identities: `egQuadStep_eq_eg2Step_with_quad4`, `eg2DeltaStep_zero`,
  `eg2DeltaNuStep_zero_nu`, `eg2DeltaNuStep_zero_zero`, `eg2DeltaNuOpt2Step_zero_nu`,
  `eg2DeltaHatStep_zero`, `eg2DeltaNuHatStep_zero_nu`.
- Quadrature lemmas: `twoCirclePointApprox_error_C3`, `twoCirclePointApprox_error_C4`,
  `trapezoidalQuad4_error_C3`, `trapezoidalQuad8_error_C3`.
- Non-stationarity witness: `isClassicalAcousticSol_quarticShear`,
  `eg2Step_quarticShear_u_at_zero`, `approximate_operators_not_stationary_preserving`,
  `eg2DeltaNuStep_quarticShear_u_at_zero`, `eg2DeltaNuOpt2Step_quarticShear_u_at_zero`,
  `eg2DeltaNu_operators_not_stationary_preserving`.

## Source correspondence

- `Active_Flux.tex`:
  - `\label{eq:eg2}` (lines 312–328): `eg2Step`.
  - `\label{eq:phiP}`–`\label{eq:vP}` (lines 616–623): `egQuadStep`,
    `egQuadStep_eq_eg2Step_with_quad4`.
  - `\label{th:approximation_of_pv}` & Remark 4.2 (lines 632–664): `twoCirclePointApprox_error_C3`,
    `twoCirclePointApprox_error_C4`.
  - `\label{eq:eg2_delta}` (lines 666–674): `eg2DeltaStep`, `eg2DeltaStep_zero`.
  - `\label{eq:EG2nu}` & Option 2 (lines 677–709): `eg2DeltaNuStep`, `eg2DeltaNuOpt2Step`.
  - Line 710 & Section B (line 1614): `eg2HatStep`, `eg2DeltaHatStep`, `eg2DeltaNuHatStep`.
  - `\label{sec:vortex}` (line 1142): `approximate_operators_not_stationary_preserving`,
    `eg2DeltaNu_operators_not_stationary_preserving`.
  - `\label{lem}` (lines 1496–1530): `trapezoidalQuad4_error_C3`, `trapezoidalQuad8_error_C3`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Quadrature Set
open scoped ContDiff Real

namespace Papers.arxiv_2512_16359

/-! ### 1. Continuous-Circle Evolution Operators -/

section ContinuousOperators

/-- The $\mathrm{EG2}$ approximate evolution operator (`\label{eq:eg2}`, Section 2.1.2) advancing
$(p_0, u_0, v_0)$ at point `q = (x, y)` over time step `Δt` with sound speed `c` along the base
circle of radius $R = c \Delta t$. -/
def eg2Step (c Δt : ℝ) (p₀ u₀ v₀ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let R := c * Δt
  let p_new :=
    (1 / Real.pi) * (∫ θ in (0 : ℝ)..(2 * Real.pi),
      p₀ (circlePoint q R θ) - u₀ (circlePoint q R θ) * Real.cos θ -
        v₀ (circlePoint q R θ) * Real.sin θ) - p₀ q
  let u_new :=
    (1 / Real.pi) * (∫ θ in (0 : ℝ)..(2 * Real.pi),
      -p₀ (circlePoint q R θ) * Real.cos θ +
        u₀ (circlePoint q R θ) * (2 * Real.cos θ ^ 2 - 1 / 2) +
        2 * v₀ (circlePoint q R θ) * Real.sin θ * Real.cos θ)
  let v_new :=
    (1 / Real.pi) * (∫ θ in (0 : ℝ)..(2 * Real.pi),
      -p₀ (circlePoint q R θ) * Real.sin θ +
        2 * u₀ (circlePoint q R θ) * Real.sin θ * Real.cos θ +
        v₀ (circlePoint q R θ) * (2 * Real.sin θ ^ 2 - 1 / 2))
  (p_new, u_new, v_new)

/-- The $\mathrm{EG}^{\mathrm{quad}}$ evolution operator (`\label{eq:phiP}`–`\label{eq:vP}`,
Section 3), which reproduces quadratic plane waves exactly by evaluating the $\cos\theta$ and
$\sin\theta$ angular integrals at the four cardinal angles $0, \pi/2, \pi, 3\pi/2$. -/
def egQuadStep (c Δt : ℝ) (p₀ u₀ v₀ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let R := c * Δt
  let p_new :=
    -p₀ q + (1 / Real.pi) * (∫ θ in (0 : ℝ)..(2 * Real.pi), p₀ (circlePoint q R θ)) -
      (1 / 2 : ℝ) * (u₀ (circlePoint q R 0) - u₀ (circlePoint q R Real.pi)) -
      (1 / 2 : ℝ) * (v₀ (circlePoint q R (Real.pi / 2)) - v₀ (circlePoint q R (3 * Real.pi / 2)))
  let u_new :=
    -(1 / 2 : ℝ) * (p₀ (circlePoint q R 0) - p₀ (circlePoint q R Real.pi)) +
      (1 / Real.pi) * (∫ θ in (0 : ℝ)..(2 * Real.pi),
        u₀ (circlePoint q R θ) * (2 * Real.cos θ ^ 2 - 1 / 2) +
          2 * v₀ (circlePoint q R θ) * Real.sin θ * Real.cos θ)
  let v_new :=
    -(1 / 2 : ℝ) * (p₀ (circlePoint q R (Real.pi / 2)) - p₀ (circlePoint q R (3 * Real.pi / 2))) +
      (1 / Real.pi) * (∫ θ in (0 : ℝ)..(2 * Real.pi),
        v₀ (circlePoint q R θ) * (2 * Real.sin θ ^ 2 - 1 / 2) +
          2 * u₀ (circlePoint q R θ) * Real.sin θ * Real.cos θ)
  (p_new, u_new, v_new)

/-- One-parameter stabilized evolution operator $\mathrm{EG2}_\delta$ (`\label{eq:eg2_delta}`,
Section 4), replacing the center pressure value $p(P')$ in $\mathrm{EG2}$ by the two-circle
Richardson approximation `Quadrature.twoCirclePointApprox` of radius
$R_\delta = \delta c \Delta t$. -/
def eg2DeltaStep (δ c Δt : ℝ) (p₀ u₀ v₀ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let step := eg2Step c Δt p₀ u₀ v₀ q
  (step.1 + p₀ q - twoCirclePointApprox p₀ q (δ * c * Δt), step.2.1, step.2.2)

/-- Two-parameter stabilized evolution operator $\mathrm{EG2}_{\delta,\nu}$ (`\label{eq:EG2nu}`,
Section 4, Option 1), adding the two-circle velocity correction
$-\bigl(\mathbf{u}(P') - \mathcal{A}_\nu(\mathbf{u})\bigr)$ of radius $R_\nu = \nu c \Delta t$. -/
def eg2DeltaNuStep (δ ν c Δt : ℝ) (p₀ u₀ v₀ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let step := eg2Step c Δt p₀ u₀ v₀ q
  (step.1 + p₀ q - twoCirclePointApprox p₀ q (δ * c * Δt),
   step.2.1 - (u₀ q - twoCirclePointApprox u₀ q (ν * c * Δt)),
   step.2.2 - (v₀ q - twoCirclePointApprox v₀ q (ν * c * Δt)))

/-- Two-parameter stabilized evolution operator $\mathrm{EG2}_{\delta,\nu}$ (Section 4, Option 2,
lines 694–709), adding $+\bigl(\mathbf{u}(P') - \mathcal{A}_\nu(\mathbf{u})\bigr)$. -/
def eg2DeltaNuOpt2Step (δ ν c Δt : ℝ) (p₀ u₀ v₀ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let step := eg2Step c Δt p₀ u₀ v₀ q
  (step.1 + p₀ q - twoCirclePointApprox p₀ q (δ * c * Δt),
   step.2.1 + (u₀ q - twoCirclePointApprox u₀ q (ν * c * Δt)),
   step.2.2 + (v₀ q - twoCirclePointApprox v₀ q (ν * c * Δt)))

theorem eg2Step_def (c Δt : ℝ) (p₀ u₀ v₀ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    eg2Step c Δt p₀ u₀ v₀ q =
      let R := c * Δt
      ((1 / Real.pi) * (∫ θ in (0 : ℝ)..(2 * Real.pi),
          p₀ (circlePoint q R θ) - u₀ (circlePoint q R θ) * Real.cos θ -
            v₀ (circlePoint q R θ) * Real.sin θ) - p₀ q,
       (1 / Real.pi) * (∫ θ in (0 : ℝ)..(2 * Real.pi),
          -p₀ (circlePoint q R θ) * Real.cos θ +
            u₀ (circlePoint q R θ) * (2 * Real.cos θ ^ 2 - 1 / 2) +
            2 * v₀ (circlePoint q R θ) * Real.sin θ * Real.cos θ),
       (1 / Real.pi) * (∫ θ in (0 : ℝ)..(2 * Real.pi),
          -p₀ (circlePoint q R θ) * Real.sin θ +
            2 * u₀ (circlePoint q R θ) * Real.sin θ * Real.cos θ +
            v₀ (circlePoint q R θ) * (2 * Real.sin θ ^ 2 - 1 / 2))) := rfl

theorem egQuadStep_def (c Δt : ℝ) (p₀ u₀ v₀ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    egQuadStep c Δt p₀ u₀ v₀ q =
      let R := c * Δt
      (-p₀ q + (1 / Real.pi) * (∫ θ in (0 : ℝ)..(2 * Real.pi), p₀ (circlePoint q R θ)) -
          (1 / 2 : ℝ) * (u₀ (circlePoint q R 0) - u₀ (circlePoint q R Real.pi)) -
          (1 / 2 : ℝ) *
            (v₀ (circlePoint q R (Real.pi / 2)) - v₀ (circlePoint q R (3 * Real.pi / 2))),
       -(1 / 2 : ℝ) * (p₀ (circlePoint q R 0) - p₀ (circlePoint q R Real.pi)) +
          (1 / Real.pi) * (∫ θ in (0 : ℝ)..(2 * Real.pi),
            u₀ (circlePoint q R θ) * (2 * Real.cos θ ^ 2 - 1 / 2) +
              2 * v₀ (circlePoint q R θ) * Real.sin θ * Real.cos θ),
       -(1 / 2 : ℝ) *
            (p₀ (circlePoint q R (Real.pi / 2)) - p₀ (circlePoint q R (3 * Real.pi / 2))) +
          (1 / Real.pi) * (∫ θ in (0 : ℝ)..(2 * Real.pi),
            v₀ (circlePoint q R θ) * (2 * Real.sin θ ^ 2 - 1 / 2) +
              2 * u₀ (circlePoint q R θ) * Real.sin θ * Real.cos θ)) := rfl

theorem eg2DeltaStep_def (δ c Δt : ℝ) (p₀ u₀ v₀ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    eg2DeltaStep δ c Δt p₀ u₀ v₀ q =
      let step := eg2Step c Δt p₀ u₀ v₀ q
      (step.1 + p₀ q - twoCirclePointApprox p₀ q (δ * c * Δt), step.2.1, step.2.2) := rfl

theorem eg2DeltaNuStep_def (δ ν c Δt : ℝ) (p₀ u₀ v₀ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    eg2DeltaNuStep δ ν c Δt p₀ u₀ v₀ q =
      let step := eg2Step c Δt p₀ u₀ v₀ q
      (step.1 + p₀ q - twoCirclePointApprox p₀ q (δ * c * Δt),
       step.2.1 - (u₀ q - twoCirclePointApprox u₀ q (ν * c * Δt)),
       step.2.2 - (v₀ q - twoCirclePointApprox v₀ q (ν * c * Δt))) := rfl

theorem eg2DeltaNuOpt2Step_def (δ ν c Δt : ℝ) (p₀ u₀ v₀ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    eg2DeltaNuOpt2Step δ ν c Δt p₀ u₀ v₀ q =
      let step := eg2Step c Δt p₀ u₀ v₀ q
      (step.1 + p₀ q - twoCirclePointApprox p₀ q (δ * c * Δt),
       step.2.1 + (u₀ q - twoCirclePointApprox u₀ q (ν * c * Δt)),
       step.2.2 + (v₀ q - twoCirclePointApprox v₀ q (ν * c * Δt))) := rfl

/-- At $\delta = 0$, $\mathrm{EG2}_0$ reduces identically to $\mathrm{EG2}$ (Section 4,
line 674). -/
@[simp]
theorem eg2DeltaStep_zero (c Δt : ℝ) (p₀ u₀ v₀ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    eg2DeltaStep 0 c Δt p₀ u₀ v₀ q = eg2Step c Δt p₀ u₀ v₀ q := by
  simp [eg2DeltaStep]

/-- At $\nu = 0$, $\mathrm{EG2}_{\delta,0}$ (Option 1) reduces identically to
$\mathrm{EG2}_\delta$. -/
@[simp]
theorem eg2DeltaNuStep_zero_nu (δ c Δt : ℝ) (p₀ u₀ v₀ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    eg2DeltaNuStep δ 0 c Δt p₀ u₀ v₀ q = eg2DeltaStep δ c Δt p₀ u₀ v₀ q := by
  simp [eg2DeltaNuStep, eg2DeltaStep]

/-- At $(\delta, \nu) = (0, 0)$, $\mathrm{EG2}_{0,0}$ reduces identically to $\mathrm{EG2}$. -/
theorem eg2DeltaNuStep_zero_zero (c Δt : ℝ) (p₀ u₀ v₀ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    eg2DeltaNuStep 0 0 c Δt p₀ u₀ v₀ q = eg2Step c Δt p₀ u₀ v₀ q := by
  simp

/-- At $\nu = 0$, $\mathrm{EG2}_{\delta,0}$ (Option 2) reduces identically to
$\mathrm{EG2}_\delta$. -/
@[simp]
theorem eg2DeltaNuOpt2Step_zero_nu (δ c Δt : ℝ) (p₀ u₀ v₀ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    eg2DeltaNuOpt2Step δ 0 c Δt p₀ u₀ v₀ q = eg2DeltaStep δ c Δt p₀ u₀ v₀ q := by
  simp [eg2DeltaNuOpt2Step, eg2DeltaStep]

private lemma circleWeightedQuad_four_cos (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) (R : ℝ) :
    circleWeightedQuad 4 Real.cos f q R =
      (Real.pi / 2) * (f (circlePoint q R 0) - f (circlePoint q R Real.pi)) := by
  rw [circleWeightedQuad_def, Fin.sum_univ_four]
  have h0 : circleTrapezoidalNode 4 0 = 0 := by simp [circleTrapezoidalNode_def]
  have h1 : circleTrapezoidalNode 4 1 = Real.pi / 2 := by simp [circleTrapezoidalNode_def]; ring
  have h2 : circleTrapezoidalNode 4 2 = Real.pi := by simp [circleTrapezoidalNode_def]; ring
  have h3 : circleTrapezoidalNode 4 3 = Real.pi + Real.pi / 2 := by
    simp [circleTrapezoidalNode_def]; ring
  rw [h0, h1, h2, h3]
  simp only [Real.cos_zero, Real.cos_pi_div_two, Real.cos_pi, Real.cos_add, Real.sin_pi,
    Real.sin_pi_div_two, smul_eq_mul, one_mul, zero_mul, neg_mul, sub_zero]
  ring

private lemma circleWeightedQuad_four_sin (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) (R : ℝ) :
    circleWeightedQuad 4 Real.sin f q R =
      (Real.pi / 2) *
        (f (circlePoint q R (Real.pi / 2)) - f (circlePoint q R (3 * Real.pi / 2))) := by
  rw [circleWeightedQuad_def, Fin.sum_univ_four]
  have h0 : circleTrapezoidalNode 4 0 = 0 := by simp [circleTrapezoidalNode_def]
  have h1 : circleTrapezoidalNode 4 1 = Real.pi / 2 := by simp [circleTrapezoidalNode_def]; ring
  have h2 : circleTrapezoidalNode 4 2 = Real.pi := by simp [circleTrapezoidalNode_def]; ring
  have h3 : circleTrapezoidalNode 4 3 = Real.pi + Real.pi / 2 := by
    simp [circleTrapezoidalNode_def]; ring
  have h3eq : Real.pi + Real.pi / 2 = 3 * Real.pi / 2 := by ring
  rw [h0, h1, h2, h3, h3eq]
  have hsin3 : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_two]
  simp only [Real.sin_zero, Real.sin_pi_div_two, Real.sin_pi, hsin3, smul_eq_mul, zero_mul,
    one_mul, neg_mul]
  ring

/-- **Quadrature characterization of $\mathrm{EG}^{\mathrm{quad}}$ (Section 3, lines 589–623)**:
for continuous fields $(p_0, u_0, v_0)$, $\mathrm{EG}^{\mathrm{quad}}$ differs from
$\mathrm{EG2}$ solely by replacing the $\cos\theta$- and $\sin\theta$-weighted circle integrals
with their 4-point periodic trapezoidal approximations `circleWeightedQuad 4 Real.cos` and
`circleWeightedQuad 4 Real.sin`. -/
theorem egQuadStep_eq_eg2Step_with_quad4 (c Δt : ℝ) {p₀ u₀ v₀ : ℝ × ℝ → ℝ}
    (hp : Continuous p₀) (hu : Continuous u₀) (hv : Continuous v₀) (q : ℝ × ℝ) :
    let R := c * Δt
    let e2 := eg2Step c Δt p₀ u₀ v₀ q
    let eq := egQuadStep c Δt p₀ u₀ v₀ q
    (eq.1 - e2.1 =
      (1 / Real.pi) *
        ((circleWeightedIntegral Real.cos u₀ q R - circleWeightedQuad 4 Real.cos u₀ q R) +
         (circleWeightedIntegral Real.sin v₀ q R - circleWeightedQuad 4 Real.sin v₀ q R))) ∧
    (eq.2.1 - e2.2.1 =
      (1 / Real.pi) *
        (circleWeightedIntegral Real.cos p₀ q R - circleWeightedQuad 4 Real.cos p₀ q R)) ∧
    (eq.2.2 - e2.2.2 =
      (1 / Real.pi) *
        (circleWeightedIntegral Real.sin p₀ q R - circleWeightedQuad 4 Real.sin p₀ q R)) := by
  intro R e2 eq
  have hp_c : Continuous fun θ ↦ p₀ (circlePoint q R θ) := hp.comp (continuous_circlePoint q R)
  have hu_c : Continuous fun θ ↦ u₀ (circlePoint q R θ) := hu.comp (continuous_circlePoint q R)
  have hv_c : Continuous fun θ ↦ v₀ (circlePoint q R θ) := hv.comp (continuous_circlePoint q R)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  refine ⟨?_, ?_, ?_⟩
  · have hint_p : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        p₀ (circlePoint q R θ) - u₀ (circlePoint q R θ) * Real.cos θ -
          v₀ (circlePoint q R θ) * Real.sin θ) =
        (∫ θ in (0 : ℝ)..(2 * Real.pi), p₀ (circlePoint q R θ)) -
          circleWeightedIntegral Real.cos u₀ q R -
          circleWeightedIntegral Real.sin v₀ q R := by
      have hi1 : IntervalIntegrable (fun θ ↦ p₀ (circlePoint q R θ)) volume 0 (2 * Real.pi) :=
        hp_c.intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun θ ↦ u₀ (circlePoint q R θ) * Real.cos θ) volume 0
          (2 * Real.pi) := (hu_c.mul Real.continuous_cos).intervalIntegrable _ _
      have hi3 : IntervalIntegrable (fun θ ↦ v₀ (circlePoint q R θ) * Real.sin θ) volume 0
          (2 * Real.pi) := (hv_c.mul Real.continuous_sin).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2]
      simp only [circleWeightedIntegral_def, smul_eq_mul, mul_comm (Real.cos _) _,
        mul_comm (Real.sin _) _]
    dsimp [eq, e2, egQuadStep_def, eg2Step_def]
    rw [hint_p, circleWeightedQuad_four_cos, circleWeightedQuad_four_sin]
    field_simp [hpi]; ring
  · have hint_u : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        -p₀ (circlePoint q R θ) * Real.cos θ +
          u₀ (circlePoint q R θ) * (2 * Real.cos θ ^ 2 - 1 / 2) +
          2 * v₀ (circlePoint q R θ) * Real.sin θ * Real.cos θ) =
        -circleWeightedIntegral Real.cos p₀ q R +
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            u₀ (circlePoint q R θ) * (2 * Real.cos θ ^ 2 - 1 / 2) +
              2 * v₀ (circlePoint q R θ) * Real.sin θ * Real.cos θ := by
      have hi1 : IntervalIntegrable (fun θ ↦ -p₀ (circlePoint q R θ) * Real.cos θ) volume 0
          (2 * Real.pi) := ((hp_c.neg).mul Real.continuous_cos).intervalIntegrable _ _
      have hi2a : IntervalIntegrable (fun θ ↦
          u₀ (circlePoint q R θ) * (2 * Real.cos θ ^ 2 - 1 / 2)) volume 0 (2 * Real.pi) :=
        Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
      have hi2b : IntervalIntegrable (fun θ ↦
          2 * v₀ (circlePoint q R θ) * Real.sin θ * Real.cos θ) volume 0 (2 * Real.pi) :=
        Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
      rw [intervalIntegral.integral_add (hi1.add hi2a) hi2b,
        intervalIntegral.integral_add hi1 hi2a,
        intervalIntegral.integral_add hi2a hi2b]
      have hneg : (∫ θ in (0 : ℝ)..(2 * Real.pi), -p₀ (circlePoint q R θ) * Real.cos θ) =
          -circleWeightedIntegral Real.cos p₀ q R := by
        rw [circleWeightedIntegral_def, ← intervalIntegral.integral_neg]
        congr 1; funext θ; simp [smul_eq_mul]; ring
      rw [hneg]; ring
    dsimp [eq, e2, egQuadStep_def, eg2Step_def]
    rw [hint_u, circleWeightedQuad_four_cos]
    field_simp [hpi]; ring
  · have hint_v : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        -p₀ (circlePoint q R θ) * Real.sin θ +
          2 * u₀ (circlePoint q R θ) * Real.sin θ * Real.cos θ +
          v₀ (circlePoint q R θ) * (2 * Real.sin θ ^ 2 - 1 / 2)) =
        -circleWeightedIntegral Real.sin p₀ q R +
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            v₀ (circlePoint q R θ) * (2 * Real.sin θ ^ 2 - 1 / 2) +
              2 * u₀ (circlePoint q R θ) * Real.sin θ * Real.cos θ := by
      have hi1 : IntervalIntegrable (fun θ ↦ -p₀ (circlePoint q R θ) * Real.sin θ) volume 0
          (2 * Real.pi) := ((hp_c.neg).mul Real.continuous_sin).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun θ ↦
          2 * u₀ (circlePoint q R θ) * Real.sin θ * Real.cos θ) volume 0 (2 * Real.pi) :=
        Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
      have hi3 : IntervalIntegrable (fun θ ↦
          v₀ (circlePoint q R θ) * (2 * Real.sin θ ^ 2 - 1 / 2)) volume 0 (2 * Real.pi) :=
        Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
      rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_add hi3 hi2]
      have hneg : (∫ θ in (0 : ℝ)..(2 * Real.pi), -p₀ (circlePoint q R θ) * Real.sin θ) =
          -circleWeightedIntegral Real.sin p₀ q R := by
        rw [circleWeightedIntegral_def, ← intervalIntegral.integral_neg]
        congr 1; funext θ; simp [smul_eq_mul]; ring
      rw [hneg]; ring
    dsimp [eq, e2, egQuadStep_def, eg2Step_def]
    rw [hint_v, circleWeightedQuad_four_sin]
    field_simp [hpi]; ring

end ContinuousOperators

/-! ### 2. Fully Discrete 8-Point Trapezoidal Operators -/

section DiscreteOperators

/-- Fully discrete $n$-point periodic trapezoidal $\mathrm{EG2}$ operator (Section 4, line 710;
Appendix B, line 1614), approximating every angular integral over $[0, 2\pi]$ by the periodic
trapezoidal rule with $n$ equidistant nodes ($n = 8$ in the paper). -/
def eg2QuadNStep (n : ℕ) (c Δt : ℝ) (p₀ u₀ v₀ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let R := c * Δt
  let p_new :=
    (1 / Real.pi) *
      (circleTrapezoidalQuad n p₀ q R -
        circleWeightedQuad n Real.cos u₀ q R -
        circleWeightedQuad n Real.sin v₀ q R) - p₀ q
  let u_new :=
    (1 / Real.pi) *
      (-circleWeightedQuad n Real.cos p₀ q R +
        circleWeightedQuad n (fun θ ↦ 2 * Real.cos θ ^ 2 - 1 / 2) u₀ q R +
        circleWeightedQuad n (fun θ ↦ 2 * Real.sin θ * Real.cos θ) v₀ q R)
  let v_new :=
    (1 / Real.pi) *
      (-circleWeightedQuad n Real.sin p₀ q R +
        circleWeightedQuad n (fun θ ↦ 2 * Real.sin θ * Real.cos θ) u₀ q R +
        circleWeightedQuad n (fun θ ↦ 2 * Real.sin θ ^ 2 - 1 / 2) v₀ q R)
  (p_new, u_new, v_new)

/-- The 8-point trapezoidal $\widehat{\mathrm{EG2}}$ operator (Section 4, line 710). -/
abbrev eg2HatStep (c Δt : ℝ) (p₀ u₀ v₀ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  eg2QuadNStep 8 c Δt p₀ u₀ v₀ q

/-- The 8-point trapezoidal $\widehat{\mathrm{EG2}}_\delta$ operator (Section 4, line 710;
Appendix B, line 1614). -/
def eg2DeltaHatStep (δ c Δt : ℝ) (p₀ u₀ v₀ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let step := eg2HatStep c Δt p₀ u₀ v₀ q
  (step.1 + p₀ q - twoCircleTrapezoidalApprox 8 p₀ q (δ * c * Δt), step.2.1, step.2.2)

/-- The 8-point trapezoidal $\widehat{\mathrm{EG2}}_{\delta,\nu}$ operator (Section 4, line 710;
Appendix B, line 1614). -/
def eg2DeltaNuHatStep (δ ν c Δt : ℝ) (p₀ u₀ v₀ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let step := eg2HatStep c Δt p₀ u₀ v₀ q
  (step.1 + p₀ q - twoCircleTrapezoidalApprox 8 p₀ q (δ * c * Δt),
   step.2.1 - (u₀ q - twoCircleTrapezoidalApprox 8 u₀ q (ν * c * Δt)),
   step.2.2 - (v₀ q - twoCircleTrapezoidalApprox 8 v₀ q (ν * c * Δt)))

theorem eg2QuadNStep_def (n : ℕ) (c Δt : ℝ) (p₀ u₀ v₀ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    eg2QuadNStep n c Δt p₀ u₀ v₀ q =
      let R := c * Δt
      ((1 / Real.pi) *
          (circleTrapezoidalQuad n p₀ q R -
            circleWeightedQuad n Real.cos u₀ q R -
            circleWeightedQuad n Real.sin v₀ q R) - p₀ q,
       (1 / Real.pi) *
          (-circleWeightedQuad n Real.cos p₀ q R +
            circleWeightedQuad n (fun θ ↦ 2 * Real.cos θ ^ 2 - 1 / 2) u₀ q R +
            circleWeightedQuad n (fun θ ↦ 2 * Real.sin θ * Real.cos θ) v₀ q R),
       (1 / Real.pi) *
          (-circleWeightedQuad n Real.sin p₀ q R +
            circleWeightedQuad n (fun θ ↦ 2 * Real.sin θ * Real.cos θ) u₀ q R +
            circleWeightedQuad n (fun θ ↦ 2 * Real.sin θ ^ 2 - 1 / 2) v₀ q R)) := rfl

theorem eg2HatStep_def (c Δt : ℝ) (p₀ u₀ v₀ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    eg2HatStep c Δt p₀ u₀ v₀ q = eg2QuadNStep 8 c Δt p₀ u₀ v₀ q := rfl

theorem eg2DeltaHatStep_def (δ c Δt : ℝ) (p₀ u₀ v₀ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    eg2DeltaHatStep δ c Δt p₀ u₀ v₀ q =
      let step := eg2HatStep c Δt p₀ u₀ v₀ q
      (step.1 + p₀ q - twoCircleTrapezoidalApprox 8 p₀ q (δ * c * Δt), step.2.1, step.2.2) := rfl

theorem eg2DeltaNuHatStep_def (δ ν c Δt : ℝ) (p₀ u₀ v₀ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    eg2DeltaNuHatStep δ ν c Δt p₀ u₀ v₀ q =
      let step := eg2HatStep c Δt p₀ u₀ v₀ q
      (step.1 + p₀ q - twoCircleTrapezoidalApprox 8 p₀ q (δ * c * Δt),
       step.2.1 - (u₀ q - twoCircleTrapezoidalApprox 8 u₀ q (ν * c * Δt)),
       step.2.2 - (v₀ q - twoCircleTrapezoidalApprox 8 v₀ q (ν * c * Δt))) := rfl

@[simp]
theorem eg2DeltaHatStep_zero (c Δt : ℝ) (p₀ u₀ v₀ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    eg2DeltaHatStep 0 c Δt p₀ u₀ v₀ q = eg2HatStep c Δt p₀ u₀ v₀ q := by
  simp [eg2DeltaHatStep]

@[simp]
theorem eg2DeltaNuHatStep_zero_nu (δ c Δt : ℝ) (p₀ u₀ v₀ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    eg2DeltaNuHatStep δ 0 c Δt p₀ u₀ v₀ q = eg2DeltaHatStep δ c Δt p₀ u₀ v₀ q := by
  simp [eg2DeltaNuHatStep, eg2DeltaHatStep]

end DiscreteOperators

/-! ### 3. Specializations of Lemma 4.1, Remark 4.2, and Lemma A.1 -/

section QuadratureLemmas

/-- **Lemma 4.1**: for $f \in C^3(\Omega)$ on an open set
$\Omega \supseteq \overline{B_{R_0}(x_0, y_0)}$, the two-circle Richardson approximation recovers
$f(x_0, y_0)$ to third order $O(|R|^3)$ with explicit constant $\frac{1}{12} M_3$. -/
theorem twoCirclePointApprox_error_C3 {f : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 3 f Ω) {q : ℝ × ℝ} {R₀ : ℝ}
    (hsub : closedDisk q R₀ ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, |R| ≤ R₀ → |f q - twoCirclePointApprox f q R| ≤ C * |R| ^ 3 :=
  exists_norm_sub_twoCirclePointApprox_le hΩ hf hsub

/-- **Remark 4.2 (line 662)**: if $f \in C^4(\Omega)$, the two-circle Richardson error improves
from $O(|R|^3)$ to fourth order $O(|R|^4)$ with explicit constant $\frac{5}{288} M_4$. -/
theorem twoCirclePointApprox_error_C4 {f : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 4 f Ω) {q : ℝ × ℝ} {R₀ : ℝ}
    (hsub : closedDisk q R₀ ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, |R| ≤ R₀ → |f q - twoCirclePointApprox f q R| ≤ C * |R| ^ 4 :=
  exists_norm_sub_twoCirclePointApprox_le_four hΩ hf hsub

/-- **Lemma A.1 (`\label{lem}`, $n = 4$)**: for $f \in C^3(\Omega)$, the 4-point periodic
trapezoidal circle rule $T_4$ approximates
$\int_0^{2\pi} f(r\cos\theta, r\sin\theta)\,\mathrm{d}\theta$ to order $O(|r|^3)$. -/
theorem trapezoidalQuad4_error_C3 {f : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 3 f Ω) {q : ℝ × ℝ} {R₀ : ℝ}
    (hsub : closedDisk q R₀ ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, |r| ≤ R₀ →
      |(∫ θ in (0 : ℝ)..(2 * Real.pi), f (circlePoint q r θ)) -
        circleTrapezoidalQuad 4 f q r| ≤ C * |r| ^ 3 :=
  exists_norm_circleIntegral_sub_trapezoidalQuad_le (by decide) hΩ hf hsub

/-- **Lemma A.1 (`\label{lem}`, $n = 8$)**: for $f \in C^3(\Omega)$, the 8-point periodic
trapezoidal circle rule $T_8$ approximates
$\int_0^{2\pi} f(r\cos\theta, r\sin\theta)\,\mathrm{d}\theta$ to order $O(|r|^3)$. -/
theorem trapezoidalQuad8_error_C3 {f : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 3 f Ω) {q : ℝ × ℝ} {R₀ : ℝ}
    (hsub : closedDisk q R₀ ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, |r| ≤ R₀ →
      |(∫ θ in (0 : ℝ)..(2 * Real.pi), f (circlePoint q r θ)) -
        circleTrapezoidalQuad 8 f q r| ≤ C * |r| ^ 3 :=
  exists_norm_circleIntegral_sub_trapezoidalQuad_le (by decide) hΩ hf hsub

end QuadratureLemmas

/-! ### 4. Non-Preservation of General Stationary States (Sections 2.1.2 and 4.3) -/

section NonStationarityWitness

/-- Smooth stationary shear flow $p(x, y, t) = 0$, $u(x, y, t) = -y^4$, $v(x, y, t) = 0$,
which solves the 2D acoustic equations identically for every sound speed $c$. -/
theorem isClassicalAcousticSol_quarticShear (c : ℝ) :
    IsClassicalAcousticSol c (fun _ _ ↦ 0) (fun q _ ↦ -q.2 ^ 4) (fun _ _ ↦ 0) where
  diff_p_x _ _ _ := differentiableAt_const 0
  diff_p_y _ _ _ := differentiableAt_const 0
  diff_p_t _ _ _ := differentiableAt_const 0
  diff_u_x q _ _ := differentiableAt_const (-q.2 ^ 4)
  diff_u_y _ _ _ := by fun_prop
  diff_u_t q _ _ := differentiableAt_const (-q.2 ^ 4)
  diff_v_x _ _ _ := differentiableAt_const 0
  diff_v_y _ _ _ := differentiableAt_const 0
  diff_v_t _ _ _ := differentiableAt_const 0
  eq_p _ _ _ := by simp [pdT_def, pdX_def, pdY_def]
  eq_u _ _ _ := by simp [pdT_def, pdX_def]
  eq_v _ _ _ := by simp [pdT_def, pdY_def]

private lemma integral_sin_pow_four_two_pi :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ ^ 4) = (3 / 4 : ℝ) * Real.pi := by
  have h := integral_cos_pow_mul_sin_pow_eq_trapezoidal (n := 8) (a := 0) (b := 4) (by omega)
  simp only [pow_zero, one_mul] at h
  rw [h, Fin.sum_univ_eight]
  have hs0 : Real.sin (circleTrapezoidalNode 8 0) = 0 := by simp [circleTrapezoidalNode_def]
  have hs1 : Real.sin (circleTrapezoidalNode 8 1) = √2 / 2 := by
    rw [show circleTrapezoidalNode 8 1 = Real.pi / 4 by simp [circleTrapezoidalNode_def]; ring,
      Real.sin_pi_div_four]
  have hs2 : Real.sin (circleTrapezoidalNode 8 2) = 1 := by
    rw [show circleTrapezoidalNode 8 2 = Real.pi / 2 by simp [circleTrapezoidalNode_def]; ring,
      Real.sin_pi_div_two]
  have hs3 : Real.sin (circleTrapezoidalNode 8 3) = √2 / 2 := by
    rw [show circleTrapezoidalNode 8 3 = Real.pi - Real.pi / 4 by
      simp [circleTrapezoidalNode_def]; ring, Real.sin_pi_sub, Real.sin_pi_div_four]
  have hs4 : Real.sin (circleTrapezoidalNode 8 4) = 0 := by
    rw [show circleTrapezoidalNode 8 4 = Real.pi by simp [circleTrapezoidalNode_def]; ring,
      Real.sin_pi]
  have hs5 : Real.sin (circleTrapezoidalNode 8 5) = -(√2 / 2) := by
    rw [show circleTrapezoidalNode 8 5 = Real.pi / 4 + Real.pi by
      simp [circleTrapezoidalNode_def]; ring, Real.sin_add_pi, Real.sin_pi_div_four]
  have hs6 : Real.sin (circleTrapezoidalNode 8 6) = -1 := by
    rw [show circleTrapezoidalNode 8 6 = Real.pi / 2 + Real.pi by
      simp [circleTrapezoidalNode_def]; ring, Real.sin_add_pi, Real.sin_pi_div_two]
  have hs7 : Real.sin (circleTrapezoidalNode 8 7) = -(√2 / 2) := by
    rw [show circleTrapezoidalNode 8 7 = 2 * Real.pi - Real.pi / 4 by
      simp [circleTrapezoidalNode_def]; ring, Real.sin_two_pi_sub, Real.sin_pi_div_four]
  rw [hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7]
  have hsq : (√2 / 2 : ℝ) ^ 4 = 1 / 4 := by
    have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc (√2 / 2 : ℝ) ^ 4 = ((√2 : ℝ) ^ 2) ^ 2 / 16 := by ring
      _ = 1 / 4 := by rw [h2]; norm_num
  have hsqn : (-(√2 / 2 : ℝ)) ^ 4 = 1 / 4 := by
    rw [show (-(√2 / 2 : ℝ)) ^ 4 = (√2 / 2 : ℝ) ^ 4 by ring, hsq]
  rw [hsq, hsqn]
  ring

private lemma integral_sin_pow_four_mul_cos_sq_two_pi :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ ^ 4 * Real.cos θ ^ 2) = (1 / 8 : ℝ) * Real.pi := by
  have h := integral_cos_pow_mul_sin_pow_eq_trapezoidal (n := 8) (a := 2) (b := 4) (by omega)
  simp_rw [mul_comm (Real.sin _ ^ 4) (Real.cos _ ^ 2)]
  rw [h, Fin.sum_univ_eight]
  have hc0 : Real.cos (circleTrapezoidalNode 8 0) = 1 := by simp [circleTrapezoidalNode_def]
  have hc1 : Real.cos (circleTrapezoidalNode 8 1) = √2 / 2 := by
    rw [show circleTrapezoidalNode 8 1 = Real.pi / 4 by simp [circleTrapezoidalNode_def]; ring,
      Real.cos_pi_div_four]
  have hc2 : Real.cos (circleTrapezoidalNode 8 2) = 0 := by
    rw [show circleTrapezoidalNode 8 2 = Real.pi / 2 by simp [circleTrapezoidalNode_def]; ring,
      Real.cos_pi_div_two]
  have hc3 : Real.cos (circleTrapezoidalNode 8 3) = -(√2 / 2) := by
    rw [show circleTrapezoidalNode 8 3 = Real.pi - Real.pi / 4 by
      simp [circleTrapezoidalNode_def]; ring, Real.cos_pi_sub, Real.cos_pi_div_four]
  have hc4 : Real.cos (circleTrapezoidalNode 8 4) = -1 := by
    rw [show circleTrapezoidalNode 8 4 = Real.pi by simp [circleTrapezoidalNode_def]; ring,
      Real.cos_pi]
  have hc5 : Real.cos (circleTrapezoidalNode 8 5) = -(√2 / 2) := by
    rw [show circleTrapezoidalNode 8 5 = Real.pi / 4 + Real.pi by
      simp [circleTrapezoidalNode_def]; ring, Real.cos_add_pi, Real.cos_pi_div_four]
  have hc6 : Real.cos (circleTrapezoidalNode 8 6) = 0 := by
    rw [show circleTrapezoidalNode 8 6 = Real.pi / 2 + Real.pi by
      simp [circleTrapezoidalNode_def]; ring, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  have hc7 : Real.cos (circleTrapezoidalNode 8 7) = √2 / 2 := by
    rw [show circleTrapezoidalNode 8 7 = 2 * Real.pi - Real.pi / 4 by
      simp [circleTrapezoidalNode_def]; ring, Real.cos_two_pi_sub, Real.cos_pi_div_four]
  have hs0 : Real.sin (circleTrapezoidalNode 8 0) = 0 := by simp [circleTrapezoidalNode_def]
  have hs1 : Real.sin (circleTrapezoidalNode 8 1) = √2 / 2 := by
    rw [show circleTrapezoidalNode 8 1 = Real.pi / 4 by simp [circleTrapezoidalNode_def]; ring,
      Real.sin_pi_div_four]
  have hs2 : Real.sin (circleTrapezoidalNode 8 2) = 1 := by
    rw [show circleTrapezoidalNode 8 2 = Real.pi / 2 by simp [circleTrapezoidalNode_def]; ring,
      Real.sin_pi_div_two]
  have hs3 : Real.sin (circleTrapezoidalNode 8 3) = √2 / 2 := by
    rw [show circleTrapezoidalNode 8 3 = Real.pi - Real.pi / 4 by
      simp [circleTrapezoidalNode_def]; ring, Real.sin_pi_sub, Real.sin_pi_div_four]
  have hs4 : Real.sin (circleTrapezoidalNode 8 4) = 0 := by
    rw [show circleTrapezoidalNode 8 4 = Real.pi by simp [circleTrapezoidalNode_def]; ring,
      Real.sin_pi]
  have hs5 : Real.sin (circleTrapezoidalNode 8 5) = -(√2 / 2) := by
    rw [show circleTrapezoidalNode 8 5 = Real.pi / 4 + Real.pi by
      simp [circleTrapezoidalNode_def]; ring, Real.sin_add_pi, Real.sin_pi_div_four]
  have hs6 : Real.sin (circleTrapezoidalNode 8 6) = -1 := by
    rw [show circleTrapezoidalNode 8 6 = Real.pi / 2 + Real.pi by
      simp [circleTrapezoidalNode_def]; ring, Real.sin_add_pi, Real.sin_pi_div_two]
  have hs7 : Real.sin (circleTrapezoidalNode 8 7) = -(√2 / 2) := by
    rw [show circleTrapezoidalNode 8 7 = 2 * Real.pi - Real.pi / 4 by
      simp [circleTrapezoidalNode_def]; ring, Real.sin_two_pi_sub, Real.sin_pi_div_four]
  rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7]
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2 : (√2 / 2 : ℝ) ^ 2 = 1 / 2 := by
    calc (√2 / 2 : ℝ) ^ 2 = (√2 : ℝ) ^ 2 / 4 := by ring
      _ = 1 / 2 := by rw [h2]; norm_num
  have hsq2n : (-(√2 / 2 : ℝ)) ^ 2 = 1 / 2 := by
    rw [show (-(√2 / 2 : ℝ)) ^ 2 = (√2 / 2 : ℝ) ^ 2 by ring, hsq2]
  have hsq4 : (√2 / 2 : ℝ) ^ 4 = 1 / 4 := by
    calc (√2 / 2 : ℝ) ^ 4 = ((√2 / 2 : ℝ) ^ 2) ^ 2 := by ring
      _ = 1 / 4 := by rw [hsq2]; norm_num
  have hsq4n : (-(√2 / 2 : ℝ)) ^ 4 = 1 / 4 := by
    rw [show (-(√2 / 2 : ℝ)) ^ 4 = (√2 / 2 : ℝ) ^ 4 by ring, hsq4]
  rw [hsq2, hsq2n, hsq4, hsq4n]
  ring

/-- Closed-form $u$-component of `eg2Step` on the stationary shear state $p = 0, u(x, y) = -y^4,
v = 0$ at `(0, 0)`: equals $\frac{1}{8}(c\Delta t)^4 \ne 0$, proving that $\mathrm{EG2}$,
$\mathrm{EG}^{\mathrm{quad}}$, and $\mathrm{EG2}_\delta$ are not stationary preserving
(Sections 2.1.2 and 4.3). -/
theorem eg2Step_quarticShear_u_at_zero (c Δt : ℝ) :
    (eg2Step c Δt (fun _ ↦ 0) (fun q ↦ -q.2 ^ 4) (fun _ ↦ 0) (0, 0)).2.1 =
      (1 / 8 : ℝ) * (c * Δt) ^ 4 := by
  rw [eg2Step_def]
  dsimp only
  set R : ℝ := c * Δt
  have hfun : ∀ θ : ℝ,
      (-(0 : ℝ) * Real.cos θ + -(circlePoint (0, 0) R θ).2 ^ 4 * (2 * Real.cos θ ^ 2 - 1 / 2) +
        2 * (0 : ℝ) * Real.sin θ * Real.cos θ) =
      (-2 * R ^ 4) * (Real.sin θ ^ 4 * Real.cos θ ^ 2) +
        ((1 / 2 : ℝ) * R ^ 4) * Real.sin θ ^ 4 := fun θ ↦ by
    simp only [circlePoint_def, zero_add]; ring
  simp_rw [hfun]
  rw [intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
        (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_sin_pow_four_mul_cos_sq_two_pi, integral_sin_pow_four_two_pi]
  field_simp [Real.pi_ne_zero]; ring

/-- Non-stationarity-preservation for $\mathrm{EG2}$, $\mathrm{EG}^{\mathrm{quad}}$, and
$\mathrm{EG2}_\delta$: when $c \ne 0$ and $\Delta t \ne 0$, all three operators map the
stationary acoustic solution $(0, -y^4, 0)$ at $(0, 0)$ to a nonzero velocity
$u = \frac{1}{8}(c\Delta t)^4 \ne 0$. -/
theorem approximate_operators_not_stationary_preserving {c Δt : ℝ} (hc : c ≠ 0) (hdt : Δt ≠ 0)
    (δ : ℝ) :
    let u₀ : ℝ × ℝ → ℝ := fun q ↦ -q.2 ^ 4
    (eg2Step c Δt (fun _ ↦ 0) u₀ (fun _ ↦ 0) (0, 0)).2.1 ≠ u₀ (0, 0) ∧
    (egQuadStep c Δt (fun _ ↦ 0) u₀ (fun _ ↦ 0) (0, 0)).2.1 ≠ u₀ (0, 0) ∧
    (eg2DeltaStep δ c Δt (fun _ ↦ 0) u₀ (fun _ ↦ 0) (0, 0)).2.1 ≠ u₀ (0, 0) := by
  intro u₀
  have hval : (eg2Step c Δt (fun _ ↦ 0) u₀ (fun _ ↦ 0) (0, 0)).2.1 =
      (1 / 8 : ℝ) * (c * Δt) ^ 4 :=
    eg2Step_quarticShear_u_at_zero c Δt
  have hquad_u : (egQuadStep c Δt (fun _ ↦ 0) u₀ (fun _ ↦ 0) (0, 0)).2.1 =
      (eg2Step c Δt (fun _ ↦ 0) u₀ (fun _ ↦ 0) (0, 0)).2.1 := by
    have hdiff := (egQuadStep_eq_eg2Step_with_quad4 c Δt (p₀ := fun _ ↦ 0) (v₀ := fun _ ↦ 0)
      continuous_const (by fun_prop : Continuous u₀) continuous_const (0, 0)).2.1
    simp only [circleWeightedIntegral_def, circleWeightedQuad_def, smul_zero,
      intervalIntegral.integral_zero, Finset.sum_const_zero, sub_self, mul_zero,
      sub_eq_zero] at hdiff
    exact hdiff
  have hdelta_u : (eg2DeltaStep δ c Δt (fun _ ↦ 0) u₀ (fun _ ↦ 0) (0, 0)).2.1 =
      (eg2Step c Δt (fun _ ↦ 0) u₀ (fun _ ↦ 0) (0, 0)).2.1 := rfl
  have hne : (1 / 8 : ℝ) * (c * Δt) ^ 4 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 4 (mul_ne_zero hc hdt))
  have hu0 : u₀ (0, 0) = 0 := by simp [u₀]
  rw [hquad_u, hdelta_u, hval, hu0]
  exact ⟨hne, hne, hne⟩

private lemma circleAvg_quarticShear_at_zero (r : ℝ) :
    circleAvg (fun q : ℝ × ℝ ↦ -q.2 ^ 4) (0, 0) r = -(3 / 8 : ℝ) * r ^ 4 := by
  rw [circleAvg_def]
  have hfun : ∀ θ : ℝ, -(circlePoint (0, 0) r θ).2 ^ 4 = (-r ^ 4) * Real.sin θ ^ 4 := fun θ ↦ by
    simp only [circlePoint_def, zero_add]; ring
  simp_rw [hfun]
  rw [intervalIntegral.integral_const_mul, integral_sin_pow_four_two_pi, smul_eq_mul]
  field_simp [Real.pi_ne_zero]; ring

private lemma twoCirclePointApprox_quarticShear_at_zero (R : ℝ) :
    twoCirclePointApprox (fun q : ℝ × ℝ ↦ -q.2 ^ 4) (0, 0) R = (3 / 32 : ℝ) * R ^ 4 := by
  rw [twoCirclePointApprox_def, circleAvg_quarticShear_at_zero, circleAvg_quarticShear_at_zero,
    smul_eq_mul, smul_eq_mul]
  ring

/-- Closed-form $u$-component of `eg2DeltaNuStep` (Option 1 of $\mathrm{EG2}_{\delta,\nu}$) on the
stationary shear state $p = 0, u(x, y) = -y^4, v = 0$ at `(0, 0)`: equals
$\left(\frac{1}{8} + \frac{3}{32}\nu^4\right)(c\Delta t)^4$ (Section 4.3). -/
theorem eg2DeltaNuStep_quarticShear_u_at_zero (δ ν c Δt : ℝ) :
    (eg2DeltaNuStep δ ν c Δt (fun _ ↦ 0) (fun q ↦ -q.2 ^ 4) (fun _ ↦ 0) (0, 0)).2.1 =
      (1 / 8 + (3 / 32) * ν ^ 4) * (c * Δt) ^ 4 := by
  rw [eg2DeltaNuStep_def]
  dsimp only
  rw [eg2Step_quarticShear_u_at_zero, twoCirclePointApprox_quarticShear_at_zero]
  ring

/-- Closed-form $u$-component of `eg2DeltaNuOpt2Step` (Option 2 of $\mathrm{EG2}_{\delta,\nu}$) on
the stationary shear state $p = 0, u(x, y) = -y^4, v = 0$ at `(0, 0)`: equals
$\left(\frac{1}{8} - \frac{3}{32}\nu^4\right)(c\Delta t)^4$ (Section 4.3). -/
theorem eg2DeltaNuOpt2Step_quarticShear_u_at_zero (δ ν c Δt : ℝ) :
    (eg2DeltaNuOpt2Step δ ν c Δt (fun _ ↦ 0) (fun q ↦ -q.2 ^ 4) (fun _ ↦ 0) (0, 0)).2.1 =
      (1 / 8 - (3 / 32) * ν ^ 4) * (c * Δt) ^ 4 := by
  rw [eg2DeltaNuOpt2Step_def]
  dsimp only
  rw [eg2Step_quarticShear_u_at_zero, twoCirclePointApprox_quarticShear_at_zero]
  ring

/-- Non-stationarity-preservation for both options of $\mathrm{EG2}_{\delta,\nu}$
(`eg2DeltaNuStep` and `eg2DeltaNuOpt2Step`, Section 4.3): when $c \ne 0$,
$\Delta t \ne 0$, and $|\nu| \le 1$, neither operator preserves the stationary acoustic solution
$(0, -y^4, 0)$ at $(0, 0)$. -/
theorem eg2DeltaNu_operators_not_stationary_preserving {c Δt : ℝ} (hc : c ≠ 0) (hdt : Δt ≠ 0)
    (δ ν : ℝ) (hν : |ν| ≤ 1) :
    let u₀ : ℝ × ℝ → ℝ := fun q ↦ -q.2 ^ 4
    (eg2DeltaNuStep δ ν c Δt (fun _ ↦ 0) u₀ (fun _ ↦ 0) (0, 0)).2.1 ≠ u₀ (0, 0) ∧
    (eg2DeltaNuOpt2Step δ ν c Δt (fun _ ↦ 0) u₀ (fun _ ↦ 0) (0, 0)).2.1 ≠ u₀ (0, 0) := by
  intro u₀
  have hν_sq : ν ^ 2 ≤ 1 := by nlinarith [abs_nonneg ν, sq_abs ν]
  have hν_four : ν ^ 4 ≤ 1 := by nlinarith [sq_nonneg ν]
  have hν_four_nonneg : 0 ≤ ν ^ 4 := by positivity
  have hpow_ne : (c * Δt) ^ 4 ≠ 0 := pow_ne_zero 4 (mul_ne_zero hc hdt)
  have hne1 : (1 / 8 + (3 / 32) * ν ^ 4) * (c * Δt) ^ 4 ≠ 0 :=
    mul_ne_zero (by linarith) hpow_ne
  have hne2 : (1 / 8 - (3 / 32) * ν ^ 4) * (c * Δt) ^ 4 ≠ 0 :=
    mul_ne_zero (by linarith) hpow_ne
  have hu0 : u₀ (0, 0) = 0 := by simp [u₀]
  rw [eg2DeltaNuStep_quarticShear_u_at_zero, eg2DeltaNuOpt2Step_quarticShear_u_at_zero, hu0]
  exact ⟨hne1, hne2⟩

end NonStationarityWitness

end Papers.arxiv_2512_16359
