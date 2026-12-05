module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rom Levy, Ari Dantus, Zitao Yu, Yizhar Or,
   "Analysis and experiments of the dissipative Twistcar: direction reversal and asymptotic
   approximations", arXiv:2506.19112 (v3), https://arxiv.org/abs/2506.19112. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_19112.Defs
public import Papers.arxiv_2506_19112.Nondim
public import Papers.arxiv_2506_19112.DirectionReversal
public import Papers.arxiv_2506_19112.SymmetricAsymptotics
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Asymmetric Perturbation Analysis, Angular Velocity, and Mean Path Curvature

Formalizes Section IV-B (Eqs. (34)–(37)) and Appendix A (`tab2`) of Levy, Dantus, Yu, and Or
(`arXiv:2506.19112v3`) for asymmetric steering `φ(t) = φ₀ + ε cos(ω t)` (`φ₀ ≪ ε ≪ 1`):
1. Appendix A coefficients `asymVelC2`, `asymVelC3`, `asymThetaD0`–`asymThetaD3` and reductions.
2. Mixed `(ε, φ₀)` derivative extraction of the `O(ε φ₀)` linear ODE for `v₁₀(t)`.
3. Closed-form `v₁₀(t)`, uniqueness, exponential transient decay, zero mean, and Eq. (35)
   `sin`/`cos` correction.
4. Steady-state angular velocity `θ'_{ss}(t)` and mean path curvature `ρ` (Eqs. (36)–(37)).

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2506_19112

open Real Asymptotics Filter
open scoped Topology

public section
noncomputable section

/-! ## 1. Appendix A Asymmetric Coefficients and Algebraic Relations -/

/-- Asymmetric first-order velocity coefficient `c₂` (Appendix A). -/
def asymVelC2 (np : NondimParams) (ω : ℝ) : ℝ :=
  6 * np.α * ω ^ 2 * (3 * np.α * np.κ * ((np.β₂ - 2) * np.β₂ + np.η₂) + np.α * np.κ +
    np.α - 3 * np.β₁ ^ 2 - 3 * np.η₁ + 2 * (np.κ + 1) * np.σ ^ 2 - 2 * np.κ + 1) *
    delta1 np * delta3 np ω
/-- Definitional equation for `asymVelC2`. -/
theorem asymVelC2_def (np : NondimParams) (ω : ℝ) :
    asymVelC2 np ω = 6 * np.α * ω ^ 2 * (3 * np.α * np.κ * ((np.β₂ - 2) * np.β₂ + np.η₂) +
      np.α * np.κ + np.α - 3 * np.β₁ ^ 2 - 3 * np.η₁ + 2 * (np.κ + 1) * np.σ ^ 2 - 2 * np.κ + 1) *
      delta1 np * delta3 np ω := by unfold asymVelC2; rfl

/-- Asymmetric first-order velocity coefficient `c₃` (Appendix A). -/
def asymVelC3 (np : NondimParams) (ω : ℝ) : ℝ :=
  6 * np.α * ω * ((np.κ + 1) * ω ^ 2 * (np.α * np.κ * ((np.β₂ - 2) * np.β₂ + np.η₂) -
    np.β₁ ^ 2 - np.η₁) - 3 * (np.α + 2 * np.σ ^ 2 + 1) - np.κ * (np.κ + 1) * ω ^ 2) *
    delta1 np * delta3 np ω
/-- Definitional equation for `asymVelC3`. -/
theorem asymVelC3_def (np : NondimParams) (ω : ℝ) :
    asymVelC3 np ω = 6 * np.α * ω * ((np.κ + 1) * ω ^ 2 * (np.α * np.κ *
      ((np.β₂ - 2) * np.β₂ + np.η₂) - np.β₁ ^ 2 - np.η₁) - 3 * (np.α + 2 * np.σ ^ 2 + 1) -
      np.κ * (np.κ + 1) * ω ^ 2) * delta1 np * delta3 np ω := by unfold asymVelC3; rfl

/-- Leading-order asymmetric angular velocity coefficient `d₀ = α ω / (α + 1)` (Appendix A). -/
def asymThetaD0 (np : NondimParams) (ω : ℝ) : ℝ := np.α * ω / (np.α + 1)
/-- Definitional equation for `asymThetaD0`. -/
theorem asymThetaD0_def (np : NondimParams) (ω : ℝ) :
    asymThetaD0 np ω = np.α * ω / (np.α + 1) := by unfold asymThetaD0; rfl

/-- Mean steady-state angular velocity coefficient `d₁` at order `ε² φ₀` (Appendix A). -/
def asymThetaD1 (np : NondimParams) (ω : ℝ) : ℝ :=
  np.α * ω ^ 2 * (np.α * np.β₂ ^ 2 * np.κ * ((np.κ + 1) ^ 2 * ω ^ 2 + 18) + np.α * np.β₁ *
    ((np.κ + 1) ^ 2 * ω ^ 2 + 9) + 3 * (4 * np.α * np.κ + np.α + 2 * (np.κ + 1) * np.σ ^ 2 -
    5 * np.κ + 1) + np.β₂ * np.κ * (-((2 * np.α - 1) * (np.κ + 1) ^ 2 * ω ^ 2) - 36 * np.α + 9) +
    ((np.κ + 1) ^ 2 * ω ^ 2 + 18) * (np.α * np.η₂ * np.κ - np.η₁) + (np.α - 1) * np.κ *
    (np.κ + 1) ^ 2 * ω ^ 2 - np.β₁ ^ 2 * ((np.κ + 1) ^ 2 * ω ^ 2 + 18)) * delta3 np ω * delta4 np
/-- Definitional equation for `asymThetaD1`. -/
theorem asymThetaD1_def (np : NondimParams) (ω : ℝ) :
    asymThetaD1 np ω = np.α * ω ^ 2 * (np.α * np.β₂ ^ 2 * np.κ * ((np.κ + 1) ^ 2 * ω ^ 2 + 18) +
      np.α * np.β₁ * ((np.κ + 1) ^ 2 * ω ^ 2 + 9) + 3 * (4 * np.α * np.κ + np.α + 2 * (np.κ + 1) *
      np.σ ^ 2 - 5 * np.κ + 1) + np.β₂ * np.κ * (-((2 * np.α - 1) * (np.κ + 1) ^ 2 * ω ^ 2) -
      36 * np.α + 9) + ((np.κ + 1) ^ 2 * ω ^ 2 + 18) * (np.α * np.η₂ * np.κ - np.η₁) + (np.α - 1) *
      np.κ * (np.κ + 1) ^ 2 * ω ^ 2 - np.β₁ ^ 2 * ((np.κ + 1) ^ 2 * ω ^ 2 + 18)) *
      delta3 np ω * delta4 np := by unfold asymThetaD1; rfl

/-- Second-harmonic sine angular velocity coefficient `d₂` at order `ε² φ₀` (Appendix A). -/
def asymThetaD2 (np : NondimParams) (ω : ℝ) : ℝ :=
  3 * np.α * ω * (-(np.κ + 1) * ω ^ 2 * (2 * np.α * np.β₁ * ((np.κ + 1) ^ 2 * ω ^ 2 + 9) +
    2 * np.β₂ * np.κ * ((6 * np.α + 1) * (np.κ + 1) ^ 2 * ω ^ 2 + 27 * np.α + 9) - 3 * np.α *
    np.β₂ ^ 2 * np.κ * (2 * (np.κ + 1) ^ 2 * ω ^ 2 + 9) + 3 * (2 * (np.κ + 1) ^ 2 * ω ^ 2 + 9) *
    (np.η₁ - np.α * np.η₂ * np.κ) + 3 * np.β₁ ^ 2 * (2 * (np.κ + 1) ^ 2 * ω ^ 2 + 9)) + 3 *
    (np.κ + 1) * ω ^ 2 * (2 * np.α * (2 * np.κ + 5) - 10 * (np.κ + 1) * np.σ ^ 2 + np.κ + 10) +
    2 * (np.κ + 1) ^ 3 * ω ^ 4 * (np.α * (np.κ + 2) - np.κ + 2) + 27 * (np.α - 4 * np.σ ^ 2 + 1)) *
    delta2 np ω * delta3 np ω * delta4 np
/-- Definitional equation for `asymThetaD2`. -/
theorem asymThetaD2_def (np : NondimParams) (ω : ℝ) :
    asymThetaD2 np ω = 3 * np.α * ω * (-(np.κ + 1) * ω ^ 2 * (2 * np.α * np.β₁ *
      ((np.κ + 1) ^ 2 * ω ^ 2 + 9) + 2 * np.β₂ * np.κ * ((6 * np.α + 1) * (np.κ + 1) ^ 2 * ω ^ 2 +
      27 * np.α + 9) - 3 * np.α * np.β₂ ^ 2 * np.κ * (2 * (np.κ + 1) ^ 2 * ω ^ 2 + 9) + 3 *
      (2 * (np.κ + 1) ^ 2 * ω ^ 2 + 9) * (np.η₁ - np.α * np.η₂ * np.κ) + 3 * np.β₁ ^ 2 *
      (2 * (np.κ + 1) ^ 2 * ω ^ 2 + 9)) + 3 * (np.κ + 1) * ω ^ 2 * (2 * np.α * (2 * np.κ + 5) -
      10 * (np.κ + 1) * np.σ ^ 2 + np.κ + 10) + 2 * (np.κ + 1) ^ 3 * ω ^ 4 * (np.α * (np.κ + 2) -
      np.κ + 2) + 27 * (np.α - 4 * np.σ ^ 2 + 1)) * delta2 np ω * delta3 np ω * delta4 np := by
  unfold asymThetaD2; rfl

/-- Second-harmonic cosine angular velocity coefficient `d₃` at order `ε² φ₀` (Appendix A). -/
def asymThetaD3 (np : NondimParams) (ω : ℝ) : ℝ :=
  9 * np.α * ω ^ 2 * (np.α * np.β₂ ^ 2 * np.κ * (5 * (np.κ + 1) ^ 2 * ω ^ 2 + 18) - np.α *
    np.β₁ * ((np.κ + 1) ^ 2 * ω ^ 2 + 9) - np.β₁ ^ 2 * (5 * (np.κ + 1) ^ 2 * ω ^ 2 + 18) - np.β₂ *
    np.κ * ((10 * np.α + 1) * (np.κ + 1) ^ 2 * ω ^ 2 + 36 * np.α + 9) +
    (5 * (np.κ + 1) ^ 2 * ω ^ 2 + 18) * (np.α * np.η₂ * np.κ - np.η₁) + (np.κ + 1) ^ 2 * ω ^ 2 *
    (np.α * (np.κ + 2) + 4 * (np.κ + 1) * np.σ ^ 2 - 3 * np.κ + 2) + 9 * (np.α + 2 * (np.κ + 1) *
    np.σ ^ 2 - np.κ + 1)) * delta2 np ω * delta3 np ω * delta4 np
/-- Definitional equation for `asymThetaD3`. -/
theorem asymThetaD3_def (np : NondimParams) (ω : ℝ) :
    asymThetaD3 np ω = 9 * np.α * ω ^ 2 * (np.α * np.β₂ ^ 2 * np.κ *
      (5 * (np.κ + 1) ^ 2 * ω ^ 2 + 18) - np.α * np.β₁ * ((np.κ + 1) ^ 2 * ω ^ 2 + 9) -
      np.β₁ ^ 2 * (5 * (np.κ + 1) ^ 2 * ω ^ 2 + 18) - np.β₂ * np.κ *
      ((10 * np.α + 1) * (np.κ + 1) ^ 2 * ω ^ 2 + 36 * np.α + 9) +
      (5 * (np.κ + 1) ^ 2 * ω ^ 2 + 18) * (np.α * np.η₂ * np.κ - np.η₁) +
      (np.κ + 1) ^ 2 * ω ^ 2 *
        (np.α * (np.κ + 2) + 4 * (np.κ + 1) * np.σ ^ 2 - 3 * np.κ + 2) +
      9 * (np.α + 2 * (np.κ + 1) * np.σ ^ 2 - np.κ + 1)) *
      delta2 np ω * delta3 np ω * delta4 np := by unfold asymThetaD3; rfl

/-- Exact algebraic reduction `d₁ = (b₁ + c₂ / 2) / (α + 1)`. -/
theorem asymThetaD1_eq (np : NondimParams) (ω : ℝ) :
    asymThetaD1 np ω = (steadyMeanSpeedCoeff np ω + asymVelC2 np ω / 2) / (np.α + 1) := by
  rw [asymThetaD1_def, steadyMeanSpeedCoeff_def, asymVelC2_def, delta1_def, delta3_def, delta4_def]
  by_cases hα : np.α + 1 = 0
  · simp [hα]
  · have hd3 : (np.κ + 1) ^ 2 * ω ^ 2 + 9 ≠ 0 := by positivity
    field_simp [hα, hd3]; ring

/-- Exact algebraic reduction `d₂ = (b₃ + c₃ / 2) / (α + 1) + α ω / (2 (α + 1)²)`. -/
theorem asymThetaD2_eq (np : NondimParams) (ω : ℝ) :
    asymThetaD2 np ω = (symVelB3 np ω + asymVelC3 np ω / 2) / (np.α + 1) +
      np.α * ω / (2 * (np.α + 1) ^ 2) := by
  rw [asymThetaD2_def, symVelB3_def, asymVelC3_def, delta1_def, delta2_def, delta3_def, delta4_def]
  by_cases hα : np.α + 1 = 0
  · simp [hα]
  · have hd2 : 4 * (np.κ + 1) ^ 2 * ω ^ 2 + 9 ≠ 0 := by positivity
    have hd3 : (np.κ + 1) ^ 2 * ω ^ 2 + 9 ≠ 0 := by positivity
    field_simp [hα, hd2, hd3]; ring

/-- Exact algebraic reduction `d₃ = (b₄ + c₂ / 2) / (α + 1)`. -/
theorem asymThetaD3_eq (np : NondimParams) (ω : ℝ) :
    asymThetaD3 np ω = (symVelB4 np ω + asymVelC2 np ω / 2) / (np.α + 1) := by
  rw [asymThetaD3_def, symVelB4_def, asymVelC2_def, delta1_def, delta2_def, delta3_def, delta4_def]
  by_cases hα : np.α + 1 = 0
  · simp [hα]
  · have hd2 : 4 * (np.κ + 1) ^ 2 * ω ^ 2 + 9 ≠ 0 := by positivity
    have hd3 : (np.κ + 1) ^ 2 * ω ^ 2 + 9 ≠ 0 := by positivity
    field_simp [hα, hd2, hd3]; ring

/-- Sine forcing coefficient in the `O(ε φ₀)` forward-speed ODE. -/
def asymVelODEForcingS (np : NondimParams) (ω : ℝ) : ℝ :=
  -np.α * ω * (2 * np.σ ^ 2 + np.α + 1) / ((np.α + 1) ^ 2 * (np.κ + 1))
/-- Definitional equation for `asymVelODEForcingS`. -/
theorem asymVelODEForcingS_def (np : NondimParams) (ω : ℝ) :
    asymVelODEForcingS np ω =
      -np.α * ω * (2 * np.σ ^ 2 + np.α + 1) / ((np.α + 1) ^ 2 * (np.κ + 1)) := by
  unfold asymVelODEForcingS; rfl

/-- Cosine forcing coefficient in the `O(ε φ₀)` forward-speed ODE. -/
def asymVelODEForcingC (np : NondimParams) (ω : ℝ) : ℝ :=
  let i11_0 := np.β₁ ^ 2 + np.η₁ +
    np.κ * (1 + np.α ^ 2 * np.β₂ ^ 2 + 2 * np.α * np.β₂) + np.η₂ * np.κ * np.α ^ 2
  let i12_0 := np.κ * (np.α ^ 2 * np.β₂ ^ 2 + np.α * np.β₂) + np.η₂ * np.κ * np.α ^ 2
  (-np.α * np.κ * np.β₂ / (np.α + 1) - np.α / (np.α + 1) ^ 2 * i11_0 +
    i12_0 / (np.α + 1)) * ω ^ 2 / (np.κ + 1)
/-- Definitional equation for `asymVelODEForcingC`. -/
theorem asymVelODEForcingC_def (np : NondimParams) (ω : ℝ) :
    asymVelODEForcingC np ω =
      let i11_0 := np.β₁ ^ 2 + np.η₁ +
        np.κ * (1 + np.α ^ 2 * np.β₂ ^ 2 + 2 * np.α * np.β₂) + np.η₂ * np.κ * np.α ^ 2
      let i12_0 := np.κ * (np.α ^ 2 * np.β₂ ^ 2 + np.α * np.β₂) + np.η₂ * np.κ * np.α ^ 2
      (-np.α * np.κ * np.β₂ / (np.α + 1) - np.α / (np.α + 1) ^ 2 * i11_0 +
        i12_0 / (np.α + 1)) * ω ^ 2 / (np.κ + 1) := by
  unfold asymVelODEForcingC; rfl

/-! ## 2. Perturbation Expansion of `forwardAccNondim` at Order `O(ε φ₀)` -/

private def accDenom (np : NondimParams) (φ : ℝ) : ℝ := np.α + cos φ
private def accS1 (np : NondimParams) (φ : ℝ) : ℝ := sin φ / accDenom np φ
private def accS2 (np : NondimParams) (φ : ℝ) : ℝ := -np.α / accDenom np φ
private def accI11 (np : NondimParams) (φ : ℝ) : ℝ := np.β₁ ^ 2 + np.η₁ +
  np.κ * (1 + np.α ^ 2 * np.β₂ ^ 2 + 2 * np.α * np.β₂ * cos φ) + np.η₂ * np.κ * np.α ^ 2
private def accI12 (np : NondimParams) (φ : ℝ) : ℝ :=
  np.κ * (np.α ^ 2 * np.β₂ ^ 2 + np.α * np.β₂ * cos φ) + np.η₂ * np.κ * np.α ^ 2
private def accM00 (np : NondimParams) (φ : ℝ) : ℝ :=
  1 + np.κ - 2 * (np.α * np.κ * np.β₂) * sin φ * accS1 np φ + accI11 np φ * accS1 np φ ^ 2
private def accM01 (np : NondimParams) (φ : ℝ) : ℝ := -(np.α * np.κ * np.β₂) * sin φ *
  (accS2 np φ + 1) + accI11 np φ * accS1 np φ * accS2 np φ + accI12 np φ * accS1 np φ
private def accB0 (np : NondimParams) (v φ φ' : ℝ) : ℝ :=
  let ωθ := accS1 np φ * v + accS2 np φ * φ'
  let α3 := ((np.α * cos φ + 1) / accDenom np φ ^ 2 * v +
    (-np.α * sin φ / accDenom np φ ^ 2) * φ') * φ'
  let h1 := np.β₁ + np.κ; let h2 := np.α * np.κ * np.β₂
  accS1 np φ * (h1 + h2 * cos φ) * ωθ * v + (accI11 np φ * accS1 np φ - h2 * sin φ) * α3 -
    h1 * ωθ ^ 2 - h2 * cos φ * (ωθ + φ') ^ 2 - accS1 np φ * (h2 * sin φ) * (2 * ωθ + φ') * φ'
private def accD0C (np : NondimParams) (φ : ℝ) : ℝ :=
  2 + 2 * np.σ ^ 2 * accS1 np φ ^ 2 + (cos φ + sin φ * accS1 np φ) ^ 2
private def accD0P (np : NondimParams) (φ : ℝ) : ℝ :=
  2 * np.σ ^ 2 * accS1 np φ * accS2 np φ + (cos φ + sin φ * accS1 np φ) * (sin φ * accS2 np φ)
private lemma forwardAccNondim_eq_acc (np : NondimParams) (v φ φ' φ'' : ℝ) :
    forwardAccNondim np v φ φ' φ'' = (-accM01 np φ * φ'' - accB0 np v φ φ' -
      (accD0C np φ * v + accD0P np φ * φ')) / accM00 np φ := by rw [forwardAccNondim_def]; rfl

private lemma hasDerivAt_mul_zero {f g : ℝ → ℝ} {f' : ℝ} (hf0 : f 0 = 0)
    (hf : HasDerivAt f f' 0) (hg : ContinuousAt g 0) :
    HasDerivAt (fun x ↦ f x * g x) (f' * g 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have h1 := hasDerivAt_iff_tendsto_slope_zero.mp hf
  simpa [slope_def_field, hf0, mul_div_assoc, mul_assoc] using
    h1.mul (hg.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ)))

/-- Mixed `(ε, φ₀)` derivative extraction of the `O(ε φ₀)` forward-speed ODE: at each small `φ₀`,
`forwardAccNondim` has `ε`-derivative `g₁(φ₀)` at `ε = 0` with `O(ε²)` error, `g₁(0) = 0`, and
differentiating `g₁(φ₀)` at `φ₀ = 0` yields `a₂ v₁₀ + f_S sin(ω t) + f_C cos(ω t)`. -/
theorem forwardAccNondim_asym_order_eps_phi0 (np : NondimParams) (v₂ v₁₀ ω t : ℝ)
    (hα : np.α + 1 ≠ 0) (hκ : np.κ + 1 ≠ 0) :
    (∀ᶠ φ₀ in 𝓝 (0 : ℝ), ∃ g₁ : ℝ,
      HasDerivAt (fun ε ↦ forwardAccNondim np (ε ^ 2 * v₂ + ε * φ₀ * v₁₀)
        (φ₀ + ε * cos (ω * t)) (-ε * ω * sin (ω * t)) (-ε * ω ^ 2 * cos (ω * t))) g₁ 0 ∧
      (fun ε ↦ forwardAccNondim np (ε ^ 2 * v₂ + ε * φ₀ * v₁₀)
        (φ₀ + ε * cos (ω * t)) (-ε * ω * sin (ω * t)) (-ε * ω ^ 2 * cos (ω * t)) -
        ε * g₁) =O[𝓝 0] (fun ε ↦ ε ^ 2)) ∧
    deriv (fun ε ↦ forwardAccNondim np (ε ^ 2 * v₂ + ε * 0 * v₁₀)
      (0 + ε * cos (ω * t)) (-ε * ω * sin (ω * t)) (-ε * ω ^ 2 * cos (ω * t))) 0 = 0 ∧
    HasDerivAt (fun φ₀ ↦ deriv (fun ε ↦ forwardAccNondim np (ε ^ 2 * v₂ + ε * φ₀ * v₁₀)
      (φ₀ + ε * cos (ω * t)) (-ε * ω * sin (ω * t)) (-ε * ω ^ 2 * cos (ω * t))) 0)
      (symOdeA2 np * v₁₀ + asymVelODEForcingS np ω * sin (ω * t) +
        asymVelODEForcingC np ω * cos (ω * t)) 0 := by
  set c := cos (ω * t); set s := sin (ω * t); set A := np.α + 1
  set F : ℝ → ℝ → ℝ := fun φ₀ ε ↦ forwardAccNondim np (ε ^ 2 * v₂ + ε * φ₀ * v₁₀)
    (φ₀ + ε * c) (-ε * ω * s) (-ε * ω ^ 2 * c)
  set H : ℝ → ℝ → ℝ := fun φ₀ ε ↦
    let φ := φ₀ + ε * c; let vs := ε * v₂ + φ₀ * v₁₀
    let ωθs := accS1 np φ * vs - accS2 np φ * (ω * s)
    let α3s := ((np.α * cos φ + 1) / accDenom np φ ^ 2 * vs -
      (-np.α * sin φ / accDenom np φ ^ 2) * (ω * s)) * (-ω * s)
    let h1 := np.β₁ + np.κ; let h2 := np.α * np.κ * np.β₂
    let b0s := accS1 np φ * (h1 + h2 * cos φ) * ωθs * vs +
      (accI11 np φ * accS1 np φ - h2 * sin φ) * α3s - h1 * ωθs ^ 2 -
      h2 * cos φ * (ωθs - ω * s) ^ 2 - accS1 np φ * (h2 * sin φ) * (2 * ωθs - ω * s) * (-ω * s)
    (accM01 np φ * (ω ^ 2 * c) - ε * b0s -
      (accD0C np φ * vs - accD0P np φ * (ω * s))) / accM00 np φ
  have hFeq : ∀ φ₀ ε, F φ₀ ε = ε * H φ₀ ε := fun φ₀ ε ↦ by
    dsimp only [F]; rw [forwardAccNondim_eq_acc]; simp only [H, accB0]; ring
  have hden0 : accDenom np 0 ≠ 0 := by simpa [accDenom, cos_zero] using hα
  have hm00_0 : accM00 np 0 ≠ 0 := by simpa [accM00, accS1, sin_zero, zero_div, add_comm] using hκ
  have hm00_cont : ContinuousAt (accM00 np) 0 := by
    unfold accM00 accS1 accI11 accDenom; fun_prop (disch := simpa [accDenom] using hden0)
  have hnear : ∀ᶠ φ₀ in 𝓝 (0 : ℝ), accDenom np φ₀ ≠ 0 ∧ accM00 np φ₀ ≠ 0 :=
    ((continuous_const.add continuous_cos).continuousAt.eventually_ne hden0).and
      (hm00_cont.eventually_ne hm00_0)
  have hdiff : ∀ φ₀, accDenom np φ₀ ≠ 0 → accM00 np φ₀ ≠ 0 → DifferentiableAt ℝ (H φ₀) 0 := by
    intro φ₀ hd hm
    have hden' : accDenom np (φ₀ + 0 * c) ≠ 0 := by simpa using hd
    have hden2 : accDenom np (φ₀ + 0 * c) ^ 2 ≠ 0 := pow_ne_zero 2 hden'
    have hm' : accM00 np (φ₀ + 0 * c) ≠ 0 := by simpa using hm
    unfold H accM01 accD0C accD0P accM00 accI11 accI12 accS1 accS2 accDenom
    fun_prop (disch := first | exact hden' | exact hden2 | exact hm')
  have hderF : ∀ φ₀, accDenom np φ₀ ≠ 0 → accM00 np φ₀ ≠ 0 → HasDerivAt (F φ₀) (H φ₀ 0) 0 :=
    fun φ₀ hd hm ↦ (hasDerivAt_mul_zero rfl (hasDerivAt_id 0)
      (hdiff φ₀ hd hm).continuousAt).congr_deriv (one_mul _) |>.congr_of_eventuallyEq
      (Eventually.of_forall (hFeq φ₀))
  have h1 : ∀ᶠ φ₀ in 𝓝 (0 : ℝ), ∃ g₁ : ℝ, HasDerivAt (F φ₀) g₁ 0 ∧
      (fun ε ↦ F φ₀ ε - ε * g₁) =O[𝓝 0] (fun ε ↦ ε ^ 2) :=
    hnear.mono fun φ₀ ⟨hd, hm⟩ ↦ ⟨H φ₀ 0, hderF φ₀ hd hm,
      ((isBigO_refl (fun ε : ℝ ↦ ε) (𝓝 0)).mul ((hdiff φ₀ hd hm).hasFDerivAt.isBigO_sub.congr
        (fun _ ↦ rfl) (fun ε ↦ sub_zero ε))).congr (fun ε ↦ by rw [hFeq φ₀ ε]; ring)
        (fun ε ↦ by simp [sq])⟩
  have heq : ∀ᶠ φ₀ in 𝓝 (0 : ℝ), deriv (F φ₀) 0 = H φ₀ 0 :=
    hnear.mono fun φ₀ ⟨hd, hm⟩ ↦ (hderF φ₀ hd hm).deriv
  have hH0 : H 0 0 = 0 := by
    simp only [H, zero_add, zero_mul, accM01, accS1, accS2, accD0C, accD0P, sin_zero, zero_div,
      mul_zero, sub_zero]
  refine ⟨h1, by rw [(hderF 0 hden0 hm00_0).deriv, hH0], ?_⟩
  have hdenc : ContinuousAt (accDenom np) 0 := (continuous_const.add continuous_cos).continuousAt
  have hs1d : HasDerivAt (accS1 np) A⁻¹ 0 := by
    refine (hasDerivAt_mul_zero sin_zero (hasDerivAt_sin 0) (hdenc.inv₀ hden0)).congr_deriv ?_
    simp [accDenom, cos_zero, A]
  have hs1_0 : accS1 np 0 = 0 := by simp [accS1, sin_zero]
  have hs2c : ContinuousAt (accS2 np) 0 := by unfold accS2 accDenom; fun_prop (disch := exact hden0)
  have hi11c : ContinuousAt (accI11 np) 0 := by unfold accI11; fun_prop
  have hi12c : ContinuousAt (accI12 np) 0 := by unfold accI12; fun_prop
  have hd0cc : ContinuousAt (accD0C np) 0 := by
    unfold accD0C accS1 accDenom; fun_prop (disch := simpa [accDenom] using hden0)
  have hm01d : HasDerivAt (accM01 np) (-(np.α * np.κ * np.β₂) * (-np.α * A⁻¹ + 1) +
      accI11 np 0 * A⁻¹ * (-np.α * A⁻¹) + accI12 np 0 * A⁻¹) 0 := by
    have hg1 : ContinuousAt (fun φ₀ ↦ -(np.α * np.κ * np.β₂) * (accS2 np φ₀ + 1)) 0 :=
      continuousAt_const.mul (hs2c.add continuousAt_const)
    have hg2 : ContinuousAt (fun φ₀ ↦ accI11 np φ₀ * accS2 np φ₀) 0 := hi11c.mul hs2c
    refine (((hasDerivAt_mul_zero sin_zero (hasDerivAt_sin 0) hg1).add
      (hasDerivAt_mul_zero hs1_0 hs1d hg2)).add
      (hasDerivAt_mul_zero hs1_0 hs1d hi12c)).congr_of_eventuallyEq
      (Eventually.of_forall fun φ₀ ↦ by simp only [accM01, Pi.add_apply]; ring) |>.congr_deriv ?_
    simp only [cos_zero, accS2, accDenom, A]; ring
  have hd0pd : HasDerivAt (accD0P np)
      (2 * np.σ ^ 2 * A⁻¹ * (-np.α * A⁻¹) + (-np.α * A⁻¹)) 0 := by
    have hg1 : ContinuousAt (fun φ₀ ↦ 2 * np.σ ^ 2 * accS2 np φ₀) 0 := continuousAt_const.mul hs2c
    have hg2 : ContinuousAt (fun φ₀ ↦ (cos φ₀ + sin φ₀ * accS1 np φ₀) * accS2 np φ₀) 0 :=
      (continuous_cos.continuousAt.add (continuous_sin.continuousAt.mul hs1d.continuousAt)).mul hs2c
    refine ((hasDerivAt_mul_zero hs1_0 hs1d hg1).add
      (hasDerivAt_mul_zero sin_zero (hasDerivAt_sin 0) hg2)).congr_of_eventuallyEq
      (Eventually.of_forall fun φ₀ ↦ by simp only [accD0P, Pi.add_apply]; ring) |>.congr_deriv ?_
    simp only [cos_zero, sin_zero, accS1, accS2, accDenom, zero_div, mul_zero, add_zero, A]; ring
  have hnum : HasDerivAt (fun φ₀ ↦ accM01 np φ₀ * (ω ^ 2 * c) -
      (accD0C np φ₀ * (φ₀ * v₁₀) - accD0P np φ₀ * (ω * s)))
      ((-(np.α * np.κ * np.β₂) * (-np.α * A⁻¹ + 1) + accI11 np 0 * A⁻¹ * (-np.α * A⁻¹) +
        accI12 np 0 * A⁻¹) * (ω ^ 2 * c) - (3 * v₁₀ -
        (2 * np.σ ^ 2 * A⁻¹ * (-np.α * A⁻¹) + (-np.α * A⁻¹)) * (ω * s))) 0 := by
    have hgc : ContinuousAt (fun φ₀ ↦ accD0C np φ₀ * v₁₀) 0 := hd0cc.mul continuousAt_const
    have hc3 : HasDerivAt (fun φ₀ ↦ φ₀ * (accD0C np φ₀ * v₁₀)) (3 * v₁₀) 0 := by
      refine (hasDerivAt_mul_zero rfl (hasDerivAt_id 0) hgc).congr_deriv ?_
      simp only [one_mul, accD0C, accS1, sin_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, add_zero, cos_zero, one_pow]; norm_num
    refine ((hm01d.mul_const (ω ^ 2 * c)).sub
      (hc3.sub (hd0pd.mul_const (ω * s)))).congr_of_eventuallyEq
      (Eventually.of_forall fun φ₀ ↦ by simp only [Pi.sub_apply]; ring)
  have hnum0 : accM01 np 0 * (ω ^ 2 * c) -
      (accD0C np 0 * (0 * v₁₀) - accD0P np 0 * (ω * s)) = 0 := by
    simp [accM01, accS1, accD0P, sin_zero]
  have hm00_inv : ContinuousAt (fun φ₀ ↦ (accM00 np φ₀)⁻¹) 0 := hm00_cont.inv₀ hm00_0
  have hHder : HasDerivAt (fun φ₀ ↦ H φ₀ 0) (symOdeA2 np * v₁₀ +
      asymVelODEForcingS np ω * s + asymVelODEForcingC np ω * c) 0 := by
    refine ((hasDerivAt_mul_zero hnum0 hnum hm00_inv).congr_of_eventuallyEq
      (Eventually.of_forall fun φ₀ ↦ by
        simp only [H, zero_mul, add_zero, zero_add, sub_zero, div_eq_mul_inv])).congr_deriv ?_
    simp only [accM00, accS1, sin_zero, zero_div, mul_zero, sub_zero, symOdeA2_def,
      asymVelODEForcingS_def, asymVelODEForcingC_def, accI11, accI12, cos_zero]
    dsimp only [A] at hα ⊢; rw [add_comm 1 np.κ]; field_simp [hα, hκ]; ring
  exact hHder.congr_of_eventuallyEq heq

/-! ## 3. Closed-Form Asymmetric Velocity `v₁₀(t)`, Uniqueness, Decay, and Eq. (35) Note -/

/-- Corrected closed-form `O(ε φ₀)` velocity correction `v₁₀(t)`
(Eq. (35) `sin`/`cos` correction). -/
def asymVelExact (np : NondimParams) (ω t : ℝ) : ℝ :=
  asymVelC2 np ω * (cos (ω * t) - exp (-3 * t / (1 + np.κ))) + asymVelC3 np ω * sin (ω * t)
/-- Definitional equation for `asymVelExact`. -/
theorem asymVelExact_def (np : NondimParams) (ω t : ℝ) :
    asymVelExact np ω t = asymVelC2 np ω * (cos (ω * t) - exp (-3 * t / (1 + np.κ))) +
      asymVelC3 np ω * sin (ω * t) := by unfold asymVelExact; rfl

/-- Printed `O(ε φ₀)` velocity correction in Eq. (35) with `sin` and `cos` swapped
(Eq. (35) correction note). -/
def asymVelPrinted (np : NondimParams) (ω t : ℝ) : ℝ :=
  asymVelC2 np ω * (sin (ω * t) - exp (-3 * t / (1 + np.κ))) + asymVelC3 np ω * cos (ω * t)
/-- Definitional equation for `asymVelPrinted`. -/
theorem asymVelPrinted_def (np : NondimParams) (ω t : ℝ) :
    asymVelPrinted np ω t = asymVelC2 np ω * (sin (ω * t) - exp (-3 * t / (1 + np.κ))) +
      asymVelC3 np ω * cos (ω * t) := by unfold asymVelPrinted; rfl

/-- Zero initial condition `v₁₀(0) = 0` for the corrected asymmetric velocity correction. -/
theorem asymVelExact_zero (np : NondimParams) (ω : ℝ) : asymVelExact np ω 0 = 0 := by
  rw [asymVelExact_def]; simp

/-- `asymVelExact` solves the exact `O(ε φ₀)` ODE
`v₁₀'(t) = a₂ v₁₀(t) + f_S sin(ω t) + f_C cos(ω t)`. -/
theorem asymVelExact_hasDerivAt (np : NondimParams) (ω t : ℝ)
    (hα : np.α + 1 ≠ 0) (hκ : np.κ + 1 ≠ 0) :
    HasDerivAt (asymVelExact np ω) (symOdeA2 np * asymVelExact np ω t +
      asymVelODEForcingS np ω * sin (ω * t) + asymVelODEForcingC np ω * cos (ω * t)) t := by
  have hcos : HasDerivAt (fun s ↦ cos (ω * s)) (-ω * sin (ω * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul ω).cos
  have hexp : HasDerivAt (fun s ↦ exp (-3 * s / (1 + np.κ)))
      ((-3 / (1 + np.κ)) * exp (-3 * t / (1 + np.κ))) t := by
    simpa [mul_comm] using (((hasDerivAt_id t).const_mul (-3)).div_const (1 + np.κ)).exp
  have hsin : HasDerivAt (fun s ↦ asymVelC3 np ω * sin (ω * s))
      (asymVelC3 np ω * (ω * cos (ω * t))) t := by
    simpa [mul_comm] using (((hasDerivAt_id t).const_mul ω).sin).const_mul (asymVelC3 np ω)
  have hsum := (((hcos.sub hexp).const_mul (asymVelC2 np ω)).add hsin).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ asymVelExact_def np ω s)
  refine hsum.congr_deriv ?_
  have hd3 : (np.κ + 1) ^ 2 * ω ^ 2 + 9 ≠ 0 := by positivity
  rw [asymVelExact_def, symOdeA2_def, asymVelC2_def, asymVelC3_def, asymVelODEForcingS_def,
    asymVelODEForcingC_def, delta1_def, delta3_def, add_comm 1 np.κ]
  dsimp only; field_simp [hα, hκ, hd3]; ring

/-- Uniqueness of `asymVelExact`: any `O(ε φ₀)` ODE solution with `y(0) = 0` equals
`asymVelExact np ω` everywhere. -/
theorem asymVelExact_unique (np : NondimParams) (ω : ℝ) (hα : np.α + 1 ≠ 0) (hκ : np.κ + 1 ≠ 0)
    (y : ℝ → ℝ) (hy0 : y 0 = 0)
    (hy : ∀ t, HasDerivAt y (symOdeA2 np * y t + asymVelODEForcingS np ω * sin (ω * t) +
      asymVelODEForcingC np ω * cos (ω * t)) t) :
    ∀ t, y t = asymVelExact np ω t := fun t ↦ by
  let diff : ℝ → ℝ := fun s ↦ y s - asymVelExact np ω s
  have hd0 : diff 0 = 0 := by simp [diff, hy0, asymVelExact_zero]
  have hd : ∀ s, HasDerivAt diff (symOdeA2 np * diff s) s := fun s ↦ by
    convert (hy s).sub (asymVelExact_hasDerivAt np ω s hα hκ) using 1; simp only [diff]; ring
  exact sub_eq_zero.mp (linear_ode_eq_zero_of_init_zero (symOdeA2 np) diff hd0 hd t)

/-- Steady-state oscillatory part `v_{10,ss}(t) = c₂ cos(ω t) + c₃ sin(ω t)` of `v₁₀(t)`. -/
def asymVelSteady (np : NondimParams) (ω t : ℝ) : ℝ :=
  asymVelC2 np ω * cos (ω * t) + asymVelC3 np ω * sin (ω * t)
/-- Definitional equation for `asymVelSteady`. -/
theorem asymVelSteady_def (np : NondimParams) (ω t : ℝ) :
    asymVelSteady np ω t = asymVelC2 np ω * cos (ω * t) + asymVelC3 np ω * sin (ω * t) := by
  unfold asymVelSteady; rfl

/-- Exponential transient decay: `asymVelExact np ω t - asymVelSteady np ω t → 0` as `t → ∞`
whenever `0 ≤ κ`. -/
theorem asymVelExact_sub_steady_tendsto (np : NondimParams) (ω : ℝ) (hκ : 0 ≤ np.κ) :
    Tendsto (fun t ↦ asymVelExact np ω t - asymVelSteady np ω t) atTop (𝓝 0) := by
  have hdiff : (fun t ↦ asymVelExact np ω t - asymVelSteady np ω t) =
      fun t ↦ (-asymVelC2 np ω) * exp (-3 * t / (1 + np.κ)) := by
    ext t; rw [asymVelExact_def, asymVelSteady_def]; ring
  have hc : 0 < 3 / (1 + np.κ) := div_pos (by norm_num) (by linarith)
  have hlin : Tendsto (fun t : ℝ ↦ -3 * t / (1 + np.κ)) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc)).congr fun t ↦ by
      simp only [Function.comp_apply, id_eq]; ring
  rw [hdiff]; simpa using (tendsto_const_nhds (x := -asymVelC2 np ω)).mul
    (Real.tendsto_exp_atBot.comp hlin)

/-- Period average of `asymVelSteady`: for `ω ≠ 0`, the integral over `[a, a + 2 π / ω]` is
zero, confirming `v₁₀` does not affect the direction-reversal condition at steady state. -/
theorem asymVelSteady_period_avg (np : NondimParams) (ω a : ℝ) (hω : ω ≠ 0) :
    ∫ t in a..(a + 2 * π / ω), asymVelSteady np ω t = 0 := by
  have hfun : (fun t ↦ asymVelSteady np ω t) =
      (fun t ↦ asymVelC2 np ω * cos (ω * t) + asymVelC3 np ω * sin (ω * t)) :=
    funext fun t ↦ asymVelSteady_def np ω t
  have hi : ∀ {f : ℝ → ℝ}, Continuous f →
      IntervalIntegrable f MeasureTheory.volume a (a + 2 * π / ω) :=
    fun hf ↦ hf.intervalIntegrable _ _
  have hper : ω * (a + 2 * π / ω) = ω * a + 2 * π := by field_simp [hω]
  have hc : ∫ t in a..(a + 2 * π / ω), cos (ω * t) = 0 := by
    rw [intervalIntegral.integral_comp_mul_left cos hω, integral_cos, hper, Real.sin_add_two_pi,
      sub_self, smul_zero]
  have hs : ∫ t in a..(a + 2 * π / ω), sin (ω * t) = 0 := by
    rw [intervalIntegral.integral_comp_mul_left sin hω, integral_sin, hper, Real.cos_add_two_pi,
      sub_self, smul_zero]
  rw [hfun, intervalIntegral.integral_add (hi (by fun_prop)) (hi (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hc, hs,
    mul_zero, mul_zero, add_zero]

/-- Eq. (35) correction note: the printed Eq. (35) formula evaluates at `t = 0` to `c₃ - c₂`. -/
theorem asymVelPrinted_at_zero (np : NondimParams) (ω : ℝ) :
    asymVelPrinted np ω 0 = asymVelC3 np ω - asymVelC2 np ω := by
  rw [asymVelPrinted_def]; simp; ring

/-- Eq. (35) `sin`/`cos` counterexample: on uniform slender-rod parameters
`α = 1, σ = 1, κ = 1, β₁ = 1 / 2, β₂ = 1 / 2, η₁ = 1 / 12, η₂ = 1 / 12, ω = 1` (realized by a
valid positive-inertia rigid-link `TwistcarParams` with `p.Valid`, `0 < p.J₁`, `0 < p.J₂`),
`asymVelPrinted np 1 0 = -9 / 26 ≠ 0` and `asymVelPrinted` fails the `O(ε φ₀)` ODE at `t = 0`. -/
theorem asymVelPrinted_counterexample :
    let p : TwistcarParams :=
      { l₁ := 1, l₂ := 1, b₁ := 1 / 2, b₂ := 1 / 2, b₀ := 0, m₁ := 1, m₂ := 1, m₀ := 0,
        J₁ := 1 / 12, J₂ := 1 / 12, d := 1, c := 1 }
    let np := p.toNondimExact
    p.Valid ∧ 0 < p.J₁ ∧ 0 < p.J₂ ∧ np.Valid ∧
      asymVelPrinted np 1 0 = -9 / 26 ∧ asymVelPrinted np 1 0 ≠ 0 ∧
      ¬ ∀ t, HasDerivAt (asymVelPrinted np 1) (symOdeA2 np * asymVelPrinted np 1 t +
        asymVelODEForcingS np 1 * sin (1 * t) + asymVelODEForcingC np 1 * cos (1 * t)) t := by
  dsimp only
  set p : TwistcarParams :=
    { l₁ := 1, l₂ := 1, b₁ := 1 / 2, b₂ := 1 / 2, b₀ := 0, m₁ := 1, m₂ := 1, m₀ := 0,
      J₁ := 1 / 12, J₂ := 1 / 12, d := 1, c := 1 }
  set np := p.toNondimExact
  have hp : p.Valid := by rw [TwistcarParams.valid_def]; dsimp only [p]; norm_num
  have hJ₁ : 0 < p.J₁ := by dsimp only [p]; norm_num
  have hJ₂ : 0 < p.J₂ := by dsimp only [p]; norm_num
  have hnp_eq : np =
      { α := 1, σ := 1, κ := 1, β₁ := 1 / 2, β₂ := 1 / 2, η₁ := 1 / 12, η₂ := 1 / 12 } := by
    simp only [np, p, TwistcarParams.toNondimExact_def, TwistcarParams.mergedM1_def,
      TwistcarParams.mergedB1Exact_def, TwistcarParams.mergedJ1Exact_def]
    congr 1 <;> norm_num
  have hnp : np.Valid := by rw [NondimParams.valid_def, hnp_eq]; norm_num
  have hc2 : asymVelC2 np 1 = 1 / 26 := by
    rw [asymVelC2_def, delta1_def, delta3_def, hnp_eq]; norm_num
  have hc3 : asymVelC3 np 1 = -4 / 13 := by
    rw [asymVelC3_def, delta1_def, delta3_def, hnp_eq]; norm_num
  have hval : asymVelPrinted np 1 0 = -9 / 26 := by
    rw [asymVelPrinted_at_zero, hc2, hc3]; norm_num
  refine ⟨hp, hJ₁, hJ₂, hnp, hval, by rw [hval]; norm_num, fun hode ↦ ?_⟩
  have hcos : HasDerivAt (fun s : ℝ ↦ cos (1 * s)) (-1 * sin (1 * 0)) 0 := by
    simpa [mul_comm] using ((hasDerivAt_id (0 : ℝ)).const_mul 1).cos
  have hsin : HasDerivAt (fun s : ℝ ↦ sin (1 * s)) (1 * cos (1 * 0)) 0 := by
    simpa [mul_comm] using ((hasDerivAt_id (0 : ℝ)).const_mul 1).sin
  have hexp : HasDerivAt (fun s : ℝ ↦ exp (-3 * s / (1 + np.κ))) (-3 / 2) 0 := by
    refine ((((hasDerivAt_id (0 : ℝ)).const_mul (-3)).div_const (1 + np.κ)).exp).congr_deriv ?_
    rw [hnp_eq]; norm_num
  have hder : HasDerivAt (asymVelPrinted np 1) (asymVelC2 np 1 * (1 + 3 / 2)) 0 := by
    have h1 := (((hsin.sub hexp).const_mul (asymVelC2 np 1)).add
      (hcos.const_mul (asymVelC3 np 1))).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ asymVelPrinted_def np 1 s)
    refine h1.congr_deriv ?_; simp only [mul_zero, cos_zero, sin_zero, mul_one, add_zero]; ring
  have heq := (hode 0).unique hder
  have ha2 : symOdeA2 np = -3 / 2 := by rw [symOdeA2_def, hnp_eq]; norm_num
  have hfC : asymVelODEForcingC np 1 = -1 / 4 := by
    rw [asymVelODEForcingC_def]; dsimp only; rw [hnp_eq]; norm_num
  rw [hval, ha2, hfC, hc2] at heq
  simp only [mul_zero, sin_zero, cos_zero, mul_one, add_zero] at heq
  norm_num at heq

/-! ## 4. Steady-State Asymmetric Angular Velocity and Mean Path Curvature -/

/-- Steady-state asymmetric orientation angular velocity `θ'_{ss}(t)` (Eq. (36)). -/
def asymThetaDotSteady (np : NondimParams) (ε φ₀ ω t : ℝ) : ℝ :=
  ε * asymThetaD0 np ω * sin (ω * t) + ε ^ 2 * φ₀ * (asymThetaD1 np ω +
    asymThetaD2 np ω * sin (2 * ω * t) + asymThetaD3 np ω * cos (2 * ω * t))
/-- Definitional equation for `asymThetaDotSteady`. -/
theorem asymThetaDotSteady_def (np : NondimParams) (ε φ₀ ω t : ℝ) :
    asymThetaDotSteady np ε φ₀ ω t = ε * asymThetaD0 np ω * sin (ω * t) +
      ε ^ 2 * φ₀ * (asymThetaD1 np ω + asymThetaD2 np ω * sin (2 * ω * t) +
        asymThetaD3 np ω * cos (2 * ω * t)) := by unfold asymThetaDotSteady; rfl

private lemma o1_sin_sub (c : ℝ) : (fun ε : ℝ ↦ sin (ε * c) - ε * c) =O[𝓝 0] (fun ε ↦ ε ^ 2) := by
  have h1le : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), |ε| ≤ 1 :=
    (continuous_abs.tendsto (0 : ℝ)).eventually (ge_mem_nhds (by norm_num : |(0 : ℝ)| < 1))
  refine IsBigO.of_bound (|c| ^ 3 / 6) (h1le.mono fun ε hε ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm, abs_pow, sq_abs]
  calc |ε * c - sin (ε * c)| ≤ |ε * c| ^ 3 / 6 := Real.abs_sub_sin_le _
    _ = (|c| ^ 3 / 6) * (|ε| * ε ^ 2) := by
      rw [abs_mul, mul_pow, show |ε| ^ 3 = |ε| * |ε| ^ 2 by ring, sq_abs]; ring
    _ ≤ (|c| ^ 3 / 6) * (1 * ε ^ 2) := by gcongr
    _ = (|c| ^ 3 / 6) * ε ^ 2 := by ring

private lemma o1_cos_sub (c : ℝ) : (fun ε : ℝ ↦ cos (ε * c) - 1) =O[𝓝 0] (fun ε ↦ ε ^ 2) := by
  refine IsBigO.of_bound (c ^ 2 / 2) (Eventually.of_forall fun ε ↦ ?_)
  have hl := Real.one_sub_sq_div_two_le_cos (x := ε * c); have hh := Real.cos_le_one (ε * c)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, sq_abs, abs_le]
  have hsq : (ε * c) ^ 2 / 2 = c ^ 2 / 2 * ε ^ 2 := by ring
  have hnn : 0 ≤ c ^ 2 / 2 * ε ^ 2 := by positivity
  exact ⟨by linarith, by linarith⟩

private lemma o1_taylor2_mul {f g : ℝ → ℝ} {f₀ f₁ g₀ g₁ : ℝ}
    (hf : (fun ε ↦ f ε - (f₀ + ε * f₁)) =O[𝓝 0] (fun ε ↦ ε ^ 2)) (hg_c : ContinuousAt g 0)
    (hg : (fun ε ↦ g ε - (g₀ + ε * g₁)) =O[𝓝 0] (fun ε ↦ ε ^ 2)) :
    (fun ε ↦ f ε * g ε - (f₀ * g₀ + ε * (f₀ * g₁ + f₁ * g₀))) =O[𝓝 0] (fun ε ↦ ε ^ 2) := by
  have h1 : (fun ε ↦ (f ε - (f₀ + ε * f₁)) * g ε) =O[𝓝 0] (fun ε ↦ ε ^ 2) := by
    simpa only [mul_one] using hf.mul (hg_c.tendsto.isBigO_one ℝ)
  have hfc : ContinuousAt (fun ε : ℝ ↦ f₀ + ε * f₁) 0 := by fun_prop
  have h2 : (fun ε ↦ (f₀ + ε * f₁) * (g ε - (g₀ + ε * g₁))) =O[𝓝 0] (fun ε ↦ ε ^ 2) := by
    simpa only [one_mul] using (hfc.tendsto.isBigO_one ℝ).mul hg
  have h3 : (fun ε : ℝ ↦ ε ^ 2 * (f₁ * g₁)) =O[𝓝 0] (fun ε ↦ ε ^ 2) := by
    simpa [mul_comm] using (isBigO_refl (fun ε : ℝ ↦ ε ^ 2) (𝓝 0)).const_mul_left (f₁ * g₁)
  exact ((h1.add h2).add h3).congr (fun ε ↦ by ring) (fun _ ↦ rfl)

/-- Asymptotic expansion of `angVelNondim` at `(ε, φ₀) = (0, 0)` along the steady-state speed
`ε² v_{2,ss}(t) + ε φ₀ v_{10,ss}(t)`: extracts `g₁(φ₀)` and `g₂(φ₀)` solving the `O(ε³)`
expansion at small `φ₀`, bounds `g₁(φ₀) - d₀ sin(ω t) = O(φ₀²)`, and proves `HasDerivAt`
matching for the `ε¹ φ₀⁰`, `ε¹ φ₀¹`, `ε² φ₀⁰`, and `ε² φ₀¹` coefficients. -/
theorem angVelNondim_asym_expansion (np : NondimParams) (ω t : ℝ) (hα : np.α + 1 ≠ 0) :
    ∃ g₁ g₂ : ℝ → ℝ,
      (∀ᶠ φ₀ in 𝓝 (0 : ℝ),
        HasDerivAt (fun ε ↦ angVelNondim np
          (ε ^ 2 * symVelSteady np ω t + ε * φ₀ * asymVelSteady np ω t)
          (φ₀ + ε * cos (ω * t)) (-ε * ω * sin (ω * t))) (g₁ φ₀) 0 ∧
        (fun ε ↦ angVelNondim np
          (ε ^ 2 * symVelSteady np ω t + ε * φ₀ * asymVelSteady np ω t)
          (φ₀ + ε * cos (ω * t)) (-ε * ω * sin (ω * t)) -
          (ε * g₁ φ₀ + ε ^ 2 * g₂ φ₀)) =O[𝓝 0] (fun ε ↦ ε ^ 3)) ∧
      (fun φ₀ ↦ g₁ φ₀ - asymThetaD0 np ω * sin (ω * t)) =O[𝓝 0] (fun φ₀ ↦ φ₀ ^ 2) ∧
      g₁ 0 = asymThetaD0 np ω * sin (ω * t) ∧ HasDerivAt g₁ 0 0 ∧ g₂ 0 = 0 ∧
      HasDerivAt g₂ (asymThetaD1 np ω + asymThetaD2 np ω * sin (2 * ω * t) +
        asymThetaD3 np ω * cos (2 * ω * t)) 0 := by
  set c := cos (ω * t); set s := sin (ω * t)
  set v₂ := symVelSteady np ω t; set v₁₀ := asymVelSteady np ω t
  set g₁ : ℝ → ℝ := fun φ₀ ↦
    sin φ₀ / (np.α + cos φ₀) * (φ₀ * v₁₀) + np.α * ω * s / (np.α + cos φ₀)
  set g₂ : ℝ → ℝ := fun φ₀ ↦
    sin φ₀ / (np.α + cos φ₀) * v₂ + (np.α * cos φ₀ + 1) / (np.α + cos φ₀) ^ 2 * c * (φ₀ * v₁₀) +
      np.α * ω * s * c * sin φ₀ / (np.α + cos φ₀) ^ 2
  refine ⟨g₁, g₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hcont : Continuous (fun φ₀ : ℝ ↦ np.α + cos φ₀) := continuous_const.add continuous_cos
    have h0 : np.α + cos 0 ≠ 0 := by simpa [cos_zero] using hα
    refine (hcont.continuousAt.eventually_ne h0).mono fun φ₀ hφ₀ ↦ ?_
    set G : ℝ → ℝ := fun ε ↦
      angVelNondim np (ε ^ 2 * v₂ + ε * φ₀ * v₁₀) (φ₀ + ε * c) (-ε * ω * s)
    set K : ℝ → ℝ := fun ε ↦
      sin (φ₀ + ε * c) / (np.α + cos (φ₀ + ε * c)) * (ε * v₂ + φ₀ * v₁₀) +
        np.α * ω * s / (np.α + cos (φ₀ + ε * c))
    have hGK : ∀ ε, G ε = ε * K ε := fun ε ↦ by dsimp only [G]; rw [angVelNondim_def]; ring
    have harg : HasDerivAt (fun ε ↦ φ₀ + ε * c) c 0 :=
      ((hasDerivAt_const (0 : ℝ) φ₀).add ((hasDerivAt_id 0).mul_const c)).congr_deriv (by ring)
    have hden : HasDerivAt (fun ε ↦ np.α + cos (φ₀ + ε * c)) (-sin φ₀ * c) 0 :=
      ((hasDerivAt_const (0 : ℝ) np.α).add harg.cos).congr_deriv (by
        simp only [zero_mul, add_zero, zero_add])
    have hφ₀' : np.α + cos (φ₀ + 0 * c) ≠ 0 := by simpa using hφ₀
    have hs1 : HasDerivAt (fun ε ↦ sin (φ₀ + ε * c) / (np.α + cos (φ₀ + ε * c)))
        ((np.α * cos φ₀ + 1) / (np.α + cos φ₀) ^ 2 * c) 0 := by
      refine (harg.sin.div hden hφ₀').congr_deriv ?_
      have hsc : cos φ₀ ^ 2 + sin φ₀ ^ 2 = 1 := cos_sq_add_sin_sq φ₀
      simp only [zero_mul, add_zero]; field_simp [hφ₀]; linear_combination c * hsc
    have hKder : HasDerivAt K (g₂ φ₀) 0 := by
      have hv : HasDerivAt (fun ε ↦ ε * v₂ + φ₀ * v₁₀) v₂ 0 :=
        (((hasDerivAt_id (0 : ℝ)).mul_const v₂).add
          (hasDerivAt_const 0 (φ₀ * v₁₀))).congr_deriv (by ring)
      have ht2 : HasDerivAt (fun ε ↦ np.α * ω * s / (np.α + cos (φ₀ + ε * c)))
          (np.α * ω * s * c * sin φ₀ / (np.α + cos φ₀) ^ 2) 0 := by
        refine ((hasDerivAt_const (0 : ℝ) (np.α * ω * s)).div hden hφ₀').congr_deriv ?_
        simp only [zero_mul, add_zero, zero_sub]; ring
      refine ((hs1.mul hv).add ht2).congr_deriv ?_
      simp only [zero_mul, add_zero, zero_add, g₂]; ring
    refine ⟨(hasDerivAt_mul_zero rfl (hasDerivAt_id 0) hKder.continuousAt).congr_deriv
      (by simp [g₁, K]) |>.congr_of_eventuallyEq (Eventually.of_forall hGK), ?_⟩
    have hsinφ : (fun ε ↦ sin (φ₀ + ε * c) - (sin φ₀ + ε * (c * cos φ₀))) =O[𝓝 0]
        (fun ε ↦ ε ^ 2) :=
      (((o1_cos_sub c).const_mul_left (sin φ₀)).add
        ((o1_sin_sub c).const_mul_left (cos φ₀))).congr (fun ε ↦ by rw [Real.sin_add]; ring)
        (fun _ ↦ rfl)
    have hcosφ : (fun ε ↦ cos (φ₀ + ε * c) - (cos φ₀ + ε * (-c * sin φ₀))) =O[𝓝 0]
        (fun ε ↦ ε ^ 2) :=
      (((o1_cos_sub c).const_mul_left (cos φ₀)).sub
        ((o1_sin_sub c).const_mul_left (sin φ₀))).congr (fun ε ↦ by rw [Real.cos_add]; ring)
        (fun _ ↦ rfl)
    have hdenc : ContinuousAt (fun ε ↦ np.α + cos (φ₀ + ε * c)) 0 := by fun_prop
    have hinv_c : ContinuousAt (fun ε ↦ (np.α + cos (φ₀ + ε * c))⁻¹) 0 := hdenc.inv₀ hφ₀'
    have hne : ∀ᶠ ε in 𝓝 0, np.α + cos (φ₀ + ε * c) ≠ 0 := hdenc.tendsto.eventually_ne hφ₀'
    set den₀ := np.α + cos φ₀; set d₁ := -c * sin φ₀
    have hrem : (fun ε ↦ -((den₀ - ε * d₁) * (cos (φ₀ + ε * c) - (cos φ₀ + ε * d₁)) -
        ε ^ 2 * d₁ ^ 2) * (den₀ ^ 2)⁻¹ * (np.α + cos (φ₀ + ε * c))⁻¹) =O[𝓝 0]
        (fun ε ↦ ε ^ 2) := by
      have ha_c : ContinuousAt (fun ε : ℝ ↦ den₀ - ε * d₁) 0 := by fun_prop
      have ha : (fun ε ↦ (den₀ - ε * d₁) * (cos (φ₀ + ε * c) - (cos φ₀ + ε * d₁))) =O[𝓝 0]
          (fun ε ↦ ε ^ 2) := by
        simpa only [one_mul] using (ha_c.tendsto.isBigO_one ℝ).mul hcosφ
      have hb : (fun ε : ℝ ↦ ε ^ 2 * d₁ ^ 2) =O[𝓝 0] (fun ε ↦ ε ^ 2) := by
        simpa [mul_comm] using (isBigO_refl (fun ε : ℝ ↦ ε ^ 2) (𝓝 0)).const_mul_left (d₁ ^ 2)
      exact ((((ha.sub hb).neg_left).const_mul_left ((den₀ ^ 2)⁻¹)).mul
        (hinv_c.tendsto.isBigO_one ℝ)).congr (fun ε ↦ by ring) (fun ε ↦ by rw [mul_one])
    have hinv2 : (fun ε ↦ (np.α + cos (φ₀ + ε * c))⁻¹ -
        (den₀⁻¹ + ε * (c * sin φ₀ / den₀ ^ 2))) =O[𝓝 0] (fun ε ↦ ε ^ 2) :=
      hrem.congr' (hne.mono fun ε hε ↦ by
        dsimp only [d₁]; field_simp [hφ₀, hε]; dsimp only [den₀]; ring) EventuallyEq.rfl
    have hA : (fun ε ↦ sin (φ₀ + ε * c) / (np.α + cos (φ₀ + ε * c)) -
        (sin φ₀ / den₀ + ε * ((np.α * cos φ₀ + 1) / den₀ ^ 2 * c))) =O[𝓝 0] (fun ε ↦ ε ^ 2) := by
      refine (o1_taylor2_mul hsinφ hinv_c hinv2).congr (fun ε ↦ ?_) (fun _ ↦ rfl)
      have hsc : cos φ₀ ^ 2 + sin φ₀ ^ 2 = 1 := cos_sq_add_sin_sq φ₀
      rw [div_eq_mul_inv]; field_simp [hφ₀]; linear_combination -(ε * c) * hsc
    have hv_o : (fun ε : ℝ ↦ (ε * v₂ + φ₀ * v₁₀) - (φ₀ * v₁₀ + ε * v₂)) =O[𝓝 0]
        (fun ε ↦ ε ^ 2) := by
      simpa using (isBigO_zero (fun ε : ℝ ↦ ε ^ 2) (𝓝 0)).congr (fun ε ↦ by ring) (fun _ ↦ rfl)
    have hK_o2 : (fun ε ↦ K ε - K 0 - ε * g₂ φ₀) =O[𝓝 0] (fun ε ↦ ε ^ 2) :=
      ((o1_taylor2_mul hA (by fun_prop) hv_o).add (hinv2.const_mul_left (np.α * ω * s))).congr
        (fun ε ↦ by simp only [K, g₂, den₀, zero_mul, add_zero, zero_add]; ring) (fun _ ↦ rfl)
    exact ((isBigO_refl (fun ε : ℝ ↦ ε) (𝓝 0)).mul hK_o2).congr
      (fun ε ↦ by dsimp only [G] at hGK; rw [hGK ε]; simp only [K, g₁, zero_mul, add_zero]; ring)
      (fun ε ↦ by ring)
  · have hden0 : ContinuousAt (fun φ₀ ↦ (np.α + cos φ₀)⁻¹) 0 :=
      (continuous_const.add continuous_cos).continuousAt.inv₀ (by simpa [cos_zero] using hα)
    have hsinφ0 : (fun φ₀ : ℝ ↦ sin φ₀ * φ₀) =O[𝓝 0] (fun φ₀ ↦ φ₀ ^ 2) :=
      IsBigO.of_bound 1 (Eventually.of_forall fun φ₀ ↦ by
        rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow, sq]
        exact mul_le_mul_of_nonneg_right Real.abs_sin_le_abs (abs_nonneg _))
    have ha : (fun φ₀ : ℝ ↦ sin φ₀ / (np.α + cos φ₀) * (φ₀ * v₁₀)) =O[𝓝 0]
        (fun φ₀ ↦ φ₀ ^ 2) :=
      ((hsinφ0.mul (hden0.tendsto.isBigO_one ℝ)).const_mul_left v₁₀).congr
        (fun φ₀ ↦ by rw [div_eq_mul_inv]; ring) (fun φ₀ ↦ by rw [mul_one])
    have hcos1 : (fun φ₀ : ℝ ↦ cos φ₀ - 1) =O[𝓝 0] (fun φ₀ ↦ φ₀ ^ 2) :=
      (o1_cos_sub 1).congr (fun φ₀ ↦ by rw [mul_one]) (fun _ ↦ rfl)
    have hb : (fun φ₀ : ℝ ↦
        np.α * ω * s * (1 - cos φ₀) / ((np.α + cos φ₀) * (np.α + 1))) =O[𝓝 0]
        (fun φ₀ ↦ φ₀ ^ 2) :=
      ((hcos1.neg_left.mul (hden0.tendsto.isBigO_one ℝ)).const_mul_left
        (np.α * ω * s * (np.α + 1)⁻¹)).congr
        (fun φ₀ ↦ by rw [div_eq_mul_inv, mul_inv]; ring) (fun φ₀ ↦ by rw [mul_one])
    have hne : ∀ᶠ φ₀ in 𝓝 (0 : ℝ), np.α + cos φ₀ ≠ 0 :=
      (continuous_const.add continuous_cos).continuousAt.tendsto.eventually_ne
        (by simpa [cos_zero] using hα)
    refine (ha.add hb).congr' (hne.mono fun φ₀ hφ₀ ↦ ?_) EventuallyEq.rfl
    simp only [g₁, asymThetaD0_def]; field_simp [hα, hφ₀]; ring
  · simp only [g₁, asymThetaD0_def, sin_zero, cos_zero]; ring
  · have hden0 : np.α + cos 0 ≠ 0 := by simpa [cos_zero] using hα
    have hden : HasDerivAt (fun φ₀ ↦ np.α + cos φ₀) 0 0 := by
      convert (hasDerivAt_const (0 : ℝ) np.α).add (hasDerivAt_cos 0) using 1; simp
    have h1 := ((hasDerivAt_sin (0 : ℝ)).div hden hden0).mul ((hasDerivAt_id (0 : ℝ)).mul_const v₁₀)
    have h2 := (hasDerivAt_const (0 : ℝ) (np.α * ω * s)).div hden hden0
    refine (h1.add h2).congr_deriv ?_; simp
  · simp [g₂, sin_zero, cos_zero]
  · have hden0 : np.α + cos 0 ≠ 0 := by simpa [cos_zero] using hα
    have hden : HasDerivAt (fun φ₀ ↦ np.α + cos φ₀) 0 0 := by
      convert (hasDerivAt_const (0 : ℝ) np.α).add (hasDerivAt_cos 0) using 1; simp
    have hs1 : HasDerivAt (fun φ₀ ↦ sin φ₀ / (np.α + cos φ₀)) (1 / (np.α + 1)) 0 := by
      refine ((hasDerivAt_sin 0).div hden hden0).congr_deriv ?_; simp [cos_zero]; field_simp [hα]
    have ht1 : HasDerivAt (fun φ₀ ↦ sin φ₀ / (np.α + cos φ₀) * v₂) (v₂ / (np.α + 1)) 0 := by
      refine (hs1.mul_const v₂).congr_deriv ?_; ring
    have hden2 : HasDerivAt (fun φ₀ ↦ (np.α + cos φ₀) ^ 2) 0 0 := by
      convert hden.pow 2 using 1; simp
    have hden2_0 : (np.α + cos 0) ^ 2 ≠ 0 := by simpa [cos_zero] using pow_ne_zero 2 hα
    have hnum2 : HasDerivAt (fun φ₀ ↦ np.α * cos φ₀ + 1) 0 0 := by
      convert ((hasDerivAt_cos 0).const_mul np.α).add (hasDerivAt_const 0 1) using 1; simp
    have ht2 : HasDerivAt (fun φ₀ ↦ (np.α * cos φ₀ + 1) / (np.α + cos φ₀) ^ 2 * c * (φ₀ * v₁₀))
        (c * v₁₀ / (np.α + 1)) 0 := by
      have hq := ((hnum2.div hden2 hden2_0).mul_const c).mul ((hasDerivAt_id (0 : ℝ)).mul_const v₁₀)
      refine hq.congr_deriv ?_; simp [cos_zero]; field_simp [hα]
    have ht3 : HasDerivAt (fun φ₀ ↦ np.α * ω * s * c * sin φ₀ / (np.α + cos φ₀) ^ 2)
        (np.α * ω * s * c / (np.α + 1) ^ 2) 0 := by
      refine (((hasDerivAt_sin 0).const_mul (np.α * ω * s * c)).div hden2 hden2_0).congr_deriv ?_
      simp [cos_zero]; field_simp [hα]
    refine ((ht1.add ht2).add ht3).congr_deriv ?_
    dsimp only [v₂, v₁₀]
    rw [asymThetaD1_eq, asymThetaD2_eq, asymThetaD3_eq, symVelSteady_def, asymVelSteady_def,
      show 2 * ω * t = 2 * (ω * t) by ring, Real.sin_two_mul, Real.cos_two_mul']
    have hs : s ^ 2 + c ^ 2 = 1 := sin_sq_add_cos_sq (ω * t)
    dsimp only [c, s]; field_simp [hα]
    linear_combination (np.α + 1) * asymVelC2 np ω * hs

/-- Steady-state period average of `asymThetaDotSteady`: over `[a, a + 2 π / ω]` (`ω ≠ 0`),
the oscillatory terms vanish, leaving `ε² φ₀ d₁`. -/
theorem asymThetaDotSteady_period_avg (np : NondimParams) (ε φ₀ ω a : ℝ) (hω : ω ≠ 0) :
    (ω / (2 * π)) * ∫ t in a..(a + 2 * π / ω), asymThetaDotSteady np ε φ₀ ω t =
      ε ^ 2 * φ₀ * asymThetaD1 np ω := by
  have hfun : (fun t ↦ asymThetaDotSteady np ε φ₀ ω t) = (fun t ↦
      ε * asymThetaD0 np ω * sin (ω * t) + (ε ^ 2 * φ₀ * asymThetaD1 np ω +
      (ε ^ 2 * φ₀ * asymThetaD2 np ω * sin (2 * ω * t) +
      ε ^ 2 * φ₀ * asymThetaD3 np ω * cos (2 * ω * t)))) := by
    ext t; rw [asymThetaDotSteady_def]; ring
  have hi : ∀ {f : ℝ → ℝ}, Continuous f →
      IntervalIntegrable f MeasureTheory.volume a (a + 2 * π / ω) :=
    fun hf ↦ hf.intervalIntegrable _ _
  have h2ω : 2 * ω ≠ 0 := mul_ne_zero (by norm_num) hω
  have hper1 : ω * (a + 2 * π / ω) = ω * a + 2 * π := by field_simp [hω]
  have hper2 : 2 * ω * (a + 2 * π / ω) = 2 * ω * a + 4 * π := by field_simp [hω]; ring
  have hs1 : ∫ t in a..(a + 2 * π / ω), sin (ω * t) = 0 := by
    rw [intervalIntegral.integral_comp_mul_left sin hω, integral_sin, hper1, Real.cos_add_two_pi,
      sub_self, smul_zero]
  have hs2 : ∫ t in a..(a + 2 * π / ω), sin (2 * ω * t) = 0 := by
    rw [intervalIntegral.integral_comp_mul_left sin h2ω, integral_sin, hper2,
      show 2 * ω * a + 4 * π = (2 * ω * a + 2 * π) + 2 * π by ring,
      Real.cos_add_two_pi, Real.cos_add_two_pi, sub_self, smul_zero]
  have hc2 : ∫ t in a..(a + 2 * π / ω), cos (2 * ω * t) = 0 := by
    rw [intervalIntegral.integral_comp_mul_left cos h2ω, integral_cos, hper2,
      show 2 * ω * a + 4 * π = (2 * ω * a + 2 * π) + 2 * π by ring,
      Real.sin_add_two_pi, Real.sin_add_two_pi, sub_self, smul_zero]
  rw [hfun, intervalIntegral.integral_add (hi (by fun_prop))
      ((hi continuous_const).add ((hi (by fun_prop)).add (hi (by fun_prop)))),
    intervalIntegral.integral_add (hi continuous_const) ((hi (by fun_prop)).add (hi (by fun_prop))),
    intervalIntegral.integral_add (hi (by fun_prop)) (hi (by fun_prop)),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hs1, hs2, hc2, mul_zero, mul_zero, mul_zero, add_zero, zero_add, add_zero, smul_eq_mul]
  field_simp [hω, Real.pi_ne_zero]; ring

/-- Steady-state period average of the full asymmetric speed `ε² v_{2,ss}(t) + ε φ₀ v_{10,ss}(t)`:
over `[a, a + 2 π / ω]` (`ω ≠ 0`), the `v_{10,ss}` term averages to zero and the mean equals
`ε² b₁`. -/
theorem asymVelFullSteady_period_avg (np : NondimParams) (ε φ₀ ω a : ℝ) (hω : ω ≠ 0) :
    (ω / (2 * π)) * ∫ t in a..(a + 2 * π / ω),
        (ε ^ 2 * symVelSteady np ω t + ε * φ₀ * asymVelSteady np ω t) =
      ε ^ 2 * steadyMeanSpeedCoeff np ω := by
  have hi : ∀ {f : ℝ → ℝ} {u v : ℝ}, Continuous f →
      IntervalIntegrable f MeasureTheory.volume u v := fun hf ↦ hf.intervalIntegrable _ _
  have hsym_cont : Continuous (symVelSteady np ω) := by
    simp only [funext (symVelSteady_def np ω)]; fun_prop
  have hasym_cont : Continuous (asymVelSteady np ω) := by
    simp only [funext (asymVelSteady_def np ω)]; fun_prop
  have hsplit : a + 2 * π / ω = (a + π / ω) + π / ω := by ring
  have hint1 : ∫ t in a..(a + π / ω), symVelSteady np ω t =
      (π / ω) * steadyMeanSpeedCoeff np ω := by
    rw [← symVelSteady_period_avg np ω a hω]; field_simp [hω, Real.pi_ne_zero]
  have hint2 : ∫ t in (a + π / ω)..(a + 2 * π / ω), symVelSteady np ω t =
      (π / ω) * steadyMeanSpeedCoeff np ω := by
    rw [hsplit, ← symVelSteady_period_avg np ω (a + π / ω) hω]; field_simp [hω, Real.pi_ne_zero]
  have hint : ∫ t in a..(a + 2 * π / ω), symVelSteady np ω t =
      (2 * π / ω) * steadyMeanSpeedCoeff np ω := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi hsym_cont) (hi hsym_cont),
      hint1, hint2]; ring
  rw [intervalIntegral.integral_add ((hi hsym_cont).const_mul _) ((hi hasym_cont).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    asymVelSteady_period_avg np ω a hω, mul_zero, add_zero, hint]
  field_simp [hω, Real.pi_ne_zero]

/-- Approximate mean path curvature `ρ ≈ (d₁ / b₁) φ₀` under small asymmetry `φ₀ ≪ ε`
(Eq. (37)). -/
def approxMeanCurvature (np : NondimParams) (φ₀ ω : ℝ) : ℝ :=
  (asymThetaD1 np ω / steadyMeanSpeedCoeff np ω) * φ₀
/-- Definitional equation for `approxMeanCurvature`. -/
theorem approxMeanCurvature_def (np : NondimParams) (φ₀ ω : ℝ) :
    approxMeanCurvature np φ₀ ω = (asymThetaD1 np ω / steadyMeanSpeedCoeff np ω) * φ₀ := by
  unfold approxMeanCurvature; rfl

/-- When `ε ≠ 0`, `ω ≠ 0`, and `b₁ ≠ 0`, the ratio of steady-state period averages `θ'_{ss}` over
`v_{ss}` equals `(ε² φ₀ d₁) / (ε² b₁) = (d₁ / b₁) φ₀ = approxMeanCurvature`. -/
theorem approxMeanCurvature_eq_avg_ratio (np : NondimParams) (ε φ₀ ω a : ℝ)
    (hε : ε ≠ 0) (hω : ω ≠ 0) (hb1 : steadyMeanSpeedCoeff np ω ≠ 0) :
    ((ω / (2 * π)) * ∫ t in a..(a + 2 * π / ω), asymThetaDotSteady np ε φ₀ ω t) /
      ((ω / (2 * π)) * ∫ t in a..(a + 2 * π / ω),
        (ε ^ 2 * symVelSteady np ω t + ε * φ₀ * asymVelSteady np ω t)) =
      approxMeanCurvature np φ₀ ω := by
  rw [asymThetaDotSteady_period_avg np ε φ₀ ω a hω,
    asymVelFullSteady_period_avg np ε φ₀ ω a hω, approxMeanCurvature_def]
  field_simp [hε, hb1]

end
end
end Papers.arxiv_2506_19112
