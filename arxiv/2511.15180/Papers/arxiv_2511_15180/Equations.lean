module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geng Chen, Faris A. El-Katri, Yanbo Hu, and
   Yannan Shen, "Singularity formation for the supersonic inward wave of compressible Euler
   equations with radial symmetry", arXiv:2511.15180 (2025; staged TeX gamma3_Nov12.tex),
   https://arxiv.org/abs/2511.15180. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CompressibleEuler.RadialEquations
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Characteristic Reformulation, Gradient Variables, and Transport Identities

This module formalizes the characteristic formulation, gradient variables, weighted gradient
variables, Riccati coefficients, and characteristic transport identities from the first half of
Section 2 of `arXiv:2511.15180v1` (`gamma3_Nov12.tex`):

1. **Polytropic sound-speed and density conversions**: $h = \sqrt{K\gamma}\,\rho^{(\gamma-1)/2}$
   and $\rho = (h / \sqrt{K\gamma})^{2/(\gamma-1)}$, together with round-trip inverse and
   differentiation identities.
2. **Characteristic speeds, Riemann variables, and directional derivatives**: $c_1 = u - h$,
   $c_2 = u + h$, $w = u + \frac{2}{\gamma - 1} h$, $z = u - \frac{2}{\gamma - 1} h$, and
   directional differential operators $\partial_1 = \partial_t + c_1 \partial_r$ and
   $\partial_2 = \partial_t + c_2 \partial_r$.
3. **Gradient variables, weighted gradient variables, and Riccati coefficients**: $(\alpha, \beta)$,
   $(\tilde{\alpha}, \tilde{\beta}) = h^{(\gamma - 3)/(2(\gamma - 1))} (\alpha, \beta)$, dual weight
   exponent $(\gamma + 1)/(2(\gamma - 1))$, and coefficients $A_1, A_2, B_1, B_2$.
4. **Smooth radial sound-speed/velocity system and Euler bridge**: `IsSmoothRadialEulerSolutionOn`
   on $S \subseteq \mathbb{R}^2$ and its bridge to `CompressibleEuler.IsRadialEulerSolution`.
5. **Characteristic governing equations, gradient inversion, and transport identities**:
   $\partial_2 w = -\frac{m}{r} u h$, $\partial_1 z = \frac{m}{r} u h$, expressions for $h_r$ and
   $u_r$ in terms of $(\alpha, \beta)$, and $1$- and $2$-characteristic transport formulas for
   $h$, $u$, and $c_2$.

## Main declarations

- `Papers.arxiv_2511_15180.soundSpeedOfDensity`, `Papers.arxiv_2511_15180.densityOfSoundSpeed`,
  `Papers.arxiv_2511_15180.soundSpeedOfDensity_densityOfSoundSpeed`,
  `Papers.arxiv_2511_15180.densityOfSoundSpeed_soundSpeedOfDensity`,
  `Papers.arxiv_2511_15180.hasDerivAt_densityOfSoundSpeed_comp`
- `Papers.arxiv_2511_15180.charSpeed1`, `Papers.arxiv_2511_15180.charSpeed2`,
  `Papers.arxiv_2511_15180.riemannW`, `Papers.arxiv_2511_15180.riemannZ`,
  `Papers.arxiv_2511_15180.charDeriv1`, `Papers.arxiv_2511_15180.charDeriv2`
- `Papers.arxiv_2511_15180.gradAlpha`, `Papers.arxiv_2511_15180.gradBeta`,
  `Papers.arxiv_2511_15180.weightExponent`, `Papers.arxiv_2511_15180.dualWeightExponent`,
  `Papers.arxiv_2511_15180.weightedAlpha`, `Papers.arxiv_2511_15180.weightedBeta`,
  `Papers.arxiv_2511_15180.riccatiCoeffA1`, `Papers.arxiv_2511_15180.riccatiCoeffA2`,
  `Papers.arxiv_2511_15180.riccatiCoeffB1`, `Papers.arxiv_2511_15180.riccatiCoeffB2`
- `Papers.arxiv_2511_15180.IsSmoothRadialEulerSolutionOn`,
  `Papers.arxiv_2511_15180.isRadialEulerSolution_of_isSmoothRadialEulerSolutionOn`
- `Papers.arxiv_2511_15180.charDeriv2_riemannW_eq`,
  `Papers.arxiv_2511_15180.charDeriv1_riemannZ_eq`,
  `Papers.arxiv_2511_15180.hr_eq_of_gradAlpha_gradBeta`,
  `Papers.arxiv_2511_15180.ur_eq_of_gradAlpha_gradBeta`,
  `Papers.arxiv_2511_15180.charDeriv1_h_eq`, `Papers.arxiv_2511_15180.charDeriv1_u_eq`,
  `Papers.arxiv_2511_15180.charDeriv1_charSpeed2_eq`, `Papers.arxiv_2511_15180.charDeriv2_h_eq`

## Source correspondence

- `arXiv:2511.15180` (`gamma3_Nov12.tex`), Section 2:
  - Sound speed definition (eq. (173)): `soundSpeedOfDensity`, `densityOfSoundSpeed`,
    `soundSpeedOfDensity_densityOfSoundSpeed`, `densityOfSoundSpeed_soundSpeedOfDensity`.
  - `\eqref{2.1}`: `IsSmoothRadialEulerSolutionOn`,
    `isRadialEulerSolution_of_isSmoothRadialEulerSolutionOn`.
  - `\eqref{2.2}`: `charSpeed1`, `charSpeed2`.
  - `\eqref{a1}`: `riemannW`, `riemannZ`.
  - `\eqref{2.3}`: `charDeriv1`, `charDeriv2`.
  - `\eqref{2.4}`: `charDeriv2_riemannW_eq`, `charDeriv1_riemannZ_eq`.
  - `\eqref{2.5}`: `gradAlpha`, `gradBeta`.
  - `\eqref{B1Def}`, `\eqref{alphacd3}`, `\eqref{a2}`: `riccatiCoeffB1`, `riccatiCoeffB2`,
    `riccatiCoeffA1`, `riccatiCoeffA2`, `riccatiCoeffA1_sub_riccatiCoeffB1`,
    `riccatiCoeffA2_sub_riccatiCoeffB2`.
  - `\eqref{a3}`: `weightExponent`, `dualWeightExponent`, `weightedAlpha`, `weightedBeta`.
  - `\eqref{2.7}`: `hr_eq_of_gradAlpha_gradBeta`, `ur_eq_of_gradAlpha_gradBeta`.
  - `\eqref{2.8}`: `charDeriv1_h_eq`, `charDeriv1_h_eq_weighted`.
  - `\eqref{2.9}`: `charDeriv1_u_eq`, `charDeriv1_u_eq_weighted`.
  - `\eqref{2.10}`: `charDeriv1_charSpeed2_eq`, `charDeriv1_charSpeed2_eq_weighted`.
  - `2`-characteristic transport of $h$: `charDeriv2_h_eq`, `charDeriv2_h_eq_weighted`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2511_15180

@[expose] public section

noncomputable section

/-! ### 1. Sound Speed and Density Conversions -/

section SoundSpeedConversions

/-- Local sound speed $h = \sqrt{K\gamma}\,\rho^{(\gamma - 1)/2}$ for a polytropic ideal gas
with pressure law $p = K\rho^\gamma$. -/
def soundSpeedOfDensity (K γ ρ : ℝ) : ℝ :=
  Real.sqrt (K * γ) * ρ ^ ((γ - 1) / 2)

/-- Unfolding lemma for `soundSpeedOfDensity`. -/
theorem soundSpeedOfDensity_def (K γ ρ : ℝ) :
    soundSpeedOfDensity K γ ρ = Real.sqrt (K * γ) * ρ ^ ((γ - 1) / 2) := rfl

/-- Mass density $\rho = (h / \sqrt{K\gamma})^{2/(\gamma - 1)}$ inverted from local sound speed
$h$ for a polytropic ideal gas with pressure law $p = K\rho^\gamma$. -/
def densityOfSoundSpeed (K γ h : ℝ) : ℝ :=
  (h / Real.sqrt (K * γ)) ^ (2 / (γ - 1))

/-- Unfolding lemma for `densityOfSoundSpeed`. -/
theorem densityOfSoundSpeed_def (K γ h : ℝ) :
    densityOfSoundSpeed K γ h = (h / Real.sqrt (K * γ)) ^ (2 / (γ - 1)) := rfl

/-- For $K > 0$, $\gamma > 0$, and $\rho > 0$, `soundSpeedOfDensity K γ ρ` is strictly positive. -/
theorem soundSpeedOfDensity_pos {K γ ρ : ℝ} (hK : 0 < K) (hγ : 0 < γ) (hρ : 0 < ρ) :
    0 < soundSpeedOfDensity K γ ρ := by
  rw [soundSpeedOfDensity_def]
  exact mul_pos (Real.sqrt_pos.2 (mul_pos hK hγ)) (Real.rpow_pos_of_pos hρ _)

/-- For $K > 0$, $\gamma > 0$, and $h > 0$, `densityOfSoundSpeed K γ h` is strictly positive. -/
theorem densityOfSoundSpeed_pos {K γ h : ℝ} (hK : 0 < K) (hγ : 0 < γ) (hh : 0 < h) :
    0 < densityOfSoundSpeed K γ h := by
  rw [densityOfSoundSpeed_def]
  exact Real.rpow_pos_of_pos (div_pos hh (Real.sqrt_pos.2 (mul_pos hK hγ))) _

/-- Round-trip inversion `soundSpeedOfDensity K γ (densityOfSoundSpeed K γ h) = h` for $K > 0$,
$\gamma > 1$, and $h > 0$. -/
@[simp, grind =]
theorem soundSpeedOfDensity_densityOfSoundSpeed {K γ h : ℝ}
    (hK : 0 < K) (hγ : 1 < γ) (hh : 0 < h) :
    soundSpeedOfDensity K γ (densityOfSoundSpeed K γ h) = h := by
  have hγ0 : 0 < γ := by linarith
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.2 hγ.ne'
  have hsqrt : 0 < Real.sqrt (K * γ) := Real.sqrt_pos.2 (mul_pos hK hγ0)
  rw [soundSpeedOfDensity_def, densityOfSoundSpeed_def,
    ← Real.rpow_mul (div_nonneg hh.le hsqrt.le)]
  have hexp : (2 / (γ - 1)) * ((γ - 1) / 2) = 1 := by field_simp [hγ1]
  rw [hexp, Real.rpow_one, mul_div_cancel₀ _ hsqrt.ne']

/-- Round-trip inversion `densityOfSoundSpeed K γ (soundSpeedOfDensity K γ ρ) = ρ` for $K > 0$,
$\gamma > 1$, and $\rho > 0$. -/
@[simp, grind =]
theorem densityOfSoundSpeed_soundSpeedOfDensity {K γ ρ : ℝ}
    (hK : 0 < K) (hγ : 1 < γ) (hρ : 0 < ρ) :
    densityOfSoundSpeed K γ (soundSpeedOfDensity K γ ρ) = ρ := by
  have hγ0 : 0 < γ := by linarith
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.2 hγ.ne'
  have hsqrt : 0 < Real.sqrt (K * γ) := Real.sqrt_pos.2 (mul_pos hK hγ0)
  rw [densityOfSoundSpeed_def, soundSpeedOfDensity_def, mul_div_cancel_left₀ _ hsqrt.ne',
    ← Real.rpow_mul hρ.le]
  have hexp : ((γ - 1) / 2) * (2 / (γ - 1)) = 1 := by field_simp [hγ1]
  rw [hexp, Real.rpow_one]

/-- Chain-rule derivative of `x ↦ densityOfSoundSpeed K γ (f x)` at `x₀` when $K > 0$,
$\gamma > 1$, $f(x_0) > 0$, and `HasDerivAt f f' x₀`. -/
theorem hasDerivAt_densityOfSoundSpeed_comp {K γ f' x₀ : ℝ} {f : ℝ → ℝ}
    (hK : 0 < K) (hγ : 1 < γ) (hf₀ : 0 < f x₀) (hf : HasDerivAt f f' x₀) :
    HasDerivAt (fun x ↦ densityOfSoundSpeed K γ (f x))
      ((2 / (γ - 1)) * (densityOfSoundSpeed K γ (f x₀) / f x₀) * f') x₀ := by
  have hγ0 : 0 < γ := by linarith
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.2 hγ.ne'
  have hsqrt : 0 < Real.sqrt (K * γ) := Real.sqrt_pos.2 (mul_pos hK hγ0)
  have hquot_pos : 0 < f x₀ / Real.sqrt (K * γ) := div_pos hf₀ hsqrt
  have hquot : HasDerivAt (fun x ↦ f x / Real.sqrt (K * γ)) (f' / Real.sqrt (K * γ)) x₀ :=
    hf.div_const (Real.sqrt (K * γ))
  have hrpow :=
    (Real.hasDerivAt_rpow_const (p := 2 / (γ - 1)) (Or.inl hquot_pos.ne')).comp x₀ hquot
  have hfun : ((fun x ↦ x ^ (2 / (γ - 1))) ∘ fun x ↦ f x / Real.sqrt (K * γ)) =
      fun x ↦ densityOfSoundSpeed K γ (f x) := rfl
  rw [hfun] at hrpow
  convert hrpow using 1
  rw [densityOfSoundSpeed_def, Real.rpow_sub_one hquot_pos.ne']
  field_simp [hγ1, hf₀.ne', hsqrt.ne']

end SoundSpeedConversions

/-! ### 2. Characteristic Speeds, Riemann Variables, and Directional Derivatives -/

section CharacteristicsAndRiemann

/-- First characteristic speed $c_1 = u - h$. -/
def charSpeed1 (u h : ℝ) : ℝ := u - h

/-- Unfolding lemma for `charSpeed1`. -/
theorem charSpeed1_def (u h : ℝ) : charSpeed1 u h = u - h := rfl

@[simp, grind =]
theorem charSpeed1_zero_right (u : ℝ) : charSpeed1 u 0 = u := by simp [charSpeed1_def]

/-- Second characteristic speed $c_2 = u + h$. -/
def charSpeed2 (u h : ℝ) : ℝ := u + h

/-- Unfolding lemma for `charSpeed2`. -/
theorem charSpeed2_def (u h : ℝ) : charSpeed2 u h = u + h := rfl

@[simp, grind =]
theorem charSpeed2_zero_right (u : ℝ) : charSpeed2 u 0 = u := by simp [charSpeed2_def]

/-- Forward Riemann variable $w = u + \frac{2}{\gamma - 1} h$. -/
def riemannW (γ u h : ℝ) : ℝ := u + (2 / (γ - 1)) * h

/-- Unfolding lemma for `riemannW`. -/
theorem riemannW_def (γ u h : ℝ) : riemannW γ u h = u + (2 / (γ - 1)) * h := rfl

@[simp, grind =]
theorem riemannW_zero_right (γ u : ℝ) : riemannW γ u 0 = u := by simp [riemannW_def]

/-- Backward Riemann variable $z = u - \frac{2}{\gamma - 1} h$. -/
def riemannZ (γ u h : ℝ) : ℝ := u - (2 / (γ - 1)) * h

/-- Unfolding lemma for `riemannZ`. -/
theorem riemannZ_def (γ u h : ℝ) : riemannZ γ u h = u - (2 / (γ - 1)) * h := rfl

@[simp, grind =]
theorem riemannZ_zero_right (γ u : ℝ) : riemannZ γ u 0 = u := by simp [riemannZ_def]

/-- Directional derivative $\partial_1 f = f_t + c_1 f_r$ along the `1`-characteristic. -/
def charDeriv1 (u h ft fr : ℝ) : ℝ := ft + charSpeed1 u h * fr

/-- Unfolding lemma for `charDeriv1`. -/
theorem charDeriv1_def (u h ft fr : ℝ) : charDeriv1 u h ft fr = ft + charSpeed1 u h * fr := rfl

@[simp, grind =]
theorem charDeriv1_zero (u h : ℝ) : charDeriv1 u h 0 0 = 0 := by simp [charDeriv1_def]

/-- Directional derivative $\partial_2 f = f_t + c_2 f_r$ along the `2`-characteristic. -/
def charDeriv2 (u h ft fr : ℝ) : ℝ := ft + charSpeed2 u h * fr

/-- Unfolding lemma for `charDeriv2`. -/
theorem charDeriv2_def (u h ft fr : ℝ) : charDeriv2 u h ft fr = ft + charSpeed2 u h * fr := rfl

@[simp, grind =]
theorem charDeriv2_zero (u h : ℝ) : charDeriv2 u h 0 0 = 0 := by simp [charDeriv2_def]

/-- Difference of characteristic speeds: $c_2 - c_1 = 2h$. -/
@[simp, grind =]
theorem charSpeed2_sub_charSpeed1 (u h : ℝ) : charSpeed2 u h - charSpeed1 u h = 2 * h := by
  rw [charSpeed2_def, charSpeed1_def]
  ring

/-- Sum of characteristic speeds: $c_2 + c_1 = 2u$. -/
@[simp, grind =]
theorem charSpeed2_add_charSpeed1 (u h : ℝ) : charSpeed2 u h + charSpeed1 u h = 2 * u := by
  rw [charSpeed2_def, charSpeed1_def]
  ring

/-- Product of characteristic speeds: $c_1 c_2 = u^2 - h^2$. -/
@[simp, grind =]
theorem charSpeed1_mul_charSpeed2 (u h : ℝ) : charSpeed1 u h * charSpeed2 u h = u ^ 2 - h ^ 2 := by
  rw [charSpeed1_def, charSpeed2_def]
  ring

/-- Additivity of the `1`-characteristic directional derivative. -/
@[simp, grind =]
theorem charDeriv1_add (u h ft₁ fr₁ ft₂ fr₂ : ℝ) :
    charDeriv1 u h (ft₁ + ft₂) (fr₁ + fr₂) =
      charDeriv1 u h ft₁ fr₁ + charDeriv1 u h ft₂ fr₂ := by
  simp only [charDeriv1_def]
  ring

/-- Subtraction linearity of the `1`-characteristic directional derivative. -/
@[simp, grind =]
theorem charDeriv1_sub (u h ft₁ fr₁ ft₂ fr₂ : ℝ) :
    charDeriv1 u h (ft₁ - ft₂) (fr₁ - fr₂) =
      charDeriv1 u h ft₁ fr₁ - charDeriv1 u h ft₂ fr₂ := by
  simp only [charDeriv1_def]
  ring

/-- Scalar multiplication linearity of the `1`-characteristic directional derivative. -/
@[simp, grind =]
theorem charDeriv1_smul (u h a ft fr : ℝ) :
    charDeriv1 u h (a * ft) (a * fr) = a * charDeriv1 u h ft fr := by
  simp only [charDeriv1_def]
  ring

/-- Additivity of the `2`-characteristic directional derivative. -/
@[simp, grind =]
theorem charDeriv2_add (u h ft₁ fr₁ ft₂ fr₂ : ℝ) :
    charDeriv2 u h (ft₁ + ft₂) (fr₁ + fr₂) =
      charDeriv2 u h ft₁ fr₁ + charDeriv2 u h ft₂ fr₂ := by
  simp only [charDeriv2_def]
  ring

/-- Subtraction linearity of the `2`-characteristic directional derivative. -/
@[simp, grind =]
theorem charDeriv2_sub (u h ft₁ fr₁ ft₂ fr₂ : ℝ) :
    charDeriv2 u h (ft₁ - ft₂) (fr₁ - fr₂) =
      charDeriv2 u h ft₁ fr₁ - charDeriv2 u h ft₂ fr₂ := by
  simp only [charDeriv2_def]
  ring

/-- Scalar multiplication linearity of the `2`-characteristic directional derivative. -/
@[simp, grind =]
theorem charDeriv2_smul (u h a ft fr : ℝ) :
    charDeriv2 u h (a * ft) (a * fr) = a * charDeriv2 u h ft fr := by
  simp only [charDeriv2_def]
  ring

/-- Difference of the `2`- and `1`-characteristic directional derivatives:
$\partial_2 f - \partial_1 f = 2 h f_r$. -/
@[simp, grind =]
theorem charDeriv2_sub_charDeriv1 (u h ft fr : ℝ) :
    charDeriv2 u h ft fr - charDeriv1 u h ft fr = 2 * h * fr := by
  simp only [charDeriv2_def, charDeriv1_def, charSpeed2_def, charSpeed1_def]
  ring

/-- Decomposition of $c_2 = u + h$ in terms of the Riemann variable $z$ for $\gamma \ne 1$:
$c_2 = z + \frac{\gamma + 1}{\gamma - 1} h$. -/
theorem charSpeed2_eq_riemannZ_add {γ : ℝ} (hγ : γ ≠ 1) (u h : ℝ) :
    charSpeed2 u h = riemannZ γ u h + ((γ + 1) / (γ - 1)) * h := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.2 hγ
  rw [charSpeed2_def, riemannZ_def]
  field_simp [hγ1]
  ring

end CharacteristicsAndRiemann

/-! ### 3. Gradient Variables, Weighted Gradient Variables, and Riccati Coefficients -/

section GradientVariablesAndRiccati

/-- First gradient variable $\alpha = u_r + \frac{2}{\gamma - 1} h_r + \frac{m h u}{r c_2}$. -/
def gradAlpha (m : ℕ) (γ r h u hr ur : ℝ) : ℝ :=
  ur + (2 / (γ - 1)) * hr + (m : ℝ) * h * u / (r * charSpeed2 u h)

/-- Unfolding lemma for `gradAlpha`. -/
theorem gradAlpha_def (m : ℕ) (γ r h u hr ur : ℝ) :
    gradAlpha m γ r h u hr ur =
      ur + (2 / (γ - 1)) * hr + (m : ℝ) * h * u / (r * charSpeed2 u h) := rfl

@[simp, grind =]
theorem gradAlpha_zero_m (γ r h u hr ur : ℝ) :
    gradAlpha 0 γ r h u hr ur = ur + (2 / (γ - 1)) * hr := by
  simp [gradAlpha_def]

/-- Second gradient variable $\beta = u_r - \frac{2}{\gamma - 1} h_r - \frac{m h u}{r c_1}$. -/
def gradBeta (m : ℕ) (γ r h u hr ur : ℝ) : ℝ :=
  ur - (2 / (γ - 1)) * hr - (m : ℝ) * h * u / (r * charSpeed1 u h)

/-- Unfolding lemma for `gradBeta`. -/
theorem gradBeta_def (m : ℕ) (γ r h u hr ur : ℝ) :
    gradBeta m γ r h u hr ur =
      ur - (2 / (γ - 1)) * hr - (m : ℝ) * h * u / (r * charSpeed1 u h) := rfl

@[simp, grind =]
theorem gradBeta_zero_m (γ r h u hr ur : ℝ) :
    gradBeta 0 γ r h u hr ur = ur - (2 / (γ - 1)) * hr := by
  simp [gradBeta_def]

/-- Sound-speed weight exponent $\frac{\gamma - 3}{2(\gamma - 1)}$ defining
$\tilde{\alpha}, \tilde{\beta}$. -/
def weightExponent (γ : ℝ) : ℝ :=
  (γ - 3) / (2 * (γ - 1))

/-- Unfolding lemma for `weightExponent`. -/
theorem weightExponent_def (γ : ℝ) : weightExponent γ = (γ - 3) / (2 * (γ - 1)) := rfl

@[simp, grind =]
theorem weightExponent_three : weightExponent 3 = 0 := by
  simp [weightExponent_def]

/-- Dual sound-speed exponent
$\frac{\gamma + 1}{2(\gamma - 1)} = 1 - \frac{\gamma - 3}{2(\gamma - 1)}$. -/
def dualWeightExponent (γ : ℝ) : ℝ :=
  (γ + 1) / (2 * (γ - 1))

/-- Unfolding lemma for `dualWeightExponent`. -/
theorem dualWeightExponent_def (γ : ℝ) : dualWeightExponent γ = (γ + 1) / (2 * (γ - 1)) := rfl

@[simp, grind =]
theorem dualWeightExponent_three : dualWeightExponent 3 = 1 := by
  norm_num [dualWeightExponent_def]

/-- For $\gamma \ne 1$, the weight exponent and dual weight exponent sum to $1$. -/
theorem weightExponent_add_dualWeightExponent {γ : ℝ} (hγ : γ ≠ 1) :
    weightExponent γ + dualWeightExponent γ = 1 := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.2 hγ
  rw [weightExponent_def, dualWeightExponent_def]
  field_simp [hγ1]
  ring

/-- Weighted first gradient variable $\tilde{\alpha} = h^{(\gamma - 3)/(2(\gamma - 1))} \alpha$. -/
def weightedAlpha (γ h α : ℝ) : ℝ :=
  h ^ weightExponent γ * α

/-- Unfolding lemma for `weightedAlpha`. -/
theorem weightedAlpha_def (γ h α : ℝ) : weightedAlpha γ h α = h ^ weightExponent γ * α := rfl

@[simp, grind =]
theorem weightedAlpha_zero_right (γ h : ℝ) : weightedAlpha γ h 0 = 0 := by
  simp [weightedAlpha_def]

@[simp, grind =]
theorem weightedAlpha_three (h α : ℝ) : weightedAlpha 3 h α = α := by
  simp [weightedAlpha_def]

/-- Weighted second gradient variable $\tilde{\beta} = h^{(\gamma - 3)/(2(\gamma - 1))} \beta$. -/
def weightedBeta (γ h β : ℝ) : ℝ :=
  h ^ weightExponent γ * β

/-- Unfolding lemma for `weightedBeta`. -/
theorem weightedBeta_def (γ h β : ℝ) : weightedBeta γ h β = h ^ weightExponent γ * β := rfl

@[simp, grind =]
theorem weightedBeta_zero_right (γ h : ℝ) : weightedBeta γ h 0 = 0 := by
  simp [weightedBeta_def]

@[simp, grind =]
theorem weightedBeta_three (h β : ℝ) : weightedBeta 3 h β = β := by
  simp [weightedBeta_def]

/-- Riccati coupling coefficient
$A_1 = \frac{m c_2}{2 r c_1^2}\left(\frac{\gamma - 1}{2} u^2 - h^2\right)$. -/
def riccatiCoeffA1 (m : ℕ) (γ r h u : ℝ) : ℝ :=
  ((m : ℝ) * charSpeed2 u h / (2 * r * charSpeed1 u h ^ 2)) * (((γ - 1) / 2) * u ^ 2 - h ^ 2)

/-- Unfolding lemma for `riccatiCoeffA1`. -/
theorem riccatiCoeffA1_def (m : ℕ) (γ r h u : ℝ) :
    riccatiCoeffA1 m γ r h u =
      ((m : ℝ) * charSpeed2 u h / (2 * r * charSpeed1 u h ^ 2)) *
        (((γ - 1) / 2) * u ^ 2 - h ^ 2) := rfl

@[simp, grind =]
theorem riccatiCoeffA1_zero_m (γ r h u : ℝ) : riccatiCoeffA1 0 γ r h u = 0 := by
  simp [riccatiCoeffA1_def]

/-- Riccati coupling coefficient
$A_2 = \frac{m c_1}{2 r c_2^2}\left(\frac{\gamma - 1}{2} u^2 - h^2\right)$. -/
def riccatiCoeffA2 (m : ℕ) (γ r h u : ℝ) : ℝ :=
  ((m : ℝ) * charSpeed1 u h / (2 * r * charSpeed2 u h ^ 2)) * (((γ - 1) / 2) * u ^ 2 - h ^ 2)

/-- Unfolding lemma for `riccatiCoeffA2`. -/
theorem riccatiCoeffA2_def (m : ℕ) (γ r h u : ℝ) :
    riccatiCoeffA2 m γ r h u =
      ((m : ℝ) * charSpeed1 u h / (2 * r * charSpeed2 u h ^ 2)) *
        (((γ - 1) / 2) * u ^ 2 - h ^ 2) := rfl

@[simp, grind =]
theorem riccatiCoeffA2_zero_m (γ r h u : ℝ) : riccatiCoeffA2 0 γ r h u = 0 := by
  simp [riccatiCoeffA2_def]

/-- Riccati linear coefficient
$B_1 = \frac{m}{r c_1^2}\bigl(\frac{\gamma - 1}{4} u^3 - \frac{1}{2} h^3 -
\frac{\gamma - 1}{4} u^2 h + \frac{1}{2} u h^2 +
\frac{h u c_1}{c_2}(h + \frac{\gamma - 1}{2} u)\bigr)$. -/
def riccatiCoeffB1 (m : ℕ) (γ r h u : ℝ) : ℝ :=
  ((m : ℝ) / (r * charSpeed1 u h ^ 2)) *
    (((γ - 1) / 4) * u ^ 3 - (1 / 2) * h ^ 3 - ((γ - 1) / 4) * u ^ 2 * h + (1 / 2) * u * h ^ 2 +
      h * u * charSpeed1 u h / charSpeed2 u h * (h + ((γ - 1) / 2) * u))

/-- Unfolding lemma for `riccatiCoeffB1`. -/
theorem riccatiCoeffB1_def (m : ℕ) (γ r h u : ℝ) :
    riccatiCoeffB1 m γ r h u =
      ((m : ℝ) / (r * charSpeed1 u h ^ 2)) *
        (((γ - 1) / 4) * u ^ 3 - (1 / 2) * h ^ 3 - ((γ - 1) / 4) * u ^ 2 * h +
          (1 / 2) * u * h ^ 2 +
          h * u * charSpeed1 u h / charSpeed2 u h * (h + ((γ - 1) / 2) * u)) :=
  rfl

@[simp, grind =]
theorem riccatiCoeffB1_zero_m (γ r h u : ℝ) : riccatiCoeffB1 0 γ r h u = 0 := by
  simp [riccatiCoeffB1_def]

/-- Riccati linear coefficient
$B_2 = \frac{m}{r c_2^2}\bigl(\frac{\gamma - 1}{4} u^3 + \frac{1}{2} h^3 +
\frac{\gamma - 1}{4} u^2 h + \frac{1}{2} u h^2 +
\frac{h u c_2}{c_1}(h - \frac{\gamma - 1}{2} u)\bigr)$. -/
def riccatiCoeffB2 (m : ℕ) (γ r h u : ℝ) : ℝ :=
  ((m : ℝ) / (r * charSpeed2 u h ^ 2)) *
    (((γ - 1) / 4) * u ^ 3 + (1 / 2) * h ^ 3 + ((γ - 1) / 4) * u ^ 2 * h + (1 / 2) * u * h ^ 2 +
      h * u * charSpeed2 u h / charSpeed1 u h * (h - ((γ - 1) / 2) * u))

/-- Unfolding lemma for `riccatiCoeffB2`. -/
theorem riccatiCoeffB2_def (m : ℕ) (γ r h u : ℝ) :
    riccatiCoeffB2 m γ r h u =
      ((m : ℝ) / (r * charSpeed2 u h ^ 2)) *
        (((γ - 1) / 4) * u ^ 3 + (1 / 2) * h ^ 3 + ((γ - 1) / 4) * u ^ 2 * h +
          (1 / 2) * u * h ^ 2 +
          h * u * charSpeed2 u h / charSpeed1 u h * (h - ((γ - 1) / 2) * u)) :=
  rfl

@[simp, grind =]
theorem riccatiCoeffB2_zero_m (γ r h u : ℝ) : riccatiCoeffB2 0 γ r h u = 0 := by
  simp [riccatiCoeffB2_def]

/-- Algebraic simplification $A_1 - B_1 = \frac{(\gamma - 3) m u^2 h^2}{r c_1^2 c_2}$ for
$r \ne 0$, $c_1 \ne 0$, and $c_2 \ne 0$. -/
theorem riccatiCoeffA1_sub_riccatiCoeffB1 {m : ℕ} {γ r h u : ℝ}
    (hr : r ≠ 0) (hc1 : charSpeed1 u h ≠ 0) (hc2 : charSpeed2 u h ≠ 0) :
    riccatiCoeffA1 m γ r h u - riccatiCoeffB1 m γ r h u =
      ((γ - 3) * (m : ℝ) * u ^ 2 * h ^ 2) / (r * charSpeed1 u h ^ 2 * charSpeed2 u h) := by
  rw [riccatiCoeffA1_def, riccatiCoeffB1_def]
  rw [charSpeed1_def] at hc1 ⊢
  rw [charSpeed2_def] at hc2 ⊢
  field_simp [hr, hc1, hc2]
  ring

/-- Algebraic simplification $A_2 - B_2 = \frac{(\gamma - 3) m u^2 h^2}{r c_2^2 c_1}$ for
$r \ne 0$, $c_1 \ne 0$, and $c_2 \ne 0$. -/
theorem riccatiCoeffA2_sub_riccatiCoeffB2 {m : ℕ} {γ r h u : ℝ}
    (hr : r ≠ 0) (hc1 : charSpeed1 u h ≠ 0) (hc2 : charSpeed2 u h ≠ 0) :
    riccatiCoeffA2 m γ r h u - riccatiCoeffB2 m γ r h u =
      ((γ - 3) * (m : ℝ) * u ^ 2 * h ^ 2) / (r * charSpeed2 u h ^ 2 * charSpeed1 u h) := by
  rw [riccatiCoeffA2_def, riccatiCoeffB2_def]
  rw [charSpeed1_def] at hc1 ⊢
  rw [charSpeed2_def] at hc2 ⊢
  field_simp [hr, hc1, hc2]
  ring

end GradientVariablesAndRiccati

/-! ### 4. Smooth Radial Euler Solution Predicate and Bridge -/

section SmoothRadialSolution

/-- Smooth radial compressible Euler solution predicate on $S \subseteq \mathbb{R}^2$
in sound-speed and velocity variables $(h, u)$ with partial derivatives $(h_t, h_r, u_t, u_r)$:
at every $(r, t) \in S$, $r > 0$, $h(r, t) > 0$, $h$ and $u$ admit the specified partial
derivatives, and $h_t + u h_r + \frac{\gamma - 1}{2} h (u_r + \frac{m}{r} u) = 0$,
$u_t + u u_r + \frac{2}{\gamma - 1} h h_r = 0$. -/
def IsSmoothRadialEulerSolutionOn (m : ℕ) (γ : ℝ) (S : Set (ℝ × ℝ))
    (h u ht hr ut ur : ℝ → ℝ → ℝ) : Prop :=
  ∀ p ∈ S,
    0 < p.1 ∧ 0 < h p.1 p.2 ∧
      HasDerivAt (fun s ↦ h p.1 s) (ht p.1 p.2) p.2 ∧
      HasDerivAt (fun x ↦ h x p.2) (hr p.1 p.2) p.1 ∧
      HasDerivAt (fun s ↦ u p.1 s) (ut p.1 p.2) p.2 ∧
      HasDerivAt (fun x ↦ u x p.2) (ur p.1 p.2) p.1 ∧
      CompressibleEuler.radialSoundSpeedResidual (m : ℝ) γ p.1 (u p.1 p.2) (h p.1 p.2)
        (ht p.1 p.2) (hr p.1 p.2) (ur p.1 p.2) = 0 ∧
      ut p.1 p.2 + u p.1 p.2 * ur p.1 p.2 + (2 / (γ - 1)) * h p.1 p.2 * hr p.1 p.2 = 0

/-- Unfolding equivalence for `IsSmoothRadialEulerSolutionOn`. -/
@[simp, grind =]
theorem isSmoothRadialEulerSolutionOn_iff {m : ℕ} {γ : ℝ} {S : Set (ℝ × ℝ)}
    {h u ht hr ut ur : ℝ → ℝ → ℝ} :
    IsSmoothRadialEulerSolutionOn m γ S h u ht hr ut ur ↔
      ∀ p ∈ S,
        0 < p.1 ∧ 0 < h p.1 p.2 ∧
          HasDerivAt (fun s ↦ h p.1 s) (ht p.1 p.2) p.2 ∧
          HasDerivAt (fun x ↦ h x p.2) (hr p.1 p.2) p.1 ∧
          HasDerivAt (fun s ↦ u p.1 s) (ut p.1 p.2) p.2 ∧
          HasDerivAt (fun x ↦ u x p.2) (ur p.1 p.2) p.1 ∧
          CompressibleEuler.radialSoundSpeedResidual (m : ℝ) γ p.1 (u p.1 p.2) (h p.1 p.2)
            (ht p.1 p.2) (hr p.1 p.2) (ur p.1 p.2) = 0 ∧
          ut p.1 p.2 + u p.1 p.2 * ur p.1 p.2 + (2 / (γ - 1)) * h p.1 p.2 * hr p.1 p.2 = 0 :=
  Iff.rfl

/-- Pointwise bridge from `IsSmoothRadialEulerSolutionOn` to
`CompressibleEuler.IsRadialEulerSolution`: given $K > 0$, $\gamma > 1$, and $(r, t) \in S$,
reconstructing $\rho = \text{densityOfSoundSpeed } K\ \gamma\ h(r, t)$ with
$\rho_t = \frac{2}{\gamma - 1}\frac{\rho}{h} h_t$ and
$\rho_r = \frac{2}{\gamma - 1}\frac{\rho}{h} h_r$ yields a solution to the full non-conservative
radial compressible Euler system at $(r, t)$. -/
theorem isRadialEulerSolution_of_isSmoothRadialEulerSolutionOn
    {m : ℕ} {γ K r t : ℝ} {S : Set (ℝ × ℝ)} {h u ht hr ut ur : ℝ → ℝ → ℝ}
    (hsol : IsSmoothRadialEulerSolutionOn m γ S h u ht hr ut ur)
    (hK : 0 < K) (hγ : 1 < γ) (hp : (r, t) ∈ S) :
    let ρ := densityOfSoundSpeed K γ (h r t)
    let ρt := (2 / (γ - 1)) * (ρ / h r t) * ht r t
    let ρr := (2 / (γ - 1)) * (ρ / h r t) * hr r t
    CompressibleEuler.IsRadialEulerSolution (m : ℝ) γ r ρ (u r t) (h r t) ρt ρr
      (ut r t) (ur r t) (ht r t) (hr r t) := by
  intro ρ ρt ρr
  obtain ⟨hr_pos, hh_pos, _, _, _, _, hsound, hmom⟩ := hsol (r, t) hp
  have hγ0 : γ ≠ 0 := by linarith
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.2 hγ.ne'
  have hρ_pos : 0 < ρ := densityOfSoundSpeed_pos hK (by linarith) hh_pos
  rw [CompressibleEuler.isRadialEulerSolution_iff]
  refine ⟨?_, ?_, hsound⟩
  · rw [CompressibleEuler.radialMassResidual_def]
    rw [CompressibleEuler.radialSoundSpeedResidual_def] at hsound
    have hid : ρt + u r t * ρr + ρ * (ur r t + (m : ℝ) / r * u r t) =
        (2 / (γ - 1)) * (ρ / h r t) *
          (ht r t + u r t * hr r t + ((γ - 1) / 2) * h r t * (ur r t + (m : ℝ) / r * u r t)) := by
      dsimp [ρt, ρr]
      field_simp [hγ1, hh_pos.ne', hr_pos.ne']
    rw [hid, hsound, mul_zero]
  · rw [CompressibleEuler.radialMomentumResidual_def]
    have hid : ut r t + u r t * ur r t + (ρr * h r t ^ 2 + 2 * ρ * h r t * hr r t) / (γ * ρ) =
        ut r t + u r t * ur r t + (2 / (γ - 1)) * h r t * hr r t := by
      dsimp [ρr]
      field_simp [hγ0, hγ1, hh_pos.ne', hρ_pos.ne']
      ring
    rw [hid, hmom]

end SmoothRadialSolution

/-! ### 5. Characteristic Equations, Gradient Inversion, and Transport Identities -/

section CharacteristicTransport

/-- Governing equation along the `2`-characteristic for the forward Riemann variable
$w = u + \frac{2}{\gamma - 1} h$: $\partial_2 w = -\frac{m}{r} u h$. -/
theorem charDeriv2_riemannW_eq {m : ℕ} {γ r h u ht hr ut ur : ℝ}
    (hγ : γ ≠ 1)
    (hmass : CompressibleEuler.radialSoundSpeedResidual (m : ℝ) γ r u h ht hr ur = 0)
    (hmom : ut + u * ur + (2 / (γ - 1)) * h * hr = 0) :
    charDeriv2 u h (ut + (2 / (γ - 1)) * ht) (ur + (2 / (γ - 1)) * hr) =
      -((m : ℝ) / r) * u * h := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.2 hγ
  rw [CompressibleEuler.radialSoundSpeedResidual_def] at hmass
  rw [charDeriv2_def, charSpeed2_def]
  have hid : (ut + (2 / (γ - 1)) * ht) + (u + h) * (ur + (2 / (γ - 1)) * hr) =
      (ut + u * ur + (2 / (γ - 1)) * h * hr) +
        (2 / (γ - 1)) * (ht + u * hr + ((γ - 1) / 2) * h * (ur + (m : ℝ) / r * u)) -
        ((m : ℝ) / r) * u * h := by
    field_simp [hγ1]
    ring
  rw [hid, hmom, hmass]
  ring

/-- Governing equation along the `1`-characteristic for the backward Riemann variable
$z = u - \frac{2}{\gamma - 1} h$: $\partial_1 z = \frac{m}{r} u h$. -/
theorem charDeriv1_riemannZ_eq {m : ℕ} {γ r h u ht hr ut ur : ℝ}
    (hγ : γ ≠ 1)
    (hmass : CompressibleEuler.radialSoundSpeedResidual (m : ℝ) γ r u h ht hr ur = 0)
    (hmom : ut + u * ur + (2 / (γ - 1)) * h * hr = 0) :
    charDeriv1 u h (ut - (2 / (γ - 1)) * ht) (ur - (2 / (γ - 1)) * hr) =
      ((m : ℝ) / r) * u * h := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.2 hγ
  rw [CompressibleEuler.radialSoundSpeedResidual_def] at hmass
  rw [charDeriv1_def, charSpeed1_def]
  have hid : (ut - (2 / (γ - 1)) * ht) + (u - h) * (ur - (2 / (γ - 1)) * hr) =
      (ut + u * ur + (2 / (γ - 1)) * h * hr) -
        (2 / (γ - 1)) * (ht + u * hr + ((γ - 1) / 2) * h * (ur + (m : ℝ) / r * u)) +
        ((m : ℝ) / r) * u * h := by
    field_simp [hγ1]
    ring
  rw [hid, hmom, hmass]
  ring

/-- Algebraic inversion of $h_r$ in terms of $(\alpha, \beta)$ for $\gamma \ne 1$, $r \ne 0$,
$c_1 \ne 0$, and $c_2 \ne 0$:
$h_r = \frac{\gamma - 1}{4}\left(\alpha - \beta - \frac{2 m u^2 h}{r c_1 c_2}\right)$. -/
theorem hr_eq_of_gradAlpha_gradBeta {m : ℕ} {γ r h u hr ur : ℝ}
    (hγ : γ ≠ 1) (hr0 : r ≠ 0)
    (hc1 : charSpeed1 u h ≠ 0) (hc2 : charSpeed2 u h ≠ 0) :
    hr = ((γ - 1) / 4) * (gradAlpha m γ r h u hr ur - gradBeta m γ r h u hr ur -
      2 * (m : ℝ) * u ^ 2 * h / (r * charSpeed1 u h * charSpeed2 u h)) := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.2 hγ
  rw [gradAlpha_def, gradBeta_def]
  rw [charSpeed1_def] at hc1 ⊢
  rw [charSpeed2_def] at hc2 ⊢
  field_simp [hγ1, hr0, hc1, hc2]
  ring

/-- Algebraic inversion of $u_r$ in terms of $(\alpha, \beta)$ for $\gamma \ne 1$, $r \ne 0$,
$c_1 \ne 0$, and $c_2 \ne 0$:
$u_r = \frac{\alpha + \beta}{2} + \frac{m u h^2}{r c_1 c_2}$. -/
theorem ur_eq_of_gradAlpha_gradBeta {m : ℕ} {γ r h u hr ur : ℝ}
    (hγ : γ ≠ 1) (hr0 : r ≠ 0)
    (hc1 : charSpeed1 u h ≠ 0) (hc2 : charSpeed2 u h ≠ 0) :
    ur = (gradAlpha m γ r h u hr ur + gradBeta m γ r h u hr ur) / 2 +
      (m : ℝ) * u * h ^ 2 / (r * charSpeed1 u h * charSpeed2 u h) := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.2 hγ
  rw [gradAlpha_def, gradBeta_def]
  rw [charSpeed1_def] at hc1 ⊢
  rw [charSpeed2_def] at hc2 ⊢
  field_simp [hγ1, hr0, hc1, hc2]
  ring

private theorem mul_h_factor_weights {γ h c a b : ℝ} (hγ : γ ≠ 1) (hh : 0 < h) :
    c * h * (a + b) =
      c * h ^ dualWeightExponent γ * (h ^ weightExponent γ * a + b * h ^ weightExponent γ) := by
  have hpow : h ^ dualWeightExponent γ * h ^ weightExponent γ = h := by
    rw [← Real.rpow_add hh, add_comm, weightExponent_add_dualWeightExponent hγ, Real.rpow_one]
  calc
    c * h * (a + b) = c * (h ^ dualWeightExponent γ * h ^ weightExponent γ) * (a + b) := by
      rw [hpow]
    _ = c * h ^ dualWeightExponent γ *
          (h ^ weightExponent γ * a + b * h ^ weightExponent γ) := by
      ring

/-- Transport identity for the sound speed $h$ along the `1`-characteristic for $\gamma \ne 1$,
$r \ne 0$, and $c_2 \ne 0$:
$\partial_1 h = -\frac{\gamma - 1}{2} h \left(\alpha + \frac{m u^2}{r c_2}\right)$. -/
theorem charDeriv1_h_eq {m : ℕ} {γ r h u ht hr ur : ℝ}
    (hγ : γ ≠ 1) (hr0 : r ≠ 0) (hc2 : charSpeed2 u h ≠ 0)
    (hmass : CompressibleEuler.radialSoundSpeedResidual (m : ℝ) γ r u h ht hr ur = 0) :
    charDeriv1 u h ht hr =
      -((γ - 1) / 2) * h *
        (gradAlpha m γ r h u hr ur + (m : ℝ) * u ^ 2 / (r * charSpeed2 u h)) := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.2 hγ
  rw [CompressibleEuler.radialSoundSpeedResidual_def] at hmass
  rw [charDeriv1_def, charSpeed1_def, gradAlpha_def]
  rw [charSpeed2_def] at hc2 ⊢
  have hid : ht + (u - h) * hr +
      ((γ - 1) / 2) * h *
        (ur + 2 / (γ - 1) * hr + (m : ℝ) * h * u / (r * (u + h)) +
          (m : ℝ) * u ^ 2 / (r * (u + h))) =
      ht + u * hr + ((γ - 1) / 2) * h * (ur + (m : ℝ) / r * u) := by
    field_simp [hγ1, hr0, hc2]
    ring
  linarith

/-- Weighted `1`-characteristic transport identity for $h$ when $h > 0$:
$\partial_1 h = -\frac{\gamma - 1}{2} h^{\frac{\gamma+1}{2(\gamma-1)}}
\left(\tilde{\alpha} + \frac{m u^2}{r c_2} h^{\frac{\gamma-3}{2(\gamma-1)}}\right)$. -/
theorem charDeriv1_h_eq_weighted {m : ℕ} {γ r h u ht hr ur : ℝ}
    (hγ : γ ≠ 1) (hr0 : r ≠ 0) (hh : 0 < h) (hc2 : charSpeed2 u h ≠ 0)
    (hmass : CompressibleEuler.radialSoundSpeedResidual (m : ℝ) γ r u h ht hr ur = 0) :
    charDeriv1 u h ht hr =
      -((γ - 1) / 2) * h ^ dualWeightExponent γ *
        (weightedAlpha γ h (gradAlpha m γ r h u hr ur) +
          ((m : ℝ) * u ^ 2 / (r * charSpeed2 u h)) * h ^ weightExponent γ) := by
  rw [charDeriv1_h_eq hγ hr0 hc2 hmass, weightedAlpha_def,
    mul_h_factor_weights (c := -((γ - 1) / 2)) hγ hh]

/-- Transport identity for the velocity $u$ along the `1`-characteristic for $\gamma \ne 1$:
$\partial_1 u = -h \left(\alpha - \frac{m u h}{r c_2}\right)$. -/
theorem charDeriv1_u_eq {m : ℕ} {γ r h u hr ut ur : ℝ}
    (hγ : γ ≠ 1)
    (hmom : ut + u * ur + (2 / (γ - 1)) * h * hr = 0) :
    charDeriv1 u h ut ur =
      -h * (gradAlpha m γ r h u hr ur - (m : ℝ) * u * h / (r * charSpeed2 u h)) := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.2 hγ
  rw [charDeriv1_def, charSpeed1_def, gradAlpha_def]
  have hid : ut + (u - h) * ur +
      h * (ur + 2 / (γ - 1) * hr + (m : ℝ) * h * u / (r * charSpeed2 u h) -
        (m : ℝ) * u * h / (r * charSpeed2 u h)) =
      ut + u * ur + (2 / (γ - 1)) * h * hr := by
    field_simp [hγ1]
    ring
  linarith

/-- Weighted `1`-characteristic transport identity for $u$ when $h > 0$:
$\partial_1 u = -h^{\frac{\gamma+1}{2(\gamma-1)}}
\left(\tilde{\alpha} - \frac{m u h}{r c_2} h^{\frac{\gamma-3}{2(\gamma-1)}}\right)$. -/
theorem charDeriv1_u_eq_weighted {m : ℕ} {γ r h u hr ut ur : ℝ}
    (hγ : γ ≠ 1) (hh : 0 < h)
    (hmom : ut + u * ur + (2 / (γ - 1)) * h * hr = 0) :
    charDeriv1 u h ut ur =
      -h ^ dualWeightExponent γ *
        (weightedAlpha γ h (gradAlpha m γ r h u hr ur) -
          ((m : ℝ) * u * h / (r * charSpeed2 u h)) * h ^ weightExponent γ) := by
  rw [charDeriv1_u_eq (r := r) hγ hmom, weightedAlpha_def, sub_eq_add_neg,
    show -h = (-1) * h by ring,
    mul_h_factor_weights (c := -1) (a := gradAlpha m γ r h u hr ur)
      (b := -((m : ℝ) * u * h / (r * charSpeed2 u h))) hγ hh]
  ring

/-- Transport identity for the `2`-characteristic speed $c_2 = u + h$ along the
`1`-characteristic for $\gamma \ne \pm 1$, $r \ne 0$, and $c_2 \ne 0$:
$\partial_1 c_2 = -\frac{\gamma + 1}{2} h
\left(\alpha + \frac{m u [(\gamma - 1) u - 2 h]}{(\gamma + 1) r c_2}\right)$. -/
theorem charDeriv1_charSpeed2_eq {m : ℕ} {γ r h u ht hr ut ur : ℝ}
    (hγ1 : γ ≠ 1) (hγ_neg1 : γ ≠ -1) (hr0 : r ≠ 0) (hc2 : charSpeed2 u h ≠ 0)
    (hmass : CompressibleEuler.radialSoundSpeedResidual (m : ℝ) γ r u h ht hr ur = 0)
    (hmom : ut + u * ur + (2 / (γ - 1)) * h * hr = 0) :
    charDeriv1 u h (ut + ht) (ur + hr) =
      -((γ + 1) / 2) * h *
        (gradAlpha m γ r h u hr ur +
          (m : ℝ) * u * ((γ - 1) * u - 2 * h) / ((γ + 1) * r * charSpeed2 u h)) := by
  have hγ_sub : γ - 1 ≠ 0 := sub_ne_zero.2 hγ1
  have hγ_add : γ + 1 ≠ 0 := fun h ↦ hγ_neg1 (by linarith)
  rw [charDeriv1_add, charDeriv1_u_eq (r := r) hγ1 hmom, charDeriv1_h_eq hγ1 hr0 hc2 hmass]
  field_simp [hγ_sub, hγ_add, hr0, hc2]
  ring

/-- Weighted `1`-characteristic transport identity for $c_2 = u + h$ when $h > 0$:
$\partial_1 c_2 = -\frac{\gamma + 1}{2} h^{\frac{\gamma+1}{2(\gamma-1)}}
\left(\tilde{\alpha} + \frac{m u [(\gamma - 1) u - 2 h]}{(\gamma + 1) r c_2}
h^{\frac{\gamma-3}{2(\gamma-1)}}\right)$. -/
theorem charDeriv1_charSpeed2_eq_weighted {m : ℕ} {γ r h u ht hr ut ur : ℝ}
    (hγ1 : γ ≠ 1) (hγ_neg1 : γ ≠ -1) (hr0 : r ≠ 0) (hh : 0 < h) (hc2 : charSpeed2 u h ≠ 0)
    (hmass : CompressibleEuler.radialSoundSpeedResidual (m : ℝ) γ r u h ht hr ur = 0)
    (hmom : ut + u * ur + (2 / (γ - 1)) * h * hr = 0) :
    charDeriv1 u h (ut + ht) (ur + hr) =
      -((γ + 1) / 2) * h ^ dualWeightExponent γ *
        (weightedAlpha γ h (gradAlpha m γ r h u hr ur) +
          ((m : ℝ) * u * ((γ - 1) * u - 2 * h) / ((γ + 1) * r * charSpeed2 u h)) *
            h ^ weightExponent γ) := by
  rw [charDeriv1_charSpeed2_eq hγ1 hγ_neg1 hr0 hc2 hmass hmom, weightedAlpha_def,
    mul_h_factor_weights (c := -((γ + 1) / 2)) hγ1 hh]

/-- Transport identity for the sound speed $h$ along the `2`-characteristic for $\gamma \ne 1$,
$r \ne 0$, and $c_1 \ne 0$:
$\partial_2 h = -\frac{\gamma - 1}{2} h \left(\beta + \frac{m u^2}{r c_1}\right)$. -/
theorem charDeriv2_h_eq {m : ℕ} {γ r h u ht hr ur : ℝ}
    (hγ : γ ≠ 1) (hr0 : r ≠ 0) (hc1 : charSpeed1 u h ≠ 0)
    (hmass : CompressibleEuler.radialSoundSpeedResidual (m : ℝ) γ r u h ht hr ur = 0) :
    charDeriv2 u h ht hr =
      -((γ - 1) / 2) * h *
        (gradBeta m γ r h u hr ur + (m : ℝ) * u ^ 2 / (r * charSpeed1 u h)) := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.2 hγ
  rw [CompressibleEuler.radialSoundSpeedResidual_def] at hmass
  rw [charDeriv2_def, charSpeed2_def, gradBeta_def]
  rw [charSpeed1_def] at hc1 ⊢
  have hid : ht + (u + h) * hr +
      ((γ - 1) / 2) * h *
        (ur - 2 / (γ - 1) * hr - (m : ℝ) * h * u / (r * (u - h)) +
          (m : ℝ) * u ^ 2 / (r * (u - h))) =
      ht + u * hr + ((γ - 1) / 2) * h * (ur + (m : ℝ) / r * u) := by
    field_simp [hγ1, hr0, hc1]
    ring
  linarith

/-- Weighted `2`-characteristic transport identity for $h$ when $h > 0$:
$\partial_2 h = -\frac{\gamma - 1}{2} h^{\frac{\gamma+1}{2(\gamma-1)}}
\left(\tilde{\beta} + \frac{m u^2}{r c_1} h^{\frac{\gamma-3}{2(\gamma-1)}}\right)$. -/
theorem charDeriv2_h_eq_weighted {m : ℕ} {γ r h u ht hr ur : ℝ}
    (hγ : γ ≠ 1) (hr0 : r ≠ 0) (hh : 0 < h) (hc1 : charSpeed1 u h ≠ 0)
    (hmass : CompressibleEuler.radialSoundSpeedResidual (m : ℝ) γ r u h ht hr ur = 0) :
    charDeriv2 u h ht hr =
      -((γ - 1) / 2) * h ^ dualWeightExponent γ *
        (weightedBeta γ h (gradBeta m γ r h u hr ur) +
          ((m : ℝ) * u ^ 2 / (r * charSpeed1 u h)) * h ^ weightExponent γ) := by
  rw [charDeriv2_h_eq hγ hr0 hc1 hmass, weightedBeta_def,
    mul_h_factor_weights (c := -((γ - 1) / 2)) hγ hh]

end CharacteristicTransport

end

end

end Papers.arxiv_2511_15180
