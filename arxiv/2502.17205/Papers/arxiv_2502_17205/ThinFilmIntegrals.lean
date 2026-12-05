module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Barthwal, Christian Rohde, "A
   hyperbolic model for two-layer thin film flow with a perfectly soluble anti-surfactant",
   arXiv:2502.17205, https://arxiv.org/abs/2502.17205, DOI: https://doi.org/10.1137/25m1736992.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2502_17205.ThinFilmProfiles
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-!
# Depth-Integration Verification of Lubrication Velocity Profiles

Formalization of the Fundamental Theorem of Calculus depth-integration identities for the
two-layer lubrication velocity profiles in Section 2 (`sec:2`, `main.tex:774–781`) of Rahul
Barthwal and Christian Rohde, *A hyperbolic model for two-layer thin film flow with a perfectly
soluble anti-surfactant* (`arXiv:2502.17205v2`, DOI `10.1137/25m1736992`), proved under standard
Lean axioms.

## Main results

* `integral_lubricationVel1`, `integral_lubricationVel2`: exact depth-integration verification
  $\int_0^f u_1(z)\,dz = \mathrm{volumetricFlux}_1$ and
  $\int_f^{f+g} u_2(z)\,dz = \mathrm{volumetricFlux}_2$ (`eq: 2.24main`–`eq: 2.24second`).
-/

public section

noncomputable section

namespace Papers.arxiv_2502_17205

/-- Exact depth integration $\int_0^f u_1(z)\,dz = \mathrm{volumetricFlux}_1$ (`eq: 2.24main`,
`eq: 2.22main`) via the Fundamental Theorem of Calculus. -/
theorem integral_lubricationVel1
    (mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z : ℝ) :
    (∫ z in (0 : ℝ)..f,
      lubricationVel1 mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z z) =
      volumetricFlux1 mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z := by
  let F : ℝ → ℝ := fun z ↦
    (mu / Ca2) * (fxxx + gxxx) * ((f + g) * z ^ 2 / 2 - z ^ 3 / 6) +
      (1 / Ca1) * fxxx * (f * z ^ 2 / 2 - z ^ 3 / 6) +
      mu * Ma2 * (c2x + c2z * (fx + gx)) * (z ^ 2 / 2) +
      Ma1 * c1x * (z ^ 2 / 2)
  have hderiv : ∀ z ∈ Set.uIcc (0 : ℝ) f,
      HasDerivAt F
        (lubricationVel1 mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z z) z := by
    intro z _
    have hz : HasDerivAt (fun t : ℝ ↦ t) 1 z := hasDerivAt_id z
    have hz2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * z ^ (2 - 1) * 1) z := hz.pow 2
    have hz3 : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * z ^ (3 - 1) * 1) z := hz.pow 3
    have h1 := ((hz2.const_mul (f + g)).div_const 2).sub (hz3.div_const 6)
    have h2 := ((hz2.const_mul f).div_const 2).sub (hz3.div_const 6)
    have h3 := hz2.div_const 2
    have hall :=
      (((h1.const_mul ((mu / Ca2) * (fxxx + gxxx))).add
        (h2.const_mul ((1 / Ca1) * fxxx))).add
        (h3.const_mul (mu * Ma2 * (c2x + c2z * (fx + gx))))).add
        (h3.const_mul (Ma1 * c1x))
    refine hall.congr_deriv ?_
    rw [lubricationVel1_apply]
    ring
  have hint : IntervalIntegrable
      (lubricationVel1 mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z)
      MeasureTheory.volume (0 : ℝ) f :=
    (continuous_lubricationVel1
      mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, volumetricFlux1_def]
  simp only [F]
  ring

/-- Exact depth integration $\int_f^{f+g} u_2(z)\,dz = \mathrm{volumetricFlux}_2$
(`eq: 2.24second`, `eq: 2.23main`) via the Fundamental Theorem of Calculus. -/
theorem integral_lubricationVel2
    (mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z : ℝ) :
    (∫ z in f..(f + g),
      lubricationVel2 mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z z) =
      volumetricFlux2 mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z := by
  let F : ℝ → ℝ := fun z ↦
    (1 / Ca2) * (fxxx + gxxx) *
        (f * (g + f / 2) * (mu - 1) * z + (f + g) * z ^ 2 / 2 - z ^ 3 / 6) +
      (1 / Ca1) * fxxx * (f ^ 2 / 2) * z +
      Ma2 * (c2x + c2z * (fx + gx)) * (f * (mu - 1) * z + z ^ 2 / 2) +
      Ma1 * c1x * f * z
  have hderiv : ∀ z ∈ Set.uIcc f (f + g),
      HasDerivAt F
        (lubricationVel2 mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z z) z := by
    intro z _
    have hz : HasDerivAt (fun t : ℝ ↦ t) 1 z := hasDerivAt_id z
    have hz2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * z ^ (2 - 1) * 1) z := hz.pow 2
    have hz3 : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * z ^ (3 - 1) * 1) z := hz.pow 3
    have h1 :=
      ((hz.const_mul (f * (g + f / 2) * (mu - 1))).add
        ((hz2.const_mul (f + g)).div_const 2)).sub (hz3.div_const 6)
    have h2 := hz.const_mul ((1 / Ca1) * fxxx * (f ^ 2 / 2))
    have h3 := (hz.const_mul (f * (mu - 1))).add (hz2.div_const 2)
    have h4 := hz.const_mul (Ma1 * c1x * f)
    have hall :=
      (((h1.const_mul ((1 / Ca2) * (fxxx + gxxx))).add h2).add
        (h3.const_mul (Ma2 * (c2x + c2z * (fx + gx))))).add h4
    refine hall.congr_deriv ?_
    rw [lubricationVel2_apply]
    ring
  have hint : IntervalIntegrable
      (lubricationVel2 mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z)
      MeasureTheory.volume f (f + g) :=
    (continuous_lubricationVel2
      mu Ca1 Ca2 Ma1 Ma2 f g fx gx fxxx gxxx c1x c2x c2z).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, volumetricFlux2_def]
  simp only [F]
  ring

end Papers.arxiv_2502_17205
