module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared N. Lakhani, "Pseudo-Poisson
   Distributions with Nonlinear Conditional Rates", arXiv:2511.14741,
   https://arxiv.org/abs/2511.14741. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_14741.LomaxModel
public import Papers.arxiv_2511_14741.ExponentialModel
public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Lomax Pseudo-Poisson Estimation, Correlation Bounds, and Likelihood Ratio Tests

This module formalizes Sections 3.3–3.6, Table 2, and Appendix Theorems
`thm: f(gamma') strict inc`, `lemma: limit f(gamma)`, and `thm: limit gamma lomax` of
arXiv:2511.14741 (Jared N. Lakhani, "Pseudo-Poisson Distributions with Nonlinear Conditional
Rates"), working under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2511_14741

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

/-! ## Section 1: Method of Moments Estimation (`main.tex:761-870`) -/

/-! ### Approach I: Equivalence with the Exponential Pseudo-Poisson Model -/

/-- Equating the first marginal means `E[X₁]` of the exponential and Lomax models gives
`α = α'` (`main.tex:764`). -/
theorem lomax_exp_mme_alpha_eq {α α' β β' γ γ' δ δ' η' : ℝ}
    (he : IsExpParams α β γ δ) (hl : IsLomaxParams α' β' γ' δ' η')
    (hmean : ∫ p : ℕ × ℕ, (p.1 : ℝ) ∂expMeasure α β γ δ =
      ∫ p : ℕ × ℕ, (p.1 : ℝ) ∂lomaxMeasure α' β' γ' δ' η') :
    α = α' := by
  have hα : 0 < α := ((isExpParams_iff _ _ _ _).mp he).1
  rwa [integral_fst_expMeasure hα, integral_fst_lomaxMeasure hl] at hmean

private lemma rpow_sub_one_eq_inv_mul {x y : ℝ} (hx : 0 < x) :
    x ^ (y - 1) = (1 / x) * x ^ y := by
  rw [Real.rpow_sub hx, Real.rpow_one, one_div, div_eq_mul_inv, mul_comm]

private lemma rpow_sq_sub_one_eq {x y : ℝ} (hx : 0 < x) :
    x ^ (y ^ 2 - 1) - x ^ (2 * y - 2) = (1 / x) * x ^ (y ^ 2) - (1 / x ^ 2) * x ^ (2 * y) := by
  rw [Real.rpow_sub hx, Real.rpow_sub hx, Real.rpow_one, Real.rpow_two]; ring

/-- Moment equivalence 1 (`eq: moment equiv 1 hyper`, `main.tex:766`) for `η' = 1`: equating
`E[X₂]` between the exponential and Lomax models. -/
theorem lomax_exp_moment_equiv_1 {α α' β β' γ γ' δ δ' : ℝ}
    (he : IsExpParams α β γ δ) (hl : IsLomaxUnitEta α' β' γ' δ' 1)
    (hm : ∫ p : ℕ × ℕ, (p.2 : ℝ) ∂expMeasure α β γ δ =
      ∫ p : ℕ × ℕ, (p.2 : ℝ) ∂lomaxMeasure α' β' γ' δ' 1) :
    δ + β * (1 - (1 / Real.exp α) * (Real.exp α) ^ (Real.exp (-γ))) =
      δ' + β' * (1 - (1 / Real.exp α') * lomaxHypergeom 1 γ' α') := by
  have hl1 : IsLomaxParams α' β' γ' δ' ((1 : ℕ) : ℝ) := by simpa using hl.isLomaxParams
  have hm' : ∫ p : ℕ × ℕ, (p.2 : ℝ) ∂expMeasure α β γ δ =
      ∫ p : ℕ × ℕ, (p.2 : ℝ) ∂lomaxMeasure α' β' γ' δ' ((1 : ℕ) : ℝ) := by simpa using hm
  rw [integral_snd_expMeasure he, integral_snd_lomaxMeasure_natCast hl1] at hm'
  rw [rpow_sub_one_eq_inv_mul (Real.exp_pos α), Real.exp_neg α', ← one_div] at hm'
  exact hm'

/-- Moment equivalence 2 (`eq: moment equiv 2 hyper`, `main.tex:768`) for `η' = 1`: equating
`Var(X₂) - E[X₂]` between the exponential and Lomax models. -/
theorem lomax_exp_moment_equiv_2 {α α' β β' γ γ' δ δ' : ℝ}
    (he : IsExpParams α β γ δ) (hl : IsLomaxUnitEta α' β' γ' δ' 1)
    (hd : Var[fun p : ℕ × ℕ ↦ (p.2 : ℝ); expMeasure α β γ δ] -
        ∫ p : ℕ × ℕ, (p.2 : ℝ) ∂expMeasure α β γ δ =
      Var[fun p : ℕ × ℕ ↦ (p.2 : ℝ); lomaxMeasure α' β' γ' δ' 1] -
        ∫ p : ℕ × ℕ, (p.2 : ℝ) ∂lomaxMeasure α' β' γ' δ' 1) :
    β ^ 2 * ((1 / Real.exp α) * (Real.exp α) ^ ((Real.exp (-γ)) ^ 2) -
        (1 / (Real.exp α) ^ 2) * (Real.exp α) ^ (2 * Real.exp (-γ))) =
      β' ^ 2 * ((1 / Real.exp α') * lomaxHypergeom 2 γ' α' -
        (1 / (Real.exp α') ^ 2) * (lomaxHypergeom 1 γ' α') ^ 2) := by
  have hl1 : IsLomaxParams α' β' γ' δ' ((1 : ℕ) : ℝ) := by simpa using hl.isLomaxParams
  have hd' : Var[fun p : ℕ × ℕ ↦ (p.2 : ℝ); expMeasure α β γ δ] -
      ∫ p : ℕ × ℕ, (p.2 : ℝ) ∂expMeasure α β γ δ =
      Var[fun p : ℕ × ℕ ↦ (p.2 : ℝ); lomaxMeasure α' β' γ' δ' ((1 : ℕ) : ℝ)] -
        ∫ p : ℕ × ℕ, (p.2 : ℝ) ∂lomaxMeasure α' β' γ' δ' ((1 : ℕ) : ℝ) := by simpa using hd
  rw [variance_snd_expMeasure he, integral_snd_expMeasure he,
    variance_snd_lomaxMeasure_natCast hl1, integral_snd_lomaxMeasure_natCast hl1] at hd'
  simp only [mul_one] at hd'
  rw [rpow_sq_sub_one_eq (Real.exp_pos α), Real.exp_neg α', ← one_div] at hd'
  linear_combination hd'

/-- Moment equivalence 3 (`eq: moment equiv 3 hyper`, `main.tex:772`) for `η' = 1`: equating
`Cov(X₁, X₂)` when `α = α'`. -/
theorem lomax_exp_moment_equiv_3 {α β β' γ γ' δ δ' : ℝ}
    (he : IsExpParams α β γ δ) (hl : IsLomaxUnitEta α β' γ' δ' 1)
    (hc : cov[fun p : ℕ × ℕ ↦ (p.1 : ℝ), fun p : ℕ × ℕ ↦ (p.2 : ℝ); expMeasure α β γ δ] =
      cov[fun p : ℕ × ℕ ↦ (p.1 : ℝ), fun p : ℕ × ℕ ↦ (p.2 : ℝ); lomaxMeasure α β' γ' δ' 1]) :
    β * (1 - Real.exp (-γ)) * (Real.exp α) ^ (Real.exp (-γ)) =
      β' * (lomaxHypergeom 1 γ' α - (γ' / (γ' + 1)) * lomaxHypergeom 1 (γ' + 1) α) := by
  have hl1 : IsLomaxParams α β' γ' δ' ((1 : ℕ) : ℝ) := by simpa using hl.isLomaxParams
  have hc' : cov[fun p : ℕ × ℕ ↦ (p.1 : ℝ), fun p : ℕ × ℕ ↦ (p.2 : ℝ); expMeasure α β γ δ] =
      cov[fun p : ℕ × ℕ ↦ (p.1 : ℝ), fun p : ℕ × ℕ ↦ (p.2 : ℝ);
        lomaxMeasure α β' γ' δ' ((1 : ℕ) : ℝ)] := by simpa using hc
  have hα : 0 < α := ((isExpParams_iff _ _ _ _).mp he).1
  rw [covariance_expMeasure he, covariance_lomaxMeasure_natCast hl1] at hc'
  simp only [pow_one] at hc'
  have hs := congrArg (Real.exp α / α * ·) hc'
  rw [rpow_sub_one_eq_inv_mul (Real.exp_pos α)] at hs
  field_simp [hα.ne', Real.exp_ne_zero α] at hs
  simpa [mul_div_assoc] using hs.trans (by ring)

/-- Sharp `lomaxSeries` decomposition splitting off `i = 0`, paired with the erratum for
`main.tex:774` (`main.tex:756, 774` drop the `i = 0` term `1` and misprint `(α')^i` as `α'`). -/
theorem lomaxSeries_one_add_tsum_repair {η' γ' : ℝ} (hη : 0 ≤ η') (hγ : 0 < γ') (α' : ℝ) :
    lomaxSeries η' γ' α' =
      1 + ∑' i : ℕ, (γ' / (γ' + (i + 1 : ℕ))) ^ η' * (α' ^ (i + 1) / ((i + 1).factorial : ℝ)) :=
  lomaxSeries_eq_one_add_tsum hη hγ α'

/-- Disproof of the `i ≥ 1` series printed at `main.tex:774` (`η' = γ' = α' = 1`). -/
theorem main_tex_774_typo_ne_lomaxHypergeom :
    (∑' i : ℕ, (1 / ((1 : ℝ) + (i + 1 : ℕ))) ^ (1 : ℝ) * (1 / ((i + 1).factorial : ℝ))) ≠
      lomaxHypergeom 1 1 1 :=
  tsum_main_tex_756_typo_ne_lomaxHypergeom

/-- General `η' > 0` `lomaxSeries` moment-equivalence identities (`main.tex:774`) relating the
exponential model to the Lomax model (`E[X₂]`, `Var(X₂) - E[X₂]`, and `Cov(X₁, X₂)`). -/
theorem lomax_exp_moment_equiv_lomaxSeries {α β β' γ γ' δ δ' η' : ℝ}
    (he : IsExpParams α β γ δ) (hl : IsLomaxParams α β' γ' δ' η')
    (hm : ∫ p : ℕ × ℕ, (p.2 : ℝ) ∂expMeasure α β γ δ =
      ∫ p : ℕ × ℕ, (p.2 : ℝ) ∂lomaxMeasure α β' γ' δ' η')
    (hd : Var[fun p : ℕ × ℕ ↦ (p.2 : ℝ); expMeasure α β γ δ] -
        ∫ p : ℕ × ℕ, (p.2 : ℝ) ∂expMeasure α β γ δ =
      Var[fun p : ℕ × ℕ ↦ (p.2 : ℝ); lomaxMeasure α β' γ' δ' η'] -
        ∫ p : ℕ × ℕ, (p.2 : ℝ) ∂lomaxMeasure α β' γ' δ' η')
    (hc : cov[fun p : ℕ × ℕ ↦ (p.1 : ℝ), fun p : ℕ × ℕ ↦ (p.2 : ℝ); expMeasure α β γ δ] =
      cov[fun p : ℕ × ℕ ↦ (p.1 : ℝ), fun p : ℕ × ℕ ↦ (p.2 : ℝ);
        lomaxMeasure α β' γ' δ' η']) :
    (δ + β * (1 - (1 / Real.exp α) * (Real.exp α) ^ (Real.exp (-γ))) =
        δ' + β' * (1 - (1 / Real.exp α) * lomaxSeries η' γ' α)) ∧
      (β ^ 2 * ((1 / Real.exp α) * (Real.exp α) ^ ((Real.exp (-γ)) ^ 2) -
          (1 / (Real.exp α) ^ 2) * (Real.exp α) ^ (2 * Real.exp (-γ))) =
        β' ^ 2 * ((1 / Real.exp α) * lomaxSeries (2 * η') γ' α -
          (1 / (Real.exp α) ^ 2) * (lomaxSeries η' γ' α) ^ 2)) ∧
      (β * (1 - Real.exp (-γ)) * (Real.exp α) ^ (Real.exp (-γ)) =
        β' * (lomaxSeries η' γ' α - (γ' / (γ' + 1)) ^ η' * lomaxSeries η' (γ' + 1) α)) := by
  have hα : 0 < α := ((isExpParams_iff _ _ _ _).mp he).1
  refine ⟨?_, ?_, ?_⟩
  · rw [integral_snd_expMeasure he, integral_snd_lomaxMeasure hl, lomaxMeanSnd_def,
      rpow_sub_one_eq_inv_mul (Real.exp_pos α), Real.exp_neg α, ← one_div] at hm
    exact hm
  · rw [variance_snd_expMeasure he, integral_snd_expMeasure he, variance_snd_lomaxMeasure hl,
      integral_snd_lomaxMeasure hl, lomaxVarSnd_def, lomaxMeanSnd_def] at hd
    rw [rpow_sq_sub_one_eq (Real.exp_pos α), Real.exp_neg α, ← one_div] at hd
    linear_combination hd
  · rw [covariance_expMeasure he, covariance_lomaxMeasure hl, lomaxCov_def] at hc
    have hs := congrArg (Real.exp α / α * ·) hc
    rw [rpow_sub_one_eq_inv_mul (Real.exp_pos α)] at hs
    field_simp [hα.ne', Real.exp_ne_zero α] at hs; linarith

/-! ### Approach II: Implicit MME Ratio `lomaxMomentRatio` and Sub-model Estimators -/

/-- Moment-ratio function `f(γ')` for Lomax(`η' = 1`) MME (`eq: gamma lomax`,
`main.tex:795`, `1660`). -/
noncomputable def lomaxMomentRatio (α' γ' : ℝ) : ℝ :=
  α' ^ 2 * (lomaxHypergeom 1 γ' α' - (γ' / (γ' + 1)) * lomaxHypergeom 1 (γ' + 1) α') ^ 2 /
    (Real.exp α' * lomaxHypergeom 2 γ' α' - (lomaxHypergeom 1 γ' α') ^ 2)

/-- Definitional unfolding of `lomaxMomentRatio`. -/
theorem lomaxMomentRatio_def (α' γ' : ℝ) :
    lomaxMomentRatio α' γ' =
      α' ^ 2 * (lomaxHypergeom 1 γ' α' - (γ' / (γ' + 1)) * lomaxHypergeom 1 (γ' + 1) α') ^ 2 /
        (Real.exp α' * lomaxHypergeom 2 γ' α' - (lomaxHypergeom 1 γ' α') ^ 2) := by
  rfl

/-- Applied unfolding of `lomaxMomentRatio`. -/
@[simp]
theorem lomaxMomentRatio_apply (α' γ' : ℝ) :
    lomaxMomentRatio α' γ' =
      α' ^ 2 * (lomaxHypergeom 1 γ' α' - (γ' / (γ' + 1)) * lomaxHypergeom 1 (γ' + 1) α') ^ 2 /
        (Real.exp α' * lomaxHypergeom 2 γ' α' - (lomaxHypergeom 1 γ' α') ^ 2) := by
  rfl

/-- `lomaxSeries` representation of `lomaxMomentRatio α' γ'` for `0 < γ'`. -/
theorem lomaxMomentRatio_eq_lomaxSeries {α' γ' : ℝ} (hγ : 0 < γ') :
    lomaxMomentRatio α' γ' =
      α' ^ 2 * (lomaxSeries 1 γ' α' - (γ' / (γ' + 1)) * lomaxSeries 1 (γ' + 1) α') ^ 2 /
        (Real.exp α' * lomaxSeries 2 γ' α' - (lomaxSeries 1 γ' α') ^ 2) := by
  rw [lomaxMomentRatio_def, lomaxHypergeom_eq_lomaxSeries 1 hγ,
    lomaxHypergeom_eq_lomaxSeries 1 (by positivity : 0 < γ' + 1),
    lomaxHypergeom_eq_lomaxSeries 2 hγ]
  norm_num

/-- Exact moment-ratio identity (`eq: gamma lomax`, `main.tex:793-795`):
`Cov(X₁, X₂)² / (Var(X₂) - E[X₂]) = lomaxMomentRatio α' γ'` for `IsLomaxUnitEta`. -/
theorem lomaxMomentRatio_eq_moment_ratio {α' β' γ' δ' : ℝ}
    (hl : IsLomaxUnitEta α' β' γ' δ' 1) :
    cov[fun p : ℕ × ℕ ↦ (p.1 : ℝ), fun p : ℕ × ℕ ↦ (p.2 : ℝ); lomaxMeasure α' β' γ' δ' 1] ^ 2 /
        (Var[fun p : ℕ × ℕ ↦ (p.2 : ℝ); lomaxMeasure α' β' γ' δ' 1] -
          ∫ p : ℕ × ℕ, (p.2 : ℝ) ∂lomaxMeasure α' β' γ' δ' 1) =
      lomaxMomentRatio α' γ' := by
  have hl1 : IsLomaxParams α' β' γ' δ' ((1 : ℕ) : ℝ) := by simpa using hl.isLomaxParams
  have hβ : β' ≠ 0 := ((isLomaxParams_iff _ _ _ _ _).mp hl1).2.2.2.1
  have hexp : Real.exp α' ≠ 0 := Real.exp_ne_zero α'
  have hc := covariance_lomaxMeasure_natCast hl1
  have hv := variance_snd_lomaxMeasure_natCast hl1
  have hm := integral_snd_lomaxMeasure_natCast hl1
  simp only [Nat.cast_one, pow_one, mul_one] at hc hv hm
  rw [hc, hv, hm, lomaxMomentRatio_def, Real.exp_neg]
  have hden : δ' + β' * (1 - (Real.exp α')⁻¹ * lomaxHypergeom 1 γ' α') +
      β' ^ 2 * ((Real.exp α')⁻¹ * lomaxHypergeom 2 γ' α' -
        ((Real.exp α')⁻¹ * lomaxHypergeom 1 γ' α') ^ 2) -
      (δ' + β' * (1 - (Real.exp α')⁻¹ * lomaxHypergeom 1 γ' α')) =
      (β' / Real.exp α') ^ 2 *
        (Real.exp α' * lomaxHypergeom 2 γ' α' - (lomaxHypergeom 1 γ' α') ^ 2) := by
    field_simp [hexp]; ring
  have hnum : (α' * β' / Real.exp α' *
      (lomaxHypergeom 1 γ' α' - γ' / (γ' + 1) * lomaxHypergeom 1 (γ' + 1) α')) ^ 2 =
      (β' / Real.exp α') ^ 2 * (α' ^ 2 *
        (lomaxHypergeom 1 γ' α' - γ' / (γ' + 1) * lomaxHypergeom 1 (γ' + 1) α') ^ 2) := by ring
  rw [hden, hnum]; field_simp [hβ, hexp]

/-- Substituting the moment-equivalence equations (`eq: moment equiv 1 hyper`–`3`) into
`lomaxMomentRatio α' γ'` recovers `expMomentRatio α (Real.exp (-γ))` (`main.tex:803`). -/
theorem lomax_exp_moment_ratio_subst {α β β' γ γ' δ δ' : ℝ}
    (he : IsExpParams α β γ δ) (hl : IsLomaxUnitEta α β' γ' δ' 1)
    (hd : Var[fun p : ℕ × ℕ ↦ (p.2 : ℝ); expMeasure α β γ δ] -
        ∫ p : ℕ × ℕ, (p.2 : ℝ) ∂expMeasure α β γ δ =
      Var[fun p : ℕ × ℕ ↦ (p.2 : ℝ); lomaxMeasure α β' γ' δ' 1] -
        ∫ p : ℕ × ℕ, (p.2 : ℝ) ∂lomaxMeasure α β' γ' δ' 1)
    (hc : cov[fun p : ℕ × ℕ ↦ (p.1 : ℝ), fun p : ℕ × ℕ ↦ (p.2 : ℝ); expMeasure α β γ δ] =
      cov[fun p : ℕ × ℕ ↦ (p.1 : ℝ), fun p : ℕ × ℕ ↦ (p.2 : ℝ); lomaxMeasure α β' γ' δ' 1]) :
    lomaxMomentRatio α γ' = expMomentRatio α (Real.exp (-γ)) := by
  rw [← lomaxMomentRatio_eq_moment_ratio hl, ← hd, ← hc, exp_moment_ratio_eq he]

/-- MME estimator `β̃'` (`main.tex:817`). -/
noncomputable def lomaxMMEBeta (α' γ' s₁₂ : ℝ) : ℝ :=
  s₁₂ / ((α' / Real.exp α') *
    (lomaxHypergeom 1 γ' α' - (γ' / (γ' + 1)) * lomaxHypergeom 1 (γ' + 1) α'))

/-- Definitional unfolding of `lomaxMMEBeta`. -/
theorem lomaxMMEBeta_def (α' γ' s₁₂ : ℝ) :
    lomaxMMEBeta α' γ' s₁₂ =
      s₁₂ / ((α' / Real.exp α') *
        (lomaxHypergeom 1 γ' α' - (γ' / (γ' + 1)) * lomaxHypergeom 1 (γ' + 1) α')) := by
  rfl

/-- Applied unfolding of `lomaxMMEBeta`. -/
@[simp]
theorem lomaxMMEBeta_apply (α' γ' s₁₂ : ℝ) :
    lomaxMMEBeta α' γ' s₁₂ =
      s₁₂ / ((α' / Real.exp α') *
        (lomaxHypergeom 1 γ' α' - (γ' / (γ' + 1)) * lomaxHypergeom 1 (γ' + 1) α')) := by
  rfl

/-- MME estimator `δ̃'` (`main.tex:821`). -/
noncomputable def lomaxMMEDelta (α' β' γ' m₂ : ℝ) : ℝ :=
  m₂ - β' * (1 - (1 / Real.exp α') * lomaxHypergeom 1 γ' α')

/-- Definitional unfolding of `lomaxMMEDelta`. -/
theorem lomaxMMEDelta_def (α' β' γ' m₂ : ℝ) :
    lomaxMMEDelta α' β' γ' m₂ = m₂ - β' * (1 - (1 / Real.exp α') * lomaxHypergeom 1 γ' α') := by
  rfl

/-- Applied unfolding of `lomaxMMEDelta`. -/
@[simp]
theorem lomaxMMEDelta_apply (α' β' γ' m₂ : ℝ) :
    lomaxMMEDelta α' β' γ' m₂ = m₂ - β' * (1 - (1 / Real.exp α') * lomaxHypergeom 1 γ' α') := by
  rfl

/-- `lomaxMMEBeta` solves the sample covariance moment equation `lomaxCov = s₁₂`. -/
theorem lomaxCov_lomaxMMEBeta {α' γ' s₁₂ : ℝ} (hα : 0 < α') (hγ : 0 < γ') :
    lomaxCov α' (lomaxMMEBeta α' γ' s₁₂) γ' 1 = s₁₂ := by
  have hhg1 := lomaxHypergeom_eq_lomaxSeries 1 hγ α'
  have hhg2 := lomaxHypergeom_eq_lomaxSeries 1 (by positivity : 0 < γ' + 1) α'
  simp only [Nat.cast_one] at hhg1 hhg2
  have hdiff : 0 < lomaxSeries 1 γ' α' - (γ' / (γ' + 1)) ^ (1 : ℝ) * lomaxSeries 1 (γ' + 1) α' :=
    lomaxSeries_diff_shift_pos zero_lt_one hγ hα.le
  rw [Real.rpow_one, ← hhg1, ← hhg2] at hdiff
  rw [lomaxCov_def, lomaxMMEBeta_def, Real.rpow_one, ← hhg1, ← hhg2]
  have hexp : Real.exp α' ≠ 0 := Real.exp_ne_zero α'
  have hα_ne : α' ≠ 0 := hα.ne'
  have hdiff_ne : lomaxHypergeom 1 γ' α' - γ' / (γ' + 1) * lomaxHypergeom 1 (γ' + 1) α' ≠ 0 :=
    hdiff.ne'
  have hγ1 : γ' + 1 ≠ 0 := by positivity
  have hdiff2_ne : lomaxHypergeom 1 γ' α' * (γ' + 1) - γ' * lomaxHypergeom 1 (γ' + 1) α' ≠ 0 := by
    intro h0; apply hdiff_ne
    calc lomaxHypergeom 1 γ' α' - γ' / (γ' + 1) * lomaxHypergeom 1 (γ' + 1) α'
        = (lomaxHypergeom 1 γ' α' * (γ' + 1) - γ' * lomaxHypergeom 1 (γ' + 1) α') / (γ' + 1) := by
          field_simp [hγ1]
      _ = 0 := by rw [h0, zero_div]
  field_simp [hexp, hα_ne, hdiff_ne, hγ1, hdiff2_ne]

/-- `lomaxMMEDelta` solves the sample mean moment equation `lomaxMeanSnd = m₂`. -/
theorem lomaxMeanSnd_lomaxMMEDelta {α' β' γ' m₂ : ℝ} (hγ : 0 < γ') :
    lomaxMeanSnd α' β' γ' (lomaxMMEDelta α' β' γ' m₂) 1 = m₂ := by
  rw [lomaxMeanSnd_def, lomaxMMEDelta_def, Real.exp_neg, one_div]
  have hhg := lomaxHypergeom_eq_lomaxSeries 1 hγ α'
  simp only [Nat.cast_one] at hhg
  rw [← hhg]; ring

/-- Case I (`β' = ±1`) implicit MME covariance identity (`eq: mme gamma case1 lomax`,
`main.tex:829-833`). -/
theorem lomax_case1_cov_series_eq {α' β' γ' : ℝ} (hγ : 0 < γ') :
    Real.sign β' * (α' / Real.exp α') *
        (lomaxHypergeom 1 γ' α' - (γ' / (γ' + 1)) * lomaxHypergeom 1 (γ' + 1) α') =
      Real.sign β' * (α' / Real.exp α') *
        ∑' i : ℕ, (γ' / ((γ' + (i : ℝ)) * (γ' + 1 + (i : ℝ)))) *
          (α' ^ i / (i.factorial : ℝ)) := by
  have hs1 := summable_lomaxSeries zero_le_one hγ α'
  have hs2 : Summable (fun i : ℕ ↦
      (γ' / (γ' + 1 + (i : ℝ))) ^ (1 : ℝ) * (α' ^ i / (i.factorial : ℝ))) :=
    ((summable_lomaxSeries zero_le_one (by positivity : 0 < γ' + 1) α').mul_left
      ((γ' / (γ' + 1)) ^ (1 : ℝ))).congr fun i ↦ by
        rw [Real.rpow_one, Real.rpow_one, ← mul_assoc]
        have hγ1 : γ' + 1 ≠ 0 := by positivity
        rw [show γ' / (γ' + 1) * ((γ' + 1) / ((i : ℝ) + (γ' + 1))) = γ' / (γ' + 1 + (i : ℝ)) by
          field_simp [hγ1]; ring, Real.rpow_one]
  rw [lomaxHypergeom_eq_lomaxSeries 1 hγ,
    lomaxHypergeom_eq_lomaxSeries 1 (by positivity : 0 < γ' + 1)]
  simp only [Nat.cast_one]
  rw [← Real.rpow_one (γ' / (γ' + 1)), lomaxSeries_shift_eq_tsum hγ α', lomaxSeries_def,
    ← hs1.tsum_sub hs2]
  congr 1; refine tsum_congr fun i ↦ ?_
  rw [Real.rpow_one, Real.rpow_one]
  have h1 : (i : ℝ) + γ' ≠ 0 := by positivity
  have h2 : γ' + 1 + (i : ℝ) ≠ 0 := by positivity
  field_simp [h1, h2]; ring

/-- Case I (`β' = ±1`) `δ̃'` formula (`main.tex:845`). -/
theorem lomax_case1_mme_delta (α' β' γ' m₂ : ℝ) :
    lomaxMMEDelta α' (Real.sign β') γ' m₂ =
      m₂ - Real.sign β' * (1 - (1 / Real.exp α') * lomaxHypergeom 1 γ' α') := by
  rfl

/-- Closed form `₁F₁(1; 2; α') = (exp α' - 1) / α'` for `α' ≠ 0` (`main.tex:849, 875`). -/
theorem lomaxHypergeom_one_one {α' : ℝ} (hα : α' ≠ 0) :
    lomaxHypergeom 1 1 α' = (Real.exp α' - 1) / α' := by
  rw [lomaxHypergeom_eq_lomaxSeries 1 one_pos, lomaxSeries_def]
  have hsum := (hasSum_nat_add_iff' 1).mpr (Real.summable_pow_div_factorial α').hasSum
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hsum
  have hcongr : (fun i : ℕ ↦ (1 / ((i : ℝ) + 1)) ^ (1 : ℝ) * (α' ^ i / (i.factorial : ℝ))) =
      fun i : ℕ ↦ (α' ^ (i + 1) / ((i + 1).factorial : ℝ)) / α' := funext fun i ↦ by
    rw [Real.rpow_one, Nat.factorial_succ, pow_succ]; push_cast
    have hi : (i : ℝ) + 1 ≠ 0 := by positivity
    have hif : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    field_simp [hα, hi, hif]
  simp only [Nat.cast_one]
  rw [hcongr, tsum_div_const, hsum.tsum_eq]
  have hexp : ∑' n : ℕ, α' ^ n / (n.factorial : ℝ) = Real.exp α' := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)]
  rw [hexp]

/-- Sharp closed form `₁F₁(2; 3; α') = 2 * (exp α' * (α' - 1) + 1) / α'^2` for `α' ≠ 0`
(repairing the omitted factor `2` in `main.tex:849, 875`). -/
theorem lomaxHypergeom_one_two {α' : ℝ} (hα : α' ≠ 0) :
    lomaxHypergeom 1 2 α' = 2 * (Real.exp α' * (α' - 1) + 1) / α' ^ 2 := by
  rw [lomaxHypergeom_eq_lomaxSeries 1 (by norm_num : (0 : ℝ) < 2), lomaxSeries_def]
  simp only [Nat.cast_one]
  have hsum1 := (hasSum_nat_add_iff' 1).mpr (Real.summable_pow_div_factorial α').hasSum
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hsum1
  have hsum2 := (hasSum_nat_add_iff' 2).mpr (Real.summable_pow_div_factorial α').hasSum
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one] at hsum2
  have hexp : ∑' n : ℕ, α' ^ n / (n.factorial : ℝ) = Real.exp α' := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)]
  rw [hexp] at hsum1 hsum2
  have hsplit : (fun i : ℕ ↦ (2 / ((i : ℝ) + 2)) ^ (1 : ℝ) * (α' ^ i / (i.factorial : ℝ))) =
      fun i : ℕ ↦ (2 / α' ^ 2) *
        (α' * (α' ^ (i + 1) / ((i + 1).factorial : ℝ)) -
          α' ^ (i + 2) / ((i + 2).factorial : ℝ)) := funext fun i ↦ by
    rw [Real.rpow_one, Nat.factorial_succ (i + 1), Nat.factorial_succ i, pow_succ, pow_succ]
    push_cast
    have hi1 : (i : ℝ) + 1 ≠ 0 := by positivity
    have hi2 : (i : ℝ) + 2 ≠ 0 := by positivity
    have hif : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    field_simp [hα, hi1, hi2, hif]; ring
  rw [hsplit, tsum_mul_left, ((hsum1.mul_left α').sub hsum2).tsum_eq]
  ring

/-- Scaled identity `(1 / 2) * ₁F₁(2; 3; α') = (exp α' * (α' - 1) + 1) / α'^2` (`α' ≠ 0`),
matching the value used downstream at `main.tex:851` and `883`. -/
theorem half_lomaxHypergeom_one_two {α' : ℝ} (hα : α' ≠ 0) :
    (1 / 2 : ℝ) * lomaxHypergeom 1 2 α' = (Real.exp α' * (α' - 1) + 1) / α' ^ 2 := by
  rw [lomaxHypergeom_one_two hα]; ring

/-- Exact value `lomaxHypergeom 1 2 1 = 2`. -/
theorem lomaxHypergeom_one_two_one_eq_two : lomaxHypergeom 1 2 1 = 2 := by
  rw [lomaxHypergeom_one_two one_ne_zero]; ring

/-- Erratum (`main.tex:849, 875`): `lomaxHypergeom 1 2 1 ≠ 1` (those lines omit the leading
factor `2` in `₁F₁(2; 3; α')`, actually reporting `(1 / 2) * ₁F₁(2; 3; α')`). -/
theorem lomaxHypergeom_one_two_one_ne_one : lomaxHypergeom 1 2 1 ≠ 1 := by
  rw [lomaxHypergeom_one_two_one_eq_two]; norm_num

/-- Case II (`γ' = 1`) MME estimator `β̃'` (`main.tex:851`): matches `lomaxMMEBeta α' 1 s₁₂`. -/
theorem lomax_case2_mme_beta {α' : ℝ} (hα : α' ≠ 0) (s₁₂ : ℝ) :
    s₁₂ / ((1 / (α' * Real.exp α')) * (Real.exp α' - α' - 1)) = lomaxMMEBeta α' 1 s₁₂ := by
  rw [lomaxMMEBeta_def, lomaxHypergeom_one_one hα,
    show (1 : ℝ) + 1 = 2 by norm_num, lomaxHypergeom_one_two hα]
  have hexp : Real.exp α' ≠ 0 := Real.exp_ne_zero α'
  congr 1; field_simp [hα, hexp]; ring

/-- Case II (`γ' = 1`) MME estimator `δ̃'` (`main.tex:855`): matches
`lomaxMMEDelta α' b' 1 m₂`. -/
theorem lomax_case2_mme_delta {α' : ℝ} (hα : α' ≠ 0) (b' m₂ : ℝ) :
    m₂ - b' * (1 - (1 / α') * (1 - 1 / Real.exp α')) = lomaxMMEDelta α' b' 1 m₂ := by
  rw [lomaxMMEDelta_def, lomaxHypergeom_one_one hα]
  have hexp : Real.exp α' ≠ 0 := Real.exp_ne_zero α'
  field_simp [hα, hexp]

/-- Case IV (`γ' = 1, β' = ±1`) MME estimator `δ̃'` (`main.tex:861`). -/
theorem lomax_case4_mme_delta {α' : ℝ} (hα : α' ≠ 0) (β' m₂ : ℝ) :
    m₂ - Real.sign β' * (1 - (1 / α') * (1 - 1 / Real.exp α')) =
      lomaxMMEDelta α' (Real.sign β') 1 m₂ :=
  lomax_case2_mme_delta hα (Real.sign β') m₂

/-- Case V (`δ' = 0, γ' = 1`) MME estimator `β̃'` (`main.tex:867`) matches the explicit
exponential closed form. -/
theorem lomax_case5_mme_beta {α' : ℝ} (hα : α' ≠ 0) (m₂ : ℝ) :
    m₂ / (1 - (1 / Real.exp α') * lomaxHypergeom 1 1 α') =
      m₂ / (1 - (1 / α') * (1 - 1 / Real.exp α')) := by
  rw [lomaxHypergeom_one_one hα]
  have hexp : Real.exp α' ≠ 0 := Real.exp_ne_zero α'
  congr 1; field_simp [hα, hexp]

/-- Case V (`δ' = 0, γ' = 1`) MME estimator `β̃'` solves `lomaxMeanSnd = m₂`. -/
theorem lomaxMeanSnd_case5_mme_beta {α' m₂ : ℝ} (hα : 0 < α') :
    lomaxMeanSnd α' (m₂ / (1 - (1 / Real.exp α') * lomaxHypergeom 1 1 α')) 1 0 1 = m₂ := by
  rw [lomaxMeanSnd_def, zero_add, Real.exp_neg, one_div]
  have hhg := lomaxHypergeom_eq_lomaxSeries 1 one_pos α'
  simp only [Nat.cast_one] at hhg
  rw [← hhg]
  have h11 : (Real.exp α')⁻¹ * lomaxHypergeom 1 1 α' < 1 := by
    rw [lomaxHypergeom_one_one hα.ne', ← div_eq_inv_mul, div_div,
      div_lt_one (mul_pos hα (Real.exp_pos α'))]
    have hneg := Real.add_one_lt_exp (neg_ne_zero.mpr hα.ne')
    have hmul : (-α' + 1) * Real.exp α' < 1 := by
      simpa [Real.exp_neg] using mul_lt_mul_of_pos_right hneg (Real.exp_pos α')
    linarith
  have hne : 1 - (Real.exp α')⁻¹ * lomaxHypergeom 1 1 α' ≠ 0 := (sub_pos.mpr h11).ne'
  exact div_mul_cancel₀ m₂ hne

/-! ## Section 2: Appendix Hypergeometric Limits and Monotonicity (`main.tex:1659-1715`) -/

/-- For `ψ = 0` and `0 < ζ`, `lomaxHypergeom 0 ζ ξ = exp ξ` (showing `1 ≤ ψ` is essential in
`lemma: limit f(gamma)`). -/
theorem lomaxHypergeom_zero_eq_exp {ζ : ℝ} (hζ : 0 < ζ) (ξ : ℝ) :
    lomaxHypergeom 0 ζ ξ = Real.exp ξ := by
  rw [lomaxHypergeom_eq_lomaxSeries 0 hζ, lomaxSeries_def]
  simp only [Nat.cast_zero, Real.rpow_zero, one_mul]
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)]

/-- Part 1 of `lemma: limit f(gamma)` (`main.tex:1683`): for `1 ≤ ψ`,
`lomaxHypergeom ψ ζ ξ → 1` as `ζ → 0⁺`. -/
theorem tendsto_lomaxHypergeom_nhdsGT_zero {ψ : ℕ} (hψ : 1 ≤ ψ) (ξ : ℝ) :
    Tendsto (fun ζ ↦ lomaxHypergeom ψ ζ ξ) (𝓝[>] 0) (𝓝 1) := by
  have hev : (fun ζ ↦ lomaxHypergeom ψ ζ ξ) =ᶠ[𝓝[>] 0]
      fun ζ ↦ 1 + ∑' i : ℕ, (ζ / (ζ + (i + 1 : ℕ))) ^ (ψ : ℝ) *
        (ξ ^ (i + 1) / ((i + 1).factorial : ℝ)) := by
    filter_upwards [self_mem_nhdsWithin] with ζ (hζ : 0 < ζ)
    rw [lomaxHypergeom_eq_lomaxSeries ψ hζ, lomaxSeries_eq_one_add_tsum (Nat.cast_nonneg _) hζ]
  refine Tendsto.congr' hev.symm ?_
  have htsum : Tendsto (fun ζ ↦ ∑' i : ℕ, (ζ / (ζ + (i + 1 : ℕ))) ^ (ψ : ℝ) *
      (ξ ^ (i + 1) / ((i + 1).factorial : ℝ))) (𝓝[>] 0) (𝓝 (∑' _ : ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence
      ((Real.summable_pow_div_factorial |ξ|).comp_injective Nat.succ_injective) (fun i ↦ ?_) ?_
    · have hdiv : Tendsto (fun ζ : ℝ ↦ ζ / (ζ + ((i + 1 : ℕ) : ℝ))) (𝓝[>] 0) (𝓝 0) := by
        have hc : ContinuousAt (fun ζ : ℝ ↦ ζ / (ζ + ((i + 1 : ℕ) : ℝ))) 0 :=
          continuousAt_id.div (continuousAt_id.add continuousAt_const) (by positivity)
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      have hrpow : Tendsto (fun ζ : ℝ ↦ (ζ / (ζ + ((i + 1 : ℕ) : ℝ))) ^ (ψ : ℝ))
          (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (ψ : ℝ))) := hdiv.rpow_const (Or.inr (by positivity))
      rw [Real.zero_rpow (Nat.cast_ne_zero.mpr (by omega))] at hrpow
      simpa using hrpow.mul_const (ξ ^ (i + 1) / ((i + 1).factorial : ℝ))
    · filter_upwards [self_mem_nhdsWithin] with ζ (hζ : 0 < ζ) i
      have h01 : 0 ≤ ζ / (ζ + (i + 1 : ℕ)) := by positivity
      have hle1 : ζ / (ζ + (i + 1 : ℕ)) ≤ 1 :=
        (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (Nat.cast_nonneg _))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg h01 _), abs_div,
        abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) ((i + 1).factorial))]
      exact mul_le_of_le_one_left (by positivity) (Real.rpow_le_one h01 hle1 (Nat.cast_nonneg _))
  simpa using tendsto_const_nhds.add htsum

/-- Sharp general limit for Part 2 of `lemma: limit f(gamma)` (`main.tex:1683, 1693-1702`):
for every `ψ : ℕ`, `lomaxHypergeom ψ (ζ + 1) ξ → ∑' i, (1 / (i + 1)^ψ) * (ξ^i / i!)`. -/
theorem tendsto_lomaxHypergeom_succ_nhdsGT_zero (ψ : ℕ) (ξ : ℝ) :
    Tendsto (fun ζ ↦ lomaxHypergeom ψ (ζ + 1) ξ) (𝓝[>] 0)
      (𝓝 (∑' i : ℕ, (1 / (((i : ℝ) + 1) ^ ψ)) * (ξ ^ i / (i.factorial : ℝ)))) := by
  have hev : (fun ζ ↦ lomaxHypergeom ψ (ζ + 1) ξ) =ᶠ[𝓝[>] 0]
      fun ζ ↦ ∑' i : ℕ, ((ζ + 1) / ((i : ℝ) + (ζ + 1))) ^ (ψ : ℝ) *
        (ξ ^ i / (i.factorial : ℝ)) := by
    filter_upwards [self_mem_nhdsWithin] with ζ (hζ : 0 < ζ)
    rw [lomaxHypergeom_eq_lomaxSeries ψ (by positivity : 0 < ζ + 1), lomaxSeries_def]
  refine Tendsto.congr' hev.symm ?_
  refine tendsto_tsum_of_dominated_convergence (Real.summable_pow_div_factorial |ξ|)
    (fun i ↦ ?_) ?_
  · have hdiv : Tendsto (fun ζ : ℝ ↦ (ζ + 1) / ((i : ℝ) + (ζ + 1))) (𝓝[>] 0)
        (𝓝 (1 / ((i : ℝ) + 1))) := by
      have hc : ContinuousAt (fun ζ : ℝ ↦ (ζ + 1) / ((i : ℝ) + (ζ + 1))) 0 :=
        (continuousAt_id.add continuousAt_const).div
          (continuousAt_const.add (continuousAt_id.add continuousAt_const)) (by positivity)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hrpow : Tendsto (fun ζ : ℝ ↦ ((ζ + 1) / ((i : ℝ) + (ζ + 1))) ^ (ψ : ℝ))
        (𝓝[>] 0) (𝓝 ((1 / ((i : ℝ) + 1)) ^ (ψ : ℝ))) :=
      hdiv.rpow_const (Or.inl (by positivity))
    rw [Real.rpow_natCast, one_div, inv_pow, ← one_div] at hrpow
    exact hrpow.mul_const (ξ ^ i / (i.factorial : ℝ))
  · filter_upwards [self_mem_nhdsWithin] with ζ (hζ : 0 < ζ) i
    have h01 : 0 ≤ (ζ + 1) / ((i : ℝ) + (ζ + 1)) := by positivity
    have hle1 : (ζ + 1) / ((i : ℝ) + (ζ + 1)) ≤ 1 :=
      (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg _))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg h01 _), abs_div,
      abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) i.factorial)]
    exact mul_le_of_le_one_left (by positivity) (Real.rpow_le_one h01 hle1 (Nat.cast_nonneg _))

/-- Sharp `ψ = 1` case of Part 2 of `lemma: limit f(gamma)` (`main.tex:1683`): for `ξ ≠ 0`,
`lomaxHypergeom 1 (ζ + 1) ξ → (exp ξ - 1) / ξ` as `ζ → 0⁺`. -/
theorem tendsto_lomaxHypergeom_one_succ_nhdsGT_zero {ξ : ℝ} (hξ : ξ ≠ 0) :
    Tendsto (fun ζ ↦ lomaxHypergeom 1 (ζ + 1) ξ) (𝓝[>] 0) (𝓝 ((Real.exp ξ - 1) / ξ)) := by
  have heq : (∑' i : ℕ, (1 / (((i : ℝ) + 1) ^ 1)) * (ξ ^ i / (i.factorial : ℝ))) =
      (Real.exp ξ - 1) / ξ := by
    rw [← lomaxHypergeom_one_one hξ, lomaxHypergeom_eq_lomaxSeries 1 one_pos, lomaxSeries_def]
    simp only [Nat.cast_one, Real.rpow_one, pow_one]
  exact heq ▸ tendsto_lomaxHypergeom_succ_nhdsGT_zero 1 ξ

/-- Erratum inequality (`main.tex:1683, 1698`): for `2 ≤ ψ` and `0 < ξ`, the true limit of
`lomaxHypergeom ψ (ζ + 1) ξ` as `ζ → 0⁺` is strictly less than `(exp ξ - 1) / ξ`. -/
theorem main_tex_1683_limit_lt {ψ : ℕ} (hψ : 2 ≤ ψ) {ξ : ℝ} (hξ : 0 < ξ) :
    (∑' i : ℕ, (1 / (((i : ℝ) + 1) ^ ψ)) * (ξ ^ i / (i.factorial : ℝ))) <
      (Real.exp ξ - 1) / ξ := by
  have heq1 : (Real.exp ξ - 1) / ξ =
      ∑' i : ℕ, (1 / ((i : ℝ) + 1)) * (ξ ^ i / (i.factorial : ℝ)) := by
    rw [← lomaxHypergeom_one_one hξ.ne', lomaxHypergeom_eq_lomaxSeries 1 one_pos, lomaxSeries_def]
    simp only [Nat.cast_one, Real.rpow_one]
  rw [heq1]
  have hs_psi : Summable (fun i : ℕ ↦ (1 / (((i : ℝ) + 1) ^ ψ)) * (ξ ^ i / (i.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial ξ).of_nonneg_of_le (fun _ ↦ by positivity) fun i ↦
      mul_le_of_le_one_left (by positivity)
        (div_le_one_of_le₀ (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) i])) (by positivity))
  have hs_one : Summable (fun i : ℕ ↦ (1 / ((i : ℝ) + 1)) * (ξ ^ i / (i.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial ξ).of_nonneg_of_le (fun _ ↦ by positivity) fun i ↦
      mul_le_of_le_one_left (by positivity)
        (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) i]) (by positivity))
  refine hs_psi.tsum_lt_tsum (fun i ↦ mul_le_mul_of_nonneg_right
    (one_div_le_one_div_of_le (by positivity)
      (le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) i]) (by omega))) (by positivity))
    (i := 1) (mul_lt_mul_of_pos_right (one_div_lt_one_div_of_lt (by positivity) (calc
      ((1 : ℕ) : ℝ) + 1 = 2 := by norm_num
      _ < 2 ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ ψ := pow_le_pow_right₀ (by norm_num) hψ
      _ = (((1 : ℕ) : ℝ) + 1) ^ ψ := by norm_num)) (by positivity)) hs_one

/-- Concrete disproof of `main.tex:1683` (`lemma: limit f(gamma)` Part 2) at `ψ = 2, ξ = 1`:
the limit exists, is strictly below `(exp 1 - 1) / 1`, and is therefore unequal to it. -/
theorem main_tex_1683_limit_disproof_two_one :
    Tendsto (fun ζ ↦ lomaxHypergeom 2 (ζ + 1) 1) (𝓝[>] 0)
        (𝓝 (∑' i : ℕ, (1 / (((i : ℝ) + 1) ^ 2)) * (1 / (i.factorial : ℝ)))) ∧
      (∑' i : ℕ, (1 / (((i : ℝ) + 1) ^ 2)) * (1 / (i.factorial : ℝ))) < (Real.exp 1 - 1) / 1 ∧
      (∑' i : ℕ, (1 / (((i : ℝ) + 1) ^ 2)) * (1 / (i.factorial : ℝ))) ≠ (Real.exp 1 - 1) / 1 := by
  have hlim : Tendsto (fun ζ ↦ lomaxHypergeom 2 (ζ + 1) 1) (𝓝[>] 0)
      (𝓝 (∑' i : ℕ, (1 / (((i : ℝ) + 1) ^ 2)) * (1 / (i.factorial : ℝ)))) := by
    simpa only [one_pow] using tendsto_lomaxHypergeom_succ_nhdsGT_zero 2 1
  have hlt : (∑' i : ℕ, (1 / (((i : ℝ) + 1) ^ 2)) * (1 / (i.factorial : ℝ))) <
      (Real.exp 1 - 1) / 1 := by
    simpa only [one_pow] using main_tex_1683_limit_lt (le_refl 2) one_pos
  exact ⟨hlim, hlt, hlt.ne⟩

/-- Theorem `thm: limit gamma lomax` (`main.tex:1705-1715`): for `0 < α'`,
`lomaxMomentRatio α' γ' → α' ^ 2 / (Real.exp α' - 1)` as `γ' → 0⁺`. -/
theorem tendsto_lomaxMomentRatio_nhdsGT_zero {α' : ℝ} (hα : 0 < α') :
    Tendsto (lomaxMomentRatio α') (𝓝[>] 0) (𝓝 (α' ^ 2 / (Real.exp α' - 1))) := by
  have h1 := tendsto_lomaxHypergeom_nhdsGT_zero (le_refl 1) α'
  have h2 := tendsto_lomaxHypergeom_nhdsGT_zero (by omega : 1 ≤ 2) α'
  have h1s := tendsto_lomaxHypergeom_one_succ_nhdsGT_zero hα.ne'
  have hrat : Tendsto (fun γ' : ℝ ↦ γ' / (γ' + 1)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun γ' : ℝ ↦ γ' / (γ' + 1)) 0 :=
      continuousAt_id.div (continuousAt_id.add continuousAt_const) (by norm_num)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hnum := (tendsto_const_nhds (x := α' ^ 2)).mul ((h1.sub (hrat.mul h1s)).pow 2)
  have hden := ((tendsto_const_nhds (x := Real.exp α')).mul h2).sub (h1.pow 2)
  have hden_ne : Real.exp α' * 1 - 1 ^ 2 ≠ 0 := by nlinarith [Real.one_lt_exp_iff.mpr hα]
  have hlim := hnum.div hden hden_ne
  rw [show (α' ^ 2 * (1 - 0 * ((Real.exp α' - 1) / α')) ^ 2) / (Real.exp α' * 1 - 1 ^ 2) =
      α' ^ 2 / (Real.exp α' - 1) by ring] at hlim
  exact hlim.congr fun γ' ↦ (lomaxMomentRatio_def α' γ').symm

private noncomputable def lomaxInvMom (α' : ℝ) (k : ℕ) (γ : ℝ) : ℝ :=
  ∫ x : ℕ, (1 / ((x : ℝ) + γ)) ^ k ∂poissonMeasure α'.toNNReal

private lemma integrable_lomaxInvMom (α' : ℝ) (k : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    Integrable (fun x : ℕ ↦ (1 / ((x : ℝ) + γ)) ^ k) (poissonMeasure α'.toNNReal) :=
  Integrable.of_bound measurable_from_nat.aestronglyMeasurable ((1 / γ) ^ k)
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le hγ (by linarith)) k)

private lemma poisson_integral_pos_of_nonneg {α' : ℝ} (hα : 0 < α') {f : ℕ → ℝ}
    (hf : Integrable f (poissonMeasure α'.toNNReal)) (hnn : ∀ x : ℕ, 0 ≤ f x)
    {x₀ : ℕ} (hx₀ : 0 < f x₀) :
    0 < ∫ x : ℕ, f x ∂poissonMeasure α'.toNNReal := by
  have hne : poissonMeasure α'.toNNReal {x₀} ≠ 0 := by
    rw [TauCeti.Probability.poissonMeasure_singleton_ne_zero_iff]
    exact Or.inl (Real.toNNReal_pos.mpr hα).ne'
  have hmeas : 0 < (poissonMeasure α'.toNNReal).real {x₀} :=
    ENNReal.toReal_pos hne (measure_ne_top _ _)
  have hs := integral_singleton (μ := poissonMeasure α'.toNNReal) f x₀
  rw [smul_eq_mul] at hs
  exact lt_of_lt_of_le (mul_pos hmeas hx₀)
    (hs ▸ setIntegral_le_integral hf (Filter.Eventually.of_forall hnn))

private lemma lomaxHypergeom_eq_exp_mul_lomaxInvMom (α' : ℝ) (ψ : ℕ) (hα : 0 ≤ α')
    {γ : ℝ} (hγ : 0 < γ) :
    lomaxHypergeom ψ γ α' = Real.exp α' * γ ^ ψ * lomaxInvMom α' ψ γ := by
  have hint := integral_lomaxRatio_poissonMeasure_natCast (α' := α') (γ' := γ) ψ hα hγ
  have hcongr : (fun x₁ : ℕ ↦ (γ / ((x₁ : ℝ) + γ)) ^ (ψ : ℝ)) =
      fun x₁ : ℕ ↦ γ ^ ψ * (1 / ((x₁ : ℝ) + γ)) ^ ψ := funext fun x₁ ↦ by
    rw [Real.rpow_natCast, div_pow, one_div, inv_pow, div_eq_mul_inv]
  rw [hcongr, integral_const_mul] at hint
  have h : Real.exp (-α') * lomaxHypergeom ψ γ α' = γ ^ ψ * lomaxInvMom α' ψ γ := hint.symm
  calc
    lomaxHypergeom ψ γ α' = Real.exp α' * (Real.exp (-α') * lomaxHypergeom ψ γ α') := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ = Real.exp α' * γ ^ ψ * lomaxInvMom α' ψ γ := by rw [h]; ring

private lemma lomax_integral_shift (α' γ : ℝ) (hα : 0 ≤ α') (hγ : 0 < γ) :
    α' * (γ / (γ + 1) * lomaxHypergeom 1 (γ + 1) α') =
      Real.exp α' * γ * (1 - γ * lomaxInvMom α' 1 γ) := by
  have hmul := integral_mul_lomaxRatio_poissonMeasure (α' := α') (γ' := γ) (η' := 1) hα hγ
    zero_le_one
  have hcongr : (fun x₁ : ℕ ↦ (x₁ : ℝ) * (γ / ((x₁ : ℝ) + γ)) ^ (1 : ℝ)) =
      fun x₁ : ℕ ↦ γ * (1 - γ * (1 / ((x₁ : ℝ) + γ)) ^ 1) := funext fun x₁ ↦ by
    rw [Real.rpow_one, pow_one]; field_simp [(by positivity : (x₁ : ℝ) + γ ≠ 0)]; ring
  have hhg1' := lomaxHypergeom_eq_lomaxSeries 1 (by positivity : 0 < γ + 1) α'
  simp only [Nat.cast_one] at hhg1'
  rw [hcongr, integral_const_mul, integral_sub (integrable_const (1 : ℝ))
    ((integrable_lomaxInvMom α' 1 hγ).const_mul γ), integral_const, integral_const_mul,
    measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, Real.rpow_one, ← hhg1'] at hmul
  have hs : γ * (1 - γ * lomaxInvMom α' 1 γ) =
      Real.exp (-α') * (α' * (γ / (γ + 1) * lomaxHypergeom 1 (γ + 1) α')) := by
    change γ * (1 - γ * ∫ x₁ : ℕ, (1 / ((x₁ : ℝ) + γ)) ^ 1 ∂poissonMeasure α'.toNNReal) = _
    linear_combination hmul
  calc
    α' * (γ / (γ + 1) * lomaxHypergeom 1 (γ + 1) α') =
        (Real.exp α' * Real.exp (-α')) *
          (α' * (γ / (γ + 1) * lomaxHypergeom 1 (γ + 1) α')) := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ = Real.exp α' * γ * (1 - γ * lomaxInvMom α' 1 γ) := by rw [mul_assoc, ← hs]; ring

private lemma lomaxMomentRatio_eq_u_sq_div_v {α' γ : ℝ} (hα : 0 < α') (hγ : 0 < γ) :
    lomaxMomentRatio α' γ =
      (1 - (α' + γ) * lomaxInvMom α' 1 γ) ^ 2 /
        (lomaxInvMom α' 2 γ - (lomaxInvMom α' 1 γ) ^ 2) := by
  have h1 := lomaxHypergeom_eq_exp_mul_lomaxInvMom α' 1 hα.le hγ
  have h2 := lomaxHypergeom_eq_exp_mul_lomaxInvMom α' 2 hα.le hγ
  have hshift := lomax_integral_shift α' γ hα.le hγ
  rw [lomaxMomentRatio_def]
  have hnum : α' ^ 2 * (lomaxHypergeom 1 γ α' - γ / (γ + 1) * lomaxHypergeom 1 (γ + 1) α') ^ 2 =
      (Real.exp α' * γ) ^ 2 * (1 - (α' + γ) * lomaxInvMom α' 1 γ) ^ 2 := by
    have hlin : α' * (lomaxHypergeom 1 γ α' - γ / (γ + 1) * lomaxHypergeom 1 (γ + 1) α') =
        Real.exp α' * γ * ((α' + γ) * lomaxInvMom α' 1 γ - 1) := by
      rw [mul_sub, hshift, h1]; simp only [pow_one]; ring
    rw [show α' ^ 2 * (lomaxHypergeom 1 γ α' - γ / (γ + 1) * lomaxHypergeom 1 (γ + 1) α') ^ 2 =
        (α' * (lomaxHypergeom 1 γ α' - γ / (γ + 1) * lomaxHypergeom 1 (γ + 1) α')) ^ 2 by ring,
      hlin]
    ring
  have hden : Real.exp α' * lomaxHypergeom 2 γ α' - (lomaxHypergeom 1 γ α') ^ 2 =
      (Real.exp α' * γ) ^ 2 * (lomaxInvMom α' 2 γ - (lomaxInvMom α' 1 γ) ^ 2) := by
    rw [h1, h2]; simp only [pow_one]; ring
  rw [hnum, hden]; field_simp [(by positivity : Real.exp α' * γ ≠ 0)]

private lemma lomax_u_neg {α' γ : ℝ} (hα : 0 < α') (hγ : 0 < γ) :
    1 - (α' + γ) * lomaxInvMom α' 1 γ < 0 := by
  have hdiff := lomaxSeries_diff_shift_pos zero_lt_one hγ hα.le
  have hhg1 := lomaxHypergeom_eq_lomaxSeries 1 hγ α'
  have hhg2 := lomaxHypergeom_eq_lomaxSeries 1 (by positivity : 0 < γ + 1) α'
  simp only [Nat.cast_one] at hhg1 hhg2
  rw [Real.rpow_one, ← hhg1, ← hhg2] at hdiff
  have h1 := lomaxHypergeom_eq_exp_mul_lomaxInvMom α' 1 hα.le hγ
  have hshift := lomax_integral_shift α' γ hα.le hγ
  have hpos : 0 < Real.exp α' * γ * ((α' + γ) * lomaxInvMom α' 1 γ - 1) := by
    have heq : Real.exp α' * γ * ((α' + γ) * lomaxInvMom α' 1 γ - 1) =
        α' * (lomaxHypergeom 1 γ α' - γ / (γ + 1) * lomaxHypergeom 1 (γ + 1) α') := by
      rw [mul_sub, h1] at *; simp only [pow_one] at *; linarith
    rw [heq]; exact mul_pos hα hdiff
  linarith [(mul_pos_iff_of_pos_left (mul_pos (Real.exp_pos α') hγ)).mp hpos]

private lemma integrable_lomaxInvMom_poly (α' : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (cₘ c₀ c₁ c₂ c₃ : ℝ) :
    Integrable (fun x : ℕ ↦ cₘ * ((x : ℝ) + γ) + c₀ + c₁ * (1 / ((x : ℝ) + γ)) ^ 1 +
        c₂ * (1 / ((x : ℝ) + γ)) ^ 2 + c₃ * (1 / ((x : ℝ) + γ)) ^ 3)
      (poissonMeasure α'.toNNReal) := by
  have hx : Integrable (fun x : ℕ ↦ (x : ℝ)) (poissonMeasure α'.toNNReal) := by
    simpa only [Real.rpow_one] using
      TauCeti.Probability.integrable_natCast_rpow_poissonMeasure α'.toNNReal zero_le_one
  exact ((((hx.add (integrable_const γ)).const_mul cₘ).add (integrable_const c₀)).add
    ((integrable_lomaxInvMom α' 1 hγ).const_mul c₁)).add
    ((integrable_lomaxInvMom α' 2 hγ).const_mul c₂) |>.add
    ((integrable_lomaxInvMom α' 3 hγ).const_mul c₃)

private lemma integral_lomaxInvMom_poly {α' : ℝ} (hα : 0 < α') {γ : ℝ} (hγ : 0 < γ)
    (cₘ c₀ c₁ c₂ c₃ : ℝ) :
    ∫ x : ℕ, (cₘ * ((x : ℝ) + γ) + c₀ + c₁ * (1 / ((x : ℝ) + γ)) ^ 1 +
        c₂ * (1 / ((x : ℝ) + γ)) ^ 2 + c₃ * (1 / ((x : ℝ) + γ)) ^ 3)
      ∂poissonMeasure α'.toNNReal =
      cₘ * (α' + γ) + c₀ + c₁ * lomaxInvMom α' 1 γ +
        c₂ * lomaxInvMom α' 2 γ + c₃ * lomaxInvMom α' 3 γ := by
  let μ₀ := poissonMeasure α'.toNNReal
  have hx : Integrable (fun x : ℕ ↦ (x : ℝ)) μ₀ := by
    simpa only [Real.rpow_one] using
      TauCeti.Probability.integrable_natCast_rpow_poissonMeasure α'.toNNReal zero_le_one
  have hm : ∫ x : ℕ, ((x : ℝ) + γ) ∂μ₀ = α' + γ := by
    have ha : ∫ x : ℕ, ((x : ℝ) + γ) ∂μ₀ = (∫ x : ℕ, (x : ℝ) ∂μ₀) + ∫ _ : ℕ, γ ∂μ₀ :=
      integral_add hx (integrable_const γ)
    rw [ha, TauCeti.Probability.integral_natCast_poissonMeasure,
      Real.coe_toNNReal _ hα.le, integral_const, measureReal_def, measure_univ,
      ENNReal.toReal_one, one_smul]
  have i₀ : Integrable (fun x : ℕ ↦ cₘ * ((x : ℝ) + γ) + c₀) μ₀ :=
    ((hx.add (integrable_const γ)).const_mul cₘ).add (integrable_const c₀)
  have i₁ := (integrable_lomaxInvMom α' 1 hγ).const_mul c₁
  have i₂ := (integrable_lomaxInvMom α' 2 hγ).const_mul c₂
  have i₃ := (integrable_lomaxInvMom α' 3 hγ).const_mul c₃
  have hsplit3 : ∫ x : ℕ, (cₘ * ((x : ℝ) + γ) + c₀ + c₁ * (1 / ((x : ℝ) + γ)) ^ 1 +
      c₂ * (1 / ((x : ℝ) + γ)) ^ 2 + c₃ * (1 / ((x : ℝ) + γ)) ^ 3) ∂μ₀ =
      (∫ x : ℕ, (cₘ * ((x : ℝ) + γ) + c₀ + c₁ * (1 / ((x : ℝ) + γ)) ^ 1 +
        c₂ * (1 / ((x : ℝ) + γ)) ^ 2) ∂μ₀) +
        ∫ x : ℕ, c₃ * (1 / ((x : ℝ) + γ)) ^ 3 ∂μ₀ :=
    integral_add ((i₀.add i₁).add i₂) i₃
  have hsplit2 : ∫ x : ℕ, (cₘ * ((x : ℝ) + γ) + c₀ + c₁ * (1 / ((x : ℝ) + γ)) ^ 1 +
      c₂ * (1 / ((x : ℝ) + γ)) ^ 2) ∂μ₀ =
      (∫ x : ℕ, (cₘ * ((x : ℝ) + γ) + c₀ + c₁ * (1 / ((x : ℝ) + γ)) ^ 1) ∂μ₀) +
        ∫ x : ℕ, c₂ * (1 / ((x : ℝ) + γ)) ^ 2 ∂μ₀ :=
    integral_add (i₀.add i₁) i₂
  have hsplit1 : ∫ x : ℕ, (cₘ * ((x : ℝ) + γ) + c₀ + c₁ * (1 / ((x : ℝ) + γ)) ^ 1) ∂μ₀ =
      (∫ x : ℕ, (cₘ * ((x : ℝ) + γ) + c₀) ∂μ₀) +
        ∫ x : ℕ, c₁ * (1 / ((x : ℝ) + γ)) ^ 1 ∂μ₀ :=
    integral_add i₀ i₁
  have hsplit0 : ∫ x : ℕ, (cₘ * ((x : ℝ) + γ) + c₀) ∂μ₀ =
      (∫ x : ℕ, cₘ * ((x : ℝ) + γ) ∂μ₀) + ∫ _ : ℕ, c₀ ∂μ₀ :=
    integral_add ((hx.add (integrable_const γ)).const_mul cₘ) (integrable_const c₀)
  change ∫ x : ℕ, _ ∂μ₀ = _
  rw [hsplit3, hsplit2, hsplit1, hsplit0, integral_const_mul, hm, integral_const,
    measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
    integral_const_mul, integral_const_mul, integral_const_mul]
  rfl

private lemma lomax_v_pos {α' γ : ℝ} (hα : 0 < α') (hγ : 0 < γ) :
    0 < lomaxInvMom α' 2 γ - (lomaxInvMom α' 1 γ) ^ 2 := by
  let m₁ := lomaxInvMom α' 1 γ
  have hcongr : (fun x : ℕ ↦ (1 / ((x : ℝ) + γ) - m₁) ^ 2) =
      fun x : ℕ ↦ 0 * ((x : ℝ) + γ) + m₁ ^ 2 + (-2 * m₁) * (1 / ((x : ℝ) + γ)) ^ 1 +
        1 * (1 / ((x : ℝ) + γ)) ^ 2 + 0 * (1 / ((x : ℝ) + γ)) ^ 3 := funext fun x ↦ by ring
  have hint_eq : Integrable (fun x : ℕ ↦ (1 / ((x : ℝ) + γ) - m₁) ^ 2)
      (poissonMeasure α'.toNNReal) :=
    hcongr ▸ integrable_lomaxInvMom_poly α' hγ _ _ _ _ _
  have hint_pos : 0 < ∫ x : ℕ, (1 / ((x : ℝ) + γ) - m₁) ^ 2 ∂poissonMeasure α'.toNNReal := by
    have h01 : 1 / ((0 : ℝ) + γ) ≠ 1 / ((1 : ℝ) + γ) := by
      intro h; field_simp [hγ.ne', (by positivity : 1 + γ ≠ 0)] at h; linarith
    by_cases h0 : 1 / ((0 : ℕ) + γ) = m₁
    · exact poisson_integral_pos_of_nonneg hα hint_eq (fun _ ↦ sq_nonneg _) (x₀ := 1)
        (sq_pos_of_ne_zero (sub_ne_zero.mpr (fun h1 ↦ h01 (by simpa using h0.trans h1.symm))))
    · exact poisson_integral_pos_of_nonneg hα hint_eq (fun _ ↦ sq_nonneg _) (x₀ := 0)
        (sq_pos_of_ne_zero (sub_ne_zero.mpr h0))
  rw [hcongr, integral_lomaxInvMom_poly hα hγ] at hint_pos; linarith

private lemma lomax_m1_mul_m3_sub_m2_sq_pos {α' γ : ℝ} (hα : 0 < α') (hγ : 0 < γ) :
    0 < lomaxInvMom α' 1 γ * lomaxInvMom α' 3 γ - (lomaxInvMom α' 2 γ) ^ 2 := by
  let m₁ := lomaxInvMom α' 1 γ; let m₂ := lomaxInvMom α' 2 γ
  have hm₁_pos : 0 < m₁ := poisson_integral_pos_of_nonneg hα (integrable_lomaxInvMom α' 1 hγ)
    (fun _ ↦ by positivity) (x₀ := 0) (by positivity)
  have hcongr : (fun x : ℕ ↦ (1 / ((x : ℝ) + γ)) * (m₁ * (1 / ((x : ℝ) + γ)) - m₂) ^ 2) =
      fun x : ℕ ↦ 0 * ((x : ℝ) + γ) + 0 + m₂ ^ 2 * (1 / ((x : ℝ) + γ)) ^ 1 +
        (-2 * m₁ * m₂) * (1 / ((x : ℝ) + γ)) ^ 2 + m₁ ^ 2 * (1 / ((x : ℝ) + γ)) ^ 3 :=
    funext fun x ↦ by ring
  have hint_eq : Integrable (fun x : ℕ ↦ (1 / ((x : ℝ) + γ)) * (m₁ * (1 / ((x : ℝ) + γ)) - m₂) ^ 2)
      (poissonMeasure α'.toNNReal) :=
    hcongr ▸ integrable_lomaxInvMom_poly α' hγ _ _ _ _ _
  have hint_pos : 0 < ∫ x : ℕ, (1 / ((x : ℝ) + γ)) * (m₁ * (1 / ((x : ℝ) + γ)) - m₂) ^ 2
      ∂poissonMeasure α'.toNNReal := by
    have h01 : 1 / ((0 : ℝ) + γ) ≠ 1 / ((1 : ℝ) + γ) := by
      intro h; field_simp [hγ.ne', (by positivity : 1 + γ ≠ 0)] at h; linarith
    by_cases h0 : m₁ * (1 / ((0 : ℝ) + γ)) = m₂
    · exact poisson_integral_pos_of_nonneg hα hint_eq
        (fun _ ↦ mul_nonneg (by positivity) (sq_nonneg _)) (x₀ := 1)
        (mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr fun h1 ↦
          h01 (mul_left_cancel₀ hm₁_pos.ne' (h0.trans (by simpa using h1.symm))))))
    · exact poisson_integral_pos_of_nonneg hα hint_eq
        (fun _ ↦ mul_nonneg (by positivity) (sq_nonneg _)) (x₀ := 0)
        (mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr (by simpa using h0))))
  rw [hcongr, integral_lomaxInvMom_poly hα hγ] at hint_pos
  have heq : m₁ * (m₁ * lomaxInvMom α' 3 γ - m₂ ^ 2) = 0 * (α' + γ) + 0 + m₂ ^ 2 * m₁ +
      (-2 * m₁ * m₂) * m₂ + m₁ ^ 2 * lomaxInvMom α' 3 γ := by ring
  rw [← heq] at hint_pos
  exact (mul_pos_iff_of_pos_left hm₁_pos).mp hint_pos

private lemma lomax_det3_pos {α' γ : ℝ} (hα : 0 < α') (hγ : 0 < γ) :
    0 < (α' + γ) * (lomaxInvMom α' 1 γ * lomaxInvMom α' 3 γ - (lomaxInvMom α' 2 γ) ^ 2) -
        (lomaxInvMom α' 3 γ - lomaxInvMom α' 1 γ * lomaxInvMom α' 2 γ) +
        lomaxInvMom α' 1 γ * (lomaxInvMom α' 2 γ - (lomaxInvMom α' 1 γ) ^ 2) := by
  let R : ℕ → ℝ := fun x ↦ 1 / ((x : ℝ) + γ)
  let m₁ := lomaxInvMom α' 1 γ; let m₂ := lomaxInvMom α' 2 γ; let m₃ := lomaxInvMom α' 3 γ
  let A := m₁ * m₃ - m₂ ^ 2; let b := m₃ - m₁ * m₂; let V := m₂ - m₁ ^ 2
  have hA : 0 < A := lomax_m1_mul_m3_sub_m2_sq_pos hα hγ
  have hV : 0 < V := lomax_v_pos hα hγ
  have hcongr : (fun x : ℕ ↦ ((x : ℝ) + γ) * (A - b * R x + V * R x ^ 2) ^ 2) =
      fun x : ℕ ↦ A ^ 2 * ((x : ℝ) + γ) + (-2 * A * b) +
        (b ^ 2 + 2 * A * V) * (1 / ((x : ℝ) + γ)) ^ 1 + (-2 * b * V) * (1 / ((x : ℝ) + γ)) ^ 2 +
        V ^ 2 * (1 / ((x : ℝ) + γ)) ^ 3 := funext fun x ↦ by
    have hmul1 : ((x : ℝ) + γ) * R x = 1 := mul_one_div_cancel (by positivity)
    calc
      ((x : ℝ) + γ) * (A - b * R x + V * R x ^ 2) ^ 2 =
          A ^ 2 * ((x : ℝ) + γ) - 2 * A * b * (((x : ℝ) + γ) * R x) +
            (b ^ 2 + 2 * A * V) * (((x : ℝ) + γ) * R x) * R x -
            2 * b * V * (((x : ℝ) + γ) * R x) * R x ^ 2 +
            V ^ 2 * (((x : ℝ) + γ) * R x) * R x ^ 3 := by ring
      _ = _ := by rw [hmul1]; simp only [R, pow_one]; ring
  have hR_anti : R 2 < R 1 ∧ R 1 < R 0 :=
    ⟨one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith),
      one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)⟩
  have hpos_pt : ∃ x₀ : ℕ, 0 < ((x₀ : ℝ) + γ) * (A - b * R x₀ + V * R x₀ ^ 2) ^ 2 := by
    by_contra hall; push Not at hall
    have hz : ∀ x : ℕ, A - b * R x + V * R x ^ 2 = 0 := fun x ↦ by
      rcases mul_eq_zero.mp (le_antisymm (hall x) (mul_nonneg (by positivity) (sq_nonneg _))) with
        h | h
      · linarith [(by positivity : (0 : ℝ) < (x : ℝ) + γ)]
      · exact sq_eq_zero_iff.mp h
    have hvand : -(V * (R 0 - R 1) * (R 1 - R 2) * (R 2 - R 0)) =
        (R 1 - R 2) * (A - b * R 0 + V * R 0 ^ 2) + (R 2 - R 0) * (A - b * R 1 + V * R 1 ^ 2) +
          (R 0 - R 1) * (A - b * R 2 + V * R 2 ^ 2) := by ring
    rw [hz 0, hz 1, hz 2] at hvand; simp only [mul_zero, add_zero] at hvand
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero hV.ne'
      (sub_ne_zero.mpr hR_anti.2.ne')) (sub_ne_zero.mpr hR_anti.1.ne'))
      (sub_ne_zero.mpr (hR_anti.1.trans hR_anti.2).ne)) hvand
  rcases hpos_pt with ⟨x₀, hx₀⟩
  have hint_eq : Integrable (fun x : ℕ ↦ ((x : ℝ) + γ) * (A - b * R x + V * R x ^ 2) ^ 2)
      (poissonMeasure α'.toNNReal) := by
    rw [hcongr]; exact integrable_lomaxInvMom_poly α' hγ _ _ _ _ _
  have hint_pos := poisson_integral_pos_of_nonneg hα hint_eq
    (fun _ ↦ mul_nonneg (by positivity) (sq_nonneg _)) hx₀
  rw [hcongr, integral_lomaxInvMom_poly hα hγ] at hint_pos
  have heq : A * ((α' + γ) * A - b + m₁ * V) = A ^ 2 * (α' + γ) + (-2 * A * b) +
      (b ^ 2 + 2 * A * V) * lomaxInvMom α' 1 γ + (-2 * b * V) * lomaxInvMom α' 2 γ +
      V ^ 2 * lomaxInvMom α' 3 γ := by dsimp [A, b, V, m₁, m₂, m₃]; ring
  rw [← heq] at hint_pos
  exact (mul_pos_iff_of_pos_left hA).mp hint_pos

private lemma hasDerivAt_lomaxInvMom (α' : ℝ) (k : ℕ) {γ₀ : ℝ} (hγ₀ : 0 < γ₀) :
    HasDerivAt (lomaxInvMom α' k) (-(k : ℝ) * lomaxInvMom α' (k + 1) γ₀) γ₀ := by
  let μ₀ := poissonMeasure α'.toNNReal
  let F : ℝ → ℕ → ℝ := fun γ x ↦ (1 / ((x : ℝ) + γ)) ^ k
  let F' : ℝ → ℕ → ℝ := fun γ x ↦ -(k : ℝ) * (1 / ((x : ℝ) + γ)) ^ (k + 1)
  have h_bound : ∀ᵐ x ∂μ₀, ∀ γ ∈ Metric.ball γ₀ (γ₀ / 2),
      ‖F' γ x‖ ≤ (k : ℝ) * (2 / γ₀) ^ (k + 1) := Filter.Eventually.of_forall fun x γ hγ ↦ by
    have hγ_pos : γ₀ / 2 < γ := by
      have := Metric.mem_ball.mp hγ; rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).1]
    have hγ_pos' : 0 < γ := by linarith
    have hinv : 1 / ((x : ℝ) + γ) ≤ 2 / γ₀ := by
      rw [show (2 : ℝ) / γ₀ = 1 / (γ₀ / 2) by field_simp [hγ₀.ne']]
      exact one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) x])
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg k),
      abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hinv (k + 1))
      (Nat.cast_nonneg k)
  have h_diff : ∀ᵐ x ∂μ₀, ∀ γ ∈ Metric.ball γ₀ (γ₀ / 2),
      HasDerivAt (fun t ↦ F t x) (F' γ x) γ := Filter.Eventually.of_forall fun x γ hγ ↦ by
    have hγ_pos : γ₀ / 2 < γ := by
      have := Metric.mem_ball.mp hγ; rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).1]
    have hpos : (x : ℝ) + γ ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) x]
    have h1 : HasDerivAt (fun t : ℝ ↦ (x : ℝ) + t) 1 γ := (hasDerivAt_id γ).const_add (x : ℝ)
    have h2 : HasDerivAt (fun t : ℝ ↦ 1 / ((x : ℝ) + t)) (-1 / ((x : ℝ) + γ) ^ 2) γ :=
      ((h1.inv hpos).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ one_div ((x : ℝ) + t))).congr_deriv (by ring)
    refine (h2.pow k).congr_deriv ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [F']
    · have hk1 : k - 1 + 2 = k + 1 := by omega
      simp only [F', one_div, inv_pow, neg_div]
      rw [← inv_pow ((x : ℝ) + γ) (k - 1), ← inv_pow ((x : ℝ) + γ) 2]
      calc
        (k : ℝ) * ((x : ℝ) + γ)⁻¹ ^ (k - 1) * -((x : ℝ) + γ)⁻¹ ^ 2 =
            -((k : ℝ) * (((x : ℝ) + γ)⁻¹ ^ (k - 1) * ((x : ℝ) + γ)⁻¹ ^ 2)) := by ring
        _ = -(k : ℝ) * (((x : ℝ) + γ) ^ (k + 1))⁻¹ := by
          rw [← pow_add, hk1, inv_pow]; ring
  have hder := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds γ₀ (by linarith))
    (Filter.Eventually.of_forall fun _ ↦ measurable_from_nat.aestronglyMeasurable)
    (integrable_lomaxInvMom α' k hγ₀) measurable_from_nat.aestronglyMeasurable
    h_bound (integrable_const _) h_diff
  change HasDerivAt (lomaxInvMom α' k) (-(k : ℝ) * ∫ x : ℕ, (1 / ((x : ℝ) + γ₀)) ^ (k + 1) ∂μ₀) γ₀
  rw [← integral_const_mul]
  exact hder.2

private lemma hasDerivAt_lomaxMomentRatio {α' γ : ℝ} (hα : 0 < α') (hγ : 0 < γ) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt (lomaxMomentRatio α') d γ := by
  let m₁ := lomaxInvMom α' 1; let m₂ := lomaxInvMom α' 2; let m₃ := lomaxInvMom α' 3
  have hm₁ : HasDerivAt m₁ (-m₂ γ) γ := by
    simpa only [Nat.cast_one, neg_one_mul] using hasDerivAt_lomaxInvMom α' 1 hγ
  have hm₂ : HasDerivAt m₂ (-2 * m₃ γ) γ := by
    simpa only [Nat.cast_ofNat] using (hasDerivAt_lomaxInvMom α' 2 hγ).congr_deriv (by ring)
  let U : ℝ → ℝ := fun t ↦ 1 - (α' + t) * m₁ t
  let V : ℝ → ℝ := fun t ↦ m₂ t - (m₁ t) ^ 2
  have hU : HasDerivAt U ((α' + γ) * m₂ γ - m₁ γ) γ := by
    have hlin : HasDerivAt (fun t : ℝ ↦ α' + t) 1 γ :=
      ((hasDerivAt_id γ).const_add α').congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    exact ((hasDerivAt_const γ 1).sub (hlin.mul hm₁)).congr_deriv (by ring)
  have hV : HasDerivAt V (2 * (m₁ γ * m₂ γ - m₃ γ)) γ := (hm₂.sub (hm₁.pow 2)).congr_deriv (by ring)
  have hV_pos : 0 < V γ := lomax_v_pos hα hγ
  have hU_neg : U γ < 0 := lomax_u_neg hα hγ
  have hQ : HasDerivAt (fun t ↦ U t ^ 2 / V t)
      ((2 * U γ * ((α' + γ) * m₂ γ - m₁ γ) * V γ -
        U γ ^ 2 * (2 * (m₁ γ * m₂ γ - m₃ γ))) / V γ ^ 2) γ :=
    (((hU.pow 2).div hV hV_pos.ne').congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by norm_num)
  have hcongr : (fun t ↦ U t ^ 2 / V t) =ᶠ[𝓝 γ] lomaxMomentRatio α' := by
    filter_upwards [Ioi_mem_nhds hγ] with t (ht : 0 < t)
    exact (lomaxMomentRatio_eq_u_sq_div_v hα ht).symm
  let det3 := (α' + γ) * (m₁ γ * m₃ γ - (m₂ γ) ^ 2) - (m₃ γ - m₁ γ * m₂ γ) +
    m₁ γ * (m₂ γ - (m₁ γ) ^ 2)
  have hd_eq : (2 * U γ * ((α' + γ) * m₂ γ - m₁ γ) * V γ -
      U γ ^ 2 * (2 * (m₁ γ * m₂ γ - m₃ γ))) / V γ ^ 2 = (-2 * U γ / V γ ^ 2) * det3 := by
    dsimp [U, V, det3]; ring
  exact ⟨(-2 * U γ / V γ ^ 2) * det3, mul_pos (div_pos (by linarith) (sq_pos_of_pos hV_pos))
    (lomax_det3_pos hα hγ), hd_eq ▸ hQ.congr_of_eventuallyEq hcongr.symm⟩

/-- Continuity of `lomaxMomentRatio α'` on `(0, ∞)` for `0 < α'`. -/
theorem continuousOn_lomaxMomentRatio {α' : ℝ} (hα : 0 < α') :
    ContinuousOn (lomaxMomentRatio α') (Set.Ioi 0) := fun _ hγ ↦
  (hasDerivAt_lomaxMomentRatio hα hγ).choose_spec.2.continuousAt.continuousWithinAt

/-- Theorem `thm: f(gamma') strict inc` (`main.tex:1659-1678`): for `0 < α'`,
`lomaxMomentRatio α'` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_lomaxMomentRatio {α' : ℝ} (hα : 0 < α') :
    StrictMonoOn (lomaxMomentRatio α') (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (continuousOn_lomaxMomentRatio hα) fun γ hγ ↦ ?_
  rw [interior_Ioi] at hγ
  obtain ⟨d, _, hd⟩ := hasDerivAt_lomaxMomentRatio hα hγ; rwa [hd.deriv]

/-- Upper limit (`main.tex:803`): for `0 < α'`, `lomaxMomentRatio α' γ' → α'` as `γ' → ∞`. -/
theorem tendsto_lomaxMomentRatio_atTop {α' : ℝ} (hα : 0 < α') :
    Tendsto (lomaxMomentRatio α') atTop (𝓝 α') := by
  let μ₀ := poissonMeasure α'.toNNReal
  have hev : lomaxMomentRatio α' =ᶠ[atTop] fun γ : ℝ ↦
      (γ ^ 2 * (1 - (α' + γ) * lomaxInvMom α' 1 γ)) ^ 2 /
        (γ ^ 4 * (lomaxInvMom α' 2 γ - (lomaxInvMom α' 1 γ) ^ 2)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ (hγ : 0 < γ)
    rw [lomaxMomentRatio_eq_u_sq_div_v hα hγ]; field_simp [hγ.ne']
  refine Tendsto.congr' hev.symm ?_
  have hx1_int : Integrable (fun x : ℕ ↦ (x : ℝ)) μ₀ := by
    simpa only [Real.rpow_one] using
      TauCeti.Probability.integrable_natCast_rpow_poissonMeasure α'.toNNReal zero_le_one
  have hx2_int : Integrable (fun x : ℕ ↦ (x : ℝ) ^ 2) μ₀ := by
    simpa only [Real.rpow_two] using
      TauCeti.Probability.integrable_natCast_rpow_poissonMeasure α'.toNNReal zero_le_two
  have hex1 : ∫ x : ℕ, (x : ℝ) ∂μ₀ = α' := by
    rw [TauCeti.Probability.integral_natCast_poissonMeasure, Real.coe_toNNReal _ hα.le]
  have hex2 : ∫ x : ℕ, (x : ℝ) ^ 2 ∂μ₀ = α' + α' ^ 2 := by
    have hv := TauCeti.Probability.variance_natCast_poissonMeasure α'.toNNReal
    rw [variance_eq_sub ((memLp_two_iff_integrable_sq
      measurable_from_nat.aestronglyMeasurable).mpr hx2_int)] at hv
    simp only [Pi.pow_apply, Real.coe_toNNReal _ hα.le] at hv
    change (∫ x : ℕ, (x : ℝ) ^ 2 ∂μ₀) - (∫ x : ℕ, (x : ℝ) ∂μ₀) ^ 2 = α' at hv
    rw [hex1] at hv; linarith
  let g : ℝ → ℕ → ℝ := fun γ x ↦ (x : ℝ) * (γ / ((x : ℝ) + γ))
  have hg_le : ∀ γ : ℝ, 0 < γ → ∀ x : ℕ, 0 ≤ g γ x ∧ g γ x ≤ (x : ℝ) := fun γ hγ x ↦
    ⟨mul_nonneg (Nat.cast_nonneg _) (by positivity), mul_le_of_le_one_right (Nat.cast_nonneg _)
      ((div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) x]))⟩
  have hg_int : ∀ γ : ℝ, 0 < γ → Integrable (g γ) μ₀ := fun γ hγ ↦
    hx1_int.mono' measurable_from_nat.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (hg_le γ hγ x).1]; exact (hg_le γ hγ x).2)
  have hg2_int : ∀ γ : ℝ, 0 < γ → Integrable (fun x : ℕ ↦ (g γ x) ^ 2) μ₀ := fun γ hγ ↦
    hx2_int.mono' measurable_from_nat.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact sq_le_sq' (by linarith [(hg_le γ hγ x).1]) (hg_le γ hγ x).2)
  have hconst_eq : ∀ c : ℝ, ∫ _ : ℕ, c ∂μ₀ = c := fun c ↦ by
    rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  have hu_eq : ∀ᶠ γ in atTop, γ ^ 2 * (1 - (α' + γ) * lomaxInvMom α' 1 γ) =
      -∫ x : ℕ, ((x : ℝ) - α') * g γ x ∂μ₀ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ (hγ : 0 < γ)
    have hcongr : (fun x : ℕ ↦ 1 - (α' + γ) * (1 / ((x : ℝ) + γ)) ^ 1) =
        fun x : ℕ ↦ ((x : ℝ) - α') / γ - (1 / γ ^ 2) * (((x : ℝ) - α') * g γ x) :=
      funext fun x ↦ by
        simp only [g, pow_one]; field_simp [(by positivity : (x : ℝ) + γ ≠ 0), hγ.ne']; ring
    have hint_g : Integrable (fun x : ℕ ↦ ((x : ℝ) - α') * g γ x) μ₀ := by
      have hsub : (fun x : ℕ ↦ ((x : ℝ) - α') * g γ x) =
          fun x : ℕ ↦ (x : ℝ) ^ 2 * (γ / ((x : ℝ) + γ)) - α' * g γ x :=
        funext fun x ↦ by simp [g]; ring
      rw [hsub]
      exact (hx2_int.mono' measurable_from_nat.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (by positivity))]
          exact mul_le_of_le_one_right (sq_nonneg _) ((div_le_one (by positivity)).mpr
            (by linarith [Nat.cast_nonneg (α := ℝ) x])))).sub ((hg_int γ hγ).const_mul α')
    have h0 : ∫ x : ℕ, ((x : ℝ) - α') / γ ∂μ₀ = 0 := by
      have hsub0 : ∫ x : ℕ, ((x : ℝ) - α') ∂μ₀ =
          (∫ x : ℕ, (x : ℝ) ∂μ₀) - ∫ _ : ℕ, α' ∂μ₀ :=
        integral_sub hx1_int (integrable_const α')
      rw [integral_div, hsub0, hex1, hconst_eq α', sub_self, zero_div]
    have h1 : 1 - (α' + γ) * lomaxInvMom α' 1 γ =
        ∫ x : ℕ, (1 - (α' + γ) * (1 / ((x : ℝ) + γ)) ^ 1) ∂μ₀ := by
      have hsub1 : ∫ x : ℕ, (1 - (α' + γ) * (1 / ((x : ℝ) + γ)) ^ 1) ∂μ₀ =
          (∫ _ : ℕ, (1 : ℝ) ∂μ₀) - ∫ x : ℕ, (α' + γ) * (1 / ((x : ℝ) + γ)) ^ 1 ∂μ₀ :=
        integral_sub (integrable_const 1) ((integrable_lomaxInvMom α' 1 hγ).const_mul _)
      change 1 - (α' + γ) * ∫ x : ℕ, (1 / ((x : ℝ) + γ)) ^ 1 ∂μ₀ = _
      rw [hsub1, hconst_eq 1, integral_const_mul]
    have hsub2 : ∫ x : ℕ, (((x : ℝ) - α') / γ - (1 / γ ^ 2) * (((x : ℝ) - α') * g γ x)) ∂μ₀ =
        (∫ x : ℕ, ((x : ℝ) - α') / γ ∂μ₀) -
          ∫ x : ℕ, (1 / γ ^ 2) * (((x : ℝ) - α') * g γ x) ∂μ₀ :=
      integral_sub ((hx1_int.sub (integrable_const α')).div_const γ) (hint_g.const_mul _)
    rw [h1, hcongr, hsub2, h0, zero_sub, integral_const_mul]
    field_simp [hγ.ne']
  have hv_eq : ∀ᶠ γ in atTop, γ ^ 4 * (lomaxInvMom α' 2 γ - (lomaxInvMom α' 1 γ) ^ 2) =
      (∫ x : ℕ, (g γ x) ^ 2 ∂μ₀) - (∫ x : ℕ, g γ x ∂μ₀) ^ 2 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ (hγ : 0 < γ)
    have h1_eq' : lomaxInvMom α' 1 γ = 1 / γ - (1 / γ ^ 2) * ∫ x : ℕ, g γ x ∂μ₀ := by
      have hfun : (fun x : ℕ ↦ (1 / ((x : ℝ) + γ)) ^ 1) =
          fun x : ℕ ↦ 1 / γ - (1 / γ ^ 2) * g γ x := funext fun x ↦ by
        simp only [g, pow_one]; field_simp [(by positivity : (x : ℝ) + γ ≠ 0), hγ.ne']; ring
      have hsub1 : ∫ x : ℕ, (1 / γ - (1 / γ ^ 2) * g γ x) ∂μ₀ =
          (∫ _ : ℕ, 1 / γ ∂μ₀) - ∫ x : ℕ, (1 / γ ^ 2) * g γ x ∂μ₀ :=
        integral_sub (integrable_const _) ((hg_int γ hγ).const_mul _)
      change ∫ x : ℕ, (1 / ((x : ℝ) + γ)) ^ 1 ∂μ₀ = _
      rw [hfun, hsub1, hconst_eq (1 / γ), integral_const_mul]
    have h2_eq' : lomaxInvMom α' 2 γ = 1 / γ ^ 2 - (2 / γ ^ 3) * (∫ x : ℕ, g γ x ∂μ₀) +
        (1 / γ ^ 4) * ∫ x : ℕ, (g γ x) ^ 2 ∂μ₀ := by
      have hfun : (fun x : ℕ ↦ (1 / ((x : ℝ) + γ)) ^ 2) =
          fun x : ℕ ↦ (1 / γ ^ 2 - (2 / γ ^ 3) * g γ x) + (1 / γ ^ 4) * (g γ x) ^ 2 :=
        funext fun x ↦ by
          simp only [g]; field_simp [(by positivity : (x : ℝ) + γ ≠ 0), hγ.ne']; ring
      have hadd2 : ∫ x : ℕ, ((1 / γ ^ 2 - (2 / γ ^ 3) * g γ x) + (1 / γ ^ 4) * (g γ x) ^ 2) ∂μ₀ =
          (∫ x : ℕ, (1 / γ ^ 2 - (2 / γ ^ 3) * g γ x) ∂μ₀) +
            ∫ x : ℕ, (1 / γ ^ 4) * (g γ x) ^ 2 ∂μ₀ :=
        integral_add ((integrable_const _).sub ((hg_int γ hγ).const_mul _))
          ((hg2_int γ hγ).const_mul _)
      have hsub2 : ∫ x : ℕ, (1 / γ ^ 2 - (2 / γ ^ 3) * g γ x) ∂μ₀ =
          (∫ _ : ℕ, 1 / γ ^ 2 ∂μ₀) - ∫ x : ℕ, (2 / γ ^ 3) * g γ x ∂μ₀ :=
        integral_sub (integrable_const _) ((hg_int γ hγ).const_mul _)
      change ∫ x : ℕ, (1 / ((x : ℝ) + γ)) ^ 2 ∂μ₀ = _
      rw [hfun, hadd2, hsub2, hconst_eq (1 / γ ^ 2), integral_const_mul, integral_const_mul]
    rw [h1_eq', h2_eq']; field_simp [hγ.ne']; ring
  have hrat_lim : ∀ x : ℕ, Tendsto (fun γ : ℝ ↦ γ / ((x : ℝ) + γ)) atTop (𝓝 1) := fun x ↦ by
    have hdiv : Tendsto (fun γ : ℝ ↦ (x : ℝ) / γ + 1) atTop (𝓝 (0 + 1)) :=
      (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
    have hdiv' : Tendsto (fun γ : ℝ ↦ 1 / ((x : ℝ) / γ + 1)) atTop (𝓝 (1 / (0 + 1))) :=
      tendsto_const_nhds.div hdiv (by norm_num)
    rw [zero_add, div_one] at hdiv'
    refine hdiv'.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ (hγ : 0 < γ)
    field_simp [(by positivity : (x : ℝ) + γ ≠ 0), hγ.ne']
  have hg_lim : Tendsto (fun γ : ℝ ↦ ∫ x : ℕ, g γ x ∂μ₀) atTop (𝓝 α') := by
    rw [← hex1]
    refine tendsto_integral_filter_of_dominated_convergence (F := fun γ x ↦ g γ x)
      (fun x : ℕ ↦ (x : ℝ))
      (Filter.Eventually.of_forall fun _ ↦ measurable_from_nat.aestronglyMeasurable)
      ?_ hx1_int
      (Filter.Eventually.of_forall fun x ↦ by simpa [g] using tendsto_const_nhds.mul (hrat_lim x))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
    filter_upwards with x
    rw [Real.norm_of_nonneg (hg_le γ hγ x).1]; exact (hg_le γ hγ x).2
  have hg2_lim : Tendsto (fun γ : ℝ ↦ ∫ x : ℕ, (g γ x) ^ 2 ∂μ₀) atTop (𝓝 (α' + α' ^ 2)) := by
    rw [← hex2]
    refine tendsto_integral_filter_of_dominated_convergence (F := fun γ x ↦ (g γ x) ^ 2)
      (fun x : ℕ ↦ (x : ℝ) ^ 2)
      (Filter.Eventually.of_forall fun _ ↦ measurable_from_nat.aestronglyMeasurable)
      ?_ hx2_int
      (Filter.Eventually.of_forall fun x ↦ by
        simpa [g] using (tendsto_const_nhds.mul (hrat_lim x)).pow 2)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact sq_le_sq' (by linarith [(hg_le γ hγ x).1]) (hg_le γ hγ x).2
  have hxg_lim : Tendsto (fun γ : ℝ ↦ ∫ x : ℕ, ((x : ℝ) - α') * g γ x ∂μ₀) atTop (𝓝 α') := by
    have htarget : ∫ x : ℕ, ((x : ℝ) - α') * (x : ℝ) ∂μ₀ = α' := by
      have hexp : (fun x : ℕ ↦ ((x : ℝ) - α') * (x : ℝ)) =
          fun x : ℕ ↦ (x : ℝ) ^ 2 - α' * (x : ℝ) := funext fun x ↦ by ring
      have hsubt : ∫ x : ℕ, ((x : ℝ) ^ 2 - α' * (x : ℝ)) ∂μ₀ =
          (∫ x : ℕ, (x : ℝ) ^ 2 ∂μ₀) - ∫ x : ℕ, α' * (x : ℝ) ∂μ₀ :=
        integral_sub hx2_int (hx1_int.const_mul α')
      rw [hexp, hsubt, integral_const_mul, hex2, hex1]; ring
    conv_rhs => rw [← htarget]
    refine tendsto_integral_filter_of_dominated_convergence
      (F := fun (γ : ℝ) (x : ℕ) ↦ ((x : ℝ) - α') * g γ x)
      (fun x : ℕ ↦ (x : ℝ) ^ 2 + α' * (x : ℝ))
      (Filter.Eventually.of_forall fun _ ↦ measurable_from_nat.aestronglyMeasurable)
      ?_ (hx2_int.add (hx1_int.const_mul _))
      (Filter.Eventually.of_forall fun (x : ℕ) ↦ by
        simpa [g] using tendsto_const_nhds.mul (tendsto_const_nhds.mul (hrat_lim x)))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ; filter_upwards with x
    have hle := hg_le γ hγ x
    have habs : |(x : ℝ) - α'| ≤ (x : ℝ) + α' := by
      simpa [abs_of_nonneg hα.le, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) x)]
        using abs_sub (x : ℝ) α'
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hle.1]
    calc |(x : ℝ) - α'| * g γ x ≤ ((x : ℝ) + α') * (x : ℝ) :=
        mul_le_mul habs hle.2 hle.1 (by positivity)
      _ = (x : ℝ) ^ 2 + α' * (x : ℝ) := by ring
  have hu_eq' : (fun γ : ℝ ↦ γ ^ 2 * (1 - (α' + γ) * lomaxInvMom α' 1 γ)) =ᶠ[atTop]
      fun γ : ℝ ↦ -∫ x : ℕ, ((x : ℝ) - α') * g γ x ∂μ₀ := hu_eq
  have hv_eq' : (fun γ : ℝ ↦ γ ^ 4 * (lomaxInvMom α' 2 γ - (lomaxInvMom α' 1 γ) ^ 2)) =ᶠ[atTop]
      fun γ : ℝ ↦ (∫ x : ℕ, (g γ x) ^ 2 ∂μ₀) - (∫ x : ℕ, g γ x ∂μ₀) ^ 2 := hv_eq
  have hu_lim : Tendsto (fun γ : ℝ ↦ γ ^ 2 * (1 - (α' + γ) * lomaxInvMom α' 1 γ))
      atTop (𝓝 (-α')) := Tendsto.congr' hu_eq'.symm hxg_lim.neg
  have hv_lim : Tendsto (fun γ : ℝ ↦ γ ^ 4 * (lomaxInvMom α' 2 γ - (lomaxInvMom α' 1 γ) ^ 2))
      atTop (𝓝 α') := by
    have hdiff := hg2_lim.sub (hg_lim.pow 2)
    rw [show α' + α' ^ 2 - α' ^ 2 = α' by ring] at hdiff
    exact Tendsto.congr' hv_eq'.symm hdiff
  have hrat : Tendsto (fun γ : ℝ ↦
      (γ ^ 2 * (1 - (α' + γ) * lomaxInvMom α' 1 γ)) ^ 2 /
        (γ ^ 4 * (lomaxInvMom α' 2 γ - (lomaxInvMom α' 1 γ) ^ 2))) atTop
      (𝓝 ((-α') ^ 2 / α')) := (hu_lim.pow 2).div hv_lim hα.ne'
  rwa [show (-α') ^ 2 / α' = α' by field_simp [hα.ne']] at hrat

/-- Exact MME existence and uniqueness criterion (`eq: full bounds 2 lomax`,
`main.tex:805-807`): for `0 < α'`, there exists a unique `γ' > 0` with
`lomaxMomentRatio α' γ' = r` iff `α' ^ 2 / (Real.exp α' - 1) < r < α'`. -/
theorem existsUnique_lomaxMomentRatio_eq_iff {α' r : ℝ} (hα : 0 < α') :
    (α' ^ 2 / (Real.exp α' - 1) < r ∧ r < α') ↔
      ∃! γ' : ℝ, 0 < γ' ∧ lomaxMomentRatio α' γ' = r := by
  have hmono := strictMonoOn_lomaxMomentRatio hα
  have hcont := continuousOn_lomaxMomentRatio hα
  have h0 := tendsto_lomaxMomentRatio_nhdsGT_zero hα
  have hinf := tendsto_lomaxMomentRatio_atTop hα
  constructor
  · rintro ⟨hl, hu⟩
    rcases ((h0.eventually (eventually_lt_nhds hl)).and self_mem_nhdsWithin).exists with
      ⟨γ₁, hr₁, hγ₁⟩
    rcases ((hinf.eventually (eventually_gt_nhds hu)).and (eventually_gt_atTop (0 : ℝ))).exists with
      ⟨γ₂, hr₂, hγ₂⟩
    have hlt12 : γ₁ < γ₂ := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with rfl | hlt21
      · linarith
      · have := hmono hγ₂ hγ₁ hlt21; linarith
    obtain ⟨γ', hγ'Icc, hγ'eq⟩ := intermediate_value_Icc hlt12.le
      (hcont.mono (Set.Icc_subset_Ioi_iff hlt12.le |>.mpr hγ₁)) ⟨hr₁.le, hr₂.le⟩
    refine ⟨γ', ⟨lt_of_lt_of_le hγ₁ hγ'Icc.1, hγ'eq⟩, fun γ'' ⟨hγ''_pos, hγ''_eq⟩ ↦ ?_⟩
    rcases lt_trichotomy γ'' γ' with hlt | rfl | hgt
    · exact absurd (hγ''_eq.trans hγ'eq.symm) (hmono hγ''_pos (lt_of_lt_of_le hγ₁ hγ'Icc.1) hlt).ne
    · rfl
    · exact absurd (hγ'eq.trans hγ''_eq.symm) (hmono (lt_of_lt_of_le hγ₁ hγ'Icc.1) hγ''_pos hgt).ne
  · rintro ⟨γ', ⟨hγ', rfl⟩, _⟩
    have hlow : ∀ γ₁ : ℝ, 0 < γ₁ → α' ^ 2 / (Real.exp α' - 1) ≤ lomaxMomentRatio α' γ₁ :=
      fun γ₁ hγ₁ ↦ le_of_tendsto h0 (by
        filter_upwards [Ioo_mem_nhdsGT hγ₁] with t ht; exact (hmono ht.1 hγ₁ ht.2).le)
    have hhi : ∀ γ₂ : ℝ, 0 < γ₂ → lomaxMomentRatio α' γ₂ ≤ α' := fun γ₂ hγ₂ ↦
      ge_of_tendsto hinf (by
        filter_upwards [eventually_gt_atTop γ₂] with t ht
        exact (hmono hγ₂ (hγ₂.trans ht) ht).le)
    have hlo := hlow (γ' / 2) (by linarith)
    have hlt1 := hmono (by positivity : (0 : ℝ) < γ' / 2) hγ' (by linarith)
    have hhi' := hhi (γ' + 1) (by linarith)
    have hlt2 := hmono hγ' (by positivity : (0 : ℝ) < γ' + 1) (by linarith : γ' < γ' + 1)
    exact ⟨lt_of_le_of_lt hlo hlt1, lt_of_lt_of_le hlt2 hhi'⟩

/-- Sample-moment version of `eq: full bounds 2 lomax` (`main.tex:805-807`): existence and
uniqueness of the Lomax MME `γ̃' > 0` for data `x : Fin n → ℕ × ℕ` with `0 < M₁`. -/
theorem lomax_sample_mme_gamma_existsUnique_iff {n : ℕ} {x : Fin n → ℕ × ℕ}
    (hm1 : 0 < sampleMeanFst n x) :
    (sampleMeanFst n x ^ 2 / (Real.exp (sampleMeanFst n x) - 1) <
        sampleCov n x ^ 2 / (sampleVarSnd n x - sampleMeanSnd n x) ∧
        sampleCov n x ^ 2 / (sampleVarSnd n x - sampleMeanSnd n x) < sampleMeanFst n x) ↔
      ∃! γ' : ℝ, 0 < γ' ∧
        lomaxMomentRatio (sampleMeanFst n x) γ' =
          sampleCov n x ^ 2 / (sampleVarSnd n x - sampleMeanSnd n x) :=
  existsUnique_lomaxMomentRatio_eq_iff hm1

end Papers.arxiv_2511_14741
