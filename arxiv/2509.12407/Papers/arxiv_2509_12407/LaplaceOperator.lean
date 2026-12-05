module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Catanzaro, Rajat Subhra Hazra,
   Diego Garlaschelli, "Spectra of random graphs with discrete scale invariance",
   arXiv:2509.12407, https://arxiv.org/abs/2509.12407. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.IncompleteGammaPochhammer
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Papers.arxiv_2509_12407.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Continuum MSM Integral Operator, Pareto Laplace Transform, and Principal Eigenmode

This module formalizes the continuum integral operator of the annealed Multi-Scale Model (MSM),
the complex Pareto Laplace transform, quantitative small-argument asymptotics for
`Complex.upperIncompleteGamma`, and the asymptotic principal eigenmode (`k = 1`) from
`arXiv:2509.12407` (`IDRM.tex`, Section "Largest eigenvalue and
principal eigenvector" and Supplementary Information Section "Asymptotics of the Laplace
Transform", proved under standard Lean axioms):

1. **Continuum MSM integral operator and Pareto Laplace transform**:
   `msmIntegralOp`, support restriction to `(1, ∞)`, linearity (`msmIntegralOp_add`,
   `msmIntegralOp_const_mul`), and `paretoLaplaceTransform` with integrability on `(1, ∞)`.
2. **Power-law test functions, normalization, operator action, and small-argument asymptotics**:
   `msmTestFn`, unit normalization against `paretoPDFReal 1 α`, exact operator evaluation
   `Π_{α, ε}[ν](x) = 1 - φ_β(ε x)`, incomplete-Gamma representation
   `φ_β(t) = β t^β Γ(-β, t)` on `Complex.upperIncompleteGamma`, quantitative remainder bounds for
   `1 - φ_β(t)` (`Re(β) < 1`) and `Γ(z, s)` (`-1 < Re(z) < 0`), and asymptotic equivalence
   `1 - φ_β(t) ~ t^β Γ(1 - β)` as `t → 0⁺`.
3. **Genuine counterexamples for boundary and sign conditions**:
   explicit refutations of the literal `+ s^z / z` sign in `\eqref{Seq:scaling}`, of extending
   the two-term additive remainder `Γ(z, s) = Γ(z) - s^z / z + o(1)` from `-1 < Re(z) < 0` to
   `Re(z) ≤ -1` (witnessed at `z = -3 / 2`), and of extending `\eqref{eq:LT}` to the upper
   endpoint `β = 1` where `(1 - φ_1(t)) / t → +∞` logarithmically as `t → 0⁺`.
4. **Asymptotic principal eigenmode (`k = 1`)**:
   `principalEigenvalue α n = -α Γ(-α / 2) √n = 2 Γ(1 - α / 2) √n`, strict positivity for
   `0 < α < 1`, asymptotic eigenfunction scaling at `β = α / 2`, and deterministic quantile
   eigenvector evaluation `Re(ν_1(x_j)) = (1 / 2) √(n / j)`.

## Main declarations

- `Papers.arxiv_2509_12407.msmIntegralOp`, `Papers.arxiv_2509_12407.msmIntegralOp_add`,
  `Papers.arxiv_2509_12407.msmIntegralOp_const_mul`,
  `Papers.arxiv_2509_12407.msmIntegralOp_eq_integral_Ioi_one`.
- `Papers.arxiv_2509_12407.paretoLaplaceTransform`,
  `Papers.arxiv_2509_12407.integrableOn_paretoLaplaceTransform_integrand`.
- `Papers.arxiv_2509_12407.msmTestFn`,
  `Papers.arxiv_2509_12407.integral_paretoPDFReal_mul_msmTestFn`,
  `Papers.arxiv_2509_12407.integrableOn_msmIntegralOp_msmTestFn`,
  `Papers.arxiv_2509_12407.msmIntegralOp_msmTestFn`,
  `Papers.arxiv_2509_12407.paretoLaplaceTransform_eq_upperIncompleteGamma`,
  `Papers.arxiv_2509_12407.norm_one_sub_paretoLaplaceTransform_sub_le`,
  `Papers.arxiv_2509_12407.tendsto_one_sub_paretoLaplaceTransform_div`,
  `Papers.arxiv_2509_12407.norm_upperIncompleteGamma_sub_le`,
  `Papers.arxiv_2509_12407.tendsto_upperIncompleteGamma_sub`.
- `Papers.arxiv_2509_12407.upperIncompleteGamma_plus_sign_counterexample`,
  `Papers.arxiv_2509_12407.not_tendsto_upperIncompleteGamma_add`,
  `Papers.arxiv_2509_12407.not_tendsto_upperIncompleteGamma_sub_neg_three_halves`,
  `Papers.arxiv_2509_12407.upperIncompleteGamma_neg_three_halves_counterexample`,
  `Papers.arxiv_2509_12407.tendsto_one_sub_paretoLaplaceTransform_one_div_atTop`,
  `Papers.arxiv_2509_12407.not_tendsto_one_sub_paretoLaplaceTransform_one_div`.
- `Papers.arxiv_2509_12407.principalEigenvalue`,
  `Papers.arxiv_2509_12407.principalEigenvalue_eq`,
  `Papers.arxiv_2509_12407.principalEigenvalue_pos`,
  `Papers.arxiv_2509_12407.tendsto_msmIntegralOp_msmTestFn_half`,
  `Papers.arxiv_2509_12407.msmTestFn_half_detParetoWeight`.

## Source correspondence

Corresponds to `IDRM.tex`:
- `\label{eq:eigen2}` and `\label{eq:operator}` (`lines 227–234`): `msmIntegralOp`,
  `msmIntegralOp_eq_integral_Ioi_one`, `msmIntegralOp_add`, `msmIntegralOp_const_mul`.
- `\label{eq:nureal}`, `\label{eq:LT}` (`lines 244–264`):
  `msmTestFn`, `paretoLaplaceTransform`, `integral_paretoPDFReal_mul_msmTestFn`,
  `integrableOn_msmIntegralOp_msmTestFn`, `msmIntegralOp_msmTestFn`,
  `tendsto_one_sub_paretoLaplaceTransform_div`.
- `\label{eq:eigen_k1}`, `\label{eq_principal}` (`lines 265–281`):
  `principalEigenvalue`, `principalEigenvalue_eq`, `principalEigenvalue_pos`,
  `tendsto_msmIntegralOp_msmTestFn_half`, `msmTestFn_half_detParetoWeight`.
- `\label{app:LT}`, `\label{eq:prod2}`
  (`lines 543–570`): `Complex.upperIncompleteGamma`,
  `paretoLaplaceTransform_eq_upperIncompleteGamma`, `one_sub_paretoLaplaceTransform_eq`,
  `norm_one_sub_paretoLaplaceTransform_sub_le`, `norm_upperIncompleteGamma_sub_le`,
  `tendsto_upperIncompleteGamma_sub`.

## Formalization Notes

1. In `\eqref{Seq:scaling}` (`IDRM.tex`, line 558), the small-`s` expansion is printed with a plus
   sign as `Γ(z, s) ~ Γ(z) + s^z / z`: substituting `z = -β` yields line 565's
   `Γ(-β) - (ε_n x)^{-β} / β`, and a compensating sign slip in line 566 simplifies
   `1 - β s^β (Γ(-β) - s^{-β} / β) = 2 - β s^β Γ(-β)` to `-β s^β Γ(-β)`. At `z = -1 / 2`, the
   `+ s^z / z` combination diverges like `+4 s^{-1 / 2}` as `s → 0⁺`
   (`upperIncompleteGamma_plus_sign_counterexample`, `not_tendsto_upperIncompleteGamma_add`),
   whereas `Γ(z, s) - (Γ(z) - s^z / z) → 0` holds for `-1 < Re(z) < 0`
   (`tendsto_upperIncompleteGamma_sub`).
2. Line 556 of `IDRM.tex` states `\eqref{Seq:scaling}` for all `Re(z) < 0`. For `Re(z) ≤ -1` (away
   from nonpositive integers), what fails is the two-term additive remainder
   `Γ(z, s) = Γ(z) - s^z / z + o(1)` used after cancelling the leading term in `\eqref{eq:prod2}`:
   lower-order terms `s^{z + 1} / (z (z + 1))` still diverge as `s → 0⁺`, and at `z = -3 / 2`,
   `Γ(-3 / 2, s) - (Γ(-3 / 2) - s^{-3 / 2} / (-3 / 2))` diverges like `-2 s^{-1 / 2}`
   (`not_tendsto_upperIncompleteGamma_sub_neg_three_halves`,
   `upperIncompleteGamma_neg_three_halves_counterexample`). The sharp strip for the two-term
   remainder tending to `0` is `-1 < Re(z) < 0` (`norm_upperIncompleteGamma_sub_le`), which covers
   `z = -α / 2` for `0 < α < 1`.
3. Line 261 of `IDRM.tex` states `\eqref{eq:LT}`, `1 - φ_β(t) ~ t^β Γ(1 - β)` as `t → 0⁺`, on the
   closed interval `0 ≤ β ≤ 1`. At `β = 1`, `Γ(1 - β) = Γ(0)` has a pole and
   `(1 - φ_1(t)) / t = (1 - e^{-t}) / t + Γ(0, t) → +∞` as `t → 0⁺`
   (`tendsto_one_sub_paretoLaplaceTransform_one_div_atTop`,
   `not_tendsto_one_sub_paretoLaplaceTransform_one_div`). The ratio asymptotic
   `(1 - φ_β(t)) / (t^β Γ(1 - β)) → 1` holds for all complex `β` with `Re(β) < 1`
   (`tendsto_one_sub_paretoLaplaceTransform_div`, while `0 < Re(β)` is required earlier in
   `msmIntegralOp_msmTestFn` since `msmTestFn α 0 = 0`).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_12407

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

/-! ### 1. Continuum Integral Operator and Pareto Laplace Transform -/

/-- Continuum Multi-Scale Model integral operator
`Π_{α, ε}[g](x) = ∫_0^∞ ρ_α(y) (1 - e^{-ε x y}) g(y) dy`. -/
def msmIntegralOp (α ε : ℝ) (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y in Ioi (0 : ℝ),
    ((paretoPDFReal 1 α y : ℝ) : ℂ) * ((1 - Real.exp (-(ε * x * y)) : ℝ) : ℂ) * g y

/-- Unapplied definitional equality for `msmIntegralOp`. -/
theorem msmIntegralOp_def :
    msmIntegralOp = fun (α ε : ℝ) (g : ℝ → ℂ) (x : ℝ) ↦
      ∫ y in Ioi (0 : ℝ),
        ((paretoPDFReal 1 α y : ℝ) : ℂ) * ((1 - Real.exp (-(ε * x * y)) : ℝ) : ℂ) * g y := by
  rfl

/-- Evaluation formula for `msmIntegralOp α ε g x`. -/
theorem msmIntegralOp_apply (α ε : ℝ) (g : ℝ → ℂ) (x : ℝ) :
    msmIntegralOp α ε g x =
      ∫ y in Ioi (0 : ℝ),
        ((paretoPDFReal 1 α y : ℝ) : ℂ) * ((1 - Real.exp (-(ε * x * y)) : ℝ) : ℂ) * g y := by
  rfl

/-- Representation of `msmIntegralOp` directly in terms of the connection kernel `msmLinkProb`. -/
theorem msmIntegralOp_eq_integral_msmLinkProb (α ε : ℝ) (g : ℝ → ℂ) (x : ℝ) :
    msmIntegralOp α ε g x =
      ∫ y in Ioi (0 : ℝ),
        ((paretoPDFReal 1 α y : ℝ) : ℂ) * ((msmLinkProb ε x y : ℝ) : ℂ) * g y := by
  simp only [msmIntegralOp_apply, msmLinkProb_apply]

/-- Pointwise congruence of `msmIntegralOp α ε` for functions agreeing on `(0, ∞)`. -/
theorem msmIntegralOp_congr (α ε : ℝ) {g₁ g₂ : ℝ → ℂ} (x : ℝ)
    (h : ∀ y ∈ Ioi (0 : ℝ), g₁ y = g₂ y) :
    msmIntegralOp α ε g₁ x = msmIntegralOp α ε g₂ x := by
  rw [msmIntegralOp_apply, msmIntegralOp_apply]
  exact setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by rw [h y hy]

/-- Homogeneous scalar linearity of `msmIntegralOp α ε` with respect to complex multipliers. -/
theorem msmIntegralOp_const_mul (α ε : ℝ) (c : ℂ) (g : ℝ → ℂ) (x : ℝ) :
    msmIntegralOp α ε (fun y ↦ c * g y) x = c * msmIntegralOp α ε g x := by
  rw [msmIntegralOp_apply, msmIntegralOp_apply, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  ring

/-- Preservation of kernel-weighted integrability on `(0, ∞)` under complex scalar
multiplication. -/
theorem integrableOn_msmIntegralOp_const_mul {α ε x : ℝ} (c : ℂ) {g : ℝ → ℂ}
    (hg : IntegrableOn
      (fun y : ℝ ↦
        ((paretoPDFReal 1 α y : ℝ) : ℂ) * ((1 - Real.exp (-(ε * x * y)) : ℝ) : ℂ) * g y)
      (Ioi (0 : ℝ))) :
    IntegrableOn
      (fun y : ℝ ↦
        ((paretoPDFReal 1 α y : ℝ) : ℂ) * ((1 - Real.exp (-(ε * x * y)) : ℝ) : ℂ) * (c * g y))
      (Ioi (0 : ℝ)) := by
  refine IntegrableOn.congr_fun (hg.const_mul c) (fun y _ ↦ ?_) measurableSet_Ioi
  ring

/-- Additivity of `msmIntegralOp α ε` on functions integrable against the Pareto-weighted
connection kernel on `(0, ∞)`. -/
theorem msmIntegralOp_add (α ε : ℝ) {g₁ g₂ : ℝ → ℂ} (x : ℝ)
    (hg₁ : IntegrableOn
      (fun y : ℝ ↦
        ((paretoPDFReal 1 α y : ℝ) : ℂ) * ((1 - Real.exp (-(ε * x * y)) : ℝ) : ℂ) * g₁ y)
      (Ioi (0 : ℝ)))
    (hg₂ : IntegrableOn
      (fun y : ℝ ↦
        ((paretoPDFReal 1 α y : ℝ) : ℂ) * ((1 - Real.exp (-(ε * x * y)) : ℝ) : ℂ) * g₂ y)
      (Ioi (0 : ℝ))) :
    msmIntegralOp α ε (fun y ↦ g₁ y + g₂ y) x =
      msmIntegralOp α ε g₁ x + msmIntegralOp α ε g₂ x := by
  rw [msmIntegralOp_apply, msmIntegralOp_apply, msmIntegralOp_apply, ← integral_add hg₁ hg₂]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  ring

/-- Restriction of `msmIntegralOp` to the support `(1, ∞)` of `paretoPDFReal 1 α`. -/
theorem msmIntegralOp_eq_integral_Ioi_one (α ε : ℝ) (g : ℝ → ℂ) (x : ℝ) :
    msmIntegralOp α ε g x =
      ∫ y in Ioi (1 : ℝ),
        (α : ℂ) * (y : ℂ) ^ (-(1 : ℂ) - (α : ℂ)) *
          ((1 - Real.exp (-(ε * x * y)) : ℝ) : ℂ) * g y := by
  rw [msmIntegralOp_apply]
  have hsub :
      ∫ y in Ioi (0 : ℝ),
          ((paretoPDFReal 1 α y : ℝ) : ℂ) * ((1 - Real.exp (-(ε * x * y)) : ℝ) : ℂ) * g y =
        ∫ y in Ioi (1 : ℝ),
          ((paretoPDFReal 1 α y : ℝ) : ℂ) * ((1 - Real.exp (-(ε * x * y)) : ℝ) : ℂ) * g y := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
      (Ioi_subset_Ioi zero_le_one) ?_
    filter_upwards [volume.ae_ne (1 : ℝ)] with y hy1 hy
    simp [paretoPDFReal, not_le.2 (lt_of_le_of_ne (not_lt.1 hy.2) hy1)]
  rw [hsub]
  refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : (1 : ℝ) < y) ↦ ?_
  have hpdf : paretoPDFReal 1 α y = α * y ^ (-(α + 1)) := by
    rw [paretoPDFReal, ite_eq_left_iff.2 (fun h ↦ absurd hy.le h), Real.one_rpow, mul_one]
  rw [hpdf, Complex.ofReal_mul, Complex.ofReal_cpow (zero_lt_one.trans hy).le,
    show ((-(α + 1) : ℝ) : ℂ) = -(1 : ℂ) - (α : ℂ) by push_cast; ring]

/-- Complex Pareto Laplace transform `φ_β(t) = β ∫_1^∞ y^{-1 - β} e^{-t y} dy`. -/
def paretoLaplaceTransform (β : ℂ) (t : ℝ) : ℂ :=
  β * ∫ y in Ioi (1 : ℝ), (y : ℂ) ^ (-(1 : ℂ) - β) * Complex.exp (-(t : ℂ) * (y : ℂ))

/-- Unapplied definitional equality for `paretoLaplaceTransform`. -/
theorem paretoLaplaceTransform_def :
    paretoLaplaceTransform = fun (β : ℂ) (t : ℝ) ↦
      β * ∫ y in Ioi (1 : ℝ), (y : ℂ) ^ (-(1 : ℂ) - β) * Complex.exp (-(t : ℂ) * (y : ℂ)) := by
  rfl

/-- Evaluation formula for `paretoLaplaceTransform β t`. -/
theorem paretoLaplaceTransform_apply (β : ℂ) (t : ℝ) :
    paretoLaplaceTransform β t =
      β * ∫ y in Ioi (1 : ℝ), (y : ℂ) ^ (-(1 : ℂ) - β) * Complex.exp (-(t : ℂ) * (y : ℂ)) := by
  rfl

/-- Integrability of `y ↦ y^{-1 - β} e^{-t y}` on `(1, ∞)` for every `β : ℂ` when `0 < t`. -/
theorem integrableOn_paretoLaplaceTransform_integrand (β : ℂ) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun y : ℝ ↦ (y : ℂ) ^ (-(1 : ℂ) - β) * Complex.exp (-(t : ℂ) * (y : ℂ)))
      (Ioi (1 : ℝ)) := by
  have hreal :
      IntegrableOn (fun y : ℝ ↦ y ^ (-β.re - 1) * Real.exp (-(t * y))) (Ioi (1 : ℝ)) := by
    simpa [sub_eq_add_neg, add_comm] using
      Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (s := -β.re) ht zero_lt_one
  refine hreal.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine (continuousOn_of_forall_continuousAt fun y (hy : 1 < y) ↦ ?_).mul
      (Continuous.continuousOn (by fun_prop))
    exact (continuousAt_cpow_const (ofReal_mem_slitPlane.2 (zero_lt_one.trans hy))).comp
      continuous_ofReal.continuousAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 1 < y)
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hy), Complex.norm_exp]
    simp [sub_eq_add_neg, add_comm]

/-! ### 2. Test Functions, Normalization, Operator Action, and Small-Argument Asymptotics -/

/-- Power-law test function family `ν_{α, β}(x) = (β / α) x^{α - β}`. -/
def msmTestFn (α : ℝ) (β : ℂ) (x : ℝ) : ℂ := (β / (α : ℂ)) * (x : ℂ) ^ ((α : ℂ) - β)

/-- Unapplied definitional equality for `msmTestFn`. -/
theorem msmTestFn_def :
    msmTestFn = fun (α : ℝ) (β : ℂ) (x : ℝ) ↦ (β / (α : ℂ)) * (x : ℂ) ^ ((α : ℂ) - β) := by
  rfl

/-- Evaluation formula for `msmTestFn α β x`. -/
theorem msmTestFn_apply (α : ℝ) (β : ℂ) (x : ℝ) :
    msmTestFn α β x = (β / (α : ℂ)) * (x : ℂ) ^ ((α : ℂ) - β) := by
  rfl

private lemma paretoPDFReal_mul_msmTestFn_eq {α : ℝ} (hα : α ≠ 0) (β : ℂ) {y : ℝ} (hy : 1 < y) :
    ((paretoPDFReal 1 α y : ℝ) : ℂ) * msmTestFn α β y = β * (y : ℂ) ^ (-(1 : ℂ) - β) := by
  have hy0 : 0 < y := zero_lt_one.trans hy
  have hpdf : paretoPDFReal 1 α y = α * y ^ (-(α + 1)) := by
    rw [paretoPDFReal, ite_eq_left_iff.2 (fun h ↦ absurd hy.le h), Real.one_rpow, mul_one]
  rw [hpdf, msmTestFn_apply, Complex.ofReal_mul, Complex.ofReal_cpow hy0.le,
    show ((-(α + 1) : ℝ) : ℂ) = -(1 : ℂ) - (α : ℂ) by push_cast; ring]
  calc (α : ℂ) * (y : ℂ) ^ (-(1 : ℂ) - (α : ℂ)) * ((β / (α : ℂ)) * (y : ℂ) ^ ((α : ℂ) - β))
    _ = ((α : ℂ) * (β / (α : ℂ))) *
          ((y : ℂ) ^ (-(1 : ℂ) - (α : ℂ)) * (y : ℂ) ^ ((α : ℂ) - β)) := by ring
    _ = β * (y : ℂ) ^ (-(1 : ℂ) - β) := by
        rw [mul_div_cancel₀ _ (ofReal_ne_zero.2 hα),
          ← Complex.cpow_add _ _ (ofReal_ne_zero.2 hy0.ne')]
        congr 2; ring

private lemma integrableOn_cpow_neg_one_sub_Ioi_one {β : ℂ} (hβ : 0 < β.re) :
    IntegrableOn (fun y : ℝ ↦ (y : ℂ) ^ (-(1 : ℂ) - β)) (Ioi (1 : ℝ)) := by
  refine ((integrableOn_Ioi_rpow_iff zero_lt_one (s := -1 - β.re)).2 (by linarith)).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine continuousOn_of_forall_continuousAt fun y (hy : 1 < y) ↦ ?_
    exact (continuousAt_cpow_const (ofReal_mem_slitPlane.2 (zero_lt_one.trans hy))).comp
      continuous_ofReal.continuousAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 1 < y)
    rw [norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hy)]; simp [sub_eq_add_neg]

private lemma integral_cpow_neg_one_sub_Ioi_one {β : ℂ} (hβ : 0 < β.re) :
    ∫ y in Ioi (1 : ℝ), (y : ℂ) ^ (-(1 : ℂ) - β) = 1 / β := by
  have hβ0 : β ≠ 0 := fun h ↦ by simp [h] at hβ
  have hderiv : ∀ y ∈ Ici (1 : ℝ),
      HasDerivAt (fun u : ℝ ↦ -((u : ℂ) ^ (-β)) / β) ((y : ℂ) ^ (-(1 : ℂ) - β)) y :=
    fun y hy ↦ by
      have hcp : HasDerivAt (fun w : ℂ ↦ w ^ (-β)) ((-β) * (y : ℂ) ^ (-β - 1) * 1) (y : ℂ) :=
        (hasDerivAt_id (y : ℂ)).cpow_const (ofReal_mem_slitPlane.2 (zero_lt_one.trans_le hy))
      convert ((hcp.comp_ofReal).neg).div_const β using 1
      rw [show -(1 : ℂ) - β = -β - 1 by ring, mul_one]; field_simp [hβ0]
  have htend : Tendsto (fun u : ℝ ↦ -((u : ℂ) ^ (-β)) / β) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hpow : Tendsto (fun u : ℝ ↦ u ^ (-β.re) / ‖β‖) atTop (𝓝 0) := by
      simpa using (_root_.tendsto_rpow_neg_atTop hβ).div_const ‖β‖
    refine hpow.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    rw [norm_div, norm_neg, norm_cpow_eq_rpow_re_of_pos hu, neg_re]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_cpow_neg_one_sub_Ioi_one hβ) htend
  rw [hftc, zero_sub, ofReal_one, one_cpow, neg_div, neg_neg]

/-- Integrability of `y ↦ paretoPDFReal 1 α y * msmTestFn α β y` on `(0, ∞)` when `0 < β.re`. -/
theorem integrableOn_paretoPDFReal_mul_msmTestFn (α : ℝ) {β : ℂ} (hβ : 0 < β.re) :
    IntegrableOn (fun y : ℝ ↦ ((paretoPDFReal 1 α y : ℝ) : ℂ) * msmTestFn α β y)
      (Ioi (0 : ℝ)) := by
  by_cases hα : α = 0
  · subst hα
    exact IntegrableOn.congr_fun (integrableOn_zero (μ := volume))
      (fun y _ ↦ by simp [paretoPDFReal]) measurableSet_Ioi
  · have hIoi1 : IntegrableOn (fun y : ℝ ↦ ((paretoPDFReal 1 α y : ℝ) : ℂ) * msmTestFn α β y)
        (Ioi (1 : ℝ)) :=
      IntegrableOn.congr_fun ((integrableOn_cpow_neg_one_sub_Ioi_one hβ).const_mul β)
        (fun y (hy : 1 < y) ↦ (paretoPDFReal_mul_msmTestFn_eq hα β hy).symm) measurableSet_Ioi
    have hIoc : IntegrableOn (fun y : ℝ ↦ ((paretoPDFReal 1 α y : ℝ) : ℂ) * msmTestFn α β y)
        (Ioc (0 : ℝ) 1) := by
      refine (integrableOn_zero (μ := volume)).congr ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [volume.ae_ne (1 : ℝ)] with y hy1 hy
      simp [paretoPDFReal, not_le.2 (lt_of_le_of_ne hy.2 hy1)]
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact hIoc.union hIoi1

/-- Unit normalization of `msmTestFn α β` against `paretoPDFReal 1 α` on `(0, ∞)` for `0 < α` and
`0 < β.re`. -/
theorem integral_paretoPDFReal_mul_msmTestFn {α : ℝ} {β : ℂ} (hα : 0 < α) (hβ : 0 < β.re) :
    ∫ y in Ioi (0 : ℝ), ((paretoPDFReal 1 α y : ℝ) : ℂ) * msmTestFn α β y = 1 := by
  have hβ0 : β ≠ 0 := fun h ↦ by simp [h] at hβ
  have hsub :
      ∫ y in Ioi (0 : ℝ), ((paretoPDFReal 1 α y : ℝ) : ℂ) * msmTestFn α β y =
        ∫ y in Ioi (1 : ℝ), ((paretoPDFReal 1 α y : ℝ) : ℂ) * msmTestFn α β y := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
      (Ioi_subset_Ioi zero_le_one) ?_
    filter_upwards [volume.ae_ne (1 : ℝ)] with y hy1 hy
    simp [paretoPDFReal, not_le.2 (lt_of_le_of_ne (not_lt.1 hy.2) hy1)]
  rw [hsub, setIntegral_congr_fun measurableSet_Ioi
    (fun y hy ↦ paretoPDFReal_mul_msmTestFn_eq hα.ne' β hy),
    integral_const_mul, integral_cpow_neg_one_sub_Ioi_one hβ, mul_one_div_cancel hβ0]

/-- Integrability of the `msmIntegralOp` integrand applied to `msmTestFn α β` on `(0, ∞)` for
`0 < α`, `0 < β.re`, `0 < ε`, and `0 < x`. -/
theorem integrableOn_msmIntegralOp_msmTestFn {α ε x : ℝ} {β : ℂ}
    (hα : 0 < α) (hβ : 0 < β.re) (hε : 0 < ε) (hx : 0 < x) :
    IntegrableOn
      (fun y : ℝ ↦
        ((paretoPDFReal 1 α y : ℝ) : ℂ) * ((1 - Real.exp (-(ε * x * y)) : ℝ) : ℂ) *
          msmTestFn α β y)
      (Ioi (0 : ℝ)) := by
  have hIoc : IntegrableOn
      (fun y : ℝ ↦
        ((paretoPDFReal 1 α y : ℝ) : ℂ) * ((1 - Real.exp (-(ε * x * y)) : ℝ) : ℂ) *
          msmTestFn α β y)
      (Ioc (0 : ℝ) 1) := by
    refine (integrableOn_zero (μ := volume)).congr ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [volume.ae_ne (1 : ℝ)] with y hy1 hy
    simp [paretoPDFReal, not_le.2 (lt_of_le_of_ne hy.2 hy1)]
  have hIoi1 : IntegrableOn
      (fun y : ℝ ↦
        ((paretoPDFReal 1 α y : ℝ) : ℂ) * ((1 - Real.exp (-(ε * x * y)) : ℝ) : ℂ) *
          msmTestFn α β y)
      (Ioi (1 : ℝ)) := by
    have h1 := (integrableOn_cpow_neg_one_sub_Ioi_one hβ).const_mul β
    have h2 := (integrableOn_paretoLaplaceTransform_integrand β (mul_pos hε hx)).const_mul β
    refine IntegrableOn.congr_fun (h1.sub h2) (fun y (hy : 1 < y) ↦ ?_) measurableSet_Ioi
    simp only [Pi.sub_apply]
    have hexp : ((1 - Real.exp (-(ε * x * y)) : ℝ) : ℂ) =
        1 - Complex.exp (-((ε * x : ℝ) : ℂ) * (y : ℂ)) := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_exp, Complex.ofReal_neg,
        Complex.ofReal_mul]
      congr 2; push_cast; ring
    have hmul := paretoPDFReal_mul_msmTestFn_eq hα.ne' β hy
    calc β * (y : ℂ) ^ (-(1 : ℂ) - β) -
          β * ((y : ℂ) ^ (-(1 : ℂ) - β) * Complex.exp (-((ε * x : ℝ) : ℂ) * (y : ℂ)))
      _ = (β * (y : ℂ) ^ (-(1 : ℂ) - β)) *
            (1 - Complex.exp (-((ε * x : ℝ) : ℂ) * (y : ℂ))) := by ring
      _ = (((paretoPDFReal 1 α y : ℝ) : ℂ) * msmTestFn α β y) *
            ((1 - Real.exp (-(ε * x * y)) : ℝ) : ℂ) := by rw [← hmul, hexp]
      _ = ((paretoPDFReal 1 α y : ℝ) : ℂ) * ((1 - Real.exp (-(ε * x * y)) : ℝ) : ℂ) *
            msmTestFn α β y := by ring
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact hIoc.union hIoi1

/-- Exact action of `msmIntegralOp` on `msmTestFn α β`:
`Π_{α, ε}[ν_{α, β}](x) = 1 - φ_β(ε x)` for `0 < α`, `0 < β.re`, `0 < ε`, and `0 < x`. -/
theorem msmIntegralOp_msmTestFn {α ε x : ℝ} {β : ℂ}
    (hα : 0 < α) (hβ : 0 < β.re) (hε : 0 < ε) (hx : 0 < x) :
    msmIntegralOp α ε (msmTestFn α β) x = 1 - paretoLaplaceTransform β (ε * x) := by
  have hεx : 0 < ε * x := mul_pos hε hx
  have hsplit : msmIntegralOp α ε (msmTestFn α β) x =
      ∫ y in Ioi (1 : ℝ),
        (β * (y : ℂ) ^ (-(1 : ℂ) - β) -
          β * ((y : ℂ) ^ (-(1 : ℂ) - β) * Complex.exp (-((ε * x : ℝ) : ℂ) * (y : ℂ)))) := by
    rw [msmIntegralOp_eq_integral_Ioi_one]
    refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 1 < y) ↦ ?_
    have hyC : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 (zero_lt_one.trans hy).ne'
    have hpow : (y : ℂ) ^ (-(1 : ℂ) - (α : ℂ)) * (y : ℂ) ^ ((α : ℂ) - β) =
        (y : ℂ) ^ (-(1 : ℂ) - β) := by rw [← Complex.cpow_add _ _ hyC]; congr 1; ring
    have hα_fac : (α : ℂ) * (β / (α : ℂ)) = β := mul_div_cancel₀ _ (ofReal_ne_zero.2 hα.ne')
    have hexp : ((1 - Real.exp (-(ε * x * y)) : ℝ) : ℂ) =
        1 - Complex.exp (-((ε * x : ℝ) : ℂ) * (y : ℂ)) := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_exp, Complex.ofReal_neg,
        Complex.ofReal_mul]
      congr 2; push_cast; ring
    rw [msmTestFn_apply, hexp, mul_assoc ((α : ℂ) * _)]
    calc (α : ℂ) * (y : ℂ) ^ (-(1 : ℂ) - (α : ℂ)) *
          ((1 - Complex.exp (-((ε * x : ℝ) : ℂ) * (y : ℂ))) *
            ((β / (α : ℂ)) * (y : ℂ) ^ ((α : ℂ) - β)))
      _ = ((α : ℂ) * (β / (α : ℂ))) *
            ((y : ℂ) ^ (-(1 : ℂ) - (α : ℂ)) * (y : ℂ) ^ ((α : ℂ) - β)) *
            (1 - Complex.exp (-((ε * x : ℝ) : ℂ) * (y : ℂ))) := by ring
      _ = β * (y : ℂ) ^ (-(1 : ℂ) - β) -
            β * ((y : ℂ) ^ (-(1 : ℂ) - β) * Complex.exp (-((ε * x : ℝ) : ℂ) * (y : ℂ))) := by
          rw [hα_fac, hpow]; ring
  have h1 := (integrableOn_cpow_neg_one_sub_Ioi_one hβ).const_mul β
  have h2 := (integrableOn_paretoLaplaceTransform_integrand β hεx).const_mul β
  rw [hsplit, integral_sub h1 h2, integral_const_mul, integral_cpow_neg_one_sub_Ioi_one hβ,
    mul_one_div_cancel (fun h ↦ by simp [h] at hβ), paretoLaplaceTransform_apply,
    integral_const_mul]

/-- Exact representation `φ_β(t) = β t^β Γ(-β, t)` of `paretoLaplaceTransform` via
`Complex.upperIncompleteGamma` for every `β : ℂ` and `0 < t`. -/
theorem paretoLaplaceTransform_eq_upperIncompleteGamma (β : ℂ) {t : ℝ} (ht : 0 < t) :
    paretoLaplaceTransform β t = β * (t : ℂ) ^ β * Complex.upperIncompleteGamma (-β) t := by
  have himg : (fun y : ℝ ↦ t * y) '' Ioi (1 : ℝ) = Ioi t := by
    ext u; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨y, hy, h⟩ ↦ h ▸ by nlinarith,
      fun hu ↦ ⟨u / t, (one_lt_div ht).2 hu, mul_div_cancel₀ u ht.ne'⟩⟩
  have hderiv : ∀ y ∈ Ioi (1 : ℝ), HasDerivWithinAt (fun x : ℝ ↦ t * x) t (Ioi 1) y :=
    fun y _ ↦ by simpa using ((hasDerivAt_id y).const_mul t).hasDerivWithinAt
  have hinj : InjOn (fun y : ℝ ↦ t * y) (Ioi (1 : ℝ)) := (mul_right_injective₀ ht.ne').injOn
  have hcongr :
      ∫ y in Ioi (1 : ℝ), |t| • ((↑(t * y) : ℂ) ^ (-β - 1) * Complex.exp (-(↑(t * y) : ℂ))) =
        (t : ℂ) ^ (-β) *
          ∫ y in Ioi (1 : ℝ), (y : ℂ) ^ (-(1 : ℂ) - β) * Complex.exp (-(t : ℂ) * (y : ℂ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 1 < y) ↦ ?_
    have htC : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
    have hpow : (t : ℂ) * ((t : ℂ) * (y : ℂ)) ^ (-β - 1) =
        (t : ℂ) ^ (-β) * (y : ℂ) ^ (-(1 : ℂ) - β) := by
      rw [mul_cpow_ofReal_nonneg ht.le (zero_lt_one.trans hy).le,
        show -(1 : ℂ) - β = -β - 1 by ring]
      nth_rewrite 1 [← cpow_one (t : ℂ)]
      rw [← mul_assoc, ← cpow_add _ _ htC, show (1 : ℂ) + (-β - 1) = -β by ring]
    rw [abs_of_pos ht, Complex.real_smul, Complex.ofReal_mul, neg_mul]
    linear_combination (Complex.exp (-((t : ℂ) * (y : ℂ)))) * hpow
  have ht_cancel : (t : ℂ) ^ β * (t : ℂ) ^ (-β) = 1 := by
    rw [← cpow_add _ _ (ofReal_ne_zero.2 ht.ne'), add_neg_cancel, cpow_zero]
  rw [Complex.upperIncompleteGamma_eq_integral ht.le (Or.inr ht), ← himg,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj, hcongr,
    paretoLaplaceTransform_apply]
  linear_combination (β * ∫ y in Ioi (1 : ℝ),
    (y : ℂ) ^ (-(1 : ℂ) - β) * Complex.exp (-(t : ℂ) * (y : ℂ))) * (-ht_cancel)

/-- Exact integration-by-parts decomposition of `1 - paretoLaplaceTransform β t` when `β.re < 1`
and `0 < t`. -/
theorem one_sub_paretoLaplaceTransform_eq {β : ℂ} (hβ : β.re < 1) {t : ℝ} (ht : 0 < t) :
    1 - paretoLaplaceTransform β t =
      (t : ℂ) ^ β * Complex.Gamma (1 - β) + (1 - (Real.exp (-t) : ℂ)) -
        (t : ℂ) ^ β * ∫ u in Ioo (0 : ℝ) t, (u : ℂ) ^ (-β) * Complex.exp (-(u : ℂ)) := by
  have hre : 0 < (1 - β).re := by simp [hβ]
  have hrec := Complex.upperIncompleteGamma_add_one_of_pos_right (-β) ht
  rw [show -β + 1 = 1 - β by ring] at hrec
  have hmul := congr_arg ((t : ℂ) ^ β * ·) hrec
  have ht_cancel : (t : ℂ) ^ β * (t : ℂ) ^ (-β) = 1 := by
    rw [← cpow_add _ _ (ofReal_ne_zero.2 ht.ne'), add_neg_cancel, cpow_zero]
  have hplt : paretoLaplaceTransform β t + (t : ℂ) ^ β * Complex.upperIncompleteGamma (1 - β) t =
      (Real.exp (-t) : ℂ) := by
    rw [paretoLaplaceTransform_eq_upperIncompleteGamma β ht, Complex.ofReal_exp,
      Complex.ofReal_neg]
    linear_combination hmul + (Complex.exp (-(t : ℂ))) * ht_cancel
  have hint_full : IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ (-β) * Complex.exp (-(u : ℂ)))
      (Ioi (0 : ℝ)) := by
    simpa [show (1 - β) - 1 = -β by ring] using Complex.integrableOn_cpow_mul_exp_neg_Ioi_zero hre
  have hsplit_gamma : Complex.Gamma (1 - β) =
      (∫ u in Ioo (0 : ℝ) t, (u : ℂ) ^ (-β) * Complex.exp (-(u : ℂ))) +
        Complex.upperIncompleteGamma (1 - β) t := by
    rw [← Complex.upperIncompleteGamma_zero_right hre,
      Complex.upperIncompleteGamma_eq_integral le_rfl (Or.inl hre),
      Complex.upperIncompleteGamma_eq_integral ht.le (Or.inl hre),
      show (1 - β) - 1 = -β by ring,
      setIntegral_congr_set Ioo_ae_eq_Ioc, ← Ioc_union_Ioi_eq_Ioi ht.le,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_full.mono_set Ioc_subset_Ioi_self) (hint_full.mono_set (Ioi_subset_Ioi ht.le))]
  linear_combination -hplt - ((t : ℂ) ^ β) * hsplit_gamma

/-- Quantitative small-argument remainder bound: for `β.re < 1` and `0 < t`,
`‖(1 - φ_β(t)) - t^β Γ(1 - β)‖ ≤ (1 + 1 / (1 - β.re)) * t`. -/
theorem norm_one_sub_paretoLaplaceTransform_sub_le {β : ℂ} (hβ : β.re < 1) {t : ℝ} (ht : 0 < t) :
    ‖(1 - paretoLaplaceTransform β t) - (t : ℂ) ^ β * Complex.Gamma (1 - β)‖ ≤
      (1 + 1 / (1 - β.re)) * t := by
  have hre : 0 < 1 - β.re := sub_pos.2 hβ
  have heq : (1 - paretoLaplaceTransform β t) - (t : ℂ) ^ β * Complex.Gamma (1 - β) =
      (1 - (Real.exp (-t) : ℂ)) -
        (t : ℂ) ^ β * ∫ u in Ioo (0 : ℝ) t, (u : ℂ) ^ (-β) * Complex.exp (-(u : ℂ)) := by
    linear_combination one_sub_paretoLaplaceTransform_eq hβ ht
  rw [heq]
  have h1 : ‖1 - (Real.exp (-t) : ℂ)‖ ≤ t := by
    rw [show 1 - (Real.exp (-t) : ℂ) = ((1 - Real.exp (-t) : ℝ) : ℂ) by push_cast; rfl,
      norm_real, Real.norm_of_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 ht.le)))]
    linarith [Real.add_one_le_exp (-t)]
  have hint_Ioo : IntegrableOn (fun u : ℝ ↦ u ^ (-β.re)) (Ioo (0 : ℝ) t) := by
    rw [integrableOn_congr_set_ae Ioo_ae_eq_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).1
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  have h2_int :
      ‖∫ u in Ioo (0 : ℝ) t, (u : ℂ) ^ (-β) * Complex.exp (-(u : ℂ))‖ ≤
        t ^ (1 - β.re) / (1 - β.re) := by
    calc ‖∫ u in Ioo (0 : ℝ) t, (u : ℂ) ^ (-β) * Complex.exp (-(u : ℂ))‖
      _ ≤ ∫ u in Ioo (0 : ℝ) t, ‖(u : ℂ) ^ (-β) * Complex.exp (-(u : ℂ))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ u in Ioo (0 : ℝ) t, u ^ (-β.re) := by
          refine setIntegral_mono_on ?_ hint_Ioo measurableSet_Ioo fun u hu ↦ ?_
          · have hre_pos : 0 < (1 - β).re := by simp [sub_re, one_re, hβ]
            have hint0 : IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ (-β) * Complex.exp (-(u : ℂ)))
                (Ioi (0 : ℝ)) := by
              simpa [show (1 - β) - 1 = -β by ring] using
                Complex.integrableOn_cpow_mul_exp_neg_Ioi_zero hre_pos
            exact (hint0.mono_set Ioo_subset_Ioi_self).norm
          · rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hu.1, Complex.norm_exp]
            simp only [neg_re, ofReal_re]
            exact mul_le_of_le_one_right (Real.rpow_nonneg hu.1.le _)
              (Real.exp_le_one_iff.2 (neg_nonpos.2 hu.1.le))
      _ = t ^ (1 - β.re) / (1 - β.re) := by
          rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ht.le,
            integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero]
          ring_nf
  have h2 : ‖(t : ℂ) ^ β * ∫ u in Ioo (0 : ℝ) t, (u : ℂ) ^ (-β) * Complex.exp (-(u : ℂ))‖ ≤
      1 / (1 - β.re) * t := by
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht]
    calc t ^ β.re * ‖∫ u in Ioo (0 : ℝ) t, (u : ℂ) ^ (-β) * Complex.exp (-(u : ℂ))‖
      _ ≤ t ^ β.re * (t ^ (1 - β.re) / (1 - β.re)) :=
          mul_le_mul_of_nonneg_left h2_int (Real.rpow_nonneg ht.le _)
      _ = 1 / (1 - β.re) * t := by
          rw [mul_div_assoc', ← Real.rpow_add ht, show β.re + (1 - β.re) = 1 by ring,
            Real.rpow_one]
          ring
  calc ‖(1 - (Real.exp (-t) : ℂ)) -
        (t : ℂ) ^ β * ∫ u in Ioo (0 : ℝ) t, (u : ℂ) ^ (-β) * Complex.exp (-(u : ℂ))‖
    _ ≤ ‖1 - (Real.exp (-t) : ℂ)‖ +
          ‖(t : ℂ) ^ β * ∫ u in Ioo (0 : ℝ) t, (u : ℂ) ^ (-β) * Complex.exp (-(u : ℂ))‖ :=
        norm_sub_le _ _
    _ ≤ t + 1 / (1 - β.re) * t := add_le_add h1 h2
    _ = (1 + 1 / (1 - β.re)) * t := by ring

/-- Small-argument asymptotic equivalence `(1 - φ_β(t)) / (t^β Γ(1 - β)) → 1` as `t → 0⁺` for
`β.re < 1`. -/
theorem tendsto_one_sub_paretoLaplaceTransform_div {β : ℂ} (hβ : β.re < 1) :
    Tendsto
      (fun t : ℝ ↦ (1 - paretoLaplaceTransform β t) / ((t : ℂ) ^ β * Complex.Gamma (1 - β)))
      (𝓝[>] 0) (𝓝 1) := by
  have hG : Complex.Gamma (1 - β) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp [hβ])
  have hre : 0 < 1 - β.re := sub_pos.2 hβ
  have h1 : Tendsto (fun t : ℝ ↦ t ^ (1 - β.re)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hre.ne'] using
      ((continuousAt_rpow_const (0 : ℝ) (1 - β.re) (Or.inr hre.le)).tendsto.mono_left
        nhdsWithin_le_nhds)
  have hzero : Tendsto
      (fun t : ℝ ↦
        ((1 - paretoLaplaceTransform β t) - (t : ℂ) ^ β * Complex.Gamma (1 - β)) /
          ((t : ℂ) ^ β * Complex.Gamma (1 - β)))
      (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hpow : Tendsto
        (fun t : ℝ ↦ ((1 + 1 / (1 - β.re)) / ‖Complex.Gamma (1 - β)‖) * t ^ (1 - β.re))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using h1.const_mul ((1 + 1 / (1 - β.re)) / ‖Complex.Gamma (1 - β)‖)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [norm_div, norm_mul, norm_cpow_eq_rpow_re_of_pos ht]
    have hden : 0 < t ^ β.re * ‖Complex.Gamma (1 - β)‖ :=
      mul_pos (Real.rpow_pos_of_pos ht _) (norm_pos_iff.2 hG)
    have hpow_div : t / t ^ β.re = t ^ (1 - β.re) := by
      nth_rewrite 1 [← Real.rpow_one t]
      rw [div_eq_mul_inv, ← Real.rpow_neg ht.le, ← Real.rpow_add ht, sub_eq_add_neg]
    calc ‖(1 - paretoLaplaceTransform β t) - (t : ℂ) ^ β * Complex.Gamma (1 - β)‖ /
          (t ^ β.re * ‖Complex.Gamma (1 - β)‖)
      _ ≤ ((1 + 1 / (1 - β.re)) * t) / (t ^ β.re * ‖Complex.Gamma (1 - β)‖) :=
          div_le_div_of_nonneg_right (norm_one_sub_paretoLaplaceTransform_sub_le hβ ht) hden.le
      _ = ((1 + 1 / (1 - β.re)) / ‖Complex.Gamma (1 - β)‖) * (t / t ^ β.re) := by ring
      _ = ((1 + 1 / (1 - β.re)) / ‖Complex.Gamma (1 - β)‖) * t ^ (1 - β.re) := by rw [hpow_div]
  have heq : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (1 - paretoLaplaceTransform β t) / ((t : ℂ) ^ β * Complex.Gamma (1 - β)) =
        ((1 - paretoLaplaceTransform β t) - (t : ℂ) ^ β * Complex.Gamma (1 - β)) /
          ((t : ℂ) ^ β * Complex.Gamma (1 - β)) + 1 := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have ht_pow_ne : (t : ℂ) ^ β ≠ 0 :=
      Complex.cpow_ne_zero_iff.2 (Or.inl (ofReal_ne_zero.2 ht.ne'))
    field_simp [ht_pow_ne, hG]; ring
  simpa using (hzero.add_const 1).congr' (heq.mono fun _ h ↦ h.symm)

/-- Quantitative small-`s` remainder bound for `Complex.upperIncompleteGamma z s` in the strip
`-1 < z.re < 0`:
`‖Γ(z, s) - (Γ(z) - s^z / z)‖ ≤ ((1 + 1 / (1 + z.re)) / ‖z‖) * s ^ (1 + z.re)`. -/
theorem norm_upperIncompleteGamma_sub_le {z : ℂ} (hz0 : -1 < z.re) (hz1 : z.re < 0)
    {s : ℝ} (hs : 0 < s) :
    ‖Complex.upperIncompleteGamma z s - (Complex.Gamma z - (s : ℂ) ^ z / z)‖ ≤
      (1 + 1 / (1 + z.re)) / ‖z‖ * s ^ (1 + z.re) := by
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz1
  have hsC : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  have hβ_re : (-z).re < 1 := by simp; linarith
  have hs_cancel : (s : ℂ) ^ z * (s : ℂ) ^ (-z) = 1 := by
    rw [← cpow_add _ _ hsC, add_neg_cancel, cpow_zero]
  have hid : Complex.upperIncompleteGamma z s - (Complex.Gamma z - (s : ℂ) ^ z / z) =
      ((s : ℂ) ^ z / z) *
        ((1 - paretoLaplaceTransform (-z) s) - (s : ℂ) ^ (-z) * Complex.Gamma (1 - (-z))) := by
    have hG : Complex.Gamma (1 - (-z)) = z * Complex.Gamma z := by
      rw [sub_neg_eq_add, add_comm, Complex.Gamma_add_one z hz_ne]
    rw [paretoLaplaceTransform_eq_upperIncompleteGamma (-z) hs, neg_neg, hG]
    field_simp [hz_ne]
    linear_combination (z * Complex.Gamma z - z * Complex.upperIncompleteGamma z s) * hs_cancel
  rw [hid, norm_mul, norm_div, norm_cpow_eq_rpow_re_of_pos hs]
  have hbound := norm_one_sub_paretoLaplaceTransform_sub_le hβ_re hs
  rw [neg_re, show 1 - -z.re = 1 + z.re by ring] at hbound
  have hs1 : s ^ z.re * s = s ^ (1 + z.re) := by
    nth_rewrite 2 [← Real.rpow_one s]; rw [← Real.rpow_add hs, add_comm]
  calc (s ^ z.re / ‖z‖) *
        ‖(1 - paretoLaplaceTransform (-z) s) - (s : ℂ) ^ (-z) * Complex.Gamma (1 - (-z))‖
    _ ≤ (s ^ z.re / ‖z‖) * ((1 + 1 / (1 + z.re)) * s) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = (1 + 1 / (1 + z.re)) / ‖z‖ * (s ^ z.re * s) := by ring
    _ = (1 + 1 / (1 + z.re)) / ‖z‖ * s ^ (1 + z.re) := by rw [hs1]

/-- Small-`s` asymptotic expansion `Γ(z, s) - (Γ(z) - s^z / z) → 0` as `s → 0⁺` for
`-1 < z.re < 0`. -/
theorem tendsto_upperIncompleteGamma_sub {z : ℂ} (hz0 : -1 < z.re) (hz1 : z.re < 0) :
    Tendsto (fun s : ℝ ↦ Complex.upperIncompleteGamma z s - (Complex.Gamma z - (s : ℂ) ^ z / z))
      (𝓝[>] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hre : 0 < 1 + z.re := by linarith
  have h1 : Tendsto (fun s : ℝ ↦ s ^ (1 + z.re)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hre.ne'] using
      ((continuousAt_rpow_const (0 : ℝ) (1 + z.re) (Or.inr hre.le)).tendsto.mono_left
        nhdsWithin_le_nhds)
  have hpow : Tendsto (fun s : ℝ ↦ (1 + 1 / (1 + z.re)) / ‖z‖ * s ^ (1 + z.re))
      (𝓝[>] 0) (𝓝 0) := by simpa using h1.const_mul ((1 + 1 / (1 + z.re)) / ‖z‖)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  exact norm_upperIncompleteGamma_sub_le hz0 hz1 hs

/-! ### 3. Counterexamples for Sign, Strip, and Endpoint Boundary Conditions -/

private lemma upperIncompleteGamma_half_lower_bound {s : ℝ} (hs : 0 < s) :
    2 * s ^ (-1 / 2 : ℝ) <
      (Complex.upperIncompleteGamma (-1 / 2 : ℂ) s -
        (Complex.Gamma (-1 / 2 : ℂ) + (s : ℂ) ^ (-1 / 2 : ℂ) / (-1 / 2 : ℂ))).re := by
  have hreal_ug : Complex.upperIncompleteGamma (-1 / 2 : ℂ) s =
      (Real.upperIncompleteGamma (-1 / 2) s : ℂ) := by
    simpa using (Complex.ofReal_upperIncompleteGamma (-1 / 2 : ℝ) s).symm
  have hpos_ug : 0 < Real.upperIncompleteGamma (-1 / 2) s :=
    Real.upperIncompleteGamma_pos_of_pos_right hs
  have hG_add : Complex.Gamma (1 / 2 : ℂ) = (-1 / 2 : ℂ) * Complex.Gamma (-1 / 2 : ℂ) := by
    rw [← show (-1 / 2 : ℂ) + 1 = 1 / 2 by ring, Complex.Gamma_add_one (-1 / 2 : ℂ) (by norm_num)]
  have hG_re : (Complex.Gamma (-1 / 2 : ℂ)).re = -2 * Real.Gamma (1 / 2) := by
    have hhalf : Complex.Gamma (1 / 2 : ℂ) = (Real.Gamma (1 / 2) : ℂ) := by
      simpa using Complex.Gamma_ofReal (1 / 2 : ℝ)
    have hG_eq : Complex.Gamma (-1 / 2 : ℂ) = -2 * (Real.Gamma (1 / 2) : ℂ) := by
      linear_combination 2 * hG_add - 2 * hhalf
    rw [hG_eq]; simp
  have hG_neg : (Complex.Gamma (-1 / 2 : ℂ)).re < 0 := by
    rw [hG_re]; linarith [Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hpow : ((s : ℂ) ^ (-1 / 2 : ℂ) / (-1 / 2 : ℂ)).re = -2 * s ^ (-1 / 2 : ℝ) := by
    have h1 : (s : ℂ) ^ (-1 / 2 : ℂ) = ((s ^ (-1 / 2 : ℝ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow hs.le]; push_cast; rfl
    have hdiv : ((s ^ (-1 / 2 : ℝ) : ℝ) : ℂ) / (-1 / 2 : ℂ) =
        ((-2 * s ^ (-1 / 2 : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [h1, hdiv, ofReal_re]
  rw [hreal_ug, sub_re, add_re, ofReal_re, hpow]; linarith

/-- Explicit counterexample to replacing `- s^z / z` with `+ s^z / z` in the incomplete-Gamma
remainder bound: at `z = -1 / 2` and `s = 1 / 4`, the remainder bound fails with `+ s^z / z`. -/
theorem upperIncompleteGamma_plus_sign_counterexample :
    (-1 : ℝ) < (-1 / 2 : ℂ).re ∧ (-1 / 2 : ℂ).re < 0 ∧ (0 : ℝ) < 1 / 4 ∧
      ¬ (‖Complex.upperIncompleteGamma (-1 / 2 : ℂ) (1 / 4) -
            (Complex.Gamma (-1 / 2 : ℂ) + ((1 / 4 : ℝ) : ℂ) ^ (-1 / 2 : ℂ) / (-1 / 2 : ℂ))‖ ≤
        (1 + 1 / (1 + (-1 / 2 : ℂ).re)) / ‖(-1 / 2 : ℂ)‖ *
          (1 / 4 : ℝ) ^ (1 + (-1 / 2 : ℂ).re)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun hle ↦ ?_⟩
  have hlow := upperIncompleteGamma_half_lower_bound (by norm_num : (0 : ℝ) < 1 / 4)
  have hre_le := Complex.re_le_norm (Complex.upperIncompleteGamma (-1 / 2 : ℂ) (1 / 4) -
    (Complex.Gamma (-1 / 2 : ℂ) + ((1 / 4 : ℝ) : ℂ) ^ (-1 / 2 : ℂ) / (-1 / 2 : ℂ)))
  have hnorm : ‖(-1 / 2 : ℂ)‖ = 1 / 2 := by
    rw [show (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by push_cast; rfl, norm_real]; norm_num
  have hpow1 : (1 / 4 : ℝ) ^ (1 + (-1 / 2 : ℂ).re) = 1 / 2 := by
    simp only [neg_re, div_ofNat_re, one_re]
    rw [show (1 : ℝ) + -1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrhs : (1 + 1 / (1 + (-1 / 2 : ℂ).re)) / ‖(-1 / 2 : ℂ)‖ *
      (1 / 4 : ℝ) ^ (1 + (-1 / 2 : ℂ).re) = 3 := by
    rw [hnorm, hpow1]; simp only [neg_re, div_ofNat_re, one_re]; norm_num
  have hpow2 : 2 * (1 / 4 : ℝ) ^ (-1 / 2 : ℝ) = 4 := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      ← Real.sqrt_eq_rpow, show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  linarith

/-- Non-convergence of `Γ(-1 / 2, s) - (Γ(-1 / 2) + s^{-1 / 2} / (-1 / 2))` to `0` as `s → 0⁺`. -/
theorem not_tendsto_upperIncompleteGamma_add :
    ¬ Tendsto (fun s : ℝ ↦ Complex.upperIncompleteGamma (-1 / 2 : ℂ) s -
        (Complex.Gamma (-1 / 2 : ℂ) + (s : ℂ) ^ (-1 / 2 : ℂ) / (-1 / 2 : ℂ)))
      (𝓝[>] 0) (𝓝 0) := by
  intro ht
  have hre : Tendsto (fun s : ℝ ↦ (Complex.upperIncompleteGamma (-1 / 2 : ℂ) s -
        (Complex.Gamma (-1 / 2 : ℂ) + (s : ℂ) ^ (-1 / 2 : ℂ) / (-1 / 2 : ℂ))).re)
      (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.continuous_re.continuousAt.tendsto).comp ht
  obtain ⟨s, hs0, hs1⟩ := ((hre.eventually (Iio_mem_nhds zero_lt_one)).and
    (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4))).exists
  have hlow := upperIncompleteGamma_half_lower_bound hs1.1
  have hpow_gt : (1 : ℝ) < s ^ (-1 / 2 : ℝ) := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hs1.1.le,
      one_lt_inv₀ (Real.rpow_pos_of_pos hs1.1 _)]
    exact Real.rpow_lt_one hs1.1.le (lt_trans hs1.2 (by norm_num)) (by norm_num)
  linarith

/-- Failure of the two-term small-`s` incomplete-Gamma asymptotic outside `-1 < Re(z) < 0`: at
`z = -3 / 2`, `Γ(-3 / 2, s) - (Γ(-3 / 2) - s^{-3 / 2} / (-3 / 2))` does not tend to `0` as
`s → 0⁺`. -/
theorem not_tendsto_upperIncompleteGamma_sub_neg_three_halves :
    ¬ Tendsto
      (fun s : ℝ ↦
        Complex.upperIncompleteGamma (-3 / 2 : ℂ) s -
          (Complex.Gamma (-3 / 2 : ℂ) - (s : ℂ) ^ (-3 / 2 : ℂ) / (-3 / 2 : ℂ)))
      (𝓝[>] 0) (𝓝 0) := by
  intro ht
  have hhalf := tendsto_upperIncompleteGamma_sub
    (z := (-1 / 2 : ℂ)) (by norm_num) (by norm_num)
  have hcomb : Tendsto
      (fun s : ℝ ↦
        (-3 / 2 : ℂ) * (Complex.upperIncompleteGamma (-3 / 2 : ℂ) s -
            (Complex.Gamma (-3 / 2 : ℂ) - (s : ℂ) ^ (-3 / 2 : ℂ) / (-3 / 2 : ℂ))) -
          (Complex.upperIncompleteGamma (-1 / 2 : ℂ) s -
            (Complex.Gamma (-1 / 2 : ℂ) - (s : ℂ) ^ (-1 / 2 : ℂ) / (-1 / 2 : ℂ))))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (ht.const_mul (-3 / 2 : ℂ)).sub hhalf
  have hre : Tendsto
      (fun s : ℝ ↦
        ((-3 / 2 : ℂ) * (Complex.upperIncompleteGamma (-3 / 2 : ℂ) s -
            (Complex.Gamma (-3 / 2 : ℂ) - (s : ℂ) ^ (-3 / 2 : ℂ) / (-3 / 2 : ℂ))) -
          (Complex.upperIncompleteGamma (-1 / 2 : ℂ) s -
            (Complex.Gamma (-1 / 2 : ℂ) - (s : ℂ) ^ (-1 / 2 : ℂ) / (-1 / 2 : ℂ)))).re)
      (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.continuous_re.continuousAt.tendsto).comp hcomb
  obtain ⟨s, hs_lt, hs_mem⟩ := ((hre.eventually (Iio_mem_nhds zero_lt_one)).and
    (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4))).exists
  have hs : 0 < s := hs_mem.1
  have hrec := Complex.upperIncompleteGamma_add_one_of_pos_right (-3 / 2 : ℂ) hs
  rw [show (-3 / 2 : ℂ) + 1 = (-1 / 2 : ℂ) by ring] at hrec
  have hG := Complex.Gamma_add_one (-3 / 2 : ℂ) (by norm_num)
  rw [show (-3 / 2 : ℂ) + 1 = (-1 / 2 : ℂ) by ring] at hG
  have hid :
      (-3 / 2 : ℂ) * (Complex.upperIncompleteGamma (-3 / 2 : ℂ) s -
          (Complex.Gamma (-3 / 2 : ℂ) - (s : ℂ) ^ (-3 / 2 : ℂ) / (-3 / 2 : ℂ))) -
        (Complex.upperIncompleteGamma (-1 / 2 : ℂ) s -
          (Complex.Gamma (-1 / 2 : ℂ) - (s : ℂ) ^ (-1 / 2 : ℂ) / (-1 / 2 : ℂ))) =
        2 * (s : ℂ) ^ (-1 / 2 : ℂ) +
          (s : ℂ) ^ (-3 / 2 : ℂ) * (1 - Complex.exp (-(s : ℂ))) := by
    linear_combination -hrec + hG
  have hreal_rhs :
      (2 * (s : ℂ) ^ (-1 / 2 : ℂ) +
        (s : ℂ) ^ (-3 / 2 : ℂ) * (1 - Complex.exp (-(s : ℂ)))).re =
        2 * s ^ (-1 / 2 : ℝ) + s ^ (-3 / 2 : ℝ) * (1 - Real.exp (-s)) := by
    have hp1 : (s : ℂ) ^ (-1 / 2 : ℂ) = ((s ^ (-1 / 2 : ℝ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow hs.le]; push_cast; rfl
    have hp3 : (s : ℂ) ^ (-3 / 2 : ℂ) = ((s ^ (-3 / 2 : ℝ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow hs.le]; push_cast; rfl
    rw [hp1, hp3, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
    norm_cast
  have hpow_gt : (1 : ℝ) < s ^ (-1 / 2 : ℝ) := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hs.le,
      one_lt_inv₀ (Real.rpow_pos_of_pos hs _)]
    exact Real.rpow_lt_one hs.le (lt_trans hs_mem.2 (by norm_num)) (by norm_num)
  have hterm_nonneg : 0 ≤ s ^ (-3 / 2 : ℝ) * (1 - Real.exp (-s)) :=
    mul_nonneg (Real.rpow_nonneg hs.le _)
      (sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 hs.le)))
  have hlt1 : 2 * s ^ (-1 / 2 : ℝ) + s ^ (-3 / 2 : ℝ) * (1 - Real.exp (-s)) < 1 := by
    simpa [hid, hreal_rhs] using hs_lt
  linarith

/-- Witness that `z = -3 / 2` satisfies `Re(z) < 0` and avoids all nonpositive-integer poles of
`Complex.Gamma`, yet violates the two-term small-`s` incomplete-Gamma asymptotic. -/
theorem upperIncompleteGamma_neg_three_halves_counterexample :
    (-3 / 2 : ℂ).re < 0 ∧ (∀ n : ℕ, (-3 / 2 : ℂ) ≠ -(n : ℂ)) ∧
      ¬ Tendsto
        (fun s : ℝ ↦
          Complex.upperIncompleteGamma (-3 / 2 : ℂ) s -
            (Complex.Gamma (-3 / 2 : ℂ) - (s : ℂ) ^ (-3 / 2 : ℂ) / (-3 / 2 : ℂ)))
        (𝓝[>] 0) (𝓝 0) := by
  refine ⟨by norm_num, fun n hn ↦ ?_,
    not_tendsto_upperIncompleteGamma_sub_neg_three_halves⟩
  have hre : (-3 / 2 : ℝ) = -(n : ℝ) := by
    simpa using congr_arg Complex.re hn
  have hnat : 2 * n = 3 := by exact_mod_cast (by linarith : (2 * (n : ℝ)) = 3)
  omega

/-- Logarithmic divergence of the difference quotient `(1 - Re(φ_1(t))) / t → +∞` as `t → 0⁺` at
the endpoint `β = 1`. -/
theorem tendsto_one_sub_paretoLaplaceTransform_one_div_atTop :
    Tendsto (fun t : ℝ ↦ (1 - (paretoLaplaceTransform 1 t).re) / t) (𝓝[>] 0) atTop := by
  have hlog : Tendsto (fun t : ℝ ↦ Real.exp (-1) * (-Real.log t)) (𝓝[>] 0) atTop :=
    Tendsto.const_mul_atTop (Real.exp_pos (-1))
      (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  refine tendsto_atTop_mono' _ ?_ hlog
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := ht.2
  have hrec := Complex.upperIncompleteGamma_add_one_of_pos_right (-1 : ℂ) ht0
  rw [neg_add_cancel] at hrec
  have hplt := paretoLaplaceTransform_eq_upperIncompleteGamma 1 ht0
  rw [one_mul, Complex.cpow_one] at hplt
  have hinv : (t : ℂ) * (t : ℂ) ^ (-1 : ℂ) = 1 := by
    rw [Complex.cpow_neg_one, mul_inv_cancel₀ (ofReal_ne_zero.2 ht0.ne')]
  have hid : 1 - paretoLaplaceTransform 1 t =
      (1 - (Real.exp (-t) : ℂ)) + (t : ℂ) * Complex.upperIncompleteGamma 0 t := by
    rw [Complex.ofReal_exp, Complex.ofReal_neg]
    linear_combination -(t : ℂ) * hrec - hplt - Complex.exp (-(t : ℂ)) * hinv
  have hug0 : Complex.upperIncompleteGamma 0 t = (Real.upperIncompleteGamma 0 t : ℂ) := by
    simpa using (Complex.ofReal_upperIncompleteGamma 0 t).symm
  have hre_eq : (1 - (paretoLaplaceTransform 1 t).re) / t =
      (1 - Real.exp (-t)) / t + Real.upperIncompleteGamma 0 t := by
    have hre1 : 1 - (paretoLaplaceTransform 1 t).re =
        (1 - Real.exp (-t)) + t * Real.upperIncompleteGamma 0 t := by
      have h := congr_arg Complex.re hid
      rw [hug0] at h
      simp only [sub_re, add_re, one_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero] at h
      exact h
    rw [hre1, add_div, mul_div_cancel_left₀ _ ht0.ne']
  have hnonneg : 0 ≤ (1 - Real.exp (-t)) / t :=
    div_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 ht0.le))) ht0.le
  have hug_low : Real.exp (-1) * (-Real.log t) ≤ Real.upperIncompleteGamma 0 t := by
    rw [Real.upperIncompleteGamma_eq_integral ht0.le]
    have hint_Ioi : IntegrableOn (fun u : ℝ ↦ u ^ ((0 : ℝ) - 1) * Real.exp (-u)) (Ioi t) :=
      Real.integrableOn_rpow_mul_exp_neg_Ioi ht0
    have hsub_le :
        ∫ u in Ioc t 1, u ^ ((0 : ℝ) - 1) * Real.exp (-u) ≤
          ∫ u in Ioi t, u ^ ((0 : ℝ) - 1) * Real.exp (-u) := by
      refine setIntegral_mono_set hint_Ioi ?_
        (Eventually.of_forall fun _ hx ↦ Ioc_subset_Ioi_self hx)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : t < u)
      exact mul_nonneg (Real.rpow_nonneg (ht0.trans hu).le _) (Real.exp_nonneg _)
    have hint_low : IntegrableOn (fun u : ℝ ↦ Real.exp (-1) * u⁻¹) (Ioc t 1) := by
      refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
      exact continuousOn_const.mul (continuousOn_inv₀.mono fun u hu ↦ (ht0.trans_le hu.1).ne')
    have hmono :
        ∫ u in Ioc t 1, Real.exp (-1) * u⁻¹ ≤
          ∫ u in Ioc t 1, u ^ ((0 : ℝ) - 1) * Real.exp (-u) := by
      refine setIntegral_mono_on hint_low (hint_Ioi.mono_set Ioc_subset_Ioi_self)
        measurableSet_Ioc fun u hu ↦ ?_
      have hu0 : 0 < u := ht0.trans hu.1
      rw [zero_sub, Real.rpow_neg_one, mul_comm]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg hu.2)) (inv_nonneg.2 hu0.le)
    have heval : ∫ u in Ioc t 1, Real.exp (-1) * u⁻¹ = Real.exp (-1) * (-Real.log t) := by
      rw [← intervalIntegral.integral_of_le ht1.le, intervalIntegral.integral_const_mul,
        integral_inv_of_pos ht0 zero_lt_one, one_div, Real.log_inv]
    exact heval.symm.trans_le (hmono.trans hsub_le)
  rw [hre_eq]
  linarith

/-- Non-convergence of `(1 - φ_1(t)) / t` to any finite complex limit `C` as `t → 0⁺`. -/
theorem not_tendsto_one_sub_paretoLaplaceTransform_one_div (C : ℂ) :
    ¬ Tendsto (fun t : ℝ ↦ (1 - paretoLaplaceTransform 1 t) / (t : ℂ)) (𝓝[>] 0) (𝓝 C) := by
  intro ht
  have hre :
      Tendsto (fun t : ℝ ↦ (1 - (paretoLaplaceTransform 1 t).re) / t) (𝓝[>] 0) (𝓝 C.re) := by
    have hcomp := (Complex.continuous_re.continuousAt.tendsto).comp ht
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp [Complex.div_ofReal_re]
  have hgt := tendsto_one_sub_paretoLaplaceTransform_one_div_atTop.eventually_gt_atTop (C.re + 1)
  have hlt := hre.eventually (Iio_mem_nhds (by linarith : C.re < C.re + 1))
  obtain ⟨t, ht_gt, ht_lt⟩ := (hgt.and hlt).exists
  linarith [mem_Iio.1 ht_lt]

/-! ### 4. Asymptotic Principal Eigenmode (`k = 1`) -/

/-- Asymptotic principal eigenvalue `λ_1 = -α Γ(-α / 2) √n` of the expected adjacency matrix. -/
def principalEigenvalue (α : ℝ) (n : ℕ) : ℝ := -α * Real.Gamma (-(α / 2)) * Real.sqrt n

/-- Definitional formula for `principalEigenvalue`. -/
theorem principalEigenvalue_def (α : ℝ) (n : ℕ) :
    principalEigenvalue α n = -α * Real.Gamma (-(α / 2)) * Real.sqrt n := by
  rfl

/-- Equivalent positive-Gamma representation `λ_1 = 2 Γ(1 - α / 2) √n` for `0 < α`. -/
theorem principalEigenvalue_eq {α : ℝ} (hα : 0 < α) (n : ℕ) :
    principalEigenvalue α n = 2 * Real.Gamma (1 - α / 2) * Real.sqrt n := by
  have hrec := Real.Gamma_add_one (neg_ne_zero.2 (half_pos hα).ne')
  rw [show -(α / 2) + 1 = 1 - α / 2 by ring] at hrec
  rw [principalEigenvalue_def, hrec]; ring

/-- Strict positivity of `principalEigenvalue α n` for `0 < α < 1` and `1 ≤ n`. -/
theorem principalEigenvalue_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {n : ℕ} (hn : 1 ≤ n) :
    0 < principalEigenvalue α n := by
  rw [principalEigenvalue_eq hα0]
  exact mul_pos (mul_pos two_pos (Real.Gamma_pos_of_pos (by linarith)))
    (Real.sqrt_pos.2 (Nat.cast_pos.2 hn))

/-- Asymptotic principal eigenmode scaling at `β = α / 2`: for `0 < α < 1` and `0 < x`,
`Π_{α, ε_n}[ν_{α, α / 2}](x) / ((λ_1 / n) ν_{α, α / 2}(x)) → 1` as `n → ∞`. -/
theorem tendsto_msmIntegralOp_msmTestFn_half {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {x : ℝ} (hx : 0 < x) :
    Tendsto
      (fun n : ℕ ↦
        msmIntegralOp α (msmScale α n) (msmTestFn α (α / 2)) x /
          (((principalEigenvalue α n : ℂ) / (n : ℂ)) * msmTestFn α (α / 2) x))
      atTop (𝓝 1) := by
  let β : ℂ := ((α / 2 : ℝ) : ℂ)
  have hβ_re : 0 < β.re := by simp [β, hα0]
  have hβ_lt : β.re < 1 := by simp [β]; linarith
  have hscale_x : Tendsto (fun n : ℕ ↦ msmScale α n * x) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have ht := (tendsto_msmScale_atTop hα0).mono_right nhdsWithin_le_nhds
      simpa using ht.mul_const x
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn; exact mul_pos (msmScale_pos hn) hx
  refine ((tendsto_one_sub_paretoLaplaceTransform_div hβ_lt).comp hscale_x).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n (hn : 1 ≤ n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hnC : (n : ℂ) ≠ 0 := ofReal_ne_zero.2 hn_pos.ne'
  have hβ_eq : ((α : ℂ) / 2) = β := by simp [β]
  rw [hβ_eq, msmIntegralOp_msmTestFn hα0 hβ_re (msmScale_pos hn) hx]
  refine congrArg₂ (· / ·) rfl ?_
  have hGamma : Complex.Gamma (1 - β) = (Real.Gamma (1 - α / 2) : ℂ) := by
    rw [show 1 - β = ((1 - α / 2 : ℝ) : ℂ) by simp [β], Complex.Gamma_ofReal]
  have htx : ((msmScale α n * x : ℝ) : ℂ) ^ β = ((n : ℂ) ^ (-1 / 2 : ℂ)) * (x : ℂ) ^ β := by
    rw [Complex.ofReal_mul, mul_cpow_ofReal_nonneg (msmScale_pos hn).le hx.le]
    congr 1; rw [msmScale_def, ← Complex.cpow_mul_ofReal_nonneg hn_pos.le (-(1 / α)) β]
    congr 1; simp only [β]; push_cast; field_simp [hα0.ne']
  have hsqrt : ((Real.sqrt n : ℝ) : ℂ) / (n : ℂ) = (n : ℂ) ^ (-1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hn_pos.le,
      show (-1 / 2 : ℂ) = (1 / 2 : ℂ) - 1 by ring, Complex.cpow_sub _ _ hnC, Complex.cpow_one]
    push_cast; rfl
  have hsub_exp : (α : ℂ) - β = β := by simp [β]; ring
  have hcoeff : β / (α : ℂ) = 1 / 2 := by
    simp only [β]; push_cast; field_simp [ofReal_ne_zero.2 hα0.ne']
  rw [principalEigenvalue_eq hα0, msmTestFn_apply, htx, hGamma, hsub_exp, hcoeff]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
  calc (n : ℂ) ^ (-1 / 2 : ℂ) * (x : ℂ) ^ β * (Real.Gamma (1 - α / 2) : ℂ)
    _ = (Real.Gamma (1 - α / 2) : ℂ) * (((Real.sqrt n : ℝ) : ℂ) / (n : ℂ)) * (x : ℂ) ^ β := by
        rw [hsqrt]; ring
    _ = 2 * (Real.Gamma (1 - α / 2) : ℂ) * (Real.sqrt n : ℂ) / (n : ℂ) *
          (1 / 2 * (x : ℂ) ^ β) := by ring

/-- Deterministic quantile principal eigenvector evaluation: for `0 < α` and `1 ≤ j`,
`Re(ν_{α, α / 2}(x_j)) = (1 / 2) √(n / j)` at `x_j = detParetoWeight α n j`. -/
theorem msmTestFn_half_detParetoWeight {α : ℝ} (hα : 0 < α) (n : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    (msmTestFn α (α / 2) (detParetoWeight α n j)).re =
      (1 / 2) * Real.sqrt ((n : ℝ) / (j : ℝ)) := by
  have hj0 : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.2 hj
  have hwt_nn : 0 ≤ detParetoWeight α n j := detParetoWeight_nonneg α n j
  have hsub : (α : ℂ) - (α : ℂ) / 2 = ((α / 2 : ℝ) : ℂ) := by push_cast; ring
  have hdiv : ((α : ℂ) / 2) / (α : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    push_cast; field_simp [ofReal_ne_zero.2 hα.ne']
  rw [msmTestFn_apply, hsub, hdiv, ← Complex.ofReal_cpow hwt_nn, ← Complex.ofReal_mul, ofReal_re,
    detParetoWeight_def]
  congr 1
  by_cases hn : n = 0
  · subst hn
    rw [Nat.cast_zero, zero_div, one_div, Real.zero_rpow (inv_ne_zero hα.ne'),
      Real.zero_rpow (half_pos hα).ne', Real.sqrt_zero]
  · have hdiv_pos : 0 < (n : ℝ) / (j : ℝ) := div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)) hj0
    rw [← Real.rpow_mul hdiv_pos.le, show (1 / α) * (α / 2) = 1 / 2 by field_simp [hα.ne'],
      Real.sqrt_eq_rpow]

end Papers.arxiv_2509_12407

end
