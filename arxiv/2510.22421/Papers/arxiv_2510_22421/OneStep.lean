module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayantan Choudhury, Nicolas Loizou,
   "Extragradient Method for $(L_0, L_1)$-Lipschitz Root-finding Problems", arXiv:2510.22421,
   https://arxiv.org/abs/2510.22421v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_22421/README.md.
-/

public import Papers.arxiv_2510_22421.Defs

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2510_22421.PropEquiv
import Papers.arxiv_2510_22421.SegmentIntegral
import Papers.arxiv_2510_22421.TechLemmas

/-!
# Strong-Monotonicity Bounds and One-Step Extragradient Lemmas (`arXiv:2510.22421`)

Formalizes Appendix D.2 strong-monotonicity Lipschitz lower bounds (`μ ≤ L₀ + L₁ ‖F x‖^α`,
`μ ≤ L₀`, `μ ≤ K₀`), the three one-step extragradient descent lemmas
(`\eqref{eq:strong_monotone_EG}`, `\eqref{eq:monotone_EG}`, and weak Minty with `ω = γ / 2`),
and shared adaptive step-size Lipschitz bounds for `stepAlpha1` and `stepMono01` from
Sayantan Choudhury and Nicolas Loizou, *Extragradient Method for $(L_0, L_1)$-Lipschitz
Root-finding Problems* (`arXiv:2510.22421`).

## Main declarations

- `Papers.arxiv_2510_22421.mu_le_L0_add_mul_rpow_of_isAlphaSymL0L1`
- `Papers.arxiv_2510_22421.mu_le_L0_of_eq_zero`
- `Papers.arxiv_2510_22421.mu_le_propK0_of_eq_zero`
- `Papers.arxiv_2510_22421.extragradient_strongMono_oneStep`: `\eqref{eq:strong_monotone_EG}`.
- `Papers.arxiv_2510_22421.extragradient_mono_oneStep`: `\eqref{eq:monotone_EG}`.
- `Papers.arxiv_2510_22421.extragradient_weakMinty_oneStep`: weak Minty one-step inequality.
- `Papers.arxiv_2510_22421.stepAlpha1_norm_sub_le`,
  `Papers.arxiv_2510_22421.stepAlpha1_sq_norm_sub_le`
- `Papers.arxiv_2510_22421.stepMono01_norm_sub_le`,
  `Papers.arxiv_2510_22421.stepMono01_sq_norm_sub_le`

## Source correspondence

- Appendix D.2 (lines 1518, 1638): `mu_le_L0_add_mul_rpow_of_isAlphaSymL0L1`,
  `mu_le_L0_of_eq_zero`, `mu_le_propK0_of_eq_zero`.
- Lemma (`\eqref{eq:strong_monotone_EG}`): `extragradient_strongMono_oneStep`.
- Lemma (`\eqref{eq:monotone_EG}`): `extragradient_mono_oneStep`.
- Appendix D.4 one-step inequality: `extragradient_weakMinty_oneStep`.
- Appendix D.3/D.4 step-size error control: `stepAlpha1_sq_norm_sub_le`,
  `stepMono01_sq_norm_sub_le`.

## Formalization Notes

None in this module; `stepMono01_sq_norm_sub_le` supplies the sharp `1 / 8` squared-error ratio
used in `Monotone.lean` and `WeakMinty.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2510_22421

open Filter Set
open scoped InnerProductSpace Topology

section StrongMonotonicityBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]

/-- Strong monotonicity implies `μ ≤ L₀ + L₁ * ‖F x‖ ^ α` at every `x : E` on any nontrivial
real inner product space (Appendix D.2, line 1518). -/
theorem mu_le_L0_add_mul_rpow_of_isAlphaSymL0L1 {α L₀ L₁ μ : ℝ} {F : E → E}
    (hF : IsAlphaSymL0L1 α L₀ L₁ F) (hsm : IsStronglyMonotoneOperator μ F) (x : E) :
    μ ≤ L₀ + L₁ * ‖F x‖ ^ α := by
  have hα0 : 0 < α := hF.alpha_pos
  have hL₀ : 0 ≤ L₀ := hF.L₀_nonneg
  have hL₁ : 0 ≤ L₁ := hF.L₁_nonneg
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  set unit : E := ‖v‖⁻¹ • v
  have hunit : ‖unit‖ = 1 := by simp [unit, norm_smul, hv]
  have hint := (isAlphaSymL0L1_iff_integral hF.continuousOn_segment).mp hF |>.2.2.2.2
  have hbound : ∀ t : ℝ, 0 < t →
      μ ≤ L₀ + L₁ * ∫ θ in (0 : ℝ)..1, ‖F (x + (θ * t) • unit)‖ ^ α := by
    intro t ht
    have hsm_t := hsm (x + t • unit) x
    have hdiff : (x + t • unit) - x = t • unit := by module
    have hnorm_tu : ‖t • unit‖ = t := by
      rw [norm_smul, Real.norm_of_nonneg ht.le, hunit, mul_one]
    rw [hdiff, hnorm_tu] at hsm_t
    have hcs := abs_real_inner_le_norm (F (x + t • unit) - F x) (t • unit)
    rw [hnorm_tu] at hcs
    have hlip := hint (x + t • unit) x
    have hseg_eq : ∀ θ : ℝ, θ • (x + t • unit) + (1 - θ) • x = x + (θ * t) • unit :=
      fun θ ↦ by module
    simp_rw [hseg_eq, hdiff, hnorm_tu] at hlip
    have hineq : μ * t ^ 2 ≤
        (L₀ + L₁ * ∫ θ in (0 : ℝ)..1, ‖F (x + (θ * t) • unit)‖ ^ α) * t ^ 2 := by
      have h1 : μ * t ^ 2 ≤ ⟪F (x + t • unit) - F x, t • unit⟫_ℝ := hsm_t
      have h2 : ⟪F (x + t • unit) - F x, t • unit⟫_ℝ ≤ ‖F (x + t • unit) - F x‖ * t :=
        (le_abs_self _).trans hcs
      have h3 : ‖F (x + t • unit) - F x‖ * t ≤
          (L₀ + L₁ * ∫ θ in (0 : ℝ)..1, ‖F (x + (θ * t) • unit)‖ ^ α) * t * t :=
        mul_le_mul_of_nonneg_right hlip ht.le
      linarith [show (L₀ + L₁ * ∫ θ in (0 : ℝ)..1, ‖F (x + (θ * t) • unit)‖ ^ α) * t * t =
        (L₀ + L₁ * ∫ θ in (0 : ℝ)..1, ‖F (x + (θ * t) • unit)‖ ^ α) * t ^ 2 by ring]
    exact le_of_mul_le_mul_right hineq (sq_pos_of_pos ht)
  have hcont_ray : Continuous (fun s : ℝ ↦ ‖F (x + s • unit)‖ ^ α) :=
    ((hF.continuous_line x unit).norm).rpow_const fun _ ↦ Or.inr hα0.le
  by_contra hlt
  push Not at hlt
  set gap := μ - (L₀ + L₁ * ‖F x‖ ^ α)
  have hgap_pos : 0 < gap := sub_pos.mpr hlt
  have hL₁_pos : 0 < L₁ := by
    by_contra hle
    have hL₁0 : L₁ = 0 := le_antisymm (not_lt.mp hle) hL₁
    have h1 := hbound 1 one_pos
    rw [hL₁0, zero_mul, add_zero] at h1
    rw [hL₁0, zero_mul, add_zero] at hlt
    linarith
  have hca := hcont_ray.continuousAt (x := (0 : ℝ))
  rw [Metric.continuousAt_iff] at hca
  obtain ⟨δ, hδ_pos, hδ⟩ := hca (gap / (2 * L₁)) (div_pos hgap_pos (by positivity))
  set t := min δ 1 / 2
  have ht_pos : 0 < t := by positivity
  have hdist : ∀ θ ∈ Icc (0 : ℝ) 1, ‖F (x + (θ * t) • unit)‖ ^ α ≤
      ‖F x‖ ^ α + gap / (2 * L₁) := fun θ hθ ↦ by
    have hθt : dist (θ * t) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hθ.1 ht_pos.le)]
      have h1 : θ * t ≤ 1 * t := mul_le_mul_of_nonneg_right hθ.2 ht_pos.le
      have h2 : t < δ := by
        have hmin : min δ 1 ≤ δ := min_le_left δ 1
        dsimp only [t]
        linarith
      exact h1.trans_lt (by simpa [one_mul] using h2)
    have hd := hδ hθt
    rw [Real.dist_eq, zero_smul, add_zero] at hd
    linarith [(abs_lt.mp hd).2]
  have hint_const : ∫ θ in (0 : ℝ)..1, ‖F (x + (θ * t) • unit)‖ ^ α ≤
      ‖F x‖ ^ α + gap / (2 * L₁) := by
    have hint_f : IntervalIntegrable (fun θ : ℝ ↦ ‖F (x + (θ * t) • unit)‖ ^ α)
        MeasureTheory.MeasureSpace.volume 0 1 :=
      (hcont_ray.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 1
    have hm := intervalIntegral.integral_mono_on zero_le_one hint_f intervalIntegrable_const hdist
    simpa using hm
  have hb := hbound t ht_pos
  have hmul : L₁ * (‖F x‖ ^ α + gap / (2 * L₁)) = L₁ * ‖F x‖ ^ α + gap / 2 := by
    field_simp [hL₁_pos.ne']
  nlinarith [hb, hint_const, hmul]

/-- At any root `F xStar = 0`, `μ ≤ L₀` (assuming `α`-symmetric `(L₀, L₁)`-Lipschitzness and
`μ`-strong monotonicity on a nontrivial inner product space). -/
theorem mu_le_L0_of_eq_zero {α L₀ L₁ μ : ℝ} {F : E → E}
    (hF : IsAlphaSymL0L1 α L₀ L₁ F) (hsm : IsStronglyMonotoneOperator μ F) {xStar : E}
    (hxStar : F xStar = 0) :
    μ ≤ L₀ := by
  have h := mu_le_L0_add_mul_rpow_of_isAlphaSymL0L1 hF hsm xStar
  rwa [hxStar, norm_zero, Real.zero_rpow hF.alpha_pos.ne', mul_zero, add_zero] at h

/-- Corollary: `μ ≤ propK0 α L₀` at any root `F xStar = 0` when `α < 1`. -/
theorem mu_le_propK0_of_eq_zero {α L₀ L₁ μ : ℝ} {F : E → E}
    (hF : IsAlphaSymL0L1 α L₀ L₁ F) (hα1 : α < 1) (hsm : IsStronglyMonotoneOperator μ F)
    {xStar : E} (hxStar : F xStar = 0) :
    μ ≤ propK0 α L₀ := by
  have hμ := mu_le_L0_of_eq_zero hF hsm hxStar
  have h1a : 0 < 1 - α := sub_pos.mpr hα1
  rw [propK0_def]
  have hpow1 : 1 ≤ (2 : ℝ) ^ (α ^ 2 / (1 - α)) :=
    Real.one_le_rpow one_le_two (div_nonneg (sq_nonneg α) h1a.le)
  exact hμ.trans (le_mul_of_one_le_right hF.L₀_nonneg (by linarith))

end StrongMonotonicityBounds

section OneStepExtragradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One-step strongly monotone extragradient inequality (`\eqref{eq:strong_monotone_EG}`):
for `ω = γ` and `μ`-strongly monotone `F` with `F xStar = 0`,
`‖x⁺ - xStar‖² ≤ (1 - γ μ) ‖x - xStar‖² - γ² (1 - 2 γ μ) ‖F x‖² + γ² ‖F x - F x̂‖²`. -/
theorem extragradient_strongMono_oneStep {F : E → E} {μ : ℝ}
    (hsm : IsStronglyMonotoneOperator μ F) {xStar x : E} (hxStar : F xStar = 0)
    (γ : ℝ) (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) :
    let xHat := extragradientMid F γ x
    let xNext := extragradientStep F γ γ x
    ‖xNext - xStar‖ ^ 2 ≤
      (1 - γ * μ) * ‖x - xStar‖ ^ 2 -
        γ ^ 2 * (1 - 2 * γ * μ) * ‖F x‖ ^ 2 +
        γ ^ 2 * ‖F x - F xHat‖ ^ 2 := by
  intro xHat xNext
  have hnext_eq : xNext - xStar = (x - xStar) - γ • F xHat := by
    simp only [xNext, extragradientStep_apply]; abel
  have hxhat_eq : x - xHat = γ • F x := by
    simp only [xHat, extragradientMid_apply]; abel
  have h1 : ‖xNext - xStar‖ ^ 2 =
      ‖x - xStar‖ ^ 2 - 2 * γ * ⟪F xHat, x - xStar⟫_ℝ + γ ^ 2 * ‖F xHat‖ ^ 2 := by
    rw [hnext_eq, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hγ,
      real_inner_smul_right, real_inner_comm]
    ring
  have hsplit_inner :
      ⟪F xHat, x - xStar⟫_ℝ = ⟪F xHat, xHat - xStar⟫_ℝ + ⟪F xHat, x - xHat⟫_ℝ := by
    have : x - xStar = (xHat - xStar) + (x - xHat) := by abel
    rw [this, inner_add_right]
  have hsm_hat : μ * ‖xHat - xStar‖ ^ 2 ≤ ⟪F xHat, xHat - xStar⟫_ℝ := by
    simpa [hxStar, sub_zero] using hsm xHat xStar
  have hineq1 : -(‖xHat - xStar‖ ^ 2) ≤ -(1 / 2 : ℝ) * ‖x - xStar‖ ^ 2 + ‖x - xHat‖ ^ 2 := by
    have := neg_norm_sq_le_neg_half_add_sq (xHat - xStar) (x - xHat)
    simpa only [sub_add_sub_cancel'] using this
  have hinner_fx : 2 * γ * ⟪F xHat, x - xHat⟫_ℝ =
      γ ^ 2 * (‖F xHat‖ ^ 2 + ‖F x‖ ^ 2 - ‖F x - F xHat‖ ^ 2) := by
    rw [hxhat_eq, real_inner_smul_right]
    have hin := two_mul_inner_eq (F x) (F xHat)
    rw [real_inner_comm] at hin
    nlinarith [hin]
  have hnorm_xhat : ‖x - xHat‖ ^ 2 = γ ^ 2 * ‖F x‖ ^ 2 := by
    rw [hxhat_eq, norm_smul, Real.norm_of_nonneg hγ, mul_pow]
  have h2gm : 0 ≤ 2 * γ * μ := by positivity
  nlinarith [h1, hsplit_inner, hsm_hat, hineq1, hinner_fx, hnorm_xhat]

/-- One-step monotone extragradient inequality (`\eqref{eq:monotone_EG}`):
for `ω = γ` and monotone `F` with `F xStar = 0`,
`‖x⁺ - xStar‖² ≤ ‖x - xStar‖² - γ² ‖F x‖² + γ² ‖F x - F x̂‖²`. -/
theorem extragradient_mono_oneStep {F : E → E} (hmono : IsMonotoneOperator F)
    {xStar x : E} (hxStar : F xStar = 0) (γ : ℝ) (hγ : 0 ≤ γ) :
    let xHat := extragradientMid F γ x
    let xNext := extragradientStep F γ γ x
    ‖xNext - xStar‖ ^ 2 ≤
      ‖x - xStar‖ ^ 2 - γ ^ 2 * ‖F x‖ ^ 2 + γ ^ 2 * ‖F x - F xHat‖ ^ 2 := by
  have hsm : IsStronglyMonotoneOperator 0 F := fun a b ↦ by
    simpa using hmono a b
  simpa using extragradient_strongMono_oneStep hsm hxStar γ hγ le_rfl

/-- One-step weak Minty extragradient inequality for `ω = γ / 2`:
if `IsWeakMinty ρ xStar F`, then
`‖x⁺ - xStar‖² ≤ ‖x - xStar‖² - (γ / 4) * (γ - 4 * ρ) * ‖F x̂‖²`
`- (γ² / 2) * (‖F x‖² - ‖F x - F x̂‖²)`. -/
theorem extragradient_weakMinty_oneStep {F : E → E} {ρ : ℝ} {xStar : E}
    (hwm : IsWeakMinty ρ xStar F) (x : E) (γ : ℝ) (hγ : 0 ≤ γ) :
    let xHat := extragradientMid F γ x
    let xNext := extragradientStep F γ (γ / 2) x
    ‖xNext - xStar‖ ^ 2 ≤
      ‖x - xStar‖ ^ 2 - (γ / 4) * (γ - 4 * ρ) * ‖F xHat‖ ^ 2 -
        (γ ^ 2 / 2) * (‖F x‖ ^ 2 - ‖F x - F xHat‖ ^ 2) := by
  intro xHat xNext
  have hnext_eq : xNext - xStar = (x - xStar) - (γ / 2) • F xHat := by
    simp only [xNext, extragradientStep_apply]; abel
  have hxhat_eq : x - xHat = γ • F x := by
    simp only [xHat, extragradientMid_apply]; abel
  have h1 : ‖xNext - xStar‖ ^ 2 =
      ‖x - xStar‖ ^ 2 - γ * ⟪F xHat, x - xStar⟫_ℝ + (γ ^ 2 / 4) * ‖F xHat‖ ^ 2 := by
    rw [hnext_eq, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (div_nonneg hγ zero_le_two),
      real_inner_smul_right, real_inner_comm]
    ring
  have hsplit_inner :
      ⟪F xHat, x - xStar⟫_ℝ = ⟪F xHat, xHat - xStar⟫_ℝ + ⟪F xHat, x - xHat⟫_ℝ := by
    have : x - xStar = (xHat - xStar) + (x - xHat) := by abel
    rw [this, inner_add_right]
  have hwm_hat : -(ρ * ‖F xHat‖ ^ 2) ≤ ⟪F xHat, xHat - xStar⟫_ℝ := hwm.2 xHat
  have hinner_fx : γ * ⟪F xHat, x - xHat⟫_ℝ =
      (γ ^ 2 / 2) * (‖F xHat‖ ^ 2 + ‖F x‖ ^ 2 - ‖F x - F xHat‖ ^ 2) := by
    rw [hxhat_eq, real_inner_smul_right]
    have hin := two_mul_inner_eq (F x) (F xHat)
    rw [real_inner_comm] at hin
    nlinarith [hin]
  nlinarith [h1, hsplit_inner, hwm_hat, hinner_fx]

/-- Adaptive step-size error bound for `γ = stepAlpha1 F ν L₀ L₁ x`:
`γ ^ 2 * ‖F x - F x̂‖ ^ 2 ≤ γ ^ 2 * (ν ^ 2 * Real.exp (2 * ν)) * ‖F x‖ ^ 2`. -/
theorem stepAlpha1_sq_norm_sub_le {L₀ L₁ ν : ℝ} {F : E → E}
    (hF : IsAlphaSymL0L1 1 L₀ L₁ F) (hν : 0 ≤ ν) (x : E) :
    let γ := stepAlpha1 F ν L₀ L₁ x
    let xHat := extragradientMid F γ x
    γ ^ 2 * ‖F x - F xHat‖ ^ 2 ≤ γ ^ 2 * (ν ^ 2 * Real.exp (2 * ν)) * ‖F x‖ ^ 2 := by
  intro γ xHat
  have hL₀ : 0 ≤ L₀ := hF.L₀_nonneg
  have hL₁ : 0 ≤ L₁ := hF.L₁_nonneg
  have hden_nn : 0 ≤ L₀ + L₁ * ‖F x‖ := by positivity
  rcases eq_or_lt_of_le hden_nn with hden0 | hden_pos
  · have hγ0 : γ = 0 := by dsimp only [γ]; rw [stepAlpha1_apply, ← hden0, div_zero]
    simp [hγ0]
  · have hγ_nn : 0 ≤ γ := by dsimp only [γ]; rw [stepAlpha1_apply]; exact div_nonneg hν hden_pos.le
    have hdiff : x - xHat = γ • F x := by simp only [xHat, extragradientMid_apply]; abel
    have hlip := hF.norm_sub_le_exp x xHat
    rw [hdiff, norm_smul, Real.norm_of_nonneg hγ_nn] at hlip
    have hlip_sq : ‖F x - F xHat‖ ^ 2 ≤
        ((L₀ + L₁ * ‖F x‖) * Real.exp (L₁ * (γ * ‖F x‖)) * (γ * ‖F x‖)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hlip 2
    have hprod_eq : γ * (L₀ + L₁ * ‖F x‖) = ν := by
      dsimp only [γ]
      rw [stepAlpha1_apply]
      exact div_mul_cancel₀ ν hden_pos.ne'
    have hexp_arg : L₁ * (γ * ‖F x‖) ≤ ν := by
      have h1 : L₁ * ‖F x‖ ≤ L₀ + L₁ * ‖F x‖ := le_add_of_nonneg_left hL₀
      calc L₁ * (γ * ‖F x‖) = γ * (L₁ * ‖F x‖) := by ring
        _ ≤ γ * (L₀ + L₁ * ‖F x‖) := mul_le_mul_of_nonneg_left h1 hγ_nn
        _ = ν := hprod_eq
    have hexp_sq_eq :
        (Real.exp (L₁ * (γ * ‖F x‖))) ^ 2 = Real.exp (2 * (L₁ * (γ * ‖F x‖))) := by
      rw [← Real.exp_nat_mul]
      norm_num
    have hexp_le : Real.exp (2 * (L₁ * (γ * ‖F x‖))) ≤ Real.exp (2 * ν) :=
      Real.exp_le_exp.mpr (by linarith)
    have hrhs_rew : ((L₀ + L₁ * ‖F x‖) * Real.exp (L₁ * (γ * ‖F x‖)) * (γ * ‖F x‖)) ^ 2 =
        ν ^ 2 * Real.exp (2 * (L₁ * (γ * ‖F x‖))) * ‖F x‖ ^ 2 := by
      calc ((L₀ + L₁ * ‖F x‖) * Real.exp (L₁ * (γ * ‖F x‖)) * (γ * ‖F x‖)) ^ 2
          = (γ * (L₀ + L₁ * ‖F x‖)) ^ 2 * (Real.exp (L₁ * (γ * ‖F x‖))) ^ 2 * ‖F x‖ ^ 2 := by
              ring
        _ = ν ^ 2 * Real.exp (2 * (L₁ * (γ * ‖F x‖))) * ‖F x‖ ^ 2 := by
            rw [hprod_eq, hexp_sq_eq]
    have h1 : ‖F x - F xHat‖ ^ 2 ≤ ν ^ 2 * Real.exp (2 * ν) * ‖F x‖ ^ 2 := by
      refine hlip_sq.trans ?_
      rw [hrhs_rew]
      gcongr
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg γ)
    linarith [show γ ^ 2 * (ν ^ 2 * Real.exp (2 * ν) * ‖F x‖ ^ 2) =
      γ ^ 2 * (ν ^ 2 * Real.exp (2 * ν)) * ‖F x‖ ^ 2 by ring]

/-- Sharp `α ∈ (0, 1)` step-size Lipschitz error bound for `γ = stepMono01 F α L₀ L₁ x`:
`γ * ‖F x - F x̂‖ ≤ (1 / (2 * √2)) * (γ * ‖F x‖)`. -/
theorem stepMono01_norm_sub_le {α L₀ L₁ : ℝ} {F : E → E}
    (hF : IsAlphaSymL0L1 α L₀ L₁ F) (hα1 : α < 1) (x : E) :
    let γ := stepMono01 F α L₀ L₁ x
    let xHat := extragradientMid F γ x
    γ * ‖F x - F xHat‖ ≤ (1 / (2 * Real.sqrt 2)) * (γ * ‖F x‖) := by
  intro γ xHat
  have h1a : 0 < 1 - α := sub_pos.mpr hα1
  have hK0_nn : 0 ≤ propK0 α L₀ := propK0_nonneg hF.L₀_nonneg
  have hK1_nn : 0 ≤ propK1 α L₁ := propK1_nonneg hF.L₁_nonneg
  have hK2_nn : 0 ≤ propK2 α L₁ := propK2_nonneg hα1.le hF.L₁_nonneg
  set A : ℝ := 2 * Real.sqrt 2 * propK0 α L₀ + 2 * Real.sqrt 2 * propK1 α L₁ * ‖F x‖ ^ α
  set B : ℝ := 2 ^ (3 * (1 - α) / 2) * propK2 α L₁ ^ (1 - α) * ‖F x‖ ^ α
  have hA_nn : 0 ≤ A := by positivity
  have hB_nn : 0 ≤ B := by positivity
  have hden_eq : 2 * Real.sqrt 2 * propK0 α L₀ +
      (2 * Real.sqrt 2 * propK1 α L₁ + 2 ^ (3 * (1 - α) / 2) * propK2 α L₁ ^ (1 - α)) *
        ‖F x‖ ^ α = A + B := by
    dsimp only [A, B]; ring
  rcases eq_or_lt_of_le (add_nonneg hA_nn hB_nn) with hden0 | hden_pos
  · have hγ0 : γ = 0 := by dsimp only [γ]; rw [stepMono01_apply, hden_eq, ← hden0, div_zero]
    simp [hγ0]
  · have hγ_eq : γ = 1 / (A + B) := by dsimp only [γ]; rw [stepMono01_apply, hden_eq]
    have hγ_pos : 0 < γ := by rw [hγ_eq]; positivity
    have hdiff : x - xHat = γ • F x := by simp only [xHat, extragradientMid_apply]; abel
    have hlip := hF.norm_sub_le_alpha hα1 x xHat
    rw [hdiff, norm_smul, Real.norm_of_nonneg hγ_pos.le] at hlip
    set u : ℝ := A / (A + B)
    set v : ℝ := B / (A + B)
    have hu_nn : 0 ≤ u := div_nonneg hA_nn hden_pos.le
    have hv_nn : 0 ≤ v := div_nonneg hB_nn hden_pos.le
    have huv : u + v = 1 := by
      dsimp only [u, v]
      rw [← add_div, div_self hden_pos.ne']
    have hv_le1 : v ≤ 1 := by linarith
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    have hterm1 : γ * (propK0 α L₀ + propK1 α L₁ * ‖F x‖ ^ α) =
        (1 / (2 * Real.sqrt 2)) * u := by
      rw [hγ_eq]
      dsimp only [u, A]
      field_simp [hsqrt2_pos.ne', hden_pos.ne']
    have hterm2 : γ * (propK2 α L₁ * (γ * ‖F x‖) ^ (α / (1 - α))) ≤
        (1 / (2 * Real.sqrt 2)) * v := by
      have hpow_g : γ * γ ^ (α / (1 - α)) = γ ^ (1 / (1 - α)) := by
        calc γ * γ ^ (α / (1 - α)) = γ ^ (1 : ℝ) * γ ^ (α / (1 - α)) := by rw [Real.rpow_one]
          _ = γ ^ (1 + α / (1 - α)) := (Real.rpow_add hγ_pos _ _).symm
          _ = γ ^ (1 / (1 - α)) := by congr 1; field_simp [h1a.ne']; ring
      have hlhs_rew : γ * (propK2 α L₁ * (γ * ‖F x‖) ^ (α / (1 - α))) =
          (γ * propK2 α L₁ ^ (1 - α) * ‖F x‖ ^ α) ^ (1 / (1 - α)) := by
        have hrhs : (γ * propK2 α L₁ ^ (1 - α) * ‖F x‖ ^ α) ^ (1 / (1 - α)) =
            γ ^ (1 / (1 - α)) * propK2 α L₁ * ‖F x‖ ^ (α / (1 - α)) := by
          rw [Real.mul_rpow (mul_nonneg hγ_pos.le (by positivity)) (by positivity),
            Real.mul_rpow hγ_pos.le (by positivity), ← Real.rpow_mul hK2_nn,
            ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel h1a.ne', Real.rpow_one]
          congr 2
          ring
        rw [hrhs, Real.mul_rpow hγ_pos.le (norm_nonneg _), ← hpow_g]
        ring
      have hbase_eq : γ * propK2 α L₁ ^ (1 - α) * ‖F x‖ ^ α = v / (2 : ℝ) ^ (3 * (1 - α) / 2) := by
        rw [hγ_eq]
        dsimp only [v, B]
        have hpow_pos : (2 : ℝ) ^ (3 * (1 - α) / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
        field_simp [hden_pos.ne', hpow_pos]
      have hrhs_pow : (v / (2 : ℝ) ^ (3 * (1 - α) / 2)) ^ (1 / (1 - α)) =
          (1 / (2 * Real.sqrt 2)) * v ^ (1 / (1 - α)) := by
        have h2pow : ((2 : ℝ) ^ (3 * (1 - α) / 2)) ^ (1 / (1 - α)) = 2 * Real.sqrt 2 := by
          rw [← Real.rpow_mul two_pos.le]
          have hexp : 3 * (1 - α) / 2 * (1 / (1 - α)) = 1 + 1 / 2 := by
            field_simp [h1a.ne']; ring
          rw [hexp, Real.rpow_add two_pos, Real.rpow_one, Real.sqrt_eq_rpow]
        rw [Real.div_rpow hv_nn (by positivity), h2pow]
        ring
      have hv_pow_le : v ^ (1 / (1 - α)) ≤ v := by
        have hge1 : 1 ≤ 1 / (1 - α) := (one_le_div h1a).mpr (by linarith [hF.alpha_pos])
        rcases eq_or_lt_of_le hv_nn with hv0 | hv_pos
        · rw [← hv0, Real.zero_rpow (one_div_pos.mpr h1a).ne']
        · simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hv_pos hv_le1 hge1
      rw [hlhs_rew, hbase_eq, hrhs_pow]
      exact mul_le_mul_of_nonneg_left hv_pow_le (by positivity)
    have hcoeff : γ * (propK0 α L₀ + propK1 α L₁ * ‖F x‖ ^ α +
        propK2 α L₁ * (γ * ‖F x‖) ^ (α / (1 - α))) ≤ 1 / (2 * Real.sqrt 2) := by
      calc γ * (propK0 α L₀ + propK1 α L₁ * ‖F x‖ ^ α +
              propK2 α L₁ * (γ * ‖F x‖) ^ (α / (1 - α)))
          = γ * (propK0 α L₀ + propK1 α L₁ * ‖F x‖ ^ α) +
              γ * (propK2 α L₁ * (γ * ‖F x‖) ^ (α / (1 - α))) := by ring
        _ ≤ (1 / (2 * Real.sqrt 2)) * u + (1 / (2 * Real.sqrt 2)) * v := by linarith
        _ = 1 / (2 * Real.sqrt 2) := by rw [← mul_add, huv, mul_one]
    calc γ * ‖F x - F xHat‖
        ≤ γ * ((propK0 α L₀ + propK1 α L₁ * ‖F x‖ ^ α +
            propK2 α L₁ * (γ * ‖F x‖) ^ (α / (1 - α))) * (γ * ‖F x‖)) :=
          mul_le_mul_of_nonneg_left hlip hγ_pos.le
      _ = (γ * (propK0 α L₀ + propK1 α L₁ * ‖F x‖ ^ α +
            propK2 α L₁ * (γ * ‖F x‖) ^ (α / (1 - α)))) * (γ * ‖F x‖) := by ring
      _ ≤ (1 / (2 * Real.sqrt 2)) * (γ * ‖F x‖) :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)

/-- Squared `α ∈ (0, 1)` step-size Lipschitz error bound for `γ = stepMono01 F α L₀ L₁ x`:
`γ ^ 2 * ‖F x - F x̂‖ ^ 2 ≤ (1 / 8) * γ ^ 2 * ‖F x‖ ^ 2`. -/
theorem stepMono01_sq_norm_sub_le {α L₀ L₁ : ℝ} {F : E → E}
    (hF : IsAlphaSymL0L1 α L₀ L₁ F) (hα1 : α < 1) (x : E) :
    let γ := stepMono01 F α L₀ L₁ x
    let xHat := extragradientMid F γ x
    γ ^ 2 * ‖F x - F xHat‖ ^ 2 ≤ (1 / 8 : ℝ) * γ ^ 2 * ‖F x‖ ^ 2 := by
  intro γ xHat
  have h1 := stepMono01_norm_sub_le hF hα1 x
  have hden_nn : 0 ≤ 2 * Real.sqrt 2 * propK0 α L₀ +
      (2 * Real.sqrt 2 * propK1 α L₁ + 2 ^ (3 * (1 - α) / 2) * propK2 α L₁ ^ (1 - α)) *
        ‖F x‖ ^ α := by
    have hK0 : 0 ≤ propK0 α L₀ := propK0_nonneg hF.L₀_nonneg
    have hK1 : 0 ≤ propK1 α L₁ := propK1_nonneg hF.L₁_nonneg
    have hK2 : 0 ≤ propK2 α L₁ := propK2_nonneg hα1.le hF.L₁_nonneg
    positivity
  have hγ_nn : 0 ≤ γ := by
    dsimp only [γ]
    rw [stepMono01_apply]
    exact div_nonneg zero_le_one hden_nn
  have hsq := pow_le_pow_left₀ (mul_nonneg hγ_nn (norm_nonneg _)) h1 2
  have hlhs : (γ * ‖F x - F xHat‖) ^ 2 = γ ^ 2 * ‖F x - F xHat‖ ^ 2 := by ring
  have hrhs : ((1 / (2 * Real.sqrt 2)) * (γ * ‖F x‖)) ^ 2 = (1 / 8 : ℝ) * γ ^ 2 * ‖F x‖ ^ 2 := by
    rw [mul_pow, mul_pow, one_div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  rwa [hlhs, hrhs] at hsq

end OneStepExtragradient

end Papers.arxiv_2510_22421
