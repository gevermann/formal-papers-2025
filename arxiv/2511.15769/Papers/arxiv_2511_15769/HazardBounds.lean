module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared N. Lakhani, "Models with Accelerated
   Failure Conditionals", arXiv:2511.15769 (v1), https://arxiv.org/abs/2511.15769v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_15769.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Mixed-Partial Density Bounds, Extreme Acceleration ODE, and Hazard-Ratio Theorems

This module establishes the calculus and monotonicity foundations governing bivariate models with
accelerated failure conditionals under standard Lean axioms: mixed-partial differentiation and
`afcScaleScore` bounds for `afcJointDensity`, the extreme-bound acceleration ODE `afcAccel` and
its reduction to `hazardRatio`, the universal-$\tau$ scaled-hazard equivalences and smooth-lifetime
constancy exclusion, increasing failure rate and factored-hazard characterizations, and genuine
counterexamples for the two compiled boundary omissions.

## Main declarations

* `Papers.arxiv_2511_15769.hasDerivAt_jointSurvival_mixed`
* `Papers.arxiv_2511_15769.afcJointDensity_nonneg_iff_beta_deriv_bounds`
* `Papers.arxiv_2511_15769.afcJointDensity_nonneg_iff_sSup_le_sInf`
* `Papers.arxiv_2511_15769.one_le_afcScaleScore_of_deriv_nonpos`
* `Papers.arxiv_2511_15769.one_le_sInf_afcScaleScore_of_deriv_nonpos`
* `Papers.arxiv_2511_15769.afcJointDensity_nonneg_of_deriv_nonpos_of_nonneg_le`
* `Papers.arxiv_2511_15769.hasDerivAt_afcAccel`
* `Papers.arxiv_2511_15769.eq_afcAccel_one_of_ode`
* `Papers.arxiv_2511_15769.beta_deriv_bounds_iff_hazardRatio_bounds`
* `Papers.arxiv_2511_15769.scaledHazard_monotoneOn_of_forall_tau_Ioc`
* `Papers.arxiv_2511_15769.exists_smoothLifetimePair_abc_fixed_tau_counterexample`
* `Papers.arxiv_2511_15769.tau_mem_Ioc_or_scaledHazard_const`
* `Papers.arxiv_2511_15769.not_scaledHazard_const_of_isSmoothLifetimePair`
* `Papers.arxiv_2511_15769.hazardRatio_bounds_iff_of_monotoneOn_hazard`
* `Papers.arxiv_2511_15769.hazardRatio_bounds_iff_of_factor_hazard`
* `Papers.arxiv_2511_15769.factor_hazard_p_zero_const_counterexample`

## Source correspondence

Source file: `main.tex` (`arXiv:2511.15769v1`):
* Mixed partial and `\label{eq: B'(x) bounds}` (`main.tex:116-149`):
  `hasDerivAt_jointSurvival_mixed`, `afcJointDensity_eq_expanded`,
  `afcJointDensity_nonneg_iff_beta_deriv_bounds`, `afcJointDensity_nonneg_forall_pos_iff`,
  `afcJointDensity_nonneg_iff_sSup_le_sInf`, `one_le_afcScaleScore_of_deriv_nonpos`,
  `one_le_sInf_afcScaleScore_of_deriv_nonpos`,
  `afcJointDensity_nonneg_of_deriv_nonpos_of_nonneg_le`.
* `\label{eq: beta(x) general}`, `\label{eq: tau bounds}`
  (`main.tex:151-205`): `afcAccel_zero`, `afcAccel_tau_zero`, `afcAccel_pos`,
  `monotoneOn_afcAccel`, `continuousWithinAt_afcAccel_zero`, `tendsto_afcAccel_nhdsGT_zero`,
  `hasDerivAt_afcAccel_pos`, `hasDerivAt_afcAccel`, `eq_afcAccel_one_of_ode`,
  `beta_deriv_bounds_iff_hazardRatio_bounds`, `hazardRatio_eq_scaledHazard_div`,
  `tendsto_hazardRatio_nhdsGT_zero`.
* `\label{thm: ABC}` and Remarks 1–2 (`main.tex:207-265`):
  `scaledHazard_monotoneOn_of_forall_tau_Ioc`, `scaledHazard_monotoneOn_of_forall_tau_Icc`,
  `hazardRatio_mem_Icc_of_scaledHazard_monotoneOn`, `tau_mem_Ioc_or_scaledHazard_const`,
  `tau_mem_Icc_or_scaledHazard_const`, `hazardRatio_eq_one_of_scaledHazard_const`,
  `not_scaledHazard_const_of_isSmoothLifetimePair`, `strictMonoOn_scaledHazard_of_monotoneOn`,
  `monotoneOn_scaledHazard_of_factor_hazard`.
* `\label{thm: ifr hazard}` and `\label{thm: factor hazard}` (`main.tex:1311-1376`):
  `hazardRatio_bounds_iff_of_monotoneOn_hazard`, `hazardRatio_bounds_iff_of_monotoneOn_hazard_all`,
  `hazardRatio_factor_eq`, `hazardRatio_mem_Icc_of_factor_hazard`,
  `hazardRatio_bounds_iff_of_factor_hazard_pos_exp`, `hazardRatio_bounds_iff_of_factor_hazard`,
  `hazardRatio_bounds_iff_of_factor_hazard_smoothLifetime`.

## Formalization Notes

* In `main.tex:147-149`, the remark on non-increasing densities ($f_1'(t) \le 0$) claims
  unconditionally that $S(t) \ge 1$ for $t \ge 0$ and `"hence β'(x) ≤ h₀(x) β(x)"`. In fact,
  $S(t) \ge 1$ requires restricting to $\{t \ge 0 \mid [t f_1(t)]' > 0\}$
  (`one_le_afcScaleScore_of_deriv_nonpos`, `one_le_sInf_afcScaleScore_of_deriv_nonpos`), so
  $0 \le \beta'(x) \le h_0(x) \beta(x)$ is sufficient for nonnegativity of `afcJointDensity`
  (`afcJointDensity_nonneg_of_deriv_nonpos_of_nonneg_le`), while both unconditional claims fail on
  genuine paper densities (`expDensity 1` and `gammaDensity 1 (1/2)`, disproved in
  `Exponential.lean` and `Gamma.lean`).
* In `\label{thm: ABC}` part (1) (`main.tex:216-222`), $A$ and $B$ carry a free parameter $\tau$,
  whereas the proof (`main.tex:231`) sets $\tau := y / x \in (0, 1]$ varying with $(x, y)$:
  `exists_smoothLifetimePair_abc_fixed_tau_counterexample` constructs an `IsSmoothLifetimePair`
  satisfying $A(1/100)$ and $B(1/100)$ with non-monotone $\phi$, while
  `scaledHazard_monotoneOn_of_forall_tau_Ioc` proves the universal-$\tau$ statement.
* In `\label{thm: factor hazard}` (`main.tex:1345-1375`), $\tau^p > 1$ for $\tau > 1$ fails when
  $p = 0$ and $g$ is constant (`factor_hazard_p_zero_const_counterexample`); necessity holds
  whenever $p > 0$ or $g$ is non-constant (`hazardRatio_bounds_iff_of_factor_hazard`), and
  unconditionally for any `IsSmoothLifetimePair`
  (`hazardRatio_bounds_iff_of_factor_hazard_smoothLifetime`).
-/

public section

noncomputable section

namespace Papers.arxiv_2511_15769

open Filter Set
open scoped Topology

private lemma mul_rpow_sub_one {x : ℝ} (hx : 0 < x) (p : ℝ) : x * x ^ (p - 1) = x ^ p :=
  calc x * x ^ (p - 1) = x ^ (1 : ℝ) * x ^ (p - 1) := by rw [Real.rpow_one]
    _ = x ^ (1 + (p - 1)) := (Real.rpow_add hx 1 (p - 1)).symm
    _ = x ^ p := by ring_nf

/-! ### Mixed-partial identity and scale-score bounds -/

private lemma hasDerivAt_jointSurvival_snd {S₀ S₁ f₁ β : ℝ → ℝ} {u y : ℝ}
    (hS₁ : HasDerivAt S₁ (-f₁ (β u * y)) (β u * y)) :
    HasDerivAt (fun v : ℝ ↦ S₀ u * S₁ (β u * v)) (-(S₀ u * β u * f₁ (β u * y))) y :=
  ((hasDerivAt_marginalSurvival_snd hS₁).const_mul (S₀ u)).congr_deriv (by ring)

/-- Mixed partial derivative `∂_x ∂_y [S₀(x) S₁(β(x) y)] = afcJointDensity` on `(0, ∞)²`. -/
theorem hasDerivAt_jointSurvival_mixed {S₀ f₀ S₁ f₁ β β' : ℝ → ℝ} {x y : ℝ}
    (hS₀ : HasDerivAt S₀ (-f₀ x) x) (hβ : HasDerivAt β (β' x) x)
    (hS₁ : ∀ t > 0, HasDerivAt S₁ (-f₁ t) t) (hf₁ : ∀ t > 0, DifferentiableAt ℝ f₁ t)
    (hx : 0 < x) (hy : 0 < y) (hβx : 0 < β x) :
    HasDerivAt (fun u : ℝ ↦ deriv (fun v : ℝ ↦ S₀ u * S₁ (β u * v)) y)
      (afcJointDensity S₀ f₀ f₁ β β' x y) x := by
  have hprod : DifferentiableAt ℝ (fun t : ℝ ↦ t * f₁ t) (β x * y) :=
    DifferentiableAt.mul (by fun_prop) (hf₁ (β x * y) (mul_pos hβx hy))
  have hcomp := HasDerivAt.comp (h₂ := fun t : ℝ ↦ t * f₁ t) (h := fun u : ℝ ↦ β u * y)
    x hprod.hasDerivAt (hβ.mul_const y)
  have hscaled : HasDerivAt (fun u : ℝ ↦ -(S₀ u * β u * f₁ (β u * y)))
      (-(((-f₀ x) * ((β x * y) * f₁ (β x * y)) +
        S₀ x * (deriv (fun t : ℝ ↦ t * f₁ t) (β x * y) * (β' x * y))) / y)) x :=
    (((hS₀.mul hcomp).div_const y).neg).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ by dsimp; field_simp [hy.ne'])
  refine (hscaled.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [afcJointDensity_of_pos S₀ f₀ f₁ β β' hx hy]; field_simp [hy.ne']; ring
  · filter_upwards [hβ.continuousAt.eventually (lt_mem_nhds hβx)] with u hu
    exact (hasDerivAt_jointSurvival_snd (hS₁ (β u * y) (mul_pos hu hy))).deriv

/-- Expanded product-rule formula for `afcJointDensity` when `f₁` has derivative `f₁'`. -/
theorem afcJointDensity_eq_expanded {S₀ f₀ f₁ β β' : ℝ → ℝ} {x y f₁' : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hf₁ : HasDerivAt f₁ f₁' (β x * y)) :
    afcJointDensity S₀ f₀ f₁ β β' x y =
      f₀ x * f₁ (β x * y) * β x - β' x * S₀ x * (f₁ (β x * y) + f₁' * (β x * y)) := by
  have hd : HasDerivAt (fun u : ℝ ↦ u * f₁ u)
      (1 * f₁ (β x * y) + (β x * y) * f₁') (β x * y) := (hasDerivAt_id' (β x * y)).mul hf₁
  rw [afcJointDensity_of_pos S₀ f₀ f₁ β β' hx hy, hd.deriv]; ring

/-- Pointwise nonnegativity of `afcJointDensity` iff `β' x` satisfies the directional scale-score
bounds determined by the sign of `[t f₁(t)]'` at `t = β x * y`. -/
theorem afcJointDensity_nonneg_iff_beta_deriv_bounds {S₀ f₀ f₁ β β' : ℝ → ℝ} {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hS₀ : 0 < S₀ x) :
    0 ≤ afcJointDensity S₀ f₀ f₁ β β' x y ↔
      (0 < deriv (fun u : ℝ ↦ u * f₁ u) (β x * y) →
        β' x ≤ (f₀ x / S₀ x) * afcScaleScore f₁ (β x * y) * β x) ∧
      (deriv (fun u : ℝ ↦ u * f₁ u) (β x * y) < 0 →
        (f₀ x / S₀ x) * afcScaleScore f₁ (β x * y) * β x ≤ β' x) ∧
      (deriv (fun u : ℝ ↦ u * f₁ u) (β x * y) = 0 → 0 ≤ f₀ x * f₁ (β x * y) * β x) := by
  rw [afcJointDensity_of_pos S₀ f₀ f₁ β β' hx hy, afcScaleScore_apply]
  set t := β x * y; set d := deriv (fun u : ℝ ↦ u * f₁ u) t
  have hfrac : f₀ x / S₀ x * (f₁ t / d) * β x = f₀ x * f₁ t * β x / (S₀ x * d) := by ring
  rw [hfrac]
  rcases lt_trichotomy d 0 with hd_neg | hd_zero | hd_pos
  · have hSd : S₀ x * d < 0 := mul_neg_of_pos_of_neg hS₀ hd_neg
    simp only [hd_neg, hd_neg.not_gt, hd_neg.ne, IsEmpty.forall_iff, forall_true_left,
      div_le_iff_of_neg hSd, true_and, and_true]
    constructor <;> intro h <;> linarith
  · rw [hd_zero]; simp
  · have hSd : 0 < S₀ x * d := mul_pos hS₀ hd_pos
    simp only [hd_pos, hd_pos.not_gt, hd_pos.ne', IsEmpty.forall_iff, forall_true_left,
      le_div_iff₀ hSd, and_true]
    constructor <;> intro h <;> linarith

/-- Global-in-`y` nonnegativity of `afcJointDensity` at `x > 0` iff `β' x` lies between all
negative-derivative and positive-derivative scale-score bounds over `t > 0`. -/
theorem afcJointDensity_nonneg_forall_pos_iff {S₀ f₀ f₁ β β' : ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (hS₀ : 0 < S₀ x) (hf₀ : 0 ≤ f₀ x) (hβx : 0 < β x) (hf₁ : ∀ t > 0, 0 ≤ f₁ t) :
    (∀ y > 0, 0 ≤ afcJointDensity S₀ f₀ f₁ β β' x y) ↔
      (∀ t > 0, deriv (fun u : ℝ ↦ u * f₁ u) t < 0 →
        (f₀ x / S₀ x) * afcScaleScore f₁ t * β x ≤ β' x) ∧
      (∀ t > 0, 0 < deriv (fun u : ℝ ↦ u * f₁ u) t →
        β' x ≤ (f₀ x / S₀ x) * afcScaleScore f₁ t * β x) := by
  refine ⟨fun hall ↦ ⟨fun t ht hd ↦ ?_, fun t ht hd ↦ ?_⟩, fun ⟨hlow, hhigh⟩ y hy ↦ ?_⟩
  · have hb := (afcJointDensity_nonneg_iff_beta_deriv_bounds hx (div_pos ht hβx) hS₀).mp
      (hall _ (div_pos ht hβx))
    simpa only [mul_div_cancel₀ t hβx.ne'] using hb.2.1 (by simpa [mul_div_cancel₀ t hβx.ne'])
  · have hb := (afcJointDensity_nonneg_iff_beta_deriv_bounds hx (div_pos ht hβx) hS₀).mp
      (hall _ (div_pos ht hβx))
    simpa only [mul_div_cancel₀ t hβx.ne'] using hb.1 (by simpa [mul_div_cancel₀ t hβx.ne'])
  · rw [afcJointDensity_nonneg_iff_beta_deriv_bounds hx hy hS₀]
    have ht : 0 < β x * y := mul_pos hβx hy
    exact ⟨hhigh _ ht, hlow _ ht, fun _ ↦ mul_nonneg (mul_nonneg hf₀ (hf₁ _ ht)) hβx.le⟩

/-- Conditional `sSup` / `sInf` characterization of `∀ y > 0, 0 ≤ afcJointDensity`. -/
theorem afcJointDensity_nonneg_iff_sSup_le_sInf {S₀ f₀ f₁ β β' : ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (hS₀ : 0 < S₀ x) (hf₀ : 0 ≤ f₀ x) (hβx : 0 < β x) (hf₁ : ∀ t > 0, 0 ≤ f₁ t)
    (hneg_ne : {t : ℝ | 0 < t ∧ deriv (fun u : ℝ ↦ u * f₁ u) t < 0}.Nonempty)
    (hneg_bdd : BddAbove ((fun t : ℝ ↦ (f₀ x / S₀ x) * afcScaleScore f₁ t * β x) ''
      {t : ℝ | 0 < t ∧ deriv (fun u : ℝ ↦ u * f₁ u) t < 0}))
    (hpos_ne : {t : ℝ | 0 < t ∧ 0 < deriv (fun u : ℝ ↦ u * f₁ u) t}.Nonempty)
    (hpos_bdd : BddBelow ((fun t : ℝ ↦ (f₀ x / S₀ x) * afcScaleScore f₁ t * β x) ''
      {t : ℝ | 0 < t ∧ 0 < deriv (fun u : ℝ ↦ u * f₁ u) t})) :
    (∀ y > 0, 0 ≤ afcJointDensity S₀ f₀ f₁ β β' x y) ↔
      sSup ((fun t : ℝ ↦ (f₀ x / S₀ x) * afcScaleScore f₁ t * β x) ''
        {t : ℝ | 0 < t ∧ deriv (fun u : ℝ ↦ u * f₁ u) t < 0}) ≤ β' x ∧
      β' x ≤ sInf ((fun t : ℝ ↦ (f₀ x / S₀ x) * afcScaleScore f₁ t * β x) ''
        {t : ℝ | 0 < t ∧ 0 < deriv (fun u : ℝ ↦ u * f₁ u) t}) := by
  rw [afcJointDensity_nonneg_forall_pos_iff hx hS₀ hf₀ hβx hf₁,
    csSup_le_iff hneg_bdd (hneg_ne.image _), le_csInf_iff hpos_bdd (hpos_ne.image _)]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨fun t ht hd ↦ h1 _ ⟨t, ⟨ht, hd⟩, rfl⟩,
    fun t ht hd ↦ h2 _ ⟨t, ⟨ht, hd⟩, rfl⟩⟩⟩
  · rintro _ ⟨t, ⟨ht, hd⟩, rfl⟩; exact h1 t ht hd
  · rintro _ ⟨t, ⟨ht, hd⟩, rfl⟩; exact h2 t ht hd

/-- On the positive-derivative locus `{t ≥ 0 | 0 < [t f₁(t)]'}`, a non-increasing density `f₁`
satisfies `1 ≤ afcScaleScore f₁ t` (`main.tex:147-148`, restricted where `[t f₁(t)]' > 0`). -/
theorem one_le_afcScaleScore_of_deriv_nonpos {f₁ : ℝ → ℝ} {t f₁' : ℝ}
    (ht : 0 ≤ t) (hf₁ : HasDerivAt f₁ f₁' t) (hf₁' : f₁' ≤ 0)
    (hd_pos : 0 < deriv (fun u : ℝ ↦ u * f₁ u) t) :
    1 ≤ afcScaleScore f₁ t := by
  have hd : HasDerivAt (fun u : ℝ ↦ u * f₁ u) (1 * f₁ t + t * f₁') t :=
    (hasDerivAt_id' t).mul hf₁
  rw [afcScaleScore_apply, one_le_div hd_pos, hd.deriv]; nlinarith

/-- Whenever `f₁' ≤ 0` on the nonempty positive-derivative locus `{t > 0 | 0 < [t f₁(t)]'}`, the
infimum `c* = sInf (afcScaleScore f₁ '' ...)` satisfies `1 ≤ c*`. -/
theorem one_le_sInf_afcScaleScore_of_deriv_nonpos {f₁ f₁' : ℝ → ℝ}
    (hf₁_deriv : ∀ t > 0, HasDerivAt f₁ (f₁' t) t)
    (hf₁' : ∀ t > 0, f₁' t ≤ 0)
    (hpos_ne : {t : ℝ | 0 < t ∧ 0 < deriv (fun u : ℝ ↦ u * f₁ u) t}.Nonempty) :
    1 ≤ sInf (afcScaleScore f₁ '' {t : ℝ | 0 < t ∧ 0 < deriv (fun u : ℝ ↦ u * f₁ u) t}) := by
  refine le_csInf (hpos_ne.image _) ?_
  rintro _ ⟨t, ⟨ht, hd⟩, rfl⟩
  exact one_le_afcScaleScore_of_deriv_nonpos ht.le (hf₁_deriv t ht) (hf₁' t ht) hd

/-- Sharp repaired implication of `main.tex:147-149` for non-increasing densities: if `f₁ ≥ 0` and
`f₁' ≤ 0` on `(0, ∞)` and `0 ≤ β'(x) ≤ (f₀(x) / S₀(x)) * β(x)`, then `0 ≤ afcJointDensity x y`
for all `y > 0` (the lower bound `0 ≤ β'(x)` cannot be dropped in general). -/
theorem afcJointDensity_nonneg_of_deriv_nonpos_of_nonneg_le {S₀ f₀ f₁ f₁' β β' : ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (hS₀ : 0 < S₀ x) (hβx : 0 < β x)
    (hf₁_nn : ∀ t > 0, 0 ≤ f₁ t)
    (hf₁_deriv : ∀ t > 0, HasDerivAt f₁ (f₁' t) t)
    (hf₁' : ∀ t > 0, f₁' t ≤ 0)
    (hβ'_lo : 0 ≤ β' x)
    (hβ'_hi : β' x ≤ (f₀ x / S₀ x) * β x) :
    ∀ y > 0, 0 ≤ afcJointDensity S₀ f₀ f₁ β β' x y := by
  intro y hy
  have ht : 0 < β x * y := mul_pos hβx hy
  have hd : HasDerivAt (fun u : ℝ ↦ u * f₁ u) (1 * f₁ (β x * y) + (β x * y) * f₁' (β x * y))
      (β x * y) :=
    (hasDerivAt_id' (β x * y)).mul (hf₁_deriv (β x * y) ht)
  rw [afcJointDensity_of_pos S₀ f₀ f₁ β β' hx hy, hd.deriv]
  have h1 : S₀ x * β' x ≤ f₀ x * β x := by
    have hmul := mul_le_mul_of_nonneg_left hβ'_hi hS₀.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hS₀.ne'] at hmul
  have hterm1 : 0 ≤ f₁ (β x * y) * (f₀ x * β x - S₀ x * β' x) :=
    mul_nonneg (hf₁_nn (β x * y) ht) (sub_nonneg.mpr h1)
  have hterm2 : 0 ≤ S₀ x * β' x * ((β x * y) * (-f₁' (β x * y))) :=
    mul_nonneg (mul_nonneg hS₀.le hβ'_lo)
      (mul_nonneg ht.le (neg_nonneg.mpr (hf₁' (β x * y) ht)))
  linarith [show f₀ x * f₁ (β x * y) * β x -
      S₀ x * β' x * (1 * f₁ (β x * y) + (β x * y) * f₁' (β x * y)) =
    f₁ (β x * y) * (f₀ x * β x - S₀ x * β' x) +
      S₀ x * β' x * ((β x * y) * (-f₁' (β x * y))) by ring]

/-! ### Extreme-bound acceleration ODE and hazard-ratio reduction -/

/-- Initial value `afcAccel γ cStar S₀ τ 0 = γ` when `S₀ 0 = 1`. -/
theorem afcAccel_zero (γ cStar : ℝ) {S₀ : ℝ → ℝ} (τ : ℝ) (hS₀ : S₀ 0 = 1) :
    afcAccel γ cStar S₀ τ 0 = γ := by
  rw [afcAccel_of_nonneg γ cStar S₀ τ le_rfl, mul_zero, hS₀, Real.one_rpow, div_one]

/-- At `τ = 0`, `afcAccel γ cStar S₀ 0` is identically equal to `γ` whenever `S₀ 0 = 1`. -/
theorem afcAccel_tau_zero (γ cStar : ℝ) {S₀ : ℝ → ℝ} (hS₀ : S₀ 0 = 1) (x : ℝ) :
    afcAccel γ cStar S₀ 0 x = γ := by
  by_cases hx : 0 ≤ x
  · rw [afcAccel_of_nonneg γ cStar S₀ 0 hx, zero_mul, hS₀, Real.one_rpow, div_one]
  · exact afcAccel_of_neg γ cStar S₀ 0 (not_le.mp hx)

/-- Strict positivity of `afcAccel γ cStar S₀ τ x` for `γ > 0`, `τ ≥ 0`, `x ≥ 0`, and `S₀ > 0`. -/
theorem afcAccel_pos {γ cStar τ : ℝ} {S₀ : ℝ → ℝ}
    (hγ : 0 < γ) (hS₀ : ∀ u ≥ 0, 0 < S₀ u) (hτ : 0 ≤ τ) {x : ℝ} (hx : 0 ≤ x) :
    0 < afcAccel γ cStar S₀ τ x := by
  rw [afcAccel_of_nonneg γ cStar S₀ τ hx]
  exact div_pos hγ (Real.rpow_pos_of_pos (hS₀ (τ * x) (mul_nonneg hτ hx)) cStar)

/-- Monotonicity of `afcAccel γ cStar S₀ τ` on `[0, ∞)` for `γ, cStar, τ ≥ 0` and positive
non-increasing `S₀`. -/
theorem monotoneOn_afcAccel {γ cStar τ : ℝ} {S₀ : ℝ → ℝ}
    (hγ : 0 ≤ γ) (hcStar : 0 ≤ cStar) (hτ : 0 ≤ τ)
    (hS₀_pos : ∀ u ≥ 0, 0 < S₀ u) (hS₀_anti : AntitoneOn S₀ (Ici 0)) :
    MonotoneOn (afcAccel γ cStar S₀ τ) (Ici 0) := fun x hx y hy hxy ↦ by
  rw [afcAccel_of_nonneg γ cStar S₀ τ hx, afcAccel_of_nonneg γ cStar S₀ τ hy]
  have hty : 0 ≤ τ * y := mul_nonneg hτ hy
  have hS_le := hS₀_anti (mul_nonneg hτ hx) hty (mul_le_mul_of_nonneg_left hxy hτ)
  exact div_le_div_of_nonneg_left hγ (Real.rpow_pos_of_pos (hS₀_pos _ hty) cStar)
    (Real.rpow_le_rpow (hS₀_pos _ hty).le hS_le hcStar)

/-- Right-continuity of `afcAccel γ cStar S₀ τ` at `0` on `[0, ∞)`. -/
theorem continuousWithinAt_afcAccel_zero (γ cStar : ℝ) {S₀ : ℝ → ℝ} {τ : ℝ}
    (hS₀0 : S₀ 0 = 1) (hS₀_cont : ContinuousWithinAt S₀ (Ici 0) 0) (hτ : 0 ≤ τ) :
    ContinuousWithinAt (afcAccel γ cStar S₀ τ) (Ici 0) 0 := by
  have h0 : ContinuousWithinAt S₀ (Ici 0) (τ * 0) := by simpa only [mul_zero] using hS₀_cont
  have hS_comp : ContinuousWithinAt (fun x : ℝ ↦ S₀ (τ * x)) (Ici 0) 0 :=
    ContinuousWithinAt.comp h0 (continuous_const.mul continuous_id').continuousWithinAt
      (fun x hx ↦ mul_nonneg hτ hx)
  have hc : ContinuousAt (fun z : ℝ ↦ z ^ cStar) (S₀ (τ * 0)) := by
    rw [mul_zero, hS₀0]; exact Real.continuousAt_rpow_const 1 cStar (Or.inl one_ne_zero)
  have hrpow := ContinuousAt.comp_continuousWithinAt (g := fun z : ℝ ↦ z ^ cStar)
    (f := fun x : ℝ ↦ S₀ (τ * x)) hc hS_comp
  exact (continuousWithinAt_const.div hrpow
    (by dsimp; rw [mul_zero, hS₀0, Real.one_rpow]; exact one_ne_zero)).congr
    (fun x hx ↦ afcAccel_of_nonneg γ cStar S₀ τ hx) (afcAccel_of_nonneg γ cStar S₀ τ le_rfl)

/-- Right-hand limit `lim_{x → 0⁺} afcAccel γ cStar S₀ τ x = γ`. -/
theorem tendsto_afcAccel_nhdsGT_zero (γ cStar : ℝ) {S₀ : ℝ → ℝ} {τ : ℝ}
    (hS₀0 : S₀ 0 = 1) (hS₀_cont : ContinuousWithinAt S₀ (Ici 0) 0) (hτ : 0 ≤ τ) :
    Tendsto (afcAccel γ cStar S₀ τ) (𝓝[>] 0) (𝓝 γ) := by
  simpa only [ContinuousWithinAt, afcAccel_zero γ cStar τ hS₀0] using
    (continuousWithinAt_afcAccel_zero γ cStar hS₀0 hS₀_cont hτ).mono Ioi_subset_Ici_self

/-- Derivative of `afcAccel γ cStar S₀ τ` at `x > 0` when `τ > 0`. -/
theorem hasDerivAt_afcAccel_pos (γ cStar : ℝ) {S₀ f₀ : ℝ → ℝ} {τ x : ℝ}
    (hx : 0 < x) (hτ : 0 < τ) (hS₀_pos : 0 < S₀ (τ * x))
    (hS₀_deriv : HasDerivAt S₀ (-f₀ (τ * x)) (τ * x)) :
    HasDerivAt (afcAccel γ cStar S₀ τ)
      (cStar * τ * (f₀ (τ * x) / S₀ (τ * x)) * afcAccel γ cStar S₀ τ x) x := by
  have hS_comp : HasDerivAt (fun u : ℝ ↦ S₀ (τ * u)) (-f₀ (τ * x) * (τ * 1)) x :=
    HasDerivAt.comp x hS₀_deriv ((hasDerivAt_id' x).const_mul τ)
  have hmul := (hS_comp.rpow_const (p := -cStar) (Or.inl hS₀_pos.ne')).const_mul γ
  have hev : (fun u : ℝ ↦ γ * (S₀ (τ * u)) ^ (-cStar)) =ᶠ[𝓝 x] afcAccel γ cStar S₀ τ := by
    filter_upwards [Ioi_mem_nhds hx,
      hS_comp.continuousAt.eventually (lt_mem_nhds hS₀_pos)] with u hu hSu
    rw [afcAccel_of_nonneg γ cStar S₀ τ hu.out.le, Real.rpow_neg hSu.le, div_eq_mul_inv]
  refine (hmul.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  rw [afcAccel_of_nonneg γ cStar S₀ τ hx.le, sub_eq_add_neg, Real.rpow_add hS₀_pos,
    Real.rpow_neg hS₀_pos.le, Real.rpow_neg_one]
  field_simp [hS₀_pos.ne', (Real.rpow_pos_of_pos hS₀_pos cStar).ne']

/-- Unified derivative formula for `afcAccel γ cStar S₀ τ` at `x > 0` across all `τ ≥ 0`. -/
theorem hasDerivAt_afcAccel (γ cStar : ℝ) {S₀ f₀ : ℝ → ℝ} {τ x : ℝ}
    (hx : 0 < x) (hτ : 0 ≤ τ) (hS₀0 : S₀ 0 = 1)
    (hpos : 0 < τ → 0 < S₀ (τ * x) ∧ HasDerivAt S₀ (-f₀ (τ * x)) (τ * x)) :
    HasDerivAt (afcAccel γ cStar S₀ τ)
      (cStar * τ * (f₀ (τ * x) / S₀ (τ * x)) * afcAccel γ cStar S₀ τ x) x := by
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · rw [funext (afcAccel_tau_zero γ cStar hS₀0)]
    simpa only [mul_zero, zero_mul] using hasDerivAt_const x γ
  · exact hasDerivAt_afcAccel_pos γ cStar hx hτ_pos (hpos hτ_pos).1 (hpos hτ_pos).2

/-- Uniqueness of the initial-value ODE solution `β'(x) = cStar * (f₀ x / S₀ x) * β(x)` on
`[0, ∞)` with `β 0 = γ`. -/
theorem eq_afcAccel_one_of_ode {γ cStar : ℝ} {S₀ f₀ β : ℝ → ℝ}
    (hS₀0 : S₀ 0 = 1) (hS₀_cont : ContinuousWithinAt S₀ (Ici 0) 0)
    (hS₀_pos : ∀ x > 0, 0 < S₀ x) (hS₀_deriv : ∀ x > 0, HasDerivAt S₀ (-f₀ x) x)
    (hβ0 : β 0 = γ) (hβ_cont : ContinuousWithinAt β (Ici 0) 0)
    (hβ_deriv : ∀ x > 0, HasDerivAt β (cStar * (f₀ x / S₀ x) * β x) x)
    {x : ℝ} (hx : 0 ≤ x) :
    β x = afcAccel γ cStar S₀ 1 x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [hβ0, afcAccel_zero γ cStar 1 hS₀0]
  · let G : ℝ → ℝ := fun u ↦ β u * (S₀ u) ^ cStar
    have hG_deriv : ∀ u > 0, HasDerivAt G 0 u := fun u hu ↦ by
      have hSu := hS₀_pos u hu
      refine ((hβ_deriv u hu).mul ((hS₀_deriv u hu).rpow_const (Or.inl hSu.ne'))).congr_deriv ?_
      rw [sub_eq_add_neg, Real.rpow_add hSu, Real.rpow_neg_one]; field_simp [hSu.ne']; ring
    have hc : ContinuousAt (fun z : ℝ ↦ z ^ cStar) (S₀ 0) := by
      rw [hS₀0]; exact Real.continuousAt_rpow_const 1 cStar (Or.inl one_ne_zero)
    have hG_cont : ContinuousOn G (Icc 0 x) := fun u hu ↦ by
      rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
      · exact (hβ_cont.mul (hc.comp_continuousWithinAt hS₀_cont)).mono Icc_subset_Ici_self
      · exact (hG_deriv u hu_pos).continuousAt.continuousWithinAt
    obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope G (fun _ ↦ (0 : ℝ)) hx_pos hG_cont
      (fun u hu ↦ hG_deriv u hu.1)
    have hdiff := (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hx_pos.ne')
    have hG0 : G 0 = γ := by simp [G, hβ0, hS₀0]
    have hGx : β x * (S₀ x) ^ cStar = γ := by linarith [show G x = G 0 from sub_eq_zero.mp hdiff]
    rw [afcAccel_of_nonneg γ cStar S₀ 1 hx_pos.le, one_mul, ← hGx]
    exact (mul_div_cancel_right₀ (β x) (Real.rpow_pos_of_pos (hS₀_pos x hx_pos) cStar).ne').symm

/-- Equivalence between `0 ≤ β'(x) ≤ cStar * h₀(x) * β(x)` for `β = afcAccel γ cStar S₀ τ` and
`0 ≤ hazardRatio h₀ x τ ≤ 1` when `h₀ u = f₀ u / S₀ u`. -/
theorem beta_deriv_bounds_iff_hazardRatio_bounds {γ cStar x τ : ℝ} {S₀ f₀ h₀ : ℝ → ℝ}
    (hγ : 0 < γ) (hcStar : 0 < cStar) (hx : 0 < x)
    (hS₀x : 0 < S₀ x) (hf₀x : 0 < f₀ x) (hτ : 0 ≤ τ)
    (hS₀0 : S₀ 0 = 1) (hS₀_tx : 0 < τ → 0 < S₀ (τ * x))
    (hh₀ : ∀ u > 0, h₀ u = f₀ u / S₀ u) :
    (0 ≤ cStar * τ * h₀ (τ * x) * afcAccel γ cStar S₀ τ x ∧
        cStar * τ * h₀ (τ * x) * afcAccel γ cStar S₀ τ x ≤
          cStar * h₀ x * afcAccel γ cStar S₀ τ x) ↔
      (0 ≤ hazardRatio h₀ x τ ∧ hazardRatio h₀ x τ ≤ 1) := by
  have hβ_pos : 0 < afcAccel γ cStar S₀ τ x := by
    rw [afcAccel_of_nonneg γ cStar S₀ τ hx.le]
    rcases eq_or_lt_of_le hτ with rfl | hτ_pos
    · rw [zero_mul, hS₀0, Real.one_rpow, div_one]; exact hγ
    · exact div_pos hγ (Real.rpow_pos_of_pos (hS₀_tx hτ_pos) cStar)
  have hh₀x_pos : 0 < h₀ x := by rw [hh₀ x hx]; exact div_pos hf₀x hS₀x
  have hfac_pos : 0 < cStar * h₀ x * afcAccel γ cStar S₀ τ x :=
    mul_pos (mul_pos hcStar hh₀x_pos) hβ_pos
  have hident : cStar * τ * h₀ (τ * x) * afcAccel γ cStar S₀ τ x =
      (cStar * h₀ x * afcAccel γ cStar S₀ τ x) * hazardRatio h₀ x τ := by
    rcases eq_or_lt_of_le hτ with rfl | hτ_pos
    · simp
    · rw [hazardRatio_of_ne_zero h₀ x hτ_pos.ne']; field_simp [hh₀x_pos.ne']
  rw [hident]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨nonneg_of_mul_nonneg_right h1 hfac_pos,
    le_of_mul_le_mul_left (by simpa only [mul_one] using h2) hfac_pos⟩,
    fun ⟨h1, h2⟩ ↦ ⟨mul_nonneg hfac_pos.le h1,
      by simpa only [mul_one] using mul_le_mul_of_nonneg_left h2 hfac_pos.le⟩⟩

/-- Ratio representation `hazardRatio h₀ x τ = scaledHazard h₀ (τ * x) / scaledHazard h₀ x`. -/
theorem hazardRatio_eq_scaledHazard_div (h₀ : ℝ → ℝ) {x : ℝ} (hx : x ≠ 0) (τ : ℝ) :
    hazardRatio h₀ x τ = scaledHazard h₀ (τ * x) / scaledHazard h₀ x := by
  by_cases hτ : τ = 0
  · subst hτ; simp [scaledHazard_apply]
  · rw [hazardRatio_of_ne_zero h₀ x hτ, scaledHazard_apply, scaledHazard_apply]
    calc τ * h₀ (τ * x) / h₀ x
        = x * (τ * h₀ (τ * x)) / (x * h₀ x) := (mul_div_mul_left _ _ hx).symm
      _ = τ * x * h₀ (τ * x) / (x * h₀ x) := by ring

/-- Right-hand continuity `lim_{τ → 0⁺} hazardRatio h₀ x τ = 0` when `x > 0` and `|h₀|` is bounded
on `(0, δ)` for some `δ > 0`. -/
theorem tendsto_hazardRatio_nhdsGT_zero {h₀ : ℝ → ℝ} {x δ : ℝ}
    (hx : 0 < x) (hδ : 0 < δ) (hbdd : BddAbove ((fun u : ℝ ↦ |h₀ u|) '' Ioo 0 δ)) :
    Tendsto (hazardRatio h₀ x) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M, hM⟩ := hbdd
  have hmul0 : ∀ c : ℝ, Tendsto (fun u : ℝ ↦ u * c) (𝓝[>] 0) (𝓝 0) := fun c ↦ by
    have hc : Continuous (fun u : ℝ ↦ u * c) := by fun_prop
    simpa only [ContinuousWithinAt, zero_mul] using hc.continuousWithinAt (s := Ioi 0) (x := 0)
  have hphi0 : Tendsto (scaledHazard h₀) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun u : ℝ ↦ u * max M 0) ?_ (hmul0 (max M 0))
    filter_upwards [Ioo_mem_nhdsGT hδ] with u hu
    rw [Real.norm_eq_abs, scaledHazard_apply, abs_mul, abs_of_pos hu.1]
    exact mul_le_mul_of_nonneg_left ((hM ⟨u, hu, rfl⟩).trans (le_max_left M 0)) hu.1.le
  have hlin : Tendsto (fun τ : ℝ ↦ τ * x) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hmul0 x,
      by filter_upwards [self_mem_nhdsWithin] with τ hτ using mul_pos hτ hx⟩
  simpa only [zero_div] using ((hphi0.comp hlin).div_const (scaledHazard h₀ x)).congr
    fun τ ↦ (hazardRatio_eq_scaledHazard_div h₀ hx.ne' τ).symm

/-! ### Scaled-hazard equivalences, smooth-lifetime constancy exclusion, and fixed-τ witness -/

/-- Universal-`τ` monotonicity on `(0, 1]`: if `0 < h₀ x` on `(0, ∞)` and
`0 ≤ hazardRatio h₀ x τ ≤ 1` for all `τ ∈ (0, 1]` and `x > 0`, then `scaledHazard h₀` is
non-decreasing on `(0, ∞)`. -/
theorem scaledHazard_monotoneOn_of_forall_tau_Ioc {h₀ : ℝ → ℝ}
    (hh₀ : ∀ x > 0, 0 < h₀ x)
    (hAB : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ x > 0, 0 ≤ hazardRatio h₀ x τ ∧ hazardRatio h₀ x τ ≤ 1) :
    MonotoneOn (scaledHazard h₀) (Ioi 0) := by
  intro y hy x hx hyx
  rcases eq_or_lt_of_le hyx with rfl | hlt
  · exact le_rfl
  · have hr_le := (hAB (y / x) ⟨div_pos hy hx, (div_le_one hx).mpr hlt.le⟩ x hx).2
    rw [hazardRatio_eq_scaledHazard_div h₀ hx.ne' (y / x), div_mul_cancel₀ y hx.ne'] at hr_le
    have hden : 0 < scaledHazard h₀ x := by rw [scaledHazard_apply]; exact mul_pos hx (hh₀ x hx)
    exact (div_le_one hden).mp hr_le

/-- Universal-`τ` monotonicity on `[0, 1]`. -/
theorem scaledHazard_monotoneOn_of_forall_tau_Icc {h₀ : ℝ → ℝ}
    (hh₀ : ∀ x > 0, 0 < h₀ x)
    (hAB : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x > 0, 0 ≤ hazardRatio h₀ x τ ∧ hazardRatio h₀ x τ ≤ 1) :
    MonotoneOn (scaledHazard h₀) (Ioi 0) :=
  scaledHazard_monotoneOn_of_forall_tau_Ioc hh₀ fun τ hτ ↦ hAB τ ⟨hτ.1.le, hτ.2⟩

private def abcCounterexampleHazard (x : ℝ) : ℝ := 1 / 10 + 10 * x / (1 + x ^ 2) ^ 2

private def abcCounterexampleSurvival (x : ℝ) : ℝ :=
  if 0 ≤ x then Real.exp (-x / 10 - 5 * x ^ 2 / (1 + x ^ 2)) else 1

private def abcCounterexampleDensity (x : ℝ) : ℝ :=
  if 0 ≤ x then abcCounterexampleHazard x * abcCounterexampleSurvival x else 1 / 10

private lemma isSmoothLifetimePair_abcCounterexample :
    IsSmoothLifetimePair abcCounterexampleSurvival abcCounterexampleDensity := by
  rw [isSmoothLifetimePair_iff]
  let ψ : ℝ → ℝ := fun x ↦ -x / 10 - 5 * x ^ 2 / (1 + x ^ 2)
  have hden_pos : ∀ x : ℝ, 0 < 1 + x ^ 2 := fun x ↦ by positivity
  have hψ_deriv : ∀ x : ℝ, HasDerivAt ψ (-abcCounterexampleHazard x) x := fun x ↦ by
    have hx2 : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * x) x :=
      (((hasDerivAt_id' x).mul (hasDerivAt_id' x)).congr_of_eventuallyEq
        (Eventually.of_forall fun u ↦ by dsimp; ring)).congr_deriv (by ring)
    have hquot := (hx2.const_mul 5).div (hx2.const_add 1) (hden_pos x).ne'
    have hlin : HasDerivAt (fun u : ℝ ↦ -u / 10) (-1 / 10) x := by
      simpa [neg_div] using ((hasDerivAt_id' x).neg.div_const (10 : ℝ))
    refine (hlin.sub hquot).congr_deriv ?_
    dsimp only [abcCounterexampleHazard]; field_simp [(hden_pos x).ne']; ring
  refine ⟨by simp [abcCounterexampleSurvival], ?_, ?_, ?_, ?_, ?_⟩
  · have hc := Real.continuous_exp.comp
      (continuous_iff_continuousAt.mpr fun x ↦ (hψ_deriv x).continuousAt)
    exact hc.continuousWithinAt.congr
      (fun x hx ↦ by simp [abcCounterexampleSurvival, mem_Ici.mp hx, ψ])
      (by simp [abcCounterexampleSurvival, ψ])
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (f := abcCounterexampleSurvival) (h := fun x : ℝ ↦ Real.exp (-x / 10)) ?_ ?_ ?_
    · have htop := tendsto_id.atTop_div_const (by norm_num : 0 < (10 : ℝ))
      exact (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp htop)).congr
        fun x ↦ by dsimp; ring_nf
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      simp [abcCounterexampleSurvival, hx, Real.exp_nonneg]
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      simp only [abcCounterexampleSurvival, hx, ↓reduceIte]
      exact Real.exp_le_exp.mpr (by linarith [show 0 ≤ 5 * x ^ 2 / (1 + x ^ 2) by positivity])
  · intro x hx
    have hev : (fun u : ℝ ↦ Real.exp (ψ u)) =ᶠ[𝓝 x] abcCounterexampleSurvival := by
      filter_upwards [Ioi_mem_nhds hx] with u hu
      simp [abcCounterexampleSurvival, hu.out.le, ψ]
    refine ((hψ_deriv x).exp.congr_of_eventuallyEq hev.symm).congr_deriv ?_
    simp [abcCounterexampleDensity, abcCounterexampleSurvival, hx.le, ψ]; ring
  · intro x hx
    simp only [abcCounterexampleDensity, abcCounterexampleSurvival, hx.le, ↓reduceIte]
    exact mul_pos (by dsimp [abcCounterexampleHazard]; positivity) (Real.exp_pos _)
  · have hm_h : Measurable abcCounterexampleHazard := by unfold abcCounterexampleHazard; fun_prop
    exact Measurable.ite measurableSet_Ici
      (hm_h.mul (Measurable.ite measurableSet_Ici (by fun_prop) measurable_const)) measurable_const

/-- Counterexample showing that for a fixed `τ ∈ (0, 1]`, `(A(τ) ∧ B(τ)) ⇒ C` fails even for a
genuine `IsSmoothLifetimePair`. -/
theorem exists_smoothLifetimePair_abc_fixed_tau_counterexample :
    ∃ (S₀ f₀ h₀ : ℝ → ℝ) (τ : ℝ),
      IsSmoothLifetimePair S₀ f₀ ∧ (∀ x > 0, f₀ x / S₀ x = h₀ x) ∧ (∀ x > 0, 0 < h₀ x) ∧
      τ ∈ Ioc (0 : ℝ) 1 ∧ (∀ x > 0, 0 ≤ hazardRatio h₀ x τ ∧ hazardRatio h₀ x τ ≤ 1) ∧
      ¬ MonotoneOn (scaledHazard h₀) (Ioi 0) := by
  have hh_pos : ∀ z > 0, 0 < abcCounterexampleHazard z := fun z _ ↦ by
    dsimp [abcCounterexampleHazard]; positivity
  refine ⟨abcCounterexampleSurvival, abcCounterexampleDensity, abcCounterexampleHazard, 1 / 100,
    isSmoothLifetimePair_abcCounterexample, ?_, hh_pos, by constructor <;> norm_num, ?_, ?_⟩
  · intro x hx
    have hs : abcCounterexampleSurvival x ≠ 0 := by
      simp [abcCounterexampleSurvival, hx.le, Real.exp_ne_zero]
    simp [abcCounterexampleDensity, hx.le, mul_div_cancel_right₀ _ hs]
  · intro x hx
    set u : ℝ := (1 / 100 : ℝ) * x
    have hu : 0 < u := mul_pos (by norm_num) hx
    rw [hazardRatio_of_ne_zero _ x (by norm_num)]
    refine ⟨div_nonneg (mul_nonneg (by norm_num) (hh_pos u hu).le) (hh_pos x hx).le, ?_⟩
    rw [div_le_one (hh_pos x hx)]
    have hden_ge : 2 * u ≤ (1 + u ^ 2) ^ 2 := by
      linarith [show 0 ≤ (1 - u) ^ 2 + u ^ 2 + u ^ 4 by positivity]
    have hfrac_le : 10 * u ^ 2 / (1 + u ^ 2) ^ 2 ≤ 5 * u := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have hlhs : u * abcCounterexampleHazard u ≤ 51 / 10 * u := by
      dsimp only [abcCounterexampleHazard]
      linarith [show u * (1 / 10 + 10 * u / (1 + u ^ 2) ^ 2) =
        u / 10 + 10 * u ^ 2 / (1 + u ^ 2) ^ 2 by ring]
    have hrhs : 10 * u ≤ x * abcCounterexampleHazard x := by
      dsimp only [abcCounterexampleHazard]
      linarith [show 0 ≤ x * (10 * x / (1 + x ^ 2) ^ 2) by positivity,
        show x * (1 / 10) = 10 * u by dsimp [u]; ring]
    exact le_of_mul_le_mul_left (a := x) (by
      linarith [show x * ((1 / 100 : ℝ) * abcCounterexampleHazard u) =
        u * abcCounterexampleHazard u by dsimp [u]; ring]) hx
  · intro hmono
    have h12 := hmono (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2) (by norm_num)
    norm_num [scaledHazard_apply, abcCounterexampleHazard] at h12

/-- Sufficiency `(C ∧ B) ⇒ A` for all `τ ∈ [0, 1]` and `x > 0`. -/
theorem hazardRatio_mem_Icc_of_scaledHazard_monotoneOn {h₀ : ℝ → ℝ}
    (hh₀ : ∀ x > 0, 0 < h₀ x) (hC : MonotoneOn (scaledHazard h₀) (Ioi 0))
    {τ x : ℝ} (hB : τ ∈ Icc (0 : ℝ) 1) (hx : 0 < x) :
    0 ≤ hazardRatio h₀ x τ ∧ hazardRatio h₀ x τ ≤ 1 := by
  rcases eq_or_lt_of_le hB.1 with rfl | hτ_pos
  · simp
  · rw [hazardRatio_eq_scaledHazard_div h₀ hx.ne' τ]
    have htx : 0 < τ * x := mul_pos hτ_pos hx
    have hphi_pos : 0 < scaledHazard h₀ x := by rw [scaledHazard_apply]; exact mul_pos hx (hh₀ x hx)
    have hphi_tx : 0 < scaledHazard h₀ (τ * x) := by
      rw [scaledHazard_apply]; exact mul_pos htx (hh₀ _ htx)
    exact ⟨div_nonneg hphi_tx.le hphi_pos.le,
      (div_le_one hphi_pos).mpr (hC htx hx (by nlinarith [hB.2]))⟩

/-- Necessity `(C ∧ A) ⇒ B` on `τ > 0` up to positive constancy of `scaledHazard h₀`. -/
theorem tau_mem_Ioc_or_scaledHazard_const {h₀ : ℝ → ℝ} {τ : ℝ}
    (hh₀ : ∀ x > 0, 0 < h₀ x) (hτ : 0 < τ) (hC : MonotoneOn (scaledHazard h₀) (Ioi 0))
    (hA : ∀ x > 0, 0 ≤ hazardRatio h₀ x τ ∧ hazardRatio h₀ x τ ≤ 1) :
    τ ∈ Ioc (0 : ℝ) 1 ∨ ∃ K > 0, ∀ x > 0, scaledHazard h₀ x = K := by
  by_cases hle : τ ≤ 1
  · exact Or.inl ⟨hτ, hle⟩
  · right
    have hτ1 : 1 < τ := not_le.mp hle
    have hstep : ∀ x > 0, scaledHazard h₀ (τ * x) = scaledHazard h₀ x := fun x hx ↦ by
      have hr := (hA x hx).2; rw [hazardRatio_eq_scaledHazard_div h₀ hx.ne' τ] at hr
      have hpos : 0 < scaledHazard h₀ x := by rw [scaledHazard_apply]; exact mul_pos hx (hh₀ x hx)
      exact le_antisymm ((div_le_one hpos).mp hr) (hC hx (mul_pos hτ hx) (by nlinarith))
    have hpow : ∀ (n : ℕ) {x : ℝ}, 0 < x → scaledHazard h₀ (τ ^ n * x) = scaledHazard h₀ x := by
      intro n; induction n with
      | zero => intro x _; simp
      | succ n ih =>
        intro x hx
        rw [pow_succ', mul_assoc, hstep _ (mul_pos (pow_pos hτ n) hx), ih hx]
    have hconst_le : ∀ {u v : ℝ}, 0 < u → u ≤ v → scaledHazard h₀ u = scaledHazard h₀ v :=
      fun {u v} hu huv ↦ by
        obtain ⟨n, hn⟩ := (((tendsto_pow_atTop_atTop_of_one_lt hτ1).atTop_mul_const hu
          ).eventually_ge_atTop v).exists
        have h2 := hC (hu.trans_le huv) (mul_pos (pow_pos hτ n) hu) hn
        rw [hpow n hu] at h2; exact le_antisymm (hC hu (hu.trans_le huv) huv) h2
    have hK_pos : 0 < scaledHazard h₀ 1 := by
      rw [scaledHazard_apply]; exact mul_pos zero_lt_one (hh₀ 1 zero_lt_one)
    exact ⟨scaledHazard h₀ 1, hK_pos, fun x hx ↦
      (le_total x 1).elim (hconst_le hx) fun h1x ↦ (hconst_le zero_lt_one h1x).symm⟩

/-- Extension of `(C ∧ A) ⇒ B` to `τ ≥ 0` up to constancy of `scaledHazard h₀`. -/
theorem tau_mem_Icc_or_scaledHazard_const {h₀ : ℝ → ℝ} {τ : ℝ}
    (hh₀ : ∀ x > 0, 0 < h₀ x) (hτ : 0 ≤ τ) (hC : MonotoneOn (scaledHazard h₀) (Ioi 0))
    (hA : ∀ x > 0, 0 ≤ hazardRatio h₀ x τ ∧ hazardRatio h₀ x τ ≤ 1) :
    τ ∈ Icc (0 : ℝ) 1 ∨ ∃ K > 0, ∀ x > 0, scaledHazard h₀ x = K := by
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · exact Or.inl ⟨le_rfl, zero_le_one⟩
  · exact (tau_mem_Ioc_or_scaledHazard_const hh₀ hτ_pos hC hA).imp (fun h ↦ ⟨h.1.le, h.2⟩) id

/-- Converse constant-`ϕ` case: if `scaledHazard h₀ = K > 0` on `(0, ∞)`, then
`hazardRatio h₀ x τ = 1` for all `τ > 0` and `x > 0`. -/
theorem hazardRatio_eq_one_of_scaledHazard_const {h₀ : ℝ → ℝ} {K τ x : ℝ}
    (hK : 0 < K) (hconst : ∀ u > 0, scaledHazard h₀ u = K) (hτ : 0 < τ) (hx : 0 < x) :
    hazardRatio h₀ x τ = 1 := by
  rw [hazardRatio_eq_scaledHazard_div h₀ hx.ne' τ, hconst _ (mul_pos hτ hx), hconst x hx,
    div_self hK.ne']

/-- No `IsSmoothLifetimePair` has a positive constant scaled hazard on `(0, ∞)`. -/
theorem not_scaledHazard_const_of_isSmoothLifetimePair {S₀ f₀ h₀ : ℝ → ℝ}
    (h : IsSmoothLifetimePair S₀ f₀) (hh₀ : ∀ x > 0, h₀ x = f₀ x / S₀ x) :
    ¬ ∃ K > 0, ∀ x > 0, scaledHazard h₀ x = K := by
  rintro ⟨K, hK, hconst⟩
  let G : ℝ → ℝ := fun x ↦ S₀ x * x ^ K
  have hG_cont : ContinuousOn G (Icc 0 1) :=
    (h.continuousOn_Ici.mono Icc_subset_Ici_self).mul
      (Real.continuous_rpow_const hK.le).continuousOn
  have hG_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt G 0 x := fun x hx ↦ by
    have hSx : 0 < S₀ x := h.pos_of_nonneg hx.1.le
    refine (((isSmoothLifetimePair_iff.mp h).2.2.2.1 x hx.1).mul
      (Real.hasDerivAt_rpow_const (Or.inl hx.1.ne'))).congr_deriv ?_
    have hc := hconst x hx.1; rw [scaledHazard_apply, hh₀ x hx.1] at hc
    have hpow : x * x ^ (K - 1) = x ^ K := mul_rpow_sub_one hx.1 K
    have hK_eq : K = x * (f₀ x / S₀ x) := hc.symm
    rw [hK_eq] at hpow
    have hrew : S₀ x * (K * x ^ (K - 1)) = f₀ x * x ^ K := by
      calc S₀ x * (K * x ^ (K - 1))
          = S₀ x * ((x * (f₀ x / S₀ x)) * x ^ (K - 1)) := by rw [← hc]
        _ = f₀ x * (x * x ^ (K - 1)) := by field_simp [hSx.ne']
        _ = f₀ x * x ^ K := by rw [mul_rpow_sub_one hx.1 K]
    linarith
  obtain ⟨c, _, hslope⟩ :=
    exists_hasDerivAt_eq_slope G (fun _ ↦ (0 : ℝ)) zero_lt_one hG_cont hG_deriv
  have hG0 : G 0 = 0 := by simp [G, Real.zero_rpow hK.ne']
  have hG1 : G 1 = S₀ 1 := by simp [G]
  linarith [h.pos_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1)]

/-! ### Increasing failure rate and factored hazard characterizations -/

/-- If `h₀` is positive and non-decreasing on `(0, ∞)`, then `scaledHazard h₀` is strictly
increasing on `(0, ∞)`. -/
theorem strictMonoOn_scaledHazard_of_monotoneOn {h₀ : ℝ → ℝ}
    (hh₀ : ∀ x > 0, 0 < h₀ x) (hmono : MonotoneOn h₀ (Ioi 0)) :
    StrictMonoOn (scaledHazard h₀) (Ioi 0) := fun x hx y hy hxy ↦ by
  rw [scaledHazard_apply, scaledHazard_apply]
  exact (mul_lt_mul_of_pos_right hxy (hh₀ x hx)).trans_le
    (mul_le_mul_of_nonneg_left (hmono hx hy hxy.le) hy.le)

/-- Increasing failure rate characterization for `τ ≥ 0`: `0 ≤ hazardRatio h₀ x τ ≤ 1` for all
`x > 0` iff `τ ∈ [0, 1]`. -/
theorem hazardRatio_bounds_iff_of_monotoneOn_hazard {h₀ : ℝ → ℝ} {τ : ℝ}
    (hh₀ : ∀ x > 0, 0 < h₀ x) (hmono : MonotoneOn h₀ (Ioi 0)) (hτ : 0 ≤ τ) :
    (∀ x > 0, 0 ≤ hazardRatio h₀ x τ ∧ hazardRatio h₀ x τ ≤ 1) ↔ τ ∈ Icc (0 : ℝ) 1 := by
  have hs := strictMonoOn_scaledHazard_of_monotoneOn hh₀ hmono
  refine ⟨fun hA ↦ ?_, fun hB x hx ↦
    hazardRatio_mem_Icc_of_scaledHazard_monotoneOn hh₀ hs.monotoneOn hB hx⟩
  rcases tau_mem_Icc_or_scaledHazard_const hh₀ hτ hs.monotoneOn hA with hmem | ⟨K, _, hK⟩
  · exact hmem
  · exfalso
    have h12 := hs zero_lt_one (by norm_num : (0 : ℝ) < 2) one_lt_two
    rw [hK 1 zero_lt_one, hK 2 (by norm_num)] at h12; exact lt_irrefl K h12

/-- Unconstrained-`τ` increasing failure rate characterization when `0 < h₀ u` everywhere. -/
theorem hazardRatio_bounds_iff_of_monotoneOn_hazard_all {h₀ : ℝ → ℝ} {τ : ℝ}
    (hh₀ : ∀ u : ℝ, 0 < h₀ u) (hmono : MonotoneOn h₀ (Ioi 0)) :
    (∀ x > 0, 0 ≤ hazardRatio h₀ x τ ∧ hazardRatio h₀ x τ ≤ 1) ↔ τ ∈ Icc (0 : ℝ) 1 := by
  by_cases hτ : 0 ≤ τ
  · exact hazardRatio_bounds_iff_of_monotoneOn_hazard (fun x _ ↦ hh₀ x) hmono hτ
  · have hτ_neg : τ < 0 := not_le.mp hτ
    refine ⟨fun hA ↦ ?_, fun hB ↦ absurd hB.1 hτ⟩
    have hr1 := (hA 1 zero_lt_one).1; rw [hazardRatio_of_ne_zero h₀ 1 hτ_neg.ne] at hr1
    linarith [div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hτ_neg (hh₀ (τ * 1))) (hh₀ 1)]

/-- Under `h₀ x = C * x ^ (p - 1) * g x` with `C > 0`, `p ≥ 0`, and `g > 0` non-decreasing on
`(0, ∞)`, `scaledHazard h₀` is non-decreasing on `(0, ∞)`. -/
theorem monotoneOn_scaledHazard_of_factor_hazard {h₀ g : ℝ → ℝ} {C p : ℝ}
    (hC : 0 < C) (hp : 0 ≤ p) (hg_pos : ∀ x > 0, 0 < g x) (hg_mono : MonotoneOn g (Ioi 0))
    (hfac : ∀ x > 0, h₀ x = C * x ^ (p - 1) * g x) :
    MonotoneOn (scaledHazard h₀) (Ioi 0) := by
  have hphi_eq : ∀ x > 0, scaledHazard h₀ x = C * x ^ p * g x := fun x hx ↦ by
    rw [scaledHazard_apply, hfac x hx, ← mul_rpow_sub_one hx p]; ring
  intro x hx y hy hxy; rw [hphi_eq x hx, hphi_eq y hy]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.le hxy hp) hC.le)
    (hg_mono hx hy hxy) (hg_pos x hx).le (mul_nonneg hC.le (Real.rpow_nonneg hy.le p))

/-- Factorization identity `hazardRatio h₀ x τ = τ ^ p * (g (τ * x) / g x)` for `x, τ > 0`. -/
theorem hazardRatio_factor_eq {h₀ g : ℝ → ℝ} {C p x τ : ℝ}
    (hC : 0 < C) (hx : 0 < x) (hτ : 0 < τ)
    (hfac : ∀ u > 0, h₀ u = C * u ^ (p - 1) * g u) :
    hazardRatio h₀ x τ = τ ^ p * (g (τ * x) / g x) := by
  rw [hazardRatio_of_ne_zero h₀ x hτ.ne', hfac (τ * x) (mul_pos hτ hx), hfac x hx,
    Real.mul_rpow hτ.le hx.le, ← mul_rpow_sub_one hτ p]
  have hx_ne : x ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hx (p - 1)).ne'
  field_simp [hC.ne', hx_ne]

/-- Unconditional sufficiency for factored hazards (`p ≥ 0`): `τ ∈ [0, 1]` implies
`0 ≤ hazardRatio h₀ x τ ≤ 1` for every `x > 0`. -/
theorem hazardRatio_mem_Icc_of_factor_hazard {h₀ g : ℝ → ℝ} {C p τ x : ℝ}
    (hC : 0 < C) (hp : 0 ≤ p) (hg_pos : ∀ u > 0, 0 < g u) (hg_mono : MonotoneOn g (Ioi 0))
    (hfac : ∀ u > 0, h₀ u = C * u ^ (p - 1) * g u) (hτ : τ ∈ Icc (0 : ℝ) 1) (hx : 0 < x) :
    0 ≤ hazardRatio h₀ x τ ∧ hazardRatio h₀ x τ ≤ 1 :=
  hazardRatio_mem_Icc_of_scaledHazard_monotoneOn
    (fun u hu ↦ by
      rw [hfac u hu]; exact mul_pos (mul_pos hC (Real.rpow_pos_of_pos hu (p - 1))) (hg_pos u hu))
    (monotoneOn_scaledHazard_of_factor_hazard hC hp hg_pos hg_mono hfac) hτ hx

/-- Pointwise-in-`x` factored-hazard equivalence when `p > 0`. -/
theorem hazardRatio_bounds_iff_of_factor_hazard_pos_exp {h₀ g : ℝ → ℝ} {C p τ x : ℝ}
    (hC : 0 < C) (hp : 0 < p) (hg_pos : ∀ u > 0, 0 < g u) (hg_mono : MonotoneOn g (Ioi 0))
    (hfac : ∀ u > 0, h₀ u = C * u ^ (p - 1) * g u) (hτ : 0 ≤ τ) (hx : 0 < x) :
    (0 ≤ hazardRatio h₀ x τ ∧ hazardRatio h₀ x τ ≤ 1) ↔ τ ∈ Icc (0 : ℝ) 1 := by
  refine ⟨fun ⟨_, hr_le⟩ ↦ ⟨hτ, ?_⟩,
    fun hB ↦ hazardRatio_mem_Icc_of_factor_hazard hC hp.le hg_pos hg_mono hfac hB hx⟩
  by_contra hnot
  have hτ1 : 1 < τ := not_le.mp hnot
  have hτ_pos : 0 < τ := zero_lt_one.trans hτ1
  rw [hazardRatio_factor_eq hC hx hτ_pos hfac] at hr_le
  have hg_ge : 1 ≤ g (τ * x) / g x :=
    (one_le_div (hg_pos x hx)).mpr (hg_mono hx (mul_pos hτ_pos hx) (by nlinarith))
  have hle : τ ^ p ≤ τ ^ p * (g (τ * x) / g x) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hg_ge (Real.rpow_pos_of_pos hτ_pos p).le
  linarith [Real.one_lt_rpow hτ1 hp]

/-- Factored-hazard characterization across `p ≥ 0`: whenever `p > 0` or `g` is non-constant on
`(0, ∞)`, `(∀ x > 0, 0 ≤ hazardRatio h₀ x τ ≤ 1) ↔ τ ∈ [0, 1]` for `τ ≥ 0`. -/
theorem hazardRatio_bounds_iff_of_factor_hazard {h₀ g : ℝ → ℝ} {C p τ : ℝ}
    (hC : 0 < C) (hp : 0 ≤ p) (hg_pos : ∀ u > 0, 0 < g u) (hg_mono : MonotoneOn g (Ioi 0))
    (hfac : ∀ u > 0, h₀ u = C * u ^ (p - 1) * g u)
    (hnondeg : 0 < p ∨ ∃ x₁ > 0, ∃ x₂ > 0, g x₁ ≠ g x₂) (hτ : 0 ≤ τ) :
    (∀ x > 0, 0 ≤ hazardRatio h₀ x τ ∧ hazardRatio h₀ x τ ≤ 1) ↔ τ ∈ Icc (0 : ℝ) 1 := by
  refine ⟨fun hA ↦ ?_,
    fun hB x hx ↦ hazardRatio_mem_Icc_of_factor_hazard hC hp hg_pos hg_mono hfac hB hx⟩
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · rcases hnondeg with hp0 | ⟨x₁, hx₁, x₂, hx₂, hne⟩
    · exact absurd hp0 (lt_irrefl 0)
    · have hh₀_pos : ∀ u > 0, 0 < h₀ u := fun u hu ↦ by
        rw [hfac u hu]; exact mul_pos (mul_pos hC (Real.rpow_pos_of_pos hu _)) (hg_pos u hu)
      rcases tau_mem_Icc_or_scaledHazard_const hh₀_pos hτ
        (monotoneOn_scaledHazard_of_factor_hazard hC le_rfl hg_pos hg_mono hfac) hA with
        hmem | ⟨K, _, hK⟩
      · exact hmem
      · exfalso
        have hgx : ∀ u > 0, g u = K / C := fun u hu ↦ by
          have hu_eq := hK u hu
          rw [scaledHazard_apply, hfac u hu, zero_sub, Real.rpow_neg_one] at hu_eq
          have hcancel : u * (C * u⁻¹ * g u) = C * g u := by field_simp [hu.ne']
          exact eq_div_of_mul_eq hC.ne' (by linarith)
        exact hne ((hgx x₁ hx₁).trans (hgx x₂ hx₂).symm)
  · exact (hazardRatio_bounds_iff_of_factor_hazard_pos_exp
      hC hp_pos hg_pos hg_mono hfac hτ zero_lt_one).mp (hA 1 zero_lt_one)

/-- Unconditional factored-hazard characterization (`p ≥ 0`) for any `IsSmoothLifetimePair`. -/
theorem hazardRatio_bounds_iff_of_factor_hazard_smoothLifetime
    {S₀ f₀ h₀ g : ℝ → ℝ} {C p τ : ℝ}
    (hsmooth : IsSmoothLifetimePair S₀ f₀) (hh₀ : ∀ u > 0, h₀ u = f₀ u / S₀ u)
    (hC : 0 < C) (hp : 0 ≤ p) (hg_pos : ∀ u > 0, 0 < g u) (hg_mono : MonotoneOn g (Ioi 0))
    (hfac : ∀ u > 0, h₀ u = C * u ^ (p - 1) * g u) (hτ : 0 ≤ τ) :
    (∀ x > 0, 0 ≤ hazardRatio h₀ x τ ∧ hazardRatio h₀ x τ ≤ 1) ↔ τ ∈ Icc (0 : ℝ) 1 := by
  refine ⟨fun hA ↦ ?_,
    fun hB x hx ↦ hazardRatio_mem_Icc_of_factor_hazard hC hp hg_pos hg_mono hfac hB hx⟩
  have hh₀_pos : ∀ u > 0, 0 < h₀ u := fun u hu ↦ by
    rw [hfac u hu]; exact mul_pos (mul_pos hC (Real.rpow_pos_of_pos hu (p - 1))) (hg_pos u hu)
  rcases tau_mem_Icc_or_scaledHazard_const hh₀_pos hτ
    (monotoneOn_scaledHazard_of_factor_hazard hC hp hg_pos hg_mono hfac) hA with hmem | hconst
  · exact hmem
  · exact absurd hconst (not_scaledHazard_const_of_isSmoothLifetimePair hsmooth hh₀)

/-- Boundary counterexample at `p = 0`, `C = 1`, `g = 1`, `h₀ x = x⁻¹`, `τ = 2`: all hypotheses
of the factored-hazard theorem hold, yet `hazardRatio h₀ x 2 = 1 ∈ [0, 1]` while `2 ∉ [0, 1]`. -/
theorem factor_hazard_p_zero_const_counterexample :
    ∃ (C p : ℝ) (g h₀ : ℝ → ℝ) (τ : ℝ),
      0 < C ∧ 0 ≤ p ∧ (∀ x > 0, 0 < g x) ∧ MonotoneOn g (Ioi 0) ∧
      (∀ x > 0, h₀ x = C * x ^ (p - 1) * g x) ∧ 0 < τ ∧
      (∀ x > 0, hazardRatio h₀ x τ = 1 ∧ 0 ≤ hazardRatio h₀ x τ ∧ hazardRatio h₀ x τ ≤ 1) ∧
      τ ∉ Icc (0 : ℝ) 1 := by
  refine ⟨1, 0, fun _ ↦ 1, fun x ↦ x⁻¹, 2, zero_lt_one, le_rfl, fun _ _ ↦ zero_lt_one,
    monotoneOn_const, fun x _ ↦ by simp [Real.rpow_neg_one], two_pos, fun x hx ↦ ?_, by norm_num⟩
  have h1 : hazardRatio (fun u : ℝ ↦ u⁻¹) x 2 = 1 := by
    rw [hazardRatio_of_ne_zero _ x two_ne_zero]; field_simp [hx.ne']
  exact ⟨h1, by linarith, by linarith⟩

end Papers.arxiv_2511_15769
