module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuli Chen, Junyong Eom, Gen Nakamura, Goro
   Nishimura, "Direct inversion scheme of time-domain fluorescence diffuse optical tomography by
   asymptotic analysis of peak time", arXiv:2502.01037, https://arxiv.org/abs/2502.01037.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_01037.ForwardModel

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Large-Lifetime Approximate Peak Time Equations and Unique Existence

This module formalizes the large-fluorescence-lifetime (`\ell \gg 1`) approximate peak-time
equations, lifetime lower-bound conditions, unique positive root existence, asymptotic profile,
and exact excess-time logarithmic bounds from Section 1, Section 2.2 (Definition 2.6), and
Section 3 of Chen, Eom, Nakamura, and Nishimura (`arXiv:2502.01037`, CC BY 4.0), in Lean with
standard Lean axioms. Asymptotic error bounds and counterexamples to Theorem 2.7 are formalized
in `Papers.«arxiv-2502.01037».LargeLifetimeAsymp`.

## Main declarations

- Root equations & conditions (`\eqref{previousScheme}`, `\eqref{ourScheme}`,
  `\eqref{ellcondition1}`, `\eqref{NonlinearScheme}`, `\eqref{ellcondition2}`, Definition 2.6):
  `Papers.«arxiv-2502.01037».IsPreviousLargeLifetimeRoot`,
  `Papers.«arxiv-2502.01037».IsLargeLifetimePeakRoot`,
  `Papers.«arxiv-2502.01037».LargeLifetimeCondition`,
  `Papers.«arxiv-2502.01037».existsUnique_isLargeLifetimePeakRoot`,
  `Papers.«arxiv-2502.01037».largeLifetimeApproxPeakTime`,
  `Papers.«arxiv-2502.01037».largeLifetimeApproxPeakTime_spec`,
  `Papers.«arxiv-2502.01037».largeLifetimeApproxPeakTime_gt`,
  `Papers.«arxiv-2502.01037».largeLifetimeApproxPeakTime_pos`,
  `Papers.«arxiv-2502.01037».largeLifetimeApproxPeakTime_eq`.
- Asymptotic parameter, two-term profile, and exact excess-time bounds (`\eqref{defalpha}`,
  `\eqref{asymptotic2}`):
  `Papers.«arxiv-2502.01037».largeLifetimeAlpha`,
  `Papers.«arxiv-2502.01037».largeLifetimeAsympProfile`,
  `Papers.«arxiv-2502.01037».largeLifetime_eps_bounds`.

## Source correspondence (`arXiv.tex`)

- Section 1 (`\eqref{previousScheme}`, `\eqref{ourScheme}`, lines 257–267) & Section 2.2
  (`\eqref{ellcondition1}`, `\eqref{NonlinearScheme}`, `\eqref{ellcondition2}`, Definition 2.6
  `\label{def_linfty}`, lines 542–577): `IsPreviousLargeLifetimeRoot`,
  `IsLargeLifetimePeakRoot`, `LargeLifetimeCondition`, `existsUnique_isLargeLifetimePeakRoot`,
  `largeLifetimeApproxPeakTime`, `largeLifetimeApproxPeakTime_spec`,
  `largeLifetimeApproxPeakTime_gt`, `largeLifetimeApproxPeakTime_pos`,
  `largeLifetimeApproxPeakTime_eq`.
- Section 2.2 (`\eqref{defalpha}`, lines 579–605) & Section 3 (`\eqref{asymptotic2}`,
  lines 685–690): `largeLifetimeAlpha`, `largeLifetimeAsympProfile`, `largeLifetime_eps_bounds`.
  Theorem 2.7 (`\label{thm_linfty}`, `\eqref{asympofpeak2}`) and its counterexamples are in
  `Papers.«arxiv-2502.01037».LargeLifetimeAsymp`.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2502_01037

/-! ### Equations and definitions for large fluorescence lifetime -/

/-- Root equation `\eqref{previousScheme}` for the previous large-lifetime approximate peak time
scheme (`\ell \gg 1`, `x_{c3} \gg 1`). -/
def IsPreviousLargeLifetimeRoot (k lam ℓ t : ℝ) : Prop :=
  0 < t ∧
    Real.exp (-(Real.sqrt k * t - lam) ^ 2 / t) =
      Real.sqrt Real.pi * ℓ⁻¹ * lam⁻¹ * t ^ (3 / 2 : ℝ)

/-- Characterization of `IsPreviousLargeLifetimeRoot`. -/
@[simp, grind =]
theorem isPreviousLargeLifetimeRoot_iff (k lam ℓ t : ℝ) :
    IsPreviousLargeLifetimeRoot k lam ℓ t ↔
      0 < t ∧
        Real.exp (-(Real.sqrt k * t - lam) ^ 2 / t) =
          Real.sqrt Real.pi * ℓ⁻¹ * lam⁻¹ * t ^ (3 / 2 : ℝ) := by
  unfold IsPreviousLargeLifetimeRoot; rfl

/-- Root condition (`\eqref{ellcondition1}` and `\eqref{NonlinearScheme}` / `\eqref{ourScheme}`)
defining the large-lifetime approximate peak time `t^p_\infty` in Definition 2.6. -/
def IsLargeLifetimePeakRoot (v D k β lam xc3 ℓ t : ℝ) : Prop :=
  k⁻¹ < ℓ ∧
    lam * (k - ℓ⁻¹) ^ (-(1 / 2 : ℝ)) < t ∧
    Real.exp (-(Real.sqrt (k - ℓ⁻¹) * t - lam) ^ 2 / t) =
      Real.sqrt Real.pi * ℓ⁻¹ * lam⁻¹ * t ^ (3 / 2 : ℝ) *
        ((xc3 + β * v * D * t) / (xc3 + β * v * D * lam * (k - ℓ⁻¹) ^ (-(1 / 2 : ℝ)))) ^ 2

/-- Characterization of `IsLargeLifetimePeakRoot`. -/
@[simp, grind =]
theorem isLargeLifetimePeakRoot_iff (v D k β lam xc3 ℓ t : ℝ) :
    IsLargeLifetimePeakRoot v D k β lam xc3 ℓ t ↔
      k⁻¹ < ℓ ∧
        lam * (k - ℓ⁻¹) ^ (-(1 / 2 : ℝ)) < t ∧
        Real.exp (-(Real.sqrt (k - ℓ⁻¹) * t - lam) ^ 2 / t) =
          Real.sqrt Real.pi * ℓ⁻¹ * lam⁻¹ * t ^ (3 / 2 : ℝ) *
            ((xc3 + β * v * D * t) /
              (xc3 + β * v * D * lam * (k - ℓ⁻¹) ^ (-(1 / 2 : ℝ)))) ^ 2 := by
  unfold IsLargeLifetimePeakRoot; rfl

/-- Lifetime lower-bound conditions `\eqref{ellcondition1}` and `\eqref{ellcondition2}` ensuring
unique existence of the large-lifetime approximate peak time. -/
def LargeLifetimeCondition (k lam ℓ : ℝ) : Prop :=
  k⁻¹ < ℓ ∧ Real.sqrt Real.pi * (k - ℓ⁻¹) ^ (-(3 / 4 : ℝ)) * lam ^ (1 / 2 : ℝ) < ℓ

/-- Characterization of `LargeLifetimeCondition`. -/
@[simp, grind =]
theorem largeLifetimeCondition_iff (k lam ℓ : ℝ) :
    LargeLifetimeCondition k lam ℓ ↔
      k⁻¹ < ℓ ∧ Real.sqrt Real.pi * (k - ℓ⁻¹) ^ (-(3 / 4 : ℝ)) * lam ^ (1 / 2 : ℝ) < ℓ := by
  unfold LargeLifetimeCondition; rfl

/-- Dimensionless logarithmic parameter `\alpha_\lambda` in `\eqref{defalpha}`. -/
def largeLifetimeAlpha (k lam ℓ : ℝ) : ℝ :=
  Real.sqrt (-Real.log (Real.sqrt Real.pi * ℓ⁻¹ * (k - ℓ⁻¹) ^ (-(3 / 4 : ℝ)) * lam ^ (1 / 2 : ℝ)))

/-- Evaluation formula for `largeLifetimeAlpha`. -/
@[simp, grind =]
theorem largeLifetimeAlpha_apply (k lam ℓ : ℝ) :
    largeLifetimeAlpha k lam ℓ =
      Real.sqrt
        (-Real.log (Real.sqrt Real.pi * ℓ⁻¹ * (k - ℓ⁻¹) ^ (-(3 / 4 : ℝ)) * lam ^ (1 / 2 : ℝ))) := by
  unfold largeLifetimeAlpha; rfl

/-- Two-term asymptotic profile `t_{\mathrm{peak}}^l` for large fluorescence lifetime
(`\eqref{asymptotic2}`). -/
def largeLifetimeAsympProfile (k lam ℓ : ℝ) : ℝ :=
  (k - ℓ⁻¹) ^ (-(1 / 2 : ℝ)) * lam +
    (k - ℓ⁻¹) ^ (-(3 / 4 : ℝ)) * largeLifetimeAlpha k lam ℓ * lam ^ (1 / 2 : ℝ)

/-- Evaluation formula for `largeLifetimeAsympProfile`. -/
@[simp, grind =]
theorem largeLifetimeAsympProfile_apply (k lam ℓ : ℝ) :
    largeLifetimeAsympProfile k lam ℓ =
      (k - ℓ⁻¹) ^ (-(1 / 2 : ℝ)) * lam +
        (k - ℓ⁻¹) ^ (-(3 / 4 : ℝ)) * largeLifetimeAlpha k lam ℓ * lam ^ (1 / 2 : ℝ) := by
  unfold largeLifetimeAsympProfile; rfl

/-! ### Basic positivity and algebraic identities under `LargeLifetimeCondition` -/

/-- Under `LargeLifetimeCondition k lam ℓ` with `0 < k`, the lifetime `ℓ` is strictly positive. -/
theorem largeLifetimeCondition_pos_ell {k lam ℓ : ℝ} (hk : 0 < k)
    (hcond : LargeLifetimeCondition k lam ℓ) : 0 < ℓ :=
  lt_trans (inv_pos.mpr hk) hcond.1

/-- Under `LargeLifetimeCondition k lam ℓ` with `0 < k`, the effective decay rate `k - ℓ⁻¹` is
strictly positive. -/
theorem largeLifetimeCondition_sub_inv_pos {k lam ℓ : ℝ} (hk : 0 < k)
    (hcond : LargeLifetimeCondition k lam ℓ) : 0 < k - ℓ⁻¹ := by
  have hℓ : 0 < ℓ := largeLifetimeCondition_pos_ell hk hcond
  have hinv : ℓ⁻¹ < k := (inv_lt_comm₀ hk hℓ).mp hcond.1
  linarith

/-- Under `LargeLifetimeCondition k lam ℓ` with `0 < k` and `0 < lam`, the dimensionless ratio
`q = √π ℓ⁻¹ (k - ℓ⁻¹)^{-3/4} λ^{1/2}` lies strictly between `0` and `1`. -/
theorem largeLifetimeCondition_ratio_mem_Ioo {k lam ℓ : ℝ} (hk : 0 < k) (hlam : 0 < lam)
    (hcond : LargeLifetimeCondition k lam ℓ) :
    Real.sqrt Real.pi * ℓ⁻¹ * (k - ℓ⁻¹) ^ (-(3 / 4 : ℝ)) * lam ^ (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by
  have hℓ : 0 < ℓ := largeLifetimeCondition_pos_ell hk hcond
  have hκ : 0 < k - ℓ⁻¹ := largeLifetimeCondition_sub_inv_pos hk hcond
  refine ⟨by positivity, ?_⟩
  have hmul := mul_lt_mul_of_pos_right hcond.2 (inv_pos.mpr hℓ)
  rw [mul_inv_cancel₀ hℓ.ne'] at hmul
  linarith [show Real.sqrt Real.pi * ℓ⁻¹ * (k - ℓ⁻¹) ^ (-(3 / 4 : ℝ)) * lam ^ (1 / 2 : ℝ) =
    Real.sqrt Real.pi * (k - ℓ⁻¹) ^ (-(3 / 4 : ℝ)) * lam ^ (1 / 2 : ℝ) * ℓ⁻¹ by ring]

/-- Strict positivity of `largeLifetimeAlpha` under `LargeLifetimeCondition`. -/
theorem largeLifetimeAlpha_pos {k lam ℓ : ℝ} (hk : 0 < k) (hlam : 0 < lam)
    (hcond : LargeLifetimeCondition k lam ℓ) : 0 < largeLifetimeAlpha k lam ℓ := by
  obtain ⟨hq0, hq1⟩ := largeLifetimeCondition_ratio_mem_Ioo hk hlam hcond
  rw [largeLifetimeAlpha_apply, Real.sqrt_pos, neg_pos]
  exact Real.log_neg hq0 hq1

/-- Square of `largeLifetimeAlpha` under `LargeLifetimeCondition`. -/
theorem sq_largeLifetimeAlpha {k lam ℓ : ℝ} (hk : 0 < k) (hlam : 0 < lam)
    (hcond : LargeLifetimeCondition k lam ℓ) :
    (largeLifetimeAlpha k lam ℓ) ^ 2 =
      -Real.log (Real.sqrt Real.pi * ℓ⁻¹ * (k - ℓ⁻¹) ^ (-(3 / 4 : ℝ)) * lam ^ (1 / 2 : ℝ)) := by
  obtain ⟨hq0, hq1⟩ := largeLifetimeCondition_ratio_mem_Ioo hk hlam hcond
  rw [largeLifetimeAlpha_apply]
  exact Real.sq_sqrt (neg_nonneg.mpr (Real.log_nonpos hq0.le hq1.le))

private lemma rpow_neg_half_mul_sqrt {x : ℝ} (hx : 0 < x) :
    Real.sqrt x * x ^ (-(1 / 2 : ℝ)) = 1 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx]; norm_num

private lemma rpow_neg_half_sq {x : ℝ} (hx : 0 < x) :
    (x ^ (-(1 / 2 : ℝ))) ^ 2 = x⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num [Real.rpow_neg_one]

private lemma rpow_neg_half_rpow_three_halves {x : ℝ} (hx : 0 < x) :
    (x ^ (-(1 / 2 : ℝ))) ^ (3 / 2 : ℝ) = x ^ (-(3 / 4 : ℝ)) := by
  rw [← Real.rpow_mul hx.le]; norm_num

private lemma rpow_neg_three_quarters_sq {x : ℝ} (hx : 0 < x) :
    (x ^ (-(3 / 4 : ℝ))) ^ 2 = x ^ (-(3 / 2 : ℝ)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num

/-! ### Unique existence of the large-lifetime approximate peak time (Definition 2.6) -/

private lemma strictAntiOn_largeLifetime_lhs {κ lam : ℝ} (hκ : 0 < κ) (hlam : 0 < lam) :
    StrictAntiOn (fun t : ℝ ↦ Real.exp (-(Real.sqrt κ * t - lam) ^ 2 / t))
      (Set.Ici (lam * κ ^ (-(1 / 2 : ℝ)))) := by
  intro t₁ ht₁ t₂ ht₂ h₁₂
  set t₀ := lam * κ ^ (-(1 / 2 : ℝ))
  have ht₀_pos : 0 < t₀ := by positivity
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le ht₀_pos ht₁
  have ht₂_pos : 0 < t₂ := lt_trans ht₁_pos h₁₂
  rw [Real.exp_lt_exp]
  have hsq : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt hκ.le
  have ht₀_sq : t₀ ^ 2 = lam ^ 2 * κ⁻¹ := by
    dsimp [t₀]; rw [mul_pow, rpow_neg_half_sq hκ]
  have hlt : t₀ ^ 2 < t₁ * t₂ := by
    calc t₀ ^ 2 = t₀ * t₀ := sq t₀
      _ ≤ t₁ * t₀ := mul_le_mul_of_nonneg_right ht₁ ht₀_pos.le
      _ < t₁ * t₂ := mul_lt_mul_of_pos_left (lt_of_le_of_lt ht₁ h₁₂) ht₁_pos
  rw [ht₀_sq] at hlt
  have hprod : lam ^ 2 < κ * (t₁ * t₂) := by
    have hmul := mul_lt_mul_of_pos_left hlt hκ
    calc lam ^ 2 = κ * (lam ^ 2 * κ⁻¹) := by field_simp [hκ.ne']
      _ < κ * (t₁ * t₂) := hmul
  have hdiff : -(Real.sqrt κ * t₁ - lam) ^ 2 / t₁ - -(Real.sqrt κ * t₂ - lam) ^ 2 / t₂ =
      (t₂ - t₁) * (κ * (t₁ * t₂) - lam ^ 2) / (t₁ * t₂) := by
    field_simp [ht₁_pos.ne', ht₂_pos.ne']
    generalize Real.sqrt κ = s at hsq ⊢
    linear_combination (t₁ * t₂ * (t₂ - t₁)) * hsq
  have hpos : 0 < (t₂ - t₁) * (κ * (t₁ * t₂) - lam ^ 2) / (t₁ * t₂) := by
    have : 0 < t₂ - t₁ := sub_pos.mpr h₁₂
    have : 0 < κ * (t₁ * t₂) - lam ^ 2 := sub_pos.mpr hprod
    positivity
  linarith

private lemma strictMonoOn_largeLifetime_rhs {v D β lam xc3 ℓ κ : ℝ}
    (hv : 0 < v) (hD : 0 < D) (hβ : 0 ≤ β) (hlam : 0 < lam) (hxc3 : 0 < xc3)
    (hℓ : 0 < ℓ) (hκ : 0 < κ) :
    StrictMonoOn
      (fun t : ℝ ↦ Real.sqrt Real.pi * ℓ⁻¹ * lam⁻¹ * t ^ (3 / 2 : ℝ) *
        ((xc3 + β * v * D * t) / (xc3 + β * v * D * lam * κ ^ (-(1 / 2 : ℝ)))) ^ 2)
      (Set.Ici (lam * κ ^ (-(1 / 2 : ℝ)))) := by
  intro t₁ ht₁ t₂ ht₂ h₁₂
  set t₀ := lam * κ ^ (-(1 / 2 : ℝ))
  have ht₀_pos : 0 < t₀ := by positivity
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le ht₀_pos ht₁
  have hc : 0 < Real.sqrt Real.pi * ℓ⁻¹ * lam⁻¹ := by positivity
  have hrpow : t₁ ^ (3 / 2 : ℝ) < t₂ ^ (3 / 2 : ℝ) :=
    Real.rpow_lt_rpow ht₁_pos.le h₁₂ (by norm_num)
  have hden : 0 < xc3 + β * v * D * lam * κ ^ (-(1 / 2 : ℝ)) := by positivity
  have hnum₁ : 0 < xc3 + β * v * D * t₁ := by positivity
  have hnum_le : xc3 + β * v * D * t₁ ≤ xc3 + β * v * D * t₂ := by gcongr
  have hquot_le : (xc3 + β * v * D * t₁) / (xc3 + β * v * D * lam * κ ^ (-(1 / 2 : ℝ))) ≤
      (xc3 + β * v * D * t₂) / (xc3 + β * v * D * lam * κ ^ (-(1 / 2 : ℝ))) :=
    div_le_div_of_nonneg_right hnum_le hden.le
  have hsq_le : ((xc3 + β * v * D * t₁) / (xc3 + β * v * D * lam * κ ^ (-(1 / 2 : ℝ)))) ^ 2 ≤
      ((xc3 + β * v * D * t₂) / (xc3 + β * v * D * lam * κ ^ (-(1 / 2 : ℝ)))) ^ 2 := by gcongr
  have hsq_pos : 0 < ((xc3 + β * v * D * t₁) /
      (xc3 + β * v * D * lam * κ ^ (-(1 / 2 : ℝ)))) ^ 2 :=
    pow_pos (div_pos hnum₁ hden) 2
  dsimp only
  calc Real.sqrt Real.pi * ℓ⁻¹ * lam⁻¹ * t₁ ^ (3 / 2 : ℝ) *
        ((xc3 + β * v * D * t₁) / (xc3 + β * v * D * lam * κ ^ (-(1 / 2 : ℝ)))) ^ 2
      < Real.sqrt Real.pi * ℓ⁻¹ * lam⁻¹ * t₂ ^ (3 / 2 : ℝ) *
          ((xc3 + β * v * D * t₁) / (xc3 + β * v * D * lam * κ ^ (-(1 / 2 : ℝ)))) ^ 2 :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hrpow hc) hsq_pos
    _ ≤ Real.sqrt Real.pi * ℓ⁻¹ * lam⁻¹ * t₂ ^ (3 / 2 : ℝ) *
          ((xc3 + β * v * D * t₂) / (xc3 + β * v * D * lam * κ ^ (-(1 / 2 : ℝ)))) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_le
          (mul_nonneg hc.le (Real.rpow_nonneg (lt_trans ht₁_pos h₁₂).le _))

private lemma largeLifetime_lhs_at_base {κ lam : ℝ} (hκ : 0 < κ) :
    Real.exp (-(Real.sqrt κ * (lam * κ ^ (-(1 / 2 : ℝ))) - lam) ^ 2 /
      (lam * κ ^ (-(1 / 2 : ℝ)))) = 1 := by
  have hmul : Real.sqrt κ * (lam * κ ^ (-(1 / 2 : ℝ))) = lam := by
    calc Real.sqrt κ * (lam * κ ^ (-(1 / 2 : ℝ)))
        = lam * (Real.sqrt κ * κ ^ (-(1 / 2 : ℝ))) := by ring
      _ = lam * 1 := by rw [rpow_neg_half_mul_sqrt hκ]
      _ = lam := mul_one lam
  rw [hmul, sub_self]; simp

private lemma largeLifetime_rhs_at_base {v D β lam xc3 ℓ κ : ℝ}
    (hv : 0 < v) (hD : 0 < D) (hβ : 0 ≤ β) (hlam : 0 < lam) (hxc3 : 0 < xc3) (hκ : 0 < κ) :
    Real.sqrt Real.pi * ℓ⁻¹ * lam⁻¹ * (lam * κ ^ (-(1 / 2 : ℝ))) ^ (3 / 2 : ℝ) *
      ((xc3 + β * v * D * (lam * κ ^ (-(1 / 2 : ℝ)))) /
        (xc3 + β * v * D * lam * κ ^ (-(1 / 2 : ℝ)))) ^ 2 =
      Real.sqrt Real.pi * ℓ⁻¹ * κ ^ (-(3 / 4 : ℝ)) * lam ^ (1 / 2 : ℝ) := by
  have hden : xc3 + β * v * D * lam * κ ^ (-(1 / 2 : ℝ)) ≠ 0 := by positivity
  have hq1 : (xc3 + β * v * D * (lam * κ ^ (-(1 / 2 : ℝ)))) /
      (xc3 + β * v * D * lam * κ ^ (-(1 / 2 : ℝ))) = 1 := by
    rw [div_eq_one_iff_eq hden]; ring
  rw [hq1, one_pow, mul_one, Real.mul_rpow hlam.le (Real.rpow_nonneg hκ.le _),
    rpow_neg_half_rpow_three_halves hκ]
  have hlam_pow : lam⁻¹ * lam ^ (3 / 2 : ℝ) = lam ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hlam]; norm_num
  calc Real.sqrt Real.pi * ℓ⁻¹ * lam⁻¹ * (lam ^ (3 / 2 : ℝ) * κ ^ (-(3 / 4 : ℝ)))
      = Real.sqrt Real.pi * ℓ⁻¹ * κ ^ (-(3 / 4 : ℝ)) * (lam⁻¹ * lam ^ (3 / 2 : ℝ)) := by ring
    _ = Real.sqrt Real.pi * ℓ⁻¹ * κ ^ (-(3 / 4 : ℝ)) * lam ^ (1 / 2 : ℝ) := by rw [hlam_pow]

/-- Unconditional unique existence of the positive solution `t > \lambda (k - \ell^{-1})^{-1/2}`
to `\eqref{NonlinearScheme}` / `\eqref{ourScheme}` under `\eqref{ellcondition1}` and
`\eqref{ellcondition2}` (Definition 2.6, `\label{def_linfty}`). -/
theorem existsUnique_isLargeLifetimePeakRoot {v D k β lam xc3 ℓ : ℝ}
    (hv : 0 < v) (hD : 0 < D) (hk : 0 < k) (hβ : 0 ≤ β) (hlam : 0 < lam) (hxc3 : 0 < xc3)
    (hcond : LargeLifetimeCondition k lam ℓ) :
    ∃! t : ℝ, IsLargeLifetimePeakRoot v D k β lam xc3 ℓ t := by
  have hℓ : 0 < ℓ := largeLifetimeCondition_pos_ell hk hcond
  have hκ : 0 < k - ℓ⁻¹ := largeLifetimeCondition_sub_inv_pos hk hcond
  set κ := k - ℓ⁻¹
  set t₀ := lam * κ ^ (-(1 / 2 : ℝ))
  have ht₀_pos : 0 < t₀ := by positivity
  let lhs : ℝ → ℝ := fun t ↦ Real.exp (-(Real.sqrt κ * t - lam) ^ 2 / t)
  let rhs : ℝ → ℝ := fun t ↦ Real.sqrt Real.pi * ℓ⁻¹ * lam⁻¹ * t ^ (3 / 2 : ℝ) *
    ((xc3 + β * v * D * t) / (xc3 + β * v * D * lam * κ ^ (-(1 / 2 : ℝ)))) ^ 2
  let diff : ℝ → ℝ := fun t ↦ rhs t - lhs t
  have hdiff_mono : StrictMonoOn diff (Set.Ici t₀) := fun a ha b hb hab ↦
    sub_lt_sub (strictMonoOn_largeLifetime_rhs hv hD hβ hlam hxc3 hℓ hκ ha hb hab)
      (strictAntiOn_largeLifetime_lhs hκ hlam ha hb hab)
  have hlhs0 : lhs t₀ = 1 := largeLifetime_lhs_at_base hκ
  have hrhs0 : rhs t₀ < 1 := by
    dsimp [rhs, t₀]; rw [largeLifetime_rhs_at_base hv hD hβ hlam hxc3 hκ]
    exact (largeLifetimeCondition_ratio_mem_Ioo hk hlam hcond).2
  have hdiff0 : diff t₀ < 0 := sub_neg.mpr (lt_of_lt_of_eq hrhs0 hlhs0.symm)
  have hdiff_cont : ContinuousOn diff (Set.Ici t₀) := by
    refine ContinuousOn.sub ?_ ?_
    · refine ((continuousOn_const.mul (continuousOn_id.rpow_const
        (fun x hx ↦ Or.inl (lt_of_lt_of_le ht₀_pos hx).ne'))).mul ?_)
      exact ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).div_const _).pow 2
    · refine Real.continuous_exp.comp_continuousOn ?_
      refine ContinuousOn.div ?_ continuousOn_id (fun x hx ↦ (lt_of_lt_of_le ht₀_pos hx).ne')
      exact (((continuousOn_const.mul continuousOn_id).sub continuousOn_const).pow 2).neg
  have hlhs_tendsto : Tendsto lhs atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have hlin : Tendsto (fun t : ℝ ↦ -(κ * t - 2 * Real.sqrt κ * lam)) atTop atBot :=
      Filter.tendsto_neg_atTop_atBot.comp
        ((tendsto_id.const_mul_atTop hκ).atTop_add tendsto_const_nhds)
    refine tendsto_atBot_mono' atTop ?_ hlin
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hsq : Real.sqrt κ ^ 2 = k - ℓ⁻¹ := Real.sq_sqrt hκ.le
    have hid : -(Real.sqrt κ * t - lam) ^ 2 / t =
        -(κ * t - 2 * Real.sqrt κ * lam) - lam ^ 2 / t := by
      field_simp [ht.ne']
      generalize Real.sqrt κ = s at hsq ⊢
      ring_nf; rw [hsq]; dsimp [κ]; ring
    have hnn : 0 ≤ lam ^ 2 / t := by positivity
    linarith
  have hrhs_tendsto : Tendsto rhs atTop atTop := by
    have hc : 0 < Real.sqrt Real.pi * ℓ⁻¹ * lam⁻¹ := by positivity
    refine tendsto_atTop_mono' atTop ?_
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 2)).const_mul_atTop hc)
    filter_upwards [eventually_ge_atTop t₀] with t ht
    have hden : 0 < xc3 + β * v * D * lam * κ ^ (-(1 / 2 : ℝ)) := by positivity
    have hge1 : 1 ≤ ((xc3 + β * v * D * t) /
        (xc3 + β * v * D * lam * κ ^ (-(1 / 2 : ℝ)))) ^ 2 := by
      refine one_le_pow₀ ((one_le_div hden).mpr ?_)
      have hmul_le : β * v * D * lam * κ ^ (-(1 / 2 : ℝ)) ≤ β * v * D * t := by
        calc β * v * D * lam * κ ^ (-(1 / 2 : ℝ)) = (β * v * D) * t₀ := by dsimp [t₀]; ring
          _ ≤ (β * v * D) * t := mul_le_mul_of_nonneg_left ht (by positivity)
      linarith
    exact le_mul_of_one_le_right
      (mul_nonneg hc.le (Real.rpow_nonneg (lt_of_lt_of_le ht₀_pos ht).le _)) hge1
  have hdiff_tendsto : Tendsto diff atTop atTop := hrhs_tendsto.atTop_add hlhs_tendsto.neg
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
    ((hdiff_tendsto.eventually (eventually_gt_atTop (0 : ℝ))).and (eventually_gt_atTop t₀))
  obtain ⟨hT_pos, hT_gt⟩ := hT₀ (max T₀ (t₀ + 1)) (le_max_left _ _)
  obtain ⟨t, ht_mem, ht_zero⟩ := intermediate_value_Icc hT_gt.le
    (hdiff_cont.mono Set.Icc_subset_Ici_self) ⟨hdiff0.le, hT_pos.le⟩
  have ht_gt : t₀ < t := by
    refine lt_of_le_of_ne ht_mem.1 ?_; rintro rfl; linarith
  refine ⟨t, ⟨hcond.1, ht_gt, (sub_eq_zero.mp ht_zero).symm⟩, ?_⟩
  rintro t' ⟨_, ht'_gt, ht'_eq⟩
  have hsub' : diff t' = 0 := by dsimp [diff, lhs, rhs]; linarith
  exact hdiff_mono.injOn ht'_gt.le ht_mem.1 (hsub'.trans ht_zero.symm)

/-- Approximate peak time `t^p_\infty` for large fluorescence lifetime (Definition 2.6,
`\label{def_linfty}`). -/
noncomputable def largeLifetimeApproxPeakTime (v D k β lam xc3 ℓ : ℝ) : ℝ := by
  classical
  exact if h : 0 < v ∧ 0 < D ∧ 0 < k ∧ 0 ≤ β ∧ 0 < lam ∧ 0 < xc3 ∧
      LargeLifetimeCondition k lam ℓ then
    (existsUnique_isLargeLifetimePeakRoot h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
      h.2.2.2.2.2.1 h.2.2.2.2.2.2).choose
  else 0

/-- `largeLifetimeApproxPeakTime` satisfies `IsLargeLifetimePeakRoot` whenever all physical
parameters are positive (`β ≥ 0`) and `LargeLifetimeCondition` holds. -/
theorem largeLifetimeApproxPeakTime_spec {v D k β lam xc3 ℓ : ℝ}
    (hv : 0 < v) (hD : 0 < D) (hk : 0 < k) (hβ : 0 ≤ β) (hlam : 0 < lam) (hxc3 : 0 < xc3)
    (hcond : LargeLifetimeCondition k lam ℓ) :
    IsLargeLifetimePeakRoot v D k β lam xc3 ℓ (largeLifetimeApproxPeakTime v D k β lam xc3 ℓ) := by
  have h : 0 < v ∧ 0 < D ∧ 0 < k ∧ 0 ≤ β ∧ 0 < lam ∧ 0 < xc3 ∧ LargeLifetimeCondition k lam ℓ :=
    ⟨hv, hD, hk, hβ, hlam, hxc3, hcond⟩
  unfold largeLifetimeApproxPeakTime
  simp only [h]
  exact (existsUnique_isLargeLifetimePeakRoot hv hD hk hβ hlam hxc3 hcond).choose_spec.1

/-- Lower bound `lam * (k - ℓ⁻¹)^(-1/2) < largeLifetimeApproxPeakTime`. -/
theorem largeLifetimeApproxPeakTime_gt {v D k β lam xc3 ℓ : ℝ}
    (hv : 0 < v) (hD : 0 < D) (hk : 0 < k) (hβ : 0 ≤ β) (hlam : 0 < lam) (hxc3 : 0 < xc3)
    (hcond : LargeLifetimeCondition k lam ℓ) :
    lam * (k - ℓ⁻¹) ^ (-(1 / 2 : ℝ)) < largeLifetimeApproxPeakTime v D k β lam xc3 ℓ :=
  (largeLifetimeApproxPeakTime_spec hv hD hk hβ hlam hxc3 hcond).2.1

/-- Strict positivity of `largeLifetimeApproxPeakTime`. -/
theorem largeLifetimeApproxPeakTime_pos {v D k β lam xc3 ℓ : ℝ}
    (hv : 0 < v) (hD : 0 < D) (hk : 0 < k) (hβ : 0 ≤ β) (hlam : 0 < lam) (hxc3 : 0 < xc3)
    (hcond : LargeLifetimeCondition k lam ℓ) :
    0 < largeLifetimeApproxPeakTime v D k β lam xc3 ℓ := by
  have hκ : 0 < k - ℓ⁻¹ := largeLifetimeCondition_sub_inv_pos hk hcond
  exact lt_trans (by positivity) (largeLifetimeApproxPeakTime_gt hv hD hk hβ hlam hxc3 hcond)

/-- Uniqueness characterization: any root of `IsLargeLifetimePeakRoot` equals
`largeLifetimeApproxPeakTime`. -/
theorem largeLifetimeApproxPeakTime_eq {v D k β lam xc3 ℓ t : ℝ}
    (hv : 0 < v) (hD : 0 < D) (hk : 0 < k) (hβ : 0 ≤ β) (hlam : 0 < lam) (hxc3 : 0 < xc3)
    (hcond : LargeLifetimeCondition k lam ℓ)
    (ht : IsLargeLifetimePeakRoot v D k β lam xc3 ℓ t) :
    t = largeLifetimeApproxPeakTime v D k β lam xc3 ℓ := by
  have h : 0 < v ∧ 0 < D ∧ 0 < k ∧ 0 ≤ β ∧ 0 < lam ∧ 0 < xc3 ∧ LargeLifetimeCondition k lam ℓ :=
    ⟨hv, hD, hk, hβ, hlam, hxc3, hcond⟩
  unfold largeLifetimeApproxPeakTime
  simp only [h]
  exact (existsUnique_isLargeLifetimePeakRoot hv hD hk hβ hlam hxc3 hcond).choose_spec.2 t ht

/-! ### Exact logarithmic identity and excess-time bounds -/

private lemma log_one_add_le_self {x : ℝ} (hx : 0 ≤ x) : Real.log (1 + x) ≤ x :=
  (Real.log_le_sub_one_of_pos (by linarith)).trans_eq (by ring)

private lemma largeLifetimeApproxPeakTime_log_eq {v D k β lam xc3 ℓ : ℝ}
    (hv : 0 < v) (hD : 0 < D) (hk : 0 < k) (hβ : 0 ≤ β) (hlam : 0 < lam) (hxc3 : 0 < xc3)
    (hcond : LargeLifetimeCondition k lam ℓ) :
    let κ := k - ℓ⁻¹
    let t₀ := lam * κ ^ (-(1 / 2 : ℝ))
    let ε := largeLifetimeApproxPeakTime v D k β lam xc3 ℓ - t₀
    κ * ε ^ 2 / (t₀ + ε) =
      (largeLifetimeAlpha k lam ℓ) ^ 2 -
        ((3 / 2 : ℝ) * Real.log (1 + ε / t₀) +
          2 * Real.log (1 + β * v * D * ε / (xc3 + β * v * D * t₀))) := by
  intro κ t₀ ε
  have hℓ : 0 < ℓ := largeLifetimeCondition_pos_ell hk hcond
  have hκ : 0 < κ := largeLifetimeCondition_sub_inv_pos hk hcond
  have ht₀ : 0 < t₀ := by dsimp [t₀]; positivity
  set t := largeLifetimeApproxPeakTime v D k β lam xc3 ℓ
  have ht_gt : t₀ < t := largeLifetimeApproxPeakTime_gt hv hD hk hβ hlam hxc3 hcond
  have ht_eq : t = t₀ + ε := by dsimp [ε]; ring
  have hlog := congrArg Real.log
    (largeLifetimeApproxPeakTime_spec hv hD hk hβ hlam hxc3 hcond).2.2
  rw [Real.log_exp] at hlog
  have hsq_κ : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt hκ.le
  have hrt₀ : Real.sqrt κ * t₀ = lam := by
    calc Real.sqrt κ * t₀ = lam * (Real.sqrt κ * κ ^ (-(1 / 2 : ℝ))) := by dsimp [t₀]; ring
      _ = lam := by rw [rpow_neg_half_mul_sqrt hκ, mul_one]
  have hlhs_eq : -(Real.sqrt κ * t - lam) ^ 2 / t = -(κ * ε ^ 2 / (t₀ + ε)) := by
    have hdiff : Real.sqrt κ * t - lam = Real.sqrt κ * ε := by rw [ht_eq, mul_add, hrt₀]; ring
    rw [hdiff, ht_eq]
    field_simp [(by positivity : t₀ + ε ≠ 0)]
    generalize Real.sqrt κ = s at hsq_κ ⊢
    linear_combination (-ε ^ 2) * hsq_κ
  set q := Real.sqrt Real.pi * ℓ⁻¹ * κ ^ (-(3 / 4 : ℝ)) * lam ^ (1 / 2 : ℝ)
  have hq_pos : 0 < q := (largeLifetimeCondition_ratio_mem_Ioo hk hlam hcond).1
  have hrhs_fact : Real.sqrt Real.pi * ℓ⁻¹ * lam⁻¹ * t ^ (3 / 2 : ℝ) *
      ((xc3 + β * v * D * t) / (xc3 + β * v * D * lam * κ ^ (-(1 / 2 : ℝ)))) ^ 2 =
      q * ((1 + ε / t₀) ^ (3 / 2 : ℝ) *
        (1 + β * v * D * ε / (xc3 + β * v * D * t₀)) ^ 2) := by
    have ht_div : t = t₀ * (1 + ε / t₀) := by rw [ht_eq]; field_simp [ht₀.ne']
    have hden_eq : xc3 + β * v * D * lam * κ ^ (-(1 / 2 : ℝ)) = xc3 + β * v * D * t₀ := by
      dsimp [t₀]; ring
    have hrob_div : (xc3 + β * v * D * (t₀ * (1 + ε / t₀))) /
        (xc3 + β * v * D * lam * κ ^ (-(1 / 2 : ℝ))) =
        1 + β * v * D * ε / (xc3 + β * v * D * t₀) := by
      rw [hden_eq, ← ht_div, ht_eq]; field_simp [(by positivity : xc3 + β * v * D * t₀ ≠ 0)]; ring
    rw [ht_div, Real.mul_rpow ht₀.le (by positivity), hrob_div]
    have hbase := largeLifetime_rhs_at_base (ℓ := ℓ) hv hD hβ hlam hxc3 hκ
    have hq1 : (xc3 + β * v * D * (lam * κ ^ (-(1 / 2 : ℝ)))) /
        (xc3 + β * v * D * lam * κ ^ (-(1 / 2 : ℝ))) = 1 := by
      rw [div_eq_one_iff_eq (by positivity)]; ring
    rw [hq1, one_pow, mul_one] at hbase
    calc Real.sqrt Real.pi * ℓ⁻¹ * lam⁻¹ * (t₀ ^ (3 / 2 : ℝ) * (1 + ε / t₀) ^ (3 / 2 : ℝ)) *
          (1 + β * v * D * ε / (xc3 + β * v * D * t₀)) ^ 2
        = (Real.sqrt Real.pi * ℓ⁻¹ * lam⁻¹ * t₀ ^ (3 / 2 : ℝ)) *
            ((1 + ε / t₀) ^ (3 / 2 : ℝ) * (1 + β * v * D * ε / (xc3 + β * v * D * t₀)) ^ 2) := by
          ring
      _ = q * ((1 + ε / t₀) ^ (3 / 2 : ℝ) *
            (1 + β * v * D * ε / (xc3 + β * v * D * t₀)) ^ 2) := by rw [hbase]
  rw [hlhs_eq, hrhs_fact] at hlog
  have h1_pos : 0 < 1 + ε / t₀ := by dsimp [ε]; positivity
  have h2_pos : 0 < 1 + β * v * D * ε / (xc3 + β * v * D * t₀) := by dsimp [ε]; positivity
  rw [Real.log_mul hq_pos.ne' (by positivity),
    Real.log_mul (Real.rpow_pos_of_pos h1_pos _).ne' (pow_ne_zero 2 h2_pos.ne'),
    Real.log_rpow h1_pos, Real.log_pow] at hlog
  have hα_sq := sq_largeLifetimeAlpha hk hlam hcond
  push_cast at hlog
  linarith

/-- Exact quadratic-logarithmic identity and remainder bounds for the excess large-lifetime
approximate peak time `\varepsilon = t^p_\infty - \lambda (k - \ell^{-1})^{-1/2}`. -/
theorem largeLifetime_eps_bounds {v D k β lam xc3 ℓ : ℝ}
    (hv : 0 < v) (hD : 0 < D) (hk : 0 < k) (hβ : 0 ≤ β) (hlam : 0 < lam) (hxc3 : 0 < xc3)
    (hcond : LargeLifetimeCondition k lam ℓ) :
    let κ := k - ℓ⁻¹
    let t₀ := lam * κ ^ (-(1 / 2 : ℝ))
    let ε := largeLifetimeApproxPeakTime v D k β lam xc3 ℓ - t₀
    let α := largeLifetimeAlpha k lam ℓ
    let ε₀ := κ ^ (-(3 / 4 : ℝ)) * α * lam ^ (1 / 2 : ℝ)
    let R := (3 / 2 : ℝ) * Real.log (1 + ε / t₀) +
      2 * Real.log (1 + β * v * D * ε / (xc3 + β * v * D * t₀))
    0 < ε ∧ 0 ≤ R ∧ R ≤ (7 / 2 : ℝ) * (ε / t₀) ∧
      κ * ε ^ 2 / (t₀ + ε) = α ^ 2 - R ∧
      ε ^ 2 - ε₀ ^ 2 = ε * κ⁻¹ * α ^ 2 - (t₀ + ε) * κ⁻¹ * R := by
  intro κ t₀ ε α ε₀ R
  have hκ : 0 < κ := largeLifetimeCondition_sub_inv_pos hk hcond
  have ht₀ : 0 < t₀ := by dsimp [t₀]; positivity
  have hε : 0 < ε := sub_pos.mpr (largeLifetimeApproxPeakTime_gt hv hD hk hβ hlam hxc3 hcond)
  have hlog := largeLifetimeApproxPeakTime_log_eq hv hD hk hβ hlam hxc3 hcond
  dsimp only at hlog
  have h1_nn : 0 ≤ ε / t₀ := by positivity
  have h2_nn : 0 ≤ β * v * D * ε / (xc3 + β * v * D * t₀) := by positivity
  have h2_le : β * v * D * ε / (xc3 + β * v * D * t₀) ≤ ε / t₀ := by
    rw [div_le_div_iff₀ (by positivity) ht₀]; nlinarith [show 0 ≤ β * v * D by positivity]
  have hR_nn : 0 ≤ R := by
    dsimp [R]
    have hlog1 := Real.log_nonneg (by linarith : 1 ≤ 1 + ε / t₀)
    have hlog2 := Real.log_nonneg (by linarith : 1 ≤ 1 + β * v * D * ε / (xc3 + β * v * D * t₀))
    positivity
  have hR_le : R ≤ (7 / 2 : ℝ) * (ε / t₀) := by
    dsimp [R]
    linarith [log_one_add_le_self h1_nn, log_one_add_le_self h2_nn]
  have hε₀_sq : ε₀ ^ 2 = t₀ * κ⁻¹ * α ^ 2 := by
    dsimp [ε₀, t₀]
    rw [mul_pow, mul_pow, rpow_neg_three_quarters_sq hκ]
    have hlam_sq : (lam ^ (1 / 2 : ℝ)) ^ 2 = lam := by
      rw [← Real.rpow_natCast (lam ^ _), ← Real.rpow_mul hlam.le]; norm_num
    have hκ_pow : κ ^ (-(3 / 2 : ℝ)) = κ ^ (-(1 / 2 : ℝ)) * κ⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hκ]; norm_num
    rw [hlam_sq, hκ_pow]; ring
  have hquad : ε ^ 2 - ε₀ ^ 2 = ε * κ⁻¹ * α ^ 2 - (t₀ + ε) * κ⁻¹ * R := by
    have h1 := congrArg (fun z ↦ z * (t₀ + ε) * κ⁻¹) hlog
    change κ * ε ^ 2 / (t₀ + ε) * (t₀ + ε) * κ⁻¹ = (α ^ 2 - R) * (t₀ + ε) * κ⁻¹ at h1
    have hleft : κ * ε ^ 2 / (t₀ + ε) * (t₀ + ε) * κ⁻¹ = ε ^ 2 := by
      field_simp [(by positivity : t₀ + ε ≠ 0), hκ.ne']
    rw [hleft] at h1
    linarith only [h1, hε₀_sq,
      show (α ^ 2 - R) * (t₀ + ε) * κ⁻¹ = (t₀ + ε) * κ⁻¹ * α ^ 2 - (t₀ + ε) * κ⁻¹ * R by ring,
      show (t₀ + ε) * κ⁻¹ * α ^ 2 - t₀ * κ⁻¹ * α ^ 2 = ε * κ⁻¹ * α ^ 2 by ring]
  exact ⟨hε, hR_nn, hR_le, hlog, hquad⟩

end Papers.arxiv_2502_01037
