module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Bercu, Stefano Favaro, "A new look
   on large deviations and concentration inequalities for the Ewens-Pitman model",
   arXiv:2503.06783, https://arxiv.org/abs/2503.06783. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.LargeDeviations.SequentialSpeed
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Moments.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.Moments.Tilted
import TauCeti.Data.EReal.Operations

/-!
# Ewens–Pitman Rate Function and One-Dimensional Gärtner–Ellis Theorem

This module formalizes the limiting scaled cumulant-generating function $L_\alpha$, the contraction
factor $d(t) = 1 - ((e^t - 1)/e^t)^{1/\alpha}$, the Legendre–Fenchel rate function $I_\alpha$
(both real-valued and `ℝ≥0∞`-valued), and the one-dimensional Gärtner–Ellis large deviation
principle on $[0, 1]$ for `arXiv:2503.06783`.

## Main declarations

- `contractionFactor`, `contractionFactor_def`, `cumulantLimit`, `cumulantLimit_def`, `rateFn`,
  `rateFn_def`, `ennrealRateFn`, `ennrealRateFn_def`.
- `contractionFactor_pos`, `contractionFactor_lt_one`,
  `cumulantLimit_eq_neg_log_contractionFactor`, `cumulantLimit_nonneg`, `cumulantLimit_of_nonpos`.
- `differentiable_cumulantLimit`, `hasDerivAt_cumulantLimit_of_pos`,
  `strictMonoOn_deriv_cumulantLimit`, `tendsto_deriv_cumulantLimit_nhdsGT_zero`,
  `tendsto_deriv_cumulantLimit_atTop`, `existsUnique_deriv_cumulantLimit_eq`.
- `rateFn_eq_sub_cumulantLimit`, `sub_cumulantLimit_le_rateFn`, `rateFn_pos`, `rateFn_zero`,
  `rateFn_one`, `ennrealRateFn_eq_ofReal_rateFn`, `ennrealRateFn_eq_top_of_notMem_Icc`,
  `continuousOn_rateFn_Icc`, `isGoodRateFunction_ennrealRateFn`.
- `hasLDP_of_cgf_tendsto_cumulantLimit`.

## Source correspondence

- `main.tex`:
  - Equation `\eqref{DEFL}` and Section 2 ($d(t)$): `contractionFactor`, `cumulantLimit`,
    `contractionFactor_pos`, `contractionFactor_lt_one`,
    `cumulantLimit_eq_neg_log_contractionFactor`, `differentiable_cumulantLimit`.
  - Equation `\eqref{RATEF}` and Section 3 ($t_x$, $I_\alpha(x)$): `rateFn`, `ennrealRateFn`,
    `existsUnique_deriv_cumulantLimit_eq`, `rateFn_eq_sub_cumulantLimit`, `rateFn_pos`,
    `rateFn_zero`, `rateFn_one`, `isGoodRateFunction_ennrealRateFn`.
  - Theorem `\label{T-LDP}` and Equation `\eqref{loglap}` (Gärtner–Ellis step):
    `hasLDP_of_cgf_tendsto_cumulantLimit`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set Topology TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2503_06783

/-! ### Contraction Factor and Limiting Cumulant-Generating Function -/

/-- The contraction factor $d(t) = 1 - ((e^t - 1) / e^t)^{1/\alpha}$ appearing in the
Mittag-Leffler expansion of the Ewens–Pitman moment-generating function. -/
noncomputable def contractionFactor (α t : ℝ) : ℝ :=
  1 - ((Real.exp t - 1) / Real.exp t) ^ (1 / α)

/-- Definitional expansion of `contractionFactor`. -/
theorem contractionFactor_def (α t : ℝ) :
    contractionFactor α t = 1 - ((Real.exp t - 1) / Real.exp t) ^ (1 / α) := rfl

/-- The limiting scaled cumulant-generating function
$L_\alpha(t) = -\log(1 - (1 - e^{-t})^{1/\alpha})$ for $t > 0$ and $0$ for $t \le 0$. -/
noncomputable def cumulantLimit (α t : ℝ) : ℝ :=
  if 0 < t then -Real.log (1 - (1 - Real.exp (-t)) ^ (1 / α)) else 0

/-- Definitional expansion of `cumulantLimit`. -/
theorem cumulantLimit_def (α t : ℝ) :
    cumulantLimit α t = if 0 < t then -Real.log (1 - (1 - Real.exp (-t)) ^ (1 / α)) else 0 := rfl

/-- The real-valued Legendre–Fenchel rate function $I_\alpha(x) = \sup_{t \in \mathbb{R}}
(x t - L_\alpha(t))$. -/
noncomputable def rateFn (α x : ℝ) : ℝ :=
  sSup ((fun t : ℝ ↦ x * t - cumulantLimit α t) '' Set.univ)

/-- Definitional expansion of `rateFn`. -/
theorem rateFn_def (α x : ℝ) :
    rateFn α x = sSup ((fun t : ℝ ↦ x * t - cumulantLimit α t) '' Set.univ) := rfl

/-- The extended-nonnegative Legendre–Fenchel rate function $I_\alpha : \mathbb{R} \to
\mathbb{R}_{\ge 0}^\infty$. -/
noncomputable def ennrealRateFn (α x : ℝ) : ℝ≥0∞ :=
  sSup ((fun t : ℝ ↦ ENNReal.ofReal (x * t - cumulantLimit α t)) '' Set.univ)

/-- Definitional expansion of `ennrealRateFn`. -/
theorem ennrealRateFn_def (α x : ℝ) :
    ennrealRateFn α x =
      sSup ((fun t : ℝ ↦ ENNReal.ofReal (x * t - cumulantLimit α t)) '' Set.univ) := rfl

private lemma contractionFactor_eq_one_sub (α t : ℝ) :
    contractionFactor α t = 1 - (1 - Real.exp (-t)) ^ (1 / α) := by
  rw [contractionFactor_def, sub_div, div_self (Real.exp_pos t).ne', one_div, Real.exp_neg]

private lemma one_sub_exp_neg_pos {t : ℝ} (ht : 0 < t) : 0 < 1 - Real.exp (-t) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))

private lemma one_sub_exp_neg_lt_one (t : ℝ) : 1 - Real.exp (-t) < 1 :=
  sub_lt_self 1 (Real.exp_pos (-t))

/-- For `0 < α` and `0 < t`, the contraction factor satisfies `0 < contractionFactor α t`. -/
theorem contractionFactor_pos {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    0 < contractionFactor α t := by
  rw [contractionFactor_eq_one_sub]
  exact sub_pos.mpr (Real.rpow_lt_one (one_sub_exp_neg_pos ht).le
    (one_sub_exp_neg_lt_one t) (one_div_pos.mpr hα))

/-- For `0 < α` and `0 < t`, the contraction factor satisfies `contractionFactor α t < 1`. -/
theorem contractionFactor_lt_one {α t : ℝ} (_hα : 0 < α) (ht : 0 < t) :
    contractionFactor α t < 1 := by
  rw [contractionFactor_eq_one_sub]
  exact sub_lt_self 1 (Real.rpow_pos_of_pos (one_sub_exp_neg_pos ht) (1 / α))

private lemma one_sub_rpow_pos {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    0 < 1 - (1 - Real.exp (-t)) ^ (1 / α) :=
  contractionFactor_eq_one_sub α t ▸ contractionFactor_pos hα ht

private lemma cumulantLimit_of_pos (α : ℝ) {t : ℝ} (ht : 0 < t) :
    cumulantLimit α t = -Real.log (1 - (1 - Real.exp (-t)) ^ (1 / α)) := by
  rw [cumulantLimit_def]; simp [ht]

/-- For `0 < t`, `cumulantLimit α t` equals `-Real.log (contractionFactor α t)`. -/
theorem cumulantLimit_eq_neg_log_contractionFactor (α : ℝ) {t : ℝ} (ht : 0 < t) :
    cumulantLimit α t = -Real.log (contractionFactor α t) := by
  rw [cumulantLimit_of_pos α ht, contractionFactor_eq_one_sub]

/-- For `t ≤ 0`, `cumulantLimit α t` vanishes identically. -/
@[simp]
theorem cumulantLimit_of_nonpos (α : ℝ) {t : ℝ} (ht : t ≤ 0) :
    cumulantLimit α t = 0 := by
  rw [cumulantLimit_def]; simp [not_lt.mpr ht]

/-- For `0 < α`, `cumulantLimit α` is everywhere nonnegative on `ℝ`. -/
theorem cumulantLimit_nonneg {α : ℝ} (hα : 0 < α) (t : ℝ) :
    0 ≤ cumulantLimit α t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [cumulantLimit_of_nonpos α ht]
  · rw [cumulantLimit_eq_neg_log_contractionFactor α ht, Left.nonneg_neg_iff]
    exact Real.log_nonpos (contractionFactor_pos hα ht).le (contractionFactor_lt_one hα ht).le

/-! ### Differentiability, Strict Convexity, and Derivative Limits of `cumulantLimit` -/

/-- For `0 < α` and `0 < t`, `cumulantLimit α` has an explicit positive derivative at `t`. -/
theorem hasDerivAt_cumulantLimit_of_pos {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    HasDerivAt (cumulantLimit α)
      ((1 - Real.exp (-t)) ^ (1 / α - 1) * Real.exp (-t) /
        (α * (1 - (1 - Real.exp (-t)) ^ (1 / α)))) t := by
  have hu : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-s)) (Real.exp (-t)) t := by
    simpa [sub_eq_add_neg, neg_neg] using
      (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).const_sub 1)
  have hp : HasDerivAt ((fun z : ℝ ↦ z ^ (1 / α)) ∘ (fun s : ℝ ↦ 1 - Real.exp (-s)))
      ((1 / α * (1 - Real.exp (-t)) ^ (1 / α - 1)) * Real.exp (-t)) t :=
    (Real.hasDerivAt_rpow_const (Or.inl (one_sub_exp_neg_pos ht).ne')).comp t hu
  have h1u_pos := one_sub_rpow_pos hα ht
  have heq : cumulantLimit α =ᶠ[𝓝 t]
      fun s : ℝ ↦ -Real.log (1 - (1 - Real.exp (-s)) ^ (1 / α)) :=
    Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ cumulantLimit_of_pos α hs
  refine (((hp.const_sub 1).log h1u_pos.ne').neg.congr_of_eventuallyEq heq).congr_deriv ?_
  dsimp only [Function.comp_apply]
  field_simp [hα.ne', h1u_pos.ne']

private lemma hasDerivAt_cumulantLimit_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    HasDerivAt (cumulantLimit α) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  refine ⟨tendsto_const_nhds.congr' ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
    simp [slope_def_field, cumulantLimit_of_nonpos α ht.le]
  · set p : ℝ := 1 / α
    have hp1 : 1 < p := one_lt_one_div hα0 hα1
    have hupper : Tendsto (fun t : ℝ ↦ 2 * t ^ (p - 1)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds continuousAt_id).rpow_const_nhds_zero
        (sub_pos.mpr hp1) |>.const_mul 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [slope_def_field, sub_zero, cumulantLimit_of_nonpos α le_rfl, sub_zero]
      exact div_nonneg (cumulantLimit_nonneg hα0 t) ht.le
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
      have hu_pos : 0 < 1 - Real.exp (-t) := one_sub_exp_neg_pos ht.1
      have hup_tp : (1 - Real.exp (-t)) ^ p ≤ t ^ p :=
        Real.rpow_le_rpow hu_pos.le (by linarith [Real.add_one_le_exp (-t)])
          (zero_lt_one.trans hp1).le
      have htp_half : t ^ p < 1 / 2 := by
        simpa using (Real.rpow_le_rpow_of_exponent_ge ht.1
          (ht.2.le.trans (by norm_num)) hp1.le).trans_lt (by simpa using ht.2)
      have h1u_half : 1 / 2 ≤ 1 - (1 - Real.exp (-t)) ^ p := by linarith
      have h1u_pos : 0 < 1 - (1 - Real.exp (-t)) ^ p := by linarith
      have hlog_le : -Real.log (1 - (1 - Real.exp (-t)) ^ p) ≤
          (1 - Real.exp (-t)) ^ p / (1 - (1 - Real.exp (-t)) ^ p) := by
        rw [← Real.log_inv]
        refine (Real.log_le_sub_one_of_pos (inv_pos.mpr h1u_pos)).trans_eq ?_
        field_simp [h1u_pos.ne']; ring
      have hdiv_le : (1 - Real.exp (-t)) ^ p / (1 - (1 - Real.exp (-t)) ^ p) ≤ 2 * t ^ p := by
        calc (1 - Real.exp (-t)) ^ p / (1 - (1 - Real.exp (-t)) ^ p)
          _ ≤ (1 - Real.exp (-t)) ^ p / (1 / 2) :=
              div_le_div_of_nonneg_left (Real.rpow_nonneg hu_pos.le p) (by norm_num) h1u_half
          _ ≤ 2 * t ^ p := by linarith
      rw [slope_def_field, sub_zero, cumulantLimit_of_nonpos α le_rfl, sub_zero,
        cumulantLimit_of_pos α ht.1, div_le_iff₀ ht.1]
      calc -Real.log (1 - (1 - Real.exp (-t)) ^ p)
        _ ≤ 2 * t ^ p := hlog_le.trans hdiv_le
        _ = 2 * (t ^ (p - 1) * t ^ (1 : ℝ)) := by rw [← Real.rpow_add ht.1, sub_add_cancel]
        _ = 2 * t ^ (p - 1) * t := by rw [Real.rpow_one]; ring

/-- For `0 < α < 1`, `cumulantLimit α` is differentiable everywhere on `ℝ`. -/
theorem differentiable_cumulantLimit {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Differentiable ℝ (cumulantLimit α) := by
  intro t
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · refine ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_).differentiableAt
    exact Filter.eventually_of_mem (Iio_mem_nhds ht) fun s hs ↦ cumulantLimit_of_nonpos α hs.le
  · exact (hasDerivAt_cumulantLimit_zero hα0 hα1).differentiableAt
  · exact (hasDerivAt_cumulantLimit_of_pos hα0 ht).differentiableAt

private noncomputable def auxRatio (p y : ℝ) : ℝ :=
  (y ^ (p - 1) - y ^ p) / (1 - y ^ p)

private lemma deriv_cumulantLimit_eq_auxRatio {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    deriv (cumulantLimit α) t = α⁻¹ * auxRatio (1 / α) (1 - Real.exp (-t)) := by
  rw [(hasDerivAt_cumulantLimit_of_pos hα ht).deriv, auxRatio]
  set y : ℝ := 1 - Real.exp (-t)
  have hy : 0 < y := one_sub_exp_neg_pos ht
  have hexp : Real.exp (-t) = 1 - y := by simp [y]
  have h1F : 1 - y ^ (1 / α) ≠ 0 := (one_sub_rpow_pos hα ht).ne'
  have hmul : y ^ (1 / α - 1) * y = y ^ (1 / α) := by
    conv_rhs => rw [← sub_add_cancel (1 / α) 1, Real.rpow_add hy, Real.rpow_one]
  set E : ℝ := y ^ (1 / α - 1)
  set F : ℝ := y ^ (1 / α)
  rw [hexp, mul_sub, mul_one, hmul]
  field_simp [hα.ne', h1F]

private lemma strictAntiOn_rpow_sub_linear {p : ℝ} (hp : 1 < p) :
    StrictAntiOn (fun y : ℝ ↦ y ^ p - p * y + (p - 1)) (Set.Icc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1)
    (((Real.continuous_rpow_const (zero_lt_one.trans hp).le).sub
      (continuous_const.mul continuous_id)).add continuous_const).continuousOn fun y hy ↦ ?_
  rw [interior_Icc] at hy
  have hd : HasDerivAt (fun z : ℝ ↦ z ^ p - p * z + (p - 1)) (p * y ^ (p - 1) - p) y := by
    simpa using ((Real.hasDerivAt_rpow_const (Or.inl hy.1.ne') (p := p)).sub
      ((hasDerivAt_id y).const_mul p)).add_const (p - 1)
  rw [hd.deriv]
  have hyp : y ^ (p - 1) < 1 := Real.rpow_lt_one hy.1.le hy.2 (sub_pos.mpr hp)
  nlinarith

private lemma strictMonoOn_auxRatio {p : ℝ} (hp : 1 < p) :
    StrictMonoOn (auxRatio p) (Set.Ioo 0 1) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hcont : ContinuousOn (auxRatio p) (Set.Ioo 0 1) :=
    ContinuousOn.div
      ((Real.continuous_rpow_const (sub_nonneg.mpr hp.le)).sub
        (Real.continuous_rpow_const hp0.le)).continuousOn
      (continuous_const.sub (Real.continuous_rpow_const hp0.le)).continuousOn
      fun y hy ↦ (sub_pos.mpr (Real.rpow_lt_one hy.1.le hy.2 hp0)).ne'
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) hcont fun y hy ↦ ?_
  rw [interior_Ioo] at hy
  have h1yp : 0 < 1 - y ^ p := sub_pos.mpr (Real.rpow_lt_one hy.1.le hy.2 hp0)
  have hd1 : HasDerivAt (fun z : ℝ ↦ z ^ (p - 1) - z ^ p)
      ((p - 1) * y ^ (p - 2) - p * y ^ (p - 1)) y := by
    have h1 := Real.hasDerivAt_rpow_const (Or.inl hy.1.ne') (p := p - 1)
    rw [show p - 1 - 1 = p - 2 by ring] at h1
    exact h1.sub (Real.hasDerivAt_rpow_const (Or.inl hy.1.ne') (p := p))
  have hd2 : HasDerivAt (fun z : ℝ ↦ 1 - z ^ p) (-(p * y ^ (p - 1))) y :=
    (Real.hasDerivAt_rpow_const (Or.inl hy.1.ne') (p := p)).const_sub 1
  rw [show deriv (auxRatio p) y = _ from (hd1.div hd2 h1yp.ne').deriv]
  have hy1 : y ^ (p - 1) = y ^ (p - 2) * y := by
    conv_lhs => rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add hy.1, Real.rpow_one]
  have hy2 : y ^ (p - 2) * y ^ 2 = y ^ p := by
    conv_rhs => rw [show p = (p - 2) + (2 : ℝ) by ring, Real.rpow_add hy.1]
    norm_cast
  have hnum : ((p - 1) * y ^ (p - 2) - p * y ^ (p - 1)) * (1 - y ^ p) -
      (y ^ (p - 1) - y ^ p) * (-(p * y ^ (p - 1))) =
      y ^ (p - 2) * (y ^ p - p * y + (p - 1)) := by
    rw [hy1, ← hy2]; ring
  rw [hnum]
  have hpoly : 0 < y ^ p - p * y + (p - 1) := by
    simpa using strictAntiOn_rpow_sub_linear hp ⟨hy.1.le, hy.2.le⟩ ⟨zero_le_one, le_rfl⟩ hy.2
  exact div_pos (mul_pos (Real.rpow_pos_of_pos hy.1 _) hpoly) (sq_pos_of_pos h1yp)

/-- For `0 < α < 1`, `deriv (cumulantLimit α)` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_deriv_cumulantLimit {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    StrictMonoOn (deriv (cumulantLimit α)) (Set.Ioi 0) := by
  intro s hs t ht hst
  rw [deriv_cumulantLimit_eq_auxRatio hα0 hs, deriv_cumulantLimit_eq_auxRatio hα0 ht]
  refine mul_lt_mul_of_pos_left (strictMonoOn_auxRatio (one_lt_one_div hα0 hα1)
    ⟨one_sub_exp_neg_pos hs, one_sub_exp_neg_lt_one s⟩
    ⟨one_sub_exp_neg_pos ht, one_sub_exp_neg_lt_one t⟩ ?_) (inv_pos.mpr hα0)
  linarith [Real.exp_lt_exp.mpr (neg_lt_neg hst)]

/-- As `t → 0⁺`, `deriv (cumulantLimit α) t` converges to `0`. -/
theorem tendsto_deriv_cumulantLimit_nhdsGT_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Filter.Tendsto (deriv (cumulantLimit α)) (𝓝[>] 0) (𝓝 0) := by
  have hcongr : (fun t : ℝ ↦ (1 - Real.exp (-t)) ^ (1 / α - 1) * Real.exp (-t) /
      (α * (1 - (1 - Real.exp (-t)) ^ (1 / α)))) =ᶠ[𝓝[>] 0] deriv (cumulantLimit α) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact (hasDerivAt_cumulantLimit_of_pos hα0 ht).deriv.symm
  refine Tendsto.congr' hcongr ?_
  have hu : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-t)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : ContinuousAt (fun t : ℝ ↦ 1 - Real.exp (-t)) 0 := by fun_prop
    simpa using tendsto_nhdsWithin_of_tendsto_nhds h0.tendsto
  have hnum1 := hu.rpow_const_nhds_zero (sub_pos.mpr (one_lt_one_div hα0 hα1))
  have hnum2 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) (𝓝[>] 0) (𝓝 1) := by
    have h0 : ContinuousAt (fun t : ℝ ↦ Real.exp (-t)) 0 := by fun_prop
    simpa using tendsto_nhdsWithin_of_tendsto_nhds h0.tendsto
  have hden : Tendsto (fun t : ℝ ↦ α * (1 - (1 - Real.exp (-t)) ^ (1 / α))) (𝓝[>] 0) (𝓝 α) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (hu.rpow_const_nhds_zero (one_div_pos.mpr hα0))).const_mul α
  have hquot : Tendsto (fun t : ℝ ↦ ((1 - Real.exp (-t)) ^ (1 / α - 1) * Real.exp (-t)) /
      (α * (1 - (1 - Real.exp (-t)) ^ (1 / α)))) (𝓝[>] 0) (𝓝 ((0 * 1) / α)) :=
    (hnum1.mul hnum2).div hden hα0.ne'
  rwa [zero_mul, zero_div] at hquot

private lemma tendsto_rpow_slope_one_sub_exp {α : ℝ} :
    Tendsto (fun t : ℝ ↦ ((1 - Real.exp (-t)) ^ (1 / α) - 1) / ((1 - Real.exp (-t)) - 1))
      atTop (𝓝 (1 / α)) := by
  have hy1 : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-t)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
  have hy_ne : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-t)) atTop (𝓝[≠] 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy1
      (Eventually.of_forall fun t ↦ (one_sub_exp_neg_lt_one t).ne)
  have hsl : Tendsto (slope (fun z : ℝ ↦ z ^ (1 / α)) 1) (𝓝[≠] 1) (𝓝 (1 / α)) := by
    simpa using (Real.hasDerivAt_rpow_const (Or.inl one_ne_zero) (p := 1 / α)).tendsto_slope
  exact (hsl.comp hy_ne).congr fun t ↦ by simp [slope_def_field]

/-- As `t → +∞`, `deriv (cumulantLimit α) t` converges to `1`. -/
theorem tendsto_deriv_cumulantLimit_atTop {α : ℝ} (hα0 : 0 < α) (_hα1 : α < 1) :
    Filter.Tendsto (deriv (cumulantLimit α)) Filter.atTop (𝓝 1) := by
  have hcongr : (fun t : ℝ ↦ (1 - Real.exp (-t)) ^ (1 / α - 1) /
      (α * (((1 - Real.exp (-t)) ^ (1 / α) - 1) / ((1 - Real.exp (-t)) - 1)))) =ᶠ[atTop]
      deriv (cumulantLimit α) := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [(hasDerivAt_cumulantLimit_of_pos hα0 ht).deriv,
      show (1 - Real.exp (-t)) - 1 = -Real.exp (-t) by ring]
    set E : ℝ := (1 - Real.exp (-t)) ^ (1 / α - 1)
    set F : ℝ := (1 - Real.exp (-t)) ^ (1 / α)
    have h1F : 1 - F ≠ 0 := (one_sub_rpow_pos hα0 ht).ne'
    have hF1 : F - 1 ≠ 0 := by intro h; exact h1F (by linarith)
    calc E / (α * ((F - 1) / (-Real.exp (-t))))
      _ = E * Real.exp (-t) / (α * (1 - F)) := by
          field_simp [hα0.ne', h1F, hF1, (Real.exp_pos (-t)).ne']
          ring
  refine Tendsto.congr' hcongr ?_
  have hy1 : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-t)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
  have hnum : Tendsto (fun t : ℝ ↦ (1 - Real.exp (-t)) ^ (1 / α - 1)) atTop (𝓝 1) := by
    simpa using hy1.rpow_const (Or.inl one_ne_zero)
  have hden : Tendsto
      (fun t : ℝ ↦ α * (((1 - Real.exp (-t)) ^ (1 / α) - 1) / ((1 - Real.exp (-t)) - 1)))
      atTop (𝓝 1) := by
    have hmul : Tendsto
        (fun t : ℝ ↦ α * (((1 - Real.exp (-t)) ^ (1 / α) - 1) / ((1 - Real.exp (-t)) - 1)))
        atTop (𝓝 (α * (1 / α))) :=
      (tendsto_rpow_slope_one_sub_exp (α := α)).const_mul α
    rwa [mul_one_div_cancel hα0.ne'] at hmul
  have hquot : Tendsto (fun t : ℝ ↦ (1 - Real.exp (-t)) ^ (1 / α - 1) /
      (α * (((1 - Real.exp (-t)) ^ (1 / α) - 1) / ((1 - Real.exp (-t)) - 1))))
      atTop (𝓝 (1 / 1)) := hnum.div hden one_ne_zero
  rwa [div_one] at hquot

/-- For `0 < α < 1` and `0 < x < 1`, there is a unique `t > 0` with
`deriv (cumulantLimit α) t = x`. -/
theorem existsUnique_deriv_cumulantLimit_eq {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hx0 : 0 < x) (hx1 : x < 1) :
    ∃! t : ℝ, 0 < t ∧ deriv (cumulantLimit α) t = x := by
  obtain ⟨t₁, ht₁_lt, ht₁_pos⟩ :=
    (((tendsto_order.mp (tendsto_deriv_cumulantLimit_nhdsGT_zero hα0 hα1)).2 x hx0).and
      self_mem_nhdsWithin).exists
  obtain ⟨t₂, ht₂_gt, ht₂_lt⟩ :=
    (((tendsto_order.mp (tendsto_deriv_cumulantLimit_atTop hα0 hα1)).1 x hx1).and
      (eventually_gt_atTop t₁)).exists
  have hcont : ContinuousOn (deriv (cumulantLimit α)) (Set.Icc t₁ t₂) := by
    have hcont_ioi : ContinuousOn (deriv (cumulantLimit α)) (Set.Ioi 0) := by
      refine ContinuousOn.congr ?_ fun s hs ↦ deriv_cumulantLimit_eq_auxRatio hα0 hs
      have hbase : Continuous fun s : ℝ ↦ 1 - Real.exp (-s) :=
        continuous_const.sub (Real.continuous_exp.comp continuous_neg)
      refine continuousOn_const.mul (ContinuousOn.div
        (((Real.continuous_rpow_const (sub_nonneg.mpr (one_lt_one_div hα0 hα1).le)).sub
          (Real.continuous_rpow_const (one_div_pos.mpr hα0).le)).comp hbase).continuousOn
        ((continuous_const.sub
          (Real.continuous_rpow_const (one_div_pos.mpr hα0).le)).comp hbase).continuousOn
        fun s hs ↦ (one_sub_rpow_pos hα0 hs).ne')
    exact hcont_ioi.mono fun s hs ↦ ht₁_pos.trans_le hs.1
  obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc ht₂_lt.le hcont ⟨ht₁_lt.le, ht₂_gt.le⟩
  exact ⟨t, ⟨ht₁_pos.trans_le ht_mem.1, ht_eq⟩, fun s ⟨hs_pos, hs_eq⟩ ↦
    (strictMonoOn_deriv_cumulantLimit hα0 hα1).injOn hs_pos (ht₁_pos.trans_le ht_mem.1)
      (hs_eq.trans ht_eq.symm)⟩

/-! ### Legendre–Fenchel Rate Function Properties and Goodness -/

private lemma deriv_linear_sub_cumulantLimit {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (s : ℝ) :
    deriv (fun u : ℝ ↦ x * u - cumulantLimit α u) s = x - deriv (cumulantLimit α) s :=
  (((hasDerivAt_id s).const_mul x |>.sub
    (differentiable_cumulantLimit hα0 hα1 s).hasDerivAt).congr_deriv (by ring)).deriv

/-- When `0 < α < 1`, `0 < t`, and `deriv (cumulantLimit α) t = x`, the supremum defining
`rateFn α x` is attained at `t`. -/
theorem rateFn_eq_sub_cumulantLimit {α x t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ht : 0 < t) (hderiv : deriv (cumulantLimit α) t = x) :
    rateFn α x = x * t - cumulantLimit α t := by
  have hd_pos : 0 < x := by
    rw [← hderiv, (hasDerivAt_cumulantLimit_of_pos hα0 ht).deriv]
    exact div_pos (mul_pos (Real.rpow_pos_of_pos (one_sub_exp_neg_pos ht) _) (Real.exp_pos (-t)))
      (mul_pos hα0 (one_sub_rpow_pos hα0 ht))
  have hdiff := differentiable_cumulantLimit hα0 hα1
  have hcont : Continuous (fun s : ℝ ↦ x * s - cumulantLimit α s) :=
    (continuous_const.mul continuous_id).sub hdiff.continuous
  have hderiv_zero : deriv (cumulantLimit α) 0 = 0 := (hasDerivAt_cumulantLimit_zero hα0 hα1).deriv
  have hderiv_neg : ∀ s < (0 : ℝ), deriv (cumulantLimit α) s = 0 := fun s hs ↦ by
    have heq : cumulantLimit α =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds hs) fun u hu ↦ cumulantLimit_of_nonpos α hu.le
    rw [heq.deriv_eq, deriv_const']
  have hmono : MonotoneOn (fun s : ℝ ↦ x * s - cumulantLimit α s) (Set.Iic t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic t) hcont.continuousOn
      (fun s _ ↦ ((differentiableAt_id.const_mul x).sub (hdiff s)).differentiableWithinAt) ?_
    intro s hs
    rw [interior_Iic] at hs
    rw [deriv_linear_sub_cumulantLimit hα0 hα1 s]
    rcases lt_trichotomy s 0 with hs0 | rfl | hs0
    · rw [hderiv_neg s hs0]; linarith
    · rw [hderiv_zero]; linarith
    · exact sub_nonneg.mpr ((strictMonoOn_deriv_cumulantLimit hα0 hα1 hs0 ht hs).le.trans_eq hderiv)
  have hanti : AntitoneOn (fun s : ℝ ↦ x * s - cumulantLimit α s) (Set.Ici t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici t) hcont.continuousOn
      (fun s _ ↦ ((differentiableAt_id.const_mul x).sub (hdiff s)).differentiableWithinAt) ?_
    intro s hs
    rw [interior_Ici] at hs
    rw [deriv_linear_sub_cumulantLimit hα0 hα1 s]
    exact sub_nonpos.mpr (hderiv.symm.trans_le
      (strictMonoOn_deriv_cumulantLimit hα0 hα1 ht (ht.trans hs) hs).le)
  have hub : ∀ y ∈ (fun s : ℝ ↦ x * s - cumulantLimit α s) '' Set.univ,
      y ≤ x * t - cumulantLimit α t := by
    rintro _ ⟨s, -, rfl⟩
    rcases le_total s t with hst | hts
    · exact hmono hst le_rfl hst
    · exact hanti le_rfl hts hts
  rw [rateFn_def]
  exact le_antisymm (csSup_le (Set.univ_nonempty.image _) hub)
    (le_csSup ⟨x * t - cumulantLimit α t, hub⟩ (Set.mem_image_of_mem _ (Set.mem_univ t)))

private lemma sub_cumulantLimit_le_neg_log {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hx : x ∈ Set.Icc 0 1) (t : ℝ) :
    x * t - cumulantLimit α t ≤ -Real.log α := by
  have hlog_pos : 0 < -Real.log α := neg_pos.mpr (Real.log_neg hα0 hα1)
  rcases le_or_gt t 0 with ht | ht
  · rw [cumulantLimit_of_nonpos α ht, sub_zero]
    exact (mul_nonpos_of_nonneg_of_nonpos hx.1 ht).trans hlog_pos.le
  · refine (show x * t - cumulantLimit α t ≤ 1 * t - cumulantLimit α t by nlinarith [hx.2]).trans ?_
    rw [cumulantLimit_of_pos α ht, one_mul]
    set y : ℝ := 1 - Real.exp (-t)
    set p : ℝ := 1 / α
    have h1yp : 0 < 1 - y ^ p := one_sub_rpow_pos hα0 ht
    have hpoly : 0 < y ^ p - p * y + (p - 1) := by
      simpa [p, y] using strictAntiOn_rpow_sub_linear (one_lt_one_div hα0 hα1)
        ⟨(one_sub_exp_neg_pos ht).le, (one_sub_exp_neg_lt_one t).le⟩
        ⟨zero_le_one, le_rfl⟩ (one_sub_exp_neg_lt_one t)
    have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
    have hdiv_lt : (1 - y ^ p) / Real.exp (-t) < 1 / α := by
      rw [div_lt_iff₀ hexp_pos, show Real.exp (-t) = 1 - y by simp [y]]
      change 1 - y ^ p < p * (1 - y)
      linarith
    have hlog_eq : t - (-Real.log (1 - y ^ p)) = Real.log ((1 - y ^ p) / Real.exp (-t)) := by
      rw [Real.log_div h1yp.ne' hexp_pos.ne', Real.log_exp]; ring
    rw [hlog_eq]
    exact (Real.log_le_log (div_pos h1yp hexp_pos) hdiv_lt.le).trans_eq
      (by rw [one_div, Real.log_inv])

/-- For `0 < α < 1` and `x ∈ [0, 1]`, `x * t - cumulantLimit α t ≤ rateFn α x` for all `t : ℝ`. -/
theorem sub_cumulantLimit_le_rateFn {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hx : x ∈ Set.Icc 0 1) (t : ℝ) :
    x * t - cumulantLimit α t ≤ rateFn α x := by
  rw [rateFn_def]
  refine le_csSup ⟨-Real.log α, ?_⟩ (Set.mem_image_of_mem _ (Set.mem_univ t))
  rintro _ ⟨s, -, rfl⟩
  exact sub_cumulantLimit_le_neg_log hα0 hα1 hx s

/-- For `0 < α < 1` and `x ∈ (0, 1)`, the rate function is strictly positive: `0 < rateFn α x`. -/
theorem rateFn_pos {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx0 : 0 < x) (hx1 : x < 1) :
    0 < rateFn α x := by
  obtain ⟨t, ⟨ht, hderiv⟩, _⟩ := existsUnique_deriv_cumulantLimit_eq hα0 hα1 hx0 hx1
  rw [rateFn_eq_sub_cumulantLimit hα0 hα1 ht hderiv]
  have hcont : Continuous (fun s : ℝ ↦ x * s - cumulantLimit α s) :=
    (continuous_const.mul continuous_id).sub (differentiable_cumulantLimit hα0 hα1).continuous
  have hmono : StrictMonoOn (fun s : ℝ ↦ x * s - cumulantLimit α s) (Set.Icc 0 t) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 t) hcont.continuousOn fun s hs ↦ ?_
    rw [interior_Icc] at hs
    rw [deriv_linear_sub_cumulantLimit hα0 hα1 s]
    exact sub_pos.mpr ((strictMonoOn_deriv_cumulantLimit hα0 hα1 hs.1 ht hs.2).trans_eq hderiv)
  exact (show x * 0 - cumulantLimit α 0 = 0 by simp) ▸ hmono ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht

/-- For `0 < α`, the rate function vanishes at `0`: `rateFn α 0 = 0`. -/
theorem rateFn_zero {α : ℝ} (hα : 0 < α) : rateFn α 0 = 0 := by
  have hub : ∀ y ∈ (fun t : ℝ ↦ 0 * t - cumulantLimit α t) '' Set.univ, y ≤ 0 := by
    rintro _ ⟨t, -, rfl⟩; simpa using cumulantLimit_nonneg hα t
  rw [rateFn_def]
  exact le_antisymm (csSup_le (Set.univ_nonempty.image _) hub)
    (le_csSup ⟨0, hub⟩ ⟨0, Set.mem_univ 0, by simp⟩)

private lemma tendsto_sub_cumulantLimit_one {α : ℝ} (hα0 : 0 < α) :
    Tendsto (fun t : ℝ ↦ 1 * t - cumulantLimit α t) atTop (𝓝 (-Real.log α)) := by
  have hcongr : (fun t : ℝ ↦ Real.log (((1 - Real.exp (-t)) ^ (1 / α) - 1) /
      ((1 - Real.exp (-t)) - 1))) =ᶠ[atTop] (fun t : ℝ ↦ 1 * t - cumulantLimit α t) := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [cumulantLimit_of_pos α ht, one_mul,
      show (1 - Real.exp (-t)) - 1 = -Real.exp (-t) by ring,
      show ((1 - Real.exp (-t)) ^ (1 / α) - 1) / (-Real.exp (-t)) =
        (1 - (1 - Real.exp (-t)) ^ (1 / α)) / Real.exp (-t) by ring,
      Real.log_div (one_sub_rpow_pos hα0 ht).ne' (Real.exp_pos (-t)).ne', Real.log_exp]
    ring
  refine Tendsto.congr' hcongr ?_
  have hlog : Tendsto (fun t : ℝ ↦ Real.log (((1 - Real.exp (-t)) ^ (1 / α) - 1) /
      ((1 - Real.exp (-t)) - 1))) atTop (𝓝 (Real.log (1 / α))) :=
    (Real.continuousAt_log (one_div_pos.mpr hα0).ne').tendsto.comp tendsto_rpow_slope_one_sub_exp
  simpa [one_div, Real.log_inv] using hlog

/-- For `0 < α < 1`, the rate function at `1` equals `-Real.log α`. -/
theorem rateFn_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : rateFn α 1 = -Real.log α := by
  refine le_antisymm ?_ ?_
  · rw [rateFn_def]
    refine csSup_le (Set.univ_nonempty.image _) ?_
    rintro _ ⟨t, -, rfl⟩
    exact sub_cumulantLimit_le_neg_log hα0 hα1 ⟨zero_le_one, le_rfl⟩ t
  · exact le_of_tendsto (tendsto_sub_cumulantLimit_one hα0)
      (Eventually.of_forall fun t ↦ sub_cumulantLimit_le_rateFn hα0 hα1 ⟨zero_le_one, le_rfl⟩ t)

/-- On `[0, 1]`, `ennrealRateFn α x` equals `ENNReal.ofReal (rateFn α x)`. -/
theorem ennrealRateFn_eq_ofReal_rateFn {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hx : x ∈ Set.Icc 0 1) :
    ennrealRateFn α x = ENNReal.ofReal (rateFn α x) := by
  rw [ennrealRateFn_def]
  refine le_antisymm (sSup_le ?_) (le_of_forall_lt fun b hb ↦ ?_)
  · rintro _ ⟨t, -, rfl⟩
    exact ENNReal.ofReal_le_ofReal (sub_cumulantLimit_le_rateFn hα0 hα1 hx t)
  · lift b to ℝ≥0 using hb.ne_top
    rw [← ENNReal.ofReal_coe_nnreal] at hb
    have hbr : (b : ℝ) < rateFn α x := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg b.coe_nonneg).mp hb
    rw [rateFn_def] at hbr
    obtain ⟨_, ⟨t, -, rfl⟩, ht⟩ := (lt_csSup_iff ⟨-Real.log α, by
      rintro _ ⟨s, -, rfl⟩; exact sub_cumulantLimit_le_neg_log hα0 hα1 hx s⟩
      (Set.univ_nonempty.image _)).mp hbr
    refine lt_sSup_iff.mpr ⟨_, Set.mem_image_of_mem _ (Set.mem_univ t), ?_⟩
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (b.coe_nonneg.trans_lt ht)).mpr ht

/-- Outside `[0, 1]`, `ennrealRateFn α x` equals `⊤`. -/
theorem ennrealRateFn_eq_top_of_notMem_Icc {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hx : x ∉ Set.Icc 0 1) :
    ennrealRateFn α x = ⊤ := by
  rw [mem_Icc, not_and_or, not_le, not_le] at hx
  rw [ennrealRateFn_def, eq_top_iff]
  refine le_of_forall_lt fun b hb ↦ ?_
  lift b to ℝ≥0 using hb.ne_top
  rcases hx with hx0 | hx1
  · have hnx : 0 < -x := neg_pos.mpr hx0
    let t : ℝ := -(((b : ℝ) + 1) / (-x))
    have ht_nonpos : t ≤ 0 := neg_nonpos.mpr (div_nonneg (by positivity) hnx.le)
    refine lt_sSup_iff.mpr ⟨_, Set.mem_image_of_mem _ (Set.mem_univ t), ?_⟩
    rw [cumulantLimit_of_nonpos α ht_nonpos, sub_zero, ← ENNReal.ofReal_coe_nnreal]
    have hxt : x * t = (b : ℝ) + 1 := by
      dsimp only [t]
      rw [show x * -(((b : ℝ) + 1) / (-x)) = (((b : ℝ) + 1) / (-x)) * (-x) by ring,
        div_mul_cancel₀ _ hnx.ne']
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [b.coe_nonneg])).mpr (by linarith)
  · have hx1' : 0 < x - 1 := sub_pos.mpr hx1
    let t : ℝ := ((b : ℝ) + 1) / (x - 1)
    have ht_pos : 0 < t := div_pos (by positivity) hx1'
    have hcum_le : cumulantLimit α t ≤ t := by
      rw [cumulantLimit_of_pos α ht_pos]
      have hy_pow : (1 - Real.exp (-t)) ^ (1 / α) ≤ 1 - Real.exp (-t) := by
        simpa using Real.rpow_le_rpow_of_exponent_ge (one_sub_exp_neg_pos ht_pos)
          (one_sub_exp_neg_lt_one t).le (one_lt_one_div hα0 hα1).le
      rw [one_div] at hy_pow
      have hlog : -t ≤ Real.log (1 - (1 - Real.exp (-t)) ^ (1 / α)) := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos (-t)) (by linarith)
      linarith
    have htx : (x - 1) * t = (b : ℝ) + 1 := mul_div_cancel₀ _ hx1'.ne'
    refine lt_sSup_iff.mpr ⟨_, Set.mem_image_of_mem _ (Set.mem_univ t), ?_⟩
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [b.coe_nonneg])).mpr (by nlinarith)

/-- For `0 < α < 1`, `rateFn α` is continuous on `[0, 1]`. -/
theorem continuousOn_rateFn_Icc {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ContinuousOn (rateFn α) (Set.Icc 0 1) := by
  have hconv : ConvexOn ℝ (Set.Icc 0 1) (rateFn α) := by
    refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
    rw [rateFn_def]
    refine csSup_le (Set.univ_nonempty.image _) ?_
    rintro _ ⟨t, -, rfl⟩
    dsimp only
    have hsplit : (a • x + b • y) * t - cumulantLimit α t =
        a * (x * t - cumulantLimit α t) + b * (y * t - cumulantLimit α t) := by
      simp only [smul_eq_mul]
      calc (a * x + b * y) * t - cumulantLimit α t
        _ = (a * x + b * y) * t - (a + b) * cumulantLimit α t := by rw [hab, one_mul]
        _ = a * (x * t - cumulantLimit α t) + b * (y * t - cumulantLimit α t) := by ring
    rw [hsplit]
    exact add_le_add (mul_le_mul_of_nonneg_left (sub_cumulantLimit_le_rateFn hα0 hα1 hx t) ha)
      (mul_le_mul_of_nonneg_left (sub_cumulantLimit_le_rateFn hα0 hα1 hy t) hb)
  have hcont0_icc : ContinuousWithinAt (rateFn α) (Set.Icc 0 1) 0 := by
    rw [ContinuousWithinAt, rateFn_zero hα0]
    have hupper : Tendsto (fun x : ℝ ↦ x * (-Real.log α)) (𝓝[Set.Icc 0 1] 0)
        (𝓝 (0 * (-Real.log α))) :=
      continuousWithinAt_id.tendsto.mul_const (-Real.log α)
    rw [zero_mul] at hupper
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simpa using sub_cumulantLimit_le_rateFn hα0 hα1 hx 0
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have hcx := hconv.2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
        (sub_nonneg.mpr hx.2) hx.1 (sub_add_cancel 1 x)
      simpa [rateFn_zero hα0, rateFn_one hα0 hα1] using hcx
  have hcont1_icc : ContinuousWithinAt (rateFn α) (Set.Icc 0 1) 1 := by
    rw [ContinuousWithinAt, rateFn_one hα0 hα1, tendsto_order]
    refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · obtain ⟨t₀, ht₀⟩ := ((tendsto_order.mp (tendsto_sub_cumulantLimit_one hα0)).1 a ha).exists
      have hcont_t₀ : ContinuousWithinAt (fun x : ℝ ↦ x * t₀ - cumulantLimit α t₀)
          (Set.Icc 0 1) 1 :=
        (continuousWithinAt_id.mul continuousWithinAt_const).sub continuousWithinAt_const
      filter_upwards [self_mem_nhdsWithin,
        (tendsto_order.mp hcont_t₀).1 a (by simpa using ht₀)] with x hx hax
      exact hax.trans_le (sub_cumulantLimit_le_rateFn hα0 hα1 hx t₀)
    · filter_upwards [self_mem_nhdsWithin] with x hx
      refine (csSup_le (Set.univ_nonempty.image _) ?_).trans_lt hb
      rintro _ ⟨t, -, rfl⟩
      exact sub_cumulantLimit_le_neg_log hα0 hα1 hx t
  exact hconv.continuousOn_Icc
    (hcont0_icc.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE zero_lt_one))
    (hcont1_icc.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE zero_lt_one))

/-- For `0 < α < 1`, `ennrealRateFn α` is a good rate function on `ℝ`. -/
theorem isGoodRateFunction_ennrealRateFn {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsGoodRateFunction (ennrealRateFn α) := by
  have hlsc : LowerSemicontinuous (ennrealRateFn α) := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro c
    have heq : ennrealRateFn α ⁻¹' Set.Iic c =
        ⋂ t : ℝ, (fun x : ℝ ↦ ENNReal.ofReal (x * t - cumulantLimit α t)) ⁻¹' Set.Iic c := by
      ext x; simp [ennrealRateFn_def, sSup_le_iff]
    rw [heq]
    exact isClosed_iInter fun t ↦ isClosed_Iic.preimage
      (ENNReal.continuous_ofReal.comp ((continuous_id.mul continuous_const).sub continuous_const))
  refine ⟨hlsc, fun c hc ↦ ?_⟩
  refine (isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    (hlsc.isClosed_preimage c) fun x hx ↦ ?_
  by_contra hx_not
  exact hc (top_le_iff.mp ((ennrealRateFn_eq_top_of_notMem_Icc hα0 hα1 hx_not).symm.trans_le hx))

/-! ### One-Dimensional Gärtner–Ellis Large Deviation Principle -/

private lemma integrable_exp_mul_of_supp_Icc {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : ν (Set.Icc (0 : ℝ) 1)ᶜ = 0) (s : ℝ) :
    Integrable (fun u : ℝ ↦ Real.exp (s * u)) ν :=
  ProbabilityTheory.integrable_exp_mul_of_mem_Icc measurable_id.aemeasurable (ae_iff.mpr hν)

private lemma log_measure_le_cgf_sub {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ν (Set.Icc (0 : ℝ) 1)ᶜ = 0) {B : Set ℝ} {t c : ℝ}
    (hB : ∀ u ∈ B, c ≤ t * u) :
    ENNReal.log (ν B) ≤ ((ProbabilityTheory.cgf id ν t - c : ℝ) : EReal) := by
  have hchern := ProbabilityTheory.measure_ge_le_exp_cgf (μ := ν) (X := fun w : ℝ ↦ t * w)
    (t := 1) c zero_le_one (by simpa using integrable_exp_mul_of_supp_Icc hν t)
  have hcgf_eq : ProbabilityTheory.cgf (fun w : ℝ ↦ t * w) ν 1 =
      ProbabilityTheory.cgf id ν t := by
    simp [ProbabilityTheory.cgf, ProbabilityTheory.mgf]
  rw [hcgf_eq] at hchern
  have hreal : ν.real B ≤ Real.exp (ProbabilityTheory.cgf id ν t - c) :=
    (measureReal_mono fun u hu ↦ hB u hu).trans (hchern.trans_eq (by ring_nf))
  have henn : ν B ≤ ENNReal.ofReal (Real.exp (ProbabilityTheory.cgf id ν t - c)) := by
    rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal hreal
  refine (ENNReal.log_monotone henn).trans_eq ?_
  rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp]

private lemma upper_bound_of_cgf_tendsto {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {μ : ℕ → Measure ℝ}
    (hμ : ∀ᶠ n : ℕ in atTop, IsProbabilityMeasure (μ n) ∧ μ n (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hcgf : ∀ t : ℝ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ProbabilityTheory.cgf id (μ n) ((n : ℝ) * t))
      atTop (𝓝 (cumulantLimit α t)))
    {F : Set ℝ} (hF : IsClosed F) :
    limsup (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (μ n F)) atTop ≤
      -(↑(sInf (ennrealRateFn α '' F)) : EReal) := by
  let K : Set ℝ := F ∩ Set.Icc 0 1
  rcases K.eq_empty_or_nonempty with hK_empty | hK_ne
  · have hev : (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (μ n F)) =ᶠ[atTop]
        fun _ ↦ (⊥ : EReal) := by
      filter_upwards [hμ, eventually_ge_atTop 1] with n ⟨_, hsupp⟩ hn
      have hF0 : μ n F = 0 := by
        refine le_antisymm ?_ bot_le
        calc μ n F ≤ μ n (K ∪ (Set.Icc 0 1)ᶜ) := measure_mono fun u hu ↦
              (em (u ∈ Set.Icc (0 : ℝ) 1)).imp (fun h ↦ ⟨hu, h⟩) id
          _ ≤ μ n K + μ n (Set.Icc 0 1)ᶜ := measure_union_le _ _
          _ = 0 := by rw [hK_empty, measure_empty, hsupp, add_zero]
      rw [hF0, ENNReal.log_zero]
      exact EReal.mul_bot_of_pos (EReal.coe_pos.mpr (inv_pos.mpr (Nat.cast_pos.mpr hn)))
    rw [limsup_congr hev, limsup_const_bot]; exact bot_le
  have hKcpt : IsCompact K := isCompact_Icc.inter_left hF
  obtain ⟨x₀, hx₀⟩ := hK_ne
  have hr_ne_top : sInf (ennrealRateFn α '' F) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (sInf_le (mem_image_of_mem _ hx₀.1))
    rw [ennrealRateFn_eq_ofReal_rateFn hα0 hα1 hx₀.2]; exact ENNReal.ofReal_ne_top
  lift sInf (ennrealRateFn α '' F) to ℝ≥0 using hr_ne_top with r₀ hr₀_eq
  refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
  have hz_lt : -(r₀ : EReal) < (z : EReal) := by simpa [EReal.coe_nnreal_eq_coe_real] using hz
  obtain ⟨zr, hzr_r, hzr_z⟩ := EReal.exists_between_coe_real hz_lt
  have hzr_real : -(r₀ : ℝ) < zr := EReal.coe_lt_coe_iff.mp hzr_r
  let ε : ℝ := (zr + (r₀ : ℝ)) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hcover : ∀ x : K, ∃ δ : ℝ, 0 < δ ∧
      limsup (fun n : ℕ ↦ ((invSpeed Nat.cast n : ℝ) : EReal) *
        ENNReal.log (μ n (Metric.ball (x : ℝ) δ))) atTop ≤ ((zr - ε : ℝ) : EReal) := by
    intro x
    have hr_le : (r₀ : ℝ) ≤ rateFn α x := by
      have h1 : ((r₀ : ℝ≥0) : ℝ≥0∞) ≤ ennrealRateFn α x :=
        hr₀_eq ▸ sInf_le (mem_image_of_mem (ennrealRateFn α) x.2.1)
      rw [ennrealRateFn_eq_ofReal_rateFn hα0 hα1 x.2.2, ← ENNReal.ofReal_coe_nnreal] at h1
      have h0 : 0 ≤ rateFn α x := by simpa using sub_cumulantLimit_le_rateFn hα0 hα1 x.2.2 0
      exact (ENNReal.ofReal_le_ofReal_iff h0).mp h1
    have hlt_sup : (r₀ : ℝ) - ε / 2 < rateFn α x := by dsimp only [ε]; linarith
    rw [rateFn_def] at hlt_sup
    obtain ⟨_, ⟨t, -, rfl⟩, ht_gt⟩ := (lt_csSup_iff ⟨-Real.log α, by
      rintro _ ⟨s, -, rfl⟩; exact sub_cumulantLimit_le_neg_log hα0 hα1 x.2.2 s⟩
      (Set.univ_nonempty.image _)).mp hlt_sup
    let δ : ℝ := ε / (2 * (|t| + 1))
    refine ⟨δ, div_pos hε (by positivity), limsup_le_of_le (by isBoundedDefault) ?_⟩
    have hball_bound : ∀ u ∈ Metric.ball (x : ℝ) δ, (x : ℝ) * t - ε / 2 ≤ t * u := by
      intro u hu
      rw [Metric.mem_ball, Real.dist_eq] at hu
      have habs : |t * (u - (x : ℝ))| ≤ ε / 2 := by
        rw [abs_mul]
        calc |t| * |u - (x : ℝ)| ≤ (|t| + 1) * δ :=
              mul_le_mul (by linarith) hu.le (abs_nonneg _) (by positivity)
          _ = ε / 2 := by dsimp only [δ]; field_simp
      linarith [neg_abs_le (t * (u - (x : ℝ))),
        show t * u = (x : ℝ) * t + t * (u - (x : ℝ)) by ring]
    have hlim_lt : cumulantLimit α t - ((x : ℝ) * t - ε / 2) < zr - ε := by
      dsimp only [ε] at *; linarith
    filter_upwards [hμ, eventually_ge_atTop 1,
      (tendsto_order.mp ((hcgf t).sub_const ((x : ℝ) * t - ε / 2))).2 (zr - ε) hlim_lt] with
      n ⟨hprob, hsupp⟩ hn hnt
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [invSpeed_mul_log_eq_of_pos hn_pos]
    have hmarkov := log_measure_le_cgf_sub (ν := μ n) hsupp (t := (n : ℝ) * t)
      (c := (n : ℝ) * ((x : ℝ) * t - ε / 2)) fun u hu ↦ by
        have := mul_le_mul_of_nonneg_left (hball_bound u hu) hn_pos.le
        linarith [show (n : ℝ) * t * u = (n : ℝ) * (t * u) by ring]
    have hmul := mul_le_mul_of_nonneg_left hmarkov
      (EReal.coe_nonneg.mpr (inv_nonneg.mpr hn_pos.le))
    rw [← EReal.coe_mul] at hmul
    refine hmul.trans (EReal.coe_le_coe_iff.mpr ?_)
    have halg : (n : ℝ)⁻¹ * (ProbabilityTheory.cgf id (μ n) ((n : ℝ) * t) -
        (n : ℝ) * ((x : ℝ) * t - ε / 2)) =
        (n : ℝ)⁻¹ * ProbabilityTheory.cgf id (μ n) ((n : ℝ) * t) - ((x : ℝ) * t - ε / 2) := by
      field_simp [hn_pos.ne']
    linarith
  choose δ hδ_pos hδ_lim using hcover
  obtain ⟨s, hs_cov⟩ := hKcpt.elim_finite_subcover (fun x : K ↦ Metric.ball (x : ℝ) (δ x))
    (fun _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (hδ_pos ⟨x, hx⟩)⟩)
  have hs_ne : s.Nonempty := by
    obtain ⟨y, hy⟩ := mem_iUnion₂.1 (hs_cov hx₀); exact ⟨y, hy.1⟩
  have hcongr : (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (μ n F)) =ᶠ[atTop]
      (fun n : ℕ ↦ ((invSpeed Nat.cast n : ℝ) : EReal) * ENNReal.log (μ n F)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [invSpeed_mul_log_eq_of_pos (Nat.cast_pos.mpr hn)]
  rw [limsup_congr hcongr]
  have hmono :
      limsup (fun n : ℕ ↦ ((invSpeed Nat.cast n : ℝ) : EReal) * ENNReal.log (μ n F)) atTop ≤
      limsup (fun n : ℕ ↦ ((invSpeed Nat.cast n : ℝ) : EReal) *
        ENNReal.log (μ n (⋃ x ∈ s, Metric.ball (x : ℝ) (δ x)))) atTop := by
    refine limsup_le_limsup ?_
    filter_upwards [hμ] with n ⟨_, hsupp⟩
    refine mul_le_mul_of_nonneg_left (ENNReal.log_monotone ?_)
      (EReal.coe_nonneg.mpr (invSpeed Nat.cast n).2)
    calc μ n F ≤ μ n ((⋃ x ∈ s, Metric.ball (x : ℝ) (δ x)) ∪ (Set.Icc 0 1)ᶜ) :=
          measure_mono fun u hu ↦ (em (u ∈ Set.Icc (0 : ℝ) 1)).imp (fun h ↦ hs_cov ⟨hu, h⟩) id
      _ ≤ μ n (⋃ x ∈ s, Metric.ball (x : ℝ) (δ x)) + μ n (Set.Icc 0 1)ᶜ := measure_union_le _ _
      _ = μ n (⋃ x ∈ s, Metric.ball (x : ℝ) (δ x)) := by rw [hsupp, add_zero]
  have hsup_le : s.sup (fun x ↦ limsup (fun n : ℕ ↦ ((invSpeed Nat.cast n : ℝ) : EReal) *
      ENNReal.log (μ n (Metric.ball (x : ℝ) (δ x)))) atTop) ≤ ((zr - ε : ℝ) : EReal) :=
    Finset.sup_le fun x _ ↦ hδ_lim x
  have hzr_eps : ((zr - ε : ℝ) : EReal) ≤ (z : EReal) :=
    (EReal.coe_le_coe_iff.mpr (by dsimp only [ε]; linarith)).trans hzr_z.le
  exact ((hmono.trans_eq (limsup_mul_log_measure_biUnion_finset_of_nonempty
    (tendsto_invSpeed_zero tendsto_natCast_atTop_atTop) μ hs_ne _)).trans hsup_le).trans hzr_eps

private lemma tendsto_exp_neg_nat_mul {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) * c))) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const hc))

private lemma tilted_ball_lower_bound {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hx0 : 0 < x) (hx1 : x < 1) {μ : ℕ → Measure ℝ}
    (hμ : ∀ᶠ n : ℕ in atTop, IsProbabilityMeasure (μ n) ∧ μ n (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hcgf : ∀ t : ℝ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ProbabilityTheory.cgf id (μ n) ((n : ℝ) * t))
      atTop (𝓝 (cumulantLimit α t)))
    {G : Set ℝ} (hG : IsOpen G) (hxG : x ∈ G) :
    -(ennrealRateFn α x : EReal) ≤
      liminf (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (μ n G)) atTop := by
  obtain ⟨t, ⟨ht, hderiv⟩, _⟩ := existsUnique_deriv_cumulantLimit_eq hα0 hα1 hx0 hx1
  rw [ennrealRateFn_eq_ofReal_rateFn hα0 hα1 ⟨hx0.le, hx1.le⟩,
    EReal.coe_ennreal_ofReal, max_eq_left (rateFn_pos hα0 hα1 hx0 hx1).le,
    rateFn_eq_sub_cumulantLimit hα0 hα1 ht hderiv]
  refine EReal.ge_of_forall_gt_iff_ge.1 fun z hz ↦ ?_
  obtain ⟨zr, hzr_z, hzr_r⟩ := EReal.exists_between_coe_real hz
  have hzr_real : zr < -(x * t - cumulantLimit α t) := EReal.coe_lt_coe_iff.mp hzr_r
  let ε : ℝ := (-(x * t - cumulantLimit α t) - zr) / 3
  have hε : 0 < ε := by dsimp only [ε]; linarith
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp hG x hxG
  let δ : ℝ := min r₀ (ε / t)
  have hδ : 0 < δ := lt_min hr₀ (div_pos hε ht)
  have hball_sub : Metric.ball x δ ⊆ G := (Metric.ball_subset_ball (min_le_left _ _)).trans hr₀_sub
  have htδ : t * δ ≤ ε :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) ht.le).trans_eq (mul_div_cancel₀ _ ht.ne')
  have hdiff_t : HasDerivAt (cumulantLimit α) x t :=
    hderiv ▸ (differentiable_cumulantLimit hα0 hα1 t).hasDerivAt
  obtain ⟨hp, hp_lt, hp_pos⟩ :=
    (((tendsto_order.mp hdiff_t.tendsto_slope_zero_right).2 (x + δ / 2) (by linarith)).and
      self_mem_nhdsWithin).exists
  obtain ⟨u, hu_gt, hu_neg⟩ :=
    (((tendsto_order.mp hdiff_t.tendsto_slope_zero_left).1 (x - δ / 2) (by linarith)).and
      self_mem_nhdsWithin).exists
  let hm : ℝ := -u
  have hm_pos : 0 < hm := neg_pos.mpr hu_neg
  let ηp : ℝ := hp * (x + δ) - (cumulantLimit α (t + hp) - cumulantLimit α t)
  have hηp : 0 < ηp := by
    have h1 : cumulantLimit α (t + hp) - cumulantLimit α t < hp * (x + δ / 2) := by
      simpa [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hp_pos.ne'] using
        mul_lt_mul_of_pos_left hp_lt hp_pos
    have h2 : hp * (x + δ / 2) < hp * (x + δ) := mul_lt_mul_of_pos_left (by linarith) hp_pos
    dsimp only [ηp]; linarith
  let ηm : ℝ := -hm * (x - δ) - (cumulantLimit α (t - hm) - cumulantLimit α t)
  have hηm : 0 < ηm := by
    have h1 : cumulantLimit α (t + u) - cumulantLimit α t < u * (x - δ / 2) := by
      simpa [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hu_neg.ne] using
        mul_lt_mul_of_neg_left hu_gt hu_neg
    have h2 : -hm * (x - δ / 2) < -hm * (x - δ) := by
      have : hm * (x - δ) < hm * (x - δ / 2) := mul_lt_mul_of_pos_left (by linarith) hm_pos
      linarith [show -hm * (x - δ) = -(hm * (x - δ)) by ring,
        show -hm * (x - δ / 2) = -(hm * (x - δ / 2)) by ring]
    have hu_eq : t + u = t - hm := by dsimp only [hm]; ring
    have hu_mul : u * (x - δ / 2) = -hm * (x - δ / 2) := by dsimp only [hm]; ring
    dsimp only [ηm]; rw [← hu_eq]; linarith
  have hlim_p : Tendsto (fun n : ℕ ↦ hp * (x + δ) -
      ((n : ℝ)⁻¹ * ProbabilityTheory.cgf id (μ n) ((n : ℝ) * (t + hp)) -
        (n : ℝ)⁻¹ * ProbabilityTheory.cgf id (μ n) ((n : ℝ) * t))) atTop (𝓝 ηp) :=
    tendsto_const_nhds.sub ((hcgf (t + hp)).sub (hcgf t))
  have hlim_m : Tendsto (fun n : ℕ ↦ -hm * (x - δ) -
      ((n : ℝ)⁻¹ * ProbabilityTheory.cgf id (μ n) ((n : ℝ) * (t - hm)) -
        (n : ℝ)⁻¹ * ProbabilityTheory.cgf id (μ n) ((n : ℝ) * t))) atTop (𝓝 ηm) :=
    tendsto_const_nhds.sub ((hcgf (t - hm)).sub (hcgf t))
  have hlim_tail : Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) * (ηp / 2))) +
      Real.exp (-((n : ℝ) * (ηm / 2)))) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_nat_mul (half_pos hηp)).add
      (tendsto_exp_neg_nat_mul (half_pos hηm))
  have hlim_main : Tendsto (fun n : ℕ ↦
      -(t * (x + δ) - (n : ℝ)⁻¹ * ProbabilityTheory.cgf id (μ n) ((n : ℝ) * t)) +
        (n : ℝ)⁻¹ * Real.log (1 / 2)) atTop (𝓝 (-(t * (x + δ) - cumulantLimit α t))) := by
    have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (1 / 2)) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const
        (Real.log (1 / 2))
    simpa using (tendsto_const_nhds.sub (hcgf t)).neg.add h2
  have hmain_gt : zr < -(t * (x + δ) - cumulantLimit α t) := by
    have hxt : t * (x + δ) = x * t + t * δ := by ring
    dsimp only [ε] at *; linarith
  refine hzr_z.le.trans (le_liminf_of_le (by isBoundedDefault) ?_)
  filter_upwards [hμ, eventually_ge_atTop 1,
    (tendsto_order.mp hlim_p).1 (ηp / 2) (half_lt_self hηp),
    (tendsto_order.mp hlim_m).1 (ηm / 2) (half_lt_self hηm),
    (tendsto_order.mp hlim_tail).2 (1 / 2) (by norm_num),
    (tendsto_order.mp hlim_main).1 zr hmain_gt] with n ⟨hprob, hsupp⟩ hn hnp hnm htail hmain
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hint_all : ∀ s : ℝ, Integrable (fun u : ℝ ↦ Real.exp (s * u)) (μ n) :=
    integrable_exp_mul_of_supp_Icc hsupp
  let ν : Measure ℝ := (μ n).tilted (fun u : ℝ ↦ ((n : ℝ) * t) * u)
  have hν_prob : IsProbabilityMeasure ν := isProbabilityMeasure_tilted (hint_all ((n : ℝ) * t))
  have hν_supp : ν (Set.Icc (0 : ℝ) 1)ᶜ = 0 := tilted_absolutelyContinuous _ _ hsupp
  have hν_mgf : ∀ h : ℝ, ProbabilityTheory.mgf id ν ((n : ℝ) * h) =
      Real.exp (ProbabilityTheory.cgf id (μ n) ((n : ℝ) * (t + h)) -
        ProbabilityTheory.cgf id (μ n) ((n : ℝ) * t)) := fun h ↦ by
    dsimp only [ProbabilityTheory.mgf, ν]
    simp only [id_eq]
    rw [integral_exp_tilted (fun u : ℝ ↦ ((n : ℝ) * t) * u) (fun u : ℝ ↦ ((n : ℝ) * h) * u)]
    have hsum : (fun u : ℝ ↦ Real.exp (((fun w : ℝ ↦ ((n : ℝ) * t) * w) +
        (fun w : ℝ ↦ ((n : ℝ) * h) * w)) u)) =
        fun u : ℝ ↦ Real.exp (((n : ℝ) * (t + h)) * u) := by
      ext u; simp only [Pi.add_apply]; congr 1; ring
    rw [hsum]
    change (ProbabilityTheory.mgf id (μ n) ((n : ℝ) * (t + h))) /
      (ProbabilityTheory.mgf id (μ n) ((n : ℝ) * t)) = _
    rw [← ProbabilityTheory.exp_cgf (X := id) (hint_all ((n : ℝ) * (t + h))),
      ← ProbabilityTheory.exp_cgf (X := id) (hint_all ((n : ℝ) * t)), Real.exp_sub]
  have hup_tail : ν.real {u : ℝ | x + δ ≤ u} ≤ Real.exp (-((n : ℝ) * (ηp / 2))) := by
    have hmk := ProbabilityTheory.measure_ge_le_exp_mul_mgf (μ := ν) (X := id)
      (t := (n : ℝ) * hp) (x + δ) (by positivity)
      (integrable_exp_mul_of_supp_Icc hν_supp ((n : ℝ) * hp))
    rw [hν_mgf hp, ← Real.exp_add] at hmk
    refine hmk.trans (Real.exp_le_exp.mpr ?_)
    have halg : -((n : ℝ) * hp) * (x + δ) +
        (ProbabilityTheory.cgf id (μ n) ((n : ℝ) * (t + hp)) -
          ProbabilityTheory.cgf id (μ n) ((n : ℝ) * t)) =
        -(n : ℝ) * (hp * (x + δ) -
          ((n : ℝ)⁻¹ * ProbabilityTheory.cgf id (μ n) ((n : ℝ) * (t + hp)) -
            (n : ℝ)⁻¹ * ProbabilityTheory.cgf id (μ n) ((n : ℝ) * t))) := by
      field_simp [hn_pos.ne']; ring
    rw [halg]; nlinarith
  have hlo_tail : ν.real {u : ℝ | u ≤ x - δ} ≤ Real.exp (-((n : ℝ) * (ηm / 2))) := by
    have hmk := ProbabilityTheory.measure_le_le_exp_mul_mgf (μ := ν) (X := id)
      (t := -((n : ℝ) * hm)) (x - δ) (neg_nonpos.mpr (mul_nonneg hn_pos.le hm_pos.le))
      (integrable_exp_mul_of_supp_Icc hν_supp (-((n : ℝ) * hm)))
    rw [show -((n : ℝ) * hm) = (n : ℝ) * (-hm) by ring, hν_mgf (-hm), ← Real.exp_add] at hmk
    refine hmk.trans (Real.exp_le_exp.mpr ?_)
    have halg : -((n : ℝ) * (-hm)) * (x - δ) +
        (ProbabilityTheory.cgf id (μ n) ((n : ℝ) * (t + -hm)) -
          ProbabilityTheory.cgf id (μ n) ((n : ℝ) * t)) =
        -(n : ℝ) * (-hm * (x - δ) -
          ((n : ℝ)⁻¹ * ProbabilityTheory.cgf id (μ n) ((n : ℝ) * (t - hm)) -
            (n : ℝ)⁻¹ * ProbabilityTheory.cgf id (μ n) ((n : ℝ) * t))) := by
      rw [sub_eq_add_neg t hm]; field_simp [hn_pos.ne']; ring
    rw [halg]; nlinarith
  have hcompl_le : ν.real (Metric.ball x δ)ᶜ ≤ 1 / 2 := by
    have hsub : (Metric.ball x δ)ᶜ ⊆ {u : ℝ | x + δ ≤ u} ∪ {u : ℝ | u ≤ x - δ} := by
      intro u hu
      simp only [mem_compl_iff, Metric.mem_ball, Real.dist_eq, not_lt, le_abs,
        mem_union, mem_ofPred_eq] at hu ⊢
      rcases hu with h1 | h2
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
      ((add_le_add hup_tail hlo_tail).trans htail.le)
  have hνB_ge : ENNReal.ofReal (1 / 2) ≤ ν (Metric.ball x δ) := by
    have huniv : ν.real (Metric.ball x δ) + ν.real (Metric.ball x δ)ᶜ = 1 := by
      rw [measureReal_add_measureReal_compl Metric.isOpen_ball.measurableSet, probReal_univ]
    rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal (by linarith)
  let Cn : ℝ := ((n : ℝ) * t) * (x + δ) - ProbabilityTheory.cgf id (μ n) ((n : ℝ) * t)
  have htilt_ub : ν (Metric.ball x δ) ≤ ENNReal.ofReal (Real.exp Cn) * μ n (Metric.ball x δ) := by
    have ht_apply := ProbabilityTheory.tilted_mul_apply_cgf' (μ := μ n) (X := id)
      (t := (n : ℝ) * t) (s := Metric.ball x δ) Metric.isOpen_ball.measurableSet
      (hint_all ((n : ℝ) * t))
    change ν (Metric.ball x δ) = _ at ht_apply
    rw [ht_apply, ← setLIntegral_const]
    refine setLIntegral_mono' Metric.isOpen_ball.measurableSet fun u hu ↦ ?_
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    rw [Metric.mem_ball, Real.dist_eq] at hu
    have hux : u ≤ x + δ := by linarith [(le_abs_self (u - x)).trans hu.le]
    dsimp only [Cn, id_eq]; nlinarith [mul_nonneg hn_pos.le ht.le]
  have hμG_ge : ENNReal.ofReal (Real.exp (-Cn) * (1 / 2)) ≤ μ n G := by
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    calc ENNReal.ofReal (Real.exp (-Cn)) * ENNReal.ofReal (1 / 2)
      _ ≤ ENNReal.ofReal (Real.exp (-Cn)) * ν (Metric.ball x δ) :=
          mul_le_mul_of_nonneg_left hνB_ge zero_le
      _ ≤ ENNReal.ofReal (Real.exp (-Cn)) *
          (ENNReal.ofReal (Real.exp Cn) * μ n (Metric.ball x δ)) :=
          mul_le_mul_of_nonneg_left htilt_ub zero_le
      _ = (ENNReal.ofReal (Real.exp (-Cn)) * ENNReal.ofReal (Real.exp Cn)) *
          μ n (Metric.ball x δ) := (mul_assoc _ _ _).symm
      _ = μ n (Metric.ball x δ) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
            Real.exp_zero, ENNReal.ofReal_one, one_mul]
      _ ≤ μ n G := measure_mono hball_sub
  have hlog_ge := ENNReal.log_monotone hμG_ge
  rw [ENNReal.log_ofReal_of_pos (mul_pos (Real.exp_pos _) (by norm_num)),
    Real.log_mul (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at hlog_ge
  have hmul := mul_le_mul_of_nonneg_left hlog_ge (EReal.coe_nonneg.mpr (inv_nonneg.mpr hn_pos.le))
  rw [← EReal.coe_mul] at hmul
  refine (EReal.coe_le_coe_iff.mpr ?_).trans hmul
  have halg : (n : ℝ)⁻¹ * (-Cn + Real.log (1 / 2)) =
      -(t * (x + δ) - (n : ℝ)⁻¹ * ProbabilityTheory.cgf id (μ n) ((n : ℝ) * t)) +
        (n : ℝ)⁻¹ * Real.log (1 / 2) := by
    dsimp only [Cn]; field_simp [hn_pos.ne']
  linarith

private lemma lower_bound_of_cgf_tendsto {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {μ : ℕ → Measure ℝ}
    (hμ : ∀ᶠ n : ℕ in atTop, IsProbabilityMeasure (μ n) ∧ μ n (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hcgf : ∀ t : ℝ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ProbabilityTheory.cgf id (μ n) ((n : ℝ) * t))
      atTop (𝓝 (cumulantLimit α t)))
    {G : Set ℝ} (hG : IsOpen G) :
    -(↑(sInf (ennrealRateFn α '' G)) : EReal) ≤
      liminf (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (μ n G)) atTop := by
  rw [EReal.neg_le, sInf_image, EReal.coe_ennreal_iInf]
  refine le_iInf fun x ↦ ?_
  rw [EReal.coe_ennreal_iInf]
  refine le_iInf fun hxG ↦ EReal.neg_le.1 ?_
  by_cases hx_mem : x ∈ Set.Icc (0 : ℝ) 1
  · refine le_of_forall_lt fun z hz ↦ ?_
    obtain ⟨zr, hzr_z, hzr_r⟩ := EReal.exists_between_coe_real hz
    have hx_nn : 0 ≤ rateFn α x := by simpa using sub_cumulantLimit_le_rateFn hα0 hα1 hx_mem 0
    rw [ennrealRateFn_eq_ofReal_rateFn hα0 hα1 hx_mem,
      EReal.coe_ennreal_ofReal, max_eq_left hx_nn] at hzr_r
    have hzr_real : zr < -rateFn α x := EReal.coe_lt_coe_iff.mp hzr_r
    let ε : ℝ := (-rateFn α x - zr) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.mp hG x hxG
    have hcont := continuousOn_rateFn_Icc hα0 hα1 x hx_mem
    obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.mem_nhdsWithin_iff.mp
      ((tendsto_order.mp hcont).2 (rateFn α x + ε) (by linarith))
    let r : ℝ := min δ₁ δ₂
    have hr : 0 < r := lt_min hδ₁ hδ₂
    have hex_y : ∃ y : ℝ, y ∈ Set.Ioo 0 1 ∧ dist y x < r := by
      rcases hx_mem.1.eq_or_lt with rfl | hx_gt0
      · refine ⟨min (r / 2) (1 / 2), ⟨lt_min (half_pos hr) (by norm_num),
          (min_le_right _ _).trans_lt (by norm_num)⟩, ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (half_pos hr) (by norm_num))]
        exact (min_le_left _ _).trans_lt (half_lt_self hr)
      · rcases hx_mem.2.eq_or_lt with rfl | hx_lt1
        · refine ⟨1 - min (r / 2) (1 / 2), ⟨by linarith [min_le_right (r / 2) (1 / 2)],
            sub_lt_self 1 (lt_min (half_pos hr) (by norm_num))⟩, ?_⟩
          rw [Real.dist_eq, show 1 - min (r / 2) (1 / 2) - 1 = -min (r / 2) (1 / 2) by ring,
            abs_neg, abs_of_pos (lt_min (half_pos hr) (by norm_num))]
          exact (min_le_left _ _).trans_lt (half_lt_self hr)
        · exact ⟨x, ⟨hx_gt0, hx_lt1⟩, by simpa using hr⟩
    obtain ⟨y, hy_ioo, hy_dist⟩ := hex_y
    have hyG : y ∈ G := hball₁ (hy_dist.trans_le (min_le_left _ _))
    have hy_rate : rateFn α y < rateFn α x + ε :=
      hball₂ ⟨hy_dist.trans_le (min_le_right _ _), ⟨hy_ioo.1.le, hy_ioo.2.le⟩⟩
    have hy_lb := tilted_ball_lower_bound hα0 hα1 hy_ioo.1 hy_ioo.2 hμ hcgf hG hyG
    rw [ennrealRateFn_eq_ofReal_rateFn hα0 hα1 ⟨hy_ioo.1.le, hy_ioo.2.le⟩,
      EReal.coe_ennreal_ofReal, max_eq_left (rateFn_pos hα0 hα1 hy_ioo.1 hy_ioo.2).le,
      ← EReal.coe_neg] at hy_lb
    dsimp only [ε] at hy_rate
    exact hzr_z.trans ((EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le hy_lb)
  · rw [ennrealRateFn_eq_top_of_notMem_Icc hα0 hα1 hx_mem]; simp

/-- **One-dimensional Gärtner–Ellis large deviation principle**: for `0 < α < 1`, any sequence
of probability measures supported on `[0, 1]` whose scaled cumulant-generating functions
`n⁻¹ * cgf id (μ n) (n * t)` converge pointwise to `cumulantLimit α t` satisfies the full LDP
at speed `invSpeed Nat.cast` with rate function `ennrealRateFn α`. -/
theorem hasLDP_of_cgf_tendsto_cumulantLimit {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {μ : ℕ → MeasureTheory.Measure ℝ}
    (hμ : ∀ᶠ n : ℕ in Filter.atTop,
      MeasureTheory.IsProbabilityMeasure (μ n) ∧ μ n (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hcgf : ∀ t : ℝ, Filter.Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ProbabilityTheory.cgf id (μ n) ((n : ℝ) * t))
      Filter.atTop (nhds (cumulantLimit α t))) :
    TauCeti.Probability.HasLDP Filter.atTop (TauCeti.Probability.invSpeed Nat.cast) μ
      (ennrealRateFn α) :=
  (hasLDP_invSpeed_iff tendsto_natCast_atTop_atTop).mpr
    ⟨(isGoodRateFunction_ennrealRateFn hα0 hα1).lowerSemicontinuous,
      fun _ hG ↦ lower_bound_of_cgf_tendsto hα0 hα1 hμ hcgf hG,
      fun _ hF ↦ upper_bound_of_cgf_tendsto hα0 hα1 hμ hcgf hF⟩

end Papers.arxiv_2503_06783
