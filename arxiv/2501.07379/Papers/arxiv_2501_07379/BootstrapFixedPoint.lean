module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manh Hong Duong, Fabian Spill, Blaine van
   Rensburg, "Eco-evolutionary dynamics of a trait-structured predator-prey model",
   arXiv:2501.07379, https://arxiv.org/abs/2501.07379. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2501_07379.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Moment-Closure Bootstrap Fixed Point, Auxiliary Envelopes, and Exit-Time Continuation

This module formalizes the nonlinear Volterra integral operator, coherent Banach fixed-point
envelope `rawBootstrapH2`, second-moment auxiliary envelope `rawBootstrapH1`, mean-trait error
contraction `mean_sub_approxMeanTrait_le_on_Icc`, and abstract continuation principle for the
moment-closure bootstrap in `arXiv:2501.07379`. All proofs hold under standard Lean axioms.

## Main definitions and results

* `bootstrapOp`, `bootstrapMapIcc`, `mapsTo_bootstrapMapIcc`, `contractingWith_bootstrapMapIcc`,
  `bootstrapOp_unique_on_Icc`: Volterra integral operator on `[0, T]`, invariance of `[0, 3]`,
  strict contraction with rate `η₂ * (6 + L_X * η) / η < 1`, and finite-horizon uniqueness.
* `rawBootstrapH2`, `continuousOn_rawBootstrapH2`, `rawBootstrapH2_zero`, `rawBootstrapH2_mem_Icc`,
  `rawBootstrapH2_eq_bootstrapOp`, `rawBootstrapH2_ge_integral_bound`: coherent global fixed-point
  envelope on `[0, ∞)` constructed via Picard iteration.
* `rawBootstrapH1`, `rawBootstrapH1_eq_change_of_vars`, `continuousOn_rawBootstrapH1`,
  `rawBootstrapH1_nonneg`, `exp_add_integral_le_rawBootstrapH1`, `rawBootstrapH1_le_exp_add`,
  `rawBootstrapH1_le_three_mul_rpow_of_exp_le`, `one_add_rawBootstrapH1_le_rawBootstrapH2`:
  second-moment envelope, change-of-variables formula, decay bounds, and dominance `1 + H₁ ≤ H₂`.
* `mean_sub_approxMeanTrait_le_on_Icc`, `integral_rawBootstrapH1_mul_exp_le`,
  `global_of_strict_bootstrap_on_Icc`, `global_of_continuousOn_strict_bootstrap`: mean-trait
  tracking bound, `H_{1,ε}` exponential convolution bound, and exit-time continuation principles.

## Source correspondence

* Bootstrap lemma and continuation: `\label{prop:InfiniteT_eps}`, `\label{eqn:M1closeT}`.
* Volterra envelopes: `\label{eqn:H1Def}`,
  `\label{eqn:BarH}`.
-/

public section

namespace Papers.arxiv_2501_07379

open Filter MeasureTheory Metric Set
open scoped NNReal Topology

/-! ### 1. Exponential Convolution Helpers and Nonlinear Volterra Operator `bootstrapOp` -/

private def clampIcc {T : ℝ} (hT : 0 ≤ T) : C(ℝ, Icc 0 T) :=
  ⟨fun s ↦ ⟨max 0 (min T s), ⟨le_max_left 0 _, max_le hT (min_le_left T s)⟩⟩,
    Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _⟩

private theorem clampIcc_eq_self {T : ℝ} (hT : 0 ≤ T) (u : Icc 0 T) : clampIcc hT u.1 = u :=
  Subtype.ext ((max_eq_right (by simpa [min_eq_right u.2.2] using u.2.1)).trans
    (min_eq_right u.2.2))

private theorem intervalIntegrable_mul_exp_sub {t : ℝ} (ht : 0 ≤ t) (c : ℝ) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 t)) :
    IntervalIntegrable (fun s ↦ g s * Real.exp (-c * (t - s))) volume 0 t :=
  (hg.mul (Continuous.continuousOn (by fun_prop))).intervalIntegrable_of_Icc ht

private theorem continuousOn_integral_mul_exp_sub {T : ℝ} (hT : 0 ≤ T) (c : ℝ) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 T)) :
    ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, g s * Real.exp (-c * (t - s))) (Icc 0 T) := by
  let q : ℝ → ℝ := fun s ↦ g (clampIcc hT s).1 * Real.exp (c * s)
  have hq : Continuous q := (hg.comp_continuous (Continuous.subtype_val (clampIcc hT).continuous)
    fun s ↦ (clampIcc hT s).2).mul (Real.continuous_exp.comp (by fun_prop))
  have hQ : Continuous (fun t ↦ ∫ s in (0 : ℝ)..t, q s) :=
    continuous_iff_continuousAt.mpr fun t ↦
      (hq.integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt
  have hprod : Continuous (fun t ↦ Real.exp (-c * t) * ∫ s in (0 : ℝ)..t, q s) :=
    (Real.continuous_exp.comp (by fun_prop)).mul hQ
  refine hprod.continuousOn.congr fun t ht ↦ ?_
  dsimp only; rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.1] at hs
  dsimp [q]; rw [congrArg Subtype.val (clampIcc_eq_self hT ⟨s, ⟨hs.1, hs.2.trans ht.2⟩⟩),
    mul_comm (Real.exp (-c * t)), mul_assoc, ← Real.exp_add]
  congr 2; ring

private theorem integral_exp_neg_mul_sub_eq {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, Real.exp (-c * (t - s))) = c⁻¹ * (1 - Real.exp (-c * t)) := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (f := fun s ↦ c⁻¹ * Real.exp (-c * (t - s))) (f' := fun s ↦ Real.exp (-c * (t - s)))
    (fun s _ ↦ by
      have hlin : HasDerivAt (fun x ↦ -c * (t - x)) c s := by
        simpa using ((hasDerivAt_id s).const_sub t).const_mul (-c)
      exact (((Real.hasDerivAt_exp _).comp s hlin).const_mul c⁻¹).congr_deriv (by field_simp [hc]))
    (Continuous.intervalIntegrable (by fun_prop) 0 t)
  rw [hftc, sub_self, mul_zero, Real.exp_zero, mul_one, sub_zero]; ring

private theorem integral_exp_neg_mul_sub_le {c : ℝ} (hc : 0 < c) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, Real.exp (-c * (t - s))) ≤ 1 / c := by
  rw [integral_exp_neg_mul_sub_eq hc.ne' t, one_div]
  linarith [show 0 ≤ c⁻¹ * Real.exp (-c * t) by positivity]

private theorem integral_mul_exp_sub_le {t : ℝ} (ht : 0 ≤ t) (c M : ℝ) {g w : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 t)) (hw : ContinuousOn w (Icc 0 t))
    (hbd : ∀ s ∈ Icc 0 t, g s ≤ M * w s) :
    (∫ s in (0 : ℝ)..t, g s * Real.exp (-c * (t - s))) ≤
      M * ∫ s in (0 : ℝ)..t, w s * Real.exp (-c * (t - s)) := by
  have hint1 : IntervalIntegrable (fun s ↦ g s * Real.exp (-c * (t - s))) volume 0 t :=
    intervalIntegrable_mul_exp_sub ht c hg
  have hint2 : IntervalIntegrable (fun s ↦ M * (w s * Real.exp (-c * (t - s)))) volume 0 t :=
    (intervalIntegrable_mul_exp_sub ht c hw).const_mul M
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on ht hint1 hint2 fun s hs ↦ by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hbd s hs) (Real.exp_pos _).le

private theorem abs_integral_mul_exp_sub_le {t : ℝ} (ht : 0 ≤ t) (c M : ℝ) {g w : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 t)) (hw : ContinuousOn w (Icc 0 t))
    (hbd : ∀ s ∈ Icc 0 t, |g s| ≤ M * w s) :
    |(∫ s in (0 : ℝ)..t, g s * Real.exp (-c * (t - s)))| ≤
      M * ∫ s in (0 : ℝ)..t, w s * Real.exp (-c * (t - s)) := by
  refine (intervalIntegral.abs_integral_le_integral_abs (μ := volume) ht).trans ?_
  have heq : (∫ s in (0 : ℝ)..t, |g s * Real.exp (-c * (t - s))|) =
      ∫ s in (0 : ℝ)..t, |g s| * Real.exp (-c * (t - s)) :=
    intervalIntegral.integral_congr fun s _ ↦ by rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  rw [heq]; exact integral_mul_exp_sub_le ht c M (continuous_abs.comp_continuousOn hg) hw hbd

private theorem integral_sub_mul_exp_sub {t : ℝ} (ht : 0 ≤ t) (c : ℝ) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : ContinuousOn g₁ (Icc 0 t)) (hg₂ : ContinuousOn g₂ (Icc 0 t)) :
    (∫ s in (0 : ℝ)..t, g₁ s * Real.exp (-c * (t - s))) -
      (∫ s in (0 : ℝ)..t, g₂ s * Real.exp (-c * (t - s))) =
      ∫ s in (0 : ℝ)..t, (g₁ s - g₂ s) * Real.exp (-c * (t - s)) := by
  have h1 : IntervalIntegrable (fun s ↦ g₁ s * Real.exp (-c * (t - s))) volume 0 t :=
    intervalIntegrable_mul_exp_sub ht c hg₁
  have h2 : IntervalIntegrable (fun s ↦ g₂ s * Real.exp (-c * (t - s))) volume 0 t :=
    intervalIntegrable_mul_exp_sub ht c hg₂
  rw [← intervalIntegral.integral_sub h1 h2]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- Nonlinear Volterra integral operator defining the high-moment bootstrap envelope. -/
noncomputable def bootstrapOp (ε η η₂ : ℝ) (X h : ℝ → ℝ) (t : ℝ) : ℝ :=
  1 + Real.exp (-(η / ε ^ 2) * t) +
    (ε ^ 2)⁻¹ * η₂ * (∫ s in (0 : ℝ)..t, h s ^ 2 * Real.exp (-(η / ε ^ 2) * (t - s))) +
    ε⁻¹ * η₂ * (∫ s in (0 : ℝ)..t, h s * |deriv X s| * Real.exp (-(η / ε ^ 2) * (t - s)))

/-- Unapplied definitional equality for `bootstrapOp`. -/
theorem bootstrapOp_def :
    bootstrapOp = fun ε η η₂ X h t ↦ 1 + Real.exp (-(η / ε ^ 2) * t) +
      (ε ^ 2)⁻¹ * η₂ * (∫ s in (0 : ℝ)..t, h s ^ 2 * Real.exp (-(η / ε ^ 2) * (t - s))) +
      ε⁻¹ * η₂ *
        (∫ s in (0 : ℝ)..t, h s * |deriv X s| * Real.exp (-(η / ε ^ 2) * (t - s))) := by rfl

/-- Pointwise evaluation of `bootstrapOp`. -/
@[simp, grind =]
theorem bootstrapOp_apply (ε η η₂ : ℝ) (X h : ℝ → ℝ) (t : ℝ) :
    bootstrapOp ε η η₂ X h t = 1 + Real.exp (-(η / ε ^ 2) * t) +
      (ε ^ 2)⁻¹ * η₂ * (∫ s in (0 : ℝ)..t, h s ^ 2 * Real.exp (-(η / ε ^ 2) * (t - s))) +
      ε⁻¹ * η₂ *
        (∫ s in (0 : ℝ)..t, h s * |deriv X s| * Real.exp (-(η / ε ^ 2) * (t - s))) := by rfl

/-- Evaluation of `bootstrapOp` at `t = 0`. -/
theorem bootstrapOp_zero (ε η η₂ : ℝ) (X h : ℝ → ℝ) : bootstrapOp ε η η₂ X h 0 = 2 := by
  simp [bootstrapOp_apply]; norm_num

/-- Locality of `bootstrapOp`: values on `[0, t]` determine `bootstrapOp` at `t ≥ 0`. -/
theorem bootstrapOp_congr_on_Icc {ε η η₂ : ℝ} {X h₁ h₂ : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (heq : ∀ s ∈ Icc 0 t, h₁ s = h₂ s) :
    bootstrapOp ε η η₂ X h₁ t = bootstrapOp ε η η₂ X h₂ t := by
  simp only [bootstrapOp_apply]
  have h1 : (∫ s in (0 : ℝ)..t, h₁ s ^ 2 * Real.exp (-(η / ε ^ 2) * (t - s))) =
      ∫ s in (0 : ℝ)..t, h₂ s ^ 2 * Real.exp (-(η / ε ^ 2) * (t - s)) :=
    intervalIntegral.integral_congr fun s hs ↦ by rw [uIcc_of_le ht] at hs; rw [heq s hs]
  have h2 : (∫ s in (0 : ℝ)..t, h₁ s * |deriv X s| * Real.exp (-(η / ε ^ 2) * (t - s))) =
      ∫ s in (0 : ℝ)..t, h₂ s * |deriv X s| * Real.exp (-(η / ε ^ 2) * (t - s)) :=
    intervalIntegral.integral_congr fun s hs ↦ by rw [uIcc_of_le ht] at hs; rw [heq s hs]
  rw [h1, h2]

/-- Continuity of `bootstrapOp ε η η₂ X h` on `[0, T]` when `X` is `C¹` and `h` is continuous. -/
theorem continuousOn_bootstrapOp_Icc {T : ℝ} (hT : 0 ≤ T) (ε η η₂ : ℝ)
    {X h : ℝ → ℝ} (hX : ContDiff ℝ 1 X) (hh : ContinuousOn h (Icc 0 T)) :
    ContinuousOn (bootstrapOp ε η η₂ X h) (Icc 0 T) := by
  have hdX : Continuous (fun s ↦ |deriv X s|) := continuous_abs.comp (hX.continuous_deriv le_rfl)
  have h1 := continuousOn_integral_mul_exp_sub hT (η / ε ^ 2) (hh.pow 2)
  have h2 := continuousOn_integral_mul_exp_sub hT (η / ε ^ 2) (hh.mul hdX.continuousOn)
  exact ((Continuous.continuousOn (by fun_prop)).add (h1.const_smul ((ε ^ 2)⁻¹ * η₂))).add
    (h2.const_smul (ε⁻¹ * η₂))

/-- Continuous-map lifting of `bootstrapOp` to `C(Icc 0 T, ℝ)`. -/
noncomputable def bootstrapMapIcc {T : ℝ} (hT : 0 ≤ T) (ε η η₂ : ℝ)
    {X : ℝ → ℝ} (hX : ContDiff ℝ 1 X) (h : C(Icc 0 T, ℝ)) : C(Icc 0 T, ℝ) :=
  ⟨fun x ↦ bootstrapOp ε η η₂ X (fun s ↦ h (clampIcc hT s)) x.1,
    (continuousOn_bootstrapOp_Icc hT ε η η₂ hX
      (h.continuous.comp (clampIcc hT).continuous).continuousOn).domRestrict⟩

/-- Pointwise evaluation of `bootstrapMapIcc` in terms of any extension agreeing on `[0, T]`. -/
theorem bootstrapMapIcc_apply_eq {T : ℝ} (hT : 0 ≤ T) (ε η η₂ : ℝ)
    {X : ℝ → ℝ} (hX : ContDiff ℝ 1 X) (h : C(Icc 0 T, ℝ)) {g : ℝ → ℝ}
    (hg : ∀ s : Icc 0 T, g s.1 = h s) (t : Icc 0 T) :
    bootstrapMapIcc hT ε η η₂ hX h t = bootstrapOp ε η η₂ X g t.1 :=
  bootstrapOp_congr_on_Icc t.2.1 fun s hs ↦ by
    rw [clampIcc_eq_self hT ⟨s, ⟨hs.1, hs.2.trans t.2.2⟩⟩, ← hg ⟨s, ⟨hs.1, hs.2.trans t.2.2⟩⟩]

/-- Core two-sided estimate on `bootstrapOp` for continuous functions bounded in `[0, 3]`. -/
theorem bootstrapOp_mem_Icc_one_three {T ε η η₂ L_X : ℝ} (hε : 0 < ε) (hη : 0 < η) (hη₂ : 0 ≤ η₂)
    {X h : ℝ → ℝ} (hX : HasControlledOptimumDrift ε η L_X X) (hsmall : η₂ ≤ η / (9 + 3 * L_X * η))
    (hh_cont : ContinuousOn h (Icc 0 T)) (hh_bd : ∀ s ∈ Icc 0 T, 0 ≤ h s ∧ h s ≤ 3)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    1 ≤ bootstrapOp ε η η₂ X h t ∧ bootstrapOp ε η η₂ X h t ≤ 3 := by
  rcases hasControlledOptimumDrift_iff.mp hX with ⟨hLX_pos, _, hX_c1, hX_int⟩
  have hdX : Continuous (fun s ↦ |deriv X s|) :=
    continuous_abs.comp (hX_c1.continuous_deriv le_rfl)
  have hrate : 0 < η / ε ^ 2 := div_pos hη (sq_pos_of_pos hε)
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hh_t : ContinuousOn h (Icc 0 t) := hh_cont.mono hsub
  have hI1_nn : 0 ≤ ∫ s in (0 : ℝ)..t, h s ^ 2 * Real.exp (-(η / ε ^ 2) * (t - s)) :=
    intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ by positivity
  have hI2_nn : 0 ≤ ∫ s in (0 : ℝ)..t, h s * |deriv X s| * Real.exp (-(η / ε ^ 2) * (t - s)) :=
    intervalIntegral.integral_nonneg ht.1 fun s hs ↦
      mul_nonneg (mul_nonneg (hh_bd s (hsub hs)).1 (abs_nonneg _)) (Real.exp_pos _).le
  constructor
  · rw [bootstrapOp_apply]
    have ht1 : 0 ≤ (ε ^ 2)⁻¹ * η₂ *
        (∫ s in (0 : ℝ)..t, h s ^ 2 * Real.exp (-(η / ε ^ 2) * (t - s))) := by positivity
    have ht2 : 0 ≤ ε⁻¹ * η₂ *
        (∫ s in (0 : ℝ)..t, h s * |deriv X s| * Real.exp (-(η / ε ^ 2) * (t - s))) := by positivity
    linarith [Real.exp_pos (-(η / ε ^ 2) * t)]
  · have hI1_le : (∫ s in (0 : ℝ)..t, h s ^ 2 * Real.exp (-(η / ε ^ 2) * (t - s))) ≤
        9 * (ε ^ 2 / η) := by
      have hm := integral_mul_exp_sub_le (g := fun s ↦ h s ^ 2) (w := fun _ ↦ 1)
        ht.1 (η / ε ^ 2) 9 (hh_t.pow 2) continuousOn_const fun s hs ↦ by
          have hbs := hh_bd s (hsub hs); nlinarith
      simp only [one_mul] at hm
      have hexp := integral_exp_neg_mul_sub_le hrate t; rw [one_div_div] at hexp
      exact hm.trans (mul_le_mul_of_nonneg_left hexp (by norm_num))
    have hI2_le : (∫ s in (0 : ℝ)..t, h s * |deriv X s| * Real.exp (-(η / ε ^ 2) * (t - s))) ≤
        3 * (ε * L_X) :=
      (integral_mul_exp_sub_le (g := fun s ↦ h s * |deriv X s|) (w := fun s ↦ |deriv X s|)
        ht.1 (η / ε ^ 2) 3 (hh_t.mul hdX.continuousOn) hdX.continuousOn fun s hs ↦
          mul_le_mul_of_nonneg_right (hh_bd s (hsub hs)).2 (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (hX_int t ht.1).le (by norm_num))
    have hexp1 : Real.exp (-(η / ε ^ 2) * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrate.le) ht.1)
    have hterm1 : (ε ^ 2)⁻¹ * η₂ *
        (∫ s in (0 : ℝ)..t, h s ^ 2 * Real.exp (-(η / ε ^ 2) * (t - s))) ≤ 9 * η₂ / η :=
      (mul_le_mul_of_nonneg_left hI1_le (by positivity)).trans_eq (by field_simp [hε.ne', hη.ne'])
    have hterm2 : ε⁻¹ * η₂ *
        (∫ s in (0 : ℝ)..t, h s * |deriv X s| * Real.exp (-(η / ε ^ 2) * (t - s))) ≤
          3 * L_X * η₂ :=
      (mul_le_mul_of_nonneg_left hI2_le (by positivity)).trans_eq (by field_simp [hε.ne'])
    have hsum_le : 9 * η₂ / η + 3 * L_X * η₂ ≤ 1 := by
      have hmul := (le_div_iff₀ (by positivity : 0 < 9 + 3 * L_X * η)).mp hsmall
      rw [div_add' _ _ _ hη.ne', div_le_one hη]; linarith
    rw [bootstrapOp_apply]; linarith

/-- Pointwise Lipschitz contraction estimate for `bootstrapOp` on `[-3, 3]` over `[0, T]`. -/
theorem abs_bootstrapOp_sub_le {T ε η η₂ L_X M : ℝ}
    (hε : 0 < ε) (hη : 0 < η) (hη₂ : 0 ≤ η₂) (hM : 0 ≤ M)
    {X h₁ h₂ : ℝ → ℝ} (hX : HasControlledOptimumDrift ε η L_X X)
    (hh₁_cont : ContinuousOn h₁ (Icc 0 T)) (hh₂_cont : ContinuousOn h₂ (Icc 0 T))
    (hh₁_bd : ∀ s ∈ Icc 0 T, |h₁ s| ≤ 3) (hh₂_bd : ∀ s ∈ Icc 0 T, |h₂ s| ≤ 3)
    (hdiff : ∀ s ∈ Icc 0 T, |h₁ s - h₂ s| ≤ M) {t : ℝ} (ht : t ∈ Icc 0 T) :
    |bootstrapOp ε η η₂ X h₁ t - bootstrapOp ε η η₂ X h₂ t| ≤
      (η₂ * (6 + L_X * η) / η) * M := by
  rcases hasControlledOptimumDrift_iff.mp hX with ⟨_, _, hX_c1, hX_int⟩
  have hdX : Continuous (fun s ↦ |deriv X s|) :=
    continuous_abs.comp (hX_c1.continuous_deriv le_rfl)
  have hrate : 0 < η / ε ^ 2 := div_pos hη (sq_pos_of_pos hε)
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hh1_t : ContinuousOn h₁ (Icc 0 t) := hh₁_cont.mono hsub
  have hh2_t : ContinuousOn h₂ (Icc 0 t) := hh₂_cont.mono hsub
  have hsub_eq : bootstrapOp ε η η₂ X h₁ t - bootstrapOp ε η η₂ X h₂ t =
      (ε ^ 2)⁻¹ * η₂ *
        (∫ s in (0 : ℝ)..t, (h₁ s ^ 2 - h₂ s ^ 2) * Real.exp (-(η / ε ^ 2) * (t - s))) +
      ε⁻¹ * η₂ * (∫ s in (0 : ℝ)..t,
        (h₁ s - h₂ s) * |deriv X s| * Real.exp (-(η / ε ^ 2) * (t - s))) := by
    simp only [bootstrapOp_apply]
    have hsq := integral_sub_mul_exp_sub (g₁ := fun s ↦ h₁ s ^ 2) (g₂ := fun s ↦ h₂ s ^ 2)
      ht.1 (η / ε ^ 2) (hh1_t.pow 2) (hh2_t.pow 2)
    have hd : (∫ s in (0 : ℝ)..t, h₁ s * |deriv X s| * Real.exp (-(η / ε ^ 2) * (t - s))) -
        (∫ s in (0 : ℝ)..t, h₂ s * |deriv X s| * Real.exp (-(η / ε ^ 2) * (t - s))) =
        ∫ s in (0 : ℝ)..t, (h₁ s - h₂ s) * |deriv X s| * Real.exp (-(η / ε ^ 2) * (t - s)) :=
      (integral_sub_mul_exp_sub (g₁ := fun s ↦ h₁ s * |deriv X s|)
        (g₂ := fun s ↦ h₂ s * |deriv X s|) ht.1 (η / ε ^ 2)
        (hh1_t.mul hdX.continuousOn) (hh2_t.mul hdX.continuousOn)).trans
          (intervalIntegral.integral_congr fun _ _ ↦ by ring)
    linarith [congrArg (((ε ^ 2)⁻¹ * η₂) * ·) hsq, congrArg ((ε⁻¹ * η₂) * ·) hd]
  have hA : |(∫ s in (0 : ℝ)..t, (h₁ s ^ 2 - h₂ s ^ 2) * Real.exp (-(η / ε ^ 2) * (t - s)))| ≤
      (6 * M) * (ε ^ 2 / η) := by
    have hm := abs_integral_mul_exp_sub_le (g := fun s ↦ h₁ s ^ 2 - h₂ s ^ 2) (w := fun _ ↦ 1)
      ht.1 (η / ε ^ 2) (6 * M) ((hh1_t.pow 2).sub (hh2_t.pow 2)) continuousOn_const fun s hs ↦ by
        have hsT : s ∈ Icc 0 T := hsub hs
        have hsum : |h₁ s + h₂ s| ≤ 6 :=
          (abs_add_le (h₁ s) (h₂ s)).trans (by linarith [hh₁_bd s hsT, hh₂_bd s hsT])
        rw [mul_one, show h₁ s ^ 2 - h₂ s ^ 2 = (h₁ s + h₂ s) * (h₁ s - h₂ s) by ring, abs_mul]
        exact mul_le_mul hsum (hdiff s hsT) (abs_nonneg _) (by norm_num)
    simp only [one_mul] at hm
    have hexp := integral_exp_neg_mul_sub_le hrate t; rw [one_div_div] at hexp
    exact hm.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
  have hB : |(∫ s in (0 : ℝ)..t,
        (h₁ s - h₂ s) * |deriv X s| * Real.exp (-(η / ε ^ 2) * (t - s)))| ≤ M * (ε * L_X) :=
    (abs_integral_mul_exp_sub_le (g := fun s ↦ (h₁ s - h₂ s) * |deriv X s|)
      (w := fun s ↦ |deriv X s|) ht.1 (η / ε ^ 2) M
      ((hh1_t.sub hh2_t).mul hdX.continuousOn) hdX.continuousOn fun s hs ↦ by
        rw [abs_mul, abs_abs]; exact mul_le_mul_of_nonneg_right (hdiff s (hsub hs)) (abs_nonneg _))
      |>.trans (mul_le_mul_of_nonneg_left (hX_int t ht.1).le hM)
  rw [hsub_eq]; refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (ε ^ 2)⁻¹ * η₂),
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ ε⁻¹ * η₂)]
  have h1 : (ε ^ 2)⁻¹ * η₂ *
      |(∫ s in (0 : ℝ)..t, (h₁ s ^ 2 - h₂ s ^ 2) * Real.exp (-(η / ε ^ 2) * (t - s)))| ≤
      (6 * η₂ / η) * M :=
    (mul_le_mul_of_nonneg_left hA (by positivity)).trans_eq (by field_simp [hε.ne', hη.ne'])
  have h2 : ε⁻¹ * η₂ *
      |(∫ s in (0 : ℝ)..t,
        (h₁ s - h₂ s) * |deriv X s| * Real.exp (-(η / ε ^ 2) * (t - s)))| ≤ (η₂ * L_X) * M :=
    (mul_le_mul_of_nonneg_left hB (by positivity)).trans_eq (by field_simp [hε.ne'])
  have hcomb : (6 * η₂ / η) * M + (η₂ * L_X) * M = (η₂ * (6 + L_X * η) / η) * M := by
    field_simp [hη.ne']
  linarith

/-- `bootstrapMapIcc` maps `{h ∈ C([0, T], ℝ) | ∀ s, 0 ≤ h s ∧ h s ≤ 3}` into itself. -/
theorem mapsTo_bootstrapMapIcc {T ε η η₂ L_X : ℝ} (hT : 0 ≤ T)
    (hε : 0 < ε) (hη : 0 < η) (hη₂ : 0 ≤ η₂) {X : ℝ → ℝ}
    (hX : HasControlledOptimumDrift ε η L_X X) (hsmall : η₂ ≤ η / (9 + 3 * L_X * η)) :
    MapsTo (bootstrapMapIcc hT ε η η₂ (hasControlledOptimumDrift_iff.mp hX).2.2.1)
      {h : C(Icc 0 T, ℝ) | ∀ s, 0 ≤ h s ∧ h s ≤ 3}
      {h : C(Icc 0 T, ℝ) | ∀ s, 0 ≤ h s ∧ h s ≤ 3} := by
  intro h hh s; let g : ℝ → ℝ := fun u ↦ h (clampIcc hT u)
  have hg_eq : ∀ u : Icc 0 T, g u.1 = h u := fun u ↦ congrArg h (clampIcc_eq_self hT u)
  have hg_cont : ContinuousOn g (Icc 0 T) :=
    (h.continuous.comp (clampIcc hT).continuous).continuousOn
  rw [bootstrapMapIcc_apply_eq hT ε η η₂ (hasControlledOptimumDrift_iff.mp hX).2.2.1 h hg_eq s]
  have hb := bootstrapOp_mem_Icc_one_three hε hη hη₂ hX hsmall hg_cont
    (fun u hu ↦ by rw [hg_eq ⟨u, hu⟩]; exact hh ⟨u, hu⟩) s.2
  exact ⟨by linarith, hb.2⟩

/-- Strict contraction rate inequality `η₂ * (6 + L_X * η) / η < 1`. -/
private theorem bootstrapContractionRate_lt_one {η η₂ L_X : ℝ}
    (hη : 0 < η) (hη₂ : 0 ≤ η₂) (hLX : 0 < L_X) (hsmall : η₂ ≤ η / (9 + 3 * L_X * η)) :
    η₂ * (6 + L_X * η) / η < 1 := by
  have hmul := (le_div_iff₀ (by positivity : 0 < 9 + 3 * L_X * η)).mp hsmall
  rw [div_lt_one hη]; nlinarith [mul_pos hLX hη]

/-- `bootstrapMapIcc` is a Banach contraction on `{h ∈ C([0, T], ℝ) | ∀ s, 0 ≤ h s ∧ h s ≤ 3}`
with constant `K = η₂ * (6 + L_X * η) / η < 1`. -/
theorem contractingWith_bootstrapMapIcc {T ε η η₂ L_X : ℝ} (hT : 0 ≤ T)
    (hε : 0 < ε) (hη : 0 < η) (hη₂ : 0 ≤ η₂) {X : ℝ → ℝ}
    (hX : HasControlledOptimumDrift ε η L_X X) (hsmall : η₂ ≤ η / (9 + 3 * L_X * η)) :
    ContractingWith
      ⟨η₂ * (6 + L_X * η) / η, by have := (hasControlledOptimumDrift_iff.mp hX).1; positivity⟩
      ((mapsTo_bootstrapMapIcc hT hε hη hη₂ hX hsmall).restrict _ _ _) := by
  have hLX : 0 < L_X := (hasControlledOptimumDrift_iff.mp hX).1
  have hX_c1 : ContDiff ℝ 1 X := (hasControlledOptimumDrift_iff.mp hX).2.2.1
  refine ⟨Subtype.mk_lt_mk.mpr (bootstrapContractionRate_lt_one hη hη₂ hLX hsmall),
    LipschitzWith.of_dist_le_mul fun h₁ h₂ ↦ ?_⟩
  rw [Subtype.dist_eq, Subtype.dist_eq]
  change dist (bootstrapMapIcc hT ε η η₂ hX_c1 h₁.1) (bootstrapMapIcc hT ε η η₂ hX_c1 h₂.1) ≤
    (η₂ * (6 + L_X * η) / η) * dist h₁.1 h₂.1
  rw [ContinuousMap.dist_le (by positivity)]; intro s
  let g₁ : ℝ → ℝ := fun u ↦ h₁.1 (clampIcc hT u)
  let g₂ : ℝ → ℝ := fun u ↦ h₂.1 (clampIcc hT u)
  have hg₁_eq : ∀ u : Icc 0 T, g₁ u.1 = h₁.1 u := fun u ↦ congrArg h₁.1 (clampIcc_eq_self hT u)
  have hg₂_eq : ∀ u : Icc 0 T, g₂ u.1 = h₂.1 u := fun u ↦ congrArg h₂.1 (clampIcc_eq_self hT u)
  rw [Real.dist_eq, bootstrapMapIcc_apply_eq hT ε η η₂ hX_c1 h₁.1 hg₁_eq s,
    bootstrapMapIcc_apply_eq hT ε η η₂ hX_c1 h₂.1 hg₂_eq s]
  exact abs_bootstrapOp_sub_le (h₁ := g₁) (h₂ := g₂) hε hη hη₂ dist_nonneg hX
    (h₁.1.continuous.comp (clampIcc hT).continuous).continuousOn
    (h₂.1.continuous.comp (clampIcc hT).continuous).continuousOn
    (fun u hu ↦ by rw [hg₁_eq ⟨u, hu⟩]; have b := h₁.2 ⟨u, hu⟩; exact abs_le.mpr ⟨by linarith, b.2⟩)
    (fun u hu ↦ by rw [hg₂_eq ⟨u, hu⟩]; have b := h₂.2 ⟨u, hu⟩; exact abs_le.mpr ⟨by linarith, b.2⟩)
    (fun u hu ↦ by
      rw [hg₁_eq ⟨u, hu⟩, hg₂_eq ⟨u, hu⟩, ← Real.dist_eq]
      exact ContinuousMap.dist_apply_le_dist (f := h₁.1) (g := h₂.1) ⟨u, hu⟩) s.2

/-- Finite-horizon uniqueness of fixed points of `bootstrapOp` on `[0, T]` bounded in `[-3, 3]`. -/
theorem bootstrapOp_unique_on_Icc {T ε η η₂ L_X : ℝ} (hε : 0 < ε) (hη : 0 < η) (hη₂ : 0 ≤ η₂)
    {X h₁ h₂ : ℝ → ℝ} (hX : HasControlledOptimumDrift ε η L_X X)
    (hsmall : η₂ ≤ η / (9 + 3 * L_X * η))
    (hh₁_cont : ContinuousOn h₁ (Icc 0 T)) (hh₂_cont : ContinuousOn h₂ (Icc 0 T))
    (hh₁_bd : ∀ s ∈ Icc 0 T, |h₁ s| ≤ 3) (hh₂_bd : ∀ s ∈ Icc 0 T, |h₂ s| ≤ 3)
    (hfp₁ : ∀ t ∈ Icc 0 T, h₁ t = bootstrapOp ε η η₂ X h₁ t)
    (hfp₂ : ∀ t ∈ Icc 0 T, h₂ t = bootstrapOp ε η η₂ X h₂ t) : ∀ t ∈ Icc 0 T, h₁ t = h₂ t := by
  have hLX_pos := (hasControlledOptimumDrift_iff.mp hX).1
  have hK_lt := bootstrapContractionRate_lt_one hη hη₂ hLX_pos hsmall
  let f₁ : C(Icc 0 T, ℝ) := ⟨fun x ↦ h₁ x.1, hh₁_cont.domRestrict⟩
  let f₂ : C(Icc 0 T, ℝ) := ⟨fun x ↦ h₂ x.1, hh₂_cont.domRestrict⟩
  have hdist_le : dist f₁ f₂ ≤ (η₂ * (6 + L_X * η) / η) * dist f₁ f₂ := by
    rw [ContinuousMap.dist_le (mul_nonneg (by positivity) dist_nonneg)]; intro s
    rw [Real.dist_eq]; change |h₁ s.1 - h₂ s.1| ≤ (η₂ * (6 + L_X * η) / η) * dist f₁ f₂
    rw [hfp₁ s.1 s.2, hfp₂ s.1 s.2]
    exact abs_bootstrapOp_sub_le hε hη hη₂ dist_nonneg hX hh₁_cont hh₂_cont hh₁_bd hh₂_bd
      (fun u hu ↦ by
        have hd := ContinuousMap.dist_apply_le_dist (f := f₁) (g := f₂) ⟨u, hu⟩
        rwa [Real.dist_eq] at hd) s.2
  have heq : f₁ = f₂ := dist_eq_zero.mp (by have := dist_nonneg (x := f₁) (y := f₂); nlinarith)
  exact fun t ht ↦ congrArg (fun f : C(Icc 0 T, ℝ) ↦ f ⟨t, ht⟩) heq

/-- Globally coherent high-moment bootstrap envelope `H̄(t)` via Picard iteration. -/
noncomputable def rawBootstrapH2 (ε η η₂ : ℝ) (X : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 0 ≤ t then limUnder atTop (fun n ↦ (bootstrapOp ε η η₂ X)^[n] (fun _ ↦ 2) t) else 2

/-- Unapplied definitional equality for `rawBootstrapH2`. -/
theorem rawBootstrapH2_def :
    rawBootstrapH2 = fun ε η η₂ X t ↦
      if 0 ≤ t then limUnder atTop (fun n ↦ (bootstrapOp ε η η₂ X)^[n] (fun _ ↦ 2) t) else 2 := by
  rfl

/-- Evaluation of `rawBootstrapH2` at `t = 0`. -/
@[simp, grind =]
theorem rawBootstrapH2_zero (ε η η₂ : ℝ) (X : ℝ → ℝ) : rawBootstrapH2 ε η η₂ X 0 = 2 := by
  have hconst : ∀ n : ℕ, (bootstrapOp ε η η₂ X)^[n] (fun _ ↦ 2) 0 = 2 := fun n ↦ by
    cases n with
    | zero => rfl
    | succ m => rw [Function.iterate_succ_apply']; exact bootstrapOp_zero ε η η₂ X _
  simp only [rawBootstrapH2_def, le_rfl, ↓reduceIte, hconst]; exact tendsto_const_nhds.limUnder_eq

private theorem exists_continuousMap_eq_rawBootstrapH2_on_Icc {T ε η η₂ L_X : ℝ} (hT : 0 ≤ T)
    (hε : 0 < ε) (hη : 0 < η) (hη₂ : 0 ≤ η₂) {X : ℝ → ℝ}
    (hX : HasControlledOptimumDrift ε η L_X X) (hsmall : η₂ ≤ η / (9 + 3 * L_X * η)) :
    ∃ h_T : C(Icc 0 T, ℝ), (∀ s, 0 ≤ h_T s ∧ h_T s ≤ 3) ∧
      bootstrapMapIcc hT ε η η₂ (hasControlledOptimumDrift_iff.mp hX).2.2.1 h_T = h_T ∧
      ∀ t : Icc 0 T, rawBootstrapH2 ε η η₂ X t.1 = h_T t := by
  let S : Set C(Icc 0 T, ℝ) := {h | ∀ s, 0 ≤ h s ∧ h s ≤ 3}
  have hS_closed : IsClosed S := by
    rw [show S = ⋂ s : Icc 0 T, (fun h : C(Icc 0 T, ℝ) ↦ h s) ⁻¹' Icc 0 3 by ext; simp [S]]
    exact isClosed_iInter fun s ↦ isClosed_Icc.preimage (continuous_eval_const s)
  let F := bootstrapMapIcc hT ε η η₂ (hasControlledOptimumDrift_iff.mp hX).2.2.1
  let x₀ : C(Icc 0 T, ℝ) := ContinuousMap.const (Icc 0 T) 2
  obtain ⟨h_T, hh_mem, hh_fp, hh_tendsto, _⟩ :=
    ContractingWith.exists_fixedPoint' hS_closed.isComplete
      (mapsTo_bootstrapMapIcc hT hε hη hη₂ hX hsmall)
      (contractingWith_bootstrapMapIcc hT hε hη hη₂ hX hsmall)
      (fun _ ↦ by simp [x₀]; norm_num) (edist_ne_top x₀ (F x₀))
  have hiter_eq : ∀ (n : ℕ) (s : Icc 0 T),
      (F^[n] x₀) s = (bootstrapOp ε η η₂ X)^[n] (fun _ ↦ 2) s.1 := fun n ↦ by
    induction n with
    | zero => exact fun _ ↦ rfl
    | succ m ih =>
      intro s; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact bootstrapMapIcc_apply_eq hT ε η η₂ (hasControlledOptimumDrift_iff.mp hX).2.2.1
        (F^[m] x₀) (fun u ↦ (ih u).symm) s
  refine ⟨h_T, hh_mem, hh_fp, fun t ↦ ?_⟩
  have hev' : Tendsto (fun n ↦ (bootstrapOp ε η η₂ X)^[n] (fun _ ↦ 2) t.1) atTop (𝓝 (h_T t)) :=
    ((continuous_eval_const t).continuousAt.tendsto.comp hh_tendsto).congr fun n ↦ hiter_eq n t
  simp only [rawBootstrapH2_def, t.2.1, ↓reduceIte]; exact hev'.limUnder_eq

/-- Global continuity of `rawBootstrapH2 ε η η₂ X` on `[0, ∞)`. -/
theorem continuousOn_rawBootstrapH2 {ε η η₂ L_X : ℝ} (hε : 0 < ε) (hη : 0 < η) (hη₂ : 0 ≤ η₂)
    {X : ℝ → ℝ} (hX : HasControlledOptimumDrift ε η L_X X)
    (hsmall : η₂ ≤ η / (9 + 3 * L_X * η)) :
    ContinuousOn (rawBootstrapH2 ε η η₂ X) (Ici 0) := by
  intro t ht
  have ht0 : 0 ≤ t := ht
  obtain ⟨h_T, _, _, heq⟩ :=
    exists_continuousMap_eq_rawBootstrapH2_on_Icc (show 0 ≤ t + 1 by linarith) hε hη hη₂ hX hsmall
  have hc_Icc : ContinuousOn (rawBootstrapH2 ε η η₂ X) (Icc 0 (t + 1)) :=
    continuousOn_iff_continuous_domRestrict.mpr (h_T.continuous.congr fun s ↦ (heq s).symm)
  refine (hc_Icc t ⟨ht0, by linarith⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr ?_)
  exact ⟨Iio (t + 1), isOpen_Iio, mem_Iio.mpr (by linarith), fun _ hs ↦ ⟨hs.2, hs.1.le⟩⟩

/-- Fixed-point equation `rawBootstrapH2 ε η η₂ X t = bootstrapOp ε η η₂ X (rawBootstrapH2 ...) t`
for all `t ≥ 0`. -/
theorem rawBootstrapH2_eq_bootstrapOp {ε η η₂ L_X : ℝ} (hε : 0 < ε) (hη : 0 < η) (hη₂ : 0 ≤ η₂)
    {X : ℝ → ℝ} (hX : HasControlledOptimumDrift ε η L_X X)
    (hsmall : η₂ ≤ η / (9 + 3 * L_X * η)) {t : ℝ} (ht : 0 ≤ t) :
    rawBootstrapH2 ε η η₂ X t = bootstrapOp ε η η₂ X (rawBootstrapH2 ε η η₂ X) t := by
  obtain ⟨h_T, _, hfp, heq⟩ :=
    exists_continuousMap_eq_rawBootstrapH2_on_Icc ht hε hη hη₂ hX hsmall
  rw [heq ⟨t, ⟨ht, le_rfl⟩⟩, ← hfp]
  exact bootstrapMapIcc_apply_eq ht ε η η₂ (hasControlledOptimumDrift_iff.mp hX).2.2.1
    h_T (fun u ↦ heq u) ⟨t, ⟨ht, le_rfl⟩⟩

/-- Two-sided global envelope bound `1 ≤ rawBootstrapH2 ε η η₂ X t ≤ 3` for all `t ≥ 0`. -/
theorem rawBootstrapH2_mem_Icc {ε η η₂ L_X : ℝ} (hε : 0 < ε) (hη : 0 < η) (hη₂ : 0 ≤ η₂)
    {X : ℝ → ℝ} (hX : HasControlledOptimumDrift ε η L_X X)
    (hsmall : η₂ ≤ η / (9 + 3 * L_X * η)) {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ rawBootstrapH2 ε η η₂ X t ∧ rawBootstrapH2 ε η η₂ X t ≤ 3 := by
  obtain ⟨h_T, hh_mem, _, heq⟩ :=
    exists_continuousMap_eq_rawBootstrapH2_on_Icc ht hε hη hη₂ hX hsmall
  rw [rawBootstrapH2_eq_bootstrapOp hε hη hη₂ hX hsmall ht]
  exact bootstrapOp_mem_Icc_one_three hε hη hη₂ hX hsmall
    ((continuousOn_rawBootstrapH2 hε hη hη₂ hX hsmall).mono Icc_subset_Ici_self)
    (fun s hs ↦ by rw [heq ⟨s, hs⟩]; exact hh_mem ⟨s, hs⟩) ⟨ht, le_rfl⟩

/-- High-moment Volterra integral inequality satisfied by `rawBootstrapH2` on `[0, ∞)`. -/
theorem rawBootstrapH2_ge_integral_bound {ε η η₂ L_X : ℝ} (hε : 0 < ε) (hη : 0 < η) (hη₂ : 0 ≤ η₂)
    {X : ℝ → ℝ} (hX : HasControlledOptimumDrift ε η L_X X)
    (hsmall : η₂ ≤ η / (9 + 3 * L_X * η)) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-(η / ε ^ 2) * t) +
      (ε ^ 2)⁻¹ * η₂ *
        (∫ s in (0 : ℝ)..t,
          rawBootstrapH2 ε η η₂ X s ^ 2 * Real.exp (-(η / ε ^ 2) * (t - s))) +
      ε⁻¹ * η₂ *
        (∫ s in (0 : ℝ)..t,
          rawBootstrapH2 ε η η₂ X s * |deriv X s| * Real.exp (-(η / ε ^ 2) * (t - s))) ≤
      rawBootstrapH2 ε η η₂ X t := by
  have hfp := rawBootstrapH2_eq_bootstrapOp hε hη hη₂ hX hsmall ht
  rw [bootstrapOp_apply] at hfp; linarith

/-! ### 2. Second-Moment Auxiliary Envelope `rawBootstrapH1` -/

/-- Second-moment bootstrap envelope `H_{1,ε}(t)`. -/
noncomputable def rawBootstrapH1 (ε η r_L δ : ℝ) (H₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-(η / ε ^ 2) * t) + ε ^ (1 - δ) * (1 / 4) * ((r_L / (2 * ε ^ 2)) *
    ∫ s in (0 : ℝ)..t, H₂ s ^ 2 * Real.exp (-(r_L / (2 * ε ^ 2)) * (t - s)))

/-- Unapplied definitional equality for `rawBootstrapH1`. -/
theorem rawBootstrapH1_def :
    rawBootstrapH1 = fun ε η r_L δ H₂ t ↦
      Real.exp (-(η / ε ^ 2) * t) + ε ^ (1 - δ) * (1 / 4) * ((r_L / (2 * ε ^ 2)) *
        ∫ s in (0 : ℝ)..t, H₂ s ^ 2 * Real.exp (-(r_L / (2 * ε ^ 2)) * (t - s))) := by rfl

/-- Pointwise evaluation of `rawBootstrapH1`. -/
@[simp, grind =]
theorem rawBootstrapH1_apply (ε η r_L δ : ℝ) (H₂ : ℝ → ℝ) (t : ℝ) :
    rawBootstrapH1 ε η r_L δ H₂ t =
      Real.exp (-(η / ε ^ 2) * t) + ε ^ (1 - δ) * (1 / 4) * ((r_L / (2 * ε ^ 2)) *
        ∫ s in (0 : ℝ)..t, H₂ s ^ 2 * Real.exp (-(r_L / (2 * ε ^ 2)) * (t - s))) := by rfl

/-- Evaluation of `rawBootstrapH1` at `t = 0`. -/
theorem rawBootstrapH1_zero (ε η r_L δ : ℝ) (H₂ : ℝ → ℝ) : rawBootstrapH1 ε η r_L δ H₂ 0 = 1 := by
  simp [rawBootstrapH1_apply]

/-- Equivalence between `rawBootstrapH1` and the rescaled `z = (r_L / (2 * ε ^ 2)) * (t - s)`
integral representation. -/
theorem rawBootstrapH1_eq_change_of_vars {ε η r_L δ : ℝ}
    (hε : 0 < ε) (hrL : 0 < r_L) (H₂ : ℝ → ℝ) (t : ℝ) :
    rawBootstrapH1 ε η r_L δ H₂ t = Real.exp (-(η / ε ^ 2) * t) + ε ^ (1 - δ) * (1 / 4) *
      ∫ z in (0 : ℝ)..(r_L / (2 * ε ^ 2) * t),
        H₂ (t - 2 * ε ^ 2 * z / r_L) ^ 2 * Real.exp (-z) := by
  rw [rawBootstrapH1_apply]; congr 2
  let a : ℝ := r_L / (2 * ε ^ 2)
  have ha_pos : 0 < a := div_pos hrL (mul_pos two_pos (sq_pos_of_pos hε))
  have hmul := intervalIntegral.integral_comp_mul_left
    (f := fun z ↦ H₂ (t - 2 * ε ^ 2 * z / r_L) ^ 2 * Real.exp (-z)) (a := 0) (b := t) ha_pos.ne'
  rw [mul_zero, smul_eq_mul] at hmul
  have h1 : a * ∫ x in (0 : ℝ)..t,
      H₂ (t - 2 * ε ^ 2 * (a * x) / r_L) ^ 2 * Real.exp (-(a * x)) =
      ∫ z in (0 : ℝ)..(a * t), H₂ (t - 2 * ε ^ 2 * z / r_L) ^ 2 * Real.exp (-z) := by
    rw [hmul, ← mul_assoc, mul_inv_cancel₀ ha_pos.ne', one_mul]
  rw [← h1]; congr 1
  have hcongr : (∫ x in (0 : ℝ)..t,
      H₂ (t - 2 * ε ^ 2 * (a * x) / r_L) ^ 2 * Real.exp (-(a * x))) =
      ∫ x in (0 : ℝ)..t, H₂ (t - x) ^ 2 * Real.exp (-a * (t - (t - x))) :=
    intervalIntegral.integral_congr fun x _ ↦ by
      rw [show 2 * ε ^ 2 * (a * x) / r_L = x by dsimp [a]; field_simp [hrL.ne', hε.ne']]
      congr 2; ring
  rw [hcongr]
  have hsub := intervalIntegral.integral_comp_sub_left
    (f := fun s ↦ H₂ s ^ 2 * Real.exp (-a * (t - s))) (a := 0) (b := t) t
  rw [sub_self, sub_zero] at hsub; exact hsub.symm

/-- Continuity of `rawBootstrapH1 ε η r_L δ H₂` on `[0, ∞)` when `H₂` is continuous on `[0, ∞)`. -/
theorem continuousOn_rawBootstrapH1 (ε η r_L δ : ℝ) {H₂ : ℝ → ℝ} (hH₂ : ContinuousOn H₂ (Ici 0)) :
    ContinuousOn (rawBootstrapH1 ε η r_L δ H₂) (Ici 0) := by
  intro t ht; have ht0 : 0 ≤ t := ht
  have hconv := continuousOn_integral_mul_exp_sub (show 0 ≤ t + 1 by linarith) (r_L / (2 * ε ^ 2))
    ((hH₂.mono Icc_subset_Ici_self).pow 2)
  have hc : ContinuousOn (rawBootstrapH1 ε η r_L δ H₂) (Icc 0 (t + 1)) :=
    (Continuous.continuousOn (by fun_prop)).add
      ((hconv.const_smul (r_L / (2 * ε ^ 2))).const_smul (ε ^ (1 - δ) * (1 / 4)))
  refine (hc t ⟨ht0, by linarith⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr ?_)
  exact ⟨Iio (t + 1), isOpen_Iio, mem_Iio.mpr (by linarith), fun _ hs ↦ ⟨hs.2, hs.1.le⟩⟩

/-- Nonnegativity of `rawBootstrapH1` for `0 < ε`, `0 ≤ r_L`, and `0 ≤ t`. -/
theorem rawBootstrapH1_nonneg {ε η r_L δ t : ℝ}
    (hε : 0 < ε) (hrL : 0 ≤ r_L) (ht : 0 ≤ t) (H₂ : ℝ → ℝ) :
    0 ≤ rawBootstrapH1 ε η r_L δ H₂ t := by
  rw [rawBootstrapH1_apply]
  have hrpow : 0 ≤ ε ^ (1 - δ) := (Real.rpow_pos_of_pos hε (1 - δ)).le
  have hint : 0 ≤ ∫ s in (0 : ℝ)..t, H₂ s ^ 2 * Real.exp (-(r_L / (2 * ε ^ 2)) * (t - s)) :=
    intervalIntegral.integral_nonneg ht fun _ _ ↦ by positivity
  positivity

/-- Lower bound comparing `rawBootstrapH1` with the `r_L / (2 * ε ^ 2)` initial decay rate when
`η ≤ r_L / 2`. -/
theorem exp_add_integral_le_rawBootstrapH1 {ε η r_L δ t : ℝ}
    (hη_le : η ≤ r_L / 2) (ht : 0 ≤ t) (H₂ : ℝ → ℝ) :
    Real.exp (-(r_L / (2 * ε ^ 2)) * t) + ε ^ (1 - δ) * (1 / 4) * ((r_L / (2 * ε ^ 2)) *
      ∫ s in (0 : ℝ)..t, H₂ s ^ 2 * Real.exp (-(r_L / (2 * ε ^ 2)) * (t - s))) ≤
      rawBootstrapH1 ε η r_L δ H₂ t := by
  rw [rawBootstrapH1_apply]
  suffices h : Real.exp (-(r_L / (2 * ε ^ 2)) * t) ≤ Real.exp (-(η / ε ^ 2) * t) by linarith
  refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ?_) ht)
  rw [show r_L / (2 * ε ^ 2) = (r_L / 2) / ε ^ 2 by ring]
  exact div_le_div_of_nonneg_right hη_le (sq_nonneg ε)

/-- Upper bound `rawBootstrapH1 ε η r_L δ H₂ t ≤ exp (-(η / ε ^ 2) * t) + (9 / 4) * ε ^ (1 - δ)`
when `0 ≤ H₂ s ≤ 3` on `[0, t]`. -/
theorem rawBootstrapH1_le_exp_add {ε r_L t : ℝ} (η δ : ℝ)
    (hε : 0 < ε) (hrL : 0 < r_L) (ht : 0 ≤ t) {H₂ : ℝ → ℝ}
    (hH₂_cont : ContinuousOn H₂ (Icc 0 t)) (hH₂_bd : ∀ s ∈ Icc 0 t, 0 ≤ H₂ s ∧ H₂ s ≤ 3) :
    rawBootstrapH1 ε η r_L δ H₂ t ≤ Real.exp (-(η / ε ^ 2) * t) + (9 / 4) * ε ^ (1 - δ) := by
  rw [rawBootstrapH1_apply]
  have ha_pos : 0 < r_L / (2 * ε ^ 2) := div_pos hrL (mul_pos two_pos (sq_pos_of_pos hε))
  have hm := integral_mul_exp_sub_le (g := fun s ↦ H₂ s ^ 2) (w := fun _ ↦ 1)
    ht (r_L / (2 * ε ^ 2)) 9 (hH₂_cont.pow 2) continuousOn_const fun s hs ↦ by
      have hb := hH₂_bd s hs; nlinarith
  simp only [one_mul] at hm
  have hprod : (r_L / (2 * ε ^ 2)) *
      (∫ s in (0 : ℝ)..t, H₂ s ^ 2 * Real.exp (-(r_L / (2 * ε ^ 2)) * (t - s))) ≤ 9 :=
    (mul_le_mul_of_nonneg_left
      (hm.trans (mul_le_mul_of_nonneg_left (integral_exp_neg_mul_sub_le ha_pos t) (by norm_num)))
      ha_pos.le).trans_eq (by field_simp [ha_pos.ne'])
  have hrpow_nn : 0 ≤ ε ^ (1 - δ) * (1 / 4) :=
    mul_nonneg (Real.rpow_pos_of_pos hε (1 - δ)).le (by norm_num)
  linarith [mul_le_mul_of_nonneg_left hprod hrpow_nn]

/-- Large-time bound `rawBootstrapH1 ε η r_L δ H₂ t ≤ 3 * ε ^ (1 - δ)` once the initial transient
satisfies `Real.exp (-(η / ε ^ 2) * t) ≤ (3 / 4) * ε ^ (1 - δ)`. -/
theorem rawBootstrapH1_le_three_mul_rpow_of_exp_le {ε η r_L δ t : ℝ}
    (hε : 0 < ε) (hrL : 0 < r_L) (ht : 0 ≤ t) {H₂ : ℝ → ℝ}
    (hH₂_cont : ContinuousOn H₂ (Icc 0 t)) (hH₂_bd : ∀ s ∈ Icc 0 t, 0 ≤ H₂ s ∧ H₂ s ≤ 3)
    (hlarge : Real.exp (-(η / ε ^ 2) * t) ≤ (3 / 4) * ε ^ (1 - δ)) :
    rawBootstrapH1 ε η r_L δ H₂ t ≤ 3 * ε ^ (1 - δ) := by
  linarith [rawBootstrapH1_le_exp_add η δ hε hrL ht hH₂_cont hH₂_bd]

/-- Pointwise bootstrap dominance `1 + rawBootstrapH1 ... (rawBootstrapH2 ...) t ≤ rawBootstrapH2`
for all `t ≥ 0` whenever `η ≤ r_L / 2` and `(r_L / 8) * ε ^ (1 - δ) ≤ η₂`. -/
theorem one_add_rawBootstrapH1_le_rawBootstrapH2 {ε η η₂ r_L δ L_X : ℝ}
    (hε : 0 < ε) (hη : 0 < η) (hrL : 0 < r_L) (hη_le : η ≤ r_L / 2)
    (hcoeff : (r_L / 8) * ε ^ (1 - δ) ≤ η₂) {X : ℝ → ℝ} (hX : HasControlledOptimumDrift ε η L_X X)
    (hsmall : η₂ ≤ η / (9 + 3 * L_X * η)) {t : ℝ} (ht : 0 ≤ t) :
    1 + rawBootstrapH1 ε η r_L δ (rawBootstrapH2 ε η η₂ X) t ≤ rawBootstrapH2 ε η η₂ X t := by
  have hη₂ : 0 ≤ η₂ := le_trans
    (mul_nonneg (by positivity) (Real.rpow_pos_of_pos hε _).le) hcoeff
  let H₂ := rawBootstrapH2 ε η η₂ X
  have hH₂_cont : ContinuousOn H₂ (Icc 0 t) :=
    (continuousOn_rawBootstrapH2 hε hη hη₂ hX hsmall).mono Icc_subset_Ici_self
  have hfp : H₂ t = bootstrapOp ε η η₂ X H₂ t :=
    rawBootstrapH2_eq_bootstrapOp hε hη hη₂ hX hsmall ht
  change 1 + rawBootstrapH1 ε η r_L δ H₂ t ≤ H₂ t
  rw [hfp, bootstrapOp_apply, rawBootstrapH1_apply]
  have hI2_nn : 0 ≤ ε⁻¹ * η₂ *
      (∫ s in (0 : ℝ)..t, H₂ s * |deriv X s| * Real.exp (-(η / ε ^ 2) * (t - s))) := by
    refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg ht fun s hs ↦ ?_)
    have hb := (rawBootstrapH2_mem_Icc hε hη hη₂ hX hsmall hs.1).1
    exact mul_nonneg (mul_nonneg (by linarith) (abs_nonneg _)) (Real.exp_pos _).le
  have hint_rL : IntervalIntegrable
      (fun s ↦ H₂ s ^ 2 * Real.exp (-(r_L / (2 * ε ^ 2)) * (t - s))) volume 0 t :=
    intervalIntegrable_mul_exp_sub ht (r_L / (2 * ε ^ 2)) (hH₂_cont.pow 2)
  have hint_η : IntervalIntegrable
      (fun s ↦ H₂ s ^ 2 * Real.exp (-(η / ε ^ 2) * (t - s))) volume 0 t :=
    intervalIntegrable_mul_exp_sub ht (η / ε ^ 2) (hH₂_cont.pow 2)
  have hmono := intervalIntegral.integral_mono_on ht hint_rL hint_η fun s hs ↦ by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
    have hdiv : η / ε ^ 2 ≤ r_L / (2 * ε ^ 2) := by
      rw [show r_L / (2 * ε ^ 2) = (r_L / 2) / ε ^ 2 by ring]
      exact div_le_div_of_nonneg_right hη_le (sq_nonneg ε)
    exact mul_le_mul_of_nonneg_right (neg_le_neg hdiv) (sub_nonneg.mpr hs.2)
  have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, H₂ s ^ 2 * Real.exp (-(r_L / (2 * ε ^ 2)) * (t - s)) :=
    intervalIntegral.integral_nonneg ht fun _ _ ↦ by positivity
  have hpre_le : ε ^ (1 - δ) * (1 / 4) * (r_L / (2 * ε ^ 2)) ≤ (ε ^ 2)⁻¹ * η₂ := by
    rw [show ε ^ (1 - δ) * (1 / 4) * (r_L / (2 * ε ^ 2)) =
      (ε ^ 2)⁻¹ * ((r_L / 8) * ε ^ (1 - δ)) by field_simp [hε.ne']; ring]
    exact mul_le_mul_of_nonneg_left hcoeff (inv_nonneg.mpr (sq_nonneg ε))
  have hcmp : ε ^ (1 - δ) * (1 / 4) * ((r_L / (2 * ε ^ 2)) *
        ∫ s in (0 : ℝ)..t, H₂ s ^ 2 * Real.exp (-(r_L / (2 * ε ^ 2)) * (t - s))) ≤
      (ε ^ 2)⁻¹ * η₂ * ∫ s in (0 : ℝ)..t, H₂ s ^ 2 * Real.exp (-(η / ε ^ 2) * (t - s)) := by
    rw [← mul_assoc]; exact mul_le_mul hpre_le hmono hint_nn (by positivity)
  linarith

/-! ### 3. Mean-Trait Tracking `N_1 = M_{ε,1} - Z̄_ε` and `H_{1,ε}` Exponential Convolution -/

private theorem sub_mul_deriv_sub_ge_of_lt {L A₀ : ℝ} {m : ℝ → ℝ → ℝ}
    (hreg : HasMortalityRegularity m) (hconv : IsMortalityLocallyConvex L A₀ m)
    {t : ℝ} (ht : 0 ≤ t) {x y : ℝ} (hlt : x < y) (hx : x ∈ Ioo (-L) L) (hy : y ∈ Ioo (-L) L) :
    A₀ * (y - x) ^ 2 ≤ (y - x) * (deriv (fun w ↦ m w t) y - deriv (fun w ↦ m w t) x) := by
  have hC3t : ContDiff ℝ 3 (fun w ↦ m w t) := (hasMortalityRegularity_iff.mp hreg).1 t ht
  have hm''_ge := (isMortalityLocallyConvex_iff.mp hconv).2.2.2 t ht
  have hdiff1 : Differentiable ℝ (fun w ↦ deriv (fun u ↦ m u t) w) := by
    simpa [iteratedDeriv_one] using hC3t.differentiable_iteratedDeriv 1 (by norm_num)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun w ↦ deriv (fun u ↦ m u t) w)
    (fun w ↦ iteratedDeriv 2 (fun u ↦ m u t) w) hlt hdiff1.continuous.continuousOn
    (fun w _ ↦ (hdiff1 w).hasDerivAt.congr_deriv
      (by rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]))
  have hge : A₀ ≤ (deriv (fun u ↦ m u t) y - deriv (fun u ↦ m u t) x) / (y - x) := by
    rw [← hslope]; exact hm''_ge c ⟨hx.1.trans hc.1, hc.2.trans hy.2⟩
  have hmul := (le_div_iff₀ (sub_pos.mpr hlt)).mp hge; nlinarith

private theorem sub_mul_deriv_sub_ge {L A₀ : ℝ} {m : ℝ → ℝ → ℝ}
    (hreg : HasMortalityRegularity m) (hconv : IsMortalityLocallyConvex L A₀ m)
    {t : ℝ} (ht : 0 ≤ t) {x y : ℝ} (hx : x ∈ Ioo (-L) L) (hy : y ∈ Ioo (-L) L) :
    A₀ * (x - y) ^ 2 ≤ (x - y) * (deriv (fun w ↦ m w t) x - deriv (fun w ↦ m w t) y) := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · linarith [sub_mul_deriv_sub_ge_of_lt hreg hconv ht hlt hx hy]
  · simp
  · exact sub_mul_deriv_sub_ge_of_lt hreg hconv ht hgt hy hx

/-- Dissipative Duhamel tracking bound for `M₁ - Z` on `[0, T]` when `Z` solves
`IsApproxMeanTrait m X (M₁ 0) Z` and both `M₁ t - X t` and `Z t - X t` remain in `(-L, L)`. -/
theorem mean_sub_approxMeanTrait_le_on_Icc {T L A₀ : ℝ} (hT : 0 ≤ T)
    {m : ℝ → ℝ → ℝ} {X M₁ Z Ftilde₁ : ℝ → ℝ}
    (hreg : HasMortalityRegularity m) (hconv : IsMortalityLocallyConvex L A₀ m)
    (hZ : IsApproxMeanTrait m X (M₁ 0) Z) (hM₁_cont : ContinuousOn M₁ (Icc 0 T))
    (hlag_Z : ∀ t ∈ Icc 0 T, |Z t - X t| < L) (hlag_M : ∀ t ∈ Icc 0 T, |M₁ t - X t| < L)
    (hF_cont : ContinuousOn Ftilde₁ (Icc 0 T))
    (hM₁_deriv : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt M₁ (-deriv (fun x ↦ m x t) (M₁ t - X t) - Ftilde₁ t) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    |M₁ t - Z t| ≤ ∫ s in (0 : ℝ)..t, |Ftilde₁ s| * Real.exp (-A₀ * (t - s)) := by
  have hA₀_pos : 0 < A₀ := (isMortalityLocallyConvex_iff.mp hconv).2.1
  rcases isApproxMeanTrait_iff.mp hZ with ⟨hZ0, hZ_cont, hZ_deriv⟩
  let D : ℝ → ℝ := fun s ↦ M₁ s - Z s
  have hD0 : D 0 = 0 := by dsimp [D]; rw [hZ0, sub_self]
  have hD_cont : ContinuousOn D (Icc 0 T) := hM₁_cont.sub (hZ_cont.mono Icc_subset_Ici_self)
  have hsmooth : ∀ ζ > 0, Real.sqrt ((D t) ^ 2 + ζ ^ 2) ≤
      ζ + ∫ s in (0 : ℝ)..t, |Ftilde₁ s| * Real.exp (-A₀ * (t - s)) := by
    intro ζ hζ; let v : ℝ → ℝ := fun s ↦ Real.sqrt ((D s) ^ 2 + ζ ^ 2)
    have hv_pos : ∀ s, 0 < v s := fun s ↦ Real.sqrt_pos.mpr (by positivity)
    have hv_cont : ContinuousOn v (Icc 0 T) :=
      Real.continuous_sqrt.comp_continuousOn ((hD_cont.pow 2).add continuousOn_const)
    let D' : ℝ → ℝ := fun s ↦
      -(deriv (fun w ↦ m w s) (M₁ s - X s) - deriv (fun w ↦ m w s) (Z s - X s)) - Ftilde₁ s
    let v' : ℝ → ℝ := fun s ↦ D s * D' s / v s
    have hv_deriv : ∀ s ∈ Ico 0 T, HasDerivWithinAt v (v' s) (Ici 0) s := fun s hs ↦ by
      have hDs : HasDerivWithinAt D (D' s) (Ici 0) s :=
        ((hM₁_deriv s hs).sub (hZ_deriv s hs.1)).congr_deriv (by dsimp [D']; ring)
      have hsq : HasDerivWithinAt (fun u ↦ (D u) ^ 2 + ζ ^ 2) (2 * D s * D' s) (Ici 0) s :=
        ((hDs.pow 2).add_const (ζ ^ 2)).congr_deriv (by ring)
      refine ((Real.hasDerivAt_sqrt (by positivity)).comp_hasDerivWithinAt s hsq).congr_deriv ?_
      dsimp [v', v]; have hvne : Real.sqrt ((D s) ^ 2 + ζ ^ 2) ≠ 0 := (hv_pos s).ne'
      field_simp [hvne]
    have hv_ineq : ∀ s ∈ Ico 0 T, v' s + A₀ * v s ≤ |Ftilde₁ s| + A₀ * ζ := by
      intro s hs; have hsIcc : s ∈ Icc 0 T := ⟨hs.1, hs.2.le⟩
      have hm_mono := sub_mul_deriv_sub_ge hreg hconv hs.1
        (abs_lt.mp (hlag_M s hsIcc)) (abs_lt.mp (hlag_Z s hsIcc))
      rw [show (M₁ s - X s) - (Z s - X s) = D s by dsimp [D]; ring] at hm_mono
      have hvs_pos : 0 < v s := hv_pos s
      have hD_le_v : |D s| ≤ v s := by
        rw [← Real.sqrt_sq_eq_abs (D s)]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ζ])
      have hζ_le_v : ζ ≤ v s := by
        rw [← Real.sqrt_sq hζ.le]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (D s)])
      have hnum : D s * D' s + A₀ * (v s) ^ 2 ≤ (|Ftilde₁ s| + A₀ * ζ) * v s := by
        have h1 : D s * D' s =
            -D s * (deriv (fun w ↦ m w s) (M₁ s - X s) - deriv (fun w ↦ m w s) (Z s - X s)) +
              (-D s * Ftilde₁ s) := by dsimp [D']; ring
        have hF_prod : -D s * Ftilde₁ s ≤ |D s| * |Ftilde₁ s| :=
          (le_abs_self _).trans_eq (by rw [abs_mul, abs_neg])
        have h2 : |D s| * |Ftilde₁ s| ≤ |Ftilde₁ s| * v s := by
          rw [mul_comm |D s|]; exact mul_le_mul_of_nonneg_left hD_le_v (abs_nonneg _)
        have h3 : A₀ * ζ ^ 2 ≤ A₀ * ζ * v s := by
          have : ζ ^ 2 ≤ ζ * v s := by rw [sq]; exact mul_le_mul_of_nonneg_left hζ_le_v hζ.le
          nlinarith
        rw [Real.sq_sqrt (by positivity), h1, add_mul]; linarith
      dsimp [v']; have hdiv := (div_le_iff₀ hvs_pos).mpr hnum
      have hrew : (D s * D' s + A₀ * (v s) ^ 2) / v s = D s * D' s / v s + A₀ * v s := by
        field_simp [hvs_pos.ne']
      linarith
    have hb_cont : ContinuousOn (fun s ↦ |Ftilde₁ s| + A₀ * ζ) (Icc 0 T) :=
      (continuous_abs.comp_continuousOn hF_cont).add continuousOn_const
    have hduh := le_duhamel_const_of_hasDerivWithinAt_Ici hT hv_cont hb_cont hv_deriv hv_ineq ht
    have hv0 : v 0 = ζ := by dsimp [v]; rw [hD0, sq, mul_zero, zero_add, Real.sqrt_sq hζ.le]
    rw [hv0] at hduh
    have hintF : IntervalIntegrable
        (fun s ↦ |Ftilde₁ s| * Real.exp (-A₀ * (t - s))) volume 0 t :=
      intervalIntegrable_mul_exp_sub ht.1 A₀
        ((continuous_abs.comp_continuousOn hF_cont).mono (Icc_subset_Icc_right ht.2))
    have hintC : IntervalIntegrable (fun s ↦ (A₀ * ζ) * Real.exp (-A₀ * (t - s))) volume 0 t :=
      Continuous.intervalIntegrable (by fun_prop) 0 t
    have hsplit : (∫ s in (0 : ℝ)..t, (|Ftilde₁ s| + A₀ * ζ) * Real.exp (-A₀ * (t - s))) =
        (∫ s in (0 : ℝ)..t, |Ftilde₁ s| * Real.exp (-A₀ * (t - s))) +
          (A₀ * ζ) * ∫ s in (0 : ℝ)..t, Real.exp (-A₀ * (t - s)) := by
      simp_rw [add_mul]
      rw [intervalIntegral.integral_add hintF hintC, intervalIntegral.integral_const_mul]
    have hident : ζ * Real.exp (-A₀ * t) +
        (A₀ * ζ) * (∫ s in (0 : ℝ)..t, Real.exp (-A₀ * (t - s))) = ζ := by
      rw [integral_exp_neg_mul_sub_eq hA₀_pos.ne' t]; field_simp [hA₀_pos.ne']; ring
    linarith
  by_contra hlt; push Not at hlt
  let gap : ℝ := |D t| - ∫ s in (0 : ℝ)..t, |Ftilde₁ s| * Real.exp (-A₀ * (t - s))
  have hgap_pos : 0 < gap := sub_pos.mpr hlt
  have hsm := hsmooth (gap / 2) (half_pos hgap_pos)
  have hlhs : |D t| ≤ Real.sqrt ((D t) ^ 2 + (gap / 2) ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs (D t)]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (gap / 2)])
  dsimp [gap] at hsm hgap_pos; linarith

/-- Exponential convolution bound for `rawBootstrapH1`. -/
theorem integral_rawBootstrapH1_mul_exp_le {ε η r_L δ A₀ t : ℝ}
    (hε : 0 < ε) (hη : 0 < η) (hrL : 0 < r_L) (hA₀ : 0 < A₀) (ht : 0 ≤ t) {H₂ : ℝ → ℝ}
    (hH₂_cont : ContinuousOn H₂ (Icc 0 t)) (hH₂_bd : ∀ s ∈ Icc 0 t, 0 ≤ H₂ s ∧ H₂ s ≤ 3) :
    (∫ s in (0 : ℝ)..t, rawBootstrapH1 ε η r_L δ H₂ s * Real.exp (-A₀ * (t - s))) ≤
      ε ^ 2 / η + (9 / (4 * A₀)) * ε ^ (1 - δ) := by
  have hH₁_cont : ContinuousOn (rawBootstrapH1 ε η r_L δ H₂) (Icc 0 t) :=
    (Continuous.continuousOn (by fun_prop)).add (((continuousOn_integral_mul_exp_sub ht
      (r_L / (2 * ε ^ 2)) (hH₂_cont.pow 2)).const_smul (r_L / (2 * ε ^ 2))).const_smul
        (ε ^ (1 - δ) * (1 / 4)))
  have hint_lhs : IntervalIntegrable
      (fun s ↦ rawBootstrapH1 ε η r_L δ H₂ s * Real.exp (-A₀ * (t - s))) volume 0 t :=
    intervalIntegrable_mul_exp_sub ht A₀ hH₁_cont
  have hint_rhs1 : IntervalIntegrable (fun s ↦ Real.exp (-(η / ε ^ 2) * s)) volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) 0 t
  have hint_rhs2 : IntervalIntegrable
      (fun s ↦ ((9 / 4) * ε ^ (1 - δ)) * Real.exp (-A₀ * (t - s))) volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) 0 t
  have hm := intervalIntegral.integral_mono_on ht hint_lhs (hint_rhs1.add hint_rhs2) fun s hs ↦ by
    have hsub : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc_right hs.2
    have h1 := rawBootstrapH1_le_exp_add η δ hε hrL hs.1 (hH₂_cont.mono hsub)
      (fun u hu ↦ hH₂_bd u (hsub hu))
    have hexp_le1 : Real.exp (-A₀ * (t - s)) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hA₀.le) (sub_nonneg.mpr hs.2))
    have ht1 : Real.exp (-(η / ε ^ 2) * s) * Real.exp (-A₀ * (t - s)) ≤
        Real.exp (-(η / ε ^ 2) * s) := mul_le_of_le_one_right (Real.exp_pos _).le hexp_le1
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-A₀ * (t - s))).le
    rw [add_mul] at hmul; linarith
  rw [intervalIntegral.integral_add hint_rhs1 hint_rhs2,
    intervalIntegral.integral_const_mul] at hm
  have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (f := fun s ↦ -(ε ^ 2 / η) * Real.exp (-(η / ε ^ 2) * s))
    (f' := fun s ↦ Real.exp (-(η / ε ^ 2) * s)) (fun s _ ↦ by
      have hlin : HasDerivAt (fun x ↦ -(η / ε ^ 2) * x) (-(η / ε ^ 2)) s := by
        simpa using (hasDerivAt_id s).const_mul (-(η / ε ^ 2))
      exact (((Real.hasDerivAt_exp _).comp s hlin).const_mul (-(ε ^ 2 / η))).congr_deriv
        (by field_simp [hη.ne', hε.ne'])) hint_rhs1
  have hI1 : (∫ s in (0 : ℝ)..t, Real.exp (-(η / ε ^ 2) * s)) ≤ ε ^ 2 / η := by
    rw [hftc1, mul_zero, Real.exp_zero, mul_one]
    linarith [show 0 ≤ (ε ^ 2 / η) * Real.exp (-(η / ε ^ 2) * t) by positivity]
  have h2 : ((9 / 4) * ε ^ (1 - δ)) * (∫ s in (0 : ℝ)..t, Real.exp (-A₀ * (t - s))) ≤
      (9 / (4 * A₀)) * ε ^ (1 - δ) :=
    (mul_le_mul_of_nonneg_left (integral_exp_neg_mul_sub_le hA₀ t)
      (mul_nonneg (by norm_num) (Real.rpow_pos_of_pos hε _).le)).trans_eq (by field_simp [hA₀.ne'])
  linarith

/-! ### 4. Exit-Time Continuation Principle (`T_ε = ∞`) -/

/-- Abstract exit-time bootstrap continuation principle on `[0, ∞)`: if `P_lt` holds at `0`,
implies `P_le`, is relatively open on `[0, ∞)` while `P_le` is relatively closed on `[0, ∞)`, and
assuming `P_le` on `[0, T]` upgrades to `P_lt` on `[0, T]` for every `T > 0`, then `P_lt` holds
globally on `[0, ∞)`. -/
theorem global_of_strict_bootstrap_on_Icc {P_le P_lt : ℝ → Prop}
    (h0 : P_lt 0) (hle : ∀ t ≥ 0, P_lt t → P_le t)
    (hopen : IsOpen {t : Ici (0 : ℝ) | P_lt t.1}) (hclosed : IsClosed {t : Ici (0 : ℝ) | P_le t.1})
    (hboot : ∀ T > 0, (∀ t ∈ Icc 0 T, P_le t) → ∀ t ∈ Icc 0 T, P_lt t) : ∀ t ≥ 0, P_lt t := by
  obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp hopen
  obtain ⟨F, hF_closed, hF_eq⟩ := isClosed_induced_iff.mp hclosed
  have hmem_U : ∀ {s : ℝ} (hs : 0 ≤ s), P_lt s ↔ s ∈ U := fun {s} hs ↦ by
    simpa using (Set.ext_iff.mp hU_eq ⟨s, hs⟩).symm
  have hmem_F : ∀ {s : ℝ} (hs : 0 ≤ s), P_le s ↔ s ∈ F := fun {s} hs ↦ by
    simpa using (Set.ext_iff.mp hF_eq ⟨s, hs⟩).symm
  intro T₀ hT₀; rcases eq_or_lt_of_le hT₀ with rfl | hT₀_pos
  · exact h0
  · let S : Set ℝ := {t ∈ Icc 0 T₀ | ∀ s ∈ Icc 0 t, P_le s}
    have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, hT₀_pos.le⟩, fun s hs ↦ by
      rw [le_antisymm hs.2 hs.1]; exact hle 0 le_rfl h0⟩
    have hS_bdd : BddAbove S := ⟨T₀, fun _ ht ↦ ht.1.2⟩
    let t_star : ℝ := sSup S
    have ht_ge : 0 ≤ t_star := le_csSup hS_bdd h0S
    have ht_le : t_star ≤ T₀ := csSup_le ⟨0, h0S⟩ fun _ ht ↦ ht.1.2
    have ht_all_le : ∀ s ∈ Icc 0 t_star, P_le s := by
      intro s hs; rcases eq_or_lt_of_le hs.2 with heq_s | hslt
      · by_cases hpos : 0 < s
        · have h_tendsto :
              Tendsto (fun n : ℕ ↦ max 0 (s - 1 / ((n : ℝ) + 1))) atTop (𝓝 s) := by
            have h1 : Tendsto (fun n : ℕ ↦ s - 1 / ((n : ℝ) + 1)) atTop (𝓝 (s - 0)) :=
              tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
            rw [sub_zero] at h1
            simpa [max_eq_right hs.1] using (tendsto_const_nhds (x := (0 : ℝ))).max h1
          refine (hmem_F hs.1).mpr (hF_closed.mem_of_tendsto h_tendsto
            (Eventually.of_forall fun n ↦ ?_))
          have hlt_s : max 0 (s - 1 / ((n : ℝ) + 1)) < t_star := by
            rw [← heq_s]; exact max_lt hpos (sub_lt_self s (by positivity))
          obtain ⟨u, huS, hgt⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ hlt_s
          have hnn : 0 ≤ max 0 (s - 1 / ((n : ℝ) + 1)) := le_max_left 0 _
          exact (hmem_F hnn).mp (huS.2 _ ⟨hnn, hgt.le⟩)
        · rw [le_antisymm (not_lt.mp hpos) hs.1]; exact hle 0 le_rfl h0
      · obtain ⟨u, huS, hsu⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ hslt; exact huS.2 s ⟨hs.1, hsu.le⟩
    have ht_lt_prop : ∀ s ∈ Icc 0 t_star, P_lt s := by
      rcases eq_or_lt_of_le ht_ge with hzero | hpos
      · intro s hs; rw [le_antisymm (hs.2.trans hzero.symm.le) hs.1]; exact h0
      · exact hboot t_star hpos ht_all_le
    rcases eq_or_lt_of_le ht_le with heq | hlt_T₀
    · rw [← heq]; exact ht_lt_prop t_star ⟨ht_ge, le_rfl⟩
    · exfalso
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU_open t_star
        ((hmem_U ht_ge).mp (ht_lt_prop t_star ⟨ht_ge, le_rfl⟩))
      let t₁ : ℝ := min T₀ (t_star + δ / 2)
      have ht₁_gt : t_star < t₁ := lt_min hlt_T₀ (by linarith)
      have ht₁_S : t₁ ∈ S := by
        refine ⟨⟨ht_ge.trans ht₁_gt.le, min_le_left _ _⟩, fun s hs ↦ ?_⟩
        by_cases hle_star : s ≤ t_star
        · exact ht_all_le s ⟨hs.1, hle_star⟩
        · push Not at hle_star
          have hdist : dist s t_star < δ := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hle_star)]
            linarith [hs.2.trans (min_le_right _ _)]
          exact hle s hs.1 ((hmem_U hs.1).mpr (hball hdist))
      linarith [le_csSup hS_bdd ht₁_S]

/-- Ergonomic specialization of `global_of_strict_bootstrap_on_Icc` to a continuous real-valued
bootstrap functional `Φ` on `[0, ∞)`. -/
theorem global_of_continuousOn_strict_bootstrap {Φ : ℝ → ℝ}
    (hΦ : ContinuousOn Φ (Ici 0)) (h0 : Φ 0 < 0)
    (hboot : ∀ T > 0, (∀ t ∈ Icc 0 T, Φ t ≤ 0) → ∀ t ∈ Icc 0 T, Φ t < 0) : ∀ t ≥ 0, Φ t < 0 := by
  have hcont_sub : Continuous (fun x : Ici (0 : ℝ) ↦ Φ x.1) :=
    continuousOn_iff_continuous_domRestrict.mp hΦ
  exact global_of_strict_bootstrap_on_Icc (P_le := fun t ↦ Φ t ≤ 0) (P_lt := fun t ↦ Φ t < 0)
    h0 (fun _ _ h ↦ h.le) (isOpen_Iio.preimage hcont_sub) (isClosed_Iic.preimage hcont_sub) hboot

end Papers.arxiv_2501_07379
