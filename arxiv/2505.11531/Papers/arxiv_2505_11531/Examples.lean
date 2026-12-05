/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Precup, Andrei Stan, Wei-Shih Du,
   "Control of semilinear differential equations with moving singularities", arXiv:2505.11531
   (v1), https://arxiv.org/abs/2505.11531v1, DOI: https://doi.org/10.3390/fractalfract9040198.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_11531.Controllability

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Analytical Examples and Sharpness Counterexamples

This module formalizes the three explicit analytical models in Precup, Stan, and Du
(`arXiv:2505.11531v1`):

1. **Example A** (Section 1): `f(t, x, λ) = x / (λ - t)`, `θ(λ) = λ`, `u₀(λ) = 1 / λ`, which
   satisfies `(h1)`–`(h2)` with unique solution `u_λ(t) = 1 / (λ - t)`, yet fails integrability on
   `[0, λ)` (and hence violates `(h3)`).
2. **Remark 1.1**: `f(t, x, λ) = 1 / (λ (λ - t)^{1/λ + 1})`, `θ(λ) = λ`,
   `u₀(λ) = λ^{-1/λ}`, which satisfies `(h1)`–`(h2)` with `u_λ(t) = (λ - t)^{-1/λ}` for `λ > 1`
   and `φ(λ) = (1 / (λ - 1)) λ^{(2λ - 1)/λ} → +∞` as `λ → 1⁺`, proving that `(h1)`–`(h2)` alone
   do not guarantee finiteness or continuity of `φ` on `(0, ∞)`.
3. **Example B** (Section 3): `f(t, x, λ) = x / (a (λ - t))` (`a > 1`), `θ(λ) = λ`,
   `u₀(λ) = λ^{-1/a}`, which jointly satisfies `(h1)`–`(h3)` with `u_λ(t) = (λ - t)^{-1/a}`,
   `φ(λ) = (a / (a - 1)) λ^{(a - 1)/a}`, and exact control parameter `λ* = 2^{3/2}` for `a = 3`,
   `p = 3` bracketed by `λ̲ = 1` and `λ̄ = 4`.

## Main declarations

* `Papers.arxiv_2505_11531.exampleAF`, `Papers.arxiv_2505_11531.exampleATheta`,
  `Papers.arxiv_2505_11531.exampleAU0`: data of Example A, with
  `exampleA_movingSingularityHyp`, `exampleA_sol_eq`, `exampleA_not_integrableOn`, and
  `exampleA_not_subcriticalSingularityHyp`.
* `Papers.arxiv_2505_11531.remark1F`, `Papers.arxiv_2505_11531.remark1Theta`,
  `Papers.arxiv_2505_11531.remark1U0`: data of Remark 1.1, with
  `remark1_movingSingularityHyp`, `remark1_sol_eq`, `remark1_controlFunctional_eq`, and
  `remark1_tendsto_atTop`.
* `Papers.arxiv_2505_11531.exampleBF`, `Papers.arxiv_2505_11531.exampleBTheta`,
  `Papers.arxiv_2505_11531.exampleBU0`: data of Example B, with
  `exampleB_movingSingularityHyp`, `exampleB_subcriticalSingularityHyp`, `exampleB_sol_eq`,
  `exampleB_controlFunctional_eq`, and `exampleB_numerical_exact_control`.

## Source correspondence (`main.tex`)

* Example A: `exampleAF`, `exampleA_movingSingularityHyp`, `exampleA_sol_eq`,
  `exampleA_not_integrableOn`, `exampleA_not_subcriticalSingularityHyp`.
* Remark 1.1: `remark1F`, `remark1_movingSingularityHyp`, `remark1_sol_eq`,
  `remark1_controlFunctional_eq`, `remark1_tendsto_atTop`.
* Example B: `exampleBF`, `exampleB_movingSingularityHyp`,
  `exampleB_subcriticalSingularityHyp`, `exampleB_sol_eq`, `exampleB_controlFunctional_eq`,
  `exampleB_numerical_exact_control`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_11531

open Filter MeasureTheory Metric Set Topology

/-! ### Exact Power-Singularity Integral Helper -/

section PowerIntegralHelper

private lemma setIntegral_rpow_sub_Ico_zero {b α : ℝ} (hb : 0 < b) (hα1 : α < 1) :
    ∫ s in Ico 0 b, (b - s) ^ (-α) = b ^ (1 - α) / (1 - α) := by
  let g : ℝ → ℝ := fun s ↦ (b - s) ^ (-α)
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  let u : ℕ → ℝ := fun n ↦ b - b / ((n : ℝ) + 2)
  have hu_gt : ∀ n : ℕ, 0 < u n := by
    intro n
    have hdiv : b / ((n : ℝ) + 2) < b := div_lt_self hb (by linarith)
    dsimp [u]
    linarith
  have hu_lt : ∀ n : ℕ, u n < b := by
    intro n
    have : 0 < b / ((n : ℝ) + 2) := by positivity
    dsimp [u]
    linarith
  have hu_tendsto : Tendsto u atTop (𝓝 b) := by
    have hdiv : Tendsto (fun n : ℕ ↦ b / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [u] using tendsto_const_nhds.sub hdiv
  have hbound_int : ∀ n : ℕ, ∫ s in (0 : ℝ)..(u n), ‖g s‖ ≤ b ^ (1 - α) / (1 - α) := by
    intro n
    have hle : 0 ≤ u n := (hu_gt n).le
    have hcongr : ∫ s in (0 : ℝ)..(u n), ‖g s‖ = ∫ s in (0 : ℝ)..(u n), (b - s) ^ (-α) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hle] at hs
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith [hs.2, hu_lt n]) _)]
    rw [hcongr]
    have hderiv : ∀ s ∈ uIcc 0 (u n),
        HasDerivAt (fun x ↦ -((b - x) ^ (1 - α) / (1 - α))) ((b - s) ^ (-α)) s := by
      intro s hs
      rw [uIcc_of_le hle] at hs
      have hbs : 0 < b - s := by linarith [hs.2, hu_lt n]
      have hd1 : HasDerivAt (fun x ↦ b - x) (-1) s := by
        have h := (hasDerivAt_const s b).sub (hasDerivAt_id s)
        rw [zero_sub] at h
        exact h
      have hd2 : HasDerivAt (fun x ↦ (b - x) ^ (1 - α))
          ((1 - α) * (b - s) ^ (1 - α - 1) * (-1)) s :=
        (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hbs))).comp s hd1
      have hd3 := (hd2.div_const (1 - α)).neg
      convert hd3 using 1
      have hexp : 1 - α - 1 = -α := by ring
      rw [hexp]
      field_simp [ne_of_gt h1α]
    have hint : IntervalIntegrable (fun s ↦ (b - s) ^ (-α)) volume 0 (u n) := by
      have hc : ContinuousOn (fun s ↦ (b - s) ^ (-α)) (Icc 0 (u n)) :=
        ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun s hs ↦
          Or.inl (ne_of_gt (by linarith [hs.2, hu_lt n]))
      exact hc.intervalIntegrable_of_Icc hle
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, sub_zero]
    have hnn : 0 ≤ (b - u n) ^ (1 - α) / (1 - α) :=
      div_nonneg (Real.rpow_nonneg (sub_pos.mpr (hu_lt n)).le _) h1α.le
    linarith
  have hint_Ioc : IntegrableOn g (Ioc 0 b) :=
    integrableOn_Ioc_of_intervalIntegral_norm_bounded (I := b ^ (1 - α) / (1 - α))
      (a := fun _ ↦ 0) (b := u) (a₀ := 0) (b₀ := b)
      (fun n ↦ by
        have hc : ContinuousOn g (Icc 0 (u n)) :=
          ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun s hs ↦
            Or.inl (ne_of_gt (by linarith [hs.2, hu_lt n]))
        exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      tendsto_const_nhds hu_tendsto
      (Eventually.of_forall fun n ↦ by
        rw [← intervalIntegral.integral_of_le (hu_gt n).le]
        exact hbound_int n)
  have hlim_ind :
      Tendsto (fun n ↦ ∫ s in Ioc 0 b, (Ioc 0 (u n)).indicator g s)
        atTop (𝓝 (∫ s in Ioc 0 b, g s)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ ‖g s‖)
      (Eventually.of_forall fun n ↦ hint_Ioc.aestronglyMeasurable.indicator measurableSet_Ioc)
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun s ↦ norm_indicator_le_norm_self _ _)
      hint_Ioc.norm ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton b)] with s hsb hs
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      ((tendsto_order.mp hu_tendsto).1 s (lt_of_le_of_ne hs.2 hsb))
    refine tendsto_atTop_of_eventually_const (i₀ := M) fun n hn ↦ ?_
    rw [indicator_of_mem (show s ∈ Ioc 0 (u n) from ⟨hs.1, (hM n hn).le⟩)]
  have hlim1 : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..(u n), g s) atTop (𝓝 (∫ s in Ioc 0 b, g s)) := by
    refine hlim_ind.congr fun n ↦ ?_
    rw [setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (Ioc_subset_Ioc_right (hu_lt n).le),
      ← intervalIntegral.integral_of_le (hu_gt n).le]
  have hlim2 : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..(u n), g s) atTop (𝓝 (b ^ (1 - α) / (1 - α))) := by
    have heval : ∀ n : ℕ, ∫ s in (0 : ℝ)..(u n), g s =
        b ^ (1 - α) / (1 - α) - (b - u n) ^ (1 - α) / (1 - α) := by
      intro n
      have hle : 0 ≤ u n := (hu_gt n).le
      have hderiv : ∀ s ∈ uIcc 0 (u n),
          HasDerivAt (fun x ↦ -((b - x) ^ (1 - α) / (1 - α))) (g s) s := by
        intro s hs
        rw [uIcc_of_le hle] at hs
        have hbs : 0 < b - s := by linarith [hs.2, hu_lt n]
        have hd1 : HasDerivAt (fun x ↦ b - x) (-1) s := by
          have h := (hasDerivAt_const s b).sub (hasDerivAt_id s)
          rw [zero_sub] at h
          exact h
        have hd2 : HasDerivAt (fun x ↦ (b - x) ^ (1 - α))
            ((1 - α) * (b - s) ^ (1 - α - 1) * (-1)) s :=
          (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hbs))).comp s hd1
        have hd3 := (hd2.div_const (1 - α)).neg
        convert hd3 using 1
        dsimp [g]
        have hexp : 1 - α - 1 = -α := by ring
        rw [hexp]
        field_simp [ne_of_gt h1α]
      have hint : IntervalIntegrable g volume 0 (u n) := by
        have hc : ContinuousOn g (Icc 0 (u n)) :=
          ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun s hs ↦
            Or.inl (ne_of_gt (by linarith [hs.2, hu_lt n]))
        exact hc.intervalIntegrable_of_Icc hle
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, sub_zero]
      ring
    simp_rw [heval]
    have hbu_tendsto : Tendsto (fun n ↦ b - u n) atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := b)).sub hu_tendsto
      rwa [sub_self] at h
    have hrpow_tendsto : Tendsto (fun n ↦ (b - u n) ^ (1 - α)) atTop (𝓝 0) := by
      have hc : ContinuousAt (fun x : ℝ ↦ x ^ (1 - α)) 0 :=
        (Real.continuous_rpow_const h1α.le).continuousAt
      have h := hc.tendsto.comp hbu_tendsto
      rwa [Function.comp_def, Real.zero_rpow (ne_of_gt h1α)] at h
    have hdiv_tendsto : Tendsto (fun n ↦ (b - u n) ^ (1 - α) / (1 - α)) atTop (𝓝 0) := by
      have h := hrpow_tendsto.div_const (1 - α)
      rwa [zero_div] at h
    have hfin := (tendsto_const_nhds (x := b ^ (1 - α) / (1 - α))).sub hdiv_tendsto
    rwa [sub_zero] at hfin
  rw [integral_Ico_eq_integral_Ioc]
  exact tendsto_nhds_unique hlim1 hlim2

end PowerIntegralHelper

/-! ### Example A (Section 1) -/

/-- Right-hand side `f(t, x, λ) = x / (λ - t)` of Example A. -/
noncomputable def exampleAF (t x lam : ℝ) : ℝ :=
  x / (lam - t)

/-- Moving singularity `θ(λ) = λ` of Example A. -/
def exampleATheta (lam : ℝ) : ℝ :=
  lam

/-- Initial datum `u₀(λ) = 1 / λ` of Example A. -/
noncomputable def exampleAU0 (lam : ℝ) : ℝ :=
  1 / lam

/-- Example A satisfies standing hypotheses `(h1)`–`(h2)` with `L(λ, ε) = 1 / ε`. -/
theorem exampleA_movingSingularityHyp :
    MovingSingularityHyp exampleAF exampleATheta exampleAU0 := by
  refine ⟨fun _ hlam ↦ hlam, continuousOn_id, ?_, ?_, fun _ ε ↦ 1 / ε, ?_, ?_⟩
  · exact continuousOn_const.div continuousOn_id fun _ h ↦ ne_of_gt h
  · dsimp [exampleAF, exampleATheta]
    refine ContinuousOn.div
      ((continuous_fst.comp continuous_snd).continuousOn)
      (ContinuousOn.sub ((continuous_snd.comp continuous_snd).continuousOn) continuousOn_fst)
      fun p hp ↦ ne_of_gt (sub_pos.mpr hp.2.2)
  · intro _ _
    exact continuousOn_const
  · intro lam ε _ hε _ t ht x y
    have hsub : ε ≤ lam - t := by dsimp [exampleATheta] at ht; linarith [ht.2]
    have hpos : 0 < lam - t := lt_of_lt_of_le hε hsub
    dsimp [exampleAF]
    rw [← sub_div, abs_div, abs_of_pos hpos, div_eq_inv_mul, one_div]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hε hsub) (abs_nonneg _)

/-- Unique solution `u_λ(t) = 1 / (λ - t)` on `[0, λ)` for Example A. -/
theorem exampleA_sol_eq {lam t : ℝ} (hlam : 0 < lam) (ht : t ∈ Ico 0 lam) :
    singularIVPSol exampleAF exampleATheta exampleAU0 lam t = 1 / (lam - t) := by
  have hsol : IsSingularIVPSol exampleAF exampleATheta exampleAU0 lam (fun s ↦ 1 / (lam - s)) := by
    refine ⟨by simp [exampleAU0], fun s hs ↦ ?_⟩
    have hslam : lam - s ≠ 0 := ne_of_gt (sub_pos.mpr hs.2)
    have hd1 : HasDerivAt (fun r ↦ lam - r) (-1) s := by
      have h := (hasDerivAt_const s lam).sub (hasDerivAt_id s)
      rw [zero_sub] at h
      exact h
    have hd2 := hd1.inv hslam
    have heq : exampleAF s (1 / (lam - s)) lam = -(-1) / (lam - s) ^ 2 := by
      dsimp [exampleAF]
      field_simp [hslam]
    rw [heq]
    have h1div : (fun r : ℝ ↦ 1 / (lam - r)) = (fun r : ℝ ↦ (lam - r)⁻¹) := by
      ext r; exact one_div _
    rw [h1div]
    exact hd2.hasDerivWithinAt
  exact (eqOn_singularIVPSol_of_isSingularIVPSol exampleA_movingSingularityHyp hlam hsol ht).symm

/-- The solution `u_λ(t) = 1 / (λ - t)` of Example A is not integrable on `[0, λ)`. -/
theorem exampleA_not_integrableOn {lam : ℝ} (hlam : 0 < lam) :
    ¬ IntegrableOn (singularIVPSol exampleAF exampleATheta exampleAU0 lam) (Ico 0 lam) := by
  intro hint
  have hint' : IntegrableOn (fun t ↦ 1 / (lam - t)) (Ico 0 lam) :=
    hint.congr_fun (fun t ht ↦ exampleA_sol_eq hlam ht) measurableSet_Ico
  let I₀ : ℝ := ∫ s in Ico 0 lam, 1 / (lam - s)
  let δ : ℝ := lam * Real.exp (-(I₀ + 1))
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_lt : δ < lam := by
    have hI₀_nn : 0 ≤ I₀ := setIntegral_nonneg measurableSet_Ico fun s hs ↦
      one_div_nonneg.mpr (sub_pos.mpr hs.2).le
    have hexp : Real.exp (-(I₀ + 1)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    calc δ = lam * Real.exp (-(I₀ + 1)) := rfl
      _ < lam * 1 := mul_lt_mul_of_pos_left hexp hlam
      _ = lam := mul_one _
  have hsub : Ico 0 (lam - δ) ⊆ Ico 0 lam := Ico_subset_Ico_right (by linarith)
  have hmono : ∫ s in Ico 0 (lam - δ), 1 / (lam - s) ≤ I₀ := by
    refine setIntegral_mono_set hint' ?_ hsub.eventuallySubset
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ico]
    exact Eventually.of_forall fun s hs ↦ one_div_nonneg.mpr (sub_pos.mpr hs.2).le
  have heval : ∫ s in Ico 0 (lam - δ), 1 / (lam - s) = I₀ + 1 := by
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    have hderiv : ∀ s ∈ uIcc 0 (lam - δ),
        HasDerivAt (fun x ↦ -Real.log (lam - x)) (1 / (lam - s)) s := by
      intro s hs
      rw [uIcc_of_le (by linarith)] at hs
      have hslam : lam - s ≠ 0 := ne_of_gt (by linarith [hs.2])
      have hd1 : HasDerivAt (fun x ↦ lam - x) (-1) s := by
        have h := (hasDerivAt_const s lam).sub (hasDerivAt_id s)
        rw [zero_sub] at h
        exact h
      have hd2 : HasDerivAt (fun x ↦ Real.log (lam - x)) ((lam - s)⁻¹ * (-1)) s :=
        (Real.hasDerivAt_log hslam).comp s hd1
      convert hd2.neg using 1
      field_simp [hslam]
    have hint_sub : IntervalIntegrable (fun s ↦ 1 / (lam - s)) volume 0 (lam - δ) := by
      have hc : ContinuousOn (fun s ↦ 1 / (lam - s)) (Icc 0 (lam - δ)) :=
        continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun s hs ↦
          ne_of_gt (by linarith [hs.2])
      exact hc.intervalIntegrable_of_Icc (by linarith)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_sub, sub_zero]
    have hsub_lam : lam - (lam - δ) = δ := by ring
    rw [hsub_lam]
    have hlog : -Real.log δ - -Real.log lam = Real.log (lam / δ) := by
      rw [Real.log_div (ne_of_gt hlam) (ne_of_gt hδ_pos)]
      ring
    rw [hlog]
    have hdiv : lam / δ = Real.exp (I₀ + 1) := by
      dsimp [δ]
      rw [Real.exp_neg, div_mul_eq_div_div, div_self (ne_of_gt hlam), one_div, inv_inv]
    rw [hdiv, Real.log_exp]
  linarith

/-- Example A violates the subcritical growth condition `(h3)` (Theorem 2.5 sharpness). -/
theorem exampleA_not_subcriticalSingularityHyp :
    ¬ SubcriticalSingularityHyp exampleAF exampleATheta := by
  intro hh3
  exact exampleA_not_integrableOn zero_lt_one
    (integrableOn_singularIVPSol exampleA_movingSingularityHyp hh3 zero_lt_one)

/-! ### Remark 1.1: Blow-Up Counterexample Without `(h3)` -/

/-- Right-hand side `f(t, x, λ) = 1 / (λ (λ - t)^{1/λ + 1})` of Remark 1.1. -/
noncomputable def remark1F (t _x lam : ℝ) : ℝ :=
  1 / (lam * (lam - t) ^ (1 / lam + 1))

/-- Moving singularity `θ(λ) = λ` of Remark 1.1. -/
def remark1Theta (lam : ℝ) : ℝ :=
  lam

/-- Initial datum `u₀(λ) = λ^{-1/λ}` of Remark 1.1. -/
noncomputable def remark1U0 (lam : ℝ) : ℝ :=
  lam ^ (-(1 / lam))

/-- Remark 1.1 satisfies `(h1)`–`(h2)` with `L(λ, ε) = 0`. -/
theorem remark1_movingSingularityHyp :
    MovingSingularityHyp remark1F remark1Theta remark1U0 := by
  refine ⟨fun _ hlam ↦ hlam, continuousOn_id, ?_, ?_, fun _ _ ↦ 0, fun _ _ ↦ continuousOn_const, ?_⟩
  · refine ContinuousOn.rpow continuousOn_id (continuousOn_const.div continuousOn_id
      fun _ h ↦ ne_of_gt h).neg fun _ h ↦ Or.inl (ne_of_gt h)
  · dsimp [remark1F, remark1Theta]
    refine ContinuousOn.div continuousOn_const ?_ fun p hp ↦
      ne_of_gt (mul_pos hp.1 (Real.rpow_pos_of_pos (sub_pos.mpr hp.2.2) _))
    refine ContinuousOn.mul ((continuous_snd.comp continuous_snd).continuousOn) ?_
    refine ContinuousOn.rpow
      (ContinuousOn.sub ((continuous_snd.comp continuous_snd).continuousOn) continuousOn_fst)
      (ContinuousOn.add
        (ContinuousOn.div continuousOn_const ((continuous_snd.comp continuous_snd).continuousOn)
          fun p (hp : 0 < p.2.2 ∧ _) ↦ ne_of_gt hp.1)
        continuousOn_const)
      fun p hp ↦ Or.inl (ne_of_gt (sub_pos.mpr hp.2.2))
  · intro _ _ _ _ _ _ _ x y
    simp [remark1F]

/-- Unique solution `u_λ(t) = (λ - t)^{-1/λ}` on `[0, λ)` for Remark 1.1. -/
theorem remark1_sol_eq {lam t : ℝ} (hlam : 0 < lam) (ht : t ∈ Ico 0 lam) :
    singularIVPSol remark1F remark1Theta remark1U0 lam t = (lam - t) ^ (-(1 / lam)) := by
  have hsol : IsSingularIVPSol remark1F remark1Theta remark1U0 lam
      (fun s ↦ (lam - s) ^ (-(1 / lam))) := by
    refine ⟨by simp [remark1U0], fun s hs ↦ ?_⟩
    have hslam : 0 < lam - s := sub_pos.mpr hs.2
    have hd1 : HasDerivAt (fun r ↦ lam - r) (-1) s := by
      have h := (hasDerivAt_const s lam).sub (hasDerivAt_id s)
      rw [zero_sub] at h
      exact h
    have hd2 := (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hslam)) (p := -(1 / lam))).comp s hd1
    have heq : remark1F s ((lam - s) ^ (-(1 / lam))) lam =
        -(1 / lam) * (lam - s) ^ (-(1 / lam) - 1) * (-1) := by
      dsimp [remark1F]
      have hexp : -(1 / lam) - 1 = -(1 / lam + 1) := by ring
      rw [hexp, Real.rpow_neg hslam.le, one_div, mul_inv, mul_comm (lam⁻¹)]
      ring
    rw [heq]
    exact hd2.hasDerivWithinAt
  exact (eqOn_singularIVPSol_of_isSingularIVPSol remark1_movingSingularityHyp hlam hsol ht).symm

/-- Explicit control functional `φ(λ) = (1 / (λ - 1)) λ^{(2λ - 1)/λ}` for `λ > 1` in Remark 1.1
(eq. (1.6)). -/
theorem remark1_controlFunctional_eq {lam : ℝ} (hlam : 1 < lam) :
    controlFunctional remark1F remark1Theta remark1U0 lam =
      (1 / (lam - 1)) * lam ^ ((2 * lam - 1) / lam) := by
  have hlam0 : 0 < lam := lt_trans zero_lt_one hlam
  have hlam1 : 0 < lam - 1 := sub_pos.mpr hlam
  have hα1 : 1 / lam < 1 := (div_lt_one hlam0).mpr hlam
  rw [controlFunctional_def, singularIntegral_def]
  dsimp [remark1Theta]
  rw [setIntegral_congr_fun measurableSet_Ico fun s hs ↦ remark1_sol_eq hlam0 hs,
    setIntegral_rpow_sub_Ico_zero hlam0 hα1]
  have h1α : 1 - 1 / lam = (lam - 1) / lam := by field_simp [ne_of_gt hlam0]
  rw [h1α]
  have hpow : lam * lam ^ ((lam - 1) / lam) = lam ^ ((2 * lam - 1) / lam) := by
    have hexp : (2 * lam - 1) / lam = 1 + (lam - 1) / lam := by field_simp [ne_of_gt hlam0]; ring
    rw [hexp, Real.rpow_add hlam0, Real.rpow_one]
  calc lam ^ ((lam - 1) / lam) / ((lam - 1) / lam)
      = (1 / (lam - 1)) * (lam * lam ^ ((lam - 1) / lam)) := by
          field_simp [ne_of_gt hlam0, ne_of_gt hlam1]
    _ = (1 / (lam - 1)) * lam ^ ((2 * lam - 1) / lam) := by rw [hpow]

/-- Blow-up of `φ(λ)` as `λ → 1⁺` in Remark 1.1 (`lim_{λ → 1⁺} φ(λ) = +∞`). -/
theorem remark1_tendsto_atTop :
    Tendsto (controlFunctional remark1F remark1Theta remark1U0) (𝓝[>] 1) atTop := by
  have heq : controlFunctional remark1F remark1Theta remark1U0 =ᶠ[𝓝[>] 1]
      fun lam : ℝ ↦ (lam - 1)⁻¹ * lam ^ ((2 * lam - 1) / lam) := by
    filter_upwards [self_mem_nhdsWithin] with lam (hlam : 1 < lam)
    rw [remark1_controlFunctional_eq hlam, one_div]
  refine Tendsto.congr' heq.symm ?_
  have hsub : Tendsto (fun lam : ℝ ↦ lam - 1) (𝓝[>] 1) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hid : Tendsto (fun lam : ℝ ↦ lam) (𝓝 1) (𝓝 1) := tendsto_id
      have h1 := (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 1) hid).sub_const (1 : ℝ)
      rwa [sub_self] at h1
    · filter_upwards [self_mem_nhdsWithin] with lam (hlam : 1 < lam)
      simp only [mem_Ioi]
      linarith
  have hinv : Tendsto (fun lam : ℝ ↦ (lam - 1)⁻¹) (𝓝[>] 1) atTop :=
    tendsto_inv_nhdsGT_zero.comp hsub
  have hpow_cont : ContinuousAt (fun lam : ℝ ↦ lam ^ ((2 * lam - 1) / lam)) 1 :=
    ContinuousAt.rpow continuousAt_id
      (((continuousAt_const.mul continuousAt_id).sub continuousAt_const).div continuousAt_id
        one_ne_zero) (Or.inl one_ne_zero)
  have hpow_tendsto : Tendsto (fun lam : ℝ ↦ lam ^ ((2 * lam - 1) / lam)) (𝓝[>] 1) (𝓝 1) := by
    have h1 := hpow_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 1))
    rwa [Real.one_rpow] at h1
  exact Filter.Tendsto.atTop_mul_pos zero_lt_one hinv hpow_tendsto

/-! ### Example B (Section 3) -/

/-- Right-hand side `f(t, x, λ) = x / (a (λ - t))` of Example B. -/
noncomputable def exampleBF (a t x lam : ℝ) : ℝ :=
  x / (a * (lam - t))

/-- Moving singularity `θ(λ) = λ` of Example B. -/
def exampleBTheta (lam : ℝ) : ℝ :=
  lam

/-- Initial datum `u₀(λ) = λ^{-1/a}` of Example B. -/
noncomputable def exampleBU0 (a lam : ℝ) : ℝ :=
  lam ^ (-(1 / a))

/-- Example B satisfies `(h1)`–`(h2)` for every `a > 1`. -/
theorem exampleB_movingSingularityHyp {a : ℝ} (ha : 1 < a) :
    MovingSingularityHyp (exampleBF a) exampleBTheta (exampleBU0 a) := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  refine ⟨fun _ hlam ↦ hlam, continuousOn_id, ?_, ?_, fun _ ε ↦ 1 / (a * ε), ?_, ?_⟩
  · exact ContinuousOn.rpow_const continuousOn_id fun _ h ↦ Or.inl (ne_of_gt h)
  · dsimp [exampleBF, exampleBTheta]
    refine ContinuousOn.div
      ((continuous_fst.comp continuous_snd).continuousOn)
      (ContinuousOn.mul continuousOn_const
        (ContinuousOn.sub ((continuous_snd.comp continuous_snd).continuousOn) continuousOn_fst))
      fun p hp ↦ ne_of_gt (mul_pos ha0 (sub_pos.mpr hp.2.2))
  · intro _ _
    exact continuousOn_const
  · intro lam ε _ hε _ t ht x y
    have hsub : ε ≤ lam - t := by dsimp [exampleBTheta] at ht; linarith [ht.2]
    have hpos : 0 < lam - t := lt_of_lt_of_le hε hsub
    dsimp [exampleBF]
    rw [← sub_div, abs_div, abs_of_pos (mul_pos ha0 hpos), div_eq_inv_mul, one_div]
    exact mul_le_mul_of_nonneg_right
      (inv_anti₀ (mul_pos ha0 hε) (mul_le_mul_of_nonneg_left hsub ha0.le)) (abs_nonneg _)

/-- Example B satisfies `(h3)` (`SubcriticalSingularityHyp`) for every `a > 1`. -/
theorem exampleB_subcriticalSingularityHyp {a : ℝ} (ha : 1 < a) :
    SubcriticalSingularityHyp (exampleBF a) exampleBTheta := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  refine ⟨a, ha, fun _ ↦ 0, fun _ _ ↦ le_rfl, continuousOn_const, fun lam hlam t ht x ↦ ?_⟩
  have ht' : t < lam := ht.2
  dsimp [exampleBF, exampleBTheta]
  rw [abs_div, abs_of_pos (mul_pos ha0 (sub_pos.mpr ht')), add_zero]

/-- Unique solution `u_λ(t) = (λ - t)^{-1/a}` on `[0, λ)` for Example B. -/
theorem exampleB_sol_eq {a lam t : ℝ} (ha : 1 < a) (hlam : 0 < lam) (ht : t ∈ Ico 0 lam) :
    singularIVPSol (exampleBF a) exampleBTheta (exampleBU0 a) lam t = (lam - t) ^ (-(1 / a)) := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  have hsol : IsSingularIVPSol (exampleBF a) exampleBTheta (exampleBU0 a) lam
      (fun s ↦ (lam - s) ^ (-(1 / a))) := by
    refine ⟨by simp [exampleBU0], fun s hs ↦ ?_⟩
    have hslam : 0 < lam - s := sub_pos.mpr hs.2
    have hd1 : HasDerivAt (fun r ↦ lam - r) (-1) s := by
      have h := (hasDerivAt_const s lam).sub (hasDerivAt_id s)
      rw [zero_sub] at h
      exact h
    have hd2 := (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hslam)) (p := -(1 / a))).comp s hd1
    have heq : exampleBF a s ((lam - s) ^ (-(1 / a))) lam =
        -(1 / a) * (lam - s) ^ (-(1 / a) - 1) * (-1) := by
      dsimp [exampleBF]
      have hexp : -(1 / a) - 1 = -(1 / a) + (-1) := by ring
      rw [hexp, Real.rpow_add hslam, Real.rpow_neg_one]
      field_simp [ne_of_gt ha0, ne_of_gt hslam]
    rw [heq]
    exact hd2.hasDerivWithinAt
  exact (eqOn_singularIVPSol_of_isSingularIVPSol
    (exampleB_movingSingularityHyp ha) hlam hsol ht).symm

/-- Explicit control functional `φ(λ) = (a / (a - 1)) λ^{(a - 1)/a}` for `a > 1` and `λ > 0` in
Example B (eq. (3.5)). -/
theorem exampleB_controlFunctional_eq {a lam : ℝ} (ha : 1 < a) (hlam : 0 < lam) :
    controlFunctional (exampleBF a) exampleBTheta (exampleBU0 a) lam =
      (a / (a - 1)) * lam ^ ((a - 1) / a) := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  have ha1 : 0 < a - 1 := sub_pos.mpr ha
  have hα1 : 1 / a < 1 := (div_lt_one ha0).mpr ha
  rw [controlFunctional_def, singularIntegral_def]
  dsimp [exampleBTheta]
  rw [setIntegral_congr_fun measurableSet_Ico fun s hs ↦ exampleB_sol_eq ha hlam hs,
    setIntegral_rpow_sub_Ico_zero hlam hα1]
  have h1α : 1 - 1 / a = (a - 1) / a := by field_simp [ne_of_gt ha0]
  rw [h1α]
  field_simp [ne_of_gt ha0, ne_of_gt ha1]

/-- Exact controllability and sub- and supersolution verification for the numerical study in
Example B (`a = 3`, `p = 3`, `λ̲ = 1`, `λ̄ = 4`, `λ_exact = 2^{3/2}`). -/
theorem exampleB_numerical_exact_control :
    controlFunctional (exampleBF 3) exampleBTheta (exampleBU0 3) 1 < 3 ∧
    3 < controlFunctional (exampleBF 3) exampleBTheta (exampleBU0 3) 4 ∧
    controlFunctional (exampleBF 3) exampleBTheta (exampleBU0 3) (2 ^ ((3 : ℝ) / 2)) = 3 := by
  have ha : (1 : ℝ) < 3 := by norm_num
  have h1 : controlFunctional (exampleBF 3) exampleBTheta (exampleBU0 3) 1 = 3 / 2 := by
    rw [exampleB_controlFunctional_eq ha zero_lt_one]
    norm_num
  have hexact :
      controlFunctional (exampleBF 3) exampleBTheta (exampleBU0 3) (2 ^ ((3 : ℝ) / 2)) = 3 := by
    rw [exampleB_controlFunctional_eq ha (Real.rpow_pos_of_pos zero_lt_two _),
      ← Real.rpow_mul zero_le_two]
    norm_num
  have hlt4 : (2 : ℝ) ^ ((3 : ℝ) / 2) < 4 := by
    have hsq : ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ (2 : ℝ) < (4 : ℝ) ^ (2 : ℝ) := by
      rw [← Real.rpow_mul zero_le_two]
      norm_num
    exact (Real.rpow_lt_rpow_iff (Real.rpow_nonneg zero_le_two _) (by norm_num) zero_lt_two).mp hsq
  have h4 : 3 < controlFunctional (exampleBF 3) exampleBTheta (exampleBU0 3) 4 := by
    calc (3 : ℝ)
        = ((3 : ℝ) / (3 - 1)) * ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ (((3 : ℝ) - 1) / 3) := by
            rw [← Real.rpow_mul zero_le_two]
            norm_num
      _ < ((3 : ℝ) / (3 - 1)) * (4 : ℝ) ^ (((3 : ℝ) - 1) / 3) := by
            nlinarith [Real.rpow_lt_rpow (Real.rpow_nonneg zero_le_two _) hlt4
              (by norm_num : (0 : ℝ) < (3 - 1) / 3)]
      _ = controlFunctional (exampleBF 3) exampleBTheta (exampleBU0 3) 4 :=
            (exampleB_controlFunctional_eq ha (by norm_num)).symm
  exact ⟨by linarith, h4, hexact⟩

end Papers.arxiv_2505_11531
