module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junde Wu, Hao Xu, Yuehong Zhuang, "Analysis
   of a nonlinear free boundary problem modeling the radial growth of two-layer tumors",
   arXiv:2501.04212, https://arxiv.org/abs/2501.04212v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04212.AuxShooting

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Quantitative `ρ → 0⁺` Convergence and General Shooting Radius `shootRadius`

Formalizes quantitative `ρ → 0⁺` convergence of `shellIVP` to `shellSolZero`
(`shellIVP_sub_shellSolZero_bound`, `shellIVP_sub_shellSolZero_le_mul_sq`) and the general
outer shooting radius `shootRadius` with its monotonicity, limit, continuity, and `C¹` implicit
regularity for `arXiv:2501.04212v1` (Wu–Xu–Zhuang).

## Source correspondence

- `main.tex`, Sections 2 and 4.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff NNReal Interval

namespace Papers.arxiv_2501_04212

/-! ### 1. Quantitative `ρ → 0⁺` Convergence of `shellIVP` to `shellSolZero` -/

private lemma monotoneOn_shellSolZero_Icc {f : ℝ → ℝ} {σ₀ σHat T : ℝ}
    (hf : IsConsumptionRate f σ₀) (hHat : σ₀ ≤ σHat) :
    MonotoneOn (shellSolZero f σ₀ σHat) (Icc 0 T) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
    ((continuousOn_shellSolZero hf σHat).mono fun _ h ↦ h.1)
    (((contDiffOn_shellSolZero_Ioi hf σHat).differentiableOn two_ne_zero).mono fun x hx ↦
      (interior_Icc (a := (0 : ℝ)) (b := T) ▸ hx).1) fun x hx ↦ ?_
  rw [interior_Icc] at hx; rw [(hasDerivAt_shellSolZero_pos hf σHat hx.1).deriv,
    shellSolZero_deriv_eq_div_sq hf σHat hx.1]
  refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hx.1.le fun s hs ↦ ?_)
  have hge := hHat.trans (shellSolZero_ge_sigmaHat hf hHat hs.1)
  rw [fExt_eq_of_ge hge]; exact mul_nonneg (sq_nonneg s) (hf.nonneg hge)

private lemma integral_sq_mul_const (a b c : ℝ) :
    ∫ s in a..b, s ^ 2 * c = (b ^ 3 - a ^ 3) / 3 * c := by
  rw [intervalIntegral.integral_mul_const, integral_pow]; ring

private lemma continuousOn_sq_mul_f {f v : ℝ → ℝ} {σ₀ a b : ℝ} (hf : IsConsumptionRate f σ₀)
    (hv : ContinuousOn v (Icc a b)) (hge : ∀ s ∈ Icc a b, σ₀ ≤ v s) :
    ContinuousOn (fun s ↦ s ^ 2 * f (v s)) (Icc a b) :=
  (continuousOn_pow 2).mul (hf.contDiffOn.continuousOn.comp hv hge)

private lemma continuousOn_shellIVP_Icc {f : ℝ → ℝ} {σ₀ σHat ρ S T : ℝ}
    (hf : IsConsumptionRate f σ₀) (hρ : 0 ≤ ρ) :
    ContinuousOn (shellIVP f σ₀ σHat ρ S) (Icc ρ T) :=
  (contDiffOn_shellIVP_Ici hf σHat hρ S).continuousOn.mono Icc_subset_Ici_self

private lemma continuousOn_shellSolZero_Icc {f : ℝ → ℝ} {σ₀ σHat a b : ℝ}
    (hf : IsConsumptionRate f σ₀) (ha : 0 ≤ a) :
    ContinuousOn (shellSolZero f σ₀ σHat) (Icc a b) :=
  (continuousOn_shellSolZero hf σHat).mono fun _ h ↦ ha.trans h.1

private lemma intervalIntegrable_sq_mul_const (a b c : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ s ^ 2 * c) volume a b :=
  ((continuous_pow 2).mul continuous_const).intervalIntegrable a b

private lemma contDiffAt_shellFlow_params {f : ℝ → ℝ} {σ₀ σHat ρ S r : ℝ}
    (hf : IsConsumptionRate f σ₀) (hρ : 0 < ρ) (hr : 0 < r) :
    ContDiffAt ℝ 1 (fun q : ℝ × ℝ × ℝ × ℝ ↦ shellFlow f σ₀ q.1 q.2.1 q.2.2.1 q.2.2.2)
      (σHat, ρ, S, r) :=
  (contDiffOn_shellFlow_params hf).contDiffAt ((isOpen_univ.prod (isOpen_Ioi.prod
    (isOpen_univ.prod isOpen_Ioi))).mem_nhds ⟨mem_univ _, hρ, mem_univ _, hr⟩)

/-- Continuity of `(ρ, S) ↦ shellFlow f σ₀ σHat ρ S r₀` at `(ρ₀, S₀)` when `0 < ρ₀`, `0 < r₀`. -/
theorem continuousAt_shellFlow_pair {f : ℝ → ℝ} {σ₀ σHat ρ₀ S₀ r₀ : ℝ}
    (hf : IsConsumptionRate f σ₀) (hρ₀ : 0 < ρ₀) (hr₀ : 0 < r₀) :
    ContinuousAt (fun p : ℝ × ℝ ↦ shellFlow f σ₀ σHat p.1 p.2 r₀) (ρ₀, S₀) :=
  (contDiffAt_shellFlow_params hf hρ₀ hr₀).continuousAt.comp_of_eq
    ((continuous_const.prodMk (continuous_fst.prodMk
      (continuous_snd.prodMk continuous_const))).continuousAt (x := (ρ₀, S₀))) rfl

private lemma gronwall_Icc_le {H y : ℝ → ℝ} {ρ T A K : ℝ} (hρT : ρ ≤ T) (hA0 : 0 ≤ A)
    (hK0 : 0 ≤ K) (hy_H : ∀ r ∈ Icc ρ T, |y r| ≤ H r) (hH_cont : ContinuousOn H (Icc ρ T))
    (hH_da : ∀ r ∈ Ioo ρ T, HasDerivAt H (K * |y r|) r) (hH_rho : H ρ = A)
    (hH_nn : ∀ r ∈ Icc ρ T, 0 ≤ H r) : ∀ r ∈ Icc ρ T, |y r| ≤ A * Real.exp (K * (T - ρ)) := by
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (δ := A) (K := K) (ε := 0)
    (left_mem_Icc.mpr hρT) hH_cont hH_da (by simp [hH_rho, abs_of_nonneg hA0]) fun r hr ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hH_nn r (Ioo_subset_Icc_self hr)),
        abs_of_nonneg (mul_nonneg hK0 (abs_nonneg _)), add_zero]
      exact mul_le_mul_of_nonneg_left (hy_H r (Ioo_subset_Icc_self hr)) hK0
  intro r hr; have h1 := hgr r hr
  rw [Real.norm_eq_abs, abs_of_nonneg (hH_nn r hr), gronwallBound_ε0,
    abs_of_nonneg (sub_nonneg.mpr hr.1)] at h1
  exact (hy_H r hr).trans (h1.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hr.2 ρ) hK0)) hA0))

private lemma shellSolZero_int_rho_le {f : ℝ → ℝ} {σ₀ σHat ρ : ℝ}
    (hf : IsConsumptionRate f σ₀) (hHat : σ₀ ≤ σHat) (hρ : 0 ≤ ρ) :
    (0 ≤ ∫ s in (0 : ℝ)..ρ, s ^ 2 * f (shellSolZero f σ₀ σHat s)) ∧
    (∫ s in (0 : ℝ)..ρ, s ^ 2 * f (shellSolZero f σ₀ σHat s) ≤
      ρ ^ 3 / 3 * f (shellSolZero f σ₀ σHat ρ)) := by
  set v₀ := shellSolZero f σ₀ σHat
  have hv₀_ge : ∀ s ≥ 0, σ₀ ≤ v₀ s := fun s hs ↦ hHat.trans (shellSolZero_ge_sigmaHat hf hHat hs)
  have hc := continuousOn_sq_mul_f hf (continuousOn_shellSolZero_Icc hf le_rfl)
    fun s (hs : s ∈ Icc 0 ρ) ↦ hv₀_ge s hs.1
  have hm := monotoneOn_shellSolZero_Icc (T := ρ) hf hHat
  refine ⟨intervalIntegral.integral_nonneg hρ fun s hs ↦
      mul_nonneg (sq_nonneg s) (hf.nonneg (hv₀_ge s hs.1)),
    (intervalIntegral.integral_mono_on hρ (hc.intervalIntegrable_of_Icc hρ)
      (intervalIntegrable_sq_mul_const 0 ρ (f (v₀ ρ))) fun s hs ↦ mul_le_mul_of_nonneg_left
        (hf.strictMonoOn.monotoneOn (hv₀_ge s hs.1) (hv₀_ge ρ hρ) (hm hs ⟨hρ, le_rfl⟩ hs.2))
        (sq_nonneg s)).trans_eq (by rw [integral_sq_mul_const]; ring)⟩

private lemma shellIVP_sub_shellSolZero_deriv_le {f : ℝ → ℝ} {σ₀ σHat ρ S r Mf : ℝ}
    (hf : IsConsumptionRate f σ₀) (hHat : σ₀ ≤ σHat) (hρ : 0 < ρ) (hS : 0 ≤ S) (hρr : ρ ≤ r)
    (hMf0 : 0 ≤ Mf) (hMf : LipschitzWith Mf.toNNReal (fExt f σ₀)) :
    let v := shellIVP f σ₀ σHat ρ S; let v₀ := shellSolZero f σ₀ σHat
    |deriv v r - deriv v₀ r| ≤
      (ρ ^ 2 * S + ρ ^ 3 / 3 * f (v₀ ρ)) / r ^ 2 + Mf * ∫ s in ρ..r, |v s - v₀ s| := by
  intro v v₀; have hr0 := hρ.trans_le hρr; set B := ρ ^ 2 * S + ρ ^ 3 / 3 * f (v₀ ρ)
  have hsq_v : r ^ 2 * deriv v r = ρ ^ 2 * S + ∫ s in ρ..r, s ^ 2 * f (v s) := by
    rcases eq_or_lt_of_le hρr with rfl | hr_gt
    · rw [show v = shellFlow f σ₀ σHat ρ S from funext fun x ↦ shellIVP_of_pos _ _ _ hρ _ x,
        (hasDerivAt_shellFlow hf σHat hρ hρ S).deriv,
        shellFlowVec_snd_at_rho f σ₀ σHat hρ S, intervalIntegral.integral_same, add_zero]
    · exact shellIVP_sq_deriv_eq hf hHat hρ.le hS hr_gt
  have hdv₀ : r ^ 2 * deriv v₀ r = ∫ s in (0 : ℝ)..r, s ^ 2 * f (v₀ s) := by
    rw [(hasDerivAt_shellSolZero_pos hf σHat hr0).deriv, shellSolZero_deriv_eq_div_sq hf σHat hr0,
      ← mul_assoc, mul_one_div_cancel (sq_pos_of_pos hr0).ne', one_mul]
    exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [fExt_eq_of_ge (hHat.trans (shellSolZero_ge_sigmaHat hf hHat
        (uIcc_of_le hr0.le ▸ hs).1))]
  have hv_ge : ∀ s ≥ ρ, σ₀ ≤ v s :=
    fun s hs ↦ hHat.trans (shellIVP_ge_sigmaHat hf hHat hρ.le hS s hs)
  have hv₀_ge : ∀ s ≥ 0, σ₀ ≤ v₀ s := fun s hs ↦ hHat.trans (shellSolZero_ge_sigmaHat hf hHat hs)
  have hc_v₀ := continuousOn_sq_mul_f hf (continuousOn_shellSolZero_Icc hf le_rfl)
    fun s (hs : s ∈ Icc 0 r) ↦ hv₀_ge s hs.1
  have hc_v := continuousOn_sq_mul_f hf (continuousOn_shellIVP_Icc hf hρ.le)
    fun s (hs : s ∈ Icc ρ r) ↦ hv_ge s hs.1
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((hc_v₀.mono (Icc_subset_Icc_right hρr)).intervalIntegrable_of_Icc hρ.le)
    ((hc_v₀.mono (Icc_subset_Icc_left hρ.le)).intervalIntegrable_of_Icc hρr)).symm
  have hint_sub : ∫ s in ρ..r, s ^ 2 * (f (v s) - f (v₀ s)) =
      (∫ s in ρ..r, s ^ 2 * f (v s)) - ∫ s in ρ..r, s ^ 2 * f (v₀ s) := by
    rw [← intervalIntegral.integral_sub (hc_v.intervalIntegrable_of_Icc hρr)
      ((hc_v₀.mono (Icc_subset_Icc_left hρ.le)).intervalIntegrable_of_Icc hρr)]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  obtain ⟨h0_nn, h0_ub⟩ := shellSolZero_int_rho_le hf hHat hρ.le
  have hc_diff : ContinuousOn (fun s ↦ |v s - v₀ s|) (Icc ρ r) :=
    ((continuousOn_shellIVP_Icc hf hρ.le).fun_sub (continuousOn_shellSolZero_Icc hf hρ.le)).abs
  have hc_l : ContinuousOn (fun s ↦ |s ^ 2 * (f (v s) - f (v₀ s))|) (Icc ρ r) :=
    (hc_v.fun_sub (hc_v₀.mono (Icc_subset_Icc_left hρ.le))).abs.congr
      fun _ _ ↦ by dsimp [v, v₀]; ring_nf
  have hm := intervalIntegral.integral_mono_on (μ := volume) hρr (hc_l.intervalIntegrable_of_Icc
    hρr) (((continuousOn_const (c := r ^ 2 * Mf)).fun_mul hc_diff).intervalIntegrable_of_Icc hρr)
    fun s hs ↦ by
      have hs0 := hρ.le.trans hs.1; have hlip := hMf.dist_le_mul (v s) (v₀ s)
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hMf0,
        fExt_eq_of_ge (hv_ge s hs.1), fExt_eq_of_ge (hv₀_ge s hs0)] at hlip
      rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
      exact (mul_le_mul (pow_le_pow_left₀ hs0 hs.2 2) hlip (abs_nonneg _) (sq_nonneg r)
        ).trans_eq (by ring)
  rw [intervalIntegral.integral_const_mul] at hm
  have hmul : r ^ 2 * |deriv v r - deriv v₀ r| ≤ B + r ^ 2 * Mf * ∫ s in ρ..r, |v s - v₀ s| := by
    rw [show r ^ 2 * |deriv v r - deriv v₀ r| = |r ^ 2 * (deriv v r - deriv v₀ r)| by
      rw [abs_mul, abs_of_nonneg (sq_nonneg r)], show r ^ 2 * (deriv v r - deriv v₀ r) =
      (ρ ^ 2 * S - ∫ s in (0 : ℝ)..ρ, s ^ 2 * f (v₀ s)) +
        ∫ s in ρ..r, s ^ 2 * (f (v s) - f (v₀ s)) by linarith]
    exact (abs_add_le _ _).trans (add_le_add (abs_le.mpr
      ⟨by dsimp [B]; linarith [mul_nonneg (sq_nonneg ρ) hS], by dsimp [B]; linarith⟩)
      ((intervalIntegral.abs_integral_le_integral_abs hρr).trans hm))
  exact ((le_div_iff₀' (sq_pos_of_pos hr0)).mpr hmul).trans_eq (by field_simp [hr0.ne'])

/-- Explicit Grönwall bound comparing `shellIVP` and `shellSolZero` on `[ρ, T]`. -/
theorem shellIVP_sub_shellSolZero_bound {f : ℝ → ℝ} {σ₀ σHat ρ S T Mf : ℝ}
    (hf : IsConsumptionRate f σ₀) (hHat : σ₀ ≤ σHat) (hρ : 0 ≤ ρ) (hS : 0 ≤ S) (hρT : ρ ≤ T)
    (hMf0 : 0 ≤ Mf) (hMf : LipschitzWith Mf.toNNReal (fExt f σ₀)) :
    ∀ r ∈ Icc ρ T, |shellIVP f σ₀ σHat ρ S r - shellSolZero f σ₀ σHat r| ≤
      (|shellSolZero f σ₀ σHat ρ - σHat| + ρ * S +
        ρ ^ 2 / 3 * f (shellSolZero f σ₀ σHat ρ)) * Real.exp (Mf * T * (T - ρ)) := by
  set v := shellIVP f σ₀ σHat ρ S; set v₀ := shellSolZero f σ₀ σHat
  set A := |v₀ ρ - σHat| + ρ * S + ρ ^ 2 / 3 * f (v₀ ρ)
  have hfρ := hf.nonneg (hHat.trans (shellSolZero_ge_sigmaHat hf hHat hρ))
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  rcases eq_or_lt_of_le hρ with rfl | hρ_pos
  · intro r _; rw [show v r = v₀ r from shellIVP_of_nonpos f σ₀ σHat le_rfl S r, sub_self,
      abs_zero]; exact mul_nonneg hA0 (Real.exp_pos _).le
  have hdiff_cont : ContinuousOn (fun r ↦ v r - v₀ r) (Icc ρ T) :=
    (continuousOn_shellIVP_Icc hf hρ).fun_sub (continuousOn_shellSolZero_Icc hf hρ)
  have hdv_cont : ContinuousOn (deriv v) (Icc ρ T) :=
    (((contDiffOn_shellFlow_Ioi hf σHat hρ_pos S).derivWithin isOpen_Ioi.uniqueDiffOn (m := 1)
      le_rfl).continuousOn.mono fun s (hs : s ∈ Icc ρ T) ↦ hρ_pos.trans_le hs.1).congr fun s hs ↦
      by rw [show v = shellFlow f σ₀ σHat ρ S from funext fun x ↦ shellIVP_of_pos _ _ _ hρ_pos _ x,
        derivWithin_of_mem_nhds (Ioi_mem_nhds (hρ_pos.trans_le hs.1))]
  have hdv₀_cont : ContinuousOn (deriv v₀) (Icc ρ T) :=
    (((contDiffOn_shellSolZero_Ioi hf σHat).derivWithin isOpen_Ioi.uniqueDiffOn (m := 1) le_rfl
      ).continuousOn.mono fun s (hs : s ∈ Icc ρ T) ↦ hρ_pos.trans_le hs.1).congr fun s hs ↦
      (derivWithin_of_mem_nhds (Ioi_mem_nhds (hρ_pos.trans_le hs.1))).symm
  set B := ρ ^ 2 * S + ρ ^ 3 / 3 * f (v₀ ρ); have hB0 : 0 ≤ B := by dsimp [B]; positivity
  let H : ℝ → ℝ := fun r ↦ A + Mf * T * ∫ s in ρ..r, |v s - v₀ s|
  have h_le_H : ∀ r ∈ Icc ρ T, |v r - v₀ r| ≤ H r := fun r hr ↦ by
    have h_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1
      (hdiff_cont.mono (Icc_subset_Icc_right hr.2)) (fun α hα ↦
        (((contDiffOn_shellIVP_Ici hf σHat hρ S).differentiableOn two_ne_zero α
          hα.1.le).differentiableAt (Ici_mem_nhds hα.1) |>.hasDerivAt).sub
        (((contDiffOn_shellSolZero_Ioi hf σHat).differentiableOn two_ne_zero α
          (hρ_pos.trans hα.1)).differentiableAt (Ioi_mem_nhds (hρ_pos.trans hα.1)) |>.hasDerivAt))
      (((hdv_cont.fun_sub hdv₀_cont).mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc
        hr.1)
    have h_abs_int : |v r - v₀ r| ≤ |v₀ ρ - σHat| + ∫ α in ρ..r, |deriv v α - deriv v₀ α| := by
      have hvρ : v ρ = σHat := shellIVP_at_rho hf σHat hρ S
      rw [show v r - v₀ r = (σHat - v₀ ρ) + ∫ α in ρ..r, (deriv v α - deriv v₀ α) by linarith]
      exact (abs_add_le _ _).trans
        (add_le_add (by rw [abs_sub_comm]) (intervalIntegral.abs_integral_le_integral_abs hr.1))
    have hc_inv : ContinuousOn (fun α : ℝ ↦ B / α ^ 2) (Icc ρ r) := continuousOn_const.div
      (continuousOn_pow 2) fun α hα ↦ (sq_pos_of_pos (hρ_pos.trans_le hα.1)).ne'
    have hm := intervalIntegral.integral_mono_on (μ := volume) hr.1
      (((hdv_cont.fun_sub hdv₀_cont).abs.mono (Icc_subset_Icc_right hr.2)
        ).intervalIntegrable_of_Icc hr.1)
      ((hc_inv.fun_add (continuousOn_const (c := Mf * ∫ s in ρ..r, |v s - v₀ s|))
        ).intervalIntegrable_of_Icc hr.1) fun α hα ↦ by
        have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          ((hdiff_cont.abs.mono (Icc_subset_Icc_right (hα.2.trans hr.2))
            ).intervalIntegrable_of_Icc hα.1)
          ((hdiff_cont.abs.mono (Icc_subset_Icc hα.1 hr.2)).intervalIntegrable_of_Icc hα.2)
        have h2 : ∫ s in ρ..α, |v s - v₀ s| ≤ ∫ s in ρ..r, |v s - v₀ s| := by
          linarith [intervalIntegral.integral_nonneg (μ := volume) hα.2
            (f := fun s ↦ |v s - v₀ s|) fun _ _ ↦ abs_nonneg _]
        linarith [shellIVP_sub_shellSolZero_deriv_le hf hHat hρ_pos hS hα.1 hMf0 hMf,
          mul_le_mul_of_nonneg_left h2 hMf0]
    rw [intervalIntegral.integral_add (hc_inv.intervalIntegrable_of_Icc hr.1)
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul] at hm
    have h_inv_int : ∫ α in ρ..r, B / α ^ 2 ≤ B / ρ := by
      have hd : ∀ α ∈ uIcc ρ r, HasDerivAt (fun x : ℝ ↦ -(B / x)) (B / α ^ 2) α := fun α hα ↦ by
        have hα0 := (hρ_pos.trans_le (uIcc_of_le hr.1 ▸ hα).1).ne'
        convert ((hasDerivAt_id α).inv hα0 |>.const_mul B).neg using 1
        · ext x; simp [div_eq_mul_inv]
        · simp only [id_eq]; field_simp [hα0]
      linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (hc_inv.intervalIntegrable_of_Icc hr.1), div_nonneg hB0 (hρ_pos.trans_le hr.1).le]
    have hB_div : B / ρ = ρ * S + ρ ^ 2 / 3 * f (v₀ ρ) := by dsimp [B]; field_simp [hρ_pos.ne']
    have hint_nn : 0 ≤ Mf * ∫ s in ρ..r, |v s - v₀ s| :=
      mul_nonneg hMf0 (intervalIntegral.integral_nonneg hr.1 fun _ _ ↦ abs_nonneg _)
    dsimp [H, A]; nlinarith [hr.2]
  exact gronwall_Icc_le hρT hA0 (mul_nonneg hMf0 (hρ.trans hρT)) h_le_H
    (continuousOn_const.fun_add (continuousOn_const.fun_mul (by
      have hp := intervalIntegral.continuousOn_primitive_interval' (μ := volume)
        (hdiff_cont.abs.intervalIntegrable_of_Icc hρT) (uIcc_of_le hρT ▸ left_mem_Icc.mpr hρT)
      rwa [uIcc_of_le hρT] at hp)))
    (fun r hr ↦ by simpa [H] using ((intervalIntegral.integral_hasDerivAt_right
      ((hdiff_cont.abs.mono (Icc_subset_Icc_right hr.2.le)).intervalIntegrable_of_Icc hr.1.le)
      ((hdiff_cont.abs.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr)
      (hdiff_cont.abs.continuousAt (Icc_mem_nhds hr.1 hr.2))).const_mul (Mf * T)).const_add A)
    (by simp [H]) fun r hr ↦ by
      have := intervalIntegral.integral_nonneg (μ := volume) hr.1 (f := fun s ↦ |v s - v₀ s|)
        fun _ _ ↦ abs_nonneg _; dsimp [H]; nlinarith [mul_nonneg hMf0 (hρ.trans hρT)]

/-- Uniform `O(ρ²)` convergence of `shellIVP` to `shellSolZero` for `0 ≤ S ≤ M * ρ`. -/
theorem shellIVP_sub_shellSolZero_le_mul_sq {f : ℝ → ℝ} {σ₀ σHat T M : ℝ}
    (hf : IsConsumptionRate f σ₀) (hHat : σ₀ ≤ σHat) (hT : 0 ≤ T) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ S ∈ Icc (0 : ℝ) (M * ρ), ∀ r ∈ Icc ρ (max T 1),
      |shellIVP f σ₀ σHat ρ S r - shellSolZero f σ₀ σHat r| ≤ C * ρ ^ 2 := by
  set T₁ := max T 1; have hT₁_ge : 1 ≤ T₁ := le_max_right T 1
  have hT₁ := hT.trans (le_max_left T 1); obtain ⟨Mf, hMf0, hMf_lip, _⟩ := exists_lipschitz_fExt hf
  set v₀ := shellSolZero f σ₀ σHat; set F₁ := f (v₀ 1); set E₁ := Real.exp (Mf * T₁ * T₁)
  have hF₁_nn := hf.nonneg (hHat.trans (shellSolZero_ge_sigmaHat hf hHat zero_le_one))
  have hv₀_cont := continuousOn_shellSolZero_Icc (σHat := σHat) (b := T₁) hf le_rfl
  have hv₀_mono := monotoneOn_shellSolZero_Icc (T := T₁) hf hHat
  refine ⟨(F₁ / 2 + M + 1) * E₁, by positivity, fun ρ hρ S hS r hr ↦ ?_⟩
  have hρT₁ := hρ.2.trans hT₁_ge
  have hv₀_ub : |v₀ ρ - σHat| ≤ ρ ^ 2 / 6 * F₁ := by
    rw [abs_of_nonneg (sub_nonneg.mpr (shellSolZero_ge_sigmaHat hf hHat hρ.1)),
      shellSolZero_eq_integral hf σHat hρ.1, add_sub_cancel_left]
    refine (intervalIntegral.integral_mono_on hρ.1 (((continuousOn_zeroVolterraRHS_shellSolZero
      hf σHat).mono fun x (hx : x ∈ Icc 0 ρ) ↦ hx.1).intervalIntegrable_of_Icc hρ.1)
      ((by fun_prop : ContinuousOn (fun α : ℝ ↦ α / 3 * F₁) (Icc 0 ρ)).intervalIntegrable_of_Icc
        hρ.1) fun α hα ↦ ?_).trans_eq ?_
    · rw [zeroVolterraRHS_def]
      have hc_u : ContinuousOn (fun u : ℝ ↦ u ^ 2 * fExt f σ₀ (v₀ (α * u))) (Icc 0 1) :=
        (continuousOn_pow 2).fun_mul ((contDiff_fExt hf).continuous.comp_continuousOn
          (hv₀_cont.comp (continuousOn_const.fun_mul continuousOn_id) fun u hu ↦
            ⟨mul_nonneg hα.1 hu.1, (mul_le_of_le_one_right hα.1 hu.2).trans (hα.2.trans hρT₁)⟩))
      have hiu := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
        (hc_u.intervalIntegrable_of_Icc zero_le_one) (intervalIntegrable_sq_mul_const 0 1 F₁)
        fun u hu ↦ by
          have hαu : α * u ≤ 1 := (mul_le_of_le_one_right hα.1 hu.2).trans (hα.2.trans hρ.2)
          have hge := shellSolZero_ge_sigmaHat hf hHat (mul_nonneg hα.1 hu.1)
          rw [fExt_eq_of_ge (hHat.trans hge)]
          exact mul_le_mul_of_nonneg_left (hf.strictMonoOn.monotoneOn (hHat.trans hge)
            (hHat.trans (shellSolZero_ge_sigmaHat hf hHat zero_le_one))
            (hv₀_mono ⟨mul_nonneg hα.1 hu.1, hαu.trans hT₁_ge⟩ ⟨zero_le_one, hT₁_ge⟩ hαu))
            (sq_nonneg u)
      rw [integral_sq_mul_const] at hiu
      exact (mul_le_mul_of_nonneg_left hiu hα.1).trans_eq (by ring)
    · rw [show ∫ α in (0 : ℝ)..ρ, α / 3 * F₁ = (F₁ / 3) * ∫ α in (0 : ℝ)..ρ, α ^ 1 by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring, integral_pow]; ring
  have hf_ρ_le := hf.strictMonoOn.monotoneOn (hHat.trans (shellSolZero_ge_sigmaHat hf hHat hρ.1))
    (hHat.trans (shellSolZero_ge_sigmaHat hf hHat zero_le_one))
    (hv₀_mono ⟨hρ.1, hρT₁⟩ ⟨zero_le_one, hT₁_ge⟩ hρ.2)
  have hhead : |v₀ ρ - σHat| + ρ * S + ρ ^ 2 / 3 * f (v₀ ρ) ≤ (F₁ / 2 + M + 1) * ρ ^ 2 := by
    nlinarith [sq_nonneg ρ, hv₀_ub, hρ.1, hS.2, hf_ρ_le]
  have hexp : Real.exp (Mf * T₁ * (T₁ - ρ)) ≤ E₁ :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hρ.1]) (mul_nonneg hMf0 hT₁))
  exact (shellIVP_sub_shellSolZero_bound hf hHat hρ.1 hS.1 hρT₁ hMf0 hMf_lip r hr).trans
    ((mul_le_mul hhead hexp (Real.exp_pos _).le (by positivity)).trans_eq (by ring))

/-! ### 2. General Shooting Radius `shootRadius` -/

/-- General outer shooting radius `R(ρ, S) > ρ` where `shellIVP f σ₀ σHat ρ S R = σBar`. -/
noncomputable def shootRadius (f : ℝ → ℝ) (σ₀ σHat σBar ρ S : ℝ) : ℝ :=
  sInf {r ∈ Ici ρ | σBar ≤ shellIVP f σ₀ σHat ρ S r}

/-- Definitional unfolding of `shootRadius`. -/
theorem shootRadius_def (f : ℝ → ℝ) (σ₀ σHat σBar ρ S : ℝ) :
    shootRadius f σ₀ σHat σBar ρ S = sInf {r ∈ Ici ρ | σBar ≤ shellIVP f σ₀ σHat ρ S r} := by rfl

private lemma shootRadius_spec {f : ℝ → ℝ} {σ₀ σHat σBar ρ S : ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hρ : 0 ≤ ρ) (hS : 0 ≤ S) : ρ < shootRadius f σ₀ σHat σBar ρ S ∧
      shellIVP f σ₀ σHat ρ S (shootRadius f σ₀ σHat σBar ρ S) = σBar := by
  set v := shellIVP f σ₀ σHat ρ S
  obtain ⟨R₁, hR₁⟩ :=
    (tendsto_atTop.mp (tendsto_shellIVP_atTop hf h0Hat hρ hS) σBar).exists_forall_of_atTop
  have hmem : σBar ∈ Icc (v ρ) (v (max R₁ ρ)) := by
    dsimp [v]; rw [shellIVP_at_rho hf σHat hρ S]; exact ⟨hHatBar.le, hR₁ _ (le_max_left _ _)⟩
  obtain ⟨r, hr, hvr⟩ := intermediate_value_Icc (le_max_right R₁ ρ)
    ((contDiffOn_shellIVP_Ici hf σHat hρ S).continuousOn.mono Icc_subset_Ici_self) hmem
  have hr_gt : ρ < r := lt_of_le_of_ne hr.1 fun h0 ↦ by
    linarith [show σHat = σBar by simpa [← h0, shellIVP_at_rho hf σHat hρ S] using hvr]
  have hs_eq : shootRadius f σ₀ σHat σBar ρ S = r := by
    rw [shootRadius_def]; refine le_antisymm (csInf_le ⟨ρ, fun _ hx ↦ hx.1⟩ ⟨hr.1, hvr.ge⟩)
      (le_csInf ⟨r, hr.1, hvr.ge⟩ fun s hs ↦ ?_)
    by_contra hlt; push Not at hlt
    linarith [strictMonoOn_shellIVP_r hf h0Hat hρ hS hs.1 hr.1 hlt, hs.2]
  exact ⟨hs_eq ▸ hr_gt, hs_eq ▸ hvr⟩

theorem shootRadius_gt_rho {f : ℝ → ℝ} {σ₀ σHat σBar ρ S : ℝ} (hf : IsConsumptionRate f σ₀)
    (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar) (hρ : 0 ≤ ρ) (hS : 0 ≤ S) :
    ρ < shootRadius f σ₀ σHat σBar ρ S := (shootRadius_spec hf h0Hat hHatBar hρ hS).1

theorem shellIVP_shootRadius {f : ℝ → ℝ} {σ₀ σHat σBar ρ S : ℝ} (hf : IsConsumptionRate f σ₀)
    (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar) (hρ : 0 ≤ ρ) (hS : 0 ≤ S) :
    shellIVP f σ₀ σHat ρ S (shootRadius f σ₀ σHat σBar ρ S) = σBar :=
  (shootRadius_spec hf h0Hat hHatBar hρ hS).2

theorem eq_shootRadius_of_eq {f : ℝ → ℝ} {σ₀ σHat σBar ρ S r : ℝ} (hf : IsConsumptionRate f σ₀)
    (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar) (hρ : 0 ≤ ρ) (hS : 0 ≤ S) (hr : ρ ≤ r)
    (heq : shellIVP f σ₀ σHat ρ S r = σBar) : r = shootRadius f σ₀ σHat σBar ρ S :=
  (strictMonoOn_shellIVP_r hf h0Hat hρ hS).injOn hr
    (shootRadius_gt_rho hf h0Hat hHatBar hρ hS).le
    (heq.trans (shellIVP_shootRadius hf h0Hat hHatBar hρ hS).symm)

private lemma shootRadius_lt_of_gt {f : ℝ → ℝ} {σ₀ σHat σBar ρ S r : ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hρ : 0 ≤ ρ) (hS : 0 ≤ S) (hr : ρ ≤ r) :
    (shootRadius f σ₀ σHat σBar ρ S < r ↔ σBar < shellIVP f σ₀ σHat ρ S r) ∧
    (r < shootRadius f σ₀ σHat σBar ρ S ↔ shellIVP f σ₀ σHat ρ S r < σBar) := by
  have hR := shootRadius_gt_rho hf h0Hat hHatBar hρ hS
  have hvR := shellIVP_shootRadius hf h0Hat hHatBar hρ hS
  have hm := strictMonoOn_shellIVP_r hf h0Hat hρ hS
  exact ⟨⟨fun h ↦ hvR ▸ hm hR.le hr h, fun h ↦ by
      by_contra hle; push Not at hle; linarith [hm.monotoneOn hr hR.le hle]⟩,
    ⟨fun h ↦ hvR ▸ hm hr hR.le h, fun h ↦ by
      by_contra hle; push Not at hle; linarith [hm.monotoneOn hR.le hr hle]⟩⟩

theorem shootRadius_lt_iff {f : ℝ → ℝ} {σ₀ σHat σBar ρ S r : ℝ} (hf : IsConsumptionRate f σ₀)
    (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar) (hρ : 0 ≤ ρ) (hS : 0 ≤ S) (hr : ρ ≤ r) :
    shootRadius f σ₀ σHat σBar ρ S < r ↔ σBar < shellIVP f σ₀ σHat ρ S r :=
  (shootRadius_lt_of_gt hf h0Hat hHatBar hρ hS hr).1

theorem lt_shootRadius_iff {f : ℝ → ℝ} {σ₀ σHat σBar ρ S r : ℝ} (hf : IsConsumptionRate f σ₀)
    (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar) (hρ : 0 ≤ ρ) (hS : 0 ≤ S) (hr : ρ ≤ r) :
    r < shootRadius f σ₀ σHat σBar ρ S ↔ shellIVP f σ₀ σHat ρ S r < σBar :=
  (shootRadius_lt_of_gt hf h0Hat hHatBar hρ hS hr).2

theorem shootRadius_zero {f : ℝ → ℝ} (σ₀ σHat σBar S : ℝ) :
    shootRadius f σ₀ σHat σBar 0 S = criticalRadius f σ₀ σHat σBar := by
  rw [shootRadius_def, criticalRadius_def]; congr 1; ext r
  simp [shellIVP_of_nonpos f σ₀ σHat le_rfl S r]

theorem shootRadius_strictAnti_S {f : ℝ → ℝ} {σ₀ σHat σBar ρ S₁ S₂ : ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hρ : 0 < ρ) (hS₁ : 0 ≤ S₁) (hS₁₂ : S₁ < S₂) :
    shootRadius f σ₀ σHat σBar ρ S₂ < shootRadius f σ₀ σHat σBar ρ S₁ := by
  have hR₁ := shootRadius_gt_rho hf h0Hat hHatBar hρ.le hS₁
  have hlt := (shellIVP_strictMono_S hf h0Hat.le hρ hS₁ hS₁₂ _ hR₁).1
  rw [shellIVP_shootRadius hf h0Hat hHatBar hρ.le hS₁] at hlt
  exact (shootRadius_lt_iff hf h0Hat hHatBar hρ.le (hS₁.trans hS₁₂.le) hR₁.le).mpr hlt

theorem shootRadius_strictMono_of_flux_gt {f : ℝ → ℝ} {σ₀ σHat σBar ρ₁ S₁ ρ₂ S₂ : ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hρ₁ : 0 ≤ ρ₁) (hS₁ : 0 ≤ S₁) (hρ₁₂ : ρ₁ < ρ₂) (hS₂ : 0 ≤ S₂)
    (hflux : ρ₂ ^ 2 * S₂ <
      ρ₁ ^ 2 * S₁ + ∫ s in ρ₁..ρ₂, s ^ 2 * f (shellIVP f σ₀ σHat ρ₁ S₁ s)) :
    shootRadius f σ₀ σHat σBar ρ₁ S₁ < shootRadius f σ₀ σHat σBar ρ₂ S₂ := by
  set R₁ := shootRadius f σ₀ σHat σBar ρ₁ S₁
  have hR₂ := shootRadius_gt_rho hf h0Hat hHatBar (hρ₁.trans hρ₁₂.le) hS₂
  rcases le_or_gt R₁ ρ₂ with hle | hgt
  · exact hle.trans_lt hR₂
  · have hlt := (shellIVP_strictAnti_of_flux_gt hf h0Hat.le hρ₁ hS₁ hρ₁₂ hS₂ hflux R₁ hgt).1
    rw [shellIVP_shootRadius hf h0Hat hHatBar hρ₁ hS₁] at hlt
    exact (lt_shootRadius_iff hf h0Hat hHatBar (hρ₁.trans hρ₁₂.le) hS₂ hgt.le).mpr hlt

theorem tendsto_shootRadius_zero {f : ℝ → ℝ} {σ₀ σHat σBar : ℝ} {S_fn : ℝ → ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hS_nn : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 ≤ S_fn ρ)
    (hS_lim : Tendsto (fun ρ ↦ ρ * S_fn ρ) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ρ ↦ shootRadius f σ₀ σHat σBar ρ (S_fn ρ)) (𝓝[>] 0)
      (𝓝 (criticalRadius f σ₀ σHat σBar)) := by
  set Rc := criticalRadius f σ₀ σHat σBar; have hRc := criticalRadius_pos hf h0Hat hHatBar
  rw [Metric.tendsto_nhds]; intro ε hε; set δ := min (ε / 2) (Rc / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (half_pos hRc)
  have hRc_minus : 0 < Rc - δ := by linarith [min_le_right (ε / 2) (Rc / 2)]
  set v₀ := shellSolZero f σ₀ σHat; have hv₀_Rc := shellSolZero_criticalRadius hf h0Hat hHatBar
  have hlow := hv₀_Rc ▸ strictMonoOn_shellSolZero hf h0Hat hRc_minus.le hRc.le (by linarith)
  have hhigh := hv₀_Rc ▸ strictMonoOn_shellSolZero hf h0Hat hRc.le
    (show 0 ≤ Rc + δ by linarith) (by linarith)
  set η := min (σBar - v₀ (Rc - δ)) (v₀ (Rc + δ) - σBar)
  have hη : 0 < η := lt_min (sub_pos.mpr hlow) (sub_pos.mpr hhigh)
  obtain ⟨Mf, hMf0, hMf_lip, _⟩ := exists_lipschitz_fExt hf
  set T := Rc + δ; set E := Real.exp (Mf * T * T)
  have hv₀_tend : Tendsto v₀ (𝓝[>] 0) (𝓝 σHat) := by
    simpa [shellSolZero_at_zero hf σHat] using
      ((continuousOn_shellSolZero hf σHat 0 self_mem_Ici).mono Ioi_subset_Ici_self).tendsto
  have hlim_f : Tendsto (fun ρ ↦ ρ ^ 2 / 3 * f (v₀ ρ)) (𝓝[>] 0) (𝓝 0) := by
    have h3 := (hf.contDiffOn.continuousOn σHat h0Hat.le).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hv₀_tend
        (Filter.eventually_of_mem self_mem_nhdsWithin fun ρ hρ ↦
          h0Hat.le.trans (shellSolZero_ge_sigmaHat hf h0Hat.le (le_of_lt hρ))))
    simpa using
      (((continuous_pow 2).tendsto 0).mono_left nhdsWithin_le_nhds |>.div_const 3).mul h3
  have h_small := (by simpa using (((hv₀_tend.sub_const σHat).abs.add hS_lim).add
      hlim_f).mul_const E : Tendsto (fun ρ ↦ (|v₀ ρ - σHat| + ρ * S_fn ρ +
        ρ ^ 2 / 3 * f (v₀ ρ)) * E) (𝓝[>] 0) (𝓝 0)).eventually (gt_mem_nhds hη)
  filter_upwards [hS_nn, h_small, eventually_nhdsWithin_of_eventually_nhds
    (Iio_mem_nhds hRc_minus), self_mem_nhdsWithin] with ρ hS hbd hρ_lt hρ_pos
  have hexp : Real.exp (Mf * T * (T - ρ)) ≤ E := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (by linarith [show 0 < ρ from hρ_pos])
      (mul_nonneg hMf0 (by dsimp [T]; positivity)))
  have hA_nn : 0 ≤ |v₀ ρ - σHat| + ρ * S_fn ρ + ρ ^ 2 / 3 * f (v₀ ρ) := by
    have := hf.nonneg (h0Hat.le.trans (shellSolZero_ge_sigmaHat hf h0Hat.le (le_of_lt hρ_pos)))
    have hρ0 : 0 ≤ ρ := le_of_lt hρ_pos; positivity
  have herr : ∀ r ∈ Icc ρ T, |shellIVP f σ₀ σHat ρ (S_fn ρ) r - v₀ r| < η := fun r hr ↦
    (shellIVP_sub_shellSolZero_bound hf h0Hat.le (le_of_lt hρ_pos) hS (by linarith) hMf0 hMf_lip
      r hr).trans_lt ((mul_le_mul_of_nonneg_left hexp hA_nn).trans_lt hbd)
  have hR_gt := (lt_shootRadius_iff hf h0Hat hHatBar (le_of_lt hρ_pos) hS hρ_lt.le).mpr
    (by linarith [(abs_lt.mp (herr (Rc - δ) ⟨hρ_lt.le, by linarith⟩)).2,
      min_le_left (σBar - v₀ (Rc - δ)) (v₀ (Rc + δ) - σBar)])
  have hR_lt : shootRadius f σ₀ σHat σBar ρ (S_fn ρ) < T :=
    (shootRadius_lt_iff hf h0Hat hHatBar (le_of_lt hρ_pos) hS (by dsimp [T]; linarith)).mpr
      (by dsimp [T] at *; linarith [(abs_lt.mp (herr T ⟨by linarith, le_rfl⟩)).1,
        min_le_right (σBar - v₀ (Rc - δ)) (v₀ (Rc + δ) - σBar)])
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [min_le_left (ε / 2) (Rc / 2)], by linarith [min_le_left (ε / 2) (Rc / 2)]⟩

/-- Continuity of `(ρ, S) ↦ shootRadius f σ₀ σHat σBar ρ S` on `(0, +∞) × [0, +∞)`. -/
theorem continuousOn_shootRadius {f : ℝ → ℝ} {σ₀ σHat σBar : ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar) :
    ContinuousOn (fun p : ℝ × ℝ ↦ shootRadius f σ₀ σHat σBar p.1 p.2) (Ioi 0 ×ˢ Ici 0) := by
  intro ⟨ρ₀, S₀⟩ ⟨hρ₀, hS₀⟩; set R₀ := shootRadius f σ₀ σHat σBar ρ₀ S₀
  have hR₀ := shootRadius_gt_rho hf h0Hat hHatBar hρ₀.le hS₀
  rw [Metric.continuousWithinAt_iff]; intro ε hε; set δ := min (ε / 2) ((R₀ - ρ₀) / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hR₀))
  have hρ₀_lt : ρ₀ < R₀ - δ := by linarith [min_le_right (ε / 2) ((R₀ - ρ₀) / 2)]
  have hlow : shellFlow f σ₀ σHat ρ₀ S₀ (R₀ - δ) < σBar := by
    rw [← shellIVP_of_pos f σ₀ σHat hρ₀ S₀ (R₀ - δ)]
    exact (lt_shootRadius_iff hf h0Hat hHatBar hρ₀.le hS₀ hρ₀_lt.le).mp (by linarith)
  have hhigh : σBar < shellFlow f σ₀ σHat ρ₀ S₀ (R₀ + δ) := by
    rw [← shellIVP_of_pos f σ₀ σHat hρ₀ S₀ (R₀ + δ)]
    exact (shootRadius_lt_iff hf h0Hat hHatBar hρ₀.le hS₀ (by linarith)).mp (by linarith)
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.mp
    (((continuousAt_shellFlow_pair hf hρ₀ (hρ₀.trans hρ₀_lt)).eventually (gt_mem_nhds hlow)).and
      (((continuousAt_shellFlow_pair hf hρ₀ (hρ₀.trans (by linarith))).eventually
        (lt_mem_nhds hhigh)).and ((continuousAt_fst : ContinuousAt (Prod.fst : ℝ × ℝ → ℝ)
          (ρ₀, S₀)).eventually (gt_mem_nhds hρ₀_lt))))
  refine ⟨η, hη, fun ⟨ρ, S⟩ ⟨hρ, hS⟩ hdist ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := hball hdist; rw [← shellIVP_of_pos f σ₀ σHat hρ S] at h1 h2
  have hR_gt := (lt_shootRadius_iff hf h0Hat hHatBar hρ.le hS h3.le).mpr h1
  have hR_lt := (shootRadius_lt_iff hf h0Hat hHatBar hρ.le hS (by linarith)).mpr h2
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [min_le_left (ε / 2) ((R₀ - ρ₀) / 2)],
    by linarith [min_le_left (ε / 2) ((R₀ - ρ₀) / 2)]⟩

/-- Local `C¹` implicit-function extension of `shootRadius` on `(0, +∞) × [0, +∞)`. -/
theorem exists_contDiffAt_shootRadius_eq {f : ℝ → ℝ} {σ₀ σHat σBar ρ₀ S₀ : ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hρ₀ : 0 < ρ₀) (hS₀ : 0 ≤ S₀) : ∃ g : ℝ × ℝ → ℝ, ContDiffAt ℝ 1 g (ρ₀, S₀) ∧
      ∀ᶠ p in 𝓝[Ioi (0 : ℝ) ×ˢ Ici (0 : ℝ)] (ρ₀, S₀),
        shootRadius f σ₀ σHat σBar p.1 p.2 = g p := by
  set R₀ := shootRadius f σ₀ σHat σBar ρ₀ S₀
  have hR₀ := shootRadius_gt_rho hf h0Hat hHatBar hρ₀.le hS₀
  let G : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ shellFlow f σ₀ σHat q.1.1 q.1.2 q.2
  have hG_c1 : ContDiffAt ℝ 1 G ((ρ₀, S₀), R₀) :=
    (contDiffAt_shellFlow_params hf hρ₀ (hρ₀.trans hR₀)).comp_of_eq ((ρ₀, S₀), R₀)
      (contDiff_const.prodMk (contDiff_fst.fst.prodMk
        (contDiff_fst.snd.prodMk contDiff_snd))).contDiffAt (mapsTo_univ _ _) rfl
  have hG_inv :
      (fderiv ℝ G ((ρ₀, S₀), R₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
    have h_slice :
        HasDerivAt (fun r ↦ G ((ρ₀, S₀), r)) (deriv (shellIVP f σ₀ σHat ρ₀ S₀) R₀) R₀ := by
      rw [show (fun r ↦ G ((ρ₀, S₀), r)) = shellIVP f σ₀ σHat ρ₀ S₀ from
        funext fun x ↦ (shellIVP_of_pos f σ₀ σHat hρ₀ S₀ x).symm]
      exact ((contDiffOn_shellIVP_Ici hf σHat hρ₀.le S₀).differentiableOn two_ne_zero R₀
        hR₀.le).differentiableAt (Ici_mem_nhds hR₀) |>.hasDerivAt
    have h_fderiv := (hG_c1.differentiableAt one_ne_zero).hasFDerivAt.comp R₀
      ((hasFDerivAt_const (ρ₀, S₀) R₀).prodMk (hasFDerivAt_id R₀))
    set c := deriv (shellIVP f σ₀ σHat ρ₀ S₀) R₀
    have hc : c ≠ 0 := (deriv_shellIVP_pos hf h0Hat hρ₀.le hS₀ hR₀).ne'
    have h_eq : (fderiv ℝ G ((ρ₀, S₀), R₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ) =
        c • ContinuousLinearMap.id ℝ ℝ := by
      have h1 := h_fderiv.unique h_slice.hasFDerivAt; apply ContinuousLinearMap.ext; intro x
      simpa [c, smul_eq_mul, mul_comm] using congr_arg (fun L : ℝ →L[ℝ] ℝ ↦ L x) h1
    rw [h_eq]; refine ContinuousLinearMap.IsInvertible.of_inverse
      (g := c⁻¹ • ContinuousLinearMap.id ℝ ℝ) ?_ ?_ <;>
      (apply ContinuousLinearMap.ext; intro x; simp [hc])
  refine ⟨_, hG_c1.contDiffAt_implicitFunction one_ne_zero hG_inv, ?_⟩
  have h_tendsto : Tendsto (fun p : ℝ × ℝ ↦ (p, shootRadius f σ₀ σHat σBar p.1 p.2))
      (𝓝[Ioi 0 ×ˢ Ici 0] (ρ₀, S₀)) (𝓝 ((ρ₀, S₀), R₀)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds
      (continuousOn_shootRadius hf h0Hat hHatBar (ρ₀, S₀) ⟨hρ₀, hS₀⟩).tendsto
  filter_upwards [h_tendsto.eventually (hG_c1.eventually_apply_eq_iff_implicitFunction one_ne_zero
    hG_inv), self_mem_nhdsWithin] with p hp hpmem
  refine (hp.mp ?_).symm; dsimp [G]
  rw [← shellIVP_of_pos f σ₀ σHat hpmem.1 p.2, ← shellIVP_of_pos f σ₀ σHat hρ₀ S₀,
    shellIVP_shootRadius hf h0Hat hHatBar hpmem.1.le hpmem.2,
    shellIVP_shootRadius hf h0Hat hHatBar hρ₀.le hS₀]

/-- Along any `C¹` nonnegative slope curve `S_fn`, `ρ ↦ shootRadius ... ρ (S_fn ρ)` is `C¹`. -/
theorem contDiffOn_shootRadius_comp {f : ℝ → ℝ} {σ₀ σHat σBar : ℝ} {S_fn : ℝ → ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hS_nn : ∀ ρ > 0, 0 ≤ S_fn ρ) (hS_c1 : ContDiffOn ℝ 1 S_fn (Ioi 0)) :
    ContDiffOn ℝ 1 (fun ρ ↦ shootRadius f σ₀ σHat σBar ρ (S_fn ρ)) (Ioi 0) := by
  intro ρ₀ hρ₀
  obtain ⟨g, hg_c1, hg_eq⟩ := exists_contDiffAt_shootRadius_eq hf h0Hat hHatBar hρ₀ (hS_nn ρ₀ hρ₀)
  have hS_at := hS_c1.contDiffAt (isOpen_Ioi.mem_nhds hρ₀)
  have h_tendsto : Tendsto (fun ρ ↦ (ρ, S_fn ρ)) (𝓝 ρ₀) (𝓝[Ioi 0 ×ˢ Ici 0] (ρ₀, S_fn ρ₀)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (continuousAt_id.prodMk hS_at.continuousAt)
      (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hρ₀) fun ρ hρ ↦ ⟨hρ, hS_nn ρ hρ⟩)
  exact ((hg_c1.comp ρ₀ (contDiffAt_id.prodMk hS_at)).congr_of_eventuallyEq
    (h_tendsto.eventually hg_eq)).contDiffWithinAt

end Papers.arxiv_2501_04212
