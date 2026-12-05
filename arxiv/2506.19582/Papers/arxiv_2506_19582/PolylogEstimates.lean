module

/- Source paper attribution (adapted work):
Patrick Maheux and Vittoria Pierfelice,
"Revisiting the Blow-up Criterion and the Maximal Existence Time for Solutions of the
Parabolic-Elliptic Keller-Segel System in 2D-Euclidean Space", arXiv:2506.19582 (v1),
https://arxiv.org/abs/2506.19582 (DOI: https://doi.org/10.1016/j.na.2025.114035).
Copyright (c) 2025–2026 Patrick Maheux and Vittoria Pierfelice.
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legal code:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors is implied. -/

public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic

import PaperLib.Analysis.SpecialFunctions.ComplexDilogarithm
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Analytic Estimates, Series, Dilogarithm Representation, and Root Comparisons

This module develops the pure analytic theory underlying the explicit upper bounds $T^{**}_c$,
$L$, and $K$ on the maximal existence time, using standard Lean axioms only:
* the exponential integral $T^{**}_c(\alpha, M, V_0)$ and its elementary upper bound
  $L(\alpha, M, V_0)$;
* the convergent series representation of $T^{**}_c(\alpha, M, V_0)$;
* the dilogarithm representation $T^{**}_c = \ell(\alpha)\sqrt{V_0}
  \ln\bigl(\frac{M}{M - 8\pi e^{\sqrt{2\alpha V_0}}}\bigr) + U(\alpha, M, V_0)$ in terms of
  `TauCeti.Polylog.polylog 2`, negativity of $U$ for $V_0 > 0$, and the logarithmic upper bound
  $T^{**}_c \le K(\alpha, M, V_0)$;
* the first comparison $K < L$ above the universal threshold $Y_0 \in (1, 2)$ satisfying
  $(\frac{1}{2} Y_0 - 1) e^{Y_0} + 1 = 0$;
* the exact characterization $K \le L \iff Y_1(M) \le \sqrt{2\alpha V_0}$ (and equality iff
  $Y_1(M) = \sqrt{2\alpha V_0}$) via the unique roots $Y_2(M) \in (0, \ln(M / (8\pi)))$ and
  $Y_1(M) \in (Y_2(M), \ln(M / (8\pi)))$;
* the explicit bounds $B_1(M) < Y_2(M) < B_2(M)$, strict monotonicity, and smoothness
  (`ContDiffOn ℝ ⊤`) of $M \mapsto Y_2(M)$ on $(8\pi, \infty)$.

## Main declarations

* `tStarDoubleVal`, `tStarDoubleVal_def`, `tStarDoubleVal_zero`
* `lBoundVal`, `lBoundVal_def`, `lBoundVal_zero`
* `ellConst`, `ellConst_def`, `ellConst_pos`
* `kBoundVal`, `kBoundVal_def`, `kBoundVal_zero`
* `uRemainderVal`, `uRemainderVal_def`, `uRemainderVal_zero`
* `tStarDoubleVal_le_lBoundVal`, `hasSum_tStarDoubleVal`, `tStarDoubleVal_eq_tsum`
* `hasSum_re_polylog_two_ofReal`, `re_polylog_two_ofReal_eq_tsum`,
  `tStarDoubleVal_eq_log_add_uRemainderVal`, `uRemainderVal_neg`, `tStarDoubleVal_le_kBoundVal`
* `existsUnique_rootY0`, `rootY0`, `rootY0_gt_one`, `rootY0_eq`, `rootY0_lt_two`,
  `kBoundVal_lt_lBoundVal_of_rootY0_lt`
* `existsUnique_rootY2`, `rootY2`, `rootY2_mem_Ioo`, `rootY2_eq`, `rootY2_lt_one`,
  `existsUnique_rootY1`, `rootY1`, `rootY1_mem_Ioo`, `rootY1_eq`, `rootY1_unique_on_Ioo`
* `kBoundVal_le_lBoundVal_iff`, `kBoundVal_eq_lBoundVal_iff`
* `lowerB1`, `lowerB1_def`, `upperB2`, `upperB2_def`,
  `lowerB1_lt_rootY2`, `rootY2_lt_upperB2`, `strictMonoOn_rootY2`, `contDiffOn_rootY2`

## Source correspondence

Formalizes the analytic identities, bounds, and root characterizations in `arXiv:2506.19582v1`
(`Vitt-Pat-art2-KS-Nonlinear-Arxiv.tex`):
* `\eqref{Tboundzero**}`, `\eqref{Lnzero}`: `tStarDoubleVal`, `lBoundVal`,
  `tStarDoubleVal_le_lBoundVal`
* `\label{secondcoro}` (`\eqref{critic**}`, `\eqref{Tseries}`, `\eqref{upperlis}`,
  `\eqref{upperTstar}`, `\eqref{yzerocompar}`, `\eqref{compare lk}`):
  `hasSum_tStarDoubleVal`, `tStarDoubleVal_eq_tsum`, `tStarDoubleVal_eq_log_add_uRemainderVal`,
  `uRemainderVal_neg`, `tStarDoubleVal_le_kBoundVal`, `existsUnique_rootY0`, `rootY0`,
  `kBoundVal_lt_lBoundVal_of_rootY0_lt`, `existsUnique_rootY2`, `rootY2`, `existsUnique_rootY1`,
  `rootY1`, `rootY1_unique_on_Ioo`, `kBoundVal_le_lBoundVal_iff`, `kBoundVal_eq_lBoundVal_iff`
* Post-corollary remarks on $B_1(M) < Y_2(M) < B_2(M)$, monotonicity, and smoothness of $Y_2$:
  `lowerB1`, `upperB2`, `lowerB1_lt_rootY2`, `rootY2_lt_upperB2`, `strictMonoOn_rootY2`,
  `contDiffOn_rootY2`
-/

public section

noncomputable section

namespace Papers.arxiv_2506_19582

open MeasureTheory Set

/-! ### 1. Definitions and Basic API -/

/-- The exponential integral upper bound $T^{**}_c(\alpha, M, V_0)
= 2\pi \int_0^{V_0} (M e^{-\sqrt{2\alpha s}} - 8\pi)^{-1}\,ds$. -/
def tStarDoubleVal (α M V₀ : ℝ) : ℝ :=
  2 * Real.pi * ∫ s in (0 : ℝ)..V₀, (M * Real.exp (-Real.sqrt (2 * α * s)) - 8 * Real.pi)⁻¹

/-- Definitional unfolding of `tStarDoubleVal`. -/
theorem tStarDoubleVal_def (α M V₀ : ℝ) :
    tStarDoubleVal α M V₀ =
      2 * Real.pi * ∫ s in (0 : ℝ)..V₀, (M * Real.exp (-Real.sqrt (2 * α * s)) - 8 * Real.pi)⁻¹ :=
  by rfl

@[simp]
theorem tStarDoubleVal_zero (α M : ℝ) : tStarDoubleVal α M 0 = 0 := by
  simp [tStarDoubleVal]

/-- The elementary upper bound $L(\alpha, M, V_0)
= \frac{2\pi V_0}{M e^{-\sqrt{2\alpha V_0}} - 8\pi}$. -/
def lBoundVal (α M V₀ : ℝ) : ℝ :=
  2 * Real.pi * V₀ / (M * Real.exp (-Real.sqrt (2 * α * V₀)) - 8 * Real.pi)

/-- Definitional unfolding of `lBoundVal`. -/
theorem lBoundVal_def (α M V₀ : ℝ) :
    lBoundVal α M V₀ =
      2 * Real.pi * V₀ / (M * Real.exp (-Real.sqrt (2 * α * V₀)) - 8 * Real.pi) :=
  by rfl

@[simp]
theorem lBoundVal_zero (α M : ℝ) : lBoundVal α M 0 = 0 := by
  simp [lBoundVal]

/-- The scaling factor $\ell(\alpha) = \frac{1}{2\sqrt{2\alpha}}$. -/
def ellConst (α : ℝ) : ℝ :=
  1 / (2 * Real.sqrt (2 * α))

/-- Definitional unfolding of `ellConst`. -/
theorem ellConst_def (α : ℝ) : ellConst α = 1 / (2 * Real.sqrt (2 * α)) := by
  rfl

/-- Positivity of $\ell(\alpha)$ for $\alpha > 0$. -/
theorem ellConst_pos {α : ℝ} (hα : 0 < α) : 0 < ellConst α := by
  rw [ellConst_def]
  positivity

/-- The logarithmic upper bound $K(\alpha, M, V_0)
= \ell(\alpha)\sqrt{V_0} \ln\bigl(\frac{M - 8\pi}{M - 8\pi e^{\sqrt{2\alpha V_0}}}\bigr)$. -/
def kBoundVal (α M V₀ : ℝ) : ℝ :=
  ellConst α * Real.sqrt V₀ *
    Real.log ((M - 8 * Real.pi) / (M - 8 * Real.pi * Real.exp (Real.sqrt (2 * α * V₀))))

/-- Definitional unfolding of `kBoundVal`. -/
theorem kBoundVal_def (α M V₀ : ℝ) :
    kBoundVal α M V₀ =
      ellConst α * Real.sqrt V₀ *
        Real.log ((M - 8 * Real.pi) / (M - 8 * Real.pi * Real.exp (Real.sqrt (2 * α * V₀)))) :=
  by rfl

@[simp]
theorem kBoundVal_zero (α M : ℝ) : kBoundVal α M 0 = 0 := by
  simp [kBoundVal]

/-- The dilogarithmic remainder $U(\alpha, M, V_0)
= -\frac{1}{4\alpha}\mathrm{Re}\,\mathrm{Li}_2\!\bigl(\frac{8\pi}{M}e^{\sqrt{2\alpha V_0}}\bigr)
+ \frac{1}{4\alpha}\mathrm{Re}\,\mathrm{Li}_2\!\bigl(\frac{8\pi}{M}\bigr)$. -/
def uRemainderVal (α M V₀ : ℝ) : ℝ :=
  -(1 / (4 * α)) *
      (TauCeti.Polylog.polylog 2
        (((8 * Real.pi / M) * Real.exp (Real.sqrt (2 * α * V₀)) : ℝ) : ℂ)).re +
    (1 / (4 * α)) * (TauCeti.Polylog.polylog 2 ((8 * Real.pi / M : ℝ) : ℂ)).re

/-- Definitional unfolding of `uRemainderVal`. -/
theorem uRemainderVal_def (α M V₀ : ℝ) :
    uRemainderVal α M V₀ =
      -(1 / (4 * α)) *
          (TauCeti.Polylog.polylog 2
            (((8 * Real.pi / M) * Real.exp (Real.sqrt (2 * α * V₀)) : ℝ) : ℂ)).re +
        (1 / (4 * α)) * (TauCeti.Polylog.polylog 2 ((8 * Real.pi / M : ℝ) : ℂ)).re :=
  by rfl

@[simp]
theorem uRemainderVal_zero (α M : ℝ) : uRemainderVal α M 0 = 0 := by
  simp [uRemainderVal]

/-! ### Private Domain Helpers -/

private lemma log_mass_ratio_pos {M : ℝ} (hM : 8 * Real.pi < M) :
    0 < Real.log (M / (8 * Real.pi)) :=
  Real.log_pos ((one_lt_div (by positivity)).mpr hM)

private lemma sqrt_lt_log_of_lt_bound {α M V₀ : ℝ} (hα : 0 < α) (hM : 8 * Real.pi < M)
    (hV : V₀ < (1 / (2 * α)) * (Real.log (M / (8 * Real.pi))) ^ 2) :
    Real.sqrt (2 * α * V₀) < Real.log (M / (8 * Real.pi)) := by
  have hlog := log_mass_ratio_pos hM
  have hmul : 2 * α * V₀ < (Real.log (M / (8 * Real.pi))) ^ 2 := by
    have h := mul_lt_mul_of_pos_left hV (show (0 : ℝ) < 2 * α by positivity)
    field_simp [hα.ne'] at h
    linarith
  exact (Real.sqrt_lt' hlog).mpr hmul

private lemma eight_pi_mul_exp_lt {M Y : ℝ} (hM : 8 * Real.pi < M)
    (hY : Y < Real.log (M / (8 * Real.pi))) :
    8 * Real.pi * Real.exp Y < M := by
  have hpos : 0 < M / (8 * Real.pi) := div_pos (by linarith [Real.pi_pos]) (by positivity)
  have hexp : Real.exp Y < M / (8 * Real.pi) := by
    calc Real.exp Y < Real.exp (Real.log (M / (8 * Real.pi))) := Real.exp_lt_exp.mpr hY
      _ = M / (8 * Real.pi) := Real.exp_log hpos
  exact (lt_div_iff₀' (by positivity)).mp hexp

private lemma denom_exp_neg_pos {M Y : ℝ} (hM : 8 * Real.pi < M)
    (hY : Y < Real.log (M / (8 * Real.pi))) :
    0 < M * Real.exp (-Y) - 8 * Real.pi := by
  have h := eight_pi_mul_exp_lt hM hY
  have heq : M * Real.exp (-Y) - 8 * Real.pi =
      Real.exp (-Y) * (M - 8 * Real.pi * Real.exp Y) := by
    rw [mul_sub, ← mul_assoc, mul_comm (Real.exp (-Y)) (8 * Real.pi), mul_assoc,
      ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, mul_comm M]
  rw [heq]
  exact mul_pos (Real.exp_pos _) (sub_pos.mpr h)

private lemma ellConst_mul_sqrt_eq {α V₀ : ℝ} (hα : 0 < α) :
    ellConst α * Real.sqrt V₀ = Real.sqrt (2 * α * V₀) / (4 * α) := by
  rw [ellConst_def, Real.sqrt_mul (by positivity : 0 ≤ 2 * α) V₀]
  have hs : Real.sqrt (2 * α) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsq : Real.sqrt (2 * α) ^ 2 = 2 * α := Real.sq_sqrt (by positivity)
  field_simp [hs, hα.ne']
  rw [hsq]
  ring

/-! ### 2. Elementary Bound, Series Expansion, and Dilogarithm Representation -/

/-- The integral $T^{**}_c(\alpha, M, V_0)$ is bounded above by the elementary bound
$L(\alpha, M, V_0)$ whenever $\alpha > 0$, $M > 8\pi$, and
$0 \le V_0 < \frac{1}{2\alpha} \ln^2(M / (8\pi))$. -/
theorem tStarDoubleVal_le_lBoundVal {α M V₀ : ℝ} (hα : 0 < α) (hM : 8 * Real.pi < M)
    (hV0 : 0 ≤ V₀) (hV : V₀ < (1 / (2 * α)) * (Real.log (M / (8 * Real.pi))) ^ 2) :
    tStarDoubleVal α M V₀ ≤ lBoundVal α M V₀ := by
  have hY : Real.sqrt (2 * α * V₀) < Real.log (M / (8 * Real.pi)) :=
    sqrt_lt_log_of_lt_bound hα hM hV
  have hdenV : 0 < M * Real.exp (-Real.sqrt (2 * α * V₀)) - 8 * Real.pi :=
    denom_exp_neg_pos hM hY
  have hle : ∀ s ∈ Icc (0 : ℝ) V₀,
      (M * Real.exp (-Real.sqrt (2 * α * s)) - 8 * Real.pi)⁻¹ ≤
        (M * Real.exp (-Real.sqrt (2 * α * V₀)) - 8 * Real.pi)⁻¹ := by
    intro s hs
    have hsq : Real.sqrt (2 * α * s) ≤ Real.sqrt (2 * α * V₀) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hs.2 (by positivity))
    have hexp : Real.exp (-Real.sqrt (2 * α * V₀)) ≤ Real.exp (-Real.sqrt (2 * α * s)) :=
      Real.exp_le_exp.mpr (neg_le_neg hsq)
    have hMpos : 0 < M := by linarith [Real.pi_pos]
    exact inv_anti₀ hdenV (sub_le_sub_right (mul_le_mul_of_nonneg_left hexp hMpos.le) _)
  have hcont : ContinuousOn (fun s : ℝ ↦ (M * Real.exp (-Real.sqrt (2 * α * s)) - 8 * Real.pi)⁻¹)
      (Icc 0 V₀) := by
    refine ContinuousOn.inv₀ (by fun_prop) fun s hs ↦ ?_
    have hsq : Real.sqrt (2 * α * s) < Real.log (M / (8 * Real.pi)) :=
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hs.2 (by positivity))).trans_lt hY
    exact (denom_exp_neg_pos hM hsq).ne'
  have hint := intervalIntegral.integral_mono_on (μ := volume) hV0
    (hcont.intervalIntegrable_of_Icc hV0) intervalIntegrable_const hle
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
  rw [tStarDoubleVal_def, lBoundVal_def, div_eq_mul_inv, mul_assoc (2 * Real.pi)]
  exact mul_le_mul_of_nonneg_left hint (by positivity)

private lemma integral_exp_mul_sqrt {α V₀ k : ℝ} (hα : 0 < α) (hV0 : 0 ≤ V₀) (hk : 0 < k) :
    ∫ s in (0 : ℝ)..V₀, Real.exp (k * Real.sqrt (2 * α * s)) =
      (1 / (α * k ^ 2)) *
        (1 + (k * Real.sqrt (2 * α * V₀) - 1) * Real.exp (k * Real.sqrt (2 * α * V₀))) := by
  let F : ℝ → ℝ := fun s ↦
    (1 / (α * k ^ 2)) * ((k * Real.sqrt (2 * α * s) - 1) * Real.exp (k * Real.sqrt (2 * α * s)))
  have hcontF : ContinuousOn F (Icc 0 V₀) := by
    dsimp only [F]
    fun_prop
  have hderivF : ∀ s ∈ Ioo (0 : ℝ) V₀,
      HasDerivAt F (Real.exp (k * Real.sqrt (2 * α * s))) s := by
    intro s hs
    have h2as : 0 < 2 * α * s := by nlinarith [hs.1]
    have hlin : HasDerivAt (fun t : ℝ ↦ 2 * α * t) (2 * α) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * α)
    have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (2 * α * t))
        (2 * α / (2 * Real.sqrt (2 * α * s))) s := by
      refine ((Real.hasDerivAt_sqrt h2as.ne').comp s hlin).congr_deriv ?_
      ring
    have hu : HasDerivAt (fun t : ℝ ↦ k * Real.sqrt (2 * α * t))
        (k * (2 * α / (2 * Real.sqrt (2 * α * s)))) s := hsqrt.const_mul k
    have hprod := (hu.sub_const 1).mul hu.exp
    refine (hprod.const_mul (1 / (α * k ^ 2))).congr_deriv ?_
    have hsq_ne : Real.sqrt (2 * α * s) ≠ 0 := (Real.sqrt_pos.mpr h2as).ne'
    generalize Real.sqrt (2 * α * s) = r at hsq_ne ⊢
    field_simp [hα.ne', hk.ne', hsq_ne]
    ring
  have hcont' : Continuous (fun s : ℝ ↦ Real.exp (k * Real.sqrt (2 * α * s))) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hV0 hcontF hderivF
    (hcont'.intervalIntegrable 0 V₀)
  rw [hftc]
  dsimp only [F]
  simp only [mul_zero, Real.sqrt_zero, Real.exp_zero]
  ring

/-- Convergent series expansion of $T^{**}_c(\alpha, M, V_0)$ as a `HasSum` witness. -/
theorem hasSum_tStarDoubleVal {α M V₀ : ℝ} (hα : 0 < α) (hM : 8 * Real.pi < M)
    (hV0 : 0 ≤ V₀) (hV : V₀ < (1 / (2 * α)) * (Real.log (M / (8 * Real.pi))) ^ 2) :
    HasSum
      (fun n : ℕ ↦
        (2 * Real.pi / α) * ((1 / ((n : ℝ) + 1) ^ 2) * ((8 * Real.pi) ^ n / M ^ (n + 1)) *
          (1 + (((n : ℝ) + 1) * Real.sqrt (2 * α * V₀) - 1) *
            Real.exp (((n : ℝ) + 1) * Real.sqrt (2 * α * V₀)))))
      (tStarDoubleVal α M V₀) := by
  have hY : Real.sqrt (2 * α * V₀) < Real.log (M / (8 * Real.pi)) :=
    sqrt_lt_log_of_lt_bound hα hM hV
  have hMpos : 0 < M := by linarith [Real.pi_pos]
  let F : ℕ → ℝ → ℝ := fun n s ↦
    (2 * Real.pi / M) * (8 * Real.pi / M) ^ n * Real.exp (((n : ℝ) + 1) * Real.sqrt (2 * α * s))
  have hF_nonneg : ∀ n s, 0 ≤ F n s := fun n s ↦ by
    dsimp only [F]
    positivity
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Ioc 0 V₀)) := fun n ↦ by
    have hc : Continuous (F n) := by
      dsimp only [F]
      fun_prop
    exact hc.integrableOn_Ioc
  have hF_eval : ∀ n : ℕ,
      ∫ s in Ioc (0 : ℝ) V₀, F n s =
        (2 * Real.pi / α) * ((1 / ((n : ℝ) + 1) ^ 2) * ((8 * Real.pi) ^ n / M ^ (n + 1)) *
          (1 + (((n : ℝ) + 1) * Real.sqrt (2 * α * V₀) - 1) *
            Real.exp (((n : ℝ) + 1) * Real.sqrt (2 * α * V₀)))) := by
    intro n
    rw [← intervalIntegral.integral_of_le hV0]
    dsimp only [F]
    rw [intervalIntegral.integral_const_mul,
      integral_exp_mul_sqrt hα hV0 (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [div_pow, pow_succ M n]
    field_simp [hα.ne', hMpos.ne', hn]
  have hF_norm_summable : Summable (fun n : ℕ ↦ ∫ s in Ioc (0 : ℝ) V₀, ‖F n s‖) := by
    let r : ℝ := (8 * Real.pi / M) * Real.exp (Real.sqrt (2 * α * V₀))
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r < 1 := by
      dsimp only [r]
      rw [div_mul_eq_mul_div, div_lt_one hMpos]
      exact eight_pi_mul_exp_lt hM hY
    have hgeom : Summable (fun n : ℕ ↦
        V₀ * ((2 * Real.pi / M) * Real.exp (Real.sqrt (2 * α * V₀))) * r ^ n) :=
      (summable_geometric_of_lt_one hr0 hr1).mul_left _
    refine hgeom.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have hnorm : ∀ s ∈ Ioc (0 : ℝ) V₀,
        ‖F n s‖ ≤ (2 * Real.pi / M) * Real.exp (Real.sqrt (2 * α * V₀)) * r ^ n := by
      intro s hs
      rw [Real.norm_of_nonneg (hF_nonneg n s)]
      dsimp only [F, r]
      have hsq : Real.sqrt (2 * α * s) ≤ Real.sqrt (2 * α * V₀) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hs.2 (by positivity))
      have hexp : Real.exp (((n : ℝ) + 1) * Real.sqrt (2 * α * s)) ≤
          Real.exp (Real.sqrt (2 * α * V₀)) * (Real.exp (Real.sqrt (2 * α * V₀))) ^ n := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h1 : ((n : ℝ) + 1) * Real.sqrt (2 * α * s) ≤
            ((n : ℝ) + 1) * Real.sqrt (2 * α * V₀) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
        linarith
      rw [mul_pow]
      calc (2 * Real.pi / M) * (8 * Real.pi / M) ^ n *
              Real.exp (((n : ℝ) + 1) * Real.sqrt (2 * α * s))
          ≤ (2 * Real.pi / M) * (8 * Real.pi / M) ^ n *
              (Real.exp (Real.sqrt (2 * α * V₀)) * (Real.exp (Real.sqrt (2 * α * V₀))) ^ n) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = (2 * Real.pi / M) * Real.exp (Real.sqrt (2 * α * V₀)) *
              ((8 * Real.pi / M) ^ n * (Real.exp (Real.sqrt (2 * α * V₀))) ^ n) := by ring
    calc ∫ s in Ioc (0 : ℝ) V₀, ‖F n s‖
        = ∫ s in (0 : ℝ)..V₀, ‖F n s‖ := (intervalIntegral.integral_of_le hV0).symm
      _ ≤ ∫ _ in (0 : ℝ)..V₀, (2 * Real.pi / M) * Real.exp (Real.sqrt (2 * α * V₀)) * r ^ n := by
          refine intervalIntegral.integral_mono_on hV0 ?_ intervalIntegrable_const ?_
          · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hV0).mpr (hF_int n).norm
          · intro s hs
            rcases eq_or_lt_of_le hs.1 with rfl | hpos
            · rw [Real.norm_of_nonneg (hF_nonneg n 0)]
              dsimp only [F, r]
              simp only [mul_zero, Real.sqrt_zero, Real.exp_zero, mul_one, mul_pow]
              have h1 : (1 : ℝ) ≤ Real.exp (Real.sqrt (2 * α * V₀)) :=
                Real.one_le_exp (Real.sqrt_nonneg _)
              have h2 : (1 : ℝ) ≤ (Real.exp (Real.sqrt (2 * α * V₀))) ^ n :=
                one_le_pow₀ h1
              have h3 : (1 : ℝ) ≤ Real.exp (Real.sqrt (2 * α * V₀)) *
                  (Real.exp (Real.sqrt (2 * α * V₀))) ^ n :=
                one_le_mul_of_one_le_of_one_le h1 h2
              calc (2 * Real.pi / M) * (8 * Real.pi / M) ^ n
                  = (2 * Real.pi / M) * (8 * Real.pi / M) ^ n * 1 := (mul_one _).symm
                _ ≤ (2 * Real.pi / M) * (8 * Real.pi / M) ^ n *
                      (Real.exp (Real.sqrt (2 * α * V₀)) *
                        (Real.exp (Real.sqrt (2 * α * V₀))) ^ n) :=
                    mul_le_mul_of_nonneg_left h3 (by positivity)
                _ = (2 * Real.pi / M) * Real.exp (Real.sqrt (2 * α * V₀)) *
                      ((8 * Real.pi / M) ^ n * (Real.exp (Real.sqrt (2 * α * V₀))) ^ n) := by
                    ring
            · exact hnorm s ⟨hpos, hs.2⟩
      _ = V₀ * ((2 * Real.pi / M) * Real.exp (Real.sqrt (2 * α * V₀)) * r ^ n) := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      _ = V₀ * ((2 * Real.pi / M) * Real.exp (Real.sqrt (2 * α * V₀))) * r ^ n := by ring
  have hsum := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hF_norm_summable
  have hpt : ∀ s ∈ Ioc (0 : ℝ) V₀,
      ∑' n : ℕ, F n s = 2 * Real.pi * (M * Real.exp (-Real.sqrt (2 * α * s)) - 8 * Real.pi)⁻¹ := by
    intro s hs
    have hsq : Real.sqrt (2 * α * s) < Real.log (M / (8 * Real.pi)) :=
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hs.2 (by positivity))).trans_lt hY
    let rs : ℝ := (8 * Real.pi / M) * Real.exp (Real.sqrt (2 * α * s))
    have hrs0 : 0 ≤ rs := by positivity
    have hrs1 : rs < 1 := by
      dsimp only [rs]
      rw [div_mul_eq_mul_div, div_lt_one hMpos]
      exact eight_pi_mul_exp_lt hM hsq
    have hF_rw : ∀ n : ℕ,
        F n s = (2 * Real.pi / M * Real.exp (Real.sqrt (2 * α * s))) * rs ^ n := by
      intro n
      dsimp only [F, rs]
      rw [mul_pow, ← Real.exp_nat_mul]
      have hexp_eq : Real.exp (((n : ℝ) + 1) * Real.sqrt (2 * α * s)) =
          Real.exp (Real.sqrt (2 * α * s)) * Real.exp ((n : ℝ) * Real.sqrt (2 * α * s)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp_eq]
      ring
    simp_rw [hF_rw, tsum_mul_left, (hasSum_geometric_of_lt_one hrs0 hrs1).tsum_eq]
    dsimp only [rs]
    have hden_ne : M * Real.exp (-Real.sqrt (2 * α * s)) - 8 * Real.pi ≠ 0 :=
      (denom_exp_neg_pos hM hsq).ne'
    have h1r_ne : 1 - 8 * Real.pi / M * Real.exp (Real.sqrt (2 * α * s)) ≠ 0 := by linarith
    have hexp_inv : Real.exp (-Real.sqrt (2 * α * s)) = (Real.exp (Real.sqrt (2 * α * s)))⁻¹ :=
      Real.exp_neg _
    rw [hexp_inv]
    have hexp_ne : Real.exp (Real.sqrt (2 * α * s)) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hMpos.ne', hexp_ne, hden_ne, h1r_ne]
  have hint_eq : ∫ s in Ioc (0 : ℝ) V₀, ∑' n : ℕ, F n s = tStarDoubleVal α M V₀ := by
    rw [setIntegral_congr_fun measurableSet_Ioc hpt, ← intervalIntegral.integral_of_le hV0,
      intervalIntegral.integral_const_mul, tStarDoubleVal_def]
  simp_rw [hF_eval] at hsum
  rwa [hint_eq] at hsum

/-- Explicit `tsum` formula for $T^{**}_c(\alpha, M, V_0)$. -/
theorem tStarDoubleVal_eq_tsum {α M V₀ : ℝ} (hα : 0 < α) (hM : 8 * Real.pi < M)
    (hV0 : 0 ≤ V₀) (hV : V₀ < (1 / (2 * α)) * (Real.log (M / (8 * Real.pi))) ^ 2) :
    tStarDoubleVal α M V₀ =
      (2 * Real.pi / α) * ∑' n : ℕ,
        (1 / ((n : ℝ) + 1) ^ 2) * ((8 * Real.pi) ^ n / M ^ (n + 1)) *
          (1 + (((n : ℝ) + 1) * Real.sqrt (2 * α * V₀) - 1) *
            Real.exp (((n : ℝ) + 1) * Real.sqrt (2 * α * V₀))) := by
  rw [← (hasSum_tStarDoubleVal hα hM hV0 hV).tsum_eq, tsum_mul_left]

/-- Power-series `HasSum` representation of $\mathrm{Re}\,\mathrm{Li}_2(x)$ for $|x| \le 1$. -/
theorem hasSum_re_polylog_two_ofReal {x : ℝ} (hx : |x| ≤ 1) :
    HasSum (fun n : ℕ ↦ x ^ (n + 1) / ((n : ℝ) + 1) ^ 2)
      (TauCeti.Polylog.polylog 2 (x : ℂ)).re := by
  have hz : ‖(x : ℂ)‖ ≤ 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  have h := Complex.reCLM.hasSum (TauCeti.Polylog.hasSum_polylog_two hz)
  refine h.congr_fun fun n ↦ ?_
  have hcast : ((x : ℂ) ^ (n + 1) / (((n : ℂ) + 1) ^ 2)) =
      ((x ^ (n + 1) / ((n : ℝ) + 1) ^ 2 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.reCLM_apply, Complex.ofReal_re]

/-- Power-series evaluation $\mathrm{Re}\,\mathrm{Li}_2(x) = \sum_{n=0}^{\infty} x^{n+1}/(n+1)^2$
for $|x| \le 1$. -/
theorem re_polylog_two_ofReal_eq_tsum {x : ℝ} (hx : |x| ≤ 1) :
    (TauCeti.Polylog.polylog 2 (x : ℂ)).re = ∑' n : ℕ, x ^ (n + 1) / ((n : ℝ) + 1) ^ 2 :=
  (hasSum_re_polylog_two_ofReal hx).tsum_eq.symm

private lemma hasSum_neg_log_one_sub {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ x ^ (n + 1) / ((n : ℝ) + 1)) (-Real.log (1 - x)) := by
  have hz : ‖(x : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  have h := Complex.reCLM.hasSum (TauCeti.Polylog.hasSum_polylog_one hz)
  have h1x : 0 < 1 - x := by linarith [(abs_lt.mp hx).2]
  have hre : Complex.reCLM (TauCeti.Polylog.polylog 1 (x : ℂ)) = -Real.log (1 - x) := by
    rw [TauCeti.Polylog.polylog_one, Complex.reCLM_apply,
      show 1 - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log h1x.le, Complex.neg_re, Complex.ofReal_re]
  rw [hre] at h
  refine h.congr_fun fun n ↦ ?_
  have hcast : ((x : ℂ) ^ (n + 1) / ((n : ℂ) + 1)) =
      ((x ^ (n + 1) / ((n : ℝ) + 1) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.reCLM_apply, Complex.ofReal_re]

/-- Dilogarithm representation of $T^{**}_c(\alpha, M, V_0)$ as the logarithmic main term plus
the dilogarithmic remainder $U(\alpha, M, V_0)$. -/
theorem tStarDoubleVal_eq_log_add_uRemainderVal {α M V₀ : ℝ} (hα : 0 < α) (hM : 8 * Real.pi < M)
    (hV0 : 0 ≤ V₀) (hV : V₀ < (1 / (2 * α)) * (Real.log (M / (8 * Real.pi))) ^ 2) :
    tStarDoubleVal α M V₀ =
      ellConst α * Real.sqrt V₀ *
          Real.log (M / (M - 8 * Real.pi * Real.exp (Real.sqrt (2 * α * V₀)))) +
        uRemainderVal α M V₀ := by
  have hY : Real.sqrt (2 * α * V₀) < Real.log (M / (8 * Real.pi)) :=
    sqrt_lt_log_of_lt_bound hα hM hV
  have hMpos : 0 < M := by linarith [Real.pi_pos]
  let Y : ℝ := Real.sqrt (2 * α * V₀)
  let c : ℝ := 8 * Real.pi / M
  let r : ℝ := c * Real.exp Y
  have hc_pos : 0 < c := by positivity
  have hc_lt : c < 1 := (div_lt_one hMpos).mpr hM
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 := by
    dsimp only [r, c]
    rw [div_mul_eq_mul_div, div_lt_one hMpos]
    exact eight_pi_mul_exp_lt hM hY
  have h1 : HasSum (fun n : ℕ ↦ (Y / (4 * α)) * (r ^ (n + 1) / ((n : ℝ) + 1)))
      ((Y / (4 * α)) * (-Real.log (1 - r))) :=
    (hasSum_neg_log_one_sub (by rwa [abs_of_pos hr_pos])).mul_left (Y / (4 * α))
  have h2 : HasSum (fun n : ℕ ↦ -(1 / (4 * α)) * (r ^ (n + 1) / ((n : ℝ) + 1) ^ 2))
      (-(1 / (4 * α)) * (TauCeti.Polylog.polylog 2 (r : ℂ)).re) :=
    (hasSum_re_polylog_two_ofReal (by rw [abs_of_pos hr_pos]; exact hr_lt.le)).mul_left _
  have h3 : HasSum (fun n : ℕ ↦ (1 / (4 * α)) * (c ^ (n + 1) / ((n : ℝ) + 1) ^ 2))
      ((1 / (4 * α)) * (TauCeti.Polylog.polylog 2 (c : ℂ)).re) :=
    (hasSum_re_polylog_two_ofReal (by rw [abs_of_pos hc_pos]; exact hc_lt.le)).mul_left _
  have hcomb := h1.add (h2.add h3)
  have htarget := hasSum_tStarDoubleVal hα hM hV0 hV
  have hfun : (fun n : ℕ ↦
        (Y / (4 * α)) * (r ^ (n + 1) / ((n : ℝ) + 1)) +
          (-(1 / (4 * α)) * (r ^ (n + 1) / ((n : ℝ) + 1) ^ 2) +
            (1 / (4 * α)) * (c ^ (n + 1) / ((n : ℝ) + 1) ^ 2))) =
      fun n : ℕ ↦
        (2 * Real.pi / α) * ((1 / ((n : ℝ) + 1) ^ 2) * ((8 * Real.pi) ^ n / M ^ (n + 1)) *
          (1 + (((n : ℝ) + 1) * Y - 1) * Real.exp (((n : ℝ) + 1) * Y))) := by
    funext n
    dsimp only [r, c]
    have hexp : (Real.exp Y) ^ (n + 1) = Real.exp (((n : ℝ) + 1) * Y) := by
      rw [← Real.exp_nat_mul]
      push_cast
      rfl
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [mul_pow, hexp, div_pow, pow_succ (8 * Real.pi)]
    field_simp [hα.ne', hMpos.ne', hn]
    ring
  rw [hfun] at hcomb
  have heq := htarget.unique hcomb
  rw [heq, uRemainderVal_def]
  have hlog_eq : -Real.log (1 - r) = Real.log (M / (M - 8 * Real.pi * Real.exp Y)) := by
    have h1r : 1 - r = (M - 8 * Real.pi * Real.exp Y) / M := by
      dsimp only [r, c]
      field_simp [hMpos.ne']
    rw [h1r, ← Real.log_inv, inv_div]
  rw [hlog_eq, ← ellConst_mul_sqrt_eq hα]

/-- Strict negativity of the dilogarithmic remainder $U(\alpha, M, V_0)$ for $V_0 > 0$. -/
theorem uRemainderVal_neg {α M V₀ : ℝ} (hα : 0 < α) (hM : 8 * Real.pi < M)
    (hV0 : 0 < V₀) (hV : V₀ < (1 / (2 * α)) * (Real.log (M / (8 * Real.pi))) ^ 2) :
    uRemainderVal α M V₀ < 0 := by
  have hY : Real.sqrt (2 * α * V₀) < Real.log (M / (8 * Real.pi)) :=
    sqrt_lt_log_of_lt_bound hα hM hV
  have hMpos : 0 < M := by linarith [Real.pi_pos]
  let c : ℝ := 8 * Real.pi / M
  let r : ℝ := c * Real.exp (Real.sqrt (2 * α * V₀))
  have hc_pos : 0 < c := by positivity
  have hr_pos : 0 < r := by positivity
  have hc_lt_r : c < r := by
    dsimp only [r]
    have h1 : (1 : ℝ) < Real.exp (Real.sqrt (2 * α * V₀)) :=
      Real.one_lt_exp_iff.mpr (Real.sqrt_pos.mpr (by positivity))
    nlinarith
  have hr_lt : r < 1 := by
    dsimp only [r, c]
    rw [div_mul_eq_mul_div, div_lt_one hMpos]
    exact eight_pi_mul_exp_lt hM hY
  have hc_le : |c| ≤ 1 := by rw [abs_of_pos hc_pos]; linarith
  have hr_le : |r| ≤ 1 := by rw [abs_of_pos hr_pos]; exact hr_lt.le
  have hsum_c := hasSum_re_polylog_two_ofReal hc_le
  have hsum_r := hasSum_re_polylog_two_ofReal hr_le
  have hlt : (TauCeti.Polylog.polylog 2 (c : ℂ)).re < (TauCeti.Polylog.polylog 2 (r : ℂ)).re := by
    rw [← hsum_c.tsum_eq, ← hsum_r.tsum_eq]
    refine hsum_c.summable.tsum_lt_tsum (i := 0) (fun n ↦ ?_) ?_ hsum_r.summable
    · exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hc_pos.le hc_lt_r.le _) (by positivity)
    · simpa using hc_lt_r
  rw [uRemainderVal_def]
  have hcoeff : 0 < 1 / (4 * α) := by positivity
  nlinarith

/-- The logarithmic upper bound $T^{**}_c(\alpha, M, V_0) \le K(\alpha, M, V_0)$. -/
theorem tStarDoubleVal_le_kBoundVal {α M V₀ : ℝ} (hα : 0 < α) (hM : 8 * Real.pi < M)
    (hV0 : 0 ≤ V₀) (hV : V₀ < (1 / (2 * α)) * (Real.log (M / (8 * Real.pi))) ^ 2) :
    tStarDoubleVal α M V₀ ≤ kBoundVal α M V₀ := by
  have hY : Real.sqrt (2 * α * V₀) < Real.log (M / (8 * Real.pi)) :=
    sqrt_lt_log_of_lt_bound hα hM hV
  have hMpos : 0 < M := by linarith [Real.pi_pos]
  let Y : ℝ := Real.sqrt (2 * α * V₀)
  let c : ℝ := 8 * Real.pi / M
  let r : ℝ := c * Real.exp Y
  have hc_pos : 0 < c := by positivity
  have hc_lt : c < 1 := (div_lt_one hMpos).mpr hM
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 := by
    dsimp only [r, c]
    rw [div_mul_eq_mul_div, div_lt_one hMpos]
    exact eight_pi_mul_exp_lt hM hY
  have hden_pos : 0 < M - 8 * Real.pi * Real.exp Y := sub_pos.mpr (eight_pi_mul_exp_lt hM hY)
  have hsplit : kBoundVal α M V₀ =
      ellConst α * Real.sqrt V₀ * Real.log (M / (M - 8 * Real.pi * Real.exp Y)) +
        ellConst α * Real.sqrt V₀ * Real.log (1 - c) := by
    rw [kBoundVal_def, ← mul_add, ← Real.log_mul (div_pos hMpos hden_pos).ne'
      (sub_pos.mpr hc_lt).ne']
    congr 2
    dsimp only [Y, c]
    have hden_pos' : 0 < M - 8 * Real.pi * Real.exp (Real.sqrt (2 * α * V₀)) := hden_pos
    field_simp [hMpos.ne', hden_pos'.ne']
  rw [tStarDoubleVal_eq_log_add_uRemainderVal hα hM hV0 hV, hsplit]
  refine add_le_add le_rfl ?_
  have hsum_log := (hasSum_neg_log_one_sub (by rwa [abs_of_pos hc_pos])).mul_left Y
  have hsum_r := hasSum_re_polylog_two_ofReal (by rw [abs_of_pos hr_pos]; exact hr_lt.le)
  have hsum_c := hasSum_re_polylog_two_ofReal (by rw [abs_of_pos hc_pos]; exact hc_lt.le)
  have hsum_diff := hsum_r.sub hsum_c
  have hle_sum : Y * (-Real.log (1 - c)) ≤
      (TauCeti.Polylog.polylog 2 (r : ℂ)).re - (TauCeti.Polylog.polylog 2 (c : ℂ)).re := by
    rw [← hsum_log.tsum_eq, ← hsum_diff.tsum_eq]
    refine hsum_log.summable.tsum_le_tsum (fun n ↦ ?_) hsum_diff.summable
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hexp_le : ((n : ℝ) + 1) * Y ≤ Real.exp (((n : ℝ) + 1) * Y) - 1 := by
      linarith [Real.add_one_le_exp (((n : ℝ) + 1) * Y)]
    have hexp_pow : (Real.exp Y) ^ (n + 1) = Real.exp (((n : ℝ) + 1) * Y) := by
      rw [← Real.exp_nat_mul]
      push_cast
      rfl
    have hterm : r ^ (n + 1) / ((n : ℝ) + 1) ^ 2 - c ^ (n + 1) / ((n : ℝ) + 1) ^ 2 =
        c ^ (n + 1) * (Real.exp (((n : ℝ) + 1) * Y) - 1) / ((n : ℝ) + 1) ^ 2 := by
      dsimp only [r]
      rw [mul_pow, hexp_pow]
      ring
    rw [hterm]
    have hmul := mul_le_mul_of_nonneg_left hexp_le (pow_nonneg hc_pos.le (n + 1))
    have hdiv := div_le_div_of_nonneg_right hmul (show (0 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 by positivity)
    refine le_trans ?_ hdiv
    have : Y * (c ^ (n + 1) / ((n : ℝ) + 1)) =
        c ^ (n + 1) * (((n : ℝ) + 1) * Y) / ((n : ℝ) + 1) ^ 2 := by
      field_simp [hn.ne']
    rw [this]
  rw [uRemainderVal_def, ellConst_mul_sqrt_eq hα]
  have hcoeff : 0 < 1 / (4 * α) := by positivity
  have h1 : -(1 / (4 * α)) *
        ((TauCeti.Polylog.polylog 2 (r : ℂ)).re - (TauCeti.Polylog.polylog 2 (c : ℂ)).re) ≤
      -(1 / (4 * α)) * (Y * (-Real.log (1 - c))) := by
    nlinarith
  dsimp only [r, c, Y] at h1 ⊢
  have h1' : -(1 / (4 * α)) *
        (TauCeti.Polylog.polylog 2
          (((8 * Real.pi / M) * Real.exp (Real.sqrt (2 * α * V₀)) : ℝ) : ℂ)).re +
      (1 / (4 * α)) * (TauCeti.Polylog.polylog 2 ((8 * Real.pi / M : ℝ) : ℂ)).re ≤
      Real.sqrt (2 * α * V₀) / (4 * α) * Real.log (1 - 8 * Real.pi / M) := by
    calc -(1 / (4 * α)) *
            (TauCeti.Polylog.polylog 2
              (((8 * Real.pi / M) * Real.exp (Real.sqrt (2 * α * V₀)) : ℝ) : ℂ)).re +
          (1 / (4 * α)) * (TauCeti.Polylog.polylog 2 ((8 * Real.pi / M : ℝ) : ℂ)).re
        = -(1 / (4 * α)) *
            ((TauCeti.Polylog.polylog 2
              (((8 * Real.pi / M) * Real.exp (Real.sqrt (2 * α * V₀)) : ℝ) : ℂ)).re -
              (TauCeti.Polylog.polylog 2 ((8 * Real.pi / M : ℝ) : ℂ)).re) := by ring
      _ ≤ -(1 / (4 * α)) * (Real.sqrt (2 * α * V₀) * -Real.log (1 - 8 * Real.pi / M)) := h1
      _ = Real.sqrt (2 * α * V₀) / (4 * α) * Real.log (1 - 8 * Real.pi / M) := by ring
  exact h1'

/-! ### 3. First Comparison Between $K$ and $L$ via $Y_0$ -/

private def phiY0 (Y : ℝ) : ℝ :=
  ((1 / 2 : ℝ) * Y - 1) * Real.exp Y + 1

private lemma strictMonoOn_phiY0 : StrictMonoOn phiY0 (Ici 1) := by
  have hcont : ContinuousOn phiY0 (Ici 1) := by
    change ContinuousOn (fun Y : ℝ ↦ ((1 / 2 : ℝ) * Y - 1) * Real.exp Y + 1) (Ici 1)
    fun_prop
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) hcont fun Y hY ↦ ?_
  rw [interior_Ici] at hY
  have hderiv : HasDerivAt phiY0 ((1 / 2 : ℝ) * (Y - 1) * Real.exp Y) Y := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t - 1) (1 / 2 : ℝ) Y := by
      simpa using ((hasDerivAt_id Y).const_mul (1 / 2 : ℝ)).sub_const 1
    refine ((h1.mul (Real.hasDerivAt_exp Y)).add_const 1).congr_deriv ?_
    ring
  rw [hderiv.deriv]
  have hY1 : 0 < Y - 1 := sub_pos.mpr hY
  positivity

/-- Existence and uniqueness of the threshold $Y_0 > 1$ solving
$(\frac{1}{2} Y_0 - 1) e^{Y_0} + 1 = 0$. -/
theorem existsUnique_rootY0 :
    ∃! Y₀ : ℝ, 1 < Y₀ ∧ ((1 / 2 : ℝ) * Y₀ - 1) * Real.exp Y₀ + 1 = 0 := by
  have h1 : phiY0 1 < 0 := by
    dsimp only [phiY0]
    have he : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
    linarith
  have h2 : 0 < phiY0 2 := by
    dsimp only [phiY0]
    norm_num
  have hcont : ContinuousOn phiY0 (Icc 1 2) := by
    change ContinuousOn (fun Y : ℝ ↦ ((1 / 2 : ℝ) * Y - 1) * Real.exp Y + 1) (Icc 1 2)
    fun_prop
  obtain ⟨Y₀, hY₀_mem, hY₀_eq⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hcont
    ⟨h1.le, h2.le⟩
  have hY₀_gt : 1 < Y₀ := lt_of_le_of_ne hY₀_mem.1 fun h ↦ by
    rw [← h] at hY₀_eq
    linarith
  refine ⟨Y₀, ⟨hY₀_gt, hY₀_eq⟩, ?_⟩
  rintro Y ⟨hY_gt, hY_eq⟩
  exact strictMonoOn_phiY0.injOn hY_gt.le hY₀_gt.le (hY_eq.trans hY₀_eq.symm)

/-- The unique root $Y_0 > 1$ of $(\frac{1}{2} Y_0 - 1) e^{Y_0} + 1 = 0$. -/
def rootY0 : ℝ :=
  existsUnique_rootY0.choose

/-- Lower bound $1 < Y_0$. -/
theorem rootY0_gt_one : 1 < rootY0 :=
  existsUnique_rootY0.choose_spec.1.1

/-- Defining equation $(\frac{1}{2} Y_0 - 1) e^{Y_0} + 1 = 0$. -/
theorem rootY0_eq : ((1 / 2 : ℝ) * rootY0 - 1) * Real.exp rootY0 + 1 = 0 :=
  existsUnique_rootY0.choose_spec.1.2

/-- Upper bound $Y_0 < 2$. -/
theorem rootY0_lt_two : rootY0 < 2 := by
  by_contra hle
  push Not at hle
  have hmono := strictMonoOn_phiY0.monotoneOn (show (2 : ℝ) ∈ Ici 1 by norm_num)
    rootY0_gt_one.le hle
  have h2 : phiY0 2 = 1 := by dsimp only [phiY0]; norm_num
  have hr : phiY0 rootY0 = 0 := rootY0_eq
  linarith

/-- Whenever $Y_0 < \sqrt{2\alpha V_0} < \ln(M / (8\pi))$, the logarithmic upper bound
strictly improves the elementary bound: $K(\alpha, M, V_0) < L(\alpha, M, V_0)$. -/
theorem kBoundVal_lt_lBoundVal_of_rootY0_lt {α M V₀ : ℝ} (hα : 0 < α) (hM : 8 * Real.pi < M)
    (hY0 : rootY0 < Real.sqrt (2 * α * V₀))
    (hY : Real.sqrt (2 * α * V₀) < Real.log (M / (8 * Real.pi))) :
    kBoundVal α M V₀ < lBoundVal α M V₀ := by
  let Z : ℝ := Real.sqrt (2 * α * V₀)
  have hZ_gt1 : 1 < Z := rootY0_gt_one.trans hY0
  have hZ_pos : 0 < Z := zero_lt_one.trans hZ_gt1
  have h2aV_pos : 0 < 2 * α * V₀ := Real.sqrt_pos.mp hZ_pos
  have hV0_pos : 0 < V₀ := by nlinarith
  have hZ_sq : Z ^ 2 = 2 * α * V₀ := Real.sq_sqrt h2aV_pos.le
  have hden_pos : 0 < M - 8 * Real.pi * Real.exp Z := sub_pos.mpr (eight_pi_mul_exp_lt hM hY)
  have hM8_pos : 0 < M - 8 * Real.pi := sub_pos.mpr hM
  have hphi_pos : 0 < phiY0 Z := by
    rw [← show phiY0 rootY0 = 0 from rootY0_eq]
    exact strictMonoOn_phiY0 rootY0_gt_one.le hZ_gt1.le hY0
  have hexp_lt : Real.exp Z - 1 < (1 / 2 : ℝ) * Z * Real.exp Z := by
    dsimp only [phiY0] at hphi_pos
    linarith
  have hlog_le :
      Real.log ((M - 8 * Real.pi) / (M - 8 * Real.pi * Real.exp Z)) ≤
        (8 * Real.pi * (Real.exp Z - 1)) / (M - 8 * Real.pi * Real.exp Z) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hM8_pos hden_pos)
    have hsub : (M - 8 * Real.pi) / (M - 8 * Real.pi * Real.exp Z) - 1 =
        (8 * Real.pi * (Real.exp Z - 1)) / (M - 8 * Real.pi * Real.exp Z) := by
      field_simp [hden_pos.ne']
      ring
    rwa [hsub] at h
  have hK_le :
      kBoundVal α M V₀ ≤
        (Z / (4 * α)) * ((8 * Real.pi * (Real.exp Z - 1)) / (M - 8 * Real.pi * Real.exp Z)) := by
    rw [kBoundVal_def, ellConst_mul_sqrt_eq hα]
    exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
  have hL_eq :
      lBoundVal α M V₀ =
        (Z / (4 * α)) * ((8 * Real.pi * ((1 / 2 : ℝ) * Z * Real.exp Z)) /
          (M - 8 * Real.pi * Real.exp Z)) := by
    rw [lBoundVal_def]
    have hexp_ne : Real.exp Z ≠ 0 := (Real.exp_pos Z).ne'
    have hden_neg_ne : M * Real.exp (-Z) - 8 * Real.pi ≠ 0 := (denom_exp_neg_pos hM hY).ne'
    have hmul_exp : (M * Real.exp (-Z) - 8 * Real.pi) * Real.exp Z =
        M - 8 * Real.pi * Real.exp Z := by
      rw [sub_mul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    change 2 * Real.pi * V₀ / (M * Real.exp (-Z) - 8 * Real.pi) = _
    rw [div_eq_iff hden_neg_ne]
    calc 2 * Real.pi * V₀
        = (Z / (4 * α)) * (8 * Real.pi * ((1 / 2 : ℝ) * Z)) := by
          field_simp [hα.ne']
          nlinarith [hZ_sq]
      _ = (Z / (4 * α)) * ((8 * Real.pi * ((1 / 2 : ℝ) * Z * Real.exp Z)) /
            (M - 8 * Real.pi * Real.exp Z)) * (M * Real.exp (-Z) - 8 * Real.pi) := by
          rw [mul_assoc, div_mul_eq_mul_div, ← hmul_exp]
          field_simp [hα.ne', hden_neg_ne, hexp_ne]
  have hstrict :
      (Z / (4 * α)) * ((8 * Real.pi * (Real.exp Z - 1)) / (M - 8 * Real.pi * Real.exp Z)) <
        (Z / (4 * α)) * ((8 * Real.pi * ((1 / 2 : ℝ) * Z * Real.exp Z)) /
          (M - 8 * Real.pi * Real.exp Z)) := by
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hexp_lt (by positivity)) hden_pos
  rw [hL_eq]
  exact hK_le.trans_lt hstrict

/-! ### 4. Exact Comparison via $Y_2(M)$ and $Y_1(M)$, and Bounds on $Y_2(M)$ -/

private def rFunc (M Y : ℝ) : ℝ :=
  Y - 1 + (8 * Real.pi / M) * Real.exp Y

private def hFunc (M Y : ℝ) : ℝ :=
  (4 * Real.pi * Y * Real.exp Y) / (M - 8 * Real.pi * Real.exp Y) -
    Real.log ((M - 8 * Real.pi) / (M - 8 * Real.pi * Real.exp Y))

private lemma strictMono_rFunc {M : ℝ} (hM : 8 * Real.pi < M) : StrictMono (rFunc M) := by
  intro x y hxy
  have hMpos : 0 < M := by linarith [Real.pi_pos]
  have hc : 0 < 8 * Real.pi / M := by positivity
  have hexp : Real.exp x < Real.exp y := Real.exp_lt_exp.mpr hxy
  dsimp only [rFunc]
  nlinarith

/-- Existence and uniqueness of $Y_2(M) \in (0, \ln(M / (8\pi)))$ solving
$Y - 1 + \frac{8\pi}{M} e^Y = 0$ for $M > 8\pi$. -/
theorem existsUnique_rootY2 {M : ℝ} (hM : 8 * Real.pi < M) :
    ∃! Y : ℝ, Y ∈ Ioo 0 (Real.log (M / (8 * Real.pi))) ∧
      Y - 1 + (8 * Real.pi / M) * Real.exp Y = 0 := by
  have hMpos : 0 < M := by linarith [Real.pi_pos]
  have hlog_pos : 0 < Real.log (M / (8 * Real.pi)) := log_mass_ratio_pos hM
  have hr0 : rFunc M 0 < 0 := by
    dsimp only [rFunc]
    rw [Real.exp_zero, mul_one]
    have : 8 * Real.pi / M < 1 := (div_lt_one hMpos).mpr hM
    linarith
  have hrL : 0 < rFunc M (Real.log (M / (8 * Real.pi))) := by
    dsimp only [rFunc]
    rw [Real.exp_log (div_pos hMpos (by positivity))]
    have hmul : 8 * Real.pi / M * (M / (8 * Real.pi)) = 1 := by
      field_simp [hMpos.ne', Real.pi_pos.ne']
    linarith
  have hcont : ContinuousOn (rFunc M) (Icc 0 (Real.log (M / (8 * Real.pi)))) := by
    change ContinuousOn (fun Y : ℝ ↦ Y - 1 + (8 * Real.pi / M) * Real.exp Y) _
    fun_prop
  obtain ⟨Y, hY_mem, hY_eq⟩ := intermediate_value_Icc hlog_pos.le hcont ⟨hr0.le, hrL.le⟩
  have hY0 : 0 < Y := lt_of_le_of_ne hY_mem.1 fun h ↦ by
    rw [← h] at hY_eq
    linarith
  have hYL : Y < Real.log (M / (8 * Real.pi)) := lt_of_le_of_ne hY_mem.2 fun h ↦ by
    rw [h] at hY_eq
    linarith
  refine ⟨Y, ⟨⟨hY0, hYL⟩, hY_eq⟩, ?_⟩
  rintro Z ⟨_, hZ_eq⟩
  exact (strictMono_rFunc hM).injective (hZ_eq.trans hY_eq.symm)

/-- The unique root $Y_2(M) \in (0, \ln(M / (8\pi)))$ of $Y - 1 + \frac{8\pi}{M} e^Y = 0$
(defaulting to $0$ when $M \le 8\pi$). -/
def rootY2 (M : ℝ) : ℝ := by
  classical
  exact if hM : 8 * Real.pi < M then (existsUnique_rootY2 hM).choose else 0

/-- Membership $Y_2(M) \in (0, \ln(M / (8\pi)))$ for $M > 8\pi$. -/
theorem rootY2_mem_Ioo {M : ℝ} (hM : 8 * Real.pi < M) :
    rootY2 M ∈ Ioo 0 (Real.log (M / (8 * Real.pi))) := by
  classical
  simp only [rootY2, hM, ↓reduceDIte]
  exact (existsUnique_rootY2 hM).choose_spec.1.1

/-- Defining equation $Y_2(M) - 1 + \frac{8\pi}{M} e^{Y_2(M)} = 0$ for $M > 8\pi$. -/
theorem rootY2_eq {M : ℝ} (hM : 8 * Real.pi < M) :
    rootY2 M - 1 + (8 * Real.pi / M) * Real.exp (rootY2 M) = 0 := by
  classical
  simp only [rootY2, hM, ↓reduceDIte]
  exact (existsUnique_rootY2 hM).choose_spec.1.2

/-- Upper bound $Y_2(M) < 1$ for $M > 8\pi$. -/
theorem rootY2_lt_one {M : ℝ} (hM : 8 * Real.pi < M) : rootY2 M < 1 := by
  have hMpos : 0 < M := by linarith [Real.pi_pos]
  have hpos : 0 < (8 * Real.pi / M) * Real.exp (rootY2 M) := by positivity
  linarith [rootY2_eq hM]

private lemma hasDerivAt_hFunc {M Y : ℝ} (hM : 8 * Real.pi < M)
    (hY : Y < Real.log (M / (8 * Real.pi))) :
    HasDerivAt (hFunc M)
      ((4 * Real.pi * M * Real.exp Y) / (M - 8 * Real.pi * Real.exp Y) ^ 2 * rFunc M Y) Y := by
  have hMpos : 0 < M := by linarith [Real.pi_pos]
  have hden : 0 < M - 8 * Real.pi * Real.exp Y := sub_pos.mpr (eight_pi_mul_exp_lt hM hY)
  have hM8 : 0 < M - 8 * Real.pi := sub_pos.mpr hM
  have hnum : HasDerivAt (fun t : ℝ ↦ 4 * Real.pi * t * Real.exp t)
      (4 * Real.pi * Real.exp Y + 4 * Real.pi * Y * Real.exp Y) Y := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 4 * Real.pi * t) (4 * Real.pi) Y := by
      simpa using (hasDerivAt_id Y).const_mul (4 * Real.pi)
    exact (h1.mul (Real.hasDerivAt_exp Y)).congr_deriv (by ring)
  have hden_d : HasDerivAt (fun t : ℝ ↦ M - 8 * Real.pi * Real.exp t)
      (-(8 * Real.pi * Real.exp Y)) Y := by
    simpa using ((Real.hasDerivAt_exp Y).const_mul (8 * Real.pi)).const_sub M
  have hfrac := hnum.div hden_d hden.ne'
  have hquot : HasDerivAt (fun t : ℝ ↦ (M - 8 * Real.pi) / (M - 8 * Real.pi * Real.exp t))
      (((M - 8 * Real.pi) * (8 * Real.pi * Real.exp Y)) /
        (M - 8 * Real.pi * Real.exp Y) ^ 2) Y := by
    refine ((hasDerivAt_const Y (M - 8 * Real.pi)).div hden_d hden.ne').congr_deriv ?_
    ring
  have hlog :
      HasDerivAt (fun t : ℝ ↦ Real.log ((M - 8 * Real.pi) / (M - 8 * Real.pi * Real.exp t)))
        ((8 * Real.pi * Real.exp Y) / (M - 8 * Real.pi * Real.exp Y)) Y := by
    refine (hquot.log (div_pos hM8 hden).ne').congr_deriv ?_
    field_simp [hM8.ne', hden.ne']
  refine (hfrac.sub hlog).congr_deriv ?_
  dsimp only [rFunc]
  field_simp [hMpos.ne', hden.ne']
  ring

private lemma continuousOn_hFunc {M : ℝ} (hM : 8 * Real.pi < M) :
    ContinuousOn (hFunc M) (Iio (Real.log (M / (8 * Real.pi)))) :=
  fun _ hY ↦ (hasDerivAt_hFunc hM hY).continuousAt.continuousWithinAt

private lemma strictAntiOn_hFunc_left {M : ℝ} (hM : 8 * Real.pi < M) :
    StrictAntiOn (hFunc M) (Icc 0 (rootY2 M)) := by
  have hY2 := rootY2_mem_Ioo hM
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 (rootY2 M))
    ((continuousOn_hFunc hM).mono fun _ hy ↦ hy.2.trans_lt hY2.2) fun Y hY ↦ ?_
  rw [interior_Icc] at hY
  have hYL : Y < Real.log (M / (8 * Real.pi)) := hY.2.trans hY2.2
  rw [(hasDerivAt_hFunc hM hYL).deriv]
  have hR : rFunc M Y < 0 := by
    rw [← show rFunc M (rootY2 M) = 0 from rootY2_eq hM]
    exact strictMono_rFunc hM hY.2
  have hMpos : 0 < M := by linarith [Real.pi_pos]
  have hden : 0 < M - 8 * Real.pi * Real.exp Y := sub_pos.mpr (eight_pi_mul_exp_lt hM hYL)
  exact mul_neg_of_pos_of_neg (by positivity) hR

private lemma strictMonoOn_hFunc_right {M : ℝ} (hM : 8 * Real.pi < M) :
    StrictMonoOn (hFunc M) (Ico (rootY2 M) (Real.log (M / (8 * Real.pi)))) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico _ _)
    ((continuousOn_hFunc hM).mono fun _ hy ↦ hy.2) fun Y hY ↦ ?_
  rw [interior_Ico] at hY
  rw [(hasDerivAt_hFunc hM hY.2).deriv]
  have hR : 0 < rFunc M Y := by
    rw [← show rFunc M (rootY2 M) = 0 from rootY2_eq hM]
    exact strictMono_rFunc hM hY.1
  have hMpos : 0 < M := by linarith [Real.pi_pos]
  have hden : 0 < M - 8 * Real.pi * Real.exp Y := sub_pos.mpr (eight_pi_mul_exp_lt hM hY.2)
  exact mul_pos (by positivity) hR

private lemma hFunc_zero {M : ℝ} (hM : 8 * Real.pi < M) : hFunc M 0 = 0 := by
  dsimp only [hFunc]
  have hM8 : M - 8 * Real.pi ≠ 0 := (sub_pos.mpr hM).ne'
  simp [div_self hM8]

private lemma exists_pos_hFunc {M : ℝ} (hM : 8 * Real.pi < M) :
    ∃ Y ∈ Ioo (rootY2 M) (Real.log (M / (8 * Real.pi))), 0 < hFunc M Y := by
  have hY2 := rootY2_mem_Ioo hM
  have hM8 : 0 < M - 8 * Real.pi := sub_pos.mpr hM
  have hD2 : 0 < M - 8 * Real.pi * Real.exp (rootY2 M) :=
    sub_pos.mpr (eight_pi_mul_exp_lt hM hY2.2)
  let A : ℝ := 4 * Real.pi * rootY2 M * Real.exp (rootY2 M)
  let B : ℝ := 2 * Real.sqrt (M - 8 * Real.pi)
  have hA : 0 < A := by
    dsimp only [A]
    have := hY2.1
    positivity
  have hB : 0 < B := by
    dsimp only [B]
    positivity
  let δ : ℝ := (1 / 2 : ℝ) * min (M - 8 * Real.pi * Real.exp (rootY2 M)) ((A / B) ^ 2)
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    exact mul_pos (by norm_num) (lt_min hD2 (by positivity))
  have hδ_lt_D2 : δ < M - 8 * Real.pi * Real.exp (rootY2 M) := by
    have : min (M - 8 * Real.pi * Real.exp (rootY2 M)) ((A / B) ^ 2) ≤
        M - 8 * Real.pi * Real.exp (rootY2 M) := min_le_left _ _
    dsimp only [δ]
    linarith
  have hδ_lt_AB : δ < (A / B) ^ 2 := by
    have : min (M - 8 * Real.pi * Real.exp (rootY2 M)) ((A / B) ^ 2) ≤ (A / B) ^ 2 :=
      min_le_right _ _
    have hAB_pos : 0 < (A / B) ^ 2 := by positivity
    dsimp only [δ]
    linarith
  have hMδ_gt : 8 * Real.pi * Real.exp (rootY2 M) < M - δ := by linarith
  have hMδ_pos : 0 < M - δ := by
    linarith [show 0 < 8 * Real.pi * Real.exp (rootY2 M) by positivity]
  let Y : ℝ := Real.log ((M - δ) / (8 * Real.pi))
  have hexpY : Real.exp Y = (M - δ) / (8 * Real.pi) :=
    Real.exp_log (div_pos hMδ_pos (by positivity))
  have h8expY : 8 * Real.pi * Real.exp Y = M - δ := by
    rw [hexpY]
    field_simp [Real.pi_pos.ne']
  have hY2_lt : rootY2 M < Y := by
    rw [← Real.exp_lt_exp, hexpY, lt_div_iff₀' (by positivity)]
    exact hMδ_gt
  have hY_lt : Y < Real.log (M / (8 * Real.pi)) := by
    refine Real.log_lt_log (div_pos hMδ_pos (by positivity)) ?_
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  refine ⟨Y, ⟨hY2_lt, hY_lt⟩, ?_⟩
  dsimp only [hFunc]
  rw [h8expY, sub_sub_cancel]
  have hlog_lt : Real.log ((M - 8 * Real.pi) / δ) < B / Real.sqrt δ := by
    have hsq : (Real.sqrt ((M - 8 * Real.pi) / δ)) ^ 2 = (M - 8 * Real.pi) / δ :=
      Real.sq_sqrt (div_pos hM8 hδ_pos).le
    have h1 :
        Real.log ((M - 8 * Real.pi) / δ) = 2 * Real.log (Real.sqrt ((M - 8 * Real.pi) / δ)) := by
      nth_rw 1 [← hsq]
      rw [Real.log_pow]
      push_cast
      rfl
    have h2 : Real.log (Real.sqrt ((M - 8 * Real.pi) / δ)) ≤
        Real.sqrt ((M - 8 * Real.pi) / δ) - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (div_pos hM8 hδ_pos))
    rw [h1]
    rw [Real.sqrt_div hM8.le] at h2 ⊢
    dsimp only [B]
    rw [mul_div_assoc]
    linarith
  have hA_lt : A / δ < 4 * Real.pi * Y * Real.exp Y / δ := by
    refine div_lt_div_of_pos_right ?_ hδ_pos
    dsimp only [A]
    have hexp_lt : Real.exp (rootY2 M) < Real.exp Y := Real.exp_lt_exp.mpr hY2_lt
    have h1 : 4 * Real.pi * rootY2 M < 4 * Real.pi * Y :=
      mul_lt_mul_of_pos_left hY2_lt (by positivity)
    exact mul_lt_mul'' h1 hexp_lt (by have := hY2.1; positivity) (Real.exp_pos _).le
  have hsqrt_lt : Real.sqrt δ < A / B := (Real.sqrt_lt' (div_pos hA hB)).mpr hδ_lt_AB
  have hBA : B / Real.sqrt δ < A / δ := by
    have hsq : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt hδ_pos.le
    have hmul : B * Real.sqrt δ < A := (lt_div_iff₀' hB).mp hsqrt_lt
    rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr hδ_pos) hδ_pos]
    calc B * δ = B * (Real.sqrt δ * Real.sqrt δ) := by rw [hsq]
      _ = (B * Real.sqrt δ) * Real.sqrt δ := by ring
      _ < A * Real.sqrt δ := mul_lt_mul_of_pos_right hmul (Real.sqrt_pos.mpr hδ_pos)
  linarith

/-- Existence and uniqueness of $Y_1(M) \in (Y_2(M), \ln(M / (8\pi)))$ solving
$\frac{4\pi Y e^Y}{M - 8\pi e^Y} = \ln\bigl(\frac{M - 8\pi}{M - 8\pi e^Y}\bigr)$. -/
theorem existsUnique_rootY1 {M : ℝ} (hM : 8 * Real.pi < M) :
    ∃! Y : ℝ, Y ∈ Ioo (rootY2 M) (Real.log (M / (8 * Real.pi))) ∧
      (4 * Real.pi * Y * Real.exp Y) / (M - 8 * Real.pi * Real.exp Y) =
        Real.log ((M - 8 * Real.pi) / (M - 8 * Real.pi * Real.exp Y)) := by
  have hY2 := rootY2_mem_Ioo hM
  have hH2_neg : hFunc M (rootY2 M) < 0 := by
    rw [← hFunc_zero hM]
    exact strictAntiOn_hFunc_left hM ⟨le_rfl, hY2.1.le⟩ ⟨hY2.1.le, le_rfl⟩ hY2.1
  obtain ⟨Yp, hYp_mem, hHp_pos⟩ := exists_pos_hFunc hM
  have hcont : ContinuousOn (hFunc M) (Icc (rootY2 M) Yp) :=
    (continuousOn_hFunc hM).mono fun _ hy ↦ hy.2.trans_lt hYp_mem.2
  obtain ⟨Y₁, hY₁_mem, hY₁_zero⟩ := intermediate_value_Icc hYp_mem.1.le hcont
    ⟨hH2_neg.le, hHp_pos.le⟩
  have hY₁_gt : rootY2 M < Y₁ := lt_of_le_of_ne hY₁_mem.1 fun h ↦ by
    rw [← h] at hY₁_zero
    linarith
  have hY₁_lt : Y₁ < Real.log (M / (8 * Real.pi)) := hY₁_mem.2.trans_lt hYp_mem.2
  refine ⟨Y₁, ⟨⟨hY₁_gt, hY₁_lt⟩, sub_eq_zero.mp hY₁_zero⟩, ?_⟩
  rintro Z ⟨hZ_mem, hZ_eq⟩
  exact (strictMonoOn_hFunc_right hM).injOn ⟨hZ_mem.1.le, hZ_mem.2⟩ ⟨hY₁_gt.le, hY₁_lt⟩
    ((sub_eq_zero.mpr hZ_eq).trans hY₁_zero.symm)

/-- The unique root $Y_1(M) \in (Y_2(M), \ln(M / (8\pi)))$ of the $K = L$ comparison equation
(defaulting to $0$ when $M \le 8\pi$). -/
def rootY1 (M : ℝ) : ℝ := by
  classical
  exact if hM : 8 * Real.pi < M then (existsUnique_rootY1 hM).choose else 0

/-- Membership $Y_1(M) \in (Y_2(M), \ln(M / (8\pi)))$ for $M > 8\pi$. -/
theorem rootY1_mem_Ioo {M : ℝ} (hM : 8 * Real.pi < M) :
    rootY1 M ∈ Ioo (rootY2 M) (Real.log (M / (8 * Real.pi))) := by
  classical
  simp only [rootY1, hM, ↓reduceDIte]
  exact (existsUnique_rootY1 hM).choose_spec.1.1

/-- Defining equation of $Y_1(M)$ for $M > 8\pi$. -/
theorem rootY1_eq {M : ℝ} (hM : 8 * Real.pi < M) :
    (4 * Real.pi * rootY1 M * Real.exp (rootY1 M)) / (M - 8 * Real.pi * Real.exp (rootY1 M)) =
      Real.log ((M - 8 * Real.pi) / (M - 8 * Real.pi * Real.exp (rootY1 M))) := by
  classical
  simp only [rootY1, hM, ↓reduceDIte]
  exact (existsUnique_rootY1 hM).choose_spec.1.2

/-- Uniqueness of $Y_1(M)$ on the full open interval $(0, \ln(M / (8\pi)))$. -/
theorem rootY1_unique_on_Ioo {M Y : ℝ} (hM : 8 * Real.pi < M)
    (hY : Y ∈ Ioo 0 (Real.log (M / (8 * Real.pi))))
    (heq : (4 * Real.pi * Y * Real.exp Y) / (M - 8 * Real.pi * Real.exp Y) =
      Real.log ((M - 8 * Real.pi) / (M - 8 * Real.pi * Real.exp Y))) :
    Y = rootY1 M := by
  have hY2 := rootY2_mem_Ioo hM
  have hY1 := rootY1_mem_Ioo hM
  have hH0 : hFunc M Y = 0 := sub_eq_zero.mpr heq
  have hgt : rootY2 M < Y := by
    by_contra hle
    push Not at hle
    have hneg : hFunc M Y < 0 := by
      rw [← hFunc_zero hM]
      exact strictAntiOn_hFunc_left hM ⟨le_rfl, hY2.1.le⟩ ⟨hY.1.le, hle⟩ hY.1
    linarith
  exact (strictMonoOn_hFunc_right hM).injOn ⟨hgt.le, hY.2⟩ ⟨hY1.1.le, hY1.2⟩
    (hH0.trans (sub_eq_zero.mpr (rootY1_eq hM)).symm)

private lemma lBoundVal_sub_kBoundVal_eq {α M V₀ : ℝ} (hα : 0 < α) (hM : 8 * Real.pi < M)
    (hV0 : 0 < V₀) (hV : V₀ < (1 / (2 * α)) * (Real.log (M / (8 * Real.pi))) ^ 2) :
    lBoundVal α M V₀ - kBoundVal α M V₀ =
      (Real.sqrt (2 * α * V₀) / (4 * α)) * hFunc M (Real.sqrt (2 * α * V₀)) := by
  let Y : ℝ := Real.sqrt (2 * α * V₀)
  have hY : Y < Real.log (M / (8 * Real.pi)) := sqrt_lt_log_of_lt_bound hα hM hV
  have hY_sq : Y ^ 2 = 2 * α * V₀ := Real.sq_sqrt (by positivity)
  have hden_pos : 0 < M - 8 * Real.pi * Real.exp Y := sub_pos.mpr (eight_pi_mul_exp_lt hM hY)
  have hden_neg : M * Real.exp (-Y) - 8 * Real.pi ≠ 0 := (denom_exp_neg_pos hM hY).ne'
  have hexp_ne : Real.exp Y ≠ 0 := (Real.exp_pos Y).ne'
  have hmul_exp : (M * Real.exp (-Y) - 8 * Real.pi) * Real.exp Y =
      M - 8 * Real.pi * Real.exp Y := by
    rw [sub_mul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hL : lBoundVal α M V₀ =
      (Y / (4 * α)) * ((4 * Real.pi * Y * Real.exp Y) / (M - 8 * Real.pi * Real.exp Y)) := by
    rw [lBoundVal_def]
    change 2 * Real.pi * V₀ / (M * Real.exp (-Y) - 8 * Real.pi) = _
    rw [div_eq_iff hden_neg]
    calc 2 * Real.pi * V₀
        = (Y / (4 * α)) * (4 * Real.pi * Y) := by
          field_simp [hα.ne']
          nlinarith [hY_sq]
      _ = (Y / (4 * α)) * ((4 * Real.pi * Y * Real.exp Y) / (M - 8 * Real.pi * Real.exp Y)) *
            (M * Real.exp (-Y) - 8 * Real.pi) := by
          rw [mul_assoc, div_mul_eq_mul_div, ← hmul_exp]
          have hden_neg' : M * Real.exp (-Y) - Real.pi * 8 ≠ 0 := by
            simpa [mul_comm] using hden_neg
          field_simp [hα.ne', hden_neg, hden_neg', hexp_ne]
  rw [hL, kBoundVal_def, ellConst_mul_sqrt_eq hα]
  dsimp only [hFunc]
  ring

/-- Exact comparison between $K$ and $L$: for $\alpha > 0$, $M > 8\pi$, and
$0 < V_0 < \frac{1}{2\alpha} \ln^2(M / (8\pi))$, one has
$K(\alpha, M, V_0) \le L(\alpha, M, V_0) \iff Y_1(M) \le \sqrt{2\alpha V_0}$. -/
theorem kBoundVal_le_lBoundVal_iff {α M V₀ : ℝ} (hα : 0 < α) (hM : 8 * Real.pi < M)
    (hV0 : 0 < V₀) (hV : V₀ < (1 / (2 * α)) * (Real.log (M / (8 * Real.pi))) ^ 2) :
    kBoundVal α M V₀ ≤ lBoundVal α M V₀ ↔ rootY1 M ≤ Real.sqrt (2 * α * V₀) := by
  let Y : ℝ := Real.sqrt (2 * α * V₀)
  have hY0 : 0 < Y := Real.sqrt_pos.mpr (by positivity)
  have hYL : Y < Real.log (M / (8 * Real.pi)) := sqrt_lt_log_of_lt_bound hα hM hV
  have hY2 := rootY2_mem_Ioo hM
  have hY1 := rootY1_mem_Ioo hM
  have hH1 : hFunc M (rootY1 M) = 0 := sub_eq_zero.mpr (rootY1_eq hM)
  have hdiff := lBoundVal_sub_kBoundVal_eq hα hM hV0 hV
  have hcoeff : 0 < Y / (4 * α) := by positivity
  rw [← sub_nonneg, hdiff, mul_nonneg_iff_of_pos_left hcoeff]
  constructor
  · intro hnn
    by_contra hlt
    push Not at hlt
    have hneg : hFunc M Y < 0 := by
      by_cases hle : Y ≤ rootY2 M
      · rw [← hFunc_zero hM]
        exact strictAntiOn_hFunc_left hM ⟨le_rfl, hY2.1.le⟩ ⟨hY0.le, hle⟩ hY0
      · push Not at hle
        rw [← hH1]
        exact strictMonoOn_hFunc_right hM ⟨hle.le, hYL⟩ ⟨hY1.1.le, hY1.2⟩ hlt
    linarith
  · intro hle
    rw [← hH1]
    exact (strictMonoOn_hFunc_right hM).monotoneOn ⟨hY1.1.le, hY1.2⟩
      ⟨hY1.1.le.trans hle, hYL⟩ hle

/-- Equality case in the comparison between $K$ and $L$:
$K(\alpha, M, V_0) = L(\alpha, M, V_0) \iff Y_1(M) = \sqrt{2\alpha V_0}$. -/
theorem kBoundVal_eq_lBoundVal_iff {α M V₀ : ℝ} (hα : 0 < α) (hM : 8 * Real.pi < M)
    (hV0 : 0 < V₀) (hV : V₀ < (1 / (2 * α)) * (Real.log (M / (8 * Real.pi))) ^ 2) :
    kBoundVal α M V₀ = lBoundVal α M V₀ ↔ rootY1 M = Real.sqrt (2 * α * V₀) := by
  let Y : ℝ := Real.sqrt (2 * α * V₀)
  have hY0 : 0 < Y := Real.sqrt_pos.mpr (by positivity)
  have hYL : Y < Real.log (M / (8 * Real.pi)) := sqrt_lt_log_of_lt_bound hα hM hV
  have hdiff := lBoundVal_sub_kBoundVal_eq hα hM hV0 hV
  have hcoeff : Y / (4 * α) ≠ 0 := by positivity
  constructor
  · intro heq
    have hH0 : hFunc M Y = 0 := by
      have : (Y / (4 * α)) * hFunc M Y = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hcoeff
    exact (rootY1_unique_on_Ioo hM ⟨hY0, hYL⟩ (sub_eq_zero.mp hH0)).symm
  · intro hY1
    have hH0 : hFunc M Y = 0 := by
      dsimp only [Y]
      rw [← hY1]
      exact sub_eq_zero.mpr (rootY1_eq hM)
    have : lBoundVal α M V₀ - kBoundVal α M V₀ = 0 := by rw [hdiff, hH0, mul_zero]
    linarith

/-- Explicit lower bound $B_1(M) = \ln\bigl(\frac{2M}{M + 8\pi}\bigr)$ on $Y_2(M)$. -/
def lowerB1 (M : ℝ) : ℝ :=
  Real.log (2 * M / (M + 8 * Real.pi))

/-- Definitional unfolding of `lowerB1`. -/
theorem lowerB1_def (M : ℝ) : lowerB1 M = Real.log (2 * M / (M + 8 * Real.pi)) := by
  rfl

/-- Explicit upper bound $B_2(M) = \frac{1}{2}\bigl(\sqrt{(\frac{M}{4\pi} + 2)^2 +
(\frac{M}{\pi} - 8)} - (\frac{M}{4\pi} + 2)\bigr)$ on $Y_2(M)$. -/
def upperB2 (M : ℝ) : ℝ :=
  (1 / 2) * (Real.sqrt ((M / (4 * Real.pi) + 2) ^ 2 + (M / Real.pi - 8)) -
    (M / (4 * Real.pi) + 2))

/-- Definitional unfolding of `upperB2`. -/
theorem upperB2_def (M : ℝ) :
    upperB2 M =
      (1 / 2) * (Real.sqrt ((M / (4 * Real.pi) + 2) ^ 2 + (M / Real.pi - 8)) -
        (M / (4 * Real.pi) + 2)) :=
  by rfl

/-- Strict lower bound $B_1(M) < Y_2(M)$ for $M > 8\pi$. -/
theorem lowerB1_lt_rootY2 {M : ℝ} (hM : 8 * Real.pi < M) : lowerB1 M < rootY2 M := by
  have hMpos : 0 < M := by linarith [Real.pi_pos]
  have hY2_pos : 0 < rootY2 M := (rootY2_mem_Ioo hM).1
  have hY2_eq := rootY2_eq hM
  have hexp : rootY2 M + 1 < Real.exp (rootY2 M) := Real.add_one_lt_exp hY2_pos.ne'
  have h2lt : 2 < (1 + 8 * Real.pi / M) * Real.exp (rootY2 M) := by linarith
  have hquot : 2 * M / (M + 8 * Real.pi) < Real.exp (rootY2 M) := by
    rw [div_lt_iff₀ (by positivity)]
    have hmul := mul_lt_mul_of_pos_right h2lt hMpos
    have hrew : (1 + 8 * Real.pi / M) * Real.exp (rootY2 M) * M =
        Real.exp (rootY2 M) * (M + 8 * Real.pi) := by
      field_simp [hMpos.ne']
    linarith
  rw [lowerB1_def]
  exact (Real.log_lt_iff_lt_exp (by positivity)).mpr hquot

/-- Strict upper bound $Y_2(M) < B_2(M)$ for $M > 8\pi$. -/
theorem rootY2_lt_upperB2 {M : ℝ} (hM : 8 * Real.pi < M) : rootY2 M < upperB2 M := by
  have hMpos : 0 < M := by linarith [Real.pi_pos]
  have hY2_pos : 0 < rootY2 M := (rootY2_mem_Ioo hM).1
  have hY2_eq := rootY2_eq hM
  have hsum4 := Real.sum_le_exp_of_nonneg hY2_pos.le 4
  have hquad_exp : 1 + rootY2 M + rootY2 M ^ 2 / 2 < Real.exp (rootY2 M) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
      Nat.cast_ofNat] at hsum4
    have h3 : (0 : ℝ) < rootY2 M ^ 3 / (Nat.factorial 3 : ℝ) := by positivity
    linarith
  have hc_pos : 0 < 8 * Real.pi / M := by positivity
  have h1y : (8 * Real.pi / M) * (1 + rootY2 M + rootY2 M ^ 2 / 2) < 1 - rootY2 M := by
    have := mul_lt_mul_of_pos_left hquad_exp hc_pos
    linarith
  have hmul := mul_lt_mul_of_pos_left h1y (show (0 : ℝ) < M / (4 * Real.pi) by positivity)
  have hlhs : M / (4 * Real.pi) * (8 * Real.pi / M * (1 + rootY2 M + rootY2 M ^ 2 / 2)) =
      2 + 2 * rootY2 M + rootY2 M ^ 2 := by
    field_simp [hMpos.ne', Real.pi_pos.ne']
    ring
  rw [hlhs] at hmul
  have hsq_lt : (2 * rootY2 M + (M / (4 * Real.pi) + 2)) ^ 2 <
      (M / (4 * Real.pi) + 2) ^ 2 + (M / Real.pi - 8) := by
    have h4 : 4 * (M / (4 * Real.pi)) = M / Real.pi := by
      field_simp [Real.pi_pos.ne']
    nlinarith
  have hsqrt := Real.lt_sqrt_of_sq_lt hsq_lt
  rw [upperB2_def]
  linarith

/-- Strict monotonicity of $M \mapsto Y_2(M)$ on $(8\pi, \infty)$. -/
theorem strictMonoOn_rootY2 : StrictMonoOn rootY2 (Ioi (8 * Real.pi)) := by
  intro M₁ hM₁ M₂ hM₂ hlt
  have hM₁_pos : 0 < M₁ := by linarith [mem_Ioi.mp hM₁, Real.pi_pos]
  have hM₂_pos : 0 < M₂ := hM₁_pos.trans hlt
  have hdiv : 8 * Real.pi / M₂ < 8 * Real.pi / M₁ :=
    div_lt_div_of_pos_left (by positivity) hM₁_pos hlt
  have hR_lt : rFunc M₂ (rootY2 M₁) < rFunc M₂ (rootY2 M₂) := by
    have h1 := rootY2_eq (mem_Ioi.mp hM₁)
    have h2 := rootY2_eq (mem_Ioi.mp hM₂)
    dsimp only [rFunc] at *
    have hexp : 0 < Real.exp (rootY2 M₁) := Real.exp_pos _
    nlinarith
  exact (strictMono_rFunc (mem_Ioi.mp hM₂)).lt_iff_lt.mp hR_lt

private noncomputable def phiY2 (Y : ℝ) : ℝ :=
  8 * Real.pi * Real.exp Y / (1 - Y)

private lemma phiY2_rootY2 {M : ℝ} (hM : 8 * Real.pi < M) : phiY2 (rootY2 M) = M := by
  have hM0 : 0 < M := lt_trans (by positivity) hM
  have hy1 : 1 - rootY2 M ≠ 0 := sub_ne_zero.mpr (rootY2_lt_one hM).ne'
  have heq := rootY2_eq hM
  dsimp only [phiY2]
  rw [div_eq_iff hy1]
  have heq' : (8 * Real.pi / M) * Real.exp (rootY2 M) = 1 - rootY2 M := by linarith
  calc 8 * Real.pi * Real.exp (rootY2 M)
      = M * ((8 * Real.pi / M) * Real.exp (rootY2 M)) := by field_simp [hM0.ne']
    _ = M * (1 - rootY2 M) := by rw [heq']

private lemma hasDerivAt_phiY2 {Y : ℝ} (hY : Y < 1) :
    HasDerivAt phiY2 (8 * Real.pi * Real.exp Y * (2 - Y) / (1 - Y) ^ 2) Y := by
  have h1Y : 1 - Y ≠ 0 := sub_ne_zero.mpr hY.ne'
  have hnum : HasDerivAt (fun y : ℝ ↦ 8 * Real.pi * Real.exp y) (8 * Real.pi * Real.exp Y) Y :=
    (Real.hasDerivAt_exp Y).const_mul (8 * Real.pi)
  have hden : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) Y := (hasDerivAt_id Y).const_sub 1
  refine (hnum.div hden h1Y).congr_deriv ?_
  field_simp [h1Y]
  ring

private lemma contDiffAt_rootY2 {M : ℝ} (hM : 8 * Real.pi < M) :
    ContDiffAt ℝ ⊤ rootY2 M := by
  set y : ℝ := rootY2 M
  have hy_mem := rootY2_mem_Ioo hM
  have hy_lt1 : y < 1 := rootY2_lt_one hM
  have h1y_ne : 1 - y ≠ 0 := sub_ne_zero.mpr hy_lt1.ne'
  have h2y_pos : 0 < 2 - y := by linarith
  set d : ℝ := 8 * Real.pi * Real.exp y * (2 - y) / (1 - y) ^ 2
  have hd_pos : 0 < d := by dsimp only [d]; positivity
  let e : ℝ ≃L[ℝ] ℝ :=
    { toFun := (d * ·)
      invFun := (d⁻¹ * ·)
      left_inv := fun t ↦ by field_simp [hd_pos.ne']
      right_inv := fun t ↦ by field_simp [hd_pos.ne']
      map_add' := fun a b ↦ mul_add d a b
      map_smul' := fun r a ↦ by simp [smul_eq_mul]; ring
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have hcd : ContDiffAt ℝ ⊤ phiY2 y := by
    change ContDiffAt ℝ ⊤ (fun z : ℝ ↦ 8 * Real.pi * Real.exp z / (1 - z)) y
    fun_prop (disch := exact h1y_ne)
  have hf' : HasFDerivAt phiY2 (e : ℝ →L[ℝ] ℝ) y := by
    have h1 := (hasDerivAt_phiY2 hy_lt1).hasFDerivAt
    have heq : (e : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.toSpanSingleton ℝ d := by
      ext
      simp [e]
    rwa [← heq] at h1
  have hphi : phiY2 y = M := phiY2_rootY2 hM
  let g : ℝ → ℝ := hcd.localInverse hf' (by simp)
  have hg_cd : ContDiffAt ℝ ⊤ g M := by
    have := hcd.to_localInverse hf' (by simp)
    rwa [hphi] at this
  have hg_right : ∀ᶠ m in nhds M, phiY2 (g m) = m := by
    have := (hcd.hasStrictFDerivAt hf' (by simp)).eventually_right_inverse
    rwa [hphi] at this
  have hg_lt1 : ∀ᶠ m in nhds M, g m < 1 := by
    have hval : g M = y := by
      have := hcd.localInverse_apply_image hf' (by simp)
      rwa [hphi] at this
    rw [← hval] at hy_lt1
    exact hg_cd.continuousAt.eventually ((isOpen_Iio (a := (1 : ℝ))).mem_nhds (mem_Iio.mpr hy_lt1))
  have hm_gt : ∀ᶠ m in nhds M, 8 * Real.pi < m :=
    (isOpen_Ioi (a := 8 * Real.pi)).mem_nhds (mem_Ioi.mpr hM)
  have heq : rootY2 =ᶠ[nhds M] g := by
    filter_upwards [hg_right, hg_lt1, hm_gt] with m hm_eq hm_lt1 hm_gt
    have hm0 : 0 < m := lt_trans (by positivity) hm_gt
    have h1g : 1 - g m ≠ 0 := sub_ne_zero.mpr hm_lt1.ne'
    have hgm : rFunc m (g m) = 0 := by
      dsimp only [phiY2] at hm_eq
      have hmul : 8 * Real.pi * Real.exp (g m) = m * (1 - g m) := (div_eq_iff h1g).mp hm_eq
      dsimp only [rFunc]
      have hdiv : 8 * Real.pi / m * Real.exp (g m) = 1 - g m := by
        calc 8 * Real.pi / m * Real.exp (g m)
            = (8 * Real.pi * Real.exp (g m)) / m := by ring
          _ = (m * (1 - g m)) / m := by rw [hmul]
          _ = 1 - g m := mul_div_cancel_left₀ _ hm0.ne'
      linarith
    have hr0 : rFunc m (rootY2 m) = 0 := rootY2_eq hm_gt
    exact (strictMono_rFunc hm_gt).injective (hr0.trans hgm.symm)
  exact hg_cd.congr_of_eventuallyEq heq

/-- Smoothness (`ContDiffOn ℝ ⊤`) of $M \mapsto Y_2(M)$ on $(8\pi, \infty)$. -/
theorem contDiffOn_rootY2 : ContDiffOn ℝ ⊤ rootY2 (Ioi (8 * Real.pi)) :=
  fun _ hM ↦ (contDiffAt_rootY2 hM).contDiffWithinAt

end Papers.arxiv_2506_19582

end

end
