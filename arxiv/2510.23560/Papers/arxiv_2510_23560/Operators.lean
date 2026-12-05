module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asena Çetinkaya and Şahsene Altınkaya,
   "Briot-Bouquet differential subordinations of analytic functions involving the Mittag-Leffler
   function defined in Cardioid domain", arXiv:2510.23560 (v1), https://arxiv.org/abs/2510.23560.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2510_23560.Cardioid
public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import PaperLib.Analysis.Prestarlike.Basic

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Raducanu Mittag-Leffler Operator, Cardioid Class, and Bernardi Operator

Formalizes the normalized Prabhakar kernel $\mathbb{E}^\gamma_{\alpha,\beta}$, the Raducanu
Mittag-Leffler convolution operator $\mathcal{E}^\gamma_{\alpha,\beta}$, its cardioid starlike
class $\mathcal{S}^\gamma_{\alpha,\beta}(h_c)$ (Definition 1.1), the Bernardi–Libera–Livingston
integral operator $\mathcal{L}_\sigma$, contiguous differential and Bernardi-intertwining
identities, polynomial preimages, and Section 3 Briot–Bouquet reductions from Asena Çetinkaya and
Şahsene Altınkaya, *"Briot-Bouquet differential subordinations of analytic functions involving the
Mittag-Leffler function defined in Cardioid domain"* (`arXiv:2510.23560v1`).

## Main declarations

- `prabhakar_one_one`, `normalizedPrabhakar`, `mittagLefflerCoeff`, `mittagLefflerOp`,
  `hasSum_mittagLefflerOp`, `isNormalizedAnalytic_mittagLefflerOp`, `mittagLefflerOp_finset_sum`,
  `exists_poly_mittagLefflerOp_eq`: Prabhakar kernel, Raducanu operator, and polynomial preimages.
- `mul_deriv_mittagLefflerOp_eq`, `dslope_mittagLefflerOp_add_one_gamma_eq`,
  `mul_deriv_mittagLefflerOp_add_one_beta_eq`, `dslope_mittagLefflerOp_add_one_beta_eq`,
  `IsCardioidMittagLefflerStarlike`, `exists_ne_id_isCardioidMittagLefflerStarlike`: recurrences
  and cardioid Mittag-Leffler starlike class.
- `bernardiOp`, `bernardiOp_ofReal_pos`, `hasSum_bernardiOp`, `isNormalizedAnalytic_bernardiOp`,
  `mittagLefflerOp_bernardiOp_eqOn`, `mittagLefflerOp_eqOn_bernardiOp_gamma`,
  `mittagLefflerOp_add_one_beta_eqOn_bernardiOp`, `mul_deriv_bernardiOp_eq`,
  `mul_deriv_mittagLefflerOp_bernardiOp_eq`, `dslope_mittagLefflerOp_bernardiOp_eq`,
  `logDerivNormalized_mittagLefflerOp_add_one_gamma_eq`,
  `logDerivNormalized_mittagLefflerOp_eq_of_add_one_beta`,
  `logDerivNormalized_mittagLefflerOp_eq_of_bernardiOp`: Bernardi operator and Section 3
  Briot–Bouquet reductions.

## Source correspondence

In `arXiv:2510.23560v1`:
- Section 1 (`\label{eq:EABG}`, `\label{eq:sri-tom}`, `\label{eq:recurrence}`,
  `\label{eq:recurrence2}`, `\label{def1.2}`, `\label{eq:def1}`): `prabhakar_one_one`,
  `normalizedPrabhakar`, `mittagLefflerCoeff`, `mittagLefflerOp`, `hasSum_mittagLefflerOp`,
  `isNormalizedAnalytic_mittagLefflerOp`, `mul_deriv_mittagLefflerOp_eq`,
  `dslope_mittagLefflerOp_add_one_gamma_eq`, `mul_deriv_mittagLefflerOp_add_one_beta_eq`,
  `dslope_mittagLefflerOp_add_one_beta_eq`, `IsCardioidMittagLefflerStarlike`,
  `isCardioidMittagLefflerStarlike_id`, `exists_ne_id_isCardioidMittagLefflerStarlike`.
- Section 2 (`\label{eq:bernardi}`, `\label{eq:int}`): `bernardiOp`, `bernardiOp_ofReal_pos`,
  `hasSum_bernardiOp`, `isNormalizedAnalytic_bernardiOp`, `mittagLefflerOp_bernardiOp_eqOn`,
  `mul_deriv_mittagLefflerOp_bernardiOp_eq`, `dslope_mittagLefflerOp_bernardiOp_eq`,
  `mittagLefflerOp_eqOn_bernardiOp_gamma`, `mittagLefflerOp_add_one_beta_eqOn_bernardiOp`.
- Section 3 (`\label{eq:phi}`, `\label{eq:phi2}`, `\label{eq:phi3}`):
  `logDerivNormalized_mittagLefflerOp_add_one_gamma_eq`,
  `logDerivNormalized_mittagLefflerOp_eq_of_add_one_beta`,
  `logDerivNormalized_mittagLefflerOp_eq_of_bernardiOp`.
-/

public section

namespace Papers.arxiv_2510_23560

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal Nat NNReal

private lemma eball_zero_one_eq_ball : Metric.eball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
  simpa using (Metric.eball_ofReal (x := (0 : ℂ)) (ε := 1))
private lemma mul_dslope_eq_of_zero {g : ℂ → ℂ} (hg0 : g 0 = 0) (w : ℂ) :
    w * dslope g 0 w = g w := by
  have h := sub_smul_dslope g 0 w; rwa [sub_zero, smul_eq_mul, hg0, sub_zero] at h
private lemma hasFPowerSeriesOnBall_ofScalars_of_hasSum {f : ℂ → ℂ} {a : ℕ → ℂ}
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a n * z ^ n) (f z)) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ a) 0 1 where
  r_le := ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ by
    have hmem : ((ρ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg ρ.coe_nonneg]; exact_mod_cast hρ
    have hlim : Tendsto (fun n : ℕ ↦ ‖a n * ((ρ : ℝ) : ℂ) ^ n‖) atTop (𝓝 0) := by
      simpa [Nat.cofinite_eq_atTop] using (hsum _ hmem).summable.tendsto_cofinite_zero.norm
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hlim).subset_closedBall 0
    exact FormalMultilinearSeries.le_radius_of_bound _ C fun n ↦ by
      simpa [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, norm_real,
        Real.norm_of_nonneg ρ.coe_nonneg, Real.norm_of_nonneg (norm_nonneg _)] using
        mem_closedBall_zero_iff.mp (hC ⟨n, rfl⟩)
  r_pos := zero_lt_one
  hasSum {y} hy := by
    rw [eball_zero_one_eq_ball] at hy; rw [zero_add]
    exact (hsum y hy).congr_fun fun _ ↦ by
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
private lemma taylorCoeffZero_succ_of_hasSum_shift {f : ℂ → ℂ} {c : ℕ → ℂ}
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ c n * z ^ (n + 1)) (f z)) (n : ℕ) :
    taylorCoeffZero f (n + 1) = c n := by
  let a : ℕ → ℂ := fun k ↦ match k with | 0 => 0 | m + 1 => c m
  exact taylorCoeffZero_eq_of_hasSum_on_ball (a := a) (fun z hz ↦
    (hasSum_nat_add_iff' (f := fun k ↦ a k * z ^ k) 1).mp (by simpa [a] using hsum z hz)) (n + 1)
private lemma ascPochhammer_eval_two_div_factorial (n : ℕ) :
    (ascPochhammer ℝ n).eval (2 : ℝ) / (n.factorial : ℝ) = ((n + 1 : ℕ) : ℝ) := by
  have hpoch : (ascPochhammer ℝ n).eval (2 : ℝ) = ((n + 1).factorial : ℝ) := by
    induction n with
    | zero => simp
    | succ n ih => rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ (n + 1)]; push_cast; ring
  rw [hpoch, Nat.factorial_succ, Nat.cast_mul,
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
private lemma ascPochhammer_eval_ne_zero_of_re_pos {γ : ℂ} (hγ : 0 < γ.re) (n : ℕ) :
    (ascPochhammer ℂ n).eval γ ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    refine mul_ne_zero ih fun h0 ↦ ?_
    have hre := congrArg re h0; simp only [add_re, natCast_re, zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
private lemma hasSum_mul_deriv_on_ball {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * taylorCoeffZero g (n + 1) * z ^ (n + 1))
      (z * deriv g z) := by
  have heq : z * deriv g z = ruscheweyhOp 2 g z := (ruscheweyhOp_two_eqOn hg hz).symm
  rw [heq]; exact (hasSum_ruscheweyhOp 2 hg hz).congr_fun fun n ↦ by
    rw [ascPochhammer_eval_two_div_factorial, ofReal_natCast]
private lemma deriv_eq_dslope_add_mul_deriv {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (hg0 : g 0 = 0)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv g z = dslope g 0 z + z * deriv (dslope g 0) z := by
  have hd := (Complex.differentiableOn_dslope
    (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hg
  have hprod := (hasDerivAt_id' z).fun_mul
    ((hd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt)
  rw [funext (mul_dslope_eq_of_zero hg0), one_mul] at hprod; exact hprod.deriv
private lemma eqOn_ball_of_mul_eqOn {F G : ℂ → ℂ}
    (hF : ContinuousOn F (Metric.ball 0 1)) (hG : ContinuousOn G (Metric.ball 0 1))
    (hmul : ∀ z ∈ Metric.ball (0 : ℂ) 1, z * F z = z * G z) :
    Set.EqOn F G (Metric.ball 0 1) := fun z hz ↦ by
  by_cases hz0 : z = 0
  · subst hz0
    let seq : ℕ → ℂ := fun n ↦ (((n : ℝ) + 2)⁻¹ : ℝ)
    have hmem : ∀ n : ℕ, seq n ∈ Metric.ball (0 : ℂ) 1 := fun n ↦ by
      rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg (by positivity)]
      exact inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have htend : Tendsto seq atTop (𝓝 (0 : ℂ)) :=
      ((continuous_ofReal.tendsto (0 : ℝ)).comp (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))).congr fun _ ↦ rfl
    have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
    exact tendsto_nhds_unique ((hF.continuousAt (isOpen_ball.mem_nhds h0)).tendsto.comp htend)
      (((hG.continuousAt (isOpen_ball.mem_nhds h0)).tendsto.comp htend).congr fun n ↦
        mul_left_cancel₀ (ofReal_ne_zero.mpr (inv_ne_zero (by positivity)))
          (hmul (seq n) (hmem n)).symm)
  · exact mul_left_cancel₀ hz0 (hmul z hz)
private lemma dslope_rel_of_mul_deriv_eq {a b : ℂ} {g₁ g₂ : ℂ → ℂ}
    (hg₁ : DifferentiableOn ℂ g₁ (Metric.ball 0 1)) (hg₁0 : g₁ 0 = 0)
    (hg₂ : DifferentiableOn ℂ g₂ (Metric.ball 0 1)) (hg₂0 : g₂ 0 = 0)
    (hrec : ∀ w ∈ Metric.ball (0 : ℂ) 1, a * (w * deriv g₁ w) = b * g₂ w + (a - b) * g₁ w)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    b * dslope g₂ 0 z = b * dslope g₁ 0 z + a * z * deriv (dslope g₁ 0) z := by
  have hdg₁ := (Complex.differentiableOn_dslope
    (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hg₁
  have hdg₂ := (Complex.differentiableOn_dslope
    (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hg₂
  refine eqOn_ball_of_mul_eqOn (F := fun y ↦ b * dslope g₂ 0 y)
    (G := fun y ↦ b * dslope g₁ 0 y + a * y * deriv (dslope g₁ 0) y)
    (hdg₂.const_mul b).continuousOn
    ((hdg₁.const_mul b).add ((differentiableOn_id.const_mul a).mul
      (hdg₁.deriv isOpen_ball))).continuousOn (fun w hw ↦ ?_) hz
  have hr := hrec w hw; rw [deriv_eq_dslope_add_mul_deriv hg₁ hg₁0 hw] at hr
  linear_combination -hr + (a - b) * mul_dslope_eq_of_zero hg₁0 w +
    b * mul_dslope_eq_of_zero hg₂0 w
private lemma logDerivNormalized_of_mul_deriv_eq {c : ℂ} (hc : c ≠ 0) {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (hh0 : h 0 = 0)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (hg0 : g 0 = 0)
    (hrec : ∀ w ∈ Metric.ball (0 : ℂ) 1, w * deriv h w = c * g w + (1 - c) * h w)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hdh_z : dslope h 0 z ≠ 0)
    (hden : logDerivNormalized h z + c - 1 ≠ 0) :
    dslope g 0 z ≠ 0 ∧
      logDerivNormalized g z =
        logDerivNormalized h z +
          z * deriv (logDerivNormalized h) z / (logDerivNormalized h z + c - 1) := by
  have hdh := (Complex.differentiableOn_dslope
    (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hh
  have hdg := (Complex.differentiableOn_dslope
    (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hg
  have hrel_pt : ∀ w ∈ Metric.ball (0 : ℂ) 1, dslope h 0 w ≠ 0 →
      c * dslope g 0 w = (logDerivNormalized h w + c - 1) * dslope h 0 w := fun w hw hdw ↦ by
    have hdrel := dslope_rel_of_mul_deriv_eq (a := 1) (b := c) hh hh0 hg hg0
      (fun u hu ↦ by simpa only [one_mul] using hrec u hu) hw
    rw [one_mul] at hdrel; rw [hdrel, logDerivNormalized_def]; field_simp [hdw]; ring
  have hrel_z := hrel_pt z hz hdh_z
  have hdg_z : dslope g 0 z ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hrel_z; exact mul_ne_zero hden hdh_z hrel_z.symm
  refine ⟨hdg_z, ?_⟩
  have hev : (fun w ↦ c * dslope g 0 w) =ᶠ[𝓝 z]
      (fun w ↦ (logDerivNormalized h w + c - 1) * dslope h 0 w) :=
    (Filter.Eventually.and (isOpen_ball.mem_nhds hz)
      ((hdh.continuousOn.continuousAt (isOpen_ball.mem_nhds hz)).eventually_ne hdh_z)).mono
      fun w ⟨hw, hdw⟩ ↦ hrel_pt w hw hdw
  have hdh_at := hdh.differentiableAt (isOpen_ball.mem_nhds hz)
  have hφ_at : DifferentiableAt ℂ (logDerivNormalized h) z := by
    rw [show logDerivNormalized h = fun w ↦ 1 + w * deriv (dslope h 0) w / dslope h 0 w from
      funext (logDerivNormalized_def h)]
    exact (differentiableAt_const 1).add ((differentiableAt_id.mul
      ((hdh.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hz))).div hdh_at hdh_z)
  have hrhs_d : HasDerivAt (fun w ↦ (logDerivNormalized h w + c - 1) * dslope h 0 w)
      (deriv (logDerivNormalized h) z * dslope h 0 z +
        (logDerivNormalized h z + c - 1) * deriv (dslope h 0) z) z :=
    ((hφ_at.hasDerivAt.add_const c).sub_const 1).fun_mul hdh_at.hasDerivAt
  have hderiv_eq : c * deriv (dslope g 0) z =
      deriv (logDerivNormalized h) z * dslope h 0 z +
        (logDerivNormalized h z + c - 1) * deriv (dslope h 0) z := by
    rw [← ((hdg.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.const_mul c).deriv,
      hev.deriv_eq, hrhs_d.deriv]
  have hφ_z := logDerivNormalized_def h z
  rw [logDerivNormalized_def g z,
    show z * deriv (dslope g 0) z / dslope g 0 z =
      z * (c * deriv (dslope g 0) z) / (c * dslope g 0 z) by field_simp [hc, hdg_z],
    hderiv_eq, hrel_z]
  have hstep : 1 + z * (deriv (logDerivNormalized h) z * dslope h 0 z +
        (logDerivNormalized h z + c - 1) * deriv (dslope h 0) z) /
      ((logDerivNormalized h z + c - 1) * dslope h 0 z) =
      (1 + z * deriv (dslope h 0) z / dslope h 0 z) +
        z * deriv (logDerivNormalized h) z / (logDerivNormalized h z + c - 1) := by
    field_simp [hden, hdh_z]; ring
  rw [hstep, ← hφ_z]

/-! ### Part 1: Normalized Prabhakar kernel, Raducanu operator, and cardioid class -/

section MittagLefflerOperator

/-- Parameter reduction $E_{\alpha, 1}^1(z) = E_\alpha(z)$ to `Complex.mittagLefflerOne`. -/
theorem prabhakar_one_one (α z : ℂ) :
    prabhakar α 1 1 z = mittagLefflerOne α z := by rw [prabhakar_one_gamma, mittagLefflerOne_def]
/-- The normalized Prabhakar function $\mathbb{E}^\gamma_{\alpha,\beta}(z) = \Gamma(\beta) z
E^\gamma_{\alpha,\beta}(z)$. -/
noncomputable def normalizedPrabhakar (α β γ z : ℂ) : ℂ := Complex.Gamma β * z * prabhakar α β γ z
theorem normalizedPrabhakar_def (α β γ : ℂ) :
    normalizedPrabhakar α β γ = fun z ↦ Complex.Gamma β * z * prabhakar α β γ z := by rfl
@[grind =] theorem normalizedPrabhakar_apply (α β γ z : ℂ) :
    normalizedPrabhakar α β γ z = Complex.Gamma β * z * prabhakar α β γ z := by rfl
@[simp] theorem normalizedPrabhakar_zero (α β γ : ℂ) : normalizedPrabhakar α β γ 0 = 0 := by
  simp [normalizedPrabhakar_apply]
/-- Convergent power series of `normalizedPrabhakar` on `ℂ` for `0 < α.re`. -/
theorem hasSum_normalizedPrabhakar {α : ℂ} (hα : 0 < α.re) (β γ z : ℂ) :
    HasSum (fun n : ℕ ↦ Complex.Gamma β * (ascPochhammer ℂ n).eval γ /
        ((n.factorial : ℂ) * Complex.Gamma (α * n + β)) * z ^ (n + 1))
      (normalizedPrabhakar α β γ z) :=
  ((hasSum_prabhakar hα β γ z).mul_left (Complex.Gamma β * z)).congr_fun fun _ ↦ by
    rw [pow_succ]; ring
/-- For `0 < α.re`, `normalizedPrabhakar α β γ` is entire analytic on `ℂ`. -/
theorem analyticOnNhd_normalizedPrabhakar {α : ℂ} (hα : 0 < α.re) (β γ : ℂ) :
    AnalyticOnNhd ℂ (normalizedPrabhakar α β γ) Set.univ := by
  rw [normalizedPrabhakar_def]
  exact (analyticOnNhd_const.mul analyticOnNhd_id).mul (analyticOnNhd_prabhakar hα β γ)
/-- For `0 < α.re`, `normalizedPrabhakar α β γ` is entire on `ℂ`. -/
theorem differentiable_normalizedPrabhakar {α : ℂ} (hα : 0 < α.re) (β γ : ℂ) :
    Differentiable ℂ (normalizedPrabhakar α β γ) :=
  fun z ↦ (analyticOnNhd_normalizedPrabhakar hα β γ z (mem_univ z)).differentiableAt
/-- The zeroth Taylor coefficient at `0` of `normalizedPrabhakar` vanishes. -/
theorem taylorCoeffZero_normalizedPrabhakar_zero (α β γ : ℂ) :
    taylorCoeffZero (normalizedPrabhakar α β γ) 0 = 0 := by simp [taylorCoeffZero_zero]
/-- The `(n + 1)`-th Taylor coefficient at `0` of `normalizedPrabhakar` (`0 < α.re`). -/
theorem taylorCoeffZero_normalizedPrabhakar_succ {α : ℂ} (hα : 0 < α.re) (β γ : ℂ) (n : ℕ) :
    taylorCoeffZero (normalizedPrabhakar α β γ) (n + 1) =
      Complex.Gamma β * (ascPochhammer ℂ n).eval γ /
        ((n.factorial : ℂ) * Complex.Gamma (α * n + β)) :=
  taylorCoeffZero_succ_of_hasSum_shift (fun z _ ↦ hasSum_normalizedPrabhakar hα β γ z) n
/-- For `0 < α.re` and `0 < β.re`, `normalizedPrabhakar α β γ` belongs to `IsNormalizedAnalytic`. -/
theorem isNormalizedAnalytic_normalizedPrabhakar {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re)
    (γ : ℂ) : IsNormalizedAnalytic (normalizedPrabhakar α β γ) := by
  rw [isNormalizedAnalytic_iff]
  refine ⟨(differentiable_normalizedPrabhakar hα β γ).differentiableOn,
    normalizedPrabhakar_zero α β γ, ?_⟩
  have h1 := taylorCoeffZero_normalizedPrabhakar_succ hα β γ 0
  rw [zero_add, taylorCoeffZero_one] at h1
  simp only [ascPochhammer_zero, Polynomial.eval_one, mul_one, Nat.factorial_zero, Nat.cast_one,
    one_mul, Nat.cast_zero, mul_zero, zero_add] at h1
  exact h1.trans (div_self (Complex.Gamma_ne_zero_of_re_pos hβ))
/-- The `n`-th Hadamard multiplier $\frac{\Gamma(\beta)(\gamma)_n}{n!\,\Gamma(\alpha n + \beta)}$
of `mittagLefflerOp α β γ` acting on $z^{n+1}$. -/
noncomputable def mittagLefflerCoeff (α β γ : ℂ) (n : ℕ) : ℂ :=
  Complex.Gamma β * (ascPochhammer ℂ n).eval γ /
    ((n.factorial : ℂ) * Complex.Gamma (α * n + β))
theorem mittagLefflerCoeff_def (α β γ : ℂ) :
    mittagLefflerCoeff α β γ = fun n ↦
      Complex.Gamma β * (ascPochhammer ℂ n).eval γ /
        ((n.factorial : ℂ) * Complex.Gamma (α * n + β)) := by rfl
@[grind =] theorem mittagLefflerCoeff_apply (α β γ : ℂ) (n : ℕ) :
    mittagLefflerCoeff α β γ n =
      Complex.Gamma β * (ascPochhammer ℂ n).eval γ /
        ((n.factorial : ℂ) * Complex.Gamma (α * n + β)) := by rfl
/-- Normalization `mittagLefflerCoeff α β γ 0 = 1` for `0 < β.re`. -/
theorem mittagLefflerCoeff_zero {α β : ℂ} (hβ : 0 < β.re) (γ : ℂ) :
    mittagLefflerCoeff α β γ 0 = 1 := by
  rw [mittagLefflerCoeff_apply]; simp [div_self (Complex.Gamma_ne_zero_of_re_pos hβ)]
/-- Nonvanishing of `mittagLefflerCoeff α β γ n` for `0 < α.re`, `0 < β.re`, `0 < γ.re`. -/
theorem mittagLefflerCoeff_ne_zero {α β γ : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re) (hγ : 0 < γ.re)
    (n : ℕ) : mittagLefflerCoeff α β γ n ≠ 0 := by
  rw [mittagLefflerCoeff_apply]
  refine div_ne_zero
    (mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos hβ) (ascPochhammer_eval_ne_zero_of_re_pos hγ n))
    (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
      (Complex.Gamma_ne_zero_of_re_pos ?_))
  simp only [add_re, mul_re, natCast_re, natCast_im, mul_zero, sub_zero]
  nlinarith [Nat.cast_nonneg (α := ℝ) n]
/-- The Raducanu Mittag-Leffler linear convolution operator
$\mathcal{E}^\gamma_{\alpha,\beta} f = \mathbb{E}^\gamma_{\alpha,\beta} * f$. -/
noncomputable def mittagLefflerOp (α β γ : ℂ) (f : ℂ → ℂ) : ℂ → ℂ :=
  hadamardProd (normalizedPrabhakar α β γ) f
theorem mittagLefflerOp_def (α β γ : ℂ) (f : ℂ → ℂ) :
    mittagLefflerOp α β γ f = hadamardProd (normalizedPrabhakar α β γ) f := by rfl
@[grind =] theorem mittagLefflerOp_apply (α β γ : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    mittagLefflerOp α β γ f z = hadamardProd (normalizedPrabhakar α β γ) f z := by rfl
@[simp] theorem mittagLefflerOp_zero (α β γ : ℂ) (f : ℂ → ℂ) : mittagLefflerOp α β γ f 0 = 0 := by
  rw [mittagLefflerOp_apply, hadamardProd_apply, tsum_eq_single 0]
  · simp
  · exact fun n hn ↦ by simp [zero_pow hn]
/-- Congruence of `mittagLefflerOp` when `f₁` and `f₂` agree on `Metric.ball 0 1`. -/
theorem mittagLefflerOp_congr (α β γ : ℂ) {f₁ f₂ : ℂ → ℂ}
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    mittagLefflerOp α β γ f₁ = mittagLefflerOp α β γ f₂ := by
  have hev := heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  ext z; simp only [mittagLefflerOp_apply, hadamardProd_apply]; congr 1 with n
  rw [taylorCoeffZero_def f₁, taylorCoeffZero_def f₂, hev.iteratedDeriv_eq]
/-- Convergent series expansion of `mittagLefflerOp` on `Metric.ball 0 1` (`0 < α.re`). -/
theorem hasSum_mittagLefflerOp {α : ℂ} (hα : 0 < α.re) (β γ : ℂ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ Complex.Gamma β * (ascPochhammer ℂ n).eval γ /
        ((n.factorial : ℂ) * Complex.Gamma (α * n + β)) *
        taylorCoeffZero f (n + 1) * z ^ (n + 1)) (mittagLefflerOp α β γ f z) := by
  have h := hasSum_hadamardProd (differentiable_normalizedPrabhakar hα β γ).differentiableOn hf hz
  rw [← hasSum_nat_add_iff' 1] at h
  simpa [mittagLefflerOp_apply, Finset.sum_range_one, taylorCoeffZero_normalizedPrabhakar_zero,
    taylorCoeffZero_normalizedPrabhakar_succ hα] using h
/-- `mittagLefflerOp α β γ f` is analytic on `Metric.ball 0 1` when `0 < α.re`. -/
theorem analyticOnNhd_mittagLefflerOp {α : ℂ} (hα : 0 < α.re) (β γ : ℂ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    AnalyticOnNhd ℂ (mittagLefflerOp α β γ f) (Metric.ball 0 1) :=
  analyticOnNhd_hadamardProd (differentiable_normalizedPrabhakar hα β γ).differentiableOn hf
/-- `mittagLefflerOp α β γ f` is holomorphic on `Metric.ball 0 1` when `0 < α.re`. -/
theorem differentiableOn_mittagLefflerOp {α : ℂ} (hα : 0 < α.re) (β γ : ℂ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    DifferentiableOn ℂ (mittagLefflerOp α β γ f) (Metric.ball 0 1) :=
  (analyticOnNhd_mittagLefflerOp hα β γ hf).differentiableOn
/-- The zeroth Taylor coefficient at `0` of `mittagLefflerOp` vanishes. -/
theorem taylorCoeffZero_mittagLefflerOp_zero (α β γ : ℂ) (f : ℂ → ℂ) :
    taylorCoeffZero (mittagLefflerOp α β γ f) 0 = 0 := by
  rw [taylorCoeffZero_zero, mittagLefflerOp_zero]
/-- The `(n + 1)`-th Taylor coefficient at `0` of `mittagLefflerOp α β γ f`. -/
theorem taylorCoeffZero_mittagLefflerOp_succ {α : ℂ} (hα : 0 < α.re) (β γ : ℂ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (n : ℕ) :
    taylorCoeffZero (mittagLefflerOp α β γ f) (n + 1) =
      Complex.Gamma β * (ascPochhammer ℂ n).eval γ /
        ((n.factorial : ℂ) * Complex.Gamma (α * n + β)) * taylorCoeffZero f (n + 1) := by
  rw [mittagLefflerOp_def,
    taylorCoeffZero_hadamardProd (differentiable_normalizedPrabhakar hα β γ).differentiableOn hf,
    taylorCoeffZero_normalizedPrabhakar_succ hα]
/-- Closure of `Complex.IsNormalizedAnalytic` under `mittagLefflerOp` (`0 < α.re`, `0 < β.re`). -/
theorem isNormalizedAnalytic_mittagLefflerOp {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re) (γ : ℂ)
    {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) : IsNormalizedAnalytic (mittagLefflerOp α β γ f) := by
  rw [← isNormalizedHolomorphicOn_ball_iff] at hf ⊢
  exact (isNormalizedHolomorphicOn_ball_iff.mpr
    (isNormalizedAnalytic_normalizedPrabhakar hα hβ γ)).hadamardProd hf
/-- Action of `mittagLefflerOp` on any finite polynomial `∑ n ∈ Finset.range N, c n * w ^ (n + 1)`
(`0 < α.re`). -/
theorem mittagLefflerOp_finset_sum {α : ℂ} (hα : 0 < α.re) (β γ : ℂ) (N : ℕ) (c : ℕ → ℂ)
    (z : ℂ) :
    mittagLefflerOp α β γ (fun w ↦ ∑ n ∈ Finset.range N, c n * w ^ (n + 1)) z =
      ∑ n ∈ Finset.range N, mittagLefflerCoeff α β γ n * c n * z ^ (n + 1) := by
  let a : ℕ → ℂ := fun k ↦ match k with | 0 => 0 | n + 1 => if n < N then c n else 0
  have hcoeff : ∀ k : ℕ,
      taylorCoeffZero (fun w ↦ ∑ n ∈ Finset.range N, c n * w ^ (n + 1)) k = a k := fun k ↦ by
    refine taylorCoeffZero_eq_of_hasSum_on_ball (a := a) (fun w _ ↦ ?_) k
    refine (hasSum_sum fun n _ ↦ hasSum_ite_eq (n + 1) (c n * w ^ (n + 1))).congr_fun fun j ↦ ?_
    cases j with
    | zero => simp [a]
    | succ m =>
      have hsum_eq : (∑ n ∈ Finset.range N, if m + 1 = n + 1 then c n * w ^ (n + 1) else 0) =
          if m ∈ Finset.range N then c m * w ^ (m + 1) else 0 := by simp
      rw [hsum_eq]; by_cases hm : m < N <;> simp [a, hm]
  rw [mittagLefflerOp_apply, hadamardProd_apply,
    tsum_eq_sum (s := Finset.range (N + 1)) fun k hk ↦ by
      simp only [Finset.mem_range, not_lt] at hk
      cases k with
      | zero => omega
      | succ m =>
        have hm : ¬ m < N := by omega
        simp [hcoeff, a, hm]]
  rw [Finset.sum_range_succ', hcoeff 0]; simp only [a, mul_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [hcoeff (n + 1), taylorCoeffZero_normalizedPrabhakar_succ hα β γ n, mittagLefflerCoeff_apply]
  simp [a, Finset.mem_range.mp hn]
/-- Action of `mittagLefflerOp` on monomials `w ↦ w ^ (m + 1)` (`0 < α.re`). -/
theorem mittagLefflerOp_pow_succ {α : ℂ} (hα : 0 < α.re) (β γ : ℂ) (m : ℕ) (z : ℂ) :
    mittagLefflerOp α β γ (fun w ↦ w ^ (m + 1)) z =
      Complex.Gamma β * (ascPochhammer ℂ m).eval γ /
        ((m.factorial : ℂ) * Complex.Gamma (α * m + β)) * z ^ (m + 1) := by
  have hfun : (fun w : ℂ ↦ w ^ (m + 1)) =
      fun w ↦ ∑ n ∈ Finset.range (m + 1), (if n = m then (1 : ℂ) else 0) * w ^ (n + 1) := by
    ext w
    rw [Finset.sum_eq_single m]
    · simp
    · intro n _ hn; simp [hn]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) h
  rw [hfun, mittagLefflerOp_finset_sum hα β γ (m + 1), Finset.sum_eq_single m]
  · simp [mittagLefflerCoeff_apply]
  · intro n _ hn; simp [hn]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) h
/-- Action of `mittagLefflerOp` on `id`: for `0 < α.re` and `0 < β.re`, it equals `id`. -/
theorem mittagLefflerOp_id {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re) (γ : ℂ) :
    mittagLefflerOp α β γ id = id := by
  ext z; have h := mittagLefflerOp_pow_succ hα β γ 0 z
  simp only [zero_add, pow_one, ascPochhammer_zero, Polynomial.eval_one, mul_one,
    Nat.factorial_zero, Nat.cast_one, one_mul, Nat.cast_zero, mul_zero] at h
  rw [show (fun w : ℂ ↦ w) = id from rfl] at h
  rw [h, div_self (Complex.Gamma_ne_zero_of_re_pos hβ), one_mul, id_eq]
/-- Action of `mittagLefflerOp` on `z ↦ z / (1 - z)`: recovers `normalizedPrabhakar`. -/
theorem mittagLefflerOp_div_one_sub_eqOn {α : ℂ} (hα : 0 < α.re) (β γ : ℂ) :
    Set.EqOn (mittagLefflerOp α β γ (fun z ↦ z / (1 - z))) (normalizedPrabhakar α β γ)
      (Metric.ball 0 1) := fun z hz ↦ by
  have heq : Set.EqOn (fun w : ℂ ↦ w / (1 - w)) (ruscheweyhKernel 1) (Metric.ball 0 1) :=
    fun w _ ↦ by dsimp only; rw [ruscheweyhKernel_apply, ofReal_one, cpow_neg_one, div_eq_mul_inv]
  have hrk := (isNormalizedHolomorphicOn_ball_ruscheweyhKernel 1).1
  rw [mittagLefflerOp_congr α β γ heq]
  exact (hasSum_mittagLefflerOp hα β γ hrk hz).unique
    ((hasSum_normalizedPrabhakar hα β γ z).congr_fun fun n ↦ by
      rw [taylorCoeffZero_ruscheweyhKernel_succ, ascPochhammer_eval_one,
        div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), ofReal_one, mul_one])
/-- **Polynomial preimage under `mittagLefflerOp`:** for `0 < α.re`, `0 < β.re`, `0 < γ.re` and
any polynomial `∑ n ∈ Finset.range N, b n * z ^ (n + 1)` with `1 ≤ N` and `b 0 = 1`, there exists
`f ∈ 𝒜` with `mittagLefflerOp α β γ f` equal to that polynomial on all of `ℂ`. -/
theorem exists_poly_mittagLefflerOp_eq {α β γ : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re)
    (hγ : 0 < γ.re) {N : ℕ} (hN : 1 ≤ N) (b : ℕ → ℂ) (hb0 : b 0 = 1) :
    ∃ f : ℂ → ℂ, IsNormalizedAnalytic f ∧
      ∀ z : ℂ, mittagLefflerOp α β γ f z = ∑ n ∈ Finset.range N, b n * z ^ (n + 1) := by
  let c : ℕ → ℂ := fun n ↦ b n / mittagLefflerCoeff α β γ n
  let f : ℂ → ℂ := fun w ↦ ∑ n ∈ Finset.range N, c n * w ^ (n + 1)
  have hf_diff : Differentiable ℂ f :=
    Differentiable.fun_sum fun n _ ↦ (differentiable_pow (n + 1)).const_mul (c n)
  have hf_deriv : deriv f 0 = 1 := by
    have hd : HasDerivAt f (∑ n ∈ Finset.range N, c n * ((n + 1 : ℕ) * (0 : ℂ) ^ n)) 0 :=
      HasDerivAt.fun_sum fun n _ ↦ (hasDerivAt_pow (n + 1) (0 : ℂ)).const_mul (c n)
    rw [hd.deriv, Finset.sum_eq_single 0]
    · simp [c, hb0, mittagLefflerCoeff_zero hβ γ]
    · intro n _ hn; simp [zero_pow hn]
    · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
  refine ⟨f, isNormalizedAnalytic_iff.mpr ⟨hf_diff.differentiableOn, by simp [f], hf_deriv⟩,
    fun z ↦ ?_⟩
  rw [mittagLefflerOp_finset_sum hα β γ N c z]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  dsimp only [c]; rw [mul_div_cancel₀ _ (mittagLefflerCoeff_ne_zero hα hβ hγ n)]
/-- **Contiguous differential recurrence in `γ`** for `mittagLefflerOp` on `Metric.ball 0 1`. -/
theorem mul_deriv_mittagLefflerOp_eq {α : ℂ} (hα : 0 < α.re) (β γ : ℂ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    z * deriv (mittagLefflerOp α β γ f) z =
      (1 - γ) * mittagLefflerOp α β γ f z + γ * mittagLefflerOp α β (γ + 1) f z := by
  have hderiv := (hasSum_mul_deriv_on_ball (differentiableOn_mittagLefflerOp hα β γ hf)
    hz).congr_fun fun n ↦ by rw [taylorCoeffZero_mittagLefflerOp_succ hα β γ hf n]
  have hrhs := ((hasSum_mittagLefflerOp hα β γ hf hz).mul_left (1 - γ)).add
    ((hasSum_mittagLefflerOp hα β (γ + 1) hf hz).mul_left γ)
  refine hderiv.unique (hrhs.congr_fun fun n ↦ ?_)
  have hpoch : γ * (ascPochhammer ℂ n).eval (γ + 1) = (ascPochhammer ℂ n).eval γ * (γ + n) := by
    rw [← ascPochhammer_succ_eval, ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  set D : ℂ := ((n.factorial : ℂ) * Complex.Gamma (α * n + β))⁻¹
  change ((n + 1 : ℕ) : ℂ) * (Complex.Gamma β * (ascPochhammer ℂ n).eval γ * D *
      taylorCoeffZero f (n + 1)) * z ^ (n + 1) =
    (1 - γ) * (Complex.Gamma β * (ascPochhammer ℂ n).eval γ * D *
      taylorCoeffZero f (n + 1) * z ^ (n + 1)) +
      γ * (Complex.Gamma β * (ascPochhammer ℂ n).eval (γ + 1) * D *
        taylorCoeffZero f (n + 1) * z ^ (n + 1))
  push_cast
  linear_combination Complex.Gamma β * D * taylorCoeffZero f (n + 1) * z ^ (n + 1) * hpoch.symm
/-- **Difference-quotient (`dslope`) differential recurrence in `γ`** on `Metric.ball 0 1`. -/
theorem dslope_mittagLefflerOp_add_one_gamma_eq {α : ℂ} (hα : 0 < α.re) (β γ : ℂ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    γ * dslope (mittagLefflerOp α β (γ + 1) f) 0 z =
      γ * dslope (mittagLefflerOp α β γ f) 0 z +
        z * deriv (dslope (mittagLefflerOp α β γ f) 0) z := by
  simpa only [one_mul] using dslope_rel_of_mul_deriv_eq (a := 1) (b := γ)
    (differentiableOn_mittagLefflerOp hα β γ hf) (mittagLefflerOp_zero α β γ f)
    (differentiableOn_mittagLefflerOp hα β (γ + 1) hf) (mittagLefflerOp_zero α β (γ + 1) f)
    (fun w hw ↦ by linear_combination mul_deriv_mittagLefflerOp_eq hα β γ hf hw) hz
/-- **Contiguous differential recurrence in `β`** for `mittagLefflerOp` (`0 < α.re`, `β ≠ 0`). -/
theorem mul_deriv_mittagLefflerOp_add_one_beta_eq {α β : ℂ} (hα : 0 < α.re) (hβ : β ≠ 0) (γ : ℂ)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    α * z * deriv (mittagLefflerOp α (β + 1) γ f) z =
      β * mittagLefflerOp α β γ f z + (α - β) * mittagLefflerOp α (β + 1) γ f z := by
  have hderiv := ((hasSum_mul_deriv_on_ball (differentiableOn_mittagLefflerOp hα (β + 1) γ hf)
    hz).mul_left α).congr_fun fun n ↦ by
      rw [taylorCoeffZero_mittagLefflerOp_succ hα (β + 1) γ hf n]
  have hrhs := ((hasSum_mittagLefflerOp hα β γ hf hz).mul_left β).add
    ((hasSum_mittagLefflerOp hα (β + 1) γ hf hz).mul_left (α - β))
  rw [mul_assoc]; refine hderiv.unique (hrhs.congr_fun fun n ↦ ?_)
  have hGn' : (Complex.Gamma (α * n + β))⁻¹ =
      (α * n + β) * (Complex.Gamma (α * n + (β + 1)))⁻¹ := by
    rw [show α * (n : ℂ) + (β + 1) = α * (n : ℂ) + β + 1 by ring]
    simpa [one_div] using Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (α * n + β)
  simp only [div_eq_mul_inv, mul_inv, Complex.Gamma_add_one β hβ, hGn']; push_cast; ring
/-- **Difference-quotient (`dslope`) differential recurrence in `β`** (`0 < α.re`, `β ≠ 0`). -/
theorem dslope_mittagLefflerOp_add_one_beta_eq {α β : ℂ} (hα : 0 < α.re) (hβ : β ≠ 0) (γ : ℂ)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    β * dslope (mittagLefflerOp α β γ f) 0 z =
      β * dslope (mittagLefflerOp α (β + 1) γ f) 0 z +
        α * z * deriv (dslope (mittagLefflerOp α (β + 1) γ f) 0) z :=
  dslope_rel_of_mul_deriv_eq (a := α) (b := β)
    (differentiableOn_mittagLefflerOp hα (β + 1) γ hf) (mittagLefflerOp_zero α (β + 1) γ f)
    (differentiableOn_mittagLefflerOp hα β γ hf) (mittagLefflerOp_zero α β γ f)
    (fun w hw ↦ by linear_combination mul_deriv_mittagLefflerOp_add_one_beta_eq hα hβ γ hf hw) hz
/-- **Cardioid Mittag-Leffler starlike class** $\mathcal{S}^\gamma_{\alpha,\beta}(h_c)$. -/
def IsCardioidMittagLefflerStarlike (α β γ : ℂ) (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope (mittagLefflerOp α β γ f) 0 z ≠ 0) ∧
    IsSubordinate (logDerivNormalized (mittagLefflerOp α β γ f)) cardioidMap
theorem isCardioidMittagLefflerStarlike_def (α β γ : ℂ) (f : ℂ → ℂ) :
    IsCardioidMittagLefflerStarlike α β γ f ↔ IsNormalizedAnalytic f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope (mittagLefflerOp α β γ f) 0 z ≠ 0) ∧
      IsSubordinate (logDerivNormalized (mittagLefflerOp α β γ f)) cardioidMap := by rfl
@[simp, grind =] theorem isCardioidMittagLefflerStarlike_iff {α β γ : ℂ} {f : ℂ → ℂ} :
    IsCardioidMittagLefflerStarlike α β γ f ↔ IsNormalizedAnalytic f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope (mittagLefflerOp α β γ f) 0 z ≠ 0) ∧
      IsSubordinate (logDerivNormalized (mittagLefflerOp α β γ f)) cardioidMap := by rfl
/-- Congruence of `IsCardioidMittagLefflerStarlike` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsCardioidMittagLefflerStarlike.congr {α β γ : ℂ} {f₁ f₂ : ℂ → ℂ}
    (hf : IsCardioidMittagLefflerStarlike α β γ f₁) (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    IsCardioidMittagLefflerStarlike α β γ f₂ := by
  have hop := mittagLefflerOp_congr α β γ heq
  exact ⟨hf.1.congr heq, hop ▸ hf.2.1, hop ▸ hf.2.2⟩
/-- For `0 < α.re` and `0 < β.re`, `IsCardioidMittagLefflerStarlike α β γ f` holds iff
`IsNormalizedAnalytic f` and `IsCardioidStarlike (mittagLefflerOp α β γ f)`. -/
theorem isCardioidMittagLefflerStarlike_iff_isCardioidStarlike {α β : ℂ} (hα : 0 < α.re)
    (hβ : 0 < β.re) (γ : ℂ) {f : ℂ → ℂ} :
    IsCardioidMittagLefflerStarlike α β γ f ↔
      IsNormalizedAnalytic f ∧ IsCardioidStarlike (mittagLefflerOp α β γ f) := by
  rw [isCardioidMittagLefflerStarlike_iff, isCardioidStarlike_iff, isMaMindaStarlike_iff]
  exact ⟨fun ⟨hf, h1, h2⟩ ↦ ⟨hf, isNormalizedAnalytic_mittagLefflerOp hα hβ γ hf, h1, h2⟩,
    fun ⟨hf, _, h1, h2⟩ ↦ ⟨hf, h1, h2⟩⟩
/-- For `0 < α.re` and `0 < β.re`, `id` belongs to `IsCardioidMittagLefflerStarlike`. -/
theorem isCardioidMittagLefflerStarlike_id {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re) (γ : ℂ) :
    IsCardioidMittagLefflerStarlike α β γ id := by
  rw [isCardioidMittagLefflerStarlike_iff_isCardioidStarlike hα hβ γ, mittagLefflerOp_id hα hβ γ]
  exact ⟨isNormalizedAnalytic_id, isCardioidStarlike_id⟩
private lemma isNormalizedAnalytic_add_mul_sq (c : ℂ) :
    IsNormalizedAnalytic (fun z : ℂ ↦ z + c * z ^ 2) := by
  rw [isNormalizedAnalytic_iff]
  refine ⟨(differentiable_id.add ((differentiable_pow 2).const_mul c)).differentiableOn,
    by simp, ?_⟩
  simpa using ((hasDerivAt_id' (0 : ℂ)).fun_add ((hasDerivAt_pow 2 (0 : ℂ)).const_mul c)).deriv
private lemma mittagLefflerOp_add_mul_sq_apply {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re)
    (γ c z : ℂ) :
    mittagLefflerOp α β γ (fun w ↦ w + c * w ^ 2) z =
      z + c * (Complex.Gamma β * γ / Complex.Gamma (α + β)) * z ^ 2 := by
  have hfun : (fun w : ℂ ↦ w + c * w ^ 2) =
      fun w ↦ ∑ n ∈ Finset.range 2, (if n = 0 then (1 : ℂ) else c) * w ^ (n + 1) := by
    ext w; simp [Finset.sum_range_succ]
  rw [hfun, mittagLefflerOp_finset_sum hα β γ 2, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add]
  simp only [↓reduceIte, Nat.one_ne_zero, mul_one]
  rw [mittagLefflerCoeff_zero hβ γ, mittagLefflerCoeff_apply]
  simp only [ascPochhammer_one, Polynomial.eval_X, Nat.factorial_one, Nat.cast_one, mul_one,
    one_mul]; ring
/-- **Non-trivial quadratic witness in `IsCardioidMittagLefflerStarlike`** (`0 < α.re`,
`0 < β.re`, `γ ≠ 0`). -/
theorem exists_ne_id_isCardioidMittagLefflerStarlike {α β γ : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re)
    (hγ : γ ≠ 0) :
    ∃ f : ℂ → ℂ, ¬ Set.EqOn f id (Metric.ball 0 1) ∧ IsCardioidMittagLefflerStarlike α β γ f := by
  set c₁ : ℂ := Complex.Gamma β * γ / Complex.Gamma (α + β)
  have hc₁_ne : c₁ ≠ 0 := div_ne_zero (mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos hβ) hγ)
    (Complex.Gamma_ne_zero_of_re_pos (by simp only [add_re]; linarith))
  set κ : ℂ := (4 * c₁)⁻¹
  refine ⟨fun z ↦ z + κ * z ^ 2, fun heq ↦ ?_, ?_⟩
  · have hval := heq (show (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 by rw [mem_ball_zero_iff]; norm_num)
    dsimp only [id] at hval
    exact (inv_ne_zero (mul_ne_zero (by norm_num) hc₁_ne))
      ((mul_eq_zero.mp (show κ * (1 / 2 : ℂ) ^ 2 = 0 by linear_combination hval)).resolve_right
        (by norm_num))
  · rw [isCardioidMittagLefflerStarlike_iff_isCardioidStarlike hα hβ γ]
    refine ⟨isNormalizedAnalytic_add_mul_sq κ,
      isCardioidStarlike_add_quarter_sq.congr_right fun z _ ↦ ?_⟩
    rw [mittagLefflerOp_add_mul_sq_apply hα hβ γ κ z]
    change z + (1 / 4 : ℂ) * z ^ 2 = z + κ * c₁ * z ^ 2; dsimp only [κ]; field_simp [hc₁_ne]
/-- Negative witness on `𝒜`: for `0 < α.re`, `0 < β.re`, `γ ≠ 0`, there exists `f ∈ 𝒜` outside
`IsCardioidMittagLefflerStarlike α β γ`. -/
theorem exists_isNormalizedAnalytic_not_isCardioidMittagLefflerStarlike {α β γ : ℂ}
    (hα : 0 < α.re) (hβ : 0 < β.re) (hγ : γ ≠ 0) :
    ∃ f : ℂ → ℂ, IsNormalizedAnalytic f ∧ ¬ IsCardioidMittagLefflerStarlike α β γ f := by
  set c₁ : ℂ := Complex.Gamma β * γ / Complex.Gamma (α + β)
  have hc₁_ne : c₁ ≠ 0 := div_ne_zero (mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos hβ) hγ)
    (Complex.Gamma_ne_zero_of_re_pos (by simp only [add_re]; linarith))
  let f : ℂ → ℂ := fun z ↦ z + (2 / c₁) * z ^ 2
  refine ⟨f, isNormalizedAnalytic_add_mul_sq (2 / c₁), fun hmem ↦ ?_⟩
  have hval : mittagLefflerOp α β γ f (-1 / 2) = 0 := by
    rw [mittagLefflerOp_add_mul_sq_apply hα hβ γ (2 / c₁) (-1 / 2)]
    change (-1 / 2 : ℂ) + 2 / c₁ * c₁ * (-1 / 2 : ℂ) ^ 2 = 0; field_simp [hc₁_ne]; ring
  exact hmem.2.1 (-1 / 2) (by rw [mem_ball_zero_iff]; norm_num) (by
    rw [dslope_of_ne _ (by norm_num), slope_def_field, hval, mittagLefflerOp_zero, sub_zero,
      zero_div])

end MittagLefflerOperator

/-! ### Part 2: Bernardi integral operator, intertwining, and Briot–Bouquet reductions -/

section BernardiOperator

/-- The Bernardi–Libera–Livingston integral operator $\mathcal{L}_\sigma$. -/
noncomputable def bernardiOp (σ : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (σ + 1) * z * ∫ u in (0 : ℝ)..1, (u : ℂ) ^ σ * dslope f 0 ((u : ℂ) * z)
theorem bernardiOp_def (σ : ℂ) (f : ℂ → ℂ) :
    bernardiOp σ f = fun z ↦
      (σ + 1) * z * ∫ u in (0 : ℝ)..1, (u : ℂ) ^ σ * dslope f 0 ((u : ℂ) * z) := by rfl
@[grind =] theorem bernardiOp_apply (σ : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    bernardiOp σ f z =
      (σ + 1) * z * ∫ u in (0 : ℝ)..1, (u : ℂ) ^ σ * dslope f 0 ((u : ℂ) * z) := by rfl
@[simp] theorem bernardiOp_zero (σ : ℂ) (f : ℂ → ℂ) : bernardiOp σ f 0 = 0 := by
  simp [bernardiOp_apply]
/-- Congruence of `bernardiOp` on `Metric.ball (0 : ℂ) 1`. -/
theorem bernardiOp_congr (σ : ℂ) {f₁ f₂ : ℂ → ℂ} (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    Set.EqOn (bernardiOp σ f₁) (bernardiOp σ f₂) (Metric.ball 0 1) := fun z hz ↦ by
  rw [bernardiOp_apply, bernardiOp_apply]; congr 1
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hu
  refine congrArg _ (dslope_congr_ball heq ?_)
  rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hu.1]
  exact (mul_le_of_le_one_left (norm_nonneg z) hu.2).trans_lt (mem_ball_zero_iff.mp hz)
/-- **Classical positive-real integral representation:** for `0 < x` and `f 0 = 0`,
`((σ + 1) / x ^ σ) * ∫ t in 0..x, t ^ (σ - 1) * f t = bernardiOp σ f x`. -/
theorem bernardiOp_ofReal_pos (σ : ℂ) {f : ℂ → ℂ} (hf0 : f 0 = 0) {x : ℝ} (hx : 0 < x) :
    ((σ + 1) / (x : ℂ) ^ σ) * (∫ t in (0 : ℝ)..x, (t : ℂ) ^ (σ - 1) * f t) =
      bernardiOp σ f x := by
  have hx_ne : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hxσ_ne : (x : ℂ) ^ σ ≠ 0 := fun h0 ↦ hx_ne ((Complex.cpow_eq_zero_iff (x : ℂ) σ).mp h0).1
  have hsub := intervalIntegral.integral_comp_mul_right (a := 0) (b := 1)
    (fun t : ℝ ↦ (t : ℂ) ^ (σ - 1) * f t) hx.ne'
  simp only [zero_mul, one_mul, Complex.real_smul, ofReal_inv] at hsub
  have hint_eq : (∫ t in (0 : ℝ)..x, (t : ℂ) ^ (σ - 1) * f t) =
      (x : ℂ) * ∫ u in (0 : ℝ)..1, (((u * x : ℝ) : ℂ) ^ (σ - 1) * f ((u * x : ℝ) : ℂ)) := by
    rw [hsub, ← mul_assoc, mul_inv_cancel₀ hx_ne, one_mul]
  have hcongr : (∫ u in (0 : ℝ)..1, (((u * x : ℝ) : ℂ) ^ (σ - 1) * f ((u * x : ℝ) : ℂ))) =
      (x : ℂ) ^ σ * ∫ u in (0 : ℝ)..1, (u : ℂ) ^ σ * dslope f 0 ((u : ℂ) * (x : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu ↦ ?_)
    rw [Set.uIoc_of_le zero_le_one] at hu
    have hu_ne : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.1.ne'
    rw [ofReal_mul, mul_cpow_ofReal_nonneg hu.1.le hx.le, cpow_sub _ _ hu_ne, cpow_sub _ _ hx_ne,
      dslope_of_ne _ (mul_ne_zero hu_ne hx_ne), slope_def_field, hf0, sub_zero, sub_zero]
    simp only [cpow_one]; field_simp [hu_ne, hx_ne]
  rw [hint_eq, hcongr, bernardiOp_apply]; field_simp [hxσ_ne]
private lemma hasSum_dslope_on_ball {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ taylorCoeffZero f (n + 1) * w ^ n) (dslope f 0 w) := by
  by_cases hw0 : w = 0
  · subst hw0; rw [dslope_same]
    exact (hasSum_ite_eq (0 : ℕ) (deriv f 0)).congr_fun fun n ↦ by cases n <;> simp
  · have hs := (hasSum_nat_add_iff' 1).mpr (hasSum_taylorCoeffZero_mul_pow hf hw)
    simp only [Finset.sum_range_one, taylorCoeffZero_zero, pow_zero, mul_one] at hs
    rw [dslope_of_ne _ hw0, slope_def_field, sub_zero]
    exact (hs.div_const w).congr_fun fun _ ↦ by
      rw [pow_succ, mul_div_assoc, mul_div_cancel_right₀ _ hw0]
private lemma summable_norm_taylorCoeffZero_succ_mul_pow {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Summable (fun n : ℕ ↦ ‖taylorCoeffZero f (n + 1)‖ * ‖z‖ ^ n) := by
  by_cases hz0 : z = 0
  · subst hz0; refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    simp only [Finset.mem_singleton] at hn; rw [norm_zero, zero_pow hn, mul_zero]
  · have hs : Summable (fun n : ℕ ↦ ‖taylorCoeffZero f n‖ * ‖z‖ ^ n) := by
      have hlt : (‖z‖₊ : ℝ≥0∞) <
          (FormalMultilinearSeries.ofScalars ℂ (taylorCoeffZero f)).radius :=
        lt_of_lt_of_le (by exact_mod_cast mem_ball_zero_iff.mp hz)
          (hasFPowerSeriesOnBall_taylorCoeffZero hf).r_le
      simpa [FormalMultilinearSeries.ofScalars_norm] using
        (FormalMultilinearSeries.ofScalars ℂ (taylorCoeffZero f)).summable_norm_mul_pow hlt
    exact ((hs.comp_injective (add_left_injective 1)).mul_left ‖z‖⁻¹).congr fun _ ↦ by
      dsimp only [Function.comp_apply]; rw [pow_succ]; field_simp [(norm_pos_iff.mpr hz0).ne']
/-- **Power-series expansion of `bernardiOp`** on `Metric.ball 0 1` (`-1 < σ.re`). -/
theorem hasSum_bernardiOp {σ : ℂ} (hσ : -1 < σ.re) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ (σ + 1) / (σ + 1 + n) * taylorCoeffZero f (n + 1) * z ^ (n + 1))
      (bernardiOp σ f z) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hmem_ae : ∀ᵐ u : ℝ ∂μ, u ∈ Set.Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have hrpow_int : Integrable (fun u : ℝ ↦ u ^ σ.re) μ :=
    (intervalIntegral.intervalIntegrable_rpow' hσ (a := 0) (b := 1)).1
  let F : ℕ → ℝ → ℂ := fun n u ↦ (taylorCoeffZero f (n + 1) * z ^ n) * (u : ℂ) ^ (σ + n)
  have hF_int : ∀ n : ℕ, Integrable (F n) μ := fun n ↦
    ((intervalIntegral.intervalIntegrable_cpow' (r := σ + n) (a := 0) (b := 1)
      (by simp only [add_re, natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) n])).1).const_mul _
  have hF_norm_le : ∀ n : ℕ, ∀ᵐ u : ℝ ∂μ,
      ‖F n u‖ ≤ (‖taylorCoeffZero f (n + 1)‖ * ‖z‖ ^ n) * u ^ σ.re := fun n ↦
    hmem_ae.mono fun u hu ↦ by
      dsimp only [F]
      rw [norm_mul, norm_mul, norm_pow, norm_cpow_eq_rpow_re_of_pos hu.1, add_re, natCast_re,
        Real.rpow_add hu.1, Real.rpow_natCast]
      have hu_pow : u ^ n ≤ 1 := pow_le_one₀ hu.1.le hu.2
      have hpos : 0 ≤ (‖taylorCoeffZero f (n + 1)‖ * ‖z‖ ^ n) * u ^ σ.re :=
        mul_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg z) n))
          (Real.rpow_nonneg hu.1.le _)
      nlinarith
  have hswap := hasSum_integral_of_summable_integral_norm hF_int
    (Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ (integral_mono_ae (hF_int n).norm (hrpow_int.const_mul _) (hF_norm_le n)).trans_eq
        (integral_const_mul _ _))
      ((summable_norm_taylorCoeffZero_succ_mul_pow hf hz).mul_right (∫ u : ℝ, u ^ σ.re ∂μ)))
  have htsum_eq : (∫ u : ℝ, (∑' n : ℕ, F n u) ∂μ) =
      ∫ u in (0 : ℝ)..1, (u : ℂ) ^ σ * dslope f 0 ((u : ℂ) * z) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine integral_congr_ae (hmem_ae.mono fun u hu ↦ ?_)
    have huz : (u : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hu.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg z) hu.2).trans_lt (mem_ball_zero_iff.mp hz)
    refine (((hasSum_dslope_on_ball hf huz).mul_left ((u : ℂ) ^ σ)).congr_fun fun _ ↦ ?_).tsum_eq
    dsimp only [F]; rw [mul_pow, cpow_add _ _ (ofReal_ne_zero.mpr hu.1.ne'), cpow_natCast]; ring
  rw [htsum_eq] at hswap
  refine (hswap.mul_left ((σ + 1) * z)).congr_fun fun n ↦ ?_
  have hre_n : -1 < (σ + (n : ℂ)).re := by
    simp only [add_re, natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hne : σ + (n : ℂ) + 1 ≠ 0 := fun h0 ↦ by
    have hre := congrArg re h0; simp only [add_re, natCast_re, one_re, zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  dsimp only [F, μ]
  rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
    integral_cpow (Or.inl hre_n), ofReal_one, one_cpow, ofReal_zero, Complex.zero_cpow hne,
    sub_zero, show σ + (n : ℂ) + 1 = σ + 1 + (n : ℂ) by ring, pow_succ]; ring
/-- `bernardiOp σ f` is analytic on `Metric.ball 0 1` when `-1 < σ.re`. -/
theorem analyticOnNhd_bernardiOp {σ : ℂ} (hσ : -1 < σ.re) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    AnalyticOnNhd ℂ (bernardiOp σ f) (Metric.ball 0 1) := by
  let a : ℕ → ℂ := fun k ↦ match k with
    | 0 => 0
    | n + 1 => (σ + 1) / (σ + 1 + n) * taylorCoeffZero f (n + 1)
  rw [← eball_zero_one_eq_ball]
  exact (hasFPowerSeriesOnBall_ofScalars_of_hasSum (a := a) fun w hw ↦
    (hasSum_nat_add_iff' (f := fun k ↦ a k * w ^ k) 1).mp
      (by simpa [a] using hasSum_bernardiOp hσ hf hw)).analyticOnNhd
/-- `bernardiOp σ f` is holomorphic on `Metric.ball 0 1` when `-1 < σ.re`. -/
theorem differentiableOn_bernardiOp {σ : ℂ} (hσ : -1 < σ.re) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    DifferentiableOn ℂ (bernardiOp σ f) (Metric.ball 0 1) :=
  (analyticOnNhd_bernardiOp hσ hf).differentiableOn
/-- The zeroth Taylor coefficient at `0` of `bernardiOp` vanishes. -/
theorem taylorCoeffZero_bernardiOp_zero (σ : ℂ) (f : ℂ → ℂ) :
    taylorCoeffZero (bernardiOp σ f) 0 = 0 := by rw [taylorCoeffZero_zero, bernardiOp_zero]
/-- The `(n + 1)`-th Taylor coefficient at `0` of `bernardiOp σ f` (`-1 < σ.re`). -/
theorem taylorCoeffZero_bernardiOp_succ {σ : ℂ} (hσ : -1 < σ.re) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (n : ℕ) :
    taylorCoeffZero (bernardiOp σ f) (n + 1) =
      (σ + 1) / (σ + 1 + n) * taylorCoeffZero f (n + 1) :=
  taylorCoeffZero_succ_of_hasSum_shift (fun _ hz ↦ hasSum_bernardiOp hσ hf hz) n
/-- Closure of `Complex.IsNormalizedAnalytic` under `bernardiOp σ` for `-1 < σ.re`. -/
theorem isNormalizedAnalytic_bernardiOp {σ : ℂ} (hσ : -1 < σ.re) {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) : IsNormalizedAnalytic (bernardiOp σ f) := by
  rw [isNormalizedAnalytic_iff]
  refine ⟨differentiableOn_bernardiOp hσ hf.differentiableOn, bernardiOp_zero σ f, ?_⟩
  have h1 := taylorCoeffZero_bernardiOp_succ hσ hf.differentiableOn 0
  rw [zero_add, taylorCoeffZero_one, taylorCoeffZero_one, hf.deriv_zero] at h1
  have hne : σ + 1 ≠ 0 := fun h0 ↦ by
    have hre := congrArg re h0; simp only [add_re, one_re, zero_re] at hre; linarith
  simpa [div_self hne] using h1
/-- **Commutation of `mittagLefflerOp` and `bernardiOp`** on `Metric.ball 0 1`. -/
theorem mittagLefflerOp_bernardiOp_eqOn {α σ : ℂ} (hα : 0 < α.re) (β γ : ℂ) (hσ : -1 < σ.re)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    Set.EqOn (mittagLefflerOp α β γ (bernardiOp σ f)) (bernardiOp σ (mittagLefflerOp α β γ f))
      (Metric.ball 0 1) := fun z hz ↦
  (hasSum_mittagLefflerOp hα β γ (differentiableOn_bernardiOp hσ hf) hz).unique
    ((hasSum_bernardiOp hσ (differentiableOn_mittagLefflerOp hα β γ hf) hz).congr_fun fun n ↦ by
      rw [taylorCoeffZero_bernardiOp_succ hσ hf n, taylorCoeffZero_mittagLefflerOp_succ hα β γ hf n]
      ring)
/-- **Operator-Bernardi identity in `γ`:** on `Metric.ball 0 1`,
`mittagLefflerOp α β γ f = bernardiOp (γ - 1) (mittagLefflerOp α β (γ + 1) f)`. -/
theorem mittagLefflerOp_eqOn_bernardiOp_gamma {α β γ : ℂ} (hα : 0 < α.re) (hγ : 0 < γ.re)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    Set.EqOn (mittagLefflerOp α β γ f) (bernardiOp (γ - 1) (mittagLefflerOp α β (γ + 1) f))
      (Metric.ball 0 1) := fun z hz ↦ by
  have hγ' : -1 < (γ - 1).re := by simp only [sub_re, one_re]; linarith
  refine (hasSum_mittagLefflerOp hα β γ hf hz).unique
    ((hasSum_bernardiOp hγ' (differentiableOn_mittagLefflerOp hα β (γ + 1) hf) hz).congr_fun
      fun n ↦ ?_)
  rw [taylorCoeffZero_mittagLefflerOp_succ hα β (γ + 1) hf n, sub_add_cancel]
  have hpoch : γ * (ascPochhammer ℂ n).eval (γ + 1) = (ascPochhammer ℂ n).eval γ * (γ + n) := by
    rw [← ascPochhammer_succ_eval, ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  have hden : γ + (n : ℂ) ≠ 0 := fun h0 ↦ by
    have hre := congrArg re h0; simp only [add_re, natCast_re, zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hmul : (ascPochhammer ℂ n).eval γ =
      γ / (γ + (n : ℂ)) * (ascPochhammer ℂ n).eval (γ + 1) := by
    rw [div_mul_eq_mul_div, hpoch, mul_div_cancel_right₀ _ hden]
  rw [hmul]; ring
/-- **Operator-Bernardi identity in `β`:** on `Metric.ball 0 1`,
`mittagLefflerOp α (β + 1) γ f = bernardiOp (β / α - 1) (mittagLefflerOp α β γ f)`. -/
theorem mittagLefflerOp_add_one_beta_eqOn_bernardiOp {α β γ : ℂ} (hα : 0 < α.re) (hβ : β ≠ 0)
    (hβα : 0 < (β / α).re) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    Set.EqOn (mittagLefflerOp α (β + 1) γ f) (bernardiOp (β / α - 1) (mittagLefflerOp α β γ f))
      (Metric.ball 0 1) := fun z hz ↦ by
  have hα_ne : α ≠ 0 := fun h0 ↦ by simp [h0] at hα
  have hβα' : -1 < (β / α - 1).re := by simp only [sub_re, one_re]; linarith
  refine (hasSum_mittagLefflerOp hα (β + 1) γ hf hz).unique
    ((hasSum_bernardiOp hβα' (differentiableOn_mittagLefflerOp hα β γ hf) hz).congr_fun
      fun n ↦ ?_)
  rw [taylorCoeffZero_mittagLefflerOp_succ hα β γ hf n, sub_add_cancel]
  have hden : β / α + (n : ℂ) ≠ 0 := fun h0 ↦ by
    have hre := congrArg re h0; simp only [add_re, natCast_re, zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hfac_eq : α * (n : ℂ) + β = α * (β / α + (n : ℂ)) := by
    rw [mul_add, mul_div_cancel₀ _ hα_ne]; ring
  have hGn' : (Complex.Gamma (α * n + β))⁻¹ =
      (α * n + β) * (Complex.Gamma (α * n + (β + 1)))⁻¹ := by
    rw [show α * (n : ℂ) + (β + 1) = α * (n : ℂ) + β + 1 by ring]
    simpa [one_div] using Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (α * n + β)
  have hfactor : β = β / α / (β / α + (n : ℂ)) * (α * (n : ℂ) + β) := by
    rw [hfac_eq, div_mul_eq_mul_div, mul_left_comm, mul_div_assoc, mul_div_cancel_right₀ _ hden,
      mul_div_cancel₀ _ hα_ne]
  calc Complex.Gamma (β + 1) * (ascPochhammer ℂ n).eval γ /
          ((n.factorial : ℂ) * Complex.Gamma (α * n + (β + 1))) *
          taylorCoeffZero f (n + 1) * z ^ (n + 1)
      = (β / α / (β / α + n) * (α * n + β)) * Complex.Gamma β *
          (ascPochhammer ℂ n).eval γ * ((n.factorial : ℂ) *
            Complex.Gamma (α * n + (β + 1)))⁻¹ * taylorCoeffZero f (n + 1) * z ^ (n + 1) := by
        rw [Complex.Gamma_add_one β hβ, ← hfactor]; ring
    _ = β / α / (β / α + n) *
          (Complex.Gamma β * (ascPochhammer ℂ n).eval γ /
            ((n.factorial : ℂ) * Complex.Gamma (α * n + β)) *
            taylorCoeffZero f (n + 1)) * z ^ (n + 1) := by
        simp only [div_eq_mul_inv, mul_inv, hGn']; ring
/-- **Differential recurrence for `bernardiOp`** on `Metric.ball 0 1` (`-1 < σ.re`, `f 0 = 0`):
`z * deriv (bernardiOp σ f) z = (σ + 1) * f z - σ * bernardiOp σ f z`. -/
theorem mul_deriv_bernardiOp_eq {σ : ℂ} (hσ : -1 < σ.re) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hf0 : f 0 = 0) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    z * deriv (bernardiOp σ f) z = (σ + 1) * f z - σ * bernardiOp σ f z := by
  have hderiv := (hasSum_mul_deriv_on_ball (differentiableOn_bernardiOp hσ hf) hz).congr_fun
    fun n ↦ by rw [taylorCoeffZero_bernardiOp_succ hσ hf n]
  have hf_sum : HasSum (fun n : ℕ ↦ taylorCoeffZero f (n + 1) * z ^ (n + 1)) (f z) := by
    simpa [Finset.sum_range_one, taylorCoeffZero_zero, hf0] using
      (hasSum_nat_add_iff' 1).mpr (hasSum_taylorCoeffZero_mul_pow hf hz)
  refine hderiv.unique (((hf_sum.mul_left (σ + 1)).sub
    ((hasSum_bernardiOp hσ hf hz).mul_left σ)).congr_fun fun n ↦ ?_)
  have hden : σ + 1 + (n : ℂ) ≠ 0 := fun h0 ↦ by
    have hre := congrArg re h0; simp only [add_re, one_re, natCast_re, zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  push_cast; field_simp [hden]; ring
/-- **Contiguous differential recurrence for `mittagLefflerOp` composed with `bernardiOp`**
(`0 < α.re`, `-1 < σ.re`). -/
theorem mul_deriv_mittagLefflerOp_bernardiOp_eq {α σ : ℂ} (hα : 0 < α.re) (β γ : ℂ)
    (hσ : -1 < σ.re) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    z * deriv (mittagLefflerOp α β γ (bernardiOp σ f)) z =
      (σ + 1) * mittagLefflerOp α β γ f z - σ * mittagLefflerOp α β γ (bernardiOp σ f) z := by
  have heq := mittagLefflerOp_bernardiOp_eqOn hα β γ hσ hf
  rw [(heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq, heq hz]
  exact mul_deriv_bernardiOp_eq hσ (differentiableOn_mittagLefflerOp hα β γ hf)
    (mittagLefflerOp_zero α β γ f) hz
/-- **Difference-quotient (`dslope`) differential recurrence** for `mittagLefflerOp` composed with
`bernardiOp` (`0 < α.re`, `-1 < σ.re`). -/
theorem dslope_mittagLefflerOp_bernardiOp_eq {α σ : ℂ} (hα : 0 < α.re) (β γ : ℂ)
    (hσ : -1 < σ.re) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (σ + 1) * dslope (mittagLefflerOp α β γ f) 0 z =
      (σ + 1) * dslope (mittagLefflerOp α β γ (bernardiOp σ f)) 0 z +
        z * deriv (dslope (mittagLefflerOp α β γ (bernardiOp σ f)) 0) z := by
  simpa only [one_mul] using dslope_rel_of_mul_deriv_eq (a := 1) (b := σ + 1)
    (differentiableOn_mittagLefflerOp hα β γ (differentiableOn_bernardiOp hσ hf))
    (mittagLefflerOp_zero α β γ (bernardiOp σ f))
    (differentiableOn_mittagLefflerOp hα β γ hf) (mittagLefflerOp_zero α β γ f)
    (fun w hw ↦ by linear_combination mul_deriv_mittagLefflerOp_bernardiOp_eq hα β γ hσ hf hw) hz
/-- **Section 3 Briot–Bouquet reduction in `γ`** (eq. `(3.3)`). -/
theorem logDerivNormalized_mittagLefflerOp_add_one_gamma_eq {α : ℂ} (hα : 0 < α.re) (β : ℂ)
    {γ : ℂ} (hγ : γ ≠ 0) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hd : dslope (mittagLefflerOp α β γ f) 0 z ≠ 0)
    (hden : logDerivNormalized (mittagLefflerOp α β γ f) z + γ - 1 ≠ 0) :
    dslope (mittagLefflerOp α β (γ + 1) f) 0 z ≠ 0 ∧
      logDerivNormalized (mittagLefflerOp α β (γ + 1) f) z =
        logDerivNormalized (mittagLefflerOp α β γ f) z +
          z * deriv (logDerivNormalized (mittagLefflerOp α β γ f)) z /
            (logDerivNormalized (mittagLefflerOp α β γ f) z + γ - 1) :=
  logDerivNormalized_of_mul_deriv_eq hγ
    (differentiableOn_mittagLefflerOp hα β γ hf) (mittagLefflerOp_zero α β γ f)
    (differentiableOn_mittagLefflerOp hα β (γ + 1) hf) (mittagLefflerOp_zero α β (γ + 1) f)
    (fun w hw ↦ by linear_combination mul_deriv_mittagLefflerOp_eq hα β γ hf hw) hz hd hden
/-- **Section 3 Briot–Bouquet reduction in `β`** (eq. `(3.7)`, `\label{eq:phi2}`). -/
theorem logDerivNormalized_mittagLefflerOp_eq_of_add_one_beta {α β : ℂ} (hα : 0 < α.re)
    (hβ : β ≠ 0) (γ : ℂ) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hd : dslope (mittagLefflerOp α (β + 1) γ f) 0 z ≠ 0)
    (hden : logDerivNormalized (mittagLefflerOp α (β + 1) γ f) z + β / α - 1 ≠ 0) :
    dslope (mittagLefflerOp α β γ f) 0 z ≠ 0 ∧
      logDerivNormalized (mittagLefflerOp α β γ f) z =
        logDerivNormalized (mittagLefflerOp α (β + 1) γ f) z +
          z * deriv (logDerivNormalized (mittagLefflerOp α (β + 1) γ f)) z /
            (logDerivNormalized (mittagLefflerOp α (β + 1) γ f) z + β / α - 1) := by
  have hα_ne : α ≠ 0 := fun h0 ↦ by simp [h0] at hα
  refine logDerivNormalized_of_mul_deriv_eq (div_ne_zero hβ hα_ne)
    (differentiableOn_mittagLefflerOp hα (β + 1) γ hf) (mittagLefflerOp_zero α (β + 1) γ f)
    (differentiableOn_mittagLefflerOp hα β γ hf) (mittagLefflerOp_zero α β γ f)
    (fun w hw ↦ ?_) hz hd hden
  have hrec := mul_deriv_mittagLefflerOp_add_one_beta_eq hα hβ γ hf hw
  exact mul_left_cancel₀ hα_ne (show α * (w * deriv (mittagLefflerOp α (β + 1) γ f) w) =
    α * ((β / α) * mittagLefflerOp α β γ f w +
      (1 - β / α) * mittagLefflerOp α (β + 1) γ f w) by rw [← mul_assoc, hrec]; field_simp [hα_ne])
/-- **Section 3 Briot–Bouquet reduction for `bernardiOp`** (eq. `(3.11)`, `\label{eq:phi3}`). -/
theorem logDerivNormalized_mittagLefflerOp_eq_of_bernardiOp {α σ : ℂ} (hα : 0 < α.re)
    (β γ : ℂ) (hσ : -1 < σ.re) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hd : dslope (mittagLefflerOp α β γ (bernardiOp σ f)) 0 z ≠ 0)
    (hden : logDerivNormalized (mittagLefflerOp α β γ (bernardiOp σ f)) z + σ ≠ 0) :
    dslope (mittagLefflerOp α β γ f) 0 z ≠ 0 ∧
      logDerivNormalized (mittagLefflerOp α β γ f) z =
        logDerivNormalized (mittagLefflerOp α β γ (bernardiOp σ f)) z +
          z * deriv (logDerivNormalized (mittagLefflerOp α β γ (bernardiOp σ f))) z /
            (logDerivNormalized (mittagLefflerOp α β γ (bernardiOp σ f)) z + σ) := by
  have hσ1 : σ + 1 ≠ 0 := fun h0 ↦ by
    have hre := congrArg re h0; simp only [add_re, one_re, zero_re] at hre; linarith
  simpa [add_sub_assoc] using logDerivNormalized_of_mul_deriv_eq hσ1
    (differentiableOn_mittagLefflerOp hα β γ (differentiableOn_bernardiOp hσ hf))
    (mittagLefflerOp_zero α β γ (bernardiOp σ f))
    (differentiableOn_mittagLefflerOp hα β γ hf) (mittagLefflerOp_zero α β γ f)
    (fun w hw ↦ by linear_combination mul_deriv_mittagLefflerOp_bernardiOp_eq hα β γ hσ hf hw)
    hz hd (by simpa [add_sub_assoc] using hden)

end BernardiOperator

end Papers.arxiv_2510_23560
