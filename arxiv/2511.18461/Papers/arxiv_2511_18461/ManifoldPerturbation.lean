module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longyu Wu, Ji Shu, "Limiting behavior of
   inertial manifolds for stochastic differential equations driven by non-Gaussian Levy noise",
   arXiv:2511.18461 (v1), https://arxiv.org/abs/2511.18461. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5 of CC BY 4.0; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2511_18461.C1InertialManifold
public import Papers.arxiv_2511_18461.DeterministicMildSol
public import Papers.arxiv_2511_18461.OUConvergence

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Deterministic Lyapunov–Perron Path-Perturbation Estimates

Proves unified deterministic perturbation estimates for the backward Lyapunov–Perron fixed point
$\bar{u}(\cdot, z, \xi)$ and its Fréchet derivative $D_\xi \bar{u}(\cdot, z, \xi)$ under two
locally integrable paths $z_1, z_2 : \mathbb{R} \to \mathbb{R}$ sharing a sublinear backward
envelope $|z_i(s)|, |\int_s^0 z_i| \le C(1 + |s|^{3/4})$ and uniform proximity
$|z_1 - z_2| \le \rho$ on $[-R, 0]$. These deterministic bounds power Steps 1–3 of Theorem 4.3
(`\label{th:3-4.3}`) and Theorem 4.4 (`\label{th: 3-4.4}`) in `ManifoldConvergence.lean`.

## Source correspondence

- `inertial_manifolds251010.tex` (`arXiv:2511.18461v1`):
  - Theorem 4.3 Steps 1–2 deterministic estimates (`\label{3-4.17}`–`\label{3-4.32}`,
    lines 862–1060): `HasBackwardEnvelope`, `norm_weightedDiff_lpFixedPoint_le`,
    `norm_weightedDiff_fderiv_lpFixedPoint_le`.

## Formalization notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2511_18461

/-! ### 1. Sublinear Backward Envelope and Exponential Decay Helpers -/

section EnvelopeHelpers

/-- Joint backward growth envelope $|z_i(s)|, |\int_s^0 z_i| \le C(1 + |s|^{3/4})$ for $s \le 0$. -/
def HasBackwardEnvelope (z₁ z₂ : ℝ → ℝ) (C : ℝ) : Prop :=
  ∀ s : ℝ, s ≤ 0 →
    |z₁ s| ≤ C * (1 + |s| ^ ((3 : ℝ) / 4)) ∧
    |z₂ s| ≤ C * (1 + |s| ^ ((3 : ℝ) / 4)) ∧
    |∫ r in s..(0 : ℝ), z₁ r| ≤ C * (1 + |s| ^ ((3 : ℝ) / 4)) ∧
    |∫ r in s..(0 : ℝ), z₂ r| ≤ C * (1 + |s| ^ ((3 : ℝ) / 4))

lemma hasBackwardEnvelope_iff (z₁ z₂ : ℝ → ℝ) (C : ℝ) :
    HasBackwardEnvelope z₁ z₂ C ↔
      ∀ s : ℝ, s ≤ 0 →
        |z₁ s| ≤ C * (1 + |s| ^ ((3 : ℝ) / 4)) ∧
        |z₂ s| ≤ C * (1 + |s| ^ ((3 : ℝ) / 4)) ∧
        |∫ r in s..(0 : ℝ), z₁ r| ≤ C * (1 + |s| ^ ((3 : ℝ) / 4)) ∧
        |∫ r in s..(0 : ℝ), z₂ r| ≤ C * (1 + |s| ^ ((3 : ℝ) / 4)) := by
  rfl

/-- Explicit exponential envelope constant $\exp(4 C (1 + (8 C / a)^3))$ dominating
$\exp((a/2) s + 4 C (1 + |s|^{3/4}))$ uniformly on $s \le 0$. -/
noncomputable def envExpConst (a C : ℝ) : ℝ :=
  Real.exp (4 * C * (1 + (8 * C / a) ^ 3))

lemma envExpConst_def (a C : ℝ) :
    envExpConst a C = Real.exp (4 * C * (1 + (8 * C / a) ^ 3)) := by rfl

lemma envExpConst_pos (a C : ℝ) : 0 < envExpConst a C := Real.exp_pos _

private lemma rpow_three_fourths_le {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 4) ≤ 1 + x := by
  rcases le_or_gt x 1 with h1 | h1
  · exact (Real.rpow_le_one hx h1 (by norm_num)).trans (by linarith)
  · exact (Real.rpow_le_rpow_of_exponent_le h1.le (by norm_num : (3 : ℝ) / 4 ≤ 1)).trans
      (by rw [Real.rpow_one]; linarith)

/-- Exponential absorption of the $4 C (1 + |s|^{3/4})$ envelope by any linear decay $a s$
($a > 0$, $s \le 0$). -/
theorem exp_add_four_mul_envelope_le {a C s : ℝ} (ha : 0 < a) (hC : 0 < C) (hs : s ≤ 0) :
    Real.exp (a * s + 4 * C * (1 + |s| ^ ((3 : ℝ) / 4))) ≤
      envExpConst a C * Real.exp ((a / 2) * s) := by
  rw [envExpConst_def, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hlam : 0 < a / (8 * C) := by positivity
  have habs : |s| = -s := abs_of_nonpos hs
  have hmul : ((a / (8 * C)) ^ 4 * |s|) ^ ((3 : ℝ) / 4) ≤ 1 + (a / (8 * C)) ^ 4 * |s| :=
    rpow_three_fourths_le (by positivity)
  have hpow : ((a / (8 * C)) ^ 4) ^ ((3 : ℝ) / 4) = (a / (8 * C)) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlam.le]
    norm_num
  rw [Real.mul_rpow (by positivity) (abs_nonneg s), hpow] at hmul
  have hinv_pos : 0 < (8 * C / a) ^ 3 := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hmul hinv_pos.le
  have h1 : (8 * C / a) ^ 3 * ((a / (8 * C)) ^ 3 * |s| ^ ((3 : ℝ) / 4)) =
      |s| ^ ((3 : ℝ) / 4) := by field_simp [ha.ne', hC.ne']
  have h2 : (8 * C / a) ^ 3 * (1 + (a / (8 * C)) ^ 4 * |s|) =
      (8 * C / a) ^ 3 + (a / (8 * C)) * |s| := by field_simp [ha.ne', hC.ne']
  rw [h1, h2] at hscaled
  have h3 : 4 * C * (1 + |s| ^ ((3 : ℝ) / 4)) ≤
      4 * C * (1 + (8 * C / a) ^ 3) + (a / 2) * (-s) := by
    have hmul4 := mul_le_mul_of_nonneg_left hscaled (by positivity : 0 ≤ 4 * C)
    have h4 : 4 * C * ((8 * C / a) ^ 3 + a / (8 * C) * |s|) =
        4 * C * (8 * C / a) ^ 3 + (a / 2) * |s| := by field_simp [hC.ne']; ring
    rw [habs] at h4 hmul4 ⊢
    linarith
  linarith

private lemma exp_add_two_mul_envelope_le {a C s : ℝ} (ha : 0 < a) (hC : 0 < C) (hs : s ≤ 0) :
    Real.exp (a * s + 2 * C * (1 + |s| ^ ((3 : ℝ) / 4))) ≤
      envExpConst a C * Real.exp ((a / 2) * s) :=
  (Real.exp_le_exp.mpr (by
    have hnn : 0 ≤ C * (1 + |s| ^ ((3 : ℝ) / 4)) := by positivity
    linarith)).trans (exp_add_four_mul_envelope_le ha hC hs)

private lemma abs_integral_sub_le_envelope {z₁ z₂ : ℝ → ℝ} {C s : ℝ}
    (hz₁ : LocallyIntegrable z₁ volume) (hz₂ : LocallyIntegrable z₂ volume)
    (hEnv : HasBackwardEnvelope z₁ z₂ C) (hs : s ≤ 0) :
    |∫ r in s..(0 : ℝ), (z₁ r - z₂ r)| ≤ 2 * C * (1 + |s| ^ ((3 : ℝ) / 4)) := by
  have h := hEnv s hs
  rw [intervalIntegral.integral_sub (intervalIntegrable_of_locallyIntegrable hz₁ s 0)
    (intervalIntegrable_of_locallyIntegrable hz₂ s 0)]
  exact (abs_sub _ _).trans (by linarith [h.2.2.1, h.2.2.2])

private lemma abs_integral_sub_le_of_close {z₁ z₂ : ℝ → ℝ} {R ρ a b : ℝ}
    (hClose : ∀ r ∈ Set.Icc (-R) 0, |z₁ r - z₂ r| ≤ ρ)
    (hab : a ≤ b) (ha : -R ≤ a) (hb : b ≤ 0) :
    |∫ r in a..b, (z₁ r - z₂ r)| ≤ (b - a) * ρ := by
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := ρ)
    (f := fun r ↦ z₁ r - z₂ r) fun r hr ↦ by
      rw [Set.uIoc_of_le hab] at hr
      simpa only [Real.norm_eq_abs] using hClose r ⟨ha.trans hr.1.le, hr.2.trans hb⟩
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab), mul_comm] using h1

private lemma abs_integral_sub_le_R_mul_rho {z₁ z₂ : ℝ → ℝ} {R ρ a b : ℝ}
    (hρ : 0 ≤ ρ) (hClose : ∀ r ∈ Set.Icc (-R) 0, |z₁ r - z₂ r| ≤ ρ)
    (hab : a ≤ b) (ha : -R ≤ a) (hb : b ≤ 0) :
    |∫ r in a..b, (z₁ r - z₂ r)| ≤ R * ρ :=
  (abs_integral_sub_le_of_close hClose hab ha hb).trans
    (mul_le_mul_of_nonneg_right (by linarith) hρ)

private lemma intervalIntegral_exp_half_le {a t : ℝ} (ha : 0 < a) :
    ∫ s in t..(0 : ℝ), Real.exp ((a / 2) * (t - s)) ≤ 2 / a := by
  have hreal : ∫ s in t..(0 : ℝ), Real.exp ((a / 2) * (t - s)) =
      (1 - Real.exp ((a / 2) * t)) / (a / 2) := by
    have hderiv : ∀ s ∈ Set.uIcc t 0, HasDerivAt
        (fun s ↦ -(2 / a) * Real.exp ((a / 2) * (t - s)))
        (Real.exp ((a / 2) * (t - s))) s := fun s _ ↦ by
      have h1 : HasDerivAt (fun s ↦ (a / 2) * (t - s)) (-(a / 2)) s := by
        simpa using ((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (a / 2)
      have h2 := ((Real.hasDerivAt_exp _).comp s h1).const_mul (-(2 / a))
      have hval : -(2 / a) * (Real.exp ((a / 2) * (t - s)) * -(a / 2)) =
          Real.exp ((a / 2) * (t - s)) := by field_simp [ha.ne']
      rwa [hval] at h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (((continuous_const.mul (continuous_const.sub continuous_id)).rexp).intervalIntegrable _ _)]
    simp only [sub_zero, sub_self, mul_zero, Real.exp_zero]
    field_simp [ha.ne']; ring
  rw [hreal, div_le_iff₀ (half_pos ha)]
  have h1 : 0 < Real.exp ((a / 2) * t) := Real.exp_pos _
  have h2 : 2 / a * (a / 2) = 1 := by field_simp [ha.ne']
  linarith

private lemma tail_err_linear_le {a C R ρ t : ℝ} (ha : 0 < a) (hC : 0 < C) (hR : 0 ≤ R)
    (hρ : 0 ≤ ρ) {z₁ z₂ : ℝ → ℝ} (hz₁ : LocallyIntegrable z₁ volume)
    (hz₂ : LocallyIntegrable z₂ volume) (hEnv : HasBackwardEnvelope z₁ z₂ C)
    (hClose : ∀ s ∈ Set.Icc (-R) 0, |z₁ s - z₂ s| ≤ ρ) (ht : t ≤ 0) :
    Real.exp (a * t) * |1 - Real.exp (∫ r in t..(0 : ℝ), (z₁ r - z₂ r))| ≤
      (1 + 2 * envExpConst a C) * Real.exp (-(a / 2) * R) +
        (R * ρ + ρ) * Real.exp ((2 * R + 1) * ρ) := by
  by_cases htR : -R ≤ t
  · have hint := abs_integral_sub_le_R_mul_rho hρ hClose ht htR le_rfl
    have hexp1 : Real.exp (a * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ha.le ht)
    have hdiff : |1 - Real.exp (∫ r in t..(0 : ℝ), (z₁ r - z₂ r))| ≤
        (R * ρ) * Real.exp (R * ρ) := by
      rw [abs_sub_comm]
      exact (abs_exp_sub_one_le _).trans (mul_le_mul hint (Real.exp_le_exp.mpr hint)
        (Real.exp_nonneg _) (mul_nonneg hR hρ))
    have hloc : (R * ρ) * Real.exp (R * ρ) ≤ (R * ρ + ρ) * Real.exp ((2 * R + 1) * ρ) :=
      mul_le_mul (by linarith) (Real.exp_le_exp.mpr (by nlinarith))
        (Real.exp_nonneg _) (by positivity)
    have htail_nn : 0 ≤ (1 + 2 * envExpConst a C) * Real.exp (-(a / 2) * R) :=
      mul_nonneg (by linarith [envExpConst_pos a C]) (Real.exp_nonneg _)
    calc Real.exp (a * t) * |1 - Real.exp (∫ r in t..(0 : ℝ), (z₁ r - z₂ r))|
        ≤ 1 * ((R * ρ) * Real.exp (R * ρ)) :=
          mul_le_mul hexp1 hdiff (abs_nonneg _) zero_le_one
      _ ≤ _ := by linarith
  · push Not at htR
    have hint := abs_integral_sub_le_envelope hz₁ hz₂ hEnv ht
    have hdiff : |1 - Real.exp (∫ r in t..(0 : ℝ), (z₁ r - z₂ r))| ≤
        1 + Real.exp (2 * C * (1 + |t| ^ ((3 : ℝ) / 4))) := by
      have hexp_le := Real.exp_le_exp.mpr ((le_abs_self _).trans hint)
      calc |1 - Real.exp (∫ r in t..(0 : ℝ), (z₁ r - z₂ r))|
          ≤ |1| + |Real.exp (∫ r in t..(0 : ℝ), (z₁ r - z₂ r))| := abs_sub _ _
        _ = 1 + Real.exp (∫ r in t..(0 : ℝ), (z₁ r - z₂ r)) := by
            rw [abs_one, abs_of_pos (Real.exp_pos _)]
        _ ≤ 1 + Real.exp (2 * C * (1 + |t| ^ ((3 : ℝ) / 4))) := by linarith
    have h2 : Real.exp (a * t) * Real.exp (2 * C * (1 + |t| ^ ((3 : ℝ) / 4))) ≤
        envExpConst a C * Real.exp (-(a / 2) * R) := by
      rw [← Real.exp_add]
      exact (exp_add_two_mul_envelope_le ha hC ht).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (envExpConst_pos a C).le)
    have h1 : Real.exp (a * t) ≤ Real.exp (-(a / 2) * R) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hloc_nn : 0 ≤ (R * ρ + ρ) * Real.exp ((2 * R + 1) * ρ) :=
      mul_nonneg (by positivity) (Real.exp_nonneg _)
    calc Real.exp (a * t) * |1 - Real.exp (∫ r in t..(0 : ℝ), (z₁ r - z₂ r))|
        ≤ Real.exp (a * t) * (1 + Real.exp (2 * C * (1 + |t| ^ ((3 : ℝ) / 4)))) :=
          mul_le_mul_of_nonneg_left hdiff (Real.exp_nonneg _)
      _ = Real.exp (a * t) + Real.exp (a * t) * Real.exp (2 * C * (1 + |t| ^ ((3 : ℝ) / 4))) := by
          ring
      _ ≤ Real.exp (-(a / 2) * R) + envExpConst a C * Real.exp (-(a / 2) * R) :=
          add_le_add h1 h2
      _ ≤ (1 + 2 * envExpConst a C) * Real.exp (-(a / 2) * R) +
            (R * ρ + ρ) * Real.exp ((2 * R + 1) * ρ) := by
          have := mul_nonneg (envExpConst_pos a C).le (Real.exp_nonneg (-(a / 2) * R))
          linarith

private lemma tail_err_mismatch_le {a C R ρ s t : ℝ} (ha : 0 < a) (hC : 0 < C) (hρ : 0 ≤ ρ)
    (hR : 0 ≤ R) {z₁ z₂ : ℝ → ℝ} (hz₁ : LocallyIntegrable z₁ volume)
    (hz₂ : LocallyIntegrable z₂ volume) (hEnv : HasBackwardEnvelope z₁ z₂ C)
    (hClose : ∀ r ∈ Set.Icc (-R) 0, |z₁ r - z₂ r| ≤ ρ)
    (hs : s ≤ 0) (ht : t ≤ 0) (hm : min s t ≤ 0) :
    Real.exp (a * min s t) *
        |Real.exp (∫ r in s..(0 : ℝ), (z₁ r - z₂ r)) -
          Real.exp (∫ r in t..(0 : ℝ), (z₁ r - z₂ r))| ≤
      (1 + 2 * envExpConst a C) * Real.exp (-(a / 2) * R) +
        (R * ρ + ρ) * Real.exp ((2 * R + 1) * ρ) := by
  by_cases hmR : -R ≤ min s t
  · have hsR : -R ≤ s := hmR.trans (min_le_left s t)
    have htR : -R ≤ t := hmR.trans (min_le_right s t)
    have hs_int := abs_integral_sub_le_R_mul_rho hρ hClose hs hsR le_rfl
    have hst_int : |∫ r in s..t, (z₂ r - z₁ r)| ≤ R * ρ := by
      rcases le_total s t with hst | hts
      · rw [show (fun r ↦ z₂ r - z₁ r) = fun r ↦ -(z₁ r - z₂ r) by ext r; ring,
          intervalIntegral.integral_neg, abs_neg]
        exact abs_integral_sub_le_R_mul_rho hρ hClose hst hsR ht
      · rw [intervalIntegral.integral_symm,
          show (fun r ↦ z₂ r - z₁ r) = fun r ↦ -(z₁ r - z₂ r) by ext r; ring,
          intervalIntegral.integral_neg, neg_neg]
        exact abs_integral_sub_le_R_mul_rho hρ hClose hts htR hs
    have hsplit : (∫ r in t..(0 : ℝ), (z₁ r - z₂ r)) =
        (∫ r in s..(0 : ℝ), (z₁ r - z₂ r)) + ∫ r in s..t, (z₂ r - z₁ r) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_of_locallyIntegrable hz₁ s t).sub
          (intervalIntegrable_of_locallyIntegrable hz₂ s t))
        ((intervalIntegrable_of_locallyIntegrable hz₁ t 0).sub
          (intervalIntegrable_of_locallyIntegrable hz₂ t 0))
      have h2 : (∫ r in s..t, (z₂ r - z₁ r)) = -(∫ r in s..t, (z₁ r - z₂ r)) := by
        rw [← intervalIntegral.integral_neg]; congr 1; ext r; ring
      linarith
    have hfac : |Real.exp (∫ r in s..(0 : ℝ), (z₁ r - z₂ r)) -
        Real.exp (∫ r in t..(0 : ℝ), (z₁ r - z₂ r))| =
        Real.exp (∫ r in s..(0 : ℝ), (z₁ r - z₂ r)) *
          |Real.exp (∫ r in s..t, (z₂ r - z₁ r)) - 1| := by
      rw [hsplit, Real.exp_add, show Real.exp (∫ r in s..(0 : ℝ), (z₁ r - z₂ r)) -
        Real.exp (∫ r in s..(0 : ℝ), (z₁ r - z₂ r)) * Real.exp (∫ r in s..t, (z₂ r - z₁ r)) =
        -(Real.exp (∫ r in s..(0 : ℝ), (z₁ r - z₂ r)) *
          (Real.exp (∫ r in s..t, (z₂ r - z₁ r)) - 1)) by ring,
        abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp_m : Real.exp (a * min s t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ha.le hm)
    have htail_nn : 0 ≤ (1 + 2 * envExpConst a C) * Real.exp (-(a / 2) * R) :=
      mul_nonneg (by linarith [envExpConst_pos a C]) (Real.exp_nonneg _)
    calc Real.exp (a * min s t) *
          |Real.exp (∫ r in s..(0 : ℝ), (z₁ r - z₂ r)) -
            Real.exp (∫ r in t..(0 : ℝ), (z₁ r - z₂ r))|
        ≤ 1 * (Real.exp (R * ρ) * ((R * ρ) * Real.exp (R * ρ))) := by
          rw [hfac]
          refine mul_le_mul hexp_m (mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans hs_int))
            ((abs_exp_sub_one_le _).trans (mul_le_mul hst_int (Real.exp_le_exp.mpr hst_int)
              (Real.exp_nonneg _) (mul_nonneg hR hρ)))
            (abs_nonneg _) (Real.exp_nonneg _)) (mul_nonneg (Real.exp_nonneg _) (abs_nonneg _))
            zero_le_one
      _ = (R * ρ) * Real.exp (2 * R * ρ) := by rw [one_mul, mul_left_comm, ← Real.exp_add]; ring_nf
      _ ≤ (R * ρ + ρ) * Real.exp ((2 * R + 1) * ρ) :=
          mul_le_mul (by linarith) (Real.exp_le_exp.mpr (by nlinarith))
            (Real.exp_nonneg _) (by positivity)
      _ ≤ _ := by linarith
  · push Not at hmR
    have hs_abs : |s| ≤ |min s t| := by
      rw [abs_of_nonpos hs, abs_of_nonpos hm]; linarith [min_le_left s t]
    have ht_abs : |t| ≤ |min s t| := by
      rw [abs_of_nonpos ht, abs_of_nonpos hm]; linarith [min_le_right s t]
    have hs_int : ∫ r in s..(0 : ℝ), (z₁ r - z₂ r) ≤ 2 * C * (1 + |min s t| ^ ((3 : ℝ) / 4)) := by
      have h1 := (le_abs_self _).trans (abs_integral_sub_le_envelope hz₁ hz₂ hEnv hs)
      have h2 := Real.rpow_le_rpow (abs_nonneg s) hs_abs (by norm_num : (0 : ℝ) ≤ 3 / 4)
      nlinarith
    have ht_int : ∫ r in t..(0 : ℝ), (z₁ r - z₂ r) ≤ 2 * C * (1 + |min s t| ^ ((3 : ℝ) / 4)) := by
      have h1 := (le_abs_self _).trans (abs_integral_sub_le_envelope hz₁ hz₂ hEnv ht)
      have h2 := Real.rpow_le_rpow (abs_nonneg t) ht_abs (by norm_num : (0 : ℝ) ≤ 3 / 4)
      nlinarith
    have hdiff : |Real.exp (∫ r in s..(0 : ℝ), (z₁ r - z₂ r)) -
        Real.exp (∫ r in t..(0 : ℝ), (z₁ r - z₂ r))| ≤
        2 * Real.exp (2 * C * (1 + |min s t| ^ ((3 : ℝ) / 4))) := by
      calc |Real.exp (∫ r in s..(0 : ℝ), (z₁ r - z₂ r)) -
            Real.exp (∫ r in t..(0 : ℝ), (z₁ r - z₂ r))|
          ≤ |Real.exp (∫ r in s..(0 : ℝ), (z₁ r - z₂ r))| +
            |Real.exp (∫ r in t..(0 : ℝ), (z₁ r - z₂ r))| := abs_sub _ _
        _ = Real.exp (∫ r in s..(0 : ℝ), (z₁ r - z₂ r)) +
            Real.exp (∫ r in t..(0 : ℝ), (z₁ r - z₂ r)) := by
            rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
        _ ≤ 2 * Real.exp (2 * C * (1 + |min s t| ^ ((3 : ℝ) / 4))) := by
            linarith [Real.exp_le_exp.mpr hs_int, Real.exp_le_exp.mpr ht_int]
    have hloc_nn : 0 ≤ (R * ρ + ρ) * Real.exp ((2 * R + 1) * ρ) := by positivity
    calc Real.exp (a * min s t) *
          |Real.exp (∫ r in s..(0 : ℝ), (z₁ r - z₂ r)) -
            Real.exp (∫ r in t..(0 : ℝ), (z₁ r - z₂ r))|
        ≤ 2 * Real.exp (a * min s t + 2 * C * (1 + |min s t| ^ ((3 : ℝ) / 4))) := by
          rw [Real.exp_add, ← mul_assoc, mul_comm 2, mul_assoc]
          exact mul_le_mul_of_nonneg_left hdiff (Real.exp_nonneg _)
      _ ≤ 2 * (envExpConst a C * Real.exp ((a / 2) * min s t)) :=
          mul_le_mul_of_nonneg_left (exp_add_two_mul_envelope_le ha hC hm) zero_le_two
      _ ≤ 2 * (envExpConst a C * Real.exp (-(a / 2) * R)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by nlinarith)) (envExpConst_pos a C).le) zero_le_two
      _ ≤ (1 + 2 * envExpConst a C) * Real.exp (-(a / 2) * R) +
            (R * ρ + ρ) * Real.exp ((2 * R + 1) * ρ) := by
          linarith [Real.exp_nonneg (-(a / 2) * R)]

end EnvelopeHelpers

/-! ### 2. Unified Deterministic Perturbation Theorem for Backward Lyapunov–Perron Curves -/

section UnifiedPerturbation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Combined perturbation error functional for two paths sharing `HasBackwardEnvelope z₁ z₂ C` and
uniform proximity `ρ` on `[-R, 0]`. -/
noncomputable def pathPerturbErr (γ C R ρ : ℝ) : ℝ :=
  (1 + 2 * envExpConst γ C) * Real.exp (-(γ / 2) * R) +
    (R * ρ + ρ) * Real.exp ((2 * R + 1) * ρ)

lemma pathPerturbErr_def (γ C R ρ : ℝ) :
    pathPerturbErr γ C R ρ =
      (1 + 2 * envExpConst γ C) * Real.exp (-(γ / 2) * R) +
        (R * ρ + ρ) * Real.exp ((2 * R + 1) * ρ) := by rfl

lemma pathPerturbErr_nonneg {γ C R ρ : ℝ} (hR : 0 ≤ R) (hρ : 0 ≤ ρ) :
    0 ≤ pathPerturbErr γ C R ρ := by
  rw [pathPerturbErr_def]
  exact add_nonneg (mul_nonneg (by linarith [envExpConst_pos γ C]) (Real.exp_nonneg _))
    (mul_nonneg (by positivity) (Real.exp_nonneg _))

/-- Unified deterministic perturbation bound covering both Step 1 (`u₁ - u₂`) and Step 2
(`D_ξ u₁ h - D_ξ u₂ h`) of Theorem 4.3 (`\label{th:3-4.3}`). -/
theorem norm_weightedDiff_le {A : DiscretePositiveOperator H} {σ L μ' β₁ β₂ C R ρ D_loc D_tail : ℝ}
    {N : ℕ} (hN : 1 ≤ N) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (hL : 0 < L)
    {z₁ z₂ : ℝ → ℝ} (hz₁ : LocallyIntegrable z₁ volume) (hz₂ : LocallyIntegrable z₂ volume)
    (hβ₁ : β₁ ∈ Set.Ioo (A.eig (N - 1)) (A.eig N))
    (hβ₂ : β₂ ∈ Set.Ioo (A.eig (N - 1)) (A.eig N))
    (hβ_lt : β₂ < β₁) (hle₁ : lpContractionConst A σ L N β₁ ≤ μ') (hμ'1 : μ' < 1)
    (hC : 0 < C) (hR : 0 ≤ R) (hρ : 0 ≤ ρ) (hD_loc : 0 ≤ D_loc) (hD_tail : 0 ≤ D_tail)
    (hEnv : HasBackwardEnvelope z₁ z₂ C) (hClose : ∀ s ∈ Set.Icc (-R) 0, |z₁ s - z₂ s| ≤ ρ)
    {η₁ η₂ : FractionalPowerSpace A σ} {ψ₁ ψ₂ : BackCurveSpace A σ}
    {G₁ G₂ : ℝ → H}
    (hg₁_m : AEStronglyMeasurable (fun s ↦ lpWeight β₁ z₁ s • G₁ s) volume)
    (hg₁_b : ∃ M₁, ∀ s, ‖lpWeight β₁ z₁ s • G₁ s‖ ≤ M₁)
    (hg₂_m : AEStronglyMeasurable (fun s ↦ lpWeight β₂ z₂ s • G₂ s) volume)
    (hg₂_b : ∃ M₂, ∀ s, ‖lpWeight β₂ z₂ s • G₂ s‖ ≤ M₂)
    (hψ₁_eq : ∀ (t : ℝ) (ht : t ≤ 0), ψ₁ ⟨t, ht⟩ =
      Real.exp (β₁ * t) • expNegALow A σ N t η₁ +
      lowModeBackIntegral A σ N β₁ (fun s ↦ lpWeight β₁ z₁ s • G₁ s) t +
      highModeIntegral A σ N β₁ (fun s ↦ lpWeight β₁ z₁ s • G₁ s) t)
    (hψ₂_eq : ∀ (t : ℝ) (ht : t ≤ 0), ψ₂ ⟨t, ht⟩ =
      Real.exp (β₂ * t) • expNegALow A σ N t η₂ +
      lowModeBackIntegral A σ N β₂ (fun s ↦ lpWeight β₂ z₂ s • G₂ s) t +
      highModeIntegral A σ N β₂ (fun s ↦ lpWeight β₂ z₂ s • G₂ s) t)
    (hG₂_bound : ∀ s ≤ 0, ‖G₂ s‖ ≤ L * ‖fromWeightedBack β₂ z₂ ψ₂ s‖)
    (hG_diff : ∀ s ≤ 0, ‖G₁ s - G₂ s‖ ≤
      L * ‖fromWeightedBack β₁ z₁ ψ₁ s - fromWeightedBack β₂ z₂ ψ₂ s‖ +
      (if -R ≤ s then D_loc else D_tail * Real.exp (2 * C * (1 + |s| ^ ((3 : ℝ) / 4)))) *
        ‖fromWeightedBack β₂ z₂ ψ₂ s‖) :
    let γ := min (β₁ - β₂) ((β₁ - A.eig (N - 1)) / 2)
    let E := pathPerturbErr γ C R ρ
    let K_drift := D_loc * Real.exp (R * ρ) +
      D_tail * envExpConst γ C * Real.exp (-(γ / 2) * R)
    let K_ker := (A.eig (N - 1)) ^ σ / (β₁ - A.eig (N - 1)) +
      (σ ^ σ * Real.Gamma (1 - σ) / (A.eig N - β₁) ^ (1 - σ) +
        (A.eig N) ^ σ / (A.eig N - β₁))
    ∀ t ≤ 0, lpWeight β₁ z₁ t * ‖fromWeightedBack β₁ z₁ ψ₁ t - fromWeightedBack β₂ z₂ ψ₂ t‖ ≤
      (1 - μ')⁻¹ * (‖η₁ - η₂‖ + E * ‖η₂‖ +
        (K_ker * K_drift + (2 * L * (A.eig (N - 1)) ^ σ / (β₁ - A.eig (N - 1)) +
          lpHighConst A σ L N β₁) * E) * ‖ψ₂‖) := by
  intro γ E K_drift K_ker
  have hδ_pos : 0 < β₁ - β₂ := sub_pos.mpr hβ_lt
  have hlam_pos : 0 < β₁ - A.eig (N - 1) := sub_pos.mpr hβ₁.1
  have hγ_pos : 0 < γ := lt_min hδ_pos (half_pos hlam_pos)
  have hγ_le_δ : γ ≤ β₁ - β₂ := min_le_left _ _
  have hγ_le_half : γ ≤ (β₁ - A.eig (N - 1)) / 2 := min_le_right _ _
  have h1μ_pos : 0 < 1 - μ' := sub_pos.mpr hμ'1
  -- Weight ratio `lpWeight β₁ z₁ t * (lpWeight β₂ z₂ t)⁻¹ = exp ((β₁ - β₂) t + ∫_t^0 (z₁ - z₂))`.
  have hw_ratio : ∀ s : ℝ, lpWeight β₁ z₁ s * (lpWeight β₂ z₂ s)⁻¹ =
      Real.exp ((β₁ - β₂) * s + ∫ r in s..(0 : ℝ), (z₁ r - z₂ r)) := fun s ↦ by
    rw [lpWeight_def, lpWeight_def, ← Real.exp_neg, ← Real.exp_add,
      intervalIntegral.integral_sub (intervalIntegrable_of_locallyIntegrable hz₁ s 0)
        (intervalIntegrable_of_locallyIntegrable hz₂ s 0),
      intervalIntegral.integral_symm 0 s, intervalIntegral.integral_symm 0 s]
    congr 1; ring
  have hw_ratio_bdd : ∀ s ≤ 0, lpWeight β₁ z₁ s * (lpWeight β₂ z₂ s)⁻¹ ≤ envExpConst γ C := by
    intro s hs
    rw [hw_ratio s]
    have h1 := abs_integral_sub_le_envelope hz₁ hz₂ hEnv hs
    calc Real.exp ((β₁ - β₂) * s + ∫ r in s..(0 : ℝ), (z₁ r - z₂ r))
        ≤ Real.exp (γ * s + 2 * C * (1 + |s| ^ ((3 : ℝ) / 4))) :=
          Real.exp_le_exp.mpr (by nlinarith [le_abs_self (∫ r in s..(0 : ℝ), (z₁ r - z₂ r))])
      _ ≤ envExpConst γ C * Real.exp ((γ / 2) * s) := exp_add_two_mul_envelope_le hγ_pos hC hs
      _ ≤ envExpConst γ C * 1 := mul_le_mul_of_nonneg_left
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (half_pos hγ_pos).le hs))
          (envExpConst_pos γ C).le
      _ = envExpConst γ C := mul_one _
  -- Build the bounded continuous weighted difference curve `w ∈ BackCurveSpace A σ`.
  let u₁ : ℝ → FractionalPowerSpace A σ := fromWeightedBack β₁ z₁ ψ₁
  let u₂ : ℝ → FractionalPowerSpace A σ := fromWeightedBack β₂ z₂ ψ₂
  let w : BackCurveSpace A σ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t : Set.Iic (0 : ℝ) ↦ lpWeight β₁ z₁ t.1 • (u₁ t.1 - u₂ t.1))
    (((continuous_lpWeight β₁ hz₁).comp continuous_subtype_val).smul
      (((continuousOn_fromWeightedBack β₁ hz₁ ψ₁).comp_continuous continuous_subtype_val
          (fun t ↦ t.2)).sub
        ((continuousOn_fromWeightedBack β₂ hz₂ ψ₂).comp_continuous continuous_subtype_val
          (fun t ↦ t.2))))
    (‖ψ₁‖ + envExpConst γ C * ‖ψ₂‖)
    (fun ⟨t, ht⟩ ↦ by
      rw [smul_sub]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [show lpWeight β₁ z₁ t • u₁ t = ψ₁ ⟨t, ht⟩ by
          simp [u₁, fromWeightedBack_of_nonpos β₁ z₁ ψ₁ ht, smul_smul,
            mul_inv_cancel₀ (lpWeight_ne_zero β₁ z₁ t)]]
        exact ψ₁.norm_coe_le_norm ⟨t, ht⟩
      · rw [show lpWeight β₁ z₁ t • u₂ t =
            (lpWeight β₁ z₁ t * (lpWeight β₂ z₂ t)⁻¹) • ψ₂ ⟨t, ht⟩ by
          simp [u₂, fromWeightedBack_of_nonpos β₂ z₂ ψ₂ ht, smul_smul],
          norm_smul, Real.norm_of_nonneg (mul_nonneg (lpWeight_nonneg _ _ _)
            (inv_nonneg.mpr (lpWeight_nonneg _ _ _)))]
        exact mul_le_mul (hw_ratio_bdd t ht) (ψ₂.norm_coe_le_norm _) (norm_nonneg _)
          (envExpConst_pos γ C).le)
  have hw_norm : ∀ {s : ℝ} (hs : s ≤ 0), lpWeight β₁ z₁ s * ‖u₁ s - u₂ s‖ = ‖w ⟨s, hs⟩‖ :=
    fun {s} hs ↦ by
      change lpWeight β₁ z₁ s * ‖u₁ s - u₂ s‖ = ‖lpWeight β₁ z₁ s • (u₁ s - u₂ s)‖
      rw [norm_smul, Real.norm_of_nonneg (lpWeight_nonneg β₁ z₁ s)]
  -- Unweighted equations for `u₁` and `u₂` on `t ≤ 0`.
  obtain ⟨M₁, hM₁⟩ := hg₁_b; obtain ⟨M₂, hM₂⟩ := hg₂_b
  have hu₁_eq : ∀ {t : ℝ}, t ≤ 0 → u₁ t =
      Real.exp (∫ r in (0 : ℝ)..t, z₁ r) • expNegALow A σ N t η₁ +
      (∫ s in (0 : ℝ)..t, Real.exp (∫ r in s..t, z₁ r) • expNegALowFromH A σ N (t - s) (G₁ s)) +
      (∫ s in Set.Iic t, Real.exp (∫ r in s..t, z₁ r) • expNegAHighFromH A σ N (t - s) (G₁ s)) := by
    intro t ht
    rw [show u₁ t = (lpWeight β₁ z₁ t)⁻¹ • ψ₁ ⟨t, ht⟩ from fromWeightedBack_of_nonpos β₁ z₁ ψ₁ ht,
      hψ₁_eq t ht, smul_add, smul_add]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · rw [smul_smul, lpWeight_def, ← Real.exp_neg, ← Real.exp_add]; congr 2; ring
    · rw [lowModeBackIntegral_def, ← intervalIntegral.integral_smul]
      exact intervalIntegral.integral_congr fun s _ ↦ by
        rw [map_smul, smul_smul, smul_smul, inv_lpWeight_mul_exp_mul β₁ hz₁ s t]
    · rw [highModeIntegral_def, ← integral_smul]
      exact setIntegral_congr_fun measurableSet_Iic fun s _ ↦ by
        rw [map_smul, smul_smul, smul_smul, inv_lpWeight_mul_exp_mul β₁ hz₁ s t]
  have hu₂_eq : ∀ {t : ℝ}, t ≤ 0 → u₂ t =
      Real.exp (∫ r in (0 : ℝ)..t, z₂ r) • expNegALow A σ N t η₂ +
      (∫ s in (0 : ℝ)..t, Real.exp (∫ r in s..t, z₂ r) • expNegALowFromH A σ N (t - s) (G₂ s)) +
      (∫ s in Set.Iic t, Real.exp (∫ r in s..t, z₂ r) • expNegAHighFromH A σ N (t - s) (G₂ s)) := by
    intro t ht
    rw [show u₂ t = (lpWeight β₂ z₂ t)⁻¹ • ψ₂ ⟨t, ht⟩ from fromWeightedBack_of_nonpos β₂ z₂ ψ₂ ht,
      hψ₂_eq t ht, smul_add, smul_add]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · rw [smul_smul, lpWeight_def, ← Real.exp_neg, ← Real.exp_add]; congr 2; ring
    · rw [lowModeBackIntegral_def, ← intervalIntegral.integral_smul]
      exact intervalIntegral.integral_congr fun s _ ↦ by
        rw [map_smul, smul_smul, smul_smul, inv_lpWeight_mul_exp_mul β₂ hz₂ s t]
    · rw [highModeIntegral_def, ← integral_smul]
      exact setIntegral_congr_fun measurableSet_Iic fun s _ ↦ by
        rw [map_smul, smul_smul, smul_smul, inv_lpWeight_mul_exp_mul β₂ hz₂ s t]
  -- Pointwise drift-perturbation bound for `s ≤ 0`.
  have hdrift_pt : ∀ {s : ℝ} (hs : s ≤ 0),
      (if -R ≤ s then D_loc else D_tail * Real.exp (2 * C * (1 + |s| ^ ((3 : ℝ) / 4)))) *
        (lpWeight β₁ z₁ s * ‖u₂ s‖) ≤ K_drift * ‖ψ₂‖ := by
    intro s hs
    have hu₂_n : lpWeight β₁ z₁ s * ‖u₂ s‖ ≤
        Real.exp ((β₁ - β₂) * s + ∫ r in s..(0 : ℝ), (z₁ r - z₂ r)) * ‖ψ₂‖ := by
      rw [show u₂ s = (lpWeight β₂ z₂ s)⁻¹ • ψ₂ ⟨s, hs⟩ from fromWeightedBack_of_nonpos β₂ z₂ ψ₂ hs,
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (lpWeight_nonneg _ _ _)), ← mul_assoc,
        hw_ratio s]
      exact mul_le_mul_of_nonneg_left (ψ₂.norm_coe_le_norm _) (Real.exp_nonneg _)
    by_cases hsR : -R ≤ s
    · rw [ite_eq_left hsR]
      have hint := abs_integral_sub_le_R_mul_rho hρ hClose hs hsR le_rfl
      have hfac : Real.exp ((β₁ - β₂) * s + ∫ r in s..(0 : ℝ), (z₁ r - z₂ r)) ≤
          Real.exp (R * ρ) := Real.exp_le_exp.mpr (by
        have : (β₁ - β₂) * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hδ_pos.le hs
        linarith [le_abs_self (∫ r in s..(0 : ℝ), (z₁ r - z₂ r))])
      have htail_nn : 0 ≤ D_tail * envExpConst γ C * Real.exp (-(γ / 2) * R) :=
        mul_nonneg (mul_nonneg hD_tail (envExpConst_pos γ C).le) (Real.exp_nonneg _)
      calc D_loc * (lpWeight β₁ z₁ s * ‖u₂ s‖)
          ≤ D_loc * (Real.exp (R * ρ) * ‖ψ₂‖) :=
            mul_le_mul_of_nonneg_left
              (hu₂_n.trans (mul_le_mul_of_nonneg_right hfac (norm_nonneg _))) hD_loc
        _ ≤ K_drift * ‖ψ₂‖ := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by dsimp only [K_drift]; linarith)
              (norm_nonneg _)
    · rw [ite_eq_right hsR]; push Not at hsR
      have hint := abs_integral_sub_le_envelope hz₁ hz₂ hEnv hs
      have hfac : Real.exp (2 * C * (1 + |s| ^ ((3 : ℝ) / 4))) *
          Real.exp ((β₁ - β₂) * s + ∫ r in s..(0 : ℝ), (z₁ r - z₂ r)) ≤
          envExpConst γ C * Real.exp (-(γ / 2) * R) := by
        rw [← Real.exp_add]
        calc Real.exp (2 * C * (1 + |s| ^ ((3 : ℝ) / 4)) +
              ((β₁ - β₂) * s + ∫ r in s..(0 : ℝ), (z₁ r - z₂ r)))
            ≤ Real.exp (γ * s + 4 * C * (1 + |s| ^ ((3 : ℝ) / 4))) :=
              Real.exp_le_exp.mpr (by nlinarith [le_abs_self (∫ r in s..(0 : ℝ), (z₁ r - z₂ r))])
          _ ≤ envExpConst γ C * Real.exp ((γ / 2) * s) :=
              exp_add_four_mul_envelope_le hγ_pos hC hs
          _ ≤ envExpConst γ C * Real.exp (-(γ / 2) * R) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
                (envExpConst_pos γ C).le
      have hloc_nn : 0 ≤ D_loc * Real.exp (R * ρ) := mul_nonneg hD_loc (Real.exp_nonneg _)
      calc (D_tail * Real.exp (2 * C * (1 + |s| ^ ((3 : ℝ) / 4)))) * (lpWeight β₁ z₁ s * ‖u₂ s‖)
          ≤ (D_tail * Real.exp (2 * C * (1 + |s| ^ ((3 : ℝ) / 4)))) *
              (Real.exp ((β₁ - β₂) * s + ∫ r in s..(0 : ℝ), (z₁ r - z₂ r)) * ‖ψ₂‖) :=
            mul_le_mul_of_nonneg_left hu₂_n (by positivity)
        _ = D_tail * (Real.exp (2 * C * (1 + |s| ^ ((3 : ℝ) / 4))) *
              Real.exp ((β₁ - β₂) * s + ∫ r in s..(0 : ℝ), (z₁ r - z₂ r))) * ‖ψ₂‖ := by ring
        _ ≤ D_tail * (envExpConst γ C * Real.exp (-(γ / 2) * R)) * ‖ψ₂‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac hD_tail) (norm_nonneg _)
        _ ≤ K_drift * ‖ψ₂‖ :=
            mul_le_mul_of_nonneg_right (by dsimp only [K_drift]; linarith) (norm_nonneg _)
  -- Scalar-factor identity for the mismatch term.
  have hmismatch_id : ∀ {s t : ℝ} (hs : s ≤ 0),
      lpWeight β₁ z₁ s * |1 - Real.exp (∫ r in s..t, (z₂ r - z₁ r))| * ‖u₂ s‖ ≤
        Real.exp ((β₁ - β₂) * s) *
          |Real.exp (∫ r in s..(0 : ℝ), (z₁ r - z₂ r)) -
            Real.exp (∫ r in t..(0 : ℝ), (z₁ r - z₂ r))| * ‖ψ₂‖ := by
    intro s t hs
    have hsplit : (∫ r in s..(0 : ℝ), (z₁ r - z₂ r)) + ∫ r in s..t, (z₂ r - z₁ r) =
        ∫ r in t..(0 : ℝ), (z₁ r - z₂ r) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_of_locallyIntegrable hz₁ s t).sub
          (intervalIntegrable_of_locallyIntegrable hz₂ s t))
        ((intervalIntegrable_of_locallyIntegrable hz₁ t 0).sub
          (intervalIntegrable_of_locallyIntegrable hz₂ t 0))
      have h2 : (∫ r in s..t, (z₂ r - z₁ r)) = -(∫ r in s..t, (z₁ r - z₂ r)) := by
        rw [← intervalIntegral.integral_neg]; congr 1; ext r; ring
      linarith
    have hu₂_n : lpWeight β₁ z₁ s * ‖u₂ s‖ ≤
        Real.exp ((β₁ - β₂) * s) * Real.exp (∫ r in s..(0 : ℝ), (z₁ r - z₂ r)) * ‖ψ₂‖ := by
      rw [show u₂ s = (lpWeight β₂ z₂ s)⁻¹ • ψ₂ ⟨s, hs⟩ from fromWeightedBack_of_nonpos β₂ z₂ ψ₂ hs,
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (lpWeight_nonneg _ _ _)), ← mul_assoc,
        hw_ratio s, Real.exp_add]
      exact mul_le_mul_of_nonneg_left (ψ₂.norm_coe_le_norm _) (by positivity)
    calc lpWeight β₁ z₁ s * |1 - Real.exp (∫ r in s..t, (z₂ r - z₁ r))| * ‖u₂ s‖
        = |1 - Real.exp (∫ r in s..t, (z₂ r - z₁ r))| * (lpWeight β₁ z₁ s * ‖u₂ s‖) := by ring
      _ ≤ |1 - Real.exp (∫ r in s..t, (z₂ r - z₁ r))| *
            (Real.exp ((β₁ - β₂) * s) * Real.exp (∫ r in s..(0 : ℝ), (z₁ r - z₂ r)) * ‖ψ₂‖) :=
          mul_le_mul_of_nonneg_left hu₂_n (abs_nonneg _)
      _ = Real.exp ((β₁ - β₂) * s) *
            (Real.exp (∫ r in s..(0 : ℝ), (z₁ r - z₂ r)) *
              |1 - Real.exp (∫ r in s..t, (z₂ r - z₁ r))|) * ‖ψ₂‖ := by ring
      _ = Real.exp ((β₁ - β₂) * s) *
            |Real.exp (∫ r in s..(0 : ℝ), (z₁ r - z₂ r)) -
              Real.exp (∫ r in t..(0 : ℝ), (z₁ r - z₂ r))| * ‖ψ₂‖ := by
          congr 2
          conv_lhs => rw [← abs_of_pos (Real.exp_pos (∫ r in s..(0 : ℝ), (z₁ r - z₂ r)))]
          rw [← abs_mul, mul_sub, mul_one, ← Real.exp_add, hsplit]
  -- Contraction inequality for `‖w‖`.
  set Rhs : ℝ := ‖η₁ - η₂‖ + E * ‖η₂‖ +
    (K_ker * K_drift + (2 * L * (A.eig (N - 1)) ^ σ / (β₁ - A.eig (N - 1)) +
      lpHighConst A σ L N β₁) * E) * ‖ψ₂‖
  have hE_nn : 0 ≤ E := pathPerturbErr_nonneg hR hρ
  have hKdrift_nn : 0 ≤ K_drift := add_nonneg (mul_nonneg hD_loc (Real.exp_nonneg _))
    (mul_nonneg (mul_nonneg hD_tail (envExpConst_pos γ C).le) (Real.exp_nonneg _))
  have hKker_nn : 0 ≤ K_ker := by
    have h1 := Real.rpow_pos_of_pos (A.eig_pos (N - 1)) σ
    have h2 := Real.rpow_pos_of_pos (A.eig_pos N) σ
    have h3 := Real.Gamma_pos_of_pos (sub_pos.mpr hσ1)
    have h4 := Real.rpow_pos_of_pos (sub_pos.mpr hβ₁.2) (1 - σ)
    have h5 : 0 ≤ σ ^ σ := Real.rpow_nonneg hσ0 σ
    have h6 := sub_pos.mpr hβ₁.2
    positivity
  have hRhs_nn : 0 ≤ Rhs := by
    have h1 : 0 ≤ (A.eig (N - 1)) ^ σ := Real.rpow_nonneg (A.eig_nonneg (N - 1)) σ
    have h2 : 0 ≤ 2 * L * (A.eig (N - 1)) ^ σ / (β₁ - A.eig (N - 1)) := by positivity
    have h3 : 0 ≤ lpHighConst A σ L N β₁ := lpHighConst_nonneg A hσ0 hσ1 hL N hβ₁.2
    exact add_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg hE_nn (norm_nonneg _)))
      (mul_nonneg (add_nonneg (mul_nonneg hKker_nn hKdrift_nn)
        (mul_nonneg (add_nonneg h2 h3) hE_nn)) (norm_nonneg _))
  have hw_le : ‖w‖ ≤ lpContractionConst A σ L N β₁ * ‖w‖ + Rhs := by
    rw [BoundedContinuousFunction.norm_le
      (add_nonneg (mul_nonneg (lpContractionConst_nonneg A hσ0 hσ1 hL N hβ₁) (norm_nonneg _))
        hRhs_nn)]
    intro ⟨t, ht⟩
    have ht0 : t ≤ 0 := ht
    -- Rewrite `w ⟨t, ht⟩` as linear diff + low-mode integral diff + high-mode integral diff.
    have hlow1_int : IntervalIntegrable (fun s ↦ Real.exp (∫ r in s..t, z₁ r) •
        expNegALowFromH A σ N (t - s) (G₁ s)) volume 0 t := by
      refine ((intervalIntegrable_lowIntegrand A hN hσ0 β₁ t hg₁_m hM₁ 0 t).smul
        (lpWeight β₁ z₁ t)⁻¹).congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with s _
      dsimp only [Pi.smul_apply]
      rw [map_smul, smul_smul, smul_smul, inv_lpWeight_mul_exp_mul β₁ hz₁ s t]
    have hlow2_int : IntervalIntegrable (fun s ↦ Real.exp (∫ r in s..t, z₂ r) •
        expNegALowFromH A σ N (t - s) (G₂ s)) volume 0 t := by
      refine ((intervalIntegrable_lowIntegrand A hN hσ0 β₂ t hg₂_m hM₂ 0 t).smul
        (lpWeight β₂ z₂ t)⁻¹).congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with s _
      dsimp only [Pi.smul_apply]
      rw [map_smul, smul_smul, smul_smul, inv_lpWeight_mul_exp_mul β₂ hz₂ s t]
    have hhigh1_int : IntegrableOn (fun s ↦ Real.exp (∫ r in s..t, z₁ r) •
        expNegAHighFromH A σ N (t - s) (G₁ s)) (Set.Iic t) volume :=
      IntegrableOn.congr_fun
        ((integrableOn_highIntegrand_Iic A N hσ0 hσ1 hβ₁.2 t hg₁_m hM₁).smul (lpWeight β₁ z₁ t)⁻¹)
        (fun s _ ↦ by
          dsimp only [Pi.smul_apply]
          rw [map_smul, smul_smul, smul_smul, inv_lpWeight_mul_exp_mul β₁ hz₁ s t])
        measurableSet_Iic
    have hhigh2_int : IntegrableOn (fun s ↦ Real.exp (∫ r in s..t, z₂ r) •
        expNegAHighFromH A σ N (t - s) (G₂ s)) (Set.Iic t) volume :=
      IntegrableOn.congr_fun
        ((integrableOn_highIntegrand_Iic A N hσ0 hσ1 hβ₂.2 t hg₂_m hM₂).smul (lpWeight β₂ z₂ t)⁻¹)
        (fun s _ ↦ by
          dsimp only [Pi.smul_apply]
          rw [map_smul, smul_smul, smul_smul, inv_lpWeight_mul_exp_mul β₂ hz₂ s t])
        measurableSet_Iic
    let Δ : ℝ → H := fun s ↦ lpWeight β₁ z₁ s •
      (G₁ s - Real.exp (∫ r in s..t, (z₂ r - z₁ r)) • G₂ s)
    have hΔ_eq : ∀ s : ℝ, lpWeight β₁ z₁ t •
        (Real.exp (∫ r in s..t, z₁ r) • expNegALowFromH A σ N (t - s) (G₁ s) -
          Real.exp (∫ r in s..t, z₂ r) • expNegALowFromH A σ N (t - s) (G₂ s)) =
        Real.exp (β₁ * (t - s)) • expNegALowFromH A σ N (t - s) (Δ s) := fun s ↦ by
      have hz_sum : (∫ r in s..t, z₂ r) = (∫ r in s..t, z₁ r) + ∫ r in s..t, (z₂ r - z₁ r) := by
        rw [intervalIntegral.integral_sub (intervalIntegrable_of_locallyIntegrable hz₂ s t)
          (intervalIntegrable_of_locallyIntegrable hz₁ s t)]; ring
      have hw := lpWeight_mul_exp β₁ hz₁ s t
      have hw2 : lpWeight β₁ z₁ t * (Real.exp (∫ r in s..t, z₁ r) *
          Real.exp (∫ r in s..t, (z₂ r - z₁ r))) =
          Real.exp (β₁ * (t - s)) * (lpWeight β₁ z₁ s *
            Real.exp (∫ r in s..t, (z₂ r - z₁ r))) := by
        rw [← mul_assoc, hw, mul_assoc]
      simp only [Δ, map_smul, map_sub, smul_sub, smul_smul, hz_sum, Real.exp_add, hw, hw2]
    have hΔ_high_eq : ∀ s : ℝ, lpWeight β₁ z₁ t •
        (Real.exp (∫ r in s..t, z₁ r) • expNegAHighFromH A σ N (t - s) (G₁ s) -
          Real.exp (∫ r in s..t, z₂ r) • expNegAHighFromH A σ N (t - s) (G₂ s)) =
        Real.exp (β₁ * (t - s)) • expNegAHighFromH A σ N (t - s) (Δ s) := fun s ↦ by
      have hz_sum : (∫ r in s..t, z₂ r) = (∫ r in s..t, z₁ r) + ∫ r in s..t, (z₂ r - z₁ r) := by
        rw [intervalIntegral.integral_sub (intervalIntegrable_of_locallyIntegrable hz₂ s t)
          (intervalIntegrable_of_locallyIntegrable hz₁ s t)]; ring
      have hw := lpWeight_mul_exp β₁ hz₁ s t
      have hw2 : lpWeight β₁ z₁ t * (Real.exp (∫ r in s..t, z₁ r) *
          Real.exp (∫ r in s..t, (z₂ r - z₁ r))) =
          Real.exp (β₁ * (t - s)) * (lpWeight β₁ z₁ s *
            Real.exp (∫ r in s..t, (z₂ r - z₁ r))) := by
        rw [← mul_assoc, hw, mul_assoc]
      simp only [Δ, map_smul, map_sub, smul_sub, smul_smul, hz_sum, Real.exp_add, hw, hw2]
    -- Pointwise norm bound on `Δ s`.
    have hΔ_norm : ∀ {s : ℝ} (hs : s ≤ 0), ‖Δ s‖ ≤ L * ‖w‖ + K_drift * ‖ψ₂‖ +
        L * Real.exp ((β₁ - β₂) * s) *
          |Real.exp (∫ r in s..(0 : ℝ), (z₁ r - z₂ r)) -
            Real.exp (∫ r in t..(0 : ℝ), (z₁ r - z₂ r))| * ‖ψ₂‖ := by
      intro s hs
      have hre : Δ s = lpWeight β₁ z₁ s • (G₁ s - G₂ s) +
          (lpWeight β₁ z₁ s * (1 - Real.exp (∫ r in s..t, (z₂ r - z₁ r)))) • G₂ s := by
        dsimp only [Δ]
        rw [mul_sub, mul_one, sub_smul, smul_sub, smul_sub, smul_smul]
        abel
      rw [hre]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_of_nonneg (lpWeight_nonneg _ _ _)]
        calc lpWeight β₁ z₁ s * ‖G₁ s - G₂ s‖
            ≤ lpWeight β₁ z₁ s * (L * ‖u₁ s - u₂ s‖ +
                (if -R ≤ s then D_loc else D_tail * Real.exp (2 * C * (1 + |s| ^ ((3 : ℝ) / 4)))) *
                  ‖u₂ s‖) := mul_le_mul_of_nonneg_left (hG_diff s hs) (lpWeight_nonneg _ _ _)
          _ = L * (lpWeight β₁ z₁ s * ‖u₁ s - u₂ s‖) +
                (if -R ≤ s then D_loc else D_tail * Real.exp (2 * C * (1 + |s| ^ ((3 : ℝ) / 4)))) *
                  (lpWeight β₁ z₁ s * ‖u₂ s‖) := by ring
          _ ≤ L * ‖w‖ + K_drift * ‖ψ₂‖ := add_le_add
                (mul_le_mul_of_nonneg_left (by rw [hw_norm hs]; exact w.norm_coe_le_norm _) hL.le)
                (hdrift_pt hs)
      · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (lpWeight_nonneg _ _ _)]
        calc lpWeight β₁ z₁ s * |1 - Real.exp (∫ r in s..t, (z₂ r - z₁ r))| * ‖G₂ s‖
            ≤ lpWeight β₁ z₁ s * |1 - Real.exp (∫ r in s..t, (z₂ r - z₁ r))| * (L * ‖u₂ s‖) :=
              mul_le_mul_of_nonneg_left (hG₂_bound s hs)
                (mul_nonneg (lpWeight_nonneg _ _ _) (abs_nonneg _))
          _ = L * (lpWeight β₁ z₁ s * |1 - Real.exp (∫ r in s..t, (z₂ r - z₁ r))| * ‖u₂ s‖) := by
              ring
          _ ≤ L * (Real.exp ((β₁ - β₂) * s) *
                |Real.exp (∫ r in s..(0 : ℝ), (z₁ r - z₂ r)) -
                  Real.exp (∫ r in t..(0 : ℝ), (z₁ r - z₂ r))| * ‖ψ₂‖) :=
              mul_le_mul_of_nonneg_left (hmismatch_id hs) hL.le
          _ = _ := by ring
    -- Bound each of the three pieces: linear, low-mode, high-mode.
    have hlin : ‖lpWeight β₁ z₁ t • (Real.exp (∫ r in (0 : ℝ)..t, z₁ r) • expNegALow A σ N t η₁ -
        Real.exp (∫ r in (0 : ℝ)..t, z₂ r) • expNegALow A σ N t η₂)‖ ≤ ‖η₁ - η₂‖ + E * ‖η₂‖ := by
      have h1 : lpWeight β₁ z₁ t * Real.exp (∫ r in (0 : ℝ)..t, z₁ r) = Real.exp (β₁ * t) := by
        rw [lpWeight_def, ← Real.exp_add]; congr 1; ring
      have h2 : lpWeight β₁ z₁ t * Real.exp (∫ r in (0 : ℝ)..t, z₂ r) =
          Real.exp (β₁ * t) * Real.exp (∫ r in t..(0 : ℝ), (z₁ r - z₂ r)) := by
        rw [lpWeight_def, ← Real.exp_add, ← Real.exp_add,
          intervalIntegral.integral_sub (intervalIntegrable_of_locallyIntegrable hz₁ t 0)
            (intervalIntegrable_of_locallyIntegrable hz₂ t 0),
          intervalIntegral.integral_symm 0 t, intervalIntegral.integral_symm 0 t]
        congr 1; ring
      have hre : lpWeight β₁ z₁ t • (Real.exp (∫ r in (0 : ℝ)..t, z₁ r) • expNegALow A σ N t η₁ -
          Real.exp (∫ r in (0 : ℝ)..t, z₂ r) • expNegALow A σ N t η₂) =
          Real.exp (β₁ * t) • expNegALow A σ N t (η₁ - η₂) +
          (1 - Real.exp (∫ r in t..(0 : ℝ), (z₁ r - z₂ r))) •
            (Real.exp (β₁ * t) • expNegALow A σ N t η₂) := by
        rw [smul_sub, smul_smul, smul_smul, h1, h2, map_sub, smul_sub, sub_smul, one_smul,
          smul_smul, mul_comm (Real.exp (∫ r in t..(0 : ℝ), (z₁ r - z₂ r)))]
        abel
      rw [hre]
      refine (norm_add_le _ _).trans (add_le_add (norm_exp_mul_expNegALow_le A hN hβ₁.1 ht0 _) ?_)
      rw [norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      have hη₂ : Real.exp (β₁ * t) * ‖expNegALow A σ N t η₂‖ ≤
          Real.exp (γ * t) * ‖η₂‖ := by
        calc Real.exp (β₁ * t) * ‖expNegALow A σ N t η₂‖
            ≤ Real.exp (β₁ * t) * (Real.exp (-A.eig (N - 1) * t) * ‖η₂‖) :=
              mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (norm_expNegALow_le_of_nonpos A σ hN ht0)
                  (norm_nonneg _))) (Real.exp_nonneg _)
          _ = Real.exp ((β₁ - A.eig (N - 1)) * t) * ‖η₂‖ := by
              rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
          _ ≤ Real.exp (γ * t) * ‖η₂‖ := mul_le_mul_of_nonneg_right
              (Real.exp_le_exp.mpr (by nlinarith)) (norm_nonneg _)
      calc |1 - Real.exp (∫ r in t..(0 : ℝ), (z₁ r - z₂ r))| *
            (Real.exp (β₁ * t) * ‖expNegALow A σ N t η₂‖)
          ≤ |1 - Real.exp (∫ r in t..(0 : ℝ), (z₁ r - z₂ r))| * (Real.exp (γ * t) * ‖η₂‖) :=
            mul_le_mul_of_nonneg_left hη₂ (abs_nonneg _)
        _ = (Real.exp (γ * t) * |1 - Real.exp (∫ r in t..(0 : ℝ), (z₁ r - z₂ r))|) * ‖η₂‖ := by
            ring
        _ ≤ E * ‖η₂‖ := mul_le_mul_of_nonneg_right
            (tail_err_linear_le hγ_pos hC hR hρ hz₁ hz₂ hEnv hClose ht0) (norm_nonneg _)
    have hlow : ‖lpWeight β₁ z₁ t • ((∫ s in (0 : ℝ)..t, Real.exp (∫ r in s..t, z₁ r) •
          expNegALowFromH A σ N (t - s) (G₁ s)) -
        (∫ s in (0 : ℝ)..t, Real.exp (∫ r in s..t, z₂ r) •
          expNegALowFromH A σ N (t - s) (G₂ s)))‖ ≤
        ((L * ‖w‖ + K_drift * ‖ψ₂‖) * (A.eig (N - 1)) ^ σ / (β₁ - A.eig (N - 1))) +
        (2 * L * (A.eig (N - 1)) ^ σ / (β₁ - A.eig (N - 1))) * E * ‖ψ₂‖ := by
      rw [← intervalIntegral.integral_sub hlow1_int hlow2_int, ← intervalIntegral.integral_smul,
        intervalIntegral.integral_symm t 0, norm_neg]
      have hcongr : (∫ s in t..(0 : ℝ), lpWeight β₁ z₁ t •
          (Real.exp (∫ r in s..t, z₁ r) • expNegALowFromH A σ N (t - s) (G₁ s) -
            Real.exp (∫ r in s..t, z₂ r) • expNegALowFromH A σ N (t - s) (G₂ s))) =
          ∫ s in t..(0 : ℝ), Real.exp (β₁ * (t - s)) • expNegALowFromH A σ N (t - s) (Δ s) :=
        intervalIntegral.integral_congr fun s _ ↦ hΔ_eq s
      rw [hcongr]
      have hdom_int : IntervalIntegrable (fun s ↦
          ((L * ‖w‖ + K_drift * ‖ψ₂‖) * (A.eig (N - 1)) ^ σ) *
            Real.exp ((β₁ - A.eig (N - 1)) * (t - s)) +
          (L * E * ‖ψ₂‖ * (A.eig (N - 1)) ^ σ) *
            Real.exp (((β₁ - A.eig (N - 1)) / 2) * (t - s))) volume t 0 :=
        (((continuous_const.mul ((continuous_const.mul (continuous_const.sub
          continuous_id)).rexp)).add (continuous_const.mul ((continuous_const.mul
          (continuous_const.sub continuous_id)).rexp)))).intervalIntegrable t 0
      have hint_lhs : IntervalIntegrable (fun s ↦ Real.exp (β₁ * (t - s)) •
          expNegALowFromH A σ N (t - s) (Δ s)) volume t 0 :=
        ((hlow1_int.sub hlow2_int).symm.smul (lpWeight β₁ z₁ t)).congr_ae
          (Eventually.of_forall fun s ↦ hΔ_eq s)
      calc ‖∫ s in t..(0 : ℝ), Real.exp (β₁ * (t - s)) • expNegALowFromH A σ N (t - s) (Δ s)‖
          ≤ ∫ s in t..(0 : ℝ), ‖Real.exp (β₁ * (t - s)) • expNegALowFromH A σ N (t - s) (Δ s)‖ :=
            intervalIntegral.norm_integral_le_integral_norm ht0
        _ ≤ ∫ s in t..(0 : ℝ), (((L * ‖w‖ + K_drift * ‖ψ₂‖) * (A.eig (N - 1)) ^ σ) *
              Real.exp ((β₁ - A.eig (N - 1)) * (t - s)) +
            (L * E * ‖ψ₂‖ * (A.eig (N - 1)) ^ σ) *
              Real.exp (((β₁ - A.eig (N - 1)) / 2) * (t - s))) := by
            refine intervalIntegral.integral_mono_on ht0 hint_lhs.norm hdom_int fun s hs ↦ ?_
            have h1 := norm_lowIntegrand_le A hN hσ0 β₁ (hΔ_norm hs.2) (sub_nonpos.mpr hs.1)
            have hmin : min s t = t := min_eq_right hs.1
            have hexp_split : Real.exp ((β₁ - A.eig (N - 1)) * (t - s)) *
                Real.exp ((β₁ - β₂) * s) ≤
                Real.exp (((β₁ - A.eig (N - 1)) / 2) * (t - s)) * Real.exp (γ * min s t) := by
              rw [hmin, ← Real.exp_add, ← Real.exp_add]
              refine Real.exp_le_exp.mpr ?_
              have hts : t - s ≤ 0 := sub_nonpos.mpr hs.1
              have hA : ((β₁ - A.eig (N - 1)) / 2) * (t - s) ≤ γ * (t - s) :=
                mul_le_mul_of_nonpos_right hγ_le_half hts
              have hB : (β₁ - β₂) * s ≤ γ * s := mul_le_mul_of_nonpos_right hγ_le_δ hs.2
              linarith
            have hmis := tail_err_mismatch_le hγ_pos hC hρ hR hz₁ hz₂ hEnv hClose hs.2 ht0
              (by rw [hmin]; exact ht0)
            have h2 : L * Real.exp ((β₁ - β₂) * s) *
                |Real.exp (∫ r in s..(0 : ℝ), (z₁ r - z₂ r)) -
                  Real.exp (∫ r in t..(0 : ℝ), (z₁ r - z₂ r))| * ‖ψ₂‖ * (A.eig (N - 1)) ^ σ *
                Real.exp ((β₁ - A.eig (N - 1)) * (t - s)) ≤
                (L * E * ‖ψ₂‖ * (A.eig (N - 1)) ^ σ) *
                  Real.exp (((β₁ - A.eig (N - 1)) / 2) * (t - s)) := by
              have hlam_nn : 0 ≤ (A.eig (N - 1)) ^ σ := Real.rpow_nonneg (A.eig_nonneg _) σ
              calc L * Real.exp ((β₁ - β₂) * s) *
                    |Real.exp (∫ r in s..(0 : ℝ), (z₁ r - z₂ r)) -
                      Real.exp (∫ r in t..(0 : ℝ), (z₁ r - z₂ r))| * ‖ψ₂‖ * (A.eig (N - 1)) ^ σ *
                    Real.exp ((β₁ - A.eig (N - 1)) * (t - s))
                  = (L * ‖ψ₂‖ * (A.eig (N - 1)) ^ σ) *
                      ((Real.exp ((β₁ - A.eig (N - 1)) * (t - s)) * Real.exp ((β₁ - β₂) * s)) *
                        |Real.exp (∫ r in s..(0 : ℝ), (z₁ r - z₂ r)) -
                          Real.exp (∫ r in t..(0 : ℝ), (z₁ r - z₂ r))|) := by ring
                _ ≤ (L * ‖ψ₂‖ * (A.eig (N - 1)) ^ σ) *
                      ((Real.exp (((β₁ - A.eig (N - 1)) / 2) * (t - s)) * Real.exp (γ * min s t)) *
                        |Real.exp (∫ r in s..(0 : ℝ), (z₁ r - z₂ r)) -
                          Real.exp (∫ r in t..(0 : ℝ), (z₁ r - z₂ r))|) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp_split (abs_nonneg _))
                      (by positivity)
                _ = (L * ‖ψ₂‖ * (A.eig (N - 1)) ^ σ *
                      Real.exp (((β₁ - A.eig (N - 1)) / 2) * (t - s))) *
                      (Real.exp (γ * min s t) *
                        |Real.exp (∫ r in s..(0 : ℝ), (z₁ r - z₂ r)) -
                          Real.exp (∫ r in t..(0 : ℝ), (z₁ r - z₂ r))|) := by ring
                _ ≤ (L * ‖ψ₂‖ * (A.eig (N - 1)) ^ σ *
                      Real.exp (((β₁ - A.eig (N - 1)) / 2) * (t - s))) * E :=
                    mul_le_mul_of_nonneg_left hmis (by positivity)
                _ = _ := by ring
            exact h1.trans (by
              have hexp : ((L * ‖w‖ + K_drift * ‖ψ₂‖ + L * Real.exp ((β₁ - β₂) * s) *
                  |Real.exp (∫ r in s..(0 : ℝ), (z₁ r - z₂ r)) -
                    Real.exp (∫ r in t..(0 : ℝ), (z₁ r - z₂ r))| * ‖ψ₂‖) * (A.eig (N - 1)) ^ σ) *
                  Real.exp ((β₁ - A.eig (N - 1)) * (t - s)) =
                  ((L * ‖w‖ + K_drift * ‖ψ₂‖) * (A.eig (N - 1)) ^ σ) *
                    Real.exp ((β₁ - A.eig (N - 1)) * (t - s)) +
                  L * Real.exp ((β₁ - β₂) * s) *
                    |Real.exp (∫ r in s..(0 : ℝ), (z₁ r - z₂ r)) -
                      Real.exp (∫ r in t..(0 : ℝ), (z₁ r - z₂ r))| * ‖ψ₂‖ * (A.eig (N - 1)) ^ σ *
                    Real.exp ((β₁ - A.eig (N - 1)) * (t - s)) := by ring
              linarith)
        _ = ((L * ‖w‖ + K_drift * ‖ψ₂‖) * (A.eig (N - 1)) ^ σ) *
              (∫ s in t..(0 : ℝ), Real.exp ((β₁ - A.eig (N - 1)) * (t - s))) +
            (L * E * ‖ψ₂‖ * (A.eig (N - 1)) ^ σ) *
              (∫ s in t..(0 : ℝ), Real.exp (((β₁ - A.eig (N - 1)) / 2) * (t - s))) := by
            have hi1 : IntervalIntegrable (fun s ↦
                ((L * ‖w‖ + K_drift * ‖ψ₂‖) * (A.eig (N - 1)) ^ σ) *
                  Real.exp ((β₁ - A.eig (N - 1)) * (t - s))) volume t 0 :=
              (continuous_const.mul ((continuous_const.mul (continuous_const.sub
                continuous_id)).rexp)).intervalIntegrable t 0
            have hi2 : IntervalIntegrable (fun s ↦
                (L * E * ‖ψ₂‖ * (A.eig (N - 1)) ^ σ) *
                  Real.exp (((β₁ - A.eig (N - 1)) / 2) * (t - s))) volume t 0 :=
              (continuous_const.mul ((continuous_const.mul (continuous_const.sub
                continuous_id)).rexp)).intervalIntegrable t 0
            rw [intervalIntegral.integral_add hi1 hi2,
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        _ ≤ ((L * ‖w‖ + K_drift * ‖ψ₂‖) * (A.eig (N - 1)) ^ σ) * (1 / (β₁ - A.eig (N - 1))) +
            (L * E * ‖ψ₂‖ * (A.eig (N - 1)) ^ σ) * (2 / (β₁ - A.eig (N - 1))) := by
            have h1 : ∫ s in t..(0 : ℝ), Real.exp ((β₁ - A.eig (N - 1)) * (t - s)) ≤
                1 / (β₁ - A.eig (N - 1)) := by
              have h2 := intervalIntegral_exp_half_le (a := 2 * (β₁ - A.eig (N - 1)))
                (by positivity) (t := t)
              have heq1 : (2 * (β₁ - A.eig (N - 1))) / 2 = β₁ - A.eig (N - 1) := by ring
              have heq2 : 2 / (2 * (β₁ - A.eig (N - 1))) = 1 / (β₁ - A.eig (N - 1)) := by
                field_simp [hlam_pos.ne']
              rwa [heq1, heq2] at h2
            have h2 := intervalIntegral_exp_half_le hlam_pos (t := t)
            have hlam_nn : 0 ≤ (A.eig (N - 1)) ^ σ := Real.rpow_nonneg (A.eig_nonneg _) σ
            exact add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
              (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ = _ := by ring
    have hhigh : ‖lpWeight β₁ z₁ t • ((∫ s in Set.Iic t, Real.exp (∫ r in s..t, z₁ r) •
          expNegAHighFromH A σ N (t - s) (G₁ s)) -
        (∫ s in Set.Iic t, Real.exp (∫ r in s..t, z₂ r) •
          expNegAHighFromH A σ N (t - s) (G₂ s)))‖ ≤
        (L * ‖w‖ + K_drift * ‖ψ₂‖ + L * E * ‖ψ₂‖) *
          (σ ^ σ * Real.Gamma (1 - σ) / (A.eig N - β₁) ^ (1 - σ) +
            (A.eig N) ^ σ / (A.eig N - β₁)) := by
      rw [← integral_sub hhigh1_int hhigh2_int, ← integral_smul]
      have hcongr : (∫ s in Set.Iic t, lpWeight β₁ z₁ t •
          (Real.exp (∫ r in s..t, z₁ r) • expNegAHighFromH A σ N (t - s) (G₁ s) -
            Real.exp (∫ r in s..t, z₂ r) • expNegAHighFromH A σ N (t - s) (G₂ s))) =
          ∫ s in Set.Iic t, Real.exp (β₁ * (t - s)) • expNegAHighFromH A σ N (t - s) (Δ s) :=
        setIntegral_congr_fun measurableSet_Iic fun s _ ↦ hΔ_high_eq s
      rw [hcongr]
      have hint_lhs : IntegrableOn (fun s ↦ Real.exp (β₁ * (t - s)) •
          expNegAHighFromH A σ N (t - s) (Δ s)) (Set.Iic t) volume :=
        IntegrableOn.congr_fun ((hhigh1_int.sub hhigh2_int).smul (lpWeight β₁ z₁ t))
          (fun s _ ↦ hΔ_high_eq s) measurableSet_Iic
      have hint_ker := integrableOn_highKernel_Iic (lam := A.eig N) hσ0 hσ1 (sub_pos.mpr hβ₁.2) t
      calc ‖∫ s in Set.Iic t, Real.exp (β₁ * (t - s)) • expNegAHighFromH A σ N (t - s) (Δ s)‖
          ≤ ∫ s in Set.Iic t, ‖Real.exp (β₁ * (t - s)) • expNegAHighFromH A σ N (t - s) (Δ s)‖ :=
            norm_integral_le_integral_norm _
        _ = ∫ s in Set.Iio t, ‖Real.exp (β₁ * (t - s)) • expNegAHighFromH A σ N (t - s) (Δ s)‖ :=
            MeasureTheory.integral_Iic_eq_integral_Iio
        _ ≤ ∫ s in Set.Iio t, (L * ‖w‖ + K_drift * ‖ψ₂‖ + L * E * ‖ψ₂‖) *
              highKernel σ (A.eig N) (A.eig N - β₁) (t - s) := by
            refine setIntegral_mono_on (hint_lhs.mono_set Set.Iio_subset_Iic_self).norm
              ((hint_ker.mono_set Set.Iio_subset_Iic_self).const_mul _)
              measurableSet_Iio fun s hs ↦ ?_
            have hs0 : s ≤ 0 := (Set.mem_Iio.mp hs).le.trans ht0
            have hmin : min s t = s := min_eq_left (Set.mem_Iio.mp hs).le
            have hmis := tail_err_mismatch_le hγ_pos hC hρ hR hz₁ hz₂ hEnv hClose hs0 ht0
              (by rw [hmin]; exact hs0)
            have hΔ_s : ‖Δ s‖ ≤ L * ‖w‖ + K_drift * ‖ψ₂‖ + L * E * ‖ψ₂‖ := by
              refine (hΔ_norm hs0).trans (add_le_add le_rfl ?_)
              have hexp_le : Real.exp ((β₁ - β₂) * s) ≤ Real.exp (γ * min s t) := by
                rw [hmin]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hγ_le_δ hs0)
              calc L * Real.exp ((β₁ - β₂) * s) *
                    |Real.exp (∫ r in s..(0 : ℝ), (z₁ r - z₂ r)) -
                      Real.exp (∫ r in t..(0 : ℝ), (z₁ r - z₂ r))| * ‖ψ₂‖
                  = L * (Real.exp ((β₁ - β₂) * s) *
                      |Real.exp (∫ r in s..(0 : ℝ), (z₁ r - z₂ r)) -
                        Real.exp (∫ r in t..(0 : ℝ), (z₁ r - z₂ r))|) * ‖ψ₂‖ := by ring
                _ ≤ L * (Real.exp (γ * min s t) *
                      |Real.exp (∫ r in s..(0 : ℝ), (z₁ r - z₂ r)) -
                        Real.exp (∫ r in t..(0 : ℝ), (z₁ r - z₂ r))|) * ‖ψ₂‖ :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_right hexp_le (abs_nonneg _)) hL.le) (norm_nonneg _)
                _ ≤ L * E * ‖ψ₂‖ := mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hmis hL.le) (norm_nonneg _)
            exact norm_highIntegrand_le A N hσ0 β₁ hΔ_s (sub_pos.mpr (Set.mem_Iio.mp hs))
        _ = (L * ‖w‖ + K_drift * ‖ψ₂‖ + L * E * ‖ψ₂‖) *
              ∫ s in Set.Iic t, highKernel σ (A.eig N) (A.eig N - β₁) (t - s) := by
            rw [← MeasureTheory.integral_Iic_eq_integral_Iio, integral_const_mul]
        _ = _ := by rw [integral_highKernel_Iic hσ0 hσ1 (sub_pos.mpr hβ₁.2) t]
    -- Combine the three pieces for `‖w ⟨t, ht⟩‖`.
    have hw_eq : w ⟨t, ht⟩ =
        lpWeight β₁ z₁ t • (Real.exp (∫ r in (0 : ℝ)..t, z₁ r) • expNegALow A σ N t η₁ -
          Real.exp (∫ r in (0 : ℝ)..t, z₂ r) • expNegALow A σ N t η₂) +
        lpWeight β₁ z₁ t • ((∫ s in (0 : ℝ)..t, Real.exp (∫ r in s..t, z₁ r) •
            expNegALowFromH A σ N (t - s) (G₁ s)) -
          (∫ s in (0 : ℝ)..t, Real.exp (∫ r in s..t, z₂ r) •
            expNegALowFromH A σ N (t - s) (G₂ s))) +
        lpWeight β₁ z₁ t • ((∫ s in Set.Iic t, Real.exp (∫ r in s..t, z₁ r) •
            expNegAHighFromH A σ N (t - s) (G₁ s)) -
          (∫ s in Set.Iic t, Real.exp (∫ r in s..t, z₂ r) •
            expNegAHighFromH A σ N (t - s) (G₂ s))) := by
      change lpWeight β₁ z₁ t • (u₁ t - u₂ t) = _
      rw [hu₁_eq ht0, hu₂_eq ht0, ← smul_add, ← smul_add]; congr 1; abel
    rw [hw_eq]
    refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    refine (add_le_add (add_le_add hlin hlow) hhigh).trans_eq ?_
    dsimp only [Rhs, K_ker]
    rw [lpContractionConst_def, lpHighConst_def]; ring
  -- Absorb `μ' * ‖w‖` on the left.
  have h1 : (1 - μ') * ‖w‖ ≤ Rhs := by
    nlinarith [mul_le_mul_of_nonneg_right hle₁ (norm_nonneg w)]
  have hw_final : ‖w‖ ≤ (1 - μ')⁻¹ * Rhs := by
    calc ‖w‖ = (1 - μ')⁻¹ * ((1 - μ') * ‖w‖) := by field_simp [h1μ_pos.ne']
      _ ≤ (1 - μ')⁻¹ * Rhs := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr h1μ_pos.le)
  intro t ht
  rw [hw_norm ht]
  exact (w.norm_coe_le_norm ⟨t, ht⟩).trans hw_final

/-! ### 3. Step 1 and Step 2 Specializations for `lpFixedPoint` and `fderiv` -/

/-- Step 1 deterministic perturbation bound for `lpFixedPoint` under two paths `z₁, z₂` and
two inputs `ξ₁, ξ₂`. -/
theorem norm_weightedDiff_lpFixedPoint_le {A : DiscretePositiveOperator H}
    {σ L μ' β₁ β₂ C R ρ : ℝ} {N : ℕ} {F : FractionalPowerSpace A σ → H}
    (hN : 1 ≤ N) (hF : IsNonlinearDrift A σ F L)
    {z₁ z₂ : ℝ → ℝ} (hz₁ : LocallyIntegrable z₁ volume) (hz₂ : LocallyIntegrable z₂ volume)
    (hβ₁ : β₁ ∈ Set.Ioo (A.eig (N - 1)) (A.eig N))
    (hβ₂ : β₂ ∈ Set.Ioo (A.eig (N - 1)) (A.eig N))
    (hβ_lt : β₂ < β₁) (hcontr₁ : lpContractionConst A σ L N β₁ < 1)
    (hcontr₂ : lpContractionConst A σ L N β₂ < 1)
    (hle₁ : lpContractionConst A σ L N β₁ ≤ μ') (hle₂ : lpContractionConst A σ L N β₂ ≤ μ')
    (hμ'1 : μ' < 1) (hC : 0 < C) (hR : 0 ≤ R) (hρ : 0 ≤ ρ)
    (hEnv : HasBackwardEnvelope z₁ z₂ C) (hClose : ∀ s ∈ Set.Icc (-R) 0, |z₁ s - z₂ s| ≤ ρ)
    (ξ₁ ξ₂ : FractionalPowerSpace A σ) :
    let γ := min (β₁ - β₂) ((β₁ - A.eig (N - 1)) / 2)
    let E := pathPerturbErr γ C R ρ
    let K_drift := (2 * L * (ρ * Real.exp ρ)) * Real.exp (R * ρ) +
      (2 * L) * envExpConst γ C * Real.exp (-(γ / 2) * R)
    let K_ker := (A.eig (N - 1)) ^ σ / (β₁ - A.eig (N - 1)) +
      (σ ^ σ * Real.Gamma (1 - σ) / (A.eig N - β₁) ^ (1 - σ) +
        (A.eig N) ^ σ / (A.eig N - β₁))
    ∀ t ≤ 0, lpWeight β₁ z₁ t *
        ‖lpFixedPoint A hN hF hz₁ hβ₁ hcontr₁ ξ₁ t - lpFixedPoint A hN hF hz₂ hβ₂ hcontr₂ ξ₂ t‖ ≤
      (1 - μ')⁻¹ * (‖ξ₁ - ξ₂‖ + E * ‖ξ₂‖ +
        (K_ker * K_drift + (2 * L * (A.eig (N - 1)) ^ σ / (β₁ - A.eig (N - 1)) +
          lpHighConst A σ L N β₁) * E) * ((1 - μ')⁻¹ * ‖ξ₂‖)) := by
  intro γ E K_drift K_ker t ht
  set ψ₁ := lpFixedPointWeighted A hN hF hz₁ hβ₁ hcontr₁ ξ₁
  set ψ₂ := lpFixedPointWeighted A hN hF hz₂ hβ₂ hcontr₂ ξ₂
  have hψ₂_norm : ‖ψ₂‖ ≤ (1 - μ')⁻¹ * ‖ξ₂‖ := by
    have h0 : lpFixedPointWeighted A hN hF hz₂ hβ₂ hcontr₂ 0 = 0 :=
      (lpFixedPointWeighted_unique A hN hF hz₂ hβ₂ hcontr₂ 0 (by
        ext ⟨s, hs⟩ : 1
        simp only [lpOperator_apply, map_zero, smul_zero, zero_add, FunLike.coe_zero,
          Pi.zero_apply]
        have hg0 : backWeightedDrift β₂ z₂ F 0 = 0 := by
          ext r; simp [backWeightedDrift_def, weightedDrift_def, conjDrift_def, hF.map_zero]
        rw [hg0, lowModeBackIntegral_def, highModeIntegral_def]
        simp)).symm
    simpa [h0] using norm_lpFixedPointWeighted_sub_le A hN hF hz₂ hβ₂ hcontr₂ hle₂ hμ'1 ξ₂ 0
  let G₁ : ℝ → H := fun s ↦ (lpWeight β₁ z₁ s)⁻¹ • backWeightedDrift β₁ z₁ F ψ₁ s
  let G₂ : ℝ → H := fun s ↦ (lpWeight β₂ z₂ s)⁻¹ • backWeightedDrift β₂ z₂ F ψ₂ s
  have hG₁_w : (fun s ↦ lpWeight β₁ z₁ s • G₁ s) = backWeightedDrift β₁ z₁ F ψ₁ := by
    ext s; exact smul_inv_smul₀ (lpWeight_ne_zero β₁ z₁ s) _
  have hG₂_w : (fun s ↦ lpWeight β₂ z₂ s • G₂ s) = backWeightedDrift β₂ z₂ F ψ₂ := by
    ext s; exact smul_inv_smul₀ (lpWeight_ne_zero β₂ z₂ s) _
  have hG₁_eq : ∀ {s : ℝ}, s ≤ 0 →
      G₁ s = conjDrift z₁ F s (fromWeightedBack β₁ z₁ ψ₁ s) := fun {s} hs ↦ by
    dsimp only [G₁]
    rw [backWeightedDrift_of_nonpos _ _ _ _ hs, weightedDrift_def,
      fromWeightedBack_of_nonpos _ _ _ hs, inv_smul_smul₀ (lpWeight_ne_zero β₁ z₁ s)]
  have hG₂_eq : ∀ {s : ℝ}, s ≤ 0 →
      G₂ s = conjDrift z₂ F s (fromWeightedBack β₂ z₂ ψ₂ s) := fun {s} hs ↦ by
    dsimp only [G₂]
    rw [backWeightedDrift_of_nonpos _ _ _ _ hs, weightedDrift_def,
      fromWeightedBack_of_nonpos _ _ _ hs, inv_smul_smul₀ (lpWeight_ne_zero β₂ z₂ s)]
  have hL_nn : 0 ≤ L := hF.L_pos.le
  have hcore := norm_weightedDiff_le hN hF.σ_nonneg hF.σ_lt_one hF.L_pos hz₁ hz₂ hβ₁ hβ₂ hβ_lt
    hle₁ hμ'1 hC hR hρ (D_loc := 2 * L * (ρ * Real.exp ρ)) (D_tail := 2 * L)
    (by positivity) (by positivity) hEnv hClose
    (η₁ := ξ₁) (η₂ := ξ₂) (ψ₁ := ψ₁) (ψ₂ := ψ₂) (G₁ := G₁) (G₂ := G₂)
    (hG₁_w ▸ aestronglyMeasurable_backWeightedDrift hF β₁ hz₁ ψ₁)
    ⟨L * ‖ψ₁‖, fun s ↦ by rw [congrFun hG₁_w s]; exact norm_backWeightedDrift_le hF β₁ z₁ ψ₁ s⟩
    (hG₂_w ▸ aestronglyMeasurable_backWeightedDrift hF β₂ hz₂ ψ₂)
    ⟨L * ‖ψ₂‖, fun s ↦ by rw [congrFun hG₂_w s]; exact norm_backWeightedDrift_le hF β₂ z₂ ψ₂ s⟩
    (fun s hs ↦ by
      have hfp := DFunLike.congr_fun (lpFixedPointWeighted_isFixedPt A hN hF hz₁ hβ₁ hcontr₁ ξ₁)
        ⟨s, hs⟩
      rw [← hfp, lpOperator_apply, hG₁_w])
    (fun s hs ↦ by
      have hfp := DFunLike.congr_fun (lpFixedPointWeighted_isFixedPt A hN hF hz₂ hβ₂ hcontr₂ ξ₂)
        ⟨s, hs⟩
      rw [← hfp, lpOperator_apply, hG₂_w])
    (fun s hs ↦ by
      rw [hG₂_eq hs, ← conjDriftVal_eq_conjDrift]; exact norm_conjDriftVal_le hF (z₂ s) _)
    (fun s hs ↦ by
      rw [hG₁_eq hs, hG₂_eq hs, ← conjDriftVal_eq_conjDrift, ← conjDriftVal_eq_conjDrift]
      refine (norm_conjDriftVal_sub_le hF (z₁ s) (z₂ s) _ _).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))
      by_cases hsR : -R ≤ s
      · simp only [hsR, ↓reduceIte]
        have hcz := hClose s ⟨hsR, hs⟩
        have he : Real.exp |z₁ s - z₂ s| - 1 ≤ ρ * Real.exp ρ := by
          have := abs_exp_sub_one_le |z₁ s - z₂ s|
          rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp (abs_nonneg _))), abs_abs] at this
          exact this.trans (mul_le_mul hcz (Real.exp_le_exp.mpr hcz) (Real.exp_nonneg _) hρ)
        nlinarith [hF.L_pos]
      · simp only [hsR, ↓reduceIte]
        have h1 := hEnv s hs
        have hcz : |z₁ s - z₂ s| ≤ 2 * C * (1 + |s| ^ ((3 : ℝ) / 4)) :=
          (abs_sub _ _).trans (by linarith [h1.1, h1.2.1])
        have he : Real.exp |z₁ s - z₂ s| - 1 ≤ Real.exp (2 * C * (1 + |s| ^ ((3 : ℝ) / 4))) := by
          linarith [Real.exp_le_exp.mpr hcz]
        nlinarith [hF.L_pos])
    t ht
  have hcoef_nn : 0 ≤ K_ker * K_drift +
      (2 * L * (A.eig (N - 1)) ^ σ / (β₁ - A.eig (N - 1)) + lpHighConst A σ L N β₁) * E := by
    have hE_nn := pathPerturbErr_nonneg (γ := γ) (C := C) hR hρ
    have hKd_nn : 0 ≤ K_drift := add_nonneg (by positivity)
      (mul_nonneg (mul_nonneg (by positivity) (envExpConst_pos γ C).le) (Real.exp_nonneg _))
    have hKk_nn : 0 ≤ K_ker := by
      have h1 := Real.rpow_pos_of_pos (A.eig_pos (N - 1)) σ
      have h2 := Real.rpow_pos_of_pos (A.eig_pos N) σ
      have h3 := Real.Gamma_pos_of_pos (sub_pos.mpr hF.σ_lt_one)
      have h4 := Real.rpow_pos_of_pos (sub_pos.mpr hβ₁.2) (1 - σ)
      have h5 : 0 ≤ σ ^ σ := Real.rpow_nonneg hF.σ_nonneg σ
      have h6 := sub_pos.mpr hβ₁.2; have h7 := sub_pos.mpr hβ₁.1; positivity
    exact add_nonneg (mul_nonneg hKk_nn hKd_nn) (mul_nonneg
      (add_nonneg (by
          have h1 := Real.rpow_nonneg (A.eig_nonneg (N - 1)) σ
          have h2 := sub_pos.mpr hβ₁.1; positivity)
        (lpHighConst_nonneg A hF.σ_nonneg hF.σ_lt_one hF.L_pos N hβ₁.2)) hE_nn)
  simpa only [lpFixedPoint_def] using hcore.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hψ₂_norm hcoef_nn))
    (inv_nonneg.mpr (sub_pos.mpr hμ'1).le))

/-- Step 2 deterministic perturbation bound for `fderiv ℝ (lpFixedPointWeighted ...)` under two
paths `z₁, z₂`, two inputs `ξ₁, ξ₂`, and local derivative proximity `κ` on `[-R, 0]`. -/
theorem norm_weightedDiff_fderiv_lpFixedPoint_le {A : DiscretePositiveOperator H}
    {σ L μ' β₁ β₂ β₃ C R ρ κ : ℝ} {N : ℕ} {F : FractionalPowerSpace A σ → H}
    (hN : 1 ≤ N) (hF : IsNonlinearDrift A σ F L) (hFC1 : ContDiff ℝ 1 F)
    {z₁ z₂ : ℝ → ℝ} (hz₁ : LocallyIntegrable z₁ volume) (hz₂ : LocallyIntegrable z₂ volume)
    (hz₁_bdd : ∀ T ≥ 0, BddAbove ((fun t ↦ |z₁ t|) '' Set.Icc (-T) 0))
    (hz₂_bdd : ∀ T ≥ 0, BddAbove ((fun t ↦ |z₂ t|) '' Set.Icc (-T) 0))
    (hβ₁ : β₁ ∈ Set.Ioo (A.eig (N - 1)) (A.eig N))
    (hβ₂ : β₂ ∈ Set.Ioo (A.eig (N - 1)) (A.eig N))
    (hβ₃ : β₃ ∈ Set.Ioo (A.eig (N - 1)) (A.eig N))
    (hβ₂_lt : β₂ < β₁) (hβ₃_lt : β₃ < β₂)
    (hcontr₁ : lpContractionConst A σ L N β₁ < 1) (hcontr₂ : lpContractionConst A σ L N β₂ < 1)
    (hle₁ : lpContractionConst A σ L N β₁ ≤ μ') (hle₂ : lpContractionConst A σ L N β₂ ≤ μ')
    (hle₃ : lpContractionConst A σ L N β₃ ≤ μ') (hμ'1 : μ' < 1)
    (hC : 0 < C) (hR : 0 ≤ R) (hρ : 0 ≤ ρ) (hκ : 0 ≤ κ)
    (hEnv : HasBackwardEnvelope z₁ z₂ C) (hClose : ∀ s ∈ Set.Icc (-R) 0, |z₁ s - z₂ s| ≤ ρ)
    (ξ₁ ξ₂ : FractionalPowerSpace A σ)
    (hDF_close : ∀ s ∈ Set.Icc (-R) 0,
      ‖fderiv ℝ F (Real.exp (z₁ s) • lpFixedPoint A hN hF hz₁ hβ₁ hcontr₁ ξ₁ s) -
        fderiv ℝ F (Real.exp (z₂ s) • lpFixedPoint A hN hF hz₂ hβ₂ hcontr₂ ξ₂ s)‖ ≤ κ) :
    let γ := min (β₁ - β₂) ((β₁ - A.eig (N - 1)) / 2)
    let E := pathPerturbErr γ C R ρ
    let K_drift := κ * Real.exp (R * ρ) +
      (2 * L) * envExpConst γ C * Real.exp (-(γ / 2) * R)
    let K_ker := (A.eig (N - 1)) ^ σ / (β₁ - A.eig (N - 1)) +
      (σ ^ σ * Real.Gamma (1 - σ) / (A.eig N - β₁) ^ (1 - σ) +
        (A.eig N) ^ σ / (A.eig N - β₁))
    ∀ (h : FractionalPowerSpace A σ) {t : ℝ}, t ≤ 0 →
      lpWeight β₁ z₁ t *
        ‖fderiv ℝ (fun ξ' ↦ lpFixedPoint A hN hF hz₁ hβ₁ hcontr₁ ξ' t) ξ₁ h -
          fderiv ℝ (fun ξ' ↦ lpFixedPoint A hN hF hz₂ hβ₂ hcontr₂ ξ' t) ξ₂ h‖ ≤
      (1 - μ')⁻¹ * (E +
        (K_ker * K_drift + (2 * L * (A.eig (N - 1)) ^ σ / (β₁ - A.eig (N - 1)) +
          lpHighConst A σ L N β₁) * E) * (1 - μ')⁻¹) * ‖h‖ := by
  intro γ E K_drift K_ker h t ht
  set ψ₁ := fderiv ℝ (lpFixedPointWeighted A hN hF hz₁ hβ₁ hcontr₁) ξ₁ h
  set ψ₂ := fderiv ℝ (lpFixedPointWeighted A hN hF hz₂ hβ₂ hcontr₂) ξ₂ h
  have hD₁_eq : fderiv ℝ (lpFixedPointWeighted A hN hF hz₁ hβ₁ hcontr₁) ξ₁ =
      lpFixedPointFDeriv A hN hF hFC1 hz₁ hβ₁ hcontr₁ ξ₁ :=
    fderiv_lpFixedPointWeighted_eq A hN hF hFC1 hz₁ hz₁_bdd hβ₁ hβ₂ hβ₂_lt hcontr₁ hle₁ hle₂ hμ'1 ξ₁
  have hD₂_eq : fderiv ℝ (lpFixedPointWeighted A hN hF hz₂ hβ₂ hcontr₂) ξ₂ =
      lpFixedPointFDeriv A hN hF hFC1 hz₂ hβ₂ hcontr₂ ξ₂ :=
    fderiv_lpFixedPointWeighted_eq A hN hF hFC1 hz₂ hz₂_bdd hβ₂ hβ₃ hβ₃_lt hcontr₂ hle₂ hle₃ hμ'1 ξ₂
  have hψ₂_norm : ‖ψ₂‖ ≤ (1 - μ')⁻¹ * ‖h‖ := by
    dsimp only [ψ₂]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      (norm_fderiv_lpFixedPointWeighted_le A hN hF hz₂ hβ₂ hcontr₂ hle₂ hμ'1 ξ₂) (norm_nonneg _))
  let u₁_pt := lpFixedPoint A hN hF hz₁ hβ₁ hcontr₁ ξ₁
  let u₂_pt := lpFixedPoint A hN hF hz₂ hβ₂ hcontr₂ ξ₂
  let G₁ : ℝ → H := fun s ↦ (lpWeight β₁ z₁ s)⁻¹ •
    linWeightedDrift β₁ z₁ F (lpFixedPointWeighted A hN hF hz₁ hβ₁ hcontr₁ ξ₁) ψ₁ s
  let G₂ : ℝ → H := fun s ↦ (lpWeight β₂ z₂ s)⁻¹ •
    linWeightedDrift β₂ z₂ F (lpFixedPointWeighted A hN hF hz₂ hβ₂ hcontr₂ ξ₂) ψ₂ s
  have hlin1 : (fun s ↦ lpWeight β₁ z₁ s • G₁ s) =
      linWeightedDrift β₁ z₁ F (lpFixedPointWeighted A hN hF hz₁ hβ₁ hcontr₁ ξ₁) ψ₁ := by
    ext s; exact smul_inv_smul₀ (lpWeight_ne_zero β₁ z₁ s) _
  have hlin2 : (fun s ↦ lpWeight β₂ z₂ s • G₂ s) =
      linWeightedDrift β₂ z₂ F (lpFixedPointWeighted A hN hF hz₂ hβ₂ hcontr₂ ξ₂) ψ₂ := by
    ext s; exact smul_inv_smul₀ (lpWeight_ne_zero β₂ z₂ s) _
  have hG₁_eq : ∀ {s : ℝ}, s ≤ 0 →
      G₁ s = conjDriftFDeriv z₁ F s (u₁_pt s) (fromWeightedBack β₁ z₁ ψ₁ s) := fun {s} hs ↦ by
    dsimp only [G₁, u₁_pt]
    rw [linWeightedDrift_of_nonpos _ _ _ _ _ hs, ← map_smul, ← fromWeightedBack_of_nonpos _ _ _ hs,
      lpFixedPoint_def]
  have hG₂_eq : ∀ {s : ℝ}, s ≤ 0 →
      G₂ s = conjDriftFDeriv z₂ F s (u₂_pt s) (fromWeightedBack β₂ z₂ ψ₂ s) := fun {s} hs ↦ by
    dsimp only [G₂, u₂_pt]
    rw [linWeightedDrift_of_nonpos _ _ _ _ _ hs, ← map_smul, ← fromWeightedBack_of_nonpos _ _ _ hs,
      lpFixedPoint_def]
  have hL_nn : 0 ≤ L := hF.L_pos.le
  have hcore := norm_weightedDiff_le hN hF.σ_nonneg hF.σ_lt_one hF.L_pos hz₁ hz₂ hβ₁ hβ₂ hβ₂_lt
    hle₁ hμ'1 hC hR hρ (D_loc := κ) (D_tail := 2 * L) hκ (by positivity) hEnv hClose
    (η₁ := h) (η₂ := h) (ψ₁ := ψ₁) (ψ₂ := ψ₂) (G₁ := G₁) (G₂ := G₂)
    (hlin1 ▸ aestronglyMeasurable_linWeightedDrift hFC1 β₁ hz₁ _ ψ₁)
    ⟨L * ‖ψ₁‖, fun s ↦ by rw [congrFun hlin1 s]; exact norm_linWeightedDrift_le hF β₁ z₁ _ ψ₁ s⟩
    (hlin2 ▸ aestronglyMeasurable_linWeightedDrift hFC1 β₂ hz₂ _ ψ₂)
    ⟨L * ‖ψ₂‖, fun s ↦ by rw [congrFun hlin2 s]; exact norm_linWeightedDrift_le hF β₂ z₂ _ ψ₂ s⟩
    (fun s hs ↦ by
      have hfp := DFunLike.congr_fun
        (lpFixedPointFDeriv_apply_eq_add A hN hF hFC1 hz₁ hβ₁ hcontr₁ ξ₁ h) ⟨s, hs⟩
      rw [hlin1, add_assoc]
      simpa only [ψ₁, hD₁_eq, add_apply, lpInitOp_apply, lpLinearOp_apply, add_assoc] using hfp)
    (fun s hs ↦ by
      have hfp := DFunLike.congr_fun
        (lpFixedPointFDeriv_apply_eq_add A hN hF hFC1 hz₂ hβ₂ hcontr₂ ξ₂ h) ⟨s, hs⟩
      rw [hlin2, add_assoc]
      simpa only [ψ₂, hD₂_eq, add_apply, lpInitOp_apply, lpLinearOp_apply, add_assoc] using hfp)
    (fun s hs ↦ by
      rw [hG₂_eq hs]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        (norm_conjDriftFDeriv_le hF z₂ s _) (norm_nonneg _)))
    (fun s hs ↦ by
      rw [hG₁_eq hs, hG₂_eq hs]
      have hre : conjDriftFDeriv z₁ F s (u₁_pt s) (fromWeightedBack β₁ z₁ ψ₁ s) -
          conjDriftFDeriv z₂ F s (u₂_pt s) (fromWeightedBack β₂ z₂ ψ₂ s) =
          conjDriftFDeriv z₁ F s (u₁_pt s)
            (fromWeightedBack β₁ z₁ ψ₁ s - fromWeightedBack β₂ z₂ ψ₂ s) +
          (conjDriftFDeriv z₁ F s (u₁_pt s) - conjDriftFDeriv z₂ F s (u₂_pt s))
            (fromWeightedBack β₂ z₂ ψ₂ s) := by
        simp only [map_sub, sub_apply]; abel
      rw [hre]
      refine (norm_add_le _ _).trans (add_le_add
        ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
          (norm_conjDriftFDeriv_le hF z₁ s _) (norm_nonneg _)))
        ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))))
      by_cases hsR : -R ≤ s
      · simp only [hsR, ↓reduceIte, conjDriftFDeriv_def]
        exact hDF_close s ⟨hsR, hs⟩
      · simp only [hsR, ↓reduceIte]
        have h1 : ‖conjDriftFDeriv z₁ F s (u₁_pt s) - conjDriftFDeriv z₂ F s (u₂_pt s)‖ ≤ 2 * L :=
          (norm_sub_le _ _).trans ((add_le_add (norm_conjDriftFDeriv_le hF z₁ s _)
            (norm_conjDriftFDeriv_le hF z₂ s _)).trans_eq (by ring))
        have h2 : (1 : ℝ) ≤ Real.exp (2 * C * (1 + |s| ^ ((3 : ℝ) / 4))) :=
          Real.one_le_exp (by positivity)
        nlinarith [hF.L_pos])
    t ht
  have h1 : fderiv ℝ (fun ξ' ↦ lpFixedPoint A hN hF hz₁ hβ₁ hcontr₁ ξ' t) ξ₁ h =
      fromWeightedBack β₁ z₁ ψ₁ t :=
    fderiv_lpFixedPoint_eval_eq_fromWeightedBack A hN hF hFC1 hz₁ hz₁_bdd hβ₁ hβ₂ hβ₂_lt hcontr₁
      hle₁ hle₂ hμ'1 ξ₁ h ht
  have h2 : fderiv ℝ (fun ξ' ↦ lpFixedPoint A hN hF hz₂ hβ₂ hcontr₂ ξ' t) ξ₂ h =
      fromWeightedBack β₂ z₂ ψ₂ t :=
    fderiv_lpFixedPoint_eval_eq_fromWeightedBack A hN hF hFC1 hz₂ hz₂_bdd hβ₂ hβ₃ hβ₃_lt hcontr₂
      hle₂ hle₃ hμ'1 ξ₂ h ht
  rw [h1, h2]
  have hcoef_nn : 0 ≤ K_ker * K_drift +
      (2 * L * (A.eig (N - 1)) ^ σ / (β₁ - A.eig (N - 1)) + lpHighConst A σ L N β₁) * E := by
    have hE_nn := pathPerturbErr_nonneg (γ := γ) (C := C) hR hρ
    have hKd_nn : 0 ≤ K_drift := add_nonneg (mul_nonneg hκ (Real.exp_nonneg _))
      (mul_nonneg (mul_nonneg (by positivity) (envExpConst_pos γ C).le) (Real.exp_nonneg _))
    have hKk_nn : 0 ≤ K_ker := by
      have h1 := Real.rpow_pos_of_pos (A.eig_pos (N - 1)) σ
      have h2 := Real.rpow_pos_of_pos (A.eig_pos N) σ
      have h3 := Real.Gamma_pos_of_pos (sub_pos.mpr hF.σ_lt_one)
      have h4 := Real.rpow_pos_of_pos (sub_pos.mpr hβ₁.2) (1 - σ)
      have h5 : 0 ≤ σ ^ σ := Real.rpow_nonneg hF.σ_nonneg σ
      have h6 := sub_pos.mpr hβ₁.2; have h7 := sub_pos.mpr hβ₁.1; positivity
    exact add_nonneg (mul_nonneg hKk_nn hKd_nn) (mul_nonneg
      (add_nonneg (by
          have h1 := Real.rpow_nonneg (A.eig_nonneg (N - 1)) σ
          have h2 := sub_pos.mpr hβ₁.1; positivity)
        (lpHighConst_nonneg A hF.σ_nonneg hF.σ_lt_one hF.L_pos N hβ₁.2)) hE_nn)
  simp only [sub_self, norm_zero, zero_add] at hcore
  exact hcore.trans ((mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hψ₂_norm hcoef_nn))
    (inv_nonneg.mpr (sub_pos.mpr hμ'1).le)).trans_eq (by ring))

end UnifiedPerturbation

end Papers.arxiv_2511_18461
