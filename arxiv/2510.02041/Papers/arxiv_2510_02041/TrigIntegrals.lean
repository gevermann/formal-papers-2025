module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ting Liu, Jinjin Ma, Binjie Chang, Xinhua
   Xiong, "Effective Upper Bound Estimates for $|\zeta'(1/2+it)|$ via Exponential Sums",
   arXiv:2510.02041v1, https://arxiv.org/abs/2510.02041. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_02041/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.Calculus.Deriv.Fract

/-!
# Oscillatory Trigonometric Integrals and Sawtooth Fourier Integration

This module formalizes the real-variable integration-by-parts estimates and oscillatory integral
bounds from Section 2 of Liu, Ma, Chang, and Xiong (`arXiv:2510.02041v1`), together with the
Fourier-series integration formula for the periodic sawtooth function `((x)) = x - ⌊x⌋ - 1/2`:

- `Papers.arxiv_2510_02041.lemma2_1_of_antitone_nonneg`,
  `Papers.arxiv_2510_02041.lemma2_1_of_monotone_nonpos`, `Papers.arxiv_2510_02041.lemma2_1`:
  second-mean-value / integration-by-parts bound on `|∫ x in a..b, f x * g' x|` for monotone
  functions `f` of constant sign on `[a, b]`.
- `Papers.arxiv_2510_02041.lemma2_2a_add`, `Papers.arxiv_2510_02041.lemma2_2a_sub`,
  `Papers.arxiv_2510_02041.lemma2_2b_add`, `Papers.arxiv_2510_02041.lemma2_2b_sub`,
  `Papers.arxiv_2510_02041.lemma2_2c`, `Papers.arxiv_2510_02041.lemma2_2d`: explicit upper
  bounds for oscillatory integrals involving `sin(t log x ± 2π v x) log x / x^(1 + σ)` and
  product trigonometric kernels on `[a, b]` with `exp 2 ≤ a < b` and `a > t / (2π)`.
- `Papers.arxiv_2510_02041.oscillatory_integral_sin_sin_le`,
  `Papers.arxiv_2510_02041.oscillatory_integral_cos_sin_le`: non-logarithmic variants for
  `0 < t / (2π) < a < b`.
- `Papers.arxiv_2510_02041.sawtooth_fourier_integral_eq`: expansion of
  `∫ x in a..b, (x - ⌊x⌋ - 1/2) * g x` as a convergent series of sine integrals.

## Source correspondence

- `riemann-zeta.tex` Section 2, Lemma `\label{lemma2.1}` (Eq. `\label{31}`, lines 98–103):
  `lemma2_1_of_antitone_nonneg`, `lemma2_1_of_monotone_nonpos`, `lemma2_1`.
- `riemann-zeta.tex` Section 2, Lemma `\label{lemma2.2}` (Eqs. `\label{2.2a}`–`\label{2.2d}`,
  lines 105–161): `lemma2_2a_add`, `lemma2_2a_sub`, `lemma2_2b_add`, `lemma2_2b_sub`,
  `lemma2_2c`, `lemma2_2d`.
- `riemann-zeta.tex` Section 2, Eqs. `\label{40}`–`\label{41}` (lines 264–316):
  `oscillatory_integral_sin_sin_le`, `oscillatory_integral_cos_sin_le`,
  `sawtooth_fourier_integral_eq`.

## Formalization Notes

1. In `riemann-zeta.tex` line 101 (Eq. `\label{31}`), the conclusion of Lemma `\label{lemma2.1}` is
   printed with `=` in place of `≤`. The true inequality `≤` is proved here; see
   `README.md#formalization-notes`.
2. In `riemann-zeta.tex` line 106 (Lemma `\label{lemma2.2}`), under the paper's standing
   assumption `t > 0`, the hypothesis `a > t / (2π)` omits the lower bound `a ≥ e^2` needed for
   `x ↦ log x / (x^σ (2π v x + t))` to be decreasing when `σ = 0` (the paper applies Lemma
   `\label{lemma2.2}` exclusively at `a = t ≥ e^2`); see `README.md#formalization-notes`.
-/

@[expose] public section

open Real MeasureTheory Filter Topology Set
open scoped Interval

namespace Papers.arxiv_2510_02041

/-! ### Integration-by-parts bound (Lemma 2.1) -/

private lemma deriv_nonpos_of_antitoneOn {f f' : ℝ → ℝ} {a b x : ℝ} (hx : x ∈ Ioo a b)
    (hf_anti : AntitoneOn f (Icc a b)) (hf_deriv : HasDerivAt f (f' x) x) :
    f' x ≤ 0 := by
  have hnhds : Icc a b ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  have hwithin : HasDerivWithinAt f (f' x) (Icc a b) x := hf_deriv.hasDerivWithinAt
  have hslope : ∀ᶠ y in 𝓝[≠] x, (y - x)⁻¹ • (f y - f x) ≤ 0 := by
    filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with y hy hne
    rw [smul_eq_mul]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : f x ≤ f y := hf_anti hy ⟨hx.1.le, hx.2.le⟩ hlt.le
      exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr (by linarith)) (by linarith)
    · have h1 : f y ≤ f x := hf_anti ⟨hx.1.le, hx.2.le⟩ hy hgt.le
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (by linarith)) (by linarith)
  have hlim : Tendsto (fun y ↦ (y - x)⁻¹ • (f y - f x)) (𝓝[Icc a b \ {x}] x) (𝓝 (f' x)) :=
    hasDerivWithinAt_iff_tendsto_slope.mp hwithin
  have hsub : 𝓝[Icc a b \ {x}] x ≤ 𝓝[≠] x := nhdsWithin_mono x fun _ h ↦ h.2
  have hle_ioi : 𝓝[Ioi x] x ≤ 𝓝[Icc a b \ {x}] x := by
    refine nhdsWithin_le_of_mem ?_
    filter_upwards [Ioo_mem_nhdsGT hx.2] with y hy
    exact ⟨⟨le_of_lt (lt_trans hx.1 hy.1), hy.2.le⟩, ne_of_gt hy.1⟩
  have hne_bot : NeBot (𝓝[Icc a b \ {x}] x) := (nhdsWithin_Ioi_neBot le_rfl).mono hle_ioi
  exact le_of_tendsto hlim (hslope.filter_mono hsub)

/-- Second-mean-value / integration-by-parts bound on `|∫ x in a..b, f x * g' x|` when `f ≥ 0` is
antitone and differentiable on `[a, b]` and `|g x| ≤ M` on `[a, b]`. -/
theorem lemma2_1_of_antitone_nonneg {f f' g g' : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hf_deriv : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x)
    (hg_deriv : ∀ x ∈ uIcc a b, HasDerivAt g (g' x) x)
    (hf'_int : IntervalIntegrable f' volume a b)
    (hg'_int : IntervalIntegrable g' volume a b)
    (hf_nonneg : 0 ≤ f b) (hf_anti : AntitoneOn f (Icc a b))
    (hg_bound : ∀ x ∈ Icc a b, |g x| ≤ M) :
    |∫ x in a..b, f x * g' x| ≤ 2 * |f a| * M := by
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab
  have hf_cont : ContinuousOn f (uIcc a b) := fun x hx ↦
    (hf_deriv x hx).continuousAt.continuousWithinAt
  have hg_cont : ContinuousOn g (uIcc a b) := fun x hx ↦
    (hg_deriv x hx).continuousAt.continuousWithinAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hf_cont hg_cont
    (fun x hx ↦ hf_deriv x (Ioo_subset_Icc_self hx))
    (fun x hx ↦ hg_deriv x (Ioo_subset_Icc_self hx))
    hf'_int hg'_int
  have hfa_nonneg : 0 ≤ f a := hf_nonneg.trans (hf_anti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)
  have hftc_f : ∫ x in a..b, f' x = f b - f a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hf_deriv hf'_int
  have hae_le : ∀ᵐ x ∂volume, x ∈ Ioc a b → ‖f' x * g x‖ ≤ (-f' x) * M := by
    have hne_b : ({b} : Set ℝ)ᶜ ∈ ae volume := compl_mem_ae_iff.mpr (measure_singleton b)
    filter_upwards [hne_b] with x hxb hx
    have hx_oo : x ∈ Ioo a b := ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩
    have hf'_np : f' x ≤ 0 := deriv_nonpos_of_antitoneOn hx_oo hf_anti
      (hf_deriv x (by rw [huIcc]; exact ⟨hx.1.le, hx.2⟩))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonpos hf'_np]
    exact mul_le_mul_of_nonneg_left (hg_bound x ⟨hx.1.le, hx.2⟩) (by linarith)
  have hint_bound : |∫ x in a..b, f' x * g x| ≤ (f a - f b) * M := by
    rw [← Real.norm_eq_abs]
    calc ‖∫ x in a..b, f' x * g x‖
        ≤ ∫ x in a..b, (-f' x) * M :=
          intervalIntegral.norm_integral_le_of_norm_le hab hae_le (hf'_int.neg.mul_const M)
      _ = (-(∫ x in a..b, f' x)) * M := by
          rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_neg]
      _ = (f a - f b) * M := by rw [hftc_f]; ring
  rw [hibp, abs_of_nonneg hfa_nonneg]
  have hbdry : |f b * g b - f a * g a| ≤ f b * M + f a * M := by
    calc |f b * g b - f a * g a| ≤ |f b * g b| + |f a * g a| := abs_sub _ _
      _ = f b * |g b| + f a * |g a| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hf_nonneg, abs_of_nonneg hfa_nonneg]
      _ ≤ f b * M + f a * M := add_le_add
          (mul_le_mul_of_nonneg_left (hg_bound b ⟨hab, le_rfl⟩) hf_nonneg)
          (mul_le_mul_of_nonneg_left (hg_bound a ⟨le_rfl, hab⟩) hfa_nonneg)
  calc |f b * g b - f a * g a - ∫ x in a..b, f' x * g x|
      ≤ |f b * g b - f a * g a| + |∫ x in a..b, f' x * g x| := abs_sub _ _
    _ ≤ (f b * M + f a * M) + (f a - f b) * M := add_le_add hbdry hint_bound
    _ = 2 * f a * M := by ring

/-- Second-mean-value / integration-by-parts bound on `|∫ x in a..b, f x * g' x|` when `f ≤ 0` is
monotone and differentiable on `[a, b]` and `|g x| ≤ M` on `[a, b]`. -/
theorem lemma2_1_of_monotone_nonpos {f f' g g' : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hf_deriv : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x)
    (hg_deriv : ∀ x ∈ uIcc a b, HasDerivAt g (g' x) x)
    (hf'_int : IntervalIntegrable f' volume a b)
    (hg'_int : IntervalIntegrable g' volume a b)
    (hf_nonpos : f b ≤ 0) (hf_mono : MonotoneOn f (Icc a b))
    (hg_bound : ∀ x ∈ Icc a b, |g x| ≤ M) :
    |∫ x in a..b, f x * g' x| ≤ 2 * |f a| * M := by
  have h := lemma2_1_of_antitone_nonneg hab (fun x hx ↦ (hf_deriv x hx).neg) hg_deriv
    hf'_int.neg hg'_int (by simp [hf_nonpos]) (fun x hx y hy hxy ↦ neg_le_neg (hf_mono hx hy hxy))
    hg_bound
  have heq : (∫ x in a..b, (-f) x * g' x) = -(∫ x in a..b, f x * g' x) := by
    simp_rw [Pi.neg_apply, neg_mul]
    exact intervalIntegral.integral_neg
  rwa [heq, abs_neg, Pi.neg_apply, abs_neg] at h

/-- **Lemma 2.1** (`\label{lemma2.1}`, Eq. `\label{31}`): if `f` and `g` are differentiable on
`[a, b]` (`a ≤ b`), `|g x| ≤ M` on `[a, b]`, and either `f ≥ 0` is decreasing or `f ≤ 0` is
increasing on `[a, b]`, then `|∫ x in a..b, f x * g' x| ≤ 2 * |f a| * M`. -/
theorem lemma2_1 {f f' g g' : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hf_deriv : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x)
    (hg_deriv : ∀ x ∈ uIcc a b, HasDerivAt g (g' x) x)
    (hf'_int : IntervalIntegrable f' volume a b)
    (hg'_int : IntervalIntegrable g' volume a b)
    (hf_cases : (0 ≤ f b ∧ AntitoneOn f (Icc a b)) ∨ (f b ≤ 0 ∧ MonotoneOn f (Icc a b)))
    (hg_bound : ∀ x ∈ Icc a b, |g x| ≤ M) :
    |∫ x in a..b, f x * g' x| ≤ 2 * |f a| * M := by
  rcases hf_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact lemma2_1_of_antitone_nonneg hab hf_deriv hg_deriv hf'_int hg'_int h1 h2 hg_bound
  · exact lemma2_1_of_monotone_nonpos hab hf_deriv hg_deriv hf'_int hg'_int h1 h2 hg_bound

/-! ### Oscillatory trigonometric integrals (Lemma 2.2) -/

private lemma hasDerivAt_log_div_rpow_linear {t c σ x : ℝ} (hx : 0 < x) (hlin : c * x + t ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ Real.log u / (u ^ σ * (c * u + t)))
      (((1 / x) * (x ^ σ * (c * x + t)) -
        Real.log x * (σ * x ^ (σ - 1) * (c * x + t) + x ^ σ * c)) /
        (x ^ σ * (c * x + t)) ^ 2) x := by
  have hd_log : HasDerivAt Real.log (1 / x) x := by
    simpa [one_div] using Real.hasDerivAt_log hx.ne'
  have hd_pow : HasDerivAt (fun u : ℝ ↦ u ^ σ) (σ * x ^ (σ - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hd_lin : HasDerivAt (fun u : ℝ ↦ c * u + t) c x := by
    simpa using ((hasDerivAt_id x).const_mul c).add_const t
  have hden_ne : x ^ σ * (c * x + t) ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos hx σ).ne' hlin
  exact hd_log.div (hd_pow.mul hd_lin) hden_ne

private lemma continuousOn_deriv_log_div_rpow_linear {t c σ a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hlin_pos : ∀ x ∈ Icc a b, 0 < c * x + t) :
    ContinuousOn (fun x : ℝ ↦
      ((1 / x) * (x ^ σ * (c * x + t)) -
        Real.log x * (σ * x ^ (σ - 1) * (c * x + t) + x ^ σ * c)) /
        (x ^ σ * (c * x + t)) ^ 2) (uIcc a b) := by
  intro x hx; rw [uIcc_of_le hab] at hx
  have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
  have hden : x ^ σ * (c * x + t) ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos hx_pos σ).ne' (hlin_pos x hx).ne'
  have hlog : ContinuousAt Real.log x := Real.continuousAt_log hx_pos.ne'
  have hp1 : ContinuousAt (fun u : ℝ ↦ u ^ σ) x :=
    continuousAt_id.rpow_const (Or.inl hx_pos.ne')
  have hp2 : ContinuousAt (fun u : ℝ ↦ u ^ (σ - 1)) x :=
    continuousAt_id.rpow_const (Or.inl hx_pos.ne')
  have hlin : ContinuousAt (fun u : ℝ ↦ c * u + t) x := by fun_prop
  have hinv : ContinuousAt (fun u : ℝ ↦ 1 / u) x :=
    continuousAt_const.div continuousAt_id hx_pos.ne'
  refine (((hinv.mul (hp1.mul hlin)).sub
    (hlog.mul (((continuousAt_const.mul hp2).mul hlin).add (hp1.mul continuousAt_const)))).div
    ((hp1.mul hlin).pow 2) (pow_ne_zero 2 hden)).continuousWithinAt

private lemma antitoneOn_log_div_rpow_linear {t c σ a b : ℝ} (ha_e2 : Real.exp 2 ≤ a)
    (ht : 0 < t) (hc_pos : 0 < c) (hca : t < c * a) (hσ : 0 ≤ σ) :
    AntitoneOn (fun x : ℝ ↦ Real.log x / (x ^ σ * (c * x + t))) (Icc a b) := by
  have ha_pos : 0 < a := lt_of_lt_of_le (Real.exp_pos 2) ha_e2
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b) ?_ ?_ ?_
  · intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
    have hlin : 0 < c * x + t := by nlinarith [hx.1]
    exact (hasDerivAt_log_div_rpow_linear hx_pos hlin.ne').continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hx_pos : 0 < x := lt_trans ha_pos hx.1
    have hlin : 0 < c * x + t := by nlinarith [hx.1]
    exact (hasDerivAt_log_div_rpow_linear hx_pos hlin.ne').differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hx_pos : 0 < x := lt_trans ha_pos hx.1
    have hlin : 0 < c * x + t := by nlinarith [hx.1]
    rw [(hasDerivAt_log_div_rpow_linear hx_pos hlin.ne').deriv]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    have hlog_ge : 2 ≤ Real.log x := by
      have h1 : Real.log (Real.exp 2) ≤ Real.log x :=
        Real.log_le_log (Real.exp_pos 2) (ha_e2.trans hx.1.le)
      rwa [Real.log_exp] at h1
    have hpow_eq : x * x ^ (σ - 1) = x ^ σ := by
      conv_rhs => rw [show σ = 1 + (σ - 1) by ring, Real.rpow_add hx_pos, Real.rpow_one]
    have hnum_id : (1 / x) * (x ^ σ * (c * x + t)) -
        Real.log x * (σ * x ^ (σ - 1) * (c * x + t) + x ^ σ * c) =
        x ^ (σ - 1) * ((c * x + t) - Real.log x * (σ * (c * x + t) + c * x)) := by
      calc (1 / x) * (x ^ σ * (c * x + t)) -
              Real.log x * (σ * x ^ (σ - 1) * (c * x + t) + x ^ σ * c)
          = (1 / x) * ((x * x ^ (σ - 1)) * (c * x + t)) -
              Real.log x * (σ * x ^ (σ - 1) * (c * x + t) + (x * x ^ (σ - 1)) * c) := by
            rw [hpow_eq]
        _ = x ^ (σ - 1) * ((c * x + t) - Real.log x * (σ * (c * x + t) + c * x)) := by
            field_simp [hx_pos.ne']
    rw [hnum_id]
    refine mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hx_pos.le _) ?_
    have hcx_gt_t : t < c * x := by nlinarith [hx.1]
    have hσ_term : 0 ≤ Real.log x * (σ * (c * x + t)) := by positivity
    nlinarith

private lemma antitoneOn_log_div_rpow_linear_sub {t c σ a b : ℝ} (ha_e2 : Real.exp 2 ≤ a)
    (ht : 0 < t) (hc_pos : 0 < c) (hca : t < c * a) (hσ : 0 ≤ σ) :
    AntitoneOn (fun x : ℝ ↦ Real.log x / (x ^ σ * (c * x - t))) (Icc a b) := by
  have ha_pos : 0 < a := lt_of_lt_of_le (Real.exp_pos 2) ha_e2
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b) ?_ ?_ ?_
  · intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
    have hlin : 0 < c * x - t := by nlinarith [hx.1]
    have hd : HasDerivAt (fun u : ℝ ↦ Real.log u / (u ^ σ * (c * u - t)))
        (((1 / x) * (x ^ σ * (c * x - t)) -
          Real.log x * (σ * x ^ (σ - 1) * (c * x - t) + x ^ σ * c)) /
          (x ^ σ * (c * x - t)) ^ 2) x := by
      simpa [sub_eq_add_neg] using
        hasDerivAt_log_div_rpow_linear (t := -t) hx_pos (by linarith : c * x + (-t) ≠ 0)
    exact hd.continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hx_pos : 0 < x := lt_trans ha_pos hx.1
    have hlin : 0 < c * x - t := by nlinarith [hx.1]
    have hd : HasDerivAt (fun u : ℝ ↦ Real.log u / (u ^ σ * (c * u - t)))
        (((1 / x) * (x ^ σ * (c * x - t)) -
          Real.log x * (σ * x ^ (σ - 1) * (c * x - t) + x ^ σ * c)) /
          (x ^ σ * (c * x - t)) ^ 2) x := by
      simpa [sub_eq_add_neg] using
        hasDerivAt_log_div_rpow_linear (t := -t) hx_pos (by linarith : c * x + (-t) ≠ 0)
    exact hd.differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hx_pos : 0 < x := lt_trans ha_pos hx.1
    have hlin : 0 < c * x - t := by nlinarith [hx.1]
    have hd : HasDerivAt (fun u : ℝ ↦ Real.log u / (u ^ σ * (c * u - t)))
        (((1 / x) * (x ^ σ * (c * x - t)) -
          Real.log x * (σ * x ^ (σ - 1) * (c * x - t) + x ^ σ * c)) /
          (x ^ σ * (c * x - t)) ^ 2) x := by
      simpa [sub_eq_add_neg] using
        hasDerivAt_log_div_rpow_linear (t := -t) hx_pos (by linarith : c * x + (-t) ≠ 0)
    rw [hd.deriv]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    have hlog_ge : 2 ≤ Real.log x := by
      have h1 : Real.log (Real.exp 2) ≤ Real.log x :=
        Real.log_le_log (Real.exp_pos 2) (ha_e2.trans hx.1.le)
      rwa [Real.log_exp] at h1
    have hpow_eq : x * x ^ (σ - 1) = x ^ σ := by
      conv_rhs => rw [show σ = 1 + (σ - 1) by ring, Real.rpow_add hx_pos, Real.rpow_one]
    have hnum_id : (1 / x) * (x ^ σ * (c * x - t)) -
        Real.log x * (σ * x ^ (σ - 1) * (c * x - t) + x ^ σ * c) =
        x ^ (σ - 1) * ((c * x - t) - Real.log x * (σ * (c * x - t) + c * x)) := by
      calc (1 / x) * (x ^ σ * (c * x - t)) -
              Real.log x * (σ * x ^ (σ - 1) * (c * x - t) + x ^ σ * c)
          = (1 / x) * ((x * x ^ (σ - 1)) * (c * x - t)) -
              Real.log x * (σ * x ^ (σ - 1) * (c * x - t) + (x * x ^ (σ - 1)) * c) := by
            rw [hpow_eq]
        _ = x ^ (σ - 1) * ((c * x - t) - Real.log x * (σ * (c * x - t) + c * x)) := by
            field_simp [hx_pos.ne']
    rw [hnum_id]
    refine mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hx_pos.le _) ?_
    have hcx_gt_t : t < c * x := by nlinarith [hx.1]
    have hσ_term : 0 ≤ Real.log x * (σ * (c * x - t)) := by positivity
    nlinarith

private lemma continuousOn_trig_mul_lin {a b t c : ℝ} (ha : 0 < a) (hab : a ≤ b) (isSin : Bool) :
    ContinuousOn (fun x : ℝ ↦
      (if isSin then -Real.sin (t * Real.log x + c * x) else Real.cos (t * Real.log x + c * x)) *
        (t / x + c)) (uIcc a b) := by
  intro x hx; rw [uIcc_of_le hab] at hx
  have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
  have hlog : ContinuousAt Real.log x := Real.continuousAt_log hx_pos.ne'
  have hlin : ContinuousAt (fun u : ℝ ↦ t / u + c) x :=
    (continuousAt_const.div continuousAt_id hx_pos.ne').add continuousAt_const
  cases isSin
  · have hcos : ContinuousAt (fun u : ℝ ↦ Real.cos (t * Real.log u + c * u)) x :=
      Real.continuous_cos.continuousAt.comp ((continuousAt_const.mul hlog).add (by fun_prop))
    exact (hcos.mul hlin).continuousWithinAt
  · have hsin : ContinuousAt (fun u : ℝ ↦ -Real.sin (t * Real.log u + c * u)) x :=
      (Real.continuous_sin.continuousAt.comp
        ((continuousAt_const.mul hlog).add (by fun_prop))).neg
    exact (hsin.mul hlin).continuousWithinAt

private lemma mul_two_pi_nat_pos_and_lt {a t : ℝ} {v : ℕ}
    (ht : 0 < t) (ha_t : t / (2 * Real.pi) < a) (hv : 1 ≤ v) :
    0 < 2 * Real.pi * (v : ℝ) ∧ t < 2 * Real.pi * (v : ℝ) * a := by
  have hc_pos : 0 < 2 * Real.pi * (v : ℝ) := by positivity
  have h1 : t < a * (2 * Real.pi) := (div_lt_iff₀ (by positivity)).mp ha_t
  have hv1 : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
  exact ⟨hc_pos, by nlinarith [Real.pi_pos]⟩

private lemma osc_log_integrand_algebra {x σ t c trig : ℝ} (hx : 0 < x) (hlin : c * x + t ≠ 0) :
    trig / x ^ (1 + σ) * Real.log x =
      (Real.log x / (x ^ σ * (c * x + t))) * (trig * (t / x + c)) := by
  have hpow : x ^ (1 + σ) = x * x ^ σ := by rw [Real.rpow_add hx, Real.rpow_one]
  have hlin' : t + x * c ≠ 0 := fun h ↦ hlin (by linarith)
  rw [hpow, add_comm (c * x) t]; field_simp [hx.ne', hlin']

private lemma osc_log_integrand_sub_algebra {x σ t c trig : ℝ} (hx : 0 < x) (hlin : c * x - t ≠ 0) :
    trig / x ^ (1 + σ) * Real.log x =
      (Real.log x / (x ^ σ * (c * x - t))) * (trig * (c - t / x)) := by
  have hpow : x ^ (1 + σ) = x * x ^ σ := by rw [Real.rpow_add hx, Real.rpow_one]
  have hlin' : x * c - t ≠ 0 := fun h ↦ hlin (by linarith)
  rw [hpow]; field_simp [hx.ne', hlin, hlin']

/-- **Lemma 2.2** (`\label{lemma2.2}`, Eq. `\label{2.2a}`, `+` sign): for `exp 2 ≤ a < b`,
`0 < t`, `t / (2π) < a`, `1 ≤ v`, and `0 ≤ σ`,
`|∫ x in a..b, sin(t log x + 2π v x) / x^(1 + σ) * log x| ≤ 2 log a / (a^σ (2π v a + t))`. -/
theorem lemma2_2a_add {a b t σ : ℝ} {v : ℕ} (ha_e2 : Real.exp 2 ≤ a) (hab : a < b)
    (ht : 0 < t) (ha_t : t / (2 * Real.pi) < a) (hv : 1 ≤ v) (hσ : 0 ≤ σ) :
    |∫ x in a..b, Real.sin (t * Real.log x + 2 * Real.pi * (v : ℝ) * x) /
        x ^ (1 + σ) * Real.log x| ≤
      2 * Real.log a / (a ^ σ * (2 * Real.pi * (v : ℝ) * a + t)) := by
  have ha_pos : 0 < a := lt_of_lt_of_le (Real.exp_pos 2) ha_e2
  set c : ℝ := 2 * Real.pi * (v : ℝ)
  obtain ⟨hc_pos, hca⟩ := mul_two_pi_nat_pos_and_lt ht ha_t hv
  let f : ℝ → ℝ := fun x ↦ -(Real.log x / (x ^ σ * (c * x + t)))
  let f' : ℝ → ℝ := fun x ↦ -(((1 / x) * (x ^ σ * (c * x + t)) -
    Real.log x * (σ * x ^ (σ - 1) * (c * x + t) + x ^ σ * c)) / (x ^ σ * (c * x + t)) ^ 2)
  let g : ℝ → ℝ := fun x ↦ Real.cos (t * Real.log x + c * x)
  let g' : ℝ → ℝ := fun x ↦ -Real.sin (t * Real.log x + c * x) * (t / x + c)
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab.le
  have hf_deriv : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x := by
    intro x hx; rw [huIcc] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
    have hlin : 0 < c * x + t := by nlinarith [hx.1]
    exact (hasDerivAt_log_div_rpow_linear hx_pos hlin.ne').neg
  have hg_deriv : ∀ x ∈ uIcc a b, HasDerivAt g (g' x) x := by
    intro x hx; rw [huIcc] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
    have harg : HasDerivAt (fun u : ℝ ↦ t * Real.log u + c * u) (t / x + c) x := by
      have h1 := ((Real.hasDerivAt_log hx_pos.ne').const_mul t).add ((hasDerivAt_id x).const_mul c)
      refine h1.congr_deriv ?_; simp; ring
    exact (Real.hasDerivAt_cos (t * Real.log x + c * x)).comp x harg
  have hf'_cont : ContinuousOn f' (uIcc a b) :=
    (continuousOn_deriv_log_div_rpow_linear ha_pos hab.le
      fun _ hx ↦ by nlinarith [hx.1]).neg
  have hg'_cont : ContinuousOn g' (uIcc a b) :=
    continuousOn_trig_mul_lin ha_pos hab.le true
  have hlog_a_nn : 0 ≤ Real.log a := Real.log_nonneg (by linarith [Real.add_one_le_exp 2])
  have hfb_nonpos : f b ≤ 0 := by
    dsimp [f]
    have hb_pos : 0 < b := lt_trans ha_pos hab
    have hlog_b : 0 ≤ Real.log b := Real.log_nonneg (by linarith [Real.add_one_le_exp 2])
    have hden : 0 < b ^ σ * (c * b + t) := by positivity
    linarith [div_nonneg hlog_b hden.le]
  have hf_mono : MonotoneOn f (Icc a b) := fun x hx y hy hxy ↦
    neg_le_neg (antitoneOn_log_div_rpow_linear ha_e2 ht hc_pos hca hσ hx hy hxy)
  have h21 := lemma2_1_of_monotone_nonpos hab.le hf_deriv hg_deriv
    hf'_cont.intervalIntegrable hg'_cont.intervalIntegrable hfb_nonpos hf_mono
    (fun x _ ↦ Real.abs_cos_le_one _)
  have hint_eq : (∫ x in a..b, Real.sin (t * Real.log x + c * x) / x ^ (1 + σ) * Real.log x) =
      ∫ x in a..b, f x * g' x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [huIcc] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
    have hlin : c * x + t ≠ 0 := by nlinarith [hx.1]
    exact (osc_log_integrand_algebra hx_pos hlin).trans (by dsimp [f, g']; ring)
  rw [hint_eq]
  refine h21.trans_eq ?_
  dsimp [f, c]
  rw [abs_neg, abs_of_nonneg (div_nonneg hlog_a_nn (by positivity)), mul_one]
  ring

/-- **Lemma 2.2** (`\label{lemma2.2}`, Eq. `\label{2.2a}`, `-` sign): for `exp 2 ≤ a < b`,
`0 < t`, `t / (2π) < a`, `1 ≤ v`, and `0 ≤ σ`,
`|∫ x in a..b, sin(t log x - 2π v x) / x^(1 + σ) * log x| ≤ 2 log a / (a^σ (2π v a - t))`. -/
theorem lemma2_2a_sub {a b t σ : ℝ} {v : ℕ} (ha_e2 : Real.exp 2 ≤ a) (hab : a < b)
    (ht : 0 < t) (ha_t : t / (2 * Real.pi) < a) (hv : 1 ≤ v) (hσ : 0 ≤ σ) :
    |∫ x in a..b, Real.sin (t * Real.log x - 2 * Real.pi * (v : ℝ) * x) /
        x ^ (1 + σ) * Real.log x| ≤
      2 * Real.log a / (a ^ σ * (2 * Real.pi * (v : ℝ) * a - t)) := by
  have ha_pos : 0 < a := lt_of_lt_of_le (Real.exp_pos 2) ha_e2
  set c : ℝ := 2 * Real.pi * (v : ℝ)
  obtain ⟨hc_pos, hca⟩ := mul_two_pi_nat_pos_and_lt ht ha_t hv
  let f : ℝ → ℝ := fun x ↦ Real.log x / (x ^ σ * (c * x - t))
  let f' : ℝ → ℝ := fun x ↦ ((1 / x) * (x ^ σ * (c * x - t)) -
    Real.log x * (σ * x ^ (σ - 1) * (c * x - t) + x ^ σ * c)) / (x ^ σ * (c * x - t)) ^ 2
  let g : ℝ → ℝ := fun x ↦ Real.cos (t * Real.log x - c * x)
  let g' : ℝ → ℝ := fun x ↦ -Real.sin (t * Real.log x - c * x) * (t / x - c)
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab.le
  have hf_deriv : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x := by
    intro x hx; rw [huIcc] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
    have hlin : 0 < c * x - t := by nlinarith [hx.1]
    simpa [f, f', sub_eq_add_neg] using
      hasDerivAt_log_div_rpow_linear (t := -t) hx_pos (by linarith : c * x + (-t) ≠ 0)
  have hg_deriv : ∀ x ∈ uIcc a b, HasDerivAt g (g' x) x := by
    intro x hx; rw [huIcc] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
    have harg : HasDerivAt (fun u : ℝ ↦ t * Real.log u - c * u) (t / x - c) x := by
      have h1 := ((Real.hasDerivAt_log hx_pos.ne').const_mul t).sub ((hasDerivAt_id x).const_mul c)
      refine h1.congr_deriv ?_; simp; ring
    exact (Real.hasDerivAt_cos (t * Real.log x - c * x)).comp x harg
  have hf'_cont : ContinuousOn f' (uIcc a b) := by
    simpa [f', sub_eq_add_neg] using
      continuousOn_deriv_log_div_rpow_linear (t := -t) ha_pos hab.le
        fun _ hx ↦ by nlinarith [hx.1]
  have hg'_cont : ContinuousOn g' (uIcc a b) := by
    simpa [g', sub_eq_add_neg, neg_mul] using
      continuousOn_trig_mul_lin (c := -c) ha_pos hab.le true
  have hlog_a_nn : 0 ≤ Real.log a := Real.log_nonneg (by linarith [Real.add_one_le_exp 2])
  have hfb_nonneg : 0 ≤ f b := by
    dsimp [f]
    have hb_pos : 0 < b := lt_trans ha_pos hab
    have hlog_b : 0 ≤ Real.log b := Real.log_nonneg (by linarith [Real.add_one_le_exp 2])
    have hlin_b : 0 < c * b - t := by nlinarith
    exact div_nonneg hlog_b (by positivity)
  have hf_anti : AntitoneOn f (Icc a b) :=
    antitoneOn_log_div_rpow_linear_sub ha_e2 ht hc_pos hca hσ
  have h21 := lemma2_1_of_antitone_nonneg hab.le hf_deriv hg_deriv
    hf'_cont.intervalIntegrable hg'_cont.intervalIntegrable hfb_nonneg hf_anti
    (fun x _ ↦ Real.abs_cos_le_one _)
  have hint_eq : (∫ x in a..b, Real.sin (t * Real.log x - c * x) / x ^ (1 + σ) * Real.log x) =
      ∫ x in a..b, f x * g' x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [huIcc] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
    have hlin : c * x - t ≠ 0 := by nlinarith [hx.1]
    exact (osc_log_integrand_sub_algebra hx_pos hlin).trans (by dsimp [f, g']; ring)
  rw [hint_eq]
  refine h21.trans_eq ?_
  dsimp [f, c]
  have hden_a : 0 < a ^ σ * (2 * Real.pi * (v : ℝ) * a - t) :=
    mul_pos (by positivity) (sub_pos.mpr hca)
  rw [abs_of_nonneg (div_nonneg hlog_a_nn hden_a.le), mul_one]
  ring

private lemma continuousOn_osc_log_kernel {a b t σ c : ℝ} (ha_pos : 0 < a) (hab : a ≤ b) :
    ContinuousOn (fun x : ℝ ↦ Real.sin (t * Real.log x + c * x) / x ^ (1 + σ) * Real.log x)
      (uIcc a b) := by
  intro x hx
  rw [uIcc_of_le hab] at hx
  have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
  have hlog : ContinuousAt Real.log x := Real.continuousAt_log hx_pos.ne'
  have hsin : ContinuousAt (fun u : ℝ ↦ Real.sin (t * Real.log u + c * u)) x :=
    Real.continuous_sin.continuousAt.comp ((continuousAt_const.mul hlog).add (by fun_prop))
  have hpow : ContinuousAt (fun u : ℝ ↦ u ^ (1 + σ)) x :=
    continuousAt_id.rpow_const (Or.inl hx_pos.ne')
  exact ((hsin.div hpow (Real.rpow_pos_of_pos hx_pos _).ne').mul hlog).continuousWithinAt

private lemma lemma2_2_sum_identity {a t σ : ℝ} {v : ℕ} (ha_pos : 0 < a) (ht : 0 < t)
    (hca : t < 2 * Real.pi * (v : ℝ) * a) :
    2 * Real.log a / (a ^ σ * (2 * Real.pi * (v : ℝ) * a + t)) +
        2 * Real.log a / (a ^ σ * (2 * Real.pi * (v : ℝ) * a - t)) =
      8 * Real.pi * (v : ℝ) * a * Real.log a /
        (a ^ σ * (4 * Real.pi ^ 2 * (v : ℝ) ^ 2 * a ^ 2 - t ^ 2)) := by
  set c : ℝ := 2 * Real.pi * (v : ℝ)
  have ha_pow_ne : a ^ σ ≠ 0 := (Real.rpow_pos_of_pos ha_pos σ).ne'
  have h1_ne : c * a + t ≠ 0 := by linarith
  have h2_ne : c * a - t ≠ 0 := by linarith
  have h3_ne : 4 * Real.pi ^ 2 * (v : ℝ) ^ 2 * a ^ 2 - t ^ 2 ≠ 0 := by
    have : 4 * Real.pi ^ 2 * (v : ℝ) ^ 2 * a ^ 2 - t ^ 2 = (c * a + t) * (c * a - t) := by
      dsimp [c]; ring
    rw [this]; exact mul_ne_zero h1_ne h2_ne
  dsimp [c] at h1_ne h2_ne ⊢
  rw [div_add_div _ _ (mul_ne_zero ha_pow_ne h1_ne) (mul_ne_zero ha_pow_ne h2_ne),
    div_eq_div_iff (mul_ne_zero (mul_ne_zero ha_pow_ne h1_ne) (mul_ne_zero ha_pow_ne h2_ne))
      (mul_ne_zero ha_pow_ne h3_ne)]
  ring

/-- **Lemma 2.2** (`\label{lemma2.2}`, Eq. `\label{2.2b}`, `+` sign). -/
theorem lemma2_2b_add {a b t σ : ℝ} {v : ℕ} (ha_e2 : Real.exp 2 ≤ a) (hab : a < b)
    (ht : 0 < t) (ha_t : t / (2 * Real.pi) < a) (hv : 1 ≤ v) (hσ : 0 ≤ σ) :
    |∫ x in a..b, (Real.sin (t * Real.log x + 2 * Real.pi * (v : ℝ) * x) +
        Real.sin (t * Real.log x - 2 * Real.pi * (v : ℝ) * x)) / x ^ (1 + σ) * Real.log x| ≤
      8 * Real.pi * (v : ℝ) * a * Real.log a /
        (a ^ σ * (4 * Real.pi ^ 2 * (v : ℝ) ^ 2 * a ^ 2 - t ^ 2)) := by
  have ha_pos : 0 < a := lt_of_lt_of_le (Real.exp_pos 2) ha_e2
  set c : ℝ := 2 * Real.pi * (v : ℝ)
  have hca : t < c * a := (mul_two_pi_nat_pos_and_lt ht ha_t hv).2
  have hint1 : IntervalIntegrable
      (fun x : ℝ ↦ Real.sin (t * Real.log x + c * x) / x ^ (1 + σ) * Real.log x) volume a b :=
    (continuousOn_osc_log_kernel ha_pos hab.le).intervalIntegrable
  have hint2 : IntervalIntegrable
      (fun x : ℝ ↦ Real.sin (t * Real.log x - c * x) / x ^ (1 + σ) * Real.log x) volume a b := by
    simpa [sub_eq_add_neg, neg_mul] using
      (continuousOn_osc_log_kernel (c := -c) ha_pos hab.le).intervalIntegrable
  have hsplit : (∫ x in a..b, (Real.sin (t * Real.log x + c * x) +
        Real.sin (t * Real.log x - c * x)) / x ^ (1 + σ) * Real.log x) =
      (∫ x in a..b, Real.sin (t * Real.log x + c * x) / x ^ (1 + σ) * Real.log x) +
      (∫ x in a..b, Real.sin (t * Real.log x - c * x) / x ^ (1 + σ) * Real.log x) := by
    rw [← intervalIntegral.integral_add hint1 hint2]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    ring
  rw [hsplit]
  have h1 := lemma2_2a_add ha_e2 hab ht ha_t hv hσ
  have h2 := lemma2_2a_sub ha_e2 hab ht ha_t hv hσ
  exact (abs_add_le _ _).trans
    ((add_le_add h1 h2).trans_eq (lemma2_2_sum_identity ha_pos ht hca))

/-- **Lemma 2.2** (`\label{lemma2.2}`, Eq. `\label{2.2b}`, `-` sign). -/
theorem lemma2_2b_sub {a b t σ : ℝ} {v : ℕ} (ha_e2 : Real.exp 2 ≤ a) (hab : a < b)
    (ht : 0 < t) (ha_t : t / (2 * Real.pi) < a) (hv : 1 ≤ v) (hσ : 0 ≤ σ) :
    |∫ x in a..b, (Real.sin (t * Real.log x + 2 * Real.pi * (v : ℝ) * x) -
        Real.sin (t * Real.log x - 2 * Real.pi * (v : ℝ) * x)) / x ^ (1 + σ) * Real.log x| ≤
      8 * Real.pi * (v : ℝ) * a * Real.log a /
        (a ^ σ * (4 * Real.pi ^ 2 * (v : ℝ) ^ 2 * a ^ 2 - t ^ 2)) := by
  have ha_pos : 0 < a := lt_of_lt_of_le (Real.exp_pos 2) ha_e2
  set c : ℝ := 2 * Real.pi * (v : ℝ)
  have hca : t < c * a := (mul_two_pi_nat_pos_and_lt ht ha_t hv).2
  have hint1 : IntervalIntegrable
      (fun x : ℝ ↦ Real.sin (t * Real.log x + c * x) / x ^ (1 + σ) * Real.log x) volume a b :=
    (continuousOn_osc_log_kernel ha_pos hab.le).intervalIntegrable
  have hint2 : IntervalIntegrable
      (fun x : ℝ ↦ Real.sin (t * Real.log x - c * x) / x ^ (1 + σ) * Real.log x) volume a b := by
    simpa [sub_eq_add_neg, neg_mul] using
      (continuousOn_osc_log_kernel (c := -c) ha_pos hab.le).intervalIntegrable
  have hsplit : (∫ x in a..b, (Real.sin (t * Real.log x + c * x) -
        Real.sin (t * Real.log x - c * x)) / x ^ (1 + σ) * Real.log x) =
      (∫ x in a..b, Real.sin (t * Real.log x + c * x) / x ^ (1 + σ) * Real.log x) -
      (∫ x in a..b, Real.sin (t * Real.log x - c * x) / x ^ (1 + σ) * Real.log x) := by
    rw [← intervalIntegral.integral_sub hint1 hint2]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    ring
  rw [hsplit]
  have h1 := lemma2_2a_add ha_e2 hab ht ha_t hv hσ
  have h2 := lemma2_2a_sub ha_e2 hab ht ha_t hv hσ
  exact (abs_sub _ _).trans
    ((add_le_add h1 h2).trans_eq (lemma2_2_sum_identity ha_pos ht hca))

/-- **Lemma 2.2** (`\label{lemma2.2}`, Eq. `\label{2.2d}`): for `exp 2 ≤ a < b`, `0 < t`,
`t / (2π) < a`, `1 ≤ v`, and `0 ≤ σ`,
`|∫ x in a..b, cos(t log x) sin(2π v x) / x^(1 + σ) * log x| ≤
  8π v a log a / (a^σ (4π^2 v^2 a^2 - t^2))`. -/
theorem lemma2_2d {a b t σ : ℝ} {v : ℕ} (ha_e2 : Real.exp 2 ≤ a) (hab : a < b)
    (ht : 0 < t) (ha_t : t / (2 * Real.pi) < a) (hv : 1 ≤ v) (hσ : 0 ≤ σ) :
    |∫ x in a..b, Real.cos (t * Real.log x) * Real.sin (2 * Real.pi * (v : ℝ) * x) /
        x ^ (1 + σ) * Real.log x| ≤
      8 * Real.pi * (v : ℝ) * a * Real.log a /
        (a ^ σ * (4 * Real.pi ^ 2 * (v : ℝ) ^ 2 * a ^ 2 - t ^ 2)) := by
  have hprod : (fun x : ℝ ↦ Real.cos (t * Real.log x) * Real.sin (2 * Real.pi * (v : ℝ) * x) /
        x ^ (1 + σ) * Real.log x) =
      fun x : ℝ ↦ (1 / 2 : ℝ) * ((Real.sin (t * Real.log x + 2 * Real.pi * (v : ℝ) * x) -
        Real.sin (t * Real.log x - 2 * Real.pi * (v : ℝ) * x)) / x ^ (1 + σ) * Real.log x) := by
    ext x
    have htrig : Real.cos (t * Real.log x) * Real.sin (2 * Real.pi * (v : ℝ) * x) =
        (1 / 2 : ℝ) * (Real.sin (t * Real.log x + 2 * Real.pi * (v : ℝ) * x) -
          Real.sin (t * Real.log x - 2 * Real.pi * (v : ℝ) * x)) := by
      rw [Real.sin_add, Real.sin_sub]; ring
    rw [htrig]; ring
  rw [hprod, intervalIntegral.integral_const_mul, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h2b := lemma2_2b_sub ha_e2 hab ht ha_t hv hσ
  have ha_pos : 0 < a := lt_of_lt_of_le (Real.exp_pos 2) ha_e2
  have hca : t < 2 * Real.pi * (v : ℝ) * a := by
    have h1 : t < a * (2 * Real.pi) := (div_lt_iff₀ (by positivity)).mp ha_t
    have hv1 : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
    nlinarith [Real.pi_pos]
  have hrhs_nn : 0 ≤ 8 * Real.pi * (v : ℝ) * a * Real.log a /
      (a ^ σ * (4 * Real.pi ^ 2 * (v : ℝ) ^ 2 * a ^ 2 - t ^ 2)) := by
    have hlog_nn : 0 ≤ Real.log a := Real.log_nonneg (by linarith [Real.add_one_le_exp 2])
    have hden_pos : 0 < a ^ σ * (4 * Real.pi ^ 2 * (v : ℝ) ^ 2 * a ^ 2 - t ^ 2) := by
      refine mul_pos (Real.rpow_pos_of_pos ha_pos σ) ?_
      nlinarith
    positivity
  linarith

private lemma lemma2_2_cos_a_add {a b t σ : ℝ} {v : ℕ} (ha_e2 : Real.exp 2 ≤ a) (hab : a < b)
    (ht : 0 < t) (ha_t : t / (2 * Real.pi) < a) (hv : 1 ≤ v) (hσ : 0 ≤ σ) :
    |∫ x in a..b, Real.cos (t * Real.log x + 2 * Real.pi * (v : ℝ) * x) /
        x ^ (1 + σ) * Real.log x| ≤
      2 * Real.log a / (a ^ σ * (2 * Real.pi * (v : ℝ) * a + t)) := by
  have ha_pos : 0 < a := lt_of_lt_of_le (Real.exp_pos 2) ha_e2
  set c : ℝ := 2 * Real.pi * (v : ℝ)
  obtain ⟨hc_pos, hca⟩ := mul_two_pi_nat_pos_and_lt ht ha_t hv
  let f : ℝ → ℝ := fun x ↦ Real.log x / (x ^ σ * (c * x + t))
  let f' : ℝ → ℝ := fun x ↦ ((1 / x) * (x ^ σ * (c * x + t)) -
    Real.log x * (σ * x ^ (σ - 1) * (c * x + t) + x ^ σ * c)) / (x ^ σ * (c * x + t)) ^ 2
  let g : ℝ → ℝ := fun x ↦ Real.sin (t * Real.log x + c * x)
  let g' : ℝ → ℝ := fun x ↦ Real.cos (t * Real.log x + c * x) * (t / x + c)
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab.le
  have hf_deriv : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x := by
    intro x hx; rw [huIcc] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
    have hlin : 0 < c * x + t := by nlinarith [hx.1]
    exact hasDerivAt_log_div_rpow_linear hx_pos hlin.ne'
  have hg_deriv : ∀ x ∈ uIcc a b, HasDerivAt g (g' x) x := by
    intro x hx; rw [huIcc] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
    have harg : HasDerivAt (fun u : ℝ ↦ t * Real.log u + c * u) (t / x + c) x := by
      have h1 := ((Real.hasDerivAt_log hx_pos.ne').const_mul t).add ((hasDerivAt_id x).const_mul c)
      refine h1.congr_deriv ?_; simp; ring
    exact (Real.hasDerivAt_sin (t * Real.log x + c * x)).comp x harg
  have hf'_cont : ContinuousOn f' (uIcc a b) :=
    continuousOn_deriv_log_div_rpow_linear ha_pos hab.le fun _ hx ↦ by nlinarith [hx.1]
  have hg'_cont : ContinuousOn g' (uIcc a b) :=
    continuousOn_trig_mul_lin ha_pos hab.le false
  have hlog_a_nn : 0 ≤ Real.log a := Real.log_nonneg (by linarith [Real.add_one_le_exp 2])
  have hfb_nonneg : 0 ≤ f b := by
    dsimp [f]
    have hb_pos : 0 < b := lt_trans ha_pos hab
    have hlog_b : 0 ≤ Real.log b := Real.log_nonneg (by linarith [Real.add_one_le_exp 2])
    exact div_nonneg hlog_b (by positivity)
  have hf_anti : AntitoneOn f (Icc a b) :=
    antitoneOn_log_div_rpow_linear ha_e2 ht hc_pos hca hσ
  have h21 := lemma2_1_of_antitone_nonneg hab.le hf_deriv hg_deriv
    hf'_cont.intervalIntegrable hg'_cont.intervalIntegrable hfb_nonneg hf_anti
    (fun x _ ↦ Real.abs_sin_le_one _)
  have hint_eq : (∫ x in a..b, Real.cos (t * Real.log x + c * x) / x ^ (1 + σ) * Real.log x) =
      ∫ x in a..b, f x * g' x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [huIcc] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
    have hlin : c * x + t ≠ 0 := by nlinarith [hx.1]
    exact osc_log_integrand_algebra hx_pos hlin
  rw [hint_eq]
  refine h21.trans_eq ?_
  dsimp [f, c]
  rw [abs_of_nonneg (div_nonneg hlog_a_nn (by positivity)), mul_one]
  ring

private lemma lemma2_2_cos_a_sub {a b t σ : ℝ} {v : ℕ} (ha_e2 : Real.exp 2 ≤ a) (hab : a < b)
    (ht : 0 < t) (ha_t : t / (2 * Real.pi) < a) (hv : 1 ≤ v) (hσ : 0 ≤ σ) :
    |∫ x in a..b, Real.cos (t * Real.log x - 2 * Real.pi * (v : ℝ) * x) /
        x ^ (1 + σ) * Real.log x| ≤
      2 * Real.log a / (a ^ σ * (2 * Real.pi * (v : ℝ) * a - t)) := by
  have ha_pos : 0 < a := lt_of_lt_of_le (Real.exp_pos 2) ha_e2
  set c : ℝ := 2 * Real.pi * (v : ℝ)
  obtain ⟨hc_pos, hca⟩ := mul_two_pi_nat_pos_and_lt ht ha_t hv
  let f : ℝ → ℝ := fun x ↦ -(Real.log x / (x ^ σ * (c * x - t)))
  let f' : ℝ → ℝ := fun x ↦ -(((1 / x) * (x ^ σ * (c * x - t)) -
    Real.log x * (σ * x ^ (σ - 1) * (c * x - t) + x ^ σ * c)) / (x ^ σ * (c * x - t)) ^ 2)
  let g : ℝ → ℝ := fun x ↦ Real.sin (t * Real.log x - c * x)
  let g' : ℝ → ℝ := fun x ↦ Real.cos (t * Real.log x - c * x) * (t / x - c)
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab.le
  have hf_deriv : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x := by
    intro x hx; rw [huIcc] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
    have hlin : 0 < c * x - t := by nlinarith [hx.1]
    have h1 : HasDerivAt (fun u : ℝ ↦ Real.log u / (u ^ σ * (c * u + (-t)))) _ x :=
      hasDerivAt_log_div_rpow_linear hx_pos (by linarith : c * x + (-t) ≠ 0)
    have hf_eq : f = -fun u : ℝ ↦ Real.log u / (u ^ σ * (c * u + (-t))) := by
      ext u; simp [f, sub_eq_add_neg]
    rw [hf_eq]
    refine h1.neg.congr_deriv ?_
    dsimp [f']; ring
  have hg_deriv : ∀ x ∈ uIcc a b, HasDerivAt g (g' x) x := by
    intro x hx; rw [huIcc] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
    have harg : HasDerivAt (fun u : ℝ ↦ t * Real.log u - c * u) (t / x - c) x := by
      have h1 := ((Real.hasDerivAt_log hx_pos.ne').const_mul t).sub ((hasDerivAt_id x).const_mul c)
      refine h1.congr_deriv ?_; simp; ring
    exact (Real.hasDerivAt_sin (t * Real.log x - c * x)).comp x harg
  have hf'_cont : ContinuousOn f' (uIcc a b) := by
    simpa [f', sub_eq_add_neg] using
      (continuousOn_deriv_log_div_rpow_linear (t := -t) ha_pos hab.le
        fun _ hx ↦ by nlinarith [hx.1]).neg
  have hg'_cont : ContinuousOn g' (uIcc a b) := by
    simpa [g', sub_eq_add_neg, neg_mul] using
      continuousOn_trig_mul_lin (c := -c) ha_pos hab.le false
  have hlog_a_nn : 0 ≤ Real.log a := Real.log_nonneg (by linarith [Real.add_one_le_exp 2])
  have hfb_nonpos : f b ≤ 0 := by
    dsimp [f]
    have hb_pos : 0 < b := lt_trans ha_pos hab
    have hlog_b : 0 ≤ Real.log b := Real.log_nonneg (by linarith [Real.add_one_le_exp 2])
    have hlin_b : 0 < c * b - t := by nlinarith
    linarith [div_nonneg hlog_b (by positivity : 0 ≤ b ^ σ * (c * b - t))]
  have hf_mono : MonotoneOn f (Icc a b) := fun x hx y hy hxy ↦
    neg_le_neg (antitoneOn_log_div_rpow_linear_sub ha_e2 ht hc_pos hca hσ hx hy hxy)
  have h21 := lemma2_1_of_monotone_nonpos hab.le hf_deriv hg_deriv
    hf'_cont.intervalIntegrable hg'_cont.intervalIntegrable hfb_nonpos hf_mono
    (fun x _ ↦ Real.abs_sin_le_one _)
  have hint_eq : (∫ x in a..b, Real.cos (t * Real.log x - c * x) / x ^ (1 + σ) * Real.log x) =
      ∫ x in a..b, f x * g' x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [huIcc] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
    have hlin : c * x - t ≠ 0 := by nlinarith [hx.1]
    exact (osc_log_integrand_sub_algebra hx_pos hlin).trans (by dsimp [f, g']; ring)
  rw [hint_eq]
  refine h21.trans_eq ?_
  dsimp [f, c]
  rw [abs_neg, abs_of_nonneg (div_nonneg hlog_a_nn (by positivity)), mul_one]
  ring

private lemma continuousOn_osc_cos_log_kernel {a b t σ c : ℝ} (ha_pos : 0 < a) (hab : a ≤ b) :
    ContinuousOn (fun x : ℝ ↦ Real.cos (t * Real.log x + c * x) / x ^ (1 + σ) * Real.log x)
      (uIcc a b) := by
  intro x hx
  rw [uIcc_of_le hab] at hx
  have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
  have hlog : ContinuousAt Real.log x := Real.continuousAt_log hx_pos.ne'
  have hcos : ContinuousAt (fun u : ℝ ↦ Real.cos (t * Real.log u + c * u)) x :=
    Real.continuous_cos.continuousAt.comp ((continuousAt_const.mul hlog).add (by fun_prop))
  have hpow : ContinuousAt (fun u : ℝ ↦ u ^ (1 + σ)) x :=
    continuousAt_id.rpow_const (Or.inl hx_pos.ne')
  exact ((hcos.div hpow (Real.rpow_pos_of_pos hx_pos _).ne').mul hlog).continuousWithinAt

/-- **Lemma 2.2** (`\label{lemma2.2}`, Eq. `\label{2.2c}`): for `exp 2 ≤ a < b`, `0 < t`,
`t / (2π) < a`, `1 ≤ v`, and `0 ≤ σ`,
`|∫ x in a..b, sin(t log x) sin(2π v x) / x^(1 + σ) * log x| ≤
  8π v a log a / (a^σ (4π^2 v^2 a^2 - t^2))`. -/
theorem lemma2_2c {a b t σ : ℝ} {v : ℕ} (ha_e2 : Real.exp 2 ≤ a) (hab : a < b)
    (ht : 0 < t) (ha_t : t / (2 * Real.pi) < a) (hv : 1 ≤ v) (hσ : 0 ≤ σ) :
    |∫ x in a..b, Real.sin (t * Real.log x) * Real.sin (2 * Real.pi * (v : ℝ) * x) /
        x ^ (1 + σ) * Real.log x| ≤
      8 * Real.pi * (v : ℝ) * a * Real.log a /
        (a ^ σ * (4 * Real.pi ^ 2 * (v : ℝ) ^ 2 * a ^ 2 - t ^ 2)) := by
  have ha_pos : 0 < a := lt_of_lt_of_le (Real.exp_pos 2) ha_e2
  set c : ℝ := 2 * Real.pi * (v : ℝ)
  have hca : t < c * a := (mul_two_pi_nat_pos_and_lt ht ha_t hv).2
  have hint1 : IntervalIntegrable
      (fun x : ℝ ↦ Real.cos (t * Real.log x + c * x) / x ^ (1 + σ) * Real.log x) volume a b :=
    (continuousOn_osc_cos_log_kernel ha_pos hab.le).intervalIntegrable
  have hint2 : IntervalIntegrable
      (fun x : ℝ ↦ Real.cos (t * Real.log x - c * x) / x ^ (1 + σ) * Real.log x) volume a b := by
    simpa [sub_eq_add_neg, neg_mul] using
      (continuousOn_osc_cos_log_kernel (c := -c) ha_pos hab.le).intervalIntegrable
  have hprod : (∫ x in a..b, Real.sin (t * Real.log x) * Real.sin (c * x) /
        x ^ (1 + σ) * Real.log x) =
      (1 / 2 : ℝ) * ((∫ x in a..b, Real.cos (t * Real.log x - c * x) / x ^ (1 + σ) * Real.log x) -
        (∫ x in a..b, Real.cos (t * Real.log x + c * x) / x ^ (1 + σ) * Real.log x)) := by
    rw [← intervalIntegral.integral_sub hint2 hint1, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have htrig : Real.sin (t * Real.log x) * Real.sin (c * x) =
        (1 / 2 : ℝ) * (Real.cos (t * Real.log x - c * x) - Real.cos (t * Real.log x + c * x)) := by
      rw [Real.cos_sub, Real.cos_add]; ring
    rw [htrig]; ring
  rw [hprod, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h1 := lemma2_2_cos_a_sub ha_e2 hab ht ha_t hv hσ
  have h2 := lemma2_2_cos_a_add ha_e2 hab ht ha_t hv hσ
  have hbound : |∫ x in a..b, Real.cos (t * Real.log x - c * x) / x ^ (1 + σ) * Real.log x| +
      |∫ x in a..b, Real.cos (t * Real.log x + c * x) / x ^ (1 + σ) * Real.log x| ≤
      8 * Real.pi * (v : ℝ) * a * Real.log a /
        (a ^ σ * (4 * Real.pi ^ 2 * (v : ℝ) ^ 2 * a ^ 2 - t ^ 2)) :=
    (add_le_add h1 h2).trans_eq (by
      rw [add_comm]
      exact lemma2_2_sum_identity ha_pos ht hca)
  have hrhs_nn : 0 ≤ 8 * Real.pi * (v : ℝ) * a * Real.log a /
      (a ^ σ * (4 * Real.pi ^ 2 * (v : ℝ) ^ 2 * a ^ 2 - t ^ 2)) := by
    have hlog_nn : 0 ≤ Real.log a := Real.log_nonneg (by linarith [Real.add_one_le_exp 2])
    have hden_pos : 0 < a ^ σ * (4 * Real.pi ^ 2 * (v : ℝ) ^ 2 * a ^ 2 - t ^ 2) := by
      refine mul_pos (Real.rpow_pos_of_pos ha_pos σ) ?_
      nlinarith [show 2 * Real.pi * (v : ℝ) * a = c * a by rfl]
    positivity
  linarith [abs_sub (∫ x in a..b, Real.cos (t * Real.log x - c * x) / x ^ (1 + σ) * Real.log x)
    (∫ x in a..b, Real.cos (t * Real.log x + c * x) / x ^ (1 + σ) * Real.log x)]

/-! ### Non-logarithmic oscillatory integral bounds -/

private lemma hasDerivAt_inv_rpow_linear {t c σ x : ℝ} (hx : 0 < x) (hlin : c * x + t ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ 1 / (u ^ σ * (c * u + t)))
      (-(σ * x ^ (σ - 1) * (c * x + t) + x ^ σ * c) / (x ^ σ * (c * x + t)) ^ 2) x := by
  have hd_pow : HasDerivAt (fun u : ℝ ↦ u ^ σ) (σ * x ^ (σ - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hd_lin : HasDerivAt (fun u : ℝ ↦ c * u + t) c x := by
    simpa using ((hasDerivAt_id x).const_mul c).add_const t
  have hden_ne : x ^ σ * (c * x + t) ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos hx σ).ne' hlin
  have hfn_eq : (fun u : ℝ ↦ 1 / (u ^ σ * (c * u + t))) =
      ((fun u : ℝ ↦ u ^ σ) * fun u : ℝ ↦ c * u + t)⁻¹ := by
    ext u; simp [one_div]
  rw [hfn_eq]
  refine ((hd_pow.mul hd_lin).inv hden_ne).congr_deriv ?_
  simp

private lemma continuousOn_deriv_inv_rpow_linear {t c σ a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hlin_pos : ∀ x ∈ Icc a b, 0 < c * x + t) :
    ContinuousOn (fun x : ℝ ↦
      -(σ * x ^ (σ - 1) * (c * x + t) + x ^ σ * c) / (x ^ σ * (c * x + t)) ^ 2) (uIcc a b) := by
  intro x hx; rw [uIcc_of_le hab] at hx
  have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
  have hden : x ^ σ * (c * x + t) ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos hx_pos σ).ne' (hlin_pos x hx).ne'
  have hp1 : ContinuousAt (fun u : ℝ ↦ u ^ σ) x :=
    continuousAt_id.rpow_const (Or.inl hx_pos.ne')
  have hp2 : ContinuousAt (fun u : ℝ ↦ u ^ (σ - 1)) x :=
    continuousAt_id.rpow_const (Or.inl hx_pos.ne')
  have hlin : ContinuousAt (fun u : ℝ ↦ c * u + t) x := by fun_prop
  refine (((((continuousAt_const.mul hp2).mul hlin).add
    (hp1.mul continuousAt_const)).neg).div
    ((hp1.mul hlin).pow 2) (pow_ne_zero 2 hden)).continuousWithinAt

private lemma antitoneOn_inv_rpow_linear {t c σ a b : ℝ} (ha : 0 < a)
    (hc_pos : 0 < c) (hσ : 0 ≤ σ) (hlin_pos : ∀ x ∈ Icc a b, 0 < c * x + t) :
    AntitoneOn (fun x : ℝ ↦ 1 / (x ^ σ * (c * x + t))) (Icc a b) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b) ?_ ?_ ?_
  · intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
    exact (hasDerivAt_inv_rpow_linear hx_pos (hlin_pos x hx).ne').continuousAt.continuousWithinAt
  · intro x hx
    have hx_ic : x ∈ Icc a b := interior_subset hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha hx_ic.1
    exact (hasDerivAt_inv_rpow_linear hx_pos
      (hlin_pos x hx_ic).ne').differentiableAt.differentiableWithinAt
  · intro x hx
    have hx_ic : x ∈ Icc a b := interior_subset hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha hx_ic.1
    have hlin := hlin_pos x hx_ic
    rw [(hasDerivAt_inv_rpow_linear hx_pos hlin.ne').deriv]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    have h1 : 0 ≤ σ * x ^ (σ - 1) * (c * x + t) := by positivity
    have h2 : 0 ≤ x ^ σ * c := by positivity
    linarith

private lemma lemma2_2_nolog_sum_identity {a t σ : ℝ} {v : ℕ} (ha_pos : 0 < a) (ht : 0 < t)
    (hca : t < 2 * Real.pi * (v : ℝ) * a) :
    2 / (a ^ σ * (2 * Real.pi * (v : ℝ) * a + t)) +
        2 / (a ^ σ * (2 * Real.pi * (v : ℝ) * a - t)) =
      8 * Real.pi * (v : ℝ) * a /
        (a ^ σ * (4 * Real.pi ^ 2 * (v : ℝ) ^ 2 * a ^ 2 - t ^ 2)) := by
  set c : ℝ := 2 * Real.pi * (v : ℝ)
  have ha_pow_ne : a ^ σ ≠ 0 := (Real.rpow_pos_of_pos ha_pos σ).ne'
  have h1_ne : c * a + t ≠ 0 := by linarith
  have h2_ne : c * a - t ≠ 0 := by linarith
  have h3_ne : 4 * Real.pi ^ 2 * (v : ℝ) ^ 2 * a ^ 2 - t ^ 2 ≠ 0 := by
    have : 4 * Real.pi ^ 2 * (v : ℝ) ^ 2 * a ^ 2 - t ^ 2 = (c * a + t) * (c * a - t) := by
      dsimp [c]; ring
    rw [this]; exact mul_ne_zero h1_ne h2_ne
  dsimp [c] at h1_ne h2_ne ⊢
  rw [div_add_div _ _ (mul_ne_zero ha_pow_ne h1_ne) (mul_ne_zero ha_pow_ne h2_ne),
    div_eq_div_iff (mul_ne_zero (mul_ne_zero ha_pow_ne h1_ne) (mul_ne_zero ha_pow_ne h2_ne))
      (mul_ne_zero ha_pow_ne h3_ne)]
  ring

private lemma osc_nolog_integrand_algebra {x σ t c trig : ℝ} (hx : 0 < x) (hlin : c * x + t ≠ 0) :
    trig / x ^ (1 + σ) = (1 / (x ^ σ * (c * x + t))) * (trig * (t / x + c)) := by
  have hpow : x ^ (1 + σ) = x * x ^ σ := by rw [Real.rpow_add hx, Real.rpow_one]
  have hlin' : t + x * c ≠ 0 := fun h ↦ hlin (by linarith)
  rw [hpow, add_comm (c * x) t]; field_simp [hx.ne', hlin']

private lemma osc_nolog_integrand_sub_algebra {x σ t c trig : ℝ} (hx : 0 < x)
    (hlin : c * x - t ≠ 0) :
    trig / x ^ (1 + σ) = (1 / (x ^ σ * (c * x - t))) * (trig * (c - t / x)) := by
  have hpow : x ^ (1 + σ) = x * x ^ σ := by rw [Real.rpow_add hx, Real.rpow_one]
  have hlin' : x * c - t ≠ 0 := fun h ↦ hlin (by linarith)
  rw [hpow]; field_simp [hx.ne', hlin, hlin']

private lemma osc_nolog_sin_add {a b t σ : ℝ} {v : ℕ} (ha : 0 < a) (hab : a < b)
    (ht : 0 < t) (ha_t : t / (2 * Real.pi) < a) (hv : 1 ≤ v) (hσ : 0 ≤ σ) :
    |∫ x in a..b, Real.sin (t * Real.log x + 2 * Real.pi * (v : ℝ) * x) / x ^ (1 + σ)| ≤
      2 / (a ^ σ * (2 * Real.pi * (v : ℝ) * a + t)) := by
  set c : ℝ := 2 * Real.pi * (v : ℝ)
  obtain ⟨hc_pos, hca⟩ := mul_two_pi_nat_pos_and_lt ht ha_t hv
  let f : ℝ → ℝ := fun x ↦ -(1 / (x ^ σ * (c * x + t)))
  let f' : ℝ → ℝ := fun x ↦
    -(-(σ * x ^ (σ - 1) * (c * x + t) + x ^ σ * c) / (x ^ σ * (c * x + t)) ^ 2)
  let g : ℝ → ℝ := fun x ↦ Real.cos (t * Real.log x + c * x)
  let g' : ℝ → ℝ := fun x ↦ -Real.sin (t * Real.log x + c * x) * (t / x + c)
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab.le
  have hlin_pos : ∀ x ∈ Icc a b, 0 < c * x + t := fun x hx ↦ by nlinarith [hx.1]
  have hf_deriv : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x := fun x hx ↦ by
    rw [huIcc] at hx
    exact (hasDerivAt_inv_rpow_linear (lt_of_lt_of_le ha hx.1) (hlin_pos x hx).ne').neg
  have hg_deriv : ∀ x ∈ uIcc a b, HasDerivAt g (g' x) x := fun x hx ↦ by
    rw [huIcc] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
    have harg : HasDerivAt (fun u : ℝ ↦ t * Real.log u + c * u) (t / x + c) x := by
      have h1 := ((Real.hasDerivAt_log hx_pos.ne').const_mul t).add ((hasDerivAt_id x).const_mul c)
      refine h1.congr_deriv ?_; simp; ring
    exact (Real.hasDerivAt_cos (t * Real.log x + c * x)).comp x harg
  have hfb_nonpos : f b ≤ 0 := by
    dsimp [f]
    have hb_pos : 0 < b := lt_trans ha hab
    have h1 := hlin_pos b ⟨hab.le, le_rfl⟩
    linarith [show 0 ≤ 1 / (b ^ σ * (c * b + t)) by positivity]
  have h21 := lemma2_1_of_monotone_nonpos hab.le hf_deriv hg_deriv
    (continuousOn_deriv_inv_rpow_linear ha hab.le hlin_pos).intervalIntegrable.neg
    (continuousOn_trig_mul_lin ha hab.le true).intervalIntegrable
    hfb_nonpos
    (fun x hx y hy hxy ↦ neg_le_neg (antitoneOn_inv_rpow_linear ha hc_pos hσ hlin_pos hx hy hxy))
    (fun x _ ↦ Real.abs_cos_le_one _)
  have hint_eq : (∫ x in a..b, Real.sin (t * Real.log x + c * x) / x ^ (1 + σ)) =
      ∫ x in a..b, f x * g' x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [huIcc] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
    have hlin : c * x + t ≠ 0 := (hlin_pos x hx).ne'
    exact (osc_nolog_integrand_algebra hx_pos hlin).trans (by dsimp [f, g']; ring)
  rw [hint_eq]
  refine h21.trans_eq ?_
  dsimp [f, c]
  rw [abs_neg, abs_of_nonneg (by positivity), mul_one]
  ring

private lemma osc_nolog_sin_sub {a b t σ : ℝ} {v : ℕ} (ha : 0 < a) (hab : a < b)
    (ht : 0 < t) (ha_t : t / (2 * Real.pi) < a) (hv : 1 ≤ v) (hσ : 0 ≤ σ) :
    |∫ x in a..b, Real.sin (t * Real.log x - 2 * Real.pi * (v : ℝ) * x) / x ^ (1 + σ)| ≤
      2 / (a ^ σ * (2 * Real.pi * (v : ℝ) * a - t)) := by
  set c : ℝ := 2 * Real.pi * (v : ℝ)
  obtain ⟨hc_pos, hca⟩ := mul_two_pi_nat_pos_and_lt ht ha_t hv
  let f : ℝ → ℝ := fun x ↦ 1 / (x ^ σ * (c * x - t))
  let f' : ℝ → ℝ := fun x ↦
    -(σ * x ^ (σ - 1) * (c * x - t) + x ^ σ * c) / (x ^ σ * (c * x - t)) ^ 2
  let g : ℝ → ℝ := fun x ↦ Real.cos (t * Real.log x - c * x)
  let g' : ℝ → ℝ := fun x ↦ -Real.sin (t * Real.log x - c * x) * (t / x - c)
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab.le
  have hlin_pos : ∀ x ∈ Icc a b, 0 < c * x + (-t) := fun x hx ↦ by nlinarith [hx.1]
  have hf_deriv : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x := fun x hx ↦ by
    rw [huIcc] at hx
    simpa [f, f', sub_eq_add_neg] using
      hasDerivAt_inv_rpow_linear (t := -t) (lt_of_lt_of_le ha hx.1) (hlin_pos x hx).ne'
  have hg_deriv : ∀ x ∈ uIcc a b, HasDerivAt g (g' x) x := fun x hx ↦ by
    rw [huIcc] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
    have harg : HasDerivAt (fun u : ℝ ↦ t * Real.log u - c * u) (t / x - c) x := by
      have h1 := ((Real.hasDerivAt_log hx_pos.ne').const_mul t).sub ((hasDerivAt_id x).const_mul c)
      refine h1.congr_deriv ?_; simp; ring
    exact (Real.hasDerivAt_cos (t * Real.log x - c * x)).comp x harg
  have hfb_nonneg : 0 ≤ f b := by
    dsimp [f]
    have hb_pos : 0 < b := lt_trans ha hab
    have h1 : 0 < c * b - t := by linarith [hlin_pos b ⟨hab.le, le_rfl⟩]
    positivity
  have hf_anti : AntitoneOn f (Icc a b) := by
    simpa [f, sub_eq_add_neg] using antitoneOn_inv_rpow_linear (t := -t) ha hc_pos hσ hlin_pos
  have h21 := lemma2_1_of_antitone_nonneg hab.le hf_deriv hg_deriv
    (by simpa [f', sub_eq_add_neg] using
      (continuousOn_deriv_inv_rpow_linear (t := -t) ha hab.le hlin_pos).intervalIntegrable)
    (by simpa [g', sub_eq_add_neg, neg_mul] using
      (continuousOn_trig_mul_lin (c := -c) ha hab.le true).intervalIntegrable)
    hfb_nonneg hf_anti (fun x _ ↦ Real.abs_cos_le_one _)
  have hint_eq : (∫ x in a..b, Real.sin (t * Real.log x - c * x) / x ^ (1 + σ)) =
      ∫ x in a..b, f x * g' x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [huIcc] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
    have hlin : c * x - t ≠ 0 := by nlinarith [hx.1]
    exact (osc_nolog_integrand_sub_algebra hx_pos hlin).trans (by dsimp [f, g']; ring)
  rw [hint_eq]
  refine h21.trans_eq ?_
  dsimp [f, c]
  have hlin_a : 0 < 2 * Real.pi * (v : ℝ) * a - t := sub_pos.mpr hca
  rw [abs_of_nonneg (by positivity), mul_one]
  ring

private lemma osc_nolog_cos_add {a b t σ : ℝ} {v : ℕ} (ha : 0 < a) (hab : a < b)
    (ht : 0 < t) (ha_t : t / (2 * Real.pi) < a) (hv : 1 ≤ v) (hσ : 0 ≤ σ) :
    |∫ x in a..b, Real.cos (t * Real.log x + 2 * Real.pi * (v : ℝ) * x) / x ^ (1 + σ)| ≤
      2 / (a ^ σ * (2 * Real.pi * (v : ℝ) * a + t)) := by
  set c : ℝ := 2 * Real.pi * (v : ℝ)
  obtain ⟨hc_pos, hca⟩ := mul_two_pi_nat_pos_and_lt ht ha_t hv
  let f : ℝ → ℝ := fun x ↦ 1 / (x ^ σ * (c * x + t))
  let f' : ℝ → ℝ := fun x ↦
    -(σ * x ^ (σ - 1) * (c * x + t) + x ^ σ * c) / (x ^ σ * (c * x + t)) ^ 2
  let g : ℝ → ℝ := fun x ↦ Real.sin (t * Real.log x + c * x)
  let g' : ℝ → ℝ := fun x ↦ Real.cos (t * Real.log x + c * x) * (t / x + c)
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab.le
  have hlin_pos : ∀ x ∈ Icc a b, 0 < c * x + t := fun x hx ↦ by nlinarith [hx.1]
  have hf_deriv : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x := fun x hx ↦ by
    rw [huIcc] at hx
    exact hasDerivAt_inv_rpow_linear (lt_of_lt_of_le ha hx.1) (hlin_pos x hx).ne'
  have hg_deriv : ∀ x ∈ uIcc a b, HasDerivAt g (g' x) x := fun x hx ↦ by
    rw [huIcc] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
    have harg : HasDerivAt (fun u : ℝ ↦ t * Real.log u + c * u) (t / x + c) x := by
      have h1 := ((Real.hasDerivAt_log hx_pos.ne').const_mul t).add ((hasDerivAt_id x).const_mul c)
      refine h1.congr_deriv ?_; simp; ring
    exact (Real.hasDerivAt_sin (t * Real.log x + c * x)).comp x harg
  have hfb_nonneg : 0 ≤ f b := by
    dsimp [f]
    have hb_pos : 0 < b := lt_trans ha hab
    have h1 := hlin_pos b ⟨hab.le, le_rfl⟩
    positivity
  have h21 := lemma2_1_of_antitone_nonneg hab.le hf_deriv hg_deriv
    (continuousOn_deriv_inv_rpow_linear ha hab.le hlin_pos).intervalIntegrable
    (continuousOn_trig_mul_lin ha hab.le false).intervalIntegrable
    hfb_nonneg
    (antitoneOn_inv_rpow_linear ha hc_pos hσ hlin_pos)
    (fun x _ ↦ Real.abs_sin_le_one _)
  have hint_eq : (∫ x in a..b, Real.cos (t * Real.log x + c * x) / x ^ (1 + σ)) =
      ∫ x in a..b, f x * g' x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [huIcc] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
    have hlin : c * x + t ≠ 0 := (hlin_pos x hx).ne'
    exact osc_nolog_integrand_algebra hx_pos hlin
  rw [hint_eq]
  refine h21.trans_eq ?_
  dsimp [f, c]
  rw [abs_of_nonneg (by positivity), mul_one]
  ring

private lemma osc_nolog_cos_sub {a b t σ : ℝ} {v : ℕ} (ha : 0 < a) (hab : a < b)
    (ht : 0 < t) (ha_t : t / (2 * Real.pi) < a) (hv : 1 ≤ v) (hσ : 0 ≤ σ) :
    |∫ x in a..b, Real.cos (t * Real.log x - 2 * Real.pi * (v : ℝ) * x) / x ^ (1 + σ)| ≤
      2 / (a ^ σ * (2 * Real.pi * (v : ℝ) * a - t)) := by
  set c : ℝ := 2 * Real.pi * (v : ℝ)
  obtain ⟨hc_pos, hca⟩ := mul_two_pi_nat_pos_and_lt ht ha_t hv
  let f : ℝ → ℝ := fun x ↦ -(1 / (x ^ σ * (c * x - t)))
  let f' : ℝ → ℝ := fun x ↦
    -(-(σ * x ^ (σ - 1) * (c * x - t) + x ^ σ * c) / (x ^ σ * (c * x - t)) ^ 2)
  let g : ℝ → ℝ := fun x ↦ Real.sin (t * Real.log x - c * x)
  let g' : ℝ → ℝ := fun x ↦ Real.cos (t * Real.log x - c * x) * (t / x - c)
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab.le
  have hlin_pos : ∀ x ∈ Icc a b, 0 < c * x + (-t) := fun x hx ↦ by nlinarith [hx.1]
  have hf_deriv : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x := fun x hx ↦ by
    rw [huIcc] at hx
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 / (u ^ σ * (c * u + (-t)))) _ x :=
      hasDerivAt_inv_rpow_linear (lt_of_lt_of_le ha hx.1) (hlin_pos x hx).ne'
    have hf_eq : f = -fun u : ℝ ↦ 1 / (u ^ σ * (c * u + (-t))) := by
      ext u; simp [f, sub_eq_add_neg]
    rw [hf_eq]
    refine h1.neg.congr_deriv ?_
    dsimp [f']; ring
  have hg_deriv : ∀ x ∈ uIcc a b, HasDerivAt g (g' x) x := fun x hx ↦ by
    rw [huIcc] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
    have harg : HasDerivAt (fun u : ℝ ↦ t * Real.log u - c * u) (t / x - c) x := by
      have h1 := ((Real.hasDerivAt_log hx_pos.ne').const_mul t).sub ((hasDerivAt_id x).const_mul c)
      refine h1.congr_deriv ?_; simp; ring
    exact (Real.hasDerivAt_sin (t * Real.log x - c * x)).comp x harg
  have hfb_nonpos : f b ≤ 0 := by
    dsimp [f]
    have hb_pos : 0 < b := lt_trans ha hab
    have h1 : 0 < c * b - t := by linarith [hlin_pos b ⟨hab.le, le_rfl⟩]
    linarith [show 0 ≤ 1 / (b ^ σ * (c * b - t)) by positivity]
  have hf'_int : IntervalIntegrable f' volume a b := by
    have h1 : IntervalIntegrable _ volume a b :=
      (continuousOn_deriv_inv_rpow_linear (t := -t) (σ := σ)
        ha hab.le hlin_pos).intervalIntegrable.neg
    convert h1 using 1
  have hf_mono : MonotoneOn f (Icc a b) := by
    have h1 := antitoneOn_inv_rpow_linear (t := -t) ha hc_pos hσ hlin_pos
    intro x hx y hy hxy
    have h2 := neg_le_neg (h1 hx hy hxy)
    simpa [f, sub_eq_add_neg] using h2
  have h21 := lemma2_1_of_monotone_nonpos hab.le hf_deriv hg_deriv hf'_int
    (by simpa [g', sub_eq_add_neg, neg_mul] using
      (continuousOn_trig_mul_lin (c := -c) ha hab.le false).intervalIntegrable)
    hfb_nonpos hf_mono (fun x _ ↦ Real.abs_sin_le_one _)
  have hint_eq : (∫ x in a..b, Real.cos (t * Real.log x - c * x) / x ^ (1 + σ)) =
      ∫ x in a..b, f x * g' x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [huIcc] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
    have hlin : c * x - t ≠ 0 := by nlinarith [hx.1]
    exact (osc_nolog_integrand_sub_algebra hx_pos hlin).trans (by dsimp [f, g']; ring)
  rw [hint_eq]
  refine h21.trans_eq ?_
  dsimp [f, c]
  have hlin_a : 0 < 2 * Real.pi * (v : ℝ) * a - t := sub_pos.mpr hca
  rw [abs_neg, abs_of_nonneg (by positivity), mul_one]
  ring

private lemma continuousOn_osc_nolog {a b t σ c : ℝ} (ha : 0 < a) (hab : a ≤ b) (isSin : Bool) :
    ContinuousOn (fun x : ℝ ↦
        (if isSin then Real.sin (t * Real.log x + c * x) else Real.cos (t * Real.log x + c * x)) /
          x ^ (1 + σ)) (uIcc a b) := by
  intro x hx
  rw [uIcc_of_le hab] at hx
  have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
  have hlog : ContinuousAt Real.log x := Real.continuousAt_log hx_pos.ne'
  have hpow : ContinuousAt (fun u : ℝ ↦ u ^ (1 + σ)) x :=
    continuousAt_id.rpow_const (Or.inl hx_pos.ne')
  cases isSin
  · have hcos : ContinuousAt (fun u : ℝ ↦ Real.cos (t * Real.log u + c * u)) x :=
      Real.continuous_cos.continuousAt.comp ((continuousAt_const.mul hlog).add (by fun_prop))
    exact (hcos.div hpow (Real.rpow_pos_of_pos hx_pos _).ne').continuousWithinAt
  · have hsin : ContinuousAt (fun u : ℝ ↦ Real.sin (t * Real.log u + c * u)) x :=
      Real.continuous_sin.continuousAt.comp ((continuousAt_const.mul hlog).add (by fun_prop))
    exact (hsin.div hpow (Real.rpow_pos_of_pos hx_pos _).ne').continuousWithinAt

/-- Non-logarithmic oscillatory integral bound (`riemann-zeta.tex` Eq. `\label{40}`, cosine factor):
`|∫ x in a..b, cos(t log x) sin(2π v x) / x^(1 + σ)| ≤ 8π v a / (a^σ (4π^2 v^2 a^2 - t^2))`. -/
theorem oscillatory_integral_cos_sin_le {a b t σ : ℝ} {v : ℕ} (ha : 0 < a) (hab : a < b)
    (ht : 0 < t) (ha_t : t / (2 * Real.pi) < a) (hv : 1 ≤ v) (hσ : 0 ≤ σ) :
    |∫ x in a..b, Real.cos (t * Real.log x) * Real.sin (2 * Real.pi * (v : ℝ) * x) /
        x ^ (1 + σ)| ≤
      8 * Real.pi * (v : ℝ) * a / (a ^ σ * (4 * Real.pi ^ 2 * (v : ℝ) ^ 2 * a ^ 2 - t ^ 2)) := by
  set c : ℝ := 2 * Real.pi * (v : ℝ)
  have hca : t < c * a := (mul_two_pi_nat_pos_and_lt ht ha_t hv).2
  have hint1 : IntervalIntegrable
      (fun x : ℝ ↦ Real.sin (t * Real.log x + c * x) / x ^ (1 + σ)) volume a b :=
    (continuousOn_osc_nolog ha hab.le true).intervalIntegrable
  have hint2 : IntervalIntegrable
      (fun x : ℝ ↦ Real.sin (t * Real.log x - c * x) / x ^ (1 + σ)) volume a b := by
    simpa [sub_eq_add_neg, neg_mul] using
      (continuousOn_osc_nolog (c := -c) ha hab.le true).intervalIntegrable
  have hprod : (∫ x in a..b, Real.cos (t * Real.log x) * Real.sin (c * x) / x ^ (1 + σ)) =
      (1 / 2 : ℝ) * ((∫ x in a..b, Real.sin (t * Real.log x + c * x) / x ^ (1 + σ)) -
        (∫ x in a..b, Real.sin (t * Real.log x - c * x) / x ^ (1 + σ))) := by
    rw [← intervalIntegral.integral_sub hint1 hint2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have htrig : Real.cos (t * Real.log x) * Real.sin (c * x) =
        (1 / 2 : ℝ) * (Real.sin (t * Real.log x + c * x) - Real.sin (t * Real.log x - c * x)) := by
      rw [Real.sin_add, Real.sin_sub]; ring
    rw [htrig]; ring
  rw [hprod, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h1 := osc_nolog_sin_add ha hab ht ha_t hv hσ
  have h2 := osc_nolog_sin_sub ha hab ht ha_t hv hσ
  have hrhs_nn : 0 ≤ 8 * Real.pi * (v : ℝ) * a /
      (a ^ σ * (4 * Real.pi ^ 2 * (v : ℝ) ^ 2 * a ^ 2 - t ^ 2)) := by
    have hden_pos : 0 < a ^ σ * (4 * Real.pi ^ 2 * (v : ℝ) ^ 2 * a ^ 2 - t ^ 2) := by
      refine mul_pos (Real.rpow_pos_of_pos ha σ) ?_
      nlinarith [show 2 * Real.pi * (v : ℝ) * a = c * a by rfl]
    positivity
  linarith [abs_sub (∫ x in a..b, Real.sin (t * Real.log x + c * x) / x ^ (1 + σ))
    (∫ x in a..b, Real.sin (t * Real.log x - c * x) / x ^ (1 + σ)), add_le_add h1 h2,
    lemma2_2_nolog_sum_identity (σ := σ) ha ht hca]

/-- Non-logarithmic oscillatory integral bound (`riemann-zeta.tex` Eq. `\label{40}`, sine factor):
`|∫ x in a..b, sin(t log x) sin(2π v x) / x^(1 + σ)| ≤ 8π v a / (a^σ (4π^2 v^2 a^2 - t^2))`. -/
theorem oscillatory_integral_sin_sin_le {a b t σ : ℝ} {v : ℕ} (ha : 0 < a) (hab : a < b)
    (ht : 0 < t) (ha_t : t / (2 * Real.pi) < a) (hv : 1 ≤ v) (hσ : 0 ≤ σ) :
    |∫ x in a..b, Real.sin (t * Real.log x) * Real.sin (2 * Real.pi * (v : ℝ) * x) /
        x ^ (1 + σ)| ≤
      8 * Real.pi * (v : ℝ) * a / (a ^ σ * (4 * Real.pi ^ 2 * (v : ℝ) ^ 2 * a ^ 2 - t ^ 2)) := by
  set c : ℝ := 2 * Real.pi * (v : ℝ)
  have hca : t < c * a := (mul_two_pi_nat_pos_and_lt ht ha_t hv).2
  have hint1 : IntervalIntegrable
      (fun x : ℝ ↦ Real.cos (t * Real.log x + c * x) / x ^ (1 + σ)) volume a b :=
    (continuousOn_osc_nolog ha hab.le false).intervalIntegrable
  have hint2 : IntervalIntegrable
      (fun x : ℝ ↦ Real.cos (t * Real.log x - c * x) / x ^ (1 + σ)) volume a b := by
    simpa [sub_eq_add_neg, neg_mul] using
      (continuousOn_osc_nolog (c := -c) ha hab.le false).intervalIntegrable
  have hprod : (∫ x in a..b, Real.sin (t * Real.log x) * Real.sin (c * x) / x ^ (1 + σ)) =
      (1 / 2 : ℝ) * ((∫ x in a..b, Real.cos (t * Real.log x - c * x) / x ^ (1 + σ)) -
        (∫ x in a..b, Real.cos (t * Real.log x + c * x) / x ^ (1 + σ))) := by
    rw [← intervalIntegral.integral_sub hint2 hint1, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have htrig : Real.sin (t * Real.log x) * Real.sin (c * x) =
        (1 / 2 : ℝ) * (Real.cos (t * Real.log x - c * x) - Real.cos (t * Real.log x + c * x)) := by
      rw [Real.cos_sub, Real.cos_add]; ring
    rw [htrig]; ring
  rw [hprod, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h1 := osc_nolog_cos_sub ha hab ht ha_t hv hσ
  have h2 := osc_nolog_cos_add ha hab ht ha_t hv hσ
  have hrhs_nn : 0 ≤ 8 * Real.pi * (v : ℝ) * a /
      (a ^ σ * (4 * Real.pi ^ 2 * (v : ℝ) ^ 2 * a ^ 2 - t ^ 2)) := by
    have hden_pos : 0 < a ^ σ * (4 * Real.pi ^ 2 * (v : ℝ) ^ 2 * a ^ 2 - t ^ 2) := by
      refine mul_pos (Real.rpow_pos_of_pos ha σ) ?_
      nlinarith [show 2 * Real.pi * (v : ℝ) * a = c * a by rfl]
    positivity
  have hsum_eq : 2 / (a ^ σ * (c * a - t)) + 2 / (a ^ σ * (c * a + t)) =
      8 * Real.pi * (v : ℝ) * a / (a ^ σ * (4 * Real.pi ^ 2 * (v : ℝ) ^ 2 * a ^ 2 - t ^ 2)) := by
    rw [add_comm]
    exact lemma2_2_nolog_sum_identity (σ := σ) ha ht hca
  linarith [abs_sub (∫ x in a..b, Real.cos (t * Real.log x - c * x) / x ^ (1 + σ))
    (∫ x in a..b, Real.cos (t * Real.log x + c * x) / x ^ (1 + σ)), add_le_add h1 h2]

/-! ### Sawtooth Fourier series integration -/

private noncomputable def sawtoothAntideriv (x : ℝ) : ℝ :=
  bernoulliFun 2 (Int.fract x) / 2

private lemma sawtoothAntideriv_eq_tsum (x : ℝ) :
    sawtoothAntideriv x =
      ∑' v : ℕ, Real.cos (2 * Real.pi * ((v : ℝ) + 1) * x) /
        (2 * Real.pi ^ 2 * ((v : ℝ) + 1) ^ 2) := by
  have hx : Int.fract x ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  have hsum := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero hx
  simp only [Nat.mul_one, Nat.factorial_two, Nat.cast_two] at hsum
  have hcos_eq : ∀ v : ℕ, Real.cos (2 * Real.pi * (v : ℝ) * Int.fract x) =
      Real.cos (2 * Real.pi * (v : ℝ) * x) := fun v ↦ by
    have hx_eq : x = Int.fract x + (⌊x⌋ : ℝ) := (Int.fract_add_floor x).symm
    conv_rhs => rw [hx_eq]
    have harg : 2 * Real.pi * (v : ℝ) * (Int.fract x + (⌊x⌋ : ℝ)) =
        2 * Real.pi * (v : ℝ) * Int.fract x + ((v * ⌊x⌋ : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    rw [harg, Real.cos_add_int_mul_two_pi]
  have htsum_nat : ∑' n : ℕ, 1 / (n : ℝ) ^ 2 * Real.cos (2 * Real.pi * (n : ℝ) * x) =
      (-1 : ℝ) ^ 2 * (2 * Real.pi) ^ 2 / 2 / 2 * bernoulliFun 2 (Int.fract x) := by
    have h1 := hsum.tsum_eq
    simp_rw [hcos_eq] at h1
    exact h1
  rw [Summable.tsum_eq_zero_add] at htsum_nat
  · simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero,
      zero_mul, zero_add] at htsum_nat
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hdiv : (∑' v : ℕ, 1 / ((v + 1 : ℕ) : ℝ) ^ 2 *
          Real.cos (2 * Real.pi * ((v + 1 : ℕ) : ℝ) * x)) / (2 * Real.pi ^ 2) =
        sawtoothAntideriv x := by
      rw [htsum_nat, sawtoothAntideriv]
      field_simp [hpi_ne]
    rw [← hdiv, ← tsum_div_const]
    refine tsum_congr fun v ↦ ?_
    push_cast
    field_simp [hpi_ne]
  · refine Summable.of_norm_bounded (summable_one_div_nat_pow.mpr one_lt_two) fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

private lemma continuous_sawtoothAntideriv : Continuous sawtoothAntideriv := by
  let term : ℕ → ℝ → ℝ := fun v x ↦
    Real.cos (2 * Real.pi * ((v : ℝ) + 1) * x) / (2 * Real.pi ^ 2 * ((v : ℝ) + 1) ^ 2)
  have hunif : TendstoUniformly (fun N : ℕ ↦ fun x : ℝ ↦ ∑ v ∈ Finset.range N, term v x)
      (fun x : ℝ ↦ ∑' v : ℕ, term v x) atTop := by
    refine tendstoUniformly_tsum_nat (f := term)
      (u := fun v : ℕ ↦ 1 / (2 * Real.pi ^ 2 * ((v : ℝ) + 1) ^ 2)) ?_ (fun v x ↦ ?_)
    · have h1 : Summable (fun n : ℕ ↦ (1 / (2 * Real.pi ^ 2)) * (1 / (n : ℝ) ^ 2)) :=
        (summable_one_div_nat_pow.mpr one_lt_two).mul_left _
      refine ((summable_nat_add_iff 1).mpr h1).congr fun v ↦ ?_
      push_cast; field_simp [Real.pi_ne_zero]
    · dsimp [term]
      rw [abs_div,
        abs_of_pos (by positivity : 0 < 2 * Real.pi ^ 2 * ((v : ℝ) + 1) ^ 2)]
      exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _)
        (by positivity : (0 : ℝ) ≤ 2 * Real.pi ^ 2 * ((v : ℝ) + 1) ^ 2)
  have hfun : sawtoothAntideriv = fun x : ℝ ↦ ∑' v : ℕ, term v x :=
    funext sawtoothAntideriv_eq_tsum
  rw [hfun]
  exact hunif.continuous (Eventually.of_forall fun _ ↦ by dsimp [term]; fun_prop).frequently

private lemma sawtoothAntideriv_eq_fract_poly (x : ℝ) :
    sawtoothAntideriv x = (Int.fract x ^ 2 - Int.fract x) / 2 + 1 / 12 := by
  dsimp [sawtoothAntideriv]
  rw [bernoulliFun_two]
  ring

private lemma sawtooth_ibp_general {a b : ℝ} (hab : a ≤ b) {g g' : ℝ → ℝ}
    (hg_deriv : ∀ x ∈ uIcc a b, HasDerivAt g (g' x) x)
    (hg'_int : IntervalIntegrable g' volume a b) :
    (∫ x in a..b, (x - (⌊x⌋ : ℝ) - 1 / 2) * g x) =
      sawtoothAntideriv b * g b - sawtoothAntideriv a * g a -
        ∫ x in a..b, sawtoothAntideriv x * g' x := by
  let P : ℝ → ℝ := fun x ↦ (Int.fract x ^ 2 - Int.fract x) / 2
  have hP_cont : Continuous P := Int.continuous_fract_sq_sub_fract.div_const 2
  have hP_deriv : ∀ x : ℝ, HasDerivWithinAt P (x - (⌊x⌋ : ℝ) - 1 / 2) (Ioi x) x := fun x ↦ by
    refine ((Int.hasDerivWithinAt_fract_sq_sub_fract x).div_const 2).congr_deriv ?_
    rw [← Int.self_sub_floor]; ring
  have hg_cont : ContinuousOn g (uIcc a b) := fun x hx ↦
    (hg_deriv x hx).continuousAt.continuousWithinAt
  have hu'int : IntervalIntegrable (fun x : ℝ ↦ x - (⌊x⌋ : ℝ) - 1 / 2) volume a b := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 ?_
    refine Measure.integrableOn_of_bounded (M := 1) measure_Icc_lt_top.ne
      ((measurable_id.sub (measurable_from_top.comp Int.measurable_floor)).sub
        measurable_const).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]
  have hibp := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDeriv_right
    hP_cont.continuousOn hg_cont (fun x _ ↦ hP_deriv x)
    (fun x hx ↦ (hg_deriv x (Ioo_subset_Icc_self hx)).hasDerivWithinAt)
    hu'int hg'_int
  have hadd_int : (∫ x in a..b, (x - (⌊x⌋ : ℝ) - 1 / 2) * g x + P x * g' x) =
      (∫ x in a..b, (x - (⌊x⌋ : ℝ) - 1 / 2) * g x) + ∫ x in a..b, P x * g' x :=
    intervalIntegral.integral_add (hu'int.mul_continuousOn hg_cont)
      (hg'_int.continuousOn_mul hP_cont.continuousOn)
  rw [hadd_int] at hibp
  have hP_sub : P b * g b - P a * g a - ∫ x in a..b, P x * g' x =
      sawtoothAntideriv b * g b - sawtoothAntideriv a * g a -
        ∫ x in a..b, sawtoothAntideriv x * g' x := by
    have hconst_int : ∫ x in a..b, (1 / 12 : ℝ) * g' x = (1 / 12 : ℝ) * (g b - g a) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hg'_int]
    have hsplit : (∫ x in a..b, sawtoothAntideriv x * g' x) =
        (∫ x in a..b, P x * g' x) + ∫ x in a..b, (1 / 12 : ℝ) * g' x := by
      rw [← intervalIntegral.integral_add (hg'_int.continuousOn_mul hP_cont.continuousOn)
        (hg'_int.const_mul (1 / 12))]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [sawtoothAntideriv_eq_fract_poly]; dsimp [P]; ring
    rw [hsplit, hconst_int, sawtoothAntideriv_eq_fract_poly, sawtoothAntideriv_eq_fract_poly]
    dsimp [P]; ring
  linarith

private lemma fourier_term_ibp {a b : ℝ} {g g' : ℝ → ℝ}
    (hg_deriv : ∀ x ∈ uIcc a b, HasDerivAt g (g' x) x)
    (hg'_int : IntervalIntegrable g' volume a b) (v : ℕ) :
    -(1 / (Real.pi * ((v : ℝ) + 1))) *
        ∫ x in a..b, Real.sin (2 * Real.pi * ((v : ℝ) + 1) * x) * g x =
      (Real.cos (2 * Real.pi * ((v : ℝ) + 1) * b) / (2 * Real.pi ^ 2 * ((v : ℝ) + 1) ^ 2)) * g b -
      (Real.cos (2 * Real.pi * ((v : ℝ) + 1) * a) / (2 * Real.pi ^ 2 * ((v : ℝ) + 1) ^ 2)) * g a -
      ∫ x in a..b,
        (Real.cos (2 * Real.pi * ((v : ℝ) + 1) * x) / (2 * Real.pi ^ 2 * ((v : ℝ) + 1) ^ 2)) *
          g' x := by
  set m : ℝ := (v : ℝ) + 1
  have hm_pos : 0 < m := by positivity
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  let u : ℝ → ℝ := fun x ↦ -Real.cos (2 * Real.pi * m * x) / (2 * Real.pi * m)
  let u' : ℝ → ℝ := fun x ↦ Real.sin (2 * Real.pi * m * x)
  have hu_deriv : ∀ x ∈ uIcc a b, HasDerivAt u (u' x) x := fun x _ ↦ by
    have hd1 : HasDerivAt (fun y : ℝ ↦ 2 * Real.pi * m * y) (2 * Real.pi * m) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * Real.pi * m)
    have hd2 := ((Real.hasDerivAt_cos (2 * Real.pi * m * x)).comp x hd1).neg.div_const
      (2 * Real.pi * m)
    refine hd2.congr_deriv ?_
    dsimp [u']; field_simp [hpi_ne, hm_pos.ne']
  have hg_cont : ContinuousOn g (uIcc a b) := fun x hx ↦
    (hg_deriv x hx).continuousAt.continuousWithinAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (fun x hx ↦ (hu_deriv x hx).continuousAt.continuousWithinAt) hg_cont
    (fun x hx ↦ hu_deriv x (Ioo_subset_Icc_self hx))
    (fun x hx ↦ hg_deriv x (Ioo_subset_Icc_self hx))
    (Continuous.intervalIntegrable (by dsimp [u']; fun_prop) a b) hg'_int
  have hscale_int : (∫ x in a..b, u x * g' x) =
      -(1 / (2 * Real.pi * m)) * ∫ x in a..b, Real.cos (2 * Real.pi * m * x) * g' x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    dsimp [u]; ring
  have hscale_rhs : (∫ x in a..b,
        (Real.cos (2 * Real.pi * m * x) / (2 * Real.pi ^ 2 * m ^ 2)) * g' x) =
      (1 / (2 * Real.pi ^ 2 * m ^ 2)) * ∫ x in a..b, Real.cos (2 * Real.pi * m * x) * g' x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    ring
  rw [show (∫ x in a..b, Real.sin (2 * Real.pi * m * x) * g x) = ∫ x in a..b, u' x * g x from rfl]
  have hibp' : (∫ x in a..b, u' x * g x) =
      u b * g b - u a * g a - ∫ x in a..b, u x * g' x := by linarith
  rw [hibp', hscale_int, hscale_rhs]
  dsimp [u]
  field_simp [hpi_ne, hm_pos.ne']
  ring

/-- **Sawtooth Fourier series integration** (`riemann-zeta.tex` Eqs. `\label{40}`–`\label{41}`,
lines 264–316): for `a ≤ b` and any `C¹` function `g` on `[a, b]` with integrable derivative `g'`,
`∫ x in a..b, (x - ⌊x⌋ - 1/2) * g x =`
`∑' v : ℕ, -(1 / (π * (v + 1))) * ∫ x in a..b, sin(2π (v + 1) x) * g x`. -/
theorem sawtooth_fourier_integral_eq {a b : ℝ} (hab : a ≤ b) {g g' : ℝ → ℝ}
    (hg_deriv : ∀ x ∈ uIcc a b, HasDerivAt g (g' x) x)
    (hg'_int : IntervalIntegrable g' volume a b) :
    (∫ x in a..b, (x - (⌊x⌋ : ℝ) - 1 / 2) * g x) =
      ∑' v : ℕ, -(1 / (Real.pi * ((v : ℝ) + 1))) *
        ∫ x in a..b, Real.sin (2 * Real.pi * ((v : ℝ) + 1) * x) * g x := by
  let term : ℕ → ℝ → ℝ := fun v x ↦
    Real.cos (2 * Real.pi * ((v : ℝ) + 1) * x) / (2 * Real.pi ^ 2 * ((v : ℝ) + 1) ^ 2)
  have hsum_coeff : Summable (fun v : ℕ ↦ 1 / (2 * Real.pi ^ 2 * ((v : ℝ) + 1) ^ 2)) := by
    have h1 : Summable (fun n : ℕ ↦ (1 / (2 * Real.pi ^ 2)) * (1 / (n : ℝ) ^ 2)) :=
      (summable_one_div_nat_pow.mpr one_lt_two).mul_left _
    refine ((summable_nat_add_iff 1).mpr h1).congr fun v ↦ ?_
    push_cast; field_simp [Real.pi_ne_zero]
  set C : ℝ := ∑' v : ℕ, 1 / (2 * Real.pi ^ 2 * ((v : ℝ) + 1) ^ 2)
  have hsum_pt : ∀ x : ℝ, HasSum (fun v : ℕ ↦ term v x) (sawtoothAntideriv x) := by
    intro x
    rw [sawtoothAntideriv_eq_tsum]
    refine Summable.hasSum ?_
    refine Summable.of_norm_bounded hsum_coeff fun v ↦ ?_
    dsimp [term]
    rw [abs_div,
      abs_of_pos (by positivity : 0 < 2 * Real.pi ^ 2 * ((v : ℝ) + 1) ^ 2)]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _)
      (by positivity : (0 : ℝ) ≤ 2 * Real.pi ^ 2 * ((v : ℝ) + 1) ^ 2)
  have hsum_b : HasSum (fun v : ℕ ↦ term v b * g b) (sawtoothAntideriv b * g b) :=
    (hsum_pt b).mul_right (g b)
  have hsum_a : HasSum (fun v : ℕ ↦ term v a * g a) (sawtoothAntideriv a * g a) :=
    (hsum_pt a).mul_right (g a)
  have hsum_int_summable : Summable (fun v : ℕ ↦ ∫ x in a..b, term v x * g' x) := by
    refine Summable.of_norm_bounded
      (hsum_coeff.mul_right (∫ x in a..b, ‖g' x‖)) fun v ↦ ?_
    have hint_le : ‖∫ x in a..b, term v x * g' x‖ ≤
        ∫ x in a..b, (1 / (2 * Real.pi ^ 2 * ((v : ℝ) + 1) ^ 2)) * ‖g' x‖ :=
      intervalIntegral.norm_integral_le_of_norm_le hab
        (Eventually.of_forall fun x _ ↦ ?_) (hg'_int.norm.const_mul _)
    · exact hint_le.trans_eq (by rw [intervalIntegral.integral_const_mul, mul_comm])
    · dsimp [term]
      rw [abs_mul, abs_div,
        abs_of_pos (by positivity : 0 < 2 * Real.pi ^ 2 * ((v : ℝ) + 1) ^ 2)]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (Real.abs_cos_le_one _)
          (by positivity : (0 : ℝ) ≤ 2 * Real.pi ^ 2 * ((v : ℝ) + 1) ^ 2)) (abs_nonneg _)
  have hsum_int : HasSum (fun v : ℕ ↦ ∫ x in a..b, term v x * g' x)
      (∫ x in a..b, sawtoothAntideriv x * g' x) := by
    rw [hsum_int_summable.hasSum_iff_tendsto_nat]
    have hfin : ∀ N : ℕ, (∑ v ∈ Finset.range N, ∫ x in a..b, term v x * g' x) =
        ∫ x in a..b, (∑ v ∈ Finset.range N, term v x) * g' x := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih, ← intervalIntegral.integral_add
          (hg'_int.continuousOn_mul (by
            have hc : Continuous (fun x : ℝ ↦ ∑ v ∈ Finset.range N, term v x) := by
              dsimp [term]; fun_prop
            exact hc.continuousOn))
          (hg'_int.continuousOn_mul (by dsimp [term]; fun_prop))]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        rw [Finset.sum_range_succ]; ring
    simp_rw [hfin]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ C * ‖g' x‖) ?_ ?_ (hg'_int.norm.const_mul C) ?_
    · refine Eventually.of_forall fun N ↦ ?_
      rw [uIoc_of_le hab]
      exact ((Continuous.aestronglyMeasurable (by dsimp [term]; fun_prop)).mul
        hg'_int.aestronglyMeasurable)
    · refine Eventually.of_forall fun N ↦ Eventually.of_forall fun x _ ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have habs : |∑ v ∈ Finset.range N, term v x| ≤
          ∑ v ∈ Finset.range N, 1 / (2 * Real.pi ^ 2 * ((v : ℝ) + 1) ^ 2) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ ↦ ?_)
        dsimp [term]
        rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi ^ 2 * ((v : ℝ) + 1) ^ 2)]
        exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _)
          (by positivity : (0 : ℝ) ≤ 2 * Real.pi ^ 2 * ((v : ℝ) + 1) ^ 2)
      exact habs.trans (hsum_coeff.sum_le_tsum (Finset.range N) (fun _ _ ↦ by positivity))
    · refine Eventually.of_forall fun x _ ↦ ?_
      exact ((hsum_pt x).tendsto_sum_nat).mul_const (g' x)
  have htotal : HasSum
      (fun v : ℕ ↦ -(1 / (Real.pi * ((v : ℝ) + 1))) *
        ∫ x in a..b, Real.sin (2 * Real.pi * ((v : ℝ) + 1) * x) * g x)
      (sawtoothAntideriv b * g b - sawtoothAntideriv a * g a -
        ∫ x in a..b, sawtoothAntideriv x * g' x) := by
    have hcomb := (hsum_b.sub hsum_a).sub hsum_int
    refine hcomb.congr_fun fun v ↦ ?_
    dsimp [term]
    exact fourier_term_ibp hg_deriv hg'_int v
  rw [sawtooth_ibp_general hab hg_deriv hg'_int, htotal.tsum_eq]

end Papers.arxiv_2510_02041
