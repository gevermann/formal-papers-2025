module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Siebor and Svetlana Tlupova,
   "Localized evaluation and fast summation in the extrapolated regularization method for
   integrals in Stokes flow", arXiv:2507.00156 (v1), https://arxiv.org/abs/2507.00156v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2507_00156.StokesRegularization
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Regularization Smoothing Factors $s_1, s_2, s_3$ and $s_1^\sharp, s_2^\sharp, s_3^\sharp$

This module formalizes the standard third-order smoothing factors $s_1, s_2, s_3$, their smooth
radial quotients `smoothRadial1`, `smoothRadial2`, `smoothRadial3` extended across $r = 0$ by their
exact analytical limits, the regularized Stokeslet and split stresslet kernels $S_{ij}^\delta$ and
$T_{ijk}^\delta$ with joint continuity across the diagonal $y = x$, the regularized layer
potentials $u^\delta$ and $v^\delta$, and the fifth-order on-surface modified smoothing factors
$s_1^\sharp, s_2^\sharp, s_3^\sharp$ with their smooth radial quotients `sharpRadial1`,
`sharpRadial2`, `sharpRadial3`, diagonal-continuous kernels, and five vanishing radial moments on
$(0, \infty)$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_00156.smoothS1`, `Papers.arxiv_2507_00156.smoothS2`,
  `Papers.arxiv_2507_00156.smoothS3`, `Papers.arxiv_2507_00156.smoothRadial1`,
  `Papers.arxiv_2507_00156.smoothRadial2`, `Papers.arxiv_2507_00156.smoothRadial3`,
  `Papers.arxiv_2507_00156.regStokesletKernel`, `Papers.arxiv_2507_00156.regStressletKernel`,
  `Papers.arxiv_2507_00156.regStokesSingleLayer`,
  `Papers.arxiv_2507_00156.regStokesDoubleLayer`: smoothing factors $s_1, s_2, s_3$, smooth
  radial quotients continuous across $r = 0$, regularized kernels continuous across $y = x$, layer
  integrals, and $\delta \to 0^+$ off-diagonal convergence.
* `Papers.arxiv_2507_00156.sharpSmoothS1`, `Papers.arxiv_2507_00156.sharpSmoothS2`,
  `Papers.arxiv_2507_00156.sharpSmoothS3`, `Papers.arxiv_2507_00156.sharpRadial1`,
  `Papers.arxiv_2507_00156.sharpRadial2`, `Papers.arxiv_2507_00156.sharpRadial3`,
  `Papers.arxiv_2507_00156.sharpRegStokesletKernel`,
  `Papers.arxiv_2507_00156.sharpRegStressletKernel`,
  `Papers.arxiv_2507_00156.integral_Ioi_one_sub_sharpSmoothS1`,
  `Papers.arxiv_2507_00156.integral_Ioi_sq_mul_one_sub_sharpSmoothS1`,
  `Papers.arxiv_2507_00156.integral_Ioi_one_sub_sharpSmoothS2`,
  `Papers.arxiv_2507_00156.integral_Ioi_sq_mul_one_sub_sharpSmoothS2`,
  `Papers.arxiv_2507_00156.integral_Ioi_sq_mul_one_sub_sharpSmoothS3`: fifth-order on-surface
  smoothing factors $s_1^\sharp, s_2^\sharp, s_3^\sharp$, smooth radial quotients,
  diagonal-continuous kernels, and all five vanishing radial moment identities.

## Source correspondence

* `\label{Stokes_SL2}`, `\label{s3}` — `smoothS1`, `smoothS2`, `smoothS3`, `smoothRadial1`,
  `smoothRadial2`, `smoothRadial3`, `regStokesletKernel`, `regStressletKernel`,
  `regStokesSingleLayer`, `regStokesDoubleLayer`.
* `\label{subsec:eval_surf}` — `sharpSmoothS1`, `sharpSmoothS2`, `sharpSmoothS3`, `sharpRadial1`,
  `sharpRadial2`, `sharpRadial3`, `sharpRegStokesletKernel`, `sharpRegStressletKernel`, and the
  five vanishing moment theorems.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_00156

open Filter MeasureTheory Set Topology

/-! ### Section 4: Standard smoothing factors $s_1, s_2, s_3$ and regularized kernels -/

/-- Standard first-order smoothing factor $s_1(r) = \mathrm{erf}(r)$. -/
def smoothS1 (r : ℝ) : ℝ := TauCeti.Real.erf r

/-- Standard second-order smoothing factor
$s_2(r) = \mathrm{erf}(r) - \frac{2}{\sqrt{\pi}} r e^{-r^2}$. -/
def smoothS2 (r : ℝ) : ℝ :=
  TauCeti.Real.erf r - (2 / Real.sqrt Real.pi) * r * Real.exp (-r ^ 2)

/-- Standard third-order smoothing factor
$s_3(r) = \mathrm{erf}(r) - \frac{2}{\sqrt{\pi}} \left(r + \frac{2}{3} r^3\right) e^{-r^2}$. -/
def smoothS3 (r : ℝ) : ℝ :=
  TauCeti.Real.erf r - (2 / Real.sqrt Real.pi) * (r + (2 / 3 : ℝ) * r ^ 3) * Real.exp (-r ^ 2)

theorem smoothS1_def (r : ℝ) : smoothS1 r = TauCeti.Real.erf r := by rw [smoothS1]

theorem smoothS2_def (r : ℝ) :
    smoothS2 r = TauCeti.Real.erf r - (2 / Real.sqrt Real.pi) * r * Real.exp (-r ^ 2) := by
  rw [smoothS2]

theorem smoothS3_def (r : ℝ) :
    smoothS3 r = TauCeti.Real.erf r -
      (2 / Real.sqrt Real.pi) * (r + (2 / 3 : ℝ) * r ^ 3) * Real.exp (-r ^ 2) := by
  rw [smoothS3]

@[simp, grind =] theorem smoothS1_zero : smoothS1 0 = 0 := by simp [smoothS1_def]
@[simp, grind =] theorem smoothS2_zero : smoothS2 0 = 0 := by simp [smoothS2_def]
@[simp, grind =] theorem smoothS3_zero : smoothS3 0 = 0 := by simp [smoothS3_def]

@[simp] theorem smoothS1_neg (r : ℝ) : smoothS1 (-r) = -smoothS1 r := by simp [smoothS1_def]

@[simp] theorem smoothS2_neg (r : ℝ) : smoothS2 (-r) = -smoothS2 r := by
  simp only [smoothS2_def, TauCeti.Real.erf_neg, neg_sq]; ring

@[simp] theorem smoothS3_neg (r : ℝ) : smoothS3 (-r) = -smoothS3 r := by
  simp only [smoothS3_def, TauCeti.Real.erf_neg, neg_sq]; ring

/-- Derivative formula $s_1'(r) = \frac{2}{\sqrt{\pi}} e^{-r^2}$. -/
theorem hasDerivAt_smoothS1 (r : ℝ) :
    HasDerivAt smoothS1 ((2 / Real.sqrt Real.pi) * Real.exp (-r ^ 2)) r := by
  simpa [show smoothS1 = TauCeti.Real.erf from funext smoothS1_def] using
    TauCeti.Real.hasDerivAt_erf r

/-- Derivative formula $s_2'(r) = \frac{4}{\sqrt{\pi}} r^2 e^{-r^2}$. -/
theorem hasDerivAt_smoothS2 (r : ℝ) :
    HasDerivAt smoothS2 ((4 / Real.sqrt Real.pi) * r ^ 2 * Real.exp (-r ^ 2)) r := by
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2)) (-2 * r * Real.exp (-r ^ 2)) r := by
    simpa [mul_comm] using ((hasDerivAt_pow 2 r).neg).exp
  have hp := ((hasDerivAt_id' r).const_mul (2 / Real.sqrt Real.pi)).mul hexp
  refine ((TauCeti.Real.hasDerivAt_erf r).fun_sub hp).congr_deriv ?_; ring

/-- Derivative formula $s_3'(r) = \frac{8}{3\sqrt{\pi}} r^4 e^{-r^2}$. -/
theorem hasDerivAt_smoothS3 (r : ℝ) :
    HasDerivAt smoothS3 ((8 / (3 * Real.sqrt Real.pi)) * r ^ 4 * Real.exp (-r ^ 2)) r := by
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2)) (-2 * r * Real.exp (-r ^ 2)) r := by
    simpa [mul_comm] using ((hasDerivAt_pow 2 r).neg).exp
  have hpoly : HasDerivAt (fun t : ℝ ↦ t + (2 / 3 : ℝ) * t ^ 3) (1 + 2 * r ^ 2) r :=
    ((hasDerivAt_id' r).fun_add ((hasDerivAt_pow 3 r).const_mul (2 / 3 : ℝ))).congr_deriv (by ring)
  have hp := (hpoly.const_mul (2 / Real.sqrt Real.pi)).mul hexp
  refine ((TauCeti.Real.hasDerivAt_erf r).fun_sub hp).congr_deriv ?_; ring

private lemma strictMono_of_odd_nonneg_deriv_pos {f f' : ℝ → ℝ}
    (hodd : ∀ r, f (-r) = -f r) (hderiv : ∀ r, HasDerivAt f (f' r) r)
    (hf'_pos : ∀ r, 0 < r → 0 < f' r) : StrictMono f := by
  have h0_eq := hodd 0
  rw [neg_zero] at h0_eq
  have h0 : f 0 = 0 := by linarith
  have hmono_nonneg : StrictMonoOn f (Ici 0) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
      (fun r _ ↦ (hderiv r).continuousAt.continuousWithinAt)
      (fun r _ ↦ (hderiv r).hasDerivWithinAt)
      (fun r hr ↦ hf'_pos r (by simpa using hr))
  intro a b hab
  rcases le_or_gt 0 a with ha | ha
  · exact hmono_nonneg ha (ha.trans hab.le) hab
  · rcases le_or_gt b 0 with hb | hb
    · have hlt := hmono_nonneg (neg_nonneg.mpr hb) (neg_nonneg.mpr ha.le) (neg_lt_neg hab)
      rw [hodd, hodd] at hlt; linarith
    · have h1 : f a < f 0 := by
        have hlt := hmono_nonneg (le_refl (0 : ℝ)) (neg_nonneg.mpr ha.le) (neg_pos.mpr ha)
        rw [hodd, h0] at hlt; linarith
      exact h1.trans (hmono_nonneg (le_refl (0 : ℝ)) hb.le hb)

/-- Strict monotonicity of the first-order smoothing factor $s_1$ on $\mathbb{R}$. -/
theorem strictMono_smoothS1 : StrictMono smoothS1 := by
  simpa [show smoothS1 = TauCeti.Real.erf from funext smoothS1_def] using
    TauCeti.Real.strictMono_erf

/-- Strict monotonicity of the second-order smoothing factor $s_2$ on $\mathbb{R}$. -/
theorem strictMono_smoothS2 : StrictMono smoothS2 :=
  strictMono_of_odd_nonneg_deriv_pos smoothS2_neg hasDerivAt_smoothS2 fun _ _ ↦ by positivity

/-- Strict monotonicity of the third-order smoothing factor $s_3$ on $\mathbb{R}$. -/
theorem strictMono_smoothS3 : StrictMono smoothS3 :=
  strictMono_of_odd_nonneg_deriv_pos smoothS3_neg hasDerivAt_smoothS3 fun _ _ ↦ by positivity

private lemma tendsto_pow_mul_exp_neg_sq_atTop (k : ℕ) :
    Tendsto (fun r : ℝ ↦ r ^ k * Real.exp (-r ^ 2)) atTop (𝓝 0) := by
  have ho := rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg one_pos (k : ℝ)
  have h1 : Tendsto (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  refine (ho.tendsto_zero_of_tendsto h1).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r _; simp [Real.rpow_natCast]

/-- Far-field limit $\lim_{r \to +\infty} s_1(r) = 1$. -/
theorem tendsto_smoothS1_atTop : Tendsto smoothS1 atTop (𝓝 1) := by
  simpa [show smoothS1 = TauCeti.Real.erf from funext smoothS1_def] using
    TauCeti.Real.tendsto_erf_atTop

/-- Far-field limit $\lim_{r \to +\infty} s_2(r) = 1$. -/
theorem tendsto_smoothS2_atTop : Tendsto smoothS2 atTop (𝓝 1) := by
  have h : Tendsto (fun r : ℝ ↦ TauCeti.Real.erf r -
      (2 / Real.sqrt Real.pi) * (r ^ 1 * Real.exp (-r ^ 2))) atTop (𝓝 1) := by
    simpa using TauCeti.Real.tendsto_erf_atTop.sub
      ((tendsto_pow_mul_exp_neg_sq_atTop 1).const_mul (2 / Real.sqrt Real.pi))
  exact h.congr fun r ↦ by simp only [smoothS2_def, pow_one]; ring

/-- Far-field limit $\lim_{r \to +\infty} s_3(r) = 1$. -/
theorem tendsto_smoothS3_atTop : Tendsto smoothS3 atTop (𝓝 1) := by
  have hsum : Tendsto (fun r : ℝ ↦
      (r ^ 1 * Real.exp (-r ^ 2)) + (2 / 3 : ℝ) * (r ^ 3 * Real.exp (-r ^ 2))) atTop (𝓝 0) := by
    simpa using (tendsto_pow_mul_exp_neg_sq_atTop 1).add
      ((tendsto_pow_mul_exp_neg_sq_atTop 3).const_mul (2 / 3 : ℝ))
  have h : Tendsto (fun r : ℝ ↦ TauCeti.Real.erf r - (2 / Real.sqrt Real.pi) *
      (r ^ 1 * Real.exp (-r ^ 2) + (2 / 3 : ℝ) * (r ^ 3 * Real.exp (-r ^ 2)))) atTop (𝓝 1) := by
    simpa using TauCeti.Real.tendsto_erf_atTop.sub (hsum.const_mul (2 / Real.sqrt Real.pi))
  exact h.congr fun r ↦ by simp only [smoothS3_def, pow_one]; ring

/-- Strict positivity $0 < s_1(r)$ for $r > 0$. -/
theorem smoothS1_pos {r : ℝ} (hr : 0 < r) : 0 < smoothS1 r :=
  smoothS1_zero ▸ strictMono_smoothS1 hr

/-- Strict upper bound $s_1(r) < 1$ for all $r \in \mathbb{R}$. -/
theorem smoothS1_lt_one (r : ℝ) : smoothS1 r < 1 := TauCeti.Real.erf_lt_one r

/-- Strict positivity $0 < s_2(r)$ for $r > 0$. -/
theorem smoothS2_pos {r : ℝ} (hr : 0 < r) : 0 < smoothS2 r :=
  smoothS2_zero ▸ strictMono_smoothS2 hr

/-- Strict upper bound $s_2(r) < 1$ for all $r \in \mathbb{R}$. -/
theorem smoothS2_lt_one (r : ℝ) : smoothS2 r < 1 := by
  have hle : ∀ x : ℝ, smoothS2 x ≤ 1 := fun x ↦ ge_of_tendsto tendsto_smoothS2_atTop
    (eventually_atTop.mpr ⟨x, fun _ hy ↦ strictMono_smoothS2.monotone hy⟩)
  exact (strictMono_smoothS2 (lt_add_one r)).trans_le (hle (r + 1))

/-- Strict positivity $0 < s_3(r)$ for $r > 0$. -/
theorem smoothS3_pos {r : ℝ} (hr : 0 < r) : 0 < smoothS3 r :=
  smoothS3_zero ▸ strictMono_smoothS3 hr

/-- Strict upper bound $s_3(r) < 1$ for all $r \in \mathbb{R}$. -/
theorem smoothS3_lt_one (r : ℝ) : smoothS3 r < 1 := by
  have hle : ∀ x : ℝ, smoothS3 x ≤ 1 := fun x ↦ ge_of_tendsto tendsto_smoothS3_atTop
    (eventually_atTop.mpr ⟨x, fun _ hy ↦ strictMono_smoothS3.monotone hy⟩)
  exact (strictMono_smoothS3 (lt_add_one r)).trans_le (hle (r + 1))

/-- Radial derivative ladder relating $s_1(r) / r$ and $-s_2(r) / r^2$ away from $r = 0$. -/
theorem hasDerivAt_smoothS1_div {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ smoothS1 t / t) (-smoothS2 r / r ^ 2) r := by
  refine ((hasDerivAt_smoothS1 r).div (hasDerivAt_id' r) hr).congr_deriv ?_
  rw [smoothS2_def, smoothS1_def]; field_simp; ring

/-- Radial derivative ladder relating $s_2(r) / r^3$ and $-3 s_3(r) / r^4$ away from $r = 0$. -/
theorem hasDerivAt_smoothS2_div_pow_three {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ smoothS2 t / t ^ 3) (-3 * smoothS3 r / r ^ 4) r := by
  refine ((hasDerivAt_smoothS2 r).div (hasDerivAt_pow 3 r) (pow_ne_zero 3 hr)).congr_deriv ?_
  rw [smoothS2_def, smoothS3_def]; field_simp; ring

private lemma continuous_radialQuotient (f g : ℝ → ℝ) (k : ℕ) (hf0 : f 0 = 0)
    (hderiv : ∀ t, HasDerivAt f (t ^ k * g t) t) (hg : Continuous g)
    {δ : ℝ} (hδ : 0 < δ) {c₀ : ℝ}
    (hc₀ : c₀ = g 0 / (((k : ℝ) + 1) * δ ^ (k + 1))) :
    Continuous (fun r : ℝ ↦ if r = 0 then c₀ else f (r / δ) / r ^ (k + 1)) := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun s ↦ (hderiv s).continuousAt
  let q : ℝ → ℝ := fun t ↦ if t = 0 then g 0 / ((k : ℝ) + 1) else f t / t ^ (k + 1)
  have hq : Continuous q := by
    rw [continuous_iff_continuousAt]
    intro t
    rcases eq_or_ne t 0 with rfl | ht
    · rw [continuousAt_iff_punctured_nhds]
      simp only [q, ↓reduceIte]
      have hpow_deriv : ∀ s : ℝ,
          HasDerivAt (fun x : ℝ ↦ x ^ (k + 1)) (((k : ℝ) + 1) * s ^ k) s := fun s ↦ by
        simpa [Nat.add_sub_cancel] using hasDerivAt_pow (k + 1) s
      have hlim_div : Tendsto (fun s : ℝ ↦ (s ^ k * g s) / (((k : ℝ) + 1) * s ^ k))
          (𝓝[≠] 0) (𝓝 (g 0 / ((k : ℝ) + 1))) := by
        refine ((hg.div_const ((k : ℝ) + 1)).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
        have hsk : s ^ k ≠ 0 := pow_ne_zero k hs
        field_simp
      have hf_lim : Tendsto f (𝓝[≠] 0) (𝓝 0) := by
        simpa [hf0] using (hf_cont.tendsto 0).mono_left nhdsWithin_le_nhds
      have hp_lim : Tendsto (fun x : ℝ ↦ x ^ (k + 1)) (𝓝[≠] 0) (𝓝 0) := by
        simpa using ((continuous_pow (k + 1)).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      have hlhop : Tendsto (fun s : ℝ ↦ f s / s ^ (k + 1)) (𝓝[≠] 0)
          (𝓝 (g 0 / ((k : ℝ) + 1))) :=
        HasDerivAt.lhopital_zero_nhdsNE
          (Eventually.of_forall hderiv)
          (Eventually.of_forall hpow_deriv)
          (by
            filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
            exact mul_ne_zero (by positivity) (pow_ne_zero k hs))
          hf_lim hp_lim hlim_div
      refine hlhop.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
      simp [hs]
    · refine (hf_cont.continuousAt.div (continuous_pow (k + 1)).continuousAt
        (pow_ne_zero (k + 1) ht)).congr_of_eventuallyEq ?_
      filter_upwards [compl_singleton_mem_nhds ht] with s (hs : s ≠ 0)
      simp [q, hs]
  have hcomp : Continuous (fun r : ℝ ↦ q (r / δ) / δ ^ (k + 1)) :=
    (hq.comp (continuous_id.div_const δ)).div_const (δ ^ (k + 1))
  refine hcomp.congr fun r ↦ ?_
  rcases eq_or_ne r 0 with rfl | hr
  · simp [q, hc₀, div_div]
  · have hrδ : r / δ ≠ 0 := div_ne_zero hr hδ.ne'
    have hδ0 : δ ≠ 0 := hδ.ne'
    simp only [q, hr, hrδ, ↓reduceIte, div_pow]
    field_simp

/-- Smooth radial quotient $s_1(r / \delta) / r$ extended across $r = 0$ by its analytical limit
$\frac{2}{\delta \sqrt{\pi}}$. -/
def smoothRadial1 (δ r : ℝ) : ℝ :=
  if r = 0 then 2 / (δ * Real.sqrt Real.pi) else smoothS1 (r / δ) / r

/-- Smooth radial quotient $s_2(r / \delta) / r^3$ extended across $r = 0$ by its analytical limit
$\frac{4}{3 \delta^3 \sqrt{\pi}}$. -/
def smoothRadial2 (δ r : ℝ) : ℝ :=
  if r = 0 then 4 / (3 * δ ^ 3 * Real.sqrt Real.pi) else smoothS2 (r / δ) / r ^ 3

/-- Smooth radial quotient $s_3(r / \delta) / r^5$ extended across $r = 0$ by its analytical limit
$\frac{8}{15 \delta^5 \sqrt{\pi}}$. -/
def smoothRadial3 (δ r : ℝ) : ℝ :=
  if r = 0 then 8 / (15 * δ ^ 5 * Real.sqrt Real.pi) else smoothS3 (r / δ) / r ^ 5

theorem smoothRadial1_def (δ r : ℝ) :
    smoothRadial1 δ r =
      if r = 0 then 2 / (δ * Real.sqrt Real.pi) else smoothS1 (r / δ) / r := by
  rw [smoothRadial1]

theorem smoothRadial2_def (δ r : ℝ) :
    smoothRadial2 δ r =
      if r = 0 then 4 / (3 * δ ^ 3 * Real.sqrt Real.pi) else smoothS2 (r / δ) / r ^ 3 := by
  rw [smoothRadial2]

theorem smoothRadial3_def (δ r : ℝ) :
    smoothRadial3 δ r =
      if r = 0 then 8 / (15 * δ ^ 5 * Real.sqrt Real.pi) else smoothS3 (r / δ) / r ^ 5 := by
  rw [smoothRadial3]

@[simp, grind =]
theorem smoothRadial1_zero (δ : ℝ) :
    smoothRadial1 δ 0 = 2 / (δ * Real.sqrt Real.pi) := by
  simp [smoothRadial1_def]

@[simp, grind =]
theorem smoothRadial2_zero (δ : ℝ) :
    smoothRadial2 δ 0 = 4 / (3 * δ ^ 3 * Real.sqrt Real.pi) := by
  simp [smoothRadial2_def]

@[simp, grind =]
theorem smoothRadial3_zero (δ : ℝ) :
    smoothRadial3 δ 0 = 8 / (15 * δ ^ 5 * Real.sqrt Real.pi) := by
  simp [smoothRadial3_def]

/-- Away from $r = 0$, `smoothRadial1 δ r` equals $s_1(r / \delta) / r$. -/
theorem smoothRadial1_of_ne {δ r : ℝ} (hr : r ≠ 0) :
    smoothRadial1 δ r = smoothS1 (r / δ) / r := by
  simp [smoothRadial1_def, hr]

/-- Away from $r = 0$, `smoothRadial2 δ r` equals $s_2(r / \delta) / r^3$. -/
theorem smoothRadial2_of_ne {δ r : ℝ} (hr : r ≠ 0) :
    smoothRadial2 δ r = smoothS2 (r / δ) / r ^ 3 := by
  simp [smoothRadial2_def, hr]

/-- Away from $r = 0$, `smoothRadial3 δ r` equals $s_3(r / \delta) / r^5$. -/
theorem smoothRadial3_of_ne {δ r : ℝ} (hr : r ≠ 0) :
    smoothRadial3 δ r = smoothS3 (r / δ) / r ^ 5 := by
  simp [smoothRadial3_def, hr]

/-- Continuity of `smoothRadial1 δ` on $\mathbb{R}$ (including across $r = 0$) for $\delta > 0$. -/
theorem continuous_smoothRadial1 {δ : ℝ} (hδ : 0 < δ) : Continuous (smoothRadial1 δ) := by
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have h := continuous_radialQuotient smoothS1
    (fun t ↦ (2 / Real.sqrt Real.pi) * Real.exp (-t ^ 2)) 0 smoothS1_zero
    (fun t ↦ by simpa using hasDerivAt_smoothS1 t) (by fun_prop) hδ
    (c₀ := 2 / (δ * Real.sqrt Real.pi)) (by simp; field_simp)
  exact h.congr fun r ↦ by simp [smoothRadial1_def]

/-- Continuity of `smoothRadial2 δ` on $\mathbb{R}$ (including across $r = 0$) for $\delta > 0$. -/
theorem continuous_smoothRadial2 {δ : ℝ} (hδ : 0 < δ) : Continuous (smoothRadial2 δ) := by
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have h := continuous_radialQuotient smoothS2
    (fun t ↦ (4 / Real.sqrt Real.pi) * Real.exp (-t ^ 2)) 2 smoothS2_zero
    (fun t ↦ (hasDerivAt_smoothS2 t).congr_deriv (by ring)) (by fun_prop) hδ
    (c₀ := 4 / (3 * δ ^ 3 * Real.sqrt Real.pi)) (by simp; field_simp; ring)
  exact h.congr fun r ↦ by simp [smoothRadial2_def]

/-- Continuity of `smoothRadial3 δ` on $\mathbb{R}$ (including across $r = 0$) for $\delta > 0$. -/
theorem continuous_smoothRadial3 {δ : ℝ} (hδ : 0 < δ) : Continuous (smoothRadial3 δ) := by
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have h := continuous_radialQuotient smoothS3
    (fun t ↦ (8 / (3 * Real.sqrt Real.pi)) * Real.exp (-t ^ 2)) 4 smoothS3_zero
    (fun t ↦ (hasDerivAt_smoothS3 t).congr_deriv (by ring)) (by fun_prop) hδ
    (c₀ := 8 / (15 * δ ^ 5 * Real.sqrt Real.pi)) (by simp; field_simp; ring)
  exact h.congr fun r ↦ by simp [smoothRadial3_def]

/-- Regularized Stokeslet kernel $S_{ij}^\delta(y, x)$, defined smoothly across $y = x$ via
`smoothRadial1` and `smoothRadial2`. -/
def regStokesletKernel (δ : ℝ) (y x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) : ℝ :=
  (if i = j then (1 : ℝ) else 0) * smoothRadial1 δ ‖y - x‖ +
    (y i - x i) * (y j - x j) * smoothRadial2 δ ‖y - x‖

theorem regStokesletKernel_def (δ : ℝ) (y x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    regStokesletKernel δ y x i j =
      (if i = j then (1 : ℝ) else 0) * smoothRadial1 δ ‖y - x‖ +
        (y i - x i) * (y j - x j) * smoothRadial2 δ ‖y - x‖ := by
  rw [regStokesletKernel]

/-- Regularized split stresslet kernel $T_{ijk}^\delta$, defined smoothly across $y = x$ via
`smoothRadial2` and `smoothRadial3`. -/
def regStressletKernel (δ : ℝ) (y x n₀ x₀ : EuclideanSpace ℝ (Fin 3)) (b : ℝ)
    (i j k : Fin 3) : ℝ :=
  -6 * stressletAux1 n₀ (x - x₀) b i j k * smoothRadial2 δ ‖y - x‖ +
    (-6) * (stressletAux2 n₀ (x - x₀) b i j k -
      (‖y - x‖ ^ 2 - b ^ 2) * stressletAux1 n₀ (x - x₀) b i j k) *
      smoothRadial3 δ ‖y - x‖

theorem regStressletKernel_def (δ : ℝ) (y x n₀ x₀ : EuclideanSpace ℝ (Fin 3)) (b : ℝ)
    (i j k : Fin 3) :
    regStressletKernel δ y x n₀ x₀ b i j k =
      -6 * stressletAux1 n₀ (x - x₀) b i j k * smoothRadial2 δ ‖y - x‖ +
        (-6) * (stressletAux2 n₀ (x - x₀) b i j k -
          (‖y - x‖ ^ 2 - b ^ 2) * stressletAux1 n₀ (x - x₀) b i j k) *
          smoothRadial3 δ ‖y - x‖ := by
  rw [regStressletKernel]

/-- Off-diagonal expression for the regularized Stokeslet kernel $S_{ij}^\delta(y, x)$ when
$y \ne x$. -/
theorem regStokesletKernel_of_ne {δ : ℝ} {y x : EuclideanSpace ℝ (Fin 3)} (hyx : y ≠ x)
    (i j : Fin 3) :
    regStokesletKernel δ y x i j =
      (if i = j then (1 : ℝ) else 0) / ‖y - x‖ * smoothS1 (‖y - x‖ / δ) +
        (y i - x i) * (y j - x j) / ‖y - x‖ ^ 3 * smoothS2 (‖y - x‖ / δ) := by
  have hr : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hyx)
  rw [regStokesletKernel_def, smoothRadial1_of_ne hr, smoothRadial2_of_ne hr]
  ring

/-- Off-diagonal expression for the regularized split stresslet kernel $T_{ijk}^\delta$ in terms
of `stressletSplit1` and `stressletSplit2` when $y \ne x$. -/
theorem regStressletKernel_of_ne {δ : ℝ} {y x : EuclideanSpace ℝ (Fin 3)} (hyx : y ≠ x)
    (n₀ x₀ : EuclideanSpace ℝ (Fin 3)) (b : ℝ) (i j k : Fin 3) :
    regStressletKernel δ y x n₀ x₀ b i j k =
      stressletSplit1 y x n₀ x₀ b i j k * smoothS2 (‖y - x‖ / δ) +
        stressletSplit2 y x n₀ x₀ b i j k * smoothS3 (‖y - x‖ / δ) := by
  have hr : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hyx)
  rw [regStressletKernel_def, smoothRadial2_of_ne hr, smoothRadial3_of_ne hr,
    stressletSplit1_def, stressletSplit2_def]
  ring

/-- Exact diagonal value $S_{ij}^\delta(y, y) = \frac{2 \delta_{ij}}{\delta \sqrt{\pi}}$ of the
regularized Stokeslet kernel. -/
@[simp, grind =]
theorem regStokesletKernel_self (δ : ℝ) (y : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    regStokesletKernel δ y y i j =
      if i = j then 2 / (δ * Real.sqrt Real.pi) else 0 := by
  rw [regStokesletKernel_def]
  simp only [sub_self, norm_zero, mul_zero, zero_mul, add_zero, smoothRadial1_zero]
  split_ifs <;> ring

/-- Exact diagonal value of the regularized split stresslet kernel $T_{ijk}^\delta$ at $x = y$. -/
@[grind =]
theorem regStressletKernel_self (δ : ℝ) (y n₀ x₀ : EuclideanSpace ℝ (Fin 3)) (b : ℝ)
    (i j k : Fin 3) :
    regStressletKernel δ y y n₀ x₀ b i j k =
      -8 * stressletAux1 n₀ (y - x₀) b i j k / (δ ^ 3 * Real.sqrt Real.pi) -
        16 * (stressletAux2 n₀ (y - x₀) b i j k +
          b ^ 2 * stressletAux1 n₀ (y - x₀) b i j k) /
          (5 * δ ^ 5 * Real.sqrt Real.pi) := by
  rw [regStressletKernel_def]
  simp only [sub_self, norm_zero, smoothRadial2_zero, smoothRadial3_zero]
  have h1 : 4 / (3 * δ ^ 3 * Real.sqrt Real.pi) =
      (4 / 3 : ℝ) / (δ ^ 3 * Real.sqrt Real.pi) := by
    rw [div_div]; congr 1; ring
  have h2 : 8 / (15 * δ ^ 5 * Real.sqrt Real.pi) =
      (8 / 3 : ℝ) / (5 * δ ^ 5 * Real.sqrt Real.pi) := by
    rw [div_div]; congr 1; ring
  rw [h1, h2]
  ring

/-- On-surface target-coincident value $T_{ijk}^\delta(x_0, x_0; n_0, x_0, 0) = 0$. -/
@[simp, grind =]
theorem regStressletKernel_self_zero (δ : ℝ) (n₀ x₀ : EuclideanSpace ℝ (Fin 3))
    (i j k : Fin 3) :
    regStressletKernel δ x₀ x₀ n₀ x₀ 0 i j k = 0 := by
  simp [regStressletKernel_def, stressletAux1_def, stressletAux2_def]

/-- Joint continuity of the regularized Stokeslet kernel $(y, x) \mapsto S_{ij}^\delta(y, x)$ on
$\mathbb{R}^3 \times \mathbb{R}^3$ (including across $y = x$) for $\delta > 0$. -/
theorem continuous_regStokesletKernel {δ : ℝ} (hδ : 0 < δ) (i j : Fin 3) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      regStokesletKernel δ p.1 p.2 i j) := by
  have hr1 := continuous_smoothRadial1 hδ
  have hr2 := continuous_smoothRadial2 hδ
  simp only [regStokesletKernel_def]
  fun_prop

/-- Joint continuity of the regularized split stresslet kernel
$(y, x) \mapsto T_{ijk}^\delta(y, x; n_0, x_0, b)$ on $\mathbb{R}^3 \times \mathbb{R}^3$
(including across $y = x$) for $\delta > 0$. -/
theorem continuous_regStressletKernel {δ : ℝ} (hδ : 0 < δ)
    (n₀ x₀ : EuclideanSpace ℝ (Fin 3)) (b : ℝ) (i j k : Fin 3) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      regStressletKernel δ p.1 p.2 n₀ x₀ b i j k) := by
  have hr2 := continuous_smoothRadial2 hδ
  have hr3 := continuous_smoothRadial3 hδ
  simp only [regStressletKernel_def, stressletAux1_def, stressletAux2_def]
  fun_prop

/-- Regularized singularity-subtracted Stokes single-layer integral $u^\delta(y)$. -/
def regStokesSingleLayer (δ : ℝ) (σ : Measure (EuclideanSpace ℝ (Fin 3)))
    (n f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦
    (1 / (8 * Real.pi)) *
      (∫ x, (∑ j : Fin 3, regStokesletKernel δ y x i j *
        (f x j - inner ℝ (f x₀) (n x₀) * n x j)) ∂σ)

theorem regStokesSingleLayer_def (δ : ℝ) (σ : Measure (EuclideanSpace ℝ (Fin 3)))
    (n f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3)) :
    regStokesSingleLayer δ σ n f x₀ y = WithLp.toLp 2 fun i ↦
      (1 / (8 * Real.pi)) *
        (∫ x, (∑ j : Fin 3, regStokesletKernel δ y x i j *
          (f x j - inner ℝ (f x₀) (n x₀) * n x j)) ∂σ) := by
  rw [regStokesSingleLayer]

@[simp, grind =]
theorem regStokesSingleLayer_apply (δ : ℝ) (σ : Measure (EuclideanSpace ℝ (Fin 3)))
    (n f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    regStokesSingleLayer δ σ n f x₀ y i =
      (1 / (8 * Real.pi)) *
        (∫ x, (∑ j : Fin 3, regStokesletKernel δ y x i j *
          (f x j - inner ℝ (f x₀) (n x₀) * n x j)) ∂σ) := by
  rw [regStokesSingleLayer_def]

/-- Regularized singularity-subtracted Stokes double-layer integral $v^\delta(y)$. -/
def regStokesDoubleLayer (δ : ℝ) (σ : Measure (EuclideanSpace ℝ (Fin 3)))
    (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (n q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ : EuclideanSpace ℝ (Fin 3)) (b : ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦
    (1 / (8 * Real.pi)) *
      (∫ x, (∑ j : Fin 3, ∑ k : Fin 3,
        regStressletKernel δ y x (n x₀) x₀ b i j k * (q x j - q x₀ j) * n x k) ∂σ) +
      domainJumpChi Ω y * q x₀ i

theorem regStokesDoubleLayer_def (δ : ℝ) (σ : Measure (EuclideanSpace ℝ (Fin 3)))
    (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (n q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ : EuclideanSpace ℝ (Fin 3)) (b : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    regStokesDoubleLayer δ σ Ω n q x₀ b y = WithLp.toLp 2 fun i ↦
      (1 / (8 * Real.pi)) *
        (∫ x, (∑ j : Fin 3, ∑ k : Fin 3,
          regStressletKernel δ y x (n x₀) x₀ b i j k * (q x j - q x₀ j) * n x k) ∂σ) +
        domainJumpChi Ω y * q x₀ i := by
  rw [regStokesDoubleLayer]

@[simp, grind =]
theorem regStokesDoubleLayer_apply (δ : ℝ) (σ : Measure (EuclideanSpace ℝ (Fin 3)))
    (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (n q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ : EuclideanSpace ℝ (Fin 3)) (b : ℝ) (y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    regStokesDoubleLayer δ σ Ω n q x₀ b y i =
      (1 / (8 * Real.pi)) *
        (∫ x, (∑ j : Fin 3, ∑ k : Fin 3,
          regStressletKernel δ y x (n x₀) x₀ b i j k * (q x j - q x₀ j) * n x k) ∂σ) +
        domainJumpChi Ω y * q x₀ i := by
  rw [regStokesDoubleLayer_def]

private lemma tendsto_div_nhdsGT_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun δ : ℝ ↦ r / δ) (𝓝[>] 0) atTop := by
  simpa [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hr

/-- Off-diagonal pointwise convergence $S_{ij}^\delta(y, x) \to S_{ij}(y, x)$ as $\delta \to 0^+$.
-/
theorem tendsto_regStokesletKernel {y x : EuclideanSpace ℝ (Fin 3)} (hyx : y ≠ x) (i j : Fin 3) :
    Tendsto (fun δ : ℝ ↦ regStokesletKernel δ y x i j) (𝓝[>] 0) (𝓝 (stokesletKernel y x i j)) := by
  have ht := tendsto_div_nhdsGT_zero (norm_pos_iff.mpr (sub_ne_zero.mpr hyx))
  have hs1 := (tendsto_smoothS1_atTop.comp ht).const_mul ((if i = j then (1 : ℝ) else 0) / ‖y - x‖)
  have hs2 := (tendsto_smoothS2_atTop.comp ht).const_mul ((y i - x i) * (y j - x j) / ‖y - x‖ ^ 3)
  simpa [regStokesletKernel_of_ne hyx, stokesletKernel_def] using hs1.add hs2

/-- Off-diagonal pointwise convergence $T_{ijk}^\delta \to T_{ijk}(y, x)$ as $\delta \to 0^+$. -/
theorem tendsto_regStressletKernel {y x n₀ x₀ : EuclideanSpace ℝ (Fin 3)} {b : ℝ}
    (hy : y = x₀ + b • n₀) (hyx : y ≠ x) (i j k : Fin 3) :
    Tendsto (fun δ : ℝ ↦ regStressletKernel δ y x n₀ x₀ b i j k) (𝓝[>] 0)
      (𝓝 (stressletKernel y x i j k)) := by
  have ht := tendsto_div_nhdsGT_zero (norm_pos_iff.mpr (sub_ne_zero.mpr hyx))
  have hs2 := (tendsto_smoothS2_atTop.comp ht).const_mul (stressletSplit1 y x n₀ x₀ b i j k)
  have hs3 := (tendsto_smoothS3_atTop.comp ht).const_mul (stressletSplit2 y x n₀ x₀ b i j k)
  rw [stressletKernel_eq_add_split hy x i j k]
  simpa [regStressletKernel_of_ne hyx] using hs2.add hs3

/-! ### Section 5: Fifth-order on-surface smoothing factors $s_1^\sharp, s_2^\sharp, s_3^\sharp$ -/

/-- Fifth-order on-surface first smoothing factor $s_1^\sharp(r)$. -/
def sharpSmoothS1 (r : ℝ) : ℝ :=
  TauCeti.Real.erf r + (2 / (3 * Real.sqrt Real.pi)) * (5 * r - 2 * r ^ 3) * Real.exp (-r ^ 2)

/-- Fifth-order on-surface second smoothing factor $s_2^\sharp(r)$. -/
def sharpSmoothS2 (r : ℝ) : ℝ :=
  TauCeti.Real.erf r -
    (2 / (3 * Real.sqrt Real.pi)) * (3 * r - 14 * r ^ 3 + 4 * r ^ 5) * Real.exp (-r ^ 2)

/-- Fifth-order on-surface third smoothing factor $s_3^\sharp(r)$. -/
def sharpSmoothS3 (r : ℝ) : ℝ :=
  TauCeti.Real.erf r -
    (2 / (9 * Real.sqrt Real.pi)) * (9 * r + 6 * r ^ 3 - 4 * r ^ 5) * Real.exp (-r ^ 2)

theorem sharpSmoothS1_def (r : ℝ) :
    sharpSmoothS1 r = TauCeti.Real.erf r +
      (2 / (3 * Real.sqrt Real.pi)) * (5 * r - 2 * r ^ 3) * Real.exp (-r ^ 2) := by
  rw [sharpSmoothS1]

theorem sharpSmoothS2_def (r : ℝ) :
    sharpSmoothS2 r = TauCeti.Real.erf r -
      (2 / (3 * Real.sqrt Real.pi)) * (3 * r - 14 * r ^ 3 + 4 * r ^ 5) * Real.exp (-r ^ 2) := by
  rw [sharpSmoothS2]

theorem sharpSmoothS3_def (r : ℝ) :
    sharpSmoothS3 r = TauCeti.Real.erf r -
      (2 / (9 * Real.sqrt Real.pi)) * (9 * r + 6 * r ^ 3 - 4 * r ^ 5) * Real.exp (-r ^ 2) := by
  rw [sharpSmoothS3]

@[simp, grind =] theorem sharpSmoothS1_zero : sharpSmoothS1 0 = 0 := by simp [sharpSmoothS1_def]
@[simp, grind =] theorem sharpSmoothS2_zero : sharpSmoothS2 0 = 0 := by simp [sharpSmoothS2_def]
@[simp, grind =] theorem sharpSmoothS3_zero : sharpSmoothS3 0 = 0 := by simp [sharpSmoothS3_def]

@[simp] theorem sharpSmoothS1_neg (r : ℝ) : sharpSmoothS1 (-r) = -sharpSmoothS1 r := by
  simp only [sharpSmoothS1_def, TauCeti.Real.erf_neg, neg_sq]; ring

@[simp] theorem sharpSmoothS2_neg (r : ℝ) : sharpSmoothS2 (-r) = -sharpSmoothS2 r := by
  simp only [sharpSmoothS2_def, TauCeti.Real.erf_neg, neg_sq]; ring

@[simp] theorem sharpSmoothS3_neg (r : ℝ) : sharpSmoothS3 (-r) = -sharpSmoothS3 r := by
  simp only [sharpSmoothS3_def, TauCeti.Real.erf_neg, neg_sq]; ring

/-- Derivative formula $(s_1^\sharp)'(r) = \frac{8}{3\sqrt{\pi}} (2 - 4 r^2 + r^4) e^{-r^2}$. -/
theorem hasDerivAt_sharpSmoothS1 (r : ℝ) :
    HasDerivAt sharpSmoothS1
      ((8 / (3 * Real.sqrt Real.pi)) * (2 - 4 * r ^ 2 + r ^ 4) * Real.exp (-r ^ 2)) r := by
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2)) (-2 * r * Real.exp (-r ^ 2)) r := by
    simpa [mul_comm] using ((hasDerivAt_pow 2 r).neg).exp
  have hpoly : HasDerivAt (fun t : ℝ ↦ 5 * t - 2 * t ^ 3) (5 - 6 * r ^ 2) r :=
    (((hasDerivAt_id' r).const_mul 5).fun_sub ((hasDerivAt_pow 3 r).const_mul 2)).congr_deriv
      (by ring)
  refine ((TauCeti.Real.hasDerivAt_erf r).fun_add
    ((hpoly.const_mul (2 / (3 * Real.sqrt Real.pi))).mul hexp)).congr_deriv ?_
  ring

/-- Derivative formula
$(s_2^\sharp)'(r) = \frac{16}{3\sqrt{\pi}} r^2 (6 - 6 r^2 + r^4) e^{-r^2}$. -/
theorem hasDerivAt_sharpSmoothS2 (r : ℝ) :
    HasDerivAt sharpSmoothS2
      ((16 / (3 * Real.sqrt Real.pi)) * r ^ 2 * (6 - 6 * r ^ 2 + r ^ 4) * Real.exp (-r ^ 2))
      r := by
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2)) (-2 * r * Real.exp (-r ^ 2)) r := by
    simpa [mul_comm] using ((hasDerivAt_pow 2 r).neg).exp
  have hpoly : HasDerivAt (fun t : ℝ ↦ 3 * t - 14 * t ^ 3 + 4 * t ^ 5)
      (3 - 42 * r ^ 2 + 20 * r ^ 4) r :=
    ((((hasDerivAt_id' r).const_mul 3).fun_sub ((hasDerivAt_pow 3 r).const_mul 14)).fun_add
      ((hasDerivAt_pow 5 r).const_mul 4)).congr_deriv (by ring)
  refine ((TauCeti.Real.hasDerivAt_erf r).fun_sub
    ((hpoly.const_mul (2 / (3 * Real.sqrt Real.pi))).mul hexp)).congr_deriv ?_
  ring

/-- Derivative formula $(s_3^\sharp)'(r) = \frac{16}{9\sqrt{\pi}} r^4 (4 - r^2) e^{-r^2}$. -/
theorem hasDerivAt_sharpSmoothS3 (r : ℝ) :
    HasDerivAt sharpSmoothS3
      ((16 / (9 * Real.sqrt Real.pi)) * r ^ 4 * (4 - r ^ 2) * Real.exp (-r ^ 2)) r := by
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2)) (-2 * r * Real.exp (-r ^ 2)) r := by
    simpa [mul_comm] using ((hasDerivAt_pow 2 r).neg).exp
  have hpoly : HasDerivAt (fun t : ℝ ↦ 9 * t + 6 * t ^ 3 - 4 * t ^ 5)
      (9 + 18 * r ^ 2 - 20 * r ^ 4) r :=
    ((((hasDerivAt_id' r).const_mul 9).fun_add ((hasDerivAt_pow 3 r).const_mul 6)).fun_sub
      ((hasDerivAt_pow 5 r).const_mul 4)).congr_deriv (by ring)
  refine ((TauCeti.Real.hasDerivAt_erf r).fun_sub
    ((hpoly.const_mul (2 / (9 * Real.sqrt Real.pi))).mul hexp)).congr_deriv ?_
  ring

/-- Far-field limit $\lim_{r \to +\infty} s_1^\sharp(r) = 1$. -/
theorem tendsto_sharpSmoothS1_atTop : Tendsto sharpSmoothS1 atTop (𝓝 1) := by
  have hsum : Tendsto (fun r : ℝ ↦
      5 * (r ^ 1 * Real.exp (-r ^ 2)) - 2 * (r ^ 3 * Real.exp (-r ^ 2))) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_mul_exp_neg_sq_atTop 1).const_mul 5).sub
      ((tendsto_pow_mul_exp_neg_sq_atTop 3).const_mul 2)
  have h : Tendsto (fun r : ℝ ↦ TauCeti.Real.erf r + (2 / (3 * Real.sqrt Real.pi)) *
      (5 * (r ^ 1 * Real.exp (-r ^ 2)) - 2 * (r ^ 3 * Real.exp (-r ^ 2)))) atTop (𝓝 1) := by
    simpa using TauCeti.Real.tendsto_erf_atTop.add (hsum.const_mul (2 / (3 * Real.sqrt Real.pi)))
  exact h.congr fun r ↦ by simp only [sharpSmoothS1_def, pow_one]; ring

/-- Far-field limit $\lim_{r \to +\infty} s_2^\sharp(r) = 1$. -/
theorem tendsto_sharpSmoothS2_atTop : Tendsto sharpSmoothS2 atTop (𝓝 1) := by
  have hsum : Tendsto (fun r : ℝ ↦
      3 * (r ^ 1 * Real.exp (-r ^ 2)) - 14 * (r ^ 3 * Real.exp (-r ^ 2)) +
        4 * (r ^ 5 * Real.exp (-r ^ 2))) atTop (𝓝 0) := by
    simpa using (((tendsto_pow_mul_exp_neg_sq_atTop 1).const_mul 3).sub
      ((tendsto_pow_mul_exp_neg_sq_atTop 3).const_mul 14)).add
      ((tendsto_pow_mul_exp_neg_sq_atTop 5).const_mul 4)
  have h : Tendsto (fun r : ℝ ↦ TauCeti.Real.erf r - (2 / (3 * Real.sqrt Real.pi)) *
      (3 * (r ^ 1 * Real.exp (-r ^ 2)) - 14 * (r ^ 3 * Real.exp (-r ^ 2)) +
        4 * (r ^ 5 * Real.exp (-r ^ 2)))) atTop (𝓝 1) := by
    simpa using TauCeti.Real.tendsto_erf_atTop.sub (hsum.const_mul (2 / (3 * Real.sqrt Real.pi)))
  exact h.congr fun r ↦ by simp only [sharpSmoothS2_def, pow_one]; ring

/-- Far-field limit $\lim_{r \to +\infty} s_3^\sharp(r) = 1$. -/
theorem tendsto_sharpSmoothS3_atTop : Tendsto sharpSmoothS3 atTop (𝓝 1) := by
  have hsum : Tendsto (fun r : ℝ ↦
      9 * (r ^ 1 * Real.exp (-r ^ 2)) + 6 * (r ^ 3 * Real.exp (-r ^ 2)) -
        4 * (r ^ 5 * Real.exp (-r ^ 2))) atTop (𝓝 0) := by
    simpa using (((tendsto_pow_mul_exp_neg_sq_atTop 1).const_mul 9).add
      ((tendsto_pow_mul_exp_neg_sq_atTop 3).const_mul 6)).sub
      ((tendsto_pow_mul_exp_neg_sq_atTop 5).const_mul 4)
  have h : Tendsto (fun r : ℝ ↦ TauCeti.Real.erf r - (2 / (9 * Real.sqrt Real.pi)) *
      (9 * (r ^ 1 * Real.exp (-r ^ 2)) + 6 * (r ^ 3 * Real.exp (-r ^ 2)) -
        4 * (r ^ 5 * Real.exp (-r ^ 2)))) atTop (𝓝 1) := by
    simpa using TauCeti.Real.tendsto_erf_atTop.sub (hsum.const_mul (2 / (9 * Real.sqrt Real.pi)))
  exact h.congr fun r ↦ by simp only [sharpSmoothS3_def, pow_one]; ring

/-- Radial derivative ladder relating $s_1^\sharp(r) / r$ and $-s_2^\sharp(r) / r^2$ away from
$r = 0$. -/
theorem hasDerivAt_sharpSmoothS1_div {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ sharpSmoothS1 t / t) (-sharpSmoothS2 r / r ^ 2) r := by
  refine ((hasDerivAt_sharpSmoothS1 r).div (hasDerivAt_id' r) hr).congr_deriv ?_
  rw [sharpSmoothS2_def, sharpSmoothS1_def]; field_simp; ring

/-- Fifth-order on-surface smooth radial quotient $s_1^\sharp(r / \delta) / r$ extended across
$r = 0$ by its analytical limit $\frac{16}{3 \delta \sqrt{\pi}}$. -/
def sharpRadial1 (δ r : ℝ) : ℝ :=
  if r = 0 then 16 / (3 * δ * Real.sqrt Real.pi) else sharpSmoothS1 (r / δ) / r

/-- Fifth-order on-surface smooth radial quotient $s_2^\sharp(r / \delta) / r^3$ extended across
$r = 0$ by its analytical limit $\frac{32}{3 \delta^3 \sqrt{\pi}}$. -/
def sharpRadial2 (δ r : ℝ) : ℝ :=
  if r = 0 then 32 / (3 * δ ^ 3 * Real.sqrt Real.pi) else sharpSmoothS2 (r / δ) / r ^ 3

/-- Fifth-order on-surface smooth radial quotient $s_3^\sharp(r / \delta) / r^5$ extended across
$r = 0$ by its analytical limit $\frac{64}{45 \delta^5 \sqrt{\pi}}$. -/
def sharpRadial3 (δ r : ℝ) : ℝ :=
  if r = 0 then 64 / (45 * δ ^ 5 * Real.sqrt Real.pi) else sharpSmoothS3 (r / δ) / r ^ 5

theorem sharpRadial1_def (δ r : ℝ) :
    sharpRadial1 δ r =
      if r = 0 then 16 / (3 * δ * Real.sqrt Real.pi) else sharpSmoothS1 (r / δ) / r := by
  rw [sharpRadial1]

theorem sharpRadial2_def (δ r : ℝ) :
    sharpRadial2 δ r =
      if r = 0 then 32 / (3 * δ ^ 3 * Real.sqrt Real.pi) else sharpSmoothS2 (r / δ) / r ^ 3 := by
  rw [sharpRadial2]

theorem sharpRadial3_def (δ r : ℝ) :
    sharpRadial3 δ r =
      if r = 0 then 64 / (45 * δ ^ 5 * Real.sqrt Real.pi) else sharpSmoothS3 (r / δ) / r ^ 5 := by
  rw [sharpRadial3]

@[simp, grind =]
theorem sharpRadial1_zero (δ : ℝ) :
    sharpRadial1 δ 0 = 16 / (3 * δ * Real.sqrt Real.pi) := by
  simp [sharpRadial1_def]

@[simp, grind =]
theorem sharpRadial2_zero (δ : ℝ) :
    sharpRadial2 δ 0 = 32 / (3 * δ ^ 3 * Real.sqrt Real.pi) := by
  simp [sharpRadial2_def]

@[simp, grind =]
theorem sharpRadial3_zero (δ : ℝ) :
    sharpRadial3 δ 0 = 64 / (45 * δ ^ 5 * Real.sqrt Real.pi) := by
  simp [sharpRadial3_def]

/-- Away from $r = 0$, `sharpRadial1 δ r` equals $s_1^\sharp(r / \delta) / r$. -/
theorem sharpRadial1_of_ne {δ r : ℝ} (hr : r ≠ 0) :
    sharpRadial1 δ r = sharpSmoothS1 (r / δ) / r := by
  simp [sharpRadial1_def, hr]

/-- Away from $r = 0$, `sharpRadial2 δ r` equals $s_2^\sharp(r / \delta) / r^3$. -/
theorem sharpRadial2_of_ne {δ r : ℝ} (hr : r ≠ 0) :
    sharpRadial2 δ r = sharpSmoothS2 (r / δ) / r ^ 3 := by
  simp [sharpRadial2_def, hr]

/-- Away from $r = 0$, `sharpRadial3 δ r` equals $s_3^\sharp(r / \delta) / r^5$. -/
theorem sharpRadial3_of_ne {δ r : ℝ} (hr : r ≠ 0) :
    sharpRadial3 δ r = sharpSmoothS3 (r / δ) / r ^ 5 := by
  simp [sharpRadial3_def, hr]

/-- Continuity of `sharpRadial1 δ` on $\mathbb{R}$ (including across $r = 0$) for $\delta > 0$. -/
theorem continuous_sharpRadial1 {δ : ℝ} (hδ : 0 < δ) : Continuous (sharpRadial1 δ) := by
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have h := continuous_radialQuotient sharpSmoothS1
    (fun t ↦ (8 / (3 * Real.sqrt Real.pi)) * (2 - 4 * t ^ 2 + t ^ 4) * Real.exp (-t ^ 2)) 0
    sharpSmoothS1_zero (fun t ↦ by simpa using hasDerivAt_sharpSmoothS1 t) (by fun_prop) hδ
    (c₀ := 16 / (3 * δ * Real.sqrt Real.pi)) (by simp; field_simp; ring)
  exact h.congr fun r ↦ by simp [sharpRadial1_def]

/-- Continuity of `sharpRadial2 δ` on $\mathbb{R}$ (including across $r = 0$) for $\delta > 0$. -/
theorem continuous_sharpRadial2 {δ : ℝ} (hδ : 0 < δ) : Continuous (sharpRadial2 δ) := by
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have h := continuous_radialQuotient sharpSmoothS2
    (fun t ↦ (16 / (3 * Real.sqrt Real.pi)) * (6 - 6 * t ^ 2 + t ^ 4) * Real.exp (-t ^ 2)) 2
    sharpSmoothS2_zero (fun t ↦ (hasDerivAt_sharpSmoothS2 t).congr_deriv (by ring))
    (by fun_prop) hδ (c₀ := 32 / (3 * δ ^ 3 * Real.sqrt Real.pi)) (by simp; field_simp; ring)
  exact h.congr fun r ↦ by simp [sharpRadial2_def]

/-- Continuity of `sharpRadial3 δ` on $\mathbb{R}$ (including across $r = 0$) for $\delta > 0$. -/
theorem continuous_sharpRadial3 {δ : ℝ} (hδ : 0 < δ) : Continuous (sharpRadial3 δ) := by
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have h := continuous_radialQuotient sharpSmoothS3
    (fun t ↦ (16 / (9 * Real.sqrt Real.pi)) * (4 - t ^ 2) * Real.exp (-t ^ 2)) 4
    sharpSmoothS3_zero (fun t ↦ (hasDerivAt_sharpSmoothS3 t).congr_deriv (by ring))
    (by fun_prop) hδ (c₀ := 64 / (45 * δ ^ 5 * Real.sqrt Real.pi)) (by simp; field_simp; ring)
  exact h.congr fun r ↦ by simp [sharpRadial3_def]

/-- On-surface fifth-order regularized Stokeslet kernel using `sharpRadial1` and `sharpRadial2`,
smooth across $y = x$. -/
def sharpRegStokesletKernel (δ : ℝ) (y x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) : ℝ :=
  (if i = j then (1 : ℝ) else 0) * sharpRadial1 δ ‖y - x‖ +
    (y i - x i) * (y j - x j) * sharpRadial2 δ ‖y - x‖

theorem sharpRegStokesletKernel_def (δ : ℝ) (y x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    sharpRegStokesletKernel δ y x i j =
      (if i = j then (1 : ℝ) else 0) * sharpRadial1 δ ‖y - x‖ +
        (y i - x i) * (y j - x j) * sharpRadial2 δ ‖y - x‖ := by
  rw [sharpRegStokesletKernel]

/-- On-surface fifth-order regularized split stresslet kernel using `sharpRadial2` and
`sharpRadial3`, smooth across $y = x$. -/
def sharpRegStressletKernel (δ : ℝ) (y x n₀ x₀ : EuclideanSpace ℝ (Fin 3)) (b : ℝ)
    (i j k : Fin 3) : ℝ :=
  -6 * stressletAux1 n₀ (x - x₀) b i j k * sharpRadial2 δ ‖y - x‖ +
    (-6) * (stressletAux2 n₀ (x - x₀) b i j k -
      (‖y - x‖ ^ 2 - b ^ 2) * stressletAux1 n₀ (x - x₀) b i j k) *
      sharpRadial3 δ ‖y - x‖

theorem sharpRegStressletKernel_def (δ : ℝ) (y x n₀ x₀ : EuclideanSpace ℝ (Fin 3)) (b : ℝ)
    (i j k : Fin 3) :
    sharpRegStressletKernel δ y x n₀ x₀ b i j k =
      -6 * stressletAux1 n₀ (x - x₀) b i j k * sharpRadial2 δ ‖y - x‖ +
        (-6) * (stressletAux2 n₀ (x - x₀) b i j k -
          (‖y - x‖ ^ 2 - b ^ 2) * stressletAux1 n₀ (x - x₀) b i j k) *
          sharpRadial3 δ ‖y - x‖ := by
  rw [sharpRegStressletKernel]

/-- Off-diagonal expression for the fifth-order regularized Stokeslet kernel when $y \ne x$. -/
theorem sharpRegStokesletKernel_of_ne {δ : ℝ} {y x : EuclideanSpace ℝ (Fin 3)} (hyx : y ≠ x)
    (i j : Fin 3) :
    sharpRegStokesletKernel δ y x i j =
      (if i = j then (1 : ℝ) else 0) / ‖y - x‖ * sharpSmoothS1 (‖y - x‖ / δ) +
        (y i - x i) * (y j - x j) / ‖y - x‖ ^ 3 * sharpSmoothS2 (‖y - x‖ / δ) := by
  have hr : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hyx)
  rw [sharpRegStokesletKernel_def, sharpRadial1_of_ne hr, sharpRadial2_of_ne hr]
  ring

/-- Off-diagonal expression for the fifth-order regularized split stresslet kernel in terms of
`stressletSplit1` and `stressletSplit2` when $y \ne x$. -/
theorem sharpRegStressletKernel_of_ne {δ : ℝ} {y x : EuclideanSpace ℝ (Fin 3)} (hyx : y ≠ x)
    (n₀ x₀ : EuclideanSpace ℝ (Fin 3)) (b : ℝ) (i j k : Fin 3) :
    sharpRegStressletKernel δ y x n₀ x₀ b i j k =
      stressletSplit1 y x n₀ x₀ b i j k * sharpSmoothS2 (‖y - x‖ / δ) +
        stressletSplit2 y x n₀ x₀ b i j k * sharpSmoothS3 (‖y - x‖ / δ) := by
  have hr : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hyx)
  rw [sharpRegStressletKernel_def, sharpRadial2_of_ne hr, sharpRadial3_of_ne hr,
    stressletSplit1_def, stressletSplit2_def]
  ring

/-- Exact diagonal value $S_{ij}^{\delta,\sharp}(y, y) = \frac{16 \delta_{ij}}{3 \delta \sqrt{\pi}}$
of the fifth-order regularized Stokeslet kernel. -/
@[simp, grind =]
theorem sharpRegStokesletKernel_self (δ : ℝ) (y : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    sharpRegStokesletKernel δ y y i j =
      if i = j then 16 / (3 * δ * Real.sqrt Real.pi) else 0 := by
  rw [sharpRegStokesletKernel_def]
  simp only [sub_self, norm_zero, mul_zero, zero_mul, add_zero, sharpRadial1_zero]
  split_ifs <;> ring

/-- Exact diagonal value of the fifth-order regularized split stresslet kernel at $x = y$. -/
@[grind =]
theorem sharpRegStressletKernel_self (δ : ℝ) (y n₀ x₀ : EuclideanSpace ℝ (Fin 3)) (b : ℝ)
    (i j k : Fin 3) :
    sharpRegStressletKernel δ y y n₀ x₀ b i j k =
      -64 * stressletAux1 n₀ (y - x₀) b i j k / (δ ^ 3 * Real.sqrt Real.pi) -
        128 * (stressletAux2 n₀ (y - x₀) b i j k +
          b ^ 2 * stressletAux1 n₀ (y - x₀) b i j k) /
          (15 * δ ^ 5 * Real.sqrt Real.pi) := by
  rw [sharpRegStressletKernel_def]
  simp only [sub_self, norm_zero, sharpRadial2_zero, sharpRadial3_zero]
  have h1 : 32 / (3 * δ ^ 3 * Real.sqrt Real.pi) =
      (32 / 3 : ℝ) / (δ ^ 3 * Real.sqrt Real.pi) := by
    rw [div_div]; congr 1; ring
  have h2 : 64 / (45 * δ ^ 5 * Real.sqrt Real.pi) =
      (64 / 3 : ℝ) / (15 * δ ^ 5 * Real.sqrt Real.pi) := by
    rw [div_div]; congr 1; ring
  rw [h1, h2]
  ring

/-- On-surface target-coincident value $T_{ijk}^{\delta,\sharp}(x_0, x_0; n_0, x_0, 0) = 0$. -/
@[simp, grind =]
theorem sharpRegStressletKernel_self_zero (δ : ℝ) (n₀ x₀ : EuclideanSpace ℝ (Fin 3))
    (i j k : Fin 3) :
    sharpRegStressletKernel δ x₀ x₀ n₀ x₀ 0 i j k = 0 := by
  simp [sharpRegStressletKernel_def, stressletAux1_def, stressletAux2_def]

/-- Joint continuity of the fifth-order regularized Stokeslet kernel on
$\mathbb{R}^3 \times \mathbb{R}^3$ (including across $y = x$) for $\delta > 0$. -/
theorem continuous_sharpRegStokesletKernel {δ : ℝ} (hδ : 0 < δ) (i j : Fin 3) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      sharpRegStokesletKernel δ p.1 p.2 i j) := by
  have hr1 := continuous_sharpRadial1 hδ
  have hr2 := continuous_sharpRadial2 hδ
  simp only [sharpRegStokesletKernel_def]
  fun_prop

/-- Joint continuity of the fifth-order regularized split stresslet kernel on
$\mathbb{R}^3 \times \mathbb{R}^3$ (including across $y = x$) for $\delta > 0$. -/
theorem continuous_sharpRegStressletKernel {δ : ℝ} (hδ : 0 < δ)
    (n₀ x₀ : EuclideanSpace ℝ (Fin 3)) (b : ℝ) (i j k : Fin 3) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      sharpRegStressletKernel δ p.1 p.2 n₀ x₀ b i j k) := by
  have hr2 := continuous_sharpRadial2 hδ
  have hr3 := continuous_sharpRadial3 hδ
  simp only [sharpRegStressletKernel_def, stressletAux1_def, stressletAux2_def]
  fun_prop

/-- Off-diagonal pointwise convergence $S_{ij}^{\delta,\sharp}(y, x) \to S_{ij}(y, x)$ as
$\delta \to 0^+$. -/
theorem tendsto_sharpRegStokesletKernel {y x : EuclideanSpace ℝ (Fin 3)} (hyx : y ≠ x)
    (i j : Fin 3) :
    Tendsto (fun δ : ℝ ↦ sharpRegStokesletKernel δ y x i j) (𝓝[>] 0)
      (𝓝 (stokesletKernel y x i j)) := by
  have ht := tendsto_div_nhdsGT_zero (norm_pos_iff.mpr (sub_ne_zero.mpr hyx))
  have hs1 := (tendsto_sharpSmoothS1_atTop.comp ht).const_mul
    ((if i = j then (1 : ℝ) else 0) / ‖y - x‖)
  have hs2 := (tendsto_sharpSmoothS2_atTop.comp ht).const_mul
    ((y i - x i) * (y j - x j) / ‖y - x‖ ^ 3)
  simpa [sharpRegStokesletKernel_of_ne hyx, stokesletKernel_def] using hs1.add hs2

/-- Off-diagonal pointwise convergence $T_{ijk}^{\delta,\sharp} \to T_{ijk}(y, x)$ as
$\delta \to 0^+$ along $y = x_0 + b n_0$. -/
theorem tendsto_sharpRegStressletKernel {y x n₀ x₀ : EuclideanSpace ℝ (Fin 3)} {b : ℝ}
    (hy : y = x₀ + b • n₀) (hyx : y ≠ x) (i j k : Fin 3) :
    Tendsto (fun δ : ℝ ↦ sharpRegStressletKernel δ y x n₀ x₀ b i j k) (𝓝[>] 0)
      (𝓝 (stressletKernel y x i j k)) := by
  have ht := tendsto_div_nhdsGT_zero (norm_pos_iff.mpr (sub_ne_zero.mpr hyx))
  have hs2 := (tendsto_sharpSmoothS2_atTop.comp ht).const_mul (stressletSplit1 y x n₀ x₀ b i j k)
  have hs3 := (tendsto_sharpSmoothS3_atTop.comp ht).const_mul (stressletSplit2 y x n₀ x₀ b i j k)
  rw [stressletKernel_eq_add_split hy x i j k]
  simpa [sharpRegStressletKernel_of_ne hyx] using hs2.add hs3

private lemma erfc_le_exp_one_mul_exp_neg_sq {r : ℝ} (hr : 0 ≤ r) :
    TauCeti.Real.erfc r ≤ Real.exp 1 * Real.exp (-r ^ 2) := by
  let h : ℝ → ℝ := fun t ↦ Real.exp (-t ^ 2) - TauCeti.Real.erfc t
  have hh_deriv (t : ℝ) :
      HasDerivAt h ((2 / Real.sqrt Real.pi - 2 * t) * Real.exp (-t ^ 2)) t := by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s ^ 2)) (-2 * t * Real.exp (-t ^ 2)) t := by
      simpa [mul_comm] using ((hasDerivAt_pow 2 t).neg).exp
    exact (hexp.fun_sub (TauCeti.Real.hasDerivAt_erfc t)).congr_deriv (by ring)
  have hpi_gt : (1 : ℝ) < Real.sqrt Real.pi := by
    rw [Real.lt_sqrt zero_le_one]; linarith [Real.two_le_pi]
  let c : ℝ := 1 / Real.sqrt Real.pi
  have hc0 : 0 < c := by positivity
  have hc_eq : 2 / Real.sqrt Real.pi = 2 * c := by dsimp [c]; ring
  have hmono_lo : MonotoneOn h (Icc 0 c) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 c)
      (fun t _ ↦ (hh_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hh_deriv t).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [(hh_deriv t).deriv, hc_eq]; rw [interior_Icc] at ht
        exact mul_nonneg (by linarith [ht.2]) (Real.exp_pos _).le
  have hanti_hi : AntitoneOn h (Ici c) :=
    antitoneOn_of_deriv_nonpos (convex_Ici c)
      (fun t _ ↦ (hh_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hh_deriv t).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [(hh_deriv t).deriv, hc_eq]; rw [interior_Ici] at ht
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith [ht.out]) (Real.exp_pos _).le
  have hh_lim : Tendsto h atTop (𝓝 0) := by
    simpa [h] using (tendsto_pow_mul_exp_neg_sq_atTop 0).sub TauCeti.Real.tendsto_erfc_atTop
  have hh_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ h t := fun t ht ↦ by
    rcases le_or_gt t c with htc | hct
    · have hh0 : h 0 = 0 := by simp [h]
      exact hh0 ▸ hmono_lo ⟨le_rfl, hc0.le⟩ ⟨ht, htc⟩ ht
    · exact le_of_tendsto hh_lim
        ((eventually_ge_atTop t).mono fun s hs ↦ hanti_hi hct.le (hct.le.trans hs) hs)
  exact (sub_nonneg.mp (hh_nn r hr)).trans
    (le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp zero_le_one))

private lemma tendsto_pow_mul_erfc_atTop (k : ℕ) :
    Tendsto (fun r : ℝ ↦ r ^ k * TauCeti.Real.erfc r) atTop (𝓝 0) := by
  have hbd := (tendsto_pow_mul_exp_neg_sq_atTop k).const_mul (Real.exp 1)
  rw [mul_zero] at hbd
  refine squeeze_zero' ?_ ?_ hbd
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    exact mul_nonneg (pow_nonneg hr k) (TauCeti.Real.erfc_pos r).le
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    exact (mul_le_mul_of_nonneg_left (erfc_le_exp_one_mul_exp_neg_sq hr)
      (pow_nonneg hr k)).trans_eq (by ring)

private lemma integrableOn_Ioi_pow_mul_erfc (k : ℕ) :
    IntegrableOn (fun r : ℝ ↦ r ^ k * TauCeti.Real.erfc r) (Ioi 0) := by
  have hk : (-1 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg k)
  have hgauss : IntegrableOn (fun r : ℝ ↦ Real.exp 1 * (r ^ k * Real.exp (-r ^ 2))) (Ioi 0) :=
    ((integrableOn_rpow_mul_exp_neg_mul_sq one_pos hk).congr_fun
      (fun r _ ↦ by simp [Real.rpow_natCast]) measurableSet_Ioi).const_mul (Real.exp 1)
  refine hgauss.mono' ((continuous_pow k).mul TauCeti.Real.continuous_erfc).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr0 : 0 ≤ r := hr.out.le
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr0 k) (TauCeti.Real.erfc_pos r).le)]
  exact (mul_le_mul_of_nonneg_left (erfc_le_exp_one_mul_exp_neg_sq hr0)
    (pow_nonneg hr0 k)).trans_eq (by ring)

private lemma integrableOn_Ioi_pow_mul_exp_neg_sq (k : ℕ) :
    IntegrableOn (fun r : ℝ ↦ r ^ k * Real.exp (-r ^ 2)) (Ioi 0) :=
  (integrableOn_rpow_mul_exp_neg_mul_sq one_pos
    (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg k))).congr_fun
    (fun r _ ↦ by simp [Real.rpow_natCast]) measurableSet_Ioi

private lemma hasDerivAt_pow_mul_exp_neg_sq (k : ℕ) (r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t ^ k * Real.exp (-t ^ 2))
      (((k : ℝ) * r ^ (k - 1) - 2 * r ^ (k + 1)) * Real.exp (-r ^ 2)) r := by
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2)) (-2 * r * Real.exp (-r ^ 2)) r := by
    simpa [mul_comm] using ((hasDerivAt_pow 2 r).neg).exp
  refine ((hasDerivAt_pow k r).mul hexp).congr_deriv ?_
  cases k with
  | zero => simp
  | succ m => simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]; ring

private lemma hasDerivAt_id_mul_erfc (r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t * TauCeti.Real.erfc t)
      (TauCeti.Real.erfc r - (2 / Real.sqrt Real.pi) * r * Real.exp (-r ^ 2)) r := by
  refine ((hasDerivAt_id' r).mul (TauCeti.Real.hasDerivAt_erfc r)).congr_deriv ?_; ring

private lemma hasDerivAt_pow_three_div_three_mul_erfc (r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (t ^ 3 / 3) * TauCeti.Real.erfc t)
      (r ^ 2 * TauCeti.Real.erfc r -
        (2 / (3 * Real.sqrt Real.pi)) * r ^ 3 * Real.exp (-r ^ 2)) r := by
  refine (((hasDerivAt_pow 3 r).div_const 3).mul (TauCeti.Real.hasDerivAt_erfc r)).congr_deriv ?_
  ring

private lemma erf_eq_one_sub_erfc (r : ℝ) : TauCeti.Real.erf r = 1 - TauCeti.Real.erfc r := by
  rw [TauCeti.Real.erfc_def]; ring

private lemma tendsto_pow_three_div_three_mul_erfc_atTop :
    Tendsto (fun r : ℝ ↦ (r ^ 3 / 3) * TauCeti.Real.erfc r) atTop (𝓝 0) := by
  have h := (tendsto_pow_mul_erfc_atTop 3).div_const (3 : ℝ)
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards with r; ring

/-- Vanishing zeroth radial moment of $1 - s_1^\sharp$ on $(0, \infty)$. -/
theorem integral_Ioi_one_sub_sharpSmoothS1 :
    ∫ r in Set.Ioi (0 : ℝ), (1 - sharpSmoothS1 r) = 0 := by
  let F : ℝ → ℝ := fun r ↦
    r * TauCeti.Real.erfc r - (2 / (3 * Real.sqrt Real.pi)) * (r ^ 2 * Real.exp (-r ^ 2))
  have hderiv (r : ℝ) : HasDerivAt F (1 - sharpSmoothS1 r) r := by
    refine ((hasDerivAt_id_mul_erfc r).fun_sub
      ((hasDerivAt_pow_mul_exp_neg_sq 2 r).const_mul (2 / (3 * Real.sqrt Real.pi)))).congr_deriv ?_
    simp only [sharpSmoothS1_def, erf_eq_one_sub_erfc, Nat.cast_ofNat]; ring
  have hint : IntegrableOn (fun r : ℝ ↦ 1 - sharpSmoothS1 r) (Ioi 0) :=
    ((integrableOn_Ioi_pow_mul_erfc 0).sub
      ((((integrableOn_Ioi_pow_mul_exp_neg_sq 1).const_mul 5).sub
        ((integrableOn_Ioi_pow_mul_exp_neg_sq 3).const_mul 2)).const_mul
        (2 / (3 * Real.sqrt Real.pi)))).congr_fun
      (fun r _ ↦ by
        dsimp only [Pi.sub_apply]; rw [sharpSmoothS1_def, erf_eq_one_sub_erfc]; simp; ring)
      measurableSet_Ioi
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ ↦ r * TauCeti.Real.erfc r) atTop (𝓝 0) := by
      simpa using tendsto_pow_mul_erfc_atTop 1
    simpa [F, mul_zero] using h1.sub
      ((tendsto_pow_mul_exp_neg_sq_atTop 2).const_mul (2 / (3 * Real.sqrt Real.pi)))
  simpa [show F 0 = 0 by simp [F]] using
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun r _ ↦ hderiv r) hint hlim

/-- Vanishing second radial moment of $1 - s_1^\sharp$ on $(0, \infty)$. -/
theorem integral_Ioi_sq_mul_one_sub_sharpSmoothS1 :
    ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * (1 - sharpSmoothS1 r) = 0 := by
  let F : ℝ → ℝ := fun r ↦
    (r ^ 3 / 3) * TauCeti.Real.erfc r -
      (2 / (3 * Real.sqrt Real.pi)) * (r ^ 4 * Real.exp (-r ^ 2))
  have hderiv (r : ℝ) : HasDerivAt F (r ^ 2 * (1 - sharpSmoothS1 r)) r := by
    refine ((hasDerivAt_pow_three_div_three_mul_erfc r).fun_sub
      ((hasDerivAt_pow_mul_exp_neg_sq 4 r).const_mul (2 / (3 * Real.sqrt Real.pi)))).congr_deriv ?_
    simp only [sharpSmoothS1_def, erf_eq_one_sub_erfc, Nat.cast_ofNat]; ring
  have hint : IntegrableOn (fun r : ℝ ↦ r ^ 2 * (1 - sharpSmoothS1 r)) (Ioi 0) :=
    ((integrableOn_Ioi_pow_mul_erfc 2).sub
      ((((integrableOn_Ioi_pow_mul_exp_neg_sq 3).const_mul 5).sub
        ((integrableOn_Ioi_pow_mul_exp_neg_sq 5).const_mul 2)).const_mul
        (2 / (3 * Real.sqrt Real.pi)))).congr_fun
      (fun r _ ↦ by
        dsimp only [Pi.sub_apply]; rw [sharpSmoothS1_def, erf_eq_one_sub_erfc]; ring)
      measurableSet_Ioi
  have hlim : Tendsto F atTop (𝓝 0) := by
    simpa [F, mul_zero] using tendsto_pow_three_div_three_mul_erfc_atTop.sub
      ((tendsto_pow_mul_exp_neg_sq_atTop 4).const_mul (2 / (3 * Real.sqrt Real.pi)))
  simpa [show F 0 = 0 by simp [F]] using
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun r _ ↦ hderiv r) hint hlim

/-- Vanishing zeroth radial moment of $1 - s_2^\sharp$ on $(0, \infty)$. -/
theorem integral_Ioi_one_sub_sharpSmoothS2 :
    ∫ r in Set.Ioi (0 : ℝ), (1 - sharpSmoothS2 r) = 0 := by
  let F : ℝ → ℝ := fun r ↦
    r * TauCeti.Real.erfc r + (2 / (3 * Real.sqrt Real.pi)) *
      (3 * (r ^ 2 * Real.exp (-r ^ 2)) - 2 * (r ^ 4 * Real.exp (-r ^ 2)))
  have hderiv (r : ℝ) : HasDerivAt F (1 - sharpSmoothS2 r) r := by
    refine ((hasDerivAt_id_mul_erfc r).fun_add
      ((((hasDerivAt_pow_mul_exp_neg_sq 2 r).const_mul 3).fun_sub
        ((hasDerivAt_pow_mul_exp_neg_sq 4 r).const_mul 2)).const_mul
        (2 / (3 * Real.sqrt Real.pi)))).congr_deriv ?_
    simp only [sharpSmoothS2_def, erf_eq_one_sub_erfc, Nat.cast_ofNat]; ring
  have hint : IntegrableOn (fun r : ℝ ↦ 1 - sharpSmoothS2 r) (Ioi 0) :=
    ((integrableOn_Ioi_pow_mul_erfc 0).add
      (((((integrableOn_Ioi_pow_mul_exp_neg_sq 1).const_mul 3).sub
        ((integrableOn_Ioi_pow_mul_exp_neg_sq 3).const_mul 14)).add
        ((integrableOn_Ioi_pow_mul_exp_neg_sq 5).const_mul 4)).const_mul
        (2 / (3 * Real.sqrt Real.pi)))).congr_fun
      (fun r _ ↦ by
        dsimp only [Pi.add_apply]; rw [sharpSmoothS2_def, erf_eq_one_sub_erfc]; simp; ring)
      measurableSet_Ioi
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ ↦ r * TauCeti.Real.erfc r) atTop (𝓝 0) := by
      simpa using tendsto_pow_mul_erfc_atTop 1
    have h2 := (((tendsto_pow_mul_exp_neg_sq_atTop 2).const_mul 3).sub
      ((tendsto_pow_mul_exp_neg_sq_atTop 4).const_mul 2)).const_mul (2 / (3 * Real.sqrt Real.pi))
    simpa [F, mul_zero] using h1.add h2
  simpa [show F 0 = 0 by simp [F]] using
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun r _ ↦ hderiv r) hint hlim

/-- Vanishing second radial moment of $1 - s_2^\sharp$ on $(0, \infty)$. -/
theorem integral_Ioi_sq_mul_one_sub_sharpSmoothS2 :
    ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * (1 - sharpSmoothS2 r) = 0 := by
  let F : ℝ → ℝ := fun r ↦
    (r ^ 3 / 3) * TauCeti.Real.erfc r + (2 / (3 * Real.sqrt Real.pi)) *
      (r ^ 4 * Real.exp (-r ^ 2) - 2 * (r ^ 6 * Real.exp (-r ^ 2)))
  have hderiv (r : ℝ) : HasDerivAt F (r ^ 2 * (1 - sharpSmoothS2 r)) r := by
    refine ((hasDerivAt_pow_three_div_three_mul_erfc r).fun_add
      (((hasDerivAt_pow_mul_exp_neg_sq 4 r).fun_sub
        ((hasDerivAt_pow_mul_exp_neg_sq 6 r).const_mul 2)).const_mul
        (2 / (3 * Real.sqrt Real.pi)))).congr_deriv ?_
    simp only [sharpSmoothS2_def, erf_eq_one_sub_erfc, Nat.cast_ofNat]; ring
  have hint : IntegrableOn (fun r : ℝ ↦ r ^ 2 * (1 - sharpSmoothS2 r)) (Ioi 0) :=
    ((integrableOn_Ioi_pow_mul_erfc 2).add
      (((((integrableOn_Ioi_pow_mul_exp_neg_sq 3).const_mul 3).sub
        ((integrableOn_Ioi_pow_mul_exp_neg_sq 5).const_mul 14)).add
        ((integrableOn_Ioi_pow_mul_exp_neg_sq 7).const_mul 4)).const_mul
        (2 / (3 * Real.sqrt Real.pi)))).congr_fun
      (fun r _ ↦ by
        dsimp only [Pi.add_apply, Pi.sub_apply]
        rw [sharpSmoothS2_def, erf_eq_one_sub_erfc]; ring)
      measurableSet_Ioi
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h2 := ((tendsto_pow_mul_exp_neg_sq_atTop 4).sub
      ((tendsto_pow_mul_exp_neg_sq_atTop 6).const_mul 2)).const_mul (2 / (3 * Real.sqrt Real.pi))
    simpa [F, mul_zero] using tendsto_pow_three_div_three_mul_erfc_atTop.add h2
  simpa [show F 0 = 0 by simp [F]] using
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun r _ ↦ hderiv r) hint hlim

/-- Vanishing second radial moment of $1 - s_3^\sharp$ on $(0, \infty)$. -/
theorem integral_Ioi_sq_mul_one_sub_sharpSmoothS3 :
    ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * (1 - sharpSmoothS3 r) = 0 := by
  let F : ℝ → ℝ := fun r ↦
    (r ^ 3 / 3) * TauCeti.Real.erfc r + (2 / (9 * Real.sqrt Real.pi)) *
      (3 * (r ^ 4 * Real.exp (-r ^ 2)) + 2 * (r ^ 6 * Real.exp (-r ^ 2)))
  have hderiv (r : ℝ) : HasDerivAt F (r ^ 2 * (1 - sharpSmoothS3 r)) r := by
    refine ((hasDerivAt_pow_three_div_three_mul_erfc r).fun_add
      ((((hasDerivAt_pow_mul_exp_neg_sq 4 r).const_mul 3).fun_add
        ((hasDerivAt_pow_mul_exp_neg_sq 6 r).const_mul 2)).const_mul
        (2 / (9 * Real.sqrt Real.pi)))).congr_deriv ?_
    simp only [sharpSmoothS3_def, erf_eq_one_sub_erfc, Nat.cast_ofNat]; ring
  have hint : IntegrableOn (fun r : ℝ ↦ r ^ 2 * (1 - sharpSmoothS3 r)) (Ioi 0) :=
    ((integrableOn_Ioi_pow_mul_erfc 2).add
      (((((integrableOn_Ioi_pow_mul_exp_neg_sq 3).const_mul 9).add
        ((integrableOn_Ioi_pow_mul_exp_neg_sq 5).const_mul 6)).sub
        ((integrableOn_Ioi_pow_mul_exp_neg_sq 7).const_mul 4)).const_mul
        (2 / (9 * Real.sqrt Real.pi)))).congr_fun
      (fun r _ ↦ by
        dsimp only [Pi.add_apply, Pi.sub_apply]
        rw [sharpSmoothS3_def, erf_eq_one_sub_erfc]; ring)
      measurableSet_Ioi
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h2 := (((tendsto_pow_mul_exp_neg_sq_atTop 4).const_mul 3).add
      ((tendsto_pow_mul_exp_neg_sq_atTop 6).const_mul 2)).const_mul (2 / (9 * Real.sqrt Real.pi))
    simpa [F, mul_zero] using tendsto_pow_three_div_three_mul_erfc_atTop.add h2
  simpa [show F 0 = 0 by simp [F]] using
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun r _ ↦ hderiv r) hint hlim

end Papers.arxiv_2507_00156

end
