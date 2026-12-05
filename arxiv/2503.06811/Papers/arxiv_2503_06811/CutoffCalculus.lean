module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Messoud Efendiev, Vitali Vougalter, "On the
   well-posedness of a certain model with the bi-Laplacian appearing in the Mathematical
   Biology", arXiv:2503.06811, https://arxiv.org/abs/2503.06811. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.06811/README.md.
-/

public import Papers.arxiv_2503_06811.BiLaplacianSemigroup

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.Floor
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Frequency-Cutoff Projections, Semigroup FTC, and Drift Multiplier Splitting

This module formalizes compact frequency-band projections on `L²(ℝ; ℂ)`, the fundamental theorem
of calculus for the cutoff bi-Laplacian semigroup `semigroupCLM`, and the low/high-frequency
bounded multiplier splitting of the drift derivative `∂_x` (`i p`) into `L²(ℝ; ℝ)` and
fourth-derivative components (`\label{hf}`, `\label{duh}`) in Efendiev and Vougalter
(`arXiv:2503.06811`, Sections 1–2):

1. **Frequency-band cutoffs and semigroup FTC**:
   * `cutoffCLM`, `cutoffPow4CLM`, `cutoffSymbCLM`, `cutoffExpCLM`, `cutoffProj`,
     `cutoffSymbProj`: bounded Fourier truncation operators on `|p| ≤ R`, completeness extraction
     (`eq_of_forall_cutoffCLM`, `ae_pow4_of_forall_cutoffCLM`), and strong differentiation of the
     cutoff semigroup `integral_cutoffSymb_semigroup`.
2. **Low/high-frequency drift splitting and Bochner linear combinations**:
   * `dx1ValCLM`, `dx1Dx4CLM`, and `realFourierLp_dx1Split_ae`: decomposition of `i p` on `ℝ` into
     `i p · 1_{|p| ≤ 1}` and `(i / p³) · p⁴ · 1_{|p| > 1}` as bounded operators on `L²(ℝ; ℝ)`.
   * `cutoffProj_biLaplacian_eq` and `coeFn_linearComb_bochner_ae`.

## Main declarations

* `Papers.«arxiv-2503.06811».cutoffBound`, `Papers.«arxiv-2503.06811».cutoffCLM`,
  `Papers.«arxiv-2503.06811».cutoffPow4CLM`, `Papers.«arxiv-2503.06811».cutoffSymbCLM`
* `Papers.«arxiv-2503.06811».cutoffProj`, `Papers.«arxiv-2503.06811».cutoffSymbProj`
* `Papers.«arxiv-2503.06811».integral_cutoffSymb_semigroup`
* `Papers.«arxiv-2503.06811».dx1ValCLM`, `Papers.«arxiv-2503.06811».dx1Dx4CLM`,
  `Papers.«arxiv-2503.06811».realFourierLp_dx1Split_ae`,
  `Papers.«arxiv-2503.06811».cutoffProj_biLaplacian_eq`

## Source correspondence

* `main.tex` (Sections 1–2):
  * `\label{hf}`, `\label{duh}`: `cutoffSymbProj`, `integral_cutoffSymb_semigroup`,
    `cutoffProj_biLaplacian_eq`
  * `\label{bupt12}` & lines 966–976: `dx1ValCLM`, `dx1Dx4CLM`, `realFourierLp_dx1Split_ae`
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2503_06811

/-! ### Section 1: Frequency-band cutoff operators and semigroup differentiation -/

/-- Frequency truncation `p ↦ if |p| ≤ R then f p else 0`. -/
def freqCutoff (R : ℝ) (f : ℝ → ℂ) (p : ℝ) : ℂ :=
  if |p| ≤ R then f p else 0

/-- Definitional unfolding of `freqCutoff`. -/
theorem freqCutoff_def (R : ℝ) (f : ℝ → ℂ) (p : ℝ) :
    freqCutoff R f p = if |p| ≤ R then f p else 0 := by
  unfold freqCutoff; rfl

/-- Pointwise evaluation formula for `freqCutoff`. -/
@[simp]
theorem freqCutoff_apply (R : ℝ) (f : ℝ → ℂ) (p : ℝ) :
    freqCutoff R f p = if |p| ≤ R then f p else 0 := by
  unfold freqCutoff; rfl

/-- Bounded Fourier cutoff multiplier on `L²(ℝ; ℂ)` restricting a continuous symbol `f` to
`|p| ≤ R`. -/
def freqCutoffCLM (R : ℝ) (f : ℝ → ℂ) (hf : Continuous f) (C : ℝ) (hC : 0 ≤ C)
    (hfb : ∀ p : ℝ, |p| ≤ R → ‖f p‖ ≤ C) :
    MeasureTheory.Lp ℂ 2 (volume : Measure ℝ) →L[ℂ]
      MeasureTheory.Lp ℂ 2 (volume : Measure ℝ) :=
  complexMultiplierCLM (freqCutoff R f)
    ((hf.measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      measurable_const).aestronglyMeasurable) C hC fun p ↦ by
    rw [freqCutoff_def]; split_ifs with hp; exacts [hfb p hp, by simpa using hC]

/-- Almost-everywhere evaluation formula for `freqCutoffCLM`. -/
theorem coeFn_freqCutoffCLM (R : ℝ) (f : ℝ → ℂ) (hf : Continuous f) (C : ℝ) (hC : 0 ≤ C)
    (hfb : ∀ p : ℝ, |p| ≤ R → ‖f p‖ ≤ C) (g : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) :
    (freqCutoffCLM R f hf C hC hfb g : ℝ → ℂ) =ᵐ[volume] fun p ↦ freqCutoff R f p * g p := by
  unfold freqCutoffCLM; exact coeFn_complexMultiplierCLM _ _ _ _ _ g

/-- Uniform upper bound `(max R 0)⁴ + |b| max R 0 + |a|` on `‖biLaplacianSymbol a b p‖` for
`|p| ≤ R`. -/
def cutoffBound (a b R : ℝ) : ℝ := (max R 0) ^ 4 + |b| * max R 0 + |a|

/-- Definitional unfolding of `cutoffBound`. -/
theorem cutoffBound_def (a b R : ℝ) :
    cutoffBound a b R = (max R 0) ^ 4 + |b| * max R 0 + |a| := by
  unfold cutoffBound; rfl

/-- Nonnegativity of `cutoffBound a b R`. -/
theorem cutoffBound_nonneg (a b R : ℝ) : 0 ≤ cutoffBound a b R := by
  rw [cutoffBound_def]; positivity

/-- Bound `‖biLaplacianSymbol a b p‖ ≤ cutoffBound a b R` on the frequency band `|p| ≤ R`. -/
theorem norm_biLaplacianSymbol_le (a b R p : ℝ) (hp : |p| ≤ R) :
    ‖biLaplacianSymbol a b p‖ ≤ cutoffBound a b R := by
  rw [biLaplacianSymbol_def, cutoffBound_def]
  have hmax : |p| ≤ max R 0 := hp.trans (le_max_left R 0)
  have h1 : ‖-(p : ℂ) ^ 4‖ ≤ (max R 0) ^ 4 := by
    rw [norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg p) hmax 4
  have h2 : ‖Complex.I * (b : ℂ) * (p : ℂ)‖ ≤ |b| * max R 0 := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hmax (abs_nonneg b)
  have h3 : ‖(a : ℂ)‖ ≤ |a| := by rw [Complex.norm_real, Real.norm_eq_abs]
  linarith [norm_add_le (-(p : ℂ) ^ 4 + Complex.I * (b : ℂ) * (p : ℂ)) (a : ℂ),
    norm_add_le (-(p : ℂ) ^ 4) (Complex.I * (b : ℂ) * (p : ℂ))]

/-- Frequency-band indicator projection on `L²(ℝ; ℂ)` onto `|p| ≤ R`. -/
def cutoffCLM (R : ℝ) :
    MeasureTheory.Lp ℂ 2 (volume : Measure ℝ) →L[ℂ]
      MeasureTheory.Lp ℂ 2 (volume : Measure ℝ) :=
  freqCutoffCLM R (fun _ ↦ 1) continuous_const 1 zero_le_one fun _ _ ↦ by simp

/-- Frequency-band multiplier `p ↦ p⁴ · 1_{|p| ≤ R}` on `L²(ℝ; ℂ)`. -/
def cutoffPow4CLM (R : ℝ) :
    MeasureTheory.Lp ℂ 2 (volume : Measure ℝ) →L[ℂ]
      MeasureTheory.Lp ℂ 2 (volume : Measure ℝ) :=
  freqCutoffCLM R (fun p : ℝ ↦ (p : ℂ) ^ 4) (Complex.continuous_ofReal.pow 4) ((max R 0) ^ 4)
    (by positivity) fun p hp ↦ by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg p) (hp.trans (le_max_left R 0)) 4

/-- Frequency-band multiplier `p ↦ (-p⁴ + ibp + a) · 1_{|p| ≤ R}` on `L²(ℝ; ℂ)`. -/
def cutoffSymbCLM (a b R : ℝ) :
    MeasureTheory.Lp ℂ 2 (volume : Measure ℝ) →L[ℂ]
      MeasureTheory.Lp ℂ 2 (volume : Measure ℝ) :=
  freqCutoffCLM R (biLaplacianSymbol a b) (continuous_biLaplacianSymbol a b)
    (cutoffBound a b R) (cutoffBound_nonneg a b R) (norm_biLaplacianSymbol_le a b R)

private def cutoffExpCLM (a b R τ : ℝ) :=
  freqCutoffCLM R (fun p : ℝ ↦ Complex.exp ((τ : ℂ) * biLaplacianSymbol a b p))
    (Complex.continuous_exp.comp (continuous_const.mul (continuous_biLaplacianSymbol a b)))
    (Real.exp (|τ| * cutoffBound a b R)) (Real.exp_nonneg _) fun p hp ↦ by
      rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_biLaplacianSymbol_le a b R p hp) (abs_nonneg τ)

/-- Real-linear composition `cutoffCLM R ∘ realFourierLp` on `L²(ℝ; ℝ)`. -/
def cutoffProj (R : ℝ) :
    MeasureTheory.Lp ℝ 2 (volume : Measure ℝ) →L[ℝ]
      MeasureTheory.Lp ℂ 2 (volume : Measure ℝ) :=
  (cutoffCLM R).restrictScalars ℝ ∘L realFourierLp.toContinuousLinearMap

/-- Real-linear composition `cutoffSymbCLM a b R ∘ realFourierLp` on `L²(ℝ; ℝ)`. -/
def cutoffSymbProj (a b R : ℝ) :
    MeasureTheory.Lp ℝ 2 (volume : Measure ℝ) →L[ℝ]
      MeasureTheory.Lp ℂ 2 (volume : Measure ℝ) :=
  (cutoffSymbCLM a b R).restrictScalars ℝ ∘L realFourierLp.toContinuousLinearMap

/-- Evaluation formula for `cutoffProj`. -/
@[simp]
theorem cutoffProj_apply (R : ℝ) (w : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)) :
    cutoffProj R w = cutoffCLM R (realFourierLp w) := by
  unfold cutoffProj; rfl

/-- Evaluation formula for `cutoffSymbProj`. -/
@[simp]
theorem cutoffSymbProj_apply (a b R : ℝ) (w : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)) :
    cutoffSymbProj a b R w = cutoffSymbCLM a b R (realFourierLp w) := by
  unfold cutoffSymbProj; rfl

/-- Almost-everywhere evaluation formula for `cutoffCLM`. -/
theorem coeFn_cutoffCLM (R : ℝ) (g : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) :
    (cutoffCLM R g : ℝ → ℂ) =ᵐ[volume] fun p ↦ freqCutoff R (fun _ ↦ 1) p * g p := by
  unfold cutoffCLM; exact coeFn_freqCutoffCLM _ _ _ _ _ _ g

/-- Almost-everywhere evaluation formula for `cutoffPow4CLM`. -/
theorem coeFn_cutoffPow4CLM (R : ℝ) (g : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) :
    (cutoffPow4CLM R g : ℝ → ℂ) =ᵐ[volume]
      fun p ↦ freqCutoff R (fun q : ℝ ↦ (q : ℂ) ^ 4) p * g p := by
  unfold cutoffPow4CLM; exact coeFn_freqCutoffCLM _ _ _ _ _ _ g

private lemma coeFn_cutoffSymbCLM (a b R : ℝ) (g : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) :
    (cutoffSymbCLM a b R g : ℝ → ℂ) =ᵐ[volume]
      fun p ↦ freqCutoff R (biLaplacianSymbol a b) p * g p := by
  unfold cutoffSymbCLM; exact coeFn_freqCutoffCLM _ _ _ _ _ _ g

private lemma coeFn_cutoffExpCLM (a b R τ : ℝ) (g : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) :
    (cutoffExpCLM a b R τ g : ℝ → ℂ) =ᵐ[volume]
      fun p ↦ freqCutoff R (fun q ↦ Complex.exp ((τ : ℂ) * biLaplacianSymbol a b q)) p * g p := by
  unfold cutoffExpCLM; exact coeFn_freqCutoffCLM _ _ _ _ _ _ g

/-- Norm bound `‖cutoffSymbCLM a b R g‖ ≤ cutoffBound a b R * ‖g‖`. -/
theorem norm_cutoffSymbCLM_le (a b R : ℝ)
    (g : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) :
    ‖cutoffSymbCLM a b R g‖ ≤ cutoffBound a b R * ‖g‖ := by
  refine ((cutoffSymbCLM a b R).le_opNorm g).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  unfold cutoffSymbCLM freqCutoffCLM; exact norm_complexMultiplierCLM_le _ _ _ _ _

/-- Two elements of `L²(ℝ; ℂ)` whose frequency cutoffs agree on all balls `|p| ≤ n + 1` are
equal. -/
theorem eq_of_forall_cutoffCLM {f g : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)}
    (h : ∀ n : ℕ, cutoffCLM ((n : ℝ) + 1) f = cutoffCLM ((n : ℝ) + 1) g) : f = g := by
  have hae : ∀ n : ℕ, ∀ᵐ p ∂(volume : Measure ℝ),
      freqCutoff ((n : ℝ) + 1) (fun _ ↦ 1) p * f p =
        freqCutoff ((n : ℝ) + 1) (fun _ ↦ 1) p * g p := fun n ↦ by
    have hcoe : (cutoffCLM ((n : ℝ) + 1) f : ℝ → ℂ) =ᵐ[volume] cutoffCLM ((n : ℝ) + 1) g := by
      rw [h n]
    filter_upwards [hcoe, coeFn_cutoffCLM _ f, coeFn_cutoffCLM _ g] with p hp h1 h2
    exact h1.symm.trans (hp.trans h2)
  apply MeasureTheory.Lp.ext; filter_upwards [ae_all_iff.mpr hae] with p hp
  simpa [freqCutoff_def, (Nat.lt_floor_add_one |p|).le] using hp ⌊|p|⌋₊

/-- Extracting the pointwise a.e. relation `f₄ p = p⁴ f₀ p` from frequency-cutoff identities across
all radii `n + 1`. -/
theorem ae_pow4_of_forall_cutoffCLM {f₀ f₄ : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)}
    (h : ∀ n : ℕ, cutoffCLM ((n : ℝ) + 1) f₄ = cutoffPow4CLM ((n : ℝ) + 1) f₀) :
    ∀ᵐ p ∂(volume : Measure ℝ), f₄ p = (p : ℂ) ^ 4 * f₀ p := by
  have hae : ∀ n : ℕ, ∀ᵐ p ∂(volume : Measure ℝ),
      freqCutoff ((n : ℝ) + 1) (fun _ ↦ 1) p * f₄ p =
        freqCutoff ((n : ℝ) + 1) (fun q : ℝ ↦ (q : ℂ) ^ 4) p * f₀ p := fun n ↦ by
    have hcoe : (cutoffCLM ((n : ℝ) + 1) f₄ : ℝ → ℂ) =ᵐ[volume]
        cutoffPow4CLM ((n : ℝ) + 1) f₀ := by rw [h n]
    filter_upwards [hcoe, coeFn_cutoffCLM _ f₄, coeFn_cutoffPow4CLM _ f₀] with p hp h1 h2
    exact h1.symm.trans (hp.trans h2)
  filter_upwards [ae_all_iff.mpr hae] with p hp
  simpa [freqCutoff_def, (Nat.lt_floor_add_one |p|).le] using hp ⌊|p|⌋₊

/-- Idempotence of the cutoff projector under `cutoffSymbCLM`. -/
theorem cutoffSymbCLM_cutoffCLM (a b R : ℝ)
    (g : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) :
    cutoffSymbCLM a b R (cutoffCLM R g) = cutoffSymbCLM a b R g := by
  apply MeasureTheory.Lp.ext
  filter_upwards [coeFn_cutoffSymbCLM a b R (cutoffCLM R g), coeFn_cutoffCLM R g,
    coeFn_cutoffSymbCLM a b R g] with p h1 h2 h3
  rw [h1, h2, h3]; rw [freqCutoff_def, freqCutoff_def]; split_ifs <;> simp

private lemma cutoffExpCLM_eq_cutoffCLM_semigroup (a b : ℝ) (ha : 0 ≤ a) (R : ℝ) {τ : ℝ}
    (hτ : 0 ≤ τ) (w : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)) :
    cutoffExpCLM a b R τ (realFourierLp w) = cutoffProj R (semigroupCLM a b ha τ w) := by
  apply MeasureTheory.Lp.ext
  filter_upwards [coeFn_cutoffExpCLM a b R τ (realFourierLp w),
    coeFn_cutoffCLM R (realFourierLp (semigroupCLM a b ha τ w)),
    realFourierLp_semigroupCLM_ae a b ha τ w] with p h1 h2 h3
  change (cutoffExpCLM a b R τ (realFourierLp w) : ℝ → ℂ) p =
    (cutoffCLM R (realFourierLp (semigroupCLM a b ha τ w)) : ℝ → ℂ) p
  rw [h1, h2, h3, freqCutoff_def, freqCutoff_def, semigroupMult_def, max_eq_left hτ]
  split_ifs <;> simp

private lemma hasDerivAt_cutoffExpCLM (a b R : ℝ)
    (g : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) (r₀ : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ cutoffExpCLM a b R τ g)
      (cutoffSymbCLM a b R (cutoffExpCLM a b R r₀ g)) r₀ := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
  let CR := cutoffBound a b R; have hCR : 0 ≤ CR := cutoffBound_nonneg a b R
  let K : ℝ := Real.exp (|r₀| * CR) * CR ^ 2 * ‖g‖
  have hK : 0 ≤ K := by positivity
  have hCR1 : 0 < CR + 1 := by linarith
  have hK1 : 0 < K + 1 := by linarith
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min (inv_pos.mpr hCR1) (div_pos hc hK1))]
    with h hh
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
  have hh1 : |h| * (CR + 1) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (hh.le.trans (min_le_left _ _)) hCR1.le).trans_eq
      (inv_mul_cancel₀ hCR1.ne')
  have hhK : K * |h| ≤ c := by
    calc K * |h| ≤ (K + 1) * |h| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg h)
      _ ≤ (K + 1) * (c / (K + 1)) :=
          mul_le_mul_of_nonneg_left (hh.le.trans (min_le_right _ _)) hK1.le
      _ = c := mul_div_cancel₀ c hK1.ne'
  let err := cutoffExpCLM a b R (r₀ + h) g - cutoffExpCLM a b R r₀ g -
    h • cutoffSymbCLM a b R (cutoffExpCLM a b R r₀ g)
  let scale : ℝ := Real.exp (|r₀| * CR) * CR ^ 2 * |h| ^ 2
  have hscale : 0 ≤ scale := by positivity
  have herr_le : ‖err‖ ≤ ‖scale • g‖ := by
    refine MeasureTheory.Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [
      MeasureTheory.Lp.coeFn_sub (cutoffExpCLM a b R (r₀ + h) g - cutoffExpCLM a b R r₀ g)
        (h • cutoffSymbCLM a b R (cutoffExpCLM a b R r₀ g)),
      MeasureTheory.Lp.coeFn_sub (cutoffExpCLM a b R (r₀ + h) g) (cutoffExpCLM a b R r₀ g),
      MeasureTheory.Lp.coeFn_smul h (cutoffSymbCLM a b R (cutoffExpCLM a b R r₀ g)),
      coeFn_cutoffExpCLM a b R (r₀ + h) g, coeFn_cutoffExpCLM a b R r₀ g,
      coeFn_cutoffSymbCLM a b R (cutoffExpCLM a b R r₀ g),
      MeasureTheory.Lp.coeFn_smul scale g]
      with p hs1 hs2 hsm1 hp1 hp2 hp3 hsm2
    change ‖err p‖ ≤ ‖(scale • g) p‖
    rw [hs1, Pi.sub_apply, hs2, Pi.sub_apply, hsm1, Pi.smul_apply, hp1, hp3, hp2, hsm2,
      Pi.smul_apply, Complex.real_smul, Complex.real_smul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hscale]
    by_cases hp : |p| ≤ R
    · have hlam : ‖biLaplacianSymbol a b p‖ ≤ CR := norm_biLaplacianSymbol_le a b R p hp
      have hexp_h : ‖(h : ℂ) * biLaplacianSymbol a b p‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left (hlam.trans (by linarith)) (abs_nonneg h)).trans hh1
      have hdiff_id :
          freqCutoff R (fun q ↦ Complex.exp (((r₀ + h : ℝ) : ℂ) * biLaplacianSymbol a b q)) p *
              g p -
            freqCutoff R (fun q ↦ Complex.exp ((r₀ : ℂ) * biLaplacianSymbol a b q)) p * g p -
            (h : ℂ) * (freqCutoff R (biLaplacianSymbol a b) p *
              (freqCutoff R (fun q ↦ Complex.exp ((r₀ : ℂ) * biLaplacianSymbol a b q)) p *
                g p)) =
            (Complex.exp ((r₀ : ℂ) * biLaplacianSymbol a b p) *
              (Complex.exp ((h : ℂ) * biLaplacianSymbol a b p) - 1 -
                (h : ℂ) * biLaplacianSymbol a b p)) * g p := by
        simp only [freqCutoff_apply, hp, ↓reduceIte, Complex.ofReal_add, add_mul, Complex.exp_add]
        ring
      have hr0_le : ‖Complex.exp ((r₀ : ℂ) * biLaplacianSymbol a b p)‖ ≤
          Real.exp (|r₀| * CR) := by
        rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left hlam (abs_nonneg r₀)
      have hh_sq : ‖Complex.exp ((h : ℂ) * biLaplacianSymbol a b p) - 1 -
          (h : ℂ) * biLaplacianSymbol a b p‖ ≤ CR ^ 2 * |h| ^ 2 := by
        refine (Complex.norm_exp_sub_one_sub_id_le hexp_h).trans ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_comm (|h| ^ 2)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hlam 2) (sq_nonneg _)
      rw [hdiff_id, norm_mul, norm_mul]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul hr0_le hh_sq (norm_nonneg _)
        (Real.exp_pos _).le) (norm_nonneg _)).trans_eq (by dsimp only [scale]; ring)
    · simp [freqCutoff_apply, hp, mul_nonneg hscale (norm_nonneg _)]
  change ‖err‖ ≤ c * ‖h‖; rw [Real.norm_eq_abs]
  calc ‖err‖ ≤ scale * ‖g‖ := herr_le.trans_eq (by rw [norm_smul, Real.norm_of_nonneg hscale])
    _ = (K * |h|) * |h| := by dsimp only [scale, K]; ring
    _ ≤ c * |h| := mul_le_mul_of_nonneg_right hhK (abs_nonneg h)

/-- Fundamental theorem of calculus for the frequency-cutoff linear semigroup:
`cutoffProj R (semigroupCLM a b ha t w) - cutoffProj R w =`
`∫ r in 0..t, cutoffSymbProj a b R (semigroupCLM a b ha r w)`. -/
theorem integral_cutoffSymb_semigroup (a b : ℝ) (ha : 0 ≤ a) (R : ℝ) {t : ℝ}
    (ht : 0 ≤ t) (w : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)) :
    cutoffProj R (semigroupCLM a b ha t w) - cutoffProj R w =
      ∫ r in (0 : ℝ)..t, cutoffSymbProj a b R (semigroupCLM a b ha r w) := by
  let F : ℝ → MeasureTheory.Lp ℂ 2 volume := fun τ ↦ cutoffExpCLM a b R τ (realFourierLp w)
  have hcontF : Continuous F :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_cutoffExpCLM a b R _ τ).continuousAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ _ ↦ hasDerivAt_cutoffExpCLM a b R (realFourierLp w) τ)
    (((cutoffSymbCLM a b R).continuous.comp hcontF).intervalIntegrable 0 t)
  have hcongr : ∫ τ in (0 : ℝ)..t, cutoffSymbCLM a b R (F τ) =
      ∫ r in (0 : ℝ)..t, cutoffSymbProj a b R (semigroupCLM a b ha r w) :=
    intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [Set.uIcc_of_le ht] at hτ
      change cutoffSymbCLM a b R (F τ) =
        cutoffSymbCLM a b R (realFourierLp (semigroupCLM a b ha τ w))
      rw [show F τ = cutoffProj R (semigroupCLM a b ha τ w) from
        cutoffExpCLM_eq_cutoffCLM_semigroup a b ha R hτ.1 w]
      exact cutoffSymbCLM_cutoffCLM a b R _
  have h0 : cutoffExpCLM a b R 0 (realFourierLp w) = cutoffProj R w := by
    have h := cutoffExpCLM_eq_cutoffCLM_semigroup a b ha R le_rfl w
    rwa [semigroupCLM_zero a b ha le_rfl w] at h
  rw [← hcongr, hftc, cutoffExpCLM_eq_cutoffCLM_semigroup a b ha R ht w, h0]

/-! ### Section 2: Drift multiplier splitting and Bochner linear combinations -/

private def dx1LowMult (p : ℝ) : ℂ := if |p| ≤ 1 then Complex.I * (p : ℂ) else 0
private def dx1HighMult (p : ℝ) : ℂ := if |p| ≤ 1 then 0 else Complex.I / (p : ℂ) ^ 3

/-- Low-frequency part `p ↦ i p · 1_{|p| ≤ 1}` of the spatial drift multiplier on `L²(ℝ; ℝ)`. -/
def dx1ValCLM :
    MeasureTheory.Lp ℝ 2 (volume : Measure ℝ) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (volume : Measure ℝ) :=
  realMultiplierCLM dx1LowMult
    (((continuous_const.mul Complex.continuous_ofReal).measurable.ite
      (measurableSet_le continuous_abs.measurable measurable_const)
      measurable_const).aestronglyMeasurable) 1 zero_le_one fun p ↦ by
      dsimp only [dx1LowMult]; split_ifs with hp
      · simpa [norm_mul, Complex.norm_I, Complex.norm_real] using hp
      · simp

/-- High-frequency part `p ↦ (i / p³) · 1_{|p| > 1}` acting on `∂_x^4 u` to recover the
high-frequency drift contribution in `L²(ℝ; ℝ)`. -/
def dx1Dx4CLM :
    MeasureTheory.Lp ℝ 2 (volume : Measure ℝ) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (volume : Measure ℝ) :=
  realMultiplierCLM dx1HighMult
    (measurable_const.ite (measurableSet_le continuous_abs.measurable measurable_const)
      (measurable_const.div (Complex.continuous_ofReal.pow 3).measurable)).aestronglyMeasurable
    1 zero_le_one fun p ↦ by
      dsimp only [dx1HighMult]; split_ifs with hp
      · simp
      · push Not at hp
        rw [norm_div, Complex.norm_I, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        exact div_le_one_of_le₀ (one_le_pow₀ hp.le) (by positivity)

private lemma realFourierLp_dx1ValCLM_ae (w : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)) :
    ∀ᵐ p ∂(volume : Measure ℝ),
      realFourierLp (dx1ValCLM w) p = dx1LowMult p * realFourierLp w p :=
  realFourierLp_realMultiplierCLM_ae _ _ _ _ _ (fun p ↦ by
    dsimp only [dx1LowMult]; rw [abs_neg]
    split_ifs <;> simp [Complex.conj_I, Complex.conj_ofReal]) w

private lemma realFourierLp_dx1Dx4CLM_ae (w : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)) :
    ∀ᵐ p ∂(volume : Measure ℝ),
      realFourierLp (dx1Dx4CLM w) p = dx1HighMult p * realFourierLp w p :=
  realFourierLp_realMultiplierCLM_ae _ _ _ _ _ (fun p ↦ by
    dsimp only [dx1HighMult]; rw [abs_neg]; split_ifs
    · simp
    · rw [Complex.ofReal_neg, Odd.neg_pow (by decide : Odd 3), div_neg, map_div₀,
        Complex.conj_I, map_pow, Complex.conj_ofReal, neg_div]) w

/-- Whenever `realFourierLp v4 p = p⁴ * realFourierLp v0 p` a.e., the sum
`dx1ValCLM v0 + dx1Dx4CLM v4` has Fourier transform `i p * realFourierLp v0 p` a.e. -/
theorem realFourierLp_dx1Split_ae {v0 v4 : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)}
    (h4 : ∀ᵐ p ∂(volume : Measure ℝ), realFourierLp v4 p = (p : ℂ) ^ 4 * realFourierLp v0 p) :
    ∀ᵐ p ∂(volume : Measure ℝ),
      realFourierLp (dx1ValCLM v0 + dx1Dx4CLM v4) p =
        Complex.I * (p : ℂ) * realFourierLp v0 p := by
  rw [map_add]
  filter_upwards [MeasureTheory.Lp.coeFn_add (realFourierLp (dx1ValCLM v0))
      (realFourierLp (dx1Dx4CLM v4)),
    realFourierLp_dx1ValCLM_ae v0, realFourierLp_dx1Dx4CLM_ae v4, h4] with p hadd hl hh hv4
  rw [hadd, Pi.add_apply, hl, hh, hv4]; dsimp only [dx1LowMult, dx1HighMult]
  split_ifs with hp
  · ring
  · push Not at hp
    have hp_ne : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_pos.mp (by linarith))
    field_simp [hp_ne]; ring

/-- Frequency-cutoff identity for the linear bi-Laplacian operator `-v4 + b • v1 + a • v0` under
the `p⁴` and `i p` Fourier laws. -/
theorem cutoffProj_biLaplacian_eq {a b R : ℝ}
    {v0 v4 v1 : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)}
    (h4 : ∀ᵐ p ∂(volume : Measure ℝ), realFourierLp v4 p = (p : ℂ) ^ 4 * realFourierLp v0 p)
    (h1 : ∀ᵐ p ∂(volume : Measure ℝ),
      realFourierLp v1 p = Complex.I * (p : ℂ) * realFourierLp v0 p) :
    cutoffProj R (-v4 + b • v1 + a • v0) = cutoffSymbProj a b R v0 := by
  let P := cutoffProj R; change P (-v4 + b • v1 + a • v0) = _
  simp only [map_add, map_neg, map_smul]; apply MeasureTheory.Lp.ext
  filter_upwards [MeasureTheory.Lp.coeFn_add (-P v4 + b • P v1) (a • P v0),
    MeasureTheory.Lp.coeFn_add (-P v4) (b • P v1), MeasureTheory.Lp.coeFn_neg (P v4),
    MeasureTheory.Lp.coeFn_smul b (P v1), MeasureTheory.Lp.coeFn_smul a (P v0),
    coeFn_cutoffCLM R (realFourierLp v4), coeFn_cutoffCLM R (realFourierLp v1),
    coeFn_cutoffCLM R (realFourierLp v0), coeFn_cutoffSymbCLM a b R (realFourierLp v0), h4, h1]
    with p ha1 ha2 hn hs1 hs2 hc4 hc1 hc0 hsS hp4 hp1
  change (-P v4 + b • P v1 + a • P v0) p = (cutoffSymbCLM a b R (realFourierLp v0)) p
  rw [ha1, Pi.add_apply, ha2, Pi.add_apply, hn, Pi.neg_apply, hs1, Pi.smul_apply,
    hs2, Pi.smul_apply, Complex.real_smul, Complex.real_smul]
  change -(cutoffCLM R (realFourierLp v4) p) + (b : ℂ) * (cutoffCLM R (realFourierLp v1) p) +
    (a : ℂ) * (cutoffCLM R (realFourierLp v0) p) = cutoffSymbCLM a b R (realFourierLp v0) p
  rw [hc4, hc1, hc0, hsS, hp4, hp1]; rw [freqCutoff_def, freqCutoff_def, biLaplacianSymbol_def]
  split_ifs <;> ring

/-- Almost-everywhere evaluation law for linear combinations `-U4 + b • U1 + a • U0` in
`BochnerTimeL2 T`. -/
theorem coeFn_linearComb_bochner_ae {T : ℝ} (a b : ℝ)
    (U0 U4 U1 : BochnerTimeL2 T) :
    ((-U4 + b • U1 + a • U0 : BochnerTimeL2 T) : ℝ → MeasureTheory.Lp ℝ 2 volume) =ᵐ[
      timeMeasure T] fun t ↦ -U4 t + b • U1 t + a • U0 t := by
  filter_upwards [MeasureTheory.Lp.coeFn_add (-U4 + b • U1) (a • U0),
    MeasureTheory.Lp.coeFn_add (-U4) (b • U1), MeasureTheory.Lp.coeFn_neg U4,
    MeasureTheory.Lp.coeFn_smul b U1, MeasureTheory.Lp.coeFn_smul a U0]
    with t h1 h2 hn hs1 hs2
  rw [h1, Pi.add_apply, h2, Pi.add_apply, hn, Pi.neg_apply, hs1, Pi.smul_apply, hs2,
    Pi.smul_apply]

end Papers.arxiv_2503_06811
