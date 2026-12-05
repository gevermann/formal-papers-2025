module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liang Chen, "A Law of Emergence: Maximum
   Causal Power at the Mesoscale", arXiv:2508.12016 (v1), https://arxiv.org/abs/2508.12016.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StatisticalMechanics.IsingModel
public import Papers.arxiv_2508_12016.MiddleScalePeak

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Statement-Discrepancy Counterexample Witnesses

This module formalizes the three statement-discrepancy counterexamples documented under
`## Formalization Notes` in `Papers/arxiv-2508.12016/README.md` (while the Section 4 domain models
live in `Papers.«arxiv-2508.12016».DomainModels` and `Papers.«arxiv-2508.12016».AgentBasedModel`):

1. **Counterexample 1 (`counterexample_thm1_without_small_scale_coherence`,
   `counterexample_thm1_effectiveInfoBits_without_small_scale_coherence`, and
   `counterexample_thm1_perBlockEffectiveInfoBits_without_small_scale_coherence`)**: For
   $d = 1, r = 1$, the response function $s(\ell) = (1 + \ell)^{-1}$ satisfies all of Assumption A2
   and $\lim_{\ell \to \infty} s(\ell)\ell^{1/2} = 0$, yet `snrProxy 1 s`,
   `mesoscaleEILowerBound C 1 s`, single-block `effectiveInfoBits`, and multi-block
   `perBlockEffectiveInfoBits` of the linear Gaussian channel are strictly decreasing on
   $[1, \infty)$ with no local maximum on $(1, \infty)$.
2. **Counterexample 2 (`counterexample_lemma2_diffusive_approx_not_decaying`)**: For $c > 0$ and
   $d > 0$, the expression $s_{\mathrm{diff}}(\ell) = 1 - c / \ell^2$ in Appendix A Lemma 2
   (line 297) is strictly increasing on $(0, \infty)$, converges to $1 \ne 0$, and fails to
   satisfy $\lim_{\ell \to \infty} s_{\mathrm{diff}}(\ell)\ell^{d/2} = 0$.
3. **Counterexample 3 (`counterexample_eq3_uniform_binary_maxent` and
   `exists_counterexample_eq3_in_Ioo`)**: Under the discrete uniform binary MaxEnt intervention
   `uniformBinarySpinMeasure` on $\{-1, +1\}$ (mean $0$, variance $V_0 = 1$), the effective
   information of `linearGaussianKernel s_l N_l.toNNReal` is at most $1$ bit, whereas
   `gaussianChannelBound s_l 1 N_l > 1` whenever $0 < N_\ell$ and $3 N_\ell < s_\ell^2$ (with
   explicit in-range witness $s_\ell = 1/2 \in (0, 1)$, $N_\ell = 1/16$); thus Equation (3) fails as
   a lower bound for discrete uniform MaxEnt interventions and requires the continuous Gaussian
   MaxEnt input proved in `Papers.«arxiv-2508.12016».GaussianChannel`.

## Main declarations

- `Papers.«arxiv-2508.12016».boundaryPeakResponse`,
  `Papers.«arxiv-2508.12016».counterexample_thm1_without_small_scale_coherence`,
  `Papers.«arxiv-2508.12016».counterexample_thm1_effectiveInfoBits_without_small_scale_coherence`,
  and (in `Papers.«arxiv-2508.12016»`)
  `counterexample_thm1_perBlockEffectiveInfoBits_without_small_scale_coherence`,
  `Papers.«arxiv-2508.12016».diffusiveModeApprox`,
  `Papers.«arxiv-2508.12016».counterexample_lemma2_diffusive_approx_not_decaying`,
  `Papers.«arxiv-2508.12016».uniformBinarySpinMeasure`,
  `Papers.«arxiv-2508.12016».counterexample_eq3_uniform_binary_maxent`,
  `Papers.«arxiv-2508.12016».exists_counterexample_eq3_in_Ioo`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2508.12016v1`):
- Section 4.1 & Appendix B.1: re-exported from `Papers.«arxiv-2508.12016».DomainModels`.
- Section 4.2 & Appendix B.2: re-exported from `Papers.«arxiv-2508.12016».AgentBasedModel`.
- Statement-discrepancy witnesses for Section 3.3 Theorem 1 (lines 144–146), Appendix A Lemma 2
  (line 297), and Section 3.3 Equation (3) (lines 148–151): `boundaryPeakResponse`,
  `counterexample_thm1_without_small_scale_coherence`,
  `counterexample_thm1_effectiveInfoBits_without_small_scale_coherence`,
  `counterexample_thm1_perBlockEffectiveInfoBits_without_small_scale_coherence`,
  `diffusiveModeApprox`, `counterexample_lemma2_diffusive_approx_not_decaying`,
  `uniformBinarySpinMeasure`, `counterexample_eq3_uniform_binary_maxent`,
  `exists_counterexample_eq3_in_Ioo`.

## Formalization Notes

Formalizes all three counterexamples documented under `## Formalization Notes` in
`Papers/arxiv-2508.12016/README.md`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2508_12016

/-! ### Statement-Discrepancy Counterexamples -/

section Counterexamples

/-- The response profile $s(\ell) = (1 + \ell)^{-1}$ on $(0, \infty)$, used to demonstrate that
Assumptions A1–A3 and $s(\ell) = o(\ell^{-d/2})$ alone do not imply an interior maximum on
$(r, \infty)$ without the small-scale coherence hypothesis $2 \ell_0 s'(\ell_0) + d s(\ell_0) > 0$
from Appendix A line 307. -/
def boundaryPeakResponse (l : ℝ) : ℝ :=
  (1 + l)⁻¹

/-- Definitional unfolding of `boundaryPeakResponse`. -/
theorem boundaryPeakResponse_def (l : ℝ) :
    boundaryPeakResponse l = (1 + l)⁻¹ := by
  rfl

@[simp, grind =]
theorem boundaryPeakResponse_apply (l : ℝ) :
    boundaryPeakResponse l = (1 + l)⁻¹ := by
  rfl

/-- **Counterexample 1 (Section 3.3 Theorem 1)**: for dimension $d = 1$, interaction
range $r = 1$, and any signal-to-noise constant $C > 0$, the smooth response function
$s(\ell) = (1 + \ell)^{-1}$ satisfies all conditions of Assumption A2 ($s(\ell) \in (0, 1)$ for all
$\ell > 0$, `StrictAntiOn s (Ioi 0)`, and $\lim_{\ell \to \infty} s(\ell) = 0$) as well as the
Theorem 1 decay condition $\lim_{\ell \to \infty} s(\ell) \ell^{1/2} = 0$, yet on $[r, \infty) =
[1, \infty)$:
1. the derivative of $\mathrm{snrProxy}\,1\,s$ is strictly negative at every $\ell > 1$,
2. both $\mathrm{snrProxy}\,1\,s$ and $\mathrm{mesoscaleEILowerBound}\,C\,1\,s$ are strictly
   decreasing on $[1, \infty)$, and
3. neither $\mathrm{snrProxy}\,1\,s$ nor $\mathrm{mesoscaleEILowerBound}\,C\,1\,s$ has an interior
   local maximum at any $\ell^* > 1$. -/
theorem counterexample_thm1_without_small_scale_coherence {C : ℝ} (hC : 0 < C) :
    (∀ l > 0, boundaryPeakResponse l ∈ Ioo 0 1) ∧
    StrictAntiOn boundaryPeakResponse (Ioi 0) ∧
    Tendsto boundaryPeakResponse atTop (nhds 0) ∧
    Tendsto (fun l : ℝ ↦ boundaryPeakResponse l * l ^ ((1 : ℝ) / 2)) atTop (nhds 0) ∧
    (∀ l > 1, deriv (snrProxy 1 boundaryPeakResponse) l < 0) ∧
    StrictAntiOn (snrProxy 1 boundaryPeakResponse) (Ici 1) ∧
    StrictAntiOn (mesoscaleEILowerBound C 1 boundaryPeakResponse) (Ici 1) ∧
    ¬ ∃ lStar > 1, IsLocalMax (mesoscaleEILowerBound C 1 boundaryPeakResponse) lStar := by
  have hmem : ∀ l > 0, boundaryPeakResponse l ∈ Ioo 0 1 := fun l hl ↦ by
    rw [boundaryPeakResponse_def]
    exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩
  have hanti_s : StrictAntiOn boundaryPeakResponse (Ioi 0) := fun l₁ hl₁ l₂ _ hlt ↦ by
    rw [boundaryPeakResponse_def, boundaryPeakResponse_def]
    exact inv_strictAnti₀ (by linarith [mem_Ioi.mp hl₁]) (by linarith)
  have hlim_s : Tendsto boundaryPeakResponse atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)
  have hdecay : Tendsto (fun l : ℝ ↦ boundaryPeakResponse l * l ^ ((1 : ℝ) / 2))
      atTop (nhds 0) := by
    have hpow := tendsto_powerLaw_mul_rpow_half_atTop 1 1 (by norm_num : (1 : ℝ) / 2 < 1)
    refine squeeze_zero' (g := fun l : ℝ ↦ (1 * l ^ (-1 : ℝ)) * l ^ ((1 : ℝ) / 2)) ?_ ?_ hpow
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with l hl
      exact mul_nonneg (inv_nonneg.mpr (by linarith)) (Real.rpow_nonneg hl.le _)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with l hl
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hl.le _)
      rw [boundaryPeakResponse_def, one_mul, Real.rpow_neg_one]
      exact inv_anti₀ hl (by linarith)
  have hderiv_s : ∀ l > 0, HasDerivAt boundaryPeakResponse (-1 / (1 + l) ^ 2) l := fun l hl ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 l := (hasDerivAt_id' l).const_add 1
    exact h1.inv (by linarith)
  have hderiv_f : ∀ l > 0,
      HasDerivAt (snrProxy 1 boundaryPeakResponse)
        ((1 + l)⁻¹ ^ 2 * (1 - l) * (1 + l)⁻¹) l := fun l hl ↦ by
    have h := hasDerivAt_snrProxy_factored 1 hl (hderiv_s l hl)
    refine h.congr_deriv ?_
    rw [sub_self, Real.rpow_zero, mul_one, snrDerivFactor_def, boundaryPeakResponse_def]
    have h1l : 1 + l ≠ 0 := by linarith
    field_simp [h1l]
    ring
  have hderiv_neg : ∀ l > 1, deriv (snrProxy 1 boundaryPeakResponse) l < 0 := fun l hl ↦ by
    have hl_pos : 0 < l := zero_lt_one.trans hl
    rw [(hderiv_f l hl_pos).deriv]
    have hpos1 : 0 < (1 + l)⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr (by linarith))
    have hpos2 : 0 < (1 + l)⁻¹ := inv_pos.mpr (by linarith)
    have hneg : 1 - l < 0 := by linarith
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hpos1 hneg) hpos2
  have hf_cont : ContinuousOn (snrProxy 1 boundaryPeakResponse) (Ici 1) :=
    fun l (hl : 1 ≤ l) ↦ (hderiv_f l (zero_lt_one.trans_le hl)).continuousAt.continuousWithinAt
  have hf_anti : StrictAntiOn (snrProxy 1 boundaryPeakResponse) (Ici 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 1) hf_cont fun l hl ↦ ?_
    rw [interior_Ici] at hl
    exact hderiv_neg l hl
  have hEI_anti : StrictAntiOn (mesoscaleEILowerBound C 1 boundaryPeakResponse) (Ici 1) :=
    fun l₁ (hl₁ : 1 ≤ l₁) l₂ (hl₂ : 1 ≤ l₂) hlt ↦
      (mesoscaleEILowerBound_lt_iff_snrProxy_lt hC 1 boundaryPeakResponse
        (zero_le_one.trans hl₂) (zero_le_one.trans hl₁)).mpr (hf_anti hl₁ hl₂ hlt)
  have hno_peak : ¬ ∃ lStar > 1,
      IsLocalMax (mesoscaleEILowerBound C 1 boundaryPeakResponse) lStar := by
    rintro ⟨lStar, hlStar, hloc⟩
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hloc
    let l := max ((1 + lStar) / 2) (lStar - ε / 2)
    have h1l : 1 ≤ l := by
      have : 1 ≤ (1 + lStar) / 2 := by linarith
      exact this.trans (le_max_left _ _)
    have hllStar : l < lStar := max_lt (by linarith) (by linarith)
    have hdist : dist l lStar < ε := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hllStar)]
      have : lStar - ε / 2 ≤ l := le_max_right _ _
      linarith
    have hle := hball hdist
    exact (hEI_anti h1l hlStar.le hllStar).not_ge hle
  exact ⟨hmem, hanti_s, hlim_s, hdecay, hderiv_neg, hf_anti, hEI_anti, hno_peak⟩

/-- **Counterexample 1 on actual `effectiveInfoBits` (Section 3.3 Theorem 1)**: for
any $\sigma \ne 0$ and $V_0 > 0$, the linear Gaussian channel driven by `boundaryPeakResponse`
and `noiseVariance σ 1 l` under the continuous MaxEnt Gaussian intervention
`gaussianReal 0 V₀.toNNReal` has strictly decreasing `effectiveInfoBits` on $[1, \infty)$ and
no interior local maximum on $(1, \infty)$. -/
theorem counterexample_thm1_effectiveInfoBits_without_small_scale_coherence {σ V₀ : ℝ}
    (hσ : σ ≠ 0) (hV₀ : 0 < V₀) :
    let ei : ℝ → ℝ := fun l ↦
      effectiveInfoBits
        (linearGaussianKernel (boundaryPeakResponse l) (noiseVariance σ 1 l).toNNReal) 1 id
        (gaussianReal 0 V₀.toNNReal)
    StrictAntiOn ei (Ici 1) ∧ ¬ ∃ lStar > 1, IsLocalMax ei lStar := by
  intro ei
  have hC : 0 < V₀ / σ ^ 2 := div_pos hV₀ (sq_pos_of_ne_zero hσ)
  obtain ⟨_, _, _, _, _, _, hEI_anti, hno_peak⟩ :=
    counterexample_thm1_without_small_scale_coherence hC
  have hei_eq : ∀ l > 0, ei l = mesoscaleEILowerBound (V₀ / σ ^ 2) 1 boundaryPeakResponse l :=
    fun l hl ↦ effectiveInfoBits_linearGaussianKernel_noiseVariance hσ hV₀ boundaryPeakResponse hl
  have hei_anti : StrictAntiOn ei (Ici 1) := fun l₁ (hl₁ : 1 ≤ l₁) l₂ (hl₂ : 1 ≤ l₂) hlt ↦ by
    rw [hei_eq l₁ (zero_lt_one.trans_le hl₁), hei_eq l₂ (zero_lt_one.trans_le hl₂)]
    exact hEI_anti hl₁ hl₂ hlt
  refine ⟨hei_anti, fun ⟨lStar, hlStar, hloc⟩ ↦ hno_peak ⟨lStar, hlStar, ?_⟩⟩
  filter_upwards [hloc, Ioi_mem_nhds (zero_lt_one.trans hlStar)] with l hl_le hl_pos
  rw [← hei_eq l hl_pos, ← hei_eq lStar (zero_lt_one.trans hlStar)]
  exact hl_le

/-- **Counterexample 1 on multi-block `perBlockEffectiveInfoBits` (Section 3.3 Theorem 1)**:
for any `0 < numBlocks`, $\sigma \ne 0$, and $V_0 > 0$, the spatially extended product linear
Gaussian channel driven by `boundaryPeakResponse` and `noiseVariance σ 1 l` under the i.i.d.
continuous MaxEnt Gaussian intervention $\bigotimes_{j=1}^{\mathrm{numBlocks}} \mathcal{N}(0, V_0)$
has strictly decreasing `perBlockEffectiveInfoBits` on $[1, \infty)$ and no interior local maximum
on $(1, \infty)$. -/
theorem counterexample_thm1_perBlockEffectiveInfoBits_without_small_scale_coherence
    {numBlocks : ℕ} (hnum : 0 < numBlocks) {σ V₀ : ℝ} (hσ : σ ≠ 0) (hV₀ : 0 < V₀) :
    let ei : ℝ → ℝ := fun l ↦
      perBlockEffectiveInfoBits numBlocks
        (productLinearGaussianKernel numBlocks (boundaryPeakResponse l)
          (noiseVariance σ 1 l).toNNReal)
        1 id (Measure.pi fun _ ↦ gaussianReal 0 V₀.toNNReal)
    StrictAntiOn ei (Ici 1) ∧ ¬ ∃ lStar > 1, IsLocalMax ei lStar := by
  intro ei
  have hC : 0 < V₀ / σ ^ 2 := div_pos hV₀ (sq_pos_of_ne_zero hσ)
  obtain ⟨_, _, _, _, _, _, hEI_anti, hno_peak⟩ :=
    counterexample_thm1_without_small_scale_coherence hC
  have hei_eq : ∀ l > 0, ei l = mesoscaleEILowerBound (V₀ / σ ^ 2) 1 boundaryPeakResponse l :=
    fun l hl ↦ perBlockEffectiveInfoBits_productLinearGaussianKernel_noiseVariance
      hnum hσ hV₀ boundaryPeakResponse hl
  have hei_anti : StrictAntiOn ei (Ici 1) := fun l₁ (hl₁ : 1 ≤ l₁) l₂ (hl₂ : 1 ≤ l₂) hlt ↦ by
    rw [hei_eq l₁ (zero_lt_one.trans_le hl₁), hei_eq l₂ (zero_lt_one.trans_le hl₂)]
    exact hEI_anti hl₁ hl₂ hlt
  refine ⟨hei_anti, fun ⟨lStar, hlStar, hloc⟩ ↦ hno_peak ⟨lStar, hlStar, ?_⟩⟩
  filter_upwards [hloc, Ioi_mem_nhds (zero_lt_one.trans hlStar)] with l hl_le hl_pos
  rw [← hei_eq l hl_pos, ← hei_eq lStar (zero_lt_one.trans hlStar)]
  exact hl_le

/-- The illustrative diffusive expression $s_{\mathrm{diff}}(\ell) = 1 - c / \ell^2$ from
Appendix A Lemma 2 (line 297). -/
def diffusiveModeApprox (c l : ℝ) : ℝ :=
  1 - c / l ^ 2

/-- Definitional unfolding of `diffusiveModeApprox`. -/
theorem diffusiveModeApprox_def (c l : ℝ) :
    diffusiveModeApprox c l = 1 - c / l ^ 2 := by
  rfl

@[simp, grind =]
theorem diffusiveModeApprox_apply (c l : ℝ) :
    diffusiveModeApprox c l = 1 - c / l ^ 2 := by
  rfl

/-- **Counterexample 2 (Appendix A Lemma 2)**: for any constant $c > 0$ and dimension
$d > 0$, the expression $s_{\mathrm{diff}}(\ell) = 1 - c / \ell^2$ in Appendix A Lemma 2 (line 297)
is strictly increasing (not decreasing) on $(0, \infty)$, converges to $1 \ne 0$ as
$\ell \to \infty$, and does not decay faster than $\ell^{-d/2}$ as $\ell \to \infty$. -/
theorem counterexample_lemma2_diffusive_approx_not_decaying {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    StrictMonoOn (diffusiveModeApprox c) (Ioi 0) ∧
    Tendsto (diffusiveModeApprox c) atTop (nhds 1) ∧
    ¬ Tendsto (fun l : ℝ ↦ diffusiveModeApprox c l * l ^ (d / 2)) atTop (nhds 0) := by
  have hmono : StrictMonoOn (diffusiveModeApprox c) (Ioi 0) := fun l₁ hl₁ l₂ hl₂ hlt ↦ by
    rw [diffusiveModeApprox_def, diffusiveModeApprox_def]
    have hsq : l₁ ^ 2 < l₂ ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_pos hl₁, abs_of_pos hl₂]; exact hlt)
    have hdiv : c / l₂ ^ 2 < c / l₁ ^ 2 :=
      div_lt_div_of_pos_left hc (sq_pos_of_pos hl₁) hsq
    linarith
  have hlim1 : Tendsto (diffusiveModeApprox c) atTop (nhds 1) := by
    have hinv : Tendsto (fun l : ℝ ↦ c * (l ^ 2)⁻¹) atTop (nhds 0) := by
      rw [← mul_zero c]
      exact (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).const_mul c
    have hsub : Tendsto (fun l : ℝ ↦ 1 - c * (l ^ 2)⁻¹) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hinv
    rw [sub_zero] at hsub
    exact hsub.congr fun l ↦ by rw [diffusiveModeApprox_def, div_eq_mul_inv]
  have hnot_decay :
      ¬ Tendsto (fun l : ℝ ↦ diffusiveModeApprox c l * l ^ (d / 2)) atTop (nhds 0) := by
    intro hdecay
    have hev_s : ∀ᶠ l in atTop, (1 / 2 : ℝ) < diffusiveModeApprox c l :=
      hlim1.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    have hpow_top : Tendsto (fun l : ℝ ↦ l ^ (d / 2)) atTop atTop :=
      tendsto_rpow_atTop (half_pos hd)
    have hev_pow : ∀ᶠ l in atTop, (2 : ℝ) ≤ l ^ (d / 2) :=
      hpow_top.eventually (eventually_ge_atTop 2)
    have hev_small : ∀ᶠ l in atTop, diffusiveModeApprox c l * l ^ (d / 2) < 1 :=
      hdecay.eventually (Iio_mem_nhds one_pos)
    obtain ⟨l, hs_gt, hp_ge, hlt1⟩ := (hev_s.and (hev_pow.and hev_small)).exists
    nlinarith
  exact ⟨hmono, hlim1, hnot_decay⟩

/-- The uniform binary MaxEnt spin measure on $\{-1, +1\} \subset \mathbb{R}$, obtained by pushing
forward `InformationTheory.uniformBoolMeasure` along `ProbabilityTheory.isingSpin`. -/
def uniformBinarySpinMeasure : Measure ℝ :=
  uniformBoolMeasure.map isingSpin

/-- Definitional unfolding of `uniformBinarySpinMeasure`. -/
theorem uniformBinarySpinMeasure_def :
    uniformBinarySpinMeasure = uniformBoolMeasure.map isingSpin := by
  rfl

/-- `uniformBinarySpinMeasure` is a probability measure on $\mathbb{R}$. -/
instance instIsProbabilityMeasure_uniformBinarySpinMeasure :
    IsProbabilityMeasure uniformBinarySpinMeasure := by
  rw [uniformBinarySpinMeasure_def]
  exact ⟨by rw [Measure.map_apply (measurable_of_countable isingSpin) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- **Counterexample 3 (Section 3.3 Equation 3)**: under the discrete uniform binary
MaxEnt intervention `uniformBinarySpinMeasure` on $\{-1, +1\}$ (which has mean $0$ and variance
$V_0 = 1$), for every linear gain $s_\ell \in \mathbb{R}$ and noise variance $N_\ell > 0$
satisfying $3 N_\ell < s_\ell^2$ (for example $s_\ell = 1/2 \in (0, 1)$ and $N_\ell = 1/16$), the
effective information of the linear Gaussian channel `linearGaussianKernel s_l N_l.toNNReal` is at
most $1$ bit, whereas `gaussianChannelBound s_l 1 N_l > 1`, strictly violating Equation (3) in the
reverse direction. -/
theorem counterexample_eq3_uniform_binary_maxent {s_l N_l : ℝ} (hN : 0 < N_l)
    (hsnr : 3 * N_l < s_l ^ 2) :
    (∫ x : ℝ, x ∂uniformBinarySpinMeasure) = 0 ∧
    Var[id; uniformBinarySpinMeasure] = 1 ∧
    effectiveInfoBits (linearGaussianKernel s_l N_l.toNNReal) 1 id uniformBinarySpinMeasure ≤ 1 ∧
    1 < gaussianChannelBound s_l 1 N_l ∧
    effectiveInfoBits (linearGaussianKernel s_l N_l.toNNReal) 1 id uniformBinarySpinMeasure <
      gaussianChannelBound s_l 1 N_l := by
  have hmeas_spin : Measurable isingSpin := measurable_of_countable isingSpin
  have hmean : (∫ x : ℝ, x ∂uniformBinarySpinMeasure) = 0 := by
    rw [uniformBinarySpinMeasure_def,
      integral_map hmeas_spin.aemeasurable (by fun_prop), uniformBoolMeasure_def,
      integral_add_measure (Integrable.of_finite) (Integrable.of_finite),
      integral_smul_nnreal_measure, integral_smul_nnreal_measure,
      integral_dirac, integral_dirac, isingSpin_false, isingSpin_true]
    norm_num
  have hmemLp : MemLp id 2 uniformBinarySpinMeasure := by
    refine MemLp.of_bound measurable_id.aestronglyMeasurable 1 ?_
    simp only [id_eq]
    rw [uniformBinarySpinMeasure_def, ae_map_iff hmeas_spin.aemeasurable
      (measurableSet_le measurable_norm measurable_const)]
    exact Filter.Eventually.of_forall fun b ↦ by rw [Real.norm_eq_abs, abs_isingSpin]
  have hvar : Var[id; uniformBinarySpinMeasure] = 1 := by
    rw [variance_eq_sub hmemLp, Pi.pow_def]
    simp only [id_eq]
    rw [hmean, zero_pow two_ne_zero, sub_zero, uniformBinarySpinMeasure_def,
      integral_map hmeas_spin.aemeasurable (by fun_prop)]
    have hsq : (fun b : Bool ↦ isingSpin b ^ 2) = fun _ ↦ (1 : ℝ) := by
      funext b; exact isingSpin_sq b
    rw [hsq, integral_const, probReal_univ, smul_eq_mul, mul_one]
  set K : Kernel ℝ ℝ := linearGaussianKernel s_l N_l.toNNReal
  have hkl_point : ∀ b : Bool,
      klDiv (K (isingSpin b)) (K ∘ₘ uniformBinarySpinMeasure) ≤ ENNReal.ofReal (Real.log 2) := by
    intro b
    have hdir : K (isingSpin b) = (Measure.dirac (isingSpin b) ⊗ₘ K).map Prod.snd := by
      rw [← Measure.snd, Measure.snd_compProd, Measure.dirac_bind K.measurable]
    have hcomp : K ∘ₘ uniformBinarySpinMeasure = (uniformBinarySpinMeasure ⊗ₘ K).map Prod.snd := by
      rw [← Measure.snd, Measure.snd_compProd]
    have hdir_map : Measure.dirac (isingSpin b) = (Measure.dirac b).map isingSpin :=
      (Measure.map_dirac' hmeas_spin b).symm
    calc
      klDiv (K (isingSpin b)) (K ∘ₘ uniformBinarySpinMeasure)
        = klDiv ((Measure.dirac (isingSpin b) ⊗ₘ K).map Prod.snd)
            ((uniformBinarySpinMeasure ⊗ₘ K).map Prod.snd) := by rw [hdir, hcomp]
      _ ≤ klDiv (Measure.dirac (isingSpin b) ⊗ₘ K) (uniformBinarySpinMeasure ⊗ₘ K) :=
          klDiv_map_le _ _ measurable_snd
      _ = klDiv (Measure.dirac (isingSpin b)) uniformBinarySpinMeasure +
            ∫⁻ x, klDiv (K x) (K x) ∂Measure.dirac (isingSpin b) :=
          TauCeti.klDiv_compProd_eq_add_lintegral
      _ = klDiv (Measure.dirac (isingSpin b)) uniformBinarySpinMeasure := by
          simp [klDiv_self]
      _ = klDiv ((Measure.dirac b).map isingSpin) (uniformBoolMeasure.map isingSpin) := by
          rw [hdir_map, uniformBinarySpinMeasure_def]
      _ ≤ klDiv (Measure.dirac b) uniformBoolMeasure := klDiv_map_le _ _ hmeas_spin
      _ = ENNReal.ofReal (Real.log 2) := klDiv_dirac_uniformBoolMeasure b
  have hae : ∀ᵐ x ∂uniformBinarySpinMeasure,
      klDiv (K x) (K ∘ₘ uniformBinarySpinMeasure) ≤ ENNReal.ofReal (Real.log 2) := by
    have hmeas_kl : Measurable fun x : ℝ ↦ klDiv (K x) (K ∘ₘ uniformBinarySpinMeasure) :=
      Kernel.measurable_klDiv (κ := K) (η := Kernel.const ℝ (K ∘ₘ uniformBinarySpinMeasure))
    change ∀ᵐ x ∂(uniformBoolMeasure.map isingSpin),
      klDiv (K x) (K ∘ₘ uniformBinarySpinMeasure) ≤ ENNReal.ofReal (Real.log 2)
    rw [ae_map_iff hmeas_spin.aemeasurable (measurableSet_le hmeas_kl measurable_const)]
    exact Filter.Eventually.of_forall hkl_point
  have hmi_le : channelMutualInfo uniformBinarySpinMeasure K ≤ ENNReal.ofReal (Real.log 2) :=
    channelMutualInfo_le_of_ae_klDiv_le hae
  have hei_le : effectiveInfoBits K 1 id uniformBinarySpinMeasure ≤ 1 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have htoReal : (channelMutualInfo uniformBinarySpinMeasure K).toReal ≤ Real.log 2 :=
      ENNReal.toReal_le_of_le_ofReal hlog2.le hmi_le
    rw [effectiveInfoBits_def, effectiveInfoNats_def, effectiveInfoENNReal_one_id]
    exact (div_le_one hlog2).mpr htoReal
  have hbound_gt : 1 < gaussianChannelBound s_l 1 N_l := by
    rw [gaussianChannelBound_def, mul_one]
    have hgt4 : (4 : ℝ) < 1 + s_l ^ 2 / N_l := by
      have : (3 : ℝ) < s_l ^ 2 / N_l := (lt_div_iff₀ hN).mpr hsnr
      linarith
    have hlog4 : Real.logb 2 4 = 2 := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [h4, Real.logb_rpow (by norm_num) (by norm_num)]
    have hlog_gt : (2 : ℝ) < Real.logb 2 (1 + s_l ^ 2 / N_l) := by
      calc (2 : ℝ) = Real.logb 2 4 := hlog4.symm
        _ < Real.logb 2 (1 + s_l ^ 2 / N_l) :=
          Real.logb_lt_logb (b := 2) (by norm_num) (by norm_num) hgt4
    linarith
  exact ⟨hmean, hvar, hei_le, hbound_gt, hei_le.trans_lt hbound_gt⟩

/-- **Concrete in-range witness for Counterexample 3 (Section 3.3 Equation 3)**: exhibits
explicit parameters $s_\ell = 1/2 \in (0, 1)$ and $N_\ell = 1/16 > 0$ under which
`uniformBinarySpinMeasure` has mean $0$, variance $1$, and effective information at most $1$ bit,
strictly below `gaussianChannelBound s_l 1 N_l > 1`. -/
theorem exists_counterexample_eq3_in_Ioo :
    ∃ s_l ∈ Ioo (0 : ℝ) 1, ∃ N_l > (0 : ℝ),
      (∫ x : ℝ, x ∂uniformBinarySpinMeasure) = 0 ∧
      Var[id; uniformBinarySpinMeasure] = 1 ∧
      effectiveInfoBits (linearGaussianKernel s_l N_l.toNNReal) 1 id uniformBinarySpinMeasure ≤ 1 ∧
      1 < gaussianChannelBound s_l 1 N_l ∧
      effectiveInfoBits (linearGaussianKernel s_l N_l.toNNReal) 1 id uniformBinarySpinMeasure <
        gaussianChannelBound s_l 1 N_l := by
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, 1 / 16, by norm_num, ?_⟩
  exact counterexample_eq3_uniform_binary_maxent (by norm_num) (by norm_num)

end Counterexamples

end Papers.arxiv_2508_12016
