module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farshid Jafarpour, "Exactly Solvable
   Population Model with Square-Root Growth Noise and Cell-Size Regulation", arXiv:2512.05190
   (v2), https://arxiv.org/abs/2512.05190, DOI: https://doi.org/10.1103/tld7-xr8p. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance

import PaperLib.Statistics.Nonparametric.PartitionHistogram.Rosenthal
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Population Growth Rate and Feller Square-Root Additivity

Formalization of Sections 1, 2, and 6 (critical shrinking timescale) of Farshid Jafarpour,
"Exactly Solvable Population Model with Square-Root Growth Noise and Cell-Size Regulation"
(`arXiv:2512.05190v2`).

## Main declarations

- `fellerDrift`: deterministic drift rate `k * s` of the Feller square-root growth dynamics.
- `fellerDiffusion`: square-root diffusion amplitude `σ * √(2 * k * sbar * s)`.
- `binary_division_mass_conserved`, `sum_fellerDrift`, & `sum_sq_fellerDiffusion`: mass
  conservation at binary division and exact drift/diffusion-variance additivity across a
  population of cells with total mass `M = ∑ i ∈ I, s i`.
- `hasLaw_sum_fellerDiffusion_mul_gaussian`: exact distributional additivity showing that a sum
  of independent Feller square-root Gaussian increments equals a single collective Feller
  square-root increment with total mass `M`.
- `itoLogMassDrift` & `itoLogMassDiff`: Itô drift `k - σ ^ 2 * k * sbar / M` and diffusion
  amplitude `σ * √(2 * k * sbar / M)` of `ln(M_t / sbar_p)`.
- `tendsto_itoLogMassDrift_atTop` & `tendsto_deriv_log_div_atTop`: invariance of the asymptotic
  population growth rate `Λ = k` under square-root growth noise and cell-size homeostasis.
- `criticalShrinkingTimescale` & `fellerIncrement_lt_zero_iff`: short-time shrinking threshold
  `Δt_c = 2 * σ ^ 2 / k`.

## Source correspondence

- `main.tex`, `\label{eq:intro_feller}` (Eq. 2), `\label{eq:s_tot}` (Eqs. 5–6), and Section 6
  (`\label{sec:discussion}`, Eq. 57).
-/

namespace Papers.arxiv_2512_05190

open Filter MeasureTheory ProbabilityTheory Real Topology
open scoped NNReal

public section

/-- Deterministic drift coefficient `k * s` of a cell of size `s` growing exponentially at mean
rate `k`. -/
def fellerDrift (k s : ℝ) : ℝ :=
  k * s

@[simp]
lemma fellerDrift_apply (k s : ℝ) : fellerDrift k s = k * s := by
  unfold fellerDrift
  rfl

/-- Diffusion amplitude `σ * √(2 * k * sbar * s)` of a cell of size `s` under Feller square-root
growth noise with mean growth rate `k`, mean birth size `sbar`, and dimensionless noise
strength `σ`. -/
noncomputable def fellerDiffusion (σ k sbar s : ℝ) : ℝ :=
  σ * √(2 * k * sbar * s)

@[simp]
lemma fellerDiffusion_apply (σ k sbar s : ℝ) :
    fellerDiffusion σ k sbar s = σ * √(2 * k * sbar * s) := by
  unfold fellerDiffusion
  rfl

/-- Nonnegativity of `fellerDiffusion` when `0 ≤ σ`. -/
lemma fellerDiffusion_nonneg {σ k sbar s : ℝ} (hσ : 0 ≤ σ) :
    0 ≤ fellerDiffusion σ k sbar s := by
  rw [fellerDiffusion_apply]
  exact mul_nonneg hσ (Real.sqrt_nonneg _)

/-- Dimensional scaling of the Feller square-root diffusion amplitude under `s = sbar * u`. -/
theorem fellerDiffusion_nondim {σ k sbar u : ℝ} (hsbar : 0 ≤ sbar) :
    fellerDiffusion σ k sbar (sbar * u) = sbar * fellerDiffusion σ k 1 u := by
  simp only [fellerDiffusion_apply]
  have h1 : 2 * k * sbar * (sbar * u) = sbar ^ 2 * (2 * k * 1 * u) := by ring
  rw [h1, Real.sqrt_mul (sq_nonneg sbar), Real.sqrt_sq hsbar]
  ring

/-- Conservation of total cellular mass and drift under binary division into daughters `r * s_d`
and `(1 - r) * s_d`. -/
theorem binary_division_mass_conserved (k r s_d : ℝ) :
    fellerDrift k (r * s_d) + fellerDrift k ((1 - r) * s_d) = fellerDrift k s_d := by
  simp only [fellerDrift_apply]
  ring

/-- Additivity of the Feller deterministic drift across any finite population `I` of cells with
sizes `s : ι → ℝ`. -/
theorem sum_fellerDrift {ι : Type*} (I : Finset ι) (k : ℝ) (s : ι → ℝ) :
    ∑ i ∈ I, fellerDrift k (s i) = fellerDrift k (∑ i ∈ I, s i) := by
  simp only [fellerDrift_apply, Finset.mul_sum]

/-- Additivity of the squared Feller diffusion amplitude across any finite population `I` of cells
with nonnegative sizes `s : ι → ℝ`. -/
theorem sum_sq_fellerDiffusion {ι : Type*} (I : Finset ι) (σ : ℝ) {k sbar : ℝ}
    (hk : 0 ≤ k) (hsbar : 0 ≤ sbar) {s : ι → ℝ} (hs : ∀ i ∈ I, 0 ≤ s i) :
    ∑ i ∈ I, (fellerDiffusion σ k sbar (s i)) ^ 2 =
      (fellerDiffusion σ k sbar (∑ i ∈ I, s i)) ^ 2 := by
  have hterm : ∀ i ∈ I, (fellerDiffusion σ k sbar (s i)) ^ 2 = σ ^ 2 * (2 * k * sbar * s i) := by
    intro i hi
    have hnonneg : 0 ≤ 2 * k * sbar * s i :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hk) hsbar) (hs i hi)
    simp only [fellerDiffusion_apply, mul_pow, Real.sq_sqrt hnonneg]
  rw [Finset.sum_congr rfl hterm]
  have hsum_nonneg : 0 ≤ 2 * k * sbar * ∑ i ∈ I, s i :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hk) hsbar) (Finset.sum_nonneg hs)
  simp only [fellerDiffusion_apply, mul_pow, Real.sq_sqrt hsum_nonneg, ← Finset.mul_sum]

/-- Distributional additivity of Feller square-root Gaussian noise increments: for independent
standard normal random variables `Z i`, the weighted sum
`∑ i ∈ I, fellerDiffusion σ k sbar (s i) * Z i` has the centered Gaussian law with variance
`(fellerDiffusion σ k sbar (∑ i ∈ I, s i)) ^ 2`, matching the single collective noise term
`fellerDiffusion σ k sbar M * ξ` for `M = ∑ i ∈ I, s i`. -/
theorem hasLaw_sum_fellerDiffusion_mul_gaussian {ι Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (I : Finset ι) (σ : ℝ) {k sbar : ℝ} (hk : 0 ≤ k) (hsbar : 0 ≤ sbar)
    {s : ι → ℝ} (hs : ∀ i ∈ I, 0 ≤ s i)
    {Z : ι → Ω → ℝ} (hZ_indep : iIndepFun Z P)
    (hZ_meas : ∀ i, AEMeasurable (Z i) P)
    (hZ_law : ∀ i ∈ I, HasLaw (Z i) (gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ ∑ i ∈ I, fellerDiffusion σ k sbar (s i) * Z i ω)
      (gaussianReal 0
        (NNReal.mk ((fellerDiffusion σ k sbar (∑ i ∈ I, s i)) ^ 2) (sq_nonneg _))) P := by
  classical
  have hindep_scaled : iIndepFun (fun i ω ↦ fellerDiffusion σ k sbar (s i) * Z i ω) P :=
    hZ_indep.comp (fun i x ↦ fellerDiffusion σ k sbar (s i) * x)
      (fun i ↦ measurable_const_mul _)
  have hmeas_scaled : ∀ i, AEMeasurable (fun ω ↦ fellerDiffusion σ k sbar (s i) * Z i ω) P :=
    fun i ↦ (hZ_meas i).const_mul _
  have hsum_gauss : ∀ J : Finset ι, (∀ i ∈ J, HasLaw (Z i) (gaussianReal 0 1) P) →
      HasLaw (fun ω ↦ ∑ i ∈ J, fellerDiffusion σ k sbar (s i) * Z i ω)
        (gaussianReal 0
          (∑ i ∈ J, NNReal.mk ((fellerDiffusion σ k sbar (s i)) ^ 2) (sq_nonneg _))) P := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.sum_empty]
      exact { aemeasurable := aemeasurable_const, map_eq := by simp [gaussianReal_zero_var] }
    | @insert a J ha ih =>
      intro hZJ
      have ha_law : HasLaw (fun ω ↦ fellerDiffusion σ k sbar (s a) * Z a ω)
          (gaussianReal 0 (NNReal.mk ((fellerDiffusion σ k sbar (s a)) ^ 2) (sq_nonneg _))) P := by
        have hmul := gaussianReal_const_mul (hZJ a (Finset.mem_insert_self a J))
          (fellerDiffusion σ k sbar (s a))
        have hparam : gaussianReal (fellerDiffusion σ k sbar (s a) * 0)
            (NNReal.mk ((fellerDiffusion σ k sbar (s a)) ^ 2) (sq_nonneg _) * 1) =
            gaussianReal 0 (NNReal.mk ((fellerDiffusion σ k sbar (s a)) ^ 2) (sq_nonneg _)) := by
          rw [mul_zero, mul_one]
        rwa [hparam] at hmul
      have hJ_law := ih (fun i hi ↦ hZJ i (Finset.mem_insert_of_mem hi))
      have hindep_pair : IndepFun (fun ω ↦ fellerDiffusion σ k sbar (s a) * Z a ω)
          (fun ω ↦ ∑ i ∈ J, fellerDiffusion σ k sbar (s i) * Z i ω) P :=
        (PaperLib.ProbabilityTheory.indepFun_finset_sum_of_notMem
          hindep_scaled hmeas_scaled ha).symm
      have hadd := hindep_pair.hasLaw_add ha_law hJ_law
      rw [gaussianReal_conv_gaussianReal, zero_add] at hadd
      simp only [Finset.sum_insert ha]
      exact hadd
  have hres := hsum_gauss I hZ_law
  have hvar : ∑ i ∈ I, NNReal.mk ((fellerDiffusion σ k sbar (s i)) ^ 2) (sq_nonneg _) =
      NNReal.mk ((fellerDiffusion σ k sbar (∑ i ∈ I, s i)) ^ 2) (sq_nonneg _) := by
    ext
    simp only [NNReal.coe_sum, NNReal.coe_mk]
    exact sum_sq_fellerDiffusion I σ hk hsbar hs
  rwa [hvar] at hres

/-- Variance of the collective Feller Gaussian noise increment across a population `I` with
total mass `M = ∑ i ∈ I, s i`. -/
theorem variance_sum_fellerDiffusion_mul_gaussian {ι Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (I : Finset ι) (σ : ℝ) {k sbar : ℝ} (hk : 0 ≤ k) (hsbar : 0 ≤ sbar)
    {s : ι → ℝ} (hs : ∀ i ∈ I, 0 ≤ s i)
    {Z : ι → Ω → ℝ} (hZ_indep : iIndepFun Z P)
    (hZ_meas : ∀ i, AEMeasurable (Z i) P)
    (hZ_law : ∀ i ∈ I, HasLaw (Z i) (gaussianReal 0 1) P) :
    Var[fun ω ↦ ∑ i ∈ I, fellerDiffusion σ k sbar (s i) * Z i ω; P] =
      (fellerDiffusion σ k sbar (∑ i ∈ I, s i)) ^ 2 := by
  have hlaw := hasLaw_sum_fellerDiffusion_mul_gaussian I σ hk hsbar hs hZ_indep hZ_meas hZ_law
  rw [← variance_id_map hlaw.aemeasurable, hlaw.map_eq, variance_id_gaussianReal]
  rfl

/-- Itô drift of `ln(M_t / sbar_p)` for total population mass `M` satisfying
`dM_t = k * M_t dt + σ * √(2 * k * sbar * M_t) dW_t`:
`μ_{ln M}(M) = k - σ ^ 2 * k * sbar / M`. -/
noncomputable def itoLogMassDrift (k σ sbar M : ℝ) : ℝ :=
  k - σ ^ 2 * k * sbar / M

@[simp]
lemma itoLogMassDrift_apply (k σ sbar M : ℝ) :
    itoLogMassDrift k σ sbar M = k - σ ^ 2 * k * sbar / M := by
  unfold itoLogMassDrift
  rfl

/-- Itô diffusion amplitude of `ln(M_t / sbar_p)`:
`σ_{ln M}(M) = σ * √(2 * k * sbar / M)`. -/
noncomputable def itoLogMassDiff (σ k sbar M : ℝ) : ℝ :=
  σ * √(2 * k * sbar / M)

@[simp]
lemma itoLogMassDiff_apply (σ k sbar M : ℝ) :
    itoLogMassDiff σ k sbar M = σ * √(2 * k * sbar / M) := by
  unfold itoLogMassDiff
  rfl

/-- Algebraic Itô formula identity for `f(M) = ln(M / sbar_p)` applied to the Feller total-mass
SDE (`f'(M) * μ(M) + (1 / 2) * f''(M) * g(M) ^ 2 = itoLogMassDrift k σ sbar M` and
`f'(M) * g(M) = itoLogMassDiff σ k sbar M`) for `M > 0`. -/
theorem itoLogMass_coefficients {k σ sbar M : ℝ} (hk : 0 ≤ k) (hsbar : 0 ≤ sbar) (hM : 0 < M) :
    (1 / M) * fellerDrift k M + (1 / 2) * (-1 / M ^ 2) * (fellerDiffusion σ k sbar M) ^ 2 =
      itoLogMassDrift k σ sbar M ∧
    (1 / M) * fellerDiffusion σ k sbar M = itoLogMassDiff σ k sbar M := by
  have hnonneg : 0 ≤ 2 * k * sbar * M :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hk) hsbar) hM.le
  constructor
  · simp only [fellerDrift_apply, fellerDiffusion_apply, itoLogMassDrift_apply,
      mul_pow, Real.sq_sqrt hnonneg]
    field_simp [hM.ne']
    ring
  · simp only [fellerDiffusion_apply, itoLogMassDiff_apply]
    have h1 : 2 * k * sbar * M = M ^ 2 * (2 * k * sbar / M) := by
      field_simp [hM.ne']
    rw [h1, Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM.le]
    field_simp [hM.ne']

/-- As the total population mass `M → ∞`, the Itô drift `itoLogMassDrift k σ sbar M` converges
to the single-cell mean growth rate `k`, independent of `σ` and `sbar`. -/
theorem tendsto_itoLogMassDrift_atTop (k σ sbar : ℝ) :
    Tendsto (itoLogMassDrift k σ sbar) atTop (𝓝 k) := by
  have hzero : Tendsto (fun M : ℝ ↦ σ ^ 2 * k * sbar / M) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hsub : Tendsto (fun M : ℝ ↦ k - σ ^ 2 * k * sbar / M) atTop (𝓝 (k - 0)) :=
    tendsto_const_nhds.sub hzero
  rw [sub_zero] at hsub
  exact hsub.congr (fun M ↦ (itoLogMassDrift_apply k σ sbar M).symm)

/-- As the total population mass `M → ∞`, the Itô diffusion amplitude `itoLogMassDiff σ k sbar M`
of `ln(M / sbar_p)` vanishes. -/
theorem tendsto_itoLogMassDiff_atTop (σ k sbar : ℝ) :
    Tendsto (itoLogMassDiff σ k sbar) atTop (𝓝 0) := by
  have hzero : Tendsto (fun M : ℝ ↦ 2 * k * sbar / M) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hsqrt : Tendsto (fun M : ℝ ↦ √(2 * k * sbar / M)) atTop (𝓝 0) := by
    rw [← Real.sqrt_zero]
    exact (Real.continuous_sqrt.tendsto 0).comp hzero
  have hmul : Tendsto (fun M : ℝ ↦ σ * √(2 * k * sbar / M)) atTop (𝓝 (σ * 0)) :=
    tendsto_const_nhds.mul hsqrt
  rw [mul_zero] at hmul
  exact hmul.congr (fun M ↦ (itoLogMassDiff_apply σ k sbar M).symm)

/-- If `N t = M t / sbar_p` with positive steady-state average cell size `sbar_p > 0` and
`(deriv M t) / M t → k` as `t → ∞`, then the asymptotic population growth rate
`Λ = lim_{t → ∞} d/dt ln(N_t)` equals `k`. -/
theorem tendsto_deriv_log_div_atTop {M : ℝ → ℝ} {sbar_p k : ℝ}
    (hsbar : 0 < sbar_p)
    (hM_pos : ∀ᶠ t in atTop, 0 < M t)
    (hM_diff : ∀ᶠ t in atTop, DifferentiableAt ℝ M t)
    (hM_rate : Tendsto (fun t ↦ deriv M t / M t) atTop (𝓝 k)) :
    Tendsto (fun t ↦ deriv (fun u ↦ Real.log (M u / sbar_p)) t) atTop (𝓝 k) := by
  refine hM_rate.congr' ?_
  filter_upwards [hM_pos, hM_diff] with t ht_pos ht_diff
  have hdiv_pos : 0 < M t / sbar_p := div_pos ht_pos hsbar
  have hdiv_diff : DifferentiableAt ℝ (fun u ↦ M u / sbar_p) t := ht_diff.div_const sbar_p
  have hlog : HasDerivAt (fun u ↦ Real.log (M u / sbar_p))
      ((deriv M t / sbar_p) / (M t / sbar_p)) t := by
    simpa [deriv_div_const] using (hdiv_diff.hasDerivAt).log hdiv_pos.ne'
  rw [hlog.deriv]
  field_simp [ht_pos.ne', hsbar.ne']

/-- Critical timescale `Δt_c = 2 * σ ^ 2 / k` below which short-time Feller square-root size
increments can become negative. -/
noncomputable def criticalShrinkingTimescale (σ k : ℝ) : ℝ :=
  2 * σ ^ 2 / k

@[simp]
lemma criticalShrinkingTimescale_apply (σ k : ℝ) :
    criticalShrinkingTimescale σ k = 2 * σ ^ 2 / k := by
  unfold criticalShrinkingTimescale
  rfl

/-- Exact equivalence for negative relative size change over interval `Δt > 0`:
`k * Δt + σ * √(2 * k * Δt) * N < 0 ↔ N < -√(Δt / Δt_c)`. -/
theorem fellerIncrement_lt_zero_iff {σ k Δt N : ℝ}
    (hσ : 0 < σ) (hk : 0 < k) (hΔt : 0 < Δt) :
    k * Δt + σ * √(2 * k * Δt) * N < 0 ↔
      N < -√(Δt / criticalShrinkingTimescale σ k) := by
  have h2kΔt : 0 < 2 * k * Δt := by positivity
  have hcoeff : 0 < σ * √(2 * k * Δt) := mul_pos hσ (Real.sqrt_pos.mpr h2kΔt)
  have hratio : Δt / criticalShrinkingTimescale σ k = (k * Δt) / (2 * σ ^ 2) := by
    simp only [criticalShrinkingTimescale_apply]
    field_simp [hk.ne', hσ.ne']
  have hsqrt_eq : √(Δt / criticalShrinkingTimescale σ k) = (k * Δt) / (σ * √(2 * k * Δt)) := by
    rw [hratio, Real.sqrt_div (mul_nonneg hk.le hΔt.le),
      Real.sqrt_mul (by positivity) (σ ^ 2), Real.sqrt_sq hσ.le]
    have hsq : √(k * Δt) * √(k * Δt) = k * Δt := Real.mul_self_sqrt (mul_nonneg hk.le hΔt.le)
    have h2 : √(2 * k * Δt) = √2 * √(k * Δt) := by
      rw [show 2 * k * Δt = 2 * (k * Δt) by ring, Real.sqrt_mul (by positivity)]
    rw [h2]
    calc √(k * Δt) / (√2 * σ) = (√(k * Δt) * √(k * Δt)) / (σ * (√2 * √(k * Δt))) := by
          field_simp [hσ.ne', (Real.sqrt_pos.mpr (mul_pos hk hΔt)).ne']
      _ = (k * Δt) / (σ * (√2 * √(k * Δt))) := by rw [hsq]
  rw [hsqrt_eq]
  constructor
  · intro h
    have h1 : σ * √(2 * k * Δt) * N < -(k * Δt) := by linarith
    have h2 : N < -(k * Δt) / (σ * √(2 * k * Δt)) := (lt_div_iff₀' hcoeff).mpr h1
    linarith [show -(k * Δt) / (σ * √(2 * k * Δt)) = -((k * Δt) / (σ * √(2 * k * Δt))) by ring]
  · intro h
    have h1 : N < -(k * Δt) / (σ * √(2 * k * Δt)) := by
      linarith [show -(k * Δt) / (σ * √(2 * k * Δt)) = -((k * Δt) / (σ * √(2 * k * Δt))) by ring]
    have h2 : σ * √(2 * k * Δt) * N < -(k * Δt) := (lt_div_iff₀' hcoeff).mp h1
    linarith

end

end Papers.arxiv_2512_05190
