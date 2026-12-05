module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingrui Wang, Prakash Chakraborty, "Fluid
   Limits for Time-Varying Many-Server Loss Systems via Discontinuous Volterra Equations",
   arXiv:2511.07650v2, https://arxiv.org/abs/2511.07650v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.PointProcess.CountingIntensity.Survival
public import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
public import TauCeti.Probability.PointProcess.Poisson.Basic

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Probability.Cdf
import TauCeti.Probability.PointProcess.Poisson.IntegerValued

/-!
# Point Processes, Campbell's Formula, Orderliness, and Marked Counting Measures

Develops the stochastic point-process foundations for `arXiv:2511.07650v2`:

- Section 2.1 intensity measure (`intensityMeasure`), intensity function (`HasIntensityFunction`,
  Definition 2.1 `\label{subsec:intensity}`), and Campbell's formula for general measurable random
  measures (`campbell_lintegral`, `campbell_integral_withDensity`, `campbell_ae_integrable`,
  Theorem 2.2 `\label{thm:campbell}`).
- Almost-sure orderliness (`isOrderlyCountingMeasure_of_isPoissonRandomMeasure`) of a Poisson
  random measure on `(0, ∞)` with locally finite, atomless intensity via dyadic Poisson pair bounds.
- Marked counting measure (`markedCountingMeasure`) of `(T_i, V_i)`, its intensity measure
  (`intensityMeasure_markedCountingMeasure`), and its finite-window sum representation.

## Main declarations

- `Papers.«arxiv-2511.07650».intensityMeasure`,
  `Papers.«arxiv-2511.07650».HasIntensityFunction`
- `Papers.«arxiv-2511.07650».campbell_lintegral`,
  `Papers.«arxiv-2511.07650».campbell_integrable_and_integral`,
  `Papers.«arxiv-2511.07650».campbell_integral_withDensity`
- `Papers.«arxiv-2511.07650».isOrderlyCountingMeasure_of_isPoissonRandomMeasure`
- `Papers.«arxiv-2511.07650».markedCountingMeasure`,
  `Papers.«arxiv-2511.07650».setIntegral_markedCountingMeasure_Ioc`,
  `Papers.«arxiv-2511.07650».intensityMeasure_markedCountingMeasure`

## Source correspondence

- `queue_loss_v2.tex` (`arXiv:2511.07650v2`):
  - `\label{subsec:intensity}`: `intensityMeasure`, `HasIntensityFunction`
  - `\label{thm:campbell}`: `campbell_lintegral`, `campbell_ae_integrable`,
    `campbell_integrable_and_integral`, `campbell_integral_withDensity`

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2511_07650

/-! ### Intensity measure, intensity function, and Campbell's formula (Sec 2.1) -/

section IntensityAndCampbell

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

/-- The intensity measure `ν(C) = E[N(C)]` of a random measure `N : Ω → Measure X` under `P`
(`\label{subsec:intensity}`, Brémaud Def. 10.2.13). -/
def intensityMeasure (P : Measure Ω) (N : Ω → Measure X) : Measure X :=
  P.bind N

/-- Definitional equation for `intensityMeasure`. -/
theorem intensityMeasure_def (P : Measure Ω) (N : Ω → Measure X) :
    intensityMeasure P N = P.bind N := rfl

/-- Evaluation of `intensityMeasure P N` on a measurable set `C`. -/
theorem intensityMeasure_apply {P : Measure Ω} {N : Ω → Measure X} (hN : Measurable N)
    {C : Set X} (hC : MeasurableSet C) :
    intensityMeasure P N C = ∫⁻ ω, N ω C ∂P :=
  Measure.bind_apply hC hN.aemeasurable

/-- Real expectation form `ν.real C = ∫ ω, (N ω).real C ∂P` when `ν C < ∞`. -/
theorem intensityMeasure_real_apply {P : Measure Ω} {N : Ω → Measure X} (hN : Measurable N)
    {C : Set X} (hC : MeasurableSet C) (hfin : intensityMeasure P N C ≠ ∞) :
    (intensityMeasure P N).real C = ∫ ω, (N ω).real C ∂P := by
  have hlt : ∫⁻ ω, N ω C ∂P < ∞ := by
    rw [← intensityMeasure_apply hN hC]
    exact hfin.lt_top
  have hm : Measurable fun ω ↦ N ω C := (Measure.measurable_coe hC).comp hN
  rw [measureReal_def, intensityMeasure_apply hN hC,
    ← integral_toReal hm.aemeasurable (MeasureTheory.ae_lt_top hm hlt.ne)]
  rfl

/-- A point process `N` admits intensity function `ζ : X → ℝ` relative to reference measure `μ`
when `ζ ≥ 0` is measurable and
`intensityMeasure P N = μ.withDensity (fun x ↦ ENNReal.ofReal (ζ x))`
(`\label{subsec:intensity}`). -/
def HasIntensityFunction (P : Measure Ω) (N : Ω → Measure X) (μ : Measure X)
    (ζ : X → ℝ) : Prop :=
  Measurable ζ ∧ (∀ x, 0 ≤ ζ x) ∧
    intensityMeasure P N = μ.withDensity (fun x ↦ ENNReal.ofReal (ζ x))

/-- Characterization of `HasIntensityFunction`. -/
@[simp, grind =]
theorem hasIntensityFunction_iff (P : Measure Ω) (N : Ω → Measure X) (μ : Measure X)
    (ζ : X → ℝ) :
    HasIntensityFunction P N μ ζ ↔
      Measurable ζ ∧ (∀ x, 0 ≤ ζ x) ∧
        intensityMeasure P N = μ.withDensity (fun x ↦ ENNReal.ofReal (ζ x)) := Iff.rfl

/-- Set-evaluation identity for a point process with intensity function `ζ`. -/
theorem HasIntensityFunction.apply_eq_setLIntegral {P : Measure Ω} {N : Ω → Measure X}
    {μ : Measure X} {ζ : X → ℝ} (h : HasIntensityFunction P N μ ζ)
    {C : Set X} (hC : MeasurableSet C) :
    intensityMeasure P N C = ∫⁻ x in C, ENNReal.ofReal (ζ x) ∂μ := by
  rw [h.2.2, withDensity_apply _ hC]

/-- **Campbell's formula for nonnegative measurable functions** (`\label{thm:campbell}`,
Brémaud Thm. 10.2.15) on an arbitrary measurable random measure `N`. -/
theorem campbell_lintegral {P : Measure Ω} {N : Ω → Measure X} (hN : Measurable N)
    {φ : X → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ ω, (∫⁻ x, φ x ∂(N ω)) ∂P = ∫⁻ x, φ x ∂(intensityMeasure P N) := by
  rw [intensityMeasure_def, Measure.lintegral_bind hN.aemeasurable hφ.aemeasurable]

/-- Campbell's nonnegative formula under an intensity function `ζ` with respect to `μ`. -/
theorem campbell_lintegral_withDensity {P : Measure Ω} {N : Ω → Measure X} (hN : Measurable N)
    {μ : Measure X} {ζ : X → ℝ} (hζ : HasIntensityFunction P N μ ζ)
    {φ : X → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ ω, (∫⁻ x, φ x ∂(N ω)) ∂P = ∫⁻ x, φ x * ENNReal.ofReal (ζ x) ∂μ := by
  rw [campbell_lintegral hN hφ, hζ.2.2,
    lintegral_withDensity_eq_lintegral_mul₀ hζ.1.ennreal_ofReal.aemeasurable hφ.aemeasurable]
  refine lintegral_congr fun x ↦ mul_comm _ _

/-- If `φ` is `ν`-integrable, then `φ` is almost surely `N ω`-integrable
(`\label{thm:campbell}`). -/
theorem campbell_ae_integrable {P : Measure Ω} {N : Ω → Measure X} (hN : Measurable N)
    {φ : X → ℝ} (hφ : Measurable φ) (hint : Integrable φ (intensityMeasure P N)) :
    ∀ᵐ ω ∂P, Integrable φ (N ω) := by
  have hm : Measurable fun ω ↦ ∫⁻ x, ‖φ x‖ₑ ∂(N ω) :=
    (Measure.measurable_lintegral hφ.eNorm).comp hN
  have hlt : ∫⁻ ω, (∫⁻ x, ‖φ x‖ₑ ∂(N ω)) ∂P < ∞ := by
    rw [campbell_lintegral hN hφ.eNorm]
    exact hint.2
  filter_upwards [MeasureTheory.ae_lt_top hm hlt.ne] with ω hω
  exact ⟨hφ.aestronglyMeasurable, hω⟩

private lemma campbell_nonneg {P : Measure Ω} {N : Ω → Measure X} (hN : Measurable N)
    {u : X → ℝ} (hu : Measurable u) (hu0 : ∀ x, 0 ≤ u x)
    (hint : Integrable u (intensityMeasure P N)) :
    Integrable (fun ω ↦ ∫ x, u x ∂(N ω)) P ∧
      ∫ ω, (∫ x, u x ∂(N ω)) ∂P = ∫ x, u x ∂(intensityMeasure P N) := by
  let F : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ x, ENNReal.ofReal (u x) ∂(N ω)
  have hF_m : Measurable F := (Measure.measurable_lintegral hu.ennreal_ofReal).comp hN
  have hF_lt : ∫⁻ ω, F ω ∂P < ∞ := by
    dsimp only [F]
    rw [campbell_lintegral hN hu.ennreal_ofReal]
    have heq : (fun x ↦ ENNReal.ofReal (u x)) = fun x ↦ ‖u x‖ₑ := funext fun x ↦ by
      rw [← ofReal_norm, Real.norm_of_nonneg (hu0 x)]
    rw [heq]
    exact hint.2
  have hpt (ω : Ω) : ∫ x, u x ∂(N ω) = (F ω).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hu0) hu.aestronglyMeasurable
  simp_rw [hpt]
  refine ⟨integrable_toReal_of_lintegral_ne_top hF_m.aemeasurable hF_lt.ne, ?_⟩
  rw [integral_toReal hF_m.aemeasurable (MeasureTheory.ae_lt_top hF_m hF_lt.ne)]
  dsimp only [F]
  rw [campbell_lintegral hN hu.ennreal_ofReal,
    ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hu0) hu.aestronglyMeasurable]

/-- **Campbell's formula for signed `ν`-integrable functions** (`\label{thm:campbell}`):
`ω ↦ ∫ x, φ x ∂(N ω)` is `P`-integrable and `E[∫ φ dN] = ∫ φ dν`. -/
theorem campbell_integrable_and_integral {P : Measure Ω} {N : Ω → Measure X} (hN : Measurable N)
    {φ : X → ℝ} (hφ : Measurable φ) (hint : Integrable φ (intensityMeasure P N)) :
    Integrable (fun ω ↦ ∫ x, φ x ∂(N ω)) P ∧
      ∫ ω, (∫ x, φ x ∂(N ω)) ∂P = ∫ x, φ x ∂(intensityMeasure P N) := by
  let uPos : X → ℝ := fun x ↦ max (φ x) 0
  let uNeg : X → ℝ := fun x ↦ max (-φ x) 0
  have huPos : Measurable uPos := hφ.max measurable_const
  have huNeg : Measurable uNeg := hφ.neg.max measurable_const
  have h1 := campbell_nonneg hN huPos (fun _ ↦ le_max_right _ _) hint.pos_part
  have h2 := campbell_nonneg hN huNeg (fun _ ↦ le_max_right _ _) hint.neg_part
  have hae :
      (fun ω ↦ ∫ x, φ x ∂(N ω)) =ᵐ[P] fun ω ↦ (∫ x, uPos x ∂(N ω)) - ∫ x, uNeg x ∂(N ω) := by
    filter_upwards [campbell_ae_integrable hN huPos hint.pos_part,
      campbell_ae_integrable hN huNeg hint.neg_part] with ω hω1 hω2
    rw [← integral_sub hω1 hω2]
    congr 1 with x
    exact (max_zero_sub_max_neg_zero_eq_self (φ x)).symm
  refine ⟨(h1.1.sub h2.1).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_sub h1.1 h2.1, h1.2, h2.2,
    ← integral_sub hint.pos_part hint.neg_part]
  congr 1 with x
  exact max_zero_sub_max_neg_zero_eq_self (φ x)

/-- Real-valued Campbell integral identity under an intensity function `ζ`. -/
theorem campbell_integral_withDensity {P : Measure Ω} {N : Ω → Measure X} (hN : Measurable N)
    {μ : Measure X} {ζ : X → ℝ} (hζ : HasIntensityFunction P N μ ζ)
    {φ : X → ℝ} (hφ : Measurable φ) (hint : Integrable (fun x ↦ φ x * ζ x) μ) :
    ∫ ω, (∫ x, φ x ∂(N ω)) ∂P = ∫ x, φ x * ζ x ∂μ := by
  have hint_ν : Integrable φ (intensityMeasure P N) := by
    rw [hζ.2.2, integrable_withDensity_iff_integrable_smul₀' hζ.1.ennreal_ofReal.aemeasurable]
    · refine hint.congr (ae_of_all _ fun x ↦ ?_)
      dsimp only [smul_eq_mul]
      rw [ENNReal.toReal_ofReal (hζ.2.1 x), mul_comm]
    · exact ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [(campbell_integrable_and_integral hN hφ hint_ν).2, hζ.2.2,
    integral_withDensity_eq_integral_toReal_smul₀ hζ.1.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) φ]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (hζ.2.1 x), mul_comm]

end IntensityAndCampbell

/-! ### Orderliness of Poisson random measures on `(0, ∞)` -/

section PoissonOrderliness

private lemma one_sub_add_mul_exp_neg_le {r : ℝ} (hr : 0 ≤ r) :
    1 - (1 + r) * Real.exp (-r) ≤ r ^ 2 / 2 := by
  let h : ℝ → ℝ := fun x ↦ x ^ 2 / 2 + (1 + x) * Real.exp (-x) - 1
  have hh0 : h 0 = 0 := by simp [h]
  have hderiv (x : ℝ) : HasDerivAt h (x * (1 - Real.exp (-x))) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
      simpa using ((hasDerivAt_pow 2 x).div_const 2)
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 + t) * Real.exp (-t)) (-x * Real.exp (-x)) x := by
      have ha : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := (hasDerivAt_id x).const_add 1
      have hb : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x :=
        ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).congr_deriv (by ring)
      convert ha.mul hb using 1
      ring
    convert (h1.add h2).sub_const 1 using 1
    ring
  have hmono : MonotoneOn h (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_
    have hx0 : 0 ≤ x := interior_subset hx
    rw [(hderiv x).deriv]
    exact mul_nonneg hx0 (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx0)))
  have hle : h 0 ≤ h r := hmono (mem_Ici.mpr le_rfl) hr hr
  rw [hh0] at hle
  dsimp only [h] at hle
  linarith

/-- Second-order tail bound for a Poisson variable: `Po(r){k | 2 ≤ k} ≤ r ^ 2 / 2`. -/
theorem poissonMeasure_ge_two_le (r : ℝ≥0) :
    (poissonMeasure r).real {k : ℕ | 2 ≤ k} ≤ (r : ℝ) ^ 2 / 2 := by
  have hdisj : Disjoint ({0} : Set ℕ) {1} := by simp
  have hcompl : ({k : ℕ | 2 ≤ k} : Set ℕ) = ({0} ∪ {1})ᶜ := by
    ext k
    simp only [mem_ofPred_eq, mem_compl_iff, mem_union, mem_singleton_iff]
    omega
  rw [hcompl, measureReal_compl (by simp), probReal_univ,
    measureReal_union hdisj (by simp), measureReal_def, measureReal_def,
    poissonMeasure_singleton, poissonMeasure_singleton]
  have hp0 : 0 ≤ Real.exp (-(r : ℝ)) * (r : ℝ) ^ 0 / Nat.factorial 0 := by positivity
  have hp1 : 0 ≤ Real.exp (-(r : ℝ)) * (r : ℝ) ^ 1 / Nat.factorial 1 := by positivity
  rw [ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal hp1]
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
    Nat.factorial_one]
  calc 1 - (Real.exp (-(r : ℝ)) + Real.exp (-(r : ℝ)) * (r : ℝ))
      = 1 - (1 + (r : ℝ)) * Real.exp (-(r : ℝ)) := by ring
    _ ≤ (r : ℝ) ^ 2 / 2 := one_sub_add_mul_exp_neg_le r.coe_nonneg

private lemma exists_dyadic_subinterval_le {Λ : Measure ℝ} [NullSingletonClass Λ]
    {N : ℕ} (hN : 1 ≤ N) (hΛN : Λ (Ioc 0 N) < ∞) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∀ j : Fin (2 ^ k),
      Λ.real (Ioc ((j : ℝ) * N / (2 : ℝ) ^ k) (((j : ℝ) + 1) * N / (2 : ℝ) ^ k)) ≤ ε := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let μN : Measure ℝ := Λ.restrict (Ioc 0 N)
  have : IsFiniteMeasure μN := ⟨by simp [μN, hΛN]⟩
  have : NullSingletonClass μN := ⟨fun x ↦ by
    rw [Measure.restrict_apply (measurableSet_singleton x)]
    exact measure_mono_null inter_subset_left (measure_singleton x)⟩
  by_cases hc0 : μN univ = 0
  · refine ⟨0, fun j ↦ ?_⟩
    have hj0 : (j : ℕ) = 0 := Nat.lt_one_iff.mp (by simp)
    have hsub : Ioc ((j : ℝ) * N / (2 : ℝ) ^ 0) (((j : ℝ) + 1) * N / (2 : ℝ) ^ 0) ⊆ Ioc 0 N := by
      rw [hj0]
      simp
    have h0 : Λ (Ioc ((j : ℝ) * N / (2 : ℝ) ^ 0) (((j : ℝ) + 1) * N / (2 : ℝ) ^ 0)) = 0 :=
      measure_mono_null hsub (by simpa [μN] using hc0)
    rw [measureReal_def, h0, ENNReal.toReal_zero]
    exact hε.le
  · let c := μN univ
    let Q : Measure ℝ := c⁻¹ • μN
    have hc_ne_top : c ≠ ∞ := measure_ne_top μN univ
    have : IsProbabilityMeasure Q := ⟨by
      simp only [Q, smul_apply, smul_eq_mul]
      exact ENNReal.inv_mul_cancel hc0 hc_ne_top⟩
    have : NullSingletonClass Q := ⟨fun x ↦ by simp [Q, measure_singleton x]⟩
    have hcont : ContinuousOn (cdf Q) (Icc (0 : ℝ) N) :=
      (Measure.continuous_cdf_of_noAtoms Q).continuousOn
    have hunif : UniformContinuousOn (cdf Q) (Icc (0 : ℝ) N) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hcont
    have hc_pos : 0 < c.toReal := ENNReal.toReal_pos hc0 hc_ne_top
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / c.toReal)
      (div_pos hε hc_pos)
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hδ_pos hN0) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨k, fun j ↦ ?_⟩
    let a : ℝ := (j : ℝ) * N / (2 : ℝ) ^ k
    let b : ℝ := ((j : ℝ) + 1) * N / (2 : ℝ) ^ k
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hj_lt : (j : ℝ) + 1 ≤ (2 : ℝ) ^ k := by exact_mod_cast (j.isLt : (j : ℕ) < 2 ^ k)
    have ha0 : 0 ≤ a := by dsimp only [a]; positivity
    have hbN : b ≤ N := by
      dsimp only [b]
      rw [div_le_iff₀ h2k_pos]
      exact (mul_le_mul_of_nonneg_right hj_lt hN0.le).trans_eq (mul_comm _ _)
    have hab : a ≤ b := by
      dsimp only [a, b]
      gcongr
      linarith
    have ha_mem : a ∈ Icc (0 : ℝ) N := ⟨ha0, hab.trans hbN⟩
    have hb_mem : b ∈ Icc (0 : ℝ) N := ⟨ha0.trans hab, hbN⟩
    have hdist : dist b a < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hab)]
      have hsub : b - a = N * ((1 / 2 : ℝ) ^ k) := by
        dsimp only [a, b]
        rw [one_div, inv_pow]
        ring
      rw [hsub]
      exact (lt_div_iff₀' hN0).mp hk
    have hcdf_le : cdf Q b - cdf Q a ≤ ε / c.toReal := by
      have hd := hδ b hb_mem a ha_mem hdist
      rw [Real.dist_eq] at hd
      exact (le_abs_self _).trans hd.le
    have hQ_sub : Q.real (Ioc a b) = cdf Q b - cdf Q a :=
      Measure.measureReal_Ioc_eq_cdf_sub Q hab
    have hQ_eq : Q.real (Ioc a b) = c.toReal⁻¹ * Λ.real (Ioc a b) := by
      have hsub : Ioc a b ⊆ Ioc 0 N := Ioc_subset_Ioc ha0 hbN
      have hμ_eq : μN (Ioc a b) = Λ (Ioc a b) := by
        dsimp only [μN]
        rw [Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr hsub]
      dsimp only [Q]
      rw [measureReal_def, measureReal_def, smul_apply, smul_eq_mul, hμ_eq,
        ENNReal.toReal_mul, ENNReal.toReal_inv]
    rw [hQ_eq] at hQ_sub
    have hmul := mul_le_mul_of_nonneg_left (hQ_sub ▸ hcdf_le) hc_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul, mul_div_cancel₀ _ hc_pos.ne'] at hmul

/-- Any Poisson random measure on `ℝ` with atomless, bounded-interval-finite intensity `Λ` is an
orderly counting random measure on `(0, ∞)`. -/
theorem isOrderlyCountingMeasure_of_isPoissonRandomMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {A : Ω → Measure ℝ} {Λ : Measure ℝ}
    (hA : TauCeti.Probability.IsPoissonRandomMeasure P A Λ)
    [NullSingletonClass Λ] (hΛ : ∀ T ≥ 0, Λ (Ioc 0 T) < ∞) :
    IsOrderlyCountingMeasure A P := by
  have : IsProbabilityMeasure P := hA.isProbabilityMeasure
  have hΛ_sf : SigmaFinite (Λ.restrict (Ioi 0)) := by
    refine ⟨⟨⟨fun n ↦ Iic ((n : ℝ) + 1), fun _ ↦ mem_univ _, fun n ↦ ?_, ?_⟩⟩⟩
    · rw [Measure.restrict_apply measurableSet_Iic, show Iic ((n : ℝ) + 1) ∩ Ioi 0 =
          Ioc 0 ((n : ℝ) + 1) by ext x; simp [and_comm]]
      exact hΛ (n + 1) (by positivity)
    · ext x
      simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_ge x
      exact ⟨n, hn.trans (le_add_of_nonneg_right zero_le_one)⟩
  have hint : ∀ᵐ ω ∂P, ((A ω).restrict (Ioi 0)).IsIntegerValued :=
    (hA.restrict measurableSet_Ioi).ae_isIntegerValued
  have hfin : ∀ᵐ ω ∂P, ∀ T ≥ 0, A ω (Ioc 0 T) < ∞ := by
    have hall : ∀ᵐ ω ∂P, ∀ N : ℕ, A ω (Ioc 0 ((N : ℝ) + 1)) < ∞ := by
      rw [ae_all_iff]
      intro N
      exact hA.ae_lt_top measurableSet_Ioc (hΛ (N + 1) (by positivity))
    filter_upwards [hall] with ω hω T hT
    obtain ⟨N, hTN⟩ := exists_nat_ge T
    exact (measure_mono (Ioc_subset_Ioc_right
      (hTN.trans (le_add_of_nonneg_right zero_le_one)))).trans_lt (hω N)
  have hsimp_N (N : ℕ) (hN : 1 ≤ N) :
      ∀ᵐ ω ∂P, ∀ x ∈ Ioc (0 : ℝ) N, A ω {x} ≤ 1 := by
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hΛN : Λ (Ioc 0 N) < ∞ := hΛ N (Nat.cast_nonneg N)
    have hno_two : P {ω | ∃ x ∈ Ioc (0 : ℝ) N, 2 ≤ A ω {x}} = 0 := by
      have hle_zero : P.real {ω | ∃ x ∈ Ioc (0 : ℝ) N, 2 ≤ A ω {x}} ≤ 0 := by
        refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
        rw [zero_add]
        let ε : ℝ := 2 * δ / (Λ.real (Ioc 0 N) + 1)
        have hε : 0 < ε := div_pos (by positivity) (by positivity)
        obtain ⟨k, hk⟩ := exists_dyadic_subinterval_le hN hΛN hε
        let J : Fin (2 ^ k) → Set ℝ := fun j ↦
          Ioc ((j : ℝ) * N / (2 : ℝ) ^ k) (((j : ℝ) + 1) * N / (2 : ℝ) ^ k)
        have hJ_meas (j : Fin (2 ^ k)) : MeasurableSet (J j) := measurableSet_Ioc
        have hJ_sub (j : Fin (2 ^ k)) : J j ⊆ Ioc 0 N := by
          refine Ioc_subset_Ioc (by positivity) ?_
          rw [div_le_iff₀ (by positivity)]
          have hj1 : (j : ℝ) + 1 ≤ (2 : ℝ) ^ k := by exact_mod_cast (j.isLt : (j : ℕ) < 2 ^ k)
          exact (mul_le_mul_of_nonneg_right hj1 hN0.le).trans_eq (mul_comm _ _)
        have hJ_fin (j : Fin (2 ^ k)) : Λ (J j) < ∞ :=
          (measure_mono (hJ_sub j)).trans_lt hΛN
        have hcover : {ω | ∃ x ∈ Ioc (0 : ℝ) N, 2 ≤ A ω {x}} ⊆
            ⋃ j : Fin (2 ^ k), {ω | 2 ≤ A ω (J j)} := by
          intro ω ⟨x, hx, hx2⟩
          rw [mem_iUnion]
          have hx_pos : 0 < x := hx.1
          have hx0 : 0 < x * (2 : ℝ) ^ k / N := by positivity
          have hxN : x * (2 : ℝ) ^ k / N ≤ (2 : ℝ) ^ k := by
            rw [div_le_iff₀ hN0]
            exact (mul_le_mul_of_nonneg_right hx.2 (by positivity)).trans_eq (mul_comm _ _)
          obtain ⟨j, hj1, hj2⟩ : ∃ j : ℕ, j < 2 ^ k ∧
              (j : ℝ) < x * (2 : ℝ) ^ k / N ∧ x * (2 : ℝ) ^ k / N ≤ (j : ℝ) + 1 := by
            by_cases htop : x * (2 : ℝ) ^ k / N = (2 : ℝ) ^ k
            · refine ⟨2 ^ k - 1, Nat.sub_lt (pow_pos (by decide) k) one_pos, ?_, ?_⟩
              · rw [htop, Nat.cast_sub (Nat.one_le_pow k 2 (by decide)), Nat.cast_pow,
                  Nat.cast_ofNat, Nat.cast_one]
                linarith
              · rw [htop, Nat.cast_sub (Nat.one_le_pow k 2 (by decide)), Nat.cast_pow,
                  Nat.cast_ofNat, Nat.cast_one]
                linarith
            · have hlt : x * (2 : ℝ) ^ k / N < (2 : ℝ) ^ k := lt_of_le_of_ne hxN htop
              let m := Nat.ceil (x * (2 : ℝ) ^ k / N)
              have hm_pos : 1 ≤ m := Nat.one_le_ceil_iff.mpr hx0
              have hm_le : m ≤ 2 ^ k := by
                have hceil : (m : ℝ) < (2 : ℝ) ^ k + 1 :=
                  (Nat.ceil_lt_add_one hx0.le).trans (by linarith)
                have hm_lt : m < 2 ^ k + 1 := by exact_mod_cast hceil
                omega
              refine ⟨m - 1, Nat.sub_lt_left_of_lt_add hm_pos (by omega), ?_, ?_⟩
              · rw [Nat.cast_sub hm_pos, Nat.cast_one]
                by_contra h
                push Not at h
                have h' : x * (2 : ℝ) ^ k / N ≤ ((m - 1 : ℕ) : ℝ) := by
                  rw [Nat.cast_sub hm_pos, Nat.cast_one]
                  exact h
                have hce : m ≤ m - 1 := Nat.ceil_le.mpr h'
                omega
              · rw [Nat.cast_sub hm_pos, Nat.cast_one, sub_add_cancel]
                exact Nat.le_ceil _
          refine ⟨⟨j, hj1⟩, hx2.trans (measure_mono (singleton_subset_iff.mpr ⟨?_, ?_⟩))⟩
          · rw [div_lt_iff₀ (by positivity)]
            exact (lt_div_iff₀ hN0).mp hj2.1 |>.trans_eq (by ring)
          · rw [le_div_iff₀ (by positivity)]
            exact ((div_le_iff₀ hN0).mp hj2.2).trans_eq' (by ring)
        have hE_meas (j : Fin (2 ^ k)) : MeasurableSet {ω | 2 ≤ A ω (J j)} :=
          measurableSet_le measurable_const
            ((Measure.measurable_coe (hJ_meas j)).comp hA.measurable)
        have hmono := measureReal_mono (μ := P) hcover (measure_ne_top P _)
        have hunion := measureReal_iUnion_fintype_le (μ := P) (fun j ↦ {ω | 2 ≤ A ω (J j)})
        have hprob (j : Fin (2 ^ k)) :
            P.real {ω | 2 ≤ A ω (J j)} ≤ (Λ.real (J j)) ^ 2 / 2 := by
          have hlaw := hA.hasLaw_natFloor (hJ_meas j) (hJ_fin j)
          have hset : {ω | (2 : ℝ≥0∞) ≤ A ω (J j)} =ᵐ[P]
              {ω | 2 ≤ ⌊(A ω (J j)).toNNReal⌋₊} := by
            filter_upwards [hA.ae_exists_eq_natCast (hJ_meas j) (hJ_fin j)] with ω ⟨m, hm⟩
            simp only [hm]
            rw [ENNReal.toNNReal_natCast, Nat.floor_natCast]
            exact ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by exact_mod_cast h⟩
          have hmap_eq : P.real {ω | 2 ≤ ⌊(A ω (J j)).toNNReal⌋₊} =
              (poissonMeasure (Λ (J j)).toNNReal).real {m : ℕ | 2 ≤ m} := by
            change (P {ω | 2 ≤ ⌊(A ω (J j)).toNNReal⌋₊}).toReal =
              ((poissonMeasure (Λ (J j)).toNNReal) (Ici (2 : ℕ))).toReal
            rw [← hlaw.map_eq, Measure.map_apply_of_aemeasurable hlaw.aemeasurable
              measurableSet_Ici]
            rfl
          rw [measureReal_congr hset, hmap_eq]
          have hle := poissonMeasure_ge_two_le (Λ (J j)).toNNReal
          rw [measureReal_def] at hle
          rw [measureReal_def, measureReal_def, ← ENNReal.coe_toNNReal (hJ_fin j).ne]
          exact hle
        have hdisj : Pairwise (Disjoint on J) := by
          intro i j hij
          rcases lt_or_gt_of_ne (Fin.val_injective.ne hij) with hlt | hlt
          · refine disjoint_left.mpr fun x hxi hxj ↦ ?_
            have hi1 : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
            have hle : ((i : ℝ) + 1) * N / (2 : ℝ) ^ k ≤ (j : ℝ) * N / (2 : ℝ) ^ k := by
              gcongr
            exact hle.not_gt (hxj.1.trans_le hxi.2)
          · refine disjoint_left.mpr fun x hxi hxj ↦ ?_
            have hj1 : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
            have hle : ((j : ℝ) + 1) * N / (2 : ℝ) ^ k ≤ (i : ℝ) * N / (2 : ℝ) ^ k := by
              gcongr
            exact hle.not_gt (hxi.1.trans_le hxj.2)
        have hsum_lam : ∑ j : Fin (2 ^ k), Λ.real (J j) ≤ Λ.real (Ioc 0 N) := by
          have hdisj' : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (2 ^ k))) J :=
            fun i _ j _ hij ↦ hdisj hij
          rw [← measureReal_biUnion_finset hdisj' (fun j _ ↦ hJ_meas j) (fun j _ ↦ (hJ_fin j).ne)]
          exact measureReal_mono (iUnion₂_subset fun j _ ↦ hJ_sub j) hΛN.ne
        have hsum_sq : ∑ j : Fin (2 ^ k), (Λ.real (J j)) ^ 2 / 2 ≤
            (ε / 2) * Λ.real (Ioc 0 N) := by
          calc ∑ j : Fin (2 ^ k), (Λ.real (J j)) ^ 2 / 2
              = ∑ j : Fin (2 ^ k), (Λ.real (J j) / 2) * Λ.real (J j) := by
                refine Finset.sum_congr rfl fun j _ ↦ by ring
            _ ≤ ∑ j : Fin (2 ^ k), (ε / 2) * Λ.real (J j) := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hk j) (by norm_num))
                  ENNReal.toReal_nonneg
            _ = (ε / 2) * ∑ j : Fin (2 ^ k), Λ.real (J j) := by
                rw [← Finset.mul_sum]
            _ ≤ (ε / 2) * Λ.real (Ioc 0 N) := by
                exact mul_le_mul_of_nonneg_left hsum_lam (by positivity)
        calc P.real {ω | ∃ x ∈ Ioc (0 : ℝ) N, 2 ≤ A ω {x}}
            ≤ P.real (⋃ j : Fin (2 ^ k), {ω | 2 ≤ A ω (J j)}) := hmono
          _ ≤ ∑ j : Fin (2 ^ k), P.real {ω | 2 ≤ A ω (J j)} := hunion
          _ ≤ ∑ j : Fin (2 ^ k), (Λ.real (J j)) ^ 2 / 2 :=
              Finset.sum_le_sum fun j _ ↦ hprob j
          _ ≤ (ε / 2) * Λ.real (Ioc 0 N) := hsum_sq
          _ ≤ δ := by
              dsimp only [ε]
              have hl : 0 ≤ Λ.real (Ioc 0 N) := ENNReal.toReal_nonneg
              rw [show (2 * δ / (Λ.real (Ioc 0 N) + 1) / 2) * Λ.real (Ioc 0 N) =
                  δ * (Λ.real (Ioc 0 N) / (Λ.real (Ioc 0 N) + 1)) by ring]
              exact mul_le_of_le_one_right hδ.le ((div_le_one (by positivity)).mpr (by linarith))
      have hle_0 : P {ω | ∃ x ∈ Ioc (0 : ℝ) N, 2 ≤ A ω {x}} ≤ 0 := by
        rw [measureReal_def] at hle_zero
        have hlt := measure_lt_top P {ω | ∃ x ∈ Ioc (0 : ℝ) N, 2 ≤ A ω {x}}
        exact (ENNReal.toReal_le_toReal hlt.ne ENNReal.zero_ne_top).mp
          (by simpa only [ENNReal.toReal_zero] using hle_zero)
      exact le_antisymm hle_0 bot_le
    have hae_no_two : ∀ᵐ ω ∂P, ¬ (∃ x ∈ Ioc (0 : ℝ) N, 2 ≤ A ω {x}) := by
      rw [ae_iff]
      simpa only [mem_ofPred_eq, Classical.not_not] using hno_two
    filter_upwards [hae_no_two, hint, hfin] with ω hω hω_int hω_fin x hx
    have hlt2 : A ω {x} < 2 := not_le.mp fun h2 ↦ hω ⟨x, hx, h2⟩
    have hsing_fin : ((A ω).restrict (Ioi 0)) {x} < ∞ := by
      rw [Measure.restrict_apply (measurableSet_singleton x),
        singleton_inter_of_mem (mem_Ioi.mpr hx.1)]
      exact (measure_mono (singleton_subset_iff.mpr hx)).trans_lt (hω_fin N (by positivity))
    obtain ⟨m, hm⟩ := hω_int.exists_eq_natCast (measurableSet_singleton x) hsing_fin
    rw [Measure.restrict_apply (measurableSet_singleton x),
      singleton_inter_of_mem (mem_Ioi.mpr hx.1)] at hm
    rw [hm] at hlt2 ⊢
    norm_cast at hlt2 ⊢
    omega
  have hall_simp : ∀ᵐ ω ∂P, ∀ N : ℕ, ∀ x ∈ Ioc (0 : ℝ) (N + 1 : ℕ), A ω {x} ≤ 1 := by
    rw [ae_all_iff]
    intro N
    exact hsimp_N (N + 1) (Nat.le_add_left 1 N)
  filter_upwards [hint, hall_simp, hfin] with ω hω1 hω2 hω3
  refine ⟨hω1, fun x hx ↦ ?_, hω3⟩
  obtain ⟨N, hN⟩ := exists_nat_ge x
  exact hω2 N x ⟨hx, hN.trans (by exact_mod_cast Nat.le_succ N)⟩

end PoissonOrderliness

/-! ### Marked counting measure and its Campbell identity -/

section MarkedCountingMeasure

/-- The marked counting measure `ℳ(C × L) = ∑_i 1_{T_i ∈ C, V_i ∈ L}` associated with arrival
times `countingJumpTime (A ω) i` and marks `V i ω` (`\label{sec:prelim}`). Note: jump indices
`i : ℕ` are 0-indexed. -/
def markedCountingMeasure {Ω : Type*} (A : Ω → Measure ℝ) (V : ℕ → Ω → ℝ) (ω : Ω) :
    Measure (ℝ × ℝ) :=
  Measure.sum fun i : ℕ ↦
    if countingJumpTime (A ω) i ≠ ∞ then
      Measure.dirac ((countingJumpTime (A ω) i).toReal, V i ω)
    else 0

/-- Defining equation for `markedCountingMeasure`. -/
theorem markedCountingMeasure_def {Ω : Type*} (A : Ω → Measure ℝ) (V : ℕ → Ω → ℝ) (ω : Ω) :
    markedCountingMeasure A V ω = Measure.sum fun i : ℕ ↦
      if countingJumpTime (A ω) i ≠ ∞ then
        Measure.dirac ((countingJumpTime (A ω) i).toReal, V i ω)
      else 0 := rfl

/-- Measurability of `ω ↦ markedCountingMeasure A V ω`. -/
@[fun_prop]
theorem measurable_markedCountingMeasure {Ω : Type*} [MeasurableSpace Ω]
    {A : Ω → Measure ℝ} {V : ℕ → Ω → ℝ}
    (hA : Measurable A) (hV : ∀ i, Measurable (V i)) :
    Measurable (markedCountingMeasure A V) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  simp only [markedCountingMeasure_def, Measure.sum_apply _ hs]
  refine Measurable.tsum fun i ↦ ?_
  have hT : Measurable fun ω ↦ countingJumpTime (A ω) i :=
    (measurable_countingJumpTime i).comp hA
  have h1 : Measurable fun ω ↦ Measure.dirac ((countingJumpTime (A ω) i).toReal, V i ω) s :=
    (Measure.measurable_coe hs).comp
      (Measure.measurable_dirac.comp ((ENNReal.measurable_toReal.comp hT).prodMk (hV i)))
  have hne : MeasurableSet {ω | countingJumpTime (A ω) i ≠ ∞} :=
    (measurableSet_eq_fun hT measurable_const).compl
  have heq : (fun ω ↦ (if countingJumpTime (A ω) i ≠ ∞ then
      Measure.dirac ((countingJumpTime (A ω) i).toReal, V i ω) else 0) s) =
      fun ω ↦ if countingJumpTime (A ω) i ≠ ∞ then
        Measure.dirac ((countingJumpTime (A ω) i).toReal, V i ω) s else 0 := by
    funext ω
    split_ifs <;> simp
  rw [heq]
  exact h1.ite hne measurable_const

/-- Pathwise `lintegral` expansion of `markedCountingMeasure A V ω`. -/
theorem lintegral_markedCountingMeasure {Ω : Type*} (A : Ω → Measure ℝ) (V : ℕ → Ω → ℝ) (ω : Ω)
    (φ : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ p, φ p ∂(markedCountingMeasure A V ω) =
      ∑' i : ℕ, if countingJumpTime (A ω) i ≠ ∞ then
        φ ((countingJumpTime (A ω) i).toReal, V i ω) else 0 := by
  rw [markedCountingMeasure_def, MeasureTheory.lintegral_sum_measure φ _]
  refine tsum_congr fun i ↦ ?_
  split_ifs <;> simp

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih => simp [Finset.sum_insert has, ih]

private lemma integrable_and_integral_finset_sum_dirac {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Finset ℕ) (f : ℕ → α) (φ : α → ℝ) :
    Integrable φ (∑ i ∈ s, Measure.dirac (f i)) ∧
      ∫ p, φ p ∂(∑ i ∈ s, Measure.dirac (f i)) = ∑ i ∈ s, φ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have hdir : Integrable φ (Measure.dirac (f a)) := integrable_dirac (by simp)
    rw [Finset.sum_insert has, Finset.sum_insert has]
    refine ⟨hdir.add_measure ih.1, ?_⟩
    rw [integral_add_measure hdir ih.1, integral_dirac, ih.2]

/-- Finite-window pathwise Bochner integral of a function on `Ioc 0 T ×ˢ univ` against
`markedCountingMeasure A V ω` for an integer-valued locally finite measure `A ω`. -/
theorem setIntegral_markedCountingMeasure_Ioc {Ω : Type*} {A : Ω → Measure ℝ}
    {V : ℕ → Ω → ℝ} {ω : Ω}
    (hint : ((A ω).restrict (Ioi 0)).IsIntegerValued) (hfin : ∀ T ≥ 0, A ω (Ioc 0 T) < ∞)
    {T : ℝ} (hT : 0 ≤ T) (φ : ℝ × ℝ → ℝ) :
    ∫ p in Ioc 0 T ×ˢ univ, φ p ∂(markedCountingMeasure A V ω) =
      ∑ i ∈ Finset.range ⌊(A ω).real (Ioc 0 T)⌋₊,
        φ ((countingJumpTime (A ω) i).toReal, V i ω) := by
  obtain ⟨m, hm, hmr⟩ := orderly_count_nat hint hfin hT
  have hfloor : ⌊(A ω).real (Ioc 0 T)⌋₊ = m := by rw [hmr, Nat.floor_natCast]
  rw [hfloor]
  have hiff (i : ℕ) : (countingJumpTime (A ω) i ≠ ∞ ∧
      ((countingJumpTime (A ω) i).toReal, V i ω) ∈ Ioc 0 T ×ˢ univ) ↔ i < m := by
    simp only [mem_prod, mem_univ, and_true, mem_Ioc]
    constructor
    · rintro ⟨hi, _, hiT⟩
      have hle : countingJumpTime (A ω) i ≤ ENNReal.ofReal T := by
        rw [← ENNReal.ofReal_toReal hi]
        exact ENNReal.ofReal_le_ofReal hiT
      rw [countingJumpTime_le_ofReal_iff hfin i hT, hm] at hle
      exact_mod_cast hle
    · intro him
      have hle : countingJumpTime (A ω) i ≤ ENNReal.ofReal T := by
        rw [countingJumpTime_le_ofReal_iff hfin i hT, hm]
        exact_mod_cast him
      have hi : countingJumpTime (A ω) i ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
      refine ⟨hi, ENNReal.toReal_pos (countingJumpTime_pos hfin i).ne' hi, ?_⟩
      exact (ENNReal.toReal_le_toReal hi ENNReal.ofReal_ne_top).mpr hle |>.trans_eq
        (ENNReal.toReal_ofReal hT)
  let Mω : Measure (ℝ × ℝ) := (markedCountingMeasure A V ω).restrict (Ioc 0 T ×ˢ univ)
  have hMω : Mω = ∑ i ∈ Finset.range m,
      Measure.dirac ((countingJumpTime (A ω) i).toReal, V i ω) := by
    ext s hs
    dsimp only [Mω]
    rw [Measure.restrict_apply hs, markedCountingMeasure_def,
      Measure.sum_apply _ (hs.inter (measurableSet_Ioc.prod MeasurableSet.univ)),
      finset_sum_measure_apply]
    rw [tsum_eq_sum (s := Finset.range m)]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      obtain ⟨hfi, hmem⟩ := (hiff i).mpr (Finset.mem_range.mp hi)
      split_ifs
      · rw [Measure.dirac_apply' _ hs,
          Measure.dirac_apply' _ (hs.inter (measurableSet_Ioc.prod MeasurableSet.univ))]
        by_cases hmem_s : ((countingJumpTime (A ω) i).toReal, V i ω) ∈ s
        · simp [hmem_s, hmem]
        · simp [hmem_s]
    · intro i hi
      have hnot : ¬ (countingJumpTime (A ω) i ≠ ∞ ∧
          ((countingJumpTime (A ω) i).toReal, V i ω) ∈ Ioc 0 T ×ˢ univ) :=
        fun h ↦ hi (Finset.mem_range.mpr ((hiff i).mp h))
      split_ifs with hfi
      · rw [Measure.dirac_apply' _ (hs.inter (measurableSet_Ioc.prod MeasurableSet.univ)),
          indicator_of_notMem]
        intro hmem
        exact hnot ⟨hfi, hmem.2⟩
      · simp
  change ∫ p, φ p ∂Mω = _
  rw [hMω]
  exact (integrable_and_integral_finset_sum_dirac (Finset.range m)
    (fun i ↦ ((countingJumpTime (A ω) i).toReal, V i ω)) φ).2

/-- Intensity measure of `markedCountingMeasure A V` when `A` is an orderly counting measure on
`(0, ∞)` with intensity `Λ` and marks `(V i)` are independent of `A` with common law `G`. -/
theorem intensityMeasure_markedCountingMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Ω → Measure ℝ} {V : ℕ → Ω → ℝ}
    {Λ G : Measure ℝ} [IsProbabilityMeasure G] [SigmaFinite (Λ.restrict (Ioi 0))]
    (hA_meas : Measurable A) (hA_ord : IsOrderlyCountingMeasure A P)
    (hΛ_eq : intensityMeasure P A = Λ)
    (hV_meas : ∀ i, Measurable (V i)) (hAV : IndepFun A (fun ω i ↦ V i ω) P)
    (hV_law : ∀ i, HasLaw (V i) G P) :
    intensityMeasure P (markedCountingMeasure A V) = (Λ.restrict (Ioi 0)).prod G := by
  have hM_meas : Measurable (markedCountingMeasure A V) :=
    measurable_markedCountingMeasure hA_meas hV_meas
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [intensityMeasure_apply hM_meas (hs.prod ht)]
  have hinner (ω : Ω) :
      markedCountingMeasure A V ω (s ×ˢ t) =
        ∑' i : ℕ, if countingJumpTime (A ω) i ≠ ∞ then
          (s ×ˢ t).indicator (fun _ ↦ (1 : ℝ≥0∞)) ((countingJumpTime (A ω) i).toReal, V i ω)
        else 0 := by
    rw [markedCountingMeasure_def, Measure.sum_apply _ (hs.prod ht)]
    refine tsum_congr fun i ↦ ?_
    split_ifs <;> simp [Measure.dirac_apply' _ (hs.prod ht)]; rfl
  simp_rw [hinner]
  have hm_term (i : ℕ) : Measurable (fun ω ↦ if countingJumpTime (A ω) i ≠ ∞ then
      (s ×ˢ t).indicator (fun _ ↦ (1 : ℝ≥0∞)) ((countingJumpTime (A ω) i).toReal, V i ω)
      else 0) := by
    have hTi : Measurable fun ω ↦ countingJumpTime (A ω) i :=
      (measurable_countingJumpTime i).comp hA_meas
    have hind : Measurable fun ω ↦
        (s ×ˢ t).indicator (fun _ ↦ (1 : ℝ≥0∞)) ((countingJumpTime (A ω) i).toReal, V i ω) :=
      (measurable_const.indicator (hs.prod ht)).comp
        ((ENNReal.measurable_toReal.comp hTi).prodMk (hV_meas i))
    exact hind.ite ((measurableSet_eq_fun hTi measurable_const).compl) measurable_const
  rw [lintegral_tsum fun i ↦ (hm_term i).aemeasurable]
  have hterm (i : ℕ) :
      (∫⁻ ω, (if countingJumpTime (A ω) i ≠ ∞ then
          (s ×ˢ t).indicator (fun _ ↦ (1 : ℝ≥0∞)) ((countingJumpTime (A ω) i).toReal, V i ω)
        else 0) ∂P) =
      G t * ∫⁻ ω, (if countingJumpTime (A ω) i ≠ ∞ then
        s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (countingJumpTime (A ω) i).toReal else 0) ∂P := by
    let g_fn : ℝ≥0∞ × ℝ → ℝ≥0∞ := fun p ↦
      if p.1 ≠ ∞ then (s ×ˢ t).indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1.toReal, p.2) else 0
    have hg_meas : Measurable g_fn := by
      have hind : Measurable fun p : ℝ≥0∞ × ℝ ↦
          (s ×ˢ t).indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1.toReal, p.2) :=
        (measurable_const.indicator (hs.prod ht)).comp
          ((ENNReal.measurable_toReal.comp measurable_fst).prodMk measurable_snd)
      exact hind.ite ((measurableSet_eq_fun measurable_fst measurable_const).compl) measurable_const
    have hTi : Measurable fun ω ↦ countingJumpTime (A ω) i :=
      (measurable_countingJumpTime i).comp hA_meas
    have hindep : IndepFun (fun ω ↦ countingJumpTime (A ω) i) (V i) P :=
      hAV.comp (measurable_countingJumpTime i) (measurable_pi_apply i)
    have hmap : P.map (fun ω ↦ (countingJumpTime (A ω) i, V i ω)) =
        (P.map (fun ω ↦ countingJumpTime (A ω) i)).prod G := by
      rw [indepFun_iff_map_prod_eq_prod_map_map hTi.aemeasurable (hV_meas i).aemeasurable] at hindep
      rw [hindep, (hV_law i).map_eq]
    have hlin : (∫⁻ ω, g_fn (countingJumpTime (A ω) i, V i ω) ∂P) =
        ∫⁻ p, g_fn p ∂((P.map (fun ω ↦ countingJumpTime (A ω) i)).prod G) := by
      rw [← hmap, lintegral_map hg_meas (hTi.prodMk (hV_meas i))]
    have hinner_g (Tval : ℝ≥0∞) : (∫⁻ y, g_fn (Tval, y) ∂G) =
        G t * (if Tval ≠ ∞ then s.indicator (fun _ ↦ (1 : ℝ≥0∞)) Tval.toReal else 0) := by
      by_cases hT : Tval ≠ ∞
      · have hsplit (y : ℝ) : g_fn (Tval, y) =
            s.indicator (fun _ ↦ (1 : ℝ≥0∞)) Tval.toReal *
              t.indicator (fun _ ↦ (1 : ℝ≥0∞)) y := by
          dsimp only [g_fn]
          by_cases hx : Tval.toReal ∈ s <;> by_cases hy : y ∈ t <;> simp [hT, hx, hy]
        simp_rw [hsplit]
        rw [lintegral_const_mul _ (measurable_const.indicator ht),
          lintegral_indicator ht, setLIntegral_const, one_mul, mul_comm]
        split_ifs; rfl
      · push Not at hT
        simp [g_fn, hT]
    have hmeas_out : Measurable fun Tval : ℝ≥0∞ ↦
        if Tval ≠ ∞ then s.indicator (fun _ ↦ (1 : ℝ≥0∞)) Tval.toReal else 0 :=
      ((measurable_const.indicator hs).comp ENNReal.measurable_toReal).ite
        ((measurableSet_eq_fun measurable_id measurable_const).compl) measurable_const
    change (∫⁻ ω, g_fn (countingJumpTime (A ω) i, V i ω) ∂P) = _
    rw [hlin, lintegral_prod _ hg_meas.aemeasurable]
    simp_rw [hinner_g]
    rw [lintegral_const_mul _ hmeas_out, lintegral_map hmeas_out hTi]
  simp_rw [hterm, ENNReal.tsum_mul_left]
  have hm_sum (i : ℕ) : Measurable (fun ω ↦ if countingJumpTime (A ω) i ≠ ∞ then
      s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (countingJumpTime (A ω) i).toReal else 0) :=
    ((measurable_const.indicator hs).comp (ENNReal.measurable_toReal.comp
      ((measurable_countingJumpTime i).comp hA_meas))).ite
      ((measurableSet_eq_fun ((measurable_countingJumpTime i).comp hA_meas)
        measurable_const).compl) measurable_const
  rw [← lintegral_tsum fun i ↦ (hm_sum i).aemeasurable]
  have hae_A : (fun ω ↦ ∑' i : ℕ, if countingJumpTime (A ω) i ≠ ∞ then
      s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (countingJumpTime (A ω) i).toReal else 0) =ᵐ[P]
      fun ω ↦ (A ω).restrict (Ioi 0) s := by
    filter_upwards [hA_ord.ae_restrict_Ioi_eq_sum_dirac] with ω hω
    rw [hω, Measure.sum_apply _ hs]
    refine tsum_congr fun i ↦ ?_
    split_ifs <;> simp [Measure.dirac_apply' _ hs]; rfl
  have hint_eq : ∫⁻ ω, (∑' i : ℕ, if countingJumpTime (A ω) i ≠ ∞ then
        s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (countingJumpTime (A ω) i).toReal else 0) ∂P =
      ∫⁻ ω, (A ω).restrict (Ioi 0) s ∂P :=
    lintegral_congr_ae hae_A
  rw [hint_eq]
  have hcamp := campbell_lintegral (P := P) hA_meas
    (φ := (s ∩ Ioi 0).indicator (fun _ ↦ (1 : ℝ≥0∞)))
    (measurable_const.indicator (hs.inter measurableSet_Ioi))
  have hLHS (ω : Ω) : ∫⁻ x, (s ∩ Ioi 0).indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂(A ω) =
      (A ω).restrict (Ioi 0) s := by
    rw [lintegral_indicator (hs.inter measurableSet_Ioi), setLIntegral_const, one_mul,
      Measure.restrict_apply hs]
  have hcamp' : ∫⁻ ω, (A ω).restrict (Ioi 0) s ∂P =
      ∫⁻ x, (s ∩ Ioi 0).indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂(intensityMeasure P A) := by
    simpa only [hLHS] using hcamp
  rw [hcamp', hΛ_eq, lintegral_indicator (hs.inter measurableSet_Ioi), setLIntegral_const,
    one_mul, ← Measure.restrict_apply hs, mul_comm]

end MarkedCountingMeasure

end Papers.arxiv_2511_07650
