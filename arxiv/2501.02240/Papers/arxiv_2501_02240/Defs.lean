module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhe Xue, Weiran Sun, Zhennan Zhou, Min
   Tang, "Crossover from ballistic transport to normal diffusion: a kinetic view",
   arXiv:2501.02240 (v1), https://arxiv.org/abs/2501.02240. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Moments
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.OneDimensional

/-!
# Individual-Based, Kinetic PDE, and Nondimensionalized Model Definitions

Defines the microscopic two-state switching rates, generalized adaptation drift `driftFn`,
state-dependent tumbling rate `tumblingRate`, exponential-clock stopping time `stoppingTime`
together with its conditional survival and hazard-rate identities, the unit-sphere velocity
space `VelocitySpace` with normalized surface measure `velocityMeasure`, spherical moment and
antipodal symmetry identities, the dimensional-to-nondimensional kinetic PDE scaling reduction,
and the rescaled kinetic PDE solution predicate `KineticSolution`.

## Main declarations

- `Papers.«arxiv-2501.02240».twoStateRate1`, `Papers.«arxiv-2501.02240».twoStateRate2`,
  `Papers.«arxiv-2501.02240».twoStateNoiseStrength`: two-state CheY-P switching rates and
  dimensionless noise strength.
- `Papers.«arxiv-2501.02240».driftFn`, `Papers.«arxiv-2501.02240».tumblingRate`: piecewise
  constant adaptation drift $g(m) = \mathrm{sgn}_0(m)$ and tumbling rate $\Lambda(m)$.
- `Papers.«arxiv-2501.02240».stoppingTime`,
  `Papers.«arxiv-2501.02240».expMeasure_stoppingTime_gt`,
  `Papers.«arxiv-2501.02240».hazardRate_stoppingTime`: pathwise jump time with rate-1
  exponential clock, conditional survival probability, and conditional hazard rate.
- `Papers.«arxiv-2501.02240».VelocitySpace`, `Papers.«arxiv-2501.02240».velocityMeasure`,
  `Papers.«arxiv-2501.02240».integral_inner_velocityMeasure`,
  `Papers.«arxiv-2501.02240».integral_inner_sq_velocityMeasure`,
  `Papers.«arxiv-2501.02240».integral_neg_velocityMeasure`: unit sphere $\mathbb{V}$, surface
  measure, moments, and antipodal symmetry.
- `Papers.«arxiv-2501.02240».KineticSolution`,
  `Papers.«arxiv-2501.02240».kineticPdeResidual`: rescaled kinetic PDE solution predicate.
- `Papers.«arxiv-2501.02240».nondim_pde_scaling_eq`: chain-rule reduction of the dimensional
  kinetic PDE to the rescaled kinetic PDE under the paper's nondimensionalization.

## Source correspondence

In `main.tex`:
- `\eqref{TupaperLambda}`, `\S2.1.1`: `twoStateRate1`, `twoStateRate2`, `twoStateNoiseStrength`
- `\eqref{gm}`, `Ob I`: `driftFn`, `mul_driftFn_pos`
- `\eqref{Lambda}`, `\eqref{stoppingtime}`, `\S2.1.3`: `tumblingRate`, `stoppingTime`,
  `expMeasure_stoppingTime_gt`, `hazardRate_stoppingTime`
- `\eqref{IBMmodel}`--`\eqref{IBMmodel2}`, `\S2.2.2`: `VelocitySpace`, `velocityMeasure`,
  `empiricalMSD`, `characteristicScale`
- `\eqref{kineticeqn}`, `\eqref{eq:scaling}`, `\S3.2`, `\eqref{pdemodel}`: `KineticSolution`,
  `kineticPdeResidual`, `nondim_pde_scaling_eq`, `empiricalScalingRelations`
-/

@[expose] public section

namespace Papers.arxiv_2501_02240

open MeasureTheory Real Filter Topology
open scoped RealInnerProductSpace InnerProductSpace

noncomputable section

/-- Switching rate `\Lambda_1(Y) = t_0^{-1} \exp(\alpha_1 (Y - \bar{Y}) / \bar{Y})` from CCW to
CW rotation in the two-state model. -/
def twoStateRate1 (t₀ α₁ yBar Y : ℝ) : ℝ :=
  t₀⁻¹ * Real.exp (α₁ * ((Y - yBar) / yBar))

/-- Unfolding lemma for `twoStateRate1`. -/
lemma twoStateRate1_def (t₀ α₁ yBar Y : ℝ) :
    twoStateRate1 t₀ α₁ yBar Y = t₀⁻¹ * Real.exp (α₁ * ((Y - yBar) / yBar)) :=
  rfl

/-- Switching rate `\Lambda_2(Y) = t_1^{-1} \exp(\alpha_2 (Y - \bar{Y}) / \bar{Y})` from CW to
CCW rotation in the two-state model. -/
def twoStateRate2 (t₁ α₂ yBar Y : ℝ) : ℝ :=
  t₁⁻¹ * Real.exp (α₂ * ((Y - yBar) / yBar))

/-- Unfolding lemma for `twoStateRate2`. -/
lemma twoStateRate2_def (t₁ α₂ yBar Y : ℝ) :
    twoStateRate2 t₁ α₂ yBar Y = t₁⁻¹ * Real.exp (α₂ * ((Y - yBar) / yBar)) :=
  rfl

/-- Dimensionless noise strength `\Delta_n = \alpha_1 \sigma \sqrt{T_m / 2} / \bar{Y}`. -/
def twoStateNoiseStrength (α₁ σ Tₘ yBar : ℝ) : ℝ :=
  α₁ * (σ * Real.sqrt (Tₘ / 2) / yBar)

/-- Unfolding lemma for `twoStateNoiseStrength`. -/
lemma twoStateNoiseStrength_def (α₁ σ Tₘ yBar : ℝ) :
    twoStateNoiseStrength α₁ σ Tₘ yBar = α₁ * (σ * Real.sqrt (Tₘ / 2) / yBar) :=
  rfl

lemma twoStateRate1_pos {t₀ α₁ yBar Y : ℝ} (ht₀ : 0 < t₀) :
    0 < twoStateRate1 t₀ α₁ yBar Y := by
  rw [twoStateRate1_def]
  positivity

lemma twoStateRate2_pos {t₁ α₂ yBar Y : ℝ} (ht₁ : 0 < t₁) :
    0 < twoStateRate2 t₁ α₂ yBar Y := by
  rw [twoStateRate2_def]
  positivity

/-- Monotonicity of switching rates across the mean CheY-P level `\bar{Y}` when `\alpha_1 > 0`
and `\alpha_2 < 0`. -/
lemma twoStateRate_lt_gt_of_lt {t₀ t₁ α₁ α₂ yBar Y : ℝ} (ht₀ : 0 < t₀) (ht₁ : 0 < t₁)
    (hα₁ : 0 < α₁) (hα₂ : α₂ < 0) (hy : 0 < yBar) (hY : Y < yBar) :
    twoStateRate1 t₀ α₁ yBar Y < t₀⁻¹ ∧ t₁⁻¹ < twoStateRate2 t₁ α₂ yBar Y := by
  have hfrac : (Y - yBar) / yBar < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hY) hy
  refine ⟨?_, ?_⟩
  · rw [twoStateRate1_def]
    have hexp : Real.exp (α₁ * ((Y - yBar) / yBar)) < 1 :=
      Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hα₁ hfrac)
    simpa only [mul_one] using mul_lt_mul_of_pos_left hexp (inv_pos.mpr ht₀)
  · rw [twoStateRate2_def]
    have hexp : 1 < Real.exp (α₂ * ((Y - yBar) / yBar)) :=
      Real.one_lt_exp_iff.mpr (mul_pos_of_neg_of_neg hα₂ hfrac)
    simpa only [mul_one] using mul_lt_mul_of_pos_left hexp (inv_pos.mpr ht₁)

/-- Intracellular adaptation drift `g(m) = sgn_0(m)`, equal to `1` for `m ≥ 0` and `-1` for
`m < 0`. -/
def driftFn (m : ℝ) : ℝ :=
  if 0 ≤ m then 1 else -1

/-- Unfolding lemma for `driftFn`. -/
lemma driftFn_def (m : ℝ) : driftFn m = if 0 ≤ m then 1 else -1 :=
  rfl

@[simp, grind =]
lemma driftFn_of_nonneg {m : ℝ} (hm : 0 ≤ m) : driftFn m = 1 := by
  simp [driftFn_def, hm]

@[simp, grind =]
lemma driftFn_of_neg {m : ℝ} (hm : m < 0) : driftFn m = -1 := by
  simp [driftFn_def, not_le.mpr hm]

/-- Sign property `g(\Delta Y) \Delta Y > 0` for `\Delta Y \neq 0`. -/
lemma mul_driftFn_pos {m : ℝ} (hm : m ≠ 0) : 0 < driftFn m * m := by
  rcases lt_or_gt_of_ne hm with hlt | hgt
  · rw [driftFn_of_neg hlt]
    linarith
  · rw [driftFn_of_nonneg hgt.le]
    linarith

/-- State-dependent tumbling rate `\Lambda(m)`, equal to `1` for `m \ge 0` and `0` for
`m < 0`. -/
def tumblingRate (m : ℝ) : ℝ :=
  if 0 ≤ m then 1 else 0

/-- Unfolding lemma for `tumblingRate`. -/
lemma tumblingRate_def (m : ℝ) : tumblingRate m = if 0 ≤ m then 1 else 0 :=
  rfl

@[simp, grind =]
lemma tumblingRate_of_nonneg {m : ℝ} (hm : 0 ≤ m) : tumblingRate m = 1 := by
  simp [tumblingRate_def, hm]

@[simp, grind =]
lemma tumblingRate_of_neg {m : ℝ} (hm : m < 0) : tumblingRate m = 0 := by
  simp [tumblingRate_def, not_le.mpr hm]

lemma tumblingRate_nonneg (m : ℝ) : 0 ≤ tumblingRate m := by
  rw [tumblingRate_def]
  split_ifs <;> positivity

lemma tumblingRate_le_one (m : ℝ) : tumblingRate m ≤ 1 := by
  rw [tumblingRate_def]
  split_ifs <;> norm_num

lemma measurable_tumblingRate : Measurable tumblingRate := by
  have heq : tumblingRate = Set.indicator (Set.Ici (0 : ℝ)) (fun _ ↦ (1 : ℝ)) := by
    ext m
    by_cases hm : 0 ≤ m <;> simp [tumblingRate_def, hm]
  rw [heq]
  exact measurable_const.indicator measurableSet_Ici

/-- Cumulative hazard integral `\int_0^t \Lambda(m_s) \, ds` along an internal trajectory. -/
def cumHazard (m : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, tumblingRate (m s)

/-- Unfolding lemma for `cumHazard`. -/
lemma cumHazard_def (m : ℝ → ℝ) (t : ℝ) :
    cumHazard m t = ∫ s in (0 : ℝ)..t, tumblingRate (m s) :=
  rfl

lemma intervalIntegrable_tumblingRate {m : ℝ → ℝ} (hm : Measurable m) (a b : ℝ) :
    IntervalIntegrable (fun s ↦ tumblingRate (m s)) volume a b := by
  refine IntervalIntegrable.mono_fun (f := fun _ ↦ (1 : ℝ))
    (intervalIntegrable_const (μ := volume) (c := (1 : ℝ)) (a := a) (b := b)) ?_ ?_
  · exact (measurable_tumblingRate.comp hm).aestronglyMeasurable.mono_measure
      Measure.restrict_le_self
  · filter_upwards with s
    rw [Real.norm_eq_abs, abs_of_nonneg (tumblingRate_nonneg _), Real.norm_of_nonneg zero_le_one]
    exact tumblingRate_le_one _

lemma cumHazard_nonneg {m : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) : 0 ≤ cumHazard m t := by
  rw [cumHazard_def]
  exact intervalIntegral.integral_nonneg ht fun s _ ↦ tumblingRate_nonneg (m s)

lemma cumHazard_mono {m : ℝ → ℝ} (hm : Measurable m) {a b : ℝ} (hab : a ≤ b) :
    cumHazard m a ≤ cumHazard m b := by
  rw [cumHazard_def, cumHazard_def, ← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_tumblingRate hm 0 a) (intervalIntegrable_tumblingRate hm a b)]
  have hnonneg : 0 ≤ ∫ s in a..b, tumblingRate (m s) :=
    intervalIntegral.integral_nonneg hab fun s _ ↦ tumblingRate_nonneg (m s)
  linarith

lemma continuous_cumHazard {m : ℝ → ℝ} (hm : Measurable m) :
    Continuous (cumHazard m) :=
  intervalIntegral.continuous_primitive (fun a b ↦ intervalIntegrable_tumblingRate hm a b) 0

/-- Pathwise jumping stopping time `T = \inf \{ t \ge 0 : \int_0^t \Lambda(m_s) \, ds > \Gamma \}`
associated with an internal state trajectory `m` and rate-1 exponential clock `\Gamma`. -/
def stoppingTime (m : ℝ → ℝ) (gamma : ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ gamma < cumHazard m t}

/-- Unfolding lemma for `stoppingTime`. -/
lemma stoppingTime_def (m : ℝ → ℝ) (gamma : ℝ) :
    stoppingTime m gamma = sInf {t : ℝ | 0 ≤ t ∧ gamma < cumHazard m t} :=
  rfl

/-- Sufficient condition `\int_0^t \Lambda(m_s)\,ds < \gamma \implies t < T` whenever the
cumulative hazard diverges as `u \to +\infty` (guarding `sInf \emptyset = 0`). -/
lemma stoppingTime_gt_of_cumHazard_lt {m : ℝ → ℝ} (hm : Measurable m)
    (htop : Tendsto (cumHazard m) atTop atTop) {gamma t : ℝ} (hlt : cumHazard m t < gamma) :
    t < stoppingTime m gamma := by
  let S := {u : ℝ | 0 ≤ u ∧ gamma < cumHazard m u}
  have hS_ne : S.Nonempty := by
    obtain ⟨u, hu⟩ := (tendsto_atTop.mp htop (gamma + 1)).exists_forall_of_atTop
    have hu' : max u 0 ≥ u := le_max_left u 0
    exact ⟨max u 0, le_max_right u 0, lt_of_lt_of_le (by linarith) (hu (max u 0) hu')⟩
  have hopen : IsOpen {u : ℝ | cumHazard m u < gamma} :=
    isOpen_lt (continuous_cumHazard hm) continuous_const
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen t hlt
  have hle_all : ∀ u ∈ S, t + δ ≤ u := by
    intro u hu
    by_contra! hlt_u
    have hcum : cumHazard m u ≤ gamma := by
      rcases le_or_gt u t with hut | htu
      · exact (cumHazard_mono hm hut).trans hlt.le
      · have hmem : u ∈ Metric.ball t δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr htu)]
          linarith
        exact (hδ_sub hmem).le
    exact (not_lt.mpr hcum) hu.2
  have hle_inf : t + δ ≤ stoppingTime m gamma := le_csInf hS_ne hle_all
  linarith

/-- Necessary condition `t < T \implies \int_0^t \Lambda(m_s)\,ds \le \gamma` for `t \ge 0`. -/
lemma cumHazard_le_of_lt_stoppingTime {m : ℝ → ℝ} {gamma t : ℝ} (ht : 0 ≤ t)
    (hlt : t < stoppingTime m gamma) : cumHazard m t ≤ gamma := by
  let S := {u : ℝ | 0 ≤ u ∧ gamma < cumHazard m u}
  have hS_bdd : BddBelow S := ⟨0, fun _ hx ↦ hx.1⟩
  by_contra! hgt
  have hle : stoppingTime m gamma ≤ t := csInf_le hS_bdd ⟨ht, hgt⟩
  linarith

/-- Conditional survival probability `\mathbb{P}(T > t \mid \mathcal{F}_t) =
\exp(-\int_0^t \Lambda(m_s)\,ds)` with respect to the rate-1 exponential clock
`ProbabilityTheory.expMeasure 1`. -/
theorem expMeasure_stoppingTime_gt {m : ℝ → ℝ} (hm : Measurable m)
    (htop : Tendsto (cumHazard m) atTop atTop) {t : ℝ} (ht : 0 ≤ t) :
    ProbabilityTheory.expMeasure 1 {gamma : ℝ | t < stoppingTime m gamma} =
      ENNReal.ofReal (Real.exp (-cumHazard m t)) := by
  let a := cumHazard m t
  have ha : 0 ≤ a := cumHazard_nonneg ht
  have hsub₁ : Set.Ioi a ⊆ {gamma : ℝ | t < stoppingTime m gamma} :=
    fun _ hgamma ↦ stoppingTime_gt_of_cumHazard_lt hm htop hgamma
  have hsub₂ : {gamma : ℝ | t < stoppingTime m gamma} ⊆ Set.Ici a :=
    fun _ hlt ↦ cumHazard_le_of_lt_stoppingTime ht hlt
  have hIoi : ProbabilityTheory.expMeasure 1 (Set.Ioi a) = ENNReal.ofReal (Real.exp (-a)) := by
    rw [TauCeti.Probability.measure_Ioi_expMeasure one_pos a, ite_eq_left_iff.mpr fun h ↦
      (h ha).elim, one_mul]
  have hIci : ProbabilityTheory.expMeasure 1 (Set.Ici a) = ENNReal.ofReal (Real.exp (-a)) := by
    have hsplit : Set.Ici a = Set.Ioi a ∪ {a} := by ext x; simp [le_iff_lt_or_eq, eq_comm]
    have h_le : ProbabilityTheory.expMeasure 1 (Set.Ici a) ≤
        ProbabilityTheory.expMeasure 1 (Set.Ioi a) + ProbabilityTheory.expMeasure 1 {a} := by
      rw [hsplit]
      exact measure_union_le _ _
    have h_sing : ProbabilityTheory.expMeasure 1 {a} = 0 := measure_singleton a
    rw [h_sing, add_zero, hIoi] at h_le
    exact le_antisymm h_le (hIoi ▸ measure_mono Set.Ioi_subset_Ici_self)
  exact le_antisymm ((measure_mono hsub₂).trans hIci.le) (hIoi.ge.trans (measure_mono hsub₁))

/-- Conditional survival probability in `ℝ` (`measureReal`) equals
`\exp(-\int_0^t \Lambda(m_s)\,ds)`. -/
theorem expMeasure_real_stoppingTime_gt {m : ℝ → ℝ} (hm : Measurable m)
    (htop : Tendsto (cumHazard m) atTop atTop) {t : ℝ} (ht : 0 ≤ t) :
    (ProbabilityTheory.expMeasure 1).real {gamma : ℝ | t < stoppingTime m gamma} =
      Real.exp (-cumHazard m t) := by
  rw [measureReal_def, expMeasure_stoppingTime_gt hm htop ht,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- Conditional hazard rate identity `\frac{d}{dt} \mathbb{P}(T \le t \mid \mathcal{F}_t) /
\mathbb{P}(T > t \mid \mathcal{F}_t) = \Lambda(m_t)` at any time `t` where `s \mapsto \Lambda(m_s)`
is continuous. -/
theorem hazardRate_stoppingTime {m : ℝ → ℝ} (hm : Measurable m) {t : ℝ}
    (hcont : ContinuousAt (fun s ↦ tumblingRate (m s)) t) :
    HasDerivAt (fun u ↦ 1 - Real.exp (-cumHazard m u))
        (tumblingRate (m t) * Real.exp (-cumHazard m t)) t ∧
      deriv (fun u ↦ 1 - Real.exp (-cumHazard m u)) t / Real.exp (-cumHazard m t) =
        tumblingRate (m t) := by
  have hcum : HasDerivAt (cumHazard m) (tumblingRate (m t)) t := by
    refine intervalIntegral.integral_hasDerivAt_right
      (intervalIntegrable_tumblingRate hm 0 t) ?_ hcont
    exact (measurable_tumblingRate.comp hm).aestronglyMeasurable.stronglyMeasurableAtFilter
  have hexp : HasDerivAt (fun u ↦ Real.exp (-cumHazard m u))
      (Real.exp (-cumHazard m t) * (-tumblingRate (m t))) t :=
    (hcum.neg).exp
  have hcdf : HasDerivAt (fun u ↦ 1 - Real.exp (-cumHazard m u))
      (tumblingRate (m t) * Real.exp (-cumHazard m t)) t := by
    convert (hasDerivAt_const t (1 : ℝ)).sub hexp using 1
    ring
  refine ⟨hcdf, ?_⟩
  rw [hcdf.deriv, mul_div_cancel_right₀ _ (Real.exp_pos _).ne']

/-- Canonical velocity space `V = S^{d-1} \subset \mathbb{R}^d`, specializing to `{-1, 1}` when
`d = 1`. -/
abbrev VelocitySpace (d : ℕ) : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

/-- Normalized uniform surface measure `dv` on `VelocitySpace d`, specializing to
`(1/2)(\delta_{-1} + \delta_1)` for `d = 1`. -/
def velocityMeasure (d : ℕ) : Measure (VelocitySpace d) :=
  TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))

/-- Unfolding lemma for `velocityMeasure`. -/
lemma velocityMeasure_def (d : ℕ) :
    velocityMeasure d = TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) :=
  rfl

instance instIsProbabilityMeasure_velocityMeasure (d : ℕ) [NeZero d] :
    IsProbabilityMeasure (velocityMeasure d) := by
  rw [velocityMeasure_def]
  infer_instance

/-- First moment on `VelocitySpace d`: `\int_{\mathbb{V}} \langle \xi, v \rangle \, dv = 0`. -/
lemma integral_inner_velocityMeasure {d : ℕ} (xi : EuclideanSpace ℝ (Fin d)) :
    ∫ v : VelocitySpace d, ⟪xi, (v : EuclideanSpace ℝ (Fin d))⟫ ∂velocityMeasure d = 0 := by
  have hint : Integrable (fun v : VelocitySpace d ↦ (v : EuclideanSpace ℝ (Fin d)))
      (velocityMeasure d) := by
    rw [velocityMeasure_def]
    exact (TauCeti.Probability.memLp_coe_uniformSphereMeasure 1).integrable le_rfl
  have hlin : (∫ v : VelocitySpace d, ⟪xi, (v : EuclideanSpace ℝ (Fin d))⟫ ∂velocityMeasure d) =
      ⟪xi, ∫ v : VelocitySpace d, (v : EuclideanSpace ℝ (Fin d)) ∂velocityMeasure d⟫ := by
    simpa using (innerSL ℝ xi).integral_comp_comm hint
  rw [hlin, velocityMeasure_def, TauCeti.Probability.integral_coe_uniformSphereMeasure,
    inner_zero_right]

/-- Second moment on `VelocitySpace d`:
`\int_{\mathbb{V}} \langle \xi, v \rangle^2 \, dv = \|\xi\|^2 / d`. -/
lemma integral_inner_sq_velocityMeasure {d : ℕ}
    (xi : EuclideanSpace ℝ (Fin d)) :
    ∫ v : VelocitySpace d, ⟪xi, (v : EuclideanSpace ℝ (Fin d))⟫ ^ 2 ∂velocityMeasure d =
      ‖xi‖ ^ 2 / (d : ℝ) := by
  rw [velocityMeasure_def]
  simp_rw [sq]
  rw [TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure, real_inner_self_eq_norm_sq,
    finrank_euclideanSpace_fin]
  ring

/-- Antipodal invariance of `velocityMeasure d`: `\int_{\mathbb{V}} \Phi(-v) \, dv =
\int_{\mathbb{V}} \Phi(v) \, dv`. -/
lemma integral_neg_velocityMeasure {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Φ : VelocitySpace d → F) :
    ∫ v : VelocitySpace d, Φ (-v) ∂velocityMeasure d =
      ∫ v : VelocitySpace d, Φ v ∂velocityMeasure d := by
  let negIso : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearIsometryEquiv.neg ℝ
  have hsub_eq : (Subtype.map (fun x : EuclideanSpace ℝ (Fin d) ↦ -x)
      (fun x (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ↦ by simpa using hx)) =
      (fun v : VelocitySpace d ↦ -v) := rfl
  have hmap : (velocityMeasure d).map (fun v : VelocitySpace d ↦ -v) = velocityMeasure d := by
    rw [velocityMeasure_def, ← hsub_eq]
    simpa [negIso] using LinearIsometryEquiv.map_uniformSphereMeasure negIso
  let e : VelocitySpace d ≃ᵐ VelocitySpace d :=
    (Homeomorph.neg (VelocitySpace d)).toMeasurableEquiv
  have he_mp : MeasurePreserving e (velocityMeasure d) (velocityMeasure d) :=
    ⟨e.measurable, hmap⟩
  exact he_mp.integral_comp' Φ

/-- Empirical mean squared displacement `(1 / N) \sum_{n=1}^N \|x^n(t) - x^n(0)\|^2` for
`N > 0` sampled trajectories in `\mathbb{R}^d`. -/
def empiricalMSD {d : ℕ} (N : ℕ) (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  ((N : ℝ))⁻¹ * ∑ n : Fin N, ‖x n t - x n 0‖ ^ 2

/-- Characteristic spatial scale `L(T_i, T_e) = \sqrt{(1 / N) \sum_{n=1}^N \|x^n(T_e) -
x^n(T_i)\|^2}` used in the numerical scaling fit. -/
def characteristicScale {d : ℕ} (N : ℕ) (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (Tᵢ Tₑ : ℝ) : ℝ :=
  Real.sqrt (((N : ℝ))⁻¹ * ∑ n : Fin N, ‖x n Tₑ - x n Tᵢ‖ ^ 2)

/-- Numerical scaling relations `T_{t2}/T_{t1} = (L_2/L_1)^{1+\mu}`, `\epsilon_j =
(T_\Lambda / T_{tj})^{1/(1+\mu)}`, and `\gamma_j = \log_{\epsilon_j}(T_\Lambda / T_m)`
implying `T_\Lambda / T_m = \epsilon_j^{\gamma_j}` and `\epsilon_j = V_0 T_\Lambda / L_j`. -/
lemma empiricalScalingRelations {V₀ TΛ L₁ L₂ Tt₁ Tt₂ Tₘ mu : ℝ} (hV₀ : 0 < V₀) (hTΛ : 0 < TΛ)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hTt₁ : 0 < Tt₁) (hTt₂ : 0 < Tt₂) (hTₘ : 0 < Tₘ)
    (hmu : 0 < 1 + mu) (heps₁_def : V₀ * TΛ / L₁ = (TΛ / Tt₁) ^ (1 / (1 + mu)))
    (heps₂_def : V₀ * TΛ / L₂ = (TΛ / Tt₂) ^ (1 / (1 + mu))) (heps₁_lt : V₀ * TΛ / L₁ < 1) :
    let eps₁ := V₀ * TΛ / L₁
    let gamma₁ := Real.log (TΛ / Tₘ) / Real.log eps₁
    (Tt₂ / Tt₁ = (L₂ / L₁) ^ (1 + mu)) ∧ (eps₁ ^ gamma₁ = TΛ / Tₘ) := by
  intro eps₁ gamma₁
  let eps₂ := V₀ * TΛ / L₂
  have heps₁_pos : 0 < eps₁ := by positivity
  have hlog_eps₁ : Real.log eps₁ ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one heps₁_pos heps₁_lt.ne
  constructor
  · have h1 : eps₁ ^ (1 + mu) = TΛ / Tt₁ := by
      calc eps₁ ^ (1 + mu) = ((TΛ / Tt₁) ^ (1 / (1 + mu))) ^ (1 + mu) := by
            dsimp [eps₁]; rw [heps₁_def]
        _ = TΛ / Tt₁ := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hmu.ne', Real.rpow_one]
    have h2 : eps₂ ^ (1 + mu) = TΛ / Tt₂ := by
      calc eps₂ ^ (1 + mu) = ((TΛ / Tt₂) ^ (1 / (1 + mu))) ^ (1 + mu) := by
            dsimp [eps₂]; rw [heps₂_def]
        _ = TΛ / Tt₂ := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hmu.ne', Real.rpow_one]
    have hratio : L₂ / L₁ = eps₁ / eps₂ := by
      dsimp [eps₁, eps₂]
      field_simp [hV₀.ne', hTΛ.ne', hL₁.ne', hL₂.ne']
    rw [hratio, Real.div_rpow heps₁_pos.le (by positivity), h1, h2]
    field_simp [hTΛ.ne', hTt₁.ne', hTt₂.ne']
  · dsimp [gamma₁]
    rw [Real.rpow_def_of_pos heps₁_pos, mul_div_cancel₀ _ hlog_eps₁, Real.exp_log (by positivity)]

/-- Chain-rule reduction of the dimensional kinetic PDE `\eqref{kineticeqn}` on `m \ne 0` to
the nondimensionalized PDE `\eqref{pdemodel}` under `t = T_t \tilde{t}`, `x = L \tilde{x}`,
`\epsilon = V_0 T_\Lambda / L`, `T_\Lambda / T_t = \epsilon^{1+\mu}`,
`T_\Lambda / T_m = \epsilon^\gamma`, and `T_\Lambda \sigma^2 / 2 = 1`. -/
theorem nondim_pde_scaling_eq {d : ℕ} {Tₜ L V₀ TΛ Tₘ σ eps gamma mu : ℝ}
    (hTₜ : 0 < Tₜ) (hL : 0 < L) (hV₀ : 0 < V₀) (hTΛ : 0 < TΛ) (hTₘ : 0 < Tₘ)
    (heps : eps = V₀ * TΛ / L) (hmu_sc : TΛ / Tₜ = eps ^ (1 + mu))
    (hgam_sc : TΛ / Tₘ = eps ^ gamma) (hdiff_sc : TΛ * σ ^ 2 / 2 = 1)
    {f : ℝ → EuclideanSpace ℝ (Fin d) → VelocitySpace d → ℝ → ℝ}
    {tTilde : ℝ} {xTilde : EuclideanSpace ℝ (Fin d)} {vTilde : VelocitySpace d} {m : ℝ}
    (ht : DifferentiableAt ℝ (fun t' ↦ f t' (L • xTilde) vTilde m) (Tₜ * tTilde))
    (hx : DifferentiableAt ℝ (fun x' ↦ f (Tₜ * tTilde) x' vTilde m) (L • xTilde)) :
    let fNd : ℝ → EuclideanSpace ℝ (Fin d) → VelocitySpace d → ℝ → ℝ :=
      fun t' x' v' m' ↦ f (Tₜ * t') (L • x') v' m'
    TΛ * (deriv (fun t' ↦ f t' (L • xTilde) vTilde m) (Tₜ * tTilde) +
        (fderiv ℝ (fun x' ↦ f (Tₜ * tTilde) x' vTilde m) (L • xTilde))
          (V₀ • (vTilde : EuclideanSpace ℝ (Fin d))) -
        Tₘ⁻¹ * driftFn m * deriv (fun m' ↦ f (Tₜ * tTilde) (L • xTilde) vTilde m') m -
        (σ ^ 2 / 2) *
          deriv (fun m' ↦ deriv (fun m'' ↦ f (Tₜ * tTilde) (L • xTilde) vTilde m'') m') m +
        TΛ⁻¹ * tumblingRate m * f (Tₜ * tTilde) (L • xTilde) vTilde m) =
      eps ^ (1 + mu) * deriv (fun t' ↦ fNd t' xTilde vTilde m) tTilde +
        eps * (fderiv ℝ (fun x' ↦ fNd tTilde x' vTilde m) xTilde)
          (vTilde : EuclideanSpace ℝ (Fin d)) -
        eps ^ gamma * driftFn m * deriv (fun m' ↦ fNd tTilde xTilde vTilde m') m -
        deriv (fun m' ↦ deriv (fun m'' ↦ fNd tTilde xTilde vTilde m'') m') m +
        tumblingRate m * fNd tTilde xTilde vTilde m := by
  intro fNd
  have hdt :
      deriv (fun t' ↦ fNd t' xTilde vTilde m) tTilde =
        Tₜ * deriv (fun t' ↦ f t' (L • xTilde) vTilde m) (Tₜ * tTilde) := by
    have hcomp : HasDerivAt (fun t' ↦ f (Tₜ * t') (L • xTilde) vTilde m)
        (deriv (fun t' ↦ f t' (L • xTilde) vTilde m) (Tₜ * tTilde) * Tₜ) tTilde := by
      refine HasDerivAt.comp tTilde ht.hasDerivAt ?_
      simpa using (hasDerivAt_id tTilde).const_mul Tₜ
    rw [show (fun t' ↦ fNd t' xTilde vTilde m) = fun t' ↦ f (Tₜ * t') (L • xTilde) vTilde m from
      rfl]
    rw [hcomp.deriv, mul_comm]
  have hdx :
      (fderiv ℝ (fun x' ↦ fNd tTilde x' vTilde m) xTilde) (vTilde : EuclideanSpace ℝ (Fin d)) =
        L * (fderiv ℝ (fun x' ↦ f (Tₜ * tTilde) x' vTilde m) (L • xTilde))
          (vTilde : EuclideanSpace ℝ (Fin d)) := by
    let smulL : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      L • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
    have hcomp : HasFDerivAt (fun x' ↦ f (Tₜ * tTilde) (L • x') vTilde m)
        ((fderiv ℝ (fun x' ↦ f (Tₜ * tTilde) x' vTilde m) (L • xTilde)).comp smulL) xTilde :=
      hx.hasFDerivAt.comp xTilde smulL.hasFDerivAt
    rw [show (fun x' ↦ fNd tTilde x' vTilde m) =
        fun x' ↦ f (Tₜ * tTilde) (L • x') vTilde m from rfl]
    rw [hcomp.fderiv]
    simp [smulL, smul_eq_mul]
  have hfv :
      (fderiv ℝ (fun x' ↦ f (Tₜ * tTilde) x' vTilde m) (L • xTilde))
          (V₀ • (vTilde : EuclideanSpace ℝ (Fin d))) =
        V₀ * (fderiv ℝ (fun x' ↦ f (Tₜ * tTilde) x' vTilde m) (L • xTilde))
          (vTilde : EuclideanSpace ℝ (Fin d)) := by
    simp [map_smul, smul_eq_mul]
  rw [hdt, hdx, hfv]
  have heps_t : TΛ / Tₜ = eps ^ (1 + mu) := hmu_sc
  have heps_x : TΛ * V₀ = eps * L := by rw [heps]; field_simp [hL.ne']
  have heps_g : TΛ * Tₘ⁻¹ = eps ^ gamma := by rw [← div_eq_mul_inv, hgam_sc]
  have heps_d : TΛ * (σ ^ 2 / 2) = 1 := by linarith
  have heps_l : TΛ * TΛ⁻¹ = 1 := mul_inv_cancel₀ hTΛ.ne'
  calc
    TΛ * (deriv (fun t' ↦ f t' (L • xTilde) vTilde m) (Tₜ * tTilde) +
        V₀ * (fderiv ℝ (fun x' ↦ f (Tₜ * tTilde) x' vTilde m) (L • xTilde))
          (vTilde : EuclideanSpace ℝ (Fin d)) -
        Tₘ⁻¹ * driftFn m * deriv (fun m' ↦ f (Tₜ * tTilde) (L • xTilde) vTilde m') m -
        (σ ^ 2 / 2) *
          deriv (fun m' ↦ deriv (fun m'' ↦ f (Tₜ * tTilde) (L • xTilde) vTilde m'') m') m +
        TΛ⁻¹ * tumblingRate m * f (Tₜ * tTilde) (L • xTilde) vTilde m)
      = (TΛ / Tₜ) * (Tₜ * deriv (fun t' ↦ f t' (L • xTilde) vTilde m) (Tₜ * tTilde)) +
          (TΛ * V₀) * (fderiv ℝ (fun x' ↦ f (Tₜ * tTilde) x' vTilde m) (L • xTilde))
            (vTilde : EuclideanSpace ℝ (Fin d)) -
          (TΛ * Tₘ⁻¹) * driftFn m *
            deriv (fun m' ↦ f (Tₜ * tTilde) (L • xTilde) vTilde m') m -
          (TΛ * (σ ^ 2 / 2)) *
            deriv (fun m' ↦ deriv (fun m'' ↦ f (Tₜ * tTilde) (L • xTilde) vTilde m'') m') m +
          (TΛ * TΛ⁻¹) * tumblingRate m * f (Tₜ * tTilde) (L • xTilde) vTilde m := by
          field_simp [hTₜ.ne']
    _ = eps ^ (1 + mu) * (Tₜ * deriv (fun t' ↦ f t' (L • xTilde) vTilde m) (Tₜ * tTilde)) +
          eps * (L * (fderiv ℝ (fun x' ↦ f (Tₜ * tTilde) x' vTilde m) (L • xTilde))
            (vTilde : EuclideanSpace ℝ (Fin d))) -
          eps ^ gamma * driftFn m * deriv (fun m' ↦ fNd tTilde xTilde vTilde m') m -
          deriv (fun m' ↦ deriv (fun m'' ↦ fNd tTilde xTilde vTilde m'') m') m +
          tumblingRate m * fNd tTilde xTilde vTilde m := by
          rw [heps_t, heps_x, heps_g, heps_d, heps_l]
          dsimp [fNd]
          ring

/-- Explicit kinetic PDE solution predicate for `f : ℝ → EuclideanSpace ℝ (Fin d) →`
`VelocitySpace d → ℝ → ℝ` solving the nondimensionalized kinetic equation `\eqref{pdemodel}`
away from the `m = 0` reset interface together with the flux jump, continuity across `m = 0`,
decay as `|m| → ∞`, and initial datum `f(0, x, v, m) = \delta(m) \rho_{in}(x)` as `t → 0^+`. -/
structure KineticSolution {d : ℕ} (eps gamma mu : ℝ)
    (rhoIn : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → VelocitySpace d → ℝ → ℝ) : Prop where
  /-- Integrability of the tumbling source term for `t > 0`, `x ∈ \mathbb{R}^d`. -/
  integrable_tumbling : ∀ t > 0, ∀ x,
    Integrable (fun z : VelocitySpace d × ℝ ↦
      tumblingRate z.2 * f t x z.1 z.2) ((velocityMeasure d).prod volume)
  /-- Spatial differentiability for `t > 0`, `m \ne 0`. -/
  hasGrad_x : ∀ t > 0, ∀ x v m, m ≠ 0 →
    DifferentiableAt ℝ (fun x' ↦ f t x' v m) x
  /-- Time differentiability for `t > 0`, `m \ne 0`. -/
  hasDeriv_t : ∀ t > 0, ∀ x v m, m ≠ 0 →
    DifferentiableAt ℝ (fun t' ↦ f t' x v m) t
  /-- Second-order `m`-differentiability for `m \ne 0`. -/
  hasDeriv2_m : ∀ t > 0, ∀ x v m, m ≠ 0 →
    DifferentiableAt ℝ (fun m' ↦ f t x v m') m ∧
      DifferentiableAt ℝ (fun m' ↦ deriv (fun m'' ↦ f t x v m'') m') m
  /-- Kinetic PDE on `(0, \infty) \times \mathbb{R}^d \times \mathbb{V} \times`
  `(\mathbb{R} \setminus \{0\})`. -/
  pde : ∀ t > 0, ∀ x v m, m ≠ 0 →
    eps ^ (1 + mu) * deriv (fun t' ↦ f t' x v m) t +
      eps * (fderiv ℝ (fun x' ↦ f t x' v m) x) (v : EuclideanSpace ℝ (Fin d)) -
      eps ^ gamma * driftFn m * deriv (fun m' ↦ f t x v m') m -
      deriv (fun m' ↦ deriv (fun m'' ↦ f t x v m'') m') m =
    -tumblingRate m * f t x v m
  /-- Continuity across `m = 0`. -/
  continuous_m_zero : ∀ t > 0, ∀ x v,
    Tendsto (fun m ↦ f t x v m) (𝓝[>] 0) (𝓝 (f t x v 0)) ∧
      Tendsto (fun m ↦ f t x v m) (𝓝[<] 0) (𝓝 (f t x v 0))
  /-- Flux jump across `m = 0` matching total tumbling rate. -/
  flux_jump : ∀ t > 0, ∀ x v,
    Tendsto (fun δ ↦
        (deriv (fun m' ↦ f t x v m') δ - deriv (fun m' ↦ f t x v m') (-δ)) +
          2 * eps ^ gamma * f t x v 0)
      (𝓝[>] 0) (𝓝 (-(∫ z : VelocitySpace d × ℝ,
        tumblingRate z.2 * f t x z.1 z.2 ∂((velocityMeasure d).prod volume))))
  /-- Decay as `|m| \to \infty`. -/
  decay_m : ∀ t > 0, ∀ x v,
    Tendsto (fun m ↦ f t x v m) atTop (𝓝 0) ∧
      Tendsto (fun m ↦ f t x v m) atBot (𝓝 0)
  /-- Weak initial condition `f(0, x, v, m) = \delta(m) \rho_{in}(x)` against bounded
  continuous `\phi`. -/
  initial_data : ∀ x v (phi : ℝ → ℝ), Continuous phi → (∃ C, ∀ m, |phi m| ≤ C) →
    Tendsto (fun t ↦ ∫ m, phi m * f t x v m) (𝓝[>] 0) (𝓝 (phi 0 * rhoIn x))

/-- Kinetic PDE residual on `m \ne 0` using the directional derivative `fderiv` in `x`. -/
def kineticPdeResidual {d : ℕ} (eps gamma mu : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → VelocitySpace d → ℝ → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (v : VelocitySpace d) (m : ℝ) : ℝ :=
  eps ^ (1 + mu) * deriv (fun t' ↦ f t' x v m) t +
    eps * (fderiv ℝ (fun x' ↦ f t x' v m) x) (v : EuclideanSpace ℝ (Fin d)) -
    eps ^ gamma * driftFn m * deriv (fun m' ↦ f t x v m') m -
    deriv (fun m' ↦ deriv (fun m'' ↦ f t x v m'') m') m +
    tumblingRate m * f t x v m

lemma KineticSolution.kineticPdeResidual_eq_zero {d : ℕ} {eps gamma mu : ℝ}
    {rhoIn : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → VelocitySpace d → ℝ → ℝ}
    (hf : KineticSolution eps gamma mu rhoIn f) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) (v : VelocitySpace d) {m : ℝ} (hm : m ≠ 0) :
    kineticPdeResidual eps gamma mu f t x v m = 0 := by
  rw [kineticPdeResidual, hf.pde t ht x v m hm]
  ring

end

end Papers.arxiv_2501_02240
