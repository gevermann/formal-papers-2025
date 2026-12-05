module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lane P. Hughston, Levent A. Mengütürk,
   "Martingale Projections and Quantum Decoherence", arXiv:2509.19491 (v1),
   https://arxiv.org/abs/2509.19491. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_19491.PathSpace
public import Papers.arxiv_2509_19491.MartingaleProjection
public import Papers.arxiv_2509_19491.ConditionalInequalities
public import Papers.arxiv_2509_19491.QuantumStates
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Exponential Martingale Projections and Continuous-Time Stochastic Schrödinger Evolutions

This module formalizes Remark 4.7 (`\label{finalremarkconnection}`, Equations (84)–(87)) of
Hughston and Mengütürk (`arXiv:2509.19491v1`): the exponential martingale projection
$\boldsymbol{\Gamma}^{(0,u)\mapsto(t)}$ associated with the Doléans–Dade exponential factor
$Z_{u,t} = \exp(-\frac{1}{2} V_{u,t} + I_{u,t})$, boundedness preservation and the martingale
projection property in both general and Gaussian increment settings, the continuous-time
stochastic Schrödinger process $\{\bar{\pi}^{(q)}_t\}_{t \in [0,T]}$ on $\bar{\mathbb{T}} = [0,T]$
with its cocycle property, and conditional and expected monotonicity (plus strictness under
non-measurability) of the continuous-time Shannon–Wiener information process
$\bar{S}_t = \sum_{q \in \mathcal{Q}} \bar{\pi}^{(q)}_t \log \bar{\pi}^{(q)}_t$.

## Main declarations

- `exponentialMartingaleProjection`, `exponentialMartingaleProjection_isProjection`,
  `evalProjection_exponentialMartingaleProjection`,
  `exponentialMartingaleProjection_isBoundednessPreserving`,
  `exponentialMartingaleProjection_isMartingaleProjection`,
  `exponentialMartingaleProjection_isMartingaleProjection_of_gaussian`: exponential martingale
  projection (Equations (85)–(86)), boundedness preservation, and Gaussian specialization.
- `continuousHorizon`, `continuousHorizon_isCompact`, `continuousHorizon_nonempty`,
  `exponentialMartingaleProcess`, `exponentialMartingaleProcess_cocycle`: continuous time horizon
  $\bar{\mathbb{T}} = [0, T]$, closed-form stochastic Schrödinger solution (Equation (84)), and
  cocycle property (Equation (85)).
- `continuousShannonInfo`, `continuousShannonInfo_apply`, `integrable_continuousShannonInfo`,
  `continuousShannonInfo_condExp_ge`, `continuousShannonInfo_integral_le`,
  `continuousShannonInfo_condExp_gt_of_not_measurable`,
  `continuousShannonInfo_integral_lt_of_not_measurable`: continuous-time Shannon–Wiener
  information $\bar{S}_t$ (Equation (87)) and its conditional and expected monotonicity and
  strictness properties.
- `exponentialMartingaleProjection_gaussian_witness`: non-vacuity witness on $\Omega = \mathbb{R}$
  with standard Gaussian measure `gaussianReal 0 1`.

## Source correspondence

- `Martingale_Projections_arxiv_revised_3_Feb_2026.tex`, Remark 4.7:
  - Eq. (84): `continuousHorizon`, `exponentialMartingaleProcess`.
  - Eq. (85): `exponentialMartingaleProjection`, `exponentialMartingaleProcess_cocycle`.
  - Eq. (86): `exponentialMartingaleProjection_isBoundednessPreserving`,
    `exponentialMartingaleProjection_isMartingaleProjection`,
    `exponentialMartingaleProjection_isMartingaleProjection_of_gaussian`.
  - Eq. (87): `continuousShannonInfo`, `continuousShannonInfo_condExp_ge`,
    `continuousShannonInfo_integral_le`, `continuousShannonInfo_condExp_gt_of_not_measurable`.

## Formalization Notes

None.
-/

@[expose] public section

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2509_19491

/-! ### Exponential Martingale Projections -/

section ExponentialMartingaleProjection

private lemma dite_singletonPath_apply {M : Type*} {T : Set ℝ} [Zero M]
    {t : T} (m : M) (v : TimeWindow T t t) :
    (by
      classical
      exact if h : (singletonPath t m).window = ⟨t, t, le_rfl⟩
        then (h ▸ (singletonPath t m).path) v
        else 0) = m := by
  dsimp only
  split_ifs with h
  · rfl
  · exact absurd rfl h

/-- Exponential martingale projection (Remark 4.7, Equation (85)):
$$\boldsymbol{\Gamma}^{(0,u)\mapsto(t)}(\bar{\boldsymbol{\pi}}^{(q)}_{\bar{\mathbb{T}}_{[0,u]}})
= \bar{\pi}^{(q)}_u \exp\!\left(-\frac{1}{2} V_{u,t} + I_{u,t}\right),$$
where $V_{u,t} = \int_u^t (\sigma^{(q)}_s)^2\,\mathrm{d}s$ and
$I_{u,t} = \int_u^t \sigma^{(q)}_s\,\mathrm{d}W^{(q)}_s$. -/
noncomputable def exponentialMartingaleProjection {Ω : Type*} {T : Set ℝ}
    (V : ℝ) (I : Ω → ℝ) (t : T) : RandomPathTransformation Ω ℝ T :=
  fun ω lam ↦ singletonPath t (evalAtEnd lam * Real.exp (-(1 / 2 : ℝ) * V + I ω))

/-- `exponentialMartingaleProjection V I t` is a projection path transformation from
$\mathbb{T}_{[t_0, u]}$ to $\{t\}$. -/
theorem exponentialMartingaleProjection_isProjection {Ω : Type*} {T : Set ℝ}
    (V : ℝ) (I : Ω → ℝ) {t₀ u : T} (h₀u : t₀ ≤ u) (t : T) :
    IsProjectionTransformation (exponentialMartingaleProjection V I t) t₀ u t :=
  ⟨h₀u, le_rfl, fun _ ↦ ⟨h₀u, le_rfl, fun _ _ _ _ ↦ rfl⟩⟩

@[simp]
theorem evalProjection_exponentialMartingaleProjection {Ω : Type*} {T : Set ℝ}
    (V : ℝ) (I : Ω → ℝ) (X : T → Ω → ℝ) {t₀ u : T} (h₀u : t₀ ≤ u) (t : T) (ω : Ω) :
    evalProjection (exponentialMartingaleProjection V I t) X h₀u ω =
      X u ω * Real.exp (-(1 / 2 : ℝ) * V + I ω) :=
  rfl

/-- `exponentialMartingaleProjection V I t` is boundedness preserving whenever the Doléans–Dade
exponential factor $Z = \exp(-\frac{1}{2} V + I)$ is integrable with $\mathbb{E}^\nu[Z] = 1$
and $I$ is independent of $\mathcal{G}_{\mathbb{T}_{[t_0, u]}}$. -/
theorem exponentialMartingaleProjection_isBoundednessPreserving {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {ν : Measure[m₀] Ω} [IsProbabilityMeasure ν]
    {T : Set ℝ} (G : WindowFiltration Ω T)
    {t₀ u : T} (h₀u : t₀ ≤ u) (t : T)
    (V : ℝ) (I : Ω → ℝ) (hI_meas : Measurable[m₀] I)
    (hZ_int : Integrable (fun ω ↦ Real.exp (-(1 / 2 : ℝ) * V + I ω)) ν)
    (hI_indep : Indep (MeasurableSpace.comap I inferInstance) (G.sigma t₀ u h₀u) ν)
    (hZ_mean : ν[fun ω ↦ Real.exp (-(1 / 2 : ℝ) * V + I ω)] = 1) :
    IsBoundednessPreserving ν G (exponentialMartingaleProjection V I t) (s := t) (t := t)
      h₀u le_rfl := by
  refine ⟨exponentialMartingaleProjection_isProjection V I h₀u t,
    fun X C hX_meas hX_bdd ↦ ?_⟩
  refine ⟨max C 0, fun v ↦ ?_⟩
  let Z : Ω → ℝ := fun ω ↦ Real.exp (-(1 / 2 : ℝ) * V + I ω)
  have hY_eq : (fun ω ↦ by
      classical
      exact if h : (exponentialMartingaleProjection V I t ω
          (restrictPath (fun a ↦ X a ω) h₀u)).window = ⟨t, t, le_rfl⟩
        then (h ▸ (exponentialMartingaleProjection V I t ω
          (restrictPath (fun a ↦ X a ω) h₀u)).path) v
        else 0) = fun ω ↦ X u ω * Z ω := by
    funext ω
    exact dite_singletonPath_apply (X u ω * Z ω) v
  rw [hY_eq]
  have hZ_comap : Measurable[MeasurableSpace.comap I inferInstance] Z :=
    ((measurable_const.add measurable_id).exp).comp (measurable_iff_comap_le.mpr le_rfl)
  have hZ_m₀ : Measurable[m₀] Z := hZ_comap.mono hI_meas.comap_le le_rfl
  have hXu_meas : Measurable[m₀] (X u) := hX_meas (TimeWindow.rightEndpoint h₀u)
  have hYZ_aesm : AEStronglyMeasurable (fun ω ↦ X u ω * Z ω) ν :=
    (hXu_meas.mul hZ_m₀).stronglyMeasurable.aestronglyMeasurable
  have hYZ_bound : ∀ ω : Ω, ‖X u ω * Z ω‖ ≤ max C 0 * Z ω := by
    intro ω
    have hZ_nonneg : 0 ≤ Z ω := (Real.exp_pos _).le
    have hXu_bdd : ‖X u ω‖ ≤ max C 0 :=
      le_trans (hX_bdd (TimeWindow.rightEndpoint h₀u) ω) (le_max_left C 0)
    rw [norm_mul, Real.norm_of_nonneg hZ_nonneg]
    exact mul_le_mul_of_nonneg_right hXu_bdd hZ_nonneg
  have hYZ_norm_bound : ∀ ω : Ω, ‖X u ω * Z ω‖ ≤ ‖max C 0 * Z ω‖ := fun ω ↦
    (hYZ_bound ω).trans (le_abs_self _)
  have hYZ_int : Integrable (fun ω ↦ X u ω * Z ω) ν :=
    (hZ_int.const_mul (max C 0)).mono hYZ_aesm (Eventually.of_forall hYZ_norm_bound)
  refine ⟨hYZ_int, ?_⟩
  have hpos_mono : ν[fun ω ↦ X u ω * Z ω | G.sigma t₀ u h₀u] ≤ᵐ[ν]
      ν[fun ω ↦ max C 0 * Z ω | G.sigma t₀ u h₀u] :=
    condExp_mono hYZ_int (hZ_int.const_mul (max C 0))
      (Eventually.of_forall fun ω ↦ (le_abs_self _).trans
        (by simpa [Real.norm_eq_abs] using hYZ_bound ω))
  have hneg_mono : ν[fun ω ↦ -(X u ω * Z ω) | G.sigma t₀ u h₀u] ≤ᵐ[ν]
      ν[fun ω ↦ max C 0 * Z ω | G.sigma t₀ u h₀u] :=
    condExp_mono hYZ_int.neg (hZ_int.const_mul (max C 0))
      (Eventually.of_forall fun ω ↦
        (neg_le_abs _).trans (by simpa [Real.norm_eq_abs] using hYZ_bound ω))
  have hneg_ce : ν[fun ω ↦ -(X u ω * Z ω) | G.sigma t₀ u h₀u] =ᵐ[ν]
      -ν[fun ω ↦ X u ω * Z ω | G.sigma t₀ u h₀u] :=
    condExp_neg (fun ω ↦ X u ω * Z ω) (G.sigma t₀ u h₀u)
  have hsmul : ν[fun ω ↦ max C 0 * Z ω | G.sigma t₀ u h₀u] =ᵐ[ν]
      fun ω ↦ max C 0 * ν[Z | G.sigma t₀ u h₀u] ω :=
    condExp_smul (μ := ν) (max C 0) Z (G.sigma t₀ u h₀u)
  have hZ_indep_G : Indep (MeasurableSpace.comap Z inferInstance) (G.sigma t₀ u h₀u) ν :=
    ProbabilityTheory.indep_of_indep_of_le_left hI_indep (measurable_iff_comap_le.mp hZ_comap)
  have hce_Z : ν[Z | G.sigma t₀ u h₀u] =ᵐ[ν] fun _ ↦ ν[Z] :=
    condExp_indep_eq hZ_m₀.comap_le (G.le_ambient h₀u)
      (measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable hZ_indep_G
  filter_upwards [hpos_mono, hneg_mono, hneg_ce, hsmul, hce_Z] with ω hpos hneg hnc hs hz
  have hle : |ν[fun ω ↦ X u ω * Z ω | G.sigma t₀ u h₀u] ω| ≤
      ν[fun ω ↦ max C 0 * Z ω | G.sigma t₀ u h₀u] ω := by
    rw [abs_le]
    refine ⟨?_, hpos⟩
    have h1 : -ν[fun ω ↦ X u ω * Z ω | G.sigma t₀ u h₀u] ω ≤
        ν[fun ω ↦ max C 0 * Z ω | G.sigma t₀ u h₀u] ω := by
      simpa only [← Pi.neg_apply, ← hnc] using hneg
    linarith
  rw [Real.norm_eq_abs]
  calc
    |ν[fun ω ↦ X u ω * Z ω | G.sigma t₀ u h₀u] ω|
      ≤ ν[fun ω ↦ max C 0 * Z ω | G.sigma t₀ u h₀u] ω := hle
    _ = max C 0 * ν[Z | G.sigma t₀ u h₀u] ω := hs
    _ = max C 0 := by rw [hz, hZ_mean, mul_one]

/-- Remark 4.7 (Equation (86)): whenever $I_{u,t}$ is independent of
$\mathcal{G}_{\mathbb{T}_{[t_0, u]}}$ and the Doléans–Dade exponential factor
$Z_{u,t} = \exp(-\frac{1}{2} V_{u,t} + I_{u,t})$ is integrable with unit expectation
$\mathbb{E}^\nu[Z_{u,t}] = 1$, `exponentialMartingaleProjection V I t` is a martingale
projection of $X$. -/
theorem exponentialMartingaleProjection_isMartingaleProjection {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {ν : Measure[m₀] Ω} [IsProbabilityMeasure ν]
    {T : Set ℝ} (G : WindowFiltration Ω T)
    (X : T → Ω → ℝ) {t₀ u : T} (h₀u : t₀ ≤ u) {t : T} (hut : u ≤ t)
    (hXu_meas : StronglyMeasurable[G.sigma t₀ u h₀u] (X u))
    (hXu_int : Integrable (X u) ν)
    (V : ℝ) (I : Ω → ℝ) (hI_meas : Measurable[m₀] I)
    (hZ_int : Integrable (fun ω ↦ Real.exp (-(1 / 2 : ℝ) * V + I ω)) ν)
    (hI_indep : Indep (MeasurableSpace.comap I inferInstance) (G.sigma t₀ u h₀u) ν)
    (hZ_mean : ν[fun ω ↦ Real.exp (-(1 / 2 : ℝ) * V + I ω)] = 1) :
    IsMartingaleProjection ν G (exponentialMartingaleProjection V I t) X h₀u t := by
  let Z : Ω → ℝ := fun ω ↦ Real.exp (-(1 / 2 : ℝ) * V + I ω)
  have hZ_comap : Measurable[MeasurableSpace.comap I inferInstance] Z :=
    ((measurable_const.add measurable_id).exp).comp (measurable_iff_comap_le.mpr le_rfl)
  have hZ_m₀ : Measurable[m₀] Z := hZ_comap.mono hI_meas.comap_le le_rfl
  have hZ_indep_G : Indep (MeasurableSpace.comap Z inferInstance) (G.sigma t₀ u h₀u) ν :=
    ProbabilityTheory.indep_of_indep_of_le_left hI_indep (measurable_iff_comap_le.mp hZ_comap)
  have hindep_fun : IndepFun Z (X u) ν :=
    (ProbabilityTheory.IndepFun_iff_Indep Z (X u) ν).mpr
      (ProbabilityTheory.indep_of_indep_of_le_right hZ_indep_G
        (measurable_iff_comap_le.mp hXu_meas.measurable))
  have hprod_int : Integrable (X u * Z) ν := by
    simpa only [mul_comm] using ProbabilityTheory.IndepFun.integrable_mul hindep_fun hZ_int hXu_int
  have heval : evalProjection (exponentialMartingaleProjection V I t) X h₀u = X u * Z :=
    funext fun _ ↦ rfl
  refine ⟨hut,
    exponentialMartingaleProjection_isBoundednessPreserving G h₀u t V I hI_meas hZ_int
      hI_indep hZ_mean,
    ?_, ?_⟩
  · rw [heval]; exact hprod_int
  · rw [heval]
    have hpull := condExp_mul_of_stronglyMeasurable_left hXu_meas hprod_int hZ_int
    have hce_Z : ν[Z | G.sigma t₀ u h₀u] =ᵐ[ν] fun _ ↦ ν[Z] :=
      condExp_indep_eq hZ_m₀.comap_le (G.le_ambient h₀u)
        (measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable hZ_indep_G
    filter_upwards [hpull, hce_Z] with ω hp hz
    rw [hp, Pi.mul_apply, hz, hZ_mean, mul_one]

/-- Remark 4.7 (Equation (86), Gaussian increment specialization): when the stochastic integral
increment $I_{u,t}$ has centered Gaussian law $\mathcal{N}(0, V)$ independent of
$\mathcal{G}_{\mathbb{T}_{[t_0, u]}}$, `exponentialMartingaleProjection V I t` is a martingale
projection of $X$. -/
theorem exponentialMartingaleProjection_isMartingaleProjection_of_gaussian {Ω : Type*}
    [m₀ : MeasurableSpace Ω] {ν : Measure[m₀] Ω} [IsProbabilityMeasure ν]
    {T : Set ℝ} (G : WindowFiltration Ω T)
    (X : T → Ω → ℝ) {t₀ u : T} (h₀u : t₀ ≤ u) {t : T} (hut : u ≤ t)
    (hXu_meas : StronglyMeasurable[G.sigma t₀ u h₀u] (X u))
    (hXu_int : Integrable (X u) ν)
    {V : ℝ} (hV : 0 ≤ V) (I : Ω → ℝ) (hI_meas : Measurable[m₀] I)
    (hI_gauss : HasLaw I (gaussianReal 0 ⟨V, hV⟩) ν)
    (hI_indep : Indep (MeasurableSpace.comap I inferInstance) (G.sigma t₀ u h₀u) ν) :
    IsMartingaleProjection ν G (exponentialMartingaleProjection V I t) X h₀u t := by
  have hexpI_int : Integrable (fun ω ↦ Real.exp (1 * I ω)) ν :=
    hI_gauss.integrable_comp (integrable_exp_mul_gaussianReal (μ := 0) (v := ⟨V, hV⟩) 1)
  have hZ_eq : (fun ω ↦ Real.exp (-(1 / 2 : ℝ) * V + I ω)) =
      fun ω ↦ Real.exp (-(1 / 2 : ℝ) * V) * Real.exp (1 * I ω) :=
    funext fun ω ↦ by rw [← Real.exp_add, one_mul]
  have hZ_int : Integrable (fun ω ↦ Real.exp (-(1 / 2 : ℝ) * V + I ω)) ν := by
    rw [hZ_eq]; exact hexpI_int.const_mul _
  have hZ_mean : ν[fun ω ↦ Real.exp (-(1 / 2 : ℝ) * V + I ω)] = 1 := by
    rw [hZ_eq, integral_const_mul]
    have hmgf := mgf_gaussianReal hI_gauss 1
    simp only [mgf, zero_add, one_pow, mul_one] at hmgf
    rw [hmgf, ← Real.exp_add]
    have hexp0 : -(1 / 2 : ℝ) * V + (⟨V, hV⟩ : ℝ≥0) / 2 = 0 := by
      change -(1 / 2 : ℝ) * V + V / 2 = 0
      ring
    exact (congrArg Real.exp hexp0).trans Real.exp_zero
  exact exponentialMartingaleProjection_isMartingaleProjection G X h₀u hut
    hXu_meas hXu_int V I hI_meas hZ_int hI_indep hZ_mean

end ExponentialMartingaleProjection

/-! ### Continuous-Time Stochastic Schrödinger Process and Shannon–Wiener Information -/

section StochasticSchrodingerProcess

/-- The continuous compact time horizon $\bar{\mathbb{T}} = [0, T] \subset \mathbb{R}_+$
(Remark 4.7). -/
def continuousHorizon (T : ℝ) : Set ℝ :=
  Set.Icc 0 T

theorem continuousHorizon_isCompact (T : ℝ) : IsCompact (continuousHorizon T) :=
  isCompact_Icc

theorem continuousHorizon_nonempty {T : ℝ} (hT : 0 ≤ T) :
    (continuousHorizon T).Nonempty :=
  ⟨0, ⟨le_rfl, hT⟩⟩

theorem continuousHorizon_nonneg {T : ℝ} {x : ℝ} (hx : x ∈ continuousHorizon T) :
    0 ≤ x :=
  hx.1

/-- Closed-form exponential martingale solution of the stochastic Schrödinger evolution
$\mathrm{d}\bar{\pi}^{(q)}_t = \sigma^{(q)}_t \bar{\pi}^{(q)}_t \mathrm{d}W^{(q)}_t$
(Remark 4.7, Equation (84)):
$$\bar{\pi}^{(q)}_t = \bar{\pi}^{(q)}_0 \exp\!\left(-\frac{1}{2}\int_0^t (\sigma^{(q)}_s)^2\,
\mathrm{d}s + I_{0,t}\right).$$ -/
noncomputable def exponentialMartingaleProcess {Ω : Type*} {T : ℝ}
    (π₀ : Ω → ℝ) (σ : ℝ → ℝ) (I : ℝ → ℝ → Ω → ℝ) :
    continuousHorizon T → Ω → ℝ :=
  fun t ω ↦ π₀ ω * Real.exp (-(1 / 2 : ℝ) * (∫ s in (0 : ℝ)..(t : ℝ), (σ s) ^ 2) + I 0 t ω)

/-- Cocycle identity (Remark 4.7, Equation (85)): applying `exponentialMartingaleProjection`
with quadratic variation increment $\int_u^t (\sigma_s)^2\,\mathrm{d}s$ and stochastic integral
increment $I_{u,t}$ to the exponential martingale process on $[t_0, u]$ reproduces its value at
$t$. -/
theorem exponentialMartingaleProcess_cocycle {Ω : Type*} {T : ℝ}
    (π₀ : Ω → ℝ) (σ : ℝ → ℝ) (I : ℝ → ℝ → Ω → ℝ)
    {t₀ u : continuousHorizon T} (h₀u : t₀ ≤ u) (t : continuousHorizon T)
    (hσ0u : IntervalIntegrable (fun s ↦ (σ s) ^ 2) volume (0 : ℝ) (u : ℝ))
    (hσut : IntervalIntegrable (fun s ↦ (σ s) ^ 2) volume (u : ℝ) (t : ℝ))
    (hI : ∀ ω, I 0 (t : ℝ) ω = I 0 (u : ℝ) ω + I (u : ℝ) (t : ℝ) ω) :
    evalProjection
        (exponentialMartingaleProjection (∫ s in (u : ℝ)..(t : ℝ), (σ s) ^ 2) (I u t) t)
        (exponentialMartingaleProcess π₀ σ I) h₀u =
      exponentialMartingaleProcess π₀ σ I t := by
  funext ω
  rw [evalProjection_exponentialMartingaleProjection]
  dsimp only [exponentialMartingaleProcess]
  rw [mul_assoc, ← Real.exp_add]
  have hint : (∫ s in (0 : ℝ)..(u : ℝ), (σ s) ^ 2) + (∫ s in (u : ℝ)..(t : ℝ), (σ s) ^ 2) =
      ∫ s in (0 : ℝ)..(t : ℝ), (σ s) ^ 2 :=
    intervalIntegral.integral_add_adjacent_intervals hσ0u hσut
  have hexp :
      (-(1 / 2 : ℝ) * (∫ s in (0 : ℝ)..(u : ℝ), (σ s) ^ 2) + I 0 (u : ℝ) ω) +
        (-(1 / 2 : ℝ) * (∫ s in (u : ℝ)..(t : ℝ), (σ s) ^ 2) + I (u : ℝ) (t : ℝ) ω) =
      -(1 / 2 : ℝ) * (∫ s in (0 : ℝ)..(t : ℝ), (σ s) ^ 2) + I 0 (t : ℝ) ω := by
    rw [hI ω, ← hint]
    ring
  rw [hexp]

/-- Continuous-time Shannon–Wiener information process (Remark 4.7, Equation (87)):
$$\bar{S}_t = \sum_{q \in \mathcal{Q}} \bar{\pi}^{(q)}_t \log \bar{\pi}^{(q)}_t.$$ -/
noncomputable def continuousShannonInfo {Ω : Type*} {Q : ℕ}
    (π : Fin Q → Ω → ℝ) (ω : Ω) : ℝ :=
  shannonInfo (fun q ↦ π q ω)

@[simp]
theorem continuousShannonInfo_apply {Ω : Type*} {Q : ℕ} (π : Fin Q → Ω → ℝ) (ω : Ω) :
    continuousShannonInfo π ω = ∑ q : Fin Q, π q ω * Real.log (π q ω) := by
  simp [continuousShannonInfo]

theorem integrable_continuousShannonInfo {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {ν : Measure[m₀] Ω} [IsFiniteMeasure ν] {Q : ℕ} {π : Fin Q → Ω → ℝ}
    (hπ_meas : ∀ q : Fin Q, Measurable[m₀] (π q))
    (hπ_nonneg : ∀ q : Fin Q, ∀ ω : Ω, 0 ≤ π q ω)
    (hπ_le_one : ∀ q : Fin Q, ∀ ω : Ω, π q ω ≤ 1) :
    Integrable (continuousShannonInfo π) ν := by
  have heq : continuousShannonInfo π =
      fun ω ↦ ∑ q : Fin Q, π q ω * Real.log (π q ω) :=
    funext fun ω ↦ continuousShannonInfo_apply π ω
  rw [heq]
  exact integrable_sum_of_forall Finset.univ fun q _ ↦
    integrable_mul_log_of_prob (hπ_meas q) (hπ_nonneg q) (hπ_le_one q)

private lemma coord_prob_properties_of_expProj {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {ν : Measure[m₀] Ω} [IsProbabilityMeasure ν]
    {T : Set ℝ} (G : WindowFiltration Ω T)
    {Q : ℕ} (π : Fin Q → T → Ω → ℝ)
    {t₀ u : T} (h₀u : t₀ ≤ u) {t : T} (hut : u ≤ t)
    (V : Fin Q → ℝ) (I : Fin Q → Ω → ℝ)
    (heval : ∀ q : Fin Q,
      evalProjection (exponentialMartingaleProjection (V q) (I q) t) (π q) h₀u = π q t)
    (hπu_meas : ∀ q : Fin Q, StronglyMeasurable[G.sigma t₀ u h₀u] (π q u))
    (hπu_nonneg : ∀ q : Fin Q, ∀ ω : Ω, 0 ≤ π q u ω)
    (hπu_sum : ∀ ω : Ω, ∑ q : Fin Q, π q u ω = 1)
    (hπt_sum : ∀ ω : Ω, ∑ q : Fin Q, π q t ω = 1)
    (hI_meas : ∀ q : Fin Q, Measurable[m₀] (I q))
    (hZ_int : ∀ q : Fin Q, Integrable (fun ω ↦ Real.exp (-(1 / 2 : ℝ) * V q + I q ω)) ν)
    (hI_indep : ∀ q : Fin Q, Indep (MeasurableSpace.comap (I q) inferInstance) (G.sigma t₀ u h₀u) ν)
    (hZ_mean : ∀ q : Fin Q, ν[fun ω ↦ Real.exp (-(1 / 2 : ℝ) * V q + I q ω)] = 1) :
    (∀ q : Fin Q, Measurable[m₀] (π q u)) ∧
    (∀ q : Fin Q, ∀ ω : Ω, π q u ω ≤ 1) ∧
    (∀ q : Fin Q, Measurable[m₀] (π q t)) ∧
    (∀ q : Fin Q, ∀ ω : Ω, 0 ≤ π q t ω) ∧
    (∀ q : Fin Q, ∀ ω : Ω, π q t ω ≤ 1) ∧
    (∀ q : Fin Q, Integrable (π q t) ν) ∧
    (∀ q : Fin Q, Integrable (fun ω ↦ π q t ω * Real.log (π q t ω)) ν) ∧
    (∀ q : Fin Q, ν[π q t | G.sigma t₀ u h₀u] =ᵐ[ν] π q u) := by
  have hm : G.sigma t₀ u h₀u ≤ m₀ := G.le_ambient h₀u
  have hπu_m₀ : ∀ q : Fin Q, Measurable[m₀] (π q u) :=
    fun q ↦ (hπu_meas q).measurable.mono hm le_rfl
  have hπu_le1 : ∀ q : Fin Q, ∀ ω : Ω, π q u ω ≤ 1 := fun q ω ↦ by
    calc
      π q u ω ≤ ∑ q' : Fin Q, π q' u ω :=
        Finset.single_le_sum (fun q' _ ↦ hπu_nonneg q' ω) (Finset.mem_univ q)
      _ = 1 := hπu_sum ω
  have hπu_int : ∀ q : Fin Q, Integrable (π q u) ν := fun q ↦
    Integrable.of_bound (hπu_m₀ q).stronglyMeasurable.aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hπu_nonneg q ω)]
        exact hπu_le1 q ω)
  have hπt_eq : ∀ q ω, π q t ω = π q u ω * Real.exp (-(1 / 2 : ℝ) * V q + I q ω) :=
    fun q ω ↦ by
      have h := congrFun (heval q) ω
      simpa only [evalProjection_exponentialMartingaleProjection] using h.symm
  have hπt_m₀ : ∀ q : Fin Q, Measurable[m₀] (π q t) := fun q ↦ by
    have hfn : π q t = fun ω ↦ π q u ω * Real.exp (-(1 / 2 : ℝ) * V q + I q ω) :=
      funext (hπt_eq q)
    rw [hfn]
    exact (hπu_m₀ q).mul ((measurable_const.add (hI_meas q)).exp)
  have hπt_nonneg : ∀ q : Fin Q, ∀ ω : Ω, 0 ≤ π q t ω := fun q ω ↦ by
    rw [hπt_eq q ω]
    exact mul_nonneg (hπu_nonneg q ω) (Real.exp_pos _).le
  have hπt_le1 : ∀ q : Fin Q, ∀ ω : Ω, π q t ω ≤ 1 := fun q ω ↦ by
    calc
      π q t ω ≤ ∑ q' : Fin Q, π q' t ω :=
        Finset.single_le_sum (fun q' _ ↦ hπt_nonneg q' ω) (Finset.mem_univ q)
      _ = 1 := hπt_sum ω
  have hmart : ∀ q : Fin Q,
      IsMartingaleProjection ν G (exponentialMartingaleProjection (V q) (I q) t)
        (π q) h₀u t := fun q ↦
    exponentialMartingaleProjection_isMartingaleProjection G (π q) h₀u hut
      (hπu_meas q) (hπu_int q) (V q) (I q) (hI_meas q) (hZ_int q) (hI_indep q) (hZ_mean q)
  have hπt_int : ∀ q : Fin Q, Integrable (π q t) ν := fun q ↦ by
    rw [← heval q]; exact (hmart q).integrable
  have hπt_log_int : ∀ q : Fin Q, Integrable (fun ω ↦ π q t ω * Real.log (π q t ω)) ν :=
    fun q ↦ integrable_mul_log_of_prob (hπt_m₀ q) (hπt_nonneg q) (hπt_le1 q)
  have hce_eq : ∀ q : Fin Q, ν[π q t | G.sigma t₀ u h₀u] =ᵐ[ν] π q u := fun q ↦ by
    have h := (hmart q).condExp_eq
    rwa [heval q] at h
  exact ⟨hπu_m₀, hπu_le1, hπt_m₀, hπt_nonneg, hπt_le1, hπt_int, hπt_log_int, hce_eq⟩

/-- Remark 4.7 (Equation (87), conditional monotonicity): when each component $\bar{\pi}^{(q)}_t$
is generated from $\bar{\pi}^{(q)}_u$ by an exponential martingale projection and the components
form a probability distribution at times $u$ and $t$, the continuous-time Shannon–Wiener
information satisfies
$$\bar{S}_u \le \mathbb{E}^\nu[\bar{S}_t \mid \mathcal{G}_{\mathbb{T}_{[t_0, u]}}]
\quad \nu\text{-a.s.}$$ -/
theorem continuousShannonInfo_condExp_ge {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {ν : Measure[m₀] Ω} [IsProbabilityMeasure ν]
    {T : Set ℝ} (G : WindowFiltration Ω T)
    {Q : ℕ} (π : Fin Q → T → Ω → ℝ)
    {t₀ u : T} (h₀u : t₀ ≤ u) {t : T} (hut : u ≤ t)
    (V : Fin Q → ℝ) (I : Fin Q → Ω → ℝ)
    (heval : ∀ q : Fin Q,
      evalProjection (exponentialMartingaleProjection (V q) (I q) t) (π q) h₀u = π q t)
    (hπu_meas : ∀ q : Fin Q, StronglyMeasurable[G.sigma t₀ u h₀u] (π q u))
    (hπu_nonneg : ∀ q : Fin Q, ∀ ω : Ω, 0 ≤ π q u ω)
    (hπu_sum : ∀ ω : Ω, ∑ q : Fin Q, π q u ω = 1)
    (hπt_sum : ∀ ω : Ω, ∑ q : Fin Q, π q t ω = 1)
    (hI_meas : ∀ q : Fin Q, Measurable[m₀] (I q))
    (hZ_int : ∀ q : Fin Q, Integrable (fun ω ↦ Real.exp (-(1 / 2 : ℝ) * V q + I q ω)) ν)
    (hI_indep : ∀ q : Fin Q, Indep (MeasurableSpace.comap (I q) inferInstance) (G.sigma t₀ u h₀u) ν)
    (hZ_mean : ∀ q : Fin Q, ν[fun ω ↦ Real.exp (-(1 / 2 : ℝ) * V q + I q ω)] = 1) :
    ∀ᵐ ω ∂ν, continuousShannonInfo (fun q ↦ π q u) ω ≤
      ν[continuousShannonInfo (fun q ↦ π q t) | G.sigma t₀ u h₀u] ω := by
  have hm : G.sigma t₀ u h₀u ≤ m₀ := G.le_ambient h₀u
  obtain ⟨_, _, _, hπt_nonneg, _, hπt_int, hπt_log_int, hce_eq⟩ :=
    coord_prob_properties_of_expProj G π h₀u hut V I heval hπu_meas hπu_nonneg
      hπu_sum hπt_sum hI_meas hZ_int hI_indep hZ_mean
  have hjensen : ∀ q : Fin Q, ∀ᵐ ω ∂ν,
      ν[π q t | G.sigma t₀ u h₀u] ω * Real.log (ν[π q t | G.sigma t₀ u h₀u] ω) ≤
        ν[fun ω' ↦ π q t ω' * Real.log (π q t ω') | G.sigma t₀ u h₀u] ω :=
    fun q ↦ condExp_mul_log_ge (m₀ := m₀) hm (hπt_nonneg q) (hπt_int q) (hπt_log_int q)
  have hsum_ce := condExp_sum_of_forall (m₀ := m₀) (G.sigma t₀ u h₀u) Finset.univ
    (fun q _ ↦ hπt_log_int q)
  have hall_q : ∀ᵐ ω ∂ν, ∀ q : Fin Q,
      π q u ω * Real.log (π q u ω) ≤
        ν[fun ω' ↦ π q t ω' * Real.log (π q t ω') | G.sigma t₀ u h₀u] ω := by
    rw [ae_all_iff]
    intro q
    filter_upwards [hce_eq q, hjensen q] with ω heq hj
    rwa [← heq]
  have hS_fn : continuousShannonInfo (fun q ↦ π q t) =
      fun ω ↦ ∑ q : Fin Q, π q t ω * Real.log (π q t ω) :=
    funext fun ω ↦ continuousShannonInfo_apply (fun q ↦ π q t) ω
  rw [hS_fn]
  filter_upwards [hall_q, hsum_ce] with ω hq hsc
  rw [continuousShannonInfo_apply, hsc]
  exact Finset.sum_le_sum fun q _ ↦ hq q

/-- Remark 4.7 (Equation (87), expected monotonicity): under the hypotheses of
`continuousShannonInfo_condExp_ge`, the expected continuous-time Shannon–Wiener information is
non-decreasing: $\mathbb{E}^\nu[\bar{S}_u] \le \mathbb{E}^\nu[\bar{S}_t]$. -/
theorem continuousShannonInfo_integral_le {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {ν : Measure[m₀] Ω} [IsProbabilityMeasure ν]
    {T : Set ℝ} (G : WindowFiltration Ω T)
    {Q : ℕ} (π : Fin Q → T → Ω → ℝ)
    {t₀ u : T} (h₀u : t₀ ≤ u) {t : T} (hut : u ≤ t)
    (V : Fin Q → ℝ) (I : Fin Q → Ω → ℝ)
    (heval : ∀ q : Fin Q,
      evalProjection (exponentialMartingaleProjection (V q) (I q) t) (π q) h₀u = π q t)
    (hπu_meas : ∀ q : Fin Q, StronglyMeasurable[G.sigma t₀ u h₀u] (π q u))
    (hπu_nonneg : ∀ q : Fin Q, ∀ ω : Ω, 0 ≤ π q u ω)
    (hπu_sum : ∀ ω : Ω, ∑ q : Fin Q, π q u ω = 1)
    (hπt_sum : ∀ ω : Ω, ∑ q : Fin Q, π q t ω = 1)
    (hI_meas : ∀ q : Fin Q, Measurable[m₀] (I q))
    (hZ_int : ∀ q : Fin Q, Integrable (fun ω ↦ Real.exp (-(1 / 2 : ℝ) * V q + I q ω)) ν)
    (hI_indep : ∀ q : Fin Q, Indep (MeasurableSpace.comap (I q) inferInstance) (G.sigma t₀ u h₀u) ν)
    (hZ_mean : ∀ q : Fin Q, ν[fun ω ↦ Real.exp (-(1 / 2 : ℝ) * V q + I q ω)] = 1) :
    ∫ ω, continuousShannonInfo (fun q ↦ π q u) ω ∂ν ≤
      ∫ ω, continuousShannonInfo (fun q ↦ π q t) ω ∂ν := by
  obtain ⟨hπu_m₀, hπu_le1, _, _, _, _, _, _⟩ :=
    coord_prob_properties_of_expProj G π h₀u hut V I heval hπu_meas hπu_nonneg
      hπu_sum hπt_sum hI_meas hZ_int hI_indep hZ_mean
  have hSu_int : Integrable (continuousShannonInfo (fun q ↦ π q u)) ν :=
    integrable_continuousShannonInfo hπu_m₀ hπu_nonneg hπu_le1
  have hcond := continuousShannonInfo_condExp_ge G π h₀u hut V I heval hπu_meas hπu_nonneg
    hπu_sum hπt_sum hI_meas hZ_int hI_indep hZ_mean
  have hint_le : ∫ ω, continuousShannonInfo (fun q ↦ π q u) ω ∂ν ≤
      ∫ ω, ν[continuousShannonInfo (fun q ↦ π q t) | G.sigma t₀ u h₀u] ω ∂ν :=
    integral_mono_ae hSu_int integrable_condExp hcond
  rwa [integral_condExp (G.le_ambient h₀u)] at hint_le

/-- Remark 4.7 (Equation (87), strict conditional information gain): if at least one coordinate
$\bar{\pi}^{(q_0)}_t$ fails to be $\mathcal{G}_{\mathbb{T}_{[t_0, u]}}$-measurable almost surely
on a $\mathcal{G}_{\mathbb{T}_{[t_0, u]}}$-measurable event $E$, then strict conditional information
gain holds everywhere on a positive-measure $\mathcal{G}_{\mathbb{T}_{[t_0, u]}}$-measurable
sub-event $F \subseteq E$. -/
theorem continuousShannonInfo_condExp_gt_of_not_measurable {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {ν : Measure[m₀] Ω} [IsProbabilityMeasure ν]
    {T : Set ℝ} (G : WindowFiltration Ω T)
    {Q : ℕ} (π : Fin Q → T → Ω → ℝ)
    {t₀ u : T} (h₀u : t₀ ≤ u) {t : T} (hut : u ≤ t)
    (V : Fin Q → ℝ) (I : Fin Q → Ω → ℝ)
    (heval : ∀ q : Fin Q,
      evalProjection (exponentialMartingaleProjection (V q) (I q) t) (π q) h₀u = π q t)
    (hπu_meas : ∀ q : Fin Q, StronglyMeasurable[G.sigma t₀ u h₀u] (π q u))
    (hπu_nonneg : ∀ q : Fin Q, ∀ ω : Ω, 0 ≤ π q u ω)
    (hπu_sum : ∀ ω : Ω, ∑ q : Fin Q, π q u ω = 1)
    (hπt_sum : ∀ ω : Ω, ∑ q : Fin Q, π q t ω = 1)
    (hI_meas : ∀ q : Fin Q, Measurable[m₀] (I q))
    (hZ_int : ∀ q : Fin Q, Integrable (fun ω ↦ Real.exp (-(1 / 2 : ℝ) * V q + I q ω)) ν)
    (hI_indep : ∀ q : Fin Q, Indep (MeasurableSpace.comap (I q) inferInstance) (G.sigma t₀ u h₀u) ν)
    (hZ_mean : ∀ q : Fin Q, ν[fun ω ↦ Real.exp (-(1 / 2 : ℝ) * V q + I q ω)] = 1)
    {E : Set Ω} (hEm : MeasurableSet[G.sigma t₀ u h₀u] E)
    (q₀ : Fin Q)
    (hnot_meas : ¬ ∀ᵐ ω ∂ν, ω ∈ E → π q₀ t ω = ν[π q₀ t | G.sigma t₀ u h₀u] ω) :
    ∃ F : Set Ω, MeasurableSet[G.sigma t₀ u h₀u] F ∧ F ⊆ E ∧ 0 < ν F ∧
      ∀ ω ∈ F, continuousShannonInfo (fun q ↦ π q u) ω <
        ν[continuousShannonInfo (fun q ↦ π q t) | G.sigma t₀ u h₀u] ω := by
  have hm : G.sigma t₀ u h₀u ≤ m₀ := G.le_ambient h₀u
  obtain ⟨_, _, _, hπt_nonneg, _, hπt_int, hπt_log_int, hce_eq⟩ :=
    coord_prob_properties_of_expProj G π h₀u hut V I heval hπu_meas hπu_nonneg
      hπu_sum hπt_sum hI_meas hZ_int hI_indep hZ_mean
  obtain ⟨F₀, hF₀m, hF₀sub, hF₀pos, hF₀lt⟩ :=
    condExp_mul_log_gt_of_not_measurable (m₀ := m₀) hm (hπt_nonneg q₀)
      (hπt_int q₀) (hπt_log_int q₀) hEm hnot_meas
  have hjensen : ∀ q : Fin Q, ∀ᵐ ω ∂ν,
      ν[π q t | G.sigma t₀ u h₀u] ω * Real.log (ν[π q t | G.sigma t₀ u h₀u] ω) ≤
        ν[fun ω' ↦ π q t ω' * Real.log (π q t ω') | G.sigma t₀ u h₀u] ω :=
    fun q ↦ condExp_mul_log_ge (m₀ := m₀) hm (hπt_nonneg q) (hπt_int q) (hπt_log_int q)
  have hsum_ce := condExp_sum_of_forall (m₀ := m₀) (G.sigma t₀ u h₀u) Finset.univ
    (fun q _ ↦ hπt_log_int q)
  let N : Set Ω := {ω |
    (∀ q : Fin Q, ν[π q t | G.sigma t₀ u h₀u] ω = π q u ω) ∧
    (∀ q : Fin Q, ν[π q t | G.sigma t₀ u h₀u] ω *
      Real.log (ν[π q t | G.sigma t₀ u h₀u] ω) ≤
      ν[fun ω' ↦ π q t ω' * Real.log (π q t ω') | G.sigma t₀ u h₀u] ω) ∧
    ν[fun ω' ↦ ∑ q : Fin Q, π q t ω' * Real.log (π q t ω') | G.sigma t₀ u h₀u] ω =
      ∑ q : Fin Q, ν[fun ω' ↦ π q t ω' * Real.log (π q t ω') | G.sigma t₀ u h₀u] ω}
  have hNm : MeasurableSet[G.sigma t₀ u h₀u] N := by
    have h1 : MeasurableSet[G.sigma t₀ u h₀u] {ω | ∀ q : Fin Q,
        ν[π q t | G.sigma t₀ u h₀u] ω = π q u ω} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun q ↦
        measurableSet_eq_sub _ stronglyMeasurable_condExp.measurable (hπu_meas q).measurable
    have h2 : MeasurableSet[G.sigma t₀ u h₀u] {ω | ∀ q : Fin Q,
        ν[π q t | G.sigma t₀ u h₀u] ω * Real.log (ν[π q t | G.sigma t₀ u h₀u] ω) ≤
          ν[fun ω' ↦ π q t ω' * Real.log (π q t ω') | G.sigma t₀ u h₀u] ω} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun q ↦
        measurableSet_le_sub _
          (measurable_mul_sub _ stronglyMeasurable_condExp.measurable
            stronglyMeasurable_condExp.measurable.log)
          stronglyMeasurable_condExp.measurable
    have h3 : MeasurableSet[G.sigma t₀ u h₀u] {ω |
        ν[fun ω' ↦ ∑ q : Fin Q, π q t ω' * Real.log (π q t ω') | G.sigma t₀ u h₀u] ω =
          ∑ q : Fin Q, ν[fun ω' ↦ π q t ω' * Real.log (π q t ω') | G.sigma t₀ u h₀u] ω} :=
      measurableSet_eq_sub _ stronglyMeasurable_condExp.measurable
        (stronglyMeasurable_sum_of_forall _ Finset.univ fun _ _ ↦
          stronglyMeasurable_condExp).measurable
    exact h1.inter (h2.inter h3)
  have hae_N : ∀ᵐ ω ∂ν, ω ∈ N := by
    filter_upwards [ae_all_iff.mpr hce_eq, ae_all_iff.mpr hjensen, hsum_ce] with ω h1 h2 h3
    exact ⟨h1, h2, h3⟩
  refine ⟨F₀ ∩ N, hF₀m.inter hNm, inter_subset_left.trans hF₀sub, ?_, ?_⟩
  · have hdiff_zero : ν (F₀ \ N) = 0 :=
      measure_mono_null (fun _ hω ↦ hω.2) (ae_iff.mp hae_N)
    have hunion := measure_inter_add_sdiff (μ := ν) F₀ (hm N hNm)
    rw [hdiff_zero, add_zero] at hunion
    rwa [hunion]
  · intro ω ⟨hωF₀, hωN1, hωN2, hωN3⟩
    have hS_fn : continuousShannonInfo (fun q ↦ π q t) =
        fun ω' ↦ ∑ q : Fin Q, π q t ω' * Real.log (π q t ω') :=
      funext fun ω' ↦ continuousShannonInfo_apply (fun q ↦ π q t) ω'
    rw [continuousShannonInfo_apply, hS_fn, hωN3]
    refine Finset.sum_lt_sum (fun q _ ↦ ?_) ⟨q₀, Finset.mem_univ q₀, ?_⟩
    · rw [← hωN1 q]; exact hωN2 q
    · rw [← hωN1 q₀]; exact hF₀lt ω hωF₀

/-- Remark 4.7 (Equation (87), strict expected information gain): if at least one coordinate
$\bar{\pi}^{(q_0)}_t$ is not $\mathcal{G}_{\mathbb{T}_{[t_0, u]}}$-measurable almost surely, then
$\mathbb{E}^\nu[\bar{S}_u] < \mathbb{E}^\nu[\bar{S}_t]$. -/
theorem continuousShannonInfo_integral_lt_of_not_measurable {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {ν : Measure[m₀] Ω} [IsProbabilityMeasure ν]
    {T : Set ℝ} (G : WindowFiltration Ω T)
    {Q : ℕ} (π : Fin Q → T → Ω → ℝ)
    {t₀ u : T} (h₀u : t₀ ≤ u) {t : T} (hut : u ≤ t)
    (V : Fin Q → ℝ) (I : Fin Q → Ω → ℝ)
    (heval : ∀ q : Fin Q,
      evalProjection (exponentialMartingaleProjection (V q) (I q) t) (π q) h₀u = π q t)
    (hπu_meas : ∀ q : Fin Q, StronglyMeasurable[G.sigma t₀ u h₀u] (π q u))
    (hπu_nonneg : ∀ q : Fin Q, ∀ ω : Ω, 0 ≤ π q u ω)
    (hπu_sum : ∀ ω : Ω, ∑ q : Fin Q, π q u ω = 1)
    (hπt_sum : ∀ ω : Ω, ∑ q : Fin Q, π q t ω = 1)
    (hI_meas : ∀ q : Fin Q, Measurable[m₀] (I q))
    (hZ_int : ∀ q : Fin Q, Integrable (fun ω ↦ Real.exp (-(1 / 2 : ℝ) * V q + I q ω)) ν)
    (hI_indep : ∀ q : Fin Q, Indep (MeasurableSpace.comap (I q) inferInstance) (G.sigma t₀ u h₀u) ν)
    (hZ_mean : ∀ q : Fin Q, ν[fun ω ↦ Real.exp (-(1 / 2 : ℝ) * V q + I q ω)] = 1)
    (q₀ : Fin Q)
    (hnot_meas : ¬ ∀ᵐ ω ∂ν, π q₀ t ω = ν[π q₀ t | G.sigma t₀ u h₀u] ω) :
    ∫ ω, continuousShannonInfo (fun q ↦ π q u) ω ∂ν <
      ∫ ω, continuousShannonInfo (fun q ↦ π q t) ω ∂ν := by
  have hm : G.sigma t₀ u h₀u ≤ m₀ := G.le_ambient h₀u
  obtain ⟨hπu_m₀, hπu_le1, _, _, _, _, _, _⟩ :=
    coord_prob_properties_of_expProj G π h₀u hut V I heval hπu_meas hπu_nonneg
      hπu_sum hπt_sum hI_meas hZ_int hI_indep hZ_mean
  have hSu_int : Integrable (continuousShannonInfo (fun q ↦ π q u)) ν :=
    integrable_continuousShannonInfo hπu_m₀ hπu_nonneg hπu_le1
  have hcond_ge := continuousShannonInfo_condExp_ge G π h₀u hut V I heval hπu_meas hπu_nonneg
    hπu_sum hπt_sum hI_meas hZ_int hI_indep hZ_mean
  have hnot_univ : ¬ ∀ᵐ ω ∂ν, ω ∈ (Set.univ : Set Ω) →
      π q₀ t ω = ν[π q₀ t | G.sigma t₀ u h₀u] ω := by
    intro h
    exact hnot_meas (h.mono fun _ hω ↦ hω (Set.mem_univ _))
  obtain ⟨F, hFm, _, hFpos, hFlt⟩ :=
    continuousShannonInfo_condExp_gt_of_not_measurable G π h₀u hut V I heval hπu_meas hπu_nonneg
      hπu_sum hπt_sum hI_meas hZ_int hI_indep hZ_mean MeasurableSet.univ q₀ hnot_univ
  have hce_int : Integrable (ν[continuousShannonInfo (fun q ↦ π q t) | G.sigma t₀ u h₀u]) ν :=
    integrable_condExp
  have hdiff_nonneg : (0 : Ω → ℝ) ≤ᵐ[ν]
      (ν[continuousShannonInfo (fun q ↦ π q t) | G.sigma t₀ u h₀u] -
        continuousShannonInfo (fun q ↦ π q u)) := by
    filter_upwards [hcond_ge] with ω hω
    exact sub_nonneg.mpr hω
  have hdiff_pos : 0 < ∫ ω,
      (ν[continuousShannonInfo (fun q ↦ π q t) | G.sigma t₀ u h₀u] -
        continuousShannonInfo (fun q ↦ π q u)) ω ∂ν := by
    rw [integral_pos_iff_support_of_nonneg_ae hdiff_nonneg (hce_int.sub hSu_int)]
    refine lt_of_lt_of_le hFpos (measure_mono fun ω hωF ↦ ?_)
    exact ne_of_gt (sub_pos.mpr (hFlt ω hωF))
  have hsub : ∫ ω,
      (ν[continuousShannonInfo (fun q ↦ π q t) | G.sigma t₀ u h₀u] -
        continuousShannonInfo (fun q ↦ π q u)) ω ∂ν =
      ∫ ω, continuousShannonInfo (fun q ↦ π q t) ω ∂ν -
        ∫ ω, continuousShannonInfo (fun q ↦ π q u) ω ∂ν := by
    change ∫ ω,
      (ν[continuousShannonInfo (fun q ↦ π q t) | G.sigma t₀ u h₀u] ω -
        continuousShannonInfo (fun q ↦ π q u) ω) ∂ν = _
    rw [integral_sub hce_int hSu_int, integral_condExp (G.le_ambient h₀u)]
  linarith

end StochasticSchrodingerProcess

/-! ### Non-Vacuity Witness -/

section Witness

/-- Non-vacuity witness for `exponentialMartingaleProjection_isMartingaleProjection_of_gaussian`
on $\Omega = \mathbb{R}$ with the standard Gaussian measure `gaussianReal 0 1` and continuous
horizon $\bar{\mathbb{T}} = [0, 1]$, exhibiting a non-constant exponential martingale projection
with strictly positive horizon gap $u < t$. -/
theorem exponentialMartingaleProjection_gaussian_witness :
    let ν : Measure ℝ := gaussianReal 0 1
    ∃ (G : WindowFiltration ℝ (continuousHorizon 1))
      (X : continuousHorizon 1 → ℝ → ℝ)
      (I : ℝ → ℝ)
      (t₀ u t : continuousHorizon 1) (h₀u : t₀ ≤ u),
      u < t ∧
      (∃ ω₁ ω₂ : ℝ,
        evalProjection (exponentialMartingaleProjection 1 I t) X h₀u ω₁ ≠
          evalProjection (exponentialMartingaleProjection 1 I t) X h₀u ω₂) ∧
      IsMartingaleProjection ν G (exponentialMartingaleProjection 1 I t) X h₀u t := by
  let ν : Measure ℝ := gaussianReal 0 1
  let X : continuousHorizon 1 → ℝ → ℝ := fun _ _ ↦ 1
  let G : WindowFiltration ℝ (continuousHorizon 1) :=
    naturalWindowFiltration X (fun _ ↦ measurable_const)
  let I : ℝ → ℝ := id
  let t₀ : continuousHorizon 1 := ⟨0, by norm_num [continuousHorizon]⟩
  let t : continuousHorizon 1 := ⟨1, by norm_num [continuousHorizon]⟩
  have hut : t₀ < t := Subtype.mk_lt_mk.mpr (by norm_num)
  have hG_bot : G.sigma t₀ t₀ le_rfl = ⊥ := by
    refine le_antisymm ?_ bot_le
    exact windowSigmaAlgebra_le_of_measurable X t₀ t₀ fun _ ↦ measurable_const
  have hI_gauss : HasLaw I (gaussianReal 0 ⟨1, zero_le_one⟩) ν := by
    have h1 : (⟨1, zero_le_one⟩ : ℝ≥0) = 1 := rfl
    rw [h1]
    exact HasLaw.id
  have hI_indep : Indep (MeasurableSpace.comap I inferInstance) (G.sigma t₀ t₀ le_rfl) ν := by
    rw [hG_bot]
    exact indep_bot_right _
  refine ⟨G, X, I, t₀, t₀, t, le_rfl, hut, ⟨0, 1, ?_⟩, ?_⟩
  · simp only [evalProjection_exponentialMartingaleProjection, X, I, id_eq, one_mul, ne_eq,
      Real.exp_eq_exp]
    norm_num
  · exact exponentialMartingaleProjection_isMartingaleProjection_of_gaussian G X le_rfl hut.le
      stronglyMeasurable_const (integrable_const 1) zero_le_one I measurable_id hI_gauss hI_indep

end Witness

end Papers.arxiv_2509_19491
