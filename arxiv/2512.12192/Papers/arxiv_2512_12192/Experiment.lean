module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramon van den Akker, Bas J. M. Werker, Bo
   Zhou, "Local Asymptotic Normality for Multi-Armed Bandits", arXiv:2512.12192,
   https://arxiv.org/abs/2512.12192. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.Process.Filtration
public import TauCeti.Analysis.Matrix.MeasurableSpace

import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-!
# Parametric Multi-Armed Bandit Model, DQM, and Sampling Schemes

Formalizes the stochastic $K$-armed bandit setup and standing assumptions of van den Akker,
Werker, and Zhou (`arXiv:2512.12192`, Sections 1–2):

* `ArmParamModel`: parametric family of strictly positive arm reward densities
  $f_k(\cdot \mid \vartheta)$ with respect to a $\sigma$-finite dominating measure $\nu$ on
  $\mathbb{R}$, parameterized by an open subset $\Theta \subseteq \mathbb{R}^p$.
* `IsDifferentiableInQuadraticMean`, `HasZeroScoreInvariance`, `HasUniqueOptimalArm`:
  Assumption 1 (`\label{assm:DQM}`), together with Remark 1 (`integral_score_eq_zero`,
  `fisherInfoMatrix`, positive semidefiniteness).
* `BanditPolicy`, `banditInfiniteMeasure`, `banditPathMeasure`, `pathArm`, `pathReward`,
  `infPullCount`, `pathPullCount`: sequential adaptive bandit experiment constructed via
  Ionescu–Tulcea (`ProbabilityTheory.Kernel.trajMeasure`), with policy independence of $\vartheta$
  (Assumption 2(a)).
* `SamplingRegime`, `IsValidSamplingScheme`: Assumption 2(b) and 2($b^*$)
  (`\label{assm:sampling_scheme}`) and Remark 2 (`ae_tendsto_pullCount_optArm_div`).

## Main declarations

* `Papers.«arxiv-2512.12192».ArmParamModel`, `Papers.«arxiv-2512.12192».armMeasure`
* `Papers.«arxiv-2512.12192».IsDifferentiableInQuadraticMean`,
  `Papers.«arxiv-2512.12192».integral_score_eq_zero`,
  `Papers.«arxiv-2512.12192».fisherInfoMatrix`
* `Papers.«arxiv-2512.12192».HasZeroScoreInvariance`,
  `Papers.«arxiv-2512.12192».HasUniqueOptimalArm`
* `Papers.«arxiv-2512.12192».BanditPolicy`, `Papers.«arxiv-2512.12192».banditInfiniteMeasure`,
  `Papers.«arxiv-2512.12192».banditPathMeasure`
* `Papers.«arxiv-2512.12192».SamplingRegime`, `Papers.«arxiv-2512.12192».IsValidSamplingScheme`,
  `Papers.«arxiv-2512.12192».ae_tendsto_pullCount_optArm_div`

## Source correspondence

Corresponds to `banditlimit_LAN.tex` (Sections 1–2):
* `\label{assm:DQM}`: `IsDifferentiableInQuadraticMean`, `HasZeroScoreInvariance`,
  `HasUniqueOptimalArm`.
* Remark 1 (lines 331–333): `integral_score_eq_zero`, `fisherInfoMatrix`,
  `posSemidef_fisherInfoMatrix`.
* `\label{assm:sampling_scheme}`: `BanditPolicy`, `SamplingRegime`, `IsValidSamplingScheme`.
* `\label{remark:convergent_algorithms}`: `ae_tendsto_pullCount_optArm_div`.

## Formalization notes

In Assumption 1(b) (`\label{assm:DQM}`), joint local constancy of $f_k(\cdot \mid \vartheta)$ across
all coordinates $j$ with a.s.-zero score is required when two or more coordinates have zero score
(used in Proposition 2); see `## Formalization Notes` in `Papers/arxiv_2512_12192/README.md`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2512_12192

/-! ### 1. Parametric Arm Distributions and Assumption 1 (`assm:DQM`) -/

section ParametricArms

/-- Parametric $K$-armed reward density model over an open parameter space
`Θ : Set (EuclideanSpace ℝ (Fin p))` with respect to a $\sigma$-finite dominating measure `ν`
on `ℝ`. -/
structure ArmParamModel (K p : ℕ) where
  /-- Open parameter space $\Theta \subseteq \mathbb{R}^p$. -/
  Θ : Set (EuclideanSpace ℝ (Fin p))
  /-- Openness of $\Theta$. -/
  isOpen_Θ : IsOpen Θ
  /-- Common $\sigma$-finite dominating measure $\nu$ on $\mathbb{R}$. -/
  ν : Measure ℝ
  /-- Sigma-finiteness of $\nu$. -/
  sigmaFinite_ν : SigmaFinite ν
  /-- Arm reward density $f_k(z \mid \vartheta)$ for $k \in \mathrm{Fin}\,K$,
  $\vartheta \in \Theta$. -/
  f : Fin K → EuclideanSpace ℝ (Fin p) → ℝ → ℝ
  /-- Measurability of $f_k(\cdot \mid \vartheta)$ for $\vartheta \in \Theta$. -/
  measurable_f : ∀ k, ∀ ϑ ∈ Θ, Measurable (f k ϑ)
  /-- Strict positivity of $f_k(\cdot \mid \vartheta)$ for $\vartheta \in \Theta$. -/
  pos_f : ∀ k, ∀ ϑ ∈ Θ, ∀ z : ℝ, 0 < f k ϑ z
  /-- Integrability of $f_k(\cdot \mid \vartheta)$ w.r.t. $\nu$ for $\vartheta \in \Theta$. -/
  integrable_f : ∀ k, ∀ ϑ ∈ Θ, Integrable (f k ϑ) ν
  /-- Unit total mass $\int f_k(z \mid \vartheta)\,\mathrm{d}\nu(z) = 1$ for
  $\vartheta \in \Theta$. -/
  integral_f_eq_one : ∀ k, ∀ ϑ ∈ Θ, ∫ z, f k ϑ z ∂ν = 1

attribute [scoped instance] ArmParamModel.sigmaFinite_ν

/-- The reward distribution $\mathcal{L}_{\vartheta, k}$ of arm $k$ at parameter $\vartheta$,
defined by weighting `M.ν` with density `M.f k ϑ`. -/
@[expose] noncomputable def armMeasure {K p : ℕ} (M : ArmParamModel K p) (k : Fin K)
    (ϑ : EuclideanSpace ℝ (Fin p)) : Measure ℝ :=
  M.ν.withDensity (fun z ↦ ENNReal.ofReal (M.f k ϑ z))

/-- Definitional unfolding of `armMeasure`. -/
theorem armMeasure_def {K p : ℕ} (M : ArmParamModel K p) (k : Fin K)
    (ϑ : EuclideanSpace ℝ (Fin p)) :
    armMeasure M k ϑ = M.ν.withDensity (fun z ↦ ENNReal.ofReal (M.f k ϑ z)) := rfl

/-- For $\vartheta \in M.\Theta$, `armMeasure M k ϑ` is a probability measure. -/
theorem isProbabilityMeasure_armMeasure {K p : ℕ} (M : ArmParamModel K p) (k : Fin K)
    {ϑ : EuclideanSpace ℝ (Fin p)} (hϑ : ϑ ∈ M.Θ) :
    IsProbabilityMeasure (armMeasure M k ϑ) := by
  constructor
  rw [armMeasure_def, withDensity_apply _ .univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (M.integrable_f k ϑ hϑ)
      (.of_forall fun z ↦ (M.pos_f k ϑ hϑ z).le),
    M.integral_f_eq_one k ϑ hϑ, ENNReal.ofReal_one]

/-- Integration with respect to `armMeasure M k ϑ` reduces to integration against `M.ν` weighted by
`M.f k ϑ`. -/
theorem integral_armMeasure {K p : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : ArmParamModel K p) (k : Fin K) {ϑ : EuclideanSpace ℝ (Fin p)} (hϑ : ϑ ∈ M.Θ)
    (g : ℝ → E) :
    ∫ z, g z ∂armMeasure M k ϑ = ∫ z, M.f k ϑ z • g z ∂M.ν := by
  let f₀ : ℝ → ℝ≥0 := fun z ↦ ⟨M.f k ϑ z, (M.pos_f k ϑ hϑ z).le⟩
  have hf₀_meas : Measurable f₀ := (M.measurable_f k ϑ hϑ).subtype_mk
  have hdens : (fun z ↦ ENNReal.ofReal (M.f k ϑ z)) = fun z ↦ (f₀ z : ℝ≥0∞) := by
    ext z; exact ENNReal.ofReal_eq_coe_nnreal (M.pos_f k ϑ hϑ z).le
  rw [armMeasure_def, hdens]
  exact integral_withDensity_eq_integral_smul hf₀_meas g

/-- Integrability with respect to `armMeasure M k ϑ` for $\vartheta \in M.\Theta$. -/
theorem integrable_armMeasure_iff {K p : ℕ} (M : ArmParamModel K p) (k : Fin K)
    {ϑ : EuclideanSpace ℝ (Fin p)} (hϑ : ϑ ∈ M.Θ) {g : ℝ → ℝ} :
    Integrable g (armMeasure M k ϑ) ↔ Integrable (fun z ↦ M.f k ϑ z * g z) M.ν := by
  let f₀ : ℝ → ℝ≥0 := fun z ↦ ⟨M.f k ϑ z, (M.pos_f k ϑ hϑ z).le⟩
  have hf₀_meas : Measurable (fun z ↦ (f₀ z : ℝ≥0∞)) :=
    measurable_coe_nnreal_ennreal.comp (M.measurable_f k ϑ hϑ).subtype_mk
  have hdens : (fun z ↦ ENNReal.ofReal (M.f k ϑ z)) = fun z ↦ (f₀ z : ℝ≥0∞) := by
    ext z; exact ENNReal.ofReal_eq_coe_nnreal (M.pos_f k ϑ hϑ z).le
  rw [armMeasure_def, hdens,
    integrable_withDensity_iff hf₀_meas (.of_forall fun _ ↦ ENNReal.coe_lt_top)]
  convert Iff.rfl using 2
  ext x
  exact mul_comm _ _

/-- Expectation of the density ratio $f_k(Z_k \mid \vartheta) / f_k(Z_k \mid \theta)$ under
`armMeasure M k θ` equals `1` when both $\theta, \vartheta \in M.\Theta$. -/
theorem integral_densityRatio_armMeasure_eq_one {K p : ℕ} (M : ArmParamModel K p) (k : Fin K)
    {θ ϑ : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ M.Θ) (hϑ : ϑ ∈ M.Θ) :
    ∫ z, M.f k ϑ z / M.f k θ z ∂armMeasure M k θ = 1 := by
  rw [integral_armMeasure M k hθ]
  have hcongr : (fun z ↦ M.f k θ z • (M.f k ϑ z / M.f k θ z)) = M.f k ϑ := by
    ext z
    rw [smul_eq_mul, mul_div_cancel₀ _ (M.pos_f k θ hθ z).ne']
  rw [hcongr, M.integral_f_eq_one k ϑ hϑ]

/-- **Assumption 1(a)** (`\label{assm:DQM}`): differentiability in quadratic mean (DQM) of all arm
densities at $\theta \in M.\Theta$ with score functions `score` and DQM remainder functions `r`. -/
@[expose] def IsDifferentiableInQuadraticMean {K p : ℕ} (M : ArmParamModel K p)
    (θ : EuclideanSpace ℝ (Fin p)) (score : Fin K → ℝ → EuclideanSpace ℝ (Fin p))
    (r : Fin K → EuclideanSpace ℝ (Fin p) → ℝ → ℝ) : Prop :=
  ∀ k : Fin K,
    Measurable (score k) ∧
    (∀ ω : EuclideanSpace ℝ (Fin p), Measurable (r k ω)) ∧
    MemLp (score k) 2 (armMeasure M k θ) ∧
    0 < ∫ z, ‖score k z‖ ^ 2 ∂armMeasure M k θ ∧
    (∀ ω : EuclideanSpace ℝ (Fin p), θ + ω ∈ M.Θ → ∀ z : ℝ,
      Real.sqrt (M.f k (θ + ω) z) / Real.sqrt (M.f k θ z) =
        1 + (1 / 2 : ℝ) * (⟪score k z, ω⟫ + r k ω z)) ∧
    Tendsto (fun ω : EuclideanSpace ℝ (Fin p) ↦
      (∫ z, (r k ω z) ^ 2 ∂armMeasure M k θ) / ‖ω‖ ^ 2) (𝓝[≠] 0) (𝓝 0)

private lemma integrable_dqm_rem_sq {K p : ℕ} (M : ArmParamModel K p)
    {θ ω : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ M.Θ) (hθω : θ + ω ∈ M.Θ)
    {score : ℝ → EuclideanSpace ℝ (Fin p)} {r : EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    (k : Fin K) (hscore_lp : MemLp score 2 (armMeasure M k θ))
    (hsqrt : ∀ z : ℝ, Real.sqrt (M.f k (θ + ω) z) / Real.sqrt (M.f k θ z) =
      1 + (1 / 2 : ℝ) * (⟪score z, ω⟫ + r ω z)) :
    Integrable (fun z ↦ (r ω z) ^ 2) (armMeasure M k θ) := by
  let μ := armMeasure M k θ
  have : IsProbabilityMeasure μ := isProbabilityMeasure_armMeasure M k hθ
  have hratio_int : Integrable (fun z ↦ M.f k (θ + ω) z / M.f k θ z) μ := by
    rw [integrable_armMeasure_iff M k hθ]
    have heq : (fun z ↦ M.f k θ z * (M.f k (θ + ω) z / M.f k θ z)) = M.f k (θ + ω) := by
      ext z; exact mul_div_cancel₀ _ (M.pos_f k θ hθ z).ne'
    rw [heq]; exact M.integrable_f k (θ + ω) hθω
  have hSω_lp : MemLp (fun z ↦ ⟪score z, ω⟫) 2 μ := by
    have hcomp : (fun z ↦ ⟪score z, ω⟫) = ⇑(innerSL ℝ ω) ∘ score := by
      ext z; simp [real_inner_comm]
    rw [hcomp]
    exact (innerSL ℝ ω).comp_memLp' hscore_lp
  have hsr_meas : Measurable (fun z ↦ Real.sqrt (M.f k (θ + ω) z) / Real.sqrt (M.f k θ z)) :=
    ((M.measurable_f k (θ + ω) hθω).sqrt).div ((M.measurable_f k θ hθ).sqrt)
  have hsr_int : Integrable (fun z ↦ Real.sqrt (M.f k (θ + ω) z) / Real.sqrt (M.f k θ z)) μ := by
    refine (hratio_int.add (integrable_const (1 : ℝ))).mono' hsr_meas.aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hsq' : (Real.sqrt (M.f k (θ + ω) z) / Real.sqrt (M.f k θ z)) ^ 2 =
        M.f k (θ + ω) z / M.f k θ z := by
      rw [div_pow, Real.sq_sqrt (M.pos_f k (θ + ω) hθω z).le,
        Real.sq_sqrt (M.pos_f k θ hθ z).le]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (Real.sqrt (M.f k (θ + ω) z) / Real.sqrt (M.f k θ z) - 1)]
  have h4_int : Integrable (fun z ↦
      4 * (M.f k (θ + ω) z / M.f k θ z) -
        8 * (Real.sqrt (M.f k (θ + ω) z) / Real.sqrt (M.f k θ z)) + 4) μ :=
    ((hratio_int.const_mul 4).sub (hsr_int.const_mul 8)).add (integrable_const 4)
  have hdiff_lp : MemLp (fun z ↦
      2 * (Real.sqrt (M.f k (θ + ω) z) / Real.sqrt (M.f k θ z) - 1) - ⟪score z, ω⟫) 2 μ := by
    refine MemLp.sub ?_ hSω_lp
    refine (memLp_two_iff_integrable_sq
      (((hsr_meas.sub measurable_const).const_mul 2).aestronglyMeasurable)).mpr ?_
    refine h4_int.congr (.of_forall fun z ↦ ?_)
    simp only [Pi.sub_apply]
    have hsq' : (Real.sqrt (M.f k (θ + ω) z) / Real.sqrt (M.f k θ z)) ^ 2 =
        M.f k (θ + ω) z / M.f k θ z := by
      rw [div_pow, Real.sq_sqrt (M.pos_f k (θ + ω) hθω z).le,
        Real.sq_sqrt (M.pos_f k θ hθ z).le]
    linear_combination -4 * hsq'
  refine (hdiff_lp.integrable_sq).congr (.of_forall fun z ↦ ?_)
  have hsq := hsqrt z
  have hr_eq : r ω z =
      2 * (Real.sqrt (M.f k (θ + ω) z) / Real.sqrt (M.f k θ z) - 1) - ⟪score z, ω⟫ := by
    linarith
  dsimp only
  rw [hr_eq]

private lemma integral_inner_unit_eq_zero_of_dqm {K p : ℕ} (M : ArmParamModel K p)
    {θ : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ M.Θ)
    {score : ℝ → EuclideanSpace ℝ (Fin p)} {r : EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    (k : Fin K) (hr_meas : ∀ ω : EuclideanSpace ℝ (Fin p), Measurable (r ω))
    (hscore_lp : MemLp score 2 (armMeasure M k θ))
    (hsqrt : ∀ ω : EuclideanSpace ℝ (Fin p), θ + ω ∈ M.Θ → ∀ z : ℝ,
      Real.sqrt (M.f k (θ + ω) z) / Real.sqrt (M.f k θ z) =
        1 + (1 / 2 : ℝ) * (⟪score z, ω⟫ + r ω z))
    (hr_o : Tendsto (fun ω : EuclideanSpace ℝ (Fin p) ↦
      (∫ z, (r ω z) ^ 2 ∂armMeasure M k θ) / ‖ω‖ ^ 2) (𝓝[≠] 0) (𝓝 0))
    {ej : EuclideanSpace ℝ (Fin p)} (hej_norm : ‖ej‖ = 1) :
    ∫ z, ⟪score z, ej⟫ ∂armMeasure M k θ = 0 := by
  let μ := armMeasure M k θ
  have : IsProbabilityMeasure μ := isProbabilityMeasure_armMeasure M k hθ
  have hej_ne : ej ≠ 0 := by
    intro h0; have := congrArg norm h0; simp [hej_norm] at this
  let a : ℝ := ∫ z, ⟪score z, ej⟫ ∂μ
  suffices ha0 : |a| ≤ 0 by exact abs_nonpos_iff.mp ha0
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  have hopen_nhds : {ω : EuclideanSpace ℝ (Fin p) | θ + ω ∈ M.Θ} ∈
      𝓝 (0 : EuclideanSpace ℝ (Fin p)) :=
    (M.isOpen_Θ.preimage (continuous_const.add continuous_id)).mem_nhds (by simpa using hθ)
  have hcont_smul : Continuous (fun t : ℝ ↦ t • ej) := continuous_id.smul continuous_const
  have h0_nhds : Tendsto (fun t : ℝ ↦ t • ej) (𝓝[>] 0) (𝓝 (0 : EuclideanSpace ℝ (Fin p))) := by
    have h0 : ContinuousWithinAt (fun t : ℝ ↦ t • ej) (Set.Ioi 0) 0 :=
      hcont_smul.continuousWithinAt
    rw [ContinuousWithinAt, zero_smul] at h0
    exact h0
  have hlim_t : Tendsto (fun t : ℝ ↦ t • ej) (𝓝[>] 0) (𝓝[≠] (0 : EuclideanSpace ℝ (Fin p))) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨h0_nhds, eventually_nhdsWithin_of_forall fun t ht ↦ smul_ne_zero (ne_of_gt ht) hej_ne⟩
  have hr_t : Tendsto (fun t : ℝ ↦ (∫ z, (r (t • ej) z) ^ 2 ∂μ) / t ^ 2) (𝓝[>] 0) (𝓝 0) := by
    refine (hr_o.comp hlim_t).congr fun t ↦ ?_
    change (∫ z, (r (t • ej) z) ^ 2 ∂μ) / ‖t • ej‖ ^ 2 = _
    simp [norm_smul, hej_norm]
  have hS_lp : MemLp (fun z ↦ ⟪score z, ej⟫) 2 μ := by
    have hcomp : (fun z ↦ ⟪score z, ej⟫) = ⇑(innerSL ℝ ej) ∘ score := by
      ext z; simp [real_inner_comm]
    rw [hcomp]
    exact (innerSL ℝ ej).comp_memLp' hscore_lp
  let C : ℝ := ∫ z, ⟪score z, ej⟫ ^ 2 ∂μ
  have hC_nn : 0 ≤ C := integral_nonneg fun _ ↦ sq_nonneg _
  have hsmall_t : ∃ t > 0, θ + t • ej ∈ M.Θ ∧
      (∫ z, (r (t • ej) z) ^ 2 ∂μ) / t ^ 2 < (ε / 2) ^ 2 ∧
      (1 / 2 : ℝ) * t * (C + (ε / 2) ^ 2) < ε / 2 := by
    have hev1 : ∀ᶠ t : ℝ in 𝓝[>] 0, θ + t • ej ∈ M.Θ := h0_nhds.eventually hopen_nhds
    have hev2 : ∀ᶠ t : ℝ in 𝓝[>] 0, (∫ z, (r (t • ej) z) ^ 2 ∂μ) / t ^ 2 < (ε / 2) ^ 2 :=
      hr_t.eventually (gt_mem_nhds (sq_pos_of_pos (half_pos hε)))
    have hev3 : ∀ᶠ t : ℝ in 𝓝[>] 0, (1 / 2 : ℝ) * t * (C + (ε / 2) ^ 2) < ε / 2 := by
      have hid_lim : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      have h0 : Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * t * (C + (ε / 2) ^ 2)) (𝓝[>] 0) (𝓝 0) := by
        simpa using (hid_lim.const_mul (1 / 2 : ℝ)).mul_const (C + (ε / 2) ^ 2)
      exact h0.eventually (gt_mem_nhds (half_pos hε))
    have hcomb : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioi (0 : ℝ) ∧ θ + t • ej ∈ M.Θ ∧
        (∫ z, (r (t • ej) z) ^ 2 ∂μ) / t ^ 2 < (ε / 2) ^ 2 ∧
        (1 / 2 : ℝ) * t * (C + (ε / 2) ^ 2) < ε / 2 :=
      Filter.Eventually.and self_mem_nhdsWithin (hev1.and (hev2.and hev3))
    obtain ⟨t, ht_pos, h1, h2, h3⟩ := hcomb.exists
    exact ⟨t, ht_pos, h1, h2, h3⟩
  obtain ⟨t, ht, hθt, hr_lt, hquad_lt⟩ := hsmall_t
  let ω := t • ej
  have hr_sq_int : Integrable (fun z ↦ (r ω z) ^ 2) μ :=
    integrable_dqm_rem_sq M hθ hθt k hscore_lp (hsqrt ω hθt)
  have hr_lp : MemLp (r ω) 2 μ :=
    (memLp_two_iff_integrable_sq (hr_meas ω).aestronglyMeasurable).mpr hr_sq_int
  have hr_int : Integrable (r ω) μ := hr_lp.integrable one_le_two
  have hSω_lp : MemLp (fun z ↦ ⟪score z, ω⟫) 2 μ := by
    have hcomp : (fun z ↦ ⟪score z, ω⟫) = ⇑(innerSL ℝ ω) ∘ score := by
      ext z; simp [real_inner_comm]
    rw [hcomp]
    exact (innerSL ℝ ω).comp_memLp' hscore_lp
  have h1_int : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μ := integrable_const 1
  have hquad_int : Integrable (fun z ↦ (1 / 4 : ℝ) * (⟪score z, ω⟫ + r ω z) ^ 2) μ :=
    ((hSω_lp.add hr_lp).integrable_sq).const_mul _
  have hpt (z : ℝ) : M.f k (θ + ω) z / M.f k θ z =
      1 + (⟪score z, ω⟫ + r ω z) +
        (1 / 4 : ℝ) * (⟪score z, ω⟫ + r ω z) ^ 2 := by
    have hsq := hsqrt ω hθt z
    have h1 : M.f k (θ + ω) z / M.f k θ z =
        (Real.sqrt (M.f k (θ + ω) z) / Real.sqrt (M.f k θ z)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (M.pos_f k (θ + ω) hθt z).le,
        Real.sq_sqrt (M.pos_f k θ hθ z).le]
    rw [h1, hsq]; ring
  have hint_expand : 1 = 1 + (∫ z, ⟪score z, ω⟫ ∂μ + ∫ z, r ω z ∂μ) +
      ∫ z, (1 / 4 : ℝ) * (⟪score z, ω⟫ + r ω z) ^ 2 ∂μ := by
    let g₁ : ℝ → ℝ := fun z ↦ 1 + (⟪score z, ω⟫ + r ω z)
    let g₂ : ℝ → ℝ := fun z ↦ (1 / 4 : ℝ) * (⟪score z, ω⟫ + r ω z) ^ 2
    have hg₁ : Integrable g₁ μ := h1_int.add ((hSω_lp.integrable one_le_two).add hr_int)
    have h1 : ∫ z, M.f k (θ + ω) z / M.f k θ z ∂μ = ∫ z, (g₁ z + g₂ z) ∂μ :=
      integral_congr_ae (.of_forall hpt)
    have h1' : (1 : ℝ) = ∫ z, (g₁ z + g₂ z) ∂μ :=
      (integral_densityRatio_armMeasure_eq_one M k hθ hθt).symm.trans h1
    have hg₁_eq : ∫ z, g₁ z ∂μ = 1 + (∫ z, ⟪score z, ω⟫ ∂μ + ∫ z, r ω z ∂μ) := by
      dsimp only [g₁]
      rw [integral_add (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun z ↦ ⟪score z, ω⟫ + r ω z)
            h1_int ((hSω_lp.integrable one_le_two).add hr_int),
        integral_add (f := fun z ↦ ⟪score z, ω⟫) (g := r ω)
            (hSω_lp.integrable one_le_two) hr_int,
        integral_const, probReal_univ, smul_eq_mul, one_mul]
    calc (1 : ℝ) = ∫ z, (g₁ z + g₂ z) ∂μ := h1'
      _ = ∫ z, g₁ z ∂μ + ∫ z, g₂ z ∂μ := integral_add hg₁ hquad_int
      _ = 1 + (∫ z, ⟪score z, ω⟫ ∂μ + ∫ z, r ω z ∂μ) + ∫ z, g₂ z ∂μ := by rw [hg₁_eq]
  have hSω_eq : ∫ z, ⟪score z, ω⟫ ∂μ = t * a := by
    have hpt' : (fun z ↦ ⟪score z, ω⟫) = fun z ↦ t * ⟪score z, ej⟫ := by
      ext z; simp [ω, inner_smul_right]
    rw [hpt', integral_const_mul]
  have hr_bound : |∫ z, r ω z ∂μ| ≤ t * (ε / 2) := by
    let c : ℝ := t * (ε / 2)
    have hc : 0 < c := by positivity
    have hyoung : ∀ z, |r ω z| ≤ (1 / (2 * c)) * (r ω z) ^ 2 + c / 2 := fun z ↦ by
      have hsq1 : 0 ≤ (r ω z - c) ^ 2 / (2 * c) := by positivity
      have hsq2 : 0 ≤ (r ω z + c) ^ 2 / (2 * c) := by positivity
      have h1 : (r ω z - c) ^ 2 / (2 * c) =
          (1 / (2 * c)) * (r ω z) ^ 2 + c / 2 - r ω z := by field_simp [hc.ne']; ring
      have h2 : (r ω z + c) ^ 2 / (2 * c) =
          (1 / (2 * c)) * (r ω z) ^ 2 + c / 2 + r ω z := by field_simp [hc.ne']; ring
      rw [abs_le]
      constructor <;> linarith
    have hr2_le : ∫ z, (r ω z) ^ 2 ∂μ ≤ c ^ 2 := by
      dsimp only [c] at hr_lt ⊢
      have := (div_lt_iff₀ (sq_pos_of_pos ht)).mp hr_lt
      nlinarith
    have hint_y : Integrable (fun z ↦ (1 / (2 * c)) * (r ω z) ^ 2 + c / 2) μ :=
      (hr_sq_int.const_mul _).add (integrable_const _)
    calc |∫ z, r ω z ∂μ|
        ≤ ∫ z, |r ω z| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ z, ((1 / (2 * c)) * (r ω z) ^ 2 + c / 2) ∂μ :=
          integral_mono hr_int.abs hint_y hyoung
      _ = (1 / (2 * c)) * ∫ z, (r ω z) ^ 2 ∂μ + c / 2 := by
          rw [integral_add (hr_sq_int.const_mul _) (integrable_const _),
            integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
      _ ≤ (1 / (2 * c)) * c ^ 2 + c / 2 := by gcongr
      _ = c := by field_simp [hc.ne']; ring
  have hquad_bound : ∫ z, (1 / 4 : ℝ) * (⟪score z, ω⟫ + r ω z) ^ 2 ∂μ ≤
      (1 / 2 : ℝ) * t ^ 2 * (C + (ε / 2) ^ 2) := by
    have hpt_le : ∀ z, (1 / 4 : ℝ) * (⟪score z, ω⟫ + r ω z) ^ 2 ≤
        (1 / 2 : ℝ) * (t ^ 2 * ⟪score z, ej⟫ ^ 2 + (r ω z) ^ 2) := fun z ↦ by
      have : ⟪score z, ω⟫ = t * ⟪score z, ej⟫ := by simp [ω, inner_smul_right]
      rw [this]
      nlinarith [sq_nonneg (t * ⟪score z, ej⟫ - r ω z)]
    have hrhs_int : Integrable (fun z ↦
        (1 / 2 : ℝ) * (t ^ 2 * ⟪score z, ej⟫ ^ 2 + (r ω z) ^ 2)) μ :=
      (((hS_lp.integrable_sq).const_mul (t ^ 2)).add hr_sq_int).const_mul _
    calc ∫ z, (1 / 4 : ℝ) * (⟪score z, ω⟫ + r ω z) ^ 2 ∂μ
        ≤ ∫ z, (1 / 2 : ℝ) * (t ^ 2 * ⟪score z, ej⟫ ^ 2 + (r ω z) ^ 2) ∂μ :=
          integral_mono hquad_int hrhs_int hpt_le
      _ = (1 / 2 : ℝ) * (t ^ 2 * C + ∫ z, (r ω z) ^ 2 ∂μ) := by
          rw [integral_const_mul, integral_add ((hS_lp.integrable_sq).const_mul _) hr_sq_int,
            integral_const_mul]
      _ ≤ (1 / 2 : ℝ) * t ^ 2 * (C + (ε / 2) ^ 2) := by
          have hr2_le : ∫ z, (r ω z) ^ 2 ∂μ ≤ t ^ 2 * (ε / 2) ^ 2 := by
            have := (div_lt_iff₀ (sq_pos_of_pos ht)).mp hr_lt
            linarith
          nlinarith
  have hquad_nn : 0 ≤ ∫ z, (1 / 4 : ℝ) * (⟪score z, ω⟫ + r ω z) ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ by positivity
  have hta_abs : |t * a| ≤ t * (ε / 2) + (1 / 2 : ℝ) * t ^ 2 * (C + (ε / 2) ^ 2) := by
    have h1 : t * a = -(∫ z, r ω z ∂μ +
        ∫ z, (1 / 4 : ℝ) * (⟪score z, ω⟫ + r ω z) ^ 2 ∂μ) := by linarith
    rw [h1, abs_neg]
    exact (abs_add_le _ _).trans (add_le_add hr_bound (by rwa [abs_of_nonneg hquad_nn]))
  rw [abs_mul, abs_of_pos ht] at hta_abs
  have ha_le : |a| ≤ ε / 2 + (1 / 2 : ℝ) * t * (C + (ε / 2) ^ 2) := by nlinarith
  linarith

/-- **Remark 1 (first part)**: under Assumption 1(a) at $\theta \in M.\Theta$, the score function
$\dot{\ell}_{\theta, k}$ has mean zero under $\mathcal{L}_{\theta, k}$ for every arm $k$. -/
theorem integral_score_eq_zero {K p : ℕ} (M : ArmParamModel K p)
    {θ : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ M.Θ)
    {score : Fin K → ℝ → EuclideanSpace ℝ (Fin p)}
    {r : Fin K → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    (hDQM : IsDifferentiableInQuadraticMean M θ score r) (k : Fin K) :
    ∫ z, score k z ∂armMeasure M k θ = 0 := by
  have : IsProbabilityMeasure (armMeasure M k θ) := isProbabilityMeasure_armMeasure M k hθ
  obtain ⟨_, hr_meas, hscore_lp, _, hsqrt, hr_o⟩ := hDQM k
  have hscore_int : Integrable (score k) (armMeasure M k θ) := hscore_lp.integrable one_le_two
  ext j
  rw [PiLp.zero_apply]
  let ej : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single j 1
  have hej_norm : ‖ej‖ = 1 := by simp [ej]
  have hcoord : (∫ z, score k z ∂armMeasure M k θ) j =
      ∫ z, ⟪score k z, ej⟫ ∂armMeasure M k θ := by
    have hcomp := (innerSL ℝ ej).integral_comp_comm hscore_int
    have h1 : ⟪ej, ∫ z, score k z ∂armMeasure M k θ⟫ =
        (∫ z, score k z ∂armMeasure M k θ) j := by
      simp [ej, EuclideanSpace.inner_single_left]
    rw [← h1]
    calc ⟪ej, ∫ z, score k z ∂armMeasure M k θ⟫
        = ((innerSL ℝ ej) (∫ z, score k z ∂armMeasure M k θ)) := rfl
      _ = ∫ z, (innerSL ℝ ej) (score k z) ∂armMeasure M k θ := hcomp.symm
      _ = ∫ z, ⟪score k z, ej⟫ ∂armMeasure M k θ := by
          congr 1; ext z
          rw [innerSL_apply_apply, real_inner_comm]
  rw [hcoord]
  exact integral_inner_unit_eq_zero_of_dqm M hθ k hr_meas hscore_lp hsqrt hr_o hej_norm

/-- **Remark 1 (second part)**: the $p \times p$ Fisher information matrix
$\boldsymbol{J}_{\theta, k} := \mathbb{E}_\theta[\dot{\ell}_{\theta, k}(Z_k)
\dot{\ell}_{\theta, k}(Z_k)^\top]$. -/
@[expose] noncomputable def fisherInfoMatrix {K p : ℕ} (M : ArmParamModel K p)
    (θ : EuclideanSpace ℝ (Fin p)) (score : Fin K → ℝ → EuclideanSpace ℝ (Fin p))
    (k : Fin K) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun a b ↦ ∫ z, score k z a * score k z b ∂armMeasure M k θ

/-- Entrywise evaluation of `fisherInfoMatrix`. -/
@[simp, grind =]
theorem fisherInfoMatrix_apply {K p : ℕ} (M : ArmParamModel K p)
    (θ : EuclideanSpace ℝ (Fin p)) (score : Fin K → ℝ → EuclideanSpace ℝ (Fin p))
    (k : Fin K) (a b : Fin p) :
    fisherInfoMatrix M θ score k a b = ∫ z, score k z a * score k z b ∂armMeasure M k θ := rfl

/-- `fisherInfoMatrix M θ score k` is symmetric (`IsHermitian`). -/
theorem isHermitian_fisherInfoMatrix {K p : ℕ} (M : ArmParamModel K p)
    (θ : EuclideanSpace ℝ (Fin p)) (score : Fin K → ℝ → EuclideanSpace ℝ (Fin p))
    (k : Fin K) :
    (fisherInfoMatrix M θ score k).IsHermitian := by
  ext a b
  simp [mul_comm]

/-- `fisherInfoMatrix M θ score k` is positive semidefinite under Assumption 1(a). -/
theorem posSemidef_fisherInfoMatrix {K p : ℕ} (M : ArmParamModel K p)
    {θ : EuclideanSpace ℝ (Fin p)} {score : Fin K → ℝ → EuclideanSpace ℝ (Fin p)}
    {r : Fin K → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    (hDQM : IsDifferentiableInQuadraticMean M θ score r) (k : Fin K) :
    (fisherInfoMatrix M θ score k).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_fisherInfoMatrix M θ score k, fun x ↦ ?_⟩
  obtain ⟨_, _, hscore_lp, _, _, _⟩ := hDQM k
  have hcoord_lp (a : Fin p) : MemLp (fun z ↦ score k z a) 2 (armMeasure M k θ) := by
    have hcomp : (fun z ↦ score k z a) = ⇑(innerSL ℝ (EuclideanSpace.single a 1)) ∘ score k := by
      ext z; simp [EuclideanSpace.inner_single_left]
    rw [hcomp]
    exact (innerSL ℝ (EuclideanSpace.single a 1)).comp_memLp' hscore_lp
  have hprod_int (a b : Fin p) :
      Integrable (fun z ↦ score k z a * score k z b) (armMeasure M k θ) :=
    (hcoord_lp a).integrable_mul (hcoord_lp b)
  have hdot : x ⬝ᵥ (fisherInfoMatrix M θ score k).mulVec x =
      ∫ z, (∑ a : Fin p, x a * score k z a) ^ 2 ∂armMeasure M k θ := by
    calc x ⬝ᵥ (fisherInfoMatrix M θ score k).mulVec x
        = ∑ a : Fin p, x a * ∑ b : Fin p,
            (∫ z, score k z a * score k z b ∂armMeasure M k θ) * x b := by
          simp only [dotProduct, Matrix.mulVec, fisherInfoMatrix_apply]
      _ = ∑ a : Fin p, ∑ b : Fin p,
            ∫ z, x a * x b * (score k z a * score k z b) ∂armMeasure M k θ := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [show x a * ((∫ z, score k z a * score k z b ∂armMeasure M k θ) * x b) =
            (x a * x b) * ∫ z, score k z a * score k z b ∂armMeasure M k θ by ring,
            ← integral_const_mul]
      _ = ∑ a : Fin p, ∫ z, (∑ b : Fin p, x a * x b * (score k z a * score k z b))
            ∂armMeasure M k θ :=
          Finset.sum_congr rfl fun a _ ↦
            (integral_finsetSum _ fun b _ ↦ (hprod_int a b).const_mul _).symm
      _ = ∫ z, (∑ a : Fin p, ∑ b : Fin p, x a * x b * (score k z a * score k z b))
            ∂armMeasure M k θ :=
          (integral_finsetSum _ fun a _ ↦
            integrable_finsetSum _ fun b _ ↦ (hprod_int a b).const_mul _).symm
      _ = ∫ z, (∑ a : Fin p, x a * score k z a) ^ 2 ∂armMeasure M k θ := by
          congr 1; ext z
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ by ring
  rw [star_trivial, hdot]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Diagonal entries of `fisherInfoMatrix` are nonnegative. -/
theorem fisherInfoMatrix_diag_nonneg {K p : ℕ} (M : ArmParamModel K p)
    (θ : EuclideanSpace ℝ (Fin p)) (score : Fin K → ℝ → EuclideanSpace ℝ (Fin p))
    (k : Fin K) (j : Fin p) :
    0 ≤ fisherInfoMatrix M θ score k j j :=
  integral_nonneg fun _ ↦ mul_self_nonneg _

/-- **Assumption 1(b)** (`\label{assm:DQM}`): in a neighborhood of $\theta$,
$f_k(\cdot \mid \vartheta)$ depends only on coordinates $j$ whose score
$\dot{\ell}_{\theta, k}(\cdot)_j$ is not $\mathcal{L}_{\theta, k}$-almost surely zero. -/
@[expose] def HasZeroScoreInvariance {K p : ℕ} (M : ArmParamModel K p)
    (θ : EuclideanSpace ℝ (Fin p)) (score : Fin K → ℝ → EuclideanSpace ℝ (Fin p)) : Prop :=
  ∀ k : Fin K, ∃ ε > 0, ∀ ϑ₁ ∈ M.Θ, ∀ ϑ₂ ∈ M.Θ, ‖ϑ₁ - θ‖ < ε → ‖ϑ₂ - θ‖ < ε →
    (∀ j : Fin p, (∀ᵐ z ∂armMeasure M k θ, score k z j = 0) ∨ ϑ₁ j = ϑ₂ j) →
    M.f k ϑ₁ = M.f k ϑ₂

/-- **Assumption 1(c)** (`\label{assm:DQM}`): arm $k^*$ is the unique optimal arm at parameter
$\theta \in M.\Theta$, i.e. $\mu_{k^*}(\theta) > \mu_k(\theta)$ for all $k \neq k^*$. -/
@[expose] def HasUniqueOptimalArm {K p : ℕ} (M : ArmParamModel K p)
    (θ : EuclideanSpace ℝ (Fin p)) (kStar : Fin K) : Prop :=
  (∀ k : Fin K, Integrable (fun z : ℝ ↦ z) (armMeasure M k θ)) ∧
  ∀ k : Fin K, k ≠ kStar →
    ∫ z : ℝ, z ∂armMeasure M k θ < ∫ z : ℝ, z ∂armMeasure M kStar θ

end ParametricArms

/-! ### 2. Sequential Bandit Experiment and Assumption 2 (`assm:sampling_scheme`) -/

section BanditProcess

/-- A **sequential adaptive bandit policy** for $K$ arms (`\label{assm:sampling_scheme}`(a)):
at round $0$, it selects an initial arm distribution $\pi_0$ on $\mathrm{Fin}\,K$, and at each
round $n + 1$, it selects a Markov kernel $\pi_{n+1}$ from the observed history
$((A_0, Y_0), \dots, (A_n, Y_n))$ to $\mathrm{Fin}\,K$, depending **only** on past actions and
rewards (and not on the unknown parameter $\vartheta$). -/
structure BanditPolicy (K : ℕ) where
  /-- Initial arm sampling distribution at step $0$. -/
  initDist : Measure (Fin K)
  /-- `initDist` is a probability measure. -/
  isProbabilityMeasure_initDist : IsProbabilityMeasure initDist
  /-- Conditional arm sampling kernel at step $n + 1$ given history up to step $n$. -/
  stepKernel : (n : ℕ) → Kernel (Π _ : Finset.Iic n, Fin K × ℝ) (Fin K)
  /-- Each `stepKernel n` is a Markov kernel. -/
  isMarkovKernel_stepKernel : ∀ n, IsMarkovKernel (stepKernel n)

attribute [scoped instance] BanditPolicy.isProbabilityMeasure_initDist
  BanditPolicy.isMarkovKernel_stepKernel

/-- One-step arm-to-`(action, reward)` Markov kernel under parameter $\vartheta$. -/
@[expose] noncomputable def armStepKernel {K p : ℕ} (M : ArmParamModel K p)
    (ϑ : EuclideanSpace ℝ (Fin p)) : Kernel (Fin K) (Fin K × ℝ) where
  toFun k := (armMeasure M k ϑ).map (fun y ↦ (k, y))
  measurable' := Measurable.of_discrete

/-- Definitional unfolding of `armStepKernel`. -/
theorem armStepKernel_def {K p : ℕ} (M : ArmParamModel K p)
    (ϑ : EuclideanSpace ℝ (Fin p)) (k : Fin K) :
    armStepKernel M ϑ k = (armMeasure M k ϑ).map (fun y ↦ (k, y)) := rfl

theorem isMarkovKernel_armStepKernel {K p : ℕ} (M : ArmParamModel K p)
    (ϑ : EuclideanSpace ℝ (Fin p)) (hϑ : ϑ ∈ M.Θ) :
    IsMarkovKernel (armStepKernel M ϑ) := by
  constructor
  intro k
  dsimp [armStepKernel]
  exact (Measure.isProbabilityMeasure_map_iff
    measurable_prodMk_left.aemeasurable).mpr
    (isProbabilityMeasure_armMeasure M k hϑ)

/-- One-step joint `(action, reward)` distribution at step $0$ under parameter $\vartheta$. -/
@[expose] noncomputable def banditInitMeasure {K p : ℕ} (M : ArmParamModel K p) (π : BanditPolicy K)
    (ϑ : EuclideanSpace ℝ (Fin p)) : Measure (Fin K × ℝ) :=
  (armStepKernel M ϑ) ∘ₘ π.initDist

/-- Definitional unfolding of `banditInitMeasure`. -/
theorem banditInitMeasure_def {K p : ℕ} (M : ArmParamModel K p) (π : BanditPolicy K)
    (ϑ : EuclideanSpace ℝ (Fin p)) :
    banditInitMeasure M π ϑ = (armStepKernel M ϑ) ∘ₘ π.initDist := rfl

/-- One-step joint `(action, reward)` transition kernel at step $n + 1$ under parameter
$\vartheta$. -/
@[expose] noncomputable def banditStepKernel {K p : ℕ} (M : ArmParamModel K p) (π : BanditPolicy K)
    (ϑ : EuclideanSpace ℝ (Fin p)) (n : ℕ) :
    Kernel (Π _ : Finset.Iic n, Fin K × ℝ) (Fin K × ℝ) :=
  (armStepKernel M ϑ) ∘ₖ (π.stepKernel n)

/-- Definitional unfolding of `banditStepKernel`. -/
theorem banditStepKernel_def {K p : ℕ} (M : ArmParamModel K p) (π : BanditPolicy K)
    (ϑ : EuclideanSpace ℝ (Fin p)) (n : ℕ) :
    banditStepKernel M π ϑ n = (armStepKernel M ϑ) ∘ₖ (π.stepKernel n) := rfl

theorem isProbabilityMeasure_banditInitMeasure {K p : ℕ} (M : ArmParamModel K p)
    (π : BanditPolicy K) {ϑ : EuclideanSpace ℝ (Fin p)} (hϑ : ϑ ∈ M.Θ) :
    IsProbabilityMeasure (banditInitMeasure M π ϑ) := by
  have hmk : IsMarkovKernel (armStepKernel M ϑ) := isMarkovKernel_armStepKernel M ϑ hϑ
  constructor
  rw [banditInitMeasure,
    Measure.bind_apply (MeasurableSet.univ : MeasurableSet (Set.univ : Set (Fin K × ℝ)))
      (armStepKernel M ϑ).measurable.aemeasurable]
  simp [fun k ↦ (hmk.isProbabilityMeasure k).measure_univ]

theorem isMarkovKernel_banditStepKernel {K p : ℕ} (M : ArmParamModel K p)
    (π : BanditPolicy K) {ϑ : EuclideanSpace ℝ (Fin p)} (hϑ : ϑ ∈ M.Θ) (n : ℕ) :
    IsMarkovKernel (banditStepKernel M π ϑ n) := by
  have : IsMarkovKernel (armStepKernel M ϑ) := isMarkovKernel_armStepKernel M ϑ hϑ
  dsimp [banditStepKernel]
  infer_instance

/-- The infinite-horizon bandit trajectory probability measure $\mathrm{P}_\vartheta$ on
$\Omega_\infty = \mathbb{N} \to \mathrm{Fin}\,K \times \mathbb{R}$ constructed via Ionescu–Tulcea
(`ProbabilityTheory.Kernel.trajMeasure`). -/
@[expose] noncomputable def banditInfiniteMeasure {K p : ℕ} (M : ArmParamModel K p)
    (π : BanditPolicy K) {ϑ : EuclideanSpace ℝ (Fin p)} (hϑ : ϑ ∈ M.Θ) :
    Measure (ℕ → Fin K × ℝ) :=
  have : IsProbabilityMeasure (banditInitMeasure M π ϑ) :=
    isProbabilityMeasure_banditInitMeasure M π hϑ
  have : ∀ n, IsMarkovKernel (banditStepKernel M π ϑ n) :=
    fun n ↦ isMarkovKernel_banditStepKernel M π hϑ n
  Kernel.trajMeasure (banditInitMeasure M π ϑ) (banditStepKernel M π ϑ)

/-- Definitional unfolding of `banditInfiniteMeasure`. -/
theorem banditInfiniteMeasure_def {K p : ℕ} (M : ArmParamModel K p)
    (π : BanditPolicy K) {ϑ : EuclideanSpace ℝ (Fin p)} (hϑ : ϑ ∈ M.Θ) :
    banditInfiniteMeasure M π hϑ =
      (have : IsProbabilityMeasure (banditInitMeasure M π ϑ) :=
        isProbabilityMeasure_banditInitMeasure M π hϑ
      have : ∀ n, IsMarkovKernel (banditStepKernel M π ϑ n) :=
        fun n ↦ isMarkovKernel_banditStepKernel M π hϑ n
      Kernel.trajMeasure (banditInitMeasure M π ϑ) (banditStepKernel M π ϑ) :
        Measure (ℕ → Fin K × ℝ)) := rfl

theorem isProbabilityMeasure_banditInfiniteMeasure {K p : ℕ} (M : ArmParamModel K p)
    (π : BanditPolicy K) {ϑ : EuclideanSpace ℝ (Fin p)} (hϑ : ϑ ∈ M.Θ) :
    IsProbabilityMeasure (banditInfiniteMeasure M π hϑ) := by
  have : IsProbabilityMeasure (banditInitMeasure M π ϑ) :=
    isProbabilityMeasure_banditInitMeasure M π hϑ
  have : ∀ n, IsMarkovKernel (banditStepKernel M π ϑ n) :=
    fun n ↦ isMarkovKernel_banditStepKernel M π hϑ n
  dsimp [banditInfiniteMeasure]
  infer_instance

/-- The finite-horizon $T$-step bandit trajectory law $\mathrm{P}^{(T)}_\vartheta$ on
$\Omega^{(T)} = \mathrm{Fin}\,T \to \mathrm{Fin}\,K \times \mathbb{R}$, obtained by restricting
`banditInfiniteMeasure` to the first $T$ rounds. -/
@[expose] noncomputable def banditPathMeasure {K p : ℕ} (M : ArmParamModel K p) (π : BanditPolicy K)
    {ϑ : EuclideanSpace ℝ (Fin p)} (hϑ : ϑ ∈ M.Θ) (T : ℕ) :
    Measure (Fin T → Fin K × ℝ) :=
  (banditInfiniteMeasure M π hϑ).map (fun ω (t : Fin T) ↦ ω t.1)

/-- Definitional unfolding of `banditPathMeasure`. -/
theorem banditPathMeasure_def {K p : ℕ} (M : ArmParamModel K p) (π : BanditPolicy K)
    {ϑ : EuclideanSpace ℝ (Fin p)} (hϑ : ϑ ∈ M.Θ) (T : ℕ) :
    banditPathMeasure M π hϑ T =
      (banditInfiniteMeasure M π hϑ).map (fun ω (t : Fin T) ↦ ω t.1) := rfl

theorem isProbabilityMeasure_banditPathMeasure {K p : ℕ} (M : ArmParamModel K p)
    (π : BanditPolicy K) {ϑ : EuclideanSpace ℝ (Fin p)} (hϑ : ϑ ∈ M.Θ) (T : ℕ) :
    IsProbabilityMeasure (banditPathMeasure M π hϑ T) := by
  have : IsProbabilityMeasure (banditInfiniteMeasure M π hϑ) :=
    isProbabilityMeasure_banditInfiniteMeasure M π hϑ
  have hmeas : Measurable (fun (ω : ℕ → Fin K × ℝ) (t : Fin T) ↦ ω t.1) :=
    measurable_pi_iff.mpr fun t ↦ measurable_pi_apply t.1
  dsimp [banditPathMeasure]
  exact (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance

scoped instance instIsProbabilityMeasureBanditPathMeasure {K p : ℕ} (M : ArmParamModel K p)
    (π : BanditPolicy K) {ϑ : EuclideanSpace ℝ (Fin p)} (hϑ : ϑ ∈ M.Θ) (T : ℕ) :
    IsProbabilityMeasure (banditPathMeasure M π hϑ T) :=
  isProbabilityMeasure_banditPathMeasure M π hϑ T

/-- Action $A_t(\omega) \in \mathrm{Fin}\,K$ selected at round $t < T$ on $\Omega^{(T)}$. -/
@[expose] def pathArm {K T : ℕ} (t : Fin T) (ω : Fin T → Fin K × ℝ) : Fin K := (ω t).1

/-- Definitional unfolding of `pathArm`. -/
theorem pathArm_def {K T : ℕ} (t : Fin T) (ω : Fin T → Fin K × ℝ) :
    pathArm t ω = (ω t).1 := rfl

/-- Realized reward $Y_t(\omega) \in \mathbb{R}$ observed at round $t < T$ on $\Omega^{(T)}$. -/
@[expose] def pathReward {K T : ℕ} (t : Fin T) (ω : Fin T → Fin K × ℝ) : ℝ := (ω t).2

/-- Definitional unfolding of `pathReward`. -/
theorem pathReward_def {K T : ℕ} (t : Fin T) (ω : Fin T → Fin K × ℝ) :
    pathReward t ω = (ω t).2 := rfl

/-- Arm-$k$ pull count $D_{k, T}(\omega) = \sum_{s < T} \mathbf{1}_{\{A_s(\omega) = k\}}$ on
infinite trajectories $\omega : \mathbb{N} \to \mathrm{Fin}\,K \times \mathbb{R}$. -/
@[expose] def infPullCount {K : ℕ} (k : Fin K) (T : ℕ) (ω : ℕ → Fin K × ℝ) : ℕ :=
  ((Finset.range T).filter fun s ↦ (ω s).1 = k).card

/-- Definitional unfolding of `infPullCount`. -/
theorem infPullCount_def {K : ℕ} (k : Fin K) (T : ℕ) (ω : ℕ → Fin K × ℝ) :
    infPullCount k T ω = ((Finset.range T).filter fun s ↦ (ω s).1 = k).card := rfl

/-- Arm-$k$ pull count
$D_{k, T}(\omega) = \sum_{s : \mathrm{Fin}\,T} \mathbf{1}_{\{A_s(\omega) = k\}}$
on finite-horizon trajectories $\omega : \mathrm{Fin}\,T \to \mathrm{Fin}\,K \times \mathbb{R}$. -/
@[expose] def pathPullCount {K T : ℕ} (k : Fin K) (ω : Fin T → Fin K × ℝ) : ℕ :=
  (Finset.univ.filter fun s : Fin T ↦ pathArm s ω = k).card

/-- Definitional unfolding of `pathPullCount`. -/
theorem pathPullCount_def {K T : ℕ} (k : Fin K) (ω : Fin T → Fin K × ℝ) :
    pathPullCount k ω = (Finset.univ.filter fun s : Fin T ↦ pathArm s ω = k).card := rfl

/-- The sum of pull counts across all $K$ arms equals the horizon $T$. -/
theorem sum_infPullCount_eq {K : ℕ} (T : ℕ) (ω : ℕ → Fin K × ℝ) :
    ∑ k : Fin K, infPullCount k T ω = T := by
  classical
  simp only [infPullCount, Finset.card_filter]
  rw [Finset.sum_comm]
  simp

/-- The sum of path pull counts across all $K$ arms equals $T$. -/
theorem sum_pathPullCount_eq {K T : ℕ} (ω : Fin T → Fin K × ℝ) :
    ∑ k : Fin K, pathPullCount k ω = T := by
  classical
  simp only [pathPullCount, Finset.card_filter]
  rw [Finset.sum_comm]
  simp

/-- Asymptotic sampling rate regime in Assumption 2 (`\label{assm:sampling_scheme}`):
either logarithmic exploration (`(b)`, $D_{k,T} / \log T \to C_k(\theta) \in (0, \infty)$ for
$k \neq k^*$) or linear allocation (`(b*)`, $D_{k,T} / T \to C_k(\theta) \in (0, 1)$ for all
$k$). -/
inductive SamplingRegime : Type
  | logarithmic : SamplingRegime
  | linear : SamplingRegime
  deriving DecidableEq, Repr

/-- **Assumption 2(b) and 2($b^*$)** (`\label{assm:sampling_scheme}`): almost-sure convergence
of normalized arm pull counts under $\mathrm{P}_\theta$. In the `.logarithmic` regime, $C_{k^*} = 1$
and $D_{k,T} / \log T \to C_k \in (0, \infty)$ a.s. for $k \neq k^*$; in the `.linear` regime,
$D_{k,T} / T \to C_k \in (0, 1)$ a.s. for all $k$. -/
@[expose] def IsValidSamplingScheme {K p : ℕ} (M : ArmParamModel K p) (π : BanditPolicy K)
    {θ : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ M.Θ) (kStar : Fin K)
    (regime : SamplingRegime) (C : Fin K → ℝ) : Prop :=
  match regime with
  | .logarithmic =>
    C kStar = 1 ∧
    ∀ k : Fin K, k ≠ kStar →
      0 < C k ∧
      ∀ᵐ ω ∂banditInfiniteMeasure M π hθ,
        Tendsto (fun T : ℕ ↦ (infPullCount k T ω : ℝ) / Real.log (T : ℝ)) atTop (𝓝 (C k))
  | .linear =>
    ∀ k : Fin K,
      0 < C k ∧ C k < 1 ∧
      ∀ᵐ ω ∂banditInfiniteMeasure M π hθ,
        Tendsto (fun T : ℕ ↦ (infPullCount k T ω : ℝ) / (T : ℝ)) atTop (𝓝 (C k))

private lemma tendsto_finset_sum_zero {α : Type*} (s : Finset α) (f : α → ℕ → ℝ)
    (hf : ∀ a ∈ s, Tendsto (f a) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ a ∈ s, f a n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa only [add_zero] using (hf a (Finset.mem_insert_self a t)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- **Remark 2** (`\label{remark:convergent_algorithms}`): in the logarithmic sampling regime,
the optimal arm's pull fraction $D_{k^*, T} / T$ converges almost surely to $C_{k^*} = 1$. -/
theorem ae_tendsto_pullCount_optArm_div {K p : ℕ} (M : ArmParamModel K p) (π : BanditPolicy K)
    {θ : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ M.Θ) (kStar : Fin K) {C : Fin K → ℝ}
    (hS : IsValidSamplingScheme M π hθ kStar .logarithmic C) :
    ∀ᵐ ω ∂banditInfiniteMeasure M π hθ,
      Tendsto (fun T : ℕ ↦ (infPullCount kStar T ω : ℝ) / (T : ℝ)) atTop (𝓝 (C kStar)) := by
  obtain ⟨hCkStar, hsub⟩ := hS
  have hall : ∀ᵐ ω ∂banditInfiniteMeasure M π hθ, ∀ k : Fin K, k ≠ kStar →
      Tendsto (fun T : ℕ ↦ (infPullCount k T ω : ℝ) / Real.log (T : ℝ)) atTop (𝓝 (C k)) := by
    rw [ae_all_iff]
    intro k
    by_cases hk : k = kStar
    · exact .of_forall fun _ hne ↦ absurd hk hne
    · exact (hsub k hk).2.mono fun _ hω _ ↦ hω
  have hlog_div : Tendsto (fun T : ℕ ↦ Real.log (T : ℝ) / (T : ℝ)) atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by simpa using h1
    exact h2.comp tendsto_natCast_atTop_atTop
  filter_upwards [hall] with ω hω
  rw [hCkStar]
  have hsub_div (k : Fin K) (hk : k ≠ kStar) :
      Tendsto (fun T : ℕ ↦ (infPullCount k T ω : ℝ) / (T : ℝ)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun T : ℕ ↦
        ((infPullCount k T ω : ℝ) / Real.log (T : ℝ)) * (Real.log (T : ℝ) / (T : ℝ)))
        atTop (𝓝 (C k * 0)) := (hω k hk).mul hlog_div
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with T hT
    have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
    have hlog_ne : Real.log (T : ℝ) ≠ 0 := by
      have : (1 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 1 < T)
      exact (Real.log_pos this).ne'
    field_simp [hlog_ne, hT_pos.ne']
  have hsum_sub : Tendsto (fun T : ℕ ↦
      ∑ k ∈ Finset.univ.erase kStar, (infPullCount k T ω : ℝ) / (T : ℝ)) atTop (𝓝 0) :=
    tendsto_finset_sum_zero (Finset.univ.erase kStar) _
      fun k hk ↦ hsub_div k (Finset.ne_of_mem_erase hk)
  have h1_sub := tendsto_const_nhds (x := (1 : ℝ)).sub hsum_sub
  rw [sub_zero] at h1_sub
  refine h1_sub.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_eq : (infPullCount kStar T ω : ℝ) +
      ∑ k ∈ Finset.univ.erase kStar, (infPullCount k T ω : ℝ) = (T : ℝ) := by
    have hnat : infPullCount kStar T ω +
        ∑ k ∈ Finset.univ.erase kStar, infPullCount k T ω = T := by
      rw [Finset.add_sum_erase (s := Finset.univ)
        (f := fun k : Fin K ↦ infPullCount k T ω) (Finset.mem_univ kStar),
        sum_infPullCount_eq]
    exact_mod_cast hnat
  rw [← Finset.sum_div, one_sub_div hT_ne]
  congr 1
  linarith

end BanditProcess

end Papers.arxiv_2512_12192
