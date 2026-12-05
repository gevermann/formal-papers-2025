module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Engels, Ivo Adan, Onno Boxma, Jacques
   Resing, "Polling on a circle with non-uniform batch arrivals", arXiv:2503.04448v1,
   https://arxiv.org/abs/2503.04448v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_04448.BatchLocation
public import Papers.arxiv_2503_04448.CycleRenewal
public import Papers.arxiv_2503_04448.GloballyGatedCycle

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.CompletelyMonotone.Laplace.Convolution
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Probability.Moments.ConvolutionPower
import Papers.arxiv_2503_04448.CircleTransforms

/-!
# Globally Gated Time to Delivery and Batch Sojourn Time

Stationary size-biased and age–residual cycle specializations, exact probability laws,
Laplace–Stieltjes transforms, means, spatial-invariance properties, and comparison identities for
the time to delivery $D$ and batch sojourn time $S^B$ under the globally gated service discipline
(`arXiv:2503.04448`, Section 3).

## Main declarations

* `Papers.«arxiv-2503.04448».PollingCircle.sizeBiasedCycleLaw`, `ggAgeResidualLaw`,
  `meanSizeBiasedCycle`, `meanResidualCycle`, `meanAgeCycle`.
* `Papers.«arxiv-2503.04448».PollingCircle.integral_exp_neg_ggAgeResidualLaw`,
  `laplaceTransform_sizeBiasedCycleLaw_eq_neg_derivWithin`,
  `laplaceTransform_sizeBiasedCycleLaw_eq_neg_deriv`, `meanSizeBiasedCycle_eq`,
  `meanResidualCycle_eq`, `meanAgeCycle_eq`.
* `Papers.«arxiv-2503.04448».PollingCircle.ggCycleLST_congr_of_params`,
  `cycleLaw_congr_of_params`, `sizeBiasedCycleLaw_congr_of_params`,
  `ggAgeResidualLaw_congr_of_params`.
* `Papers.«arxiv-2503.04448».PollingCircle.ggDeliveryLaw`, `laplaceTransform_ggDeliveryLaw`,
  `meanGGDelivery`, `meanGGDelivery_eq_first`, `meanGGDelivery_eq`,
  `ggDeliveryLaw_congr_of_params`, `meanGGDelivery_congr_of_params`.
* `Papers.«arxiv-2503.04448».PollingCircle.ggBatchSojournCondLaw`,
  `laplaceTransform_ggBatchSojournCondLaw`, `ggBatchSojournLaw`,
  `laplaceTransform_ggBatchSojournLaw`, `meanGGBatchSojourn`, `meanGGBatchSojourn_eq`,
  `meanGGBatchSojourn_sub_of_params`, `le_meanGGBatchSojourn`,
  `meanGGDelivery_sub_meanGGBatchSojourn`.

## Source correspondence

* Section 3 (`main.tex`, lines 134–147): stationary age–residual
  cycle transform `\eqref{ref3}`, size-biased cycle transform $-\phi_C'(\omega)/\mathbb{E}[C]$,
  cycle-moment relations, and independence of $C, C^*, C_R, C_P$ from $\pi$.
* Section 3, Time to delivery (`main.tex`, lines 152–197): distributional representation
  `\eqref{eq:GG_distD}`, Theorem 1 (`\eqref{eq:GG_LSTD}`), Corollary 1 (`\ref{cor:GGED}`), and
  Remark 1 (`\ref{rem:GG_ED}`).
* Section 3, Batch sojourn time (`main.tex`, lines 199–275): conditional distributional
  representation `\eqref{eq:GG_distS}`, conditional LST (lines 228–232), Theorem 2
  (`\eqref{eq:GG_LSTS}`), Corollary 2 (`\ref{cor:GGSB}`), Remark 2 (lines 263–265), and
  Remark 3 (`\ref{rem:GG_SB}`).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2503_04448

namespace PollingCircle

/-! ### Stationary Cycle Renewal Specializations -/

/-- Stationary size-biased cycle-length law $C^*$ under the globally gated discipline. -/
def sizeBiasedCycleLaw (pc : PollingCircle) : Measure ℝ≥0 := sizeBiasedLaw pc.cycleLaw

/-- Definitional formula for `PollingCircle.sizeBiasedCycleLaw`. -/
theorem sizeBiasedCycleLaw_def (pc : PollingCircle) :
    pc.sizeBiasedCycleLaw = sizeBiasedLaw pc.cycleLaw := (rfl)

/-- `pc.sizeBiasedCycleLaw` is a probability measure. -/
instance instIsProbabilityMeasureSizeBiasedCycleLaw (pc : PollingCircle) :
    IsProbabilityMeasure pc.sizeBiasedCycleLaw :=
  isProbabilityMeasure_sizeBiasedLaw pc.integrable_coe_cycleLaw
    (pc.meanCycle_def ▸ pc.meanCycle_pos)

/-- First-moment integrability under `pc.sizeBiasedCycleLaw`. -/
lemma integrable_coe_sizeBiasedCycleLaw (pc : PollingCircle) :
    Integrable (fun c : ℝ≥0 ↦ (c : ℝ)) pc.sizeBiasedCycleLaw :=
  integrable_coe_sizeBiasedLaw pc.integrable_sq_coe_cycleLaw

/-- Joint stationary law of the cycle age $C_P$ and residual cycle time $C_R$ under the globally
gated discipline. -/
def ggAgeResidualLaw (pc : PollingCircle) : Measure (ℝ≥0 × ℝ≥0) := jointAgeResidualLaw pc.cycleLaw

/-- Definitional formula for `PollingCircle.ggAgeResidualLaw`. -/
theorem ggAgeResidualLaw_def (pc : PollingCircle) :
    pc.ggAgeResidualLaw = jointAgeResidualLaw pc.cycleLaw := (rfl)

/-- `pc.ggAgeResidualLaw` is a probability measure on `ℝ≥0 × ℝ≥0`. -/
instance instIsProbabilityMeasureGGAgeResidualLaw (pc : PollingCircle) :
    IsProbabilityMeasure pc.ggAgeResidualLaw :=
  isProbabilityMeasure_jointAgeResidualLaw pc.integrable_coe_cycleLaw
    (pc.meanCycle_def ▸ pc.meanCycle_pos)

/-- Total cycle length $C_P + C_R$ under `pc.ggAgeResidualLaw` has law `pc.sizeBiasedCycleLaw`. -/
theorem ggAgeResidualLaw_map_add (pc : PollingCircle) :
    pc.ggAgeResidualLaw.map (fun p : ℝ≥0 × ℝ≥0 ↦ p.1 + p.2) = pc.sizeBiasedCycleLaw :=
  jointAgeResidualLaw_map_add pc.cycleLaw

/-- Exchangeability $(C_P, C_R) \overset{d}{=} (C_R, C_P)$ under `pc.ggAgeResidualLaw`. -/
theorem ggAgeResidualLaw_map_swap (pc : PollingCircle) :
    pc.ggAgeResidualLaw.map Prod.swap = pc.ggAgeResidualLaw :=
  jointAgeResidualLaw_map_swap pc.cycleLaw

/-- The residual cycle-time marginal $C_R$ equals `pc.cycleLaw.equilibriumExcessLaw`. -/
theorem ggAgeResidualLaw_map_snd_coe (pc : PollingCircle) :
    pc.ggAgeResidualLaw.map (fun p : ℝ≥0 × ℝ≥0 ↦ (p.2 : ℝ)) = pc.cycleLaw.equilibriumExcessLaw :=
  jointAgeResidualLaw_map_snd_coe pc.cycleLaw

/-- The cycle-age marginal $C_P$ equals `pc.cycleLaw.equilibriumExcessLaw`. -/
theorem ggAgeResidualLaw_map_fst_coe (pc : PollingCircle) :
    pc.ggAgeResidualLaw.map (fun p : ℝ≥0 × ℝ≥0 ↦ (p.1 : ℝ)) = pc.cycleLaw.equilibriumExcessLaw :=
  jointAgeResidualLaw_map_fst_coe pc.cycleLaw

/-- Integrability of the age coordinate `(p.1 : ℝ)` under `pc.ggAgeResidualLaw`. -/
lemma integrable_fst_coe_ggAgeResidualLaw (pc : PollingCircle) :
    Integrable (fun p : ℝ≥0 × ℝ≥0 ↦ (p.1 : ℝ)) pc.ggAgeResidualLaw :=
  integrable_fst_coe_jointAgeResidualLaw pc.integrable_sq_coe_cycleLaw

/-- Integrability of the residual coordinate `(p.2 : ℝ)` under `pc.ggAgeResidualLaw`. -/
lemma integrable_snd_coe_ggAgeResidualLaw (pc : PollingCircle) :
    Integrable (fun p : ℝ≥0 × ℝ≥0 ↦ (p.2 : ℝ)) pc.ggAgeResidualLaw :=
  integrable_snd_coe_jointAgeResidualLaw pc.integrable_sq_coe_cycleLaw

/-- Mean size-biased cycle length $\mathbb{E}[C^*]$. -/
def meanSizeBiasedCycle (pc : PollingCircle) : ℝ := ∫ c : ℝ≥0, (c : ℝ) ∂pc.sizeBiasedCycleLaw

/-- Definitional formula for `PollingCircle.meanSizeBiasedCycle`. -/
theorem meanSizeBiasedCycle_def (pc : PollingCircle) :
    pc.meanSizeBiasedCycle = ∫ c : ℝ≥0, (c : ℝ) ∂pc.sizeBiasedCycleLaw := (rfl)

/-- Mean residual cycle time $\mathbb{E}[C_R]$ under the globally gated discipline. -/
def meanResidualCycle (pc : PollingCircle) : ℝ := ∫ p : ℝ≥0 × ℝ≥0, (p.2 : ℝ) ∂pc.ggAgeResidualLaw

/-- Definitional formula for `PollingCircle.meanResidualCycle`. -/
theorem meanResidualCycle_def (pc : PollingCircle) :
    pc.meanResidualCycle = ∫ p : ℝ≥0 × ℝ≥0, (p.2 : ℝ) ∂pc.ggAgeResidualLaw := (rfl)

/-- Mean cycle age $\mathbb{E}[C_P]$ under the globally gated discipline. -/
def meanAgeCycle (pc : PollingCircle) : ℝ := ∫ p : ℝ≥0 × ℝ≥0, (p.1 : ℝ) ∂pc.ggAgeResidualLaw

/-- Definitional formula for `PollingCircle.meanAgeCycle`. -/
theorem meanAgeCycle_def (pc : PollingCircle) :
    pc.meanAgeCycle = ∫ p : ℝ≥0 × ℝ≥0, (p.1 : ℝ) ∂pc.ggAgeResidualLaw := (rfl)

/-- Joint Laplace–Stieltjes transform of $(C_P, C_R)$ for $\omega_P, \omega_R \ge 0$ with
$\omega_P \ne \omega_R$. -/
theorem integral_exp_neg_ggAgeResidualLaw (pc : PollingCircle) {ωP ωR : ℝ}
    (hωP : 0 ≤ ωP) (hωR : 0 ≤ ωR) (hω : ωP ≠ ωR) :
    ∫ p : ℝ≥0 × ℝ≥0, Real.exp (-(ωP * (p.1 : ℝ) + ωR * (p.2 : ℝ))) ∂pc.ggAgeResidualLaw =
      pc.meanCycle⁻¹ * (ωP - ωR)⁻¹ * (pc.ggCycleLST ωR - pc.ggCycleLST ωP) := by
  rw [ggAgeResidualLaw_def, integral_exp_neg_jointAgeResidualLaw hωP hωR hω,
    ← meanCycle_def, pc.laplaceTransform_cycleLaw hωR, pc.laplaceTransform_cycleLaw hωP]

/-- Diagonal Laplace–Stieltjes identity $\mathbb{E}[\exp(-\omega (C_P + C_R))] =
\mathbb{E}[\exp(-\omega C^*)]$. -/
theorem integral_exp_neg_diag_ggAgeResidualLaw (pc : PollingCircle) (ω : ℝ) :
    ∫ p : ℝ≥0 × ℝ≥0, Real.exp (-(ω * ((p.1 : ℝ) + (p.2 : ℝ)))) ∂pc.ggAgeResidualLaw =
      TauCeti.laplaceTransform pc.sizeBiasedCycleLaw ω :=
  integral_exp_neg_diag_jointAgeResidualLaw pc.cycleLaw ω

/-- Laplace–Stieltjes transform of $C^*$ on `[0, ∞)` via the right-derivative `derivWithin`. -/
theorem laplaceTransform_sizeBiasedCycleLaw_eq_neg_derivWithin (pc : PollingCircle) {ω : ℝ}
    (hω : 0 ≤ ω) :
    TauCeti.laplaceTransform pc.sizeBiasedCycleLaw ω =
      - derivWithin pc.ggCycleLST (Set.Ici 0) ω / pc.meanCycle := by
  rw [sizeBiasedCycleLaw_def, laplaceTransform_sizeBiasedLaw,
    (pc.hasDerivWithinAt_ggCycleLST_Ici hω).derivWithin (uniqueDiffOn_Ici 0 ω hω),
    neg_neg, ← meanCycle_def]

/-- Laplace–Stieltjes transform of $C^*$ on `(0, ∞)` as $-\phi_C'(\omega) / \mathbb{E}[C]$. -/
theorem laplaceTransform_sizeBiasedCycleLaw_eq_neg_deriv (pc : PollingCircle) {ω : ℝ}
    (hω : 0 < ω) :
    TauCeti.laplaceTransform pc.sizeBiasedCycleLaw ω =
      - deriv pc.ggCycleLST ω / pc.meanCycle := by
  rw [sizeBiasedCycleLaw_def, laplaceTransform_sizeBiasedLaw,
    (pc.hasDerivAt_ggCycleLST hω).deriv, neg_neg, ← meanCycle_def]

/-- Exact mean size-biased cycle length $\mathbb{E}[C^*] = \mathbb{E}[C^2] / \mathbb{E}[C]$. -/
theorem meanSizeBiasedCycle_eq (pc : PollingCircle) :
    pc.meanSizeBiasedCycle = pc.secondCycle / pc.meanCycle := by
  rw [meanSizeBiasedCycle_def, sizeBiasedCycleLaw_def, integral_coe_sizeBiasedLaw,
    ← secondCycle_def, ← meanCycle_def]

/-- Exact mean residual cycle time $\mathbb{E}[C_R] = \mathbb{E}[C^2] / (2\mathbb{E}[C])$. -/
theorem meanResidualCycle_eq (pc : PollingCircle) :
    pc.meanResidualCycle = pc.secondCycle / (2 * pc.meanCycle) := by
  rw [meanResidualCycle_def, ggAgeResidualLaw_def,
    integral_snd_coe_jointAgeResidualLaw pc.integrable_sq_coe_cycleLaw,
    ← secondCycle_def, ← meanCycle_def]

/-- Exact mean cycle age $\mathbb{E}[C_P] = \mathbb{E}[C^2] / (2\mathbb{E}[C])$. -/
theorem meanAgeCycle_eq (pc : PollingCircle) :
    pc.meanAgeCycle = pc.secondCycle / (2 * pc.meanCycle) := by
  rw [meanAgeCycle_def, ggAgeResidualLaw_def,
    integral_fst_coe_jointAgeResidualLaw pc.integrable_sq_coe_cycleLaw,
    ← secondCycle_def, ← meanCycle_def]

/-- Symmetry of mean cycle age and mean residual cycle time: $\mathbb{E}[C_P] = \mathbb{E}[C_R]$. -/
theorem meanAgeCycle_eq_meanResidualCycle (pc : PollingCircle) :
    pc.meanAgeCycle = pc.meanResidualCycle := by
  rw [pc.meanAgeCycle_eq, pc.meanResidualCycle_eq]

/-- Nonnegativity of `pc.meanSizeBiasedCycle`. -/
theorem meanSizeBiasedCycle_nonneg (pc : PollingCircle) : 0 ≤ pc.meanSizeBiasedCycle :=
  integral_nonneg fun c ↦ c.coe_nonneg

private lemma deltaIter_congr_of_params {pc₁ pc₂ : PollingCircle}
    (hlam : pc₁.lam = pc₂.lam) (hbatch : pc₁.batchLaw = pc₂.batchLaw)
    (hserv : pc₁.serviceLaw = pc₂.serviceLaw) (n : ℕ) :
    pc₁.deltaIter n = pc₂.deltaIter n := by
  have hd1 : pc₁.deltaOne = pc₂.deltaOne := funext fun ω ↦ by
    rw [deltaOne_def, deltaOne_def, hlam, pgfK_def, pgfK_def, hbatch, lstB_def, lstB_def, hserv]
  induction n with
  | zero => ext ω; simp
  | succ k ih => ext ω; rw [deltaIter_succ, deltaIter_succ, ih, hd1]

/-- Spatial-invariance of `ggCycleLST`: `pc.ggCycleLST` is independent of `pi`. -/
theorem ggCycleLST_congr_of_params {pc₁ pc₂ : PollingCircle}
    (hα : pc₁.α = pc₂.α) (hlam : pc₁.lam = pc₂.lam)
    (hbatch : pc₁.batchLaw = pc₂.batchLaw) (hserv : pc₁.serviceLaw = pc₂.serviceLaw) :
    pc₁.ggCycleLST = pc₂.ggCycleLST := by
  ext ω; rw [ggCycleLST_def, ggCycleLST_def, hα]; congr 3
  exact tsum_congr fun i ↦ congr_fun (deltaIter_congr_of_params hlam hbatch hserv i) ω

/-- Spatial-invariance of `cycleLaw`: the stationary cycle-length law is independent of `pi`. -/
theorem cycleLaw_congr_of_params {pc₁ pc₂ : PollingCircle}
    (hα : pc₁.α = pc₂.α) (hlam : pc₁.lam = pc₂.lam)
    (hbatch : pc₁.batchLaw = pc₂.batchLaw) (hserv : pc₁.serviceLaw = pc₂.serviceLaw) :
    pc₁.cycleLaw = pc₂.cycleLaw := by
  rw [cycleLaw_def, cycleLaw_def, ggCycleLST_congr_of_params hα hlam hbatch hserv]

/-- Spatial-invariance of `sizeBiasedCycleLaw`: the law of $C^*$ is independent of `pi`. -/
theorem sizeBiasedCycleLaw_congr_of_params {pc₁ pc₂ : PollingCircle}
    (hα : pc₁.α = pc₂.α) (hlam : pc₁.lam = pc₂.lam)
    (hbatch : pc₁.batchLaw = pc₂.batchLaw) (hserv : pc₁.serviceLaw = pc₂.serviceLaw) :
    pc₁.sizeBiasedCycleLaw = pc₂.sizeBiasedCycleLaw := by
  rw [sizeBiasedCycleLaw_def, sizeBiasedCycleLaw_def,
    cycleLaw_congr_of_params hα hlam hbatch hserv]

/-- Spatial-invariance of `ggAgeResidualLaw`: the joint law of $(C_P, C_R)$ is independent of
`pi`. -/
theorem ggAgeResidualLaw_congr_of_params {pc₁ pc₂ : PollingCircle}
    (hα : pc₁.α = pc₂.α) (hlam : pc₁.lam = pc₂.lam)
    (hbatch : pc₁.batchLaw = pc₂.batchLaw) (hserv : pc₁.serviceLaw = pc₂.serviceLaw) :
    pc₁.ggAgeResidualLaw = pc₂.ggAgeResidualLaw := by
  rw [ggAgeResidualLaw_def, ggAgeResidualLaw_def, cycleLaw_congr_of_params hα hlam hbatch hserv]

/-! ### Private Kernel, Transform, and Moment Combinators -/

private lemma measurable_prod_map {γ α₁ α₂ β : Type*}
    [MeasurableSpace γ] [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace β]
    {μ₁ : γ → Measure α₁} {μ₂ : γ → Measure α₂}
    (h₁ : ∀ c, IsProbabilityMeasure (μ₁ c)) (h₂ : ∀ c, IsProbabilityMeasure (μ₂ c))
    (hμ₁ : Measurable μ₁) (hμ₂ : Measurable μ₂)
    {f : γ → α₁ × α₂ → β} (hf : Measurable (Function.uncurry f)) :
    Measurable fun c ↦ ((μ₁ c).prod (μ₂ c)).map (f c) := by
  let f₁ : γ → FiniteMeasure α₁ := fun c ↦ ⟨μ₁ c, by have _ := h₁ c; infer_instance⟩
  let f₂ : γ → FiniteMeasure α₂ := fun c ↦ ⟨μ₂ c, by have _ := h₂ c; infer_instance⟩
  have hprod : Measurable fun c ↦ (μ₁ c).prod (μ₂ c) :=
    FiniteMeasure.measurable_fun_prod.comp
      ((hμ₁.subtype_mk : Measurable f₁).prodMk (hμ₂.subtype_mk : Measurable f₂))
  let P : γ → FiniteMeasure (α₁ × α₂) := fun c ↦
    ⟨(μ₁ c).prod (μ₂ c), by have _ := h₁ c; have _ := h₂ c; infer_instance⟩
  exact (TauCeti.MeasureTheory.measurable_map_finiteMeasure_of_measurable_uncurry hf).comp
    ((hprod.subtype_mk : Measurable P).prodMk measurable_id)

private lemma measurable_uncurry_shifted_sum (b : ℝ≥0) :
    Measurable (Function.uncurry fun (p : ℝ≥0 × ℝ≥0) (q : ℝ≥0 × ℝ≥0) ↦ p.2 + q.1 + b + q.2) :=
  (((measurable_snd.comp measurable_fst).add (measurable_fst.comp measurable_snd)).add
    measurable_const).add (measurable_snd.comp measurable_snd)

private lemma laplaceTransform_ageResidualBind (pc : PollingCircle)
    {μ₁ : Measure ℝ≥0} [IsProbabilityMeasure μ₁] {ν : ℝ≥0 → Measure ℝ≥0}
    (hν_prob : ∀ t, IsProbabilityMeasure (ν t)) (hν_meas : Measurable ν) (b : ℝ≥0)
    {ω δ : ℝ} (hω : 0 < ω) (hδ : 0 ≤ δ)
    (hν_lst : ∀ t : ℝ≥0, TauCeti.laplaceTransform (ν t) ω = Real.exp (-((t : ℝ) * δ))) :
    TauCeti.laplaceTransform (pc.ggAgeResidualLaw.bind fun p : ℝ≥0 × ℝ≥0 ↦
        (μ₁.prod (ν (p.1 + p.2))).map (fun q : ℝ≥0 × ℝ≥0 ↦ p.2 + q.1 + b + q.2)) ω =
      TauCeti.laplaceTransform μ₁ ω * Real.exp (-(ω * (b : ℝ))) * (1 / (ω * pc.meanCycle)) *
        (pc.ggCycleLST δ - pc.ggCycleLST (ω + δ)) := by
  let K : ℝ≥0 × ℝ≥0 → Measure ℝ≥0 := fun p ↦
    (μ₁.prod (ν (p.1 + p.2))).map (fun q : ℝ≥0 × ℝ≥0 ↦ p.2 + q.1 + b + q.2)
  have hK_meas : Measurable K := measurable_prod_map (fun _ ↦ inferInstance)
    (fun p ↦ hν_prob (p.1 + p.2)) measurable_const (hν_meas.comp measurable_add)
    (measurable_uncurry_shifted_sum b)
  have hmap_m (p : ℝ≥0 × ℝ≥0) : Measurable (fun q : ℝ≥0 × ℝ≥0 ↦ p.2 + q.1 + b + q.2) :=
    (((measurable_const.add measurable_fst).add measurable_const).add measurable_snd)
  have _ : IsProbabilityMeasure (pc.ggAgeResidualLaw.bind K) :=
    MeasureTheory.isProbabilityMeasure_bind hK_meas.aemeasurable (ae_of_all _ fun p ↦ by
      have _ := hν_prob (p.1 + p.2)
      exact (Measure.isProbabilityMeasure_map_iff (hmap_m p).aemeasurable).mpr inferInstance)
  rw [TauCeti.laplaceTransform_apply,
    Measure.integral_bind hK_meas.aemeasurable (TauCeti.integrable_exp_neg_mul _ hω.le)]
  have hinner (p : ℝ≥0 × ℝ≥0) : ∫ d : ℝ≥0, Real.exp (-(ω * (d : ℝ))) ∂K p =
      (TauCeti.laplaceTransform μ₁ ω * Real.exp (-(ω * (b : ℝ)))) *
        Real.exp (-(ω * (p.2 : ℝ) + δ * ((p.1 : ℝ) + (p.2 : ℝ)))) := by
    have _ := hν_prob (p.1 + p.2)
    rw [integral_map (hmap_m p).aemeasurable (by fun_prop)]
    have heq : (fun q : ℝ≥0 × ℝ≥0 ↦ Real.exp (-(ω * ((p.2 + q.1 + b + q.2 : ℝ≥0) : ℝ)))) =
        fun q : ℝ≥0 × ℝ≥0 ↦ (Real.exp (-(ω * (p.2 : ℝ))) * Real.exp (-(ω * (b : ℝ)))) *
          (Real.exp (-(ω * (q.1 : ℝ))) * Real.exp (-(ω * (q.2 : ℝ)))) := by
      ext q; simp only [NNReal.coe_add]; rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    rw [heq, integral_const_mul,
      MeasureTheory.integral_prod_mul (fun x : ℝ≥0 ↦ Real.exp (-(ω * (x : ℝ))))
        (fun y : ℝ≥0 ↦ Real.exp (-(ω * (y : ℝ)))),
      ← TauCeti.laplaceTransform_apply, ← TauCeti.laplaceTransform_apply, hν_lst (p.1 + p.2),
      NNReal.coe_add]
    have hexp : Real.exp (-(ω * (p.2 : ℝ))) * Real.exp (-(((p.1 : ℝ) + (p.2 : ℝ)) * δ)) =
        Real.exp (-(ω * (p.2 : ℝ) + δ * ((p.1 : ℝ) + (p.2 : ℝ)))) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination (TauCeti.laplaceTransform μ₁ ω * Real.exp (-(ω * (b : ℝ)))) * hexp
  simp_rw [hinner, integral_const_mul, ggAgeResidualLaw_def,
    integral_exp_neg_residual_sub_total_jointAgeResidualLaw hδ hω, ← meanCycle_def,
    pc.laplaceTransform_cycleLaw hδ, pc.laplaceTransform_cycleLaw (add_nonneg hω.le hδ)]
  ring

private lemma integrable_and_integral_ageResidualBind (pc : PollingCircle)
    {μ₁ : Measure ℝ≥0} [IsProbabilityMeasure μ₁] {ν : ℝ≥0 → Measure ℝ≥0}
    (hν_prob : ∀ t, IsProbabilityMeasure (ν t)) (hν_meas : Measurable ν) (b : ℝ≥0) {cν : ℝ}
    (hμ₁_int : Integrable (fun x : ℝ≥0 ↦ (x : ℝ)) μ₁)
    (hν_int : ∀ t : ℝ≥0, Integrable (fun y : ℝ≥0 ↦ (y : ℝ)) (ν t))
    (hν_mean : ∀ t : ℝ≥0, ∫ y : ℝ≥0, (y : ℝ) ∂ν t = (t : ℝ) * cν) :
    let μ := pc.ggAgeResidualLaw.bind fun p : ℝ≥0 × ℝ≥0 ↦
      (μ₁.prod (ν (p.1 + p.2))).map (fun q : ℝ≥0 × ℝ≥0 ↦ p.2 + q.1 + b + q.2)
    Integrable (fun d : ℝ≥0 ↦ (d : ℝ)) μ ∧
      ∫ d : ℝ≥0, (d : ℝ) ∂μ =
        pc.meanResidualCycle + (∫ x : ℝ≥0, (x : ℝ) ∂μ₁) + (b : ℝ) +
          cν * pc.meanSizeBiasedCycle := by
  let K : ℝ≥0 × ℝ≥0 → Measure ℝ≥0 := fun p ↦
    (μ₁.prod (ν (p.1 + p.2))).map (fun q : ℝ≥0 × ℝ≥0 ↦ p.2 + q.1 + b + q.2)
  have hK_meas : Measurable K := measurable_prod_map (fun _ ↦ inferInstance)
    (fun p ↦ hν_prob (p.1 + p.2)) measurable_const (hν_meas.comp measurable_add)
    (measurable_uncurry_shifted_sum b)
  have hK_step (p : ℝ≥0 × ℝ≥0) : Integrable (fun d : ℝ≥0 ↦ (d : ℝ)) (K p) ∧
      ∫ d : ℝ≥0, (d : ℝ) ∂K p =
        ((∫ x : ℝ≥0, (x : ℝ) ∂μ₁) + (b : ℝ)) + (p.2 : ℝ) + cν * ((p.1 : ℝ) + (p.2 : ℝ)) := by
    have _ := hν_prob (p.1 + p.2)
    have hmap_m : Measurable (fun q : ℝ≥0 × ℝ≥0 ↦ p.2 + q.1 + b + q.2) :=
      (((measurable_const.add measurable_fst).add measurable_const).add measurable_snd)
    have hq1 := hμ₁_int.comp_fst (ν := ν (p.1 + p.2))
    have hq2 := (hν_int (p.1 + p.2)).comp_snd (μ := μ₁)
    have hq12 : Integrable (fun q : ℝ≥0 × ℝ≥0 ↦ (q.1 : ℝ) + (q.2 : ℝ))
        (μ₁.prod (ν (p.1 + p.2))) := hq1.add hq2
    refine ⟨(integrable_map_measure measurable_coe_nnreal_real.aestronglyMeasurable
      hmap_m.aemeasurable).mpr ((((integrable_const (p.2 : ℝ)).add hq1).add
        (integrable_const (b : ℝ))).add hq2 |>.congr
        (ae_of_all _ fun q ↦ by simp [NNReal.coe_add])), ?_⟩
    have hfst : (μ₁.prod (ν (p.1 + p.2))).map Prod.fst = μ₁ := by simp [Measure.map_fst_prod]
    have hsnd : (μ₁.prod (ν (p.1 + p.2))).map Prod.snd = ν (p.1 + p.2) := by
      simp [Measure.map_snd_prod]
    have hi1 : ∫ q : ℝ≥0 × ℝ≥0, (q.1 : ℝ) ∂(μ₁.prod (ν (p.1 + p.2))) = ∫ x : ℝ≥0, (x : ℝ) ∂μ₁ :=
      (integral_map measurable_fst.aemeasurable
        measurable_coe_nnreal_real.aestronglyMeasurable).symm.trans (by rw [hfst])
    have hi2 : ∫ q : ℝ≥0 × ℝ≥0, (q.2 : ℝ) ∂(μ₁.prod (ν (p.1 + p.2))) =
        ((p.1 : ℝ) + (p.2 : ℝ)) * cν :=
      (integral_map measurable_snd.aemeasurable
        measurable_coe_nnreal_real.aestronglyMeasurable).symm.trans
        (by rw [hsnd, hν_mean (p.1 + p.2), NNReal.coe_add])
    have heq : (fun q : ℝ≥0 × ℝ≥0 ↦ ((p.2 + q.1 + b + q.2 : ℝ≥0) : ℝ)) =
        fun q : ℝ≥0 × ℝ≥0 ↦ ((p.2 : ℝ) + (b : ℝ)) + ((q.1 : ℝ) + (q.2 : ℝ)) := by
      ext q; simp only [NNReal.coe_add]; ring
    rw [integral_map hmap_m.aemeasurable measurable_coe_nnreal_real.aestronglyMeasurable, heq,
      integral_add (integrable_const ((p.2 : ℝ) + (b : ℝ))) hq12, integral_add hq1 hq2,
      integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul,
      hi1, hi2]
    ring
  have hsum_int : Integrable (fun p : ℝ≥0 × ℝ≥0 ↦ (p.1 : ℝ) + (p.2 : ℝ)) pc.ggAgeResidualLaw :=
    pc.integrable_fst_coe_ggAgeResidualLaw.add pc.integrable_snd_coe_ggAgeResidualLaw
  have h12 : Integrable (fun p : ℝ≥0 × ℝ≥0 ↦ ((∫ x : ℝ≥0, (x : ℝ) ∂μ₁) + (b : ℝ)) + (p.2 : ℝ))
      pc.ggAgeResidualLaw := (integrable_const _).add pc.integrable_snd_coe_ggAgeResidualLaw
  have hint_bind : Integrable (fun d : ℝ≥0 ↦ (d : ℝ)) (pc.ggAgeResidualLaw.bind K) :=
    (Measure.integrable_bind_iff hK_meas measurable_coe_nnreal_real.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun p ↦ (hK_step p).1, (h12.add (hsum_int.const_mul cν)).congr
        (ae_of_all _ fun p ↦ by
          dsimp only; simp_rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
          exact (hK_step p).2.symm)⟩
  refine ⟨hint_bind, ?_⟩
  have hsum_eq : ∫ p : ℝ≥0 × ℝ≥0, ((p.1 : ℝ) + (p.2 : ℝ)) ∂pc.ggAgeResidualLaw =
      pc.meanSizeBiasedCycle := by
    have hcoe : (fun p : ℝ≥0 × ℝ≥0 ↦ (p.1 : ℝ) + (p.2 : ℝ)) =
        fun p : ℝ≥0 × ℝ≥0 ↦ ((p.1 + p.2 : ℝ≥0) : ℝ) := by ext p; simp
    rw [hcoe, ← integral_map (φ := fun p : ℝ≥0 × ℝ≥0 ↦ p.1 + p.2)
        measurable_add.aemeasurable measurable_coe_nnreal_real.aestronglyMeasurable,
      pc.ggAgeResidualLaw_map_add, ← meanSizeBiasedCycle_def]
  rw [Measure.integral_bind hK_meas.aemeasurable hint_bind]
  simp_rw [(hK_step _).2]
  change ∫ p : ℝ≥0 × ℝ≥0,
      ((((∫ x : ℝ≥0, (x : ℝ) ∂μ₁) + (b : ℝ)) + (p.2 : ℝ)) + cν * ((p.1 : ℝ) + (p.2 : ℝ)))
      ∂pc.ggAgeResidualLaw = _
  rw [integral_add h12 (hsum_int.const_mul cν),
    integral_add (integrable_const _) pc.integrable_snd_coe_ggAgeResidualLaw,
    integral_const_mul, hsum_eq, ← meanResidualCycle_def, integral_const, smul_eq_mul,
    measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
  ring

/-! ### Globally Gated Time to Delivery -/

/-- Stationary probability law of the batch time to delivery $D$ under the globally gated service
discipline. -/
def ggDeliveryLaw (pc : PollingCircle) : Measure ℝ≥0 :=
  pc.ggAgeResidualLaw.bind fun p : ℝ≥0 × ℝ≥0 ↦
    (pc.batchWorkLaw.prod (pc.arrivalWorkMeasure (p.1 + p.2))).map
      (fun q : ℝ≥0 × ℝ≥0 ↦ p.2 + q.1 + pc.αNNReal + q.2)

/-- Definitional formula for `PollingCircle.ggDeliveryLaw`. -/
theorem ggDeliveryLaw_def (pc : PollingCircle) :
    pc.ggDeliveryLaw =
      pc.ggAgeResidualLaw.bind fun p : ℝ≥0 × ℝ≥0 ↦
        (pc.batchWorkLaw.prod (pc.arrivalWorkMeasure (p.1 + p.2))).map
          (fun q : ℝ≥0 × ℝ≥0 ↦ p.2 + q.1 + pc.αNNReal + q.2) := (rfl)

/-- `pc.ggDeliveryLaw` is a probability measure on `ℝ≥0`. -/
instance instIsProbabilityMeasureGGDeliveryLaw (pc : PollingCircle) :
    IsProbabilityMeasure pc.ggDeliveryLaw := by
  have hm := measurable_prod_map (μ₁ := fun _ : ℝ≥0 × ℝ≥0 ↦ pc.batchWorkLaw)
    (μ₂ := fun p : ℝ≥0 × ℝ≥0 ↦ pc.arrivalWorkMeasure (p.1 + p.2))
    (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)
    measurable_const (pc.measurable_arrivalWorkMeasure.comp measurable_add)
    (measurable_uncurry_shifted_sum pc.αNNReal)
  rw [ggDeliveryLaw_def]
  exact MeasureTheory.isProbabilityMeasure_bind hm.aemeasurable
    (ae_of_all _ fun _ ↦ (Measure.isProbabilityMeasure_map_iff
      ((((measurable_const.add measurable_fst).add measurable_const).add
        measurable_snd).aemeasurable)).mpr inferInstance)

/-- Laplace–Stieltjes transform of the globally gated time to delivery $D$ for $\omega > 0$. -/
theorem laplaceTransform_ggDeliveryLaw (pc : PollingCircle) {ω : ℝ} (hω : 0 < ω) :
    TauCeti.laplaceTransform pc.ggDeliveryLaw ω =
      pc.pgfK (pc.lstB ω) * Real.exp (-(ω * pc.α)) * (1 / (ω * pc.meanCycle)) *
        (pc.ggCycleLST (pc.lam - pc.lam * pc.pgfK (pc.lstB ω)) -
          pc.ggCycleLST (ω + pc.lam - pc.lam * pc.pgfK (pc.lstB ω))) := by
  let δ : ℝ := pc.lam - pc.lam * pc.pgfK (pc.lstB ω)
  have hδ : 0 ≤ δ := (show δ = pc.deltaOne ω by rw [deltaOne_def]; ring) ▸ pc.deltaOne_nonneg hω.le
  rw [ggDeliveryLaw_def, pc.laplaceTransform_ageResidualBind (fun _ ↦ inferInstance)
      pc.measurable_arrivalWorkMeasure pc.αNNReal hω hδ (fun t ↦ by
        rw [pc.laplaceTransform_arrivalWorkMeasure t hω.le]; congr 1; dsimp only [δ]; ring),
    pc.laplaceTransform_batchWorkLaw hω.le, coe_αNNReal]
  rw [show ω + δ = ω + pc.lam - pc.lam * pc.pgfK (pc.lstB ω) by dsimp only [δ]; ring]

/-- Mean globally gated time to delivery $\mathbb{E}[D]$. -/
def meanGGDelivery (pc : PollingCircle) : ℝ := ∫ d : ℝ≥0, (d : ℝ) ∂pc.ggDeliveryLaw

/-- Definitional formula for `PollingCircle.meanGGDelivery`. -/
theorem meanGGDelivery_def (pc : PollingCircle) :
    pc.meanGGDelivery = ∫ d : ℝ≥0, (d : ℝ) ∂pc.ggDeliveryLaw := (rfl)

/-- First-moment integrability of `pc.ggDeliveryLaw`. -/
lemma integrable_coe_ggDeliveryLaw (pc : PollingCircle) :
    Integrable (fun d : ℝ≥0 ↦ (d : ℝ)) pc.ggDeliveryLaw := by
  rw [ggDeliveryLaw_def]
  exact (pc.integrable_and_integral_ageResidualBind (fun _ ↦ inferInstance)
    pc.measurable_arrivalWorkMeasure pc.αNNReal pc.integrable_coe_batchWorkLaw
    pc.integrable_coe_arrivalWorkMeasure pc.integral_coe_arrivalWorkMeasure).1

/-- First mean-value formula for the globally gated time to delivery:
$\mathbb{E}[D] = \mathbb{E}[B]\mathbb{E}[K] + \alpha + \mathbb{E}[C_R] +
\lambda \mathbb{E}[B]\mathbb{E}[K]\mathbb{E}[C^*]$. -/
theorem meanGGDelivery_eq_first (pc : PollingCircle) :
    pc.meanGGDelivery =
      pc.meanService * pc.meanBatch + pc.α + pc.meanResidualCycle +
        pc.lam * pc.meanService * pc.meanBatch * pc.meanSizeBiasedCycle := by
  rw [meanGGDelivery_def, ggDeliveryLaw_def,
    (pc.integrable_and_integral_ageResidualBind (fun _ ↦ inferInstance)
      pc.measurable_arrivalWorkMeasure pc.αNNReal pc.integrable_coe_batchWorkLaw
      pc.integrable_coe_arrivalWorkMeasure pc.integral_coe_arrivalWorkMeasure).2,
    pc.integral_coe_batchWorkLaw, coe_αNNReal, pc.rho_def]
  ring

/-- Simplified mean globally gated time to delivery:
$\mathbb{E}[D] = \mathbb{E}[B]\mathbb{E}[K] + \alpha + (1 + 2\rho)\mathbb{E}[C_R]$. -/
theorem meanGGDelivery_eq (pc : PollingCircle) :
    pc.meanGGDelivery =
      pc.meanService * pc.meanBatch + pc.α + (1 + 2 * pc.rho) * pc.meanResidualCycle := by
  rw [pc.meanGGDelivery_eq_first, pc.rho_def,
    show pc.meanSizeBiasedCycle = 2 * pc.meanResidualCycle by
      rw [pc.meanSizeBiasedCycle_eq, pc.meanResidualCycle_eq]; ring]
  ring

/-- Spatial-invariance of `ggDeliveryLaw`: the distribution of $D$ is independent of `pi`. -/
theorem ggDeliveryLaw_congr_of_params {pc₁ pc₂ : PollingCircle}
    (hα : pc₁.α = pc₂.α) (hlam : pc₁.lam = pc₂.lam)
    (hbatch : pc₁.batchLaw = pc₂.batchLaw) (hserv : pc₁.serviceLaw = pc₂.serviceLaw) :
    pc₁.ggDeliveryLaw = pc₂.ggDeliveryLaw := by
  have hα_nn : pc₁.αNNReal = pc₂.αNNReal := NNReal.coe_injective (by simpa using hα)
  have hlam_nn : pc₁.lamNNReal = pc₂.lamNNReal := NNReal.coe_injective (by simpa using hlam)
  have hbw : pc₁.batchWorkLaw = pc₂.batchWorkLaw := by
    rw [batchWorkLaw_def, batchWorkLaw_def, hbatch, hserv]
  have haw : pc₁.arrivalWorkMeasure = pc₂.arrivalWorkMeasure := by
    ext t s hs; rw [arrivalWorkMeasure_def, arrivalWorkMeasure_def, hlam_nn, hbw]
  rw [ggDeliveryLaw_def, ggDeliveryLaw_def,
    ggAgeResidualLaw_congr_of_params hα hlam hbatch hserv, hbw, haw, hα_nn]

/-- Spatial-invariance of `meanGGDelivery`: $\mathbb{E}[D]$ is independent of `pi`. -/
theorem meanGGDelivery_congr_of_params {pc₁ pc₂ : PollingCircle}
    (hα : pc₁.α = pc₂.α) (hlam : pc₁.lam = pc₂.lam)
    (hbatch : pc₁.batchLaw = pc₂.batchLaw) (hserv : pc₁.serviceLaw = pc₂.serviceLaw) :
    pc₁.meanGGDelivery = pc₂.meanGGDelivery := by
  rw [meanGGDelivery_def, meanGGDelivery_def,
    ggDeliveryLaw_congr_of_params hα hlam hbatch hserv]

/-! ### Globally Gated Batch Sojourn Time -/

/-- Conditional stationary law of the batch sojourn time $S^B$ given $K_0 = k$ and $X^B = x$. -/
def ggBatchSojournCondLaw (pc : PollingCircle) (k : ℕ) (x : ℝ) : Measure ℝ≥0 :=
  pc.ggAgeResidualLaw.bind fun p : ℝ≥0 × ℝ≥0 ↦
    ((pc.serviceLaw.convolutionPower k).prod
      (pc.arrivalMaskedWorkMeasure (pc.arrivalCDF x) (p.1 + p.2))).map
      (fun q : ℝ≥0 × ℝ≥0 ↦ p.2 + q.1 + Real.toNNReal (pc.α * x) + q.2)

/-- Definitional formula for `PollingCircle.ggBatchSojournCondLaw`. -/
theorem ggBatchSojournCondLaw_def (pc : PollingCircle) (k : ℕ) (x : ℝ) :
    pc.ggBatchSojournCondLaw k x =
      pc.ggAgeResidualLaw.bind fun p : ℝ≥0 × ℝ≥0 ↦
        ((pc.serviceLaw.convolutionPower k).prod
          (pc.arrivalMaskedWorkMeasure (pc.arrivalCDF x) (p.1 + p.2))).map
          (fun q : ℝ≥0 × ℝ≥0 ↦ p.2 + q.1 + Real.toNNReal (pc.α * x) + q.2) := (rfl)

private lemma measurable_arrivalCDF_local (pc : PollingCircle) : Measurable pc.arrivalCDF :=
  (funext pc.arrivalCDF_def).symm ▸ (ProbabilityTheory.cdf pc.arrivalMeasure).mono.measurable

private lemma measurable_ggBatchSojournCondLaw (pc : PollingCircle) :
    Measurable fun p : ℕ × ℝ ↦ pc.ggBatchSojournCondLaw p.1 p.2 := by
  have hm_u : Measurable (fun u : ℝ ↦ max (0 : ℝ) (min 1 u)) :=
    measurable_const.max (measurable_const.min measurable_id)
  have hm_ms : Measurable pc.maskedServiceLaw := Measure.measurable_measure.2 fun s _ ↦ by
    simp only [maskedServiceLaw_def, add_apply, smul_apply, smul_eq_mul]
    exact ((ENNReal.measurable_ofReal.comp (measurable_const.sub hm_u)).mul_const _).add
      ((ENNReal.measurable_ofReal.comp hm_u).mul_const _)
  let msProb : ℝ → ProbabilityMeasure ℝ≥0 := fun u ↦ ⟨pc.maskedServiceLaw u, inferInstance⟩
  have hm_mb : Measurable pc.maskedBatchWorkLaw := Measure.measurable_measure.2 fun s hs ↦ by
    have heq : (fun u : ℝ ↦ pc.maskedBatchWorkLaw u s) =
        fun u : ℝ ↦ ∑' k : ℕ, (pc.maskedServiceLaw u).convolutionPower k s * pc.batchLaw {k} :=
      funext fun u ↦ by
        rw [maskedBatchWorkLaw_def, Measure.bind_apply hs Measurable.of_discrete.aemeasurable,
          lintegral_countable']
    rw [heq]
    exact Measurable.tsum fun k ↦ (((Measure.measurable_coe hs).comp
      ((Measure.measurable_convolutionPower k).comp
        (hm_ms.subtype_mk : Measurable msProb))).mul_const _)
  let mbProb : ℝ → ProbabilityMeasure ℝ≥0 := fun u ↦ ⟨pc.maskedBatchWorkLaw u, inferInstance⟩
  have hm_amw : Measurable (Function.uncurry pc.arrivalMaskedWorkMeasure) := by
    have heq : Function.uncurry pc.arrivalMaskedWorkMeasure =
        fun p : ℝ × ℝ≥0 ↦ TauCeti.Probability.compoundPoissonMeasure (p.2 * pc.lamNNReal)
          (mbProb p.1 : Measure ℝ≥0) := funext fun ⟨u, t⟩ ↦ pc.arrivalMaskedWorkMeasure_def u t
    rw [heq]
    exact TauCeti.Probability.measurable_compoundPoissonMeasure_probability.comp
      ((measurable_snd.mul measurable_const).prodMk
        ((hm_mb.subtype_mk : Measurable mbProb).comp measurable_fst))
  exact Measurable.measurable_bind_left (measurable_prod_map
    (μ₁ := fun c : (ℕ × ℝ) × ℝ≥0 × ℝ≥0 ↦ pc.serviceLaw.convolutionPower c.1.1)
    (μ₂ := fun c : (ℕ × ℝ) × ℝ≥0 × ℝ≥0 ↦
      pc.arrivalMaskedWorkMeasure (pc.arrivalCDF c.1.2) (c.2.1 + c.2.2))
    (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)
    ((Measurable.of_discrete (f := pc.serviceLaw.convolutionPower)).comp
      (measurable_fst.comp measurable_fst))
    (hm_amw.comp
      ((pc.measurable_arrivalCDF_local.comp (measurable_snd.comp measurable_fst)).prodMk
        ((measurable_fst.comp measurable_snd).add (measurable_snd.comp measurable_snd))))
    ((((measurable_snd.comp (measurable_snd.comp measurable_fst)).add
      (measurable_fst.comp measurable_snd)).add
      (measurable_real_toNNReal.comp
        (measurable_const.mul (measurable_snd.comp (measurable_fst.comp measurable_fst))))).add
      (measurable_snd.comp measurable_snd)))

/-- `pc.ggBatchSojournCondLaw k x` is a probability measure for all `k : ℕ` and `x : ℝ`. -/
instance instIsProbabilityMeasureGGBatchSojournCondLaw (pc : PollingCircle) (k : ℕ) (x : ℝ) :
    IsProbabilityMeasure (pc.ggBatchSojournCondLaw k x) := by
  have hm := measurable_prod_map (μ₁ := fun _ : ℝ≥0 × ℝ≥0 ↦ pc.serviceLaw.convolutionPower k)
    (μ₂ := fun p : ℝ≥0 × ℝ≥0 ↦ pc.arrivalMaskedWorkMeasure (pc.arrivalCDF x) (p.1 + p.2))
    (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) measurable_const
    ((pc.measurable_arrivalMaskedWorkMeasure (pc.arrivalCDF x)).comp measurable_add)
    (measurable_uncurry_shifted_sum (Real.toNNReal (pc.α * x)))
  rw [ggBatchSojournCondLaw_def]
  exact MeasureTheory.isProbabilityMeasure_bind hm.aemeasurable
    (ae_of_all _ fun _ ↦ (Measure.isProbabilityMeasure_map_iff
      ((((measurable_const.add measurable_fst).add measurable_const).add
        measurable_snd).aemeasurable)).mpr inferInstance)

private lemma maskedDelta_nonneg (pc : PollingCircle) (x : ℝ) {ω : ℝ} (hω : 0 ≤ ω) :
    0 ≤ pc.lam - pc.lam * pc.pgfK (1 - pc.arrivalCDF x + pc.arrivalCDF x * pc.lstB ω) := by
  have hz1 : 1 - pc.arrivalCDF x + pc.arrivalCDF x * pc.lstB ω ≤ 1 := by
    nlinarith [pc.arrivalCDF_nonneg x, pc.lstB_le_one hω]
  have hz0 : 0 ≤ 1 - pc.arrivalCDF x + pc.arrivalCDF x * pc.lstB ω :=
    add_nonneg (sub_nonneg.mpr (pc.arrivalCDF_le_one x))
      (mul_nonneg (pc.arrivalCDF_nonneg x) (pc.lstB_nonneg ω))
  have hK1 := pc.pgfK_le_one (abs_le.mpr ⟨by linarith, hz1⟩)
  nlinarith [pc.hlam]

private lemma laplaceTransform_serviceLaw_convolutionPower (pc : PollingCircle) (k : ℕ) (ω : ℝ) :
    TauCeti.laplaceTransform (pc.serviceLaw.convolutionPower k) ω = pc.lstB ω ^ k := by
  induction k with
  | zero => simp [Measure.convolutionPower_zero]
  | succ n ih =>
      rw [Measure.convolutionPower_succ, TauCeti.laplaceTransform_conv, ih, lstB_def, pow_succ]

/-- Conditional Laplace–Stieltjes transform of $S^B$ given $K_0 = k$ and $X^B = x \in [0, 1]$ for
$\omega > 0$. -/
theorem laplaceTransform_ggBatchSojournCondLaw (pc : PollingCircle) (k : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) {ω : ℝ} (hω : 0 < ω) :
    TauCeti.laplaceTransform (pc.ggBatchSojournCondLaw k x) ω =
      pc.lstB ω ^ k * Real.exp (-(ω * pc.α * x)) * (1 / (ω * pc.meanCycle)) *
        (pc.ggCycleLST
            (pc.lam - pc.lam * pc.pgfK (1 - pc.arrivalCDF x + pc.arrivalCDF x * pc.lstB ω)) -
          pc.ggCycleLST
            (ω + pc.lam - pc.lam *
              pc.pgfK (1 - pc.arrivalCDF x + pc.arrivalCDF x * pc.lstB ω))) := by
  let u : ℝ := pc.arrivalCDF x
  let δ : ℝ := pc.lam - pc.lam * pc.pgfK (1 - u + u * pc.lstB ω)
  rw [ggBatchSojournCondLaw_def, pc.laplaceTransform_ageResidualBind (fun _ ↦ inferInstance)
      (pc.measurable_arrivalMaskedWorkMeasure u) (Real.toNNReal (pc.α * x)) hω
      (pc.maskedDelta_nonneg x hω.le) (fun t ↦ by
        rw [pc.laplaceTransform_arrivalMaskedWorkMeasure
          ⟨pc.arrivalCDF_nonneg x, pc.arrivalCDF_le_one x⟩ t hω.le]
        congr 1; ring),
    pc.laplaceTransform_serviceLaw_convolutionPower k ω,
    Real.coe_toNNReal _ (mul_nonneg pc.hα.le hx.1),
    show Real.exp (-(ω * (pc.α * x))) = Real.exp (-(ω * pc.α * x)) by congr 1; ring,
    show ω + δ = ω + pc.lam - pc.lam * pc.pgfK (1 - u + u * pc.lstB ω) by ring]

/-- Unconditional stationary probability law of the batch sojourn time $S^B$ under the globally
gated discipline. -/
def ggBatchSojournLaw (pc : PollingCircle) : Measure ℝ≥0 :=
  pc.batchMaxJointMeasure.bind (fun p : ℕ × ℝ ↦ pc.ggBatchSojournCondLaw p.1 p.2)

/-- Definitional formula for `PollingCircle.ggBatchSojournLaw`. -/
theorem ggBatchSojournLaw_def (pc : PollingCircle) :
    pc.ggBatchSojournLaw =
      pc.batchMaxJointMeasure.bind (fun p : ℕ × ℝ ↦ pc.ggBatchSojournCondLaw p.1 p.2) := (rfl)

/-- `pc.ggBatchSojournLaw` is a probability measure on `ℝ≥0`. -/
instance instIsProbabilityMeasureGGBatchSojournLaw (pc : PollingCircle) :
    IsProbabilityMeasure pc.ggBatchSojournLaw :=
  ggBatchSojournLaw_def pc ▸ MeasureTheory.isProbabilityMeasure_bind
    pc.measurable_ggBatchSojournCondLaw.aemeasurable
    (ae_of_all _ fun p ↦ pc.instIsProbabilityMeasureGGBatchSojournCondLaw p.1 p.2)

private lemma ae_snd_mem_Icc_batchMaxJointMeasure (pc : PollingCircle) :
    ∀ᵐ p : ℕ × ℝ ∂pc.batchMaxJointMeasure, p.2 ∈ Set.Icc (0 : ℝ) 1 := by
  let g : ℝ → ℝ := (Set.Icc (0 : ℝ) 1)ᶜ.indicator (fun _ ↦ (1 : ℝ))
  have hid := pc.integral_batchMaxJointMeasure_mul_pow zero_le_one le_rfl (g := g)
    (measurable_const.indicator measurableSet_Icc.compl)
    ⟨0, fun x hx ↦ by
      dsimp only [g]
      rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx), abs_zero]⟩
  have hrhs : ∫ x in (0 : ℝ)..1,
      pc.pi x * 1 * pc.pgfKDeriv (pc.arrivalCDF x * 1) * g x = 0 := by
    rw [intervalIntegral.integral_of_le zero_le_one,
      setIntegral_congr_fun (g := fun _ ↦ 0) measurableSet_Ioc (fun x hx ↦ by
        have hxc : x ∉ (Set.Icc (0 : ℝ) 1)ᶜ := Set.notMem_compl_iff.mpr ⟨hx.1.le, hx.2⟩
        dsimp only [g]
        rw [Set.indicator_of_notMem hxc, mul_zero]), integral_zero]
  rw [hrhs] at hid
  simp only [one_pow, one_mul] at hid
  have heq : (fun p : ℕ × ℝ ↦ g p.2) =
      (Prod.snd ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ).indicator (fun _ ↦ (1 : ℝ)) := rfl
  rw [heq, integral_indicator (measurableSet_Icc.compl.preimage measurable_snd),
    setIntegral_const, smul_eq_mul, mul_one, measureReal_def] at hid
  exact ae_iff.mpr ((ENNReal.toReal_eq_zero_iff _).mp hid |>.resolve_right (measure_ne_top _ _))

/-- Laplace–Stieltjes transform of the globally gated batch sojourn time $S^B$ for $\omega > 0$. -/
theorem laplaceTransform_ggBatchSojournLaw (pc : PollingCircle) {ω : ℝ} (hω : 0 < ω) :
    TauCeti.laplaceTransform pc.ggBatchSojournLaw ω =
      (pc.lstB ω / (ω * pc.meanCycle)) *
        ∫ x in (0 : ℝ)..1, pc.pi x * pc.pgfKDeriv (pc.arrivalCDF x * pc.lstB ω) *
          Real.exp (-(ω * pc.α * x)) *
          (pc.ggCycleLST
              (pc.lam - pc.lam * pc.pgfK (1 - pc.arrivalCDF x + pc.arrivalCDF x * pc.lstB ω)) -
            pc.ggCycleLST
              (ω + pc.lam - pc.lam *
                pc.pgfK (1 - pc.arrivalCDF x + pc.arrivalCDF x * pc.lstB ω))) := by
  let δ : ℝ → ℝ := fun x ↦
    pc.lam - pc.lam * pc.pgfK (1 - pc.arrivalCDF x + pc.arrivalCDF x * pc.lstB ω)
  let g : ℝ → ℝ := fun x ↦ Real.exp (-(ω * pc.α * x)) * (1 / (ω * pc.meanCycle)) *
    (pc.ggCycleLST (δ x) - pc.ggCycleLST (ω + δ x))
  have hcont_K : ContinuousOn pc.pgfK (Set.Icc (0 : ℝ) 1) :=
    fun z hz ↦ (pc.hasDerivWithinAt_pgfK hz).continuousWithinAt
  have hm_pgf_pw := hcont_K.measurable_piecewise continuous_zero.continuousOn measurableSet_Icc
  have hm_δ : Measurable δ := by
    have heq : δ = fun x ↦ pc.lam - pc.lam *
        Set.piecewise (Set.Icc (0 : ℝ) 1) pc.pgfK (fun _ ↦ 0)
          (1 - pc.arrivalCDF x + pc.arrivalCDF x * pc.lstB ω) := funext fun x ↦ by
      have hz : 1 - pc.arrivalCDF x + pc.arrivalCDF x * pc.lstB ω ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨add_nonneg (sub_nonneg.mpr (pc.arrivalCDF_le_one x))
          (mul_nonneg (pc.arrivalCDF_nonneg x) (pc.lstB_nonneg ω)),
         by nlinarith [pc.arrivalCDF_nonneg x, pc.lstB_le_one hω.le]⟩
      simp [δ, Set.piecewise, hz.1, hz.2]
    rw [heq]
    exact measurable_const.sub (measurable_const.mul (hm_pgf_pw.comp
      ((measurable_const.sub pc.measurable_arrivalCDF_local).add
        (pc.measurable_arrivalCDF_local.mul measurable_const))))
  have hm_lst_pw := pc.isContinuousCompletelyMonotoneOnIoi_ggCycleLST.continuousOn
    |>.measurable_piecewise continuous_zero.continuousOn measurableSet_Ici
  have hg_meas : Measurable g := by
    have heq : g = fun x ↦ Real.exp (-(ω * pc.α * x)) * (1 / (ω * pc.meanCycle)) *
        (Set.piecewise (Set.Ici (0 : ℝ)) pc.ggCycleLST (fun _ ↦ 0) (δ x) -
          Set.piecewise (Set.Ici (0 : ℝ)) pc.ggCycleLST (fun _ ↦ 0) (ω + δ x)) := funext fun x ↦ by
      have h1 : δ x ∈ Set.Ici (0 : ℝ) := pc.maskedDelta_nonneg x hω.le
      have h2 : ω + δ x ∈ Set.Ici (0 : ℝ) := add_nonneg hω.le h1
      rw [Set.piecewise_eq_of_mem _ _ _ h1, Set.piecewise_eq_of_mem _ _ _ h2]
    rw [heq]
    exact ((Real.continuous_exp.measurable.comp
      ((measurable_const.mul measurable_id).neg)).mul measurable_const).mul
      ((hm_lst_pw.comp hm_δ).sub (hm_lst_pw.comp (measurable_const.add hm_δ)))
  have hg_bdd : ∃ C : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, |g x| ≤ C := by
    refine ⟨2 / (ω * pc.meanCycle), fun x hx ↦ ?_⟩
    have hδ0 := pc.maskedDelta_nonneg x hω.le
    have hexp_le : Real.exp (-(ω * pc.α * x)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (mul_nonneg hω.le pc.hα.le) hx.1))
    have hdiff_le : |pc.ggCycleLST (δ x) - pc.ggCycleLST (ω + δ x)| ≤ 2 :=
      abs_le.mpr ⟨by linarith [pc.ggCycleLST_pos (δ x),
          pc.ggCycleLST_le_one (add_nonneg hω.le hδ0)],
        by linarith [pc.ggCycleLST_le_one hδ0, pc.ggCycleLST_pos (ω + δ x)]⟩
    have hden_pos : 0 < ω * pc.meanCycle := mul_pos hω pc.meanCycle_pos
    dsimp only [g]
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (one_div_pos.mpr hden_pos)]
    calc Real.exp (-(ω * pc.α * x)) * (1 / (ω * pc.meanCycle)) *
            |pc.ggCycleLST (δ x) - pc.ggCycleLST (ω + δ x)|
          ≤ 1 * (1 / (ω * pc.meanCycle)) * 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hexp_le (one_div_nonneg.mpr hden_pos.le))
              hdiff_le (abs_nonneg _) (by positivity)
      _ = 2 / (ω * pc.meanCycle) := by ring
  have hint : Integrable (fun s : ℝ≥0 ↦ Real.exp (-(ω * (s : ℝ)))) pc.ggBatchSojournLaw :=
    TauCeti.integrable_exp_neg_mul _ hω.le
  have hωδ (x : ℝ) : ω + δ x =
      ω + pc.lam - pc.lam * pc.pgfK (1 - pc.arrivalCDF x + pc.arrivalCDF x * pc.lstB ω) := by
    dsimp only [δ]; ring
  rw [ggBatchSojournLaw_def] at hint
  rw [TauCeti.laplaceTransform_apply, ggBatchSojournLaw_def,
    Measure.integral_bind pc.measurable_ggBatchSojournCondLaw.aemeasurable hint,
    integral_congr_ae (g := fun p : ℕ × ℝ ↦ pc.lstB ω ^ p.1 * g p.2)
      (pc.ae_snd_mem_Icc_batchMaxJointMeasure.mono fun p hp ↦ by
        rw [← TauCeti.laplaceTransform_apply, pc.laplaceTransform_ggBatchSojournCondLaw p.1 hp hω]
        dsimp only [g]; rw [hωδ p.2]; dsimp only [δ]; ring),
    pc.integral_batchMaxJointMeasure_mul_pow (pc.lstB_nonneg ω) (pc.lstB_le_one hω.le)
      hg_meas hg_bdd, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  dsimp only [g]; rw [hωδ x]; dsimp only [δ]; ring

private lemma batchMaxJointMeasure_fst_moment (pc : PollingCircle) :
    Integrable (fun p : ℕ × ℝ ↦ (p.1 : ℝ)) pc.batchMaxJointMeasure ∧
      ∫ p : ℕ × ℝ, (p.1 : ℝ) ∂pc.batchMaxJointMeasure = pc.meanBatch := by
  let castNN : ℕ → ℝ≥0 := fun k ↦ k
  have hm_cast : Measurable castNN := Measurable.of_discrete
  let ν₁ : Measure ℝ≥0 := (pc.batchMaxJointMeasure.map Prod.fst).map castNN
  let ν₂ : Measure ℝ≥0 := pc.batchLaw.map castNN
  have _ : IsProbabilityMeasure (pc.batchMaxJointMeasure.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure ν₁ :=
    (Measure.isProbabilityMeasure_map_iff hm_cast.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure ν₂ :=
    (Measure.isProbabilityMeasure_map_iff hm_cast.aemeasurable).mpr inferInstance
  have hν_eq : ν₁ = ν₂ := TauCeti.Measure.ext_of_forall_laplaceTransform_natCast_eq fun n ↦ by
    rcases n with _ | m
    · simp [TauCeti.laplaceTransform_zero]
    · let φ : ℝ := Real.exp (-(((m + 1 : ℕ) : ℝ)))
      have hφ0 : 0 ≤ φ := (Real.exp_pos _).le
      have hφ_lt : φ < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
      have hpow_eq (k : ℕ) : Real.exp (-(((m + 1 : ℕ) : ℝ) * ((castNN k : ℝ≥0) : ℝ))) = φ ^ k := by
        simp only [castNN, φ, NNReal.coe_natCast, ← Real.exp_nat_mul]; congr 1; ring
      have h1 := pc.integral_batchMaxJointMeasure_mul_pow hφ0 hφ_lt.le
        (g := fun _ ↦ (1 : ℝ)) measurable_const ⟨1, fun _ _ ↦ by norm_num⟩
      simp only [mul_one] at h1
      have hmul1 : ∫ p : ℕ × ℝ, φ ^ p.1 ∂pc.batchMaxJointMeasure =
          ∫ x in (0 : ℝ)..1, pc.pi x * (φ * pc.pgfKDeriv (circleIntegral 0 x pc.pi * φ)) := by
        rw [h1, intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le zero_le_one]
        exact setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by
          rw [circleIntegral_of_le hx.1.le, pc.arrivalCDF_eq_integral ⟨hx.1.le, hx.2⟩]; ring
      have hF_cont : ContinuousOn (fun w : ℝ ↦ φ * pc.pgfKDeriv (w * φ)) (Set.Icc (0 : ℝ) 1) :=
        continuousOn_const.mul (pc.continuousOn_pgfKDeriv.comp
          (continuous_id.continuousOn.mul continuousOn_const) fun w hw ↦
            ⟨mul_nonneg hw.1 hφ0, by nlinarith [hw.2]⟩)
      have h_lhs : TauCeti.laplaceTransform ν₁ ((m + 1 : ℕ) : ℝ) =
          ∫ p : ℕ × ℝ, φ ^ p.1 ∂pc.batchMaxJointMeasure := by
        rw [TauCeti.laplaceTransform_apply, integral_map hm_cast.aemeasurable (by fun_prop),
          integral_map measurable_fst.aemeasurable (by fun_prop)]
        exact integral_congr_ae (ae_of_all _ fun p ↦ hpow_eq p.1)
      have h_rhs : TauCeti.laplaceTransform ν₂ ((m + 1 : ℕ) : ℝ) = pc.pgfK φ := by
        rw [TauCeti.laplaceTransform_apply, integral_map hm_cast.aemeasurable (by fun_prop),
          integral_congr_ae (ae_of_all _ fun k ↦ hpow_eq k), ← TauCeti.Probability.pgf_def]
        exact (pc.pgfK_def φ).symm
      rw [h_lhs, h_rhs, hmul1,
        integral_pi_mul_comp_circleIntegral_eq (u := 0) ⟨le_rfl, zero_le_one⟩
          pc.pi_intervalIntegrable pc.hpi_nonneg pc.hpi_int hF_cont,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ pc.pgfK (t * φ))
          (f' := fun w : ℝ ↦ φ * pc.pgfKDeriv (w * φ))
          (fun w hw ↦ by
            rw [Set.uIcc_of_le zero_le_one] at hw
            have hwφ : w * φ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by nlinarith [hw.1], by nlinarith [hw.2]⟩
            have hlin : HasDerivAt (fun t : ℝ ↦ t * φ) φ w := by
              simpa using (hasDerivAt_id w).mul_const φ
            simpa only [Function.comp_def, mul_comm] using (pc.hasDerivAt_pgfK hwφ).comp w hlin)
          ((Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hF_cont).intervalIntegrable)]
      simp
  have hmap_fst : pc.batchMaxJointMeasure.map Prod.fst = pc.batchLaw := by
    ext s _
    have hs'_meas : MeasurableSet (castNN '' s) := (s.to_countable.image castNN).measurableSet
    have hpre : castNN ⁻¹' (castNN '' s) = s := Set.preimage_image_eq s Nat.cast_injective
    dsimp only [ν₁, ν₂] at hν_eq
    rw [← hpre, ← Measure.map_apply hm_cast hs'_meas, hν_eq, Measure.map_apply hm_cast hs'_meas]
  refine ⟨(integrable_map_measure (by fun_prop) measurable_fst.aemeasurable).mp
    (hmap_fst.symm ▸ pc.integrable_natCast_batchLaw), ?_⟩
  rw [meanBatch_def, ← hmap_fst, integral_map measurable_fst.aemeasurable (by fun_prop)]

private def coeAddHom : ℝ≥0 →+ ℝ where
  toFun := (↑)
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma coeAddHom_apply (x : ℝ≥0) : coeAddHom x = (x : ℝ) := rfl

private lemma ggBatchSojournCondLaw_moment (pc : PollingCircle) (k : ℕ) (x : ℝ) :
    Integrable (fun s : ℝ≥0 ↦ (s : ℝ)) (pc.ggBatchSojournCondLaw k x) ∧
      ∫ s : ℝ≥0, (s : ℝ) ∂(pc.ggBatchSojournCondLaw k x) =
        pc.meanResidualCycle + (k : ℝ) * pc.meanService + (Real.toNNReal (pc.α * x) : ℝ) +
          pc.rho * pc.meanSizeBiasedCycle * pc.arrivalCDF x := by
  let μ : Measure ℝ := pc.serviceLaw.map coeAddHom
  have hm : Measurable (coeAddHom : ℝ≥0 → ℝ) := measurable_subtype_coe
  have hmap_int (ν : Measure ℝ≥0) : ∫ w : ℝ≥0, (w : ℝ) ∂ν = ∫ y : ℝ, y ∂(ν.map coeAddHom) := by
    simpa [coeAddHom_apply] using
      (integral_map hm.aemeasurable (μ := ν) (f := id) aestronglyMeasurable_id).symm
  have hμ_int : Integrable id μ :=
    (integrable_map_measure aestronglyMeasurable_id hm.aemeasurable).mpr
      pc.integrable_coe_serviceLaw
  have hserv_int : Integrable (fun w : ℝ≥0 ↦ (w : ℝ)) (pc.serviceLaw.convolutionPower k) :=
    (integrable_map_measure aestronglyMeasurable_id hm.aemeasurable).mp
      ((Measure.map_convolutionPower pc.serviceLaw coeAddHom hm k).symm ▸
        μ.integrable_id_convolutionPower hμ_int k)
  have hserv_mean : ∫ w : ℝ≥0, (w : ℝ) ∂(pc.serviceLaw.convolutionPower k) =
      (k : ℝ) * pc.meanService := by
    rw [hmap_int, Measure.map_convolutionPower pc.serviceLaw coeAddHom hm k,
      μ.integral_id_convolutionPower hμ_int k, nsmul_eq_mul, ← hmap_int, ← meanService_def]
  have h := pc.integrable_and_integral_ageResidualBind (cν := pc.rho * pc.arrivalCDF x)
    (fun _ ↦ inferInstance) (pc.measurable_arrivalMaskedWorkMeasure (pc.arrivalCDF x))
    (Real.toNNReal (pc.α * x)) hserv_int
    (pc.integrable_coe_arrivalMaskedWorkMeasure (pc.arrivalCDF x))
    (fun t ↦ by
      rw [pc.integral_coe_arrivalMaskedWorkMeasure
        ⟨pc.arrivalCDF_nonneg x, pc.arrivalCDF_le_one x⟩ t]
      ring)
  rw [← pc.ggBatchSojournCondLaw_def k x] at h
  exact ⟨h.1, by rw [h.2, hserv_mean]; ring⟩

/-- Mean globally gated batch sojourn time $\mathbb{E}[S^B]$. -/
def meanGGBatchSojourn (pc : PollingCircle) : ℝ := ∫ s : ℝ≥0, (s : ℝ) ∂pc.ggBatchSojournLaw

/-- Definitional formula for `PollingCircle.meanGGBatchSojourn`. -/
theorem meanGGBatchSojourn_def (pc : PollingCircle) :
    pc.meanGGBatchSojourn = ∫ s : ℝ≥0, (s : ℝ) ∂pc.ggBatchSojournLaw := (rfl)

/-- First-moment integrability of `pc.ggBatchSojournLaw`. -/
lemma integrable_coe_ggBatchSojournLaw (pc : PollingCircle) :
    Integrable (fun s : ℝ≥0 ↦ (s : ℝ)) pc.ggBatchSojournLaw := by
  rw [ggBatchSojournLaw_def,
    Measure.integrable_bind_iff pc.measurable_ggBatchSojournCondLaw
      measurable_coe_nnreal_real.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun p ↦ (pc.ggBatchSojournCondLaw_moment p.1 p.2).1, ?_⟩
  have hmaj : Integrable (fun p : ℕ × ℝ ↦ pc.meanResidualCycle + (p.1 : ℝ) * pc.meanService +
        pc.α + pc.rho * pc.meanSizeBiasedCycle) pc.batchMaxJointMeasure :=
    (((integrable_const _).add (pc.batchMaxJointMeasure_fst_moment.1.mul_const _)).add
      (integrable_const _)).add (integrable_const _)
  have hm_fn : Measurable (fun p : ℕ × ℝ ↦
      pc.meanResidualCycle + (p.1 : ℝ) * pc.meanService + (Real.toNNReal (pc.α * p.2) : ℝ) +
        pc.rho * pc.meanSizeBiasedCycle * pc.arrivalCDF p.2) :=
    (((measurable_const.add ((Measurable.of_discrete.comp measurable_fst).mul measurable_const)).add
      (measurable_coe_nnreal_real.comp
        (measurable_real_toNNReal.comp (measurable_const.mul measurable_snd)))).add
      (measurable_const.mul (pc.measurable_arrivalCDF_local.comp measurable_snd)))
  have hfn_eq : (fun p : ℕ × ℝ ↦ ∫ s : ℝ≥0, ‖(s : ℝ)‖ ∂pc.ggBatchSojournCondLaw p.1 p.2) =
      fun p : ℕ × ℝ ↦ pc.meanResidualCycle + (p.1 : ℝ) * pc.meanService +
        (Real.toNNReal (pc.α * p.2) : ℝ) +
        pc.rho * pc.meanSizeBiasedCycle * pc.arrivalCDF p.2 := funext fun p ↦ by
    simp_rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
    exact (pc.ggBatchSojournCondLaw_moment p.1 p.2).2
  rw [hfn_eq]
  refine hmaj.mono' hm_fn.aestronglyMeasurable (pc.ae_snd_mem_Icc_batchMaxJointMeasure.mono
    fun p hp ↦ ?_)
  have hr_nn : 0 ≤ pc.meanResidualCycle := integral_nonneg fun q ↦ q.2.coe_nonneg
  have h1_nn : 0 ≤ (p.1 : ℝ) * pc.meanService :=
    mul_nonneg (Nat.cast_nonneg _) pc.meanService_pos.le
  have h2_le : (Real.toNNReal (pc.α * p.2) : ℝ) ≤ pc.α :=
    (Real.coe_toNNReal _ (mul_nonneg pc.hα.le hp.1)).trans_le (mul_le_of_le_one_right pc.hα.le hp.2)
  have h3_le : pc.rho * pc.meanSizeBiasedCycle * pc.arrivalCDF p.2 ≤
      pc.rho * pc.meanSizeBiasedCycle :=
    mul_le_of_le_one_right (mul_nonneg pc.rho_pos.le pc.meanSizeBiasedCycle_nonneg)
      (pc.arrivalCDF_le_one p.2)
  rw [Real.norm_of_nonneg (add_nonneg (add_nonneg (add_nonneg hr_nn h1_nn) (NNReal.coe_nonneg _))
    (mul_nonneg (mul_nonneg pc.rho_pos.le pc.meanSizeBiasedCycle_nonneg)
      (pc.arrivalCDF_nonneg p.2)))]
  linarith

/-- Exact mean batch sojourn time under the globally gated discipline:
$\mathbb{E}[S^B] = \mathbb{E}[B]\mathbb{E}[K] + \mathbb{E}[C_R] + \alpha -
\alpha \int_0^1 \tilde{K}(\Pi(x))\,\mathrm{d}x + \rho \mathbb{E}[C^*]\mathbb{E}[K/(K+1)]$. -/
theorem meanGGBatchSojourn_eq (pc : PollingCircle) :
    pc.meanGGBatchSojourn =
      pc.meanService * pc.meanBatch + pc.meanResidualCycle +
        pc.α - pc.α * (∫ x in (0 : ℝ)..1, pc.pgfK (pc.arrivalCDF x)) +
        pc.rho * pc.meanSizeBiasedCycle * pc.batchRatioMean := by
  have hint := pc.integrable_coe_ggBatchSojournLaw
  rw [ggBatchSojournLaw_def] at hint
  rw [meanGGBatchSojourn_def, ggBatchSojournLaw_def,
    Measure.integral_bind pc.measurable_ggBatchSojournCondLaw.aemeasurable hint,
    integral_congr_ae (pc.ae_snd_mem_Icc_batchMaxJointMeasure.mono fun p hp ↦ by
      rw [(pc.ggBatchSojournCondLaw_moment p.1 p.2).2,
        Real.coe_toNNReal _ (mul_nonneg pc.hα.le hp.1)])]
  have h_id_int : Integrable (fun p : ℕ × ℝ ↦ p.2) pc.batchMaxJointMeasure :=
    ⟨measurable_snd.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 1)
      (pc.ae_snd_mem_Icc_batchMaxJointMeasure.mono fun p hp ↦ by
        rw [Real.norm_of_nonneg hp.1]; exact hp.2)⟩
  have h_cdf_int : Integrable (fun p : ℕ × ℝ ↦ pc.arrivalCDF p.2) pc.batchMaxJointMeasure :=
    ⟨(pc.measurable_arrivalCDF_local.comp measurable_snd).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (C := 1) (ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (pc.arrivalCDF_nonneg p.2)]; exact pc.arrivalCDF_le_one p.2)⟩
  have h_id_eq : ∫ p : ℕ × ℝ, p.2 ∂pc.batchMaxJointMeasure =
      1 - ∫ x in (0 : ℝ)..1, pc.pgfK (pc.arrivalCDF x) := by
    have h1 := pc.integral_batchMaxJointMeasure_mul_pow zero_le_one le_rfl (g := id) measurable_id
      ⟨1, fun x hx ↦ by rw [id_eq, abs_of_nonneg hx.1]; exact hx.2⟩
    simp only [one_pow, one_mul, mul_one, id_eq] at h1
    rw [h1, ← pc.integral_id_maxLocationMeasure_eq]
    exact intervalIntegral.integral_congr fun x _ ↦ by rw [maxCustomerArcDensity_def]; ring
  have h_cdf_eq : ∫ p : ℕ × ℝ, pc.arrivalCDF p.2 ∂pc.batchMaxJointMeasure = pc.batchRatioMean := by
    have h1 := pc.integral_batchMaxJointMeasure_mul_pow zero_le_one le_rfl
      (g := pc.arrivalCDF) pc.measurable_arrivalCDF_local
      ⟨1, fun x _ ↦ by rw [abs_of_nonneg (pc.arrivalCDF_nonneg x)]; exact pc.arrivalCDF_le_one x⟩
    simp only [one_pow, one_mul, mul_one] at h1
    rw [h1, ← pc.integral_maxCustomerArcDensity_mul_arrivalCDF_eq]
    exact intervalIntegral.integral_congr fun x _ ↦ by rw [maxCustomerArcDensity_def]
  have h12 : Integrable (fun p : ℕ × ℝ ↦ pc.meanResidualCycle + (p.1 : ℝ) * pc.meanService)
      pc.batchMaxJointMeasure :=
    (integrable_const _).add (pc.batchMaxJointMeasure_fst_moment.1.mul_const _)
  have h123 : Integrable
      (fun p : ℕ × ℝ ↦ (pc.meanResidualCycle + (p.1 : ℝ) * pc.meanService) + pc.α * p.2)
      pc.batchMaxJointMeasure := h12.add (h_id_int.const_mul pc.α)
  rw [integral_add h123 (h_cdf_int.const_mul _),
    integral_add h12 (h_id_int.const_mul _),
    integral_add (integrable_const _) (pc.batchMaxJointMeasure_fst_moment.1.mul_const _),
    integral_mul_const, integral_const_mul, integral_const_mul,
    pc.batchMaxJointMeasure_fst_moment.2, h_id_eq, h_cdf_eq,
    integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
  ring

/-- Difference of mean batch sojourn times across two `PollingCircle` instances sharing
`(α, lam, batchLaw, serviceLaw)`. -/
theorem meanGGBatchSojourn_sub_of_params {pc₁ pc₂ : PollingCircle}
    (hα : pc₁.α = pc₂.α) (hlam : pc₁.lam = pc₂.lam)
    (hbatch : pc₁.batchLaw = pc₂.batchLaw) (hserv : pc₁.serviceLaw = pc₂.serviceLaw) :
    pc₁.meanGGBatchSojourn - pc₂.meanGGBatchSojourn =
      pc₁.α * ((∫ x in (0 : ℝ)..1, pc₂.pgfK (pc₂.arrivalCDF x)) -
        (∫ x in (0 : ℝ)..1, pc₁.pgfK (pc₁.arrivalCDF x))) := by
  have hmB : pc₁.meanService = pc₂.meanService := by rw [meanService_def, meanService_def, hserv]
  have hmK : pc₁.meanBatch = pc₂.meanBatch := by rw [meanBatch_def, meanBatch_def, hbatch]
  have hrho : pc₁.rho = pc₂.rho := by rw [rho_def, rho_def, hlam, hmK, hmB]
  have hmR : pc₁.meanResidualCycle = pc₂.meanResidualCycle := by
    rw [meanResidualCycle_def, meanResidualCycle_def,
      ggAgeResidualLaw_congr_of_params hα hlam hbatch hserv]
  have hmS : pc₁.meanSizeBiasedCycle = pc₂.meanSizeBiasedCycle := by
    rw [meanSizeBiasedCycle_def, meanSizeBiasedCycle_def,
      sizeBiasedCycleLaw_congr_of_params hα hlam hbatch hserv]
  have hrat : pc₁.batchRatioMean = pc₂.batchRatioMean := by
    rw [batchRatioMean_def, batchRatioMean_def, hbatch]
  rw [pc₁.meanGGBatchSojourn_eq, pc₂.meanGGBatchSojourn_eq, ← hα, ← hmB, ← hmK, ← hrho,
    ← hmR, ← hmS, ← hrat]
  ring

/-- Spatial lower bound on the mean batch sojourn time (`X^B → 0`). -/
theorem le_meanGGBatchSojourn (pc : PollingCircle) :
    pc.meanService * pc.meanBatch + pc.meanResidualCycle +
      pc.rho * pc.meanSizeBiasedCycle * pc.batchRatioMean ≤ pc.meanGGBatchSojourn := by
  have hEX_nn : 0 ≤ 1 - ∫ x in (0 : ℝ)..1, pc.pgfK (pc.arrivalCDF x) := by
    rw [← pc.integral_id_maxLocationMeasure_eq]
    refine intervalIntegral.integral_nonneg zero_le_one fun x hx ↦ mul_nonneg hx.1 ?_
    rw [maxCustomerArcDensity_def]
    exact mul_nonneg (pc.hpi_nonneg x hx) (pc.pgfKDeriv_nonneg (pc.arrivalCDF_nonneg x))
  have hαEX_nn := mul_nonneg pc.hα.le hEX_nn
  rw [pc.meanGGBatchSojourn_eq]; linarith

/-- Mean difference $\mathbb{E}[D] - \mathbb{E}[S^B]$ between the globally gated time to delivery
and batch sojourn time. -/
theorem meanGGDelivery_sub_meanGGBatchSojourn (pc : PollingCircle) :
    pc.meanGGDelivery - pc.meanGGBatchSojourn =
      pc.α * (∫ x in (0 : ℝ)..1, pc.pgfK (pc.arrivalCDF x)) +
        pc.rho * pc.meanSizeBiasedCycle * pc.invBatchSuccMean := by
  rw [pc.meanGGDelivery_eq_first, pc.meanGGBatchSojourn_eq, pc.rho_def,
    show pc.invBatchSuccMean = 1 - pc.batchRatioMean by
      linarith [pc.invBatchSuccMean_add_batchRatioMean]]
  ring

/-- The mean batch sojourn time never exceeds the mean time to delivery under the globally gated
discipline. -/
theorem meanGGBatchSojourn_le_meanGGDelivery (pc : PollingCircle) :
    pc.meanGGBatchSojourn ≤ pc.meanGGDelivery := by
  have hint_nn : 0 ≤ ∫ x in (0 : ℝ)..1, pc.pgfK (pc.arrivalCDF x) :=
    intervalIntegral.integral_nonneg zero_le_one fun x _ ↦
      pc.pgfK_nonneg (pc.arrivalCDF_nonneg x)
  have hdiff : 0 ≤ pc.meanGGDelivery - pc.meanGGBatchSojourn := by
    rw [pc.meanGGDelivery_sub_meanGGBatchSojourn]
    exact add_nonneg (mul_nonneg pc.hα.le hint_nn)
      (mul_nonneg (mul_nonneg pc.rho_pos.le pc.meanSizeBiasedCycle_nonneg)
        pc.invBatchSuccMean_nonneg)
  linarith

end PollingCircle

end Papers.arxiv_2503_04448
