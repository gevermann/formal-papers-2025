module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut H. Pitters, "Levy's second arcsine
   law via the ballot theorem", arXiv:2505.12374, https://arxiv.org/abs/2505.12374. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.ReflectionHitting.FirstPassage
public import PaperLib.Probability.FunctionalLimit.BrownianGluing
public import PaperLib.Probability.FunctionalLimit.PathFunctionals
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.UniformOn
public import TauCeti.Probability.Distributions.Arcsine.PDF
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic
public import TauCeti.Probability.Renewal.Basic

/-!
# Definitions for *Lévy's second arcsine law via the ballot theorem* (`arXiv:2505.12374`)

This module defines the core mathematical objects of Helmut H. Pitters, *Lévy's second arcsine
law via the ballot theorem* (`arXiv:2505.12374`), connected to canonical carriers in `Mathlib`,
`TauCeti`, and `PaperLib`:

1. **Occupation time of a continuous-time process** (`occupationTime`, `unitOccupationTime`),
   corresponding to equation `\eqref{def:occupation_time}` (`main2.tex:67-69`):
   $$t^{-1} \int_0^t \mathbf{1}_{(0, \infty)}(B_s) \, ds,$$
   with its bridge to `ContinuousMap.posOccupation` on `C(unitInterval, ℝ)`.
2. **Drifted Brownian motion and asymmetric Laplace / negative-binomial parameters**
   (`driftedBrownianMotion`, `driftParamKappa`, `driftSuccessProb`), corresponding to Remark 6
   (`main2.tex:178-184`), bridged to `ProbabilityTheory.driftedBrownian`.
3. **Ballot vote sequences and Rademacher walk stopping times**
   (`countedSequence`, `staysPositive`, `staysNonneg`, `walkPrefixSum`, `blackBallCount`,
   `blackBallHittingTime`), corresponding to Theorem 2 (`\label{thm:ballot}`, `main2.tex:86-90`)
   and the colored-ball drawing representation in the Second Step (`main2.tex:140-153`).
-/

public section

noncomputable section

namespace Papers.arxiv_2505_12374

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

variable {Ω : Type*}

/-! ### Positive indicator and occupation time on `[0, t]` (`\eqref{def:occupation_time}`) -/

/-- The indicator function $\mathbf{1}_{(0, \infty)} : \mathbb{R} \to \mathbb{R}$ equal to $1$ on
$(0, \infty)$ and $0$ on $(-\infty, 0]$ (`main2.tex:68-70`). -/
def posIndicator (x : ℝ) : ℝ :=
  (Set.Ioi (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) x

theorem posIndicator_def (x : ℝ) :
    posIndicator x = (Set.Ioi (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) x := by rfl

@[simp]
theorem posIndicator_of_pos {x : ℝ} (hx : 0 < x) : posIndicator x = 1 :=
  Set.indicator_of_mem hx _

@[simp]
theorem posIndicator_of_nonpos {x : ℝ} (hx : x ≤ 0) : posIndicator x = 0 :=
  Set.indicator_of_notMem (not_lt.mpr hx) _

theorem posIndicator_eq_ite (x : ℝ) :
    posIndicator x = if 0 < x then 1 else 0 := by
  by_cases hx : 0 < x
  · simp [hx]
  · simp [le_of_not_gt hx, hx]

theorem posIndicator_nonneg (x : ℝ) : 0 ≤ posIndicator x := by
  rw [posIndicator_eq_ite]
  split_ifs <;> norm_num

theorem posIndicator_le_one (x : ℝ) : posIndicator x ≤ 1 := by
  rw [posIndicator_eq_ite]
  split_ifs <;> norm_num

@[simp]
theorem posIndicator_sq (x : ℝ) : posIndicator x * posIndicator x = posIndicator x := by
  rw [posIndicator_eq_ite]
  split_ifs <;> norm_num

@[simp]
theorem posIndicator_pow {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    posIndicator x ^ m = posIndicator x := by
  rcases Nat.exists_eq_add_of_le' hm with ⟨k, rfl⟩
  rw [posIndicator_eq_ite]
  split_ifs <;> simp

@[simp]
theorem posIndicator_mul_pos {c : ℝ} (hc : 0 < c) (x : ℝ) :
    posIndicator (c * x) = posIndicator x := by
  simp only [posIndicator_eq_ite, mul_pos_iff_of_pos_left hc]

@[fun_prop]
theorem measurable_posIndicator : Measurable posIndicator :=
  measurable_const.indicator measurableSet_Ioi

/-- **Proportion of time spent above zero during $[0, t]$** (`\eqref{def:occupation_time}`,
`main2.tex:67-69`):
`occupationTime B t ω = t⁻¹ * ∫ s in (0 : ℝ)..t, posIndicator (B s.toNNReal ω)`. -/
def occupationTime (B : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  t⁻¹ * ∫ s in (0 : ℝ)..t, posIndicator (B s.toNNReal ω)

theorem occupationTime_def (B : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) :
    occupationTime B t ω = t⁻¹ * ∫ s in (0 : ℝ)..t, posIndicator (B s.toNNReal ω) := by rfl

@[simp]
theorem occupationTime_apply (B : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) :
    occupationTime B t ω = t⁻¹ * ∫ s in (0 : ℝ)..t, posIndicator (B s.toNNReal ω) := by rfl

/-- The occupation time on the unit interval $[0, 1]$ (`main2.tex:93, 98`):
$$\int_0^1 \mathbf{1}_{(0, \infty)}(B_s(\omega)) \, ds.$$ -/
def unitOccupationTime (B : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ :=
  occupationTime B 1 ω

theorem unitOccupationTime_def (B : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    unitOccupationTime B ω = occupationTime B 1 ω := by rfl

@[simp]
theorem unitOccupationTime_apply (B : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    unitOccupationTime B ω = ∫ s in (0 : ℝ)..1, posIndicator (B s.toNNReal ω) := by
  simp [unitOccupationTime, occupationTime]

theorem occupationTime_one (B : ℝ≥0 → Ω → ℝ) :
    occupationTime B 1 = unitOccupationTime B := by rfl

theorem occupationTime_zero (B : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    occupationTime B 0 ω = 0 := by
  simp [occupationTime]

/-- For a sample-continuous process $B$, the unit occupation time `unitOccupationTime B ω` agrees
with `ContinuousMap.posOccupation` applied to the restriction `unitIntervalRestrict B hcont ω`
on $C([0, 1], \mathbb{R})$. -/
theorem unitOccupationTime_eq_posOccupation {B : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous (fun t ↦ B t ω)) (ω : Ω) :
    unitOccupationTime B ω =
      ContinuousMap.posOccupation (ProbabilityTheory.unitIntervalRestrict B hcont ω) := by
  rw [unitOccupationTime_apply, ContinuousMap.posOccupation_def]
  have hcongr :
      (∫ t : unitInterval, posIndicator (B (t : ℝ).toNNReal ω)) =
        ∫ t : unitInterval,
          (Set.Ioi (0 : ℝ)).indicator 1 ((ProbabilityTheory.unitIntervalRestrict B hcont ω) t) := by
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht_nn : (t : ℝ).toNNReal = ⟨(t : ℝ), ht0⟩ := Real.toNNReal_of_nonneg ht0
    rw [posIndicator_def, ProbabilityTheory.unitIntervalRestrict_apply, ht_nn]
    rfl
  rw [← hcongr]
  change (∫ s in (0 : ℝ)..1, posIndicator (B s.toNNReal ω)) =
    ∫ t : unitInterval, posIndicator (B (t : ℝ).toNNReal ω) ∂Measure.comap Subtype.val volume
  rw [integral_subtype_comap measurableSet_Icc (fun s : ℝ ↦ posIndicator (B s.toNNReal ω)),
    intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]

/-- Every bounded measurable composition with a continuous path is integrable on any compact set. -/
theorem integrableOn_posIndicator_comp_path {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (fun s : ℝ≥0 ↦ B s ω)) {K : Set ℝ} (hK : IsCompact K) :
    IntegrableOn (fun s : ℝ ↦ posIndicator (B s.toNNReal ω)) K volume := by
  have hm : Measurable (fun s : ℝ ↦ posIndicator (B s.toNNReal ω)) :=
    measurable_posIndicator.comp (hcont.measurable.comp continuous_real_toNNReal.measurable)
  have : Fact (volume K < ∞) := ⟨hK.measure_lt_top⟩
  refine ⟨hm.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 1) <|
    ae_of_all _ fun s ↦ ?_⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (posIndicator_nonneg _)]
  exact posIndicator_le_one _

/-- Every bounded measurable composition with a continuous path is interval integrable on
$[a, b]$. -/
theorem intervalIntegrable_posIndicator_comp_path {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (fun s : ℝ≥0 ↦ B s ω)) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ posIndicator (B s.toNNReal ω)) volume a b :=
  (integrableOn_posIndicator_comp_path hcont isCompact_uIcc).intervalIntegrable

/-- For $t \ge 0$, the occupation time is nonnegative (`0 ≤ occupationTime B t ω`). -/
theorem occupationTime_nonneg (B : ℝ≥0 → Ω → ℝ) {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    0 ≤ occupationTime B t ω := by
  rw [occupationTime_apply]
  refine mul_nonneg (inv_nonneg.mpr ht) ?_
  exact intervalIntegral.integral_nonneg ht fun s _ ↦ posIndicator_nonneg _

/-- For $t > 0$ and continuous path $s \mapsto B_s(\omega)$, the occupation time is at most $1$. -/
theorem occupationTime_le_one {B : ℝ≥0 → Ω → ℝ} {t : ℝ} (ht : 0 < t) {ω : Ω}
    (hcont : Continuous (fun s : ℝ≥0 ↦ B s ω)) :
    occupationTime B t ω ≤ 1 := by
  rw [occupationTime_apply, inv_mul_le_iff₀ ht, mul_one]
  calc
    (∫ s in (0 : ℝ)..t, posIndicator (B s.toNNReal ω)) ≤
        ∫ _ in (0 : ℝ)..t, (1 : ℝ) := by
      refine intervalIntegral.integral_mono_on ht.le
        (intervalIntegrable_posIndicator_comp_path hcont 0 t)
        intervalIntegrable_const fun s _ ↦ posIndicator_le_one _
    _ = t := by simp

theorem unitOccupationTime_nonneg (B : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    0 ≤ unitOccupationTime B ω :=
  occupationTime_nonneg B zero_le_one ω

theorem unitOccupationTime_le_one {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (fun s : ℝ≥0 ↦ B s ω)) :
    unitOccupationTime B ω ≤ 1 :=
  occupationTime_le_one zero_lt_one hcont

theorem unitOccupationTime_mem_Icc {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (fun s : ℝ≥0 ↦ B s ω)) :
    unitOccupationTime B ω ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨unitOccupationTime_nonneg B ω, unitOccupationTime_le_one hcont⟩

theorem occupationTime_mem_Icc {B : ℝ≥0 → Ω → ℝ} {t : ℝ} (ht : 0 < t) {ω : Ω}
    (hcont : Continuous (fun s : ℝ≥0 ↦ B s ω)) :
    occupationTime B t ω ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨occupationTime_nonneg B ht.le ω, occupationTime_le_one ht hcont⟩

/-- Measurability of `unitOccupationTime B` for a process with continuous paths and measurable
evaluations. -/
theorem measurable_unitOccupationTime [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous (fun t ↦ B t ω)) (hmeas : ∀ t, Measurable (B t)) :
    Measurable (unitOccupationTime B) := by
  have heq : unitOccupationTime B =
      ContinuousMap.posOccupation ∘ ProbabilityTheory.unitIntervalRestrict B hcont :=
    funext (unitOccupationTime_eq_posOccupation hcont)
  rw [heq]
  exact ContinuousMap.measurable_posOccupation.comp
    (ProbabilityTheory.measurable_unitIntervalRestrict hcont hmeas)

/-- Deterministic scaling identity for `occupationTime`: for $t > 0$, rescaling time by $t$ and
space by any positive factor $c > 0$ expresses `occupationTime B t ω` as the unit occupation time
of the rescaled process $u \mapsto c \cdot B_{t u}(\omega)$ (`main2.tex:93`). -/
theorem occupationTime_eq_unitOccupationTime_rescaled (B : ℝ≥0 → Ω → ℝ) {t c : ℝ}
    (ht : 0 < t) (hc : 0 < c) (ω : Ω) :
    occupationTime B t ω =
      unitOccupationTime (fun u ω' ↦ c * B (⟨t, ht.le⟩ * u) ω') ω := by
  rw [occupationTime_apply, unitOccupationTime_apply]
  have hcomp :=
    intervalIntegral.integral_comp_mul_right (fun s : ℝ ↦ posIndicator (B s.toNNReal ω))
      (a := (0 : ℝ)) (b := 1) ht.ne'
  simp only [zero_mul, one_mul, smul_eq_mul] at hcomp
  rw [← hcomp]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hu
  have hu0 : 0 ≤ u := hu.1
  have htu : (u * t).toNNReal = ⟨t, ht.le⟩ * u.toNNReal := by
    ext
    change max (u * t) 0 = t * max u 0
    rw [max_eq_left (mul_nonneg hu0 ht.le), max_eq_left hu0, mul_comm]
  rw [posIndicator_mul_pos hc, htu]

/-- Measurability of `occupationTime B t` for $t > 0$. -/
theorem measurable_occupationTime [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous (fun s ↦ B s ω)) (hmeas : ∀ s, Measurable (B s))
    {t : ℝ} (ht : 0 < t) :
    Measurable (occupationTime B t) := by
  have heq : occupationTime B t =
      unitOccupationTime (fun u ω ↦ (1 : ℝ) * B (⟨t, ht.le⟩ * u) ω) :=
    funext (occupationTime_eq_unitOccupationTime_rescaled B ht zero_lt_one)
  rw [heq]
  refine measurable_unitOccupationTime
    (fun ω ↦ continuous_const.mul ((hcont ω).comp (continuous_const.mul continuous_id)))
    (fun u ↦ measurable_const.mul (hmeas (⟨t, ht.le⟩ * u)))

/-! ### Drifted Brownian motion and Remark 6 parameters (`main2.tex:178-184`) -/

/-- **Brownian motion with drift $\mu$** (`main2.tex:179`):
$$B^{(\mu)}_t(\omega) \coloneqq B_t(\omega) + \mu t.$$ -/
def driftedBrownianMotion (B : ℝ≥0 → Ω → ℝ) (μ : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  B t ω + μ * (t : ℝ)

theorem driftedBrownianMotion_def (B : ℝ≥0 → Ω → ℝ) (μ : ℝ) (t : ℝ≥0) (ω : Ω) :
    driftedBrownianMotion B μ t ω = B t ω + μ * (t : ℝ) := by rfl

@[simp]
theorem driftedBrownianMotion_apply (B : ℝ≥0 → Ω → ℝ) (μ : ℝ) (t : ℝ≥0) (ω : Ω) :
    driftedBrownianMotion B μ t ω = B t ω + μ * (t : ℝ) := by rfl

@[simp]
theorem driftedBrownianMotion_zero_drift (B : ℝ≥0 → Ω → ℝ) :
    driftedBrownianMotion B 0 = B := by
  ext t ω
  simp [driftedBrownianMotion]

/-- Bridge between `driftedBrownianMotion B μ` and `ProbabilityTheory.driftedBrownian μ 1 B`
from `PaperLib.Probability.BrownianMotion.ReflectionHitting.FirstPassage`. -/
theorem driftedBrownianMotion_eq_driftedBrownian (B : ℝ≥0 → Ω → ℝ) (μ : ℝ) (t : ℝ≥0) (ω : Ω) :
    driftedBrownianMotion B μ t ω = ProbabilityTheory.driftedBrownian μ 1 B t ω := by
  rw [driftedBrownianMotion_apply, ProbabilityTheory.driftedBrownian_apply]
  ring

/-- The asymmetric Laplace scale parameter
$\kappa(\mu) \coloneqq (\sqrt{2 + \mu^2} - \mu) / \sqrt{2}$ for Brownian motion with drift $\mu$
(`main2.tex:179`). -/
def driftParamKappa (μ : ℝ) : ℝ :=
  (√(2 + μ ^ 2) - μ) / √2

theorem driftParamKappa_def (μ : ℝ) :
    driftParamKappa μ = (√(2 + μ ^ 2) - μ) / √2 := by rfl

@[simp]
theorem driftParamKappa_zero : driftParamKappa 0 = 1 := by
  rw [driftParamKappa_def]
  simp

theorem driftParamKappa_pos (μ : ℝ) : 0 < driftParamKappa μ := by
  rw [driftParamKappa_def]
  refine div_pos ?_ (Real.sqrt_pos.mpr zero_lt_two)
  have hlt : μ < √(2 + μ ^ 2) := by
    by_cases hμ : 0 ≤ μ
    · have h1 : μ = √(μ ^ 2) := (Real.sqrt_sq hμ).symm
      have h2 : √(μ ^ 2) < √(2 + μ ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg μ) (by linarith)
      linarith
    · exact (lt_of_not_ge hμ).trans_le (Real.sqrt_nonneg _)
  linarith

theorem driftParamKappa_mul_neg (μ : ℝ) :
    driftParamKappa μ * driftParamKappa (-μ) = 1 := by
  rw [driftParamKappa_def, driftParamKappa_def]
  have h2 : (√(2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hμ : (√(2 + μ ^ 2)) ^ 2 = 2 + μ ^ 2 := Real.sq_sqrt (by positivity)
  have hneg : (-μ) ^ 2 = μ ^ 2 := neg_sq μ
  rw [hneg]
  calc
    (√(2 + μ ^ 2) - μ) / √2 * ((√(2 + μ ^ 2) - -μ) / √2)
      = ((√(2 + μ ^ 2)) ^ 2 - μ ^ 2) / (√2) ^ 2 := by ring
    _ = 1 := by rw [hμ, h2]; ring

theorem inv_driftParamKappa (μ : ℝ) :
    (driftParamKappa μ)⁻¹ = (√(2 + μ ^ 2) + μ) / √2 := by
  have h := driftParamKappa_mul_neg μ
  have hinv : (driftParamKappa μ)⁻¹ = driftParamKappa (-μ) :=
    inv_eq_of_mul_eq_one_right h
  rw [hinv, driftParamKappa_def]
  ring_nf

theorem inv_sub_driftParamKappa (μ : ℝ) :
    (driftParamKappa μ)⁻¹ - driftParamKappa μ = √2 * μ := by
  rw [inv_driftParamKappa, driftParamKappa_def]
  have h2 : (√(2 : ℝ)) * √2 = 2 := Real.mul_self_sqrt zero_le_two
  calc
    (√(2 + μ ^ 2) + μ) / √2 - (√(2 + μ ^ 2) - μ) / √2 = (2 * μ) / √2 := by ring
    _ = (√2 * √2 * μ) / √2 := by rw [h2]
    _ = √2 * μ := by
      rw [mul_assoc]
      exact mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr zero_lt_two)

/-- The black-ball success probability $p(\mu) \coloneqq 1 / (1 + \kappa(\mu)^2)$ in Remark 6
(`main2.tex:179`). -/
def driftSuccessProb (μ : ℝ) : ℝ :=
  1 / (1 + driftParamKappa μ ^ 2)

theorem driftSuccessProb_def (μ : ℝ) :
    driftSuccessProb μ = 1 / (1 + driftParamKappa μ ^ 2) := by rfl

@[simp]
theorem driftSuccessProb_zero : driftSuccessProb 0 = 1 / 2 := by
  rw [driftSuccessProb_def, driftParamKappa_zero]
  norm_num

theorem driftSuccessProb_pos (μ : ℝ) : 0 < driftSuccessProb μ := by
  rw [driftSuccessProb_def]
  positivity

theorem driftSuccessProb_lt_one (μ : ℝ) : driftSuccessProb μ < 1 := by
  rw [driftSuccessProb_def, div_lt_iff₀ (by positivity), one_mul, lt_add_iff_pos_right]
  exact sq_pos_of_pos (driftParamKappa_pos μ)

theorem one_sub_driftSuccessProb (μ : ℝ) :
    1 - driftSuccessProb μ = driftParamKappa μ ^ 2 / (1 + driftParamKappa μ ^ 2) := by
  rw [driftSuccessProb_def]
  have hne : 1 + driftParamKappa μ ^ 2 ≠ 0 := by positivity
  rw [one_sub_div hne]
  ring

/-! ### Ballot vote sequences and Rademacher walk carriers (`main2.tex:86-90, 140-153`) -/

/-- `countedSequence a b` is the set of vote lists in `List ℤ` with `a` entries equal to `+1`
(Candidate A / black balls) and `b` entries equal to `-1` (Candidate B / white balls), where
lists are read from right to left (suffixes correspond to initial prefixes of the vote count). -/
def countedSequence (a b : ℕ) : Set (List ℤ) :=
  {l | l.count 1 = a ∧ l.count (-1) = b ∧ ∀ x ∈ l, x = (1 : ℤ) ∨ x = -1}

theorem mem_countedSequence_iff {a b : ℕ} {l : List ℤ} :
    l ∈ countedSequence a b ↔
      l.count 1 = a ∧ l.count (-1) = b ∧ ∀ x ∈ l, x = (1 : ℤ) ∨ x = -1 := by rfl

/-- `staysPositive` is the set of vote lists in `List ℤ` every nonempty suffix of which has
strictly positive sum (`0 < l₂.sum`), corresponding to Candidate A leading strictly throughout the
vote count in Theorem 2 (`\label{thm:ballot}`, `main2.tex:86-88`). -/
def staysPositive : Set (List ℤ) :=
  {l | ∀ l₂, l₂ ≠ [] → l₂ <:+ l → 0 < l₂.sum}

theorem mem_staysPositive_iff {l : List ℤ} :
    l ∈ staysPositive ↔ ∀ l₂, l₂ ≠ [] → l₂ <:+ l → 0 < l₂.sum := by rfl

/-- `staysNonneg` is the set of vote lists in `List ℤ` every suffix of which has nonnegative sum
(`0 ≤ l₂.sum`), corresponding to Candidate A never trailing Candidate B (weak ballot theorem with
ties allowed, `main2.tex:89-90`). -/
def staysNonneg : Set (List ℤ) :=
  {l | ∀ l₂, l₂ <:+ l → 0 ≤ l₂.sum}

theorem mem_staysNonneg_iff {l : List ℤ} :
    l ∈ staysNonneg ↔ ∀ l₂, l₂ <:+ l → 0 ≤ l₂.sum := by rfl

/-- Prefix sum $S_k = \sum_{j=0}^{k-1} Y_j$ of a sequence of marks $Y : \mathbb{N} \to \mathbb{Z}$
(`main2.tex:140`: $S_k \coloneqq Y_1 + \cdots + Y_k$ in 1-based indexing). -/
def walkPrefixSum (Y : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range k, Y j

theorem walkPrefixSum_def (Y : ℕ → ℤ) (k : ℕ) :
    walkPrefixSum Y k = ∑ j ∈ Finset.range k, Y j := by rfl

@[simp]
theorem walkPrefixSum_zero (Y : ℕ → ℤ) : walkPrefixSum Y 0 = 0 := by
  simp [walkPrefixSum]

@[simp]
theorem walkPrefixSum_succ (Y : ℕ → ℤ) (k : ℕ) :
    walkPrefixSum Y (k + 1) = walkPrefixSum Y k + Y k :=
  Finset.sum_range_succ Y k

/-- Number of black balls ($Y_j = 1$) among the first $k$ draws (`main2.tex:142`:
$\sum_{j=1}^k \mathbf{1}_{\{Y_j = 1\}}$). -/
def blackBallCount (Y : ℕ → ℤ) (k : ℕ) : ℕ :=
  ((Finset.range k).filter fun j ↦ Y j = 1).card

theorem blackBallCount_def (Y : ℕ → ℤ) (k : ℕ) :
    blackBallCount Y k = ((Finset.range k).filter fun j ↦ Y j = 1).card := by rfl

@[simp]
theorem blackBallCount_zero (Y : ℕ → ℤ) : blackBallCount Y 0 = 0 := by
  simp [blackBallCount]

theorem blackBallCount_succ (Y : ℕ → ℤ) (k : ℕ) :
    blackBallCount Y (k + 1) = blackBallCount Y k + if Y k = 1 then 1 else 0 := by
  rw [blackBallCount_def, blackBallCount_def, Finset.range_add_one, Finset.filter_insert]
  have hnot : k ∉ (Finset.range k).filter (fun j ↦ Y j = 1) := by
    simp
  split_ifs with h
  · rw [Finset.card_insert_of_notMem hnot]
  · rfl

theorem blackBallCount_mono (Y : ℕ → ℤ) : Monotone (blackBallCount Y) := by
  intro a b hab
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hab))

theorem blackBallCount_le (Y : ℕ → ℤ) (k : ℕ) : blackBallCount Y k ≤ k := by
  calc
    blackBallCount Y k ≤ (Finset.range k).card := Finset.card_filter_le _ _
    _ = k := Finset.card_range k

/-- For a $\{-1, 1\}$-valued sequence $Y$, the prefix sum $S_k$ satisfies
$S_k = 2 \cdot \mathrm{blackBallCount}(Y, k) - k$. -/
theorem walkPrefixSum_eq_two_mul_blackBallCount_sub {Y : ℕ → ℤ} {k : ℕ}
    (hY : ∀ j < k, Y j = 1 ∨ Y j = -1) :
    walkPrefixSum Y k = 2 * (blackBallCount Y k : ℤ) - (k : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [walkPrefixSum_succ, ih (fun j hj ↦ hY j (Nat.lt_succ_of_lt hj)), blackBallCount_succ]
      rcases hY k (Nat.lt_succ_self k) with hk | hk
      · simp [hk]; ring
      · simp [hk]; ring

/-- The first time $\tau_m \coloneqq \inf\{k \ge m : \sum_{j=1}^k \mathbf{1}_{\{Y_j = 1\}} = m\}$
when $m$ black balls have been drawn (`main2.tex:142`), valued in `ℕ∞` (or `0` when $m = 0$). -/
def blackBallHittingTime (Y : ℕ → ℤ) (m : ℕ) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : m ≤ blackBallCount Y k), (k : ℕ∞)

theorem blackBallHittingTime_def (Y : ℕ → ℤ) (m : ℕ) :
    blackBallHittingTime Y m = ⨅ (k : ℕ) (_ : m ≤ blackBallCount Y k), (k : ℕ∞) := by rfl

/-- Characterization of the event $\{\tau_m = m + w\}$ for $m \ge 1$ (`main2.tex:144-145`):
there are $m - 1$ black balls among the first $m + w - 1$ draws, and the $(m + w)$-th ball drawn
is black ($Y_{m+w-1} = 1$). -/
theorem blackBallHittingTime_eq_add_iff {Y : ℕ → ℤ} {m : ℕ} (hm : 1 ≤ m) (w : ℕ) :
    blackBallHittingTime Y m = ((m + w : ℕ) : ℕ∞) ↔
      blackBallCount Y (m + w - 1) = m - 1 ∧ Y (m + w - 1) = 1 := by
  have hmw : m + w - 1 + 1 = m + w := by omega
  constructor
  · intro h
    have hge : ((m + w : ℕ) : ℕ∞) ≤ blackBallHittingTime Y m := h.ge
    have hcount_mw : m ≤ blackBallCount Y (m + w) := by
      by_contra hlt
      have hlt' : blackBallCount Y (m + w) < m := Nat.lt_of_not_ge hlt
      have hgt : ((m + w + 1 : ℕ) : ℕ∞) ≤ blackBallHittingTime Y m := by
        refine le_iInf₂ fun k hk ↦ ?_
        rw [Nat.cast_le]
        by_contra hkle
        have hkle' : k ≤ m + w := by omega
        have := hk.trans (blackBallCount_mono Y hkle')
        omega
      have : m + w + 1 ≤ m + w := Nat.cast_le.mp (hgt.trans h.le)
      omega
    have hcount_prev : blackBallCount Y (m + w - 1) < m := by
      by_contra hge_prev
      have hge_prev' : m ≤ blackBallCount Y (m + w - 1) := Nat.le_of_not_lt hge_prev
      have hle_prev : blackBallHittingTime Y m ≤ ((m + w - 1 : ℕ) : ℕ∞) :=
        iInf₂_le (m + w - 1) hge_prev'
      have : m + w ≤ m + w - 1 := Nat.cast_le.mp (hge.trans hle_prev)
      omega
    have hstep := blackBallCount_succ Y (m + w - 1)
    rw [hmw] at hstep
    by_cases hY : Y (m + w - 1) = 1
    · simp only [hY, ↓reduceIte] at hstep
      exact ⟨by omega, hY⟩
    · simp only [hY, ↓reduceIte, add_zero] at hstep
      omega
  · rintro ⟨hprev, hlast⟩
    have hcount_mw : blackBallCount Y (m + w) = m := by
      have hstep := blackBallCount_succ Y (m + w - 1)
      rw [hmw, hprev, ite_eq_left hlast] at hstep
      omega
    apply le_antisymm
    · exact iInf₂_le (m + w) hcount_mw.ge
    · refine le_iInf₂ fun k hk ↦ ?_
      rw [Nat.cast_le]
      by_contra hlt
      have hkle : k ≤ m + w - 1 := by omega
      have := hk.trans ((blackBallCount_mono Y hkle).trans hprev.le)
      omega

/-! ### Continuous measurable modification of `IsBrownianReal` -/

private lemma tendsto_floor_div_nat (t : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ ((⌊((n : ℝ) + 1) * (t : ℝ)⌋₊ : ℝ≥0) / ((n : ℝ≥0) + 1)))
      atTop (𝓝 t) := by
  rw [← NNReal.tendsto_coe]
  have hle : ∀ n : ℕ,
      ((((⌊((n : ℝ) + 1) * (t : ℝ)⌋₊ : ℝ≥0) / ((n : ℝ≥0) + 1)) : ℝ)) ≤ (t : ℝ) := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    push_cast
    rw [div_le_iff₀ hn, mul_comm]
    exact Nat.floor_le (by positivity)
  have hge : ∀ n : ℕ,
      (t : ℝ) - 1 / ((n : ℝ) + 1) ≤
        ((((⌊((n : ℝ) + 1) * (t : ℝ)⌋₊ : ℝ≥0) / ((n : ℝ≥0) + 1)) : ℝ)) := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    push_cast
    rw [le_div_iff₀ hn, sub_mul, one_div_mul_cancel hn.ne', mul_comm (t : ℝ)]
    linarith [Nat.lt_floor_add_one (((n : ℝ) + 1) * (t : ℝ))]
  have hlo : Tendsto (fun n : ℕ ↦ (t : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (t : ℝ)) := by
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds hge hle

/-- Every Brownian motion `IsBrownianReal B P` admits an a.s.-indistinguishable modification `B'`
with everywhere-continuous sample paths and everywhere-measurable coordinate evaluations. This
allows Brownian-motion theorems to be stated directly under `IsBrownianReal B P` without extra
pointwise continuity or measurability hypotheses. -/
theorem exists_continuous_measurable_modification_of_isBrownianReal [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    ∃ B' : ℝ≥0 → Ω → ℝ,
      IsPreBrownianReal B' P ∧
      (∀ ω, Continuous (fun t ↦ B' t ω)) ∧
      (∀ t, Measurable (B' t)) ∧
      (∀ᵐ ω ∂P, ∀ t, B' t ω = B t ω) := by
  classical
  let r : ℕ × ℕ → ℝ≥0 := fun q ↦ (q.1 : ℝ≥0) / ((q.2 : ℝ≥0) + 1)
  let g : ℕ × ℕ → Ω → ℝ := fun q ↦ (hB.aemeasurable (r q)).mk (B (r q))
  have hg_meas : ∀ q : ℕ × ℕ, Measurable (g q) := fun q ↦
    (hB.aemeasurable (r q)).measurable_mk
  have hg_ae : ∀ᵐ ω ∂P, ∀ q : ℕ × ℕ, B (r q) ω = g q ω := by
    rw [ae_all_iff]
    exact fun q ↦ (hB.aemeasurable (r q)).ae_eq_mk
  have hae_good : ∀ᵐ ω ∂P,
      Continuous (fun t : ℝ≥0 ↦ B t ω) ∧ ∀ q : ℕ × ℕ, B (r q) ω = g q ω :=
    hB.cont.and hg_ae
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hae_good)
  let S : Set Ω := Nᶜ
  have hS_meas : MeasurableSet S := hN_meas.compl
  have hS_ae : ∀ᵐ ω ∂P, ω ∈ S := by
    rw [ae_iff]
    simpa [S] using hN_zero
  have hS_good : ∀ ω ∈ S,
      Continuous (fun t : ℝ≥0 ↦ B t ω) ∧ ∀ q : ℕ × ℕ, B (r q) ω = g q ω := by
    intro ω hω
    by_contra hbad
    exact hω (hN_sub hbad)
  let B' : ℝ≥0 → Ω → ℝ := fun t ω ↦ if ω ∈ S then B t ω else 0
  have hcont' : ∀ ω, Continuous (fun t ↦ B' t ω) := by
    intro ω
    by_cases hω : ω ∈ S
    · simp only [B', hω, ↓reduceIte]
      exact (hS_good ω hω).1
    · simp only [B', hω, ↓reduceIte]
      exact continuous_const
  have hmeas' : ∀ t : ℝ≥0, Measurable (B' t) := by
    intro t
    let q : ℕ → ℕ × ℕ := fun n ↦ (⌊((n : ℝ) + 1) * (t : ℝ)⌋₊, n)
    let fn : ℕ → Ω → ℝ := fun n ω ↦ if ω ∈ S then g (q n) ω else 0
    have hfn_meas : ∀ n, Measurable (fn n) := fun n ↦
      Measurable.ite hS_meas (hg_meas (q n)) measurable_const
    have hlim : Tendsto fn atTop (𝓝 (B' t)) := by
      rw [tendsto_pi_nhds]
      intro ω
      by_cases hω : ω ∈ S
      · simp only [fn, B', hω, ↓reduceIte]
        have hqt := ((hS_good ω hω).1.tendsto t).comp (tendsto_floor_div_nat t)
        refine hqt.congr fun n ↦ (hS_good ω hω).2 (q n)
      · simp only [fn, B', hω, ↓reduceIte]
        exact tendsto_const_nhds
    exact measurable_of_tendsto_metrizable hfn_meas hlim
  have hindist : ∀ᵐ ω ∂P, ∀ t, B' t ω = B t ω := by
    filter_upwards [hS_ae] with ω hω t
    simp [B', hω]
  have hB'_pre : IsPreBrownianReal B' P :=
    hB.toIsPreBrownianReal.congr fun t ↦ by
      filter_upwards [hindist] with ω hω
      exact (hω t).symm
  exact ⟨B', hB'_pre, hcont', hmeas', hindist⟩

end Papers.arxiv_2505_12374
