module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longyu Wu, Ji Shu, "Limiting behavior of
   inertial manifolds for stochastic differential equations driven by non-Gaussian Levy noise",
   arXiv:2511.18461 (v1), https://arxiv.org/abs/2511.18461. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5 of CC BY 4.0; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2511_18461.SubordinatedLevySpace

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Probability.BorelCantelli
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Coupled Metric Dynamical Systems and Stationary Ornstein--Uhlenbeck Processes

Formalizes the coupled canonical product probability space of Section 2.3 and Lemma 3.1
(`\label{lem:3-2.1}`) of Wu and Shu (`arXiv:2511.18461v1`) for both the subordinated
$\alpha$-stable Lévy driver ($\alpha \in (1, 2)$) and the limiting Brownian motion ($\alpha = 2$).

## Main declarations

- `LevySampleSpace`, `levyProbMeasure`, `levyShift`, `brownianShift`: canonical product probability
  space $(\mathbb{W} \times \mathcal{M}(\mathbb{R} \times \mathbb{R}), \mu_{\mathbb{W}} \times
  \mu_{\mathrm{PRM}})$ and skew-product metric dynamical systems
  `isMetricDynamicalSystem_levyShift`, `isMetricDynamicalSystem_brownianShift`.
- `subordinatedBrownian`, `brownianCoord`: coupled subordinated Brownian motion
  $L_t^\alpha(\omega, \pi) = \omega(S_t^\alpha(\pi))$ and Brownian coordinate $W_t(\omega, \pi) =
  \omega(t)$ with shift cocycle identities.
- `prmMeasure_coupledSubordinator_ge_le`, `prmMeasure_neg_coupledSubordinator_ge_le`: Laplace tail
  bounds for `coupledSubordinator`.
- `levyTemperedSet`, `brownianTemperedSet`: Lemma 3.1(i) measurable shift-invariant full-measure
  sets of sublinearly growing sample paths.
- `ouLevy`, `ouBrownian`: Lemma 3.1(ii)--(iii) stationary Ornstein--Uhlenbeck processes solving the
  Langevin equation `\label{3-2.3}`, uniqueness among tempered solutions, càdlàg/continuous path
  regularity, joint measurability, sublinear growth, and Cesàro mean zero.

## Source correspondence

- `inertial_manifolds251010.tex` (`arXiv:2511.18461v1`):
  - Section 2.3 (lines 228--247): `LevySampleSpace`, `levyProbMeasure`, `levyShift`,
    `brownianShift`, `subordinatedBrownian`, `brownianCoord`, `isMetricDynamicalSystem_levyShift`,
    `isMetricDynamicalSystem_brownianShift`.
  - Lemma 3.1 (`\label{lem:3-2.1}`), `\label{3-2.3}` (lines 253--284): `levyTemperedSet`,
    `brownianTemperedSet`, `ouLevy`, `ouBrownian`, `ouLevy_levyShift`, `ouBrownian_brownianShift`,
    `ouLevy_langevin`, `ouBrownian_langevin`, `ouLevy_unique_of_langevin`,
    `ouBrownian_unique_of_langevin`, `isCadlag_ouLevy_shift`, `continuous_ouBrownian_shift`,
    `ouLevy_tendsto_div_abs_atTop`, `ouLevy_tendsto_div_abs_atBot`,
    `ouLevy_tendsto_cesaro_atTop`, `ouLevy_tendsto_cesaro_atBot`, and the Brownian counterparts.

## Formalization notes

None.
-/

public section

open Filter Function MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2511_18461

/-! ### 1. Coupled Canonical Product Space and Skew-Product Flows (Section 2.3) -/

section CoupledCanonicalSpace

/-- Canonical coupled product space carrying both the two-sided Wiener path $\omega \in
C(\mathbb{R}, \mathbb{R})$ and the Poisson random measure $\pi$ driving all $(\alpha/2)$-stable
subordinators simultaneously. -/
abbrev LevySampleSpace : Type := C(ℝ, ℝ) × Measure (ℝ × ℝ)

/-- Canonical product probability measure $\mathbb{P} = \mu_{\mathbb{W}} \times \mu_{\mathrm{PRM}}$
on `LevySampleSpace`. -/
noncomputable def levyProbMeasure : Measure LevySampleSpace :=
  twoSidedWienerMeasure.prod prmMeasure

lemma levyProbMeasure_def :
    levyProbMeasure = twoSidedWienerMeasure.prod prmMeasure := by rfl

instance instIsProbabilityMeasureLevyProbMeasure : IsProbabilityMeasure levyProbMeasure := by
  rw [levyProbMeasure_def]; infer_instance

/-- Skew-product shift $\theta_t^\alpha(\omega, \pi) = (\theta_{S_t^\alpha(\pi)}^{\mathbb{W}}
\omega, \theta_t^{\mathrm{PRM}} \pi)$ on `LevySampleSpace`. -/
noncomputable def levyShift (α t : ℝ) (ωπ : LevySampleSpace) : LevySampleSpace :=
  (wienerShift (coupledSubordinator α t ωπ.2) ωπ.1, prmTimeShift t ωπ.2)

lemma levyShift_def (α t : ℝ) (ωπ : LevySampleSpace) :
    levyShift α t ωπ = (wienerShift (coupledSubordinator α t ωπ.2) ωπ.1, prmTimeShift t ωπ.2) := by
  rfl

/-- Product Brownian shift $\theta_t(\omega, \pi) = (\theta_t^{\mathbb{W}} \omega,
\theta_t^{\mathrm{PRM}} \pi)$ on `LevySampleSpace`. -/
noncomputable def brownianShift (t : ℝ) (ωπ : LevySampleSpace) : LevySampleSpace :=
  (wienerShift t ωπ.1, prmTimeShift t ωπ.2)

lemma brownianShift_def (t : ℝ) (ωπ : LevySampleSpace) :
    brownianShift t ωπ = (wienerShift t ωπ.1, prmTimeShift t ωπ.2) := by rfl

/-- Subordinated Brownian motion $L_t^\alpha(\omega, \pi) = \omega(S_t^\alpha(\pi))$ on
`LevySampleSpace`. -/
noncomputable def subordinatedBrownian (α t : ℝ) (ωπ : LevySampleSpace) : ℝ :=
  ωπ.1 (coupledSubordinator α t ωπ.2)

lemma subordinatedBrownian_def (α t : ℝ) (ωπ : LevySampleSpace) :
    subordinatedBrownian α t ωπ = ωπ.1 (coupledSubordinator α t ωπ.2) := by rfl

/-- Brownian coordinate process $W_t(\omega, \pi) = \omega(t)$ on `LevySampleSpace`. -/
def brownianCoord (t : ℝ) (ωπ : LevySampleSpace) : ℝ := ωπ.1 t

lemma brownianCoord_def (t : ℝ) (ωπ : LevySampleSpace) :
    brownianCoord t ωπ = ωπ.1 t := by rfl

@[simp]
lemma levyShift_zero (α : ℝ) (ωπ : LevySampleSpace) : levyShift α 0 ωπ = ωπ := by
  simp [levyShift_def, coupledSubordinator_zero, wienerShift_zero, prmTimeShift_zero]

lemma levyShift_add {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (t s : ℝ) (ωπ : LevySampleSpace) :
    levyShift α (t + s) ωπ = levyShift α t (levyShift α s ωπ) := by
  refine Prod.ext ?_ (prmTimeShift_add t s ωπ.2)
  simp only [levyShift_def, coupledSubordinator_prmTimeShift hα1 hα2 s t ωπ.2,
    ← wienerShift_add, sub_add_cancel, add_comm t s]

@[simp]
lemma brownianShift_zero (ωπ : LevySampleSpace) : brownianShift 0 ωπ = ωπ := by
  simp [brownianShift_def, wienerShift_zero, prmTimeShift_zero]

lemma brownianShift_add (t s : ℝ) (ωπ : LevySampleSpace) :
    brownianShift (t + s) ωπ = brownianShift t (brownianShift s ωπ) :=
  Prod.ext (wienerShift_add t s ωπ.1) (prmTimeShift_add t s ωπ.2)

lemma levyShift_fst_zero (α t : ℝ) (ωπ : LevySampleSpace) :
    (levyShift α t ωπ).1 0 = ωπ.1 0 := by
  simp [levyShift_def, wienerShift_apply]

lemma brownianShift_fst_zero (t : ℝ) (ωπ : LevySampleSpace) :
    (brownianShift t ωπ).1 0 = ωπ.1 0 := by
  simp [brownianShift_def, wienerShift_apply]

theorem measurable_uncurry_levyShift (α : ℝ) : Measurable (Function.uncurry (levyShift α)) := by
  have hS : Measurable (fun p : ℝ × LevySampleSpace ↦ coupledSubordinator α p.1 p.2.2) :=
    measurable_uncurry_coupledSubordinator.comp
      ((measurable_const.prodMk measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  exact (measurable_uncurry_wienerShift.comp
    (hS.prodMk (measurable_fst.comp measurable_snd))).prodMk
    (measurable_uncurry_prmTimeShift.comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

theorem measurable_uncurry_brownianShift : Measurable (Function.uncurry brownianShift) :=
  (measurable_uncurry_wienerShift.comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
    (measurable_uncurry_prmTimeShift.comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

theorem measurePreserving_levyShift (α t : ℝ) :
    MeasurePreserving (levyShift α t) levyProbMeasure levyProbMeasure := by
  have hm : Measurable (levyShift α t) :=
    (measurable_uncurry_levyShift α).comp (measurable_const.prodMk measurable_id)
  refine ⟨hm, ?_⟩
  rw [levyProbMeasure_def]
  ext A hA
  rw [Measure.map_apply hm hA, ← lintegral_indicator_one (hm hA), ← lintegral_indicator_one hA]
  have hindA : Measurable (A.indicator (1 : LevySampleSpace → ℝ≥0∞)) :=
    measurable_const.indicator hA
  have hindPre : Measurable ((levyShift α t ⁻¹' A).indicator (1 : LevySampleSpace → ℝ≥0∞)) :=
    measurable_const.indicator (hm hA)
  rw [lintegral_prod_symm (f := (levyShift α t ⁻¹' A).indicator 1) hindPre.aemeasurable,
    lintegral_prod_symm (f := A.indicator 1) hindA.aemeasurable]
  have hinner (π : Measure (ℝ × ℝ)) :
      (∫⁻ ω, (levyShift α t ⁻¹' A).indicator 1 (ω, π) ∂twoSidedWienerMeasure) =
      ∫⁻ ω, A.indicator 1 (ω, prmTimeShift t π) ∂twoSidedWienerMeasure := by
    have hcomp :
        (fun ω ↦ (levyShift α t ⁻¹' A).indicator (1 : LevySampleSpace → ℝ≥0∞) (ω, π)) =
        (fun ω ↦ A.indicator (1 : LevySampleSpace → ℝ≥0∞) (ω, prmTimeShift t π)) ∘
          wienerShift (coupledSubordinator α t π) := by
      ext ω
      change (levyShift α t ⁻¹' A).indicator (1 : LevySampleSpace → ℝ≥0∞) (ω, π) =
        A.indicator (1 : LevySampleSpace → ℝ≥0∞) (levyShift α t (ω, π))
      by_cases h : levyShift α t (ω, π) ∈ A
      · rw [indicator_of_mem (show (ω, π) ∈ levyShift α t ⁻¹' A from h), indicator_of_mem h]
        rfl
      · rw [indicator_of_notMem (show (ω, π) ∉ levyShift α t ⁻¹' A from h), indicator_of_notMem h]
    rw [hcomp]
    exact (measurePreserving_wienerShift (coupledSubordinator α t π)).lintegral_comp
      (hindA.comp (measurable_id.prodMk measurable_const))
  simp_rw [hinner]
  exact (measurePreserving_prmTimeShift t).lintegral_comp hindA.lintegral_prod_left'

theorem measurePreserving_brownianShift (t : ℝ) :
    MeasurePreserving (brownianShift t) levyProbMeasure levyProbMeasure := by
  rw [levyProbMeasure_def]
  exact (measurePreserving_wienerShift t).prod (measurePreserving_prmTimeShift t)

/-- Section 2.3: `(LevySampleSpace, levyProbMeasure, levyShift α)` is a metric dynamical system
for every $\alpha \in (1, 2)$. -/
theorem isMetricDynamicalSystem_levyShift {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    IsMetricDynamicalSystem levyProbMeasure (levyShift α) where
  isProbabilityMeasure := inferInstance
  measurable_uncurry := measurable_uncurry_levyShift α
  map_zero := levyShift_zero α
  map_add := levyShift_add hα1 hα2
  measurePreserving := measurePreserving_levyShift α

/-- Section 2.3: `(LevySampleSpace, levyProbMeasure, brownianShift)` is a metric dynamical
system. -/
theorem isMetricDynamicalSystem_brownianShift :
    IsMetricDynamicalSystem levyProbMeasure brownianShift where
  isProbabilityMeasure := inferInstance
  measurable_uncurry := measurable_uncurry_brownianShift
  map_zero := brownianShift_zero
  map_add := brownianShift_add
  measurePreserving := measurePreserving_brownianShift

lemma subordinatedBrownian_zero (α : ℝ) {ωπ : LevySampleSpace} (h0 : ωπ.1 0 = 0) :
    subordinatedBrownian α 0 ωπ = 0 := by
  simp [subordinatedBrownian_def, coupledSubordinator_zero, h0]

lemma brownianCoord_zero {ωπ : LevySampleSpace} (h0 : ωπ.1 0 = 0) :
    brownianCoord 0 ωπ = 0 := h0

/-- Cocycle shift identity for the subordinated Brownian motion $L_t^\alpha = W_{S_t^\alpha}$. -/
theorem subordinatedBrownian_levyShift {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (t s : ℝ) {ωπ : LevySampleSpace} (h0 : ωπ.1 0 = 0) :
    subordinatedBrownian α s (levyShift α t ωπ) =
      subordinatedBrownian α (t + s) ωπ - subordinatedBrownian α t ωπ := by
  simp only [subordinatedBrownian_def, levyShift_def, wienerShift_apply_of_eval_zero _ _ h0,
    coupledSubordinator_prmTimeShift hα1 hα2 t s ωπ.2, add_sub_cancel]

/-- Cocycle shift identity for the Brownian coordinate process $W_t$. -/
theorem brownianCoord_brownianShift (t s : ℝ) {ωπ : LevySampleSpace} (h0 : ωπ.1 0 = 0) :
    brownianCoord s (brownianShift t ωπ) = brownianCoord (t + s) ωπ - brownianCoord t ωπ := by
  simp only [brownianCoord_def, brownianShift_def, wienerShift_apply_of_eval_zero _ _ h0]

theorem measurable_uncurry_subordinatedBrownian (α : ℝ) :
    Measurable (fun p : ℝ × LevySampleSpace ↦ subordinatedBrownian α p.1 p.2) := by
  have hS : Measurable (fun p : ℝ × LevySampleSpace ↦ coupledSubordinator α p.1 p.2.2) :=
    measurable_uncurry_coupledSubordinator.comp
      ((measurable_const.prodMk measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  exact continuous_eval.measurable.comp ((measurable_fst.comp measurable_snd).prodMk hS)

theorem measurable_uncurry_brownianCoord :
    Measurable (fun p : ℝ × LevySampleSpace ↦ brownianCoord p.1 p.2) :=
  continuous_eval.measurable.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)

theorem isCadlag_subordinatedBrownian (α : ℝ) (ωπ : LevySampleSpace) :
    IsCadlag (fun t ↦ subordinatedBrownian α t ωπ) :=
  (isCadlag_coupledSubordinator α ωπ.2).continuous_comp ωπ.1.continuous

theorem continuous_brownianCoord (ωπ : LevySampleSpace) :
    Continuous (fun t ↦ brownianCoord t ωπ) := ωπ.1.continuous

end CoupledCanonicalSpace

/-! ### 2. Laplace Tail Bounds for the Coupled Subordinator -/

section SubordinatorTailBounds

/-- Negative-time reflection identity $S_{-t}^\alpha(\pi) = -S_t^\alpha(\theta_{-t}\pi)$. -/
lemma coupledSubordinator_neg_eq_neg_shift {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (t : ℝ) (π : Measure (ℝ × ℝ)) :
    coupledSubordinator α (-t) π = -coupledSubordinator α t (prmTimeShift (-t) π) := by
  have h := coupledSubordinator_prmTimeShift hα1 hα2 (-t) t π
  rw [neg_add_cancel, coupledSubordinator_zero, zero_sub] at h
  linarith

/-- Laplace tail bound $\mathbb{P}(S_t^\alpha \ge a) \le 2 t a^{-\alpha/2}$ for $\alpha \in (1, 2)$,
$t \ge 0$, and $a > 0$. -/
theorem prmMeasure_coupledSubordinator_ge_le {α t a : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (ht : 0 ≤ t) (ha : 0 < a) :
    prmMeasure {π | a ≤ coupledSubordinator α t π} ≤ ENNReal.ofReal (2 * t * a ^ (-α / 2)) := by
  let u : ℝ := a⁻¹
  have hu : 0 < u := inv_pos.mpr ha
  have hm_sub : Measurable (coupledSubordinator α t) :=
    measurable_uncurry_coupledSubordinator.comp
      ((measurable_const (a := (α, t))).prodMk measurable_id)
  let A : Set (Measure (ℝ × ℝ)) := {π | a ≤ coupledSubordinator α t π}
  have hA : MeasurableSet A := measurableSet_le measurable_const hm_sub
  have hnn_sub (π : Measure (ℝ × ℝ)) : 0 ≤ coupledSubordinator α t π := by
    simpa only [coupledSubordinator_zero] using monotone_coupledSubordinator α π ht
  have hint_exp : Integrable (fun π ↦ Real.exp (-u * coupledSubordinator α t π)) prmMeasure :=
    Integrable.of_bound
      ((Real.continuous_exp.measurable.comp (hm_sub.const_mul (-u)))).aestronglyMeasurable 1
      (.of_forall fun π ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]; nlinarith [hnn_sub π])
  have hexp_neg1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hpt : ∀ π, A.indicator (fun _ ↦ (1 / 2 : ℝ)) π ≤
      1 - Real.exp (-u * coupledSubordinator α t π) := fun π ↦ by
    by_cases hπ : π ∈ A
    · rw [indicator_of_mem hπ]
      have h1 : 1 ≤ u * coupledSubordinator α t π := by
        dsimp only [u]; rw [inv_mul_eq_div, one_le_div ha]; exact hπ
      linarith [Real.exp_le_exp.mpr (show -u * coupledSubordinator α t π ≤ -1 by linarith)]
    · rw [indicator_of_notMem hπ]
      linarith [Real.exp_le_one_iff.mpr (show -u * coupledSubordinator α t π ≤ 0 by
        nlinarith [hnn_sub π])]
  have hle1 : (1 / 2 : ℝ) * prmMeasure.real A ≤
      ∫ π, (1 - Real.exp (-u * coupledSubordinator α t π)) ∂prmMeasure := by
    have h1 := integral_mono ((integrable_const (1 / 2 : ℝ)).indicator hA)
      ((integrable_const 1).sub hint_exp) hpt
    rwa [integral_indicator_const _ hA, smul_eq_mul, mul_comm] at h1
  have hint_val : ∫ π, (1 - Real.exp (-u * coupledSubordinator α t π)) ∂prmMeasure =
      1 - Real.exp (-t * u ^ (α / 2)) := by
    rw [integral_sub (integrable_const 1) hint_exp, integral_const, probReal_univ, one_smul,
      integral_exp_neg_coupledSubordinator hα1 hα2 ht hu.le]
  have hpow : u ^ (α / 2) = a ^ (-α / 2) := by
    dsimp only [u]; rw [Real.inv_rpow ha.le, ← Real.rpow_neg ha.le, neg_div]
  have h1sub_le : 1 - Real.exp (-t * u ^ (α / 2)) ≤ t * a ^ (-α / 2) := by
    have hlin : 1 + (-t * u ^ (α / 2)) ≤ Real.exp (-t * u ^ (α / 2)) := by
      linarith [Real.add_one_le_exp (-t * u ^ (α / 2))]
    rw [hpow] at hlin ⊢; linarith
  calc prmMeasure A = ENNReal.ofReal (prmMeasure.real A) :=
        (ENNReal.ofReal_toReal (measure_ne_top prmMeasure A)).symm
    _ ≤ ENNReal.ofReal (2 * t * a ^ (-α / 2)) := ENNReal.ofReal_le_ofReal (by linarith)

/-- Negative-time Laplace tail bound $\mathbb{P}(-S_{-t}^\alpha \ge a) \le 2 t a^{-\alpha/2}$ for
$\alpha \in (1, 2)$, $t \ge 0$, and $a > 0$. -/
theorem prmMeasure_neg_coupledSubordinator_ge_le {α t a : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (ht : 0 ≤ t) (ha : 0 < a) :
    prmMeasure {π | a ≤ -coupledSubordinator α (-t) π} ≤
      ENNReal.ofReal (2 * t * a ^ (-α / 2)) := by
  have hpre : {π | a ≤ -coupledSubordinator α (-t) π} =
      prmTimeShift (-t) ⁻¹' {π | a ≤ coupledSubordinator α t π} := by
    ext π; simp [coupledSubordinator_neg_eq_neg_shift hα1 hα2 t π]
  have hA : MeasurableSet {π | a ≤ coupledSubordinator α t π} :=
    measurableSet_le measurable_const
      (measurable_uncurry_coupledSubordinator.comp
        ((measurable_const (a := (α, t))).prodMk measurable_id))
  rw [hpre, (measurePreserving_prmTimeShift (-t)).measure_preimage hA.nullMeasurableSet]
  exact prmMeasure_coupledSubordinator_ge_le hα1 hα2 ht ha

end SubordinatorTailBounds

/-! ### 3. Lemma 3.1(i): Shift-Invariant Tempered Full-Measure Sets -/

section Lemma31Part1

/-- Shift-invariant full-measure set of sublinearly growing sample paths for the subordinated
$\alpha$-stable Lévy process (Lemma 3.1(i)). -/
def levyTemperedSet (α : ℝ) : Set LevySampleSpace :=
  {ωπ | ωπ.1 0 = 0 ∧ ωπ.2 ∈ goodPRMSet ∧
    Tendsto (fun t : ℝ ↦ subordinatedBrownian α t ωπ / t) (Filter.cocompact ℝ) (𝓝 0)}

lemma levyTemperedSet_def (α : ℝ) :
    levyTemperedSet α = {ωπ | ωπ.1 0 = 0 ∧ ωπ.2 ∈ goodPRMSet ∧
      Tendsto (fun t : ℝ ↦ subordinatedBrownian α t ωπ / t) (Filter.cocompact ℝ) (𝓝 0)} := by rfl

/-- Shift-invariant full-measure set of sublinearly growing Brownian sample paths (Lemma 3.1(i),
$\alpha = 2$). -/
def brownianTemperedSet : Set LevySampleSpace :=
  {ωπ | ωπ.1 0 = 0 ∧ ωπ.2 ∈ goodPRMSet ∧
    Tendsto (fun t : ℝ ↦ brownianCoord t ωπ / t) (Filter.cocompact ℝ) (𝓝 0)}

lemma brownianTemperedSet_def :
    brownianTemperedSet = {ωπ | ωπ.1 0 = 0 ∧ ωπ.2 ∈ goodPRMSet ∧
      Tendsto (fun t : ℝ ↦ brownianCoord t ωπ / t) (Filter.cocompact ℝ) (𝓝 0)} := by rfl

private lemma tendsto_abs_cocompact : Tendsto (fun t : ℝ ↦ |t|) (Filter.cocompact ℝ) atTop := by
  rw [cocompact_eq_atBot_atTop]
  exact tendsto_abs_atBot_atTop.sup tendsto_abs_atTop_atTop

private lemma tendsto_const_div_cocompact (c : ℝ) :
    Tendsto (fun t : ℝ ↦ c / t) (Filter.cocompact ℝ) (𝓝 0) := by
  rw [cocompact_eq_atBot_atTop]
  exact (tendsto_const_nhds.div_atBot tendsto_id).sup (tendsto_const_nhds.div_atTop tendsto_id)

private lemma tendsto_cocompact_div_zero_iff_rat {f : ℝ → ℝ} (hf : IsRightContinuous f) :
    Tendsto (fun t : ℝ ↦ f t / t) (Filter.cocompact ℝ) (𝓝 0) ↔
      ∀ k : ℕ, ∃ N : ℕ, ∀ q : ℚ, (N : ℝ) < |(q : ℝ)| → |f q / q| ≤ 1 / ((k : ℝ) + 1) := by
  constructor
  · intro h k
    have hev := Metric.tendsto_nhds.mp h (1 / ((k : ℝ) + 1)) (by positivity)
    rw [cocompact_eq_atBot_atTop, Filter.eventually_sup] at hev
    obtain ⟨M1, hM1⟩ := Filter.eventually_atBot.mp hev.1
    obtain ⟨M2, hM2⟩ := Filter.eventually_atTop.mp hev.2
    refine ⟨⌈max (-M1) M2⌉₊ + 1, fun q hq ↦ ?_⟩
    have hM1q : (⌈max (-M1) M2⌉₊ : ℝ) + 1 ≤ |(q : ℝ)| := by push_cast at hq; linarith
    have hmax : max (-M1) M2 ≤ (⌈max (-M1) M2⌉₊ : ℝ) := Nat.le_ceil _
    rcases le_or_gt 0 (q : ℝ) with hq0 | hq0
    · rw [abs_of_nonneg hq0] at hM1q
      have h2 := hM2 q (by linarith [le_max_right (-M1) M2])
      rw [Real.dist_eq, sub_zero] at h2; exact h2.le
    · rw [abs_of_neg hq0] at hM1q
      have h1 := hM1 q (by linarith [le_max_left (-M1) M2])
      rw [Real.dist_eq, sub_zero] at h1; exact h1.le
  · intro h
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := h k
    rw [cocompact_eq_atBot_atTop, Filter.eventually_sup]
    have hbound : ∀ t : ℝ, (N : ℝ) + 1 < |t| → |f t / t| ≤ 1 / ((k : ℝ) + 1) := by
      intro t ht
      have ht0 : t ≠ 0 := fun h0 ↦ by subst h0; simp at ht; linarith [Nat.cast_nonneg (α := ℝ) N]
      have hrc : Tendsto (fun u ↦ |f u / u|) (𝓝[>] t) (𝓝 |f t / t|) :=
        ((hf t).div continuous_id.continuousWithinAt ht0).abs
      have hmem : ∀ᶠ u in 𝓝[>] t, (N : ℝ) < |u| := by
        rcases le_or_gt 0 t with ht_nn | ht_neg
        · rw [abs_of_nonneg ht_nn] at ht
          filter_upwards [self_mem_nhdsWithin] with u hu
          rw [abs_of_pos (by linarith [mem_Ioi.mp hu])]; linarith [mem_Ioi.mp hu]
        · rw [abs_of_neg ht_neg] at ht
          filter_upwards [Ioo_mem_nhdsGT (show t < -(N : ℝ) by linarith)] with u hu
          rw [abs_of_neg (by linarith [hu.2, Nat.cast_nonneg (α := ℝ) N])]; linarith [hu.2]
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      have hboth := (Metric.tendsto_nhds.mp hrc δ hδ).and hmem
      rw [eventually_nhdsWithin_iff] at hboth
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff.mp hboth
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t < t + r by linarith)
      have hq_prop := hr_sub (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith) hq1
      have hq_dist : abs (|f q / q| - |f t / t|) < δ := by simpa [Real.dist_eq] using hq_prop.1
      linarith [hN q hq_prop.2, (abs_lt.mp hq_dist).1]
    have hbot : ∀ᶠ t : ℝ in atBot, dist (f t / t) 0 < ε :=
      Filter.eventually_atBot.mpr ⟨-((N : ℝ) + 2), fun t ht ↦ by
        rw [Real.dist_eq, sub_zero]
        have hlt : (N : ℝ) + 1 < |t| := by
          rw [abs_of_neg (by linarith [Nat.cast_nonneg (α := ℝ) N])]; linarith
        exact lt_of_le_of_lt (hbound t hlt) hk⟩
    have htop : ∀ᶠ t : ℝ in atTop, dist (f t / t) 0 < ε :=
      Filter.eventually_atTop.mpr ⟨(N : ℝ) + 2, fun t ht ↦ by
        rw [Real.dist_eq, sub_zero]
        have hlt : (N : ℝ) + 1 < |t| := by
          rw [abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])]; linarith
        exact lt_of_le_of_lt (hbound t hlt) hk⟩
    exact ⟨hbot, htop⟩

private lemma measurableSet_tempered_core {X : ℝ → LevySampleSpace → ℝ}
    (hX_meas : ∀ q : ℚ, Measurable (X q)) (hX_rc : ∀ ωπ, IsRightContinuous (fun t ↦ X t ωπ)) :
    MeasurableSet {ωπ : LevySampleSpace | ωπ.1 0 = 0 ∧ ωπ.2 ∈ goodPRMSet ∧
      Tendsto (fun t : ℝ ↦ X t ωπ / t) (Filter.cocompact ℝ) (𝓝 0)} := by
  have h1 : MeasurableSet {ωπ : LevySampleSpace | ωπ.1 0 = 0} :=
    measurableSet_eq_fun ((ContinuousMap.measurable_eval 0).comp measurable_fst) measurable_const
  have h2 : MeasurableSet {ωπ : LevySampleSpace | ωπ.2 ∈ goodPRMSet} :=
    measurableSet_goodPRMSet.preimage measurable_snd
  have h3 : MeasurableSet {ωπ : LevySampleSpace |
      Tendsto (fun t : ℝ ↦ X t ωπ / t) (Filter.cocompact ℝ) (𝓝 0)} := by
    have heq : {ωπ : LevySampleSpace |
        Tendsto (fun t : ℝ ↦ X t ωπ / t) (Filter.cocompact ℝ) (𝓝 0)} =
        ⋂ k : ℕ, ⋃ N : ℕ, ⋂ q : ℚ,
          if (N : ℝ) < |(q : ℝ)| then
            {ωπ : LevySampleSpace | |X q ωπ / q| ≤ 1 / ((k : ℝ) + 1)}
          else univ := by
      ext ωπ
      simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
      rw [tendsto_cocompact_div_zero_iff_rat (hX_rc ωπ)]
      refine forall_congr' fun k ↦ exists_congr fun N ↦ forall_congr' fun q ↦ ?_
      by_cases hq : (N : ℝ) < |(q : ℝ)| <;> simp [hq]
    rw [heq]
    refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun q ↦ ?_
    split_ifs
    · exact measurableSet_le (continuous_abs.measurable.comp ((hX_meas q).div_const _))
        measurable_const
    · exact MeasurableSet.univ
  have heq : {ωπ : LevySampleSpace | ωπ.1 0 = 0 ∧ ωπ.2 ∈ goodPRMSet ∧
      Tendsto (fun t : ℝ ↦ X t ωπ / t) (Filter.cocompact ℝ) (𝓝 0)} =
      {ωπ | ωπ.1 0 = 0} ∩ ({ωπ | ωπ.2 ∈ goodPRMSet} ∩
        {ωπ | Tendsto (fun t : ℝ ↦ X t ωπ / t) (Filter.cocompact ℝ) (𝓝 0)}) := rfl
  rw [heq]
  exact h1.inter (h2.inter h3)

theorem measurableSet_levyTemperedSet (α : ℝ) : MeasurableSet (levyTemperedSet α) :=
  measurableSet_tempered_core
    (fun q ↦ (measurable_uncurry_subordinatedBrownian α).comp
      ((measurable_const (a := (q : ℝ))).prodMk measurable_id))
    (fun ωπ ↦ (isCadlag_subordinatedBrownian α ωπ).isRightContinuous)

theorem measurableSet_brownianTemperedSet : MeasurableSet brownianTemperedSet :=
  measurableSet_tempered_core
    (fun q ↦ measurable_uncurry_brownianCoord.comp
      ((measurable_const (a := (q : ℝ))).prodMk measurable_id))
    (fun ωπ ↦ (continuous_brownianCoord ωπ).isRightContinuous)

private lemma tendsto_cocompact_shift_div {f : ℝ → ℝ} (t : ℝ)
    (hf : Tendsto (fun s : ℝ ↦ f s / s) (Filter.cocompact ℝ) (𝓝 0)) :
    Tendsto (fun s : ℝ ↦ (f (t + s) - f t) / s) (Filter.cocompact ℝ) (𝓝 0) := by
  have hshift : Tendsto (fun s : ℝ ↦ t + s) (Filter.cocompact ℝ) (Filter.cocompact ℝ) := by
    rw [cocompact_eq_atBot_atTop]
    exact ((tendsto_atBot_add_const_left _ t tendsto_id).mono_right le_sup_left).sup
      ((tendsto_atTop_add_const_left _ t tendsto_id).mono_right le_sup_right)
  have hratio : Tendsto (fun s : ℝ ↦ (t + s) / s) (Filter.cocompact ℝ) (𝓝 1) := by
    have h1 : Tendsto (fun s : ℝ ↦ t / s + 1) (Filter.cocompact ℝ) (𝓝 (0 + 1)) :=
      (tendsto_const_div_cocompact t).add tendsto_const_nhds
    rw [zero_add] at h1
    refine h1.congr' ?_
    change ∀ᶠ s : ℝ in Filter.cocompact ℝ, t / s + 1 = (t + s) / s
    rw [cocompact_eq_atBot_atTop, Filter.eventually_sup]
    exact ⟨Filter.eventually_atBot.mpr ⟨-1, fun s hs ↦ by field_simp [show s ≠ 0 by linarith]⟩,
      Filter.eventually_atTop.mpr ⟨1, fun s hs ↦ by field_simp [show s ≠ 0 by linarith]⟩⟩
  have hmain : Tendsto (fun s : ℝ ↦ (t + s) / s * (f (t + s) / (t + s)) - f t / s)
      (Filter.cocompact ℝ) (𝓝 (1 * 0 - 0)) :=
    (hratio.mul (hf.comp hshift)).sub (tendsto_const_div_cocompact (f t))
  simp only [mul_zero, sub_zero] at hmain
  refine hmain.congr' ?_
  change ∀ᶠ s : ℝ in Filter.cocompact ℝ,
    (t + s) / s * (f (t + s) / (t + s)) - f t / s = (f (t + s) - f t) / s
  rw [cocompact_eq_atBot_atTop, Filter.eventually_sup]
  refine ⟨Filter.eventually_atBot.mpr ⟨min (-1) (-t - 1), fun s hs ↦ ?_⟩,
    Filter.eventually_atTop.mpr ⟨max 1 (-t + 1), fun s hs ↦ ?_⟩⟩
  · have h1 : s ≠ 0 := by linarith [le_trans hs (min_le_left _ _)]
    have h2 : t + s ≠ 0 := by linarith [le_trans hs (min_le_right _ _)]
    field_simp
  · have h1 : s ≠ 0 := by linarith [le_trans (le_max_left _ _) hs]
    have h2 : t + s ≠ 0 := by linarith [le_trans (le_max_right _ _) hs]
    field_simp

theorem levyShift_preimage_levyTemperedSet {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (t : ℝ) :
    levyShift α t ⁻¹' levyTemperedSet α = levyTemperedSet α := by
  have hsub (r : ℝ) : levyTemperedSet α ⊆ levyShift α r ⁻¹' levyTemperedSet α := by
    intro ωπ ⟨h0, hgood, hlim⟩
    refine ⟨by rwa [levyShift_fst_zero], (mem_goodPRMSet_prmTimeShift_iff r ωπ.2).mpr hgood, ?_⟩
    have hcongr : (fun s : ℝ ↦ subordinatedBrownian α s (levyShift α r ωπ) / s) =
        fun s : ℝ ↦ (subordinatedBrownian α (r + s) ωπ - subordinatedBrownian α r ωπ) / s := by
      ext s; rw [subordinatedBrownian_levyShift hα1 hα2 r s h0]
    rw [hcongr]
    exact tendsto_cocompact_shift_div r hlim
  refine Subset.antisymm ?_ (hsub t)
  intro ωπ hmem
  have hback := hsub (-t) hmem
  simp only [mem_preimage, ← levyShift_add hα1 hα2 (-t) t ωπ, neg_add_cancel,
    levyShift_zero] at hback
  exact hback

theorem brownianShift_preimage_brownianTemperedSet (t : ℝ) :
    brownianShift t ⁻¹' brownianTemperedSet = brownianTemperedSet := by
  have hsub (r : ℝ) : brownianTemperedSet ⊆ brownianShift r ⁻¹' brownianTemperedSet := by
    intro ωπ ⟨h0, hgood, hlim⟩
    refine ⟨by rwa [brownianShift_fst_zero], (mem_goodPRMSet_prmTimeShift_iff r ωπ.2).mpr hgood, ?_⟩
    have hcongr : (fun s : ℝ ↦ brownianCoord s (brownianShift r ωπ) / s) =
        fun s : ℝ ↦ (brownianCoord (r + s) ωπ - brownianCoord r ωπ) / s := by
      ext s; rw [brownianCoord_brownianShift r s h0]
    rw [hcongr]
    exact tendsto_cocompact_shift_div r hlim
  refine Subset.antisymm ?_ (hsub t)
  intro ωπ hmem
  have hback := hsub (-t) hmem
  simp only [mem_preimage, ← brownianShift_add (-t) t ωπ, neg_add_cancel,
    brownianShift_zero] at hback
  exact hback

lemma exists_dyadic_bracket {K : ℕ} {x : ℝ} (hx : (2 : ℝ) ^ (K + 1) ≤ x) :
    ∃ k ≥ K, (2 : ℝ) ^ k ≤ x ∧ x ≤ (2 : ℝ) ^ (k + 1) := by
  have hlog : ∃ m : ℕ, x < (2 : ℝ) ^ (m + 1) := by
    obtain ⟨m, hm⟩ := exists_nat_gt x
    have hlt : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self
    exact ⟨m, by rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) m]⟩
  let k := Nat.find hlog
  have hk_lt : x < (2 : ℝ) ^ (k + 1) := Nat.find_spec hlog
  have hk_ge : K ≤ k := by
    by_contra hlt; push Not at hlt
    linarith [pow_le_pow_right₀ (a := (2 : ℝ)) one_le_two (show k + 1 ≤ K + 1 by omega)]
  have hk_le : (2 : ℝ) ^ k ≤ x := by
    rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
    · rw [hk0, pow_zero]; linarith [one_le_pow₀ (a := (2 : ℝ)) one_le_two (n := K + 1)]
    · have hmin := Nat.find_min hlog (Nat.pred_lt hk_pos.ne')
      rw [show (Nat.find hlog).pred + 1 = k from Nat.succ_pred_eq_of_pos hk_pos] at hmin
      exact le_of_not_gt hmin
  exact ⟨k, hk_ge, hk_le, hk_lt.le⟩

private lemma ae_coupledSubordinator_poly_bound {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    ∀ᵐ π ∂prmMeasure, ∃ K : ℕ, ∀ t : ℝ, (2 : ℝ) ^ (K + 1) ≤ |t| →
      |coupledSubordinator α t π| ≤ (2 : ℝ) ^ (1 / α + 1) * |t| ^ (1 / α + 1) := by
  let r : ℝ := 1 / α + 1
  have hr_pos : 0 < r := by positivity
  let δ : ℝ := (α - 1) / 2
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hexp_eq : 1 + r * (-α / 2) = -δ := by dsimp only [r, δ]; field_simp; ring
  let Ep (k : ℕ) : Set (Measure (ℝ × ℝ)) :=
    {π | ((2 : ℝ) ^ (k + 1)) ^ r ≤ coupledSubordinator α ((2 : ℝ) ^ (k + 1)) π}
  let En (k : ℕ) : Set (Measure (ℝ × ℝ)) :=
    {π | ((2 : ℝ) ^ (k + 1)) ^ r ≤ -coupledSubordinator α (-((2 : ℝ) ^ (k + 1))) π}
  have hbound (k : ℕ) :
      ENNReal.ofReal (2 * (2 : ℝ) ^ (k + 1) * (((2 : ℝ) ^ (k + 1)) ^ r) ^ (-α / 2)) =
      ENNReal.ofReal (2 * ((2 : ℝ) ^ (-δ)) ^ (k + 1)) := by
    congr 1
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
    rw [← Real.rpow_mul h2pos.le,
      mul_assoc, ← Real.rpow_one_add' h2pos.le (by linarith [hδ_pos] : 1 + r * (-α / 2) ≠ 0),
      hexp_eq, ← Real.rpow_natCast (2 : ℝ) (k + 1), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      mul_comm ((k + 1 : ℕ) : ℝ) (-δ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_natCast]
  have hsum_fin : ∑' k : ℕ, ENNReal.ofReal (2 * ((2 : ℝ) ^ (-δ)) ^ (k + 1)) ≠ ∞ := by
    have hratio_lt : (2 : ℝ) ^ (-δ) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    have hsumm : Summable (fun k : ℕ ↦ 2 * ((2 : ℝ) ^ (-δ)) ^ (k + 1)) :=
      ((summable_geometric_of_lt_one (by positivity) hratio_lt).mul_left
        (2 * (2 : ℝ) ^ (-δ))).congr fun k ↦ by rw [pow_succ']; ring
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsumm]
    exact ENNReal.ofReal_ne_top
  have hEp_sum : ∑' k : ℕ, prmMeasure (Ep k) ≠ ∞ :=
    ne_top_of_le_ne_top hsum_fin (tsum_le_tsum (fun k ↦ by
      rw [← hbound k]
      exact prmMeasure_coupledSubordinator_ge_le hα1 hα2 (by positivity) (by positivity)))
  have hEn_sum : ∑' k : ℕ, prmMeasure (En k) ≠ ∞ :=
    ne_top_of_le_ne_top hsum_fin (tsum_le_tsum (fun k ↦ by
      rw [← hbound k]
      exact prmMeasure_neg_coupledSubordinator_ge_le hα1 hα2 (by positivity) (by positivity)))
  have hae_bc {E : ℕ → Set (Measure (ℝ × ℝ))} (hsum : ∑' k, prmMeasure (E k) ≠ ∞) :
      ∀ᵐ π ∂prmMeasure, ∀ᶠ k : ℕ in atTop, π ∉ E k := by
    have hcompl : (limsup E atTop)ᶜ ∈ ae prmMeasure := by
      rw [mem_ae_iff, compl_compl]; exact measure_limsup_atTop_eq_zero hsum
    filter_upwards [hcompl] with π hπ
    simpa only [mem_compl_iff, mem_limsup_iff_frequently_mem, not_frequently] using hπ
  filter_upwards [hae_bc hEp_sum, hae_bc hEn_sum] with π hp hn
  obtain ⟨Kp, hKp⟩ := eventually_atTop.mp hp
  obtain ⟨Kn, hKn⟩ := eventually_atTop.mp hn
  refine ⟨max Kp Kn, fun t ht ↦ ?_⟩
  have hstep {k : ℕ} {val bound x : ℝ} (h1 : val ≤ bound) (h2 : bound < ((2 : ℝ) ^ (k + 1)) ^ r)
      (hkle : (2 : ℝ) ^ k ≤ x) : val ≤ (2 : ℝ) ^ r * x ^ r := by
    calc val ≤ ((2 : ℝ) ^ (k + 1)) ^ r := h1.trans h2.le
      _ = (2 : ℝ) ^ r * ((2 : ℝ) ^ k) ^ r := by
          rw [pow_succ', Real.mul_rpow (by norm_num) (by positivity)]
      _ ≤ (2 : ℝ) ^ r * x ^ r :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) hkle hr_pos.le) (by positivity)
  rcases le_or_gt 0 t with ht0 | ht0
  · rw [abs_of_nonneg ht0] at ht ⊢
    obtain ⟨k, hk, hkle, hkle'⟩ := exists_dyadic_bracket ht
    rw [abs_of_nonneg (by simpa only [coupledSubordinator_zero] using
      monotone_coupledSubordinator α π ht0)]
    exact hstep (monotone_coupledSubordinator α π hkle')
      (not_le.mp (hKp k (le_trans (le_max_left _ _) hk))) hkle
  · rw [abs_of_neg ht0] at ht ⊢
    obtain ⟨k, hk, hkle, hkle'⟩ := exists_dyadic_bracket ht
    rw [abs_of_nonpos (by simpa only [coupledSubordinator_zero] using
      monotone_coupledSubordinator α π ht0.le)]
    exact hstep (neg_le_neg (monotone_coupledSubordinator α π
      (by linarith : -((2 : ℝ) ^ (k + 1)) ≤ t)))
      (not_le.mp (hKn k (le_trans (le_max_right _ _) hk))) hkle

private lemma exists_bound_of_cadlag_cocompact {f : ℝ → ℝ} {γ ε : ℝ} (hcad : IsCadlag f)
    (hε : 0 < ε)
    (hlim : Tendsto (fun u : ℝ ↦ f u / |u| ^ γ) (Filter.cocompact ℝ) (𝓝 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, |f u| ≤ C + ε * |u| ^ γ := by
  have hev := Metric.tendsto_nhds.mp hlim ε hε
  rw [cocompact_eq_atBot_atTop, Filter.eventually_sup] at hev
  obtain ⟨M1, hM1⟩ := Filter.eventually_atBot.mp hev.1
  obtain ⟨M2, hM2⟩ := Filter.eventually_atTop.mp hev.2
  let M : ℝ := max (max (-M1) M2) 1
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨C0, hC0⟩ := (isBounded_image_of_isCadlag_of_isCompact hcad (s := Icc (-M) M)
    isCompact_Icc).subset_closedBall (0 : ℝ)
  refine ⟨max C0 0, le_max_right _ _, fun u ↦ ?_⟩
  by_cases hu : |u| ≤ M
  · have hb : |f u| ≤ C0 := by
      simpa [Metric.mem_closedBall, Real.dist_eq] using hC0 ⟨u, abs_le.mp hu, rfl⟩
    linarith [le_max_left C0 0, mul_nonneg hε.le (Real.rpow_nonneg (abs_nonneg u) γ)]
  · push Not at hu
    have hu_pos : 0 < |u| := lt_trans hM_pos hu
    have hdiv : |f u / |u| ^ γ| < ε := by
      rcases le_or_gt 0 u with hu0 | hu0
      · rw [abs_of_nonneg hu0] at hu
        have h := hM2 u (by linarith [le_trans (le_max_right (-M1) M2) (le_max_left _ (1 : ℝ))])
        rw [Real.dist_eq, sub_zero] at h; exact h
      · rw [abs_of_neg hu0] at hu
        have h := hM1 u (by linarith [le_trans (le_max_left (-M1) M2) (le_max_left _ (1 : ℝ))])
        rw [Real.dist_eq, sub_zero] at h; exact h
    rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hu_pos γ),
      div_lt_iff₀ (Real.rpow_pos_of_pos hu_pos γ)] at hdiv
    linarith [le_max_right C0 0]

/-- Lemma 3.1(i): `levyTemperedSet α` has full `levyProbMeasure` for every $\alpha \in (1, 2)$. -/
theorem ae_mem_levyTemperedSet {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    ∀ᵐ ωπ ∂levyProbMeasure, ωπ ∈ levyTemperedSet α := by
  let r : ℝ := 1 / α + 1
  have hr_lt : r < 2 := by
    dsimp only [r]; have : 1 / α < 1 := (div_lt_one (by linarith)).mpr hα1; linarith
  have hr_pos : 0 < r := by positivity
  let γ : ℝ := (1 / 2 + 1 / r) / 2
  have h1r : 1 / 2 < 1 / r := by rw [one_div_lt_one_div (by norm_num) hr_pos]; exact hr_lt
  have hγ_gt : 1 / 2 < γ := by dsimp only [γ]; linarith
  have hγ_pos : 0 < γ := by linarith
  have hγr_lt : γ * r < 1 := by
    have h := mul_lt_mul_of_pos_right (show γ < 1 / r by dsimp only [γ]; linarith) hr_pos
    rwa [one_div_mul_cancel hr_pos.ne'] at h
  have hW_ae : ∀ᵐ ω ∂twoSidedWienerMeasure,
      ω 0 = 0 ∧ Tendsto (fun u : ℝ ↦ ω u / |u| ^ γ) (Filter.cocompact ℝ) (𝓝 0) :=
    ae_eval_zero_twoSidedWienerMeasure.and (ae_sublinear_twoSidedWienerMeasure hγ_gt)
  have hP_ae : ∀ᵐ π ∂prmMeasure,
      π ∈ goodPRMSet ∧ ∃ K : ℕ, ∀ t : ℝ, (2 : ℝ) ^ (K + 1) ≤ |t| →
        |coupledSubordinator α t π| ≤ (2 : ℝ) ^ r * |t| ^ r :=
    ae_mem_goodPRMSet.and (ae_coupledSubordinator_poly_bound hα1 hα2)
  rw [levyProbMeasure_def]
  have hprod := (Measure.quasiMeasurePreserving_fst.ae hW_ae).and
    (Measure.quasiMeasurePreserving_snd.ae hP_ae)
  filter_upwards [hprod] with ⟨ω, π⟩ ⟨⟨h0, hWlim⟩, ⟨hgood, K, hK⟩⟩
  refine ⟨h0, hgood, ?_⟩
  obtain ⟨C, _, hWbound⟩ :=
    exists_bound_of_cadlag_cocompact ω.continuous.isCadlag one_pos hWlim
  refine squeeze_zero_norm' ?_ (by
    have h1 : Tendsto (fun t : ℝ ↦ C / |t|) (Filter.cocompact ℝ) (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_abs_cocompact
    have hrp : Tendsto (fun x : ℝ ↦ x ^ (γ * r - 1)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < -(γ * r - 1))).congr fun x ↦ by congr 1; ring
    have h2 : Tendsto (fun t : ℝ ↦ ((2 : ℝ) ^ r) ^ γ * |t| ^ (γ * r - 1))
        (Filter.cocompact ℝ) (𝓝 0) := by
      simpa [mul_zero] using (hrp.comp tendsto_abs_cocompact).const_mul (((2 : ℝ) ^ r) ^ γ)
    simpa [add_zero] using h1.add h2)
  filter_upwards [tendsto_abs_cocompact.eventually (eventually_ge_atTop ((2 : ℝ) ^ (K + 1)))]
    with t ht
  have ht_pos : 0 < |t| := lt_of_lt_of_le (by positivity) ht
  rw [Real.norm_eq_abs, abs_div, subordinatedBrownian_def]
  have h1 : |ω (coupledSubordinator α t π)| ≤ C + ((2 : ℝ) ^ r * |t| ^ r) ^ γ := by
    have hb := hWbound (coupledSubordinator α t π)
    rw [one_mul] at hb
    exact hb.trans (add_le_add_right (Real.rpow_le_rpow (abs_nonneg _) (hK t ht) hγ_pos.le) C)
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul ht_pos.le, mul_comm r γ] at h1
  calc |ω (coupledSubordinator α t π)| / |t|
      ≤ (C + ((2 : ℝ) ^ r) ^ γ * |t| ^ (γ * r)) / |t| := div_le_div_of_nonneg_right h1 ht_pos.le
    _ = C / |t| + ((2 : ℝ) ^ r) ^ γ * |t| ^ (γ * r - 1) := by
        rw [add_div, mul_div_assoc, Real.rpow_sub ht_pos, Real.rpow_one]

theorem levyProbMeasure_compl_levyTemperedSet {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    levyProbMeasure (levyTemperedSet α)ᶜ = 0 :=
  ae_iff.mp (ae_mem_levyTemperedSet hα1 hα2)

/-- Lemma 3.1(i) ($\alpha = 2$): `brownianTemperedSet` has full `levyProbMeasure`. -/
theorem ae_mem_brownianTemperedSet : ∀ᵐ ωπ ∂levyProbMeasure, ωπ ∈ brownianTemperedSet := by
  have hW_ae : ∀ᵐ ω ∂twoSidedWienerMeasure,
      ω 0 = 0 ∧ Tendsto (fun t : ℝ ↦ ω t / |t| ^ (1 : ℝ)) (Filter.cocompact ℝ) (𝓝 0) :=
    ae_eval_zero_twoSidedWienerMeasure.and (ae_sublinear_twoSidedWienerMeasure (by norm_num))
  rw [levyProbMeasure_def]
  have hprod := (Measure.quasiMeasurePreserving_fst.ae hW_ae).and
    (Measure.quasiMeasurePreserving_snd.ae ae_mem_goodPRMSet)
  filter_upwards [hprod] with ⟨ω, π⟩ ⟨⟨h0, hlim⟩, hgood⟩
  refine ⟨h0, hgood, ?_⟩
  rw [tendsto_zero_iff_norm_tendsto_zero] at hlim ⊢
  exact hlim.congr fun t ↦ by simp [brownianCoord_def, Real.norm_eq_abs]

theorem levyProbMeasure_compl_brownianTemperedSet :
    levyProbMeasure brownianTemperedSetᶜ = 0 :=
  ae_iff.mp ae_mem_brownianTemperedSet

lemma levyTemperedSet_fst_zero {α : ℝ} {ωπ : LevySampleSpace} (h : ωπ ∈ levyTemperedSet α) :
    ωπ.1 0 = 0 := h.1

lemma levyTemperedSet_snd_good {α : ℝ} {ωπ : LevySampleSpace} (h : ωπ ∈ levyTemperedSet α) :
    ωπ.2 ∈ goodPRMSet := h.2.1

lemma levyTemperedSet_tendsto_atTop {α : ℝ} {ωπ : LevySampleSpace} (h : ωπ ∈ levyTemperedSet α) :
    Tendsto (fun t : ℝ ↦ subordinatedBrownian α t ωπ / t) atTop (𝓝 0) :=
  h.2.2.mono_left (by rw [cocompact_eq_atBot_atTop]; exact le_sup_right)

lemma levyTemperedSet_tendsto_atBot {α : ℝ} {ωπ : LevySampleSpace} (h : ωπ ∈ levyTemperedSet α) :
    Tendsto (fun t : ℝ ↦ subordinatedBrownian α t ωπ / t) atBot (𝓝 0) :=
  h.2.2.mono_left (by rw [cocompact_eq_atBot_atTop]; exact le_sup_left)

lemma brownianTemperedSet_fst_zero {ωπ : LevySampleSpace} (h : ωπ ∈ brownianTemperedSet) :
    ωπ.1 0 = 0 := h.1

lemma brownianTemperedSet_snd_good {ωπ : LevySampleSpace} (h : ωπ ∈ brownianTemperedSet) :
    ωπ.2 ∈ goodPRMSet := h.2.1

lemma brownianTemperedSet_tendsto_atTop {ωπ : LevySampleSpace} (h : ωπ ∈ brownianTemperedSet) :
    Tendsto (fun t : ℝ ↦ brownianCoord t ωπ / t) atTop (𝓝 0) :=
  h.2.2.mono_left (by rw [cocompact_eq_atBot_atTop]; exact le_sup_right)

lemma brownianTemperedSet_tendsto_atBot {ωπ : LevySampleSpace} (h : ωπ ∈ brownianTemperedSet) :
    Tendsto (fun t : ℝ ↦ brownianCoord t ωπ / t) atBot (𝓝 0) :=
  h.2.2.mono_left (by rw [cocompact_eq_atBot_atTop]; exact le_sup_left)

end Lemma31Part1

/-! ### 4. Pathwise Deterministic Ornstein--Uhlenbeck Theory -/

section PathwiseOU

lemma integral_exp_Iic_zero : ∫ s in Iic (0 : ℝ), Real.exp s = 1 := by
  have h1 : ∫ s in Iic (0 : ℝ), Real.exp s = ∫ u in Ioi (0 : ℝ), Real.exp (-u) := by
    simpa only [neg_zero, neg_neg] using
      integral_comp_neg_Iic (c := (0 : ℝ)) (f := fun u : ℝ ↦ Real.exp (-u))
  rw [h1, integral_exp_neg_Ioi_zero]

lemma integrableOn_Iic_zero_of_Ioi {f : ℝ → ℝ}
    (hf : IntegrableOn (fun u : ℝ ↦ f (-u)) (Ioi (0 : ℝ))) :
    IntegrableOn f (Iic (0 : ℝ)) := by
  have hIci : IntegrableOn (fun u : ℝ ↦ f (-u)) ((Neg.neg : ℝ → ℝ) ⁻¹' Iic (0 : ℝ)) := by
    simpa [show (Neg.neg : ℝ → ℝ) ⁻¹' Iic (0 : ℝ) = Ici (0 : ℝ) by ext x; simp] using
      (integrableOn_Ici_iff_integrableOn_Ioi).mpr hf
  exact ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (MeasurableEquiv.neg ℝ).measurableEmbedding).mp hIci

lemma integrableOn_exp_Iic_zero : IntegrableOn Real.exp (Iic (0 : ℝ)) :=
  integrableOn_Iic_zero_of_Ioi (by
    simpa [neg_one_mul] using integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) (0 : ℝ))

lemma integrableOn_neg_mul_exp_Iic_zero :
    IntegrableOn (fun s : ℝ ↦ (-s) * Real.exp s) (Iic (0 : ℝ)) :=
  integrableOn_Iic_zero_of_Ioi <|
    (Real.GammaIntegral_convergent (s := (2 : ℝ)) (by norm_num)).congr_fun
      (fun _ _ ↦ by simp only [neg_neg, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, mul_comm])
      measurableSet_Ioi

lemma integral_neg_mul_exp_Iic_zero : ∫ s in Iic (0 : ℝ), (-s) * Real.exp s = 1 := by
  have h1 : ∫ s in Iic (0 : ℝ), (-s) * Real.exp s = ∫ u in Ioi (0 : ℝ), u * Real.exp (-u) := by
    simpa [neg_zero] using
      integral_comp_neg_Iic (c := (0 : ℝ)) (f := fun u : ℝ ↦ u * Real.exp (-u))
  have hg := Real.Gamma_eq_integral (s := (2 : ℝ)) (by norm_num)
  rw [show Real.Gamma 2 = 1 by simp] at hg
  rw [h1, hg]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
    simp only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, mul_comm]

private lemma linear_bound_of_cadlag_sublinear {L : ℝ → ℝ} (hcad : IsCadlag L)
    (hlim : Tendsto (fun t : ℝ ↦ L t / t) (Filter.cocompact ℝ) (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |L t| ≤ C + ε * |t| := by
  have hlim' : Tendsto (fun t : ℝ ↦ L t / |t| ^ (1 : ℝ)) (Filter.cocompact ℝ) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero] at hlim ⊢
    exact hlim.congr fun t ↦ by simp [Real.norm_eq_abs]
  obtain ⟨C, hC, hb⟩ := exists_bound_of_cadlag_cocompact hcad hε hlim'
  exact ⟨C, hC, fun t ↦ by simpa [Real.rpow_one] using hb t⟩

private lemma integrableOn_exp_mul_shift {L : ℝ → ℝ} (hcad : IsCadlag L) (hmeas : Measurable L)
    (hlim : Tendsto (fun t : ℝ ↦ L t / t) (Filter.cocompact ℝ) (𝓝 0)) (t : ℝ) :
    IntegrableOn (fun s : ℝ ↦ Real.exp s * L (t + s)) (Iic (0 : ℝ)) := by
  obtain ⟨C, _, hbound⟩ := linear_bound_of_cadlag_sublinear hcad hlim one_pos
  have hdom : IntegrableOn (fun s : ℝ ↦ (C + |t|) * Real.exp s + (-s) * Real.exp s) (Iic (0 : ℝ)) :=
    (integrableOn_exp_Iic_zero.const_mul _).add integrableOn_neg_mul_exp_Iic_zero
  have hm : Measurable (fun s : ℝ ↦ Real.exp s * L (t + s)) :=
    Real.continuous_exp.measurable.mul (hmeas.comp (measurable_const.add measurable_id))
  refine hdom.mono' hm.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Iic fun s (hs : s ≤ 0) ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos s)]
  have habs : |t + s| ≤ |t| + (-s) := by
    calc |t + s| ≤ |t| + |s| := abs_add_le t s
      _ = |t| + (-s) := by rw [abs_of_nonpos hs]
  have h1 : |L (t + s)| ≤ C + |t| + (-s) := by linarith [hbound (t + s)]
  nlinarith [Real.exp_pos s]

private lemma integrableOn_exp_mul_Iic {L : ℝ → ℝ} (hcad : IsCadlag L) (hmeas : Measurable L)
    (hlim : Tendsto (fun t : ℝ ↦ L t / t) (Filter.cocompact ℝ) (𝓝 0)) (t : ℝ) :
    IntegrableOn (fun u : ℝ ↦ Real.exp u * L u) (Iic t) := by
  have hscaled : IntegrableOn (fun s : ℝ ↦ Real.exp t * (Real.exp s * L (t + s))) (Iic (0 : ℝ)) :=
    (integrableOn_exp_mul_shift hcad hmeas hlim t).const_mul (Real.exp t)
  have hcongr : IntegrableOn (fun s : ℝ ↦ Real.exp (t + s) * L (t + s)) (Iic (0 : ℝ)) :=
    IntegrableOn.congr_fun hscaled (fun s _ ↦ by rw [Real.exp_add, mul_assoc]) measurableSet_Iic
  have hpre : (fun s : ℝ ↦ t + s) ⁻¹' Iic t = Iic (0 : ℝ) := by ext s; simp
  rw [← hpre] at hcongr
  exact ((measurePreserving_add_left volume t).integrableOn_comp_preimage
    (MeasurableEquiv.addLeft t).measurableEmbedding).mp hcongr

private lemma ouConv_eq_exp_neg_mul_Iic {L : ℝ → ℝ} (t : ℝ) :
    ∫ s in Iic (0 : ℝ), Real.exp s * L (t + s) =
      Real.exp (-t) * ∫ u in Iic t, Real.exp u * L u := by
  have hpre : (fun s : ℝ ↦ t + s) ⁻¹' Iic t = Iic (0 : ℝ) := by ext s; simp
  have hsub : ∫ u in Iic t, Real.exp u * L u =
      ∫ s in Iic (0 : ℝ), Real.exp (t + s) * L (t + s) := by
    rw [← hpre]
    exact ((measurePreserving_add_left volume t).setIntegral_preimage_emb
      (MeasurableEquiv.addLeft t).measurableEmbedding (fun u ↦ Real.exp u * L u) (Iic t)).symm
  rw [hsub, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Iic fun s _ ↦ ?_
  rw [Real.exp_add, ← mul_assoc, ← mul_assoc, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, one_mul]

private lemma intervalIntegrable_of_cadlag {L : ℝ → ℝ} (hcad : IsCadlag L) (hmeas : Measurable L)
    (a b : ℝ) : IntervalIntegrable L volume a b := by
  obtain ⟨C, hC⟩ := (isBounded_image_of_isCadlag_of_isCompact hcad (s := uIcc a b)
    isCompact_uIcc).subset_closedBall 0
  have hb : IntegrableOn L (uIoc a b) :=
    IntegrableOn.of_bound measure_Ioc_lt_top hmeas.aestronglyMeasurable C
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ by
        simpa [Metric.mem_closedBall, Real.dist_eq] using hC ⟨x, Ioc_subset_Icc_self hx, rfl⟩)
  exact ⟨hb.mono_set (Ioc_subset_Ioc (min_le_left a b) (le_max_right a b)),
    hb.mono_set (Ioc_subset_Ioc (min_le_right a b) (le_max_left a b))⟩

private lemma integral_Iic_sub_eq_interval {L : ℝ → ℝ} (hcad : IsCadlag L) (hmeas : Measurable L)
    (hlim : Tendsto (fun t : ℝ ↦ L t / t) (Filter.cocompact ℝ) (𝓝 0)) (a b : ℝ) :
    (∫ u in Iic b, Real.exp u * L u) - (∫ u in Iic a, Real.exp u * L u) =
      ∫ u in a..b, Real.exp u * L u := by
  rcases le_or_gt a b with hab | hab
  · rw [intervalIntegral.integral_of_le hab, sub_eq_iff_eq_add',
      ← setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        (integrableOn_exp_mul_Iic hcad hmeas hlim a)
        ((integrableOn_exp_mul_Iic hcad hmeas hlim b).mono_set Ioc_subset_Iic_self),
      Iic_union_Ioc_eq_Iic hab]
  · rw [intervalIntegral.integral_of_ge hab.le]
    have h1 : ∫ u in Iic a, Real.exp u * L u =
        (∫ u in Iic b, Real.exp u * L u) + ∫ u in Ioc b a, Real.exp u * L u := by
      rw [← setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        (integrableOn_exp_mul_Iic hcad hmeas hlim b)
        ((integrableOn_exp_mul_Iic hcad hmeas hlim a).mono_set Ioc_subset_Iic_self),
        Iic_union_Ioc_eq_Iic hab.le]
    linarith

private lemma continuous_ouConv {L : ℝ → ℝ} (hcad : IsCadlag L) (hmeas : Measurable L)
    (hlim : Tendsto (fun t : ℝ ↦ L t / t) (Filter.cocompact ℝ) (𝓝 0)) :
    Continuous (fun t : ℝ ↦ ∫ s in Iic (0 : ℝ), Real.exp s * L (t + s)) := by
  have hint_exp (a b : ℝ) : IntervalIntegrable (fun u : ℝ ↦ Real.exp u * L u) volume a b :=
    (intervalIntegrable_of_cadlag hcad hmeas a b).continuousOn_mul Real.continuous_exp.continuousOn
  have hF_cont : Continuous (fun t : ℝ ↦ ∫ u in Iic t, Real.exp u * L u) := by
    rw [show (fun t : ℝ ↦ ∫ u in Iic t, Real.exp u * L u) =
      fun t ↦ (∫ u in Iic (0 : ℝ), Real.exp u * L u) + ∫ u in (0 : ℝ)..t, Real.exp u * L u from
      funext fun t ↦ by linarith [integral_Iic_sub_eq_interval hcad hmeas hlim 0 t]]
    exact continuous_const.add (intervalIntegral.continuous_primitive hint_exp 0)
  rw [show (fun t : ℝ ↦ ∫ s in Iic (0 : ℝ), Real.exp s * L (t + s)) =
    fun t ↦ Real.exp (-t) * ∫ u in Iic t, Real.exp u * L u from
    funext (ouConv_eq_exp_neg_mul_Iic (L := L))]
  exact (Real.continuous_exp.comp continuous_neg).mul hF_cont

private lemma integral_exp_neg_interval (a b : ℝ) :
    ∫ r in a..b, Real.exp (-r) = Real.exp (-a) - Real.exp (-b) := by
  have hd (r : ℝ) : HasDerivAt (fun x : ℝ ↦ -Real.exp (-x)) (Real.exp (-r)) r := by
    have h1 := ((Real.hasDerivAt_exp (-r)).comp r (hasDerivAt_neg r)).neg
    rw [show -(Real.exp (-r) * (-1)) = Real.exp (-r) by ring] at h1
    exact h1.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
  linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hd r)
    ((Real.continuous_exp.comp continuous_neg).intervalIntegrable a b)]

private lemma ouConv_langevin_identity {L : ℝ → ℝ} (hcad : IsCadlag L) (hmeas : Measurable L)
    (hlim : Tendsto (fun t : ℝ ↦ L t / t) (Filter.cocompact ℝ) (𝓝 0)) (t : ℝ) :
    let g := fun r : ℝ ↦ ∫ s in Iic (0 : ℝ), Real.exp s * L (r + s)
    g t - g 0 = ∫ r in (0 : ℝ)..t, (L r - g r) := by
  intro g
  let F : ℝ → ℝ := fun r ↦ ∫ u in Iic r, Real.exp u * L u
  have hg_eq (r : ℝ) : g r = Real.exp (-r) * F r := ouConv_eq_exp_neg_mul_Iic r
  have hL_int (a b : ℝ) : IntervalIntegrable L volume a b :=
    intervalIntegrable_of_cadlag hcad hmeas a b
  have hF_exp_int (a b : ℝ) : IntervalIntegrable (fun u ↦ Real.exp u * L u) volume a b :=
    (hL_int a b).continuousOn_mul Real.continuous_exp.continuousOn
  have hF_diff (a b : ℝ) : F b - F a = ∫ u in a..b, Real.exp u * L u :=
    integral_Iic_sub_eq_interval hcad hmeas hlim a b
  rw [intervalIntegral.integral_sub (hL_int 0 t)
    ((continuous_ouConv hcad hmeas hlim).intervalIntegrable 0 t)]
  suffices hmain : ∫ r in (0 : ℝ)..t, g r = g 0 - g t + ∫ r in (0 : ℝ)..t, L r by linarith
  have htri (a b : ℝ) (hab : a ≤ b) :
      ∫ r in a..b, Real.exp (-r) * (∫ u in a..r, Real.exp u * L u) =
        (∫ u in a..b, L u) - Real.exp (-b) * (∫ u in a..b, Real.exp u * L u) := by
    let S : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
    have hS : MeasurableSet S := measurableSet_le measurable_snd measurable_fst
    let K : ℝ → ℝ → ℝ :=
      fun r u ↦ S.indicator (fun p ↦ Real.exp (-p.1) * (Real.exp p.2 * L p.2)) (r, u)
    have hK_meas : Measurable (Function.uncurry K) :=
      ((Real.continuous_exp.measurable.comp measurable_fst.neg).mul
        ((Real.continuous_exp.measurable.comp measurable_snd).mul
          (hmeas.comp measurable_snd))).indicator hS
    obtain ⟨C, hC⟩ := (isBounded_image_of_isCadlag_of_isCompact hcad (s := Icc a b)
      isCompact_Icc).subset_closedBall 0
    have hC_nn : 0 ≤ C := le_trans (abs_nonneg _)
      (by simpa [Metric.mem_closedBall, Real.dist_eq] using hC ⟨a, left_mem_Icc.mpr hab, rfl⟩)
    have hK_int : Integrable (Function.uncurry K)
        ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) := by
      refine Integrable.of_bound hK_meas.aestronglyMeasurable (Real.exp (-a) * (Real.exp b * C)) ?_
      rw [Measure.prod_restrict]
      refine ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc)
        fun ⟨r, u⟩ ⟨hr, hu⟩ ↦ ?_
      change ‖K r u‖ ≤ _
      dsimp only [K]
      by_cases hru : u ≤ r
      · rw [indicator_of_mem (show (r, u) ∈ S from hru), Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
        have hLu : |L u| ≤ C := by
          simpa [Metric.mem_closedBall, Real.dist_eq] using hC ⟨u, Ioc_subset_Icc_self hu, rfl⟩
        exact mul_le_mul (Real.exp_le_exp.mpr (by linarith [hr.1]))
          (mul_le_mul (Real.exp_le_exp.mpr hu.2) hLu (abs_nonneg _) (Real.exp_pos _).le)
          (by positivity) (Real.exp_pos _).le
      · rw [indicator_of_notMem (show (r, u) ∉ S from hru), norm_zero]; positivity
    have hlhs : ∫ r in Ioc a b, ∫ u in Ioc a b, K r u =
        ∫ r in a..b, Real.exp (-r) * (∫ u in a..r, Real.exp u * L u) := by
      rw [intervalIntegral.integral_of_le hab]
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      rw [intervalIntegral.integral_of_le hr.1.le, ← integral_const_mul,
        ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      by_cases hu : u ∈ Ioc a r
      · have hub : u ∈ Ioc a b := ⟨hu.1, hu.2.trans hr.2⟩
        simp only [K, S, indicator_of_mem hub, indicator_of_mem hu,
          indicator_of_mem (show (r, u) ∈ S from hu.2)]
      · rw [indicator_of_notMem hu]
        by_cases hub : u ∈ Ioc a b
        · rw [indicator_of_mem hub]
          exact indicator_of_notMem (show (r, u) ∉ S from fun h ↦ hu ⟨hub.1, h⟩) _
        · rw [indicator_of_notMem hub]
    have hrhs : ∫ u in Ioc a b, ∫ r in Ioc a b, K r u =
        (∫ u in a..b, L u) - Real.exp (-b) * (∫ u in a..b, Real.exp u * L u) := by
      have hinner (u : ℝ) (hu : u ∈ Ioc a b) :
          ∫ r in Ioc a b, K r u = L u - Real.exp (-b) * (Real.exp u * L u) := by
        have hset : ∫ r in Ioc a b, K r u =
            (∫ r in Ioc u b, Real.exp (-r)) * (Real.exp u * L u) := by
          rw [← integral_mul_const, ← integral_indicator measurableSet_Ioc,
            ← integral_indicator measurableSet_Ioc]
          refine integral_congr_ae ?_
          filter_upwards [show ∀ᵐ r ∂volume, r ≠ u by rw [ae_iff]; simp] with r hru
          by_cases hr : r ∈ Ioc u b
          · have hrb : r ∈ Ioc a b := ⟨lt_trans hu.1 hr.1, hr.2⟩
            simp only [K, S, indicator_of_mem hrb, indicator_of_mem hr,
              indicator_of_mem (show (r, u) ∈ S from hr.1.le)]
          · rw [indicator_of_notMem hr]
            by_cases hrb : r ∈ Ioc a b
            · rw [indicator_of_mem hrb]
              exact indicator_of_notMem
                (show (r, u) ∉ S from fun h ↦ hr ⟨lt_of_le_of_ne h hru.symm, hrb.2⟩) _
            · rw [indicator_of_notMem hrb]
        rw [hset, ← intervalIntegral.integral_of_le hu.2, integral_exp_neg_interval, sub_mul,
          ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      rw [setIntegral_congr_fun measurableSet_Ioc hinner, ← intervalIntegral.integral_of_le hab,
        intervalIntegral.integral_sub (hL_int a b) ((hF_exp_int a b).const_mul _),
        intervalIntegral.integral_const_mul]
    rw [← hlhs, integral_integral_swap hK_int, hrhs]
  have hseg (a b : ℝ) (hab : a ≤ b) : ∫ r in a..b, g r = g a - g b + ∫ r in a..b, L r := by
    have hcongr : ∫ r in a..b, g r =
        ∫ r in a..b, (Real.exp (-r) * F a + Real.exp (-r) * ∫ u in a..r, Real.exp u * L u) :=
      intervalIntegral.integral_congr fun r _ ↦ by
        rw [hg_eq r, ← mul_add, ← hF_diff a r, add_sub_cancel]
    have hcont1 : IntervalIntegrable (fun r : ℝ ↦ Real.exp (-r) * F a) volume a b :=
      ((Real.continuous_exp.comp continuous_neg).mul continuous_const).intervalIntegrable a b
    have hcont2 : IntervalIntegrable
        (fun r : ℝ ↦ Real.exp (-r) * ∫ u in a..r, Real.exp u * L u) volume a b :=
      ((Real.continuous_exp.comp continuous_neg).mul
        (intervalIntegral.continuous_primitive hF_exp_int a)).intervalIntegrable a b
    rw [hcongr, intervalIntegral.integral_add hcont1 hcont2, intervalIntegral.integral_mul_const,
      integral_exp_neg_interval a b, htri a b hab, ← hF_diff a b]
    simp only [hg_eq]; ring
  rcases le_or_gt 0 t with ht | ht
  · exact hseg 0 t ht
  · rw [intervalIntegral.integral_symm t 0, intervalIntegral.integral_symm t 0, hseg t 0 ht.le]
    ring

private lemma unique_of_langevin_path {L z y : ℝ → ℝ}
    (hz_eq : ∀ t, z t - z 0 = -(∫ s in (0 : ℝ)..t, z s) + L t)
    (hy_eq : ∀ t, y t - y 0 = -(∫ s in (0 : ℝ)..t, y s) + L t)
    (hz_int : ∀ t, IntervalIntegrable z volume 0 t)
    (hy_int : ∀ t, IntervalIntegrable y volume 0 t)
    (hz_lim : Tendsto (fun t : ℝ ↦ Real.exp t * z t) atBot (𝓝 0))
    (hy_lim : Tendsto (fun t : ℝ ↦ Real.exp t * y t) atBot (𝓝 0)) :
    ∀ t : ℝ, y t = z t := by
  let d : ℝ → ℝ := fun t ↦ y t - z t
  have hd_eq (t : ℝ) : d t = d 0 - ∫ s in (0 : ℝ)..t, d s := by
    have hsub := intervalIntegral.integral_sub (hy_int t) (hz_int t)
    dsimp only [d]; linarith [hy_eq t, hz_eq t]
  have hd_loc (a b : ℝ) : IntervalIntegrable d volume a b :=
    ((hy_int a).symm.trans (hy_int b)).sub ((hz_int a).symm.trans (hz_int b))
  have hd_cont : Continuous d := by
    rw [show d = fun t ↦ d 0 - ∫ s in (0 : ℝ)..t, d s from funext hd_eq]
    exact continuous_const.sub (intervalIntegral.continuous_primitive hd_loc 0)
  have hd_deriv (t : ℝ) : HasDerivAt d (-d t) t := by
    have hprim := intervalIntegral.integral_hasDerivAt_right (hd_loc 0 t)
      (hd_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hd_cont.continuousAt
    have h1 := (hasDerivAt_const t (d 0)).sub hprim
    rw [zero_sub] at h1
    exact h1.congr_of_eventuallyEq (.of_forall fun x ↦ hd_eq x)
  have hprod_deriv (t : ℝ) : HasDerivAt (fun x ↦ Real.exp x * d x) 0 t := by
    convert (Real.hasDerivAt_exp t).mul (hd_deriv t) using 1; ring
  have hconst (t : ℝ) : Real.exp t * d t = d 0 := by
    simpa [Real.exp_zero] using is_const_of_deriv_eq_zero
      (fun x ↦ (hprod_deriv x).differentiableAt) (fun x ↦ (hprod_deriv x).deriv) t 0
  have hd_lim : Tendsto (fun t : ℝ ↦ Real.exp t * d t) atBot (𝓝 0) := by
    have hsub : Tendsto (fun t : ℝ ↦ Real.exp t * y t - Real.exp t * z t) atBot (𝓝 0) := by
      simpa [sub_zero] using hy_lim.sub hz_lim
    exact hsub.congr fun t ↦ by dsimp only [d]; ring
  have hd0 : d 0 = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun t ↦ (hconst t).symm) hd_lim
  intro t
  have hdt : d t = 0 := (mul_eq_zero.mp (by rw [hconst t, hd0])).resolve_left (Real.exp_pos t).ne'
  dsimp only [d] at hdt; linarith

private lemma tendsto_div_abs_of_ouPath {L : ℝ → ℝ} (hcad : IsCadlag L) (hmeas : Measurable L)
    (hlim : Tendsto (fun t : ℝ ↦ L t / t) (Filter.cocompact ℝ) (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ |L t - ∫ s in Iic (0 : ℝ), Real.exp s * L (t + s)| / |t|)
      (Filter.cocompact ℝ) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨C, _, hbound⟩ := linear_bound_of_cadlag_sublinear hcad hlim (show 0 < ε / 4 by linarith)
  have hconv_bound (t : ℝ) :
      |∫ s in Iic (0 : ℝ), Real.exp s * L (t + s)| ≤ C + ε / 4 + (ε / 4) * |t| := by
    have hdom : IntegrableOn
        (fun s : ℝ ↦ (C + (ε / 4) * |t|) * Real.exp s + (ε / 4) * ((-s) * Real.exp s))
        (Iic (0 : ℝ)) :=
      (integrableOn_exp_Iic_zero.const_mul _).add (integrableOn_neg_mul_exp_Iic_zero.const_mul _)
    calc |∫ s in Iic (0 : ℝ), Real.exp s * L (t + s)|
        ≤ ∫ s in Iic (0 : ℝ), ‖Real.exp s * L (t + s)‖ := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun s : ℝ ↦ Real.exp s * L (t + s))
      _ ≤ ∫ s in Iic (0 : ℝ),
            ((C + (ε / 4) * |t|) * Real.exp s + (ε / 4) * ((-s) * Real.exp s)) := by
          refine setIntegral_mono_on (integrableOn_exp_mul_shift hcad hmeas hlim t).norm hdom
            measurableSet_Iic fun s (hs : s ≤ 0) ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos s)]
          have habs : |t + s| ≤ |t| + (-s) :=
            (abs_add_le t s).trans_eq (by rw [abs_of_nonpos hs])
          have hLts : |L (t + s)| ≤ C + (ε / 4) * |t| + (ε / 4) * (-s) := by
            have hb := hbound (t + s); nlinarith
          linarith [mul_le_mul_of_nonneg_left hLts (Real.exp_pos s).le]
      _ = C + ε / 4 + (ε / 4) * |t| := by
          rw [integral_add (integrableOn_exp_Iic_zero.const_mul _)
            (integrableOn_neg_mul_exp_Iic_zero.const_mul _),
            integral_const_mul, integral_const_mul,
            integral_exp_Iic_zero, integral_neg_mul_exp_Iic_zero]; ring
  filter_upwards [tendsto_abs_cocompact.eventually
    (eventually_ge_atTop (max 1 ((2 * C + ε / 4) / (ε / 4) + 1)))] with t ht
  have ht_pos : 0 < |t| := lt_of_lt_of_le (lt_of_lt_of_le one_pos (le_max_left _ _)) ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (abs_nonneg _) (abs_nonneg _))]
  have hnum : |L t - ∫ s in Iic (0 : ℝ), Real.exp s * L (t + s)| ≤
      (2 * C + ε / 4) + (ε / 2) * |t| := by
    linarith [abs_sub (L t) (∫ s in Iic (0 : ℝ), Real.exp s * L (t + s)), hbound t, hconv_bound t]
  have htail : (2 * C + ε / 4) / |t| < ε / 4 := by
    rw [div_lt_iff₀ ht_pos]
    have hmul := mul_le_mul_of_nonneg_left (le_trans (le_max_right _ _) ht)
      (show 0 ≤ ε / 4 by linarith)
    rw [mul_add, mul_div_cancel₀ _ (by linarith : ε / 4 ≠ 0), mul_one] at hmul; linarith
  calc |L t - ∫ s in Iic (0 : ℝ), Real.exp s * L (t + s)| / |t|
      ≤ ((2 * C + ε / 4) + (ε / 2) * |t|) / |t| := div_le_div_of_nonneg_right hnum ht_pos.le
    _ = (2 * C + ε / 4) / |t| + ε / 2 := by rw [add_div, mul_div_cancel_right₀ _ ht_pos.ne']
    _ < ε := by linarith

private lemma tendsto_exp_mul_atBot_of_div_abs {z : ℝ → ℝ}
    (hz : Tendsto (fun t : ℝ ↦ |z t| / |t|) atBot (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ Real.exp t * z t) atBot (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h1 : Tendsto (fun t : ℝ ↦ Real.exp t * (-t)) atBot (𝓝 0) :=
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp tendsto_neg_atBot_atTop).congr fun _ ↦ by
      simp [pow_one, mul_comm]
  refine squeeze_zero_norm' ?_ (by simpa [mul_zero] using h1.mul hz)
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
  rw [Real.norm_eq_abs, abs_norm, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos t),
    abs_of_neg ht]
  linarith [show Real.exp t * (-t) * (|z t| / (-t)) = Real.exp t * |z t| by
    rw [mul_assoc, mul_div_cancel₀ _ (by linarith : -t ≠ 0)]]

end PathwiseOU

/-! ### 5. Lemma 3.1(ii)--(iii): Stationary Ornstein--Uhlenbeck Processes -/

section Lemma31Parts2And3

/-- Stationary Ornstein--Uhlenbeck random variable
$z(\omega_{\ell^\alpha}) = -\int_{-\infty}^0 e^s L_s^\alpha(\omega, \pi)\,ds$ for the subordinated
$\alpha$-stable Lévy driver (Lemma 3.1(ii)). -/
noncomputable def ouLevy (α : ℝ) (ωπ : LevySampleSpace) : ℝ :=
  -∫ s in Iic (0 : ℝ), Real.exp s * subordinatedBrownian α s ωπ

lemma ouLevy_def (α : ℝ) (ωπ : LevySampleSpace) :
    ouLevy α ωπ = -∫ s in Iic (0 : ℝ), Real.exp s * subordinatedBrownian α s ωπ := by rfl

/-- Stationary Ornstein--Uhlenbeck random variable
$z(\omega) = -\int_{-\infty}^0 e^s W_s(\omega)\,ds$ for the Brownian driver ($\alpha = 2$). -/
noncomputable def ouBrownian (ωπ : LevySampleSpace) : ℝ :=
  -∫ s in Iic (0 : ℝ), Real.exp s * brownianCoord s ωπ

lemma ouBrownian_def (ωπ : LevySampleSpace) :
    ouBrownian ωπ = -∫ s in Iic (0 : ℝ), Real.exp s * brownianCoord s ωπ := by rfl

/-- Integrability of $s \mapsto e^s L_{t+s}^\alpha(\omega, \pi)$ on $(-\infty, 0]$ for
$(\omega, \pi) \in \Omega_\alpha$ (Lemma 3.1(ii)). -/
theorem integrableOn_exp_mul_subordinatedBrownian {α : ℝ} {ωπ : LevySampleSpace}
    (hωπ : ωπ ∈ levyTemperedSet α) (t : ℝ) :
    IntegrableOn (fun s : ℝ ↦ Real.exp s * subordinatedBrownian α (t + s) ωπ) (Iic (0 : ℝ)) :=
  integrableOn_exp_mul_shift (isCadlag_subordinatedBrownian α ωπ)
    ((measurable_uncurry_subordinatedBrownian α).comp (measurable_id.prodMk measurable_const))
    hωπ.2.2 t

/-- Integrability of $s \mapsto e^s W_{t+s}(\omega)$ on $(-\infty, 0]$ for
$(\omega, \pi) \in \Omega_2$ (Lemma 3.1(ii), $\alpha = 2$). -/
theorem integrableOn_exp_mul_brownianCoord {ωπ : LevySampleSpace}
    (hωπ : ωπ ∈ brownianTemperedSet) (t : ℝ) :
    IntegrableOn (fun s : ℝ ↦ Real.exp s * brownianCoord (t + s) ωπ) (Iic (0 : ℝ)) :=
  integrableOn_exp_mul_shift (continuous_brownianCoord ωπ).isCadlag
    (continuous_brownianCoord ωπ).measurable hωπ.2.2 t

/-- Lemma 3.1(ii): shift formula $z(\theta_t^\alpha(\omega, \pi)) = L_t^\alpha(\omega, \pi) -
\int_{-\infty}^0 e^s L_{t+s}^\alpha(\omega, \pi)\,ds$. -/
theorem ouLevy_levyShift {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) {ωπ : LevySampleSpace}
    (hωπ : ωπ ∈ levyTemperedSet α) (t : ℝ) :
    ouLevy α (levyShift α t ωπ) =
      subordinatedBrownian α t ωπ -
        ∫ s in Iic (0 : ℝ), Real.exp s * subordinatedBrownian α (t + s) ωπ := by
  rw [ouLevy_def]
  have hcongr : (fun s : ℝ ↦ Real.exp s * subordinatedBrownian α s (levyShift α t ωπ)) =
      fun s ↦ Real.exp s * subordinatedBrownian α (t + s) ωπ -
        Real.exp s * subordinatedBrownian α t ωπ := by
    ext s; rw [subordinatedBrownian_levyShift hα1 hα2 t s hωπ.1, mul_sub]
  rw [hcongr, integral_sub (integrableOn_exp_mul_subordinatedBrownian hωπ t)
    (integrableOn_exp_Iic_zero.mul_const _), integral_mul_const, integral_exp_Iic_zero, one_mul]
  ring

/-- Lemma 3.1(ii) ($\alpha = 2$): shift formula $z(\theta_t \omega) = W_t(\omega) -
\int_{-\infty}^0 e^s W_{t+s}(\omega)\,ds$. -/
theorem ouBrownian_brownianShift {ωπ : LevySampleSpace} (hωπ : ωπ ∈ brownianTemperedSet) (t : ℝ) :
    ouBrownian (brownianShift t ωπ) =
      brownianCoord t ωπ - ∫ s in Iic (0 : ℝ), Real.exp s * brownianCoord (t + s) ωπ := by
  rw [ouBrownian_def]
  have hcongr : (fun s : ℝ ↦ Real.exp s * brownianCoord s (brownianShift t ωπ)) =
      fun s ↦ Real.exp s * brownianCoord (t + s) ωπ - Real.exp s * brownianCoord t ωπ := by
    ext s; rw [brownianCoord_brownianShift t s hωπ.1, mul_sub]
  rw [hcongr, integral_sub (integrableOn_exp_mul_brownianCoord hωπ t)
    (integrableOn_exp_Iic_zero.mul_const _), integral_mul_const, integral_exp_Iic_zero, one_mul]
  ring

/-- Lemma 3.1(ii): $t \mapsto z(\theta_t^\alpha(\omega, \pi))$ is càdlàg for
$(\omega, \pi) \in \Omega_\alpha$. -/
theorem isCadlag_ouLevy_shift {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) {ωπ : LevySampleSpace}
    (hωπ : ωπ ∈ levyTemperedSet α) :
    IsCadlag (fun t : ℝ ↦ ouLevy α (levyShift α t ωπ)) := by
  rw [show (fun t : ℝ ↦ ouLevy α (levyShift α t ωπ)) =
    fun t ↦ subordinatedBrownian α t ωπ -
      ∫ s in Iic (0 : ℝ), Real.exp s * subordinatedBrownian α (t + s) ωπ from
    funext (ouLevy_levyShift hα1 hα2 hωπ)]
  have hcont := continuous_ouConv (isCadlag_subordinatedBrownian α ωπ)
    ((measurable_uncurry_subordinatedBrownian α).comp (measurable_id.prodMk measurable_const))
    hωπ.2.2
  exact (isCadlag_subordinatedBrownian α ωπ).continuous_comp₂ hcont.isCadlag continuous_sub

/-- Lemma 3.1(ii) ($\alpha = 2$): $t \mapsto z(\theta_t \omega)$ is continuous for
$(\omega, \pi) \in \Omega_2$. -/
theorem continuous_ouBrownian_shift {ωπ : LevySampleSpace} (hωπ : ωπ ∈ brownianTemperedSet) :
    Continuous (fun t : ℝ ↦ ouBrownian (brownianShift t ωπ)) := by
  rw [show (fun t : ℝ ↦ ouBrownian (brownianShift t ωπ)) =
    fun t ↦ brownianCoord t ωπ - ∫ s in Iic (0 : ℝ), Real.exp s * brownianCoord (t + s) ωπ from
    funext (ouBrownian_brownianShift hωπ)]
  exact (continuous_brownianCoord ωπ).sub (continuous_ouConv
    (continuous_brownianCoord ωπ).isCadlag (continuous_brownianCoord ωπ).measurable hωπ.2.2)

/-- Lemma 3.1(ii): `ouLevy α` solves the integral Langevin equation `\label{3-2.3}`
$z_t^\alpha - z_0^\alpha = -\int_0^t z_s^\alpha\,ds + L_t^\alpha$. -/
theorem ouLevy_langevin {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) {ωπ : LevySampleSpace}
    (hωπ : ωπ ∈ levyTemperedSet α) (t : ℝ) :
    ouLevy α (levyShift α t ωπ) - ouLevy α ωπ =
      -(∫ s in (0 : ℝ)..t, ouLevy α (levyShift α s ωπ)) + subordinatedBrownian α t ωπ := by
  have hconv := ouConv_langevin_identity (isCadlag_subordinatedBrownian α ωπ)
    ((measurable_uncurry_subordinatedBrownian α).comp (measurable_id.prodMk measurable_const))
    hωπ.2.2 t
  have hint_eq : ∫ s in (0 : ℝ)..t, ouLevy α (levyShift α s ωπ) =
      ∫ s in (0 : ℝ)..t, (subordinatedBrownian α s ωπ -
        ∫ u in Iic (0 : ℝ), Real.exp u * subordinatedBrownian α (s + u) ωπ) :=
    intervalIntegral.integral_congr fun s _ ↦ ouLevy_levyShift hα1 hα2 hωπ s
  rw [hint_eq, ← hconv, ouLevy_levyShift hα1 hα2 hωπ t, ouLevy_def]
  simp only [zero_add]; ring

/-- Lemma 3.1(ii) ($\alpha = 2$): `ouBrownian` solves the integral Langevin equation
$z_t - z_0 = -\int_0^t z_s\,ds + W_t$. -/
theorem ouBrownian_langevin {ωπ : LevySampleSpace} (hωπ : ωπ ∈ brownianTemperedSet) (t : ℝ) :
    ouBrownian (brownianShift t ωπ) - ouBrownian ωπ =
      -(∫ s in (0 : ℝ)..t, ouBrownian (brownianShift s ωπ)) + brownianCoord t ωπ := by
  have hconv := ouConv_langevin_identity (continuous_brownianCoord ωπ).isCadlag
    (continuous_brownianCoord ωπ).measurable hωπ.2.2 t
  have hint_eq : ∫ s in (0 : ℝ)..t, ouBrownian (brownianShift s ωπ) =
      ∫ s in (0 : ℝ)..t, (brownianCoord s ωπ -
        ∫ u in Iic (0 : ℝ), Real.exp u * brownianCoord (s + u) ωπ) :=
    intervalIntegral.integral_congr fun s _ ↦ ouBrownian_brownianShift hωπ s
  rw [hint_eq, ← hconv, ouBrownian_brownianShift hωπ t, ouBrownian_def]
  simp only [zero_add]; ring

theorem ouLevy_tendsto_div_abs_atTop {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) {ωπ : LevySampleSpace}
    (hωπ : ωπ ∈ levyTemperedSet α) :
    Tendsto (fun t : ℝ ↦ |ouLevy α (levyShift α t ωπ)| / |t|) atTop (𝓝 0) :=
  ((tendsto_div_abs_of_ouPath (isCadlag_subordinatedBrownian α ωπ)
    ((measurable_uncurry_subordinatedBrownian α).comp (measurable_id.prodMk measurable_const))
    hωπ.2.2).mono_left (by rw [cocompact_eq_atBot_atTop]; exact le_sup_right)).congr fun t ↦ by
    rw [ouLevy_levyShift hα1 hα2 hωπ t]

theorem ouLevy_tendsto_div_abs_atBot {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) {ωπ : LevySampleSpace}
    (hωπ : ωπ ∈ levyTemperedSet α) :
    Tendsto (fun t : ℝ ↦ |ouLevy α (levyShift α t ωπ)| / |t|) atBot (𝓝 0) :=
  ((tendsto_div_abs_of_ouPath (isCadlag_subordinatedBrownian α ωπ)
    ((measurable_uncurry_subordinatedBrownian α).comp (measurable_id.prodMk measurable_const))
    hωπ.2.2).mono_left (by rw [cocompact_eq_atBot_atTop]; exact le_sup_left)).congr fun t ↦ by
    rw [ouLevy_levyShift hα1 hα2 hωπ t]

theorem ouBrownian_tendsto_div_abs_atTop {ωπ : LevySampleSpace} (hωπ : ωπ ∈ brownianTemperedSet) :
    Tendsto (fun t : ℝ ↦ |ouBrownian (brownianShift t ωπ)| / |t|) atTop (𝓝 0) :=
  ((tendsto_div_abs_of_ouPath (continuous_brownianCoord ωπ).isCadlag
    (continuous_brownianCoord ωπ).measurable hωπ.2.2).mono_left
    (by rw [cocompact_eq_atBot_atTop]; exact le_sup_right)).congr fun t ↦ by
    rw [ouBrownian_brownianShift hωπ t]

theorem ouBrownian_tendsto_div_abs_atBot {ωπ : LevySampleSpace} (hωπ : ωπ ∈ brownianTemperedSet) :
    Tendsto (fun t : ℝ ↦ |ouBrownian (brownianShift t ωπ)| / |t|) atBot (𝓝 0) :=
  ((tendsto_div_abs_of_ouPath (continuous_brownianCoord ωπ).isCadlag
    (continuous_brownianCoord ωπ).measurable hωπ.2.2).mono_left
    (by rw [cocompact_eq_atBot_atTop]; exact le_sup_left)).congr fun t ↦ by
    rw [ouBrownian_brownianShift hωπ t]

private lemma tendsto_cesaro_of_langevin {l : Filter ℝ} {L z : ℝ → ℝ}
    (hne : ∀ᶠ t : ℝ in l, t ≠ 0) (hL : Tendsto (fun t : ℝ ↦ L t / t) l (𝓝 0))
    (hz : Tendsto (fun t : ℝ ↦ |z t| / |t|) l (𝓝 0))
    (hz0 : Tendsto (fun t : ℝ ↦ z 0 / t) l (𝓝 0))
    (hlang : ∀ t : ℝ, z t - z 0 = -(∫ s in (0 : ℝ)..t, z s) + L t) :
    Tendsto (fun t : ℝ ↦ (1 / t) * ∫ s in (0 : ℝ)..t, z s) l (𝓝 0) := by
  have hz' : Tendsto (fun t : ℝ ↦ z t / t) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]; exact hz.congr fun _ ↦ by simp [Real.norm_eq_abs]
  have hsum : Tendsto (fun t : ℝ ↦ L t / t - z t / t + z 0 / t) l (𝓝 0) := by
    simpa [sub_zero, add_zero] using (hL.sub hz').add hz0
  refine hsum.congr' ?_
  filter_upwards [hne] with t ht
  rw [show ∫ s in (0 : ℝ)..t, z s = L t - z t + z 0 by linarith [hlang t]]; field_simp

theorem ouLevy_tendsto_cesaro_atTop {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) {ωπ : LevySampleSpace}
    (hωπ : ωπ ∈ levyTemperedSet α) :
    Tendsto (fun t : ℝ ↦ (1 / t) * ∫ s in (0 : ℝ)..t, ouLevy α (levyShift α s ωπ)) atTop (𝓝 0) :=
  tendsto_cesaro_of_langevin ((eventually_gt_atTop (0 : ℝ)).mono fun _ h ↦ ne_of_gt h)
    (levyTemperedSet_tendsto_atTop hωπ) (ouLevy_tendsto_div_abs_atTop hα1 hα2 hωπ)
    (tendsto_const_nhds.div_atTop tendsto_id)
    (fun t ↦ by simpa [levyShift_zero] using ouLevy_langevin hα1 hα2 hωπ t)

theorem ouLevy_tendsto_cesaro_atBot {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) {ωπ : LevySampleSpace}
    (hωπ : ωπ ∈ levyTemperedSet α) :
    Tendsto (fun t : ℝ ↦ (1 / t) * ∫ s in (0 : ℝ)..t, ouLevy α (levyShift α s ωπ)) atBot (𝓝 0) :=
  tendsto_cesaro_of_langevin ((eventually_lt_atBot (0 : ℝ)).mono fun _ h ↦ ne_of_lt h)
    (levyTemperedSet_tendsto_atBot hωπ) (ouLevy_tendsto_div_abs_atBot hα1 hα2 hωπ)
    (tendsto_const_nhds.div_atBot tendsto_id)
    (fun t ↦ by simpa [levyShift_zero] using ouLevy_langevin hα1 hα2 hωπ t)

theorem ouBrownian_tendsto_cesaro_atTop {ωπ : LevySampleSpace} (hωπ : ωπ ∈ brownianTemperedSet) :
    Tendsto (fun t : ℝ ↦ (1 / t) * ∫ s in (0 : ℝ)..t, ouBrownian (brownianShift s ωπ))
      atTop (𝓝 0) :=
  tendsto_cesaro_of_langevin ((eventually_gt_atTop (0 : ℝ)).mono fun _ h ↦ ne_of_gt h)
    (brownianTemperedSet_tendsto_atTop hωπ) (ouBrownian_tendsto_div_abs_atTop hωπ)
    (tendsto_const_nhds.div_atTop tendsto_id)
    (fun t ↦ by simpa [brownianShift_zero] using ouBrownian_langevin hωπ t)

theorem ouBrownian_tendsto_cesaro_atBot {ωπ : LevySampleSpace} (hωπ : ωπ ∈ brownianTemperedSet) :
    Tendsto (fun t : ℝ ↦ (1 / t) * ∫ s in (0 : ℝ)..t, ouBrownian (brownianShift s ωπ))
      atBot (𝓝 0) :=
  tendsto_cesaro_of_langevin ((eventually_lt_atBot (0 : ℝ)).mono fun _ h ↦ ne_of_lt h)
    (brownianTemperedSet_tendsto_atBot hωπ) (ouBrownian_tendsto_div_abs_atBot hωπ)
    (tendsto_const_nhds.div_atBot tendsto_id)
    (fun t ↦ by simpa [brownianShift_zero] using ouBrownian_langevin hωπ t)

theorem measurable_ouLevy (α : ℝ) : Measurable (ouLevy α) := by
  have hm : Measurable (fun p : ℝ × LevySampleSpace ↦
      Real.exp p.1 * subordinatedBrownian α p.1 p.2) :=
    (Real.continuous_exp.measurable.comp measurable_fst).mul
      (measurable_uncurry_subordinatedBrownian α)
  exact (hm.stronglyMeasurable.integral_prod_left.measurable).neg

theorem measurable_uncurry_ouLevy_shift (α : ℝ) :
    Measurable (fun p : ℝ × LevySampleSpace ↦ ouLevy α (levyShift α p.1 p.2)) :=
  (measurable_ouLevy α).comp (measurable_uncurry_levyShift α)

theorem measurable_ouBrownian : Measurable ouBrownian := by
  have hm : Measurable (fun p : ℝ × LevySampleSpace ↦ Real.exp p.1 * brownianCoord p.1 p.2) :=
    (Real.continuous_exp.measurable.comp measurable_fst).mul measurable_uncurry_brownianCoord
  exact (hm.stronglyMeasurable.integral_prod_left.measurable).neg

theorem measurable_uncurry_ouBrownian_shift :
    Measurable (fun p : ℝ × LevySampleSpace ↦ ouBrownian (brownianShift p.1 p.2)) :=
  measurable_ouBrownian.comp measurable_uncurry_brownianShift

/-- Lemma 3.1(ii): uniqueness of the tempered stationary solution of the Langevin equation
`\label{3-2.3}` for the subordinated $\alpha$-stable Lévy driver. -/
theorem ouLevy_unique_of_langevin {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) {ωπ : LevySampleSpace}
    (hωπ : ωπ ∈ levyTemperedSet α) {y : ℝ → ℝ}
    (hy_eq : ∀ t, y t - y 0 = -(∫ s in (0 : ℝ)..t, y s) + subordinatedBrownian α t ωπ)
    (hy_int : ∀ t, IntervalIntegrable y volume 0 t)
    (hy_lim : Tendsto (fun t : ℝ ↦ Real.exp t * y t) atBot (𝓝 0)) :
    ∀ t : ℝ, y t = ouLevy α (levyShift α t ωπ) :=
  unique_of_langevin_path
    (fun t ↦ by simpa [levyShift_zero] using ouLevy_langevin hα1 hα2 hωπ t)
    hy_eq
    (fun t ↦ intervalIntegrable_of_cadlag (isCadlag_ouLevy_shift hα1 hα2 hωπ)
      ((measurable_uncurry_ouLevy_shift α).comp (measurable_id.prodMk measurable_const)) 0 t)
    hy_int
    (tendsto_exp_mul_atBot_of_div_abs (ouLevy_tendsto_div_abs_atBot hα1 hα2 hωπ))
    hy_lim

/-- Lemma 3.1(ii) ($\alpha = 2$): uniqueness of the tempered stationary solution of the Brownian
Langevin equation. -/
theorem ouBrownian_unique_of_langevin {ωπ : LevySampleSpace} (hωπ : ωπ ∈ brownianTemperedSet)
    {y : ℝ → ℝ}
    (hy_eq : ∀ t, y t - y 0 = -(∫ s in (0 : ℝ)..t, y s) + brownianCoord t ωπ)
    (hy_int : ∀ t, IntervalIntegrable y volume 0 t)
    (hy_lim : Tendsto (fun t : ℝ ↦ Real.exp t * y t) atBot (𝓝 0)) :
    ∀ t : ℝ, y t = ouBrownian (brownianShift t ωπ) :=
  unique_of_langevin_path
    (fun t ↦ by simpa [brownianShift_zero] using ouBrownian_langevin hωπ t)
    hy_eq
    (fun t ↦ (continuous_ouBrownian_shift hωπ).intervalIntegrable 0 t)
    hy_int
    (tendsto_exp_mul_atBot_of_div_abs (ouBrownian_tendsto_div_abs_atBot hωπ))
    hy_lim

end Lemma31Parts2And3

end Papers.arxiv_2511_18461
