/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiara Amorino, Arnaud Gloter,
   "Factorization by extremal privacy mechanisms: new insights into efficiency",
   arXiv:2507.21769 (v2), https://arxiv.org/abs/2507.21769v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21769.ContinuousScore
public import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.StrongLaw

/-!
# Application to the Uniform Law `U([0, θ])`

Formalization of Subsection 5.2 (`\ref{s: unif}`, L1595–1830) from Amorino and Gloter,
*Factorization by extremal privacy mechanisms: new insights into efficiency* (`arXiv:2507.21769v2`):

1. **Uniform model on `(0, ∞)`**: domain `unifDomain`, density `unifDensity θ`, law `unifLaw θ`,
   and pushed public density `unifPublicDensity r θ = θ⁻¹ * ∫ t in 0..θ, r(t)`.
2. **Upper bound on the Fisher information (`prop : Fisher unif`, L1614–1680)**: for every
   normalized finite Borel measure `μ` supported on `extremalSet unifDomain α`, for Lebesgue-a.e.
   `θ₀ > 0`, the pushed model `θ ↦ extremalContKernel unifDomain α μ ∘ₘ unifLaw θ` is DQM at `θ₀`
   with Fisher information bounded above by `(exp α - 1) ^ 2 / θ₀ ^ 2`.
3. **Efficient two-stage estimator in the regime `α → 0` (`Ss : efficient est unif`, L1689–1796)**:
   two-point Bernoulli `α`-LDP channel `unifBinaryChannel`, public probability `unifPublicProb`,
   method-of-moments estimator `unifEstimator`, a.s. convergence to `max θ₀ θp`, consistency and
   asymptotic normality when `θp ≤ θ₀` with variance `unifAsympVar θ₀ θp α`, small-`α` variance
   asymptotics matching Proposition 4, and active non-vacuity witnesses.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- Uniform model: `unifDomain`, `isOpen_unifDomain`, `unifDomain_nonempty`, `unifDensity`,
  `unifLaw`, `isProbabilityMeasure_unifLaw`, `unifPublicDensity`,
  `tildeP_unifDensity_eq_unifPublicDensity`, `bind_extremalContKernel_unifLaw_eq_withDensity`.
- Proposition 4: `uniform_extremal_dqm_and_fisher_bound`.
- Section 5.2 estimator & asymptotics: `unifBinaryChannel`, `unifBinaryChannel_isContAlphaLDP`,
  `unifPublicProb`, `unifBinaryChannel_marginal_true`,
  `bind_countableKernel_unifBinaryChannel_unifLaw_real_true`, `sampleMean`, `unifEstimator`,
  `unifAsympVar`, `unifAsympVar_nonneg`, `unifEstimator_tendsto_ae`, `unifEstimator_clt`,
  `unifAsympVar_small_alpha_asymp`, `unifAsympVar_self_small_alpha_asymp`.
- Non-vacuity: `exists_uniform_application_witness`.

## Source correspondence

Corresponds to `FactorizationFisher.tex`, Section 5.2 (`L1595–1830`):
- Subsection 5.2.1 (`L1607–1686`): `unifDomain`, `unifDensity`, `unifLaw`, `unifPublicDensity`,
  `bind_extremalContKernel_unifLaw_eq_withDensity`, `uniform_extremal_dqm_and_fisher_bound`
  (Proposition `\ref{prop : Fisher unif}`).
- Subsection 5.2.2 (`L1689–1800`): `unifBinaryChannel`, `unifBinaryChannel_isContAlphaLDP`,
  `unifPublicProb`, `unifBinaryChannel_marginal_true`, `unifEstimator`, `unifAsympVar`,
  `unifEstimator_tendsto_ae`, `unifEstimator_clt`, `unifAsympVar_small_alpha_asymp`,
  `unifAsympVar_self_small_alpha_asymp`.
-/

public section

open Filter MeasureTheory ProbabilityTheory InformationTheory Topology Set
open scoped ENNReal NNReal BigOperators Topology Papers.arxiv_2507_21769

namespace Papers.arxiv_2507_21769

/-! ### 1. Uniform Model on `(0, ∞)` -/

section UniformModel

/-- Open 1D half-line domain `𝒳 = {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0}` matching `[0, ∞)`
up to the Lebesgue-null singleton `{0}`. -/
def unifDomain : Set (EuclideanSpace ℝ (Fin 1)) := { x | 0 < x 0 }

lemma unifDomain_def : unifDomain = { x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 } := by rfl

@[simp] lemma mem_unifDomain {x : EuclideanSpace ℝ (Fin 1)} : x ∈ unifDomain ↔ 0 < x 0 := by rfl

/-- `unifDomain` is open in `EuclideanSpace ℝ (Fin 1)`. -/
theorem isOpen_unifDomain : IsOpen unifDomain :=
  isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 1)).continuous

/-- `unifDomain` is Borel measurable. -/
theorem measurableSet_unifDomain : MeasurableSet unifDomain := isOpen_unifDomain.measurableSet

/-- `unifDomain` is nonempty. -/
theorem unifDomain_nonempty : unifDomain.Nonempty :=
  ⟨EuclideanSpace.single 0 1, by simp [mem_unifDomain]⟩

/-- Scoped Borel `MeasurableSpace` on `WeakDual ℝ (Lp ℝ 1 (domainMeasure unifDomain))`. -/
noncomputable scoped instance instMeasurableSpaceWeakDualUnifDomain :
    MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure unifDomain))) := borel _

/-- Scoped `BorelSpace` on `WeakDual ℝ (Lp ℝ 1 (domainMeasure unifDomain))`. -/
scoped instance instBorelSpaceWeakDualUnifDomain :
    BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure unifDomain))) := ⟨rfl⟩

private lemma Icc_inter_Ioi_zero (θ : ℝ) : Set.Icc (0 : ℝ) θ ∩ Set.Ioi 0 = Set.Ioc 0 θ := by
  ext t; exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨h.1.le, h.2⟩, h.1⟩⟩

private noncomputable def unifEquiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma unifEquiv_symm_apply (t : ℝ) : unifEquiv.symm t = EuclideanSpace.single 0 t := by
  ext i; fin_cases i; simp [unifEquiv, EuclideanSpace.single]

private lemma measurePreserving_unifEquiv_domain :
    MeasurePreserving unifEquiv (domainMeasure unifDomain) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hmp : MeasurePreserving unifEquiv (volume : Measure (EuclideanSpace ℝ (Fin 1))) volume :=
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))
  have hpre : unifEquiv ⁻¹' Set.Ioi (0 : ℝ) = unifDomain := by ext x; rfl
  rw [domainMeasure_def, ← hpre]; exact hmp.restrict_preimage measurableSet_Ioi

private lemma integral_domainMeasure_unifDomain (f : EuclideanSpace ℝ (Fin 1) → ℝ) :
    ∫ x, f x ∂(domainMeasure unifDomain) =
      ∫ t in Set.Ioi (0 : ℝ), f (EuclideanSpace.single 0 t) ∂volume := by
  rw [← measurePreserving_unifEquiv_domain.symm.integral_comp']
  exact integral_congr_ae (.of_forall fun t ↦ by simp [unifEquiv_symm_apply])

private lemma ae_domainMeasure_unifDomain_iff {p : EuclideanSpace ℝ (Fin 1) → Prop} :
    (∀ᵐ x ∂(domainMeasure unifDomain), p x) ↔
      ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), p (EuclideanSpace.single 0 t) := by
  refine ⟨fun hp ↦ (measurePreserving_unifEquiv_domain.symm.quasiMeasurePreserving.ae hp).mono
      fun t ht ↦ by simpa [unifEquiv_symm_apply] using ht,
    fun hp ↦ (measurePreserving_unifEquiv_domain.quasiMeasurePreserving.ae hp).mono fun x hx ↦ ?_⟩
  have hx_eq : EuclideanSpace.single (0 : Fin 1) (unifEquiv x) = x := by
    rw [← unifEquiv_symm_apply, unifEquiv.symm_apply_apply]
  rwa [hx_eq] at hx

/-- Density `p_θ(x) = θ⁻¹ · 1_{[0, θ]}(x_0)` of the uniform law on `[0, θ]`. -/
noncomputable def unifDensity (θ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  if x 0 ∈ Set.Icc (0 : ℝ) θ then θ⁻¹ else 0

lemma unifDensity_def (θ : ℝ) : unifDensity θ = fun x : EuclideanSpace ℝ (Fin 1) ↦
    if x 0 ∈ Set.Icc (0 : ℝ) θ then θ⁻¹ else 0 := by rfl

@[simp] lemma unifDensity_apply (θ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    unifDensity θ x = if x 0 ∈ Set.Icc (0 : ℝ) θ then θ⁻¹ else 0 := by rfl

/-- `unifDensity θ` is Borel measurable for every `θ : ℝ`. -/
theorem measurable_unifDensity (θ : ℝ) : Measurable (unifDensity θ) :=
  Measurable.ite
    (measurableSet_Icc.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable)
    measurable_const measurable_const

/-- Nonnegativity of `unifDensity θ` for `0 ≤ θ`. -/
theorem unifDensity_nonneg {θ : ℝ} (hθ : 0 ≤ θ) (x : EuclideanSpace ℝ (Fin 1)) :
    0 ≤ unifDensity θ x := by
  rw [unifDensity_apply]; split_ifs <;> [exact inv_nonneg.mpr hθ; exact le_rfl]

/-- Integrability of `unifDensity θ` on `domainMeasure unifDomain`. -/
theorem integrable_unifDensity (θ : ℝ) :
    Integrable (unifDensity θ) (domainMeasure unifDomain) := by
  rw [← measurePreserving_unifEquiv_domain.symm.integrable_comp_emb
    unifEquiv.symm.measurableEmbedding]
  change Integrable (fun t : ℝ ↦ unifDensity θ (unifEquiv.symm t)) _
  have hfun : (fun t : ℝ ↦ unifDensity θ (unifEquiv.symm t)) =
      (Set.Icc (0 : ℝ) θ).indicator (fun _ ↦ θ⁻¹) := by
    ext t; simp [unifEquiv_symm_apply, unifDensity_apply, Set.indicator_apply]
  rw [hfun, integrable_indicator_iff measurableSet_Icc, IntegrableOn,
    Measure.restrict_restrict measurableSet_Icc, Icc_inter_Ioi_zero]
  exact integrableOn_const measure_Ioc_lt_top.ne

/-- Total integral `∫ x, unifDensity θ x ∂(domainMeasure unifDomain) = 1` for `0 < θ`. -/
theorem integral_unifDensity {θ : ℝ} (hθ : 0 < θ) :
    ∫ x, unifDensity θ x ∂(domainMeasure unifDomain) = 1 := by
  rw [integral_domainMeasure_unifDomain]
  have hfun : (fun t : ℝ ↦ unifDensity θ (EuclideanSpace.single 0 t)) =
      (Set.Icc (0 : ℝ) θ).indicator (fun _ ↦ θ⁻¹) := by
    ext t; simp [unifDensity_apply, Set.indicator_apply]
  rw [hfun, integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    Icc_inter_Ioi_zero, setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hθ.le,
    sub_zero, mul_inv_cancel₀ hθ.ne']

/-- Uniform probability measure `U([0, θ])` on `EuclideanSpace ℝ (Fin 1)` dominated by
`domainMeasure unifDomain`. -/
noncomputable def unifLaw (θ : ℝ) : Measure (EuclideanSpace ℝ (Fin 1)) :=
  (domainMeasure unifDomain).withDensity (fun x ↦ ENNReal.ofReal (unifDensity θ x))

lemma unifLaw_def (θ : ℝ) : unifLaw θ =
    (domainMeasure unifDomain).withDensity (fun x ↦ ENNReal.ofReal (unifDensity θ x)) := by rfl

/-- `unifLaw θ` is a probability measure for every `θ > 0`. -/
theorem isProbabilityMeasure_unifLaw {θ : ℝ} (hθ : 0 < θ) :
    IsProbabilityMeasure (unifLaw θ) := ⟨by
  rw [unifLaw_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_unifDensity θ)
      (.of_forall (unifDensity_nonneg hθ.le)), integral_unifDensity hθ, ENNReal.ofReal_one]⟩

/-- Induced public density `\widetilde{p}_\theta(r) = \theta^{-1} \int_0^\theta r(t)\,dt`
(`\eqref{eq : tilde p unif}`, L1624). -/
noncomputable def unifPublicDensity
    (r : WeakDual ℝ (Lp ℝ 1 (domainMeasure unifDomain))) (θ : ℝ) : ℝ :=
  θ⁻¹ * ∫ t in (0 : ℝ)..θ, ofLpWeakDual unifDomain r (EuclideanSpace.single 0 t)

lemma unifPublicDensity_def (r : WeakDual ℝ (Lp ℝ 1 (domainMeasure unifDomain))) :
    unifPublicDensity r = fun θ : ℝ ↦
      θ⁻¹ * ∫ t in (0 : ℝ)..θ, ofLpWeakDual unifDomain r (EuclideanSpace.single 0 t) := by rfl

@[simp] lemma unifPublicDensity_apply
    (r : WeakDual ℝ (Lp ℝ 1 (domainMeasure unifDomain))) (θ : ℝ) :
    unifPublicDensity r θ =
      θ⁻¹ * ∫ t in (0 : ℝ)..θ, ofLpWeakDual unifDomain r (EuclideanSpace.single 0 t) := by rfl

/-- Equivalence `tildeP unifDomain (unifDensity θ) r = unifPublicDensity r θ` for `0 < θ`. -/
theorem tildeP_unifDensity_eq_unifPublicDensity {θ : ℝ} (hθ : 0 < θ)
    (r : WeakDual ℝ (Lp ℝ 1 (domainMeasure unifDomain))) :
    tildeP unifDomain (unifDensity θ) r = unifPublicDensity r θ := by
  rw [tildeP_apply, integral_domainMeasure_unifDomain, unifPublicDensity_apply,
    intervalIntegral.integral_of_le hθ.le]
  have hfun : (fun t : ℝ ↦ ofLpWeakDual unifDomain r (EuclideanSpace.single 0 t) *
        unifDensity θ (EuclideanSpace.single 0 t)) =
      (Set.Icc (0 : ℝ) θ).indicator
        (fun t ↦ ofLpWeakDual unifDomain r (EuclideanSpace.single 0 t) * θ⁻¹) := by
    ext t; by_cases ht : t ∈ Set.Icc (0 : ℝ) θ <;> simp [unifDensity_apply, ht]
  rw [hfun, integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    Icc_inter_Ioi_zero, integral_mul_const, mul_comm]

/-- Pushforward representation `\widetilde{p}_\theta(dr) = \widetilde{p}_\theta(r)\,\mu(dr)` for
the uniform law (`L1609–1613`). -/
theorem bind_extremalContKernel_unifLaw_eq_withDensity {α θ : ℝ} (hθ : 0 < θ)
    {μ : Measure (closedBallSet unifDomain α)} [IsFiniteMeasure μ]
    (hμ_pos : 0 < μ.real Set.univ) (hsupp : ∀ᵐ r ∂μ, r.1 ∈ hyperrectSet unifDomain α)
    (hnorm : extremalContNormalized unifDomain α μ) :
    extremalContKernel unifDomain α μ ∘ₘ unifLaw θ =
      μ.withDensity (fun r ↦ ENNReal.ofReal (unifPublicDensity r.1 θ)) := by
  have : IsProbabilityMeasure (unifLaw θ) := isProbabilityMeasure_unifLaw hθ
  rw [bind_extremalContKernel_eq_withDensity measurableSet_unifDomain hμ_pos hsupp hnorm
    (measurable_unifDensity θ) (unifDensity_nonneg hθ.le) (unifLaw_def θ)]
  exact withDensity_congr_ae (.of_forall fun r ↦ by
    dsimp only; rw [tildeP_unifDensity_eq_unifPublicDensity hθ r.1])

end UniformModel

/-! ### 2. Proposition 4: Almost-Everywhere DQM and Fisher Upper Bound (`prop : Fisher unif`) -/

section UniformFisherBound

private noncomputable def r1D (r : WeakDual ℝ (Lp ℝ 1 (domainMeasure unifDomain))) (t : ℝ) : ℝ :=
  ofLpWeakDual unifDomain r (EuclideanSpace.single 0 t)

private noncomputable def unifPrim
    (r : WeakDual ℝ (Lp ℝ 1 (domainMeasure unifDomain))) (θ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..max 0 θ, r1D r t

private noncomputable def unifDiffQuot
    (r : WeakDual ℝ (Lp ℝ 1 (domainMeasure unifDomain))) (θ h : ℝ) : ℝ :=
  h⁻¹ * (unifPrim r (θ + h) - unifPrim r θ)

private lemma ae_abs_r1D_le_exp {α : ℝ} {r : WeakDual ℝ (Lp ℝ 1 (domainMeasure unifDomain))}
    (hr : r ∈ closedBallSet unifDomain α) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), |r1D r t| ≤ Real.exp α :=
  ae_domainMeasure_unifDomain_iff.mp (mem_closedBallSet_iff.mp hr)

private lemma ae_r1D_mem_Icc {α : ℝ} {r : WeakDual ℝ (Lp ℝ 1 (domainMeasure unifDomain))}
    (hr : r ∈ hyperrectSet unifDomain α) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), 1 ≤ r1D r t ∧ r1D r t ≤ Real.exp α :=
  ae_domainMeasure_unifDomain_iff.mp (mem_hyperrectSet_iff.mp hr)

private lemma aestronglyMeasurable_r1D (r : WeakDual ℝ (Lp ℝ 1 (domainMeasure unifDomain))) :
    AEStronglyMeasurable (r1D r) (volume.restrict (Set.Ioi (0 : ℝ))) :=
  ((Lp.aestronglyMeasurable (ofLpWeakDual unifDomain r)).comp_quasiMeasurePreserving
    measurePreserving_unifEquiv_domain.symm.quasiMeasurePreserving).congr
    (.of_forall fun t ↦ by simp [r1D, unifEquiv_symm_apply])

private lemma intervalIntegrable_r1D {α : ℝ} {r : WeakDual ℝ (Lp ℝ 1 (domainMeasure unifDomain))}
    (hr : r ∈ closedBallSet unifDomain α) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (r1D r) volume a b := by
  have hsub : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → IntegrableOn (r1D r) (Set.Ioc u v) volume := by
    intro u v hu _
    have hle : volume.restrict (Set.Ioc u v) ≤ volume.restrict (Set.Ioi (0 : ℝ)) :=
      Measure.restrict_mono (fun t (ht : t ∈ Set.Ioc u v) ↦ lt_of_le_of_lt hu ht.1) le_rfl
    have : IsFiniteMeasure (volume.restrict (Set.Ioc u v)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    exact Integrable.of_bound ((aestronglyMeasurable_r1D r).mono_measure hle) (Real.exp α)
      (Filter.Eventually.mono (ae_mono hle (ae_abs_r1D_le_exp hr)) fun _ ht ↦ by
        rwa [Real.norm_eq_abs])
  rcases le_total a b with hab | hba
  · exact ⟨hsub ha hab, by simp [Set.Ioc_eq_empty_of_le hab]⟩
  · exact ⟨by simp [Set.Ioc_eq_empty_of_le hba], hsub hb hba⟩

private lemma abs_max_zero_sub_le (a b : ℝ) : |max (0 : ℝ) b - max 0 a| ≤ |b - a| := by
  rcases le_total (0 : ℝ) a with ha | ha <;> rcases le_total (0 : ℝ) b with hb | hb <;>
    simp only [max_eq_right, max_eq_left, ha, hb]
  · exact le_rfl
  · rw [abs_of_nonpos (by linarith : b - a ≤ 0), abs_of_nonpos (by linarith : 0 - a ≤ 0)]; linarith
  · rw [abs_of_nonneg (by linarith : 0 ≤ b - a), abs_of_nonneg (by linarith : 0 ≤ b - 0)]; linarith
  · simp [abs_nonneg]

private lemma abs_unifPrim_sub_le {α : ℝ} {r : WeakDual ℝ (Lp ℝ 1 (domainMeasure unifDomain))}
    (hr : r ∈ closedBallSet unifDomain α) (a b : ℝ) :
    |unifPrim r b - unifPrim r a| ≤ Real.exp α * |b - a| := by
  set a' := max (0 : ℝ) a; set b' := max (0 : ℝ) b
  rw [unifPrim, unifPrim, intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_r1D hr le_rfl (le_max_left 0 b))
    (intervalIntegrable_r1D hr le_rfl (le_max_left 0 a))]
  have hbound : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → |∫ t in u..v, r1D r t| ≤ Real.exp α * (v - u) := by
    intro u v hu huv; rw [intervalIntegral.integral_of_le huv]
    have hle : volume.restrict (Set.Ioc u v) ≤ volume.restrict (Set.Ioi (0 : ℝ)) :=
      Measure.restrict_mono (fun t (ht : t ∈ Set.Ioc u v) ↦ lt_of_le_of_lt hu ht.1) le_rfl
    calc |∫ t in Set.Ioc u v, r1D r t ∂volume|
        ≤ ∫ t in Set.Ioc u v, |r1D r t| ∂volume := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (r1D r)
      _ ≤ ∫ _ in Set.Ioc u v, Real.exp α ∂volume :=
            integral_mono_ae ((intervalIntegrable_r1D hr hu (hu.trans huv)).1.norm)
              (integrableOn_const measure_Ioc_lt_top.ne) (ae_mono hle (ae_abs_r1D_le_exp hr))
      _ = Real.exp α * (v - u) := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le huv, mul_comm]
  rcases le_total a' b' with h | h
  · exact ((hbound (le_max_left 0 a) h).trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr h)])).trans
      (mul_le_mul_of_nonneg_left (abs_max_zero_sub_le a b) (Real.exp_pos α).le)
  · rw [intervalIntegral.integral_symm, abs_neg]
    exact ((hbound (le_max_left 0 b) h).trans_eq
      (by rw [← abs_neg, neg_sub, abs_of_nonneg (sub_nonneg.mpr h)])).trans
      (mul_le_mul_of_nonneg_left (abs_max_zero_sub_le a b) (Real.exp_pos α).le)

private lemma continuous_unifPrim_fst (θ : ℝ) :
    Continuous fun r : WeakDual ℝ (Lp ℝ 1 (domainMeasure unifDomain)) ↦ unifPrim r θ := by
  by_cases hθ : 0 < θ
  · have heq : (fun r : WeakDual ℝ (Lp ℝ 1 (domainMeasure unifDomain)) ↦ unifPrim r θ) =
        fun r ↦ θ * tildeP unifDomain (unifDensity θ) r := by
      ext r; rw [tildeP_unifDensity_eq_unifPublicDensity hθ r, unifPublicDensity_apply,
        unifPrim, max_eq_right hθ.le, ← mul_assoc, mul_inv_cancel₀ hθ.ne', one_mul]; rfl
    rw [heq]; exact continuous_const.mul (continuous_tildeP (integrable_unifDensity θ))
  · have heq : (fun r : WeakDual ℝ (Lp ℝ 1 (domainMeasure unifDomain)) ↦ unifPrim r θ) =
        fun _ ↦ 0 := by ext r; simp [unifPrim, max_eq_left (not_lt.mp hθ)]
    rw [heq]; exact continuous_const

private lemma continuous_unifPrim_joint (α : ℝ) :
    Continuous fun p : closedBallSet unifDomain α × ℝ ↦ unifPrim p.1.1 p.2 := by
  rw [continuous_iff_continuousAt]; rintro ⟨r₀, θ₀⟩; rw [Metric.continuousAt_iff']; intro ε hε
  have hU : ∀ᶠ r : closedBallSet unifDomain α in 𝓝 r₀,
      |unifPrim r.1 θ₀ - unifPrim r₀.1 θ₀| < ε / 2 :=
    (Metric.continuousAt_iff'.mp (((continuous_unifPrim_fst θ₀).comp
      continuous_subtype_val).continuousAt) (ε / 2) (half_pos hε)).mono fun r hr ↦ by
        simpa [Real.dist_eq] using hr
  have hV : ∀ᶠ θ in 𝓝 θ₀, |θ - θ₀| < ε / (2 * Real.exp α) :=
    Filter.Eventually.mono
      (Metric.ball_mem_nhds θ₀ (div_pos hε (by positivity : (0 : ℝ) < 2 * Real.exp α)))
      fun θ hθ ↦ by simpa [Metric.mem_ball, Real.dist_eq] using hθ
  rw [nhds_prod_eq]
  filter_upwards [Filter.Eventually.prod_mk hU hV] with ⟨r, θ⟩ ⟨hr, hθ⟩
  dsimp only at hr hθ ⊢; rw [Real.dist_eq]
  have h1 : |unifPrim r.1 θ - unifPrim r.1 θ₀| < ε / 2 :=
    (abs_unifPrim_sub_le r.2 θ₀ θ).trans_lt <|
      (mul_lt_mul_of_pos_left hθ (Real.exp_pos α)).trans_eq (by field_simp [(Real.exp_pos α).ne'])
  have htri := abs_add_le (unifPrim r.1 θ - unifPrim r.1 θ₀) (unifPrim r.1 θ₀ - unifPrim r₀.1 θ₀)
  rw [sub_add_sub_cancel] at htri; linarith

private lemma continuous_unifDiffQuot_joint (α : ℝ) (h : ℝ) :
    Continuous fun p : closedBallSet unifDomain α × ℝ ↦ unifDiffQuot p.1.1 p.2 h :=
  continuous_const.mul (((continuous_unifPrim_joint α).comp (continuous_fst.prodMk
    (continuous_snd.add continuous_const))).sub (continuous_unifPrim_joint α))

private def unifDiffLocus (α : ℝ) : Set (closedBallSet unifDomain α × ℝ) :=
  { p | ∀ m : ℕ, ∃ k : ℕ, ∀ q₁ q₂ : ℚ, q₁ ≠ 0 → q₂ ≠ 0 →
      |(q₁ : ℝ)| < 1 / ((k : ℝ) + 1) → |(q₂ : ℝ)| < 1 / ((k : ℝ) + 1) →
      |unifDiffQuot p.1.1 p.2 q₁ - unifDiffQuot p.1.1 p.2 q₂| ≤ 1 / ((m : ℝ) + 1) }

private lemma measurableSet_unifDiffLocus (α : ℝ) : MeasurableSet (unifDiffLocus α) := by
  have heq : unifDiffLocus α =
      ⋂ m : ℕ, ⋃ k : ℕ, ⋂ q₁ : ℚ, ⋂ q₂ : ℚ, ⋂ (_ : q₁ ≠ 0), ⋂ (_ : q₂ ≠ 0),
        ⋂ (_ : |(q₁ : ℝ)| < 1 / ((k : ℝ) + 1)), ⋂ (_ : |(q₂ : ℝ)| < 1 / ((k : ℝ) + 1)),
          { p : closedBallSet unifDomain α × ℝ |
            |unifDiffQuot p.1.1 p.2 q₁ - unifDiffQuot p.1.1 p.2 q₂| ≤ 1 / ((m : ℝ) + 1) } := by
    ext p; simp [unifDiffLocus]
  rw [heq]
  exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iInter fun q₁ ↦ MeasurableSet.iInter fun q₂ ↦
    MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
    MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
      (isClosed_le (continuous_abs.comp ((continuous_unifDiffQuot_joint α q₁).sub
        (continuous_unifDiffQuot_joint α q₂))) continuous_const).measurableSet

private lemma mem_unifDiffLocus_of_hasDerivAt {α : ℝ} {r : closedBallSet unifDomain α} {θ L : ℝ}
    (hderiv : HasDerivAt (unifPrim r.1) L θ) : (r, θ) ∈ unifDiffLocus α := by
  have htend : Tendsto (fun h : ℝ ↦ unifDiffQuot r.1 θ h) (𝓝[≠] 0) (𝓝 L) := by
    simpa [unifDiffQuot, smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hderiv
  intro m
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    ((Metric.tendsto_nhds.mp htend) (1 / (2 * ((m : ℝ) + 1))) (by positivity))
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  refine ⟨k, fun q₁ q₂ hq₁ hq₂ hlt₁ hlt₂ ↦ ?_⟩
  have hq : ∀ q : ℚ, q ≠ 0 → |(q : ℝ)| < 1 / ((k : ℝ) + 1) →
      |unifDiffQuot r.1 θ q - L| < 1 / (2 * ((m : ℝ) + 1)) := fun q hq0 hlt ↦ by
    have hb := hball ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact hlt.trans hk,
      Rat.cast_ne_zero.mpr hq0⟩
    simpa [Real.dist_eq] using hb
  have h1 := hq q₁ hq₁ hlt₁; have h2 := hq q₂ hq₂ hlt₂
  have htri := abs_sub_le (unifDiffQuot r.1 θ q₁) L (unifDiffQuot r.1 θ q₂)
  rw [abs_sub_comm L (unifDiffQuot r.1 θ q₂)] at htri
  have hsum : 1 / (2 * ((m : ℝ) + 1)) + 1 / (2 * ((m : ℝ) + 1)) = 1 / ((m : ℝ) + 1) := by
    field_simp; ring
  linarith

private lemma differentiableAt_unifPrim_of_mem_unifDiffLocus {α : ℝ}
    {r : closedBallSet unifDomain α} {θ : ℝ} (hmem : (r, θ) ∈ unifDiffLocus α) :
    DifferentiableAt ℝ (unifPrim r.1) θ := by
  have hcont_h : ∀ h : ℝ, h ≠ 0 → ContinuousAt (fun t : ℝ ↦ unifDiffQuot r.1 θ t) h := fun h hh ↦
    (continuousAt_inv₀ hh).mul ((((continuous_unifPrim_joint α).comp
      (continuous_const.prodMk (continuous_const.add continuous_id))).continuousAt).sub
      continuousAt_const)
  have hreal_bound : ∀ m : ℕ, ∃ k : ℕ, ∀ h₁ h₂ : ℝ, h₁ ≠ 0 → h₂ ≠ 0 →
      |h₁| < 1 / ((k : ℝ) + 1) → |h₂| < 1 / ((k : ℝ) + 1) →
      |unifDiffQuot r.1 θ h₁ - unifDiffQuot r.1 θ h₂| ≤ 1 / ((m : ℝ) + 1) := by
    intro m; obtain ⟨k, hk⟩ := hmem m
    refine ⟨k, fun h₁ h₂ hh₁ hh₂ hlt₁ hlt₂ ↦ ?_⟩
    by_contra hgt; push Not at hgt
    set η := (|unifDiffQuot r.1 θ h₁ - unifDiffQuot r.1 θ h₂| - 1 / ((m : ℝ) + 1)) / 3
    have hη : 0 < η := div_pos (sub_pos.mpr hgt) three_pos
    obtain ⟨δ₁, hδ₁, hB₁⟩ := Metric.continuousAt_iff.mp (hcont_h h₁ hh₁) η hη
    obtain ⟨δ₂, hδ₂, hB₂⟩ := Metric.continuousAt_iff.mp (hcont_h h₂ hh₂) η hη
    have hpick : ∀ (h δ : ℝ), h ≠ 0 → 0 < δ → |h| < 1 / ((k : ℝ) + 1) →
        ∃ q : ℚ, q ≠ 0 ∧ |(q : ℝ)| < 1 / ((k : ℝ) + 1) ∧ |(q : ℝ) - h| < δ := by
      intro h δ hh hδ hlt
      set ρ := min (min δ |h|) (1 / ((k : ℝ) + 1) - |h|)
      have hρ : 0 < ρ := lt_min (lt_min hδ (abs_pos.mpr hh)) (sub_pos.mpr hlt)
      obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (show h < h + ρ by linarith)
      have hq_dist : |(q : ℝ) - h| < ρ := by rw [abs_of_pos (sub_pos.mpr hq_lo)]; linarith
      refine ⟨q, fun hq0 ↦ ?_, ?_, hq_dist.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
      · have h1 := hq_dist.trans_le ((min_le_left _ _).trans (min_le_right _ _)); simp [hq0] at h1
      · have h1 := hq_dist.trans_le (min_le_right _ _)
        have htri := abs_add_le ((q : ℝ) - h) h; rw [sub_add_cancel] at htri; linarith
    obtain ⟨q₁, hq₁, hq₁_lt, hq₁_near⟩ := hpick h₁ δ₁ hh₁ hδ₁ hlt₁
    obtain ⟨q₂, hq₂, hq₂_lt, hq₂_near⟩ := hpick h₂ δ₂ hh₂ hδ₂ hlt₂
    have hd₁ : |unifDiffQuot r.1 θ q₁ - unifDiffQuot r.1 θ h₁| < η := by
      simpa [Real.dist_eq] using hB₁ (by simpa [Real.dist_eq] using hq₁_near)
    have hd₂ : |unifDiffQuot r.1 θ q₂ - unifDiffQuot r.1 θ h₂| < η := by
      simpa [Real.dist_eq] using hB₂ (by simpa [Real.dist_eq] using hq₂_near)
    have hq12 := hk q₁ q₂ hq₁ hq₂ hq₁_lt hq₂_lt
    have h1 := abs_sub_le (unifDiffQuot r.1 θ h₁) (unifDiffQuot r.1 θ q₁) (unifDiffQuot r.1 θ h₂)
    have h2 := abs_sub_le (unifDiffQuot r.1 θ q₁) (unifDiffQuot r.1 θ q₂) (unifDiffQuot r.1 θ h₂)
    rw [abs_sub_comm (unifDiffQuot r.1 θ h₁) (unifDiffQuot r.1 θ q₁)] at h1
    dsimp only [η] at hd₁ hd₂; linarith
  have hcauchy : Cauchy (Filter.map (fun h : ℝ ↦ unifDiffQuot r.1 θ h) (𝓝[≠] 0)) := by
    rw [Metric.cauchy_iff]; refine ⟨Filter.NeBot.map inferInstance _, fun ε hε ↦ ?_⟩
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε; obtain ⟨k, hk⟩ := hreal_bound m
    let S : Set ℝ := ({0}ᶜ : Set ℝ) ∩ Metric.ball (0 : ℝ) (1 / ((k : ℝ) + 1))
    have hS : S ∈ 𝓝[≠] (0 : ℝ) := inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) (by positivity)))
    refine ⟨(fun h : ℝ ↦ unifDiffQuot r.1 θ h) '' S, Filter.image_mem_map hS, ?_⟩
    rintro _ ⟨h₁, hh₁, rfl⟩ _ ⟨h₂, hh₂, rfl⟩; rw [Real.dist_eq]
    exact (hk h₁ h₂ hh₁.1 hh₂.1 (by simpa [Metric.mem_ball, Real.dist_eq] using hh₁.2)
      (by simpa [Metric.mem_ball, Real.dist_eq] using hh₂.2)).trans_lt hm
  obtain ⟨L, hL⟩ := cauchy_iff_exists_le_nhds.mp hcauchy
  have htend : Tendsto (fun h : ℝ ↦ unifDiffQuot r.1 θ h) (𝓝[≠] 0) (𝓝 L) := hL
  exact (hasDerivAt_iff_tendsto_slope_zero.mpr (by
    simpa [unifDiffQuot, smul_eq_mul] using htend)).differentiableAt

private lemma ae_mem_unifDiffLocus_right {α : ℝ} (r : closedBallSet unifDomain α) :
    ∀ᵐ θ ∂(volume.restrict (Set.Ioi (0 : ℝ))), (r, θ) ∈ unifDiffLocus α := by
  let g : ℝ → ℝ := (Set.Ioi (0 : ℝ)).indicator (r1D r.1)
  have hg_loc : LocallyIntegrable g volume := by
    have hae_mk : g =ᵐ[volume] (Set.Ioi (0 : ℝ)).indicator
        ((aestronglyMeasurable_r1D r.1).mk (r1D r.1)) := by
      filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp
        (aestronglyMeasurable_r1D r.1).ae_eq_mk] with t ht
      by_cases ht0 : t ∈ Set.Ioi (0 : ℝ)
      · simp only [g, Set.indicator_of_mem ht0]; exact ht ht0
      · simp [g, Set.indicator_of_notMem ht0]
    have hm_ae := ((aestronglyMeasurable_r1D r.1).stronglyMeasurable_mk.indicator
      measurableSet_Ioi).aestronglyMeasurable.congr hae_mk.symm
    have hbdd : ∀ᵐ t ∂volume, ‖g t‖ ≤ Real.exp α := by
      filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp (ae_abs_r1D_le_exp r.2)] with t ht
      rw [Real.norm_eq_abs]; by_cases ht0 : t ∈ Set.Ioi (0 : ℝ)
      · simpa [g, Set.indicator_of_mem ht0] using ht ht0
      · simp [g, Set.indicator_of_notMem ht0, (Real.exp_pos α).le]
    intro x; refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one, ?_⟩
    have : IsFiniteMeasure (volume.restrict (Metric.ball x 1)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    exact Integrable.of_bound hm_ae.restrict (Real.exp α) (ae_restrict_of_ae hbdd)
  filter_upwards [ae_restrict_of_ae (LocallyIntegrable.ae_hasDerivAt_integral hg_loc),
    ae_restrict_mem measurableSet_Ioi] with θ hθ hθ_pos
  have heq : (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, g t) =ᶠ[𝓝 θ] unifPrim r.1 := by
    filter_upwards [Ioi_mem_nhds hθ_pos] with x hx
    rw [unifPrim, max_eq_right hx.le, intervalIntegral.integral_of_le hx.le,
      intervalIntegral.integral_of_le hx.le]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
      simp [g, Set.indicator_of_mem (show t ∈ Set.Ioi (0 : ℝ) from ht.1)]
  exact mem_unifDiffLocus_of_hasDerivAt ((hθ 0).congr_of_eventuallyEq heq.symm)

private lemma ae_ae_mem_unifDiffLocus {α : ℝ}
    (μ : Measure (closedBallSet unifDomain α)) [IsFiniteMeasure μ] :
    ∀ᵐ θ₀ ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ᵐ r ∂μ, (r, θ₀) ∈ unifDiffLocus α := by
  let ν : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  have hS : MeasurableSet (unifDiffLocus α)ᶜ := (measurableSet_unifDiffLocus α).compl
  have hprod : (μ.prod ν) (unifDiffLocus α)ᶜ = 0 := by
    rw [Measure.prod_apply hS]
    exact lintegral_eq_zero_of_ae_eq_zero
      (.of_forall fun r ↦ ae_iff.mp (ae_mem_unifDiffLocus_right r))
  have hswap : (ν.prod μ) (Prod.swap ⁻¹' (unifDiffLocus α)ᶜ) = 0 := by
    rw [← Measure.prod_swap, Measure.map_apply measurable_swap hS] at hprod; exact hprod
  exact Measure.ae_ae_of_ae_prod (ae_iff.mpr hswap)

private lemma unifPublicDensity_mem_Icc {α θ : ℝ} (hθ : 0 < θ)
    {r : WeakDual ℝ (Lp ℝ 1 (domainMeasure unifDomain))} (hr : r ∈ hyperrectSet unifDomain α) :
    1 ≤ unifPublicDensity r θ ∧ unifPublicDensity r θ ≤ Real.exp α := by
  rw [← tildeP_unifDensity_eq_unifPublicDensity hθ r]
  exact tildeP_mem_Icc_of_mem_hyperrectSet (integrable_unifDensity θ)
    (.of_forall (unifDensity_nonneg hθ.le)) (integral_unifDensity hθ) hr

private lemma abs_unifPublicDensity_sub_le {α θ₀ h : ℝ} (hθ₀ : 0 < θ₀) (hh : |h| < θ₀ / 2)
    {r : WeakDual ℝ (Lp ℝ 1 (domainMeasure unifDomain))} (hr : r ∈ closedBallSet unifDomain α) :
    |unifPublicDensity r (θ₀ + h) - unifPublicDensity r θ₀| ≤ (4 * Real.exp α / θ₀) * |h| := by
  have hθh : θ₀ / 2 < θ₀ + h := by linarith [(abs_lt.mp hh).1]
  have hθh_pos : 0 < θ₀ + h := by linarith
  have hF_eq : ∀ t > 0, unifPublicDensity r t = t⁻¹ * unifPrim r t := fun t ht ↦ by
    simp [unifPublicDensity_apply, unifPrim, max_eq_right ht.le, r1D]
  have hinv_le : (θ₀ + h)⁻¹ ≤ 2 / θ₀ := by
    rw [show 2 / θ₀ = (θ₀ / 2)⁻¹ by field_simp [hθ₀.ne']]
    exact (inv_le_inv₀ hθh_pos (half_pos hθ₀)).mpr hθh.le
  rw [hF_eq (θ₀ + h) hθh_pos, hF_eq θ₀ hθ₀,
    show (θ₀ + h)⁻¹ * unifPrim r (θ₀ + h) - θ₀⁻¹ * unifPrim r θ₀ =
      (θ₀ + h)⁻¹ * (unifPrim r (θ₀ + h) - unifPrim r θ₀) +
        ((θ₀ + h)⁻¹ - θ₀⁻¹) * unifPrim r θ₀ by ring]
  have h1 : |(θ₀ + h)⁻¹ * (unifPrim r (θ₀ + h) - unifPrim r θ₀)| ≤
      (2 * Real.exp α / θ₀) * |h| := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hθh_pos)]
    have hdiff : |unifPrim r (θ₀ + h) - unifPrim r θ₀| ≤ Real.exp α * |h| := by
      simpa [add_sub_cancel_left] using abs_unifPrim_sub_le hr θ₀ (θ₀ + h)
    exact (mul_le_mul hinv_le hdiff (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have h2 : |((θ₀ + h)⁻¹ - θ₀⁻¹) * unifPrim r θ₀| ≤ (2 * Real.exp α / θ₀) * |h| := by
    have hF0 : |unifPrim r θ₀| ≤ Real.exp α * θ₀ := by
      simpa [unifPrim, abs_of_pos hθ₀] using abs_unifPrim_sub_le hr 0 θ₀
    rw [show (θ₀ + h)⁻¹ - θ₀⁻¹ = -h / ((θ₀ + h) * θ₀) by field_simp [hθh_pos.ne', hθ₀.ne']; ring,
      abs_mul, abs_div, abs_neg, abs_of_pos (mul_pos hθh_pos hθ₀)]
    calc |h| / ((θ₀ + h) * θ₀) * |unifPrim r θ₀|
        ≤ |h| / ((θ₀ + h) * θ₀) * (Real.exp α * θ₀) :=
            mul_le_mul_of_nonneg_left hF0 (by positivity)
      _ = (θ₀ + h)⁻¹ * (Real.exp α * |h|) := by field_simp [hθ₀.ne', hθh_pos.ne']
      _ ≤ (2 / θ₀) * (Real.exp α * |h|) := mul_le_mul_of_nonneg_right hinv_le (by positivity)
      _ = (2 * Real.exp α / θ₀) * |h| := by ring
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private lemma deriv_unifPrim_mem_Icc {α θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    {r : closedBallSet unifDomain α} (hr : r.1 ∈ hyperrectSet unifDomain α)
    (hdiff : DifferentiableAt ℝ (unifPrim r.1) θ₀) :
    1 ≤ deriv (unifPrim r.1) θ₀ ∧ deriv (unifPrim r.1) θ₀ ≤ Real.exp α := by
  have htend_slope : Tendsto (fun h : ℝ ↦ unifDiffQuot r.1 θ₀ h) (𝓝[≠] 0)
      (𝓝 (deriv (unifPrim r.1) θ₀)) := by
    simpa [unifDiffQuot, smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hdiff.hasDerivAt
  have hseq := htend_slope.comp (tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      .of_forall fun n : ℕ ↦ div_ne_zero one_ne_zero (by positivity)⟩)
  have hbd : ∀ n : ℕ, 1 ≤ unifDiffQuot r.1 θ₀ (1 / ((n : ℝ) + 1)) ∧
      unifDiffQuot r.1 θ₀ (1 / ((n : ℝ) + 1)) ≤ Real.exp α := fun n ↦ by
    set h : ℝ := 1 / ((n : ℝ) + 1); have hh : 0 < h := by positivity
    have hθh : 0 < θ₀ + h := by linarith
    have hsub : unifPrim r.1 (θ₀ + h) - unifPrim r.1 θ₀ =
        ∫ t in Set.Ioc θ₀ (θ₀ + h), r1D r.1 t := by
      rw [unifPrim, unifPrim, max_eq_right hθh.le, max_eq_right hθ₀.le,
        intervalIntegral.integral_interval_sub_left
          (intervalIntegrable_r1D r.2 le_rfl hθh.le) (intervalIntegrable_r1D r.2 le_rfl hθ₀.le),
        intervalIntegral.integral_of_le (by linarith)]
    have hle_m : volume.restrict (Set.Ioc θ₀ (θ₀ + h)) ≤ volume.restrict (Set.Ioi (0 : ℝ)) :=
      Measure.restrict_mono (fun t (ht : t ∈ Set.Ioc θ₀ (θ₀ + h)) ↦ lt_trans hθ₀ ht.1) le_rfl
    have hae := ae_mono hle_m (ae_r1D_mem_Icc hr)
    have hint := (intervalIntegrable_r1D r.2 hθ₀.le hθh.le).1
    have hlo : h ≤ ∫ t in Set.Ioc θ₀ (θ₀ + h), r1D r.1 t ∂volume := by
      refine (show h = ∫ _ in Set.Ioc θ₀ (θ₀ + h), (1 : ℝ) ∂volume by
        rw [setIntegral_const, smul_eq_mul, mul_one,
          Real.volume_real_Ioc_of_le (by linarith), add_sub_cancel_left]).trans_le
        (integral_mono_ae (integrableOn_const measure_Ioc_lt_top.ne) hint
          (Filter.Eventually.mono hae fun _ hx ↦ hx.1))
    have hhi : ∫ t in Set.Ioc θ₀ (θ₀ + h), r1D r.1 t ∂volume ≤ Real.exp α * h :=
      (integral_mono_ae hint (integrableOn_const measure_Ioc_lt_top.ne)
        (Filter.Eventually.mono hae fun _ hx ↦ hx.2)).trans_eq (by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith),
            add_sub_cancel_left, mul_comm])
    rw [unifDiffQuot, hsub]
    exact ⟨(inv_mul_cancel₀ hh.ne').symm.trans_le
        (mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hh.le)),
      (mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hh.le)).trans_eq (by field_simp [hh.ne'])⟩
  exact ⟨ge_of_tendsto' hseq fun n ↦ (hbd n).1, le_of_tendsto' hseq fun n ↦ (hbd n).2⟩

private lemma hasDerivAt_unifPublicDensity {α θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    {r : closedBallSet unifDomain α} (hdiff : DifferentiableAt ℝ (unifPrim r.1) θ₀) :
    HasDerivAt (unifPublicDensity r.1)
      (-(θ₀ ^ 2)⁻¹ * unifPrim r.1 θ₀ + θ₀⁻¹ * deriv (unifPrim r.1) θ₀) θ₀ := by
  have heq : (fun θ : ℝ ↦ θ⁻¹ * unifPrim r.1 θ) =ᶠ[𝓝 θ₀] unifPublicDensity r.1 := by
    filter_upwards [Ioi_mem_nhds hθ₀] with θ hθ
    simp [unifPublicDensity_apply, unifPrim, max_eq_right hθ.le, r1D]
  exact ((hasDerivAt_inv hθ₀.ne').mul hdiff.hasDerivAt).congr_of_eventuallyEq heq.symm

private lemma abs_pDot_le {α θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    {r : closedBallSet unifDomain α} (hr : r.1 ∈ hyperrectSet unifDomain α)
    (hdiff : DifferentiableAt ℝ (unifPrim r.1) θ₀) :
    |-(θ₀ ^ 2)⁻¹ * unifPrim r.1 θ₀ + θ₀⁻¹ * deriv (unifPrim r.1) θ₀| ≤ (Real.exp α - 1) / θ₀ := by
  set L := deriv (unifPrim r.1) θ₀; have hL := deriv_unifPrim_mem_Icc hθ₀ hr hdiff
  have hint_r := (intervalIntegrable_r1D r.2 le_rfl hθ₀.le).1
  have hrew : -(θ₀ ^ 2)⁻¹ * unifPrim r.1 θ₀ + θ₀⁻¹ * L =
      (θ₀ ^ 2)⁻¹ * ∫ t in Set.Ioc (0 : ℝ) θ₀, (L - r1D r.1 t) ∂volume := by
    rw [integral_sub (integrableOn_const measure_Ioc_lt_top.ne) hint_r, setIntegral_const,
      smul_eq_mul, Real.volume_real_Ioc_of_le hθ₀.le, sub_zero,
      show unifPrim r.1 θ₀ = ∫ t in Set.Ioc (0 : ℝ) θ₀, r1D r.1 t ∂volume by
        rw [unifPrim, max_eq_right hθ₀.le, intervalIntegral.integral_of_le hθ₀.le]]
    field_simp [hθ₀.ne']; ring
  rw [hrew, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (θ₀ ^ 2)⁻¹)]
  have hle_m : volume.restrict (Set.Ioc (0 : ℝ) θ₀) ≤ volume.restrict (Set.Ioi (0 : ℝ)) :=
    Measure.restrict_mono (fun t (ht : t ∈ Set.Ioc (0 : ℝ) θ₀) ↦ ht.1) le_rfl
  have hae := ae_mono hle_m (ae_r1D_mem_Icc hr)
  have hint_bd : |∫ t in Set.Ioc (0 : ℝ) θ₀, (L - r1D r.1 t) ∂volume| ≤ (Real.exp α - 1) * θ₀ := by
    calc |∫ t in Set.Ioc (0 : ℝ) θ₀, (L - r1D r.1 t) ∂volume|
        ≤ ∫ t in Set.Ioc (0 : ℝ) θ₀, |L - r1D r.1 t| ∂volume := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun t ↦ L - r1D r.1 t)
      _ ≤ ∫ _ in Set.Ioc (0 : ℝ) θ₀, (Real.exp α - 1) ∂volume :=
            integral_mono_ae ((integrableOn_const measure_Ioc_lt_top.ne).sub hint_r).norm
              (integrableOn_const measure_Ioc_lt_top.ne) (Filter.Eventually.mono hae fun _ ht ↦
                abs_le.mpr ⟨by linarith [hL.1, ht.2], by linarith [hL.2, ht.1]⟩)
      _ = (Real.exp α - 1) * θ₀ := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hθ₀.le, sub_zero,
              mul_comm]
  exact (mul_le_mul_of_nonneg_left hint_bd (by positivity)).trans_eq (by field_simp [hθ₀.ne'])

/-- **Proposition 4 (`prop : Fisher unif`, L1614–1680)**: for every `α ≥ 0` and every finite Borel
measure `μ` on `closedBallSet unifDomain α` concentrated on `extremalSet unifDomain α` and
satisfying `extremalContNormalized unifDomain α μ`, for Lebesgue-a.e. `θ₀ > 0`:
1. the pushed uniform model `θ ↦ extremalContKernel unifDomain α μ ∘ₘ unifLaw θ` is DQM at `θ₀`;
2. its Fisher information satisfies `(fisherInfo ... θ₀).toReal ≤ (exp α - 1) ^ 2 / θ₀ ^ 2`. -/
theorem uniform_extremal_dqm_and_fisher_bound {α : ℝ} (hα : 0 ≤ α)
    {μ : Measure (closedBallSet unifDomain α)} [IsFiniteMeasure μ]
    (hsupp : ∀ᵐ r ∂μ, r.1 ∈ extremalSet unifDomain α)
    (hnorm : extremalContNormalized unifDomain α μ) :
    ∀ᵐ θ₀ ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      (∃ u, HasScoreAt (fun θ ↦ extremalContKernel unifDomain α μ ∘ₘ unifLaw θ) θ₀ u) ∧
      (fisherInfo (fun θ ↦ extremalContKernel unifDomain α μ ∘ₘ unifLaw θ) θ₀).toReal ≤
        (Real.exp α - 1) ^ 2 / θ₀ ^ 2 := by
  have hhyp : ∀ᵐ r ∂μ, r.1 ∈ hyperrectSet unifDomain α :=
    hsupp.mono fun _ hr ↦ extremalSet_subset_hyperrectSet unifDomain α hr
  obtain ⟨hμ_lo, hμ_le1⟩ :=
    mass_bounds_of_extremalContNormalized_isOpen isOpen_unifDomain unifDomain_nonempty hhyp hnorm
  have hμ_pos : 0 < μ.real Set.univ := lt_of_lt_of_le (Real.exp_pos (-α)) hμ_lo
  let Q : ℝ → Measure (closedBallSet unifDomain α) :=
    fun θ ↦ extremalContKernel unifDomain α μ ∘ₘ unifLaw θ
  filter_upwards [ae_ae_mem_unifDiffLocus μ, ae_restrict_mem measurableSet_Ioi] with θ₀ hdiff_ae hθ₀
  have hθ₀_pos : 0 < θ₀ := hθ₀
  have hQ_prob : ∀ {θ : ℝ}, 0 < θ → IsProbabilityMeasure (Q θ) := fun {θ} hθ ↦ by
    have := isProbabilityMeasure_unifLaw hθ; infer_instance
  have : IsProbabilityMeasure (Q θ₀) := hQ_prob hθ₀_pos
  have hQ_dens : ∀ {θ : ℝ}, 0 < θ →
      Q θ = μ.withDensity (fun r ↦ ENNReal.ofReal (unifPublicDensity r.1 θ)) := fun hθ ↦
    bind_extremalContKernel_unifLaw_eq_withDensity hθ hμ_pos hhyp hnorm
  have hQ_ac : ∀ {θ : ℝ}, 0 < θ → Q θ ≪ μ := fun hθ ↦
    (hQ_dens hθ) ▸ withDensity_absolutelyContinuous _ _
  have hcont_p : ∀ {θ : ℝ}, 0 < θ →
      Continuous fun r : closedBallSet unifDomain α ↦ unifPublicDensity r.1 θ := fun {θ} hθ ↦ by
    have heq : (fun r : closedBallSet unifDomain α ↦ unifPublicDensity r.1 θ) =
        fun r ↦ tildeP unifDomain (unifDensity θ) r.1 :=
      funext fun r ↦ (tildeP_unifDensity_eq_unifPublicDensity hθ r.1).symm
    rw [heq]; exact (continuous_tildeP (integrable_unifDensity θ)).comp continuous_subtype_val
  have hQ_rn : ∀ {θ : ℝ}, 0 < θ →
      (fun r ↦ ((Q θ).rnDeriv μ r).toReal) =ᵐ[μ] fun r ↦ unifPublicDensity r.1 θ := fun hθ ↦ by
    rw [hQ_dens hθ]
    filter_upwards [Measure.rnDeriv_withDensity μ (hcont_p hθ).measurable.ennreal_ofReal, hhyp]
      with r hr hrH
    rw [hr, ENNReal.toReal_ofReal (by linarith [(unifPublicDensity_mem_Icc hθ hrH).1])]
  let Lfn : closedBallSet unifDomain α → ℝ := fun r ↦ deriv (unifPrim r.1) θ₀
  have hLfn_meas : AEStronglyMeasurable Lfn μ := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun (n : ℕ) (r : closedBallSet unifDomain α) ↦ unifDiffQuot r.1 θ₀ (1 / ((n : ℝ) + 1)))
      (fun n ↦ ((continuous_unifDiffQuot_joint α (1 / ((n : ℝ) + 1))).comp
        (continuous_id.prodMk (continuous_const : Continuous fun _ ↦ θ₀))).aestronglyMeasurable) ?_
    filter_upwards [hdiff_ae] with r hr
    have hs : Tendsto (fun h : ℝ ↦ unifDiffQuot r.1 θ₀ h) (𝓝[≠] 0) (𝓝 (Lfn r)) := by
      simpa [unifDiffQuot, smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.mp
        (differentiableAt_unifPrim_of_mem_unifDiffLocus hr).hasDerivAt
    exact hs.comp (tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        .of_forall fun n : ℕ ↦ div_ne_zero one_ne_zero (by positivity)⟩)
  let pDot : closedBallSet unifDomain α → ℝ :=
    fun r ↦ -(θ₀ ^ 2)⁻¹ * unifPrim r.1 θ₀ + θ₀⁻¹ * Lfn r
  have hpDot_meas : AEStronglyMeasurable pDot μ :=
    (((continuous_unifPrim_fst θ₀).comp continuous_subtype_val).aestronglyMeasurable.const_mul
      (-(θ₀ ^ 2)⁻¹)).add (hLfn_meas.const_mul θ₀⁻¹)
  let u₀ : closedBallSet unifDomain α → ℝ := fun r ↦ pDot r / unifPublicDensity r.1 θ₀
  have hu₀_meas_μ : AEStronglyMeasurable u₀ μ := by
    have heq : u₀ = fun r ↦ pDot r * (unifPublicDensity r.1 θ₀)⁻¹ := by
      ext r; exact div_eq_mul_inv _ _
    rw [heq]; exact hpDot_meas.mul (hcont_p hθ₀_pos).measurable.inv.aestronglyMeasurable
  have hu₀_bd_μ : ∀ᵐ r ∂μ, |u₀ r| ≤ (Real.exp α - 1) / θ₀ := by
    filter_upwards [hdiff_ae, hhyp] with r hr_diff hrH
    have hp_ge := (unifPublicDensity_mem_Icc hθ₀_pos hrH).1
    rw [show u₀ r = pDot r / unifPublicDensity r.1 θ₀ from rfl, abs_div,
      abs_of_pos (lt_of_lt_of_le zero_lt_one hp_ge)]
    exact ((div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hp_ge).trans_eq (div_one _)).trans
      (abs_pDot_le hθ₀_pos hrH (differentiableAt_unifPrim_of_mem_unifDiffLocus hr_diff))
  have hu₀_bd_Q : ∀ᵐ r ∂(Q θ₀), |u₀ r| ≤ (Real.exp α - 1) / θ₀ := (hQ_ac hθ₀_pos).ae_le hu₀_bd_μ
  have hu₀_memLp : MemLp u₀ 2 (Q θ₀) :=
    memLp_of_bounded (a := -((Real.exp α - 1) / θ₀)) (b := (Real.exp α - 1) / θ₀)
      (hu₀_bd_Q.mono fun _ hr ↦ abs_le.mp hr) (hu₀_meas_μ.mono_ac (hQ_ac hθ₀_pos)) 2
  let u : Lp ℝ 2 (Q θ₀) := hu₀_memLp.toLp u₀
  have hu_ae_Q : (u : closedBallSet unifDomain α → ℝ) =ᵐ[Q θ₀] u₀ := hu₀_memLp.coeFn_toLp
  have hu_ae_μ : (u : closedBallSet unifDomain α → ℝ) =ᵐ[μ] u₀ := by
    have h1 := (ae_withDensity_iff (hcont_p hθ₀_pos).measurable.ennreal_ofReal).mp
      (by rw [← hQ_dens hθ₀_pos]; exact hu_ae_Q)
    filter_upwards [h1, hhyp] with r hr hrH
    exact hr (ENNReal.ofReal_pos.mpr (lt_of_lt_of_le zero_lt_one
      (unifPublicDensity_mem_Icc hθ₀_pos hrH).1)).ne'
  have hscore : HasScoreAt Q θ₀ u := by
    rw [hasScoreAt_iff]
    refine ⟨inferInstance, ?_, ?_⟩
    · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (half_pos hθ₀_pos)] with h hh
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
      exact hQ_prob (by linarith [(abs_lt.mp hh).1, hθ₀_pos])
    · let F : ℝ → closedBallSet unifDomain α → ℝ := fun h r ↦
        (h⁻¹ * (√(unifPublicDensity r.1 (θ₀ + h)) - √(unifPublicDensity r.1 θ₀)) -
          (1 / 2) * u₀ r * √(unifPublicDensity r.1 θ₀)) ^ 2
      have hrem_eq : (fun h : ℝ ↦ h⁻¹ ^ 2 * dqmRemainderSq (Q θ₀) (Q (θ₀ + h)) h u) =ᶠ[𝓝[≠] 0]
          fun h ↦ ∫ r, F h r ∂μ := by
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) (half_pos hθ₀_pos))]
          with h hh0 hh
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
        have hθh : 0 < θ₀ + h := by linarith [(abs_lt.mp hh).1, hθ₀_pos]
        have : IsProbabilityMeasure (Q (θ₀ + h)) := hQ_prob hθh
        rw [dqmRemainderSq_eq_integral_of_ac (hQ_ac hθ₀_pos) (hQ_ac hθh) h u, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [hQ_rn hθ₀_pos, hQ_rn hθh, hu_ae_μ] with r hr0 hrh hru
        dsimp only [F]; rw [hr0, hrh, hru]
        have hhh : h⁻¹ * h = 1 := inv_mul_cancel₀ hh0
        calc h⁻¹ ^ 2 * (√(unifPublicDensity r.1 (θ₀ + h)) - √(unifPublicDensity r.1 θ₀) -
              (h / 2) * u₀ r * √(unifPublicDensity r.1 θ₀)) ^ 2
            = (h⁻¹ * (√(unifPublicDensity r.1 (θ₀ + h)) - √(unifPublicDensity r.1 θ₀)) -
                (h⁻¹ * h) * ((1 / 2) * u₀ r * √(unifPublicDensity r.1 θ₀))) ^ 2 := by ring
          _ = _ := by rw [hhh, one_mul]
      refine Filter.Tendsto.congr' hrem_eq.symm ?_
      set C : ℝ := (2 * Real.exp α / θ₀ +
        (1 / 2) * ((Real.exp α - 1) / θ₀) * √(Real.exp α)) ^ 2
      have hlim : Tendsto (fun h : ℝ ↦ ∫ r, F h r ∂μ) (𝓝[≠] 0)
          (𝓝 (∫ _ : closedBallSet unifDomain α, (0 : ℝ) ∂μ)) := by
        refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C) ?_ ?_
          (integrable_const C) ?_
        · filter_upwards [mem_nhdsWithin_of_mem_nhds
            (Metric.ball_mem_nhds (0 : ℝ) (half_pos hθ₀_pos))] with h hh
          rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
          have h1 := (Real.continuous_sqrt.comp (hcont_p (θ := θ₀ + h)
            (by linarith [(abs_lt.mp hh).1, hθ₀_pos]))).aestronglyMeasurable (μ := μ)
          have h2 := (Real.continuous_sqrt.comp (hcont_p hθ₀_pos)).aestronglyMeasurable (μ := μ)
          exact (((h1.sub h2).const_mul h⁻¹).sub ((hu₀_meas_μ.const_mul (1 / 2)).mul h2)).pow 2
        · filter_upwards [self_mem_nhdsWithin,
            mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) (half_pos hθ₀_pos))]
            with h hh0 hh
          rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
          have hθh : 0 < θ₀ + h := by linarith [(abs_lt.mp hh).1, hθ₀_pos]
          filter_upwards [hu₀_bd_μ, hhyp] with r hru hrH
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have hp0 := unifPublicDensity_mem_Icc hθ₀_pos hrH
          have hph := unifPublicDensity_mem_Icc hθh hrH
          set s0 := √(unifPublicDensity r.1 θ₀); set sh := √(unifPublicDensity r.1 (θ₀ + h))
          have hsqrt_sum : 2 ≤ sh + s0 := by
            have h1 : 1 ≤ sh := by simpa [sh] using Real.sqrt_le_sqrt hph.1
            have h2 : 1 ≤ s0 := by simpa [s0] using Real.sqrt_le_sqrt hp0.1
            linarith
          have hsqrt_diff : |sh - s0| ≤ (2 * Real.exp α / θ₀) * |h| := by
            have hmul : (sh - s0) * (sh + s0) =
                unifPublicDensity r.1 (θ₀ + h) - unifPublicDensity r.1 θ₀ := by
              nlinarith [Real.sq_sqrt (by linarith [hph.1] : 0 ≤ unifPublicDensity r.1 (θ₀ + h)),
                Real.sq_sqrt (by linarith [hp0.1] : 0 ≤ unifPublicDensity r.1 θ₀)]
            have hpos_sum : 0 < sh + s0 := by linarith
            rw [show |sh - s0| = |unifPublicDensity r.1 (θ₀ + h) - unifPublicDensity r.1 θ₀| /
                (sh + s0) by
              rw [← hmul, abs_mul, abs_of_pos hpos_sum, mul_div_cancel_right₀ _ hpos_sum.ne']]
            calc _ ≤ |unifPublicDensity r.1 (θ₀ + h) - unifPublicDensity r.1 θ₀| / 2 :=
                    div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_two hsqrt_sum
              _ ≤ ((4 * Real.exp α / θ₀) * |h|) / 2 :=
                    div_le_div_of_nonneg_right (abs_unifPublicDensity_sub_le hθ₀_pos hh r.2)
                      zero_le_two
              _ = (2 * Real.exp α / θ₀) * |h| := by ring
          have hterm1 : |h⁻¹ * (sh - s0)| ≤ 2 * Real.exp α / θ₀ := by
            rw [abs_mul, abs_inv]
            exact (mul_le_mul_of_nonneg_left hsqrt_diff (inv_nonneg.mpr (abs_nonneg h))).trans_eq
              (by field_simp [(abs_pos.mpr hh0).ne'])
          have hterm2 : |(1 / 2) * u₀ r * s0| ≤
              (1 / 2) * ((Real.exp α - 1) / θ₀) * √(Real.exp α) := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
              abs_of_nonneg (Real.sqrt_nonneg _)]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hru (by positivity))
              (Real.sqrt_le_sqrt hp0.2) (Real.sqrt_nonneg _) (mul_nonneg (by positivity)
                (div_nonneg (sub_nonneg.mpr (Real.one_le_exp hα)) hθ₀_pos.le))
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add hterm1 hterm2)) 2
        · filter_upwards [hdiff_ae, hhyp] with r hr_diff hrH
          have hp_deriv := hasDerivAt_unifPublicDensity hθ₀_pos
            (differentiableAt_unifPrim_of_mem_unifDiffLocus hr_diff)
          have hp_pos : 0 < unifPublicDensity r.1 θ₀ :=
            lt_of_lt_of_le zero_lt_one (unifPublicDensity_mem_Icc hθ₀_pos hrH).1
          have hsqrt_deriv : HasDerivAt (fun θ ↦ √(unifPublicDensity r.1 θ))
              ((1 / 2) * u₀ r * √(unifPublicDensity r.1 θ₀)) θ₀ := by
            refine ((hp_deriv.rpow_const (p := (1 : ℝ) / 2)
              (Or.inl hp_pos.ne')).congr_of_eventuallyEq
                (.of_forall fun θ ↦ Real.sqrt_eq_rpow _)).congr_deriv ?_
            rw [show (1 : ℝ) / 2 - 1 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hp_pos.le,
              ← Real.sqrt_eq_rpow]
            dsimp only [u₀, pDot, Lfn]
            field_simp [hp_pos.ne', (Real.sqrt_pos.mpr hp_pos).ne']
            rw [Real.sq_sqrt hp_pos.le]
          have hslope : Tendsto (fun h : ℝ ↦
              h⁻¹ * (√(unifPublicDensity r.1 (θ₀ + h)) - √(unifPublicDensity r.1 θ₀)))
              (𝓝[≠] 0) (𝓝 ((1 / 2) * u₀ r * √(unifPublicDensity r.1 θ₀))) := by
            simpa [smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hsqrt_deriv
          have hsub0 := hslope.sub_const ((1 / 2) * u₀ r * √(unifPublicDensity r.1 θ₀))
          rw [sub_self] at hsub0; simpa [F] using hsub0.pow 2
      simpa only [integral_zero] using hlim
  refine ⟨⟨u, hscore⟩, ?_⟩
  have hstep1 : ∫ r, (u r) ^ 2 ∂(Q θ₀) = ∫ r, u₀ r ^ 2 ∂(Q θ₀) :=
    integral_congr_ae (hu_ae_Q.mono fun r hr ↦ by dsimp only; rw [hr])
  rw [hscore.toReal_fisherInfo_eq_integral_sq, hstep1, hQ_dens hθ₀_pos,
    integral_withDensity_eq_integral_toReal_smul (hcont_p hθ₀_pos).measurable.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hpt : ∀ᵐ r ∂μ, 0 ≤ (ENNReal.ofReal (unifPublicDensity r.1 θ₀)).toReal • u₀ r ^ 2 ∧
      (ENNReal.ofReal (unifPublicDensity r.1 θ₀)).toReal • u₀ r ^ 2 ≤
        (Real.exp α - 1) ^ 2 / θ₀ ^ 2 := by
    filter_upwards [hdiff_ae, hhyp] with r hr_diff hrH
    have hd := differentiableAt_unifPrim_of_mem_unifDiffLocus hr_diff
    have hp := unifPublicDensity_mem_Icc hθ₀_pos hrH
    have hp_pos : 0 < unifPublicDensity r.1 θ₀ := lt_of_lt_of_le zero_lt_one hp.1
    rw [smul_eq_mul, ENNReal.toReal_ofReal hp_pos.le]
    refine ⟨mul_nonneg hp_pos.le (sq_nonneg _), ?_⟩
    rw [show unifPublicDensity r.1 θ₀ * u₀ r ^ 2 = pDot r ^ 2 / unifPublicDensity r.1 θ₀ by
      dsimp only [u₀]; field_simp [hp_pos.ne']]
    calc pDot r ^ 2 / unifPublicDensity r.1 θ₀
        ≤ pDot r ^ 2 / 1 := div_le_div_of_nonneg_left (sq_nonneg _) zero_lt_one hp.1
      _ = pDot r ^ 2 := div_one _
      _ ≤ ((Real.exp α - 1) / θ₀) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_pDot_le hθ₀_pos hrH hd) 2
      _ = (Real.exp α - 1) ^ 2 / θ₀ ^ 2 := div_pow _ _ 2
  have hint_bd : Integrable (fun r : closedBallSet unifDomain α ↦
      (ENNReal.ofReal (unifPublicDensity r.1 θ₀)).toReal • u₀ r ^ 2) μ :=
    Integrable.of_bound
      (((hcont_p hθ₀_pos).measurable.ennreal_ofReal.ennreal_toReal.aestronglyMeasurable).smul
        (hu₀_meas_μ.pow 2))
      ((Real.exp α - 1) ^ 2 / θ₀ ^ 2)
      (hpt.mono fun _ hr ↦ by rw [Real.norm_of_nonneg hr.1]; exact hr.2)
  calc ∫ r, (ENNReal.ofReal (unifPublicDensity r.1 θ₀)).toReal • u₀ r ^ 2 ∂μ
      ≤ ∫ _ : closedBallSet unifDomain α, (Real.exp α - 1) ^ 2 / θ₀ ^ 2 ∂μ :=
          integral_mono_ae hint_bd (integrable_const _) (hpt.mono fun _ h ↦ h.2)
    _ = μ.real Set.univ * ((Real.exp α - 1) ^ 2 / θ₀ ^ 2) := by rw [integral_const, smul_eq_mul]
    _ ≤ 1 * ((Real.exp α - 1) ^ 2 / θ₀ ^ 2) := mul_le_mul_of_nonneg_right hμ_le1 (by positivity)
    _ = (Real.exp α - 1) ^ 2 / θ₀ ^ 2 := one_mul _

end UniformFisherBound

/-! ### 3. Section 5.2: Efficient Two-Stage Estimator in the Regime `α → 0` -/

section UniformEstimator

/-- Two-point Bernoulli `α`-LDP channel on `unifDomain` thresholded at `θp` (`L1701–1710`). -/
noncomputable def unifBinaryChannel (θp α : ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) (b : Bool) : ℝ :=
  if x 0 < θp then
    if b then Real.exp α / (1 + Real.exp α) else 1 / (1 + Real.exp α)
  else
    if b then 1 / (1 + Real.exp α) else Real.exp α / (1 + Real.exp α)

lemma unifBinaryChannel_def (θp α : ℝ) :
    unifBinaryChannel θp α = fun (x : EuclideanSpace ℝ (Fin 1)) (b : Bool) ↦
      if x 0 < θp then
        if b then Real.exp α / (1 + Real.exp α) else 1 / (1 + Real.exp α)
      else
        if b then 1 / (1 + Real.exp α) else Real.exp α / (1 + Real.exp α) := by rfl

@[simp]
lemma unifBinaryChannel_apply (θp α : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (b : Bool) :
    unifBinaryChannel θp α x b =
      if x 0 < θp then
        if b then Real.exp α / (1 + Real.exp α) else 1 / (1 + Real.exp α)
      else
        if b then 1 / (1 + Real.exp α) else Real.exp α / (1 + Real.exp α) := by rfl

/-- Nonnegativity of `unifBinaryChannel`. -/
theorem unifBinaryChannel_nonneg (θp α : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (b : Bool) :
    0 ≤ unifBinaryChannel θp α x b := by
  have hden : 0 < 1 + Real.exp α := by linarith [Real.exp_pos α]
  rw [unifBinaryChannel_apply]; split_ifs <;> positivity

/-- Measurability of `x ↦ unifBinaryChannel θp α x b`. -/
theorem measurable_unifBinaryChannel (θp α : ℝ) (b : Bool) :
    Measurable fun x : EuclideanSpace ℝ (Fin 1) ↦ unifBinaryChannel θp α x b :=
  Measurable.ite
    (isOpen_lt (EuclideanSpace.proj (0 : Fin 1)).continuous continuous_const).measurableSet
    measurable_const measurable_const

/-- Row-sum normalization `∑' b : Bool, unifBinaryChannel θp α x b = 1`. -/
theorem unifBinaryChannel_sum_eq_one (θp α : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    ∑' b : Bool, unifBinaryChannel θp α x b = 1 := by
  have hden : (1 + Real.exp α : ℝ) ≠ 0 := by linarith [Real.exp_pos α]
  rw [tsum_fintype, Fintype.sum_bool]
  simp only [unifBinaryChannel_apply, ↓reduceIte, Bool.false_eq_true]
  split_ifs
  · field_simp [hden]; ring
  · field_simp [hden]

/-- `unifBinaryChannel θp α` is a continuous-domain `α`-LDP mechanism on `unifDomain` for
every `α ≥ 0` (`L1700–1715`). -/
theorem unifBinaryChannel_isContAlphaLDP (θp : ℝ) {α : ℝ} (hα : 0 ≤ α) :
    IsContAlphaLDP unifDomain (unifBinaryChannel θp α) α := by
  refine ⟨unifBinaryChannel_nonneg θp α, measurable_unifBinaryChannel θp α,
    .of_forall (unifBinaryChannel_sum_eq_one θp α),
    fun b ↦ .of_forall fun x ↦ .of_forall fun x' ↦ ?_⟩
  have hexp : 1 ≤ Real.exp α := Real.one_le_exp hα
  have hden : 0 < 1 + Real.exp α := by linarith [Real.exp_pos α]
  have hdiv : 1 / (1 + Real.exp α) ≤ Real.exp α / (1 + Real.exp α) :=
    div_le_div_of_nonneg_right hexp hden.le
  have hhi : unifBinaryChannel θp α x b ≤ Real.exp α / (1 + Real.exp α) := by
    rw [unifBinaryChannel_apply]; split_ifs <;> first | exact le_rfl | exact hdiv
  have hlo : 1 / (1 + Real.exp α) ≤ unifBinaryChannel θp α x' b := by
    rw [unifBinaryChannel_apply]; split_ifs <;> first | exact le_rfl | exact hdiv
  exact hhi.trans_eq (by ring) |>.trans (mul_le_mul_of_nonneg_left hlo (Real.exp_pos α).le)

/-- Public probability `\widetilde{p}_\theta(1) = P_\theta(Z = 1)`
(`\eqref{eq : tilde p unif estimateur}`, L1714). -/
noncomputable def unifPublicProb (θp α θ : ℝ) : ℝ :=
  (1 + (Real.exp α - 1) * min (θp / θ) 1) / (1 + Real.exp α)

lemma unifPublicProb_def (θp α θ : ℝ) : unifPublicProb θp α θ =
    (1 + (Real.exp α - 1) * min (θp / θ) 1) / (1 + Real.exp α) := by rfl

@[simp] lemma unifPublicProb_apply (θp α θ : ℝ) : unifPublicProb θp α θ =
    (1 + (Real.exp α - 1) * min (θp / θ) 1) / (1 + Real.exp α) := by rfl

/-- `unifPublicProb θp α θ ∈ (0, 1)` for `α > 0`, `θ > 0`, `θp > 0`. -/
theorem unifPublicProb_mem_Ioo {θp α θ : ℝ} (hα : 0 < α) (hθ : 0 < θ) (hθp : 0 < θp) :
    0 < unifPublicProb θp α θ ∧ unifPublicProb θp α θ < 1 := by
  have hexp : 1 < Real.exp α := Real.one_lt_exp_iff.mpr hα
  have hden : 0 < 1 + Real.exp α := by linarith
  have hmin_pos : 0 < min (θp / θ) 1 := lt_min (div_pos hθp hθ) zero_lt_one
  have hmin_le : min (θp / θ) 1 ≤ 1 := min_le_right _ _
  rw [unifPublicProb_apply]
  exact ⟨div_pos (by nlinarith) hden, (div_lt_one hden).mpr (by nlinarith)⟩

private lemma integrableOn_step_Ioc (θp α a b : ℝ) :
    IntegrableOn (fun t : ℝ ↦
      if t < θp then Real.exp α / (1 + Real.exp α) else 1 / (1 + Real.exp α))
      (Set.Ioc a b) volume := by
  have hden : 0 < 1 + Real.exp α := by linarith [Real.exp_pos α]
  have : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  refine Integrable.of_bound
    ((Measurable.ite (isOpen_lt continuous_id continuous_const).measurableSet
      measurable_const measurable_const).aestronglyMeasurable.restrict)
    (max (Real.exp α / (1 + Real.exp α)) (1 / (1 + Real.exp α))) (.of_forall fun _ ↦ ?_)
  split_ifs <;> rw [Real.norm_of_nonneg (by positivity)] <;>
    [exact le_max_left _ _; exact le_max_right _ _]

/-- Exact marginal probability `∫ x, unifBinaryChannel θp α x true ∂(unifLaw θ) =
unifPublicProb θp α θ` (`\eqref{eq : tilde p unif estimateur}`, L1711–1715). -/
theorem unifBinaryChannel_marginal_true {θp α θ : ℝ} (hθ : 0 < θ) (hθp : 0 < θp) :
    ∫ x, unifBinaryChannel θp α x true ∂(unifLaw θ) = unifPublicProb θp α θ := by
  have hden : (1 + Real.exp α : ℝ) ≠ 0 := by linarith [Real.exp_pos α]
  rw [unifLaw_def,
    integral_withDensity_eq_integral_toReal_smul (measurable_unifDensity θ).ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hrew : (fun x : EuclideanSpace ℝ (Fin 1) ↦
        (ENNReal.ofReal (unifDensity θ x)).toReal • unifBinaryChannel θp α x true) =
      fun x ↦ unifDensity θ x * unifBinaryChannel θp α x true := by
    ext x; rw [smul_eq_mul, ENNReal.toReal_ofReal (unifDensity_nonneg hθ.le x)]
  rw [hrew, integral_domainMeasure_unifDomain]
  have hfun : (fun t : ℝ ↦ unifDensity θ (EuclideanSpace.single 0 t) *
        unifBinaryChannel θp α (EuclideanSpace.single 0 t) true) =
      (Set.Icc (0 : ℝ) θ).indicator (fun t ↦ θ⁻¹ *
        if t < θp then Real.exp α / (1 + Real.exp α) else 1 / (1 + Real.exp α)) := by
    ext t; by_cases ht : t ∈ Set.Icc (0 : ℝ) θ <;>
      simp [unifDensity_apply, unifBinaryChannel_apply, ht]
  rw [hfun, integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    Icc_inter_Ioi_zero, integral_const_mul]
  set m := min θp θ
  have hm_pos : 0 < m := lt_min hθp hθ
  have hm_le : m ≤ θ := min_le_right θp θ
  have hm_le_p : m ≤ θp := min_le_left θp θ
  let f : ℝ → ℝ := fun t ↦ if t < θp then Real.exp α / (1 + Real.exp α) else 1 / (1 + Real.exp α)
  change θ⁻¹ * ∫ t in Set.Ioc 0 θ, f t ∂volume = unifPublicProb θp α θ
  rw [(Set.Ioc_union_Ioc_eq_Ioc hm_pos.le hm_le).symm,
    setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (integrableOn_step_Ioc θp α 0 m) (integrableOn_step_Ioc θp α m θ)]
  have hint1 : ∫ t in Set.Ioc (0 : ℝ) m, f t ∂volume = m * (Real.exp α / (1 + Real.exp α)) := by
    rw [integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo (g := fun _ ↦ Real.exp α / (1 + Real.exp α))
        fun t ht ↦ by simp [f, lt_of_lt_of_le ht.2 hm_le_p],
      setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hm_pos.le, sub_zero]
  have hint2 : ∫ t in Set.Ioc m θ, f t ∂volume = (θ - m) * (1 / (1 + Real.exp α)) := by
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ 1 / (1 + Real.exp α))
        fun t ht ↦ by
          have hnot : ¬ t < θp := by
            rcases min_cases θp θ with ⟨hm_eq, _⟩ | ⟨hm_eq, _⟩ <;> linarith [ht.1, ht.2]
          simp [f, hnot],
      setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hm_le]
  rw [hint1, hint2, unifPublicProb_apply]
  have hm_div : m / θ = min (θp / θ) 1 := by
    rcases le_total θp θ with h | h
    · rw [show m = θp from min_eq_left h, min_eq_left ((div_le_one hθ).mpr h)]
    · rw [show m = θ from min_eq_right h, div_self hθ.ne', min_eq_right ((one_le_div hθ).mpr h)]
  rw [← hm_div]; field_simp [hθ.ne', hden]; ring

/-- Markov-kernel pushforward identity matching `unifBinaryChannel_marginal_true`:
`(countableKernel (unifBinaryChannel θp α) true ∘ₘ unifLaw θ).real {true} =
unifPublicProb θp α θ`. -/
theorem bind_countableKernel_unifBinaryChannel_unifLaw_real_true
    {θp α θ : ℝ} (hθ : 0 < θ) (hθp : 0 < θp) :
    (countableKernel (unifBinaryChannel θp α) true ∘ₘ unifLaw θ).real {true} =
      unifPublicProb θp α θ := by
  have : IsProbabilityMeasure (unifLaw θ) := isProbabilityMeasure_unifLaw hθ
  have hm := measurable_unifBinaryChannel θp α
  have hker : ∀ x : EuclideanSpace ℝ (Fin 1),
      countableKernel (unifBinaryChannel θp α) true x {true} =
        ENNReal.ofReal (unifBinaryChannel θp α x true) := fun x ↦ by
    rw [countableKernel_apply_of_tsum_eq_one true hm (unifBinaryChannel_nonneg θp α x)
      (unifBinaryChannel_sum_eq_one θp α x), discretePMFMeasure_singleton]
  have hint : Integrable (fun x ↦ unifBinaryChannel θp α x true) (unifLaw θ) := by
    refine Integrable.of_bound (hm true).aestronglyMeasurable
      (max (Real.exp α / (1 + Real.exp α)) (1 / (1 + Real.exp α))) (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (unifBinaryChannel_nonneg θp α x true)]
    simp only [unifBinaryChannel_apply, ↓reduceIte]
    split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _]
  rw [measureReal_def, Measure.bind_apply (measurableSet_singleton true)
    (countableKernel (unifBinaryChannel θp α) true).aemeasurable]
  simp_rw [hker]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (.of_forall fun x ↦ unifBinaryChannel_nonneg θp α x true),
    unifBinaryChannel_marginal_true hθ hθp, ENNReal.toReal_ofReal]
  have hden : 0 < 1 + Real.exp α := by linarith [Real.exp_pos α]
  have hmin : 0 ≤ min (θp / θ) 1 := le_min (div_nonneg hθp.le hθ.le) zero_le_one
  have hmin1 : min (θp / θ) 1 ≤ 1 := min_le_right _ _
  rw [unifPublicProb_apply]
  refine div_nonneg ?_ hden.le
  rcases le_total 1 (Real.exp α) with h | h <;> nlinarith [Real.exp_pos α]

/-- Sample mean `\overline{Z}_n = n⁻¹ ∑_{i < n} Z_i`. -/
noncomputable def sampleMean {Ω : Type*} (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z i ω

lemma sampleMean_def {Ω : Type*} (Z : ℕ → Ω → ℝ) (n : ℕ) :
    sampleMean Z n = fun ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z i ω := by rfl

@[simp] lemma sampleMean_apply {Ω : Type*} (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    sampleMean Z n ω = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z i ω := by rfl

/-- Two-stage method-of-moments estimator `\widehat{\theta}_n` (`L1720`). -/
noncomputable def unifEstimator {Ω : Type*} (θp α : ℝ) (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  θp * (Real.exp α - 1) / ((1 + Real.exp α) * sampleMean Z n ω - 1)

lemma unifEstimator_def {Ω : Type*} (θp α : ℝ) (Z : ℕ → Ω → ℝ) (n : ℕ) :
    unifEstimator θp α Z n = fun ω ↦
      θp * (Real.exp α - 1) / ((1 + Real.exp α) * sampleMean Z n ω - 1) := by rfl

@[simp] lemma unifEstimator_apply {Ω : Type*} (θp α : ℝ) (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    unifEstimator θp α Z n ω =
      θp * (Real.exp α - 1) / ((1 + Real.exp α) * sampleMean Z n ω - 1) := by rfl

/-- Asymptotic variance `v(θ₀, θp)` of `√n (θ̂_n - θ₀)` (`L1732–1735`). -/
noncomputable def unifAsympVar (θ₀ θp α : ℝ) : ℝ :=
  (θ₀ ^ 4 / θp ^ 2) * (1 / (Real.exp α - 1) ^ 2) *
    (1 + (Real.exp α - 1) * (θp / θ₀)) * (Real.exp α - (Real.exp α - 1) * (θp / θ₀))

lemma unifAsympVar_def (θ₀ θp α : ℝ) : unifAsympVar θ₀ θp α =
    (θ₀ ^ 4 / θp ^ 2) * (1 / (Real.exp α - 1) ^ 2) *
      (1 + (Real.exp α - 1) * (θp / θ₀)) * (Real.exp α - (Real.exp α - 1) * (θp / θ₀)) := by rfl

/-- Strict positivity of `unifAsympVar θ₀ θp α` for `0 < α` and `0 < θp ≤ θ₀`. -/
theorem unifAsympVar_pos {θ₀ θp α : ℝ} (hα : 0 < α) (hθp : 0 < θp) (hle : θp ≤ θ₀) :
    0 < unifAsympVar θ₀ θp α := by
  have hθ₀ : 0 < θ₀ := lt_of_lt_of_le hθp hle
  have hexp : 1 < Real.exp α := Real.one_lt_exp_iff.mpr hα
  have hratio_pos : 0 < θp / θ₀ := div_pos hθp hθ₀
  have hratio_le : θp / θ₀ ≤ 1 := (div_le_one hθ₀).mpr hle
  have hfac1 : 0 < 1 + (Real.exp α - 1) * (θp / θ₀) := by nlinarith
  have hfac2 : 0 < Real.exp α - (Real.exp α - 1) * (θp / θ₀) := by nlinarith
  have hsub_pos : 0 < Real.exp α - 1 := by linarith
  rw [unifAsympVar_def]; positivity

/-- Nonnegativity of `unifAsympVar θ₀ θp α` for `0 < α` and `0 < θp ≤ θ₀`. -/
theorem unifAsympVar_nonneg {θ₀ θp α : ℝ} (hα : 0 < α) (hθp : 0 < θp) (hle : θp ≤ θ₀) :
    0 ≤ unifAsympVar θ₀ θp α := (unifAsympVar_pos hα hθp hle).le

private lemma integrable_of_binary {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hmeas : AEMeasurable X P)
    (hbin : ∀ᵐ ω ∂P, X ω = 0 ∨ X ω = 1) : Integrable X P :=
  Integrable.of_bound hmeas.aestronglyMeasurable 1 (hbin.mono fun _ hω ↦ by
    rcases hω with h | h <;> simp [h])

/-- **Proposition 5 (`prop: thetahat`, L1722–1724), Part 1**: for i.i.d. `{0, 1}`-valued
observations with `E[Z_i] = unifPublicProb θp α θ₀`, `unifEstimator θp α Z n → max θ₀ θp`
almost surely. -/
theorem unifEstimator_tendsto_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {θ₀ θp α : ℝ} (hα : 0 < α) (hθ₀ : 0 < θ₀) (hθp : 0 < θp)
    {Z : ℕ → Ω → ℝ} (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    (hindep : iIndepFun Z P) (hbin : ∀ᵐ ω ∂P, Z 0 ω = 0 ∨ Z 0 ω = 1)
    (hmean : ∫ ω, Z 0 ω ∂P = unifPublicProb θp α θ₀) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ unifEstimator θp α Z n ω) atTop (𝓝 (max θ₀ θp)) := by
  have hslln := ProbabilityTheory.strong_law_ae Z
    (integrable_of_binary (hident 0).aemeasurable_fst hbin) (fun _ _ h ↦ hindep.indepFun h) hident
  rw [hmean] at hslln
  have hexp : 1 < Real.exp α := Real.one_lt_exp_iff.mpr hα
  have hden_pos : 0 < 1 + Real.exp α := by linarith
  have hden_lim : (1 + Real.exp α) * unifPublicProb θp α θ₀ - 1 =
      (Real.exp α - 1) * min (θp / θ₀) 1 := by
    rw [unifPublicProb_apply]; field_simp [hden_pos.ne']; ring
  have hlim_pos : 0 < (1 + Real.exp α) * unifPublicProb θp α θ₀ - 1 := by
    rw [hden_lim]; exact mul_pos (by linarith) (lt_min (div_pos hθp hθ₀) zero_lt_one)
  have hval : θp * (Real.exp α - 1) / ((1 + Real.exp α) * unifPublicProb θp α θ₀ - 1) =
      max θ₀ θp := by
    rw [hden_lim]
    have hsub_ne : Real.exp α - 1 ≠ 0 := by linarith
    rcases le_total θp θ₀ with hle | hle
    · rw [min_eq_left ((div_le_one hθ₀).mpr hle), max_eq_left hle]
      field_simp [hsub_ne, hθp.ne', hθ₀.ne']
    · rw [min_eq_right ((one_le_div hθ₀).mpr hle), max_eq_right hle]
      field_simp [hsub_ne]
  filter_upwards [hslln] with ω hω
  have hmean_tend : Tendsto (fun n ↦ sampleMean Z n ω) atTop (𝓝 (unifPublicProb θp α θ₀)) := by
    simpa [sampleMean_apply, smul_eq_mul] using hω
  have hdenom : Tendsto (fun n ↦ (1 + Real.exp α) * sampleMean Z n ω - 1) atTop
      (𝓝 ((1 + Real.exp α) * unifPublicProb θp α θ₀ - 1)) :=
    ((tendsto_const_nhds (x := 1 + Real.exp α)).mul hmean_tend).sub (tendsto_const_nhds (x := 1))
  have hq := (tendsto_const_nhds (x := θp * (Real.exp α - 1))).div hdenom hlim_pos.ne'
  rwa [hval] at hq

private lemma tendsto_measureReal_abs_sub_ge_of_tendsto_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {s : ℕ → Ω → ℝ} {c : ℝ}
    (hs : ∀ n, AEMeasurable (s n) P)
    (hae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ s n ω) atTop (𝓝 c)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P.real { ω | ε ≤ |s n ω - c| }) atTop (𝓝 0) := by
  have h1 := (tendstoInMeasure_of_tendsto_ae (fun n ↦ (hs n).aestronglyMeasurable) hae)
    (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
  have h2 : Tendsto (fun n ↦ (P { ω | ENNReal.ofReal ε ≤ edist (s n ω) c }).toReal)
      atTop (𝓝 0) := by
    change Tendsto (ENNReal.toReal ∘ fun n ↦ P { ω | ENNReal.ofReal ε ≤ edist (s n ω) c })
      atTop (𝓝 0)
    simpa using (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h1
  refine h2.congr fun n ↦ ?_
  rw [measureReal_def]; congr 2; ext ω
  simp only [Set.mem_ofPred_eq, edist_dist, Real.dist_eq,
    ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)]

/-- **Proposition 5 (`prop: thetahat`, L1725–1735), Part 2**: when `0 < θp ≤ θ₀`, the two-stage
estimator `unifEstimator θp α Z n` is strongly consistent for `θ₀` and asymptotically normal:
`√n (θ̂_n - θ₀) ⟹ 𝒩(0, unifAsympVar θ₀ θp α)`. -/
theorem unifEstimator_clt {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {θ₀ θp α : ℝ} (hα : 0 < α) (hθp : 0 < θp) (hle : θp ≤ θ₀)
    {Z : ℕ → Ω → ℝ} (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    (hindep : iIndepFun Z P) (hbin : ∀ᵐ ω ∂P, Z 0 ω = 0 ∨ Z 0 ω = 1)
    (hmean : ∫ ω, Z 0 ω ∂P = unifPublicProb θp α θ₀)
    {W : Ω' → ℝ}
    (hW : HasLaw W (gaussianReal 0 ⟨unifAsympVar θ₀ θp α,
      unifAsympVar_nonneg hα hθp hle⟩) P') :
    (∀ᵐ ω ∂P, Tendsto (fun n ↦ unifEstimator θp α Z n ω) atTop (𝓝 θ₀)) ∧
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (unifEstimator θp α Z n ω - θ₀))
      atTop W (fun _ ↦ P) P' := by
  have hθ₀ : 0 < θ₀ := lt_of_lt_of_le hθp hle
  have hcons : ∀ᵐ ω ∂P, Tendsto (fun n ↦ unifEstimator θp α Z n ω) atTop (𝓝 θ₀) := by
    simpa [max_eq_left hle] using unifEstimator_tendsto_ae hα hθ₀ hθp hident hindep hbin hmean
  refine ⟨hcons, ?_⟩
  set p := unifPublicProb θp α θ₀
  have hp_ioo := unifPublicProb_mem_Ioo hα hθ₀ hθp
  have hσ2_pos : 0 < p * (1 - p) := mul_pos hp_ioo.1 (sub_pos.mpr hp_ioo.2)
  set σ := √(p * (1 - p))
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hσ2_pos
  have hσ_sq : σ ^ 2 = p * (1 - p) := Real.sq_sqrt hσ2_pos.le
  let Y : ℕ → Ω → ℝ := fun i ω ↦ (Z i ω - p) / σ
  have hZ0_int : Integrable (Z 0) P := integrable_of_binary (hident 0).aemeasurable_fst hbin
  have hY_ident : ∀ i, IdentDistrib (Y i) (Y 0) P P := fun i ↦
    (hident i).comp (u := fun x : ℝ ↦ (x - p) / σ) (by fun_prop)
  have hY_indep : iIndepFun Y P := hindep.comp (fun _ x ↦ (x - p) / σ) (fun _ ↦ by fun_prop)
  have hY0_mean : ∫ ω, Y 0 ω ∂P = 0 := by
    dsimp only [Y]
    rw [integral_div, integral_sub hZ0_int (integrable_const p), hmean, integral_const,
      probReal_univ, smul_eq_mul, one_mul, sub_self, zero_div]
  have hY0_sq : ∫ ω, Y 0 ω ^ 2 ∂P = 1 := by
    have hsq_ae : (fun ω ↦ Y 0 ω ^ 2) =ᵐ[P] fun ω ↦ ((1 - 2 * p) * Z 0 ω + p ^ 2) / σ ^ 2 := by
      filter_upwards [hbin] with ω hω
      dsimp only [Y]; rw [div_pow]; rcases hω with h | h <;> rw [h] <;> ring
    rw [integral_congr_ae hsq_ae, integral_div,
      integral_add (hZ0_int.const_mul _) (integrable_const _), integral_const_mul, hmean,
      integral_const, probReal_univ, smul_eq_mul, one_mul, hσ_sq,
      show (1 - 2 * p) * p + p ^ 2 = p * (1 - p) by ring, div_self hσ2_pos.ne']
  set A : ℝ := -θ₀ * (1 + Real.exp α) * σ
  let c : ℕ → ℕ → ℝ := fun n _ ↦ if n = 0 then 0 else A / √(n : ℝ)
  let v_num : ℝ≥0 := ⟨A ^ 2, sq_nonneg A⟩
  have hc_sq : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, c n j ^ 2) atTop (𝓝 (v_num : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    change A ^ 2 = _
    simp only [c, hn0, ↓reduceIte, Finset.sum_const, Finset.card_range, nsmul_eq_mul, div_pow,
      Real.sq_sqrt hn_pos.le]
    field_simp [hn_pos.ne']
  have hc_max : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ j < n, |c n j| ≤ ε := by
    intro ε hε
    have htend : Tendsto (fun n : ℕ ↦ |A| / √(n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    filter_upwards [(tendsto_order.mp htend).2 ε hε, eventually_ge_atTop 1] with n hn hn1 j _
    have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn1
    simp only [c, hn0, ↓reduceIte, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact hn.le
  let X_num : ℕ → Ω → ℝ := fun n ω ↦ ∑ j ∈ Finset.range n, c n j * Y j ω
  have hclt_num : TendstoInDistribution X_num atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 v_num) :=
    ProbabilityTheory.tendstoInDistribution_sum_mul_of_identDistrib hY0_mean hY0_sq hY_indep
      hY_ident hc_sq hc_max (HasLaw.id (μ := gaussianReal 0 v_num))
  let s : ℕ → Ω → ℝ := fun n ω ↦ (1 + Real.exp α) * sampleMean Z n ω - 1
  set d : ℝ := (Real.exp α - 1) * (θp / θ₀)
  have hexp : 1 < Real.exp α := Real.one_lt_exp_iff.mpr hα
  have hd_pos : 0 < d := mul_pos (by linarith) (div_pos hθp hθ₀)
  have hp_den : (1 + Real.exp α) * p - 1 = d := by
    have hden_pos : (1 + Real.exp α : ℝ) ≠ 0 := by linarith
    dsimp only [p, d]; rw [unifPublicProb_apply, min_eq_left ((div_le_one hθ₀).mpr hle)]
    field_simp [hden_pos]; ring
  have hs_meas : ∀ n, AEMeasurable (s n) P := fun n ↦
    ((((Finset.aemeasurable_sum (Finset.range n) fun i _ ↦ (hident i).aemeasurable_fst).congr
      (.of_forall fun ω ↦ Finset.sum_apply ω _ _)).const_mul (n : ℝ)⁻¹).const_mul
      (1 + Real.exp α)).sub aemeasurable_const
  have hs_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ s n ω) atTop (𝓝 d) := by
    have hslln := ProbabilityTheory.strong_law_ae Z hZ0_int (fun _ _ h ↦ hindep.indepFun h) hident
    rw [hmean] at hslln
    filter_upwards [hslln] with ω hω
    have hmean_tend : Tendsto (fun n ↦ sampleMean Z n ω) atTop (𝓝 p) := by
      simpa [sampleMean_apply, smul_eq_mul] using hω
    have hs_t := ((tendsto_const_nhds (x := 1 + Real.exp α)).mul hmean_tend).sub
      (tendsto_const_nhds (x := 1))
    rwa [hp_den] at hs_t
  have hs_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real { ω | ε ≤ |s n ω - d| }) atTop (𝓝 0) :=
    fun ε hε ↦ tendsto_measureReal_abs_sub_ge_of_tendsto_ae hs_meas hs_ae hε
  have hdiv : TendstoInDistribution (fun n ω ↦ X_num n ω / s n ω) atTop (fun y : ℝ ↦ y / d)
      (fun _ ↦ P) (gaussianReal 0 v_num) :=
    hclt_num.div_of_tendsto_measure_abs_sub_ge hd_pos.ne' hs_meas hs_prob
  have hvar_eq : v_num / NNReal.mk (d ^ 2) (sq_nonneg d) =
      ⟨unifAsympVar θ₀ θp α, unifAsympVar_nonneg hα hθp hle⟩ := by
    apply NNReal.eq; change A ^ 2 / d ^ 2 = unifAsympVar θ₀ θp α
    have hden_pos : (1 + Real.exp α : ℝ) ≠ 0 := by linarith
    have hsub_ne : (Real.exp α - 1 : ℝ) ≠ 0 := by linarith
    have h1mp : 1 - p = (Real.exp α - (Real.exp α - 1) * (θp / θ₀)) / (1 + Real.exp α) := by
      dsimp only [p]; rw [unifPublicProb_apply, min_eq_left ((div_le_one hθ₀).mpr hle)]
      field_simp [hden_pos]; ring
    have hp_eq : p = (1 + (Real.exp α - 1) * (θp / θ₀)) / (1 + Real.exp α) := by
      dsimp only [p]; rw [unifPublicProb_apply, min_eq_left ((div_le_one hθ₀).mpr hle)]
    have hA2 : A ^ 2 = θ₀ ^ 2 * (1 + Real.exp α) ^ 2 * (p * (1 - p)) := by
      dsimp only [A]; rw [mul_pow, mul_pow, hσ_sq]; ring
    rw [hA2, h1mp, hp_eq, unifAsympVar_def]; dsimp only [d]
    field_simp [hden_pos, hsub_ne, hθp.ne', hθ₀.ne']
  have hlaw_div : HasLaw (fun y : ℝ ↦ y / d)
      (gaussianReal 0 ⟨unifAsympVar θ₀ θp α, unifAsympVar_nonneg hα hθp hle⟩)
      (gaussianReal 0 v_num) :=
    congrArg₂ gaussianReal (zero_div d) hvar_eq ▸
      ProbabilityTheory.gaussianReal_div_const (HasLaw.id (μ := gaussianReal 0 v_num)) d
  let T : ℕ → Ω → ℝ := fun n ω ↦ √(n : ℝ) * (unifEstimator θp α Z n ω - θ₀)
  have hT_meas : ∀ n, AEMeasurable (T n) P := fun n ↦
    ((aemeasurable_const.div (hs_meas n)).sub aemeasurable_const).const_mul (√(n : ℝ))
  have hT_eq_of_ne : ∀ (n : ℕ) (ω : Ω), s n ω ≠ 0 → X_num n ω / s n ω = T n ω := by
    intro n ω hsne
    by_cases hn0 : n = 0
    · subst hn0; simp [X_num, T, c]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hX_eq : X_num n ω = -θ₀ * (1 + Real.exp α) * √(n : ℝ) * (sampleMean Z n ω - p) := by
        dsimp only [X_num, c, Y, sampleMean]
        simp only [hn0, ↓reduceIte]
        rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]
        dsimp only [A]
        field_simp [hσ_pos.ne', hsqrt_pos.ne', hn_pos.ne']
        rw [Real.sq_sqrt hn_pos.le]
      have hθp_eq : θp * (Real.exp α - 1) = θ₀ * ((1 + Real.exp α) * p - 1) := by
        rw [hp_den]; dsimp only [d]; field_simp [hθ₀.ne']
      rw [hX_eq]
      dsimp only [T, unifEstimator]
      change (-θ₀ * (1 + Real.exp α) * √(n : ℝ) * (sampleMean Z n ω - p)) / s n ω =
        √(n : ℝ) * (θp * (Real.exp α - 1) / s n ω - θ₀)
      rw [hθp_eq]; field_simp [hsne]; dsimp only [s]; ring
  have hT_dist : TendstoInDistribution T atTop (fun y : ℝ ↦ y / d)
      (fun _ ↦ P) (gaussianReal 0 v_num) := by
    refine MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge hdiv hT_meas fun ε hε ↦ ?_
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_)
      (hs_prob (d / 2) (half_pos hd_pos))
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_cases hs0 : s n ω = 0
    · rw [hs0, zero_sub, abs_neg, abs_of_pos hd_pos]; linarith
    · exfalso; rw [hT_eq_of_ne n ω hs0, dist_self] at hω; exact not_le_of_gt hε hω
  refine ⟨hT_dist.forall_aemeasurable, hW.aemeasurable, ?_⟩
  have hlim_eq :
      (⟨(gaussianReal 0 v_num).map (fun y : ℝ ↦ y / d), inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨P'.map W, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (hlaw_div.map_eq.trans hW.map_eq.symm)
  exact hlim_eq ▸ hT_dist.tendsto

/-- **Remark (L1779–1783)**: as `α → 0⁺`, `unifAsympVar θ₀ θp α ~ θ₀^4 / (α^2 θp^2)`. -/
theorem unifAsympVar_small_alpha_asymp {θ₀ θp : ℝ} (hθp : 0 < θp) (hle : θp ≤ θ₀) :
    Tendsto (fun α : ℝ ↦ unifAsympVar θ₀ θp α / (θ₀ ^ 4 / (α ^ 2 * θp ^ 2)))
      (𝓝[>] 0) (𝓝 1) := by
  have hθ₀ : 0 < θ₀ := lt_of_lt_of_le hθp hle
  have hexp_slope : Tendsto (fun α : ℝ ↦ (Real.exp α - 1) / α) (𝓝[>] 0) (𝓝 1) := by
    have h2 : Tendsto (fun α : ℝ ↦ (Real.exp α - 1) / α) (𝓝[≠] 0) (𝓝 1) := by
      simpa [Real.exp_zero, smul_eq_mul, inv_mul_eq_div] using
        hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_exp 0)
    exact h2.mono_left (nhdsWithin_mono 0 fun α hα ↦ ne_of_gt hα)
  have hinv_slope : Tendsto (fun α : ℝ ↦ α / (Real.exp α - 1)) (𝓝[>] 0) (𝓝 1) := by
    simpa [inv_div] using hexp_slope.inv₀ one_ne_zero
  have he : Tendsto Real.exp (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa [Real.exp_zero] using
      (Real.continuous_exp.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hfac1 : Tendsto (fun α : ℝ ↦ 1 + (Real.exp α - 1) * (θp / θ₀)) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((he.sub (tendsto_const_nhds (x := (1 : ℝ)))).mul (tendsto_const_nhds (x := θp / θ₀)))
  have hfac2 : Tendsto (fun α : ℝ ↦ Real.exp α - (Real.exp α - 1) * (θp / θ₀)) (𝓝[>] 0) (𝓝 1) := by
    simpa using he.sub
      ((he.sub (tendsto_const_nhds (x := (1 : ℝ)))).mul (tendsto_const_nhds (x := θp / θ₀)))
  have hprod : Tendsto (fun α : ℝ ↦ (α / (Real.exp α - 1)) ^ 2 *
      (1 + (Real.exp α - 1) * (θp / θ₀)) * (Real.exp α - (Real.exp α - 1) * (θp / θ₀)))
      (𝓝[>] 0) (𝓝 1) := by
    simpa using ((hinv_slope.pow 2).mul hfac1).mul hfac2
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α hα
  have hsub_ne : Real.exp α - 1 ≠ 0 := ne_of_gt (sub_pos.mpr (Real.one_lt_exp_iff.mpr hα))
  rw [unifAsympVar_def]; field_simp [hθ₀.ne', hθp.ne', ne_of_gt hα, hsub_ne]

/-- **Remark (L1784–1788)**: at `θp = θ₀`, `unifAsympVar θ₀ θ₀ α ~ θ₀^2 / α^2` as `α → 0⁺`,
matching the inverse of the Proposition 4 Fisher information upper bound `α^2 / θ₀^2`. -/
theorem unifAsympVar_self_small_alpha_asymp {θ₀ : ℝ} (hθ₀ : 0 < θ₀) :
    Tendsto (fun α : ℝ ↦ unifAsympVar θ₀ θ₀ α / (θ₀ ^ 2 / α ^ 2)) (𝓝[>] 0) (𝓝 1) := by
  refine (unifAsympVar_small_alpha_asymp hθ₀ le_rfl).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α hα
  field_simp [hθ₀.ne', ne_of_gt hα]

end UniformEstimator

/-! ### 4. Active Non-Vacuity Witnesses -/

section NonVacuity

private lemma measurableSet_lt_one :
    MeasurableSet { x : EuclideanSpace ℝ (Fin 1) | x 0 < 1 } :=
  (isOpen_lt (EuclideanSpace.proj (0 : Fin 1)).continuous continuous_const).measurableSet

/-- Active non-vacuity witness for both Proposition 4 (`uniform_extremal_dqm_and_fisher_bound`)
and Section 5.2 (`unifEstimator_clt`):
1. For `α = 1`, the two-point extremal sub-probability measure
   `μ = (1 + e)⁻¹ (δ_{r₁} + δ_{r₂})` supported on the threshold indicators `r₁, r₂ ∈ ℰ`
   (`0 < μ.real Set.univ < 1`) satisfies all hypotheses of Proposition 4;
2. For `α = 1`, `θ₀ = 2`, `θp = 1`, the i.i.d. Bernoulli sequence on `ℕ → ℝ` with parameter
   `unifPublicProb 1 1 2` satisfies all hypotheses of `unifEstimator_clt`. -/
theorem exists_uniform_application_witness :
    (∃ (μ : Measure (closedBallSet unifDomain 1)),
      IsFiniteMeasure μ ∧ 0 < μ.real Set.univ ∧ μ.real Set.univ < 1 ∧
      (∀ᵐ r ∂μ, r.1 ∈ extremalSet unifDomain 1) ∧
      extremalContNormalized unifDomain 1 μ ∧
      (∀ᵐ θ₀ ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        (∃ u, HasScoreAt (fun θ ↦ extremalContKernel unifDomain 1 μ ∘ₘ unifLaw θ) θ₀ u) ∧
        (fisherInfo (fun θ ↦ extremalContKernel unifDomain 1 μ ∘ₘ unifLaw θ) θ₀).toReal ≤
          (Real.exp 1 - 1) ^ 2 / θ₀ ^ 2)) ∧
    (∃ (P : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P) (Z : ℕ → (ℕ → ℝ) → ℝ),
      (∀ i, IdentDistrib (Z i) (Z 0) P P) ∧ iIndepFun Z P ∧
      (∀ᵐ ω ∂P, Z 0 ω = 0 ∨ Z 0 ω = 1) ∧ (∫ ω, Z 0 ω ∂P = unifPublicProb 1 1 2) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ unifEstimator 1 1 Z n ω) atTop (𝓝 2)) ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (unifEstimator 1 1 Z n ω - 2))
        atTop (id : ℝ → ℝ) (fun _ ↦ P)
        (gaussianReal 0 (NNReal.mk (unifAsympVar 2 1 1)
          (unifAsympVar_nonneg one_pos one_pos one_le_two)))) := by
  refine ⟨?_, ?_⟩
  · let f₁ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ if x 0 < 1 then Real.exp 1 else 1
    let f₂ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ if x 0 < 1 then 1 else Real.exp 1
    have hexp : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have hmem : ∀ f : EuclideanSpace ℝ (Fin 1) → ℝ,
        (f = f₁ ∨ f = f₂) → MemLp f ∞ (domainMeasure unifDomain) := by
      rintro f (rfl | rfl) <;> exact memLp_top_of_bound (Measurable.ite measurableSet_lt_one
        measurable_const measurable_const).aestronglyMeasurable (Real.exp 1)
        (.of_forall fun x ↦ by dsimp only [f₁, f₂]; split_ifs <;> simp [hexp])
    have hf₁_mem := hmem f₁ (.inl rfl); have hf₂_mem := hmem f₂ (.inr rfl)
    let r₁ := toLpWeakDual unifDomain (hf₁_mem.toLp f₁)
    let r₂ := toLpWeakDual unifDomain (hf₂_mem.toLp f₂)
    have hr₁_ae : (ofLpWeakDual unifDomain r₁ : _ → ℝ) =ᵐ[domainMeasure unifDomain] f₁ := by
      rw [ofLpWeakDual_toLpWeakDual]; exact hf₁_mem.coeFn_toLp
    have hr₂_ae : (ofLpWeakDual unifDomain r₂ : _ → ℝ) =ᵐ[domainMeasure unifDomain] f₂ := by
      rw [ofLpWeakDual_toLpWeakDual]; exact hf₂_mem.coeFn_toLp
    have hr₁_ext : r₁ ∈ extremalSet unifDomain 1 :=
      ⟨hr₁_ae.mono fun x hx ↦ by
         rw [hx]; dsimp only [f₁]; split_ifs <;> exact ⟨by linarith, by linarith⟩,
       hr₁_ae.mono fun x hx ↦ by
         rw [hx]; dsimp only [f₁]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]⟩
    have hr₂_ext : r₂ ∈ extremalSet unifDomain 1 :=
      ⟨hr₂_ae.mono fun x hx ↦ by
         rw [hx]; dsimp only [f₂]; split_ifs <;> exact ⟨by linarith, by linarith⟩,
       hr₂_ae.mono fun x hx ↦ by
         rw [hx]; dsimp only [f₂]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]⟩
    let p₁ : closedBallSet unifDomain 1 :=
      ⟨r₁, hyperrectSet_subset_closedBallSet unifDomain zero_le_one hr₁_ext.1⟩
    let p₂ : closedBallSet unifDomain 1 :=
      ⟨r₂, hyperrectSet_subset_closedBallSet unifDomain zero_le_one hr₂_ext.1⟩
    set w : ℝ := (1 + Real.exp 1)⁻¹
    have hw_pos : 0 < w := inv_pos.mpr (by linarith [Real.exp_pos 1])
    let μ : Measure (closedBallSet unifDomain 1) :=
      ENNReal.ofReal w • Measure.dirac p₁ + ENNReal.ofReal w • Measure.dirac p₂
    have hμ_fin : IsFiniteMeasure μ := ⟨by
      simp only [μ, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _),
        mul_one]
      exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩⟩
    have hμ_real : μ.real Set.univ = 2 * w := by
      rw [measureReal_def]
      simp only [μ, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _),
        mul_one, ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hw_pos.le]; ring
    have hμ_lt1 : μ.real Set.univ < 1 := by
      rw [hμ_real]; dsimp only [w]
      have he1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
      rw [mul_inv_lt_iff₀ (by linarith)]; linarith
    have hm_ext : MeasurableSet { r : closedBallSet unifDomain 1 |
        r.1 ∈ extremalSet unifDomain 1 } :=
      (measurableSet_extremalSet unifDomain 1).preimage continuous_subtype_val.measurable
    have hsupp : ∀ᵐ r ∂μ, r.1 ∈ extremalSet unifDomain 1 :=
      MeasureTheory.ae_add_measure_iff.mpr
        ⟨Measure.ae_smul_measure ((ae_dirac_iff hm_ext).mpr hr₁_ext) _,
         Measure.ae_smul_measure ((ae_dirac_iff hm_ext).mpr hr₂_ext) _⟩
    have hnorm : extremalContNormalized unifDomain 1 μ := by
      rw [extremalContNormalized_iff]
      filter_upwards [evalOp_ae_eq_ofLpWeakDual measurableSet_unifDomain r₁,
        evalOp_ae_eq_ofLpWeakDual measurableSet_unifDomain r₂, hr₁_ae, hr₂_ae]
        with x hx1 hx2 hf1 hf2
      rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
        integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_ofReal hw_pos.le,
        smul_eq_mul, smul_eq_mul]
      change w * evalOp unifDomain r₁ x + w * evalOp unifDomain r₂ x = 1
      rw [hx1.trans hf1, hx2.trans hf2]; dsimp only [f₁, f₂, w]
      have hden : (1 + Real.exp 1 : ℝ) ≠ 0 := by linarith [Real.exp_pos 1]
      split_ifs
      · field_simp [hden]; ring
      · field_simp [hden]
    exact ⟨μ, hμ_fin, by rw [hμ_real]; positivity, hμ_lt1, hsupp, hnorm,
      uniform_extremal_dqm_and_fisher_bound zero_le_one hsupp hnorm⟩
  · set p : ℝ := unifPublicProb 1 1 2
    have hp_ioo := unifPublicProb_mem_Ioo (θp := 1) (α := 1) (θ := 2) one_pos two_pos one_pos
    let pI : unitInterval := ⟨p, ⟨hp_ioo.1.le, hp_ioo.2.le⟩⟩
    let Q : Measure ℝ := ProbabilityTheory.bernoulliMeasure (1 : ℝ) (0 : ℝ) pI
    let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ Q
    let Z : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
    have hmap : ∀ i : ℕ, P.map (Z i) = Q := fun i ↦
      Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ Q) i
    have hident : ∀ i : ℕ, IdentDistrib (Z i) (Z 0) P P := fun i ↦
      ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable, by
        rw [hmap i, hmap 0]⟩
    have hindep : iIndepFun Z P :=
      ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ Q) (X := fun _ x ↦ x)
        (fun _ ↦ measurable_id)
    have hbin_Q : ∀ᵐ x ∂Q, x = 0 ∨ x = 1 := by
      rw [ae_iff]
      exact ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_notMem pI
        ((measurableSet_singleton (0 : ℝ)).union (measurableSet_singleton 1)).compl
        (by simp) (by simp)
    have hbin : ∀ᵐ ω ∂P, Z 0 ω = 0 ∨ Z 0 ω = 1 :=
      ae_of_ae_map (hident 0).aemeasurable_fst (hmap 0 ▸ hbin_Q)
    have hmean : ∫ ω, Z 0 ω ∂P = p := by
      have h1 : ∫ ω, Z 0 ω ∂P = ∫ x, x ∂Q := by
        rw [← hmap 0]
        exact (integral_map (hident 0).aemeasurable_fst aestronglyMeasurable_id).symm
      rw [h1, ProbabilityTheory.integral_bernoulliMeasure]; simp [pI]
    let vW : ℝ≥0 := NNReal.mk (unifAsympVar 2 1 1)
      (unifAsympVar_nonneg one_pos one_pos one_le_two)
    have hclt := unifEstimator_clt (Ω' := ℝ) (P' := gaussianReal 0 vW)
      one_pos one_pos one_le_two hident hindep hbin hmean (HasLaw.id (μ := gaussianReal 0 vW))
    exact ⟨P, inferInstance, Z, hident, hindep, hbin, hmean, hclt.1, hclt.2⟩

end NonVacuity

end Papers.arxiv_2507_21769
