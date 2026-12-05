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

public import Papers.arxiv_2507_21769.ContinuousFactorization
public import Papers.arxiv_2507_21769.PolishFactorization
public import PaperLib.InformationTheory.FisherInformation.DataProcessing.MarkovKernel

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Continuous Public Density, Score, Data-Processing Inequality, and Fisher Formulas

Formalization of Subsection 4.4 from Amorino and Gloter,
*Factorization by extremal privacy mechanisms: new insights into efficiency* (`arXiv:2507.21769v2`):
induced marginal density `tildeP`, public score `contPublicScore`, weak-* continuity on
`hyperrectSet 𝒳 α` and `extremalSet 𝒳 α`, scalar and multivariate (`HasLinearScoreOpAt` /
`fisherMatrix`) Fisher information formulas, and Loewner data-processing inequalities.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- Density and score: `tildeP`, `contPublicScore`, `bind_extremalContKernel_eq_withDensity`,
  `hasScoreAt_bind_extremalContKernel`, `ae_score_bind_extremalContKernel_eq_contPublicScore`,
  `ae_score_bind_extremalContKernel_eq_posLevelSet`, `continuous_tildeP`,
  `continuousOn_contPublicScore_hyperrectSet`, `continuousOn_contPublicScore_extremalSet`.
- Scalar and multivariate Fisher information and DPI: `fisherInfo_bind_le_extremalContKernel`,
  `exists_extremalContKernel_fisherInfo_le`,
  `exists_extremalContKernel_fisherInfo_le_kernel`,
  `toReal_fisherInfo_bind_extremalContKernel_eq_integral`,
  `toReal_fisherInfo_bind_extremalContKernel_eq_posLevelSet`,
  `hasLinearScoreOpAt_bind_extremalContKernel`, `ae_score_bind_extremalContKernel_coord`,
  `fisherMatrix_bind_extremalContKernel_apply`, `posSemidef_fisherMatrix_extremalContKernel_sub`,
  `exists_extremalContKernel_fisherMatrix_sub_kernel`.

## Source correspondence

Corresponds to `FactorizationFisher.tex`:
- Subsection 4.4 (`L1299–1391`): Lemma `\ref{lem : expression tilde p et score ctn}`
  (`L1310–1342`), `\eqref{eq: fact on Fisher cont}` (`L1355–1361`), and
  `\eqref{eq : Fisher ctn general_preli}` (`L1365–1375`).
-/

public section

open Filter MeasureTheory ProbabilityTheory InformationTheory Topology
open scoped ENNReal NNReal BigOperators Topology Matrix InnerProductSpace Papers.arxiv_2507_21769

namespace Papers.arxiv_2507_21769

/-! ### 3. Induced Density, Public Score, Continuity, DPI, and Fisher Formulas -/

section ContinuousFisherFormulas

variable {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}

/-- Induced marginal density `\widetilde{p}(r) = \int_{\mathcal{X}} r(x) p(x)\,dx`
(`\eqref{eq : tilde p ctn}`). -/
noncomputable def tildeP (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) : ℝ :=
  ∫ x, ofLpWeakDual 𝒳 r x * p x ∂(domainMeasure 𝒳)

/-- Function-level definitional unfolding of `tildeP`. -/
lemma tildeP_def (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    tildeP 𝒳 p = fun r ↦ ∫ x, ofLpWeakDual 𝒳 r x * p x ∂(domainMeasure 𝒳) := by rfl

/-- Pointwise evaluation of `tildeP`. -/
@[simp]
lemma tildeP_apply (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) :
    tildeP 𝒳 p r = ∫ x, ofLpWeakDual 𝒳 r x * p x ∂(domainMeasure 𝒳) := by rfl

/-- Weak-* pairing identity: when `p ∈ L¹(domainMeasure 𝒳)`, `tildeP 𝒳 p r = r φ` for the `L¹`
class `φ` of `p`. -/
theorem tildeP_eq_weakDual_apply {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : Integrable p (domainMeasure 𝒳)) (r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) :
    tildeP 𝒳 p r = r ((memLp_one_iff_integrable.mpr hp).toLp p) := by
  rw [weakDual_apply_eq_integral, tildeP_apply]
  exact integral_congr_ae (((memLp_one_iff_integrable.mpr hp).coeFn_toLp).symm.mono fun x hx ↦ by
    dsimp only; rw [hx])

/-- `tildeP 𝒳 p` is weak-* continuous on `WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))` whenever
`Integrable p (domainMeasure 𝒳)` (`lem : expression tilde p et score ctn`, Part 3). -/
theorem continuous_tildeP {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : Integrable p (domainMeasure 𝒳)) :
    Continuous (tildeP 𝒳 p) := by
  rw [show tildeP 𝒳 p = fun r ↦ r ((memLp_one_iff_integrable.mpr hp).toLp p) from
    funext (tildeP_eq_weakDual_apply hp)]
  exact WeakDual.eval_continuous _

/-- Integral identity `tildeP 𝒳 p r = ∫ x, evalOp 𝒳 r x * p x ∂(domainMeasure 𝒳)`. -/
theorem tildeP_eq_integral_evalOp (h𝒳 : MeasurableSet 𝒳) (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) :
    tildeP 𝒳 p r = ∫ x, evalOp 𝒳 r x * p x ∂(domainMeasure 𝒳) :=
  integral_congr_ae ((evalOp_ae_eq_ofLpWeakDual h𝒳 r).symm.mono fun _ hx ↦ by dsimp only; rw [hx])

/-- On `hyperrectSet 𝒳 α`, `tildeP 𝒳 p r ∈ [1, exp α]` for any probability density `p`. -/
theorem tildeP_mem_Icc_of_mem_hyperrectSet {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp_int : Integrable p (domainMeasure 𝒳))
    (hp_nn : ∀ᵐ x ∂(domainMeasure 𝒳), 0 ≤ p x)
    (hp_one : ∫ x, p x ∂(domainMeasure 𝒳) = 1)
    {r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))} (hr : r ∈ hyperrectSet 𝒳 α) :
    1 ≤ tildeP 𝒳 p r ∧ tildeP 𝒳 p r ≤ Real.exp α := by
  have hhr := mem_hyperrectSet_iff.mp hr
  have hint : Integrable (fun x ↦ ofLpWeakDual 𝒳 r x * p x) (domainMeasure 𝒳) :=
    hp_int.bdd_mul (Lp.aestronglyMeasurable _)
      (hhr.mono fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hx.1])]; exact hx.2)
  refine ⟨?_, ?_⟩
  · calc (1 : ℝ) = ∫ x, p x ∂(domainMeasure 𝒳) := hp_one.symm
      _ ≤ ∫ x, ofLpWeakDual 𝒳 r x * p x ∂(domainMeasure 𝒳) :=
          integral_mono_ae hp_int hint (by
            filter_upwards [hhr, hp_nn] with x hrx hpx
            nlinarith [hrx.1, hpx])
  · calc ∫ x, ofLpWeakDual 𝒳 r x * p x ∂(domainMeasure 𝒳)
        ≤ ∫ x, Real.exp α * p x ∂(domainMeasure 𝒳) :=
          integral_mono_ae hint (hp_int.const_mul _) (by
            filter_upwards [hhr, hp_nn] with x hrx hpx
            exact mul_le_mul_of_nonneg_right hrx.2 hpx)
      _ = Real.exp α := by rw [integral_const_mul, hp_one, mul_one]

/-- Level-set expansion of `tildeP` on `extremalSet 𝒳 α`:
`tildeP 𝒳 p r = 1 + (exp α - 1) * ∫ x in contPosLevelSet 𝒳 r α, p x`. -/
theorem tildeP_eq_one_add_posLevelSet (h𝒳 : MeasurableSet 𝒳) {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp_int : Integrable p (domainMeasure 𝒳))
    (hp_one : ∫ x, p x ∂(domainMeasure 𝒳) = 1)
    {r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))} (hr : r ∈ extremalSet 𝒳 α) :
    tildeP 𝒳 p r =
      1 + (Real.exp α - 1) * ∫ x in contPosLevelSet 𝒳 r α, p x ∂(domainMeasure 𝒳) := by
  have hS := measurableSet_contPosLevelSet h𝒳 r α
  have hae : (fun x ↦ ofLpWeakDual 𝒳 r x * p x) =ᵐ[domainMeasure 𝒳]
      fun x ↦ p x + (Real.exp α - 1) * (contPosLevelSet 𝒳 r α).indicator p x := by
    filter_upwards [ae_eq_one_add_indicator_of_mem_extremalSet h𝒳 hr] with x hx
    rw [hx]
    by_cases hxS : x ∈ contPosLevelSet 𝒳 r α
    · simp [Set.indicator_of_mem hxS]; ring
    · simp [Set.indicator_of_notMem hxS]
  rw [tildeP_apply, integral_congr_ae hae,
    integral_add hp_int ((hp_int.indicator hS).const_mul _),
    hp_one, integral_const_mul, integral_indicator hS]

/-- Explicit continuous public score function (`\eqref{eq : score t ctn}`, L1324):
`t(r) = (∫ s(x) r(x) p(x) dx) / tildeP 𝒳 p r`. -/
noncomputable def contPublicScore (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (p s : EuclideanSpace ℝ (Fin d) → ℝ)
    (r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) : ℝ :=
  (∫ x, s x * ofLpWeakDual 𝒳 r x * p x ∂(domainMeasure 𝒳)) / tildeP 𝒳 p r

/-- Function-level definitional unfolding of `contPublicScore`. -/
lemma contPublicScore_def (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (p s : EuclideanSpace ℝ (Fin d) → ℝ) :
    contPublicScore 𝒳 p s = fun r ↦
      (∫ x, s x * ofLpWeakDual 𝒳 r x * p x ∂(domainMeasure 𝒳)) / tildeP 𝒳 p r := by rfl

/-- Pointwise evaluation of `contPublicScore`. -/
@[simp]
lemma contPublicScore_apply (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (p s : EuclideanSpace ℝ (Fin d) → ℝ)
    (r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) :
    contPublicScore 𝒳 p s r =
      (∫ x, s x * ofLpWeakDual 𝒳 r x * p x ∂(domainMeasure 𝒳)) / tildeP 𝒳 p r := by rfl

/-- Continuity of the score numerator on `WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))`. -/
lemma continuous_contPublicScore_num {p s : EuclideanSpace ℝ (Fin d) → ℝ}
    (hsp : Integrable (fun x ↦ s x * p x) (domainMeasure 𝒳)) :
    Continuous fun r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)) ↦
      ∫ x, s x * ofLpWeakDual 𝒳 r x * p x ∂(domainMeasure 𝒳) := by
  have heq : (fun r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)) ↦
      ∫ x, s x * ofLpWeakDual 𝒳 r x * p x ∂(domainMeasure 𝒳)) =
      fun r ↦ tildeP 𝒳 (fun x ↦ s x * p x) r := by
    ext r
    rw [tildeP_apply]
    exact integral_congr_ae (.of_forall fun x ↦ by ring)
  rw [heq]
  exact continuous_tildeP hsp

/-- **Lemma `lem : expression tilde p et score ctn`, Part 3 (on `C`)**:
`contPublicScore 𝒳 p s` is weak-* continuous on `hyperrectSet 𝒳 α`. -/
theorem continuousOn_contPublicScore_hyperrectSet {p s : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp_int : Integrable p (domainMeasure 𝒳))
    (hp_nn : ∀ᵐ x ∂(domainMeasure 𝒳), 0 ≤ p x)
    (hp_one : ∫ x, p x ∂(domainMeasure 𝒳) = 1)
    (hsp : Integrable (fun x ↦ s x * p x) (domainMeasure 𝒳)) :
    ContinuousOn (contPublicScore 𝒳 p s) (hyperrectSet 𝒳 α) := by
  rw [contPublicScore_def]
  exact (continuous_contPublicScore_num hsp).continuousOn.div
    (continuous_tildeP hp_int).continuousOn
    fun r hr ↦ by linarith [(tildeP_mem_Icc_of_mem_hyperrectSet hp_int hp_nn hp_one hr).1]

/-- **Lemma `lem : expression tilde p et score ctn`, Part 3 (on `ℰ`)**:
`contPublicScore 𝒳 p s` is weak-* continuous on `extremalSet 𝒳 α`. -/
theorem continuousOn_contPublicScore_extremalSet {p s : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp_int : Integrable p (domainMeasure 𝒳))
    (hp_nn : ∀ᵐ x ∂(domainMeasure 𝒳), 0 ≤ p x)
    (hp_one : ∫ x, p x ∂(domainMeasure 𝒳) = 1)
    (hsp : Integrable (fun x ↦ s x * p x) (domainMeasure 𝒳)) :
    ContinuousOn (contPublicScore 𝒳 p s) (extremalSet 𝒳 α) :=
  (continuousOn_contPublicScore_hyperrectSet hp_int hp_nn hp_one hsp).mono
    (extremalSet_subset_hyperrectSet 𝒳 α)

/-- Second form of `contPublicScore` on `extremalSet 𝒳 α` (`\eqref{eq : score t ctn}`, RHS):
when `∫ s(x) p(x) dx = 0`, `contPublicScore 𝒳 p s r = (exp α - 1) * (∫_{F⁺_r} s p) / tildeP`. -/
theorem contPublicScore_eq_posLevelSet (h𝒳 : MeasurableSet 𝒳) {p s : EuclideanSpace ℝ (Fin d) → ℝ}
    (hsp_int : Integrable (fun x ↦ s x * p x) (domainMeasure 𝒳))
    (hsp_zero : ∫ x, s x * p x ∂(domainMeasure 𝒳) = 0)
    {r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))} (hr : r ∈ extremalSet 𝒳 α) :
    contPublicScore 𝒳 p s r =
      (Real.exp α - 1) *
        (∫ x in contPosLevelSet 𝒳 r α, s x * p x ∂(domainMeasure 𝒳)) / tildeP 𝒳 p r := by
  have hS := measurableSet_contPosLevelSet h𝒳 r α
  have hae : (fun x ↦ s x * ofLpWeakDual 𝒳 r x * p x) =ᵐ[domainMeasure 𝒳]
      fun x ↦ s x * p x +
        (Real.exp α - 1) * (contPosLevelSet 𝒳 r α).indicator (fun y ↦ s y * p y) x := by
    filter_upwards [ae_eq_one_add_indicator_of_mem_extremalSet h𝒳 hr] with x hx
    rw [hx]
    by_cases hxS : x ∈ contPosLevelSet 𝒳 r α
    · simp [Set.indicator_of_mem hxS]; ring
    · simp [Set.indicator_of_notMem hxS]
  rw [contPublicScore_apply, integral_congr_ae hae,
    integral_add hsp_int ((hsp_int.indicator hS).const_mul _),
    hsp_zero, zero_add, integral_const_mul, integral_indicator hS]

private lemma integrable_density_of_withDensity_finite {Ω : Type*} [MeasurableSpace Ω]
    {ν P₀ : Measure Ω} [IsFiniteMeasure P₀] {p : Ω → ℝ}
    (hp_meas : Measurable p) (hp_nn : ∀ x, 0 ≤ p x)
    (hP₀ : P₀ = ν.withDensity (fun x ↦ ENNReal.ofReal (p x))) :
    Integrable p ν := by
  refine ⟨hp_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have heq : ∫⁻ x, ‖p x‖ₑ ∂ν = P₀ Set.univ := by
    rw [hP₀, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact lintegral_congr fun x ↦ by rw [Real.eNorm_eq_ofReal (hp_nn x)]
  rw [heq]
  exact measure_lt_top P₀ Set.univ

private lemma integral_density_eq_one_of_withDensity_prob {Ω : Type*} [MeasurableSpace Ω]
    {ν P₀ : Measure Ω} [IsProbabilityMeasure P₀] {p : Ω → ℝ}
    (hp_meas : Measurable p) (hp_nn : ∀ x, 0 ≤ p x)
    (hP₀ : P₀ = ν.withDensity (fun x ↦ ENNReal.ofReal (p x))) :
    ∫ x, p x ∂ν = 1 := by
  have hint := integrable_density_of_withDensity_finite hp_meas hp_nn hP₀
  have hof : ENNReal.ofReal (∫ x, p x ∂ν) = ENNReal.ofReal 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall hp_nn), ENNReal.ofReal_one]
    have h1 := measure_univ (μ := P₀)
    rw [hP₀, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    exact h1
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hp_nn) zero_le_one).mp hof

private lemma integral_withDensity_ofReal_eq {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) {p : Ω → ℝ} (hp_meas : Measurable p) (hp_nn : ∀ x, 0 ≤ p x)
    (f : Ω → ℝ) :
    ∫ x, f x ∂(ν.withDensity (fun x ↦ ENNReal.ofReal (p x))) = ∫ x, p x * f x ∂ν := by
  rw [integral_withDensity_eq_integral_toReal_smul hp_meas.ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (.of_forall fun x ↦ by
    dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (hp_nn x)])

/-- **Lemma `lem : expression tilde p et score ctn`, Part 1 (`\eqref{eq : tilde p ctn}`)**:
for a dominated measure `P₀ = (domainMeasure 𝒳).withDensity (ofReal ∘ p)` and a normalized
extremal measure `μ` supported on `hyperrectSet 𝒳 α`, the pushed measure
`extremalContKernel 𝒳 α μ ∘ₘ P₀` has `μ`-density `tildeP 𝒳 p`. -/
theorem bind_extremalContKernel_eq_withDensity (h𝒳 : MeasurableSet 𝒳)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {μ : Measure (closedBallSet 𝒳 α)} [IsFiniteMeasure μ] (hμ_pos : 0 < μ.real Set.univ)
    (hsupp : ∀ᵐ r ∂μ, r.1 ∈ hyperrectSet 𝒳 α) (hnorm : extremalContNormalized 𝒳 α μ)
    {P₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure P₀]
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp_meas : Measurable p) (hp_nn : ∀ x, 0 ≤ p x)
    (hP₀ : P₀ = (domainMeasure 𝒳).withDensity (fun x ↦ ENNReal.ofReal (p x))) :
    extremalContKernel 𝒳 α μ ∘ₘ P₀ =
      μ.withDensity (fun r ↦ ENNReal.ofReal (tildeP 𝒳 p r.1)) := by
  rw [bind_eq_withDensity_integral (extremalContKernel 𝒳 α μ)
    (measurable_uncurry_extremalContDensity h𝒳 μ)
    (extremalContDensity_nonneg 𝒳 α μ)
    (extremalContKernel_apply_eq_withDensity h𝒳 hμ_pos)]
  have hgood := ae_mem_extremalContGoodSet_of_normalized h𝒳 hsupp hnorm
  have hP₀_ac : P₀ ≪ domainMeasure 𝒳 := hP₀ ▸ withDensity_absolutelyContinuous _ _
  refine withDensity_congr_ae (hsupp.mono fun r hr ↦ ?_)
  dsimp only
  have hae_x : (fun x ↦ extremalContDensity 𝒳 α μ x r) =ᵐ[domainMeasure 𝒳]
      fun x ↦ ofLpWeakDual 𝒳 r.1 x := by
    filter_upwards [hgood, evalOp_mem_Icc_ae_of_mem_hyperrectSet h𝒳 hr,
      evalOp_ae_eq_ofLpWeakDual h𝒳 r.1] with x hxg hbd hev
    rw [extremalContDensity_def]
    simp only [hxg, ↓reduceIte]
    rw [max_eq_right (by linarith [hbd.1]), hev]
  have hint : ∫ x, extremalContDensity 𝒳 α μ x r ∂P₀ = tildeP 𝒳 p r.1 := by
    rw [integral_congr_ae (hP₀_ac.ae_le hae_x), hP₀,
      integral_withDensity_ofReal_eq (domainMeasure 𝒳) hp_meas hp_nn, tildeP_apply]
    exact integral_congr_ae (.of_forall fun x ↦ mul_comm _ _)
  rw [hint]

/-- Absolute continuity `extremalContKernel 𝒳 α μ ∘ₘ P₀ ≪ μ`. -/
theorem bind_extremalContKernel_absolutelyContinuous (h𝒳 : MeasurableSet 𝒳)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {μ : Measure (closedBallSet 𝒳 α)} [IsFiniteMeasure μ] (hμ_pos : 0 < μ.real Set.univ)
    (hsupp : ∀ᵐ r ∂μ, r.1 ∈ hyperrectSet 𝒳 α) (hnorm : extremalContNormalized 𝒳 α μ)
    {P₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure P₀]
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp_meas : Measurable p) (hp_nn : ∀ x, 0 ≤ p x)
    (hP₀ : P₀ = (domainMeasure 𝒳).withDensity (fun x ↦ ENNReal.ofReal (p x))) :
    extremalContKernel 𝒳 α μ ∘ₘ P₀ ≪ μ := by
  rw [bind_extremalContKernel_eq_withDensity h𝒳 hμ_pos hsupp hnorm hp_meas hp_nn hP₀]
  exact withDensity_absolutelyContinuous _ _

/-- Radon–Nikodym derivative of `extremalContKernel 𝒳 α μ ∘ₘ P₀` with respect to `μ` equals
`tildeP 𝒳 p` `μ`-a.e. -/
theorem toReal_rnDeriv_bind_extremalContKernel (h𝒳 : MeasurableSet 𝒳)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {μ : Measure (closedBallSet 𝒳 α)} [IsFiniteMeasure μ] (hμ_pos : 0 < μ.real Set.univ)
    (hsupp : ∀ᵐ r ∂μ, r.1 ∈ hyperrectSet 𝒳 α) (hnorm : extremalContNormalized 𝒳 α μ)
    {P₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure P₀]
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp_meas : Measurable p) (hp_nn : ∀ x, 0 ≤ p x)
    (hP₀ : P₀ = (domainMeasure 𝒳).withDensity (fun x ↦ ENNReal.ofReal (p x))) :
    (fun r ↦ ((extremalContKernel 𝒳 α μ ∘ₘ P₀).rnDeriv μ r).toReal) =ᵐ[μ]
      fun r ↦ tildeP 𝒳 p r.1 := by
  have hp_int := integrable_density_of_withDensity_finite hp_meas hp_nn hP₀
  have htm : Measurable fun r : closedBallSet 𝒳 α ↦ tildeP 𝒳 p r.1 :=
    ((continuous_tildeP hp_int).comp continuous_subtype_val).measurable
  rw [bind_extremalContKernel_eq_withDensity h𝒳 hμ_pos hsupp hnorm hp_meas hp_nn hP₀]
  filter_upwards [Measure.rnDeriv_withDensity μ htm.ennreal_ofReal, hsupp] with r hr hrC
  have hnn : 0 ≤ tildeP 𝒳 p r.1 := by
    rw [tildeP_apply]
    exact integral_nonneg_of_ae ((mem_hyperrectSet_iff.mp hrC).mono fun x hx ↦
      mul_nonneg (by linarith [hx.1]) (hp_nn x))
  rw [hr, ENNReal.toReal_ofReal hnn]

/-- **Lemma `lem : expression tilde p et score ctn`, Part 2 (DQM preservation)**:
pushing a DQM model `P` through `extremalContKernel 𝒳 α μ` yields a DQM model with score
`scoreBindOp (P θ₀) (extremalContKernel 𝒳 α μ) u`. -/
theorem hasScoreAt_bind_extremalContKernel
    {P : ℝ → Measure (EuclideanSpace ℝ (Fin d))} {θ₀ : ℝ}
    {u : Lp ℝ 2 (P θ₀)} (hP : HasScoreAt P θ₀ u) [SFinite (P θ₀)]
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (μ : Measure (closedBallSet 𝒳 α)) :
    HasScoreAt (fun t ↦ extremalContKernel 𝒳 α μ ∘ₘ P t) θ₀
      (scoreBindOp (P θ₀) (extremalContKernel 𝒳 α μ) u) :=
  hP.bind (extremalContKernel 𝒳 α μ)

/-- **Lemma `lem : expression tilde p et score ctn`, Part 2 (score formula, `μ`-a.e.)**:
any score `v` of `t ↦ extremalContKernel 𝒳 α μ ∘ₘ P t` at `θ₀` agrees `μ`-a.e. with
`contPublicScore 𝒳 p₀ s r.1`. -/
theorem ae_score_bind_extremalContKernel_eq_contPublicScore (h𝒳 : MeasurableSet 𝒳)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {μ : Measure (closedBallSet 𝒳 α)} [IsFiniteMeasure μ] (hμ_pos : 0 < μ.real Set.univ)
    (hsupp : ∀ᵐ r ∂μ, r.1 ∈ hyperrectSet 𝒳 α) (hnorm : extremalContNormalized 𝒳 α μ)
    {P : ℝ → Measure (EuclideanSpace ℝ (Fin d))} {θ₀ : ℝ}
    {u : Lp ℝ 2 (P θ₀)} (hP : HasScoreAt P θ₀ u)
    {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ} (hp₀_meas : Measurable p₀) (hp₀_nn : ∀ x, 0 ≤ p₀ x)
    (hPθ₀ : P θ₀ = (domainMeasure 𝒳).withDensity (fun x ↦ ENNReal.ofReal (p₀ x)))
    (hu : (u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[P θ₀] s)
    {v : Lp ℝ 2 (extremalContKernel 𝒳 α μ ∘ₘ P θ₀)}
    (hQ : HasScoreAt (fun t ↦ extremalContKernel 𝒳 α μ ∘ₘ P t) θ₀ v) :
    ∀ᵐ r ∂μ, v r = contPublicScore 𝒳 p₀ s r.1 := by
  have : IsProbabilityMeasure (P θ₀) := hP.isProbabilityMeasure
  have hp₀_int := integrable_density_of_withDensity_finite hp₀_meas hp₀_nn hPθ₀
  have hp₀_one := integral_density_eq_one_of_withDensity_prob hp₀_meas hp₀_nn hPθ₀
  have hP₀_ac : P θ₀ ≪ domainMeasure 𝒳 := hPθ₀ ▸ withDensity_absolutelyContinuous _ _
  have hgood := ae_mem_extremalContGoodSet_of_normalized h𝒳 hsupp hnorm
  have hmul := hP.ae_mul_score_bind_eq_integral_of_withDensity (extremalContKernel 𝒳 α μ) hQ
    (measurable_uncurry_extremalContDensity h𝒳 μ) (extremalContDensity_nonneg 𝒳 α μ)
    (extremalContKernel_apply_eq_withDensity h𝒳 hμ_pos)
  filter_upwards [hmul, hsupp] with r hr_eq hrC
  have hae_x : (fun x ↦ extremalContDensity 𝒳 α μ x r) =ᵐ[domainMeasure 𝒳]
      fun x ↦ ofLpWeakDual 𝒳 r.1 x := by
    filter_upwards [hgood, evalOp_mem_Icc_ae_of_mem_hyperrectSet h𝒳 hrC,
      evalOp_ae_eq_ofLpWeakDual h𝒳 r.1] with x hxg hbd hev
    rw [extremalContDensity_def]
    simp only [hxg, ↓reduceIte]
    rw [max_eq_right (by linarith [hbd.1]), hev]
  have hden : ∫ x, extremalContDensity 𝒳 α μ x r ∂(P θ₀) = tildeP 𝒳 p₀ r.1 := by
    rw [integral_congr_ae (hP₀_ac.ae_le hae_x), hPθ₀,
      integral_withDensity_ofReal_eq (domainMeasure 𝒳) hp₀_meas hp₀_nn, tildeP_apply]
    exact integral_congr_ae (.of_forall fun x ↦ mul_comm _ _)
  have hnum : ∫ x, u x * extremalContDensity 𝒳 α μ x r ∂(P θ₀) =
      ∫ x, s x * ofLpWeakDual 𝒳 r.1 x * p₀ x ∂(domainMeasure 𝒳) := by
    have hprod : (fun x ↦ u x * extremalContDensity 𝒳 α μ x r) =ᵐ[P θ₀]
        fun x ↦ s x * ofLpWeakDual 𝒳 r.1 x := by
      filter_upwards [hu, hP₀_ac.ae_le hae_x] with x h1 h2
      rw [h1, h2]
    rw [integral_congr_ae hprod, hPθ₀,
      integral_withDensity_ofReal_eq (domainMeasure 𝒳) hp₀_meas hp₀_nn]
    exact integral_congr_ae (.of_forall fun x ↦ by ring)
  rw [hden, hnum] at hr_eq
  have hpos : 0 < tildeP 𝒳 p₀ r.1 :=
    lt_of_lt_of_le zero_lt_one (tildeP_mem_Icc_of_mem_hyperrectSet hp₀_int (.of_forall hp₀_nn)
      hp₀_one hrC).1
  rw [contPublicScore_apply]
  exact eq_div_of_mul_eq hpos.ne' (by linarith [mul_comm (tildeP 𝒳 p₀ r.1) (v r)])

private lemma integrable_score_mul_density {P : ℝ → Measure (EuclideanSpace ℝ (Fin d))} {θ₀ : ℝ}
    {u : Lp ℝ 2 (P θ₀)} (hP : HasScoreAt P θ₀ u)
    {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ} (hp₀_meas : Measurable p₀) (hp₀_nn : ∀ x, 0 ≤ p₀ x)
    (hPθ₀ : P θ₀ = (domainMeasure 𝒳).withDensity (fun x ↦ ENNReal.ofReal (p₀ x)))
    (hu : (u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[P θ₀] s) :
    Integrable (fun x ↦ s x * p₀ x) (domainMeasure 𝒳) ∧
      ∫ x, s x * p₀ x ∂(domainMeasure 𝒳) = 0 := by
  have : IsProbabilityMeasure (P θ₀) := hP.isProbabilityMeasure
  have hu_int : Integrable s (P θ₀) := ((Lp.memLp u).integrable one_le_two).congr hu
  rw [hPθ₀, integrable_withDensity_iff hp₀_meas.ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hu_int
  have hsp_int : Integrable (fun x ↦ s x * p₀ x) (domainMeasure 𝒳) :=
    hu_int.congr (.of_forall fun x ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (hp₀_nn x), mul_comm])
  have hsp_zero : ∫ x, s x * p₀ x ∂(domainMeasure 𝒳) = 0 := by
    calc ∫ x, s x * p₀ x ∂(domainMeasure 𝒳)
        = ∫ x, p₀ x * s x ∂(domainMeasure 𝒳) := integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
      _ = ∫ x, s x ∂(P θ₀) := by
          rw [hPθ₀, integral_withDensity_ofReal_eq (domainMeasure 𝒳) hp₀_meas hp₀_nn]
      _ = ∫ x, u x ∂(P θ₀) := integral_congr_ae hu.symm
      _ = 0 := hP.integral_eq_zero
  exact ⟨hsp_int, hsp_zero⟩

/-- **Lemma `lem : expression tilde p et score ctn`, Part 2 (level-set form,
`\eqref{eq : score t ctn}`)**: for `μ` concentrated on `extremalSet 𝒳 α`, the pushed score equals
`(exp α - 1) * (∫_{F⁺_r} s(x) p₀(x) dx) / tildeP 𝒳 p₀ r.1` `μ`-a.e. -/
theorem ae_score_bind_extremalContKernel_eq_posLevelSet (h𝒳 : MeasurableSet 𝒳)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {μ : Measure (closedBallSet 𝒳 α)} [IsFiniteMeasure μ] (hμ_pos : 0 < μ.real Set.univ)
    (hsupp : ∀ᵐ r ∂μ, r.1 ∈ extremalSet 𝒳 α) (hnorm : extremalContNormalized 𝒳 α μ)
    {P : ℝ → Measure (EuclideanSpace ℝ (Fin d))} {θ₀ : ℝ}
    {u : Lp ℝ 2 (P θ₀)} (hP : HasScoreAt P θ₀ u)
    {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ} (hp₀_meas : Measurable p₀) (hp₀_nn : ∀ x, 0 ≤ p₀ x)
    (hPθ₀ : P θ₀ = (domainMeasure 𝒳).withDensity (fun x ↦ ENNReal.ofReal (p₀ x)))
    (hu : (u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[P θ₀] s)
    {v : Lp ℝ 2 (extremalContKernel 𝒳 α μ ∘ₘ P θ₀)}
    (hQ : HasScoreAt (fun t ↦ extremalContKernel 𝒳 α μ ∘ₘ P t) θ₀ v) :
    ∀ᵐ r ∂μ,
      v r = (Real.exp α - 1) *
        (∫ x in contPosLevelSet 𝒳 r.1 α, s x * p₀ x ∂(domainMeasure 𝒳)) / tildeP 𝒳 p₀ r.1 := by
  have hhyp : ∀ᵐ r ∂μ, r.1 ∈ hyperrectSet 𝒳 α :=
    hsupp.mono fun _ hr ↦ extremalSet_subset_hyperrectSet 𝒳 α hr
  obtain ⟨hsp_int, hsp_zero⟩ := integrable_score_mul_density hP hp₀_meas hp₀_nn hPθ₀ hu
  filter_upwards [ae_score_bind_extremalContKernel_eq_contPublicScore h𝒳 hμ_pos hhyp hnorm hP
    hp₀_meas hp₀_nn hPθ₀ hu hQ, hsupp] with r hvr hre
  rw [hvr, contPublicScore_eq_posLevelSet h𝒳 hsp_int hsp_zero hre]

private lemma inner_eq_rec_measure {Ω : Type*} [MeasurableSpace Ω] {μ₁ μ₂ : Measure Ω}
    (h : μ₁ = μ₂) (w₁ w₂ : Lp ℝ 2 μ₁) : ⟪h ▸ w₁, h ▸ w₂⟫_ℝ = ⟪w₁, w₂⟫_ℝ := by
  subst h; rfl

/-- Data-processing inequality (`\eqref{eq: fact on Fisher cont}`, L1351–1357):
whenever `κ_q ∘ₘ P t = κ₂ ∘ₘ (extremalContKernel 𝒳 α μ ∘ₘ P t)` near `θ₀`,
`fisherInfo (κ_q ∘ₘ P ·) θ₀ ≤ fisherInfo (extremalContKernel 𝒳 α μ ∘ₘ P ·) θ₀`. -/
theorem fisherInfo_bind_le_extremalContKernel {𝒵 : Type*} [MeasurableSpace 𝒵]
    {P : ℝ → Measure (EuclideanSpace ℝ (Fin d))} {θ₀ : ℝ}
    {u : Lp ℝ 2 (P θ₀)} (hP : HasScoreAt P θ₀ u)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (μ : Measure (closedBallSet 𝒳 α))
    (κ_q : Kernel (EuclideanSpace ℝ (Fin d)) 𝒵)
    (κ₂ : Kernel (closedBallSet 𝒳 α) 𝒵) [IsMarkovKernel κ₂]
    (hcomp : (fun t ↦ κ_q ∘ₘ P t) =ᶠ[𝓝 θ₀]
      fun t ↦ κ₂ ∘ₘ (extremalContKernel 𝒳 α μ ∘ₘ P t)) :
    fisherInfo (fun t ↦ κ_q ∘ₘ P t) θ₀ ≤
      fisherInfo (fun t ↦ extremalContKernel 𝒳 α μ ∘ₘ P t) θ₀ := by
  have : IsProbabilityMeasure (P θ₀) := hP.isProbabilityMeasure
  have hQ₁ := hP.bind (extremalContKernel 𝒳 α μ)
  have hQ₂ := hQ₁.bind κ₂
  rw [fisherInfo_congr_nhds hcomp]
  exact hQ₁.fisherInfo_comp_le hQ₂

/-- Combined factorization + DPI (`prop : factor ctn` + `\eqref{eq: fact on Fisher cont}`):
every continuous `α`-LDP mechanism `q` on a nonempty open domain `𝒳 ⊆ ℝ^d` has Fisher information
bounded above by some extremal mechanism `extremalContKernel 𝒳 α μ` with `μ` concentrated on
`extremalSet 𝒳 α`, normalized, and `exp (-α) ≤ μ.real Set.univ ≤ 1`. -/
theorem exists_extremalContKernel_fisherInfo_le {𝒵 : Type*} [Countable 𝒵]
    [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    (h𝒳_open : IsOpen 𝒳) (h𝒳_ne : 𝒳.Nonempty)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {q : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} (hq : IsContAlphaLDP 𝒳 q α) (z₀ : 𝒵)
    {P : ℝ → Measure (EuclideanSpace ℝ (Fin d))} {θ₀ : ℝ}
    {u : Lp ℝ 2 (P θ₀)} (hP : HasScoreAt P θ₀ u)
    (hP_ac : ∀ᶠ t in 𝓝 θ₀, P t ≪ domainMeasure 𝒳) :
    ∃ μ : Measure (closedBallSet 𝒳 α),
      IsFiniteMeasure μ ∧
      μ { r : closedBallSet 𝒳 α | r.1 ∉ extremalSet 𝒳 α } = 0 ∧
      extremalContNormalized 𝒳 α μ ∧
      Real.exp (-α) ≤ μ.real Set.univ ∧ μ.real Set.univ ≤ 1 ∧
      fisherInfo (fun t ↦ countableKernel q z₀ ∘ₘ P t) θ₀ ≤
        fisherInfo (fun t ↦ extremalContKernel 𝒳 α μ ∘ₘ P t) θ₀ := by
  obtain ⟨μ, q₂, hfin, hext, hnorm, hlo, hhi, -, -, -, -, -, hbind⟩ :=
    continuous_factorization h𝒳_open h𝒳_ne hq
  refine ⟨μ, hfin, hext, hnorm, hlo, hhi, ?_⟩
  exact fisherInfo_bind_le_extremalContKernel hP μ (countableKernel q z₀) (countableKernel q₂ z₀)
    (hP_ac.mono fun t ht ↦ hbind z₀ (P t) ht)

/-- Combined factorization + scalar Fisher DPI (`prop : factor ctn` +
`\eqref{eq: fact on Fisher cont}`) for a general `α`-LDP Markov kernel `Q` into a standard Borel
space `𝒵`. -/
theorem exists_extremalContKernel_fisherInfo_le_kernel {𝒵 : Type*}
    [MeasurableSpace 𝒵] [StandardBorelSpace 𝒵]
    (h𝒳_open : IsOpen 𝒳) (h𝒳_ne : 𝒳.Nonempty)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) 𝒵} (hQ : IsAlphaLDPKernel 𝒳 Q α)
    {P : ℝ → Measure (EuclideanSpace ℝ (Fin d))} {θ₀ : ℝ}
    {u : Lp ℝ 2 (P θ₀)} (hP : HasScoreAt P θ₀ u)
    (hP_ac : ∀ᶠ t in 𝓝 θ₀, P t ≪ domainMeasure 𝒳) :
    ∃ μ : Measure (closedBallSet 𝒳 α),
      IsFiniteMeasure μ ∧
      μ { r : closedBallSet 𝒳 α | r.1 ∉ extremalSet 𝒳 α } = 0 ∧
      extremalContNormalized 𝒳 α μ ∧
      Real.exp (-α) ≤ μ.real Set.univ ∧ μ.real Set.univ ≤ 1 ∧
      fisherInfo (fun t ↦ Q ∘ₘ P t) θ₀ ≤
        fisherInfo (fun t ↦ extremalContKernel 𝒳 α μ ∘ₘ P t) θ₀ := by
  obtain ⟨μ, κ₂, hfin, hκ₂, hext, hnorm, hlo, hhi, -, hbind⟩ :=
    continuous_factorization_kernel h𝒳_open h𝒳_ne hQ
  refine ⟨μ, hfin, hext, hnorm, hlo, hhi, ?_⟩
  exact fisherInfo_bind_le_extremalContKernel hP μ Q κ₂ (hP_ac.mono fun t ht ↦ hbind (P t) ht)

/-- Intermediate scalar Fisher representation (`L1360–1364`):
`(fisherInfo (extremalContKernel 𝒳 α μ ∘ₘ P ·) θ₀).toReal =
  ∫ r, (∫ x, s x * r(x) * p₀ x)^2 / tildeP 𝒳 p₀ r.1 ∂μ`. -/
theorem toReal_fisherInfo_bind_extremalContKernel_eq_integral (h𝒳 : MeasurableSet 𝒳)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {μ : Measure (closedBallSet 𝒳 α)} [IsFiniteMeasure μ] (hμ_pos : 0 < μ.real Set.univ)
    (hsupp : ∀ᵐ r ∂μ, r.1 ∈ hyperrectSet 𝒳 α) (hnorm : extremalContNormalized 𝒳 α μ)
    {P : ℝ → Measure (EuclideanSpace ℝ (Fin d))} {θ₀ : ℝ}
    {u : Lp ℝ 2 (P θ₀)} (hP : HasScoreAt P θ₀ u)
    {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ} (hp₀_meas : Measurable p₀) (hp₀_nn : ∀ x, 0 ≤ p₀ x)
    (hPθ₀ : P θ₀ = (domainMeasure 𝒳).withDensity (fun x ↦ ENNReal.ofReal (p₀ x)))
    (hu : (u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[P θ₀] s) :
    (fisherInfo (fun t ↦ extremalContKernel 𝒳 α μ ∘ₘ P t) θ₀).toReal =
      ∫ r : closedBallSet 𝒳 α,
        (∫ x, s x * ofLpWeakDual 𝒳 r.1 x * p₀ x ∂(domainMeasure 𝒳)) ^ 2 /
          tildeP 𝒳 p₀ r.1 ∂μ := by
  have : IsProbabilityMeasure (P θ₀) := hP.isProbabilityMeasure
  have hp₀_int := integrable_density_of_withDensity_finite hp₀_meas hp₀_nn hPθ₀
  have hp₀_one := integral_density_eq_one_of_withDensity_prob hp₀_meas hp₀_nn hPθ₀
  have hQ := hP.bind (extremalContKernel 𝒳 α μ)
  have hbind := bind_extremalContKernel_eq_withDensity h𝒳 hμ_pos hsupp hnorm hp₀_meas hp₀_nn hPθ₀
  have hbind_ac : extremalContKernel 𝒳 α μ ∘ₘ P θ₀ ≪ μ :=
    hbind ▸ withDensity_absolutelyContinuous _ _
  have hv := ae_score_bind_extremalContKernel_eq_contPublicScore h𝒳 hμ_pos hsupp hnorm hP
    hp₀_meas hp₀_nn hPθ₀ hu hQ
  have hv' : ∀ᵐ r ∂(extremalContKernel 𝒳 α μ ∘ₘ P θ₀),
      (scoreBindOp (P θ₀) (extremalContKernel 𝒳 α μ) u) r = contPublicScore 𝒳 p₀ s r.1 :=
    hbind_ac hv
  have htm : Measurable fun r : closedBallSet 𝒳 α ↦ tildeP 𝒳 p₀ r.1 :=
    ((continuous_tildeP hp₀_int).comp continuous_subtype_val).measurable
  have hstep1 : ∫ r, (scoreBindOp (P θ₀) (extremalContKernel 𝒳 α μ) u) r ^ 2
      ∂(extremalContKernel 𝒳 α μ ∘ₘ P θ₀) =
      ∫ r, (contPublicScore 𝒳 p₀ s r.1) ^ 2 ∂(extremalContKernel 𝒳 α μ ∘ₘ P θ₀) :=
    integral_congr_ae (hv'.mono fun r hr ↦ by dsimp only; rw [hr])
  rw [hQ.toReal_fisherInfo_eq_integral_sq, hstep1, hbind,
    integral_withDensity_eq_integral_toReal_smul htm.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (hsupp.mono fun r hrC ↦ ?_)
  dsimp only
  have hpos : 0 < tildeP 𝒳 p₀ r.1 :=
    lt_of_lt_of_le zero_lt_one (tildeP_mem_Icc_of_mem_hyperrectSet hp₀_int (.of_forall hp₀_nn)
      hp₀_one hrC).1
  rw [smul_eq_mul, ENNReal.toReal_ofReal hpos.le, contPublicScore_apply]
  field_simp [hpos.ne']

/-- **Scalar Fisher representation (`\eqref{eq : Fisher ctn general_preli}`, L1365–1375)**:
`(fisherInfo (extremalContKernel 𝒳 α μ ∘ₘ P ·) θ₀).toReal =
  (exp α - 1)^2 * ∫ r, (∫_{F⁺_r} s x * p₀ x)^2 / tildeP 𝒳 p₀ r.1 ∂μ`. -/
theorem toReal_fisherInfo_bind_extremalContKernel_eq_posLevelSet (h𝒳 : MeasurableSet 𝒳)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {μ : Measure (closedBallSet 𝒳 α)} [IsFiniteMeasure μ] (hμ_pos : 0 < μ.real Set.univ)
    (hsupp : ∀ᵐ r ∂μ, r.1 ∈ extremalSet 𝒳 α) (hnorm : extremalContNormalized 𝒳 α μ)
    {P : ℝ → Measure (EuclideanSpace ℝ (Fin d))} {θ₀ : ℝ}
    {u : Lp ℝ 2 (P θ₀)} (hP : HasScoreAt P θ₀ u)
    {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ} (hp₀_meas : Measurable p₀) (hp₀_nn : ∀ x, 0 ≤ p₀ x)
    (hPθ₀ : P θ₀ = (domainMeasure 𝒳).withDensity (fun x ↦ ENNReal.ofReal (p₀ x)))
    (hu : (u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[P θ₀] s) :
    (fisherInfo (fun t ↦ extremalContKernel 𝒳 α μ ∘ₘ P t) θ₀).toReal =
      (Real.exp α - 1) ^ 2 *
        ∫ r : closedBallSet 𝒳 α,
          (∫ x in contPosLevelSet 𝒳 r.1 α, s x * p₀ x ∂(domainMeasure 𝒳)) ^ 2 /
            tildeP 𝒳 p₀ r.1 ∂μ := by
  have : IsProbabilityMeasure (P θ₀) := hP.isProbabilityMeasure
  have hhyp : ∀ᵐ r ∂μ, r.1 ∈ hyperrectSet 𝒳 α :=
    hsupp.mono fun _ hr ↦ extremalSet_subset_hyperrectSet 𝒳 α hr
  have hp₀_int := integrable_density_of_withDensity_finite hp₀_meas hp₀_nn hPθ₀
  have hp₀_one := integral_density_eq_one_of_withDensity_prob hp₀_meas hp₀_nn hPθ₀
  obtain ⟨hsp_int, hsp_zero⟩ := integrable_score_mul_density hP hp₀_meas hp₀_nn hPθ₀ hu
  rw [toReal_fisherInfo_bind_extremalContKernel_eq_integral h𝒳 hμ_pos hhyp hnorm hP
    hp₀_meas hp₀_nn hPθ₀ hu, ← integral_const_mul]
  refine integral_congr_ae (hsupp.mono fun r hr ↦ ?_)
  dsimp only
  have hpos : 0 < tildeP 𝒳 p₀ r.1 :=
    lt_of_lt_of_le zero_lt_one (tildeP_mem_Icc_of_mem_hyperrectSet hp₀_int (.of_forall hp₀_nn)
      hp₀_one (extremalSet_subset_hyperrectSet 𝒳 α hr)).1
  have hsc := contPublicScore_eq_posLevelSet h𝒳 hsp_int hsp_zero hr
  rw [contPublicScore_apply] at hsc
  have hnum : ∫ x, s x * ofLpWeakDual 𝒳 r.1 x * p₀ x ∂(domainMeasure 𝒳) =
      (Real.exp α - 1) * ∫ x in contPosLevelSet 𝒳 r.1 α, s x * p₀ x ∂(domainMeasure 𝒳) :=
    (div_left_inj₀ hpos.ne').mp hsc
  rw [hnum]
  ring

/-! ### 4. Multivariate Fisher Matrix Formula and Loewner DPI (`Remark L1518–1527`) -/

/-- Multivariate DQM transport through `extremalContKernel 𝒳 α μ` (`HasLinearScoreOpAt.bind`). -/
theorem hasLinearScoreOpAt_bind_extremalContKernel
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : E → Measure (EuclideanSpace ℝ (Fin d))} {θ₀ : E}
    {S : E →L[ℝ] Lp ℝ 2 (P θ₀)} (hP : HasLinearScoreOpAt P θ₀ S) [SFinite (P θ₀)]
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (μ : Measure (closedBallSet 𝒳 α)) :
    HasLinearScoreOpAt (fun η ↦ extremalContKernel 𝒳 α μ ∘ₘ P η) θ₀
      ((scoreBindOp (P θ₀) (extremalContKernel 𝒳 α μ)).comp S) :=
  hP.bind (extremalContKernel 𝒳 α μ)

private lemma dqmRemainderSq_eq_rec {Ω : Type*} [MeasurableSpace Ω] {μ₁ μ₂ Q : Measure Ω}
    (h : μ₁ = μ₂) (w : Lp ℝ 2 μ₁) (t : ℝ) :
    MeasureTheory.dqmRemainderSq μ₂ Q t (h ▸ w) = MeasureTheory.dqmRemainderSq μ₁ Q t w := by
  subst h; rfl

private lemma fisherMatrix_congr_nhds {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {P₁ P₂ : (ι → ℝ) → Measure Ω} {θ₀ : ι → ℝ}
    {S₁ : (ι → ℝ) →L[ℝ] Lp ℝ 2 (P₁ θ₀)} {S₂ : (ι → ℝ) →L[ℝ] Lp ℝ 2 (P₂ θ₀)}
    (h₁ : HasLinearScoreOpAt P₁ θ₀ S₁) (h₂ : HasLinearScoreOpAt P₂ θ₀ S₂)
    (heq : P₁ =ᶠ[𝓝 θ₀] P₂) :
    fisherMatrix S₁ = fisherMatrix S₂ := by
  have hself : P₁ θ₀ = P₂ θ₀ := heq.self_of_nhds
  have hdir_eq : ∀ v : ι → ℝ, HasDirectionalScoreAt P₁ θ₀ v (hself.symm ▸ S₂ v) := by
    intro v
    have hd2 := hasLinearScoreOpAt_iff.mp h₂ v
    have hline_ev : (fun t : ℝ ↦ P₁ (θ₀ + t • v)) =ᶠ[𝓝 (0 : ℝ)] fun t : ℝ ↦ P₂ (θ₀ + t • v) := by
      have hcont : Continuous fun t : ℝ ↦ θ₀ + t • v :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hnhds : ∀ᶠ η in 𝓝 (θ₀ + (0 : ℝ) • v), P₁ η = P₂ η := by
        rw [zero_smul, add_zero]; exact heq
      exact hcont.continuousAt.tendsto.eventually hnhds
    rw [hasDirectionalScoreAt_iff] at hd2 ⊢
    have hp2 : IsProbabilityMeasure (P₂ θ₀) := hd2.1
    have hp1 : IsProbabilityMeasure (P₁ θ₀) := hself.symm ▸ hp2
    refine ⟨hp1, ?_, ?_⟩
    · filter_upwards [hd2.2.1, hline_ev] with t ht hev
      rwa [hev]
    · refine hd2.2.2.congr' ?_
      filter_upwards [hd2.2.1.filter_mono nhdsWithin_le_nhds,
        hline_ev.filter_mono nhdsWithin_le_nhds] with t ht hev
      have : IsProbabilityMeasure (P₂ (θ₀ + t • v)) := ht
      have : IsProbabilityMeasure (P₁ (θ₀ + t • v)) := hev.symm ▸ ht
      rw [hev, dqmRemainderSq_eq_rec hself.symm]
  ext i j
  rw [fisherMatrix_apply, fisherMatrix_apply]
  have hi := (hasLinearScoreOpAt_iff.mp h₁ (Pi.single i 1)).unique (hdir_eq (Pi.single i 1))
  have hj := (hasLinearScoreOpAt_iff.mp h₁ (Pi.single j 1)).unique (hdir_eq (Pi.single j 1))
  rw [hi, hj]
  exact inner_eq_rec_measure hself.symm _ _

private lemma ae_mul_scoreBindOp_eq_integral_of_withDensity
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀] (u : Lp ℝ 2 P₀)
    (κ : Kernel Ω Ω') [IsMarkovKernel κ]
    {μ : Measure Ω'} [SFinite μ]
    {f : Ω → Ω' → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_nn : ∀ x y, 0 ≤ f x y)
    (hκ : ∀ x, κ x = μ.withDensity (fun y ↦ ENNReal.ofReal (f x y))) :
    ∀ᵐ y ∂μ,
      (∫ x, f x y ∂P₀) * (scoreBindOp P₀ κ u) y =
        ∫ x, u x * f x y ∂P₀ := by
  let pTilde : Ω' → ℝ := fun y ↦ ∫ x, f x y ∂P₀
  have hpTilde_meas : Measurable pTilde :=
    (hf_meas.stronglyMeasurable.integral_prod_left' (μ := P₀)).measurable
  have hbind : κ ∘ₘ P₀ = μ.withDensity (fun y ↦ ENNReal.ofReal (pTilde y)) :=
    bind_eq_withDensity_integral κ hf_meas hf_nn hκ
  have h_κ_real : ∀ {A : Set Ω'}, MeasurableSet A → ∀ x, (κ x).real A = ∫ y in A, f x y ∂μ :=
    fun {A} hA x ↦ by
      have hf_x : Measurable (f x) := hf_meas.comp measurable_prodMk_left
      have h1 : ∫ y in A, (1 : ℝ) ∂(κ x) = ∫ y in A, f x y ∂μ := by
        rw [← integral_indicator hA, hκ x, integral_withDensity_ofReal_eq μ hf_x (hf_nn x),
          ← integral_indicator hA]
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        by_cases hy : y ∈ A <;> simp [hy]
      rw [setIntegral_const, smul_eq_mul, mul_one] at h1
      exact h1
  have hf_int_x : ∀ x, Integrable (fun y ↦ f x y) μ := fun x ↦ by
    have hlt : ∫⁻ y, ENNReal.ofReal (f x y) ∂μ < ⊤ := by
      have h1 : ∫⁻ y, ENNReal.ofReal (f x y) ∂μ = (κ x) Set.univ := by
        rw [hκ x, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      rw [h1, measure_univ]
      exact ENNReal.one_lt_top
    exact ⟨(hf_meas.comp measurable_prodMk_left).aestronglyMeasurable, by
      refine lt_of_le_of_lt (lintegral_mono fun y ↦ ?_) hlt
      rw [Real.eNorm_eq_ofReal (hf_nn x y)]⟩
  have hF_meas : Measurable (fun p : Ω × Ω' ↦ u p.1 * f p.1 p.2) :=
    (u.1.measurable.comp measurable_fst).mul hf_meas
  have hF_prod_int : Integrable (fun p : Ω × Ω' ↦ u p.1 * f p.1 p.2) (P₀.prod μ) := by
    refine (integrable_prod_iff hF_meas.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun x ↦ (hf_int_x x).const_mul (u x),
        ((Lp.memLp u).integrable one_le_two).norm.congr (ae_of_all _ fun x ↦ ?_)⟩
    dsimp only
    rw [Real.norm_eq_abs, ← mul_one |u x|, ← probReal_univ (μ := κ x),
      h_κ_real MeasurableSet.univ x, setIntegral_univ, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by
      dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nn x y)])
  let v : Lp ℝ 2 (κ ∘ₘ P₀) := scoreBindOp P₀ κ u
  have hlhs_int : Integrable (fun y ↦ pTilde y * v y) μ := by
    have hv_int : Integrable (v : Ω' → ℝ) (μ.withDensity (fun y ↦ ENNReal.ofReal (pTilde y))) :=
      hbind ▸ (Lp.memLp v).integrable one_le_two
    rw [integrable_withDensity_iff hpTilde_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hv_int
    exact hv_int.congr (ae_of_all _ fun y ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (integral_nonneg fun x ↦ hf_nn x y), mul_comm])
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hlhs_int
    hF_prod_int.integral_prod_right fun A hA _ ↦ ?_
  have h_left : ∫ y in A, pTilde y * v y ∂μ = ∫ y in A, v y ∂(κ ∘ₘ P₀) := by
    let g : Ω' → ℝ := (v : Ω' → ℝ)
    change ∫ y in A, pTilde y * g y ∂μ = ∫ y in A, g y ∂(κ ∘ₘ P₀)
    rw [← integral_indicator hA, hbind, ← integral_indicator hA,
      integral_withDensity_ofReal_eq μ hpTilde_meas (fun y ↦ integral_nonneg fun x ↦ hf_nn x y)]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ A <;> simp [hy]
  have h_set : ∫ y in A, v y ∂(κ ∘ₘ P₀) = ∫ x, (κ x).real A * u x ∂P₀ := by
    have hmem : MemLp (A.indicator fun _ : Ω' ↦ (1 : ℝ)) 2 (κ ∘ₘ P₀) :=
      (memLp_const (1 : ℝ)).indicator hA.nullMeasurableSet
    have hadj := integral_mul_scoreBindOp P₀ κ (hmem.toLp _) u
    have h1 : ∫ y, (hmem.toLp _) y * v y ∂(κ ∘ₘ P₀) = ∫ y in A, v y ∂(κ ∘ₘ P₀) := by
      rw [← integral_indicator hA]
      refine integral_congr_ae (hmem.coeFn_toLp.mono fun y hy ↦ ?_)
      dsimp only
      rw [hy]
      by_cases hyA : y ∈ A <;> simp [hyA]
    have h2 : ∫ x, (∫ y, (hmem.toLp _) y ∂(κ x)) * u x ∂P₀ = ∫ x, (κ x).real A * u x ∂P₀ := by
      have hae_x : ∀ᵐ x ∂P₀, (hmem.toLp _ : Ω' → ℝ) =ᵐ[κ x] (A.indicator fun _ ↦ (1 : ℝ)) := by
        have hcomp : ((hmem.toLp _ : Ω' → ℝ) ∘ Prod.snd) =ᵐ[P₀ ⊗ₘ κ]
            ((A.indicator fun _ ↦ (1 : ℝ)) ∘ Prod.snd) := by
          have hmp : MeasurePreserving Prod.snd (P₀ ⊗ₘ κ) (κ ∘ₘ P₀) :=
            ⟨measurable_snd, Measure.snd_compProd P₀ κ⟩
          exact hmp.quasiMeasurePreserving.ae_eq_comp hmem.coeFn_toLp
        exact Measure.ae_ae_of_ae_compProd hcomp
      refine integral_congr_ae (hae_x.mono fun x hx ↦ ?_)
      dsimp only
      rw [integral_congr_ae hx, integral_indicator_const _ hA, smul_eq_mul, mul_one]
    exact h1.symm.trans (hadj.trans h2)
  have h_right : ∫ x, (κ x).real A * u x ∂P₀ = ∫ y in A, (∫ x, u x * f x y ∂P₀) ∂μ :=
    (integral_congr_ae (ae_of_all _ fun x ↦ by
      rw [h_κ_real hA x, mul_comm, ← integral_const_mul])).trans
      (integral_integral_swap (hF_prod_int.mono_measure
        (Measure.prod_mono le_rfl Measure.restrict_le_self)))
  exact h_left.trans (h_set.trans h_right)

private lemma ae_scoreBindOp_extremalContKernel_eq_posLevelSet (h𝒳 : MeasurableSet 𝒳)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {μ : Measure (closedBallSet 𝒳 α)} [IsFiniteMeasure μ] (hμ_pos : 0 < μ.real Set.univ)
    (hsupp : ∀ᵐ r ∂μ, r.1 ∈ extremalSet 𝒳 α) (hnorm : extremalContNormalized 𝒳 α μ)
    {P₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P₀]
    {u : Lp ℝ 2 P₀} (hu_zero : ∫ x, u x ∂P₀ = 0)
    {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ} (hp₀_meas : Measurable p₀) (hp₀_nn : ∀ x, 0 ≤ p₀ x)
    (hP₀ : P₀ = (domainMeasure 𝒳).withDensity (fun x ↦ ENNReal.ofReal (p₀ x)))
    (hu : (u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[P₀] s) :
    ∀ᵐ r ∂μ,
      (scoreBindOp P₀ (extremalContKernel 𝒳 α μ) u : closedBallSet 𝒳 α → ℝ) r =
        (Real.exp α - 1) *
          (∫ x in contPosLevelSet 𝒳 r.1 α, s x * p₀ x ∂(domainMeasure 𝒳)) /
            tildeP 𝒳 p₀ r.1 := by
  have hhyp : ∀ᵐ r ∂μ, r.1 ∈ hyperrectSet 𝒳 α :=
    hsupp.mono fun _ hr ↦ extremalSet_subset_hyperrectSet 𝒳 α hr
  have hp₀_int := integrable_density_of_withDensity_finite hp₀_meas hp₀_nn hP₀
  have hp₀_one := integral_density_eq_one_of_withDensity_prob hp₀_meas hp₀_nn hP₀
  have hP₀_ac : P₀ ≪ domainMeasure 𝒳 := hP₀ ▸ withDensity_absolutelyContinuous _ _
  have hgood := ae_mem_extremalContGoodSet_of_normalized h𝒳 hhyp hnorm
  have hmul := ae_mul_scoreBindOp_eq_integral_of_withDensity u
    (extremalContKernel 𝒳 α μ) (measurable_uncurry_extremalContDensity h𝒳 μ)
    (extremalContDensity_nonneg 𝒳 α μ) (extremalContKernel_apply_eq_withDensity h𝒳 hμ_pos)
  generalize (scoreBindOp P₀ (extremalContKernel 𝒳 α μ) u : closedBallSet 𝒳 α → ℝ) = v at hmul ⊢
  have hsp_int : Integrable (fun x ↦ s x * p₀ x) (domainMeasure 𝒳) := by
    have hu_int : Integrable s P₀ := ((Lp.memLp u).integrable one_le_two).congr hu
    rw [hP₀, integrable_withDensity_iff hp₀_meas.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hu_int
    exact hu_int.congr (.of_forall fun x ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (hp₀_nn x), mul_comm])
  have hsp_zero : ∫ x, s x * p₀ x ∂(domainMeasure 𝒳) = 0 := by
    calc ∫ x, s x * p₀ x ∂(domainMeasure 𝒳)
        = ∫ x, p₀ x * s x ∂(domainMeasure 𝒳) := integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
      _ = ∫ x, s x ∂P₀ := by
          rw [hP₀, integral_withDensity_ofReal_eq (domainMeasure 𝒳) hp₀_meas hp₀_nn]
      _ = ∫ x, u x ∂P₀ := integral_congr_ae hu.symm
      _ = 0 := hu_zero
  filter_upwards [hmul, hsupp] with r hr_eq hrE
  have hrC := extremalSet_subset_hyperrectSet 𝒳 α hrE
  have hae_x : (fun x ↦ extremalContDensity 𝒳 α μ x r) =ᵐ[domainMeasure 𝒳]
      fun x ↦ ofLpWeakDual 𝒳 r.1 x := by
    filter_upwards [hgood, evalOp_mem_Icc_ae_of_mem_hyperrectSet h𝒳 hrC,
      evalOp_ae_eq_ofLpWeakDual h𝒳 r.1] with x hxg hbd hev
    rw [extremalContDensity_def]
    simp only [hxg, ↓reduceIte]
    rw [max_eq_right (by linarith [hbd.1]), hev]
  have hden : ∫ x, extremalContDensity 𝒳 α μ x r ∂P₀ = tildeP 𝒳 p₀ r.1 := by
    rw [integral_congr_ae (hP₀_ac.ae_le hae_x), hP₀,
      integral_withDensity_ofReal_eq (domainMeasure 𝒳) hp₀_meas hp₀_nn, tildeP_apply]
    exact integral_congr_ae (.of_forall fun x ↦ mul_comm _ _)
  have hnum : ∫ x, u x * extremalContDensity 𝒳 α μ x r ∂P₀ =
      ∫ x, s x * ofLpWeakDual 𝒳 r.1 x * p₀ x ∂(domainMeasure 𝒳) := by
    have hprod : (fun x ↦ u x * extremalContDensity 𝒳 α μ x r) =ᵐ[P₀]
        fun x ↦ s x * ofLpWeakDual 𝒳 r.1 x := by
      filter_upwards [hu, hP₀_ac.ae_le hae_x] with x h1 h2
      rw [h1, h2]
    rw [integral_congr_ae hprod, hP₀,
      integral_withDensity_ofReal_eq (domainMeasure 𝒳) hp₀_meas hp₀_nn]
    exact integral_congr_ae (.of_forall fun x ↦ by ring)
  rw [hden, hnum] at hr_eq
  have hpos : 0 < tildeP 𝒳 p₀ r.1 :=
    lt_of_lt_of_le zero_lt_one (tildeP_mem_Icc_of_mem_hyperrectSet hp₀_int (.of_forall hp₀_nn)
      hp₀_one hrC).1
  have hsc := contPublicScore_eq_posLevelSet h𝒳 hsp_int hsp_zero hrE
  rw [← hsc, contPublicScore_apply]
  exact eq_div_of_mul_eq hpos.ne' (by linarith [mul_comm (tildeP 𝒳 p₀ r.1) (v r)])

/-- Coordinate score identification for a multivariate DQM model pushed through
`extremalContKernel 𝒳 α μ`. -/
theorem ae_score_bind_extremalContKernel_coord (h𝒳 : MeasurableSet 𝒳)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {μ : Measure (closedBallSet 𝒳 α)} [IsFiniteMeasure μ] (hμ_pos : 0 < μ.real Set.univ)
    (hsupp : ∀ᵐ r ∂μ, r.1 ∈ extremalSet 𝒳 α) (hnorm : extremalContNormalized 𝒳 α μ)
    {P : (ι → ℝ) → Measure (EuclideanSpace ℝ (Fin d))} {θ₀ : ι → ℝ} [IsProbabilityMeasure (P θ₀)]
    {S : (ι → ℝ) →L[ℝ] Lp ℝ 2 (P θ₀)} (hP : HasLinearScoreOpAt P θ₀ S)
    {p₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hp₀_meas : Measurable p₀) (hp₀_nn : ∀ x, 0 ≤ p₀ x)
    (hPθ₀ : P θ₀ = (domainMeasure 𝒳).withDensity (fun x ↦ ENNReal.ofReal (p₀ x)))
    {s : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hs : ∀ i : ι, (S (Pi.single i 1) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[P θ₀] s i) (i : ι) :
    ∀ᵐ r ∂μ,
      (((scoreBindOp (P θ₀) (extremalContKernel 𝒳 α μ)).comp S) (Pi.single i 1) :
        closedBallSet 𝒳 α → ℝ) r =
        (Real.exp α - 1) *
          (∫ x in contPosLevelSet 𝒳 r.1 α, s i x * p₀ x ∂(domainMeasure 𝒳)) /
            tildeP 𝒳 p₀ r.1 :=
  ae_scoreBindOp_extremalContKernel_eq_posLevelSet h𝒳 hμ_pos hsupp hnorm
    (hasLinearScoreOpAt_iff.mp hP (Pi.single i 1)).integral_eq_zero hp₀_meas hp₀_nn hPθ₀ (hs i)

/-- **Multivariate Fisher Matrix Representation (`\eqref{eq : Fisher ctn general_preli}`, Remark
L1518–1527)**: exact entrywise formula for the Fisher information matrix of
`extremalContKernel 𝒳 α μ ∘ₘ P`. -/
theorem fisherMatrix_bind_extremalContKernel_apply (h𝒳 : MeasurableSet 𝒳)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {μ : Measure (closedBallSet 𝒳 α)} [IsFiniteMeasure μ] (hμ_pos : 0 < μ.real Set.univ)
    (hsupp : ∀ᵐ r ∂μ, r.1 ∈ extremalSet 𝒳 α) (hnorm : extremalContNormalized 𝒳 α μ)
    {P : (ι → ℝ) → Measure (EuclideanSpace ℝ (Fin d))} {θ₀ : ι → ℝ} [IsProbabilityMeasure (P θ₀)]
    {S : (ι → ℝ) →L[ℝ] Lp ℝ 2 (P θ₀)} (hP : HasLinearScoreOpAt P θ₀ S)
    {p₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hp₀_meas : Measurable p₀) (hp₀_nn : ∀ x, 0 ≤ p₀ x)
    (hPθ₀ : P θ₀ = (domainMeasure 𝒳).withDensity (fun x ↦ ENNReal.ofReal (p₀ x)))
    {s : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hs : ∀ i : ι, (S (Pi.single i 1) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[P θ₀] s i)
    (i j : ι) :
    fisherMatrix ((scoreBindOp (P θ₀) (extremalContKernel 𝒳 α μ)).comp S) i j =
      (Real.exp α - 1) ^ 2 *
        ∫ r : closedBallSet 𝒳 α,
          ((∫ x in contPosLevelSet 𝒳 r.1 α, s i x * p₀ x ∂(domainMeasure 𝒳)) *
            (∫ x in contPosLevelSet 𝒳 r.1 α, s j x * p₀ x ∂(domainMeasure 𝒳))) /
            tildeP 𝒳 p₀ r.1 ∂μ := by
  have hhyp : ∀ᵐ r ∂μ, r.1 ∈ hyperrectSet 𝒳 α :=
    hsupp.mono fun _ hr ↦ extremalSet_subset_hyperrectSet 𝒳 α hr
  have hp₀_int := integrable_density_of_withDensity_finite hp₀_meas hp₀_nn hPθ₀
  have hp₀_one := integral_density_eq_one_of_withDensity_prob hp₀_meas hp₀_nn hPθ₀
  have hbind := bind_extremalContKernel_eq_withDensity h𝒳 hμ_pos hhyp hnorm hp₀_meas hp₀_nn hPθ₀
  have hbind_ac : extremalContKernel 𝒳 α μ ∘ₘ P θ₀ ≪ μ :=
    hbind ▸ withDensity_absolutelyContinuous _ _
  have htm : Measurable fun r : closedBallSet 𝒳 α ↦ tildeP 𝒳 p₀ r.1 :=
    ((continuous_tildeP hp₀_int).comp continuous_subtype_val).measurable
  have hsi : ∀ᵐ r ∂(extremalContKernel 𝒳 α μ ∘ₘ P θ₀),
      (((scoreBindOp (P θ₀) (extremalContKernel 𝒳 α μ)).comp S) (Pi.single i 1) :
        closedBallSet 𝒳 α → ℝ) r =
        (Real.exp α - 1) *
          (∫ x in contPosLevelSet 𝒳 r.1 α, s i x * p₀ x ∂(domainMeasure 𝒳)) /
            tildeP 𝒳 p₀ r.1 :=
    hbind_ac (ae_score_bind_extremalContKernel_coord h𝒳 hμ_pos hsupp hnorm hP hp₀_meas hp₀_nn
      hPθ₀ hs i)
  have hsj : ∀ᵐ r ∂(extremalContKernel 𝒳 α μ ∘ₘ P θ₀),
      (((scoreBindOp (P θ₀) (extremalContKernel 𝒳 α μ)).comp S) (Pi.single j 1) :
        closedBallSet 𝒳 α → ℝ) r =
        (Real.exp α - 1) *
          (∫ x in contPosLevelSet 𝒳 r.1 α, s j x * p₀ x ∂(domainMeasure 𝒳)) /
            tildeP 𝒳 p₀ r.1 :=
    hbind_ac (ae_score_bind_extremalContKernel_coord h𝒳 hμ_pos hsupp hnorm hP hp₀_meas hp₀_nn
      hPθ₀ hs j)
  have hstep1 : ∫ r, (((scoreBindOp (P θ₀) (extremalContKernel 𝒳 α μ)).comp S) (Pi.single i 1) :
      closedBallSet 𝒳 α → ℝ) r *
      (((scoreBindOp (P θ₀) (extremalContKernel 𝒳 α μ)).comp S) (Pi.single j 1) :
      closedBallSet 𝒳 α → ℝ) r ∂(extremalContKernel 𝒳 α μ ∘ₘ P θ₀) =
      ∫ r, ((Real.exp α - 1) *
          (∫ x in contPosLevelSet 𝒳 r.1 α, s i x * p₀ x ∂(domainMeasure 𝒳)) /
            tildeP 𝒳 p₀ r.1) *
        ((Real.exp α - 1) *
          (∫ x in contPosLevelSet 𝒳 r.1 α, s j x * p₀ x ∂(domainMeasure 𝒳)) /
            tildeP 𝒳 p₀ r.1) ∂(extremalContKernel 𝒳 α μ ∘ₘ P θ₀) := by
    refine integral_congr_ae ?_
    filter_upwards [hsi, hsj] with r hri hrj
    rw [hri, hrj]
  rw [fisherMatrix_apply_eq_integral, hstep1, hbind,
    integral_withDensity_eq_integral_toReal_smul htm.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine integral_congr_ae (hhyp.mono fun r hrC ↦ ?_)
  dsimp only
  have hpos : 0 < tildeP 𝒳 p₀ r.1 :=
    lt_of_lt_of_le zero_lt_one (tildeP_mem_Icc_of_mem_hyperrectSet hp₀_int (.of_forall hp₀_nn)
      hp₀_one hrC).1
  rw [smul_eq_mul, ENNReal.toReal_ofReal hpos.le]
  field_simp [hpos.ne']

/-- Multivariate Loewner data-processing inequality (`\eqref{eq: fact on Fisher cont}`, matrix
form): under `κ_q ∘ₘ P η = κ₂ ∘ₘ (extremalContKernel 𝒳 α μ ∘ₘ P η)` near `θ₀`,
`fisherMatrix (q^{(μ)} ∘ P) - fisherMatrix (κ_q ∘ P)` is positive semidefinite. -/
theorem posSemidef_fisherMatrix_extremalContKernel_sub {ι 𝒵 : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace 𝒵] {P : (ι → ℝ) → Measure (EuclideanSpace ℝ (Fin d))} {θ₀ : ι → ℝ}
    {S : (ι → ℝ) →L[ℝ] Lp ℝ 2 (P θ₀)} (hP : HasLinearScoreOpAt P θ₀ S)
    [IsProbabilityMeasure (P θ₀)]
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (μ : Measure (closedBallSet 𝒳 α))
    (κ_q : Kernel (EuclideanSpace ℝ (Fin d)) 𝒵) [IsMarkovKernel κ_q]
    (κ₂ : Kernel (closedBallSet 𝒳 α) 𝒵) [IsMarkovKernel κ₂]
    (hcomp : (fun η ↦ κ_q ∘ₘ P η) =ᶠ[𝓝 θ₀]
      fun η ↦ κ₂ ∘ₘ (extremalContKernel 𝒳 α μ ∘ₘ P η)) :
    (fisherMatrix ((scoreBindOp (P θ₀) (extremalContKernel 𝒳 α μ)).comp S) -
      fisherMatrix ((scoreBindOp (P θ₀) κ_q).comp S)).PosSemidef := by
  let S₁ := (scoreBindOp (P θ₀) (extremalContKernel 𝒳 α μ)).comp S
  have hQ₁ : HasLinearScoreOpAt (fun η ↦ extremalContKernel 𝒳 α μ ∘ₘ P η) θ₀ S₁ :=
    hP.bind (extremalContKernel 𝒳 α μ)
  have hQ₂ := hQ₁.bind κ₂
  have hQ := hP.bind κ_q
  rw [fisherMatrix_congr_nhds hQ hQ₂ hcomp]
  exact posSemidef_fisherMatrix_sub_scoreBindOp (extremalContKernel 𝒳 α μ ∘ₘ P θ₀) κ₂ S₁

/-- Combined factorization + multivariate Loewner Fisher DPI (`prop : factor ctn` +
`\eqref{eq: fact on Fisher cont}`) for a general `α`-LDP Markov kernel `Q` into a standard Borel
space `𝒵`. -/
theorem exists_extremalContKernel_fisherMatrix_sub_kernel {ι 𝒵 : Type*}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝒵] [StandardBorelSpace 𝒵]
    (h𝒳_open : IsOpen 𝒳) (h𝒳_ne : 𝒳.Nonempty)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) 𝒵} (hQ : IsAlphaLDPKernel 𝒳 Q α)
    {P : (ι → ℝ) → Measure (EuclideanSpace ℝ (Fin d))} {θ₀ : ι → ℝ}
    {S : (ι → ℝ) →L[ℝ] Lp ℝ 2 (P θ₀)} (hP : HasLinearScoreOpAt P θ₀ S)
    [IsProbabilityMeasure (P θ₀)]
    (hP_ac : ∀ᶠ η in 𝓝 θ₀, P η ≪ domainMeasure 𝒳) :
    ∃ μ : Measure (closedBallSet 𝒳 α),
      IsFiniteMeasure μ ∧
      μ { r : closedBallSet 𝒳 α | r.1 ∉ extremalSet 𝒳 α } = 0 ∧
      extremalContNormalized 𝒳 α μ ∧
      Real.exp (-α) ≤ μ.real Set.univ ∧ μ.real Set.univ ≤ 1 ∧
      (fisherMatrix ((scoreBindOp (P θ₀) (extremalContKernel 𝒳 α μ)).comp S) -
        fisherMatrix ((@scoreBindOp _ _ _ _ (P θ₀) _ Q hQ.1).comp S)).PosSemidef := by
  have : IsMarkovKernel Q := hQ.1
  obtain ⟨μ, κ₂, hfin, hκ₂, hext, hnorm, hlo, hhi, -, hbind⟩ :=
    continuous_factorization_kernel h𝒳_open h𝒳_ne hQ
  have : IsMarkovKernel κ₂ := hκ₂
  refine ⟨μ, hfin, hext, hnorm, hlo, hhi, ?_⟩
  exact posSemidef_fisherMatrix_extremalContKernel_sub hP μ Q κ₂
    (hP_ac.mono fun η hη ↦ hbind (P η) hη)

end ContinuousFisherFormulas

end Papers.arxiv_2507_21769
