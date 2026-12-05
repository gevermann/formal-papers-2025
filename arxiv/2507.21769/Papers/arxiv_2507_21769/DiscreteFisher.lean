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

public import Papers.arxiv_2507_21769.DiscreteFactorization
public import PaperLib.InformationTheory.FisherInformation.DataProcessing.MarkovKernel

import PaperLib.InformationTheory.FisherInformation.Score.Tensorization
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Maximal Fisher Information under Discrete Local Differential Privacy

Formalization of the discrete-domain Fisher information theory from Amorino and Gloter,
*Factorization by extremal privacy mechanisms: new insights into efficiency* (`arXiv:2507.21769v2`):

1. **Discrete public score and Fisher loss**: score transport for `discreteKernelToKernel hq ∘ₘ P`,
   explicit public score `discretePublicScore`, and exact Fisher loss decomposition.
2. **LP reformulation and preliminary bound**: level-set mass `discreteNPlus`, objective
   coefficients `discreteObjCoeff`, centered-score identities, exact extremal Fisher formula,
   strict maximizer characterization, and the unconditional upper bound valid for all `α ≥ 0`.
3. **Splitting lemma and exact LP maximum**: geometric splitting lemma
   `discrete_subcase4_splitting` and exact small-`α` solution `discrete_lp_max` of the staircase
   LP (handling zero-mass points `p₀ x = 0` via projection onto `{x | 0 < p₀ x}`).
4. **Lower bound, upper bound, and main theorem**: explicit two-output extremal binary channel
   attaining `discreteMaxInfo` for all `α ≥ 0` (without `s x ≠ 0`), sharp upper bound for small
   `α`, exact `sSup` characterization, and a concrete nontrivial parametric witness.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `discretePublicMarginal`, `discretePublicScore`, `hasScoreAt_discrete_bind`,
  `ae_score_discrete_bind`, `toReal_fisherInfo_discrete_bind`, `toReal_fisherInfo_discrete_loss`.
- `discreteNPlus`, `discreteObjCoeff`, `discreteNMax`, `discreteMaxInfo`, `nMax_mem_Ioo`,
  `sq_sum_subset_score_eq_iff`, `toReal_fisherInfo_extremal`,
  `discrete_fisher_unconditional_bound`.
- `discrete_subcase4_splitting`, `discrete_lp_max`.
- `optBinaryChannel`, `discrete_fisher_lower_bound`, `discrete_fisher_upper_bound`,
  `discrete_fisher_max_eq`, `discrete_fisher_sSup_eq`, `exists_discrete_fisher_max_witness`.
-/

public section

namespace Papers.arxiv_2507_21769

open Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal BigOperators Papers.arxiv_2507_21769

/-! ### Section 1: Discrete Public Score and Fisher Loss -/

section DiscretePublicScoreDefs

variable {𝒳 𝒵 : Type*} [Fintype 𝒳]

/-- Public marginal distribution `∑ x, p₀ x * q x z` induced by a discrete channel `q`. -/
def discretePublicMarginal (p₀ : 𝒳 → ℝ) (q : 𝒳 → 𝒵 → ℝ) (z : 𝒵) : ℝ :=
  ∑ x : 𝒳, p₀ x * q x z

/-- Definitional equality for `discretePublicMarginal`. -/
lemma discretePublicMarginal_def (p₀ : 𝒳 → ℝ) (q : 𝒳 → 𝒵 → ℝ) :
    discretePublicMarginal p₀ q = fun z ↦ ∑ x : 𝒳, p₀ x * q x z := by rfl

/-- Evaluation of `discretePublicMarginal`. -/
@[simp]
lemma discretePublicMarginal_apply (p₀ : 𝒳 → ℝ) (q : 𝒳 → 𝒵 → ℝ) (z : 𝒵) :
    discretePublicMarginal p₀ q z = ∑ x : 𝒳, p₀ x * q x z := by rfl

/-- Nonnegativity of `discretePublicMarginal`. -/
lemma discretePublicMarginal_nonneg {p₀ : 𝒳 → ℝ} (hp₀ : ∀ x, 0 ≤ p₀ x) {q : 𝒳 → 𝒵 → ℝ}
    (hq : ∀ x z, 0 ≤ q x z) (z : 𝒵) : 0 ≤ discretePublicMarginal p₀ q z :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp₀ x) (hq x z)

/-- Discrete public score `(∑ x, s x * q x z * p₀ x) / discretePublicMarginal p₀ q z`,
totalized to `0` where the public marginal is nonpositive. -/
noncomputable def discretePublicScore (p₀ s : 𝒳 → ℝ) (q : 𝒳 → 𝒵 → ℝ) (z : 𝒵) : ℝ :=
  if 0 < discretePublicMarginal p₀ q z then
    (∑ x : 𝒳, s x * q x z * p₀ x) / discretePublicMarginal p₀ q z
  else 0

/-- Definitional equality for `discretePublicScore`. -/
lemma discretePublicScore_def (p₀ s : 𝒳 → ℝ) (q : 𝒳 → 𝒵 → ℝ) :
    discretePublicScore p₀ s q = fun z ↦
      if 0 < discretePublicMarginal p₀ q z then
        (∑ x : 𝒳, s x * q x z * p₀ x) / discretePublicMarginal p₀ q z
      else 0 := by rfl

/-- Evaluation of `discretePublicScore` where the public marginal is strictly positive. -/
lemma discretePublicScore_of_pos {p₀ s : 𝒳 → ℝ} {q : 𝒳 → 𝒵 → ℝ} {z : 𝒵}
    (hz : 0 < discretePublicMarginal p₀ q z) :
    discretePublicScore p₀ s q z =
      (∑ x : 𝒳, s x * q x z * p₀ x) / discretePublicMarginal p₀ q z := by
  rw [discretePublicScore_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hz h

/-- Evaluation of `discretePublicScore` where the public marginal is nonpositive. -/
lemma discretePublicScore_of_not_pos {p₀ s : 𝒳 → ℝ} {q : 𝒳 → 𝒵 → ℝ} {z : 𝒵}
    (hz : ¬ 0 < discretePublicMarginal p₀ q z) :
    discretePublicScore p₀ s q z = 0 := by
  rw [discretePublicScore_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hz

end DiscretePublicScoreDefs

section DiscretePublicScore

/-- Existence of a quadratic-mean score for the privatized discrete model
`t ↦ discreteKernelToKernel hq ∘ₘ P t`. -/
theorem hasScoreAt_discrete_bind {𝒳 𝒵 : Type*} [Finite 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] [Fintype 𝒵] [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    {P : ℝ → Measure 𝒳} {θ₀ : ℝ} [SFinite (P θ₀)]
    {u : Lp ℝ 2 (P θ₀)} (hP : HasScoreAt P θ₀ u) {q : 𝒳 → 𝒵 → ℝ}
    (hq : IsDiscreteMarkovKernel q) :
    HasScoreAt (fun t ↦ discreteKernelToKernel hq ∘ₘ P t) θ₀
      (scoreBindOp (P θ₀) (discreteKernelToKernel hq) u) :=
  hP.bind (discreteKernelToKernel hq)

/-- Existential form of `hasScoreAt_discrete_bind` without an explicit `[SFinite (P θ₀)]`
binder. -/
theorem exists_hasScoreAt_discrete_bind {𝒳 𝒵 : Type*} [Finite 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] [Fintype 𝒵] [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    {P : ℝ → Measure 𝒳} {θ₀ : ℝ} {u : Lp ℝ 2 (P θ₀)} (hP : HasScoreAt P θ₀ u) {q : 𝒳 → 𝒵 → ℝ}
    (hq : IsDiscreteMarkovKernel q) :
    ∃ v : Lp ℝ 2 (discreteKernelToKernel hq ∘ₘ P θ₀),
      HasScoreAt (fun t ↦ discreteKernelToKernel hq ∘ₘ P t) θ₀ v :=
  hP.exists_bind (discreteKernelToKernel hq)

variable {𝒳 𝒵 : Type*} [Fintype 𝒳] [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
  [Fintype 𝒵] [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]

/-- Any nonnegative PMF `p₀` with `P θ₀ = discretePMFMeasure p₀` and `HasScoreAt P θ₀ u`
is automatically a probability distribution (`IsProbDist p₀`). -/
theorem isProbDist_of_hasScoreAt {P : ℝ → Measure 𝒳} {p₀ : 𝒳 → ℝ} {θ₀ : ℝ}
    (hp₀ : ∀ x, 0 ≤ p₀ x) (hPθ₀ : P θ₀ = discretePMFMeasure p₀)
    {u : Lp ℝ 2 (P θ₀)} (hP : HasScoreAt P θ₀ u) : IsProbDist p₀ := by
  have hprob : IsProbabilityMeasure (discretePMFMeasure p₀) := hPθ₀ ▸ hP.isProbabilityMeasure
  refine isProbDist_iff.mpr ⟨hp₀, ?_⟩
  have huniv : discretePMFMeasure p₀ Set.univ = 1 := hprob.measure_univ
  rw [discretePMFMeasure_apply, tsum_fintype] at huniv
  simp only [Set.indicator_univ] at huniv
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hp₀ x, ← ENNReal.ofReal_one] at huniv
  exact (ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg fun x _ ↦ hp₀ x) zero_le_one).mp huniv

/-- Centered-score identity `∑ x, p₀ x * s x = 0` for a discrete DQM model. -/
theorem sum_mul_score_eq_zero_of_hasScoreAt {P : ℝ → Measure 𝒳} {p₀ s : 𝒳 → ℝ} {θ₀ : ℝ}
    (hp₀ : ∀ x, 0 ≤ p₀ x) (hPθ₀ : P θ₀ = discretePMFMeasure p₀)
    {u : Lp ℝ 2 (P θ₀)} (hP : HasScoreAt P θ₀ u) (hu : (u : 𝒳 → ℝ) =ᵐ[P θ₀] s) :
    ∑ x : 𝒳, p₀ x * s x = 0 := by
  calc ∑ x : 𝒳, p₀ x * s x = ∫ x, s x ∂(discretePMFMeasure p₀) :=
        (integral_discretePMFMeasure hp₀ s).symm
    _ = ∫ x, s x ∂(P θ₀) := by rw [hPθ₀]
    _ = ∫ x, u x ∂(P θ₀) := integral_congr_ae hu.symm
    _ = 0 := hP.integral_eq_zero

private lemma discretePMFMeasure_eq_count_withDensity {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : α → ℝ) :
    discretePMFMeasure p = Measure.count.withDensity (fun z ↦ ENNReal.ofReal (p z)) := by
  ext A hA
  rw [discretePMFMeasure_apply, withDensity_apply _ hA, ← lintegral_indicator hA, lintegral_count]

/-- Public score formula: any quadratic-mean score `v` of the privatized discrete model
`t ↦ discreteKernelToKernel hq ∘ₘ P t` agrees almost everywhere with `discretePublicScore p₀ s q`.
-/
theorem ae_score_discrete_bind {P : ℝ → Measure 𝒳} {p₀ s : 𝒳 → ℝ} {θ₀ : ℝ}
    (hp₀ : ∀ x, 0 ≤ p₀ x) (hPθ₀ : P θ₀ = discretePMFMeasure p₀)
    {u : Lp ℝ 2 (P θ₀)} (hP : HasScoreAt P θ₀ u) (hu : (u : 𝒳 → ℝ) =ᵐ[P θ₀] s)
    {q : 𝒳 → 𝒵 → ℝ} (hq : IsDiscreteMarkovKernel q)
    {v : Lp ℝ 2 (discreteKernelToKernel hq ∘ₘ P θ₀)}
    (hQ : HasScoreAt (fun t ↦ discreteKernelToKernel hq ∘ₘ P t) θ₀ v) :
    (v : 𝒵 → ℝ) =ᵐ[discreteKernelToKernel hq ∘ₘ P θ₀] discretePublicScore p₀ s q := by
  have hdiv := hP.ae_score_bind_eq_div_of_withDensity (discreteKernelToKernel hq) hQ
    (ν₀ := Measure.count) (q := q) (measurable_of_finite _) hq.nonneg
    (fun x ↦ discretePMFMeasure_eq_count_withDensity (q x))
  have hbind : discreteKernelToKernel hq ∘ₘ P θ₀ =
      discretePMFMeasure (discretePublicMarginal p₀ q) := by
    rw [hPθ₀, bind_discreteKernelToKernel_eq hp₀ hq]; rfl
  have hpos_ae : ∀ᵐ z ∂(discreteKernelToKernel hq ∘ₘ P θ₀),
      0 < discretePublicMarginal p₀ q z := by
    rw [ae_iff, hbind, discretePMFMeasure_apply, tsum_fintype]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases hz : z ∈ {z | ¬ 0 < discretePublicMarginal p₀ q z}
    · rw [Set.indicator_of_mem hz]; exact ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hz)
    · rw [Set.indicator_of_notMem hz]
  filter_upwards [hdiv, hpos_ae] with z hzv hzpos
  rw [hzv, discretePublicScore_of_pos hzpos]
  have hnum : ∫ x, u x * q x z ∂(P θ₀) = ∑ x : 𝒳, s x * q x z * p₀ x := by
    calc ∫ x, u x * q x z ∂(P θ₀)
        = ∫ x, s x * q x z ∂(P θ₀) := integral_congr_ae (hu.mono fun x hx ↦ by dsimp; rw [hx])
      _ = ∑ x : 𝒳, p₀ x * (s x * q x z) := by rw [hPθ₀]; exact integral_discretePMFMeasure hp₀ _
      _ = ∑ x : 𝒳, s x * q x z * p₀ x := Finset.sum_congr rfl fun x _ ↦ by ring
  have hden : ∫ x, q x z ∂(P θ₀) = discretePublicMarginal p₀ q z := by
    rw [hPθ₀, integral_discretePMFMeasure hp₀ (fun x ↦ q x z), discretePublicMarginal_apply]
  rw [hnum, hden]

/-- Pointwise public score evaluation at every `z` with strictly positive marginal probability. -/
theorem score_discrete_bind_eq_of_pos {P : ℝ → Measure 𝒳} {p₀ s : 𝒳 → ℝ} {θ₀ : ℝ}
    (hp₀ : ∀ x, 0 ≤ p₀ x) (hPθ₀ : P θ₀ = discretePMFMeasure p₀)
    {u : Lp ℝ 2 (P θ₀)} (hP : HasScoreAt P θ₀ u) (hu : (u : 𝒳 → ℝ) =ᵐ[P θ₀] s)
    {q : 𝒳 → 𝒵 → ℝ} (hq : IsDiscreteMarkovKernel q)
    {v : Lp ℝ 2 (discreteKernelToKernel hq ∘ₘ P θ₀)}
    (hQ : HasScoreAt (fun t ↦ discreteKernelToKernel hq ∘ₘ P t) θ₀ v)
    {z : 𝒵} (hz : 0 < discretePublicMarginal p₀ q z) :
    v z = (∑ x : 𝒳, s x * q x z * p₀ x) / discretePublicMarginal p₀ q z := by
  have hae := ae_score_discrete_bind hp₀ hPθ₀ hP hu hq hQ
  have hbind : discreteKernelToKernel hq ∘ₘ P θ₀ =
      discretePMFMeasure (discretePublicMarginal p₀ q) := by
    rw [hPθ₀, bind_discreteKernelToKernel_eq hp₀ hq]; rfl
  have hmeas_pos : 0 < (discreteKernelToKernel hq ∘ₘ P θ₀) {z} := by
    rw [hbind, discretePMFMeasure_singleton]; exact ENNReal.ofReal_pos.mpr hz
  have hv_eq : v z = discretePublicScore p₀ s q z := by
    by_contra hne
    have hsub : ({z} : Set 𝒵) ⊆ {y | v y ≠ discretePublicScore p₀ s q y} := by simpa using hne
    exact hmeas_pos.ne' (nonpos_iff_eq_zero.mp ((measure_mono hsub).trans_eq (ae_iff.mp hae)))
  rw [hv_eq, discretePublicScore_of_pos hz]

/-- Exact finite-sum Fisher information formula for a discrete privatized model. -/
theorem toReal_fisherInfo_discrete_bind {P : ℝ → Measure 𝒳} {p₀ s : 𝒳 → ℝ} {θ₀ : ℝ}
    (hp₀ : ∀ x, 0 ≤ p₀ x) (hPθ₀ : P θ₀ = discretePMFMeasure p₀)
    {u : Lp ℝ 2 (P θ₀)} (hP : HasScoreAt P θ₀ u) (hu : (u : 𝒳 → ℝ) =ᵐ[P θ₀] s)
    {q : 𝒳 → 𝒵 → ℝ} (hq : IsDiscreteMarkovKernel q) :
    (fisherInfo (fun t ↦ discreteKernelToKernel hq ∘ₘ P t) θ₀).toReal =
      ∑ z : 𝒵, discretePublicMarginal p₀ q z * discretePublicScore p₀ s q z ^ 2 := by
  have : IsProbabilityMeasure (P θ₀) := hP.isProbabilityMeasure
  have hQ := hP.bind (discreteKernelToKernel hq)
  have hbind : discreteKernelToKernel hq ∘ₘ P θ₀ =
      discretePMFMeasure (discretePublicMarginal p₀ q) := by
    rw [hPθ₀, bind_discreteKernelToKernel_eq hp₀ hq]; rfl
  exact toReal_fisherInfo_discretePMFMeasure (discretePublicMarginal_nonneg hp₀ hq.nonneg)
    hbind hQ (ae_score_discrete_bind hp₀ hPθ₀ hP hu hq hQ)

/-- Discrete Fisher information loss identity:
`I(q ∘ P) = I(P) - ∑ x, ∑ z, p₀ x * q x z * (s x - discretePublicScore p₀ s q z) ^ 2`. -/
theorem toReal_fisherInfo_discrete_loss {P : ℝ → Measure 𝒳} {p₀ s : 𝒳 → ℝ} {θ₀ : ℝ}
    (hp₀ : ∀ x, 0 ≤ p₀ x) (hPθ₀ : P θ₀ = discretePMFMeasure p₀)
    {u : Lp ℝ 2 (P θ₀)} (hP : HasScoreAt P θ₀ u) (hu : (u : 𝒳 → ℝ) =ᵐ[P θ₀] s)
    {q : 𝒳 → 𝒵 → ℝ} (hq : IsDiscreteMarkovKernel q) :
    (fisherInfo (fun t ↦ discreteKernelToKernel hq ∘ₘ P t) θ₀).toReal =
      (fisherInfo P θ₀).toReal -
        ∑ x : 𝒳, ∑ z : 𝒵, p₀ x * q x z * (s x - discretePublicScore p₀ s q z) ^ 2 := by
  have : IsProbabilityMeasure (P θ₀) := hP.isProbabilityMeasure
  let κ := discreteKernelToKernel hq
  let v := scoreBindOp (P θ₀) κ u
  have hQ : HasScoreAt (fun t ↦ κ ∘ₘ P t) θ₀ v := hP.bind κ
  have hloss := hP.toReal_fisherInfo_eq_add_integral_sq_bind κ hQ
  have hv_ae := ae_score_discrete_bind hp₀ hPθ₀ hP hu hq hQ
  have hu_prod : (fun p : 𝒳 × 𝒵 ↦ u p.1) =ᵐ[P θ₀ ⊗ₘ κ] fun p ↦ s p.1 := by
    have hu' : ∀ᵐ x ∂((P θ₀ ⊗ₘ κ).map Prod.fst), u x = s x := by
      change ∀ᵐ x ∂(P θ₀ ⊗ₘ κ).fst, u x = s x; rw [Measure.fst_compProd]; exact hu
    exact ae_of_ae_map (p := fun x ↦ u x = s x) measurable_fst.aemeasurable hu'
  have hv_prod : (fun p : 𝒳 × 𝒵 ↦ v p.2) =ᵐ[P θ₀ ⊗ₘ κ]
      fun p ↦ discretePublicScore p₀ s q p.2 := by
    have hv' : ∀ᵐ z ∂((P θ₀ ⊗ₘ κ).map Prod.snd), v z = discretePublicScore p₀ s q z := by
      change ∀ᵐ z ∂(P θ₀ ⊗ₘ κ).snd, v z = discretePublicScore p₀ s q z
      rw [Measure.snd_compProd]; exact hv_ae
    exact ae_of_ae_map (p := fun z ↦ v z = discretePublicScore p₀ s q z)
      measurable_snd.aemeasurable hv'
  have hint : ∫ p : 𝒳 × 𝒵, (u p.1 - v p.2) ^ 2 ∂(P θ₀ ⊗ₘ κ) =
      ∑ x : 𝒳, ∑ z : 𝒵, p₀ x * q x z * (s x - discretePublicScore p₀ s q z) ^ 2 := by
    calc ∫ p : 𝒳 × 𝒵, (u p.1 - v p.2) ^ 2 ∂(P θ₀ ⊗ₘ κ)
        = ∫ p : 𝒳 × 𝒵, (s p.1 - discretePublicScore p₀ s q p.2) ^ 2 ∂(P θ₀ ⊗ₘ κ) :=
          integral_congr_ae (by
            filter_upwards [hu_prod, hv_prod] with p hp1 hp2
            exact congrArg (· ^ 2) (congrArg₂ (· - ·) hp1 hp2))
      _ = ∫ x : 𝒳, (∫ z : 𝒵, (s x - discretePublicScore p₀ s q z) ^ 2 ∂(κ x)) ∂(P θ₀) :=
          Measure.integral_compProd Integrable.of_finite
      _ = ∫ x : 𝒳, (∑ z : 𝒵, q x z * (s x - discretePublicScore p₀ s q z) ^ 2)
            ∂(discretePMFMeasure p₀) := by
          rw [hPθ₀]
          exact integral_congr_ae (ae_of_all _ fun x ↦ integral_discretePMFMeasure (hq.nonneg x) _)
      _ = ∑ x : 𝒳, p₀ x * ∑ z : 𝒵, q x z * (s x - discretePublicScore p₀ s q z) ^ 2 :=
          integral_discretePMFMeasure hp₀ _
      _ = ∑ x : 𝒳, ∑ z : 𝒵, p₀ x * q x z * (s x - discretePublicScore p₀ s q z) ^ 2 := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ ↦ by ring
  linarith [hloss, hint]

end DiscretePublicScore

/-! ### Section 2: LP Reformulation, Score Identities, Extremal Formula, and Unconditional Bound -/

section DiscreteLPReformulation

/-- Level-set probability mass `∑_{x ∈ staircasePosSet d β} p₀ x`. -/
noncomputable def discreteNPlus {d : ℕ} (p₀ : Fin d → ℝ) (β : Fin (2 ^ d)) : ℝ :=
  by classical exact ∑ x : Fin d, if x ∈ staircasePosSet d β then p₀ x else 0

/-- Definitional equality for `discreteNPlus`. -/
lemma discreteNPlus_def {d : ℕ} (p₀ : Fin d → ℝ) (β : Fin (2 ^ d)) :
    discreteNPlus p₀ β =
      by classical exact ∑ x : Fin d, if x ∈ staircasePosSet d β then p₀ x else 0 := by rfl

/-- `discreteNPlus p₀ β ∈ [0, 1]` whenever `IsProbDist p₀`. -/
lemma discreteNPlus_mem_Icc {d : ℕ} {p₀ : Fin d → ℝ} (hp₀ : IsProbDist p₀) (β : Fin (2 ^ d)) :
    discreteNPlus p₀ β ∈ Set.Icc 0 1 := by
  classical
  rw [discreteNPlus_def]
  exact ⟨Finset.sum_nonneg fun x _ ↦ by split_ifs <;> [exact hp₀.nonneg x; exact le_rfl],
    (Finset.sum_le_sum fun x _ ↦ by
      split_ifs <;> [exact le_rfl; exact hp₀.nonneg x]).trans_eq hp₀.sum_eq_one⟩

/-- LP objective coefficient associated with staircase column `β`. -/
noncomputable def discreteObjCoeff {d : ℕ} (p₀ s : Fin d → ℝ) (α : ℝ) (β : Fin (2 ^ d)) : ℝ :=
  by classical
  exact (∑ x : Fin d, if x ∈ staircasePosSet d β then s x * p₀ x else 0) ^ 2 /
    (1 + (Real.exp α - 1) * discreteNPlus p₀ β)

/-- Definitional equality for `discreteObjCoeff`. -/
lemma discreteObjCoeff_def {d : ℕ} (p₀ s : Fin d → ℝ) (α : ℝ) (β : Fin (2 ^ d)) :
    discreteObjCoeff p₀ s α β =
      (by classical exact (∑ x : Fin d, if x ∈ staircasePosSet d β then s x * p₀ x else 0) ^ 2) /
        (1 + (Real.exp α - 1) * discreteNPlus p₀ β) := by rfl

/-- Positive-score probability mass `∑_{0 < s x} p₀ x`. -/
noncomputable def discreteNMax {𝒳 : Type*} [Fintype 𝒳] (p₀ s : 𝒳 → ℝ) : ℝ :=
  by classical exact ∑ x : 𝒳, if 0 < s x then p₀ x else 0

/-- Definitional equality for `discreteNMax`. -/
lemma discreteNMax_def {𝒳 : Type*} [Fintype 𝒳] (p₀ s : 𝒳 → ℝ) :
    discreteNMax p₀ s = by classical exact ∑ x : 𝒳, if 0 < s x then p₀ x else 0 := by rfl

/-- `discreteNMax p₀ s ∈ [0, 1]` whenever `IsProbDist p₀`. -/
lemma discreteNMax_mem_Icc {𝒳 : Type*} [Fintype 𝒳] {p₀ : 𝒳 → ℝ} (hp₀ : IsProbDist p₀)
    (s : 𝒳 → ℝ) : discreteNMax p₀ s ∈ Set.Icc 0 1 := by
  classical
  rw [discreteNMax_def]
  exact ⟨Finset.sum_nonneg fun x _ ↦ by split_ifs <;> [exact hp₀.nonneg x; exact le_rfl],
    (Finset.sum_le_sum fun x _ ↦ by
      split_ifs <;> [exact le_rfl; exact hp₀.nonneg x]).trans_eq hp₀.sum_eq_one⟩

/-- Maximal private Fisher information expression `discreteMaxInfo p₀ s α`. -/
noncomputable def discreteMaxInfo {𝒳 : Type*} [Fintype 𝒳] (p₀ s : 𝒳 → ℝ) (α : ℝ) : ℝ :=
  ((Real.exp α - 1) ^ 2 / 4) * (∑ x : 𝒳, p₀ x * |s x|) ^ 2 /
    (((1 - discreteNMax p₀ s) + Real.exp α * discreteNMax p₀ s) *
      (discreteNMax p₀ s + (1 - discreteNMax p₀ s) * Real.exp α))

/-- Definitional equality for `discreteMaxInfo`. -/
lemma discreteMaxInfo_def {𝒳 : Type*} [Fintype 𝒳] (p₀ s : 𝒳 → ℝ) (α : ℝ) :
    discreteMaxInfo p₀ s α =
      ((Real.exp α - 1) ^ 2 / 4) * (∑ x : 𝒳, p₀ x * |s x|) ^ 2 /
        (((1 - discreteNMax p₀ s) + Real.exp α * discreteNMax p₀ s) *
          (discreteNMax p₀ s + (1 - discreteNMax p₀ s) * Real.exp α)) := by rfl

/-- Centered-score half-absolute-sum identity on `{s > 0}`. -/
theorem sum_pos_mul_eq_half_sum_abs {𝒳 : Type*} [Fintype 𝒳] {p₀ s : 𝒳 → ℝ}
    (hcent : ∑ x : 𝒳, p₀ x * s x = 0) :
    (by classical exact ∑ x : 𝒳, if 0 < s x then s x * p₀ x else 0) =
      (1 / 2) * ∑ x : 𝒳, p₀ x * |s x| := by
  classical
  have hsum : (∑ x : 𝒳, if 0 < s x then s x * p₀ x else 0) * 2 =
      ∑ x : 𝒳, p₀ x * |s x| + ∑ x : 𝒳, p₀ x * s x := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : 0 < s x
    · simp only [hx, ↓reduceIte, abs_of_pos hx]; ring
    · simp only [hx, ↓reduceIte, abs_of_nonpos (le_of_not_gt hx)]; ring
  linarith

/-- Centered-score half-absolute-sum identity on `{s ≤ 0}`. -/
theorem neg_sum_nonpos_mul_eq_half_sum_abs {𝒳 : Type*} [Fintype 𝒳] {p₀ s : 𝒳 → ℝ}
    (hcent : ∑ x : 𝒳, p₀ x * s x = 0) :
    -(by classical exact ∑ x : 𝒳, if s x ≤ 0 then s x * p₀ x else 0) =
      (1 / 2) * ∑ x : 𝒳, p₀ x * |s x| := by
  classical
  have hsum : (∑ x : 𝒳, if 0 < s x then s x * p₀ x else 0) +
      (∑ x : 𝒳, if s x ≤ 0 then s x * p₀ x else 0) = ∑ x : 𝒳, p₀ x * s x := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by
      by_cases hx : 0 < s x <;> simp [hx, not_le.mpr, le_of_not_gt, mul_comm]
  linarith [sum_pos_mul_eq_half_sum_abs hcent]

private lemma sum_neg_score_eq_half_sum_abs {𝒳 : Type*} [Fintype 𝒳] {p₀ s : 𝒳 → ℝ}
    (hcent : ∑ x : 𝒳, p₀ x * s x = 0) :
    (by classical exact ∑ x : 𝒳, if s x ≤ 0 then (-s x) * p₀ x else 0) =
      (1 / 2) * ∑ x : 𝒳, p₀ x * |s x| := by
  classical
  rw [← neg_sum_nonpos_mul_eq_half_sum_abs hcent, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring

private lemma sum_lt_zero_score_eq {𝒳 : Type*} [Fintype 𝒳] {s : 𝒳 → ℝ}
    (hs : ∀ x : 𝒳, s x ≠ 0) (f : 𝒳 → ℝ) :
    (by classical exact ∑ x : 𝒳, if s x < 0 then f x else 0) =
      by classical exact ∑ x : 𝒳, if s x ≤ 0 then f x else 0 := by
  classical
  exact Finset.sum_congr rfl fun x _ ↦ by
    simp [(le_iff_lt_or_eq.trans (or_iff_left (hs x))).symm]

private lemma staircasePosSet_symm_eq (d : ℕ) (S : Set (Fin d)) :
    staircasePosSet d ((staircaseSubsetEquiv d).symm S) = S := by
  rw [← staircaseSubsetEquiv_apply]; exact (staircaseSubsetEquiv d).apply_symm_apply S

/-- Strict positivity of `∑ x, p₀ x * |s x|` for a probability distribution `p₀` and nowhere-zero
score `s`. -/
theorem sum_abs_score_pos {𝒳 : Type*} [Fintype 𝒳] {p₀ s : 𝒳 → ℝ}
    (hp₀ : IsProbDist p₀) (hs : ∀ x : 𝒳, s x ≠ 0) :
    0 < ∑ x : 𝒳, p₀ x * |s x| := by
  have hnn : ∀ x : 𝒳, 0 ≤ p₀ x * |s x| := fun x ↦ mul_nonneg (hp₀.nonneg x) (abs_nonneg _)
  refine lt_of_le_of_ne (Finset.sum_nonneg fun x _ ↦ hnn x) (Ne.symm fun h0 ↦ ?_)
  have hp0 : ∀ x : 𝒳, p₀ x = 0 := fun x ↦
    (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hnn y).mp h0 x
      (Finset.mem_univ x))).resolve_right (abs_ne_zero.mpr (hs x))
  have h1 := hp₀.sum_eq_one; simp [hp0] at h1

/-- `discreteNMax p₀ s ∈ (0, 1)` and `Nontrivial 𝒳` whenever `IsProbDist p₀`,
`∑ x, p₀ x * s x = 0`, and `∀ x, s x ≠ 0`. -/
theorem nMax_mem_Ioo {𝒳 : Type*} [Fintype 𝒳] {p₀ s : 𝒳 → ℝ}
    (hp₀ : IsProbDist p₀) (hcent : ∑ x : 𝒳, p₀ x * s x = 0) (hs : ∀ x : 𝒳, s x ≠ 0) :
    (0 < discreteNMax p₀ s ∧ discreteNMax p₀ s < 1) ∧ Nontrivial 𝒳 := by
  classical
  have habs_pos : 0 < ∑ x : 𝒳, p₀ x * |s x| := sum_abs_score_pos hp₀ hs
  have hpos_sum : 0 < ∑ x : 𝒳, if 0 < s x then s x * p₀ x else 0 := by
    linarith [sum_pos_mul_eq_half_sum_abs hcent]
  have hneg_sum : 0 < -(∑ x : 𝒳, if s x ≤ 0 then s x * p₀ x else 0) := by
    linarith [neg_sum_nonpos_mul_eq_half_sum_abs hcent]
  obtain ⟨x₁, hx₁s, hx₁p⟩ : ∃ x : 𝒳, 0 < s x ∧ 0 < p₀ x := by
    by_contra hno; push Not at hno
    have h0 : ∑ x : 𝒳, (if 0 < s x then s x * p₀ x else 0) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by
        split_ifs with hx
        · simp [le_antisymm (hno x hx) (hp₀.nonneg x)]
        · rfl
    linarith
  obtain ⟨x₂, hx₂s, hx₂p⟩ : ∃ y : 𝒳, s y ≤ 0 ∧ 0 < p₀ y := by
    by_contra hno; push Not at hno
    have h0 : ∑ x : 𝒳, (if s x ≤ 0 then s x * p₀ x else 0) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by
        split_ifs with hx
        · simp [le_antisymm (hno x hx) (hp₀.nonneg x)]
        · rfl
    linarith
  have hgt0 : 0 < discreteNMax p₀ s := by
    rw [discreteNMax_def]
    have hle := Finset.single_le_sum (f := fun x ↦ if 0 < s x then p₀ x else 0)
      (fun x _ ↦ by split_ifs <;> [exact hp₀.nonneg x; exact le_rfl]) (Finset.mem_univ x₁)
    simp only [hx₁s, ↓reduceIte] at hle; linarith
  have hlt1 : discreteNMax p₀ s < 1 := by
    rw [discreteNMax_def]
    have hcompl : (∑ x : 𝒳, if 0 < s x then p₀ x else 0) +
        (∑ x : 𝒳, if s x ≤ 0 then p₀ x else 0) = 1 := by
      rw [← Finset.sum_add_distrib, ← hp₀.sum_eq_one]
      exact Finset.sum_congr rfl fun x _ ↦ by
        by_cases hx : 0 < s x <;> simp [hx, not_le.mpr, le_of_not_gt]
    have hle := Finset.single_le_sum (f := fun x ↦ if s x ≤ 0 then p₀ x else 0)
      (fun x _ ↦ by split_ifs <;> [exact hp₀.nonneg x; exact le_rfl]) (Finset.mem_univ x₂)
    simp only [hx₂s, ↓reduceIte] at hle; linarith
  exact ⟨⟨hgt0, hlt1⟩, ⟨⟨x₁, x₂, fun h ↦ by subst h; linarith⟩⟩⟩

private lemma sum_subset_score_split {𝒳 : Type*} [Fintype 𝒳] {p₀ s : 𝒳 → ℝ}
    (hp₀ : ∀ x, 0 ≤ p₀ x) (hcent : ∑ x : 𝒳, p₀ x * s x = 0) (F : Set 𝒳) :
    by classical
    let A := ∑ x : 𝒳, if x ∈ F ∧ 0 < s x then s x * p₀ x else 0
    let B := ∑ x : 𝒳, if x ∈ F ∧ s x < 0 then (-s x) * p₀ x else 0
    let M := (1 / 2) * ∑ x : 𝒳, p₀ x * |s x|
    exact (∑ x : 𝒳, if x ∈ F then s x * p₀ x else 0) = A - B ∧
      0 ≤ A ∧ A ≤ M ∧ 0 ≤ B ∧ B ≤ M := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hxF : x ∈ F
    · rcases lt_trichotomy (s x) 0 with hlt | h0 | hgt
      · simp [hxF, hlt, not_lt.mpr hlt.le]
      · simp [hxF, h0]
      · simp [hxF, hgt, not_lt.mpr hgt.le]
    · simp [hxF]
  · exact Finset.sum_nonneg fun x _ ↦ by
      split_ifs with h <;> [exact mul_nonneg h.2.le (hp₀ x); exact le_rfl]
  · rw [← sum_pos_mul_eq_half_sum_abs hcent]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    by_cases hx : 0 < s x
    · by_cases hxF : x ∈ F
      · simp [hx, hxF]
      · simp only [hx, hxF, false_and, ↓reduceIte]; exact mul_nonneg hx.le (hp₀ x)
    · simp [hx]
  · exact Finset.sum_nonneg fun x _ ↦ by
      split_ifs with h <;> [exact mul_nonneg (neg_nonneg.mpr h.2.le) (hp₀ x); exact le_rfl]
  · rw [← sum_neg_score_eq_half_sum_abs hcent]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    by_cases hx : s x < 0
    · by_cases hxF : x ∈ F
      · simp [hx, hx.le, hxF]
      · simp only [hx, hx.le, hxF, false_and, ↓reduceIte]
        exact mul_nonneg (neg_nonneg.mpr hx.le) (hp₀ x)
    · simp only [hx, and_false, ↓reduceIte]
      split_ifs with hle <;> [exact mul_nonneg (neg_nonneg.mpr hle) (hp₀ x); exact le_rfl]

/-- Subset score bound `(∑_{x ∈ F} s x * p₀ x) ^ 2 ≤ (1 / 4) * (∑ x, p₀ x * |s x|) ^ 2`. -/
theorem sq_sum_subset_score_le {𝒳 : Type*} [Fintype 𝒳] {p₀ s : 𝒳 → ℝ}
    (hp₀ : ∀ x, 0 ≤ p₀ x) (hcent : ∑ x : 𝒳, p₀ x * s x = 0) (F : Set 𝒳) :
    (by classical exact (∑ x : 𝒳, if x ∈ F then s x * p₀ x else 0) ^ 2) ≤
      (1 / 4) * (∑ x : 𝒳, p₀ x * |s x|) ^ 2 := by
  classical
  obtain ⟨hAB, hA0, hAM, hB0, hBM⟩ := sum_subset_score_split hp₀ hcent F
  rw [hAB]
  have habs : |((∑ x : 𝒳, if x ∈ F ∧ 0 < s x then s x * p₀ x else 0) -
      (∑ x : 𝒳, if x ∈ F ∧ s x < 0 then (-s x) * p₀ x else 0))| ≤
      (1 / 2) * ∑ x : 𝒳, p₀ x * |s x| := abs_le.mpr ⟨by linarith, by linarith⟩
  calc _ = |_ ^ 2| := by rw [abs_pow, sq_abs]
    _ ≤ ((1 / 2) * ∑ x : 𝒳, p₀ x * |s x|) ^ 2 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ = (1 / 4) * (∑ x : 𝒳, p₀ x * |s x|) ^ 2 := by ring

/-- Strict maximizer characterization: equality holds in `sq_sum_subset_score_le` if and only if
`F` agrees on `{x | 0 < p₀ x}` with either `{s > 0}` or `{s < 0}`. -/
theorem sq_sum_subset_score_eq_iff {𝒳 : Type*} [Fintype 𝒳] {p₀ s : 𝒳 → ℝ}
    (hp₀ : IsProbDist p₀) (hcent : ∑ x : 𝒳, p₀ x * s x = 0) (hs : ∀ x : 𝒳, s x ≠ 0)
    (F : Set 𝒳) :
    (by classical exact (∑ x : 𝒳, if x ∈ F then s x * p₀ x else 0) ^ 2) =
        (1 / 4) * (∑ x : 𝒳, p₀ x * |s x|) ^ 2 ↔
      (∀ x : 𝒳, 0 < p₀ x → (x ∈ F ↔ 0 < s x)) ∨
        (∀ x : 𝒳, 0 < p₀ x → (x ∈ F ↔ s x < 0)) := by
  classical
  obtain ⟨hAB, hA0, hAM, hB0, hBM⟩ := sum_subset_score_split hp₀.nonneg hcent F
  set A : ℝ := ∑ x : 𝒳, if x ∈ F ∧ 0 < s x then s x * p₀ x else 0
  set B : ℝ := ∑ x : 𝒳, if x ∈ F ∧ s x < 0 then (-s x) * p₀ x else 0
  set M : ℝ := (1 / 2) * ∑ x : 𝒳, p₀ x * |s x|
  have hM_pos_eq : M = ∑ x : 𝒳, if 0 < s x then s x * p₀ x else 0 :=
    (sum_pos_mul_eq_half_sum_abs hcent).symm
  have hM_neg_eq : M = ∑ x : 𝒳, if s x < 0 then (-s x) * p₀ x else 0 :=
    (sum_neg_score_eq_half_sum_abs hcent).symm.trans (sum_lt_zero_score_eq hs _).symm
  have hA_comp : A + ∑ x : 𝒳, (if x ∉ F ∧ 0 < s x then s x * p₀ x else 0) = M := by
    rw [hM_pos_eq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by
      by_cases hxF : x ∈ F <;> by_cases hxs : 0 < s x <;> simp [hxF, hxs]
  have hB_comp : B + ∑ x : 𝒳, (if x ∉ F ∧ s x < 0 then (-s x) * p₀ x else 0) = M := by
    rw [hM_neg_eq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by
      by_cases hxF : x ∈ F <;> by_cases hxs : s x < 0 <;> simp [hxF, hxs]
  have hzero_pos : ∀ (P : 𝒳 → Prop) [DecidablePred P],
      (∑ x : 𝒳, if P x ∧ 0 < s x then s x * p₀ x else 0) = 0 →
      ∀ x, 0 < p₀ x → 0 < s x → ¬ P x := fun P _ hsum x hxp hxs hPx ↦ by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ by
      split_ifs with h <;> [exact mul_nonneg h.2.le (hp₀.nonneg y); exact le_rfl]).mp hsum x
      (Finset.mem_univ x)
    simp only [hPx, hxs, and_self, ↓reduceIte] at h0; nlinarith
  have hzero_neg : ∀ (P : 𝒳 → Prop) [DecidablePred P],
      (∑ x : 𝒳, if P x ∧ s x < 0 then (-s x) * p₀ x else 0) = 0 →
      ∀ x, 0 < p₀ x → s x < 0 → ¬ P x := fun P _ hsum x hxp hxs hPx ↦ by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ by
      split_ifs with h <;> [exact mul_nonneg (neg_nonneg.mpr h.2.le) (hp₀.nonneg y);
        exact le_rfl]).mp hsum x (Finset.mem_univ x)
    simp only [hPx, hxs, and_self, ↓reduceIte] at h0; nlinarith
  constructor
  · intro heq
    have hsq : (A - B) ^ 2 = M ^ 2 := by rw [← hAB, heq]; dsimp only [M]; ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · left; intro x hxp
      refine ⟨fun hxF ↦ by_contra fun hnot ↦
          hzero_neg (· ∈ F) (by linarith) x hxp (lt_of_le_of_ne (le_of_not_gt hnot) (hs x)) hxF,
        fun hxs ↦ by_contra fun hxF ↦ hzero_pos (· ∉ F) (by linarith) x hxp hxs hxF⟩
    · right; intro x hxp
      refine ⟨fun hxF ↦ by_contra fun hnot ↦
          hzero_pos (· ∈ F) (by linarith) x hxp
            (lt_of_le_of_ne (le_of_not_gt hnot) (hs x).symm) hxF,
        fun hxs ↦ by_contra fun hxF ↦ hzero_neg (· ∉ F) (by linarith) x hxp hxs hxF⟩
  · rintro (hpos | hneg)
    · have hsum : (∑ x : 𝒳, if x ∈ F then s x * p₀ x else 0) = M := by
        rw [hM_pos_eq]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        rcases eq_or_lt_of_le (hp₀.nonneg x) with hp0 | hxp
        · simp [← hp0]
        · simp [hpos x hxp]
      rw [hsum]; dsimp only [M]; ring
    · have hsum : (∑ x : 𝒳, if x ∈ F then s x * p₀ x else 0) = -M := by
        rw [hM_neg_eq, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        rcases eq_or_lt_of_le (hp₀.nonneg x) with hp0 | hxp
        · simp [← hp0]
        · rw [if_congr (hneg x hxp) rfl rfl]; split_ifs <;> ring
      rw [hsum]; dsimp only [M]; ring

/-- Exact Fisher information formula for a discrete extremal staircase mechanism
`q₁ x β = ω β * staircaseVec d α β (e x)`. -/
theorem toReal_fisherInfo_extremal {𝒳 : Type*} [Finite 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] {d : ℕ} (e : 𝒳 ≃ Fin d) {P : ℝ → Measure 𝒳} {p₀ s : 𝒳 → ℝ}
    {θ₀ : ℝ} (hp₀ : ∀ x, 0 ≤ p₀ x) (hPθ₀ : P θ₀ = discretePMFMeasure p₀)
    {u : Lp ℝ 2 (P θ₀)} (hP : HasScoreAt P θ₀ u) (hu : (u : 𝒳 → ℝ) =ᵐ[P θ₀] s)
    {α : ℝ} (hα : 0 ≤ α) {ω : Fin (2 ^ d) → ℝ} (hω : ∀ β, 0 ≤ ω β)
    {q₁ : 𝒳 → Fin (2 ^ d) → ℝ} (hq₁ : IsDiscreteMarkovKernel q₁)
    (hq₁_repr : ∀ x β, q₁ x β = ω β * staircaseVec d α β (e x)) :
    (fisherInfo (fun t ↦ discreteKernelToKernel hq₁ ∘ₘ P t) θ₀).toReal =
      (Real.exp α - 1) ^ 2 *
        ∑ β : Fin (2 ^ d), ω β * discreteObjCoeff (p₀ ∘ e.symm) (s ∘ e.symm) α β := by
  classical
  have : Fintype 𝒳 := Fintype.ofFinite 𝒳
  have hprob : IsProbDist p₀ := isProbDist_of_hasScoreAt hp₀ hPθ₀ hP
  have hcent : ∑ x : 𝒳, p₀ x * s x = 0 := sum_mul_score_eq_zero_of_hasScoreAt hp₀ hPθ₀ hP hu
  have hprob' : IsProbDist (p₀ ∘ e.symm) := (isProbDist_comp_equiv_iff e.symm).mpr hprob
  have hexp_ge : 1 ≤ Real.exp α := Real.one_le_exp hα
  rw [toReal_fisherInfo_discrete_bind hp₀ hPθ₀ hP hu hq₁, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hden_pos : 0 < 1 + (Real.exp α - 1) * discreteNPlus (p₀ ∘ e.symm) β := by
    have hn := (discreteNPlus_mem_Icc hprob' β).1; nlinarith
  have hmarg : discretePublicMarginal p₀ q₁ β =
      ω β * (1 + (Real.exp α - 1) * discreteNPlus (p₀ ∘ e.symm) β) := by
    rw [discretePublicMarginal_apply, discreteNPlus_def]
    calc ∑ x : 𝒳, p₀ x * q₁ x β
        = ∑ j : Fin d, p₀ (e.symm j) * q₁ (e.symm j) β :=
          Fintype.sum_equiv e _ _ (fun x ↦ by simp)
      _ = ∑ j : Fin d, ω β * (p₀ (e.symm j) +
            (Real.exp α - 1) * (if j ∈ staircasePosSet d β then p₀ (e.symm j) else 0)) :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [hq₁_repr, e.apply_symm_apply, staircaseVec_eq_one_add, Set.indicator_apply]
            split_ifs <;> ring
      _ = ω β * (1 + (Real.exp α - 1) *
            ∑ j : Fin d, if j ∈ staircasePosSet d β then (p₀ ∘ e.symm) j else 0) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
            show (∑ j : Fin d, p₀ (e.symm j)) = 1 from hprob'.sum_eq_one]; rfl
  have hnum : ∑ x : 𝒳, s x * q₁ x β * p₀ x =
      ω β * (Real.exp α - 1) *
        ∑ j : Fin d, if j ∈ staircasePosSet d β then s (e.symm j) * p₀ (e.symm j) else 0 := by
    have hcent' : ∑ j : Fin d, p₀ (e.symm j) * s (e.symm j) = 0 := by
      rw [← hcent]; exact (Fintype.sum_equiv e _ _ (fun x ↦ by simp)).symm
    calc ∑ x : 𝒳, s x * q₁ x β * p₀ x
        = ∑ j : Fin d, s (e.symm j) * q₁ (e.symm j) β * p₀ (e.symm j) :=
          Fintype.sum_equiv e _ _ (fun x ↦ by simp)
      _ = ∑ j : Fin d, (ω β * (p₀ (e.symm j) * s (e.symm j)) +
            ω β * (Real.exp α - 1) *
              (if j ∈ staircasePosSet d β then s (e.symm j) * p₀ (e.symm j) else 0)) :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [hq₁_repr, e.apply_symm_apply, staircaseVec_eq_one_add, Set.indicator_apply]
            split_ifs <;> ring
      _ = ω β * (Real.exp α - 1) *
            ∑ j : Fin d, if j ∈ staircasePosSet d β then s (e.symm j) * p₀ (e.symm j) else 0 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hcent', mul_zero,
            zero_add]
  rcases eq_or_lt_of_le (hω β) with hω0 | hωpos
  · rw [hmarg, ← hω0, zero_mul, zero_mul, zero_mul, mul_zero]
  · rw [discretePublicScore_of_pos (by rw [hmarg]; exact mul_pos hωpos hden_pos), hmarg, hnum,
      discreteObjCoeff_def]
    simp only [Function.comp_apply]; field_simp [hωpos.ne', hden_pos.ne']

/-- Unconditional preliminary Fisher bound: for every discrete `α`-LDP mechanism `q` (with no
small-`α` or nowhere-zero score restriction),
`I(q ∘ P) ≤ ((e^α - 1) ^ 2 / 4) * (∑ x, p₀ x * |s x|) ^ 2`. -/
theorem discrete_fisher_unconditional_bound {𝒳 𝒵 : Type*}
    [Fintype 𝒳] [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    [Fintype 𝒵] [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    {P : ℝ → Measure 𝒳} {p₀ s : 𝒳 → ℝ} {θ₀ : ℝ}
    (hp₀ : ∀ x, 0 ≤ p₀ x) (hPθ₀ : P θ₀ = discretePMFMeasure p₀)
    {u : Lp ℝ 2 (P θ₀)} (hP : HasScoreAt P θ₀ u) (hu : (u : 𝒳 → ℝ) =ᵐ[P θ₀] s)
    {α : ℝ} {q : 𝒳 → 𝒵 → ℝ} (hq : IsDiscreteAlphaLDP q α) :
    (fisherInfo (fun t ↦ discreteKernelToKernel hq.1 ∘ₘ P t) θ₀).toReal ≤
      ((Real.exp α - 1) ^ 2 / 4) * (∑ x : 𝒳, p₀ x * |s x|) ^ 2 := by
  classical
  have hprob : IsProbDist p₀ := isProbDist_of_hasScoreAt hp₀ hPθ₀ hP
  have hcent : ∑ x : 𝒳, p₀ x * s x = 0 := sum_mul_score_eq_zero_of_hasScoreAt hp₀ hPθ₀ hP hu
  have hne : Nonempty 𝒳 := by
    by_contra h; have : IsEmpty 𝒳 := not_nonempty_iff.mp h
    have h1 := hprob.sum_eq_one; simp at h1
  have hα : 0 ≤ α := hq.nonneg_alpha
  obtain ⟨ω, q₁, q₂, hq₁_ldp, _, hq₂_m, hcomp, ⟨hω_nn, _, hω_sum⟩, hq₁_repr⟩ :=
    discrete_factorization hq
  have : IsProbabilityMeasure (P θ₀) := hP.isProbabilityMeasure
  have hdpi := toReal_fisherInfo_compKernel_le hq₁_ldp.1 hq₂_m hq.1 hcomp
    (hP.bind (discreteKernelToKernel hq₁_ldp.1)) (hP.bind (discreteKernelToKernel hq.1))
  let e := Fintype.equivFin 𝒳
  have hext := toReal_fisherInfo_extremal e hp₀ hPθ₀ hP hu hα hω_nn hq₁_ldp.1 hq₁_repr
  have hprob' : IsProbDist (p₀ ∘ e.symm) := (isProbDist_comp_equiv_iff e.symm).mpr hprob
  have hcent' : ∑ j : Fin (Fintype.card 𝒳), (p₀ ∘ e.symm) j * (s ∘ e.symm) j = 0 := by
    rw [← hcent]; exact (Fintype.sum_equiv e _ _ (fun x ↦ by simp)).symm
  have habs_eq : (∑ j : Fin (Fintype.card 𝒳), (p₀ ∘ e.symm) j * |(s ∘ e.symm) j|) =
      ∑ x : 𝒳, p₀ x * |s x| := (Fintype.sum_equiv e _ _ (fun x ↦ by simp)).symm
  have hcoeff_le : ∀ β : Fin (2 ^ Fintype.card 𝒳),
      discreteObjCoeff (p₀ ∘ e.symm) (s ∘ e.symm) α β ≤
        (1 / 4) * (∑ x : 𝒳, p₀ x * |s x|) ^ 2 := fun β ↦ by
    rw [discreteObjCoeff_def]
    have hden : 1 ≤ 1 + (Real.exp α - 1) * discreteNPlus (p₀ ∘ e.symm) β := by
      have hn := (discreteNPlus_mem_Icc hprob' β).1
      have he1 : 1 ≤ Real.exp α := Real.one_le_exp hα; nlinarith
    have hnum_le := sq_sum_subset_score_le hprob'.nonneg hcent' (staircasePosSet _ β)
    rw [habs_eq] at hnum_le
    exact (div_le_self (sq_nonneg _) hden).trans hnum_le
  calc (fisherInfo (fun t ↦ discreteKernelToKernel hq.1 ∘ₘ P t) θ₀).toReal
      ≤ (Real.exp α - 1) ^ 2 *
          ∑ β, ω β * discreteObjCoeff (p₀ ∘ e.symm) (s ∘ e.symm) α β := hdpi.trans_eq hext
    _ ≤ (Real.exp α - 1) ^ 2 * ((∑ β, ω β) * ((1 / 4) * (∑ x : 𝒳, p₀ x * |s x|) ^ 2)) := by
        rw [Finset.sum_mul]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun β _ ↦
          mul_le_mul_of_nonneg_left (hcoeff_le β) (hω_nn β)) (sq_nonneg _)
    _ ≤ (Real.exp α - 1) ^ 2 * (1 * ((1 / 4) * (∑ x : 𝒳, p₀ x * |s x|) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hω_sum (by positivity)) (sq_nonneg _)
    _ = ((Real.exp α - 1) ^ 2 / 4) * (∑ x : 𝒳, p₀ x * |s x|) ^ 2 := by ring

end DiscreteLPReformulation

/-! ### Section 3: Splitting Lemma and Exact LP Maximum -/

section DiscreteLPMax

private lemma staircaseVec_of_mem {d : ℕ} {α : ℝ} {β : Fin (2 ^ d)} {x : Fin d}
    (hx : x ∈ staircasePosSet d β) : staircaseVec d α β x = Real.exp α := by
  rw [staircaseVec_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd (mem_staircasePosSet.mp hx) h

private lemma staircaseVec_of_notMem {d : ℕ} {α : ℝ} {β : Fin (2 ^ d)} {x : Fin d}
    (hx : x ∉ staircasePosSet d β) : staircaseVec d α β x = 1 := by
  rw [staircaseVec_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd (mem_staircasePosSet.mpr h) hx

/-- Geometric splitting lemma: for `α > 0` and any nonnegative solution `ω` to `R ω = 1`, if `l₁`
has strictly positive weight and `staircasePosSet d l₁` is neither empty nor full, then there
exists `l₂ ≠ l₁` with `0 < ω l₂` whose level set crosses `staircasePosSet d l₁` in both
directions. -/
theorem discrete_subcase4_splitting {d : ℕ} {α : ℝ} (hα : 0 < α)
    {ω : Fin (2 ^ d) → ℝ} (hω : ∀ β, 0 ≤ ω β)
    (hrow : ∀ x : Fin d, ∑ β : Fin (2 ^ d), ω β * staircaseVec d α β x = 1)
    {l₁ : Fin (2 ^ d)} (hl₁_pos : 0 < ω l₁)
    (hnonempty : (staircasePosSet d l₁).Nonempty)
    (hcompl : (staircasePosSet d l₁)ᶜ.Nonempty) :
    ∃ l₂ : Fin (2 ^ d), 0 < ω l₂ ∧ l₂ ≠ l₁ ∧
      (staircasePosSet d l₁ ∩ (staircasePosSet d l₂)ᶜ).Nonempty ∧
      ((staircasePosSet d l₁)ᶜ ∩ staircasePosSet d l₂).Nonempty := by
  by_contra hno; push Not at hno
  obtain ⟨x, hx⟩ := hnonempty
  obtain ⟨y, hy⟩ := hcompl
  have hexp_gt : 1 < Real.exp α := Real.one_lt_exp_iff.mpr hα
  have hstrict : ω l₁ * staircaseVec d α l₁ y < ω l₁ * staircaseVec d α l₁ x := by
    rw [staircaseVec_of_mem hx, staircaseVec_of_notMem hy]; nlinarith
  have hle_all : ∀ β ∈ (Finset.univ : Finset (Fin (2 ^ d))),
      ω β * staircaseVec d α β y ≤ ω β * staircaseVec d α β x := fun β _ ↦ by
    by_cases hβl : β = l₁
    · subst hβl; exact hstrict.le
    · rcases eq_or_lt_of_le (hω β) with h0 | hpos
      · rw [← h0, zero_mul, zero_mul]
      · refine mul_le_mul_of_nonneg_left ?_ hpos.le
        by_cases hsub1 : (staircasePosSet d l₁ ∩ (staircasePosSet d β)ᶜ).Nonempty
        · have hy_not : y ∉ staircasePosSet d β := fun hyβ ↦
            ((hno β hpos hβl hsub1).subset ⟨hy, hyβ⟩).elim
          rw [staircaseVec_of_notMem hy_not]; exact (staircaseVec_mem_Icc hα.le β x).1
        · rw [Set.not_nonempty_iff_eq_empty] at hsub1
          have hxβ : x ∈ staircasePosSet d β := by_contra fun hx_not ↦ by
            have : x ∈ staircasePosSet d l₁ ∩ (staircasePosSet d β)ᶜ := ⟨hx, hx_not⟩
            rw [hsub1] at this; exact this
          rw [staircaseVec_of_mem hxβ]; exact (staircaseVec_mem_Icc hα.le β y).2
  have hlt := Finset.sum_lt_sum hle_all ⟨l₁, Finset.mem_univ l₁, hstrict⟩
  linarith [hrow x, hrow y]

private lemma num_pos_eq {d : ℕ} {p₀ s : Fin d → ℝ} (hcent : ∑ x : Fin d, p₀ x * s x = 0) :
    (by classical exact (∑ x : Fin d,
      if x ∈ staircasePosSet d ((staircaseSubsetEquiv d).symm {x : Fin d | 0 < s x})
      then s x * p₀ x else 0) ^ 2) = (1 / 4) * (∑ x : Fin d, p₀ x * |s x|) ^ 2 := by
  classical
  rw [staircasePosSet_symm_eq]
  have h1 : (∑ x : Fin d, if x ∈ {x : Fin d | 0 < s x} then s x * p₀ x else 0) =
      (1 / 2) * ∑ x : Fin d, p₀ x * |s x| :=
    (Finset.sum_congr rfl fun x _ ↦ by by_cases hx : 0 < s x <;> simp [hx]).trans
      (sum_pos_mul_eq_half_sum_abs hcent)
  rw [h1]; ring

private lemma num_neg_eq {d : ℕ} {p₀ s : Fin d → ℝ}
    (hcent : ∑ x : Fin d, p₀ x * s x = 0) (hs : ∀ x : Fin d, s x ≠ 0) :
    (by classical exact (∑ x : Fin d,
      if x ∈ staircasePosSet d ((staircaseSubsetEquiv d).symm {x : Fin d | s x < 0})
      then s x * p₀ x else 0) ^ 2) = (1 / 4) * (∑ x : Fin d, p₀ x * |s x|) ^ 2 := by
  classical
  rw [staircasePosSet_symm_eq]
  have h1 : (∑ x : Fin d, if x ∈ {x : Fin d | s x < 0} then s x * p₀ x else 0) =
      ∑ x : Fin d, if s x ≤ 0 then s x * p₀ x else 0 :=
    (Finset.sum_congr rfl fun x _ ↦ by by_cases hx : s x < 0 <;> simp [hx]).trans
      (sum_lt_zero_score_eq hs (fun x ↦ s x * p₀ x))
  rw [h1]
  have h2 := neg_sum_nonpos_mul_eq_half_sum_abs hcent
  calc (∑ x : Fin d, if s x ≤ 0 then s x * p₀ x else 0) ^ 2
      = (-(∑ x : Fin d, if s x ≤ 0 then s x * p₀ x else 0)) ^ 2 := by ring
    _ = ((1 / 2) * ∑ x : Fin d, p₀ x * |s x|) ^ 2 := by rw [h2]
    _ = (1 / 4) * (∑ x : Fin d, p₀ x * |s x|) ^ 2 := by ring

/-- Exact sum of the two maximal LP objective coefficients `(i_{β₁} + i_{β₂}) / (1 + e^α)`. -/
private lemma add_objCoeff_div_one_add_exp {d : ℕ} {p₀ s : Fin d → ℝ}
    (hp₀ : IsProbDist p₀) (hcent : ∑ x : Fin d, p₀ x * s x = 0) (hs : ∀ x : Fin d, s x ≠ 0)
    (α : ℝ) :
    let β₁ := (staircaseSubsetEquiv d).symm {x : Fin d | 0 < s x}
    let β₂ := (staircaseSubsetEquiv d).symm {x : Fin d | s x < 0}
    (discreteObjCoeff p₀ s α β₁ + discreteObjCoeff p₀ s α β₂) / (1 + Real.exp α) =
      (1 / 4) * (∑ x : Fin d, p₀ x * |s x|) ^ 2 /
        (((1 - discreteNMax p₀ s) + Real.exp α * discreteNMax p₀ s) *
          (discreteNMax p₀ s + (1 - discreteNMax p₀ s) * Real.exp α)) := by
  classical
  intro β₁ β₂
  have hn₁ : discreteNPlus p₀ β₁ = discreteNMax p₀ s := by
    rw [discreteNPlus_def, discreteNMax_def, staircasePosSet_symm_eq]; rfl
  have hn₂ : discreteNPlus p₀ β₂ = 1 - discreteNMax p₀ s := by
    rw [discreteNPlus_def, discreteNMax_def, staircasePosSet_symm_eq]
    have hsum : (∑ x : Fin d, if x ∈ {x : Fin d | s x < 0} then p₀ x else 0) +
        (∑ x : Fin d, if 0 < s x then p₀ x else 0) = 1 := by
      rw [← Finset.sum_add_distrib, ← hp₀.sum_eq_one]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rcases lt_or_gt_of_ne (hs x) with hlt | hgt
      · simp [hlt, not_lt.mpr hlt.le]
      · simp [hgt, not_lt.mpr hgt.le]
    linarith
  have hIoo := (nMax_mem_Ioo hp₀ hcent hs).1
  set e := Real.exp α; set n := discreteNMax p₀ s
  set D₁ := (1 - n) + e * n; set D₂ := n + (1 - n) * e
  have he_pos : 0 < e := Real.exp_pos α
  have hD₁ : 0 < D₁ := by dsimp only [D₁]; nlinarith
  have hD₂ : 0 < D₂ := by dsimp only [D₂]; nlinarith
  have h1e : 0 < 1 + e := by linarith
  rw [discreteObjCoeff_def, discreteObjCoeff_def, num_pos_eq hcent, num_neg_eq hcent hs, hn₁, hn₂]
  rw [show 1 + (Real.exp α - 1) * discreteNMax p₀ s = D₁ by dsimp only [D₁, e, n]; ring,
    show 1 + (Real.exp α - 1) * (1 - discreteNMax p₀ s) = D₂ by dsimp only [D₂, e, n]; ring]
  change ((1 / 4) * (∑ x, p₀ x * |s x|) ^ 2 / D₁ +
      (1 / 4) * (∑ x, p₀ x * |s x|) ^ 2 / D₂) / (1 + e) =
    (1 / 4) * (∑ x, p₀ x * |s x|) ^ 2 / (D₁ * D₂)
  field_simp [hD₁.ne', hD₂.ne', h1e.ne']
  dsimp only [D₁, D₂]; ring

/-- Strictly positive-support version of `discrete_lp_max`: when `∀ x, 0 < p₀ x`, the LP upper
bound holds uniformly for all `0 ≤ α ≤ α_bar`. -/
private lemma discrete_lp_max_pos_upper {d : ℕ} {p₀ s : Fin d → ℝ}
    (hp₀ : IsProbDist p₀) (hp₀_pos : ∀ x : Fin d, 0 < p₀ x)
    (hcent : ∑ x : Fin d, p₀ x * s x = 0) (hs : ∀ x : Fin d, s x ≠ 0) :
    ∃ α_bar : ℝ, 0 < α_bar ∧
      ∀ {α : ℝ}, 0 ≤ α → α ≤ α_bar →
        ∀ {ω : Fin (2 ^ d) → ℝ}, (∀ β, 0 ≤ ω β) →
          (∀ x : Fin d, ∑ β : Fin (2 ^ d), ω β * staircaseVec d α β x = 1) →
          ∑ β : Fin (2 ^ d), ω β * discreteObjCoeff p₀ s α β ≤
            (1 / 4) * (∑ x : Fin d, p₀ x * |s x|) ^ 2 /
              (((1 - discreteNMax p₀ s) + Real.exp α * discreteNMax p₀ s) *
                (discreteNMax p₀ s + (1 - discreteNMax p₀ s) * Real.exp α)) := by
  classical
  let β₁ : Fin (2 ^ d) := (staircaseSubsetEquiv d).symm {x : Fin d | 0 < s x}
  let β₂ : Fin (2 ^ d) := (staircaseSubsetEquiv d).symm {x : Fin d | s x < 0}
  have hF₁ : staircasePosSet d β₁ = {x : Fin d | 0 < s x} := staircasePosSet_symm_eq d _
  have hF₂ : staircasePosSet d β₂ = {x : Fin d | s x < 0} := staircasePosSet_symm_eq d _
  have hIoo := (nMax_mem_Ioo hp₀ hcent hs).1
  obtain ⟨x₀, hx₀⟩ : ∃ x : Fin d, 0 < s x := by
    by_contra hno; push Not at hno
    have h0 : discreteNMax p₀ s = 0 := by
      rw [discreteNMax_def]
      exact Finset.sum_eq_zero fun x _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (hno x))
    linarith
  obtain ⟨y₀, hy₀⟩ : ∃ y : Fin d, s y < 0 := by
    by_contra hno; push Not at hno
    have h1 : discreteNMax p₀ s = 1 := by
      rw [discreteNMax_def, ← hp₀.sum_eq_one]
      exact Finset.sum_congr rfl fun x _ ↦ by simp [lt_of_le_of_ne (hno x) (hs x).symm]
    linarith
  have hβ₁₂ : β₁ ≠ β₂ := fun heq ↦ by
    have hmem : x₀ ∈ staircasePosSet d β₂ := by rw [← heq, hF₁]; exact hx₀
    rw [hF₂] at hmem; linarith [show s x₀ < 0 from hmem]
  let num : Fin (2 ^ d) → ℝ :=
    fun β ↦ (∑ x : Fin d, if x ∈ staircasePosSet d β then s x * p₀ x else 0) ^ 2
  set M : ℝ := (1 / 4) * (∑ x : Fin d, p₀ x * |s x|) ^ 2
  have hM_pos : 0 < M := by dsimp only [M]; positivity [sum_abs_score_pos hp₀ hs]
  let T : Finset (Fin (2 ^ d)) := (Finset.univ.erase β₁).erase β₂
  have hT_ne : T.Nonempty := by
    let β₀ : Fin (2 ^ d) := (staircaseSubsetEquiv d).symm ∅
    have hF₀ : staircasePosSet d β₀ = ∅ := staircasePosSet_symm_eq d ∅
    refine ⟨β₀, Finset.mem_erase.mpr ⟨fun h ↦ ?_,
      Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ β₀⟩⟩⟩
    · have hmem : y₀ ∈ staircasePosSet d β₀ := by rw [h, hF₂]; exact hy₀
      rw [hF₀] at hmem; exact hmem
    · have hmem : x₀ ∈ staircasePosSet d β₀ := by rw [h, hF₁]; exact hx₀
      rw [hF₀] at hmem; exact hmem
  let num3 : ℝ := T.sup' hT_ne num
  have hnum3_nn : 0 ≤ num3 :=
    hT_ne.elim fun β hβ ↦ le_trans (sq_nonneg _) (Finset.le_sup' num hβ)
  have hnum3_lt : num3 < M := by
    obtain ⟨β, hβT, hβeq⟩ := Finset.exists_mem_eq_sup' hT_ne num
    dsimp only [num3]; rw [hβeq]
    refine lt_of_le_of_ne (sq_sum_subset_score_le hp₀.nonneg hcent (staircasePosSet d β)) fun heq ↦
      ?_
    have hne₂ : β ≠ β₂ := (Finset.mem_erase.mp hβT).1
    have hne₁ : β ≠ β₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hβT).2).1
    rcases (sq_sum_subset_score_eq_iff hp₀ hcent hs (staircasePosSet d β)).mp heq with h1 | h2
    · exact hne₁ ((staircaseSubsetEquiv d).injective (by
        rw [staircaseSubsetEquiv_apply, staircaseSubsetEquiv_apply, hF₁]
        ext x; exact h1 x (hp₀_pos x)))
    · exact hne₂ ((staircaseSubsetEquiv d).injective (by
        rw [staircaseSubsetEquiv_apply, staircaseSubsetEquiv_apply, hF₂]
        ext x; exact h2 x (hp₀_pos x)))
  let α_bar : ℝ := if num3 = 0 then 1 else (1 / 4) * Real.log (M / num3)
  have hα_bar_pos : 0 < α_bar := by
    dsimp only [α_bar]; split_ifs with h0
    · exact one_pos
    · have hnum3_pos : 0 < num3 := lt_of_le_of_ne hnum3_nn (Ne.symm h0)
      exact mul_pos (by norm_num) (Real.log_pos ((one_lt_div hnum3_pos).mpr hnum3_lt))
  refine ⟨α_bar, hα_bar_pos, fun {α} hα0 hα_le {ω} hω hrow ↦ ?_⟩
  rw [← add_objCoeff_div_one_add_exp hp₀ hcent hs α]
  rcases eq_or_lt_of_le hα0 with rfl | hα_pos
  · have hsum1 : ∑ β : Fin (2 ^ d), ω β = 1 := by simpa [staircaseVec_def] using hrow x₀
    have hβ₁_eq : discreteObjCoeff p₀ s 0 β₁ = M := by
      rw [discreteObjCoeff_def, Real.exp_zero, sub_self, zero_mul, add_zero, div_one]
      exact num_pos_eq hcent
    have hβ₂_eq : discreteObjCoeff p₀ s 0 β₂ = M := by
      rw [discreteObjCoeff_def, Real.exp_zero, sub_self, zero_mul, add_zero, div_one]
      exact num_neg_eq hcent hs
    have hle_M : ∀ β, discreteObjCoeff p₀ s 0 β ≤ M := fun β ↦ by
      rw [discreteObjCoeff_def, Real.exp_zero, sub_self, zero_mul, add_zero, div_one]
      exact sq_sum_subset_score_le hp₀.nonneg hcent (staircasePosSet d β)
    calc ∑ β : Fin (2 ^ d), ω β * discreteObjCoeff p₀ s 0 β
        ≤ (∑ β : Fin (2 ^ d), ω β) * M := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun β _ ↦ mul_le_mul_of_nonneg_left (hle_M β) (hω β)
      _ = (discreteObjCoeff p₀ s 0 β₁ + discreteObjCoeff p₀ s 0 β₂) / (1 + Real.exp 0) := by
          rw [hsum1, one_mul, hβ₁_eq, hβ₂_eq, Real.exp_zero]; ring
  · set e := Real.exp α
    have he_gt1 : 1 < e := Real.one_lt_exp_iff.mpr hα_pos
    have he_pos : 0 < e := by linarith
    have he_add : 0 < e + 1 := by linarith
    have he2_sub : 0 < e ^ 2 - 1 := by nlinarith
    have hsplit : ∀ f : Fin (2 ^ d) → ℝ,
        ∑ β : Fin (2 ^ d), f β = f β₁ + f β₂ + ∑ β ∈ T, f β := fun f ↦ by
      have h1 : β₂ ∈ (Finset.univ : Finset (Fin (2 ^ d))).erase β₁ :=
        Finset.mem_erase.mpr ⟨hβ₁₂.symm, Finset.mem_univ β₂⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ β₁), ← Finset.add_sum_erase _ _ h1, add_assoc]
    have hrx₁ : staircaseVec d α β₁ x₀ = e := staircaseVec_of_mem (by rw [hF₁]; exact hx₀)
    have hrx₂ : staircaseVec d α β₂ x₀ = 1 :=
      staircaseVec_of_notMem (by rw [hF₂]; exact not_lt.mpr hx₀.le)
    have hry₁ : staircaseVec d α β₁ y₀ = 1 :=
      staircaseVec_of_notMem (by rw [hF₁]; exact not_lt.mpr hy₀.le)
    have hry₂ : staircaseVec d α β₂ y₀ = e := staircaseVec_of_mem (by rw [hF₂]; exact hy₀)
    let sx : ℝ := ∑ β ∈ T, ω β * staircaseVec d α β x₀
    let sy : ℝ := ∑ β ∈ T, ω β * staircaseVec d α β y₀
    let σ : ℝ := ∑ β ∈ T, ω β
    have hrow_x : e * ω β₁ + ω β₂ + sx = 1 := by
      have h := hrow x₀; rw [hsplit, hrx₁, hrx₂] at h; linarith
    have hrow_y : ω β₁ + e * ω β₂ + sy = 1 := by
      have h := hrow y₀; rw [hsplit, hry₁, hry₂] at h; linarith
    have hω₁ : ω β₁ = 1 / (1 + e) - (sx * e - sy) / (e ^ 2 - 1) := by
      have hlin : (e ^ 2 - 1) * ω β₁ = (e - 1) - (sx * e - sy) := by nlinarith
      field_simp [he_add.ne', he2_sub.ne']; nlinarith
    have hω₂ : ω β₂ = 1 / (1 + e) - (sy * e - sx) / (e ^ 2 - 1) := by
      have hlin : (e ^ 2 - 1) * ω β₂ = (e - 1) - (sy * e - sx) := by nlinarith
      field_simp [he_add.ne', he2_sub.ne']; nlinarith
    have hσ_nn : 0 ≤ σ := Finset.sum_nonneg fun β _ ↦ hω β
    have hs_bounds : ∀ z : Fin d, σ ≤ ∑ β ∈ T, ω β * staircaseVec d α β z ∧
        ∑ β ∈ T, ω β * staircaseVec d α β z ≤ e * σ := fun z ↦
      ⟨(show σ = ∑ β ∈ T, ω β * 1 by simp [σ]).trans_le (Finset.sum_le_sum fun β _ ↦
          mul_le_mul_of_nonneg_left (staircaseVec_mem_Icc hα0 β z).1 (hω β)),
        (Finset.sum_le_sum fun β _ ↦
          mul_le_mul_of_nonneg_left (staircaseVec_mem_Icc hα0 β z).2 (hω β)).trans_eq
          (by rw [← Finset.sum_mul, mul_comm])⟩
    have ⟨hsx_ge, hsx_le⟩ := hs_bounds x₀
    have ⟨hsy_ge, hsy_le⟩ := hs_bounds y₀
    have hdx_nn : 0 ≤ (sx * e - sy) / (e ^ 2 - 1) := div_nonneg (by nlinarith) he2_sub.le
    have hdy_nn : 0 ≤ (sy * e - sx) / (e ^ 2 - 1) := div_nonneg (by nlinarith) he2_sub.le
    set i₁ := discreteObjCoeff p₀ s α β₁
    set i₂ := discreteObjCoeff p₀ s α β₂
    set ilo := min i₁ i₂
    have hi_T : ∀ β ∈ T, discreteObjCoeff p₀ s α β ≤ num3 := fun β hβ ↦ by
      rw [discreteObjCoeff_def]
      have hden : 1 ≤ 1 + (e - 1) * discreteNPlus p₀ β := by
        linarith [mul_nonneg (sub_nonneg.mpr he_gt1.le) (discreteNPlus_mem_Icc hp₀ β).1]
      exact (div_le_self (sq_nonneg _) hden).trans (Finset.le_sup' num hβ)
    have hilo_ge : M / e ≤ ilo := by
      have hden_bounds : ∀ β, 0 < 1 + (e - 1) * discreteNPlus p₀ β ∧
          1 + (e - 1) * discreteNPlus p₀ β ≤ e := fun β ↦ by
        have hn := discreteNPlus_mem_Icc hp₀ β
        exact ⟨by linarith [mul_nonneg (sub_nonneg.mpr he_gt1.le) hn.1],
          by linarith [mul_le_mul_of_nonneg_left hn.2 (sub_nonneg.mpr he_gt1.le)]⟩
      refine le_min ?_ ?_
      · dsimp only [i₁]; rw [discreteObjCoeff_def, num_pos_eq hcent]
        exact div_le_div_of_nonneg_left hM_pos.le (hden_bounds β₁).1 (hden_bounds β₁).2
      · dsimp only [i₂]; rw [discreteObjCoeff_def, num_neg_eq hcent hs]
        exact div_le_div_of_nonneg_left hM_pos.le (hden_bounds β₂).1 (hden_bounds β₂).2
    have hmargin : num3 ≤ 2 * ilo / (e + 1) := by
      have hsmall : num3 * e ^ 2 ≤ M := by
        by_cases h0 : num3 = 0
        · rw [h0, zero_mul]; exact hM_pos.le
        · have hnum3_pos : 0 < num3 := lt_of_le_of_ne hnum3_nn (Ne.symm h0)
          have hbar : α_bar = (1 / 4) * Real.log (M / num3) := by
            dsimp only [α_bar]; exact ite_eq_right_iff.mpr fun h ↦ absurd h h0
          have hlog_pos : 0 < Real.log (M / num3) :=
            Real.log_pos ((one_lt_div hnum3_pos).mpr hnum3_lt)
          have he2_le : e ^ 2 ≤ M / num3 := by
            calc e ^ 2 = Real.exp (2 * α) := by rw [sq, ← Real.exp_add]; ring_nf
              _ ≤ Real.exp (Real.log (M / num3)) := Real.exp_le_exp.mpr (by linarith)
              _ = M / num3 := Real.exp_log (div_pos hM_pos hnum3_pos)
          exact (le_div_iff₀' hnum3_pos).mp he2_le
      rw [le_div_iff₀ he_add]
      have hstep : num3 * (e + 1) ≤ 2 * (M / e) := by
        rw [← mul_div_assoc, le_div_iff₀ he_pos]
        have h1 : (e + 1) * e ≤ 2 * e ^ 2 := by nlinarith only [he_gt1]
        linarith only [mul_le_mul_of_nonneg_left h1 hnum3_nn, hsmall]
      linarith only [hstep, hilo_ge]
    have hsum_T : ∑ β ∈ T, ω β * discreteObjCoeff p₀ s α β ≤ σ * num3 :=
      (Finset.sum_le_sum fun β hβ ↦ mul_le_mul_of_nonneg_left (hi_T β hβ) (hω β)).trans_eq
        (Finset.sum_mul _ _ _).symm
    have hcomb : (sx * e - sy) / (e ^ 2 - 1) + (sy * e - sx) / (e ^ 2 - 1) =
        (sx + sy) / (e + 1) := by field_simp [he2_sub.ne', he_add.ne']; ring
    have hsub1 : ω β₁ * i₁ + ω β₂ * i₂ ≤ (i₁ + i₂) / (1 + e) - ((sx + sy) / (e + 1)) * ilo := by
      rw [hω₁, hω₂]
      have h1 := mul_le_mul_of_nonneg_left (min_le_left i₁ i₂) hdx_nn
      have h2 := mul_le_mul_of_nonneg_left (min_le_right i₁ i₂) hdy_nn
      have halg : (1 / (1 + e) - (sx * e - sy) / (e ^ 2 - 1)) * i₁ +
          (1 / (1 + e) - (sy * e - sx) / (e ^ 2 - 1)) * i₂ =
          (i₁ + i₂) / (1 + e) - ((sx * e - sy) / (e ^ 2 - 1)) * i₁ -
            ((sy * e - sx) / (e ^ 2 - 1)) * i₂ := by ring
      rw [halg, ← hcomb]; linarith only [h1, h2]
    have h2σ : σ * (2 * ilo / (e + 1)) ≤ ((sx + sy) / (e + 1)) * ilo := by
      have hilo_nn : 0 ≤ ilo := le_trans (div_nonneg hM_pos.le he_pos.le) hilo_ge
      rw [show σ * (2 * ilo / (e + 1)) = (2 * σ / (e + 1)) * ilo by ring]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by linarith only [hsx_ge, hsy_ge]) he_add.le) hilo_nn
    have hneg : σ * (num3 - 2 * ilo / (e + 1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hσ_nn (sub_nonpos.mpr hmargin)
    rw [hsplit]
    have hfinal : ω β₁ * i₁ + ω β₂ * i₂ + ∑ β ∈ T, ω β * discreteObjCoeff p₀ s α β ≤
        (i₁ + i₂) / (1 + e) := by linarith only [hsub1, hsum_T, h2σ, hneg]
    exact hfinal

/-- LP maximization lemma: for any probability distribution `p₀` on `Fin d` (without assuming
`∀ x, 0 < p₀ x`) and centered nowhere-zero score `s`, there exists `α_bar > 0` such that for all
`0 ≤ α ≤ α_bar`, the staircase LP attains its exact maximum at an explicit two-support vector. -/
theorem discrete_lp_max {d : ℕ} {p₀ s : Fin d → ℝ}
    (hp₀ : IsProbDist p₀) (hcent : ∑ x : Fin d, p₀ x * s x = 0) (hs : ∀ x : Fin d, s x ≠ 0) :
    ∃ α_bar : ℝ, 0 < α_bar ∧
      ∀ {α : ℝ}, 0 ≤ α → α ≤ α_bar →
        (∀ {ω : Fin (2 ^ d) → ℝ}, (∀ β, 0 ≤ ω β) →
          (∀ x : Fin d, ∑ β : Fin (2 ^ d), ω β * staircaseVec d α β x = 1) →
          ∑ β : Fin (2 ^ d), ω β * discreteObjCoeff p₀ s α β ≤
            (1 / 4) * (∑ x : Fin d, p₀ x * |s x|) ^ 2 /
              (((1 - discreteNMax p₀ s) + Real.exp α * discreteNMax p₀ s) *
                (discreteNMax p₀ s + (1 - discreteNMax p₀ s) * Real.exp α))) ∧
        (∃ ω_bar : Fin (2 ^ d) → ℝ,
          (∀ β, 0 ≤ ω_bar β) ∧
          (∀ x : Fin d, ∑ β : Fin (2 ^ d), ω_bar β * staircaseVec d α β x = 1) ∧
          (Finset.univ.filter fun β ↦ 0 < ω_bar β).card = 2 ∧
          ∑ β : Fin (2 ^ d), ω_bar β * discreteObjCoeff p₀ s α β =
            (1 / 4) * (∑ x : Fin d, p₀ x * |s x|) ^ 2 /
              (((1 - discreteNMax p₀ s) + Real.exp α * discreteNMax p₀ s) *
                (discreteNMax p₀ s + (1 - discreteNMax p₀ s) * Real.exp α))) := by
  classical
  let S : Finset (Fin d) := Finset.univ.filter fun x : Fin d ↦ 0 < p₀ x
  let d' : ℕ := Fintype.card {x : Fin d // x ∈ S}
  let eS : {x : Fin d // x ∈ S} ≃ Fin d' := Fintype.equivFin {x : Fin d // x ∈ S}
  let ι : Fin d' → Fin d := fun j ↦ (eS.symm j).1
  have hsum_proj : ∀ f : Fin d → ℝ, (∀ x : Fin d, p₀ x = 0 → f x = 0) →
      ∑ j : Fin d', f (ι j) = ∑ x : Fin d, f x := fun f hf ↦ by
    calc ∑ j : Fin d', f (ι j)
        = ∑ x : {x : Fin d // x ∈ S}, f x.1 := Fintype.sum_equiv eS.symm _ _ (fun _ ↦ rfl)
      _ = ∑ x ∈ S, f x := Finset.sum_coe_sort S f
      _ = ∑ x : Fin d, f x := Finset.sum_subset (Finset.subset_univ S) fun x _ hxS ↦
          hf x (le_antisymm (le_of_not_gt (by simpa [S] using hxS)) (hp₀.nonneg x))
  let p₀' : Fin d' → ℝ := fun j ↦ p₀ (ι j)
  let s' : Fin d' → ℝ := fun j ↦ s (ι j)
  have hp₀'_pos : ∀ j : Fin d', 0 < p₀' j := fun j ↦ (Finset.mem_filter.mp (eS.symm j).2).2
  have hp₀' : IsProbDist p₀' := isProbDist_iff.mpr
    ⟨fun j ↦ (hp₀'_pos j).le, (hsum_proj p₀ fun _ h ↦ h).trans hp₀.sum_eq_one⟩
  have hcent' : ∑ j : Fin d', p₀' j * s' j = 0 :=
    (hsum_proj (fun x ↦ p₀ x * s x) fun x hx ↦ by simp [hx]).trans hcent
  have hnMax_eq : discreteNMax p₀' s' = discreteNMax p₀ s := by
    rw [discreteNMax_def, discreteNMax_def]
    exact hsum_proj (fun x ↦ if 0 < s x then p₀ x else 0) fun x hx ↦ by simp [hx]
  have habs_eq : ∑ j : Fin d', p₀' j * |s' j| = ∑ x : Fin d, p₀ x * |s x| :=
    hsum_proj (fun x ↦ p₀ x * |s x|) fun x hx ↦ by simp [hx]
  obtain ⟨α_bar, hα_bar_pos, hupper'⟩ :=
    discrete_lp_max_pos_upper hp₀' hp₀'_pos hcent' (fun j ↦ hs (ι j))
  refine ⟨α_bar, hα_bar_pos, fun {α} hα0 hα_le ↦ ⟨?_, ?_⟩⟩
  · intro ω hω hrow
    let proj : Fin (2 ^ d) → Fin (2 ^ d') :=
      fun β ↦ (staircaseSubsetEquiv d').symm (ι ⁻¹' staircasePosSet d β)
    have hproj_mem : ∀ (β : Fin (2 ^ d)) (j : Fin d'),
        j ∈ staircasePosSet d' (proj β) ↔ ι j ∈ staircasePosSet d β := fun β j ↦ by
      change j ∈ staircasePosSet d' (proj β) ↔ j ∈ ι ⁻¹' staircasePosSet d β
      rw [staircasePosSet_symm_eq]
    have hproj_vec : ∀ (β : Fin (2 ^ d)) (j : Fin d'),
        staircaseVec d' α (proj β) j = staircaseVec d α β (ι j) := fun β j ↦ by
      by_cases h : j ∈ staircasePosSet d' (proj β)
      · rw [staircaseVec_of_mem h, staircaseVec_of_mem ((hproj_mem β j).mp h)]
      · rw [staircaseVec_of_notMem h, staircaseVec_of_notMem (mt (hproj_mem β j).mpr h)]
    have hproj_nPlus : ∀ β : Fin (2 ^ d), discreteNPlus p₀' (proj β) = discreteNPlus p₀ β :=
      fun β ↦ by
        rw [discreteNPlus_def, discreteNPlus_def]
        exact (Finset.sum_congr rfl fun j _ ↦ by simp [hproj_mem β j, p₀']).trans
          (hsum_proj (fun x ↦ if x ∈ staircasePosSet d β then p₀ x else 0) fun x hx ↦ by simp [hx])
    have hproj_coeff : ∀ β : Fin (2 ^ d),
        discreteObjCoeff p₀' s' α (proj β) = discreteObjCoeff p₀ s α β := fun β ↦ by
      rw [discreteObjCoeff_def, discreteObjCoeff_def, hproj_nPlus β]; congr 2
      exact (Finset.sum_congr rfl fun j _ ↦ by simp [hproj_mem β j, p₀', s']).trans
        (hsum_proj (fun x ↦ if x ∈ staircasePosSet d β then s x * p₀ x else 0) fun x hx ↦ by
          simp [hx])
    let ω' : Fin (2 ^ d') → ℝ := fun γ ↦ ∑ β : Fin (2 ^ d), if proj β = γ then ω β else 0
    have hω'_nn : ∀ γ, 0 ≤ ω' γ := fun γ ↦
      Finset.sum_nonneg fun β _ ↦ by split_ifs <;> [exact hω β; exact le_rfl]
    have hpush : ∀ g : Fin (2 ^ d') → ℝ,
        ∑ γ : Fin (2 ^ d'), ω' γ * g γ = ∑ β : Fin (2 ^ d), ω β * g (proj β) := fun g ↦ by
      calc ∑ γ, ω' γ * g γ
          = ∑ γ, ∑ β, (if proj β = γ then ω β * g γ else 0) := Finset.sum_congr rfl fun γ _ ↦ by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun β _ ↦ by split_ifs <;> simp
        _ = ∑ β, ∑ γ, (if proj β = γ then ω β * g γ else 0) := Finset.sum_comm
        _ = ∑ β, ω β * g (proj β) := Finset.sum_congr rfl fun β _ ↦ by simp
    have hrow' : ∀ j : Fin d', ∑ γ : Fin (2 ^ d'), ω' γ * staircaseVec d' α γ j = 1 := fun j ↦ by
      rw [hpush (fun γ ↦ staircaseVec d' α γ j)]
      exact (Finset.sum_congr rfl fun β _ ↦ by rw [hproj_vec β j]).trans (hrow (ι j))
    have hobj_eq : ∑ β : Fin (2 ^ d), ω β * discreteObjCoeff p₀ s α β =
        ∑ γ : Fin (2 ^ d'), ω' γ * discreteObjCoeff p₀' s' α γ := by
      rw [hpush]; exact Finset.sum_congr rfl fun β _ ↦ by rw [hproj_coeff β]
    rw [hobj_eq, ← hnMax_eq, ← habs_eq]
    exact hupper' hα0 hα_le hω'_nn hrow'
  · let β₁ : Fin (2 ^ d) := (staircaseSubsetEquiv d).symm {x : Fin d | 0 < s x}
    let β₂ : Fin (2 ^ d) := (staircaseSubsetEquiv d).symm {x : Fin d | s x < 0}
    have hF₁ : staircasePosSet d β₁ = {x : Fin d | 0 < s x} := staircasePosSet_symm_eq d _
    have hF₂ : staircasePosSet d β₂ = {x : Fin d | s x < 0} := staircasePosSet_symm_eq d _
    have hIoo := (nMax_mem_Ioo hp₀ hcent hs).1
    have hβ₁₂ : β₁ ≠ β₂ := fun heq ↦ by
      have h0 : discreteNMax p₀ s = 0 := by
        rw [discreteNMax_def]
        refine Finset.sum_eq_zero fun x _ ↦ ite_eq_right_iff.mpr fun hx ↦ ?_
        have hmem : x ∈ staircasePosSet d β₂ := by rw [← heq, hF₁]; exact hx
        rw [hF₂] at hmem; linarith [show s x < 0 from hmem]
      linarith
    let c : ℝ := 1 / (1 + Real.exp α)
    have hc_pos : 0 < c := div_pos one_pos (by linarith [Real.exp_pos α])
    let ω_bar : Fin (2 ^ d) → ℝ := fun β ↦ if β = β₁ ∨ β = β₂ then c else 0
    have hsum_pair : ∀ f : Fin (2 ^ d) → ℝ,
        ∑ β : Fin (2 ^ d), ω_bar β * f β = c * f β₁ + c * f β₂ := fun f ↦ by
      have h1 : β₂ ∈ (Finset.univ : Finset (Fin (2 ^ d))).erase β₁ :=
        Finset.mem_erase.mpr ⟨hβ₁₂.symm, Finset.mem_univ β₂⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ β₁), ← Finset.add_sum_erase _ _ h1]
      have hrest : ∑ β ∈ (Finset.univ.erase β₁).erase β₂, ω_bar β * f β = 0 :=
        Finset.sum_eq_zero fun β hβ ↦ by
          have hne2 : β ≠ β₂ := (Finset.mem_erase.mp hβ).1
          have hne1 : β ≠ β₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hβ).2).1
          simp [ω_bar, hne1, hne2]
      rw [hrest, add_zero]; simp [ω_bar]
    refine ⟨ω_bar, fun β ↦ by dsimp only [ω_bar]; split_ifs <;> [exact hc_pos.le; exact le_rfl],
      fun x ↦ ?_, ?_, ?_⟩
    · rw [hsum_pair]
      have hden : 1 + Real.exp α ≠ 0 := by linarith [Real.exp_pos α]
      rcases lt_or_gt_of_ne (hs x) with hlt | hgt
      · rw [staircaseVec_of_notMem (by rw [hF₁]; exact not_lt.mpr hlt.le),
          staircaseVec_of_mem (by rw [hF₂]; exact hlt)]
        dsimp only [c]; field_simp [hden]
      · rw [staircaseVec_of_mem (by rw [hF₁]; exact hgt),
          staircaseVec_of_notMem (by rw [hF₂]; exact not_lt.mpr hgt.le)]
        dsimp only [c]; field_simp [hden]; ring
    · have hsupp : (Finset.univ.filter fun β ↦ 0 < ω_bar β) = {β₁, β₂} := by
        ext β
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, ω_bar]
        split_ifs with h <;> [exact iff_of_true hc_pos h; exact iff_of_false (lt_irrefl 0) h]
      rw [hsupp, Finset.card_pair hβ₁₂]
    · rw [hsum_pair, ← add_objCoeff_div_one_add_exp hp₀ hcent hs α]; dsimp only [c]; ring

end DiscreteLPMax

/-! ### Section 4: Lower Bound, Upper Bound, and Main Theorem -/

section DiscreteMainTheorems

/-- Explicit two-output extremal binary `α`-LDP channel sending `{x | 0 < s x}` to
`(e^α / (1 + e^α), 1 / (1 + e^α))` and `{x | s x ≤ 0}` to `(1 / (1 + e^α), e^α / (1 + e^α))`. -/
noncomputable def optBinaryChannel {𝒳 : Type*} (s : 𝒳 → ℝ) (α : ℝ) (x : 𝒳) (b : Bool) : ℝ :=
  by classical
  exact if 0 < s x then
    if b then Real.exp α / (1 + Real.exp α) else 1 / (1 + Real.exp α)
  else
    if b then 1 / (1 + Real.exp α) else Real.exp α / (1 + Real.exp α)

/-- Definitional equality for `optBinaryChannel`. -/
lemma optBinaryChannel_def {𝒳 : Type*} (s : 𝒳 → ℝ) (α : ℝ) (x : 𝒳) (b : Bool) :
    optBinaryChannel s α x b =
      (by classical
        exact if 0 < s x then
          if b then Real.exp α / (1 + Real.exp α) else 1 / (1 + Real.exp α)
        else
          if b then 1 / (1 + Real.exp α) else Real.exp α / (1 + Real.exp α)) := by rfl

/-- `optBinaryChannel s α` is a discrete Markov kernel for all `α : ℝ`. -/
theorem optBinaryChannel_isDiscreteMarkovKernel {𝒳 : Type*} (s : 𝒳 → ℝ) (α : ℝ) :
    IsDiscreteMarkovKernel (optBinaryChannel s α) := by
  classical
  have he_pos : 0 < Real.exp α := Real.exp_pos α
  have hden_pos : 0 < 1 + Real.exp α := by linarith
  rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
  refine ⟨fun x b ↦ ?_, fun x ↦ ?_⟩
  · rw [optBinaryChannel_def]; split_ifs <;> positivity
  · rw [Fintype.sum_bool, optBinaryChannel_def, optBinaryChannel_def]
    simp only [↓reduceIte, Bool.false_eq_true]
    split_ifs
    · field_simp [hden_pos.ne']; ring
    · field_simp [hden_pos.ne']

/-- `optBinaryChannel s α` is a discrete `α`-LDP mechanism for all `α ≥ 0`. -/
theorem optBinaryChannel_isDiscreteAlphaLDP {𝒳 : Type*} (s : 𝒳 → ℝ)
    {α : ℝ} (hα : 0 ≤ α) : IsDiscreteAlphaLDP (optBinaryChannel s α) α := by
  classical
  refine ⟨optBinaryChannel_isDiscreteMarkovKernel s α, fun x x' b ↦ ?_⟩
  have he_ge : 1 ≤ Real.exp α := Real.one_le_exp hα
  have hden_pos : 0 < 1 + Real.exp α := by linarith [Real.exp_pos α]
  rw [optBinaryChannel_def, optBinaryChannel_def]
  have hle : ∀ a c : ℝ, a ≤ Real.exp α * c →
      a / (1 + Real.exp α) ≤ Real.exp α * (c / (1 + Real.exp α)) := fun a c h ↦ by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h hden_pos.le
  split_ifs <;> exact hle _ _ (by nlinarith)

/-- `optBinaryChannel s α` is extremal (`IsDiscreteExtremal`) for all `α : ℝ`. -/
theorem optBinaryChannel_isDiscreteExtremal {𝒳 : Type*} (s : 𝒳 → ℝ) (α : ℝ) :
    IsDiscreteExtremal (optBinaryChannel s α) α := by
  classical
  have he_pos : 0 < Real.exp α := Real.exp_pos α
  have hden_pos : 0 < 1 + Real.exp α := by linarith
  intro b x x'; right; rw [optBinaryChannel_def, optBinaryChannel_def]
  have hpos1 : 0 < 1 / (1 + Real.exp α) := div_pos one_pos hden_pos
  have hpos2 : 0 < Real.exp α / (1 + Real.exp α) := div_pos he_pos hden_pos
  have hneg_mul : Real.exp (-α) * (Real.exp α / (1 + Real.exp α)) = 1 / (1 + Real.exp α) := by
    rw [Real.exp_neg]; field_simp [he_pos.ne', hden_pos.ne']
  have hpos_mul : Real.exp α * (1 / (1 + Real.exp α)) = Real.exp α / (1 + Real.exp α) := by
    field_simp [hden_pos.ne']
  split_ifs <;> first
    | exact ⟨hpos2, Or.inr (Or.inl rfl)⟩ | exact ⟨hpos1, Or.inr (Or.inl rfl)⟩
    | exact ⟨hpos1, Or.inr (Or.inr hpos_mul.symm)⟩ | exact ⟨hpos2, Or.inl hneg_mul.symm⟩

/-- Exact Fisher information attained by `optBinaryChannel s α` (for all `α : ℝ` and without
requiring `s x ≠ 0`). -/
theorem toReal_fisherInfo_optBinaryChannel {𝒳 : Type*} [Fintype 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] {P : ℝ → Measure 𝒳} {p₀ s : 𝒳 → ℝ} {θ₀ : ℝ}
    (hp₀ : ∀ x, 0 ≤ p₀ x) (hPθ₀ : P θ₀ = discretePMFMeasure p₀)
    {u : Lp ℝ 2 (P θ₀)} (hP : HasScoreAt P θ₀ u) (hu : (u : 𝒳 → ℝ) =ᵐ[P θ₀] s) (α : ℝ) :
    (fisherInfo
      (fun t ↦ discreteKernelToKernel (optBinaryChannel_isDiscreteMarkovKernel s α) ∘ₘ P t)
      θ₀).toReal = discreteMaxInfo p₀ s α := by
  classical
  have hprob : IsProbDist p₀ := isProbDist_of_hasScoreAt hp₀ hPθ₀ hP
  have hcent : ∑ x : 𝒳, p₀ x * s x = 0 := sum_mul_score_eq_zero_of_hasScoreAt hp₀ hPθ₀ hP hu
  let q := optBinaryChannel s α
  have hq : IsDiscreteMarkovKernel q := optBinaryChannel_isDiscreteMarkovKernel s α
  set e := Real.exp α; set n := discreteNMax p₀ s; set S_abs := ∑ x : 𝒳, p₀ x * |s x|
  have he_pos : 0 < e := Real.exp_pos α
  have h1e_pos : 0 < 1 + e := by linarith
  have hn_Icc : 0 ≤ n ∧ n ≤ 1 := discreteNMax_mem_Icc hprob s
  set D₁ := (1 - n) + e * n; set D₂ := n + (1 - n) * e
  have hD₁_pos : 0 < D₁ := by
    dsimp only [D₁]; rcases eq_or_lt_of_le hn_Icc.1 with h0 | hpos
    · rw [← h0]; linarith
    · nlinarith [hn_Icc.2]
  have hD₂_pos : 0 < D₂ := by
    dsimp only [D₂]; rcases eq_or_lt_of_le (sub_nonneg.mpr hn_Icc.2) with h0 | hpos
    · rw [show n = 1 by linarith]; linarith
    · nlinarith [hn_Icc.1]
  have hm_true : discretePublicMarginal p₀ q true = D₁ / (1 + e) := by
    rw [discretePublicMarginal_apply]
    calc ∑ x : 𝒳, p₀ x * q x true
        = ∑ x : 𝒳, (1 / (1 + e)) * (p₀ x + (e - 1) * (if 0 < s x then p₀ x else 0)) :=
          Finset.sum_congr rfl fun x _ ↦ by
            simp only [q, optBinaryChannel_def, ↓reduceIte]; split_ifs <;> ring
      _ = D₁ / (1 + e) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hprob.sum_eq_one,
            ← discreteNMax_def]; dsimp only [D₁, n]; ring
  have hm_false : discretePublicMarginal p₀ q false = D₂ / (1 + e) := by
    rw [discretePublicMarginal_apply]
    calc ∑ x : 𝒳, p₀ x * q x false
        = ∑ x : 𝒳, (1 / (1 + e)) * (e * p₀ x - (e - 1) * (if 0 < s x then p₀ x else 0)) :=
          Finset.sum_congr rfl fun x _ ↦ by
            simp only [q, optBinaryChannel_def, Bool.false_eq_true, ↓reduceIte]
            split_ifs <;> ring
      _ = D₂ / (1 + e) := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            hprob.sum_eq_one, ← discreteNMax_def]; dsimp only [D₂, n]; ring
  have hnum_true : ∑ x : 𝒳, s x * q x true * p₀ x = ((e - 1) / (1 + e)) * ((1 / 2) * S_abs) := by
    calc ∑ x : 𝒳, s x * q x true * p₀ x
        = ∑ x : 𝒳, ((1 / (1 + e)) * (p₀ x * s x) +
            ((e - 1) / (1 + e)) * (if 0 < s x then s x * p₀ x else 0)) :=
          Finset.sum_congr rfl fun x _ ↦ by
            simp only [q, optBinaryChannel_def, ↓reduceIte]; split_ifs <;> ring
      _ = ((e - 1) / (1 + e)) * ((1 / 2) * S_abs) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hcent, mul_zero,
            zero_add, sum_pos_mul_eq_half_sum_abs hcent]
  have hnum_false : ∑ x : 𝒳, s x * q x false * p₀ x =
      -((e - 1) / (1 + e)) * ((1 / 2) * S_abs) := by
    calc ∑ x : 𝒳, s x * q x false * p₀ x
        = ∑ x : 𝒳, ((e / (1 + e)) * (p₀ x * s x) -
            ((e - 1) / (1 + e)) * (if 0 < s x then s x * p₀ x else 0)) :=
          Finset.sum_congr rfl fun x _ ↦ by
            simp only [q, optBinaryChannel_def, Bool.false_eq_true, ↓reduceIte]
            split_ifs <;> ring
      _ = -((e - 1) / (1 + e)) * ((1 / 2) * S_abs) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hcent, mul_zero,
            zero_sub, sum_pos_mul_eq_half_sum_abs hcent]; ring
  rw [toReal_fisherInfo_discrete_bind hp₀ hPθ₀ hP hu hq, Fintype.sum_bool,
    discretePublicScore_of_pos (by rw [hm_true]; exact div_pos hD₁_pos h1e_pos),
    discretePublicScore_of_pos (by rw [hm_false]; exact div_pos hD₂_pos h1e_pos),
    hm_true, hm_false, hnum_true, hnum_false, discreteMaxInfo_def]
  have hDsum : D₁ + D₂ = 1 + e := by dsimp only [D₁, D₂]; ring
  have hgoal_rhs : ((Real.exp α - 1) ^ 2 / 4) * (∑ x : 𝒳, p₀ x * |s x|) ^ 2 /
      (((1 - discreteNMax p₀ s) + Real.exp α * discreteNMax p₀ s) *
        (discreteNMax p₀ s + (1 - discreteNMax p₀ s) * Real.exp α)) =
      ((e - 1) ^ 2 / 4) * S_abs ^ 2 / (D₁ * D₂) := rfl
  rw [hgoal_rhs]; field_simp [hD₁_pos.ne', hD₂_pos.ne', h1e_pos.ne']
  linear_combination ((e - 1) ^ 2 * S_abs ^ 2 * (1 + e)) * hDsum

/-- Lower bound: for every `α ≥ 0` (without requiring `s x ≠ 0`), there exists an extremal
two-output `α`-LDP mechanism `q : 𝒳 → Bool → ℝ` attaining `discreteMaxInfo p₀ s α`. -/
theorem discrete_fisher_lower_bound {𝒳 : Type*} [Fintype 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] {P : ℝ → Measure 𝒳} {p₀ s : 𝒳 → ℝ} {θ₀ : ℝ}
    (hp₀ : ∀ x, 0 ≤ p₀ x) (hPθ₀ : P θ₀ = discretePMFMeasure p₀)
    {u : Lp ℝ 2 (P θ₀)} (hP : HasScoreAt P θ₀ u) (hu : (u : 𝒳 → ℝ) =ᵐ[P θ₀] s)
    {α : ℝ} (hα : 0 ≤ α) :
    ∃ (q : 𝒳 → Bool → ℝ) (hq : IsDiscreteAlphaLDP q α),
      IsDiscreteExtremal q α ∧
      (fisherInfo (fun t ↦ discreteKernelToKernel hq.1 ∘ₘ P t) θ₀).toReal =
        discreteMaxInfo p₀ s α :=
  ⟨optBinaryChannel s α, optBinaryChannel_isDiscreteAlphaLDP s hα,
    optBinaryChannel_isDiscreteExtremal s α,
    toReal_fisherInfo_optBinaryChannel hp₀ hPθ₀ hP hu α⟩

/-- Universe-polymorphic lower bound on `ULift.{v} Bool`, used to derive the `sSup` identity over
arbitrary output universe `Type v`. -/
theorem discrete_fisher_lower_bound_ulift.{u, v} {𝒳 : Type u} [Fintype 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] {P : ℝ → Measure 𝒳} {p₀ s : 𝒳 → ℝ} {θ₀ : ℝ}
    (hp₀ : ∀ x, 0 ≤ p₀ x) (hPθ₀ : P θ₀ = discretePMFMeasure p₀)
    {u : Lp ℝ 2 (P θ₀)} (hP : HasScoreAt P θ₀ u) (hu : (u : 𝒳 → ℝ) =ᵐ[P θ₀] s)
    {α : ℝ} (hα : 0 ≤ α) :
    ∃ (𝒵 : Type v) (_ : Fintype 𝒵) (_ : MeasurableSpace 𝒵) (_ : MeasurableSingletonClass 𝒵)
      (q : 𝒳 → 𝒵 → ℝ) (hq : IsDiscreteAlphaLDP q α),
      IsDiscreteExtremal q α ∧
      (fisherInfo (fun t ↦ discreteKernelToKernel hq.1 ∘ₘ P t) θ₀).toReal =
        discreteMaxInfo p₀ s α := by
  let instM : MeasurableSpace (ULift.{v} Bool) := ⊤
  have instMS : MeasurableSingletonClass (ULift.{v} Bool) := ⟨fun _ ↦ trivial⟩
  let q : 𝒳 → ULift.{v} Bool → ℝ := fun x z ↦ optBinaryChannel s α x z.down
  have hq0 := optBinaryChannel_isDiscreteAlphaLDP s hα
  have hq : IsDiscreteAlphaLDP q α :=
    ⟨isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one.mpr ⟨fun x z ↦ hq0.nonneg x z.down,
      fun x ↦ (Fintype.sum_equiv Equiv.ulift _ _ fun _ ↦ rfl).trans (hq0.sum_eq_one x)⟩,
      fun x x' z ↦ hq0.le_exp_mul x x' z.down⟩
  have hfi : (fisherInfo (fun t ↦ discreteKernelToKernel hq.1 ∘ₘ P t) θ₀).toReal =
      discreteMaxInfo p₀ s α := by
    rw [toReal_fisherInfo_discrete_bind hp₀ hPθ₀ hP hu hq.1,
      ← toReal_fisherInfo_optBinaryChannel hp₀ hPθ₀ hP hu α,
      toReal_fisherInfo_discrete_bind hp₀ hPθ₀ hP hu hq0.1]
    exact Fintype.sum_equiv Equiv.ulift _ _ fun z ↦ by
      simp only [Equiv.ulift_apply, discretePublicMarginal_apply, discretePublicScore_def, q]
  exact ⟨ULift.{v} Bool, inferInstance, instM, instMS, q, hq,
    fun z x x' ↦ optBinaryChannel_isDiscreteExtremal s α z.down x x', hfi⟩

/-- Upper bound: when `s x ≠ 0` for all `x ∈ 𝒳`, there exists `α_bar > 0` independent of `𝒵` and
`q` such that every discrete `α`-LDP mechanism with `α ≤ α_bar` satisfies
`I(q ∘ P) ≤ discreteMaxInfo p₀ s α`. -/
theorem discrete_fisher_upper_bound.{u, v} {𝒳 : Type u} [Fintype 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] {P : ℝ → Measure 𝒳} {p₀ s : 𝒳 → ℝ} {θ₀ : ℝ}
    (hp₀ : ∀ x, 0 ≤ p₀ x) (hPθ₀ : P θ₀ = discretePMFMeasure p₀)
    {u : Lp ℝ 2 (P θ₀)} (hP : HasScoreAt P θ₀ u) (hu : (u : 𝒳 → ℝ) =ᵐ[P θ₀] s)
    (hs : ∀ x : 𝒳, s x ≠ 0) :
    ∃ α_bar : ℝ, 0 < α_bar ∧
      ∀ {𝒵 : Type v} [Fintype 𝒵] [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
        {α : ℝ}, α ≤ α_bar → ∀ {q : 𝒳 → 𝒵 → ℝ} (hq : IsDiscreteAlphaLDP q α),
        (fisherInfo (fun t ↦ discreteKernelToKernel hq.1 ∘ₘ P t) θ₀).toReal ≤
          discreteMaxInfo p₀ s α := by
  classical
  have hprob : IsProbDist p₀ := isProbDist_of_hasScoreAt hp₀ hPθ₀ hP
  have hcent : ∑ x : 𝒳, p₀ x * s x = 0 := sum_mul_score_eq_zero_of_hasScoreAt hp₀ hPθ₀ hP hu
  have hnt : Nontrivial 𝒳 := (nMax_mem_Ioo hprob hcent hs).2
  let e := Fintype.equivFin 𝒳; let p₀' := p₀ ∘ e.symm; let s' := s ∘ e.symm
  have hp₀' : IsProbDist p₀' := (isProbDist_comp_equiv_iff e.symm).mpr hprob
  have hcent' : ∑ j : Fin (Fintype.card 𝒳), p₀' j * s' j = 0 := by
    rw [← hcent]; exact (Fintype.sum_equiv e _ _ (fun x ↦ by simp [p₀', s'])).symm
  have hnMax_eq : discreteNMax p₀' s' = discreteNMax p₀ s := by
    rw [discreteNMax_def, discreteNMax_def]
    exact (Fintype.sum_equiv e _ _ (fun x ↦ by simp [p₀', s'])).symm
  have habs_eq : ∑ j : Fin (Fintype.card 𝒳), p₀' j * |s' j| = ∑ x : 𝒳, p₀ x * |s x| :=
    (Fintype.sum_equiv e _ _ (fun x ↦ by simp [p₀', s'])).symm
  obtain ⟨α_bar, hα_bar_pos, hlp⟩ := discrete_lp_max hp₀' hcent' (fun j ↦ hs (e.symm j))
  refine ⟨α_bar, hα_bar_pos, fun {𝒵} _ _ _ {α} hα_le {q} hq ↦ ?_⟩
  have hα0 : 0 ≤ α := hq.nonneg_alpha
  obtain ⟨ω, q₁, q₂, hq₁_ldp, _, hq₂_m, hcomp, ⟨hω_nn, _, _⟩, hq₁_repr⟩ :=
    discrete_factorization hq
  have : IsProbabilityMeasure (P θ₀) := hP.isProbabilityMeasure
  have hdpi := toReal_fisherInfo_compKernel_le hq₁_ldp.1 hq₂_m hq.1 hcomp
    (hP.bind (discreteKernelToKernel hq₁_ldp.1)) (hP.bind (discreteKernelToKernel hq.1))
  have hext := toReal_fisherInfo_extremal e hp₀ hPθ₀ hP hu hα0 hω_nn hq₁_ldp.1 hq₁_repr
  have hrow : ∀ j : Fin (Fintype.card 𝒳),
      ∑ β : Fin (2 ^ Fintype.card 𝒳), ω β * staircaseVec (Fintype.card 𝒳) α β j = 1 := fun j ↦ by
    simpa only [hq₁_repr, e, Equiv.apply_symm_apply] using hq₁_ldp.sum_eq_one (e.symm j)
  have hbound := (hlp hα0 hα_le).1 hω_nn hrow
  rw [hnMax_eq, habs_eq] at hbound
  calc (fisherInfo (fun t ↦ discreteKernelToKernel hq.1 ∘ₘ P t) θ₀).toReal
      ≤ (Real.exp α - 1) ^ 2 * ∑ β, ω β * discreteObjCoeff p₀' s' α β := hdpi.trans_eq hext
    _ ≤ (Real.exp α - 1) ^ 2 *
          ((1 / 4) * (∑ x : 𝒳, p₀ x * |s x|) ^ 2 /
            (((1 - discreteNMax p₀ s) + Real.exp α * discreteNMax p₀ s) *
              (discreteNMax p₀ s + (1 - discreteNMax p₀ s) * Real.exp α))) :=
        mul_le_mul_of_nonneg_left hbound (sq_nonneg _)
    _ = discreteMaxInfo p₀ s α := by rw [discreteMaxInfo_def]; ring

/-- Main finite-domain theorem: for a finite discrete DQM model with nowhere-zero score `s`,
`discreteNMax p₀ s ∈ (0, 1)` and there exists `α_bar > 0` (independent of `q`) such that for every
`0 ≤ α ≤ α_bar`, `discreteMaxInfo p₀ s α` is the exact maximum Fisher information over all
discrete `α`-LDP mechanisms, attained by an explicit two-output extremal binary channel. -/
theorem discrete_fisher_max_eq.{u, v} {𝒳 : Type u} [Fintype 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] {P : ℝ → Measure 𝒳} {p₀ s : 𝒳 → ℝ} {θ₀ : ℝ}
    (hp₀ : ∀ x, 0 ≤ p₀ x) (hPθ₀ : P θ₀ = discretePMFMeasure p₀)
    {u : Lp ℝ 2 (P θ₀)} (hP : HasScoreAt P θ₀ u) (hu : (u : 𝒳 → ℝ) =ᵐ[P θ₀] s)
    (hs : ∀ x : 𝒳, s x ≠ 0) :
    (0 < discreteNMax p₀ s ∧ discreteNMax p₀ s < 1) ∧
    ∃ α_bar : ℝ, 0 < α_bar ∧
      ∀ {α : ℝ}, 0 ≤ α → α ≤ α_bar →
        (∀ {𝒵 : Type v} [Fintype 𝒵] [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
          {q : 𝒳 → 𝒵 → ℝ} (hq : IsDiscreteAlphaLDP q α),
          (fisherInfo (fun t ↦ discreteKernelToKernel hq.1 ∘ₘ P t) θ₀).toReal ≤
            discreteMaxInfo p₀ s α) ∧
        (∃ (q : 𝒳 → Bool → ℝ) (hq : IsDiscreteAlphaLDP q α),
          IsDiscreteExtremal q α ∧
          (fisherInfo (fun t ↦ discreteKernelToKernel hq.1 ∘ₘ P t) θ₀).toReal =
            discreteMaxInfo p₀ s α) := by
  have hprob : IsProbDist p₀ := isProbDist_of_hasScoreAt hp₀ hPθ₀ hP
  have hcent : ∑ x : 𝒳, p₀ x * s x = 0 := sum_mul_score_eq_zero_of_hasScoreAt hp₀ hPθ₀ hP hu
  obtain ⟨α_bar, hα_bar_pos, hup⟩ := discrete_fisher_upper_bound.{u, v} hp₀ hPθ₀ hP hu hs
  exact ⟨(nMax_mem_Ioo hprob hcent hs).1, α_bar, hα_bar_pos, fun hα0 hα_le ↦
    ⟨fun hq ↦ hup hα_le hq, discrete_fisher_lower_bound hp₀ hPθ₀ hP hu hα0⟩⟩

/-- Supremum formulation of `discrete_fisher_max_eq`: for every `0 ≤ α ≤ α_bar`, the supremum of
`(fisherInfo (q ∘ P) θ₀).toReal` over all finite discrete `α`-LDP channels `q : 𝒳 → 𝒵 → ℝ`
equals `discreteMaxInfo p₀ s α`. -/
theorem discrete_fisher_sSup_eq.{u, v} {𝒳 : Type u} [Fintype 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] {P : ℝ → Measure 𝒳} {p₀ s : 𝒳 → ℝ} {θ₀ : ℝ}
    (hp₀ : ∀ x, 0 ≤ p₀ x) (hPθ₀ : P θ₀ = discretePMFMeasure p₀)
    {u : Lp ℝ 2 (P θ₀)} (hP : HasScoreAt P θ₀ u) (hu : (u : 𝒳 → ℝ) =ᵐ[P θ₀] s)
    (hs : ∀ x : 𝒳, s x ≠ 0) :
    ∃ α_bar : ℝ, 0 < α_bar ∧
      ∀ {α : ℝ}, 0 ≤ α → α ≤ α_bar →
        sSup { r : ℝ | ∃ (𝒵 : Type v) (_ : Fintype 𝒵) (_ : MeasurableSpace 𝒵)
            (_ : MeasurableSingletonClass 𝒵) (q : 𝒳 → 𝒵 → ℝ) (hq : IsDiscreteAlphaLDP q α),
            r = (fisherInfo (fun t ↦ discreteKernelToKernel hq.1 ∘ₘ P t) θ₀).toReal } =
          discreteMaxInfo p₀ s α := by
  obtain ⟨α_bar, hα_bar_pos, hup⟩ := discrete_fisher_upper_bound.{u, v} hp₀ hPθ₀ hP hu hs
  refine ⟨α_bar, hα_bar_pos, fun {α} hα0 hα_le ↦ IsGreatest.csSup_eq ⟨?_, ?_⟩⟩
  · obtain ⟨𝒵, instF, instM, instMS, q, hq, _, hfi⟩ :=
      discrete_fisher_lower_bound_ulift.{u, v} hp₀ hPθ₀ hP hu hα0
    exact ⟨𝒵, instF, instM, instMS, q, hq, hfi.symm⟩
  · rintro r ⟨𝒵, _, _, _, q, hq, rfl⟩
    exact hup hα_le hq

end DiscreteMainTheorems

/-! ### Section 5: Nontrivial Parametric Model Witness -/

section Witness

/-- Concrete nontrivial witness verifying joint satisfiability of all hypotheses of
`discrete_fisher_max_eq` on the asymmetric Bernoulli family at `θ₀ = 1 / 3`, with
`discreteNMax p₀ s = 1 / 3` and strictly positive maximal private Fisher information for `α > 0`.
-/
theorem exists_discrete_fisher_max_witness :
    ∃ (P : ℝ → Measure Bool) (p₀ s : Bool → ℝ) (θ₀ : ℝ) (u : Lp ℝ 2 (P θ₀)),
      (∀ x, 0 ≤ p₀ x) ∧ P θ₀ = discretePMFMeasure p₀ ∧ HasScoreAt P θ₀ u ∧
      (u : Bool → ℝ) =ᵐ[P θ₀] s ∧ (∀ x : Bool, s x ≠ 0) ∧
      discreteNMax p₀ s = 1 / 3 ∧ ∀ α : ℝ, 0 < α → 0 < discreteMaxInfo p₀ s α := by
  let θ₀ : ℝ := 1 / 3
  have hθ₀ : θ₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [θ₀], by norm_num [θ₀]⟩
  let p₀ : Bool → ℝ := fun b ↦ if b then 1 / 3 else 2 / 3
  let s : Bool → ℝ := bernoulliScoreFun θ₀
  have hPθ₀ : bernoulliParamMeasure θ₀ = discretePMFMeasure p₀ := by
    ext A _
    rw [bernoulliParamMeasure_def, discretePMFMeasure_apply, tsum_fintype, Fintype.sum_bool]
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply]
    by_cases ht : true ∈ A <;> by_cases hf : false ∈ A <;> simp [ht, hf, θ₀, p₀] <;> norm_num
  have hnMax : discreteNMax p₀ s = 1 / 3 := by
    classical
    rw [discreteNMax_def, Fintype.sum_bool]
    simp only [s, bernoulliScoreFun_true, bernoulliScoreFun_false, θ₀, p₀]; norm_num
  refine ⟨bernoulliParamMeasure, p₀, s, θ₀, bernoulliScore θ₀,
    fun b ↦ by cases b <;> norm_num [p₀], hPθ₀, hasScoreAt_bernoulliParamMeasure hθ₀,
    coeFn_bernoulliScore θ₀,
    fun b ↦ by cases b <;> simp [s, bernoulliScoreFun_true, bernoulliScoreFun_false, θ₀]; norm_num,
    hnMax, fun α hα ↦ ?_⟩
  rw [discreteMaxInfo_def, hnMax, Fintype.sum_bool]
  simp only [s, bernoulliScoreFun_true, bernoulliScoreFun_false, θ₀, p₀, ↓reduceIte,
    Bool.false_eq_true]
  have he : 1 < Real.exp α := Real.one_lt_exp_iff.mpr hα
  have habs : (1 / 3 : ℝ) * |(1 / 3 : ℝ)⁻¹| + 2 / 3 * |-(1 - 1 / 3 : ℝ)⁻¹| = 2 := by norm_num
  rw [habs]
  exact div_pos (by nlinarith) (mul_pos (by linarith) (by linarith))

end Witness

end Papers.arxiv_2507_21769
