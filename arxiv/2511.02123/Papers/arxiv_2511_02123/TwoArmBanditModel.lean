module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuheng Li, Quanquan Gu, "Variance-Aware
   Feel-Good Thompson Sampling for Contextual Bandits", arXiv:2511.02123 (v1),
   https://arxiv.org/abs/2511.02123. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2511_02123.LinearBandits
public import Papers.arxiv_2511_02123.PosteriorSampling

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Concrete Two-Round `d = 2` Linear Contextual Bandit `FGTS-VA` Probability Model

Explicit finite-state two-round `d = 2` linear contextual bandit probability space executing
Variance-Aware Feel-Good Thompson Sampling (`FGTS-VA`, Algorithm 1, Eq. (4.1)) with
heterogeneous Rademacher noise scales (`σ₀ = 1/2`, `σ₁ = 1`) from Xuheng Li and Quanquan Gu,
*Variance-Aware Feel-Good Thompson Sampling for Contextual Bandits* (`arXiv:2511.02123v1`).

## Main declarations

* `Papers.arxiv_2511_02123.twoArmPhi`, `Papers.arxiv_2511_02123.twoArmThetaSet`,
  `Papers.arxiv_2511_02123.twoArmRewardClass`: two-arm `d = 2` linear contextual bandit class
  on unit-norm standard-basis features and parameters $\{e_0, e_1\} \subseteq \overline{B}(0, 1)$.
* `Papers.arxiv_2511_02123.TwoArmSampleSpace`, `Papers.arxiv_2511_02123.twoArmMeasure`,
  `Papers.arxiv_2511_02123.isProbabilityMeasure_twoArmMeasure`: explicit two-round trajectory
  sample space and exact probability law executing `FGTS-VA`.
* `Papers.arxiv_2511_02123.hasCondDistrib_twoArmSample`: proof that `twoArmSample t` has exact
  regular conditional distribution `fgtsVaPosterior ... t` given `twoArmHistFiltration t`.
* `Papers.arxiv_2511_02123.isCondSubgaussianNoise_twoArmEps`: proof that the heterogeneous
  Rademacher noise `twoArmEps s` is conditionally `twoArmSigma s ^ 2`-sub-Gaussian given
  `twoArmActFiltration s`.

## Source correspondence

* `camera_ready.tex`:
  * Section 3.1, Assumption 3.1:
    `isCondSubgaussianNoise_twoArmEps`.
  * Section 4, Algorithm 1 & Eq. (4.1) (`\label{alg:FGTSVA}`,
    lines 297–315): `twoArmMeasure`, `isProbabilityMeasure_twoArmMeasure`,
    `hasCondDistrib_twoArmSample`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_02123

open InformationTheory MeasureTheory ProbabilityTheory Real
open scoped ENNReal

/-! ### Finite-Sum Measure Helpers -/

section Helpers

private lemma finset_sum_measure_apply {ι Ω : Type*} [MeasurableSpace Ω]
    (s : Finset ι) (ν : ι → Measure Ω) (S : Set Ω) :
    (∑ i ∈ s, ν i) S = ∑ i ∈ s, ν i S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private lemma lintegral_finset_sum_measure_aux {ι Ω : Type*} [MeasurableSpace Ω]
    (s : Finset ι) (ν : ι → Measure Ω) (φ : Ω → ℝ≥0∞) :
    ∫⁻ ω, φ ω ∂(∑ i ∈ s, ν i) = ∑ i ∈ s, ∫⁻ ω, φ ω ∂(ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, lintegral_add_measure, ih, Finset.sum_insert ha]

private lemma integral_finset_sum_measure_aux {ι Ω : Type*} [MeasurableSpace Ω]
    (s : Finset ι) (ν : ι → Measure Ω) {φ : Ω → ℝ} (hφ : ∀ i ∈ s, Integrable φ (ν i)) :
    Integrable φ (∑ i ∈ s, ν i) ∧
      ∫ ω, φ ω ∂(∑ i ∈ s, ν i) = ∑ i ∈ s, ∫ ω, φ ω ∂(ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | @insert a s ha ih =>
    obtain ⟨hint_s, heq_s⟩ := ih fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi)
    have hint_a : Integrable φ (ν a) := hφ a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨hint_a.add_measure hint_s,
      (integral_add_measure hint_a hint_s).trans (by rw [heq_s])⟩

end Helpers

/-! ### Concrete Two-Round `d = 2` Linear Contextual Bandit `FGTS-VA` Probability Model -/

section ConcreteLinearBanditRun

/-- Unit-norm standard-basis feature map `((), i) ↦ e_i` for the two-arm `d = 2` linear contextual
bandit model. -/
noncomputable def twoArmPhi (z : Unit × Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single z.2 1

/-- Every feature vector `twoArmPhi z` has exact Euclidean norm `1`. -/
theorem norm_twoArmPhi (z : Unit × Fin 2) : ‖twoArmPhi z‖ = 1 := by
  simp [twoArmPhi]

/-- Every feature vector `twoArmPhi z` has Euclidean norm at most `1`. -/
theorem norm_twoArmPhi_le_one (z : Unit × Fin 2) : ‖twoArmPhi z‖ ≤ 1 :=
  (norm_twoArmPhi z).le

/-- First standard-basis parameter vector `e₀ ∈ ℝ²`. -/
noncomputable def twoArmTheta0 : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 (1 : ℝ)

/-- Second standard-basis parameter vector `e₁ ∈ ℝ²`. -/
noncomputable def twoArmTheta1 : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 1 (1 : ℝ)

/-- Two-element orthogonal parameter set `{e₀, e₁} ⊆ Metric.closedBall 0 1` in `ℝ²`. -/
noncomputable def twoArmThetaSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {twoArmTheta0, twoArmTheta1}

/-- Unfolding lemma for `twoArmThetaSet`. -/
theorem twoArmThetaSet_def :
    twoArmThetaSet = {twoArmTheta0, twoArmTheta1} := by
  rfl

/-- Inclusion `twoArmThetaSet ⊆ Metric.closedBall 0 1`. -/
theorem twoArmThetaSet_subset_closedBall :
    twoArmThetaSet ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  intro θ hθ
  rw [Metric.mem_closedBall, dist_zero_right]
  rcases hθ with rfl | rfl <;> simp [twoArmTheta0, twoArmTheta1]

/-- Every parameter in `twoArmThetaSet` induces a `[0, 1]`-valued linear reward function. -/
theorem twoArmThetaSet_linRewardFn_mem_Icc :
    ∀ θ ∈ twoArmThetaSet, ∀ z : Unit × Fin 2,
      linRewardFn twoArmPhi θ z ∈ Set.Icc (0 : ℝ) 1 := by
  intro θ hθ z
  rcases hθ with rfl | rfl
  · rw [linRewardFn_def]
    simp only [twoArmTheta0, twoArmPhi, EuclideanSpace.inner_single_left,
      PiLp.single_apply, RCLike.conj_to_real]
    by_cases h : z.2 = 0 <;> simp [h, eq_comm]
  · rw [linRewardFn_def]
    simp only [twoArmTheta1, twoArmPhi, EuclideanSpace.inner_single_left,
      PiLp.single_apply, RCLike.conj_to_real]
    by_cases h : z.2 = 1 <;> simp [h, eq_comm]

/-- Linear reward function class `linRewardClass twoArmThetaSet twoArmPhi` on `Unit × Fin 2`. -/
noncomputable def twoArmRewardClass : Set (Unit × Fin 2 → ℝ) :=
  linRewardClass twoArmThetaSet twoArmPhi

/-- Unfolding lemma for `twoArmRewardClass`. -/
theorem twoArmRewardClass_def :
    twoArmRewardClass = linRewardClass twoArmThetaSet twoArmPhi := by
  rfl

/-- `twoArmRewardClass` is `[0, 1]`-bounded. -/
theorem twoArmRewardClass_isUnitIntervalBounded :
    IsUnitIntervalBoundedClass twoArmRewardClass := by
  intro f hf z
  rw [twoArmRewardClass_def, mem_linRewardClass_iff] at hf
  rcases hf with ⟨θ, hθ, rfl⟩
  exact twoArmThetaSet_linRewardFn_mem_Icc θ hθ z

private lemma linRewardFn_twoArmTheta0_mem :
    linRewardFn twoArmPhi twoArmTheta0 ∈ twoArmRewardClass := by
  rw [twoArmRewardClass_def, mem_linRewardClass_iff]
  exact ⟨twoArmTheta0, Or.inl rfl, rfl⟩

private lemma linRewardFn_twoArmTheta1_mem :
    linRewardFn twoArmPhi twoArmTheta1 ∈ twoArmRewardClass := by
  rw [twoArmRewardClass_def, mem_linRewardClass_iff]
  exact ⟨twoArmTheta1, Or.inr rfl, rfl⟩

/-- First reward function `f₀((), a) = 𝟙_{a = 0}` in `twoArmRewardClass` (ground truth `f_*`). -/
noncomputable def twoArmFStar : twoArmRewardClass :=
  ⟨linRewardFn twoArmPhi twoArmTheta0, linRewardFn_twoArmTheta0_mem⟩

/-- Second reward function `f₁((), a) = 𝟙_{a = 1}` in `twoArmRewardClass`. -/
noncomputable def twoArmFAlt : twoArmRewardClass :=
  ⟨linRewardFn twoArmPhi twoArmTheta1, linRewardFn_twoArmTheta1_mem⟩

private lemma twoArmFStar_apply_zero : twoArmFStar.1 ((), 0) = 1 := by
  change linRewardFn twoArmPhi twoArmTheta0 ((), 0) = 1
  rw [linRewardFn_def]; simp [twoArmTheta0, twoArmPhi]

private lemma twoArmFAlt_apply_zero : twoArmFAlt.1 ((), 0) = 0 := by
  change linRewardFn twoArmPhi twoArmTheta1 ((), 0) = 0
  rw [linRewardFn_def]; simp [twoArmTheta1, twoArmPhi, EuclideanSpace.inner_single_left]

private lemma twoArmFStar_ne_twoArmFAlt : twoArmFStar ≠ twoArmFAlt := by
  intro h
  have h0 : twoArmFStar.1 ((), 0) = twoArmFAlt.1 ((), 0) :=
    congrArg (fun g : twoArmRewardClass ↦ g.1 ((), 0)) h
  rw [twoArmFStar_apply_zero, twoArmFAlt_apply_zero] at h0
  norm_num at h0

private lemma eq_twoArmFStar_or_twoArmFAlt (f : twoArmRewardClass) :
    f = twoArmFStar ∨ f = twoArmFAlt := by
  rcases f with ⟨g, hg⟩
  rw [twoArmRewardClass_def, mem_linRewardClass_iff] at hg
  rcases hg with ⟨θ, rfl | rfl, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Explicit bijection `twoArmRewardClass ≃ Fin 2` witnessing cardinality `2`. -/
noncomputable def twoArmRewardClassEquivFin2 : twoArmRewardClass ≃ Fin 2 := by
  classical
  exact
    { toFun := fun f ↦ if f = twoArmFStar then 0 else 1
      invFun := fun i ↦ if i = 0 then twoArmFStar else twoArmFAlt
      left_inv := fun f ↦ by
        rcases eq_twoArmFStar_or_twoArmFAlt f with rfl | rfl <;>
          simp [twoArmFStar_ne_twoArmFAlt.symm]
      right_inv := fun i ↦ by
        fin_cases i <;> simp [twoArmFStar_ne_twoArmFAlt.symm] }

/-- Scoped `Fintype` instance on `twoArmRewardClass` of cardinality `2`. -/
noncomputable scoped instance instFintypeTwoArmRewardClass : Fintype twoArmRewardClass :=
  Fintype.ofEquiv (Fin 2) twoArmRewardClassEquivFin2.symm

/-- `twoArmRewardClass` has exact cardinality `2`. -/
theorem card_twoArmRewardClass : Fintype.card twoArmRewardClass = 2 := by
  rw [Fintype.card_congr twoArmRewardClassEquivFin2, Fintype.card_fin]

/-- Measurability of singletons in `twoArmRewardClass` under its subspace `σ`-algebra. -/
scoped instance instMeasurableSingletonClassTwoArmRewardClass :
    MeasurableSingletonClass twoArmRewardClass := by
  refine ⟨fun f ↦ ?_⟩
  have heval : Measurable (fun g : twoArmRewardClass ↦ g.1 ((), 0)) :=
    (measurable_pi_apply ((), 0)).comp measurable_subtype_coe
  rcases eq_twoArmFStar_or_twoArmFAlt f with rfl | rfl
  · have hset : ({twoArmFStar} : Set twoArmRewardClass) =
        (fun g : twoArmRewardClass ↦ g.1 ((), 0)) ⁻¹' {(1 : ℝ)} := by
      ext g
      rcases eq_twoArmFStar_or_twoArmFAlt g with rfl | rfl
      · simp [twoArmFStar_apply_zero]
      · simp [twoArmFStar_ne_twoArmFAlt.symm, twoArmFAlt_apply_zero]
    rw [hset]; exact heval (measurableSet_singleton 1)
  · have hset : ({twoArmFAlt} : Set twoArmRewardClass) =
        (fun g : twoArmRewardClass ↦ g.1 ((), 0)) ⁻¹' {(0 : ℝ)} := by
      ext g
      rcases eq_twoArmFStar_or_twoArmFAlt g with rfl | rfl
      · simp [twoArmFStar_ne_twoArmFAlt, twoArmFStar_apply_zero]
      · simp [twoArmFAlt_apply_zero]
    rw [hset]; exact heval (measurableSet_singleton 0)

/-- Strict positivity `0 < genDecouplingCoeff twoArmRewardClass 1 eps 2` for every `eps > 0`. -/
theorem genDecouplingCoeff_twoArmRewardClass_pos {eps : ℝ} (heps : 0 < eps) :
    0 < genDecouplingCoeff twoArmRewardClass 1 eps 2 := by
  by_contra hle
  push Not at hle
  have heq := eq_of_genDecouplingCoeff_le_zero twoArmRewardClass_isUnitIntervalBounded
    zero_le_one heps (by decide : 0 < 2) hle twoArmFStar.2 twoArmFAlt.2 ((), 0)
  have h1 : twoArmFStar.1 ((), 0) = 1 := twoArmFStar_apply_zero
  have h0 : twoArmFAlt.1 ((), 0) = 0 := twoArmFAlt_apply_zero
  linarith

/-- Uniform prior `ProbabilityTheory.uniformOn Set.univ` on `twoArmRewardClass`. -/
noncomputable def twoArmPrior : Measure twoArmRewardClass :=
  ProbabilityTheory.uniformOn (.univ : Set twoArmRewardClass)

/-- Unfolding lemma for `twoArmPrior`. -/
theorem twoArmPrior_def :
    twoArmPrior = ProbabilityTheory.uniformOn (.univ : Set twoArmRewardClass) := by
  rfl

/-- `twoArmPrior` is a probability measure on `twoArmRewardClass`. -/
theorem isProbabilityMeasure_twoArmPrior : IsProbabilityMeasure twoArmPrior := by
  have : Nonempty twoArmRewardClass := ⟨twoArmFStar⟩
  rw [twoArmPrior]; infer_instance

/-- Under `twoArmPrior`, every singleton `{f}` has exact probability `1 / 2`. -/
theorem twoArmPrior_singleton (f : twoArmRewardClass) :
    twoArmPrior {f} = 1 / 2 := by
  rw [twoArmPrior, ProbabilityTheory.uniformOn_univ, Measure.count_singleton,
    card_twoArmRewardClass]
  norm_num

/-- Finite sample space `(twoArmRewardClass × Bool) × (twoArmRewardClass × Bool)` for the
two-round `FGTS-VA` execution, carrying sampled functions and Rademacher noise signs. -/
abbrev TwoArmSampleSpace : Type :=
  (twoArmRewardClass × Bool) × (twoArmRewardClass × Bool)

/-- Heterogeneous strictly positive noise standard deviations `sigma 0 = 1 / 2`, `sigma _ = 1`. -/
noncomputable def twoArmSigma : ℕ → ℝ
  | 0 => 1 / 2
  | _ => 1

/-- Strict positivity `0 < twoArmSigma n` for all `n : ℕ`. -/
theorem twoArmSigma_pos (n : ℕ) : 0 < twoArmSigma n := by
  cases n <;> norm_num [twoArmSigma]

/-- Upper bound `twoArmSigma n ≤ 1` for all `n : ℕ`. -/
theorem twoArmSigma_le_one (n : ℕ) : twoArmSigma n ≤ 1 := by
  cases n <;> norm_num [twoArmSigma]

/-- Available action set `Set.univ : Set (Fin 2)` at every round and context. -/
def twoArmActSet : Fin 2 → Unit → Set (Fin 2) :=
  fun _ _ ↦ Set.univ

/-- Trivial context process `x t ω = ()`. -/
def twoArmCtx : Fin 2 → TwoArmSampleSpace → Unit :=
  fun _ _ ↦ ()

/-- Coordinate projection `f_samp t ω` reading the round-`t` sampled reward function from `ω`. -/
def twoArmSample : Fin 2 → TwoArmSampleSpace → twoArmRewardClass
  | ⟨0, _⟩, ω => ω.1.1
  | ⟨1, _⟩, ω => ω.2.1

/-- Greedy action selection `a t ω : Fin 2` maximizing `(twoArmSample t ω).1 ((), ·)` on `Fin 2`. -/
noncomputable def twoArmAct (t : Fin 2) (ω : TwoArmSampleSpace) : Fin 2 := by
  classical
  exact if (twoArmSample t ω).1 ((), 1) ≤ (twoArmSample t ω).1 ((), 0) then 0 else 1

/-- Greedy optimality of `twoArmAct t ω` on `twoArmActSet t (twoArmCtx t ω)`. -/
theorem twoArmAct_mem_and_isMaxOn (t : Fin 2) (ω : TwoArmSampleSpace) :
    twoArmAct t ω ∈ twoArmActSet t (twoArmCtx t ω) ∧
      IsMaxOn (fun b : Fin 2 ↦ (twoArmSample t ω).1 (twoArmCtx t ω, b))
        (twoArmActSet t (twoArmCtx t ω)) (twoArmAct t ω) := by
  refine ⟨Set.mem_univ _, isMaxOn_iff.mpr fun b _ ↦ ?_⟩
  fin_cases b <;> dsimp [twoArmAct, twoArmCtx] <;> split_ifs with h <;> linarith

/-- Heterogeneous Rademacher observation noise `±(twoArmSigma s / 2)` (`±1/4` at `s = 0`,
`±1/2` at `s = 1`). -/
noncomputable def twoArmEps : Fin 2 → TwoArmSampleSpace → ℝ
  | ⟨0, _⟩, ω => if ω.1.2 then 1 / 4 else -(1 / 4)
  | ⟨1, _⟩, ω => if ω.2.2 then 1 / 2 else -(1 / 2)

/-- Realized noisy reward `r s ω = f_*((), a s ω) + eps s ω`. -/
noncomputable def twoArmReward (s : Fin 2) (ω : TwoArmSampleSpace) : ℝ :=
  twoArmFStar.1 (twoArmCtx s ω, twoArmAct s ω) + twoArmEps s ω

/-- Unfolding lemma for `twoArmReward`. -/
theorem twoArmReward_def (s : Fin 2) (ω : TwoArmSampleSpace) :
    twoArmReward s ω = twoArmFStar.1 (twoArmCtx s ω, twoArmAct s ω) + twoArmEps s ω := by
  rfl

/-- Pre-sampling history filtration `H₂`: trivial `⊥` at `t = 0` and generated by `(f_0, b_0)` at
`t = 1`. -/
@[instance_reducible]
def twoArmHistFiltration : Fin 2 → MeasurableSpace TwoArmSampleSpace
  | ⟨0, _⟩ => ⊥
  | ⟨1, _⟩ => MeasurableSpace.comap Prod.fst inferInstance

/-- Post-action filtration `G₂`: generated by `f_0` at `s = 0` and by `((f_0, b_0), f_1)` at
`s = 1`. -/
@[instance_reducible]
def twoArmActFiltration : Fin 2 → MeasurableSpace TwoArmSampleSpace
  | ⟨0, _⟩ => MeasurableSpace.comap (fun ω : TwoArmSampleSpace ↦ ω.1.1) inferInstance
  | ⟨1, _⟩ => MeasurableSpace.comap (fun ω : TwoArmSampleSpace ↦ (ω.1, ω.2.1)) inferInstance

/-- Inclusion `twoArmHistFiltration t ≤ twoArmActFiltration t` for every `t : Fin 2`. -/
theorem twoArmHistFiltration_le_actFiltration (t : Fin 2) :
    twoArmHistFiltration t ≤ twoArmActFiltration t := by
  fin_cases t
  · exact bot_le
  · rintro S ⟨A, hA, rfl⟩; exact ⟨Prod.fst ⁻¹' A, measurable_fst hA, rfl⟩

/-- Strict-past inclusion `s < t → twoArmActFiltration s ≤ twoArmHistFiltration t` on `Fin 2`. -/
theorem twoArmActFiltration_le_histFiltration_of_lt {s t : Fin 2} (hst : s < t) :
    twoArmActFiltration s ≤ twoArmHistFiltration t := by
  fin_cases s <;> fin_cases t
  · exact absurd hst (lt_irrefl _)
  · rintro S ⟨A, hA, rfl⟩; exact ⟨Prod.fst ⁻¹' A, measurable_fst hA, rfl⟩
  · exact absurd hst (by decide)
  · exact absurd hst (lt_irrefl _)

/-- Inclusion `twoArmActFiltration s ≤ mΩ` into the ambient product `σ`-algebra on
`TwoArmSampleSpace`. -/
theorem twoArmActFiltration_le (s : Fin 2) :
    twoArmActFiltration s ≤ (inferInstance : MeasurableSpace TwoArmSampleSpace) := by
  fin_cases s
  · exact (measurable_fst.comp measurable_fst).comap_le
  · exact (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).comap_le

private lemma measurableSet_of_finite {α : Type*} [MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α] (S : Set α) : MeasurableSet S :=
  (Set.toFinite S).measurableSet

/-- Adaptedness of past rewards `twoArmReward` to `twoArmHistFiltration t`. -/
theorem measurable_twoArmReward_hist (t : Fin 2) (s : Fin t.1) :
    Measurable[twoArmHistFiltration t] (twoArmReward ⟨s.1, Nat.lt_trans s.2 t.2⟩) := by
  fin_cases t
  · exact Fin.elim0 s
  · have hs0 : s = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp s.2)
    subst hs0
    let r₁ : twoArmRewardClass × Bool → ℝ := fun u₁ ↦
      twoArmFStar.1 ((), by classical exact if u₁.1.1 ((), 1) ≤ u₁.1.1 ((), 0) then 0 else 1) +
        (if u₁.2 then 1 / 4 else -(1 / 4))
    exact fun B _ ↦ ⟨r₁ ⁻¹' B, measurableSet_of_finite (r₁ ⁻¹' B), rfl⟩

/-- Adaptedness of `ω ↦ f.1 ((), twoArmAct s ω)` to `twoArmActFiltration s`. -/
theorem measurable_twoArmEval_act (s : Fin 2) (f : twoArmRewardClass) :
    Measurable[twoArmActFiltration s] (fun ω ↦ f.1 (twoArmCtx s ω, twoArmAct s ω)) := by
  fin_cases s
  · let g₀ : twoArmRewardClass → ℝ := fun f₀ ↦
      f.1 ((), by classical exact if f₀.1 ((), 1) ≤ f₀.1 ((), 0) then 0 else 1)
    exact fun B _ ↦ ⟨g₀ ⁻¹' B, measurableSet_of_finite (g₀ ⁻¹' B), rfl⟩
  · let g₁ : (twoArmRewardClass × Bool) × twoArmRewardClass → ℝ := fun q ↦
      f.1 ((), by classical exact if q.2.1 ((), 1) ≤ q.2.1 ((), 0) then 0 else 1)
    exact fun B _ ↦ ⟨g₁ ⁻¹' B, measurableSet_of_finite (g₁ ⁻¹' B), rfl⟩

/-- Product measurability of `(ω, f) ↦ f.1 (twoArmCtx s ω, twoArmAct s ω)` with respect to
`(twoArmActFiltration s).prod mℱ`. -/
theorem measurable_twoArmEval_act_prod (s : Fin 2) :
    @Measurable (TwoArmSampleSpace × twoArmRewardClass) ℝ
      ((twoArmActFiltration s).prod inferInstance) _
      (fun p ↦ p.2.1 (twoArmCtx s p.1, twoArmAct s p.1)) :=
  measurable_prod_of_fintype (twoArmActFiltration s)
    (g := fun (ω : TwoArmSampleSpace) (f : twoArmRewardClass) ↦ f.1 (twoArmCtx s ω, twoArmAct s ω))
    (measurable_twoArmEval_act s)

/-- Product measurability of `(ω, f) ↦ f.1 (twoArmCtx s ω, twoArmAct s ω)` with respect to
`(twoArmHistFiltration t).prod mℱ` for `s < t`. -/
theorem measurable_twoArmEval_hist_prod (t : Fin 2) (s : Fin t.1) :
    @Measurable (TwoArmSampleSpace × twoArmRewardClass) ℝ
      ((twoArmHistFiltration t).prod inferInstance) _
      (fun p ↦ p.2.1 (twoArmCtx ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1,
        twoArmAct ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1)) :=
  measurable_prod_mono_left
    (twoArmActFiltration_le_histFiltration_of_lt (s := ⟨s.1, Nat.lt_trans s.2 t.2⟩) s.2)
    (measurable_twoArmEval_act_prod ⟨s.1, Nat.lt_trans s.2 t.2⟩)

/-- Product measurability of `(ω, f) ↦ maxActReward ...` with respect to
`(twoArmHistFiltration t).prod mℱ`. -/
theorem measurable_twoArmMaxActReward_hist_prod (t : Fin 2) :
    @Measurable (TwoArmSampleSpace × twoArmRewardClass) ℝ
      ((twoArmHistFiltration t).prod inferInstance) _
      (fun p ↦ maxActReward (twoArmActSet t (twoArmCtx t p.1)) p.2.1 (twoArmCtx t p.1)) :=
  measurable_prod_of_fintype (twoArmHistFiltration t)
    (g := fun (ω : TwoArmSampleSpace) (f : twoArmRewardClass) ↦
      maxActReward (twoArmActSet t (twoArmCtx t ω)) f.1 (twoArmCtx t ω))
    fun f ↦ (measurable_const :
      Measurable[twoArmHistFiltration t] fun _ : TwoArmSampleSpace ↦ maxActReward Set.univ f.1 ())

/-- Explicit `FGTS-VA` posterior kernel `κ_t(ω)` for the two-round linear contextual bandit run. -/
noncomputable def twoArmPosterior (alpha c : ℝ) (t : Fin 2) (ω : TwoArmSampleSpace) :
    Measure twoArmRewardClass :=
  fgtsVaPosterior twoArmPrior alpha c twoArmSigma twoArmActSet twoArmCtx twoArmAct twoArmReward t ω

private lemma isProbabilityMeasure_twoArmPosterior (alpha c : ℝ) (t : Fin 2)
    (ω : TwoArmSampleSpace) :
    IsProbabilityMeasure (twoArmPosterior alpha c t ω) := by
  have : IsProbabilityMeasure twoArmPrior := isProbabilityMeasure_twoArmPrior
  have hmeas : Measurable
      (fgtsVaCenteredPotential twoArmFStar alpha c twoArmSigma twoArmActSet
        twoArmCtx twoArmAct twoArmReward t ω) :=
    fun _ _ ↦ measurableSet_of_finite _
  exact isProbabilityMeasure_fgtsVaPosterior twoArmRewardClass_isUnitIntervalBounded twoArmFStar
    alpha c twoArmSigma twoArmActSet twoArmCtx twoArmAct twoArmReward t ω ⟨0, Set.mem_univ 0⟩
    hmeas.aemeasurable

private lemma twoArmPosterior_zero_const (alpha c : ℝ) (ω₁ ω₂ : TwoArmSampleSpace) :
    twoArmPosterior alpha c 0 ω₁ = twoArmPosterior alpha c 0 ω₂ := by
  change fgtsVaPosterior twoArmPrior alpha c twoArmSigma twoArmActSet twoArmCtx twoArmAct
      twoArmReward 0 ω₁ =
    fgtsVaPosterior twoArmPrior alpha c twoArmSigma twoArmActSet twoArmCtx twoArmAct
      twoArmReward 0 ω₂
  rw [fgtsVaPosterior_def, fgtsVaPosterior_def]
  congr 1; ext f
  simp [fgtsVaRawPotential_def, twoArmActSet, twoArmCtx]

private lemma twoArmPosterior_one_eq_of_fst (alpha c : ℝ) {ω₁ ω₂ : TwoArmSampleSpace}
    (h : ω₁.1 = ω₂.1) :
    twoArmPosterior alpha c 1 ω₁ = twoArmPosterior alpha c 1 ω₂ := by
  rcases ω₁ with ⟨u₁, v₁⟩
  rcases ω₂ with ⟨u₂, v₂⟩
  dsimp only at h
  subst h
  change fgtsVaPosterior twoArmPrior alpha c twoArmSigma twoArmActSet twoArmCtx twoArmAct
      twoArmReward 1 (u₁, v₁) =
    fgtsVaPosterior twoArmPrior alpha c twoArmSigma twoArmActSet twoArmCtx twoArmAct
      twoArmReward 1 (u₁, v₂)
  rw [fgtsVaPosterior_def, fgtsVaPosterior_def]
  congr 1; ext f
  rw [fgtsVaRawPotential_def, fgtsVaRawPotential_def]
  have hsum : (∑ s : Fin (1 : Fin 2).1, invVarWeight alpha twoArmSigma s.1 *
      (twoArmReward ⟨s.1, Nat.lt_trans s.2 (1 : Fin 2).2⟩ (u₁, v₁) -
        f.1 (twoArmCtx ⟨s.1, Nat.lt_trans s.2 (1 : Fin 2).2⟩ (u₁, v₁),
          twoArmAct ⟨s.1, Nat.lt_trans s.2 (1 : Fin 2).2⟩ (u₁, v₁))) ^ 2) =
      ∑ s : Fin (1 : Fin 2).1, invVarWeight alpha twoArmSigma s.1 *
      (twoArmReward ⟨s.1, Nat.lt_trans s.2 (1 : Fin 2).2⟩ (u₁, v₂) -
        f.1 (twoArmCtx ⟨s.1, Nat.lt_trans s.2 (1 : Fin 2).2⟩ (u₁, v₂),
          twoArmAct ⟨s.1, Nat.lt_trans s.2 (1 : Fin 2).2⟩ (u₁, v₂))) ^ 2 := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hs0 : (⟨s.1, Nat.lt_trans s.2 (1 : Fin 2).2⟩ : Fin 2) = 0 :=
      Fin.ext (Nat.lt_one_iff.mp s.2)
    rw [hs0]
    rfl
  rw [hsum]

/-- Trajectory probability weight of outcome `ω : TwoArmSampleSpace` under `FGTS-VA` with
parameters `(alpha, c)`. -/
noncomputable def twoArmWeight (alpha c : ℝ) (ω : TwoArmSampleSpace) : ℝ≥0∞ :=
  twoArmPosterior alpha c 0 ω {ω.1.1} * (1 / 2) *
    twoArmPosterior alpha c 1 ω {ω.2.1} * (1 / 2)

/-- Explicit finite-sum probability measure executing two-round `FGTS-VA` with uniform Rademacher
observation noise. -/
noncomputable def twoArmMeasure (alpha c : ℝ) : Measure TwoArmSampleSpace :=
  ∑ ω : TwoArmSampleSpace, twoArmWeight alpha c ω • Measure.dirac ω

private noncomputable def twoArmPost0 (alpha c : ℝ) : Measure twoArmRewardClass :=
  twoArmPosterior alpha c 0 ((twoArmFStar, false), (twoArmFStar, false))

private noncomputable def twoArmPost1 (alpha c : ℝ) (u₁ : twoArmRewardClass × Bool) :
    Measure twoArmRewardClass :=
  twoArmPosterior alpha c 1 (u₁, (twoArmFStar, false))

private lemma twoArmPosterior_zero_eq (alpha c : ℝ) (ω : TwoArmSampleSpace) :
    twoArmPosterior alpha c 0 ω = twoArmPost0 alpha c :=
  twoArmPosterior_zero_const alpha c ω _

private lemma twoArmPosterior_one_eq (alpha c : ℝ) (u₁ u₂ : twoArmRewardClass × Bool) :
    twoArmPosterior alpha c 1 (u₁, u₂) = twoArmPost1 alpha c u₁ :=
  twoArmPosterior_one_eq_of_fst alpha c rfl

private lemma isProbabilityMeasure_twoArmPost0 (alpha c : ℝ) :
    IsProbabilityMeasure (twoArmPost0 alpha c) :=
  isProbabilityMeasure_twoArmPosterior alpha c 0 _

private lemma isProbabilityMeasure_twoArmPost1 (alpha c : ℝ) (u₁ : twoArmRewardClass × Bool) :
    IsProbabilityMeasure (twoArmPost1 alpha c u₁) :=
  isProbabilityMeasure_twoArmPosterior alpha c 1 _

private lemma twoArmWeight_eq (alpha c : ℝ) (u₁ u₂ : twoArmRewardClass × Bool) :
    twoArmWeight alpha c (u₁, u₂) =
      (twoArmPost0 alpha c {u₁.1} * (1 / 2)) *
        (twoArmPost1 alpha c u₁ {u₂.1} * (1 / 2)) := by
  simp only [twoArmWeight, twoArmPosterior_zero_eq, twoArmPosterior_one_eq, mul_assoc]

private lemma sum_singleton_subset {α : Type*} [MeasurableSpace α] [Fintype α]
    [MeasurableSingletonClass α] (μ : Measure α) (B : Set α) [DecidablePred (· ∈ B)] :
    (∑ a : α, if a ∈ B then μ {a} else 0) = μ B := by
  classical
  have hunion : (⋃ a ∈ Finset.univ.filter (· ∈ B), ({a} : Set α)) = B := by ext x; simp
  rw [← Finset.sum_filter, ← measure_biUnion_finset
    (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
    (fun a _ ↦ measurableSet_singleton a), hunion]

private lemma sum_prod_bool_half (μ : Measure twoArmRewardClass) (B : Set twoArmRewardClass)
    [DecidablePred (· ∈ B)] :
    (∑ u : twoArmRewardClass × Bool, if u.1 ∈ B then μ {u.1} * (1 / 2) else 0) = μ B := by
  rw [Fintype.sum_prod_type]
  have hbool : ∀ f : twoArmRewardClass,
      (∑ _b : Bool, if f ∈ B then μ {f} * (1 / 2) else 0) = if f ∈ B then μ {f} else 0 := by
    intro f; rw [Fintype.sum_bool]
    by_cases hf : f ∈ B
    · simp only [hf, ↓reduceIte]; rw [← mul_add, ENNReal.add_halves, mul_one]
    · simp [hf]
  simp_rw [hbool, sum_singleton_subset]

private lemma sum_prod_bool_half_univ (μ : Measure twoArmRewardClass) [IsProbabilityMeasure μ] :
    (∑ u : twoArmRewardClass × Bool, μ {u.1} * (1 / 2)) = 1 := by
  simpa using sum_prod_bool_half μ Set.univ

private lemma sum_twoArmWeight_snd (alpha c : ℝ) (u₁ : twoArmRewardClass × Bool) :
    (∑ u₂ : twoArmRewardClass × Bool, twoArmWeight alpha c (u₁, u₂)) =
      twoArmPost0 alpha c {u₁.1} * (1 / 2) := by
  have : IsProbabilityMeasure (twoArmPost1 alpha c u₁) :=
    isProbabilityMeasure_twoArmPost1 alpha c u₁
  simp_rw [twoArmWeight_eq, ← Finset.mul_sum, sum_prod_bool_half_univ, mul_one]

private lemma twoArmMeasure_apply (alpha c : ℝ) (S : Set TwoArmSampleSpace)
    [DecidablePred (· ∈ S)] :
    twoArmMeasure alpha c S =
      ∑ ω : TwoArmSampleSpace, if ω ∈ S then twoArmWeight alpha c ω else 0 := by
  rw [twoArmMeasure, finset_sum_measure_apply]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' ω (measurableSet_of_finite S)]
  by_cases hω : ω ∈ S <;> simp [hω]

private lemma lintegral_twoArmMeasure (alpha c : ℝ) (φ : TwoArmSampleSpace → ℝ≥0∞) :
    ∫⁻ ω, φ ω ∂(twoArmMeasure alpha c) =
      ∑ ω : TwoArmSampleSpace, twoArmWeight alpha c ω * φ ω := by
  rw [twoArmMeasure, lintegral_finset_sum_measure_aux]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac' ω (fun B _ ↦ measurableSet_of_finite (φ ⁻¹' B)),
    smul_eq_mul]

/-- `twoArmMeasure alpha c` is a valid probability measure on `TwoArmSampleSpace` for all
parameters `(alpha, c)`. -/
theorem isProbabilityMeasure_twoArmMeasure (alpha c : ℝ) :
    IsProbabilityMeasure (twoArmMeasure alpha c) := by
  have : IsProbabilityMeasure (twoArmPost0 alpha c) := isProbabilityMeasure_twoArmPost0 alpha c
  refine ⟨?_⟩
  rw [twoArmMeasure_apply]
  simp only [Set.mem_univ, ↓reduceIte]
  rw [Fintype.sum_prod_type]
  simp_rw [sum_twoArmWeight_snd, sum_prod_bool_half_univ]

/-- **Posterior-Sampling Law of `twoArmMeasure`**: under `twoArmMeasure alpha c`, each sampled
function `twoArmSample t` (`t = 0, 1`) has exact regular conditional distribution
`fgtsVaPosterior ... t` given `twoArmHistFiltration t`. -/
theorem hasCondDistrib_twoArmSample (alpha c : ℝ) (t : Fin 2) :
    HasCondDistrib (twoArmHistFiltration t) (twoArmSample t)
      (fgtsVaPosterior twoArmPrior alpha c twoArmSigma
        twoArmActSet twoArmCtx twoArmAct twoArmReward t)
      (twoArmMeasure alpha c) := by
  classical
  have hP_prob : IsProbabilityMeasure (twoArmMeasure alpha c) :=
    isProbabilityMeasure_twoArmMeasure alpha c
  rw [hasCondDistrib_iff]
  refine ⟨fun B _ ↦ measurableSet_of_finite _, fun A hA B hB ↦ ?_⟩
  have hA_meas : MeasurableSet A :=
    twoArmActFiltration_le t _ (twoArmHistFiltration_le_actFiltration t _ hA)
  fin_cases t
  · change twoArmMeasure alpha c (A ∩ twoArmSample 0 ⁻¹' B) =
      ∫⁻ ω in A, fgtsVaPosterior twoArmPrior alpha c twoArmSigma
        twoArmActSet twoArmCtx twoArmAct twoArmReward 0 ω B ∂(twoArmMeasure alpha c)
    rcases MeasurableSpace.measurableSet_bot_iff.mp hA with rfl | rfl
    · simp
    · rw [Set.univ_inter, setLIntegral_univ, twoArmMeasure_apply]
      have hlhs : (∑ ω : TwoArmSampleSpace, if ω ∈ twoArmSample 0 ⁻¹' B
          then twoArmWeight alpha c ω else 0) = twoArmPost0 alpha c B := by
        have hrew : (∑ ω : TwoArmSampleSpace, if ω ∈ twoArmSample 0 ⁻¹' B
            then twoArmWeight alpha c ω else 0) =
            ∑ ω : TwoArmSampleSpace, if ω.1.1 ∈ B then twoArmWeight alpha c ω else 0 :=
          Finset.sum_congr rfl fun ω _ ↦ by simp [twoArmSample]
        rw [hrew, Fintype.sum_prod_type]
        have hinner : ∀ u₁ : twoArmRewardClass × Bool,
            (∑ u₂ : twoArmRewardClass × Bool,
              if u₁.1 ∈ B then twoArmWeight alpha c (u₁, u₂) else 0) =
            if u₁.1 ∈ B then twoArmPost0 alpha c {u₁.1} * (1 / 2) else 0 := by
          intro u₁; by_cases hu : u₁.1 ∈ B <;> simp [hu, sum_twoArmWeight_snd]
        simp_rw [hinner, sum_prod_bool_half]
      have hrhs : ∫⁻ ω, fgtsVaPosterior twoArmPrior alpha c twoArmSigma
          twoArmActSet twoArmCtx twoArmAct twoArmReward 0 ω B ∂(twoArmMeasure alpha c) =
          twoArmPost0 alpha c B := by
        have hconst : ∀ ω, fgtsVaPosterior twoArmPrior alpha c twoArmSigma
            twoArmActSet twoArmCtx twoArmAct twoArmReward 0 ω B = twoArmPost0 alpha c B :=
          fun ω ↦ congrArg (· B) (twoArmPosterior_zero_eq alpha c ω)
        simp_rw [hconst, lintegral_const, measure_univ, mul_one]
      rw [hlhs, hrhs]
  · change twoArmMeasure alpha c (A ∩ twoArmSample 1 ⁻¹' B) =
      ∫⁻ ω in A, fgtsVaPosterior twoArmPrior alpha c twoArmSigma
        twoArmActSet twoArmCtx twoArmAct twoArmReward 1 ω B ∂(twoArmMeasure alpha c)
    rcases hA with ⟨A₁, _, rfl⟩
    rw [twoArmMeasure_apply, ← lintegral_indicator hA_meas, lintegral_twoArmMeasure]
    conv_lhs => rw [Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
    by_cases hu₁ : u₁ ∈ A₁
    · have hlhs : (∑ u₂ : twoArmRewardClass × Bool,
          if (u₁, u₂) ∈ Prod.fst ⁻¹' A₁ ∩ twoArmSample 1 ⁻¹' B
            then twoArmWeight alpha c (u₁, u₂) else 0) =
          (twoArmPost0 alpha c {u₁.1} * (1 / 2)) * twoArmPost1 alpha c u₁ B := by
        have hrew : (∑ u₂ : twoArmRewardClass × Bool,
            if (u₁, u₂) ∈ Prod.fst ⁻¹' A₁ ∩ twoArmSample 1 ⁻¹' B
              then twoArmWeight alpha c (u₁, u₂) else 0) =
            (twoArmPost0 alpha c {u₁.1} * (1 / 2)) *
              ∑ u₂ : twoArmRewardClass × Bool,
                if u₂.1 ∈ B then twoArmPost1 alpha c u₁ {u₂.1} * (1 / 2) else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
          by_cases hb : u₂.1 ∈ B <;> simp [twoArmSample, hu₁, hb, twoArmWeight_eq]
        rw [hrew, sum_prod_bool_half]
      have hrhs : (∑ u₂ : twoArmRewardClass × Bool,
          twoArmWeight alpha c (u₁, u₂) *
            (Prod.fst ⁻¹' A₁).indicator (fun ω ↦
              fgtsVaPosterior twoArmPrior alpha c twoArmSigma
                twoArmActSet twoArmCtx twoArmAct twoArmReward 1 ω B) (u₁, u₂)) =
          (twoArmPost0 alpha c {u₁.1} * (1 / 2)) * twoArmPost1 alpha c u₁ B := by
        have hind : ∀ u₂ : twoArmRewardClass × Bool,
            (Prod.fst ⁻¹' A₁).indicator (fun ω ↦
              fgtsVaPosterior twoArmPrior alpha c twoArmSigma
                twoArmActSet twoArmCtx twoArmAct twoArmReward 1 ω B) (u₁, u₂) =
              twoArmPost1 alpha c u₁ B := by
          intro u₂
          rw [Set.indicator_of_mem (show (u₁, u₂) ∈ Prod.fst ⁻¹' A₁ from hu₁)]
          exact congrArg (· B) (twoArmPosterior_one_eq alpha c u₁ u₂)
        simp_rw [hind, ← Finset.sum_mul, sum_twoArmWeight_snd]
      rw [hlhs, hrhs]
    · have hlhs : (∑ u₂ : twoArmRewardClass × Bool,
          if (u₁, u₂) ∈ Prod.fst ⁻¹' A₁ ∩ twoArmSample 1 ⁻¹' B
            then twoArmWeight alpha c (u₁, u₂) else 0) = 0 :=
        Finset.sum_eq_zero fun u₂ _ ↦ by simp [hu₁]
      have hrhs : (∑ u₂ : twoArmRewardClass × Bool,
          twoArmWeight alpha c (u₁, u₂) *
            (Prod.fst ⁻¹' A₁).indicator (fun ω ↦
              fgtsVaPosterior twoArmPrior alpha c twoArmSigma
                twoArmActSet twoArmCtx twoArmAct twoArmReward 1 ω B) (u₁, u₂)) = 0 :=
        Finset.sum_eq_zero fun u₂ _ ↦ by
          rw [Set.indicator_of_notMem (show (u₁, u₂) ∉ Prod.fst ⁻¹' A₁ from hu₁), mul_zero]
      rw [hlhs, hrhs]

private lemma twoArmWeight_ne_top (alpha c : ℝ) (ω : TwoArmSampleSpace) :
    twoArmWeight alpha c ω ≠ ∞ := by
  have : IsProbabilityMeasure (twoArmPost0 alpha c) := isProbabilityMeasure_twoArmPost0 alpha c
  have : IsProbabilityMeasure (twoArmPost1 alpha c ω.1) :=
    isProbabilityMeasure_twoArmPost1 alpha c ω.1
  rcases ω with ⟨u₁, u₂⟩
  rw [twoArmWeight_eq]
  exact ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (measure_ne_top _ _) (by norm_num))
    (ENNReal.mul_ne_top (measure_ne_top _ _) (by norm_num))

private lemma integrable_of_finite_measure {α : Type*} [MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (φ : α → ℝ) :
    Integrable φ μ := by
  let _ : Fintype α := Fintype.ofFinite α
  have hmeas : Measurable φ := fun B _ ↦ measurableSet_of_finite (φ ⁻¹' B)
  refine (integrable_const (∑ x : α, |φ x|)).mono' hmeas.aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun y _ ↦ abs_nonneg (φ y)) (Finset.mem_univ x)

private lemma integral_twoArmMeasure (alpha c : ℝ) (φ : TwoArmSampleSpace → ℝ) :
    Integrable φ (twoArmMeasure alpha c) ∧
      ∫ ω, φ ω ∂(twoArmMeasure alpha c) =
        ∑ ω : TwoArmSampleSpace, (twoArmWeight alpha c ω).toReal * φ ω := by
  rw [twoArmMeasure]
  have hsmul : ∀ ω ∈ (Finset.univ : Finset TwoArmSampleSpace),
      Integrable φ (twoArmWeight alpha c ω • Measure.dirac ω) := by
    intro ω _
    have : IsFiniteMeasure (twoArmWeight alpha c ω • Measure.dirac ω) :=
      ⟨by rw [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, smul_eq_mul]
          simpa using (twoArmWeight_ne_top alpha c ω).lt_top⟩
    exact integrable_of_finite_measure _ φ
  obtain ⟨hint, heq⟩ := integral_finset_sum_measure_aux Finset.univ
    (fun ω ↦ twoArmWeight alpha c ω • Measure.dirac ω) hsmul
  refine ⟨hint, heq.trans (Finset.sum_congr rfl fun ω _ ↦ ?_)⟩
  rw [integral_smul_measure, integral_dirac, smul_eq_mul]

private lemma twoArmWeight_toReal_eq (alpha c : ℝ) (u₁ u₂ : twoArmRewardClass × Bool) :
    (twoArmWeight alpha c (u₁, u₂)).toReal =
      ((twoArmPost0 alpha c {u₁.1}).toReal * (1 / 2)) *
        ((twoArmPost1 alpha c u₁ {u₂.1}).toReal * (1 / 2)) := by
  have : IsProbabilityMeasure (twoArmPost0 alpha c) := isProbabilityMeasure_twoArmPost0 alpha c
  have : IsProbabilityMeasure (twoArmPost1 alpha c u₁) :=
    isProbabilityMeasure_twoArmPost1 alpha c u₁
  rw [twoArmWeight_eq, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul]
  norm_num

private lemma sum_toReal_prod_bool_half (μ : Measure twoArmRewardClass) [IsProbabilityMeasure μ] :
    (∑ u : twoArmRewardClass × Bool, (μ {u.1}).toReal * (1 / 2)) = 1 := by
  have hsum := congrArg ENNReal.toReal (sum_prod_bool_half_univ μ)
  rw [ENNReal.toReal_one, ENNReal.toReal_sum (fun u _ ↦
    ENNReal.mul_ne_top (measure_ne_top _ _) (by norm_num))] at hsum
  refine (Finset.sum_congr rfl fun u _ ↦ ?_).trans hsum
  rw [ENNReal.toReal_mul]; norm_num

private lemma rademacher_mgf_le {r : ℝ} (hr : 0 ≤ r) (lam : ℝ) :
    (Real.exp (lam * r) + Real.exp (lam * (-r))) / 2 ≤
      Real.exp ((2 * r) ^ 2 * lam ^ 2 / 8) := by
  let ν : Measure Bool := ProbabilityTheory.uniformOn (.univ : Set Bool)
  have hν_eq : ν = (1 / 2 : ℝ≥0∞) • Measure.dirac false +
      (1 / 2 : ℝ≥0∞) • Measure.dirac true := by
    ext S _
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_of_finite S),
      Measure.dirac_apply' _ (measurableSet_of_finite S),
      ProbabilityTheory.uniformOn_univ]
    have hcard : Fintype.card Bool = 2 := rfl
    rw [hcard]
    by_cases hf : false ∈ S <;> by_cases ht : true ∈ S
    · have hS : S = ({false} : Set Bool) ∪ {true} := by ext b; cases b <;> simp [hf, ht]
      rw [hS, measure_union (by simp) (measurableSet_singleton true),
        Measure.count_singleton, Measure.count_singleton]
      simp only [Set.mem_union, Set.mem_singleton_iff, Bool.false_eq_true, or_false, or_true,
        Set.indicator_of_mem, Pi.one_apply, mul_one]
      rw [Nat.cast_ofNat, show (1 + 1 : ℝ≥0∞) = 2 by norm_num,
        ENNReal.div_self (by norm_num) (by norm_num), ENNReal.add_halves]
    · have hS : S = {false} := by ext b; cases b <;> simp [hf, ht]
      rw [hS, Measure.count_singleton]; norm_num
    · have hS : S = {true} := by ext b; cases b <;> simp [hf, ht]
      rw [hS, Measure.count_singleton]; norm_num
    · have hS : S = ∅ := by ext b; cases b <;> simp [hf, ht]
      simp [hS]
  have hint_eval : ∀ g : Bool → ℝ, ∫ b, g b ∂ν = (g true + g false) / 2 := by
    intro g
    have hfin : ∀ b : Bool, IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac b) := fun b ↦
      ⟨by rw [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ]; norm_num⟩
    have hg0 : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
      integrable_of_finite_measure _ g
    have hg1 : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
      integrable_of_finite_measure _ g
    rw [hν_eq, integral_add_measure hg0 hg1, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul]
    norm_num; ring
  let X : Bool → ℝ := fun b ↦ if b then r else -r
  have hX_meas : AEMeasurable X ν :=
    (show Measurable X from fun B _ ↦ measurableSet_of_finite (X ⁻¹' B)).aemeasurable
  have hIcc : ∀ᵐ b ∂ν, X b ∈ Set.Icc (-r) r :=
    ae_of_all ν fun b ↦ by cases b <;> simp [X, hr]
  have hbound := InformationTheory.integral_exp_mul_le_of_mem_Icc hX_meas hIcc lam
  rw [hint_eval X, hint_eval (fun b ↦ Real.exp (lam * X b))] at hbound
  simp only [X, ↓reduceIte, Bool.false_eq_true] at hbound
  convert hbound using 2
  ring

/-- **Conditional Sub-Gaussian Noise of `twoArmMeasure`**: under `twoArmMeasure alpha c`, each
noise variable `twoArmEps s` (`s = 0, 1`) satisfies `IsCondSubgaussianNoise` with variance proxy
`twoArmSigma s.1 ^ 2` conditional on `twoArmActFiltration s`. -/
theorem isCondSubgaussianNoise_twoArmEps (alpha c : ℝ) (s : Fin 2) :
    IsCondSubgaussianNoise (twoArmActFiltration s) (twoArmEps s)
      (twoArmSigma s.1 ^ 2) (twoArmMeasure alpha c) := by
  have hP_prob : IsProbabilityMeasure (twoArmMeasure alpha c) :=
    isProbabilityMeasure_twoArmMeasure alpha c
  have hG_le : twoArmActFiltration s ≤ (inferInstance : MeasurableSpace TwoArmSampleSpace) :=
    twoArmActFiltration_le s
  have : IsFiniteMeasure ((twoArmMeasure alpha c).trim hG_le) := isFiniteMeasure_trim hG_le
  intro lam
  let f_exp : TwoArmSampleSpace → ℝ := fun ω ↦ Real.exp (lam * twoArmEps s ω)
  have hf_int : Integrable f_exp (twoArmMeasure alpha c) :=
    (integral_twoArmMeasure alpha c f_exp).1
  refine ⟨hf_int, ?_⟩
  let r_s : ℝ := twoArmSigma s.1 / 2
  have hr_s : 0 ≤ r_s := by have := twoArmSigma_pos s.1; positivity
  let C : ℝ := (Real.exp (lam * r_s) + Real.exp (lam * (-r_s))) / 2
  have hC_le : C ≤ Real.exp (twoArmSigma s.1 ^ 2 * lam ^ 2 / 8) := by
    have hrad := rademacher_mgf_le hr_s lam
    have h2r : 2 * r_s = twoArmSigma s.1 := by dsimp only [r_s]; ring
    rwa [h2r] at hrad
  have hcond_eq : (fun _ : TwoArmSampleSpace ↦ C) =ᵐ[twoArmMeasure alpha c]
      (twoArmMeasure alpha c)[f_exp | twoArmActFiltration s] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hG_le hf_int
      (fun _ _ _ ↦ (integrable_const C).integrableOn) (fun E hE _ ↦ ?_)
      stronglyMeasurable_const.aestronglyMeasurable
    classical
    have hE_meas : MeasurableSet E := hG_le E hE
    rw [← integral_indicator hE_meas, ← integral_indicator hE_meas,
      (integral_twoArmMeasure alpha c _).2, (integral_twoArmMeasure alpha c _).2]
    fin_cases s
    · rcases hE with ⟨E₀, _, rfl⟩
      have hr0 : r_s = 1 / 4 := by norm_num [r_s, twoArmSigma]
      have hm_u₁ : ∀ (u₁ : twoArmRewardClass × Bool) (g : TwoArmSampleSpace → ℝ),
          (∀ u₂, g (u₁, u₂) = g (u₁, (twoArmFStar, false))) →
          (∑ u₂ : twoArmRewardClass × Bool,
            (twoArmWeight alpha c (u₁, u₂)).toReal * g (u₁, u₂)) =
          ((twoArmPost0 alpha c {u₁.1}).toReal * (1 / 2)) * g (u₁, (twoArmFStar, false)) := by
        intro u₁ g hg
        have : IsProbabilityMeasure (twoArmPost1 alpha c u₁) :=
          isProbabilityMeasure_twoArmPost1 alpha c u₁
        have hterm : ∀ u₂, (twoArmWeight alpha c (u₁, u₂)).toReal * g (u₁, u₂) =
            ((twoArmPost0 alpha c {u₁.1}).toReal * (1 / 2)) *
              (((twoArmPost1 alpha c u₁ {u₂.1}).toReal * (1 / 2)) *
                g (u₁, (twoArmFStar, false))) :=
          fun u₂ ↦ by rw [twoArmWeight_toReal_eq, hg u₂]; ring
        simp_rw [hterm]
        rw [← Finset.mul_sum, ← Finset.sum_mul, sum_toReal_prod_bool_half, one_mul]
      conv_lhs => rw [Fintype.sum_prod_type]
      conv_rhs => rw [Fintype.sum_prod_type]
      have hl : (∑ u₁ : twoArmRewardClass × Bool, ∑ u₂ : twoArmRewardClass × Bool,
          (twoArmWeight alpha c (u₁, u₂)).toReal *
            ((fun ω : TwoArmSampleSpace ↦ ω.1.1) ⁻¹' E₀).indicator (fun _ ↦ C) (u₁, u₂)) =
          ∑ f₁ : twoArmRewardClass, ∑ b₁ : Bool,
            ((twoArmPost0 alpha c {f₁}).toReal * (1 / 2)) *
              (if f₁ ∈ E₀ then C else 0) := by
        conv_lhs => rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun f₁ _ ↦ Finset.sum_congr rfl fun b₁ _ ↦ ?_
        rw [hm_u₁ (f₁, b₁) _ (fun _ ↦ rfl)]
        by_cases hf₁ : f₁ ∈ E₀
        · rw [Set.indicator_of_mem (show ((f₁, b₁), (twoArmFStar, false)) ∈
            (fun ω : TwoArmSampleSpace ↦ ω.1.1) ⁻¹' E₀ from hf₁)]
          simp [hf₁]
        · rw [Set.indicator_of_notMem (show ((f₁, b₁), (twoArmFStar, false)) ∉
            (fun ω : TwoArmSampleSpace ↦ ω.1.1) ⁻¹' E₀ from hf₁)]
          simp [hf₁]
      have hr : (∑ u₁ : twoArmRewardClass × Bool, ∑ u₂ : twoArmRewardClass × Bool,
          (twoArmWeight alpha c (u₁, u₂)).toReal *
            ((fun ω : TwoArmSampleSpace ↦ ω.1.1) ⁻¹' E₀).indicator f_exp (u₁, u₂)) =
          ∑ f₁ : twoArmRewardClass, ∑ b₁ : Bool,
            ((twoArmPost0 alpha c {f₁}).toReal * (1 / 2)) *
              (if f₁ ∈ E₀ then Real.exp (lam * (if b₁ then 1 / 4 else -(1 / 4))) else 0) := by
        conv_lhs => rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun f₁ _ ↦ Finset.sum_congr rfl fun b₁ _ ↦ ?_
        rw [hm_u₁ (f₁, b₁) _ (fun _ ↦ rfl)]
        by_cases hf₁ : f₁ ∈ E₀
        · rw [Set.indicator_of_mem (show ((f₁, b₁), (twoArmFStar, false)) ∈
            (fun ω : TwoArmSampleSpace ↦ ω.1.1) ⁻¹' E₀ from hf₁)]
          simp only [hf₁, ↓reduceIte]
          rfl
        · rw [Set.indicator_of_notMem (show ((f₁, b₁), (twoArmFStar, false)) ∉
            (fun ω : TwoArmSampleSpace ↦ ω.1.1) ⁻¹' E₀ from hf₁)]
          simp [hf₁]
      rw [hl, hr]
      refine Finset.sum_congr rfl fun f₁ _ ↦ ?_
      rw [Fintype.sum_bool, Fintype.sum_bool]
      by_cases hf₁ : f₁ ∈ E₀
      · simp only [hf₁, ↓reduceIte, Bool.false_eq_true, C, hr0]
        ring
      · simp [hf₁]
    · rcases hE with ⟨E₁, _, rfl⟩
      have hr1 : r_s = 1 / 2 := by norm_num [r_s, twoArmSigma]
      conv_lhs => rw [Fintype.sum_prod_type]
      conv_rhs => rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
      conv_lhs => rw [Fintype.sum_prod_type]
      conv_rhs => rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun f₂ _ ↦ ?_
      rw [Fintype.sum_bool, Fintype.sum_bool]
      by_cases hmem : (u₁, f₂) ∈ E₁
      · simp only [twoArmWeight_toReal_eq, Set.indicator_apply, Set.mem_preimage, hmem,
          ↓reduceIte, f_exp, twoArmEps, Bool.false_eq_true, C, hr1]
        ring
      · simp [Set.mem_preimage, hmem]
  filter_upwards [hcond_eq.symm] with ω hω
  exact hω.trans_le hC_le

end ConcreteLinearBanditRun

end Papers.arxiv_2511_02123
