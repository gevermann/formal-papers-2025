module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Casse, Irène Marcovici, Maxence
   Poutrel, "Ergodicity of the hard-core PCA with a random walk method", arXiv:2506.18632,
   https://arxiv.org/abs/2506.18632v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Repaired Min-Max Drift Lemma for Translation-Invariant Walks on `ℤ × F`

This module formalizes the repaired version of Lemma 2 from Section 2.2 of
Casse–Marcovici–Poutrel (*Ergodicity of the hard-core PCA with a random walk method*,
`arXiv:2506.18632v1`) under genuine `ℤ`-translation invariance of the transition kernel, proved by
Cesàro telescoping on `F₁/F₂` without irreducibility or aperiodicity assumptions. Standard Lean
axioms only.

## Main declarations

* `Papers.arxiv_2506_18632.transInvStep`, `transInvStep_def`, `transInvStep_apply`:
  `ℤ`-translation-invariant Markov kernel on `ℤ × F` induced by a step-law family
  `η : F → PMF (ℤ × F)`.
* `Papers.arxiv_2506_18632.stepDrift₁`, `stepDrift₁_def`: expected one-step spatial increment
  `d₁(a) = E[J_t | f_t = a]`.
* `Papers.arxiv_2506_18632.stateTransProb`, `stateTransProb_def`: marginal finite-state
  transition probability `pF(a, b) = P(f_{t+1} = b | f_t = a)`.
* `Papers.arxiv_2506_18632.integral_increment_eq_integral_stepDrift₁`,
  `lemMinMax_oneStep_dirac`, `lemMinMax_twoStep_dirac`, `lemMinMax_of_translationInvariant`:
  one-step and two-step drift identities and the repaired min-max drift lower bound.
-/

public section

namespace Papers.arxiv_2506_18632

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Topology

section RepairedLemMinMax

/-- Translation-invariant Markov kernel on `ℤ × F` induced by a state-dependent PMF family
`η : F → PMF (ℤ × F)` giving the joint law of `(j_{t+1} - j_t, f_{t+1})`. -/
noncomputable def transInvStep {F : Type*} [MeasurableSpace F] [Countable F]
    [MeasurableSingletonClass F] (η : F → PMF (ℤ × F)) :
    Kernel (ℤ × F) (ℤ × F) :=
  Kernel.ofPMF fun p ↦ (η p.2).map fun q ↦ (p.1 + q.1, q.2)

instance {F : Type*} [MeasurableSpace F] [Countable F] [MeasurableSingletonClass F]
    (η : F → PMF (ℤ × F)) : IsMarkovKernel (transInvStep η) := by
  dsimp only [transInvStep]; infer_instance

/-- Definitional unfolding of `transInvStep`. -/
theorem transInvStep_def {F : Type*} [MeasurableSpace F] [Countable F]
    [MeasurableSingletonClass F] (η : F → PMF (ℤ × F)) :
    transInvStep η = Kernel.ofPMF fun p ↦ (η p.2).map fun q ↦ (p.1 + q.1, q.2) := by
  exact rfl

/-- Evaluation of `transInvStep` at `(k, a)` as a `PMF.toMeasure`. -/
@[simp]
theorem transInvStep_apply {F : Type*} [MeasurableSpace F] [Countable F]
    [MeasurableSingletonClass F] (η : F → PMF (ℤ × F)) (k : ℤ) (a : F) :
    transInvStep η (k, a) = ((η a).map fun q ↦ (k + q.1, q.2)).toMeasure := by
  rw [transInvStep, Kernel.ofPMF_apply]

/-- Expected one-step increment `d₁(a) = E[J_t | f_t = a]` for a `ℤ`-translation-invariant
step family `η`. -/
noncomputable def stepDrift₁ {F : Type*} [MeasurableSpace F] (η : F → PMF (ℤ × F)) (a : F) : ℝ :=
  ∫ x : ℤ × F, (x.1 : ℝ) ∂(η a).toMeasure

/-- Definitional unfolding of `stepDrift₁`. -/
theorem stepDrift₁_def {F : Type*} [MeasurableSpace F] (η : F → PMF (ℤ × F)) (a : F) :
    stepDrift₁ η a = ∫ x : ℤ × F, (x.1 : ℝ) ∂(η a).toMeasure := by
  exact rfl

/-- Marginal finite-state transition probability `pF(a, b) = P(f_{t+1} = b | f_t = a)`. -/
noncomputable def stateTransProb {F : Type*} (η : F → PMF (ℤ × F)) (a b : F) : ℝ :=
  (((η a).map Prod.snd) b).toReal

/-- Definitional unfolding of `stateTransProb`. -/
theorem stateTransProb_def {F : Type*} (η : F → PMF (ℤ × F)) (a b : F) :
    stateTransProb η a b = (((η a).map Prod.snd) b).toReal := by
  exact rfl

private lemma stateTransProb_nonneg {F : Type*} (η : F → PMF (ℤ × F)) (a b : F) :
    0 ≤ stateTransProb η a b :=
  ENNReal.toReal_nonneg

section CountableF

variable {F : Type*} [Countable F] [MeasurableSpace F] [MeasurableSingletonClass F]

private lemma integrable_shift_step (η : F → PMF (ℤ × F))
    (hint : ∀ a, Integrable (fun x : ℤ × F ↦ (x.1 : ℝ)) (η a).toMeasure) (k : ℤ) (a : F) :
    Integrable (fun y : ℤ × F ↦ (y.1 - k : ℝ)) (transInvStep η (k, a)) := by
  rw [transInvStep_apply, ← PMF.toMeasure_map _ (η a) (measurable_of_countable _)]
  refine (integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
    (measurable_of_countable _).aemeasurable).mpr ?_
  simpa [Function.comp_def, sub_eq_add_neg] using hint a

private lemma integral_shift_step (η : F → PMF (ℤ × F)) (k : ℤ) (a : F) :
    ∫ y : ℤ × F, (y.1 - k : ℝ) ∂(transInvStep η (k, a)) = stepDrift₁ η a := by
  rw [transInvStep_apply, ← PMF.toMeasure_map _ (η a) (measurable_of_countable _),
    integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
  simp [stepDrift₁]

end CountableF

section FintypeF

variable {F : Type*} [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]

private lemma integral_pmf_fintype (p : PMF F) (g : F → ℝ) :
    ∫ b : F, g b ∂p.toMeasure = ∑ b : F, (p b).toReal * g b := by
  rw [integral_fintype (f := g) Integrable.of_finite]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Measure.real_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b), smul_eq_mul]

private lemma integral_stepDrift₁_pmf (η : F → PMF (ℤ × F)) (a : F) :
    ∫ q : ℤ × F, stepDrift₁ η q.2 ∂(η a).toMeasure =
      ∑ b : F, stateTransProb η a b * stepDrift₁ η b := by
  have hmeas : Measurable (stepDrift₁ η) := measurable_of_countable _
  calc ∫ q : ℤ × F, stepDrift₁ η q.2 ∂(η a).toMeasure
      = ∫ b : F, stepDrift₁ η b ∂((η a).toMeasure.map Prod.snd) :=
        (integral_map measurable_snd.aemeasurable hmeas.aestronglyMeasurable).symm
    _ = ∫ b : F, stepDrift₁ η b ∂((η a).map Prod.snd).toMeasure := by
        rw [PMF.toMeasure_map Prod.snd (η a) measurable_snd]
    _ = ∑ b : F, stateTransProb η a b * stepDrift₁ η b := integral_pmf_fintype _ _

private lemma integral_stepDrift₁_transInvStep (η : F → PMF (ℤ × F)) (k : ℤ) (a : F) :
    ∫ y : ℤ × F, stepDrift₁ η y.2 ∂(transInvStep η (k, a)) =
      ∑ b : F, stateTransProb η a b * stepDrift₁ η b := by
  rw [transInvStep_apply, ← PMF.toMeasure_map _ (η a) (measurable_of_countable _),
    integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
  exact integral_stepDrift₁_pmf η a

end FintypeF

section FiniteF

variable {F : Type*} [Finite F] [MeasurableSpace F] [MeasurableSingletonClass F]

private lemma integrable_pair_increment (ν : Measure (ℤ × F)) [IsProbabilityMeasure ν]
    (η : F → PMF (ℤ × F))
    (hint : ∀ a, Integrable (fun x : ℤ × F ↦ (x.1 : ℝ)) (η a).toMeasure) (t : ℕ) :
    Integrable (fun z : (ℤ × F) × (ℤ × F) ↦ ((z.2.1 : ℝ) - (z.1.1 : ℝ)))
      (((markovChainLaw ν (transInvStep η)).map fun ω ↦ ω t) ⊗ₘ transInvStep η) := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [Measure.integrable_compProd_iff (measurable_of_countable _).aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun x ↦ by simpa using integrable_shift_step η hint x.1 x.2, ?_⟩
  let M : ℝ := ∑ a : F, ∫ x : ℤ × F, ‖(x.1 : ℝ)‖ ∂(η a).toMeasure
  refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable M
    (Eventually.of_forall fun p ↦ ?_)
  have heq : ∫ y : ℤ × F, ‖(y.1 : ℝ) - (p.1 : ℝ)‖ ∂(transInvStep η p) =
      ∫ x : ℤ × F, ‖(x.1 : ℝ)‖ ∂(η p.2).toMeasure := by
    rw [show transInvStep η p = transInvStep η (p.1, p.2) from rfl, transInvStep_apply,
      ← PMF.toMeasure_map _ (η p.2) (measurable_of_countable _),
      integral_map (measurable_of_countable _).aemeasurable
        (measurable_of_countable _).aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun q ↦ by simp)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), heq]
  exact Finset.single_le_sum
    (f := fun a : F ↦ ∫ x : ℤ × F, ‖(x.1 : ℝ)‖ ∂(η a).toMeasure)
    (fun a _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (Finset.mem_univ p.2)

/-- Expected one-step spatial increment at time `t` equals `E[stepDrift₁ (ω t).2]`. -/
theorem integral_increment_eq_integral_stepDrift₁ (ν : Measure (ℤ × F)) [IsProbabilityMeasure ν]
    (η : F → PMF (ℤ × F))
    (hint : ∀ a, Integrable (fun x : ℤ × F ↦ (x.1 : ℝ)) (η a).toMeasure) (t : ℕ) :
    ∫ ω, ((ω (t + 1)).1 - (ω t).1 : ℝ) ∂(markovChainLaw ν (transInvStep η)) =
      ∫ ω, stepDrift₁ η (ω t).2 ∂(markovChainLaw ν (transInvStep η)) := by
  calc ∫ ω, ((ω (t + 1)).1 - (ω t).1 : ℝ) ∂(markovChainLaw ν (transInvStep η))
      = ∫ z : (ℤ × F) × (ℤ × F), ((z.2.1 : ℝ) - (z.1.1 : ℝ))
          ∂((markovChainLaw ν (transInvStep η)).map fun ω ↦ (ω t, ω (t + 1))) :=
        (integral_map (f := fun z : (ℤ × F) × (ℤ × F) ↦ ((z.2.1 : ℝ) - (z.1.1 : ℝ)))
          (φ := fun ω : ℕ → ℤ × F ↦ (ω t, ω (t + 1)))
          ((measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1))).aemeasurable
          (measurable_of_countable _).aestronglyMeasurable).symm
    _ = ∫ z : (ℤ × F) × (ℤ × F), ((z.2.1 : ℝ) - (z.1.1 : ℝ))
          ∂(((markovChainLaw ν (transInvStep η)).map fun ω ↦ ω t) ⊗ₘ transInvStep η) := by
        rw [markovChainLaw_map_pair_succ]
    _ = ∫ x : ℤ × F, (∫ y : ℤ × F, ((y.1 : ℝ) - (x.1 : ℝ)) ∂(transInvStep η x))
          ∂((markovChainLaw ν (transInvStep η)).map fun ω ↦ ω t) :=
        Measure.integral_compProd (integrable_pair_increment ν η hint t)
    _ = ∫ x : ℤ × F, stepDrift₁ η x.2
          ∂((markovChainLaw ν (transInvStep η)).map fun ω ↦ ω t) :=
        integral_congr_ae (Eventually.of_forall fun x ↦ integral_shift_step η x.1 x.2)
    _ = ∫ ω, stepDrift₁ η (ω t).2 ∂(markovChainLaw ν (transInvStep η)) :=
        integral_map (f := fun x : ℤ × F ↦ stepDrift₁ η x.2)
          (φ := fun ω : ℕ → ℤ × F ↦ ω t)
          (measurable_pi_apply t).aemeasurable
          ((measurable_of_countable (fun a : F ↦ stepDrift₁ η a)).comp
            measurable_snd).aestronglyMeasurable

/-- One-step drift from a Dirac initial state `(k, a)` equals `stepDrift₁ η a`. -/
theorem lemMinMax_oneStep_dirac (η : F → PMF (ℤ × F))
    (hint : ∀ a, Integrable (fun x : ℤ × F ↦ (x.1 : ℝ)) (η a).toMeasure) (k : ℤ) (a : F) :
    ∫ ω, ((ω 1).1 - (ω 0).1 : ℝ) ∂(markovChainLaw (Measure.dirac (k, a)) (transInvStep η)) =
      stepDrift₁ η a := by
  rw [integral_increment_eq_integral_stepDrift₁ _ η hint 0]
  calc ∫ ω, stepDrift₁ η (ω 0).2 ∂(markovChainLaw (Measure.dirac (k, a)) (transInvStep η))
      = ∫ ω, stepDrift₁ η a ∂(markovChainLaw (Measure.dirac (k, a)) (transInvStep η)) := by
        refine integral_congr_ae ?_
        filter_upwards [markovChainLaw_dirac_ae_apply_zero (transInvStep η) (k, a)] with ω hω
        rw [hω]
    _ = stepDrift₁ η a := by simp

end FiniteF

section FintypeF2

variable {F : Type*} [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]

/-- Two-step drift from a Dirac initial state `(k, a)` equals
`stepDrift₁ η a + ∑ b, stateTransProb η a b * stepDrift₁ η b`. -/
theorem lemMinMax_twoStep_dirac (η : F → PMF (ℤ × F))
    (hint : ∀ a, Integrable (fun x : ℤ × F ↦ (x.1 : ℝ)) (η a).toMeasure) (k : ℤ) (a : F) :
    ∫ ω, ((ω 2).1 - (ω 0).1 : ℝ) ∂(markovChainLaw (Measure.dirac (k, a)) (transInvStep η)) =
      stepDrift₁ η a + ∑ b : F, stateTransProb η a b * stepDrift₁ η b := by
  let P := markovChainLaw (Measure.dirac (k, a)) (transInvStep η)
  let κ := transInvStep η
  have hinc : ∀ t : ℕ,
      Integrable (fun ω : ℕ → ℤ × F ↦ ((ω (t + 1)).1 - (ω t).1 : ℝ)) P := fun t ↦ by
    refine (integrable_map_measure (f := fun ω : ℕ → ℤ × F ↦ (ω t, ω (t + 1)))
      (measurable_of_countable
        (fun z : (ℤ × F) × (ℤ × F) ↦ ((z.2.1 : ℝ) - (z.1.1 : ℝ)))).aestronglyMeasurable
      ((measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1))).aemeasurable).mp ?_
    rw [markovChainLaw_map_pair_succ (Measure.dirac (k, a)) κ t]
    exact integrable_pair_increment (Measure.dirac (k, a)) η hint t
  have hsplit : (fun ω : ℕ → ℤ × F ↦ ((ω 2).1 - (ω 0).1 : ℝ)) =
      (fun ω ↦ ((ω 1).1 - (ω 0).1 : ℝ)) + (fun ω ↦ ((ω 2).1 - (ω 1).1 : ℝ)) := by
    ext ω; simp only [Pi.add_apply]; ring
  have h1 : ∫ ω, ((ω 2).1 - (ω 1).1 : ℝ) ∂P =
      ∑ b : F, stateTransProb η a b * stepDrift₁ η b := by
    rw [integral_increment_eq_integral_stepDrift₁ _ η hint 1]
    have hmeas : Measurable (fun x : ℤ × F ↦ stepDrift₁ η x.2) :=
      (measurable_of_countable (fun b : F ↦ stepDrift₁ η b)).comp measurable_snd
    calc ∫ ω, stepDrift₁ η (ω 1).2 ∂P
        = ∫ y : ℤ × F, stepDrift₁ η y.2 ∂(P.map fun ω ↦ ω 1) :=
          (integral_map (f := fun y : ℤ × F ↦ stepDrift₁ η y.2)
            (φ := fun ω : ℕ → ℤ × F ↦ ω 1)
            (measurable_pi_apply 1).aemeasurable hmeas.aestronglyMeasurable).symm
      _ = ∫ y : ℤ × F, stepDrift₁ η y.2 ∂(κ ∘ₘ (P.map fun ω ↦ ω 0)) := by
          rw [markovChainLaw_map_eval_succ]
      _ = ∫ y : ℤ × F, stepDrift₁ η y.2 ∂(κ (k, a)) := by
          rw [markovChainLaw_map_eval_zero, Measure.dirac_bind (Kernel.measurable _)]
      _ = ∑ b : F, stateTransProb η a b * stepDrift₁ η b :=
          integral_stepDrift₁_transInvStep η k a
  calc ∫ ω, ((ω 2).1 - (ω 0).1 : ℝ) ∂P
      = ∫ ω, (((ω 1).1 - (ω 0).1 : ℝ) + ((ω 2).1 - (ω 1).1 : ℝ)) ∂P := by rw [hsplit]; rfl
    _ = ∫ ω, ((ω 1).1 - (ω 0).1 : ℝ) ∂P + ∫ ω, ((ω 2).1 - (ω 1).1 : ℝ) ∂P :=
        integral_add (hinc 0) (hinc 1)
    _ = stepDrift₁ η a + ∑ b : F, stateTransProb η a b * stepDrift₁ η b := by
        rw [lemMinMax_oneStep_dirac η hint k a, h1]

private lemma cesaro_le_of_tendsto {e : ℕ → ℝ} {R m C : ℝ}
    (hR : Tendsto e atTop (𝓝 R))
    (hbound : ∀ N : ℕ, (N + 1 : ℝ) * m - C ≤ ∑ t ∈ Finset.range (N + 1), e t) :
    m ≤ R := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [Metric.tendsto_atTop] at hR
  obtain ⟨K, hK⟩ := hR (ε / 2) (half_pos hε)
  let B₀ : ℝ := ∑ t ∈ Finset.range K, |e t - R|
  have hB₀ : 0 ≤ B₀ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * (B₀ + |C|) / ε) + K)
  have hNK : K ≤ N := Nat.cast_le.mp ((le_add_of_nonneg_left (by positivity)).trans hN.le)
  have hN1_pos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
  have hsum_err : ∑ t ∈ Finset.range (N + 1), (e t - R) ≤
      B₀ + ((N + 1 - K : ℕ) : ℝ) * (ε / 2) := by
    rw [← Finset.sum_range_add_sum_Ico _ (hNK.trans (Nat.le_succ N))]
    have htail : ∑ t ∈ Finset.Ico K (N + 1), (e t - R) ≤ ((N + 1 - K : ℕ) : ℝ) * (ε / 2) := by
      calc ∑ t ∈ Finset.Ico K (N + 1), (e t - R)
          ≤ ∑ _t ∈ Finset.Ico K (N + 1), (ε / 2) := Finset.sum_le_sum fun t ht ↦
            (le_abs_self _).trans
              (by simpa [Real.dist_eq] using (hK t (Finset.mem_Ico.mp ht).1).le)
        _ = ((N + 1 - K : ℕ) : ℝ) * (ε / 2) := by simp [Nat.card_Ico]
    have hhead : ∑ t ∈ Finset.range K, (e t - R) ≤ B₀ :=
      Finset.sum_le_sum fun t (_ : t ∈ Finset.range K) ↦ le_abs_self (e t - R)
    linarith
  have hK_le : ((N + 1 - K : ℕ) : ℝ) ≤ (N + 1 : ℝ) := by exact_mod_cast Nat.sub_le (N + 1) K
  have hrew : ∑ t ∈ Finset.range (N + 1), e t =
      (N + 1 : ℝ) * R + ∑ t ∈ Finset.range (N + 1), (e t - R) := by simp [Finset.sum_sub_distrib]
  have h1 : ∑ t ∈ Finset.range (N + 1), e t ≤
      (N + 1 : ℝ) * R + B₀ + (N + 1 : ℝ) * (ε / 2) := by nlinarith [half_pos hε]
  have havg : (N + 1 : ℝ)⁻¹ * ∑ t ∈ Finset.range (N + 1), e t ≤
      R + (B₀ / (N + 1 : ℝ) + ε / 2) := by
    calc (N + 1 : ℝ)⁻¹ * ∑ t ∈ Finset.range (N + 1), e t
        ≤ (N + 1 : ℝ)⁻¹ * ((N + 1 : ℝ) * R + B₀ + (N + 1 : ℝ) * (ε / 2)) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hN1_pos.le)
      _ = R + (B₀ / (N + 1 : ℝ) + ε / 2) := by field_simp [hN1_pos.ne']; ring
  have hC_bound : m - |C| / (N + 1 : ℝ) ≤ (N + 1 : ℝ)⁻¹ * ∑ t ∈ Finset.range (N + 1), e t := by
    calc m - |C| / (N + 1 : ℝ)
        = (N + 1 : ℝ)⁻¹ * ((N + 1 : ℝ) * m - |C|) := by field_simp [hN1_pos.ne']
      _ ≤ (N + 1 : ℝ)⁻¹ * ∑ t ∈ Finset.range (N + 1), e t :=
          mul_le_mul_of_nonneg_left
            (by linarith [hbound N, le_abs_self C]) (inv_nonneg.mpr hN1_pos.le)
  have hsmall : (B₀ + |C|) / (N + 1 : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hN1_pos]
    have := (div_lt_iff₀ hε).mp (show 2 * (B₀ + |C|) / ε < (N + 1 : ℝ) by
      linarith [Nat.cast_nonneg (α := ℝ) K])
    linarith
  linarith [show B₀ / (N + 1 : ℝ) + |C| / (N + 1 : ℝ) = (B₀ + |C|) / (N + 1 : ℝ) by ring]

/-- **Repaired Lemma 2 (`\label{LemMinMax}`, `Ergodicity.tex:350-403`)**:
For any homogeneous Markov chain on `ℤ × F` (`F` finite nonempty) with a `ℤ`-translation-invariant
transition kernel `transInvStep η` and integrable step increments, if the asymptotic drift
`R = lim_{t → ∞} E[J_t]` exists and is finite, then
`R ≥ min_{a ∈ F} max(E[J₀ | f₀ = a], (1/2) E[J₀ + J₁ | f₀ = a])`.
Proved by Cesàro telescoping on `F₁/F₂`, requiring neither irreducibility nor aperiodicity. -/
theorem lemMinMax_of_translationInvariant [Nonempty F]
    (ν : Measure (ℤ × F)) [IsProbabilityMeasure ν]
    (η : F → PMF (ℤ × F))
    (hint : ∀ a, Integrable (fun x : ℤ × F ↦ (x.1 : ℝ)) (η a).toMeasure)
    {R : ℝ}
    (hR : Tendsto
      (fun t ↦ ∫ ω, ((ω (t + 1)).1 - (ω t).1 : ℝ) ∂(markovChainLaw ν (transInvStep η)))
      atTop (𝓝 R)) :
    Finset.univ.inf' Finset.univ_nonempty
      (fun a ↦ max (stepDrift₁ η a)
        ((stepDrift₁ η a + ∑ b : F, stateTransProb η a b * stepDrift₁ η b) / 2)) ≤ R := by
  let P := markovChainLaw ν (transInvStep η)
  let κ := transInvStep η
  let d₁ := stepDrift₁ η
  let pF := stateTransProb η
  let d₂ : F → ℝ := fun a ↦ ∑ b : F, pF a b * d₁ b
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty fun a ↦ max (d₁ a) ((d₁ a + d₂ a) / 2)
  let F₂ : Finset F := Finset.univ.filter fun a ↦ d₁ a < (d₁ a + d₂ a) / 2
  let F₁ : Finset F := Finset.univ.filter fun a ↦ ¬ d₁ a < (d₁ a + d₂ a) / 2
  have hm₁ : ∀ a ∈ F₁, m ≤ d₁ a := fun a ha ↦ by
    have hle := Finset.inf'_le (fun b ↦ max (d₁ b) ((d₁ b + d₂ b) / 2)) (Finset.mem_univ a)
    rwa [max_eq_left (not_lt.mp (Finset.mem_filter.mp ha).2)] at hle
  have hm₂ : ∀ a ∈ F₂, 2 * m ≤ d₁ a + d₂ a := fun a ha ↦ by
    have hle := Finset.inf'_le (fun b ↦ max (d₁ b) ((d₁ b + d₂ b) / 2)) (Finset.mem_univ a)
    rw [max_eq_right (Finset.mem_filter.mp ha).2.le] at hle; linarith
  let q : ℕ → F → ℝ := fun t a ↦ (P.map fun ω ↦ (ω t).2).real {a}
  have hq_nonneg : ∀ t a, 0 ≤ q t a := fun _ _ ↦ measureReal_nonneg
  have hq_sum : ∀ t, ∑ a : F, q t a = 1 := fun t ↦ by
    have hbi : ∑ a ∈ (Finset.univ : Finset F), (P.map fun ω ↦ (ω t).2).real {a} =
        (P.map fun ω ↦ (ω t).2).real (⋃ a ∈ (Finset.univ : Finset F), ({a} : Set F)) :=
      (measureReal_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
        (fun a _ ↦ measurableSet_singleton a) (fun a _ ↦ measure_ne_top _ _)).symm
    have huniv : (⋃ a ∈ (Finset.univ : Finset F), ({a} : Set F)) = Set.univ := by
      ext x; simp
    calc ∑ a : F, q t a = (P.map fun ω ↦ (ω t).2).real Set.univ := by rw [← huniv]; exact hbi
      _ = ((P.map fun ω ↦ (ω t).2) Set.univ).toReal := rfl
      _ = 1 := by
          have hm : (fun ω : ℕ → ℤ × F ↦ (ω t).2) = Prod.snd ∘ fun ω ↦ ω t := rfl
          rw [hm,
            Measure.map_apply (measurable_snd.comp (measurable_pi_apply t)) MeasurableSet.univ,
            Set.preimage_univ, measure_univ, ENNReal.toReal_one]
  have hq_step : ∀ t b, q (t + 1) b = ∑ a : F, q t a * pF a b := by
    intro t b
    have hmeas_snd : Measurable fun x : ℤ × F ↦ x.2 := measurable_snd
    have hmap : P.map (fun ω ↦ (ω (t + 1)).2) = (κ ∘ₘ (P.map fun ω ↦ ω t)).map Prod.snd := by
      rw [← markovChainLaw_map_eval_succ, Measure.map_map hmeas_snd (measurable_pi_apply (t + 1))]
      rfl
    have hkern : ∀ x : ℤ × F, (κ x).real (Prod.snd ⁻¹' {b}) = pF x.2 b := fun (k, a) ↦ by
      dsimp only [κ, pF, stateTransProb]
      rw [transInvStep_apply, Measure.real_def,
        ← Measure.map_apply hmeas_snd (measurableSet_singleton b),
        ← PMF.toMeasure_map (fun q : ℤ × F ↦ (k + q.1, q.2)) (η a) (measurable_of_countable _),
        Measure.map_map hmeas_snd (measurable_of_countable _)]
      have hcomp : Prod.snd ∘ (fun q : ℤ × F ↦ (k + q.1, q.2)) = Prod.snd := by
        ext q; rfl
      rw [hcomp, PMF.toMeasure_map Prod.snd (η a) hmeas_snd,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b)]
    have heval : ∫ ω, (κ (ω t)).real (Prod.snd ⁻¹' {b}) ∂P = ∑ a : F, q t a * pF a b := by
      have hm_eq : (fun ω : ℕ → ℤ × F ↦ (κ (ω t)).real (Prod.snd ⁻¹' {b})) =
          fun ω ↦ pF (ω t).2 b := funext fun ω ↦ hkern (ω t)
      have hmeas_pF : Measurable (fun a : F ↦ pF a b) := measurable_of_countable _
      rw [hm_eq, ← integral_map (f := fun a : F ↦ pF a b)
        (φ := fun ω : ℕ → ℤ × F ↦ (ω t).2)
        (measurable_snd.comp (measurable_pi_apply t)).aemeasurable
        hmeas_pF.aestronglyMeasurable,
        integral_fintype (f := fun a : F ↦ pF a b) Integrable.of_finite]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [smul_eq_mul, mul_comm]
    calc q (t + 1) b
        = ((κ ∘ₘ (P.map fun ω ↦ ω t)).map Prod.snd).real {b} := by
            dsimp only [q]; rw [hmap]
      _ = ((κ ∘ₘ (P.map fun ω ↦ ω t)) (Prod.snd ⁻¹' {b})).toReal := by
          rw [Measure.real_def, Measure.map_apply hmeas_snd (measurableSet_singleton b)]
      _ = (∫⁻ x : ℤ × F, κ x (Prod.snd ⁻¹' {b}) ∂(P.map fun ω ↦ ω t)).toReal := by
          rw [Measure.bind_apply (hmeas_snd (measurableSet_singleton b)) κ.aemeasurable]
      _ = ∫ x : ℤ × F, (κ x).real (Prod.snd ⁻¹' {b}) ∂(P.map fun ω ↦ ω t) :=
          (integral_toReal (κ.measurable_coe (hmeas_snd (measurableSet_singleton b))).aemeasurable
            (Eventually.of_forall fun x ↦ measure_lt_top (κ x) _)).symm
      _ = ∫ ω, (κ (ω t)).real (Prod.snd ⁻¹' {b}) ∂P :=
          integral_map (f := fun x : ℤ × F ↦ (κ x).real (Prod.snd ⁻¹' {b}))
            (φ := fun ω : ℕ → ℤ × F ↦ ω t)
            (measurable_pi_apply t).aemeasurable
            (κ.measurable_coe
              (hmeas_snd (measurableSet_singleton b))).ennreal_toReal.aestronglyMeasurable
      _ = ∑ a : F, q t a * pF a b := heval
  have he_q : ∀ t, ∫ ω, d₁ (ω t).2 ∂P = ∑ a : F, q t a * d₁ a := fun t ↦ by
    rw [← integral_map (f := d₁) (φ := fun ω : ℕ → ℤ × F ↦ (ω t).2)
      (measurable_snd.comp (measurable_pi_apply t)).aemeasurable
      (measurable_of_countable d₁).aestronglyMeasurable,
      integral_fintype (f := d₁) Integrable.of_finite]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [smul_eq_mul]
  let ur : ℕ → (F → ℝ) × (F → ℝ) :=
    Nat.rec (q 0, fun _ ↦ 0) fun _ prev ↦
      (fun c ↦ ∑ a ∈ F₁, prev.1 a * pF a c + ∑ a : F, prev.2 a * pF a c,
       fun c ↦ ∑ a ∈ F₂, prev.1 a * pF a c)
  let u : ℕ → F → ℝ := fun t ↦ (ur t).1
  let r : ℕ → F → ℝ := fun t ↦ (ur t).2
  have hur_nonneg : ∀ t a, 0 ≤ u t a ∧ 0 ≤ r t a := by
    intro t
    induction t with
    | zero => intro a; exact ⟨hq_nonneg 0 a, le_rfl⟩
    | succ n ih =>
      intro c
      refine ⟨add_nonneg
        (Finset.sum_nonneg fun a _ ↦ mul_nonneg (ih a).1 (stateTransProb_nonneg η a c))
        (Finset.sum_nonneg fun a _ ↦ mul_nonneg (ih a).2 (stateTransProb_nonneg η a c)),
        Finset.sum_nonneg fun a _ ↦ mul_nonneg (ih a).1 (stateTransProb_nonneg η a c)⟩
  have hur_sum : ∀ t a, u t a + r t a = q t a := by
    intro t
    induction t with
    | zero => intro a; simp [u, r, ur]
    | succ n ih =>
      intro c
      dsimp only [u, r, ur]
      have hpart : ∑ a ∈ F₁, (ur n).1 a * pF a c + ∑ a ∈ F₂, (ur n).1 a * pF a c =
          ∑ a : F, (ur n).1 a * pF a c :=
        (add_comm _ _).trans
          (Finset.sum_filter_add_sum_filter_not Finset.univ (fun a ↦ d₁ a < (d₁ a + d₂ a) / 2) _)
      rw [hq_step n c]
      calc (∑ a ∈ F₁, (ur n).1 a * pF a c + ∑ a : F, (ur n).2 a * pF a c) +
              ∑ a ∈ F₂, (ur n).1 a * pF a c
          = (∑ a ∈ F₁, (ur n).1 a * pF a c + ∑ a ∈ F₂, (ur n).1 a * pF a c) +
              ∑ a : F, (ur n).2 a * pF a c := by ring
        _ = ∑ a : F, ((ur n).1 a + (ur n).2 a) * pF a c := by
            rw [hpart, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ ↦ by ring
        _ = ∑ a : F, q n a * pF a c := by
            refine Finset.sum_congr rfl fun a _ ↦ by rw [ih a]
  let C : ℝ := |m| + ∑ a : F, |d₁ a|
  refine cesaro_le_of_tendsto (C := C)
    ((hR.congr fun t ↦ integral_increment_eq_integral_stepDrift₁ ν η hint t).congr he_q)
    fun N ↦ ?_
  have hr_drift : ∀ t, ∑ c : F, r (t + 1) c * d₁ c = ∑ a ∈ F₂, u t a * d₂ a := fun t ↦ by
    dsimp only [r, ur, u, d₂]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
  have hsum_e : ∑ t ∈ Finset.range (N + 1), ∑ a : F, q t a * d₁ a =
      ∑ t ∈ Finset.range (N + 1), ∑ a ∈ F₁, u t a * d₁ a +
      ∑ t ∈ Finset.range N, ∑ a ∈ F₂, u t a * (d₁ a + d₂ a) +
      ∑ a ∈ F₂, u N a * d₁ a := by
    have heach : ∀ t, ∑ a : F, q t a * d₁ a =
        ∑ a ∈ F₁, u t a * d₁ a + ∑ a ∈ F₂, u t a * d₁ a + ∑ a : F, r t a * d₁ a := fun t ↦ by
      have hpart : ∑ a ∈ F₁, u t a * d₁ a + ∑ a ∈ F₂, u t a * d₁ a = ∑ a : F, u t a * d₁ a :=
        (add_comm _ _).trans
          (Finset.sum_filter_add_sum_filter_not Finset.univ (fun a ↦ d₁ a < (d₁ a + d₂ a) / 2) _)
      calc ∑ a : F, q t a * d₁ a
          = ∑ a : F, (u t a + r t a) * d₁ a :=
            Finset.sum_congr rfl fun a _ ↦ by rw [hur_sum t a]
        _ = ∑ a : F, u t a * d₁ a + ∑ a : F, r t a * d₁ a := by
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ ↦ by ring
        _ = ∑ a ∈ F₁, u t a * d₁ a + ∑ a ∈ F₂, u t a * d₁ a + ∑ a : F, r t a * d₁ a := by rw [hpart]
    simp_rw [heach, Finset.sum_add_distrib]
    have hshift : ∑ t ∈ Finset.range (N + 1), ∑ a : F, r t a * d₁ a =
        ∑ t ∈ Finset.range N, ∑ a ∈ F₂, u t a * d₂ a := by
      rw [Finset.sum_range_succ']; simp [r, ur, hr_drift]
    have hsplitN : ∑ t ∈ Finset.range (N + 1), ∑ a ∈ F₂, u t a * d₁ a =
        ∑ t ∈ Finset.range N, ∑ a ∈ F₂, u t a * d₁ a + ∑ a ∈ F₂, u N a * d₁ a :=
      Finset.sum_range_succ _ N
    rw [hshift, hsplitN]
    have hpair : ∑ t ∈ Finset.range N, ∑ a ∈ F₂, u t a * d₁ a +
        ∑ t ∈ Finset.range N, ∑ a ∈ F₂, u t a * d₂ a =
        ∑ t ∈ Finset.range N, ∑ a ∈ F₂, u t a * (d₁ a + d₂ a) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ ↦ by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a _ ↦ by ring
    linarith
  have htel_m :
      ∑ t ∈ Finset.range (N + 1), ∑ a ∈ F₁, u t a * m +
      ∑ t ∈ Finset.range N, ∑ a ∈ F₂, u t a * (2 * m) +
      ∑ a ∈ F₂, u N a * m = (N + 1 : ℝ) * m := by
    have hsplitN : ∑ t ∈ Finset.range (N + 1), ∑ a ∈ F₂, u t a * m =
        ∑ t ∈ Finset.range N, ∑ a ∈ F₂, u t a * m + ∑ a ∈ F₂, u N a * m :=
      Finset.sum_range_succ _ N
    have h2 : ∑ t ∈ Finset.range N, ∑ a ∈ F₂, u t a * (2 * m) =
        ∑ t ∈ Finset.range N, ∑ a ∈ F₂, u t a * m + ∑ t ∈ Finset.range N, ∑ a ∈ F₂, u t a * m := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ ↦ by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a _ ↦ by ring
    have hsh : ∑ t ∈ Finset.range (N + 1), ∑ a : F, r t a * m =
        ∑ t ∈ Finset.range N, ∑ a ∈ F₂, u t a * m := by
      rw [Finset.sum_range_succ']
      have h0 : ∑ a : F, r 0 a * m = 0 := by simp [r, ur]
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      dsimp only [r, ur, u]
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hrow : ∑ c : F, pF a c = 1 := by
        have hint1 := integral_pmf_fintype ((η a).map Prod.snd) (fun _ ↦ (1 : ℝ))
        simp only [integral_const, probReal_univ, one_smul, mul_one] at hint1
        exact hint1.symm
      calc ∑ c : F, (ur t).1 a * pF a c * m
          = (ur t).1 a * m * ∑ c : F, pF a c := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ by ring
        _ = (ur t).1 a * m := by rw [hrow, mul_one]
    have heach_m :
        ∀ t, ∑ a ∈ F₁, u t a * m + ∑ a ∈ F₂, u t a * m + ∑ a : F, r t a * m = m := fun t ↦ by
      have hpart : ∑ a ∈ F₁, u t a * m + ∑ a ∈ F₂, u t a * m = ∑ a : F, u t a * m :=
        (add_comm _ _).trans
          (Finset.sum_filter_add_sum_filter_not Finset.univ (fun a ↦ d₁ a < (d₁ a + d₂ a) / 2) _)
      calc ∑ a ∈ F₁, u t a * m + ∑ a ∈ F₂, u t a * m + ∑ a : F, r t a * m
          = ∑ a : F, (u t a + r t a) * m := by
            rw [hpart, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a _ ↦ by ring
        _ = (∑ a : F, q t a) * m := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ by rw [hur_sum t a]
        _ = m := by rw [hq_sum t, one_mul]
    calc ∑ t ∈ Finset.range (N + 1), ∑ a ∈ F₁, u t a * m +
          ∑ t ∈ Finset.range N, ∑ a ∈ F₂, u t a * (2 * m) + ∑ a ∈ F₂, u N a * m
        = ∑ t ∈ Finset.range (N + 1),
            (∑ a ∈ F₁, u t a * m + ∑ a ∈ F₂, u t a * m + ∑ a : F, r t a * m) := by
          simp_rw [Finset.sum_add_distrib]; linarith
      _ = (N + 1 : ℝ) * m := by simp [heach_m]
  have hs1 : ∑ t ∈ Finset.range (N + 1), ∑ a ∈ F₁, u t a * m ≤
      ∑ t ∈ Finset.range (N + 1), ∑ a ∈ F₁, u t a * d₁ a :=
    Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun a ha ↦
      mul_le_mul_of_nonneg_left (hm₁ a ha) (hur_nonneg t a).1
  have hs2 : ∑ t ∈ Finset.range N, ∑ a ∈ F₂, u t a * (2 * m) ≤
      ∑ t ∈ Finset.range N, ∑ a ∈ F₂, u t a * (d₁ a + d₂ a) :=
    Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun a ha ↦
      mul_le_mul_of_nonneg_left (hm₂ a ha) (hur_nonneg t a).1
  have hEnd : ∑ a ∈ F₂, u N a * m - C ≤ ∑ a ∈ F₂, u N a * d₁ a := by
    have hsum_u : ∑ a ∈ F₂, u N a ≤ 1 := by
      calc ∑ a ∈ F₂, u N a ≤ ∑ a : F, u N a :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun a _ _ ↦ (hur_nonneg N a).1
        _ ≤ ∑ a : F, q N a := Finset.sum_le_sum fun a _ ↦ by
            linarith [hur_sum N a, (hur_nonneg N a).2]
        _ = 1 := hq_sum N
    have hpt : ∀ a ∈ F₂, -C * u N a ≤ u N a * (d₁ a - m) := fun a _ ↦ by
      have hd : -∑ b : F, |d₁ b| ≤ d₁ a := neg_le.mp ((neg_le_abs _).trans
        (Finset.single_le_sum (fun b _ ↦ abs_nonneg (d₁ b)) (Finset.mem_univ a)))
      have h1 : -C ≤ d₁ a - m := by dsimp only [C]; linarith [le_abs_self m]
      calc -C * u N a = u N a * (-C) := by ring
        _ ≤ u N a * (d₁ a - m) := mul_le_mul_of_nonneg_left h1 (hur_nonneg N a).1
    have hsum_le : -C * ∑ a ∈ F₂, u N a ≤ ∑ a ∈ F₂, u N a * (d₁ a - m) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt
    have hC_nn : 0 ≤ C := by
      dsimp only [C]
      exact add_nonneg (abs_nonneg m) (Finset.sum_nonneg fun b _ ↦ abs_nonneg (d₁ b))
    have hdiff : ∑ a ∈ F₂, u N a * (d₁ a - m) = ∑ a ∈ F₂, u N a * d₁ a - ∑ a ∈ F₂, u N a * m := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun a _ ↦ by ring
    nlinarith
  linarith

end FintypeF2

end RepairedLemMinMax

end Papers.arxiv_2506_18632
