module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryokichi Tanaka, "Cutoff for congestion
   dynamics and related generalized exclusion processes", arXiv:2502.06071,
   https://arxiv.org/abs/2502.06071v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06071.LoadModel
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Probability.Process.MarkovChain
public import TauCeti.Probability.MarkovChain.Filtered.Basic
public import TauCeti.Probability.MarkovChain.Coupling.Basic

/-!
# Shared Path Laws, Finite-Kernel Bridges, and Section 2–3 Definitions

This module defines the shared path-space laws, finite-kernel conditional expectation and
coupling bridges, and Section 2–3 observables for the load profile chain and congestion dynamics:

* Finite-state measure/kernel bridges connecting `IsStochasticMatrix`, `IsProbDist`,
  `TauCeti.Probability.markovChainLaw`, `Filtration.piLE`, conditional expectations, and
  total variation coupling inequalities (`tvDistVec_pushforward_le_of_coupling`).
* Intertwining of path laws: `glauberChainLaw_map_toLoad`.
* Section 2 definitions: `loadChainLaw`, `loadGamma`, `loadDelta`, `loadGoodSet` ($\Xi(\delta)$),
  `loadDiscrepancy` ($D(\xi, \tilde\xi)$), `loadCutoffTime` ($t_N$).
* Section 3 definitions: `glauberChainLaw`, `loadMatrixCount` ($\xi_{u,v}^{\sigma_0}(\sigma)$),
  `LoadMatrixSpace` ($\mathcal{M}(\sigma_0)$), `toLoadMatrix`, `loadMatrixStationaryDist`
  ($\bar\mu_n^{\sigma_0}$), `normLoadMatrix` ($\bar\xi_{u,v}^{\sigma_0}$), `loadMatrixDelta`
  ($\mathbf{\Delta}_u^{\sigma_0}$), `configGoodSet` ($\mathcal{S}(\delta)$),
  `configMatrixGoodSet` ($\mathcal{S}(\sigma_0, \delta)$), `matrixRowDiscrepancy`
  ($D_u^{\sigma_0}$), `matrixDiscrepancy` ($\mathbf{D}^{\sigma_0}$), `glauberCutoffTime` ($t_n$).
-/

public section

open scoped BigOperators Matrix NNReal ENNReal
open MeasureTheory ProbabilityTheory Filter TauCeti.Probability

namespace Papers.arxiv_2502_06071

private lemma sq_sum_le_card_mul_sum_sq_fin {Q : ℕ} (a : Fin Q → ℝ) :
    (∑ v : Fin Q, a v) ^ 2 ≤ (Q : ℝ) * ∑ v : Fin Q, (a v) ^ 2 := by
  have hnn : 0 ≤ ∑ u : Fin Q, ∑ v : Fin Q, (a u - a v) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : ∑ u : Fin Q, ∑ v : Fin Q, (a u - a v) ^ 2 =
      2 * ((Q : ℝ) * ∑ v : Fin Q, (a v) ^ 2 - (∑ v : Fin Q, a v) ^ 2) := by
    have hpt : ∀ u v : Fin Q, (a u - a v) ^ 2 = (a u) ^ 2 - 2 * a u * a v + (a v) ^ 2 :=
      fun _ _ ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [← Finset.mul_sum]
    ring
  linarith

/-! ### Finite-State Measure and Markov Kernel Bridges -/

section FiniteChainBridge

/-- Finite measure on `S` with weights `ν : S → ℝ` (clamped at `0`). -/
noncomputable def toFiniteMeasure {S : Type*} [MeasurableSpace S] (ν : S → ℝ) : Measure S :=
  Measure.sum fun x : S ↦ ENNReal.ofReal (ν x) • Measure.dirac x

lemma toFiniteMeasure_def {S : Type*} [MeasurableSpace S] (ν : S → ℝ) :
    toFiniteMeasure ν = Measure.sum fun x : S ↦ ENNReal.ofReal (ν x) • Measure.dirac x := by rfl

lemma toFiniteMeasure_apply {S : Type*} [Fintype S] [MeasurableSpace S] {ν : S → ℝ}
    {A : Set S} (hA : MeasurableSet A) :
    toFiniteMeasure ν A = ∑ x : S, (ENNReal.ofReal (ν x) • Measure.dirac x) A := by
  rw [toFiniteMeasure_def, Measure.sum_apply _ hA, tsum_fintype]

lemma toFiniteMeasure_apply_singleton {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (ν : S → ℝ) (x : S) :
    toFiniteMeasure ν {x} = ENNReal.ofReal (ν x) := by
  classical
  have : Fintype S := Fintype.ofFinite S
  rw [toFiniteMeasure_apply (measurableSet_singleton x)]
  rw [Finset.sum_eq_single x]
  · simp [Measure.dirac_apply']
  · intro y _ hy
    simp [Measure.dirac_apply', hy.symm]
  · intro hx; exact absurd (Finset.mem_univ x) hx

lemma toFiniteMeasure_univ {S : Type*} [Fintype S] [MeasurableSpace S] (ν : S → ℝ) :
    toFiniteMeasure ν Set.univ = ∑ x : S, ENNReal.ofReal (ν x) := by
  rw [toFiniteMeasure_apply MeasurableSet.univ]
  simp

lemma isProbabilityMeasure_toFiniteMeasure {S : Type*} [Fintype S] [MeasurableSpace S]
    {ν : S → ℝ} (hν : IsProbDist ν) :
    IsProbabilityMeasure (toFiniteMeasure ν) := by
  refine ⟨?_⟩
  rw [toFiniteMeasure_univ, ← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hν.1 x), hν.2,
    ENNReal.ofReal_one]

lemma isFiniteMeasure_toFiniteMeasure {S : Type*} [Finite S] [MeasurableSpace S] (ν : S → ℝ) :
    IsFiniteMeasure (toFiniteMeasure ν) := by
  have : Fintype S := Fintype.ofFinite S
  refine ⟨?_⟩
  rw [toFiniteMeasure_univ]
  exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top

lemma toFiniteMeasure_real_apply {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {ν : S → ℝ} (hν : ∀ x, 0 ≤ ν x) (A : Set S)
    [DecidablePred (· ∈ A)] :
    (toFiniteMeasure ν).real A = ∑ x : S, if x ∈ A then ν x else 0 := by
  have hA : MeasurableSet A := by
    have : A = ⋃ x ∈ Finset.univ.filter (fun x : S ↦ x ∈ A), ({x} : Set S) := by ext x; simp
    rw [this]; exact Finset.measurableSet_biUnion _ fun x _ ↦ measurableSet_singleton x
  rw [Measure.real, toFiniteMeasure_apply hA]
  have hsum : (∑ x : S, (ENNReal.ofReal (ν x) • Measure.dirac x) A) =
      ENNReal.ofReal (∑ x : S, if x ∈ A then ν x else 0) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ by split_ifs <;> [exact hν x; exact le_rfl])]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' x hA]
    by_cases hx : x ∈ A <;> simp [hx]
  rw [hsum, ENNReal.toReal_ofReal (Finset.sum_nonneg fun x _ ↦ by split_ifs <;> [exact hν x; rfl])]

lemma integral_toFiniteMeasure {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {ν : S → ℝ} (hν : ∀ x, 0 ≤ ν x) (f : S → ℝ) :
    ∫ x, f x ∂(toFiniteMeasure ν) = ∑ x : S, ν x * f x := by
  have : IsFiniteMeasure (toFiniteMeasure ν) := isFiniteMeasure_toFiniteMeasure ν
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Measure.real, toFiniteMeasure_apply_singleton, ENNReal.toReal_ofReal (hν x), smul_eq_mul]

lemma toFiniteMeasure_dirac {S : Type*} [Finite S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (x : S) :
    toFiniteMeasure (fun y : S ↦ if y = x then (1 : ℝ) else 0) = Measure.dirac x := by
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [toFiniteMeasure_apply_singleton, Measure.dirac_apply' x (measurableSet_singleton y)]
  by_cases h : y = x <;> simp [h]

/-- Construct a `Kernel S S` from a row-stochastic real matrix. -/
noncomputable def stochasticToKernel {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) :
    Kernel S S :=
  Matrix.rowStochastic.toKernel
    ⟨Matrix.of fun x y ↦ Real.toNNReal (P x y), by
      rw [Matrix.mem_rowStochastic_iff_sum]
      refine ⟨fun _ _ ↦ by positivity, fun x ↦ NNReal.eq ?_⟩
      rw [NNReal.coe_sum, NNReal.coe_one, ← hP.row_sum x]
      exact Finset.sum_congr rfl fun y _ ↦ Real.coe_toNNReal _ (hP.nonneg x y)⟩

instance instIsMarkovKernelStochasticToKernel {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) :
    IsMarkovKernel (stochasticToKernel hP) := by
  unfold stochasticToKernel; infer_instance

lemma stochasticToKernel_apply_singleton {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (x y : S) :
    stochasticToKernel hP x {y} = ENNReal.ofReal (P x y) := by
  simp [stochasticToKernel, ENNReal.ofReal]

lemma integral_kernel_eq_sum {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {κ : Kernel S S} [IsMarkovKernel κ]
    (hκ : ∀ x y, κ x {y} = ENNReal.ofReal (P x y)) (x : S) (f : S → ℝ) :
    ∫ y, f y ∂κ x = ∑ y : S, P x y * f y := by
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Measure.real, hκ x y, ENNReal.toReal_ofReal (hP.nonneg x y), smul_eq_mul]

lemma kernel_real_apply_eq_sum {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {κ : Kernel S S} [IsMarkovKernel κ]
    (hκ : ∀ x y, κ x {y} = ENNReal.ofReal (P x y)) (x : S) (A : Set S)
    [DecidablePred (· ∈ A)] :
    (κ x).real A = ∑ y : S, if y ∈ A then P x y else 0 := by
  have hA : MeasurableSet A := by
    have : A = ⋃ y ∈ Finset.univ.filter (fun y : S ↦ y ∈ A), ({y} : Set S) := by ext y; simp
    rw [this]; exact Finset.measurableSet_biUnion _ fun y _ ↦ measurableSet_singleton y
  have h1 : (κ x).real A = ∫ y, A.indicator (fun _ ↦ (1 : ℝ)) y ∂κ x := by
    rw [integral_indicator_const (1 : ℝ) hA, smul_eq_mul, mul_one]
  rw [h1, integral_kernel_eq_sum hP hκ]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : y ∈ A <;> simp [hy]

lemma kernel_pow_apply_singleton {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {κ : Kernel S S}
    (hκ : ∀ x y, κ x {y} = ENNReal.ofReal (P x y)) (t : ℕ) (x y : S) :
    (κ ^ t) x {y} = ENNReal.ofReal ((P ^ t) x y) := by
  induction t generalizing x y with
  | zero =>
    simp only [pow_zero, Kernel.one_def, Kernel.id_apply, Matrix.one_apply,
      Measure.dirac_apply' x (measurableSet_singleton y)]
    by_cases h : x = y <;> simp [h]
  | succ t ih =>
    rw [Nat.add_comm t 1, Kernel.pow_add, pow_one,
      Kernel.comp_apply' _ _ _ (measurableSet_singleton y), lintegral_fintype,
      Nat.add_comm 1 t, pow_succ, Matrix.mul_apply]
    have hnn : ∀ z : S, 0 ≤ (P ^ t) x z * P z y := fun z ↦
      mul_nonneg ((hP.pow t).nonneg x z) (hP.nonneg z y)
    rw [ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ hnn z)]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [ih x z, hκ z y, ENNReal.ofReal_mul ((hP.pow t).nonneg x z), mul_comm]

lemma markovChainLaw_eval_singleton {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {κ : Kernel S S} [IsMarkovKernel κ]
    (hκ : ∀ x y, κ x {y} = ENNReal.ofReal (P x y))
    {ν : S → ℝ} (hν : ∀ x, 0 ≤ ν x) (t : ℕ) (y : S) :
    (markovChainLaw (toFiniteMeasure ν) κ).real {ω | ω t = y} = (ν ᵥ* P ^ t) y := by
  have : IsFiniteMeasure (toFiniteMeasure ν) := isFiniteMeasure_toFiniteMeasure ν
  rw [Measure.real, Measure.markovChainLaw_setOf_apply_eq_comp]
  rw [Measure.bind_apply (measurableSet_singleton y) (Kernel.aemeasurable _), lintegral_fintype]
  have hnn : ∀ x : S, 0 ≤ ν x * (P ^ t) x y := fun x ↦
    mul_nonneg (hν x) ((hP.pow t).nonneg x y)
  have hnonneg : 0 ≤ (ν ᵥ* P ^ t) y := by
    rw [Matrix.vecMul, dotProduct]; exact Finset.sum_nonneg fun x _ ↦ hnn x
  have hsum : (∑ x : S, (κ ^ t) x {y} * toFiniteMeasure ν {x}) =
      ENNReal.ofReal ((ν ᵥ* P ^ t) y) := by
    rw [Matrix.vecMul, dotProduct, ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hnn x)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [kernel_pow_apply_singleton hP hκ t x y, toFiniteMeasure_apply_singleton,
      ENNReal.ofReal_mul (hν x), mul_comm]
  rw [hsum, ENNReal.toReal_ofReal hnonneg]

lemma markovChainLaw_dirac_eval_singleton {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {κ : Kernel S S} [IsMarkovKernel κ]
    (hκ : ∀ x y, κ x {y} = ENNReal.ofReal (P x y)) (x : S) (t : ℕ) (y : S) :
    (markovChainLaw (Measure.dirac x) κ).real {ω | ω t = y} = (P ^ t) x y := by
  rw [Measure.real, Measure.markovChainLaw_setOf_apply_eq_comp,
    Measure.dirac_bind (Kernel.measurable _), kernel_pow_apply_singleton hP hκ t x y,
    ENNReal.toReal_ofReal ((hP.pow t).nonneg x y)]

private lemma measurable_of_finite_singleton {S β : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace β] (f : S → β) : Measurable f := by
  classical
  have : Fintype S := Fintype.ofFinite S
  intro A _
  have : f ⁻¹' A = ⋃ x ∈ Finset.univ.filter (fun x : S ↦ f x ∈ A), ({x} : Set S) := by
    ext x; simp
  rw [this]
  exact Finset.measurableSet_biUnion _ fun x _ ↦ measurableSet_singleton x

lemma integral_eval_markovChainLaw {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {κ : Kernel S S} [IsMarkovKernel κ]
    (hκ : ∀ x y, κ x {y} = ENNReal.ofReal (P x y))
    {ν : S → ℝ} (hν : ∀ x, 0 ≤ ν x) (t : ℕ) (f : S → ℝ) :
    ∫ ω, f (ω t) ∂(markovChainLaw (toFiniteMeasure ν) κ) = ∑ y : S, (ν ᵥ* P ^ t) y * f y := by
  have : IsFiniteMeasure (toFiniteMeasure ν) := isFiniteMeasure_toFiniteMeasure ν
  rw [← integral_map (measurable_pi_apply t).aemeasurable
    (measurable_of_finite_singleton f).aestronglyMeasurable]
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Measure.real, Measure.map_apply (measurable_pi_apply t) (measurableSet_singleton y)]
  have hpre : (fun ω : ℕ → S ↦ ω t) ⁻¹' {y} = {ω : ℕ → S | ω t = y} := rfl
  rw [hpre, ← Measure.real, markovChainLaw_eval_singleton hP hκ hν t y, smul_eq_mul]

lemma integral_eval_markovChainLaw_dirac {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {κ : Kernel S S} [IsMarkovKernel κ]
    (hκ : ∀ x y, κ x {y} = ENNReal.ofReal (P x y)) (x : S) (t : ℕ) (f : S → ℝ) :
    ∫ ω, f (ω t) ∂(markovChainLaw (Measure.dirac x) κ) = ∑ y : S, (P ^ t) x y * f y := by
  rw [← integral_map (measurable_pi_apply t).aemeasurable
    (measurable_of_finite_singleton f).aestronglyMeasurable]
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Measure.real, Measure.map_apply (measurable_pi_apply t) (measurableSet_singleton y)]
  have hpre : (fun ω : ℕ → S ↦ ω t) ⁻¹' {y} = {ω : ℕ → S | ω t = y} := rfl
  rw [hpre, ← Measure.real, markovChainLaw_dirac_eval_singleton hP hκ x t y, smul_eq_mul]

lemma condExp_eval_succ_markovChainLaw {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {κ : Kernel S S} [IsMarkovKernel κ]
    (hκ : ∀ x y, κ x {y} = ENNReal.ofReal (P x y))
    (ν : Measure S) [IsFiniteMeasure ν] (t : ℕ) (f : S → ℝ) :
    (markovChainLaw ν κ)[fun ω ↦ f (ω (t + 1)) | Filtration.piLE t] =ᵐ[markovChainLaw ν κ]
      fun ω ↦ ∑ y : S, P (ω t) y * f y := by
  have hb : ∃ C : ℝ, ∀ x : S, ‖f x‖ ≤ C :=
    ⟨∑ x : S, ‖f x‖, fun x ↦ Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ x)⟩
  have hce := (isMarkovChain_markovChainLaw ν κ).condExp_eq t f
    (measurable_of_finite_singleton f) hb
  filter_upwards [hce] with ω hω
  simpa [integral_kernel_eq_sum hP hκ] using hω

lemma integrable_eval_markovChainLaw {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S)
    [IsMarkovKernel κ] (ν : Measure S) [IsFiniteMeasure ν] (t : ℕ) (f : S → ℝ) :
    Integrable (fun ω : ℕ → S ↦ f (ω t)) (markovChainLaw ν κ) := by
  have : Fintype S := Fintype.ofFinite S
  refine Integrable.of_bound
    ((measurable_of_finite_singleton f).comp (measurable_pi_apply t)).aestronglyMeasurable
    (∑ x : S, ‖f x‖) (Eventually.of_forall fun ω ↦
      Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ (ω t)))

lemma condExp_diff_eval_markovChainLaw {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {κ : Kernel S S} [IsMarkovKernel κ]
    (hκ : ∀ x y, κ x {y} = ENNReal.ofReal (P x y))
    (ν : Measure S) [IsFiniteMeasure ν] (t : ℕ) (f : S → ℝ) :
    (markovChainLaw ν κ)[fun ω ↦ f (ω (t + 1)) - f (ω t) | Filtration.piLE t]
      =ᵐ[markovChainLaw ν κ] fun ω ↦ ∑ y : S, P (ω t) y * (f y - f (ω t)) := by
  have heq : (fun ω : ℕ → S ↦ f (ω (t + 1)) - f (ω t)) =
      (fun ω ↦ f (ω (t + 1))) - (fun ω ↦ f (ω t)) := rfl
  have h1 := condExp_sub (integrable_eval_markovChainLaw κ ν (t + 1) f)
    (integrable_eval_markovChainLaw κ ν t f) (Filtration.piLE t)
  have h2 := condExp_eval_succ_markovChainLaw hP hκ ν t f
  have hsm : StronglyMeasurable[Filtration.piLE t] (fun ω : ℕ → S ↦ f (ω t)) :=
    (measurable_of_finite_singleton f).stronglyMeasurable.comp_measurable
      (Filtration.adapted_piLE t)
  have h3 := condExp_of_stronglyMeasurable (μ := markovChainLaw ν κ)
    (Filtration.le _ t) hsm (integrable_eval_markovChainLaw κ ν t f)
  rw [heq]
  filter_upwards [h1, h2] with ω h1ω h2ω
  rw [Pi.sub_apply] at h1ω
  have h3ω : (markovChainLaw ν κ)[fun ω' ↦ f (ω' t) | Filtration.piLE t] ω = f (ω t) :=
    congrFun h3 ω
  rw [h1ω, h2ω, h3ω]
  calc (∑ y : S, P (ω t) y * f y) - f (ω t)
      = (∑ y : S, P (ω t) y * f y) - (∑ y : S, P (ω t) y) * f (ω t) := by rw [hP.row_sum, one_mul]
    _ = ∑ y : S, P (ω t) y * (f y - f (ω t)) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun y _ ↦ by ring

lemma condExp_sq_diff_eval_markovChainLaw {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {κ : Kernel S S} [IsMarkovKernel κ]
    (hκ : ∀ x y, κ x {y} = ENNReal.ofReal (P x y))
    (ν : Measure S) [IsFiniteMeasure ν] (t : ℕ) (f : S → ℝ) :
    (markovChainLaw ν κ)[fun ω ↦ (f (ω (t + 1)) - f (ω t)) ^ 2 | Filtration.piLE t]
      =ᵐ[markovChainLaw ν κ] fun ω ↦ ∑ y : S, P (ω t) y * (f y - f (ω t)) ^ 2 := by
  let g : (ℕ → S) → ℝ := fun ω ↦ 2 * f (ω t)
  let h : (ℕ → S) → ℝ := fun ω ↦ f (ω (t + 1))
  have heq : (fun ω : ℕ → S ↦ (f (ω (t + 1)) - f (ω t)) ^ 2) =
      ((fun ω ↦ (f (ω (t + 1))) ^ 2) - g * h) + (fun ω ↦ (f (ω t)) ^ 2) := by
    ext ω; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, g, h]; ring
  have hint1 := integrable_eval_markovChainLaw κ ν (t + 1) (fun x ↦ (f x) ^ 2)
  have hint3 := integrable_eval_markovChainLaw κ ν t (fun x ↦ (f x) ^ 2)
  have hsm_coef : StronglyMeasurable[Filtration.piLE t] g :=
    ((measurable_of_finite_singleton f).stronglyMeasurable.comp_measurable
      (Filtration.adapted_piLE t)).const_mul 2
  have hint2 : Integrable (g * h) (markovChainLaw ν κ) :=
    (integrable_eval_markovChainLaw κ ν (t + 1) f).bdd_mul (c := 2 * ∑ x : S, ‖f x‖)
      (hsm_coef.mono (Filtration.le _ t)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        dsimp only [g]; rw [norm_mul, Real.norm_ofNat]
        gcongr
        exact Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ (ω t)))
  have hsm3 : StronglyMeasurable[Filtration.piLE t] (fun ω : ℕ → S ↦ (f (ω t)) ^ 2) :=
    ((measurable_of_finite_singleton f).stronglyMeasurable.comp_measurable
      (Filtration.adapted_piLE t)).pow 2
  have hadd := condExp_add (hint1.sub hint2) hint3 (Filtration.piLE t)
  have hsub := condExp_sub hint1 hint2 (Filtration.piLE t)
  have hmul := condExp_mul_of_stronglyMeasurable_left hsm_coef hint2
    (integrable_eval_markovChainLaw κ ν (t + 1) f)
  have hce1 := condExp_eval_succ_markovChainLaw hP hκ ν t (fun x ↦ (f x) ^ 2)
  have hce2 := condExp_eval_succ_markovChainLaw hP hκ ν t f
  have hce3 := condExp_of_stronglyMeasurable (μ := markovChainLaw ν κ)
    (Filtration.le _ t) hsm3 hint3
  rw [heq]
  filter_upwards [hadd, hsub, hmul, hce1, hce2] with ω ha hs hm h1 h2
  have h3 : (markovChainLaw ν κ)[fun ω' ↦ (f (ω' t)) ^ 2 | Filtration.piLE t] ω =
      (f (ω t)) ^ 2 := congrFun hce3 ω
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply] at ha hs hm
  rw [ha, hs, hm, h1, h2, h3]
  dsimp only [g]
  have hrw : (f (ω t)) ^ 2 = (∑ y : S, P (ω t) y) * (f (ω t)) ^ 2 := by rw [hP.row_sum, one_mul]
  rw [hrw, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ ↦ by ring

end FiniteChainBridge

/-- Coupling inequality for any projected coupling of two probability laws on a finite space:
if `(X, Y)` has projected marginals `μ` and `ν`, then `tvDistVec μ ν ≤ ℙ(g X ≠ g Y)`. -/
theorem tvDistVec_pushforward_le_of_coupling {Ω S T : Type*} [Fintype T]
    {mΩ : MeasurableSpace Ω} [MeasurableSpace T] [MeasurableSingletonClass T]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → S} {g : S → T} (hgX : Measurable (g ∘ X)) (hgY : Measurable (g ∘ Y))
    {μ ν : T → ℝ}
    (hμ : ∀ a : T, μ a = P.real {ω | g (X ω) = a})
    (hν : ∀ a : T, ν a = P.real {ω | g (Y ω) = a}) :
    tvDistVec μ ν ≤ P.real {ω | g (X ω) ≠ g (Y ω)} := by
  classical
  have hsum_eq : ∑ a : T, μ a = ∑ a : T, ν a := by
    have h1 : ∀ Z : Ω → S, Measurable (g ∘ Z) →
        ∑ a : T, P.real {ω | g (Z ω) = a} = 1 := fun Z hZ ↦ by
      rw [← measureReal_biUnion_finset (μ := P) (s := Finset.univ)
        (f := fun a : T ↦ {ω : Ω | g (Z ω) = a})
        (fun a _ b _ hab ↦ Set.disjoint_left.mpr fun ω (h1 : g (Z ω) = a) (h2 : g (Z ω) = b) ↦
          hab (h1.symm.trans h2)) (fun a _ ↦ hZ (measurableSet_singleton a))]
      have huniv : (⋃ a ∈ (Finset.univ : Finset T), {ω | g (Z ω) = a}) = Set.univ := by
        ext ω; simp
      rw [huniv, Measure.real, measure_univ, ENNReal.toReal_one]
    simp_rw [hμ, hν]; rw [h1 X hgX, h1 Y hgY]
  rw [tvDistVec_eq_sup' hsum_eq]
  refine Finset.sup'_le _ _ fun A _ ↦ ?_
  have hsumA : ∀ Z : Ω → S, Measurable (g ∘ Z) →
      ∑ a ∈ A, P.real {ω | g (Z ω) = a} = P.real {ω | g (Z ω) ∈ A} := fun Z hZ ↦ by
    rw [← measureReal_biUnion_finset (μ := P) (s := A)
      (f := fun a : T ↦ {ω : Ω | g (Z ω) = a})
      (fun a _ b _ hab ↦ Set.disjoint_left.mpr fun ω (h1 : g (Z ω) = a) (h2 : g (Z ω) = b) ↦
        hab (h1.symm.trans h2)) (fun a _ ↦ hZ (measurableSet_singleton a))]
    congr 1; ext ω; simp
  have hdiff : ∑ a ∈ A, (μ a - ν a) =
      P.real {ω | g (X ω) ∈ A} - P.real {ω | g (Y ω) ∈ A} := by
    rw [Finset.sum_sub_distrib]; simp_rw [hμ, hν]; rw [hsumA X hgX, hsumA Y hgY]
  rw [hdiff, abs_le]
  have hbound : ∀ (U V : Ω → S),
      P.real {ω | g (U ω) ∈ A} - P.real {ω | g (V ω) ∈ A} ≤ P.real {ω | g (U ω) ≠ g (V ω)} := by
    intro U V
    have hsub : {ω | g (U ω) ∈ A} ⊆ {ω | g (V ω) ∈ A} ∪ {ω | g (U ω) ≠ g (V ω)} := by
      intro ω hω
      by_cases heq : g (U ω) = g (V ω)
      · left; exact show g (V ω) ∈ A by rwa [← heq]
      · right; exact heq
    have h1 := measureReal_mono (μ := P) hsub
    have h2 := measureReal_union_le (μ := P) {ω | g (V ω) ∈ A} {ω | g (U ω) ≠ g (V ω)}
    linarith
  refine ⟨?_, hbound X Y⟩
  have hsymm : {ω | g (Y ω) ≠ g (X ω)} = {ω | g (X ω) ≠ g (Y ω)} := by ext ω; exact ne_comm
  linarith [hbound Y X, congrArg P.real hsymm]

/-! ### Section 2 Definitions: Load Profile Chain -/

/-- Path law of the load profile chain on `LoadSpace Q n κ` with initial measure `ν`. -/
noncomputable def loadChainLaw (Q n κ : ℕ) (ν : Measure (LoadSpace Q n κ)) :
    Measure (ℕ → LoadSpace Q n κ) :=
  markovChainLaw ν (loadKernel Q n κ)

lemma loadChainLaw_def (Q n κ : ℕ) (ν : Measure (LoadSpace Q n κ)) :
    loadChainLaw Q n κ ν = markovChainLaw ν (loadKernel Q n κ) := by rfl

instance instIsProbabilityMeasureLoadChainLaw (Q n κ : ℕ) (ν : Measure (LoadSpace Q n κ))
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (loadChainLaw Q n κ ν) := by
  unfold loadChainLaw; infer_instance

/-- Path law of the Glauber congestion dynamics on `ConfigSpace Q n κ` with initial measure `ν`. -/
noncomputable def glauberChainLaw (Q n κ : ℕ) (ν : Measure (ConfigSpace Q n κ)) :
    Measure (ℕ → ConfigSpace Q n κ) :=
  markovChainLaw ν (glauberKernel Q n κ)

lemma glauberChainLaw_def (Q n κ : ℕ) (ν : Measure (ConfigSpace Q n κ)) :
    glauberChainLaw Q n κ ν = markovChainLaw ν (glauberKernel Q n κ) := by rfl

instance instIsProbabilityMeasureGlauberChainLaw (Q n κ : ℕ) (ν : Measure (ConfigSpace Q n κ))
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (glauberChainLaw Q n κ ν) := by
  unfold glauberChainLaw; infer_instance

/-- Pushing forward the Glauber dynamics path law along `toLoad` yields the load profile chain
path law. -/
theorem glauberChainLaw_map_toLoad (Q n κ : ℕ) (ν : Measure (ConfigSpace Q n κ))
    [IsFiniteMeasure ν] :
    (glauberChainLaw Q n κ ν).map (fun ω t ↦ toLoad (ω t)) =
      loadChainLaw Q n κ (ν.map toLoad) := by
  rw [glauberChainLaw_def, loadChainLaw_def]
  refine Measure.markovChainLaw_map_comp ν (glauberKernel Q n κ) (loadKernel Q n κ)
    Measurable.of_discrete fun σ ↦ ?_
  refine Measure.ext_of_singleton fun ξ ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton ξ),
    loadKernel_apply_singleton]
  have hpre : (toLoad ⁻¹' ({ξ} : Set (LoadSpace Q n κ))) =
      ⋃ σ' ∈ Finset.univ.filter (fun σ' : ConfigSpace Q n κ ↦ toLoad σ' = ξ), {σ'} := by
    ext σ'; simp
  rw [hpre, measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
    (fun _ _ ↦ measurableSet_singleton _)]
  simp_rw [glauberKernel_apply_singleton]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun σ' _ ↦
    (isStochasticMatrix_glauberMatrix Q n κ).nonneg _ _),
    sum_glauberMatrix_toLoad_eq_loadMatrix σ ξ]

/-- Drift rate constant $\gamma = \frac{1}{(1 - \rho)\rho}$ of the load profile chain. -/
noncomputable def loadGamma (ρ : ℝ) : ℝ := 1 / ((1 - ρ) * ρ)

lemma loadGamma_def (ρ : ℝ) : loadGamma ρ = 1 / ((1 - ρ) * ρ) := by rfl

lemma loadGamma_pos {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : 0 < loadGamma ρ := by
  rw [loadGamma_def]; positivity

/-- Centered normalized load vector $\Delta(\xi) = (\xi_v / N - \rho / Q)_{v \in S}$ in
$\mathbb{R}^Q$, where $N = \kappa Q$. -/
noncomputable def loadDelta (Q n κ : ℕ) (ρ : ℝ) (ξ : LoadSpace Q n κ) :
    EuclideanSpace ℝ (Fin Q) :=
  (EuclideanSpace.equiv (Fin Q) ℝ).symm fun v ↦
    (ξ.1 v : ℝ) / ((κ * Q : ℕ) : ℝ) - ρ / (Q : ℝ)

lemma loadDelta_apply (Q n κ : ℕ) (ρ : ℝ) (ξ : LoadSpace Q n κ) (v : Fin Q) :
    loadDelta Q n κ ρ ξ v = (ξ.1 v : ℝ) / ((κ * Q : ℕ) : ℝ) - ρ / (Q : ℝ) := by rfl

lemma norm_loadDelta_sq_eq (Q n κ : ℕ) (ρ : ℝ) (ξ : LoadSpace Q n κ) :
    ‖loadDelta Q n κ ρ ξ‖ ^ 2 =
      ∑ v : Fin Q, ((ξ.1 v : ℝ) / ((κ * Q : ℕ) : ℝ) - ρ / (Q : ℝ)) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, loadDelta_apply]

lemma norm_loadDelta_sq_le {Q n κ : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (ξ : LoadSpace Q n κ) :
    ‖loadDelta Q n κ ρ ξ‖ ^ 2 ≤ (Q : ℝ) := by
  rw [norm_loadDelta_sq_eq]
  have hterm : ∀ v : Fin Q,
      ((ξ.1 v : ℝ) / ((κ * Q : ℕ) : ℝ) - ρ / (Q : ℝ)) ^ 2 ≤ 1 := fun v ↦ by
    have h1 : 0 ≤ (ξ.1 v : ℝ) / ((κ * Q : ℕ) : ℝ) := by positivity
    have h2 : (ξ.1 v : ℝ) / ((κ * Q : ℕ) : ℝ) ≤ 1 := by
      rcases Nat.eq_zero_or_pos (κ * Q) with hN0 | hNpos
      · simp [hN0]
      · rw [div_le_one (by positivity)]
        have hle : ξ.1 v ≤ κ * Q := by
          calc ξ.1 v ≤ κ := ξ.2.1 v
            _ = κ * 1 := (mul_one κ).symm
            _ ≤ κ * Q := Nat.mul_le_mul_left κ (Nat.pos_of_ne_zero (right_ne_zero_of_mul hNpos.ne'))
        exact_mod_cast hle
    have h3 : 0 ≤ ρ / (Q : ℝ) := by positivity
    have h4 : ρ / (Q : ℝ) ≤ 1 := by
      rcases Nat.eq_zero_or_pos Q with rfl | hQ
      · simp
      · rw [div_le_one (by positivity)]
        have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
        linarith
    nlinarith
  calc ∑ v : Fin Q, ((ξ.1 v : ℝ) / ((κ * Q : ℕ) : ℝ) - ρ / (Q : ℝ)) ^ 2
      ≤ ∑ _v : Fin Q, (1 : ℝ) := Finset.sum_le_sum fun v _ ↦ hterm v
    _ = (Q : ℝ) := by simp

lemma norm_loadDelta_le {Q n κ : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (ξ : LoadSpace Q n κ) :
    ‖loadDelta Q n κ ρ ξ‖ ≤ Real.sqrt (Q : ℝ) := by
  have hsq := norm_loadDelta_sq_le hρ0 hρ1 ξ
  rw [← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt hsq

/-- Typical load set $\Xi(\delta) = \{\xi \in \Xi_{n,S,\kappa} : \|\Delta(\xi)\| \le \delta\}$. -/
def loadGoodSet (Q n κ : ℕ) (ρ δ : ℝ) : Set (LoadSpace Q n κ) :=
  {ξ | ‖loadDelta Q n κ ρ ξ‖ ≤ δ}

lemma mem_loadGoodSet_iff {Q n κ : ℕ} {ρ δ : ℝ} {ξ : LoadSpace Q n κ} :
    ξ ∈ loadGoodSet Q n κ ρ δ ↔ ‖loadDelta Q n κ ρ ξ‖ ≤ δ := by rfl

/-- Total-variation-scaled $\ell^1$ discrepancy between two load profiles,
$D(\xi, \tilde\xi) = \frac{1}{2} \sum_{v \in S} |\xi_v - \tilde\xi_v|$. -/
noncomputable def loadDiscrepancy {Q n κ : ℕ} (ξ η : LoadSpace Q n κ) : ℝ :=
  (1 / 2 : ℝ) * ∑ v : Fin Q, |(ξ.1 v : ℝ) - (η.1 v : ℝ)|

lemma loadDiscrepancy_def {Q n κ : ℕ} (ξ η : LoadSpace Q n κ) :
    loadDiscrepancy ξ η = (1 / 2 : ℝ) * ∑ v : Fin Q, |(ξ.1 v : ℝ) - (η.1 v : ℝ)| := by rfl

lemma loadDiscrepancy_nonneg {Q n κ : ℕ} (ξ η : LoadSpace Q n κ) :
    0 ≤ loadDiscrepancy ξ η := by
  rw [loadDiscrepancy_def]; positivity

lemma loadDiscrepancy_symm {Q n κ : ℕ} (ξ η : LoadSpace Q n κ) :
    loadDiscrepancy ξ η = loadDiscrepancy η ξ := by
  simp only [loadDiscrepancy_def, abs_sub_comm]

lemma loadDiscrepancy_eq_zero_iff {Q n κ : ℕ} {ξ η : LoadSpace Q n κ} :
    loadDiscrepancy ξ η = 0 ↔ ξ = η := by
  rw [loadDiscrepancy_def, mul_eq_zero]
  simp only [one_div, inv_eq_zero, OfNat.ofNat_ne_zero, false_or]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun v _ ↦ abs_nonneg _)]
  constructor
  · intro h
    refine LoadSpace.ext (funext fun v ↦ ?_)
    have hv := abs_eq_zero.mp (h v (Finset.mem_univ v))
    exact_mod_cast sub_eq_zero.mp hv
  · rintro rfl v _; simp

/-- Because $\sum_v \xi_v = \sum_v \tilde\xi_v = n$, the discrepancy equals both the total
positive excess $\sum_v (\xi_v - \tilde\xi_v)_+$ and the total negative deficit. -/
lemma loadDiscrepancy_eq_sum_pos {Q n κ : ℕ} (ξ η : LoadSpace Q n κ) :
    loadDiscrepancy ξ η = ∑ v : Fin Q, ((ξ.1 v - η.1 v : ℕ) : ℝ) := by
  have hsum : ∑ v : Fin Q, ((ξ.1 v : ℝ) - (η.1 v : ℝ)) = 0 := by
    rw [Finset.sum_sub_distrib]
    have h1 : (∑ v : Fin Q, (ξ.1 v : ℝ)) = (n : ℝ) := by exact_mod_cast ξ.2.2
    have h2 : (∑ v : Fin Q, (η.1 v : ℝ)) = (n : ℝ) := by exact_mod_cast η.2.2
    linarith
  have hpt : ∀ v : Fin Q,
      |(ξ.1 v : ℝ) - (η.1 v : ℝ)| + ((ξ.1 v : ℝ) - (η.1 v : ℝ)) =
        2 * ((ξ.1 v - η.1 v : ℕ) : ℝ) := fun v ↦ by
    by_cases h : η.1 v ≤ ξ.1 v
    · rw [Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]; ring
    · push Not at h
      rw [Nat.sub_eq_zero_of_le h.le, Nat.cast_zero, mul_zero,
        abs_of_neg (sub_neg.mpr (Nat.cast_lt.mpr h))]; ring
  have hadd : ∑ v : Fin Q, |(ξ.1 v : ℝ) - (η.1 v : ℝ)| =
      2 * ∑ v : Fin Q, ((ξ.1 v - η.1 v : ℕ) : ℝ) := by
    calc ∑ v : Fin Q, |(ξ.1 v : ℝ) - (η.1 v : ℝ)|
        = ∑ v : Fin Q, (|(ξ.1 v : ℝ) - (η.1 v : ℝ)| + ((ξ.1 v : ℝ) - (η.1 v : ℝ))) := by
            rw [Finset.sum_add_distrib, hsum, add_zero]
      _ = ∑ v : Fin Q, 2 * ((ξ.1 v - η.1 v : ℕ) : ℝ) :=
            Finset.sum_congr rfl fun v _ ↦ hpt v
      _ = 2 * ∑ v : Fin Q, ((ξ.1 v - η.1 v : ℕ) : ℝ) := (Finset.mul_sum _ _ _).symm
  rw [loadDiscrepancy_def, hadd]; ring

lemma loadDiscrepancy_le_of_mem_loadGoodSet {Q n κ : ℕ} {ρ R : ℝ} (hQ : 0 < Q)
    (hκ : 0 < κ) {ξ η : LoadSpace Q n κ}
    (hξ : ξ ∈ loadGoodSet Q n κ ρ (R / Real.sqrt ((κ * Q : ℕ) : ℝ)))
    (hη : η ∈ loadGoodSet Q n κ ρ (R / Real.sqrt ((κ * Q : ℕ) : ℝ))) :
    loadDiscrepancy ξ η ≤ (Q : ℝ) * R * Real.sqrt ((κ * Q : ℕ) : ℝ) := by
  have hN : (0 : ℝ) < ((κ * Q : ℕ) : ℝ) := by positivity
  have hdiff : ‖loadDelta Q n κ ρ ξ - loadDelta Q n κ ρ η‖ ≤
      2 * R / Real.sqrt ((κ * Q : ℕ) : ℝ) := by
    calc ‖loadDelta Q n κ ρ ξ - loadDelta Q n κ ρ η‖
        ≤ ‖loadDelta Q n κ ρ ξ‖ + ‖loadDelta Q n κ ρ η‖ := norm_sub_le _ _
      _ ≤ R / Real.sqrt ((κ * Q : ℕ) : ℝ) + R / Real.sqrt ((κ * Q : ℕ) : ℝ) := add_le_add hξ hη
      _ = 2 * R / Real.sqrt ((κ * Q : ℕ) : ℝ) := by ring
  have hcs : (∑ v : Fin Q, |(ξ.1 v : ℝ) - (η.1 v : ℝ)|) ≤
      Real.sqrt (Q : ℝ) * ((κ * Q : ℕ) : ℝ) * ‖loadDelta Q n κ ρ ξ - loadDelta Q n κ ρ η‖ := by
    have hsq := sq_sum_le_card_mul_sum_sq_fin
      (fun v : Fin Q ↦ |loadDelta Q n κ ρ ξ v - loadDelta Q n κ ρ η v|)
    have hnorm_sq : (∑ v : Fin Q, |loadDelta Q n κ ρ ξ v - loadDelta Q n κ ρ η v| ^ 2) =
        ‖loadDelta Q n κ ρ ξ - loadDelta Q n κ ρ η‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun v _ ↦ by simp [Real.norm_eq_abs]
    rw [hnorm_sq] at hsq
    have hl1 : ∑ v : Fin Q, |loadDelta Q n κ ρ ξ v - loadDelta Q n κ ρ η v| ≤
        Real.sqrt (Q : ℝ) * ‖loadDelta Q n κ ρ ξ - loadDelta Q n κ ρ η‖ := by
      have hnonneg : 0 ≤ ∑ v : Fin Q, |loadDelta Q n κ ρ ξ v - loadDelta Q n κ ρ η v| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hrhs : 0 ≤ Real.sqrt (Q : ℝ) * ‖loadDelta Q n κ ρ ξ - loadDelta Q n κ ρ η‖ := by
        positivity
      rw [← Real.sqrt_sq hnonneg, ← Real.sqrt_sq hrhs]
      refine Real.sqrt_le_sqrt ?_
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg Q)]
      exact hsq
    have hscale : ∑ v : Fin Q, |(ξ.1 v : ℝ) - (η.1 v : ℝ)| =
        ((κ * Q : ℕ) : ℝ) * ∑ v : Fin Q, |loadDelta Q n κ ρ ξ v - loadDelta Q n κ ρ η v| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [loadDelta_apply, loadDelta_apply, sub_sub_sub_cancel_right, ← sub_div, abs_div,
        abs_of_pos hN, mul_div_cancel₀ _ hN.ne']
    rw [hscale]
    calc ((κ * Q : ℕ) : ℝ) * ∑ v : Fin Q, |loadDelta Q n κ ρ ξ v - loadDelta Q n κ ρ η v|
        ≤ ((κ * Q : ℕ) : ℝ) * (Real.sqrt (Q : ℝ) * ‖loadDelta Q n κ ρ ξ - loadDelta Q n κ ρ η‖) :=
          mul_le_mul_of_nonneg_left hl1 hN.le
      _ = Real.sqrt (Q : ℝ) * ((κ * Q : ℕ) : ℝ) * ‖loadDelta Q n κ ρ ξ - loadDelta Q n κ ρ η‖ := by
          ring
  have hsqrtQ_le : Real.sqrt (Q : ℝ) ≤ (Q : ℝ) := by
    have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    calc Real.sqrt (Q : ℝ) ≤ Real.sqrt ((Q : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = (Q : ℝ) := Real.sqrt_sq (Nat.cast_nonneg Q)
  have hR_nn : 0 ≤ R := by
    have h0 : 0 ≤ R / Real.sqrt ((κ * Q : ℕ) : ℝ) := (norm_nonneg _).trans hξ
    exact (div_nonneg_iff.mp h0).elim (fun h ↦ h.1) (fun h ↦ by linarith [Real.sqrt_pos.mpr hN])
  calc loadDiscrepancy ξ η
      = (1 / 2 : ℝ) * ∑ v : Fin Q, |(ξ.1 v : ℝ) - (η.1 v : ℝ)| := rfl
    _ ≤ (1 / 2 : ℝ) * (Real.sqrt (Q : ℝ) * ((κ * Q : ℕ) : ℝ) *
          ‖loadDelta Q n κ ρ ξ - loadDelta Q n κ ρ η‖) := by gcongr
    _ ≤ (1 / 2 : ℝ) * (Real.sqrt (Q : ℝ) * ((κ * Q : ℕ) : ℝ) *
          (2 * R / Real.sqrt ((κ * Q : ℕ) : ℝ))) := by gcongr
    _ = Real.sqrt (Q : ℝ) * R * Real.sqrt ((κ * Q : ℕ) : ℝ) := by
        have hs : Real.sqrt ((κ * Q : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN).ne'
        have hsq : Real.sqrt ((κ * Q : ℕ) : ℝ) ^ 2 = ((κ * Q : ℕ) : ℝ) := Real.sq_sqrt hN.le
        field_simp [hs]; rw [hsq]; ring
    _ ≤ (Q : ℝ) * R * Real.sqrt ((κ * Q : ℕ) : ℝ) := by gcongr

/-- Cutoff time $t_N = \lceil \frac{1}{2}(1 - \rho)\rho N \log N \rceil$ of the load profile chain
for $N = \kappa Q$. -/
noncomputable def loadCutoffTime (Q κ : ℕ) (ρ : ℝ) : ℕ :=
  ⌈(1 / 2 : ℝ) * (1 - ρ) * ρ * ((κ * Q : ℕ) : ℝ) * Real.log ((κ * Q : ℕ) : ℝ)⌉₊

lemma loadCutoffTime_def (Q κ : ℕ) (ρ : ℝ) :
    loadCutoffTime Q κ ρ =
      ⌈(1 / 2 : ℝ) * (1 - ρ) * ρ * ((κ * Q : ℕ) : ℝ) * Real.log ((κ * Q : ℕ) : ℝ)⌉₊ := by rfl

/-! ### Section 3 Definitions: Load Matrix and Congestion Dynamics -/

/-- Entry $(u, v)$ of the load matrix $\xi^{\sigma_0}(\sigma)$: the number of players who chose
resource $u$ in $\sigma_0$ and choose resource $v$ in $\sigma$. -/
def loadMatrixCount {Q n κ : ℕ} (σ₀ σ : ConfigSpace Q n κ) (u v : Fin Q) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ σ₀.1 i = u ∧ σ.1 i = v).card

lemma loadMatrixCount_def {Q n κ : ℕ} (σ₀ σ : ConfigSpace Q n κ) (u v : Fin Q) :
    loadMatrixCount σ₀ σ u v =
      (Finset.univ.filter fun i : Fin n ↦ σ₀.1 i = u ∧ σ.1 i = v).card := by rfl

lemma sum_loadMatrixCount_col {Q n κ : ℕ} (σ₀ σ : ConfigSpace Q n κ) (u : Fin Q) :
    ∑ v : Fin Q, loadMatrixCount σ₀ σ u v = loadCount σ₀.1 u := by
  classical
  simp only [loadMatrixCount_def, loadCount_def]
  rw [← Finset.card_biUnion (fun v₁ _ v₂ _ hne ↦ Finset.disjoint_filter.mpr fun i _ h1 h2 ↦
    hne (h1.2.symm.trans h2.2))]
  congr 1; ext i; simp

lemma sum_loadMatrixCount_row {Q n κ : ℕ} (σ₀ σ : ConfigSpace Q n κ) (v : Fin Q) :
    ∑ u : Fin Q, loadMatrixCount σ₀ σ u v = loadCount σ.1 v := by
  classical
  simp only [loadMatrixCount_def, loadCount_def]
  rw [← Finset.card_biUnion (fun u₁ _ u₂ _ hne ↦ Finset.disjoint_filter.mpr fun i _ h1 h2 ↦
    hne (h1.1.symm.trans h2.1))]
  congr 1; ext i; simp

lemma loadMatrixCount_le_loadCount_left {Q n κ : ℕ} (σ₀ σ : ConfigSpace Q n κ) (u v : Fin Q) :
    loadMatrixCount σ₀ σ u v ≤ loadCount σ₀.1 u := by
  rw [← sum_loadMatrixCount_col σ₀ σ u]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)

lemma loadMatrixCount_le_loadCount_right {Q n κ : ℕ} (σ₀ σ : ConfigSpace Q n κ) (u v : Fin Q) :
    loadMatrixCount σ₀ σ u v ≤ loadCount σ.1 v := by
  rw [← sum_loadMatrixCount_row σ₀ σ v]
  exact Finset.single_le_sum (f := fun u' ↦ loadMatrixCount σ₀ σ u' v)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u)

lemma loadMatrixCount_le_cap {Q n κ : ℕ} (σ₀ σ : ConfigSpace Q n κ) (u v : Fin Q) :
    loadMatrixCount σ₀ σ u v ≤ κ :=
  (loadMatrixCount_le_loadCount_left σ₀ σ u v).trans (σ₀.2 u)

lemma loadMatrixCount_self {Q n κ : ℕ} (σ₀ : ConfigSpace Q n κ) (u v : Fin Q) :
    loadMatrixCount σ₀ σ₀ u v = if u = v then loadCount σ₀.1 u else 0 := by
  classical
  simp only [loadMatrixCount_def, loadCount_def]
  split_ifs with h
  · subst h; congr 1; ext i; simp
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ ⟨h1, h2⟩; exact h (h1.symm.trans h2)

/-- Change of `loadMatrixCount` when player `i` switches from `σ.1 i` to `w`. -/
lemma loadMatrixCount_updateConfig {Q n κ : ℕ} (σ₀ σ : ConfigSpace Q n κ) (i : Fin n) (w : Fin Q)
    (hw : w = σ.1 i ∨ loadCount σ.1 w < κ) (u v : Fin Q) :
    (loadMatrixCount σ₀ (updateConfig σ i w hw) u v : ℝ) - (loadMatrixCount σ₀ σ u v : ℝ) =
      (if σ₀.1 i = u ∧ w = v then (1 : ℝ) else 0) -
        (if σ₀.1 i = u ∧ σ.1 i = v then (1 : ℝ) else 0) := by
  classical
  have hcard : ∀ τ : ConfigSpace Q n κ,
      (loadMatrixCount σ₀ τ u v : ℝ) =
        ∑ j : Fin n, if σ₀.1 j = u ∧ τ.1 j = v then (1 : ℝ) else 0 := fun τ ↦ by
    rw [loadMatrixCount_def, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
  rw [hcard, hcard, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · simp [updateConfig_val]
  · intro j _ hji
    simp [updateConfig_val, Function.update_of_ne hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- State space $\mathcal{M}(\sigma_0)$ of load matrices compatible with initial configuration
$\sigma_0$. -/
@[expose] def LoadMatrixSpace {Q n κ : ℕ} (σ₀ : ConfigSpace Q n κ) : Type :=
  {M : Fin Q → Fin Q → ℕ //
    (∀ u v : Fin Q, M u v ≤ κ) ∧ ∀ u : Fin Q, ∑ v : Fin Q, M u v = loadCount σ₀.1 u}

noncomputable instance instFintypeLoadMatrixSpace {Q n κ : ℕ} (σ₀ : ConfigSpace Q n κ) :
    Fintype (LoadMatrixSpace σ₀) := by
  classical
  let e : LoadMatrixSpace σ₀ ↪ (Fin Q → Fin Q → Fin (κ + 1)) :=
    ⟨fun M u v ↦ ⟨M.1 u v, Nat.lt_succ_of_le (M.2.1 u v)⟩, fun M₁ M₂ h ↦
      Subtype.ext (funext fun u ↦ funext fun v ↦ by
        have := congrArg (fun f : Fin Q → Fin Q → Fin (κ + 1) ↦ (f u v).1) h
        exact this)⟩
  exact Fintype.ofInjective e e.injective

instance instDecidableEqLoadMatrixSpace {Q n κ : ℕ} (σ₀ : ConfigSpace Q n κ) :
    DecidableEq (LoadMatrixSpace σ₀) := fun a b ↦
  decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm

instance instMeasurableSpaceLoadMatrixSpace {Q n κ : ℕ} (σ₀ : ConfigSpace Q n κ) :
    MeasurableSpace (LoadMatrixSpace σ₀) := ⊤

instance instMeasurableSingletonClassLoadMatrixSpace {Q n κ : ℕ} (σ₀ : ConfigSpace Q n κ) :
    MeasurableSingletonClass (LoadMatrixSpace σ₀) := ⟨fun _ ↦ trivial⟩

/-- Map a configuration $\sigma \in \mathcal{S}_n$ to its load matrix
$\xi^{\sigma_0}(\sigma) \in \mathcal{M}(\sigma_0)$. -/
def toLoadMatrix {Q n κ : ℕ} (σ₀ σ : ConfigSpace Q n κ) : LoadMatrixSpace σ₀ :=
  ⟨loadMatrixCount σ₀ σ, fun u v ↦ loadMatrixCount_le_cap σ₀ σ u v,
    fun u ↦ sum_loadMatrixCount_col σ₀ σ u⟩

lemma toLoadMatrix_apply {Q n κ : ℕ} (σ₀ σ : ConfigSpace Q n κ) (u v : Fin Q) :
    (toLoadMatrix σ₀ σ).1 u v = loadMatrixCount σ₀ σ u v := by rfl

/-- Pushforward $\bar\mu_n^{\sigma_0}$ of the Gibbs distribution $\mu_n$ onto
$\mathcal{M}(\sigma_0)$. -/
noncomputable def loadMatrixStationaryDist {Q n κ : ℕ} (σ₀ : ConfigSpace Q n κ)
    (M : LoadMatrixSpace σ₀) : ℝ :=
  ∑ σ ∈ Finset.univ.filter (fun σ : ConfigSpace Q n κ ↦ toLoadMatrix σ₀ σ = M), gibbsDist σ

lemma loadMatrixStationaryDist_def {Q n κ : ℕ} (σ₀ : ConfigSpace Q n κ)
    (M : LoadMatrixSpace σ₀) :
    loadMatrixStationaryDist σ₀ M =
      ∑ σ ∈ Finset.univ.filter (fun σ : ConfigSpace Q n κ ↦ toLoadMatrix σ₀ σ = M),
        gibbsDist σ := by rfl

/-- Normalized load matrix entry $\bar\xi_{u,v}^{\sigma_0}(\sigma) = \xi_{u,v}^{\sigma_0}(\sigma)
/ \xi_u(\sigma_0)$. -/
noncomputable def normLoadMatrix {Q n κ : ℕ} (σ₀ σ : ConfigSpace Q n κ) (u v : Fin Q) : ℝ :=
  (loadMatrixCount σ₀ σ u v : ℝ) / (loadCount σ₀.1 u : ℝ)

lemma normLoadMatrix_def {Q n κ : ℕ} (σ₀ σ : ConfigSpace Q n κ) (u v : Fin Q) :
    normLoadMatrix σ₀ σ u v = (loadMatrixCount σ₀ σ u v : ℝ) / (loadCount σ₀.1 u : ℝ) := by rfl

/-- Row-$u$ centered normalized load matrix vector
$\mathbf{\Delta}_u^{\sigma_0}(\sigma) = (\bar\xi_{u,v}^{\sigma_0}(\sigma) - 1/Q)_{v \in S}$. -/
noncomputable def loadMatrixDelta {Q n κ : ℕ} (σ₀ σ : ConfigSpace Q n κ) (u : Fin Q) :
    EuclideanSpace ℝ (Fin Q) :=
  (EuclideanSpace.equiv (Fin Q) ℝ).symm fun v ↦ normLoadMatrix σ₀ σ u v - 1 / (Q : ℝ)

lemma loadMatrixDelta_apply {Q n κ : ℕ} (σ₀ σ : ConfigSpace Q n κ) (u v : Fin Q) :
    loadMatrixDelta σ₀ σ u v = normLoadMatrix σ₀ σ u v - 1 / (Q : ℝ) := by rfl

lemma norm_loadMatrixDelta_sq_eq {Q n κ : ℕ} (σ₀ σ : ConfigSpace Q n κ) (u : Fin Q) :
    ‖loadMatrixDelta σ₀ σ u‖ ^ 2 = ∑ v : Fin Q, (normLoadMatrix σ₀ σ u v - 1 / (Q : ℝ)) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, loadMatrixDelta_apply]

lemma norm_loadMatrixDelta_sq_le {Q n κ : ℕ} (σ₀ σ : ConfigSpace Q n κ) (u : Fin Q) :
    ‖loadMatrixDelta σ₀ σ u‖ ^ 2 ≤ (Q : ℝ) := by
  rw [norm_loadMatrixDelta_sq_eq]
  have hterm : ∀ v : Fin Q, (normLoadMatrix σ₀ σ u v - 1 / (Q : ℝ)) ^ 2 ≤ 1 := fun v ↦ by
    have h1 : 0 ≤ normLoadMatrix σ₀ σ u v := by rw [normLoadMatrix_def]; positivity
    have h2 : normLoadMatrix σ₀ σ u v ≤ 1 := by
      rw [normLoadMatrix_def]
      rcases Nat.eq_zero_or_pos (loadCount σ₀.1 u) with h0 | hpos
      · simp [h0]
      · rw [div_le_one (by positivity)]
        exact_mod_cast loadMatrixCount_le_loadCount_left σ₀ σ u v
    have h3 : 0 ≤ 1 / (Q : ℝ) := by positivity
    have h4 : 1 / (Q : ℝ) ≤ 1 := by
      rcases Nat.eq_zero_or_pos Q with rfl | hQ
      · simp
      · rw [div_le_one (by positivity)]; exact_mod_cast hQ
    nlinarith
  calc ∑ v : Fin Q, (normLoadMatrix σ₀ σ u v - 1 / (Q : ℝ)) ^ 2
      ≤ ∑ _v : Fin Q, (1 : ℝ) := Finset.sum_le_sum fun v _ ↦ hterm v
    _ = (Q : ℝ) := by simp

lemma norm_loadMatrixDelta_le {Q n κ : ℕ} (σ₀ σ : ConfigSpace Q n κ) (u : Fin Q) :
    ‖loadMatrixDelta σ₀ σ u‖ ≤ Real.sqrt (Q : ℝ) := by
  rw [← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt (norm_loadMatrixDelta_sq_le σ₀ σ u)

/-- Typical configuration set $\mathcal{S}(\delta) = \{\sigma \in \mathcal{S}_n :
\xi(\sigma) \in \Xi(\delta)\}$. -/
def configGoodSet (Q n κ : ℕ) (ρ δ : ℝ) : Set (ConfigSpace Q n κ) :=
  {σ | toLoad σ ∈ loadGoodSet Q n κ ρ δ}

lemma mem_configGoodSet_iff {Q n κ : ℕ} {ρ δ : ℝ} {σ : ConfigSpace Q n κ} :
    σ ∈ configGoodSet Q n κ ρ δ ↔ ‖loadDelta Q n κ ρ (toLoad σ)‖ ≤ δ := by rfl

/-- Typical load-matrix configuration set
$\mathcal{S}(\sigma_0, \delta) = \{\sigma \in \mathcal{S}_n :
\max_{u \in S} \|\mathbf{\Delta}_u^{\sigma_0}(\sigma)\| \le \delta\}$. -/
def configMatrixGoodSet {Q n κ : ℕ} (σ₀ : ConfigSpace Q n κ) (δ : ℝ) : Set (ConfigSpace Q n κ) :=
  {σ | ∀ u : Fin Q, ‖loadMatrixDelta σ₀ σ u‖ ≤ δ}

lemma mem_configMatrixGoodSet_iff {Q n κ : ℕ} {σ₀ σ : ConfigSpace Q n κ} {δ : ℝ} :
    σ ∈ configMatrixGoodSet σ₀ δ ↔ ∀ u : Fin Q, ‖loadMatrixDelta σ₀ σ u‖ ≤ δ := by rfl

/-- If every row of $\sigma_0$ is positive and $\sigma \in \mathcal{S}(\sigma_0, \delta)$, then
the centered load vector $\Delta(\sigma)$ satisfies
$\|\Delta(\sigma)\| \le \delta \frac{n}{N} + \frac{|\rho - n/N|}{\sqrt{Q}}$. -/
theorem norm_loadDelta_le_of_mem_configMatrixGoodSet {Q n κ : ℕ} {ρ δ : ℝ} (hQ : 0 < Q)
    (hκ : 0 < κ) {σ₀ σ : ConfigSpace Q n κ}
    (hpos : ∀ u : Fin Q, 0 < loadCount σ₀.1 u)
    (hσ : σ ∈ configMatrixGoodSet σ₀ δ) :
    ‖loadDelta Q n κ ρ (toLoad σ)‖ ≤
      δ * (n : ℝ) / ((κ * Q : ℕ) : ℝ) + |ρ - (n : ℝ) / ((κ * Q : ℕ) : ℝ)| / Real.sqrt (Q : ℝ) := by
  have hN : (0 : ℝ) < ((κ * Q : ℕ) : ℝ) := by positivity
  have hQr : (0 : ℝ) < (Q : ℝ) := by positivity
  let w : EuclideanSpace ℝ (Fin Q) :=
    (EuclideanSpace.equiv (Fin Q) ℝ).symm fun _ ↦
      ((n : ℝ) / ((κ * Q : ℕ) : ℝ) - ρ) / (Q : ℝ)
  have hw_apply : ∀ v : Fin Q, w v = ((n : ℝ) / ((κ * Q : ℕ) : ℝ) - ρ) / (Q : ℝ) := fun _ ↦ rfl
  have hsplit : loadDelta Q n κ ρ (toLoad σ) =
      (((κ * Q : ℕ) : ℝ)⁻¹ • ∑ u : Fin Q, (loadCount σ₀.1 u : ℝ) • loadMatrixDelta σ₀ σ u) + w := by
    ext v
    have hsum_v : (∑ u : Fin Q, (loadCount σ₀.1 u : ℝ) • loadMatrixDelta σ₀ σ u) v =
        ∑ u : Fin Q, (loadCount σ₀.1 u : ℝ) * (normLoadMatrix σ₀ σ u v - 1 / (Q : ℝ)) := by
      have hlin : ∀ s : Finset (Fin Q),
          (∑ u ∈ s, (loadCount σ₀.1 u : ℝ) • loadMatrixDelta σ₀ σ u) v =
            ∑ u ∈ s, (loadCount σ₀.1 u : ℝ) * (normLoadMatrix σ₀ σ u v - 1 / (Q : ℝ)) := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            loadMatrixDelta_apply, ih]
      exact hlin Finset.univ
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, loadDelta_apply, toLoad_apply, hsum_v,
      hw_apply]
    have hrow : ∑ u : Fin Q, (loadCount σ₀.1 u : ℝ) * (normLoadMatrix σ₀ σ u v - 1 / (Q : ℝ)) =
        (loadCount σ.1 v : ℝ) - (n : ℝ) / (Q : ℝ) := by
      have hterm : ∀ u : Fin Q, (loadCount σ₀.1 u : ℝ) * (normLoadMatrix σ₀ σ u v - 1 / (Q : ℝ)) =
          (loadMatrixCount σ₀ σ u v : ℝ) - (loadCount σ₀.1 u : ℝ) / (Q : ℝ) := fun u ↦ by
        rw [normLoadMatrix_def, mul_sub, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (hpos u).ne')]
        ring
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, ← Finset.sum_div]
      have h1 : (∑ u : Fin Q, (loadMatrixCount σ₀ σ u v : ℝ)) = (loadCount σ.1 v : ℝ) := by
        exact_mod_cast sum_loadMatrixCount_row σ₀ σ v
      have h2 : (∑ u : Fin Q, (loadCount σ₀.1 u : ℝ)) = (n : ℝ) := by
        exact_mod_cast sum_loadCount σ₀.1
      rw [h1, h2]
    rw [hrow]
    field_simp [hN.ne', hQr.ne']
    ring
  have hnorm_sum : ‖((κ * Q : ℕ) : ℝ)⁻¹ •
      ∑ u : Fin Q, (loadCount σ₀.1 u : ℝ) • loadMatrixDelta σ₀ σ u‖ ≤
      δ * (n : ℝ) / ((κ * Q : ℕ) : ℝ) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN.le)]
    calc ((κ * Q : ℕ) : ℝ)⁻¹ * ‖∑ u : Fin Q, (loadCount σ₀.1 u : ℝ) • loadMatrixDelta σ₀ σ u‖
        ≤ ((κ * Q : ℕ) : ℝ)⁻¹ * ∑ u : Fin Q, ‖(loadCount σ₀.1 u : ℝ) • loadMatrixDelta σ₀ σ u‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hN.le)
      _ ≤ ((κ * Q : ℕ) : ℝ)⁻¹ * ∑ u : Fin Q, (loadCount σ₀.1 u : ℝ) * δ := by
          gcongr with u
          rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
          exact mul_le_mul_of_nonneg_left (hσ u) (Nat.cast_nonneg _)
      _ = δ * (n : ℝ) / ((κ * Q : ℕ) : ℝ) := by
          rw [← Finset.sum_mul]
          have h2 : (∑ u : Fin Q, (loadCount σ₀.1 u : ℝ)) = (n : ℝ) := by
            exact_mod_cast sum_loadCount σ₀.1
          rw [h2]; ring
  have hnorm_w : ‖w‖ = |ρ - (n : ℝ) / ((κ * Q : ℕ) : ℝ)| / Real.sqrt (Q : ℝ) := by
    have hsq : ‖w‖ ^ 2 = (|ρ - (n : ℝ) / ((κ * Q : ℕ) : ℝ)| / Real.sqrt (Q : ℝ)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp_rw [Real.norm_eq_abs, sq_abs, hw_apply]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow, div_pow,
        Real.sq_sqrt hQr.le, sq_abs]
      field_simp [hQr.ne']; ring
    rw [← Real.sqrt_sq (norm_nonneg w), hsq, Real.sqrt_sq (by positivity)]
  calc ‖loadDelta Q n κ ρ (toLoad σ)‖
      = ‖(((κ * Q : ℕ) : ℝ)⁻¹ • ∑ u : Fin Q, (loadCount σ₀.1 u : ℝ) • loadMatrixDelta σ₀ σ u) +
          w‖ := by rw [hsplit]
    _ ≤ ‖((κ * Q : ℕ) : ℝ)⁻¹ • ∑ u : Fin Q, (loadCount σ₀.1 u : ℝ) • loadMatrixDelta σ₀ σ u‖ +
          ‖w‖ := norm_add_le _ _
    _ ≤ δ * (n : ℝ) / ((κ * Q : ℕ) : ℝ) +
          |ρ - (n : ℝ) / ((κ * Q : ℕ) : ℝ)| / Real.sqrt (Q : ℝ) := by
        rw [hnorm_w]; linarith

/-- Row-$u$ discrepancy $D_u^{\sigma_0}(\sigma, \tilde\sigma) = \frac{1}{2} \sum_{v \in S}
|\xi_{u,v}^{\sigma_0}(\sigma) - \xi_{u,v}^{\sigma_0}(\tilde\sigma)|$. -/
noncomputable def matrixRowDiscrepancy {Q n κ : ℕ} (σ₀ σ τ : ConfigSpace Q n κ) (u : Fin Q) : ℝ :=
  (1 / 2 : ℝ) * ∑ v : Fin Q, |(loadMatrixCount σ₀ σ u v : ℝ) - (loadMatrixCount σ₀ τ u v : ℝ)|

lemma matrixRowDiscrepancy_def {Q n κ : ℕ} (σ₀ σ τ : ConfigSpace Q n κ) (u : Fin Q) :
    matrixRowDiscrepancy σ₀ σ τ u =
      (1 / 2 : ℝ) * ∑ v : Fin Q,
        |(loadMatrixCount σ₀ σ u v : ℝ) - (loadMatrixCount σ₀ τ u v : ℝ)| := by rfl

lemma matrixRowDiscrepancy_nonneg {Q n κ : ℕ} (σ₀ σ τ : ConfigSpace Q n κ) (u : Fin Q) :
    0 ≤ matrixRowDiscrepancy σ₀ σ τ u := by
  rw [matrixRowDiscrepancy_def]; positivity

lemma matrixRowDiscrepancy_eq_sum_pos {Q n κ : ℕ} (σ₀ σ τ : ConfigSpace Q n κ) (u : Fin Q) :
    matrixRowDiscrepancy σ₀ σ τ u =
      ∑ v : Fin Q, ((loadMatrixCount σ₀ σ u v - loadMatrixCount σ₀ τ u v : ℕ) : ℝ) := by
  have hsum : ∑ v : Fin Q,
      ((loadMatrixCount σ₀ σ u v : ℝ) - (loadMatrixCount σ₀ τ u v : ℝ)) = 0 := by
    rw [Finset.sum_sub_distrib]
    have h1 : (∑ v : Fin Q, (loadMatrixCount σ₀ σ u v : ℝ)) = (loadCount σ₀.1 u : ℝ) := by
      exact_mod_cast sum_loadMatrixCount_col σ₀ σ u
    have h2 : (∑ v : Fin Q, (loadMatrixCount σ₀ τ u v : ℝ)) = (loadCount σ₀.1 u : ℝ) := by
      exact_mod_cast sum_loadMatrixCount_col σ₀ τ u
    linarith
  have hpt : ∀ v : Fin Q,
      |(loadMatrixCount σ₀ σ u v : ℝ) - (loadMatrixCount σ₀ τ u v : ℝ)| +
        ((loadMatrixCount σ₀ σ u v : ℝ) - (loadMatrixCount σ₀ τ u v : ℝ)) =
        2 * ((loadMatrixCount σ₀ σ u v - loadMatrixCount σ₀ τ u v : ℕ) : ℝ) := fun v ↦ by
    by_cases h : loadMatrixCount σ₀ τ u v ≤ loadMatrixCount σ₀ σ u v
    · rw [Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]; ring
    · push Not at h
      rw [Nat.sub_eq_zero_of_le h.le, Nat.cast_zero, mul_zero,
        abs_of_neg (sub_neg.mpr (Nat.cast_lt.mpr h))]; ring
  have hadd : ∑ v : Fin Q, |(loadMatrixCount σ₀ σ u v : ℝ) - (loadMatrixCount σ₀ τ u v : ℝ)| =
      2 * ∑ v : Fin Q, ((loadMatrixCount σ₀ σ u v - loadMatrixCount σ₀ τ u v : ℕ) : ℝ) := by
    calc ∑ v : Fin Q, |(loadMatrixCount σ₀ σ u v : ℝ) - (loadMatrixCount σ₀ τ u v : ℝ)|
        = ∑ v : Fin Q, (|(loadMatrixCount σ₀ σ u v : ℝ) - (loadMatrixCount σ₀ τ u v : ℝ)| +
            ((loadMatrixCount σ₀ σ u v : ℝ) - (loadMatrixCount σ₀ τ u v : ℝ))) := by
              rw [Finset.sum_add_distrib, hsum, add_zero]
      _ = ∑ v : Fin Q, 2 * ((loadMatrixCount σ₀ σ u v - loadMatrixCount σ₀ τ u v : ℕ) : ℝ) :=
            Finset.sum_congr rfl fun v _ ↦ hpt v
      _ = 2 * ∑ v : Fin Q, ((loadMatrixCount σ₀ σ u v - loadMatrixCount σ₀ τ u v : ℕ) : ℝ) :=
            (Finset.mul_sum _ _ _).symm
  rw [matrixRowDiscrepancy_def, hadd]; ring

/-- Total load-matrix discrepancy
$\mathbf{D}^{\sigma_0}(\sigma, \tilde\sigma) = \sum_{u \in S} D_u^{\sigma_0}(\sigma, \tilde\sigma)$.
-/
noncomputable def matrixDiscrepancy {Q n κ : ℕ} (σ₀ σ τ : ConfigSpace Q n κ) : ℝ :=
  ∑ u : Fin Q, matrixRowDiscrepancy σ₀ σ τ u

lemma matrixDiscrepancy_def {Q n κ : ℕ} (σ₀ σ τ : ConfigSpace Q n κ) :
    matrixDiscrepancy σ₀ σ τ = ∑ u : Fin Q, matrixRowDiscrepancy σ₀ σ τ u := by rfl

lemma matrixDiscrepancy_nonneg {Q n κ : ℕ} (σ₀ σ τ : ConfigSpace Q n κ) :
    0 ≤ matrixDiscrepancy σ₀ σ τ :=
  Finset.sum_nonneg fun u _ ↦ matrixRowDiscrepancy_nonneg σ₀ σ τ u

lemma matrixDiscrepancy_symm {Q n κ : ℕ} (σ₀ σ τ : ConfigSpace Q n κ) :
    matrixDiscrepancy σ₀ σ τ = matrixDiscrepancy σ₀ τ σ := by
  simp only [matrixDiscrepancy_def, matrixRowDiscrepancy_def, abs_sub_comm]

lemma matrixDiscrepancy_eq_zero_iff {Q n κ : ℕ} {σ₀ σ τ : ConfigSpace Q n κ} :
    matrixDiscrepancy σ₀ σ τ = 0 ↔ toLoadMatrix σ₀ σ = toLoadMatrix σ₀ τ := by
  rw [matrixDiscrepancy_def,
    Finset.sum_eq_zero_iff_of_nonneg (fun u _ ↦ matrixRowDiscrepancy_nonneg σ₀ σ τ u)]
  constructor
  · intro h
    refine Subtype.ext (funext fun u ↦ funext fun v ↦ ?_)
    have hu := h u (Finset.mem_univ u)
    rw [matrixRowDiscrepancy_def, mul_eq_zero] at hu
    simp only [one_div, inv_eq_zero, OfNat.ofNat_ne_zero, false_or] at hu
    have hv := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)).mp hu v
      (Finset.mem_univ v)
    exact_mod_cast sub_eq_zero.mp (abs_eq_zero.mp hv)
  · intro h u _
    rw [matrixRowDiscrepancy_def]
    have heq : ∀ v : Fin Q, loadMatrixCount σ₀ σ u v = loadMatrixCount σ₀ τ u v := fun v ↦ by
      have := congrArg (fun M : LoadMatrixSpace σ₀ ↦ M.1 u v) h; exact this
    simp [heq]

/-- Triangle inequality relating load discrepancy and load-matrix discrepancy
(`Eq:V+O+`): $D(\xi(\sigma), \xi(\tilde\sigma)) \le \mathbf{D}^{\sigma_0}(\sigma, \tilde\sigma)$. -/
theorem loadDiscrepancy_le_matrixDiscrepancy {Q n κ : ℕ} (σ₀ σ τ : ConfigSpace Q n κ) :
    loadDiscrepancy (toLoad σ) (toLoad τ) ≤ matrixDiscrepancy σ₀ σ τ := by
  rw [loadDiscrepancy_def, matrixDiscrepancy_def]
  simp_rw [matrixRowDiscrepancy_def]
  rw [← Finset.mul_sum, Finset.sum_comm]
  gcongr with v
  have h1 : (toLoad σ).1 v = ∑ u : Fin Q, loadMatrixCount σ₀ σ u v :=
    (sum_loadMatrixCount_row σ₀ σ v).symm
  have h2 : (toLoad τ).1 v = ∑ u : Fin Q, loadMatrixCount σ₀ τ u v :=
    (sum_loadMatrixCount_row σ₀ τ v).symm
  rw [h1, h2, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

lemma matrixDiscrepancy_le_of_mem_configMatrixGoodSet {Q n κ : ℕ} {R : ℝ}
    {σ₀ σ τ : ConfigSpace Q n κ}
    (hpos : ∀ u : Fin Q, 0 < loadCount σ₀.1 u)
    (hσ : σ ∈ configMatrixGoodSet σ₀ (R / Real.sqrt (n : ℝ)))
    (hτ : τ ∈ configMatrixGoodSet σ₀ (R / Real.sqrt (n : ℝ))) :
    matrixDiscrepancy σ₀ σ τ ≤ Real.sqrt (Q : ℝ) * R * Real.sqrt (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero : ∀ u v, loadMatrixCount σ₀ σ u v = 0 ∧ loadMatrixCount σ₀ τ u v = 0 := fun u v ↦ by
      have h0 : loadCount σ₀.1 u = 0 := by
        have := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u)
          (f := fun w ↦ loadCount σ₀.1 w)
        rw [sum_loadCount] at this; omega
      exact ⟨Nat.le_zero.mp ((loadMatrixCount_le_loadCount_left σ₀ σ u v).trans h0.le),
        Nat.le_zero.mp ((loadMatrixCount_le_loadCount_left σ₀ τ u v).trans h0.le)⟩
    simp [matrixDiscrepancy_def, matrixRowDiscrepancy_def, hzero]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hrow : ∀ u : Fin Q, matrixRowDiscrepancy σ₀ σ τ u ≤
        Real.sqrt (Q : ℝ) * (loadCount σ₀.1 u : ℝ) * (R / Real.sqrt (n : ℝ)) := fun u ↦ by
      have hdiff : ‖loadMatrixDelta σ₀ σ u - loadMatrixDelta σ₀ τ u‖ ≤
          2 * (R / Real.sqrt (n : ℝ)) := by
        calc ‖loadMatrixDelta σ₀ σ u - loadMatrixDelta σ₀ τ u‖
            ≤ ‖loadMatrixDelta σ₀ σ u‖ + ‖loadMatrixDelta σ₀ τ u‖ := norm_sub_le _ _
          _ ≤ R / Real.sqrt (n : ℝ) + R / Real.sqrt (n : ℝ) := add_le_add (hσ u) (hτ u)
          _ = 2 * (R / Real.sqrt (n : ℝ)) := by ring
      have hsq := sq_sum_le_card_mul_sum_sq_fin
        (fun v : Fin Q ↦ |loadMatrixDelta σ₀ σ u v - loadMatrixDelta σ₀ τ u v|)
      have hnorm_sq : (∑ v : Fin Q, |loadMatrixDelta σ₀ σ u v - loadMatrixDelta σ₀ τ u v| ^ 2) =
          ‖loadMatrixDelta σ₀ σ u - loadMatrixDelta σ₀ τ u‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun v _ ↦ by simp [Real.norm_eq_abs]
      rw [hnorm_sq] at hsq
      have hl1 : ∑ v : Fin Q, |loadMatrixDelta σ₀ σ u v - loadMatrixDelta σ₀ τ u v| ≤
          Real.sqrt (Q : ℝ) * ‖loadMatrixDelta σ₀ σ u - loadMatrixDelta σ₀ τ u‖ := by
        have hnn : 0 ≤ ∑ v : Fin Q, |loadMatrixDelta σ₀ σ u v - loadMatrixDelta σ₀ τ u v| :=
          Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        have hrhs : 0 ≤ Real.sqrt (Q : ℝ) * ‖loadMatrixDelta σ₀ σ u - loadMatrixDelta σ₀ τ u‖ := by
          positivity
        rw [← Real.sqrt_sq hnn, ← Real.sqrt_sq hrhs]
        refine Real.sqrt_le_sqrt ?_
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg Q)]
        exact hsq
      have hscale : ∑ v : Fin Q,
            |(loadMatrixCount σ₀ σ u v : ℝ) - (loadMatrixCount σ₀ τ u v : ℝ)| =
          (loadCount σ₀.1 u : ℝ) *
            ∑ v : Fin Q, |loadMatrixDelta σ₀ σ u v - loadMatrixDelta σ₀ τ u v| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        have hu_pos : (0 : ℝ) < (loadCount σ₀.1 u : ℝ) := by exact_mod_cast hpos u
        rw [loadMatrixDelta_apply, loadMatrixDelta_apply, sub_sub_sub_cancel_right,
          normLoadMatrix_def, normLoadMatrix_def, ← sub_div, abs_div, abs_of_pos hu_pos,
          mul_div_cancel₀ _ hu_pos.ne']
      rw [matrixRowDiscrepancy_def, hscale]
      calc (1 / 2 : ℝ) * ((loadCount σ₀.1 u : ℝ) *
              ∑ v : Fin Q, |loadMatrixDelta σ₀ σ u v - loadMatrixDelta σ₀ τ u v|)
          ≤ (1 / 2 : ℝ) * ((loadCount σ₀.1 u : ℝ) *
              (Real.sqrt (Q : ℝ) * ‖loadMatrixDelta σ₀ σ u - loadMatrixDelta σ₀ τ u‖)) := by gcongr
        _ ≤ (1 / 2 : ℝ) * ((loadCount σ₀.1 u : ℝ) *
              (Real.sqrt (Q : ℝ) * (2 * (R / Real.sqrt (n : ℝ))))) := by gcongr
        _ = Real.sqrt (Q : ℝ) * (loadCount σ₀.1 u : ℝ) * (R / Real.sqrt (n : ℝ)) := by ring
    calc matrixDiscrepancy σ₀ σ τ
        = ∑ u : Fin Q, matrixRowDiscrepancy σ₀ σ τ u := rfl
      _ ≤ ∑ u : Fin Q, Real.sqrt (Q : ℝ) * (loadCount σ₀.1 u : ℝ) * (R / Real.sqrt (n : ℝ)) :=
          Finset.sum_le_sum fun u _ ↦ hrow u
      _ = Real.sqrt (Q : ℝ) * (∑ u : Fin Q, (loadCount σ₀.1 u : ℝ)) * (R / Real.sqrt (n : ℝ)) := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ = Real.sqrt (Q : ℝ) * R * Real.sqrt (n : ℝ) := by
          have hsum : (∑ u : Fin Q, (loadCount σ₀.1 u : ℝ)) = (n : ℝ) := by
            exact_mod_cast sum_loadCount σ₀.1
          have hs : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
          have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
          rw [hsum]; field_simp [hs]; rw [hsq]; ring

/-- Cutoff time $t_n = \lceil \frac{1}{2} n \log n \rceil$ of the congestion dynamics. -/
noncomputable def glauberCutoffTime (n : ℕ) : ℕ :=
  ⌈(1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ)⌉₊

lemma glauberCutoffTime_def (n : ℕ) :
    glauberCutoffTime n = ⌈(1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ)⌉₊ := by rfl

end Papers.arxiv_2502_06071
