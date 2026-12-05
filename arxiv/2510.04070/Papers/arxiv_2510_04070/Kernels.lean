module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rémy Degenne, "Markov kernels in Mathlib's
   probability library", arXiv:2510.04070 (v2), https://arxiv.org/abs/2510.04070. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Composition.ParallelComp
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.Composition.CompProd
public import Mathlib.Probability.Kernel.Composition.CompNotation
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Composition.KernelLemmas
public import Mathlib.Probability.Kernel.Category.SFinKer
public import Mathlib.Probability.Kernel.Category.Stoch
public import Mathlib.Probability.Kernel.IonescuTulcea.PartialTraj
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-!
# Probability Spaces, Markov Kernels, and the Ionescu-Tulcea Theorem

This module formalizes the foundational definitions, constructions, categorical properties, and
trajectory extension results for transition kernels presented in Rémy Degenne's paper on Markov
kernels in Mathlib:

* **Kernels and integral extensionality**: `ProbabilityTheory.Kernel 𝓧 𝓨` as measurable maps
  `𝓧 → Measure 𝓨` (`kernel_measurable`, `kernel_measurable_apply`, `measurable_toMeasure_iff`),
  and characterization of kernels via Lebesgue integrals against measurable functions `𝓨 → ℝ≥0∞`
  (`ext_of_lintegral_eq`).
* **Two-state weather Markov chain**: an explicit Markov kernel `weatherKernel` on `Bool` (`true`
  for good weather, `false` for bad weather) built from `weatherGoodDist` and `weatherBadDist`
  with transition probabilities `(4/5, 1/5)` and `(2/5, 3/5)` (`weatherKernel_true_true`,
  `weatherKernel_true_false`, `weatherKernel_false_true`, `weatherKernel_false_false`) and
  stationary distribution `weatherStationary` (`(2/3, 1/3)`, invariant under `weatherKernel` in
  `weatherKernel_comp_weatherStationary`).
* **Classes of kernels and basic kernels**: Markov (`IsMarkovKernel`,
  `isMarkovKernel_iff_isProbabilityMeasure`), finite (`IsFiniteKernel`,
  `isFiniteKernel_iff_exists_bound`, `isFiniteKernel_iff_iSup_lt_top`,
  `isFiniteKernel_of_isMarkovKernel`), and s-finite (`IsSFiniteKernel`,
  `isSFiniteKernel_iff_exists_sum`, `isSFiniteKernel_of_isFiniteKernel`) kernels; deterministic
  kernels (`deterministic_apply_eq_dirac`, `isMarkovKernel_deterministic_kernel`), identity
  (`id_apply_eq_dirac`), copy (`copy_apply_eq_dirac`), discard (`discard_apply_eq_dirac`), and
  constant kernels (`const_apply_eq`, `isMarkovKernel_const_kernel`).
* **Compositions and measure actions**: sequential composition (`lintegral_comp_eq`,
  `comp_class_stability`, `exists_pointwise_finite_comp_not_finite`, `comp_assoc_eq`,
  `id_comp_and_comp_id`), projections (`fst_eq_deterministic_comp`, `snd_eq_deterministic_comp`),
  parallel composition (`parallelComp_apply_eq_prod`, `parallelComp_class_stability`,
  `parallelComp_of_not_isSFiniteKernel`), product (`prod_eq_and_apply`), composition-product
  (`compProd_decomposition`, `lintegral_compProd_eq`, `compProd_class_stability`,
  `compProd_assoc_eq`, `snd_compProd_prodMkLeft_eq`), and measure-kernel operations
  (`measure_comp_and_compProd_eq_const`, `deterministic_comp_measure_eq_map`).
* **Copy-discard and Markov categories**: copy-discard and symmetric monoidal laws
  (`copy_discard_laws`, `symmetric_monoidal_kernel_laws`), discard naturality
  (`markov_discard_naturality`, `stoch_discard_natural`), and categorical structures on
  `SFinKer` and `Stoch` (`sFinKer_isCopyDiscardCategory`, `stoch_isPositiveMarkovCategory`).
* **The Ionescu-Tulcea theorem**: existence and uniqueness of a Markov kernel from initial states
  to infinite product trajectories compatible with finite-horizon composition-products, both in
  the full-trajectory formulation (`ionescu_tulcea_exists_unique`, `ionescu_tulcea_traj_spec`,
  `ionescu_tulcea_partialTraj_succ`, `ionescu_tulcea_trajMeasure_properties`) and in the
  positive-index tail formulation `X 0 ⇝ Π i : Set.Ioi 0, X i` (`trajTailProjection`,
  `partialTrajIoc`, `partialTrajIoc_one`, `ionescu_tulcea_tail_exists_unique`).

All declarations are proved under standard Lean axioms.

## Main declarations

* `kernel_measurable`, `kernel_measurable_apply`, `measurable_toMeasure_iff`, `ext_of_lintegral_eq`
* `weatherGoodDist`, `weatherBadDist`, `weatherKernel`, `weatherStationary`,
  `weatherKernel_comp_weatherStationary`
* `isMarkovKernel_iff_isProbabilityMeasure`, `isFiniteKernel_iff_exists_bound`,
  `isFiniteKernel_iff_iSup_lt_top`, `isSFiniteKernel_iff_exists_sum`,
  `deterministic_apply_eq_dirac`, `id_apply_eq_dirac`, `copy_apply_eq_dirac`,
  `discard_apply_eq_dirac`, `isMarkovKernel_id_copy_discard`, `const_apply_eq`
* `lintegral_comp_eq`, `exists_pointwise_finite_comp_not_finite`, `comp_assoc_eq`,
  `id_comp_and_comp_id`, `parallelComp_apply_eq_prod`, `parallelComp_of_not_isSFiniteKernel`,
  `prod_eq_and_apply`, `compProd_decomposition`, `lintegral_compProd_eq`, `compProd_assoc_eq`,
  `snd_compProd_prodMkLeft_eq`, `measure_comp_and_compProd_eq_const`,
  `deterministic_comp_measure_eq_map`
* `copy_discard_laws`, `symmetric_monoidal_kernel_laws`, `markov_discard_naturality`,
  `sFinKer_isCopyDiscardCategory`, `stoch_isPositiveMarkovCategory`, `stoch_discard_natural`
* `ionescu_tulcea_exists_unique`, `ionescu_tulcea_traj_spec`, `ionescu_tulcea_partialTraj_succ`,
  `trajTailProjection`, `partialTrajIoc`, `partialTrajIoc_one`,
  `ionescu_tulcea_tail_exists_unique`, `ionescu_tulcea_trajMeasure_properties`

## Source correspondence

Corresponds to Section 2 (`\label{sec:kernels}`, `\label{sub:composition}`) and Section 7.2
(Theorem 4 `\label{thm:ionescu-tulcea}`) of `kernel.tex` (`arXiv:2510.04070v2`).
-/

@[expose] public section

namespace Papers.arxiv_2510_04070.Kernels

open MeasureTheory ProbabilityTheory CategoryTheory

open scoped ENNReal ProbabilityTheory MonoidalCategory ComonObj

section Extensionality

universe u v

variable {𝓧 : Type u} {𝓨 : Type v} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]

/-- A kernel `κ : Kernel 𝓧 𝓨` is a measurable map `𝓧 → Measure 𝓨` with respect to the Giry
measurable space structure on `Measure 𝓨`. -/
theorem kernel_measurable (κ : Kernel 𝓧 𝓨) : Measurable κ :=
  Kernel.measurable κ

/-- Evaluating a kernel `κ : Kernel 𝓧 𝓨` on any measurable set `B : Set 𝓨` yields a
measurable function `𝓧 → ℝ≥0∞`. -/
theorem kernel_measurable_apply (κ : Kernel 𝓧 𝓨) {B : Set 𝓨} (hB : MeasurableSet B) :
    Measurable fun x ↦ κ x B :=
  Kernel.measurable_coe κ hB

/-- A function `f : 𝓧 → Measure 𝓨` is measurable with respect to the Giry measurable space
structure on `Measure 𝓨` if and only if `x ↦ f x B` is measurable for every measurable set
`B : Set 𝓨`. -/
theorem measurable_toMeasure_iff (f : 𝓧 → Measure 𝓨) :
    Measurable f ↔ ∀ B : Set 𝓨, MeasurableSet B → Measurable (fun x ↦ f x B) :=
  ⟨fun hf _ hB ↦ (Measure.measurable_coe hB).comp hf, Measure.measurable_of_measurable_coe f⟩

/-- Integral extensionality for kernels: two kernels `κ η : Kernel 𝓧 𝓨` are equal whenever
`∫⁻ y, f y ∂κ x = ∫⁻ y, f y ∂η x` for all `x : 𝓧` and all measurable `f : 𝓨 → ℝ≥0∞`. -/
theorem ext_of_lintegral_eq {κ η : Kernel 𝓧 𝓨}
    (h : ∀ (x : 𝓧) (f : 𝓨 → ℝ≥0∞), Measurable f → ∫⁻ y, f y ∂κ x = ∫⁻ y, f y ∂η x) :
    κ = η :=
  Kernel.ext_fun h

end Extensionality

section WeatherExample

open scoped NNReal in
private lemma ennreal_four_fifths_add_one_fifth : (4 / 5 : ℝ≥0∞) + 1 / 5 = 1 := by
  have h : ((4 / 5 : ℝ≥0) + 1 / 5 : ℝ≥0) = 1 := by norm_num
  have h' := congrArg ENNReal.ofNNReal h
  simpa [ENNReal.coe_add, ENNReal.coe_div] using h'

open scoped NNReal in
private lemma ennreal_two_fifths_add_three_fifths : (2 / 5 : ℝ≥0∞) + 3 / 5 = 1 := by
  have h : ((2 / 5 : ℝ≥0) + 3 / 5 : ℝ≥0) = 1 := by norm_num
  have h' := congrArg ENNReal.ofNNReal h
  simpa [ENNReal.coe_add, ENNReal.coe_div] using h'

open scoped NNReal in
private lemma ennreal_two_thirds_add_one_third : (2 / 3 : ℝ≥0∞) + 1 / 3 = 1 := by
  have h : ((2 / 3 : ℝ≥0) + 1 / 3 : ℝ≥0) = 1 := by norm_num
  have h' := congrArg ENNReal.ofNNReal h
  simpa [ENNReal.coe_add, ENNReal.coe_div] using h'

open scoped NNReal in
private lemma ennreal_stationary_good :
    (2 / 3 : ℝ≥0∞) * (4 / 5) + (1 / 3) * (2 / 5) = 2 / 3 := by
  have h : ((2 / 3 : ℝ≥0) * (4 / 5) + (1 / 3) * (2 / 5) : ℝ≥0) = 2 / 3 := by norm_num
  have h' := congrArg ENNReal.ofNNReal h
  simpa [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_div] using h'

open scoped NNReal in
private lemma ennreal_stationary_bad :
    (2 / 3 : ℝ≥0∞) * (1 / 5) + (1 / 3) * (3 / 5) = 1 / 3 := by
  have h : ((2 / 3 : ℝ≥0) * (1 / 5) + (1 / 3) * (3 / 5) : ℝ≥0) = 1 / 3 := by norm_num
  have h' := congrArg ENNReal.ofNNReal h
  simpa [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_div] using h'

/-- Next-day weather distribution given good weather (`true`): `4/5` good, `1/5` bad. -/
noncomputable def weatherGoodDist : Measure Bool :=
  (4 / 5 : ℝ≥0∞) • Measure.dirac true + (1 / 5 : ℝ≥0∞) • Measure.dirac false

/-- Next-day weather distribution given bad weather (`false`): `2/5` good, `3/5` bad. -/
noncomputable def weatherBadDist : Measure Bool :=
  (2 / 5 : ℝ≥0∞) • Measure.dirac true + (3 / 5 : ℝ≥0∞) • Measure.dirac false

/-- The conditional distribution given good weather is a probability measure. -/
instance isProbabilityMeasure_weatherGoodDist : IsProbabilityMeasure weatherGoodDist where
  measure_univ := by
    simp only [weatherGoodDist, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    exact ennreal_four_fifths_add_one_fifth

/-- The conditional distribution given bad weather is a probability measure. -/
instance isProbabilityMeasure_weatherBadDist : IsProbabilityMeasure weatherBadDist where
  measure_univ := by
    simp only [weatherBadDist, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    exact ennreal_two_fifths_add_three_fifths

/-- The two-state weather Markov kernel on `Bool` (`true` = good, `false` = bad), sending
`true` to `(4/5) δ_true + (1/5) δ_false` and `false` to `(2/5) δ_true + (3/5) δ_false`. -/
noncomputable def weatherKernel : Kernel Bool Bool :=
  Kernel.boolKernel weatherBadDist weatherGoodDist

/-- The weather transition kernel is a Markov kernel. -/
instance isMarkovKernel_weatherKernel : IsMarkovKernel weatherKernel := by
  rw [weatherKernel]
  infer_instance

/-- Given good weather (`true`), the probability of good weather tomorrow is `4/5`. -/
theorem weatherKernel_true_true : weatherKernel true {true} = 4 / 5 := by
  simp [weatherKernel, weatherGoodDist]

/-- Given good weather (`true`), the probability of bad weather tomorrow is `1/5`. -/
theorem weatherKernel_true_false : weatherKernel true {false} = 1 / 5 := by
  simp [weatherKernel, weatherGoodDist]

/-- Given bad weather (`false`), the probability of good weather tomorrow is `2/5`. -/
theorem weatherKernel_false_true : weatherKernel false {true} = 2 / 5 := by
  simp [weatherKernel, weatherBadDist]

/-- Given bad weather (`false`), the probability of bad weather tomorrow is `3/5`. -/
theorem weatherKernel_false_false : weatherKernel false {false} = 3 / 5 := by
  simp [weatherKernel, weatherBadDist]

/-- The stationary distribution `(2/3) δ_true + (1/3) δ_false` of the weather Markov chain. -/
noncomputable def weatherStationary : Measure Bool :=
  (2 / 3 : ℝ≥0∞) • Measure.dirac true + (1 / 3 : ℝ≥0∞) • Measure.dirac false

/-- The stationary weather distribution is a probability measure. -/
instance isProbabilityMeasure_weatherStationary : IsProbabilityMeasure weatherStationary where
  measure_univ := by
    simp only [weatherStationary, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    exact ennreal_two_thirds_add_one_third

/-- Pushing `weatherStationary` forward along `weatherKernel` leaves it invariant:
`weatherKernel ∘ₘ weatherStationary = weatherStationary`. -/
theorem weatherKernel_comp_weatherStationary :
    weatherKernel ∘ₘ weatherStationary = weatherStationary := by
  rw [weatherKernel, boolKernel_comp_measure]
  have htrue : weatherStationary {true} = 2 / 3 := by simp [weatherStationary]
  have hfalse : weatherStationary {false} = 1 / 3 := by simp [weatherStationary]
  rw [htrue, hfalse]
  simp only [weatherGoodDist, weatherBadDist, smul_add, smul_smul]
  rw [add_add_add_comm, ← add_smul, ← add_smul, ennreal_stationary_good, ennreal_stationary_bad,
    weatherStationary]

end WeatherExample

section ClassesAndBasicKernels

universe u v w

variable {Ω : Type u} {𝓧 : Type v} {𝓨 : Type w}
  [MeasurableSpace Ω] [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]

/-- A kernel is a Markov kernel if and only if every measure in its image is a probability
measure. -/
theorem isMarkovKernel_iff_isProbabilityMeasure (κ : Kernel 𝓧 𝓨) :
    IsMarkovKernel κ ↔ ∀ x, IsProbabilityMeasure (κ x) :=
  ⟨fun h ↦ h.isProbabilityMeasure, fun h ↦ ⟨h⟩⟩

/-- A kernel is finite if and only if the total masses `κ x Set.univ` admit a uniform finite
upper bound `C < ∞`. -/
theorem isFiniteKernel_iff_exists_bound (κ : Kernel 𝓧 𝓨) :
    IsFiniteKernel κ ↔ ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ x, κ x Set.univ ≤ C :=
  ⟨fun h ↦ h.exists_univ_le, fun h ↦ ⟨h⟩⟩

/-- A kernel is finite if and only if the supremum of its total masses `⨆ x, κ x Set.univ` is
strictly less than `∞`. -/
theorem isFiniteKernel_iff_iSup_lt_top (κ : Kernel 𝓧 𝓨) :
    IsFiniteKernel κ ↔ (⨆ x, κ x Set.univ) < ∞ := by
  rw [isFiniteKernel_iff_exists_bound]
  refine ⟨fun ⟨C, hC, hle⟩ ↦ (iSup_le hle).trans_lt hC,
    fun h ↦ ⟨⨆ x, κ x Set.univ, h, fun x ↦ le_iSup (fun y ↦ κ y Set.univ) x⟩⟩

/-- A kernel is s-finite if and only if it can be expressed as a countable sum of finite
kernels. -/
theorem isSFiniteKernel_iff_exists_sum (κ : Kernel 𝓧 𝓨) :
    IsSFiniteKernel κ ↔
      ∃ seq : ℕ → Kernel 𝓧 𝓨, (∀ n, IsFiniteKernel (seq n)) ∧ κ = Kernel.sum seq :=
  ⟨fun h ↦ h.tsum_finite, fun h ↦ ⟨h⟩⟩

/-- Every Markov kernel is a finite kernel (with uniform total-mass bound `1`). -/
theorem isFiniteKernel_of_isMarkovKernel (κ : Kernel 𝓧 𝓨) [IsMarkovKernel κ] :
    IsFiniteKernel κ :=
  inferInstance

/-- Every finite kernel is an s-finite kernel. -/
theorem isSFiniteKernel_of_isFiniteKernel (κ : Kernel 𝓧 𝓨) [IsFiniteKernel κ] :
    IsSFiniteKernel κ :=
  inferInstance

/-- The deterministic kernel associated with a measurable map `X : 𝓧 → 𝓨` sends each `x : 𝓧`
to the Dirac measure `Measure.dirac (X x)`. -/
theorem deterministic_apply_eq_dirac {X : 𝓧 → 𝓨} (hX : Measurable X) (x : 𝓧) :
    Kernel.deterministic X hX x = Measure.dirac (X x) :=
  Kernel.deterministic_apply hX x

/-- Every deterministic kernel `Kernel.deterministic X hX` is a Markov kernel. -/
theorem isMarkovKernel_deterministic_kernel {X : 𝓧 → 𝓨} (hX : Measurable X) :
    IsMarkovKernel (Kernel.deterministic X hX) :=
  Kernel.isMarkovKernel_deterministic hX

/-- The identity kernel `Kernel.id : Kernel 𝓧 𝓧` maps each `x` to `Measure.dirac x`. -/
theorem id_apply_eq_dirac (x : 𝓧) :
    (Kernel.id : Kernel 𝓧 𝓧) x = Measure.dirac x :=
  Kernel.id_apply x

/-- The copy kernel `Kernel.copy 𝓧 : Kernel 𝓧 (𝓧 × 𝓧)` maps each `x` to `Measure.dirac (x, x)`. -/
theorem copy_apply_eq_dirac (x : 𝓧) :
    Kernel.copy 𝓧 x = Measure.dirac (x, x) :=
  Kernel.copy_apply x

/-- The discard kernel `Kernel.discard 𝓧 : Kernel 𝓧 PUnit` maps each `x` to
`Measure.dirac PUnit.unit`. -/
theorem discard_apply_eq_dirac (x : 𝓧) :
    Kernel.discard 𝓧 x = Measure.dirac PUnit.unit :=
  Kernel.discard_apply x

/-- The identity, copy, and discard kernels are all Markov kernels. -/
theorem isMarkovKernel_id_copy_discard :
    IsMarkovKernel (Kernel.id : Kernel 𝓧 𝓧) ∧
      IsMarkovKernel (Kernel.copy 𝓧) ∧
      IsMarkovKernel (Kernel.discard 𝓧) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- The constant kernel `Kernel.const Ω μ : Kernel Ω 𝓧` sends every point of `Ω` to `μ`. -/
theorem const_apply_eq (μ : Measure 𝓧) (ω : Ω) :
    Kernel.const Ω μ ω = μ :=
  Kernel.const_apply μ ω

/-- The constant kernel `Kernel.const Ω μ` is a Markov kernel whenever `μ` is a probability
measure. -/
theorem isMarkovKernel_const_kernel (μ : Measure 𝓧) [IsProbabilityMeasure μ] :
    IsMarkovKernel (Kernel.const Ω μ) :=
  inferInstance

end ClassesAndBasicKernels

section Composition

universe u₁ u₂ u₃ u₄

variable {𝓧 : Type u₁} {𝓨 : Type u₂} {𝓩 : Type u₃} {𝓣 : Type u₄}
  [MeasurableSpace 𝓧] [MeasurableSpace 𝓨] [MeasurableSpace 𝓩] [MeasurableSpace 𝓣]

/-- Lebesgue integral against the sequential composition `η ∘ₖ κ` of two kernels. -/
theorem lintegral_comp_eq (η : Kernel 𝓨 𝓩) (κ : Kernel 𝓧 𝓨) (x : 𝓧) {f : 𝓩 → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ z, f z ∂(η ∘ₖ κ) x = ∫⁻ y, ∫⁻ z, f z ∂η y ∂κ x :=
  Kernel.lintegral_comp η κ x hf

/-- Markov, finite, and s-finite kernels are stable under sequential composition `η ∘ₖ κ`. -/
theorem comp_class_stability (η : Kernel 𝓨 𝓩) (κ : Kernel 𝓧 𝓨) :
    (IsMarkovKernel η → IsMarkovKernel κ → IsMarkovKernel (η ∘ₖ κ)) ∧
      (IsFiniteKernel η → IsFiniteKernel κ → IsFiniteKernel (η ∘ₖ κ)) ∧
      (IsSFiniteKernel η → IsSFiniteKernel κ → IsSFiniteKernel (η ∘ₖ κ)) :=
  ⟨fun _ _ ↦ inferInstance, fun _ _ ↦ inferInstance, fun _ _ ↦ inferInstance⟩

/-- Pointwise finiteness is not preserved by kernel composition: there exist kernels
`κ : Kernel Unit ℕ` and `η : Kernel ℕ Unit` whose values are all finite measures, yet their
composition `η ∘ₖ κ` is not a finite kernel. -/
theorem exists_pointwise_finite_comp_not_finite :
    ∃ (κ : Kernel Unit ℕ) (η : Kernel ℕ Unit),
      (∀ x, IsFiniteMeasure (κ x)) ∧ (∀ n, IsFiniteMeasure (η n)) ∧
        ¬ IsFiniteKernel (η ∘ₖ κ) := by
  let μ : Measure ℕ := Measure.sum fun n : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ (n + 1) • Measure.dirac n
  let κ : Kernel Unit ℕ := Kernel.const Unit μ
  let η : Kernel ℕ Unit :=
    ⟨fun n ↦ (2 : ℝ≥0∞) ^ (n + 1) • Measure.dirac (), measurable_of_countable _⟩
  have hη : ∀ n, η n = (2 : ℝ≥0∞) ^ (n + 1) • Measure.dirac () := fun _ ↦ rfl
  refine ⟨κ, η, fun _ ↦ ⟨?_⟩, fun n ↦ ⟨?_⟩, fun hfin ↦ ?_⟩
  · simp only [κ, Kernel.const_apply, μ, Measure.sum_apply _ MeasurableSet.univ,
      FunLike.coe_smul, Pi.smul_apply, measure_univ, smul_eq_mul, mul_one, pow_succ',
      ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact ENNReal.mul_lt_top (by simp)
      (ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr (ENNReal.inv_lt_one.mpr (by norm_num))))
  · rw [hη]
    simp only [FunLike.coe_smul, Pi.smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.pow_lt_top ENNReal.ofNat_lt_top
  · have hlt : (η ∘ₖ κ) () Set.univ < ∞ := measure_lt_top ((η ∘ₖ κ) ()) Set.univ
    have htop : (η ∘ₖ κ) () Set.univ = ∞ := by
      rw [Kernel.comp_apply' η κ () MeasurableSet.univ]
      simp only [κ, Kernel.const_apply, μ, lintegral_sum_measure, lintegral_smul_measure,
        lintegral_dirac' _ (measurable_of_countable _), hη, FunLike.coe_smul, Pi.smul_apply,
        measure_univ, smul_eq_mul, mul_one]
      have hterm : ∀ n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1) * (2 : ℝ≥0∞) ^ (n + 1) = 1 := fun n ↦ by
        rw [← mul_pow, ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofNat_ne_top, one_pow]
      simp_rw [hterm]
      exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
    exact (htop ▸ hlt).false

/-- Sequential composition of kernels is associative: `ξ ∘ₖ (η ∘ₖ κ) = (ξ ∘ₖ η) ∘ₖ κ`. -/
theorem comp_assoc_eq (ξ : Kernel 𝓩 𝓣) (η : Kernel 𝓨 𝓩) (κ : Kernel 𝓧 𝓨) :
    ξ ∘ₖ (η ∘ₖ κ) = (ξ ∘ₖ η) ∘ₖ κ :=
  (Kernel.comp_assoc ξ η κ).symm

/-- Left and right identity laws for kernel composition: `Kernel.id ∘ₖ κ = κ` and
`κ ∘ₖ Kernel.id = κ`. -/
theorem id_comp_and_comp_id (κ : Kernel 𝓧 𝓨) :
    Kernel.id ∘ₖ κ = κ ∧ κ ∘ₖ Kernel.id = κ :=
  ⟨Kernel.id_comp κ, Kernel.comp_id κ⟩

/-- The first projection `κ.fst` of a kernel `κ : Kernel 𝓧 (𝓨 × 𝓩)` is its composition with
the deterministic kernel of `Prod.fst`. -/
theorem fst_eq_deterministic_comp (κ : Kernel 𝓧 (𝓨 × 𝓩)) :
    κ.fst = Kernel.deterministic Prod.fst measurable_fst ∘ₖ κ := by
  rw [Kernel.deterministic_comp_eq_map measurable_fst κ, Kernel.fst_eq]

/-- The second projection `κ.snd` of a kernel `κ : Kernel 𝓧 (𝓨 × 𝓩)` is its composition with
the deterministic kernel of `Prod.snd`. -/
theorem snd_eq_deterministic_comp (κ : Kernel 𝓧 (𝓨 × 𝓩)) :
    κ.snd = Kernel.deterministic Prod.snd measurable_snd ∘ₖ κ := by
  rw [Kernel.deterministic_comp_eq_map measurable_snd κ, Kernel.snd_eq]

/-- For s-finite kernels `κ : Kernel 𝓧 𝓨` and `η : Kernel 𝓩 𝓣`, their parallel composition
satisfies `(κ ∥ₖ η) (x, t) = (κ x).prod (η t)`. -/
theorem parallelComp_apply_eq_prod (κ : Kernel 𝓧 𝓨) [IsSFiniteKernel κ]
    (η : Kernel 𝓩 𝓣) [IsSFiniteKernel η] (x : 𝓧) (t : 𝓩) :
    (κ ∥ₖ η) (x, t) = (κ x).prod (η t) :=
  Kernel.parallelComp_apply κ η (x, t)

/-- Stability of Markov, finite, and s-finite kernels under parallel composition `κ ∥ₖ η`. -/
theorem parallelComp_class_stability (κ : Kernel 𝓧 𝓨) (η : Kernel 𝓩 𝓣) :
    (IsMarkovKernel κ → IsMarkovKernel η → IsMarkovKernel (κ ∥ₖ η)) ∧
      (IsFiniteKernel κ → IsFiniteKernel η → IsFiniteKernel (κ ∥ₖ η)) ∧
      IsSFiniteKernel (κ ∥ₖ η) :=
  ⟨fun _ _ ↦ inferInstance, fun _ _ ↦ inferInstance, inferInstance⟩

/-- If either `κ` or `η` is not s-finite, their parallel composition `κ ∥ₖ η` defaults to `0`. -/
theorem parallelComp_of_not_isSFiniteKernel (κ : Kernel 𝓧 𝓨) (η : Kernel 𝓩 𝓣) :
    (¬ IsSFiniteKernel κ → κ ∥ₖ η = 0) ∧ (¬ IsSFiniteKernel η → κ ∥ₖ η = 0) :=
  ⟨Kernel.parallelComp_of_not_isSFiniteKernel_left η,
    Kernel.parallelComp_of_not_isSFiniteKernel_right κ⟩

/-- The product kernel `κ ×ₖ η` equals `(κ ∥ₖ η) ∘ₖ Kernel.copy 𝓧`, and evaluates pointwise to
the product measure `(κ x).prod (η x)`. -/
theorem prod_eq_and_apply (κ : Kernel 𝓧 𝓨) [IsSFiniteKernel κ]
    (η : Kernel 𝓧 𝓩) [IsSFiniteKernel η] (x : 𝓧) :
    κ ×ₖ η = (κ ∥ₖ η) ∘ₖ Kernel.copy 𝓧 ∧ (κ ×ₖ η) x = (κ x).prod (η x) :=
  ⟨rfl, Kernel.prod_apply κ η x⟩

/-- Decomposition of the composition-product `κ ⊗ₖ η` in terms of `parallelComp`, `copy`,
`Kernel.id`, `Kernel.swap`, and the product associator `MeasurableEquiv.prodAssoc`. -/
theorem compProd_decomposition (κ : Kernel 𝓧 𝓨) (η : Kernel (𝓧 × 𝓨) 𝓩) :
    κ ⊗ₖ η =
      Kernel.swap 𝓩 𝓨 ∘ₖ (η ∥ₖ Kernel.id)
        ∘ₖ Kernel.deterministic MeasurableEquiv.prodAssoc.symm (MeasurableEquiv.measurable _)
        ∘ₖ (Kernel.id ∥ₖ Kernel.copy 𝓨) ∘ₖ (Kernel.id ∥ₖ κ) ∘ₖ Kernel.copy 𝓧 := by
  by_cases hκ : IsSFiniteKernel κ
  swap
  · simp [hκ]
  by_cases hη : IsSFiniteKernel η
  swap
  · simp [hη]
  ext x s hs
  rw [Kernel.compProd_apply hs, Kernel.comp_apply, Kernel.copy_apply,
    Measure.dirac_bind (by fun_prop), Kernel.comp_apply, Kernel.parallelComp_apply,
    Kernel.id_apply, Measure.bind_apply hs (by fun_prop),
    lintegral_prod _ (Kernel.measurable_coe _ hs).aemeasurable, MeasureTheory.lintegral_dirac']
  swap
  · suffices Measurable fun p : 𝓧 × 𝓨 ↦
        (Kernel.swap 𝓩 𝓨 ∘ₖ (η ∥ₖ Kernel.id)
          ∘ₖ Kernel.deterministic MeasurableEquiv.prodAssoc.symm (MeasurableEquiv.measurable _)
          ∘ₖ (Kernel.id ∥ₖ Kernel.copy 𝓨)) p s by fun_prop
    exact Kernel.measurable_coe _ hs
  congr with y
  rw [Kernel.comp_apply, Kernel.parallelComp_apply, Kernel.id_apply, Kernel.copy_apply,
    Measure.dirac_prod_dirac, Measure.dirac_bind (by fun_prop), Kernel.comp_apply,
    Kernel.deterministic_apply (by fun_prop), Measure.dirac_bind (by fun_prop),
    Kernel.comp_apply]
  simp only [MeasurableEquiv.prodAssoc, MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk,
    Equiv.prodAssoc_symm_apply]
  rw [Kernel.parallelComp_apply, Kernel.id_apply, Measure.bind_apply hs (by fun_prop),
    lintegral_prod _ (Kernel.measurable_coe _ hs).aemeasurable]
  classical
  have h_int z :
      ∫⁻ w, Kernel.swap 𝓩 𝓨 (z, w) s ∂Measure.dirac y = (Prod.mk y ⁻¹' s).indicator 1 z := by
    rw [MeasureTheory.lintegral_dirac']
    · simp [Kernel.swap_apply' _ hs, Set.indicator_apply]
    · simp only [Kernel.swap_apply' _ hs, Prod.swap_prod_mk]
      exact (measurable_one.indicator hs).comp measurable_prodMk_right
  simp_rw [h_int]
  rw [lintegral_indicator_one]
  exact measurable_prodMk_left hs

/-- Lebesgue integral against the composition-product `κ ⊗ₖ η` of two s-finite kernels. -/
theorem lintegral_compProd_eq (κ : Kernel 𝓧 𝓨) [IsSFiniteKernel κ]
    (η : Kernel (𝓧 × 𝓨) 𝓩) [IsSFiniteKernel η] (x : 𝓧) {f : 𝓨 × 𝓩 → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ p, f p ∂(κ ⊗ₖ η) x = ∫⁻ y, ∫⁻ z, f (y, z) ∂η (x, y) ∂κ x :=
  Kernel.lintegral_compProd κ η x hf

/-- Stability of Markov, finite, and s-finite kernels under composition-product `κ ⊗ₖ η`. -/
theorem compProd_class_stability (κ : Kernel 𝓧 𝓨) (η : Kernel (𝓧 × 𝓨) 𝓩) :
    (IsMarkovKernel κ → IsMarkovKernel η → IsMarkovKernel (κ ⊗ₖ η)) ∧
      (IsFiniteKernel κ → IsFiniteKernel η → IsFiniteKernel (κ ⊗ₖ η)) ∧
      IsSFiniteKernel (κ ⊗ₖ η) :=
  ⟨fun _ _ ↦ inferInstance, fun _ _ ↦ inferInstance, inferInstance⟩

/-- Associativity of the kernel composition-product up to the measurable product associator
`MeasurableEquiv.prodAssoc`. -/
theorem compProd_assoc_eq (κ : Kernel 𝓧 𝓨) (η : Kernel (𝓧 × 𝓨) 𝓩)
    (ξ : Kernel (𝓧 × 𝓨 × 𝓩) 𝓣) :
    (κ ⊗ₖ (η ⊗ₖ (ξ.comap MeasurableEquiv.prodAssoc (MeasurableEquiv.measurable _)))).map
        MeasurableEquiv.prodAssoc.symm =
      κ ⊗ₖ η ⊗ₖ ξ :=
  Kernel.compProd_assoc

/-- Sequential composition `η ∘ₖ κ` is the second marginal of the composition-product of `κ`
with `Kernel.prodMkLeft 𝓧 η`. -/
theorem snd_compProd_prodMkLeft_eq (κ : Kernel 𝓧 𝓨) [IsSFiniteKernel κ]
    (η : Kernel 𝓨 𝓩) [IsSFiniteKernel η] :
    (κ ⊗ₖ Kernel.prodMkLeft 𝓧 η).snd = η ∘ₖ κ :=
  Kernel.snd_compProd_prodMkLeft κ η

/-- Measure-kernel composition `κ ∘ₘ μ` equals `(κ ∘ₖ Kernel.const Unit μ) ()`, and measure-kernel
composition-product `μ ⊗ₘ κ` equals `(Kernel.const Unit μ ⊗ₖ Kernel.prodMkLeft Unit κ) ()`. -/
theorem measure_comp_and_compProd_eq_const (μ : Measure 𝓧) (κ : Kernel 𝓧 𝓨) :
    κ ∘ₘ μ = (κ ∘ₖ Kernel.const Unit μ) () ∧
      μ ⊗ₘ κ = (Kernel.const Unit μ ⊗ₖ Kernel.prodMkLeft Unit κ) () :=
  ⟨Measure.comp_eq_comp_const_apply, rfl⟩

/-- Composing a deterministic kernel `Kernel.deterministic X hX` with a measure `μ` yields the
pushforward measure `μ.map X`, assigning `μ (X ⁻¹' B)` to every measurable `B : Set 𝓨`. -/
theorem deterministic_comp_measure_eq_map {X : 𝓧 → 𝓨} (hX : Measurable X) (μ : Measure 𝓧) :
    Kernel.deterministic X hX ∘ₘ μ = μ.map X ∧
      ∀ {B : Set 𝓨}, MeasurableSet B → (Kernel.deterministic X hX ∘ₘ μ) B = μ (X ⁻¹' B) := by
  refine ⟨Measure.deterministic_comp_eq_map hX, fun {B} hB ↦ ?_⟩
  rw [Measure.deterministic_comp_eq_map hX, Measure.map_apply hX hB]

end Composition

section Categories

universe u

variable {𝓧 : Type u} {𝓨 : Type u} {𝓩 : Type u} {𝓣 : Type u}
  [MeasurableSpace 𝓧] [MeasurableSpace 𝓨] [MeasurableSpace 𝓩] [MeasurableSpace 𝓣]

/-- Coassociativity, counitality, and cocommutativity laws for `Kernel.copy` and
`Kernel.discard` in the copy-discard category of kernels. -/
theorem copy_discard_laws :
    ((Kernel.copy 𝓧 ∥ₖ Kernel.id) ∘ₖ Kernel.copy 𝓧 =
      Kernel.deterministic MeasurableEquiv.prodAssoc.symm (MeasurableEquiv.measurable _)
        ∘ₖ (Kernel.id ∥ₖ Kernel.copy 𝓧) ∘ₖ Kernel.copy 𝓧) ∧
      ((Kernel.discard 𝓧 ∥ₖ Kernel.id) ∘ₖ Kernel.copy 𝓧 =
        Kernel.deterministic (fun x : 𝓧 ↦ (PUnit.unit, x))
          (measurable_const.prodMk measurable_id)) ∧
      ((Kernel.id ∥ₖ Kernel.discard 𝓧) ∘ₖ Kernel.copy 𝓧 =
        Kernel.deterministic (fun x : 𝓧 ↦ (x, PUnit.unit))
          (measurable_id.prodMk measurable_const)) ∧
      (Kernel.swap 𝓧 𝓧 ∘ₖ Kernel.copy 𝓧 = Kernel.copy 𝓧) := by
  refine ⟨?_, ?_, ?_, Kernel.swap_copy⟩
  · ext x : 1
    simp only [Kernel.comp_apply, Kernel.copy_apply, Kernel.parallelComp_apply, Kernel.id_apply,
      Measure.dirac_prod_dirac, Measure.dirac_bind (Kernel.measurable _),
      Kernel.deterministic_apply]
    rfl
  · ext x : 1
    simp [Kernel.comp_apply, Kernel.copy_apply, Kernel.parallelComp_apply, Kernel.discard_apply,
      Kernel.id_apply, Measure.dirac_prod_dirac, Measure.dirac_bind (Kernel.measurable _),
      Kernel.deterministic_apply]
  · ext x : 1
    simp [Kernel.comp_apply, Kernel.copy_apply, Kernel.parallelComp_apply, Kernel.discard_apply,
      Kernel.id_apply, Measure.dirac_prod_dirac, Measure.dirac_bind (Kernel.measurable _),
      Kernel.deterministic_apply]

/-- Symmetric monoidal interchange and braiding naturality for parallel composition `∥ₖ`. -/
theorem symmetric_monoidal_kernel_laws (κ : Kernel 𝓧 𝓨) [IsSFiniteKernel κ]
    (η : Kernel 𝓩 𝓣) [IsSFiniteKernel η]
    {𝓤 𝓥 : Type u} [MeasurableSpace 𝓤] [MeasurableSpace 𝓥]
    (κ' : Kernel 𝓨 𝓤) [IsSFiniteKernel κ'] (η' : Kernel 𝓣 𝓥) [IsSFiniteKernel η'] :
    (κ' ∥ₖ η') ∘ₖ (κ ∥ₖ η) = (κ' ∘ₖ κ) ∥ₖ (η' ∘ₖ η) ∧
      Kernel.swap 𝓨 𝓣 ∘ₖ (κ ∥ₖ η) = (η ∥ₖ κ) ∘ₖ Kernel.swap 𝓧 𝓩 :=
  ⟨Kernel.parallelComp_comp_parallelComp, Kernel.swap_parallelComp⟩

/-- Discard naturality characterizing Markov kernels: for every Markov kernel `κ : Kernel 𝓧 𝓨`,
`Kernel.discard 𝓨 ∘ₖ κ = Kernel.discard 𝓧`. -/
theorem markov_discard_naturality (κ : Kernel 𝓧 𝓨) [IsMarkovKernel κ] :
    Kernel.discard 𝓨 ∘ₖ κ = Kernel.discard 𝓧 :=
  Kernel.comp_discard κ

/-- Measurable spaces and s-finite kernels form a `CopyDiscardCategory`. -/
theorem sFinKer_isCopyDiscardCategory : Nonempty (CopyDiscardCategory SFinKer.{u}) :=
  ⟨inferInstance⟩

/-- Measurable spaces and Markov kernels form a `PositiveCategory` (and hence a Markov
category). -/
theorem stoch_isPositiveMarkovCategory : Nonempty (PositiveCategory Stoch.{u}) :=
  ⟨inferInstance⟩

/-- In `Stoch`, every morphism `f : X ⟶ Y` commutes with the discard counit `ε[·]`. -/
theorem stoch_discard_natural {X Y : Stoch.{u}} (f : X ⟶ Y) :
    f ≫ ε[Y] = ε[X] :=
  MarkovCategory.discard_natural f

end Categories

section IonescuTulcea

/-- **Ionescu-Tulcea theorem**: given a sequence of measurable spaces `(X n)_{n ∈ ℕ}` and Markov
kernels `κ n : Kernel (Π i : Finset.Iic n, X i) (X (n + 1))`, there exists a unique Markov kernel
`ξ : Kernel (Π i : Finset.Iic 0, X i) (Π i : ℕ, X i)` whose finite-dimensional pushforwards
`ξ.map (Preorder.frestrictLe n)` agree with `Kernel.partialTraj κ 0 n` for every `n : ℕ`. -/
theorem ionescu_tulcea_exists_unique (X : ℕ → Type*) [∀ n, MeasurableSpace (X n)]
    (κ : (n : ℕ) → Kernel (Π i : Finset.Iic n, X i) (X (n + 1))) [∀ n, IsMarkovKernel (κ n)] :
    ∃! ξ : Kernel (Π i : Finset.Iic 0, X i) (Π i : ℕ, X i),
      IsMarkovKernel ξ ∧ ∀ n : ℕ, ξ.map (Preorder.frestrictLe n) = Kernel.partialTraj κ 0 n := by
  refine ⟨Kernel.traj κ 0, ⟨inferInstance, fun n ↦ Kernel.traj_map_frestrictLe 0 n⟩, ?_⟩
  rintro ξ ⟨_, hξ⟩
  exact Kernel.eq_traj κ ξ hξ

/-- The canonical Ionescu-Tulcea trajectory kernel `Kernel.traj κ 0` is a Markov kernel whose
projection onto coordinates `≤ n` is `Kernel.partialTraj κ 0 n`. -/
theorem ionescu_tulcea_traj_spec (X : ℕ → Type*) [∀ n, MeasurableSpace (X n)]
    (κ : (n : ℕ) → Kernel (Π i : Finset.Iic n, X i) (X (n + 1))) [∀ n, IsMarkovKernel (κ n)] :
    IsMarkovKernel (Kernel.traj κ 0) ∧
      ∀ n : ℕ, (Kernel.traj κ 0).map (Preorder.frestrictLe n) = Kernel.partialTraj κ 0 n :=
  ⟨inferInstance, fun n ↦ Kernel.traj_map_frestrictLe 0 n⟩

/-- Inductive step for the finite-horizon trajectory kernels `Kernel.partialTraj κ 0 n`:
extending from horizon `n` to `n + 1` via `κ n`. -/
theorem ionescu_tulcea_partialTraj_succ (X : ℕ → Type*) [∀ n, MeasurableSpace (X n)]
    (κ : (n : ℕ) → Kernel (Π i : Finset.Iic n, X i) (X (n + 1))) (n : ℕ) :
    Kernel.partialTraj κ 0 (n + 1) =
      ((Kernel.id ×ₖ ((κ n).map (MeasurableEquiv.piSingleton n))) ∘ₖ Kernel.partialTraj κ 0 n).map
        (MeasurableEquiv.IicProdIoc (Nat.le_succ n)) :=
  Kernel.partialTraj_succ_of_le (Nat.zero_le n)

/-- Projection `π_{[1, n]}` from infinite positive-index trajectories `Π i : Set.Ioi 0, X i`
onto the first `n` positive coordinates `Π i : Finset.Ioc 0 n, X i`. -/
def trajTailProjection {X : ℕ → Type*} (n : ℕ) (ω : Π i : Set.Ioi 0, X i) :
    Π i : Finset.Ioc 0 n, X i :=
  fun i ↦ ω ⟨i.1, Set.mem_Ioi.mpr (Finset.mem_Ioc.mp i.2).1⟩

lemma trajTailProjection_def {X : ℕ → Type*} (n : ℕ) :
    trajTailProjection (X := X) n =
      fun ω i ↦ ω ⟨i.1, Set.mem_Ioi.mpr (Finset.mem_Ioc.mp i.2).1⟩ :=
  rfl

@[simp]
lemma trajTailProjection_apply {X : ℕ → Type*} (n : ℕ) (ω : Π i : Set.Ioi 0, X i)
    (i : Finset.Ioc 0 n) :
    trajTailProjection n ω i = ω ⟨i.1, Set.mem_Ioi.mpr (Finset.mem_Ioc.mp i.2).1⟩ :=
  rfl

/-- Finite-horizon Markov kernel `X 0 ⇝ Π i : Finset.Ioc 0 n, X i` giving the joint distribution
of coordinates `1, ..., n` starting from an initial state in `X 0`. -/
noncomputable def partialTrajIoc {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (κ : (n : ℕ) → Kernel (Π i : Finset.Iic n, X i) (X (n + 1))) (n : ℕ) :
    Kernel (X 0) (Π i : Finset.Ioc 0 n, X i) :=
  ((Kernel.partialTraj κ 0 n).comap
    (MeasurableEquiv.piUnique fun i : Finset.Iic 0 ↦ X i).symm
    (MeasurableEquiv.measurable _)).map (Finset.restrict₂ Finset.Ioc_subset_Iic_self)

lemma partialTrajIoc_def {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (κ : (n : ℕ) → Kernel (Π i : Finset.Iic n, X i) (X (n + 1))) (n : ℕ) :
    partialTrajIoc κ n =
      ((Kernel.partialTraj κ 0 n).comap
        (MeasurableEquiv.piUnique fun i : Finset.Iic 0 ↦ X i).symm
        (MeasurableEquiv.measurable _)).map (Finset.restrict₂ Finset.Ioc_subset_Iic_self) :=
  rfl

/-- At horizon `n = 1`, `partialTrajIoc κ 1` agrees with the initial transition kernel `κ 0`
transported along the singleton coordinate equivalences on `{0}` and `{1}`. -/
theorem partialTrajIoc_one (X : ℕ → Type*) [∀ n, MeasurableSpace (X n)]
    (κ : (n : ℕ) → Kernel (Π i : Finset.Iic n, X i) (X (n + 1))) [∀ n, IsMarkovKernel (κ n)] :
    partialTrajIoc κ 1 =
      ((κ 0).comap (MeasurableEquiv.piUnique fun i : Finset.Iic 0 ↦ X i).symm
        (MeasurableEquiv.measurable _)).map (MeasurableEquiv.piSingleton 0) := by
  have h1 : (Kernel.partialTraj κ 0 1).map (Finset.restrict₂ Finset.Ioc_subset_Iic_self) =
      (κ 0).map (MeasurableEquiv.piSingleton 0) := by
    have := Kernel.IsMarkovKernel.map (κ 0) (MeasurableEquiv.piSingleton 0).measurable
    rw [Kernel.partialTraj_succ_self,
      ← Kernel.map_comp_right _ (by fun_prop) (Finset.measurable_restrict₂ _),
      IicProdIoc_comp_restrict₂, ← Kernel.snd_eq, Kernel.snd_prod]
  ext1 a
  rw [partialTrajIoc, Kernel.map_apply _ (Finset.measurable_restrict₂ _), Kernel.comap_apply,
    ← Kernel.map_apply _ (Finset.measurable_restrict₂ _), h1,
    Kernel.map_apply _ (MeasurableEquiv.piSingleton 0).measurable,
    Kernel.map_apply _ (MeasurableEquiv.piSingleton 0).measurable, Kernel.comap_apply]

private lemma eq_of_isProbabilityMeasure_subsingleton {α : Type*} [MeasurableSpace α]
    [Subsingleton α] (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    μ = ν := by
  ext s _
  rcases Set.eq_empty_or_nonempty s with rfl | ⟨a, ha⟩
  · simp
  · obtain rfl : s = Set.univ :=
      Set.eq_univ_of_forall fun b ↦ Subsingleton.elim a b ▸ ha
    simp [measure_univ]

/-- **Ionescu-Tulcea theorem (positive-index trajectory form)**: for any sequence of measurable
spaces `(X n)_{n ∈ ℕ}` and Markov kernels `κ n : Kernel (Π i : Finset.Iic n, X i) (X (n + 1))`,
there exists a unique Markov kernel `ξ : Kernel (X 0) (Π i : Set.Ioi 0, X i)` such that for every
`n ≥ 1`, `ξ.map (trajTailProjection n) = partialTrajIoc κ n`. -/
theorem ionescu_tulcea_tail_exists_unique (X : ℕ → Type*) [∀ n, MeasurableSpace (X n)]
    (κ : (n : ℕ) → Kernel (Π i : Finset.Iic n, X i) (X (n + 1))) [∀ n, IsMarkovKernel (κ n)] :
    ∃! ξ : Kernel (X 0) (Π i : Set.Ioi 0, X i),
      IsMarkovKernel ξ ∧ ∀ n : ℕ, 1 ≤ n → ξ.map (trajTailProjection n) = partialTrajIoc κ n := by
  let e₀ := MeasurableEquiv.piUnique fun i : Finset.Iic 0 ↦ X i
  let tailOfFull : (Π i : ℕ, X i) → (Π i : Set.Ioi 0, X i) := fun ω i ↦ ω i.1
  have hmeas_tail : Measurable tailOfFull :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hmeas_proj : ∀ n, Measurable (trajTailProjection (X := X) n) :=
    fun n ↦ measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
  let ξ₀ : Kernel (X 0) (Π i : Set.Ioi 0, X i) :=
    ((Kernel.traj κ 0).comap e₀.symm e₀.symm.measurable).map tailOfFull
  have hξ₀_markov : IsMarkovKernel ξ₀ := Kernel.IsMarkovKernel.map _ hmeas_tail
  have hξ₀_spec : ∀ n : ℕ, 1 ≤ n → ξ₀.map (trajTailProjection n) = partialTrajIoc κ n := by
    intro n _
    ext1 a
    rw [Kernel.map_apply _ (hmeas_proj n), Kernel.map_apply _ hmeas_tail, Kernel.comap_apply,
      Measure.map_map (hmeas_proj n) hmeas_tail, partialTrajIoc,
      Kernel.map_apply _ (Finset.measurable_restrict₂ _), Kernel.comap_apply,
      ← Kernel.traj_map_frestrictLe (κ := κ) 0 n,
      Kernel.map_apply _ (Preorder.measurable_frestrictLe n),
      Measure.map_map (Finset.measurable_restrict₂ _) (Preorder.measurable_frestrictLe n)]
    rfl
  refine ⟨ξ₀, ⟨hξ₀_markov, hξ₀_spec⟩, ?_⟩
  rintro ξ ⟨hξ_markov, hξ⟩
  have : IsMarkovKernel ξ := hξ_markov
  let ξLift : Kernel (Π i : Finset.Iic 0, X i) (Π i : ℕ, X i) :=
    (Kernel.id ×ₖ ξ.comap e₀ e₀.measurable).map (MeasurableEquiv.IicProdIoi 0)
  have hLift : ξLift = Kernel.traj κ 0 := by
    refine Kernel.eq_traj κ ξLift fun n ↦ ?_
    rw [Kernel.partialTraj_eq_prod (κ := κ) 0 n]
    have hcomp : Preorder.frestrictLe (π := X) n ∘ MeasurableEquiv.IicProdIoi 0 =
        _root_.IicProdIoc 0 n ∘ Prod.map id (trajTailProjection n) := by
      ext ⟨x₀, y⟩ i
      simp [MeasurableEquiv.IicProdIoi, _root_.IicProdIoc_def, trajTailProjection]
    ext1 x₀
    rw [Kernel.map_apply _ (Preorder.measurable_frestrictLe n),
      Kernel.map_apply _ (MeasurableEquiv.IicProdIoi 0).measurable,
      Measure.map_map (Preorder.measurable_frestrictLe n)
        (MeasurableEquiv.IicProdIoi 0).measurable,
      hcomp, ← Measure.map_map measurable_IicProdIoc (measurable_id.prodMap (hmeas_proj n)),
      Kernel.prod_apply, ← Measure.map_prod_map _ _ measurable_id (hmeas_proj n),
      Measure.map_id, Kernel.comap_apply,
      Kernel.map_apply _ measurable_IicProdIoc, Kernel.prod_apply,
      Kernel.map_apply _ (Finset.measurable_restrict₂ _)]
    congr 2
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hsub : Subsingleton (Π i : Finset.Ioc 0 0, X i) :=
        ⟨fun f g ↦ funext fun ⟨i, hi⟩ ↦ by simp at hi⟩
      have hprob₁ : IsProbabilityMeasure ((ξ (e₀ x₀)).map (trajTailProjection 0)) :=
        ⟨by rw [Measure.map_apply (hmeas_proj 0) MeasurableSet.univ, Set.preimage_univ,
              measure_univ]⟩
      have hrest0 : Finset.Ioc 0 0 ⊆ Finset.Iic 0 := Finset.Ioc_subset_Iic_self
      have hprob₂ : IsProbabilityMeasure
          ((Kernel.partialTraj κ 0 0 x₀).map (Finset.restrict₂ hrest0)) :=
        ⟨by rw [Measure.map_apply (Finset.measurable_restrict₂ hrest0) MeasurableSet.univ,
              Set.preimage_univ, measure_univ]⟩
      exact eq_of_isProbabilityMeasure_subsingleton _ _
    · rw [← Kernel.map_apply _ (hmeas_proj n), hξ n hn, partialTrajIoc,
        Kernel.map_apply _ (Finset.measurable_restrict₂ _), Kernel.comap_apply,
        e₀.symm_apply_apply]
  ext1 a
  have htail_comp : tailOfFull ∘ MeasurableEquiv.IicProdIoi (X := X) 0 = Prod.snd := by
    ext ⟨x₀, y⟩ i
    have hi0 : (i : ℕ) ≠ 0 := Nat.ne_of_gt (Set.mem_Ioi.mp i.2)
    simp [tailOfFull, MeasurableEquiv.IicProdIoi, hi0]
  change ξ a = ((Kernel.traj κ 0).comap e₀.symm e₀.symm.measurable).map tailOfFull a
  rw [← hLift, Kernel.map_apply _ hmeas_tail, Kernel.comap_apply,
    Kernel.map_apply _ (MeasurableEquiv.IicProdIoi 0).measurable,
    Measure.map_map hmeas_tail (MeasurableEquiv.IicProdIoi 0).measurable, htail_comp,
    Kernel.prod_apply, Kernel.id_apply, Kernel.comap_apply, e₀.apply_symm_apply,
    ← Measure.snd, Measure.snd_prod]

/-- Given an initial probability measure `μ₀ : Measure (X 0)` and transition Markov kernels
`κ n`, `Kernel.trajMeasure μ₀ κ` is a probability measure on `Π i : ℕ, X i` whose time-`0`
marginal is `μ₀` and whose regular conditional distribution at time `n + 1` given the history up
to time `n` is `κ n`. -/
theorem ionescu_tulcea_trajMeasure_properties (X : ℕ → Type*) [∀ n, MeasurableSpace (X n)]
    (κ : (n : ℕ) → Kernel (Π i : Finset.Iic n, X i) (X (n + 1))) [∀ n, IsMarkovKernel (κ n)]
    (μ₀ : Measure (X 0)) [IsProbabilityMeasure μ₀] :
    IsProbabilityMeasure (Kernel.trajMeasure μ₀ κ) ∧
      (Kernel.trajMeasure μ₀ κ).map (fun x : Π i : ℕ, X i ↦ x 0) = μ₀ ∧
      ∀ (n : ℕ) [StandardBorelSpace (X (n + 1))] [Nonempty (X (n + 1))],
        condDistrib (fun x : Π i : ℕ, X i ↦ x (n + 1)) (Preorder.frestrictLe n)
          (Kernel.trajMeasure μ₀ κ) =ᵐ[(Kernel.trajMeasure μ₀ κ).map (Preorder.frestrictLe n)]
          κ n := by
  refine ⟨inferInstance, ?_, fun n _ _ ↦ Kernel.condDistrib_trajMeasure⟩
  have hproj : (fun x : Π i : ℕ, X i ↦ x 0) =
      (MeasurableEquiv.piUnique fun i : Finset.Iic 0 ↦ X i) ∘ Preorder.frestrictLe 0 := rfl
  rw [hproj, ← Measure.map_map (MeasurableEquiv.measurable _) (Preorder.measurable_frestrictLe 0),
    Kernel.trajMeasure, Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0),
    Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp,
    Measure.map_map (MeasurableEquiv.measurable _) (MeasurableEquiv.measurable _)]
  simp [Function.comp_def]

end IonescuTulcea

end Papers.arxiv_2510_04070.Kernels
